import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveLift
import Canon.Lemmas.SSet.JoyalHorn.Dual
import Canon.Lemmas.ComplementaryLemmas.HomotopyLimit.Basic

/-!
# Maps to a homotopy limit are families over the nerve

Let `D` be a diagram of simplicial sets on a category `J`.  A map from `K` to the Bousfield-Kan end
of `D` is the same as a map from `N(J) × K` to the nerve relative to `D`, over `N(J)`: a chain
`x₀ ⟶ ⋯ ⟶ xₙ` of `J` is a chain of objects over `xₙ`, and its value is a simplex of `D xₙ`.  The map
lands in the homotopy limit exactly when the family sends every arrow of `J` to an equivalence
(Lurie, *Higher topos theory*, Section 3.2.5 and Corollary 3.3.3.2).

## Main results

* `ComplementaryLemmas.HomotopyLimit.toEnd`, `ComplementaryLemmas.HomotopyLimit.ofEnd`: the two directions.
* `ComplementaryLemmas.HomotopyLimit.range_le_homotopyLimitSubcomplex_iff`: the maps to the homotopy limit.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.Monadicity

namespace ComplementaryLemmas.HomotopyLimit

variable {J : Type u} [SmallCategory J] {D : J ⥤ SSet.{u}} {K : SSet.{u}}

/-- The chain of objects under a simplex of the nerve of the objects over `x`, with a simplex. -/
abbrev under {x : J} {n : SimplexCategory} (a : (nerve (Over x) ⊗ K).obj (op n)) :
    (nerve J ⊗ K).obj (op n) :=
  ((nerveMap (Over.forget x)).app (op n) a.1, a.2)

/-- The arrow from the last object of a face to the last object, over `x`. -/
theorem lastTransition_hom {x : J} {n m : SimplexCategory} (ψ : m ⟶ n)
    (a : (nerve (Over x) ⊗ K).obj (op n)) :
    lastTransition (fst (nerve J) K) ψ (under a) ≫ (a.1.obj (Fin.last n.len)).hom =
      (a.1.obj (ψ.toOrderHom (Fin.last m.len))).hom := by
  have h : lastTransition (fst (nerve J) K) ψ (under a) =
      (a.1.map (homOfLE (Fin.le_last (ψ.toOrderHom (Fin.last m.len))))).left :=
    Category.id_comp _
  exact (congrArg (· ≫ (a.1.obj (Fin.last n.len)).hom) h).trans (Over.w _)

/-- The map out of the nerve of the objects over `x` that a family over the nerve of `J` gives. -/
def component (φ : Family (fst (nerve J) K) D) (x : J) : nerve (Over x) ⊗ K ⟶ D.obj x where
  app n := ↾fun a => (D.map (a.1.obj (Fin.last n.unop.len)).hom).app n
    (φ.val n.unop (under a))
  naturality n m f := by
    ext a
    refine Eq.trans ?_ ((congrArg ((D.map (a.1.obj (Fin.last n.unop.len)).hom).app m)
      (φ.compat f.unop (under a))).trans
      (NatTrans.naturality_apply (D.map (a.1.obj (Fin.last n.unop.len)).hom) f _))
    refine Eq.trans ?_ (map_map_apply D _ _ _).symm
    exact congrArg (fun g => (D.map g).app m _) (lastTransition_hom f.unop a).symm

/-- These maps are natural in the object. -/
theorem component_naturality (φ : Family (fst (nerve J) K) D) {x y : J} (g : x ⟶ y) :
    component φ x ≫ D.map g = nerveMap (Over.map g) ▷ K ≫ component φ y := by
  ext n ⟨c, a⟩
  exact map_map_apply D _ _ _

/-- A chain, as a chain of objects over its last object. -/
def overLast {n : ℕ} (c : ComposableArrows J n) :
    ComposableArrows (Over (c.obj (Fin.last n))) n where
  obj i := Over.mk (c.map (homOfLE (Fin.le_last i)))
  map f := Over.homMk (c.map f) (by
    change c.map f ≫ c.map _ = c.map _
    rw [← c.map_comp]
    rfl)

/-- Arrows over `x` between equal objects are equal if the arrows of `J` are. -/
theorem eq_of_left_heq {x : J} {a a' b b' : Over x} (ha : a = a') (hb : b' = b) (f : a ⟶ b)
    (f' : a' ⟶ b') (h : f.left ≍ f'.left) : f = eqToHom ha ≫ f' ≫ eqToHom hb := by
  subst ha hb
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Over.OverMorphism.ext (eq_of_heq h)

/-- A chain of objects over `x` is its chain of objects, over the last of them. -/
theorem map_overLast {x : J} {n : ℕ} (c : ComposableArrows (Over x) n) :
    overLast (c ⋙ Over.forget x) ⋙ Over.map (c.obj (Fin.last n)).hom = c :=
  CategoryTheory.Functor.ext
    (fun i => congrArg Over.mk (Over.w (c.map (homOfLE (Fin.le_last i)))))
    fun _ _ _ => eq_of_left_heq _ _ _ _ HEq.rfl

/-- The faces of a chain, as chains of objects over its last object. -/
theorem overLast_face {n m : SimplexCategory} (ψ : m ⟶ n) (c : ComposableArrows J n.len) :
    overLast (c.whiskerLeft ψ.toOrderHom.monotone.functor) ⋙
      Over.map (c.map (homOfLE (Fin.le_last (ψ.toOrderHom (Fin.last m.len))))) =
        (overLast c).whiskerLeft ψ.toOrderHom.monotone.functor :=
  CategoryTheory.Functor.ext (fun _ => congrArg Over.mk (c.map_comp _ _).symm)
    fun _ _ _ => eq_of_left_heq _ _ _ _ HEq.rfl

/-- The family over the nerve of `J` that natural maps out of the nerves of the objects over the
objects of `J` give. -/
def family (f : ∀ x : J, nerve (Over x) ⊗ K ⟶ D.obj x)
    (hf : ∀ {x y : J} (g : x ⟶ y), f x ≫ D.map g = nerveMap (Over.map g) ▷ K ≫ f y) :
    Family (fst (nerve J) K) D where
  val k a := (f _).app (op k) (overLast a.1, a.2)
  compat {k l} ψ a := by
    have h : lastTransition (fst (nerve J) K) ψ a =
        a.1.map (homOfLE (Fin.le_last (ψ.toOrderHom (Fin.last l.len)))) := Category.id_comp _
    refine (congrArg (fun g => (D.map g).app (op l) _) h).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hf _) (op l)) _).trans ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply (f _) ψ.op _)
    exact congrArg (fun c => (f _).app (op l) (c, K.map ψ.op a.2)) (overLast_face ψ a.1)

/-- The maps of the family of natural maps are these maps. -/
theorem component_family (f : ∀ x : J, nerve (Over x) ⊗ K ⟶ D.obj x)
    (hf : ∀ {x y : J} (g : x ⟶ y), f x ≫ D.map g = nerveMap (Over.map g) ▷ K ≫ f y) (x : J) :
    component (family f hf) x = f x := by
  ext n ⟨c, a⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hf _) n) _).trans ?_
  exact congrArg (fun c => (f x).app n (c, a)) (map_overLast c)

/-- The family of the maps of a family is this family. -/
theorem family_component (φ : Family (fst (nerve J) K) D) :
    family (component φ) (component_naturality φ) = φ := by
  ext k a
  refine (congrArg (fun g => (D.map g).app (op k) (φ.val k a)) (a.1.map_id _)).trans ?_
  exact congrArg (fun g : D.obj _ ⟶ D.obj _ => g.app (op k) (φ.val k a)) (D.map_id _)

variable (D) in
/-- The component of the Bousfield-Kan end at an object. -/
noncomputable def proj (x : J) :
    end_ (bkDiagram D) ⟶ (ihom (nerve (Over x))).obj (D.obj x) :=
  end_.π (bkDiagram D) x

/-- The components of the Bousfield-Kan end are compatible. -/
theorem proj_condition {x y : J} (g : x ⟶ y) :
    proj D x ≫ (ihom (nerve (Over x))).map (D.map g) =
      proj D y ≫ (MonoidalClosed.pre (nerveMap (Over.map g))).app (D.obj y) :=
  end_.condition (bkDiagram D) g

/-- The map to the Bousfield-Kan end that a family over the nerve gives. -/
noncomputable def toEnd (φ : Family (fst (nerve J) K) D) : K ⟶ end_ (bkDiagram D) :=
  end_.lift (fun x => MonoidalClosed.curry (component φ x)) fun _ _ g =>
    (MonoidalClosed.curry_natural_right _ _).symm.trans
      ((congrArg MonoidalClosed.curry (component_naturality φ g)).trans
        (MonoidalClosed.curry_pre_app _ _).symm)

/-- The components of the map of a family. -/
theorem toEnd_proj (φ : Family (fst (nerve J) K) D) (x : J) :
    toEnd φ ≫ proj D x = MonoidalClosed.curry (component φ x) :=
  end_.lift_π _ _ x

/-- The maps out of the nerves that a map to the Bousfield-Kan end gives are natural. -/
theorem uncurry_proj_naturality (f : K ⟶ end_ (bkDiagram D)) {x y : J} (g : x ⟶ y) :
    MonoidalClosed.uncurry (f ≫ proj D x) ≫ D.map g =
      nerveMap (Over.map g) ▷ K ≫ MonoidalClosed.uncurry (f ≫ proj D y) := by
  rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, proj_condition, ← Category.assoc,
    MonoidalClosed.uncurry_pre_app]

/-- The family over the nerve that a map to the Bousfield-Kan end gives. -/
noncomputable def ofEnd (f : K ⟶ end_ (bkDiagram D)) : Family (fst (nerve J) K) D :=
  family (fun x => MonoidalClosed.uncurry (f ≫ proj D x)) (uncurry_proj_naturality f)

/-- The maps out of the nerves of the family of a map to the end. -/
theorem component_ofEnd (f : K ⟶ end_ (bkDiagram D)) (x : J) :
    component (ofEnd f) x = MonoidalClosed.uncurry (f ≫ proj D x) :=
  component_family _ (uncurry_proj_naturality f) x

/-- The map of the family of a map is this map. -/
theorem toEnd_ofEnd (f : K ⟶ end_ (bkDiagram D)) : toEnd (ofEnd f) = f := by
  refine end_.hom_ext fun x => (toEnd_proj _ x).trans ?_
  rw [component_ofEnd]
  exact MonoidalClosed.curry_uncurry _

/-- The family of the map of a family is this family. -/
theorem ofEnd_toEnd (φ : Family (fst (nerve J) K) D) : ofEnd (toEnd φ) = φ := by
  have h (x : J) : MonoidalClosed.uncurry (toEnd φ ≫ proj D x) = component φ x := by
    rw [toEnd_proj, MonoidalClosed.uncurry_curry]
  refine Eq.trans ?_ (family_component φ)
  simp only [ofEnd, h]

/-- The map of a family restricted along a map of parameters. -/
theorem comp_toEnd {L : SSet.{u}} (j : L ⟶ K) (φ : Family (fst (nerve J) K) D)
    (ψ : Family (fst (nerve J) L) D)
    (h : ∀ k (a : (nerve J ⊗ L).obj (op k)), ψ.val k a = φ.val k ((nerve J ◁ j).app (op k) a)) :
    j ≫ toEnd φ = toEnd ψ := by
  refine end_.hom_ext fun x => ?_
  refine Eq.trans ?_ (toEnd_proj ψ x).symm
  refine (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) (toEnd_proj φ x)).trans ?_)
  refine (MonoidalClosed.curry_natural_left _ _).symm.trans (congrArg _ ?_)
  ext n a
  exact congrArg ((D.map (a.1.obj (Fin.last n.unop.len)).hom).app n) (h _ (under a)).symm

/-- The component at `x` of a vertex of the Bousfield-Kan end that is the value of a map. -/
theorem bkComponent_app (f : K ⟶ end_ (bkDiagram D)) (k : K _⦋0⦌) (x : J) :
    bkComponent (f.app _ k) x =
      lift (𝟙 (nerve (Over x))) (const k) ≫ MonoidalClosed.uncurry (f ≫ proj D x) := by
  refine (congrArg (fun c => lift (𝟙 (nerve (Over x))) c ≫
    (ihom.ev (nerve (Over x))).app (D.obj x)) (const_comp k (f ≫ proj D x)).symm).trans ?_
  have h : lift (𝟙 (nerve (Over x))) (const k ≫ f ≫ proj D x) =
      lift (𝟙 _) (const k) ≫ nerve (Over x) ◁ (f ≫ proj D x) := by
    rw [lift_whiskerLeft]
  rw [h, Category.assoc]
  rfl

/-- An edge is sent to an equivalence by such a component if and only if its value is one. -/
theorem nonempty_invStruct_bkComponent_iff (f : K ⟶ end_ (bkDiagram D)) (k : K _⦋0⦌) (x : J)
    (e : (nerve (Over x)) _⦋1⦌) :
    Nonempty ((Edge.mk' e).map (bkComponent (f.app _ k) x)).InvStruct ↔
      (D.obj x).IsInvertibleEdge
        ((MonoidalClosed.uncurry (f ≫ proj D x)).app _ (e, K.σ 0 k)) := by
  have h : ((Edge.mk' e).map (bkComponent (f.app _ k) x)).edge =
      (MonoidalClosed.uncurry (f ≫ proj D x)).app _ (e, K.σ 0 k) := by
    refine (congrArg (fun g : nerve (Over x) ⟶ D.obj x => g.app _ e) (bkComponent_app f k x)).trans
      (congrArg (fun b => (MonoidalClosed.uncurry (f ≫ proj D x)).app _ (e, b)) ?_)
    exact congrArg (fun g => K.map g k)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
  exact ⟨JoyalHorn.nonempty_invStruct_of_edge_eq h, JoyalHorn.nonempty_invStruct_of_edge_eq h.symm⟩

/-- **The homotopy limit, by families.** A map to the Bousfield-Kan end lands in the homotopy limit
if and only if its family sends every arrow of `J`, at every vertex of the parameter, to an
equivalence. -/
theorem range_le_homotopyLimitSubcomplex_iff (f : K ⟶ end_ (bkDiagram D)) :
    Subcomplex.range f ≤ homotopyLimitSubcomplex D ↔
      ∀ (e : (nerve J) _⦋1⦌) (k : K _⦋0⦌), (D.obj (lastObj (fst _ K) (e, K.σ 0 k))).IsInvertibleEdge
        ((ofEnd f).val ⦋1⦌ (e, K.σ 0 k)) := by
  constructor
  · intro h e k
    refine (nonempty_invStruct_bkComponent_iff f k _ (overLast e)).1 ?_
    have := h (op ⦋0⦌) ⟨k, rfl⟩ (𝟙 _) (e.obj (Fin.last 1)) (overLast e)
    rwa [op_id, Functor.map_id_apply] at this
  · rintro h n _ ⟨a, rfl⟩ g x e
    rw [← NatTrans.naturality_apply]
    refine (nonempty_invStruct_bkComponent_iff f (K.map g.op a) x e).2 ?_
    rw [← component_ofEnd]
    exact (h ((nerveMap (Over.forget x)).app _ e) (K.map g.op a)).map fun I =>
      (I.map (D.map (e.obj (Fin.last 1)).hom)).ofEq rfl

end ComplementaryLemmas.HomotopyLimit
