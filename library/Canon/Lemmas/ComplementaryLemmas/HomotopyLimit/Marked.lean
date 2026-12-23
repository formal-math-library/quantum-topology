import Canon.AlgebraicGeometry.Prestack.QuasiCoherent.Laft
import Canon.Lemmas.ComplementaryLemmas.HomotopyLimit.Contractible

/-!
# Marked limits of infinity-categories

The limit `SSet.markedLimit` of a diagram of infinity-categories is isomorphic to the homotopy limit
in the form of an end.  So its projection at an initial object is a trivial fibration, it preserves
trivial fibrations of diagrams of quasicategories, and the limit of contractible Kan complexes is
a contractible Kan complex.

## Main results

* `ComplementaryLemmas.HomotopyLimit.markedLimitIso`: the isomorphism.
* `ComplementaryLemmas.HomotopyLimit.trivialFibrations_π`: the projection at an initial object.
* `ComplementaryLemmas.HomotopyLimit.trivialFibrations_markedMap`: the map of limits.
* `ComplementaryLemmas.HomotopyLimit.trivialFibrations_toUnit_markedLimit`: contractible Kan complexes.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

noncomputable section

namespace ComplementaryLemmas.HomotopyLimit

variable {J : Type (u + 1)} [Category.{u} J]

variable (J) in
/-- The functor from the category `J` with lifted arrows to `J`. -/
abbrev lowered : ULiftHom.{u + 1} J ⥤ J := ULiftHom.down

variable (J) in
/-- The functor from the category `J` to `J` with lifted arrows. -/
abbrev raised : J ⥤ ULiftHom.{u + 1} J := ULiftHom.up

/-- The chains of objects over `x` in the category with lifted arrows, as chains in `J`. -/
def lowerChain (x : ULiftHom.{u + 1} J) :
    nerve (Over x) ⟶ (limitWeight J).obj ((lowered J).obj x) where
  app n := ↾fun c => (c ⋙ Over.post (lowered J) : Fin (n.unop.len + 1) ⥤ Over ((lowered J).obj x))

/-- The chains of objects over `x` in `J`, as chains in the category with lifted arrows. -/
def raiseChain (x : ULiftHom.{u + 1} J) :
    (limitWeight J).obj ((lowered J).obj x) ⟶ nerve (Over x) where
  app n := ↾fun c => ((c : Fin (n.unop.len + 1) ⥤ Over ((lowered J).obj x)) ⋙
    Over.post (raised J) : Fin (n.unop.len + 1) ⥤ Over x)

/-- Lifting a lowered chain gives back the chain. -/
theorem lowerChain_raiseChain (x : ULiftHom.{u + 1} J) : lowerChain x ≫ raiseChain x = 𝟙 _ := rfl

/-- Lowering a lifted chain gives back the chain. -/
theorem raiseChain_lowerChain (x : ULiftHom.{u + 1} J) : raiseChain x ≫ lowerChain x = 𝟙 _ := rfl

variable {D D' : J ⥤ SSet.{u + 1}}

/-- The map at an object `j` that belongs to a simplex of the limit. -/
def atObj {n : SimplexCategory} (α : (markedLimit D).obj (op n)) (j : J) :
    stdSimplex.obj n ⊗ nerve (Over j) ⟶ D.obj j :=
  α.1.app j

/-- The maps of a simplex of the limit are natural in the object. -/
theorem atObj_naturality {n : SimplexCategory} (α : (markedLimit D).obj (op n)) {i j : J}
    (g : i ⟶ j) : atObj α i ≫ D.map g = stdSimplex.obj n ◁ nerveMap (Over.map g) ≫ atObj α j :=
  (α.1.naturality g).symm

/-- The maps of a face of a simplex of the limit. -/
theorem atObj_map {n m : SimplexCategory} (θ : m ⟶ n) (α : (markedLimit D).obj (op n)) (j : J) :
    atObj ((markedLimit D).map θ.op α) j = SSet.stdSimplex.map θ ▷ nerve (Over j) ≫ atObj α j :=
  rfl

variable (D) in
/-- The value of a simplex of the limit on a chain of objects over `x`. -/
def value (x : ULiftHom.{u + 1} J) : nerve (Over x) ⊗ markedLimit D ⟶ (lowered J ⋙ D).obj x where
  app n := ↾fun a => (atObj (n := n.unop) a.2 ((lowered J).obj x)).app n
    (stdSimplex.objEquiv.symm (𝟙 _), (lowerChain x).app n a.1)
  naturality n m θ := by
    ext ⟨c, α⟩
    refine Eq.trans ?_ (NatTrans.naturality_apply (atObj (n := n.unop) α ((lowered J).obj x)) θ _)
    refine congrArg (fun s => (atObj (n := n.unop) α ((lowered J).obj x)).app m
      (s, (lowerChain x).app m ((nerve (Over x)).map θ c))) ?_
    exact stdSimplex.objEquiv.injective ((Category.id_comp θ.unop).trans (Category.comp_id _).symm)

/-- The values of simplices of the limit are natural in the object. -/
theorem value_naturality {x y : ULiftHom.{u + 1} J} (g : x ⟶ y) :
    value D x ≫ (lowered J ⋙ D).map g =
      nerveMap (Over.map g) ▷ markedLimit D ≫ value D y := by
  ext n ⟨c, α⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (atObj_naturality (n := n.unop) α ((lowered J).map g)) n) _

variable (D) in
/-- The map from the limit to the homotopy limit of the same diagram in the form of an end. -/
def toHomotopyLimit : markedLimit D ⟶ homotopyLimit (lowered J ⋙ D) :=
  Subcomplex.lift (toEnd (family (value D) value_naturality)) <| by
    rw [range_le_homotopyLimitSubcomplex_iff]
    intro e k
    rw [ofEnd_toEnd]
    refine JoyalHorn.nonempty_invStruct_of_edge_eq ?_ (k.2 _ (stdSimplex.objEquiv.symm (𝟙 _))
      ((lowerChain _).app _ (overLast e)))
    exact congrArg (fun s => (atObj (n := ⦋0⦌) k _).app (op ⦋1⦌)
      (s, (lowerChain _).app _ (overLast e)))
      (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))

variable {K : SSet.{u + 1}}

/-- The map to the limit that natural maps from the products of `K` with the nerves of the objects
over the objects of `J` give, if they send every arrow to an equivalence. -/
def toMarked (f : ∀ j, K ⊗ nerve (Over j) ⟶ D.obj j)
    (hf : ∀ {i j : J} (g : i ⟶ j), f i ≫ D.map g = K ◁ nerveMap (Over.map g) ≫ f j)
    (hf' : ∀ (j : J) (k : K _⦋0⦌) (e : (nerve (Over j)) _⦋1⦌),
      (D.obj j).IsInvertibleEdge ((f j).app _ (K.σ 0 k, e))) : K ⟶ markedLimit D where
  app n := ↾fun k => ⟨{ app j := yonedaEquiv.symm k ▷ nerve (Over j) ≫ f j
                        naturality i j g := by
                          change _ ◁ nerveMap (Over.map g) ≫ yonedaEquiv.symm k ▷ _ ≫ f j =
                            (_ ≫ f i) ≫ D.map g
                          rw [Category.assoc, hf, whisker_exchange_assoc] }, fun j x e => by
    refine JoyalHorn.nonempty_invStruct_of_edge_eq ?_ (hf' j ((yonedaEquiv.symm k).app _ x) e)
    refine congrArg (fun a => (f j).app _ (a, e)) ((NatTrans.naturality_apply (yonedaEquiv.symm k)
      (SimplexCategory.σ 0).op x).symm.trans (congrArg ((yonedaEquiv.symm k).app _) ?_))
    exact congrArg (fun g => (SSet.stdSimplex.obj n.unop).map g x)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))⟩
  naturality n m θ := by
    ext k
    refine Subtype.ext (NatTrans.ext (funext fun j => ?_))
    change yonedaEquiv.symm (K.map θ k) ▷ nerve (Over j) ≫ f j =
      SSet.stdSimplex.map θ.unop ▷ nerve (Over j) ≫ yonedaEquiv.symm k ▷ nerve (Over j) ≫ f j
    rw [← comp_whiskerRight_assoc, yonedaEquiv_symm_naturality_left, Quiver.Hom.op_unop]

section AtPoint

variable {I : Type u} [SmallCategory I] {E : I ⥤ SSet.{u}}

variable (E) in
/-- The value of a point of the homotopy limit on a chain of objects over `x`. -/
def atPoint (x : I) : nerve (Over x) ⊗ homotopyLimit E ⟶ E.obj x :=
  MonoidalClosed.uncurry (incl E ≫ proj E x)

/-- The values of a map to the homotopy limit. -/
theorem whiskerLeft_atPoint {K : SSet.{u}} (f : K ⟶ homotopyLimit E) (x : I) :
    nerve (Over x) ◁ f ≫ atPoint E x = MonoidalClosed.uncurry ((f ≫ incl E) ≫ proj E x) := by
  rw [Category.assoc, MonoidalClosed.uncurry_natural_left]
  rfl

/-- Two maps to the homotopy limit are equal if their values are. -/
theorem hom_ext_atPoint {K : SSet.{u}} {f g : K ⟶ homotopyLimit E}
    (h : ∀ x, nerve (Over x) ◁ f ≫ atPoint E x = nerve (Over x) ◁ g ≫ atPoint E x) : f = g := by
  refine (cancel_mono (incl E)).1 (end_.hom_ext fun x => MonoidalClosed.uncurry_injective ?_)
  exact (whiskerLeft_atPoint f x).symm.trans ((h x).trans (whiskerLeft_atPoint g x))

/-- The values of the map of homotopy limits of a natural transformation. -/
theorem whiskerLeft_map_atPoint {E' : I ⥤ SSet.{u}} (t : E ⟶ E') (x : I) :
    nerve (Over x) ◁ map t ≫ atPoint E' x = atPoint E x ≫ t.app x := by
  rw [whiskerLeft_atPoint, map_incl, Category.assoc, endMap_proj, ← Category.assoc,
    MonoidalClosed.uncurry_natural_right]
  rfl

/-- A point of the homotopy limit sends every arrow to an equivalence. -/
theorem isInvertibleEdge_atPoint (x : I) (e : (nerve (Over x)) _⦋1⦌)
    (k : (homotopyLimit E) _⦋0⦌) :
    (E.obj x).IsInvertibleEdge ((atPoint E x).app _ (e, (homotopyLimit E).σ 0 k)) := by
  refine (nonempty_invStruct_bkComponent_iff (incl E) k x e).1 ?_
  have h := k.2 (𝟙 _) x e
  rwa [op_id, Functor.map_id_apply] at h

end AtPoint

variable (D) in
/-- The map to the homotopy limit, in the end. -/
theorem toHomotopyLimit_incl : toHomotopyLimit D ≫ incl (lowered J ⋙ D) =
    toEnd (family (value D) value_naturality) :=
  Subcomplex.lift_ι _ _

/-- The values of the point of the homotopy limit that belongs to a point of the limit. -/
theorem whiskerLeft_toHomotopyLimit_atPoint (x : ULiftHom.{u + 1} J) :
    nerve (Over x) ◁ toHomotopyLimit D ≫ atPoint (lowered J ⋙ D) x = value D x := by
  rw [whiskerLeft_atPoint, toHomotopyLimit_incl, toEnd_proj, MonoidalClosed.uncurry_curry,
    component_family]

/-- The value of the point of the homotopy limit that belongs to a point of the limit. -/
theorem atPoint_toHomotopyLimit (x : ULiftHom.{u + 1} J) {n : SimplexCategoryᵒᵖ}
    (c : (nerve (Over x)).obj n) (α : (markedLimit D).obj n) :
    (atPoint (lowered J ⋙ D) x).app n (c, (toHomotopyLimit D).app n α) =
      (value D x).app n (c, α) := by
  rw [← whiskerLeft_toHomotopyLimit_atPoint]
  rfl

variable (D) in
/-- The map from the homotopy limit in the form of an end to the limit of the same diagram. -/
def ofHomotopyLimit : homotopyLimit (lowered J ⋙ D) ⟶ markedLimit D :=
  toMarked (fun j => lift (snd _ _ ≫ raiseChain ((raised J).obj j)) (fst _ _) ≫
      atPoint (lowered J ⋙ D) ((raised J).obj j))
    (fun {i j} g => by
      ext n ⟨k, c⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (uncurry_proj_naturality (incl (lowered J ⋙ D)) ((raised J).map g)) n) _)
    fun j k e => isInvertibleEdge_atPoint ((raised J).obj j) ((raiseChain _).app _ e) k

variable (D) in
/-- **The two forms of the limit** of a diagram of infinity-categories are isomorphic. -/
def markedLimitIso : markedLimit D ≅ homotopyLimit (lowered J ⋙ D) where
  hom := toHomotopyLimit D
  inv := ofHomotopyLimit D
  hom_inv_id := by
    ext n α
    refine Subtype.ext (NatTrans.ext (funext fun j => ?_))
    ext m ⟨s, c⟩
    obtain ⟨s, rfl⟩ := stdSimplex.objEquiv.symm.surjective s
    let x := (raised J).obj j
    change (atPoint (lowered J ⋙ D) x).app m ((raiseChain x).app m c,
      (homotopyLimit (lowered J ⋙ D)).map s.op ((toHomotopyLimit D).app n α)) = _
    rw [← NatTrans.naturality_apply]
    refine (atPoint_toHomotopyLimit x _ _).trans ?_
    exact congrArg (fun s => (atObj (n := n.unop) α j).app m (s, c))
      (stdSimplex.objEquiv.injective (Category.id_comp s))
  inv_hom_id := hom_ext_atPoint fun x => by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_toHomotopyLimit_atPoint,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
    ext n ⟨c, σ⟩
    change (atPoint (lowered J ⋙ D) x).app n
      (c, (homotopyLimit (lowered J ⋙ D)).map (𝟙 n.unop).op σ) = _
    rw [op_id, Functor.map_id_apply]
    rfl

/-- The projections of the limit are the evaluations of the homotopy limit. -/
theorem markedLimitIso_hom_eval (j : J) :
    (markedLimitIso D).hom ≫ eval (lowered J ⋙ D) ((raised J).obj j) = markedLimit.π D j := by
  ext n α
  exact atPoint_toHomotopyLimit ((raised J).obj j) _ α

instance : trivialFibrations.{u}.RespectsIso :=
  inferInstanceAs (MorphismProperty.monomorphisms SSet.{u}).rlp.RespectsIso

/-- **The projection at an initial object is a trivial fibration.** -/
theorem trivialFibrations_π (hD : ∀ j, Quasicategory (D.obj j)) {i : J} (hi : IsInitial i) :
    trivialFibrations (markedLimit.π D i) := by
  rw [← markedLimitIso_hom_eval]
  have hi' : IsInitial ((raised J).obj i) := IsInitial.ofUniqueHom
    (fun x => (raised J).map (hi.to ((lowered J).obj x)))
    fun x m => ULift.ext _ _ (hi.hom_ext _ _)
  exact MorphismProperty.RespectsIso.precomp _ (markedLimitIso D).hom _
    (trivialFibrations_eval (fun j => hD ((lowered J).obj j)) hi')

/-- **The limit of contractible Kan complexes** is a contractible Kan complex. -/
theorem trivialFibrations_toUnit_markedLimit (hD : ∀ j, trivialFibrations (toUnit (D.obj j))) :
    trivialFibrations (toUnit (markedLimit D)) := by
  rw [toUnit_unique (toUnit (markedLimit D)) ((markedLimitIso D).hom ≫ toUnit _)]
  exact MorphismProperty.RespectsIso.precomp _ (markedLimitIso D).hom _
    (trivialFibrations_toUnit fun j => hD ((lowered J).obj j))

/-- The limit of contractible Kan complexes has a vertex. -/
theorem nonempty_vertex_markedLimit (hD : ∀ j, trivialFibrations (toUnit (D.obj j))) :
    Nonempty ((markedLimit D) _⦋0⦌) :=
  let ⟨x⟩ := nonempty_vertex (D := lowered J ⋙ D) fun j => hD ((lowered J).obj j)
  ⟨(markedLimitIso D).inv.app _ x⟩

/-- The map of limits that a natural transformation gives. -/
def markedMap (t : D ⟶ D') : markedLimit D ⟶ markedLimit D' where
  app n := ↾fun α => ⟨α.1 ≫ t, fun j x e =>
    LocalizationExistence.isInvertibleEdge_app (t.app j) (α.2 j x e)⟩

/-- The map of limits commutes with the projections. -/
theorem markedMap_π (t : D ⟶ D') (j : J) :
    markedMap t ≫ markedLimit.π D' j = markedLimit.π D j ≫ t.app j := rfl

/-- The map of limits is the map of homotopy limits. -/
theorem markedMap_markedLimitIso_hom (t : D ⟶ D') :
    markedMap t ≫ (markedLimitIso D').hom =
      (markedLimitIso D).hom ≫ map (Functor.whiskerLeft (lowered J) t) := by
  refine hom_ext_atPoint fun x => ?_
  have h : nerve (Over x) ◁ markedMap t ≫ value D' x =
      value D x ≫ (Functor.whiskerLeft (lowered J) t).app x := rfl
  rw [← whiskerLeft_toHomotopyLimit_atPoint, ← whiskerLeft_toHomotopyLimit_atPoint] at h
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, whiskerLeft_map_atPoint]
  exact h.trans (Category.assoc _ _ _)

/-- **Limits preserve trivial fibrations** of diagrams of quasicategories. -/
theorem trivialFibrations_markedMap (t : D ⟶ D') (hD' : ∀ j, Quasicategory (D'.obj j))
    (ht : ∀ j, trivialFibrations (t.app j)) : trivialFibrations (markedMap t) := by
  have h := MorphismProperty.RespectsIso.precomp _ (markedLimitIso D).hom _
    (trivialFibrations_map (Functor.whiskerLeft (lowered J) t)
      (fun j => hD' ((lowered J).obj j)) fun j => ht ((lowered J).obj j))
  rw [← markedMap_markedLimitIso_hom] at h
  exact (trivialFibrations.cancel_right_of_respectsIso _ (markedLimitIso D').hom).1 h

end ComplementaryLemmas.HomotopyLimit

end
