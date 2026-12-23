import Canon.Bridge.Proofs.InfinityCat.Directions.Sections
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceCalculus
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FunctorHomotopy
import Mathlib.CategoryTheory.Functor.Currying

/-!
# Sections over a corepresentable diagram of sets

Pushing a simplex of the value at `c` along the arrows out of `c` gives a section over the
corepresentable diagram at `c`, naturally in `c`; evaluation at the identity is a left inverse of
this map, and an inverse up to the homotopy which pushes the values of a section along the arrows
from `c`.  So the sections over a corepresentable diagram are the value there.

## Main results

* `Canon.evalAt`: evaluation of sections at an element.
* `Canon.pushSection`: the sections given by the simplices of a value.
* `Canon.isCategoricalEquivalence_pushSection`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.RelativeNerve

variable {I : Type} [SmallCategory I] {G : I ⥤ SSet.{u}}

/-- A simplex of the relative nerve pushed along a transformation of its chain. -/
def pushBase {m : ℕ} (t : Simplex G m) {b : ComposableArrows I m} (α : t.base ⟶ b) :
    Simplex G m where
  base := b
  fibre j := (G.map (α.app j)).app _ (t.fibre j)
  compat i j h := by
    refine Eq.trans ?_ (NatTrans.naturality_apply (G.map (α.app j)) (initialIncl h).op _)
    refine Eq.trans ?_ (congrArg ((G.map (α.app j)).app _) (t.compat i j h))
    have e := congrArg (fun g ↦ (G.map g).app (op ⦋(i : ℕ)⦌) (t.fibre i))
      (α.naturality (homOfLE h))
    simp only [G.map_comp] at e
    exact e.symm

/-- Pushing commutes with restriction. -/
theorem pull_pushBase {a b : SimplexCategory} (g : a ⟶ b) (t : Simplex G b.len)
    {c : ComposableArrows I b.len} (α : t.base ⟶ c) :
    (pushBase t α).pull g =
      pushBase (t.pull g) (Functor.whiskerLeft g.toOrderHom.monotone.functor α) :=
  Simplex.ext rfl (heq_of_eq (funext fun j ↦
    (NatTrans.naturality_apply (G.map _) (initialRestrict g j).op _).symm))

/-- The pushed simplex only depends on the simplex and the components of the transformation. -/
theorem pushBase_congr {m : ℕ} {t t' : Simplex G m} {b b' : ComposableArrows I m}
    {α : t.base ⟶ b} {α' : t'.base ⟶ b'} (hb : b = b') (ht : t = t')
    (h : ∀ j, α.app j ≍ α'.app j) : pushBase t α = pushBase t' α' := by
  subst hb ht
  obtain rfl : α = α' := NatTrans.ext (funext fun j ↦ eq_of_heq (h j))
  rfl

/-- The components of a transformation do not change along an equality of chains. -/
theorem eqToHom_comp_app_heq {m : ℕ} {b b' b'' : ComposableArrows I m} (h : b = b') (α : b' ⟶ b'')
    (j : Fin (m + 1)) : (eqToHom h ≫ α).app j ≍ α.app j := by
  subst h
  exact heq_of_eq (congrArg (fun β ↦ NatTrans.app β j) (Category.id_comp α))

/-- A chain of one vertex restricts to constant chains. -/
theorem comp_eq_const (t : ComposableArrows I 0) {m : ℕ} (φ : Fin m ⥤ Fin 1) :
    φ ⋙ t = (Functor.const _).obj (t.obj 0) :=
  have : Subsingleton (Fin (0 + 1)) := Fin.subsingleton_one
  CategoryTheory.Functor.ext (fun a ↦ congrArg t.obj (Subsingleton.elim _ _)) fun a b f ↦ by
    rw [Functor.comp_map, Functor.const_obj_map, Subsingleton.elim (φ.map f)
      (eqToHom (Subsingleton.elim (φ.obj a) (φ.obj b))), eqToHom_map]
    simp

theorem pushBase_id {m : ℕ} (t : Simplex G m) : pushBase t (𝟙 t.base) = t := by
  refine Simplex.ext rfl (heq_of_eq (funext fun j ↦ ?_))
  show (G.map (𝟙 _)).app _ (t.fibre j) = _
  rw [CategoryTheory.Functor.map_id]
  rfl

end Canon.RelativeNerve

namespace Canon

open RelativeNerve

variable {I : Type} [SmallCategory I] {G : I ⥤ SSet.{u}} {X Y : I ⥤ Type u} {c c' : I}

/-- The diagram of sets corepresented by `c`. -/
abbrev reprAt (c : I) : I ⥤ Type u :=
  coyoneda.obj (op c) ⋙ uliftFunctor.{u, 0}

/-- The identity, as an element of the corepresented diagram. -/
abbrev idElement (c : I) : (reprAt.{u} c).obj c :=
  ULift.up (𝟙 c)

/-- An element, as a degenerate simplex of the relative nerve of discrete simplicial sets. -/
abbrev elementSimplex (x : X.obj c) (m : SimplexCategoryᵒᵖ) :
    (relativeNerve (discrete X)).obj m :=
  (fibreIncl (discrete X) c).app m x

/-- The evaluation of sections at an element of the diagram of sets. -/
noncomputable def evalAt (X : I ⥤ Type u) (x : X.obj c) :
    (sections G).obj (op X) ⟶ G.obj c where
  app m := ↾fun Φ ↦ toFibre (Φ.hom.app m (elementSimplex x m, idSimplex m)) (Φ.base_eq _ _)
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun Φ ↦ by
    have e : (((sections G).obj (op X)).map g Φ).hom.app m' (elementSimplex x m', idSimplex m') =
        (Φ.hom.app m (elementSimplex x m, idSimplex m)).pull g.unop := by
      refine Eq.trans ?_ (NatTrans.naturality_apply Φ.hom g
        ((elementSimplex x m, idSimplex m) :
          (relativeNerve (discrete X) ⊗ SSet.stdSimplex.obj m.unop).obj m))
      refine congrArg (Φ.hom.app m') (Prod.ext ?_ (SSet.stdSimplex.objEquiv.injective ?_))
      · exact NatTrans.naturality_apply (fibreIncl (discrete X) c) g x
      · ext i
        rfl
    exact (toFibre_congr e ((((sections G).obj (op X)).map g Φ).base_eq m' _)
      ((congrArg Simplex.base e).symm.trans
        ((((sections G).obj (op X)).map g Φ).base_eq m' _))).trans
      (toFibre_pull g.unop _ (Φ.base_eq m _) _)

theorem sections_map_evalAt (α : X ⟶ Y) (x : X.obj c) :
    (sections G).map α.op ≫ evalAt X x = evalAt Y (α.app c x) :=
  rfl

/-- The arrows from `c` under the chain of a simplex of the corepresented diagram. -/
def arrows {m : ℕ} (s : Simplex (discrete (reprAt.{u} c)) m) :
    (Functor.const (Fin (m + 1))).obj c ⟶ s.base where
  app j := (s.fibre j).down
  naturality i j g := by
    refine (Category.id_comp _).trans ?_
    exact (congrArg ULift.down (s.compat i j (leOfHom g))).symm

/-- The family of the simplices of a value pushed along the arrows. -/
noncomputable def pushFamily (G : I ⥤ SSet.{u}) (c : I) :
    relativeNerve (discrete (reprAt.{u} c)) ⊗ G.obj c ⟶ relativeNerve G where
  app l := ↾fun z ↦ pushBase ((fibreIncl G c).app l z.2) (arrows z.1)
  naturality l l' g := ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine Eq.trans ?_ (pull_pushBase g.unop _ _).symm
    exact pushBase_congr rfl (NatTrans.naturality_apply (fibreIncl G c) g z.2) fun _ ↦ HEq.rfl

theorem cocartesian_pushFamily (v : (G.obj c) _⦋0⦌)
    (e : (relativeNerve (discrete (reprAt.{u} c))) _⦋1⦌) :
    IsCocartesianEdge ((pushFamily G c).app _ (e, (G.obj c).σ 0 v)) := by
  refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_
    (SSet.isEquivalenceEdge_mk'_app (SSet.isEquivalenceEdge_σ v) (G.map ((arrows e).app 1)))
  exact congrArg ((G.map _).app _) ((G.obj c).map_id_apply _ _).symm

/-- The sections over the corepresented diagram given by the simplices of a value. -/
noncomputable def pushSection (G : I ⥤ SSet.{u}) (c : I) :
    G.obj c ⟶ (sections G).obj (op (reprAt c)) :=
  ofFamily (pushFamily G c) (fun _ _ ↦ rfl) fun v e _ ↦ cocartesian_pushFamily v e

/-- The family of the sections given by simplices. -/
theorem familyHom_pushSection (G : I ⥤ SSet.{u}) (c : I) :
    familyHom (pushSection G c) = pushFamily G c :=
  familyHom_ofFamily (pushFamily G c) _ _

/-- The sections given by simplices are natural in the object. -/
theorem map_pushSection (f : c ⟶ c') :
    G.map f ≫ pushSection G c' = pushSection G c ≫ (sections G).map
      (Functor.whiskerRight (coyoneda.map f.op) uliftFunctor.{u, 0}).op := by
  let α : discrete (reprAt.{u} c') ⟶ discrete (reprAt.{u} c) :=
    Functor.whiskerRight (Functor.whiskerRight (coyoneda.map f.op) uliftFunctor.{u, 0}) _
  have h₁ : familyHom (G.map f ≫ pushSection G c') =
      relativeNerve (discrete (reprAt.{u} c')) ◁ G.map f ≫ pushFamily G c' :=
    (familyHom_comp (G.map f) (pushSection G c')).trans
      (congrArg (_ ◁ G.map f ≫ ·) (familyHom_pushSection G c'))
  have h₂ : familyHom (pushSection G c ≫ RelativeNerve.precomp α) =
      mapNat α ▷ G.obj c ≫ pushFamily G c :=
    (familyHom_comp_precomp α (pushSection G c)).trans
      (congrArg (mapNat α ▷ G.obj c ≫ ·) (familyHom_pushSection G c))
  have h : relativeNerve (discrete (reprAt.{u} c')) ◁ G.map f ≫ pushFamily G c' =
      mapNat α ▷ G.obj c ≫ pushFamily G c := by
    refine SSet.hom_ext fun l ↦ ?_
    ext ⟨s, b⟩
    refine Simplex.ext rfl (heq_of_eq (funext fun j ↦ ?_))
    show (G.map (s.fibre j).down).app _ ((G.obj c').map _ ((G.map f).app _ b)) =
      (G.map (f ≫ (s.fibre j).down)).app _ ((G.obj c).map _ b)
    rw [G.map_comp]
    exact congrArg ((G.map _).app _) (NatTrans.naturality_apply (G.map f) _ b).symm
  exact familyHom_injective (h₁.trans (h.trans h₂.symm))

/-- Evaluation at the identity is left inverse to the sections given by simplices. -/
theorem pushSection_evalAt (G : I ⥤ SSet.{u}) (c : I) :
    pushSection G c ≫ evalAt (reprAt c) (idElement c) = 𝟙 _ := by
  refine SSet.hom_ext fun ⟨m⟩ ↦ ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  ext x
  show (G.map (eqToHom (rfl : c = c))).app (op ⦋m⦌) ((G.map (𝟙 c)).app (op ⦋m⦌)
    ((G.obj c).map (initialSegment (Fin.last m)).op
      ((G.obj c).map (SSet.stdSimplex.objEquiv (idSimplex.{u} (op ⦋m⦌))).op x))) = x
  rw [eqToHom_refl, CategoryTheory.Functor.map_id]
  exact ((G.obj c).map_id_apply _ _).trans ((G.obj c).map_id_apply _ _)

/-! ### The homotopy -/

/-- The chain interpolating between `c` and the chain of a simplex of the corepresented diagram,
with its elements. -/
abbrev interpolation {m : ℕ} (s : Simplex (discrete (reprAt.{u} c)) m) :
    Fin 2 × Fin (m + 1) ⥤ I :=
  Functor.uncurry.obj (ComposableArrows.mk₁ (arrows s))

theorem interpolation_pull_obj {a b : SimplexCategory} (g : a ⟶ b)
    (s : Simplex (discrete (reprAt.{u} c)) b.len) (x : Fin 2) (j : Fin (a.len + 1)) :
    (interpolation (s.pull g)).obj (x, j) = (interpolation s).obj (x, g.toOrderHom j) := by
  fin_cases x <;> rfl

theorem interpolation_pull_map {a b : SimplexCategory} (g : a ⟶ b)
    (s : Simplex (discrete (reprAt.{u} c)) b.len) {p q : Fin 2 × Fin (a.len + 1)} (f : p ⟶ q) :
    (interpolation (s.pull g)).map f ≍ (interpolation s).map
      (Prod.mkHom f.1 (homOfLE (g.toOrderHom.monotone (leOfHom f.2))) :
        (p.1, g.toOrderHom p.2) ⟶ (q.1, g.toOrderHom q.2)) := by
  obtain ⟨x, i⟩ := p
  obtain ⟨y, j⟩ := q
  obtain ⟨f₁, f₂⟩ := f
  have hab := Fin.le_def.1 (leOfHom f₁)
  fin_cases x <;> fin_cases y <;> first | exact HEq.rfl | simp at hab

/-- The simplex of the corepresented diagram over the interpolation along a simplex of the
interval. -/
def bend {l : SimplexCategoryᵒᵖ} (s : Simplex (discrete (reprAt.{u} c)) l.unop.len)
    (ε : (Δ[1] : SSet.{u}).obj l) : Simplex (discrete (reprAt.{u} c)) l.unop.len where
  base := Functor.prod' (SSet.stdSimplex.asOrderHom ε).monotone.functor (𝟭 _) ⋙ interpolation s
  fibre j := ULift.up ((interpolation s).map
    ((Prod.mkHom (homOfLE (Fin.zero_le _)) (𝟙 j)) :
      ((0 : Fin 2), j) ⟶ (SSet.stdSimplex.asOrderHom ε j, j)))
  compat i j h := congrArg ULift.up (by
    have e : ((Prod.mkHom (homOfLE (Fin.zero_le _)) (𝟙 i)) :
          ((0 : Fin 2), i) ⟶ (SSet.stdSimplex.asOrderHom ε i, i)) ≫
        Prod.mkHom (homOfLE ((SSet.stdSimplex.asOrderHom ε).monotone h)) (homOfLE h) =
        (Prod.mkHom (𝟙 _) (homOfLE h) : ((0 : Fin 2), i) ⟶ (0, j)) ≫
          (Prod.mkHom (homOfLE (Fin.zero_le _)) (𝟙 j)) :=
      Prod.hom_ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    have e' : (interpolation s).map (Prod.mkHom (𝟙 _) (homOfLE h) : ((0 : Fin 2), i) ⟶ (0, j)) =
        𝟙 c := by
      simp [interpolation]
      exact Category.id_comp _
    refine ((interpolation s).map_comp _ _).symm.trans ((congrArg (interpolation s).map e).trans ?_)
    rw [(interpolation s).map_comp, e']
    exact Category.id_comp _)

/-- The arrows from the interpolation to the chain. -/
def unbend {l : SimplexCategoryᵒᵖ} (s : Simplex (discrete (reprAt.{u} c)) l.unop.len)
    (ε : (Δ[1] : SSet.{u}).obj l) : (bend s ε).base ⟶ s.base where
  app j := (interpolation s).map
    ((Prod.mkHom (homOfLE (Fin.le_last _)) (𝟙 j)) :
      (SSet.stdSimplex.asOrderHom ε j, j) ⟶ ((1 : Fin 2), j))
  naturality i j g := by
    have e' : (interpolation s).map (Prod.mkHom (𝟙 _) g : ((1 : Fin 2), i) ⟶ (1, j)) =
        s.base.map g := by
      simp [interpolation]
      exact Category.id_comp _
    rw [← e']
    show (interpolation s).map _ ≫ (interpolation s).map _ =
      (interpolation s).map _ ≫ (interpolation s).map _
    exact ((interpolation s).map_comp _ _).symm.trans ((congrArg (interpolation s).map
      (Prod.hom_ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))).trans
        ((interpolation s).map_comp _ _))

theorem bend_pull {l l' : SimplexCategoryᵒᵖ} (g : l ⟶ l')
    (s : Simplex (discrete (reprAt.{u} c)) l.unop.len) (ε : (Δ[1] : SSet.{u}).obj l) :
    bend (s.pull g.unop) ((Δ[1] : SSet.{u}).map g ε) = (bend s ε).pull g.unop := by
  have up : ∀ {a b : I} {f : c ⟶ a} {f' : c ⟶ b}, a = b → f ≍ f' →
      ULift.up.{u} f ≍ ULift.up.{u} f' := by
    rintro a _ f f' rfl e
    rw [eq_of_heq e]
  refine Simplex.ext (Functor.hext (fun j ↦ interpolation_pull_obj g.unop s _ j)
    fun i j f ↦ interpolation_pull_map g.unop s _) ?_
  refine Function.hfunext rfl fun j j' hj ↦ ?_
  cases hj
  exact up (interpolation_pull_obj g.unop s _ j) (interpolation_pull_map g.unop s _)

/-- The family pushing the values of a section along the arrows from `c`. -/
noncomputable def bendFamily (G : I ⥤ SSet.{u}) (c : I) :
    relativeNerve (discrete (reprAt.{u} c)) ⊗ ((sections G).obj (op (reprAt c)) ⊗ Δ[1]) ⟶
      relativeNerve G where
  app l := ↾fun z ↦ pushBase (z.2.1.hom.app l (bend z.1 z.2.2, idSimplex l))
    (eqToHom (z.2.1.base_eq _ _) ≫ unbend z.1 z.2.2)
  naturality l l' g := ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine Eq.trans ?_ (pull_pushBase g.unop _ _).symm
    refine pushBase_congr rfl ?_ fun j ↦ ?_
    · refine Eq.trans ?_ (NatTrans.naturality_apply z.2.1.hom g
        ((bend z.1 z.2.2, idSimplex l) :
          (relativeNerve (discrete (reprAt.{u} c)) ⊗ SSet.stdSimplex.obj l.unop).obj l))
      refine congrArg (z.2.1.hom.app l') (Prod.ext (bend_pull g _ _) ?_)
      refine SSet.stdSimplex.objEquiv.injective ?_
      ext i
      rfl
    · refine (eqToHom_comp_app_heq _ _ j).trans (HEq.trans ?_
        (eqToHom_comp_app_heq (z.2.1.base_eq l (bend z.1 z.2.2, idSimplex l)) (unbend z.1 z.2.2)
          (g.unop.toOrderHom j)).symm)
      exact interpolation_pull_map g.unop z.1 _

theorem cocartesian_bendFamily (v : ((sections G).obj (op (reprAt c))) _⦋0⦌)
    (e : (relativeNerve (discrete (reprAt.{u} c))) _⦋1⦌) (ε : (Δ[1] : SSet.{u}) _⦋1⦌) :
    IsCocartesianEdge ((bendFamily G c).app _ (e, ((((sections G).obj (op (reprAt c)))).σ 0 v,
      ε))) := by
  have h := v.cocartesian (idSimplex (op ⦋0⦌)) (bend e ε) (isCocartesianEdge_discrete _)
  refine SSet.isEquivalenceEdge_mk'_app ?_ (G.map _)
  have key : ∀ t : (SSet.stdSimplex.{u}.obj ⦋0⦌).obj (op ⦋1⦌),
      IsCocartesianEdge (v.hom.app _ (bend e ε, t)) := fun t ↦ by
    rw [show t = (SSet.stdSimplex.obj ⦋0⦌).map (SimplexCategory.σ 0).op (idSimplex (op ⦋0⦌)) from
      SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)]
    exact h
  exact key ((SSet.stdSimplex.map (SimplexCategory.σ 0)).app _ (idSimplex (op ⦋1⦌)))

/-- The homotopy between pushing the value at the identity and the sections. -/
noncomputable def bendMap (G : I ⥤ SSet.{u}) (c : I) :
    (sections G).obj (op (reprAt c)) ⊗ Δ[1] ⟶ (sections G).obj (op (reprAt c)) :=
  ofFamily (bendFamily G c) (fun _ _ ↦ rfl) fun b e _ ↦ cocartesian_bendFamily b.1 e _

theorem familyHom_bendMap (G : I ⥤ SSet.{u}) (c : I) :
    familyHom (bendMap G c) = bendFamily G c :=
  familyHom_ofFamily (bendFamily G c) _ _

theorem bend_zero {l : SimplexCategoryᵒᵖ} (s : Simplex (discrete (reprAt.{u} c)) l.unop.len) :
    bend s (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const l.unop ⦋1⦌ 0)) =
      elementSimplex (idElement.{u} c) l := by
  refine Simplex.ext (Functor.hext (fun j ↦ rfl) fun i j f ↦ heq_of_eq ?_)
    (heq_of_eq (funext fun j ↦ congrArg ULift.up ((interpolation s).map_id ((0 : Fin 2), j))))
  show (interpolation s).map (Prod.mkHom (𝟙 _) f : ((0 : Fin 2), i) ⟶ (0, j)) = 𝟙 c
  simp [interpolation]
  exact Category.id_comp _

theorem bendMap_start (G : I ⥤ SSet.{u}) (c : I) :
    SSet.ι₀ ≫ bendMap G c = evalAt (reprAt c) (idElement c) ≫ pushSection G c := by
  refine familyHom_injective ((familyHom_comp SSet.ι₀ (bendMap G c)).trans
    (Eq.trans ?_ (familyHom_comp (evalAt (reprAt c) (idElement c)) (pushSection G c)).symm))
  rw [familyHom_bendMap, familyHom_pushSection]
  refine SSet.hom_ext fun l ↦ ?_
  ext ⟨s, Φ⟩
  let ε : (Δ[1] : SSet.{u}).obj l :=
    ((SSet.ι₀ : (sections G).obj (op (reprAt c)) ⟶ _ ⊗ Δ[1]).app l Φ).2
  have hε : ε = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const l.unop ⦋1⦌ 0) :=
    SSet.stdSimplex.objEquiv.injective (by ext i; rfl)
  show pushBase (Φ.hom.app l (bend s ε, idSimplex l)) (eqToHom _ ≫ unbend s ε) =
    pushBase ((fibreIncl G c).app l ((evalAt (reprAt c) (idElement c)).app l Φ)) (arrows s)
  refine pushBase_congr rfl ?_ fun j ↦ ?_
  · refine (congrArg (fun w ↦ Φ.hom.app l (w, idSimplex l)) (hε ▸ bend_zero s)).trans ?_
    exact (fibreIncl_toFibre c _ (Φ.base_eq l (elementSimplex (idElement c) l, idSimplex l))).symm
  · refine (eqToHom_comp_app_heq _ (unbend s ε) j).trans ?_
    rw [hε]
    refine heq_of_eq ?_
    show (interpolation s).map (Prod.mkHom (homOfLE (Fin.zero_le _)) (𝟙 j) :
      ((0 : Fin 2), j) ⟶ (1, j)) = (s.fibre j).down
    simp [interpolation, arrows]
    exact Category.comp_id _

theorem bend_one {l : SimplexCategoryᵒᵖ} (s : Simplex (discrete (reprAt.{u} c)) l.unop.len) :
    bend s (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const l.unop ⦋1⦌ 1)) = s := by
  refine Simplex.ext (Functor.hext (fun j ↦ rfl) fun i j f ↦ heq_of_eq ?_) (heq_of_eq
    (funext fun j ↦ ULift.ext _ _ ?_))
  · show (interpolation s).map (Prod.mkHom (𝟙 _) f : ((1 : Fin 2), i) ⟶ (1, j)) = s.base.map f
    simp [interpolation]
    exact Category.id_comp _
  · show (interpolation s).map (Prod.mkHom (homOfLE (Fin.zero_le _)) (𝟙 j) :
      ((0 : Fin 2), j) ⟶ (1, j)) = (s.fibre j).down
    simp [interpolation, arrows]
    exact Category.comp_id _

theorem bendMap_finish (G : I ⥤ SSet.{u}) (c : I) : SSet.ι₁ ≫ bendMap G c = 𝟙 _ := by
  refine familyHom_injective ((familyHom_comp SSet.ι₁ (bendMap G c)).trans ?_)
  rw [familyHom_bendMap]
  refine SSet.hom_ext fun l ↦ ?_
  ext ⟨s, Φ⟩
  refine (pushBase_congr (t' := Φ.hom.app l (s, idSimplex l)) (α' := 𝟙 _)
    (Φ.base_eq l (s, idSimplex l)).symm ?_ fun j ↦ ?_).trans (pushBase_id _)
  · exact congrArg (fun w ↦ Φ.hom.app l (w, idSimplex l)) (bend_one s)
  · refine (eqToHom_comp_app_heq _ _ j).trans ?_
    show (interpolation s).map _ ≍ 𝟙 _
    exact (heq_of_eq ((interpolation s).map_id ((1 : Fin 2), j))).trans
      (congr_arg_heq (fun x : I ↦ 𝟙 x) (congrArg (fun b : ComposableArrows I l.unop.len ↦ b.obj j)
        (Φ.base_eq l (s, idSimplex l)).symm))

/-- An edge is an equivalence if its simplex is one. -/
private theorem isEquivalenceEdge_of_mk' {X : SSet.{u}} {x y : X _⦋0⦌} {e : SSet.Edge x y}
    (h : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' e.edge)) : SSet.IsEquivalenceEdge_o e :=
  SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' e.edge) rfl h

variable (hG : ∀ c, SSet.Quasicategory (G.obj c))

include hG

/-- Evaluation followed by pushing is equivalent to the identity. -/
theorem areEquivalentMaps_evalAt_pushSection (c : I) :
    SSet.AreEquivalentMaps (evalAt (reprAt c) (idElement c) ≫ pushSection G c) (𝟙 _) := by
  have := quasicategory_functorSpace (F := discrete (reprAt.{u} c)) hG
  have := quasicategory_relativeNerve G hG
  let H : SSet.Homotopy (evalAt (reprAt c) (idElement c) ≫ pushSection G c) (𝟙 _) :=
    SSet.Homotopy.ofCylinder (bendMap G c) (bendMap_start G c) (bendMap_finish G c)
  refine SSet.AreEquivalentMaps.of_homotopy H fun x ↦ ?_
  refine isEquivalenceEdge_of_mk' (isEquivalenceEdge_functorSpace hG _ fun k ↦ ?_)
  refine isEquivalenceEdge_of_mk'
    ((isEquivalenceEdge_iff_isCocartesianEdge
      (c := (show Simplex (discrete (reprAt.{u} c)) 0 from k).base.obj 0) _ ?_).2 ?_)
  rotate_left
  · refine Eq.mp (congrArg IsCocartesianEdge ?_)
      (cocartesian_bendFamily x ((relativeNerve _).σ 0 k)
        (SSet.stdSimplex.objMk₁ 1))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (familyHom_bendMap G c) (op ⦋1⦌)) _).symm
  · exact (((bendMap G c).app _ _).base_eq _ _).trans (comp_eq_const _ _)

/-- The sections over a corepresented diagram are the value at the object. -/
theorem isCategoricalEquivalence_pushSection (c : I) :
    SSet.IsCategoricalEquivalence_o (pushSection G c) := by
  have := hG c
  have := quasicategory_functorSpace (F := discrete (reprAt.{u} c)) hG
  have : SSet.Quasicategory ((sections G).obj (op (reprAt.{u} c))) :=
    quasicategory_functorSpace hG
  exact SSet.isCategoricalEquivalence_of_areEquivalentMaps (evalAt (reprAt c) (idElement c))
    (SSet.AreEquivalentMaps.of_eq (pushSection_evalAt G c))
    (areEquivalentMaps_evalAt_pushSection hG c)

end Canon
