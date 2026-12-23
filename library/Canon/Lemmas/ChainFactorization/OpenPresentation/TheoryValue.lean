/-
An open theory is recovered from the values of its extended Calabi–Yau category.
-/
import Canon.ChainFactorization.TCFT.ExtendedCategory
import Canon.Lemmas.ChainFactorization.OpenPresentation.CalabiYauModule
import Canon.Lemmas.ChainFactorization.OpenPresentation.Generation

/-!
# The values of the category of an open theory

For the extended Calabi–Yau category of an open theory the value of a chain of cells is the action
of that chain on the theory, once the objects are identified with the objects of their sequences
of intervals: both agree on permutations and on discs beside intervals, which generate.

## Main definitions

* `ChainFactorization.theoryValueMap`: the component at an object of the map from the values.

## Main results

* `theoryValueMap_valueChains`, `theoryValueMap_unionMap`: it respects chains and comparisons.
* `theoryValueMap_naturality`, `isHomologyIso_theoryValueMap`: it is a natural quasi-isomorphism.
-/

universe u

noncomputable section

namespace ChainFactorization

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory TheoryCalabiYau
open scoped TensorProduct
open CellList (glueChain)

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- The object of the intervals of a boundary object is that boundary object. -/
def fromIntervals {α : OpenClosedBoundary L} (hα : α.numClosed = 0) :
    BoundaryIso (openBoundary (openIntervals α)) α where
  closed := finCongr hα.symm
  intervals := finCongr (length_openIntervals α)
  src_eq o := by simp [openBoundary, openIntervals]; rfl
  tgt_eq o := by simp [openBoundary, openIntervals]; rfl

variable (Φ : OpenTCFT K d L)

/-- The value at an object is mapped to that of the theory by the strips of its intervals. -/
def theoryValueMap (X : Open K d L) :
    ((extendedCategory K d L).obj Φ).obj (openIntervals X.obj.boundary) →ₗ[K] Φ.obj.obj X :=
  Φ.obj.act (relabelHom (X := openObject _) (fromIntervals X.property))

/-- Between objects of sequences the values are the action of the theory. -/
theorem valueChains_openBoundary {a b : List (L × L)}
    (c : SurfaceChains K d (openBoundary a) (openBoundary b))
    (y : ((extendedCategory K d L).obj Φ).obj a) :
    valueChains ((extendedCategory K d L).obj Φ) rfl rfl c
        (((extendedCategory K d L).obj Φ).perm
          (IntervalPerm.ofEq (openIntervals_openBoundary a).symm) y) =
      ((extendedCategory K d L).obj Φ).perm
        (IntervalPerm.ofEq (openIntervals_openBoundary b).symm)
        (Φ.obj.act (a := openObject a) (a' := openObject b) (ObjectProperty.homMk c) y) := by
  revert y
  set Ψ := (extendedCategory K d L).obj Φ with hΨ
  refine openChains_induction (P := fun a b c => ∀ y : Ψ.obj a,
    valueChains Ψ rfl rfl c (Ψ.perm (IntervalPerm.ofEq (openIntervals_openBoundary a).symm) y) =
      Ψ.perm (IntervalPerm.ofEq (openIntervals_openBoundary b).symm)
        (Φ.obj.act (a := openObject a) (a' := openObject b) (ObjectProperty.homMk c) y))
    ?_ ?_ ?_ ?_ ?_ ?_ c
  · intro a b y
    rw [show (ObjectProperty.homMk (0 : SurfaceChains K d (openBoundary a) (openBoundary b)) :
        (openObject a : Open K d L) ⟶ openObject b) = 0 from rfl]
    simp only [map_zero, LinearMap.zero_apply]
    exact (map_zero _).symm
  · intro a b x x' hx hx' y
    rw [show (ObjectProperty.homMk (x + x') : (openObject a : Open K d L) ⟶ openObject b) =
      ObjectProperty.homMk x + ObjectProperty.homMk x' from rfl]
    simp only [map_add, LinearMap.add_apply, hx, hx']
    exact (map_add _ _ _).symm
  · intro a b k x hx y
    rw [show (ObjectProperty.homMk (k • x) : (openObject a : Open K d L) ⟶ openObject b) =
      k • ObjectProperty.homMk x from rfl]
    simp only [map_smul, LinearMap.smul_apply, hx]
    exact (map_smul _ _ _).symm
  · intro a b c l r hl hr hxl hxr y
    refine Eq.trans ?_ (congrArg (fun φ => Ψ.perm _ (Φ.obj.act φ y))
      (InducedCategory.hom_ext (glueChain_chainClass hl hr)))
    refine (LinearMap.congr_fun (valueChains_glueSum Ψ rfl rfl rfl hl hr) _).trans ?_
    refine (congrArg (r.value (discValues Ψ))
      ((LinearMap.congr_fun (valueChains_chainClass Ψ rfl rfl hl) _).symm.trans (hxl y))).trans ?_
    exact ((LinearMap.congr_fun (valueChains_chainClass Ψ rfl rfl hr) _).symm.trans
      (hxr _)).trans (congrArg _ (Φ.obj.act_comp _ _ _).symm)
  · intro a b σ y
    exact valueChains_boundaryIso Ψ σ y
  · intro a g y
    refine (valueChains_cellBeside Ψ g a y).trans ?_
    refine (congrArg (g.weight • ·) ((Ψ.perm _).map_smul (g.weight : K) _)).trans ?_
    rw [← Int.cast_smul_eq_zsmul K, smul_smul, ← Int.cast_mul,
      show g.weight * g.weight = 1 by cases g <;> simp [Disc.weight], Int.cast_one, one_smul]
    rfl

/-- The map from the values respects chains. -/
theorem theoryValueMap_valueChains {X Y : Open K d L} (φ : X ⟶ Y)
    (y : ((extendedCategory K d L).obj Φ).obj (openIntervals X.obj.boundary)) :
    theoryValueMap Φ Y (valueChains _ X.property Y.property φ.hom y) =
      Φ.obj.act φ (theoryValueMap Φ X y) := by
  let Ψ := (extendedCategory K d L).obj Φ
  let α := X.obj.boundary
  let β := Y.obj.boundary
  let eX := fromIntervals (α := α) X.property
  let eY := fromIntervals (α := β) Y.property
  have hX : ∀ z, Ψ.perm eX.intervalPerm
      (Ψ.perm (IntervalPerm.ofEq (openIntervals_openBoundary (openIntervals α)).symm) z) = z :=
    fun z => (Ψ.perm_trans _ _ z).symm.trans ((congrArg (fun σ => Ψ.perm σ z)
      (IntervalPerm.ext_val (τ := IntervalPerm.refl _) fun _ => rfl)).trans (Ψ.perm_refl _ z))
  have hY : ∀ z, Ψ.perm eY.intervalPerm
      (Ψ.perm (IntervalPerm.ofEq (openIntervals_openBoundary (openIntervals β)).symm) z) = z :=
    fun z => (Ψ.perm_trans _ _ z).symm.trans ((congrArg (fun σ => Ψ.perm σ z)
      (IntervalPerm.ext_val (τ := IntervalPerm.refl _) fun _ => rfl)).trans (Ψ.perm_refl _ z))
  let c := glueChain K d _ _ _ (surfaceRelabel K d eX)
    (glueChain K d _ _ _ φ.hom (surfaceRelabel K d eY.symm))
  have hL : Ψ.perm eY.intervalPerm (valueChains Ψ rfl rfl c
      (Ψ.perm (IntervalPerm.ofEq (openIntervals_openBoundary (openIntervals α)).symm) y)) =
        valueChains Ψ X.property Y.property φ.hom y := by
    refine (congrArg (Ψ.perm eY.intervalPerm)
      ((valueChains_glueChain Ψ rfl X.property rfl _ _ _).trans
        ((valueChains_glueChain Ψ X.property Y.property rfl _ _ _).trans
          ((valueChains_relabelling Ψ Y.property rfl eY.symm _).trans
            (congrArg (fun z => Ψ.perm eY.symm.intervalPerm (valueChains Ψ X.property Y.property
              φ.hom z)) ((valueChains_relabelling Ψ rfl X.property eX _).trans (hX y))))))).trans ?_
    rw [← Ψ.perm_trans, ← BoundaryIso.intervalPerm_trans, BoundaryIso.symm_trans_self,
      BoundaryIso.intervalPerm_refl, Ψ.perm_refl]
  have key := (hL.symm.trans (congrArg (Ψ.perm eY.intervalPerm)
    (valueChains_openBoundary Φ c y))).trans (hY _)
  refine (congrArg (theoryValueMap Φ Y) key).trans ?_
  refine ((Φ.obj.act_comp _ _ y).symm.trans ?_).trans (Φ.obj.act_comp _ _ y)
  refine congrArg (fun ψ => Φ.obj.act ψ y) (InducedCategory.hom_ext ?_)
  show glueChain K d _ _ _ (glueChain K d _ _ _ (surfaceRelabel K d eX)
    (glueChain K d _ _ _ φ.hom (surfaceRelabel K d eY.symm))) (surfaceRelabel K d eY) =
      glueChain K d _ _ _ (surfaceRelabel K d eX) φ.hom
  rw [glueChain_assoc, glueChain_assoc, glueChain_surfaceRelabel,
    BoundaryIso.symm_trans_self, surfaceRelabel_refl, glueChain_id]

/-- The map from the values respects comparisons. -/
theorem theoryValueMap_unionMap (X Y : Open K d L)
    (x : ((extendedCategory K d L).obj Φ).obj (openIntervals X.obj.boundary))
    (y : ((extendedCategory K d L).obj Φ).obj (openIntervals Y.obj.boundary)) :
    theoryValueMap Φ (tensorObj X Y)
        (unionMap ((extendedCategory K d L).obj Φ) X.obj.boundary Y.obj.boundary (x ⊗ₜ y)) =
      Φ.obj.μ X Y (theoryValueMap Φ X x ⊗ₜ theoryValueMap Φ Y y) := by
  set eX := fromIntervals (α := X.obj.boundary) X.property
  set eY := fromIntervals (α := Y.obj.boundary) Y.property
  show Φ.obj.act _ (Φ.obj.act (permHom _) (Φ.obj.act (appendHom _ _) (Φ.obj.μ _ _ (x ⊗ₜ y)))) =
    Φ.obj.μ X Y (Φ.obj.act (relabelHom (X := openObject _) eX) x ⊗ₜ
      Φ.obj.act (relabelHom (X := openObject _) eY) y)
  refine Eq.trans ?_
    (μ_act_zero Φ.obj _ (closedDegZero_relabelHom (X := openObject _) eY).1 x y).symm
  rw [← Φ.obj.act_comp, ← Φ.obj.act_comp]
  refine congrArg (fun ψ => Φ.obj.act ψ _) (Eq.trans ?_
    (tensorHom_relabelHom (X := openObject _) (Y := openObject _) eX eY).symm)
  refine InducedCategory.hom_ext ((congrArg (glueChain K d _ _ _ _)
    (glueChain_surfaceRelabel _ _)).trans ((glueChain_surfaceRelabel _ _).trans ?_))
  refine congrArg _ (boundaryIso_ext rfl fun o => ?_)
  refine Eq.trans ?_ (BoundaryIso.union_intervals_val eX eY o).symm
  simp [eX, eY, fromIntervals, BoundaryIso.trans, appendIso, IntervalPerm.boundaryIso,
    IntervalPerm.ofEq]
  have hX := length_openIntervals X.obj.boundary
  show o.val = if o.val < (openIntervals X.obj.boundary).length then o.val else
    X.obj.boundary.numOpen + (o.val - (openIntervals X.obj.boundary).length)
  split_ifs <;> omega

/-- The map from the values is natural in the theory. -/
theorem theoryValueMap_naturality {Φ Ψ : OpenTCFT K d L} (φ : Φ ⟶ Ψ) (X : Open K d L)
    (y : ((extendedCategory K d L).obj Φ).obj (openIntervals X.obj.boundary)) :
    φ.hom.app X (theoryValueMap Φ X y) =
      theoryValueMap Ψ X (((extendedCategory K d L).map φ).app _ y) :=
  φ.hom.app_act _ y

/-- The map from the values keeps degrees. -/
theorem theoryValueMap_mem (X : Open K d L) {p : ℤ}
    {y : ((extendedCategory K d L).obj Φ).obj (openIntervals X.obj.boundary)}
    (hy : y ∈ ((extendedCategory K d L).obj Φ).deg _ p) :
    theoryValueMap Φ X y ∈ Φ.obj.deg X p :=
  act_mem_closed Φ.obj (closedDegZero_relabelHom _) hy

/-- The map from the values is a quasi-isomorphism. -/
theorem isHomologyIso_theoryValueMap (X : Open K d L) :
    IsHomologyIso (((extendedCategory K d L).obj Φ).d (openIntervals X.obj.boundary))
      (Φ.obj.d X) (theoryValueMap Φ X) :=
  IsHomologyIso.of_bijective
    (LinearMap.ext fun x => (d_act_closed Φ.obj (closedDegZero_relabelHom _) x).symm)
    (bijective_act_relabelHom Φ.obj _)

end ChainFactorization
