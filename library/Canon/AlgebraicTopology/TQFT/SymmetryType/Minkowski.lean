import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Geometry.Convex.Cone.Dual
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Instances.Matrix


open Matrix MeasureTheory
open scoped Pointwise InnerProductSpace

noncomputable section

namespace Minkowski

variable (n : ℕ)

abbrev Space := Fin n → ℝ

def pairing : LinearMap.BilinForm ℝ (Space n) :=
  Matrix.toLinearMap₂' ℝ (Matrix.diagonal fun i : Fin n => if (i : ℕ) = 0 then 1 else -1)

def form : QuadraticForm ℝ (Space n) := LinearMap.BilinMap.toQuadraticMap (pairing n)

def timelike : Set (Space n) := {v | 0 < form n v}

def TimeOrientation : Type :=
  {C : Set (Space n) // ∃ v ∈ timelike n, C = connectedComponentIn (timelike n) v}

def lorentzGroup : Subgroup (GL (Fin n) ℝ) where
  carrier := {A | ∀ v, form n ((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) = form n v}
  one_mem' := by intro v; simp only [Units.val_one, one_mulVec]
  mul_mem' {A B} hA hB := by
    intro v; rw [Units.val_mul, ← Matrix.mulVec_mulVec, hA, hB]
  inv_mem' {A} hA := by
    intro v; rw [← hA (((A⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ v),
      Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

instance : MulAction (lorentzGroup n) (Space n) where
  smul A v := ((A : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ v
  one_smul v := Matrix.one_mulVec v
  mul_smul _ _ v :=(Matrix.mulVec_mulVec v _ _).symm

def lorentzAction : lorentzGroup n →* MulAut (Multiplicative (Space n)) where
  toFun A :=
    { toFun := fun v => .ofAdd (((A : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ v.toAdd)
      invFun := fun v =>
        .ofAdd ((((A⁻¹ : lorentzGroup n) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ v.toAdd)
      left_inv := fun v => by
        simp only [InvMemClass.coe_inv, coe_units_inv, toAdd_ofAdd, mulVec_mulVec,
          inv_mul_of_invertible, one_mulVec, ofAdd_toAdd]
      right_inv := fun v => by
        simp only [InvMemClass.coe_inv, coe_units_inv, toAdd_ofAdd, mulVec_mulVec,
          mul_inv_of_invertible, one_mulVec, ofAdd_toAdd]
      map_mul' := fun v w => by simp only [toAdd_mul, mulVec_add, ofAdd_add] }
  map_one' := by
    ext
    simp only [OneMemClass.coe_one, Units.val_one, one_mulVec, ofAdd_toAdd, inv_one,
      MulEquiv.coe_mk, Equiv.coe_fn_mk, MulAut.one_apply]
  map_mul' A B := by
    ext
    simp only [Subgroup.coe_mul, Units.val_mul, _root_.mul_inv_rev, InvMemClass.coe_inv,
      coe_units_inv, MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_ofAdd, MulAut.mul_apply,
      mulVec_mulVec]

abbrev IsometryGroup := Multiplicative (Space n) ⋊[lorentzAction n] lorentzGroup n

instance : MulAction (IsometryGroup n) (Space n) where
  smul g x := (lorentzAction n g.right (.ofAdd x)).toAdd + g.left.toAdd
  one_smul x := by
    show (lorentzAction n (1 : IsometryGroup n).right (.ofAdd x)).toAdd +
      (1 : IsometryGroup n).left.toAdd = x
    rw [SemidirectProduct.one_right, map_one, MulAut.one_apply, SemidirectProduct.one_left,
      toAdd_ofAdd, toAdd_one, add_zero]
  mul_smul g h x := by
    show (lorentzAction n (g * h).right (.ofAdd x)).toAdd + (g * h).left.toAdd =
      (lorentzAction n g.right
        (.ofAdd ((lorentzAction n h.right (.ofAdd x)).toAdd + h.left.toAdd))).toAdd +
        g.left.toAdd
    rw [SemidirectProduct.mul_right, SemidirectProduct.mul_left, map_mul, MulAut.mul_apply,
      toAdd_mul, ofAdd_add, map_mul, toAdd_mul, ofAdd_toAdd, ofAdd_toAdd]
    abel

/-- The action of the Lorentz group on the translations is jointly continuous. -/
theorem continuous_lorentzAction :
    Continuous fun p : lorentzGroup n × Multiplicative (Space n) =>
      (lorentzAction n p.1 p.2).toAdd :=
  ((Units.continuous_val.comp continuous_subtype_val).comp continuous_fst).matrix_mulVec
    (continuous_toAdd.comp continuous_snd)

instance : TopologicalSpace (IsometryGroup n) :=
  TopologicalSpace.induced (fun g => (g.left.toAdd, g.right)) inferInstance

/-- Multiplication of the isometry group is continuous for the topology of `ℝⁿ × O(1, n - 1)`. -/
theorem continuous_isometryGroup_mul :
    Continuous fun p : IsometryGroup n × IsometryGroup n => p.1 * p.2 := by
  have hi : Topology.IsInducing fun g : IsometryGroup n => (g.left.toAdd, g.right) := ⟨rfl⟩
  have hl : Continuous fun g : IsometryGroup n => g.left.toAdd :=
    continuous_fst.comp hi.continuous
  have hr : Continuous fun g : IsometryGroup n => g.right :=
    continuous_snd.comp hi.continuous
  have hm : Continuous fun g : IsometryGroup n => g.left := continuous_ofAdd.comp hl
  refine hi.continuous_iff.mpr (Continuous.prodMk ?_ ((hr.comp continuous_fst).mul
    (hr.comp continuous_snd)))
  have ha := (continuous_lorentzAction n).comp
    ((hr.comp continuous_fst).prodMk (hm.comp continuous_snd))
  exact (hl.comp continuous_fst).add ha

/-- Inversion of the isometry group is continuous for the topology of `ℝⁿ × O(1, n - 1)`. -/
theorem continuous_isometryGroup_inv : Continuous fun g : IsometryGroup n => g⁻¹ := by
  have hi : Topology.IsInducing fun g : IsometryGroup n => (g.left.toAdd, g.right) := ⟨rfl⟩
  have hl : Continuous fun g : IsometryGroup n => g.left.toAdd :=
    continuous_fst.comp hi.continuous
  have hr : Continuous fun g : IsometryGroup n => g.right :=
    continuous_snd.comp hi.continuous
  have hm : Continuous fun g : IsometryGroup n => g.left⁻¹ := continuous_ofAdd.comp hl.neg
  refine hi.continuous_iff.mpr (Continuous.prodMk ?_ hr.inv)
  have ha := (continuous_lorentzAction n).comp (hr.inv.prodMk hm)
  exact ha

instance : IsTopologicalGroup (IsometryGroup n) where
  continuous_mul := continuous_isometryGroup_mul n
  continuous_inv := continuous_isometryGroup_inv n

def identityComponent : Subgroup (IsometryGroup n) :=
  (Subgroup.connectedComponentOfOne (lorentzGroup n)).comap SemidirectProduct.rightHom

variable {n}

/-- The orthochronous Lorentz group `O↑_{1,n-1}` of a time orientation `o`: the Lorentz matrices
`A` whose action `v ↦ A v` carries the chosen component of the timelike vectors onto itself.

Convention: this is the group of linear parts of the isometries that preserve the time orientation; the subgroup `I↑_{1,n-1}` of all those isometries, translations included, is `Minkowski.timeOrientationPreserving`. The hypothesis `n ≥ 2` is not made: for `n = 0` there is no time orientation.

See more: freed-hopkins-reflection-positivity-invertible-phases p.9 -/
def orthochronousGroup (o : TimeOrientation n) : Subgroup (lorentzGroup n) where
  carrier := {A | (fun v => ((A : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) '' o.1 = o.1}
  one_mem' := by
    show (fun v => ((1 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) '' o.1 = o.1
    simp only [Units.val_one, one_mulVec, Set.image_id']
  mul_mem' {A B} hA hB := by
    show (fun v => ((A * B : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) '' o.1 = o.1
    simp only [Units.val_mul, ← mulVec_mulVec]
    rw [← Set.image_image (fun v => ((A : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ v), hB, hA]
  inv_mem' {A} hA := by
    show (fun v => ((A⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) '' o.1 = o.1
    have hA' : (fun v => ((A : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) '' o.1 = o.1 := hA
    conv_lhs => rw [← hA']
    rw [Set.image_image]
    simp only [mulVec_mulVec, Units.inv_mul, one_mulVec, Set.image_id']

def timeOrientationPreserving (o : TimeOrientation n) : Subgroup (IsometryGroup n) :=
  (orthochronousGroup o).comap SemidirectProduct.rightHom

variable (n) in
structure PoincareGroup where
  G : Type
  [group : Group G]
  [topologicalSpace : TopologicalSpace G]
  [isTopologicalGroup : IsTopologicalGroup G]
  cover : G →* identityComponent n
  surjective_cover : Function.Surjective cover
  isCoveringMap : IsCoveringMap cover
  card_ker : Nat.card cover.ker = 2
  connectedSpace_of_le : 3 ≤ n → ConnectedSpace G
  exists_section_of_le : n ≤ 2 →
    ∃ s : identityComponent n →* G, Continuous s ∧ cover.comp s = MonoidHom.id _

attribute [instance] PoincareGroup.group PoincareGroup.topologicalSpace
  PoincareGroup.isTopologicalGroup

def PoincareGroup.centralElement (P : PoincareGroup n) : P.G :=
  haveI : Nontrivial P.cover.ker :=
    nontrivial_of_ne _ _ (Nat.card_eq_two_iff.mp P.card_ker).choose_spec.choose_spec.1
  ((exists_ne (1 : P.cover.ker)).choose : P.G)

variable {H : Type*} [Group H] {o : TimeOrientation n}

def IsRelativisticallyInvariant (ρ : H →* timeOrientationPreserving o) : Prop :=
  identityComponent n ≤ ρ.range.map (timeOrientationPreserving o).subtype

def fermionParity (P : PoincareGroup n) (σ : P.G →* H) : H := σ P.centralElement

structure TranslationLift (ρ : H →* timeOrientationPreserving o) where
  N : Subgroup H
  [normal : N.Normal]
  map_eq : N.map ((timeOrientationPreserving o).subtype.comp ρ) = SemidirectProduct.inl.range
  inf_ker : N ⊓ ρ.ker = ⊥

attribute [instance] TranslationLift.normal

def TranslationLift.linearPart {ρ : H →* timeOrientationPreserving o} (T : TranslationLift ρ) :
    H ⧸ T.N →* orthochronousGroup o :=
  QuotientGroup.lift T.N ((SemidirectProduct.rightHom.comp
    ((timeOrientationPreserving o).subtype.comp ρ)).codRestrict _ fun h => (ρ h).2) fun h hh => by
      obtain ⟨v, hv⟩ : ((ρ h : IsometryGroup n)) ∈ (SemidirectProduct.inl).range :=
        T.map_eq ▸ ⟨h, hh, rfl⟩
      exact Subtype.ext (by
        change SemidirectProduct.rightHom (ρ h : IsometryGroup n) = 1
        rw [← hv, SemidirectProduct.rightHom_inl])

def IsPositiveEnergy (o : TimeOrientation n) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (U : Multiplicative (Space n) →* unitary (E →L[ℂ] E)) : Prop :=
  ∀ ψ : E, ∃ μ : Measure (Space n), IsFiniteMeasure μ ∧
    μ ((PointedCone.dual (pairing n) o.1 : Set (Space n))ᶜ) = 0 ∧
    ∀ x, ⟪ψ, (U x : E →L[ℂ] E) ψ⟫_ℂ = ∫ p, Complex.exp (Complex.I * pairing n p x.toAdd) ∂μ

end Minkowski
