/-
The product of two half-densities.
-/
import Canon.FieldTheory.BVBFV.BVPushforward.Witnesses.QuadraticFibre
import Canon.Lemmas.Supplements.BVBFV.ProductIntegral

/-!
# The product of two half-densities

Half-densities on two odd symplectic spaces `V` and `V'` have a product on `V × V'`.
-/

open Module BVBFV
open Supplements.FibreIntegral
open Supplements.QuadraticFibre (Zero)

noncomputable section

namespace Supplements.BVPushforwardSanity

variable {V V' : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V' g)] [∀ g, Module ℝ (V' g)] {B : GradedSpace.{0}}
  {K : Type*} [Field K] [Algebra ℂ K]

/-- The half-density `Ψ` on `V × V'` is the **product** of `F` on `V` and `G` on `V'`: in a basis
consisting of bases `u` and `w` of the factors it is the function `F u · G w`, with the factors read
on `V × V'` by the projections. -/
def IsProductDensity (F : GradedBasis V → List ((GradedSpace.ofDegrees V).prod B).Point → K)
    (G : GradedBasis V' → List ((GradedSpace.ofDegrees V').prod B).Point → K)
    (Ψ : GradedBasis (fun g => V g × V' g) →
      List ((GradedSpace.ofDegrees fun g => V g × V' g).prod B).Point → K) : Prop :=
  IsHalfDensity Ψ ∧ ∀ u w v,
    (∀ g, Set.range (v g) = Set.range (fun i => ((u g i, 0) : V g × V' g)) ∪
      Set.range (fun i => ((0, w g i) : V g × V' g))) →
    Ψ v = mul (comap (residualSubst B fun g => LinearMap.fst ℝ (V g) (V' g)) (F u))
      (comap (residualSubst B fun g => LinearMap.snd ℝ (V g) (V' g)) (G w))

/-- **Half-densities multiply.** -/
theorem exists_isProductDensity {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ}
    {b' : ∀ g h, V' g →ₗ[ℝ] V' h →ₗ[ℝ] ℝ} (hb : IsOddSymplectic b) (hb' : IsOddSymplectic b')
    {F : GradedBasis V → List ((GradedSpace.ofDegrees V).prod B).Point → K} (hF : IsHalfDensity F)
    {G : GradedBasis V' → List ((GradedSpace.ofDegrees V').prod B).Point → K}
    (hG : IsHalfDensity G) : ∃ Ψ, IsProductDensity F G Ψ := by
  have := hb.1
  have := hb'.1
  obtain ⟨v₀, h₀⟩ := exists_productBasis (fun g => finBasis ℝ (V g)) fun g => finBasis ℝ (V' g)
  refine ⟨_, isHalfDensity_extend (FurtherNotions.OddSymplectic.isOddSymplectic_prodForm hb hb').2.1 v₀
    (productFunction (F fun g => finBasis ℝ (V g)) (G fun g => finBasis ℝ (V' g))),
    fun u w v hv => ?_⟩
  rw [abs_berezinian_of_productBasis hb.2.1 hb'.2.1 h₀ hv,
    Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← productFunction_smul,
    ← hF (fun g => finBasis ℝ (V g)) u, ← hG (fun g => finBasis ℝ (V' g)) w, productFunction]

/-- The **integral** of the half-density `G` on `V` over the Lagrangian subspace `L` is the number
`c`: this is the fibre integral with the zero space beneath, and `c` as a constant function. -/
def HasIntegral [TopologicalSpace K] [IsTopologicalDivisionRing K] [T2Space K]
    (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (L : ∀ g, Submodule ℝ (V g)) (Q : ∀ g h, V g → V h → ℝ)
    (s : K) (G : GradedBasis V → List ((GradedSpace.ofDegrees V).prod B).Point → K) (c : K) :
    Prop :=
  IsBVPushforward b (fun g => (0 : Zero g →ₗ[ℝ] V g)) L Q s G fun _ l => if l = [] then c else 0

end Supplements.BVPushforwardSanity
