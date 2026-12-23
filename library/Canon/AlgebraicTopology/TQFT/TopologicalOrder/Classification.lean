import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Super
import Canon.CategoryTheory.Monoidal.Symmetric.Super
import Canon.RingTheory.Frobenius.GroupAlgebra
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

universe u v w
open CategoryTheory MonoidalCategory Limits groupCohomology

namespace Matrix.ProjGenLinGroup
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {K : Type} [Field K] {G : Type}
  [Group G] (ρ : G →* ProjGenLinGroup n K)
noncomputable def bocksteinCocycle : cocycles₂ (Rep.trivial ℤ G (Additive Kˣ)) := by
  let s : G → GL n K := fun g => Function.surjInv mk_surjective (ρ g)
  have hs : ∀ g, mk (s g) = ρ g := fun g => Function.surjInv_eq mk_surjective (ρ g)
  have hmem : ∀ g h, s g * s h * (s (g * h))⁻¹ ∈ (GeneralLinearGroup.scalar n).range := by
    intro g h; rw [← GeneralLinearGroup.center_eq_range_scalar, ← mk_eq_one]
    simp only [map_mul, map_inv, hs, mul_inv_cancel]
  let c : G → G → Kˣ := fun g h => (hmem g h).choose
  have hc : ∀ g h, GeneralLinearGroup.scalar n (c g h) = s g * s h * (s (g * h))⁻¹ :=
    fun g h => (hmem g h).choose_spec
  have key : ∀ (a : Kˣ) (b : GL n K), GeneralLinearGroup.scalar n a * b =
      b * GeneralLinearGroup.scalar n a := fun a b => (Subgroup.mem_center_iff.1
    (GeneralLinearGroup.center_eq_range_scalar (n := n) (R := K) ▸ ⟨a, rfl⟩) b).symm
  have inj : Function.Injective (GeneralLinearGroup.scalar (R := K) n) := fun a b hab =>
    Units.ext (Matrix.scalar_inj.1 (congrArg Units.val hab))
  refine ⟨fun p => Additive.ofMul (c p.1 p.2), (mem_cocycles₂_iff _).2 fun g h j => ?_⟩
  have hL : GeneralLinearGroup.scalar n (c g h * c (g * h) j) =
      s g * s h * s j * (s (g * h * j))⁻¹ := by rw [map_mul, hc, hc]; group
  have hR : GeneralLinearGroup.scalar n (c h j * c g (h * j)) =
      s g * s h * s j * (s (g * h * j))⁻¹ := by
    rw [map_mul, hc g, ← mul_assoc, ← mul_assoc, key, hc, ← mul_assoc g h j]; group
  show Additive.ofMul (c (g * h) j) + Additive.ofMul (c g h) =
    Additive.ofMul (c h j) + Additive.ofMul (c g (h * j))
  rw [add_comm, ← ofMul_mul, ← ofMul_mul, inj (hL.trans hR.symm)]

noncomputable def bockstein : H2 (Rep.trivial ℤ G (Additive Kˣ)) :=
  H2π _ (bocksteinCocycle ρ)

end Matrix.ProjGenLinGroup

namespace TopologicalOrder
abbrev FibreFunctor (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [SymmetricCategory C] : Type _ :=
  SuperFiberFunctor k C

end TopologicalOrder
