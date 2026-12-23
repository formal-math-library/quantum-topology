/-
The parabolic representation of a periodic exterior with a hyperbolic interior.
-/
import Canon.Hyperbolic.FiniteVolume
import Canon.Lemmas.FundamentalGroup.InteriorPush
import Canon.Lemmas.Hyperbolic.CommutingPair
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Lemmas.TopManifold.Boundary
import Canon.Other.Proofs.Lemmas.CharacterVariety.PeripheralSlope
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG

/-!
# The parabolic representation of a hyperbolic periodic exterior

Let the interior of a compact 3-manifold bounded by an incompressible torus be hyperbolic of
finite volume.  Its holonomy sends the free abelian group of the torus to parabolic elements, as
commuting independent elements of such a group are parabolic.  It is not commutative when the
kernel of a homomorphism to `ℤ/p` is the normal closure of one `p`-th power: an abelian group
with this property has no free abelian subgroup of rank two.

## Main results

* `SmithConjecture.exists_not_commute`: the group is not commutative.
* `SmithConjecture.exists_parabolic_of_carriesFiniteVolumeStructure`: the representation.
-/

noncomputable section

open Topology
open scoped Manifold ContDiff

namespace SmithConjecture

/-- A group with a homomorphism to `ℤ/p` whose kernel is the normal closure of one element and
with a free abelian subgroup of rank two is not commutative. -/
theorem exists_not_commute {G : Type*} [Group G] {p : ℕ} (hp : p ≠ 0) {w : G}
    {φ : G →* Multiplicative (ZMod p)} (hker : φ.ker = Subgroup.normalClosure {w})
    {ι : Multiplicative (ℤ × ℤ) →* G} (hι : Function.Injective ι) :
    ∃ x y : G, ¬ Commute x y := by
  by_contra h
  push Not at h
  have hnor : (Subgroup.zpowers w).Normal := ⟨fun a ha g => by rwa [(h g a).eq, mul_inv_cancel_right]⟩
  have hpow : ∀ a, ∃ i : ℤ, w ^ i = ι a ^ p := fun a => Subgroup.mem_zpowers_iff.1 <| by
    refine Subgroup.normalClosure_le_normal (N := Subgroup.zpowers w)
      (Set.singleton_subset_iff.2 (Subgroup.mem_zpowers w)) (hker ▸ ?_)
    refine MonoidHom.mem_ker.2 ?_
    rw [map_pow]
    exact Multiplicative.toAdd.injective (by simp)
  obtain ⟨i, hi⟩ := hpow (.ofAdd (1, 0))
  obtain ⟨j, hj⟩ := hpow (.ofAdd (0, 1))
  rw [← map_pow] at hi hj
  have key : ι ((Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) ^ p) ^ j) =
      ι ((Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)) ^ p) ^ i) := by
    rw [map_zpow, map_zpow, ← hi, ← hj, ← zpow_mul, ← zpow_mul, mul_comm]
  have h1 := congrArg (fun a : Multiplicative (ℤ × ℤ) => a.toAdd) (hι key)
  simp [Prod.ext_iff, hp] at h1
  obtain ⟨rfl, rfl⟩ := h1
  rw [zpow_zero] at hi
  have h2 := congrArg (fun a : Multiplicative (ℤ × ℤ) => a.toAdd) (hι (hi.symm.trans (map_one ι).symm))
  simp [Prod.ext_iff, hp] at h2

/-- **The parabolic representation.**  The holonomy of a hyperbolic interior is a representation
as in the parabolic obstruction of a periodic exterior. -/
theorem exists_parabolic_of_carriesFiniteVolumeStructure {M : Type*} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] (hT : Nonempty (Canon.manifoldBoundary 3 M ≃ₜ Canon.Torus))
    {b : Canon.manifoldBoundary 3 M}
    (hinj : Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldBoundary 3 M, M)) b))
    (hS : Hyperbolic.CarriesFiniteVolumeStructure ↥(TopManifold.boundary 3 M)ᶜ)
    {m : FundamentalGroup M (b : M)}
    (hm : m ∈ (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldBoundary 3 M, M)) b).range)
    {p : ℕ} (hp : p ≠ 0) {φ : FundamentalGroup M (b : M) →* Multiplicative (ZMod p)}
    (hker : φ.ker = Subgroup.normalClosure {m ^ p}) :
    ∃ ρ : FundamentalGroup M (b : M) →*
        (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace),
      (∀ g, ρ g ∈ Hyperbolic.moebius.range) ∧
      (∀ A, Hyperbolic.moebius A = ρ m →
        Matrix.trace A.1 = 2 ∨ Matrix.trace A.1 = -2) ∧
      (∀ a A, Hyperbolic.moebius A = ρ (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
          C(Canon.manifoldBoundary 3 M, M)) b a) →
        Matrix.trace A.1 = 2 ∨ Matrix.trace A.1 = -2) ∧
      ∃ x y, ¬ Commute (ρ x) (ρ y) := by
  obtain ⟨φT⟩ := hT
  have : LocallyPathConnectedSpace M :=
    Canon.locallyPathConnectedSpace_of_modelWithCorners (N := M) (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  rw [TopManifold.boundary_eq_modelBoundary, ModelWithCorners.compl_boundary] at hS
  obtain ⟨S, hS, -, -, -⟩ := hS
  obtain ⟨y, ⟨e⟩⟩ := Manifold.exists_interior_fundamentalGroup_mulEquiv (J := 𝓡∂ 3) (b : M)
  obtain ⟨q, rfl⟩ := S.proj_isQuotientCoveringMap.surjective y
  let f : FundamentalGroup M (b : M) ≃* S.Γ :=
    (e.symm.trans (S.proj_isQuotientCoveringMap.fundamentalGroupEquiv ⟨q, rfl⟩)).trans
      (MulEquiv.inv' S.Γ).symm
  let ρ := S.Γ.subtype.comp f.toMonoidHom
  have hρ : Function.Injective ρ := S.Γ.subtype_injective.comp f.injective
  set ι := FundamentalGroup.map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldBoundary 3 M, M)) b
  obtain ⟨ε⟩ := Canon.CharacterVariety.nonempty_fundamentalGroup_torus φT b
  have hper : ∀ a A, Hyperbolic.moebius A = ρ (ι a) →
      Matrix.trace A.1 = 2 ∨ Matrix.trace A.1 = -2 := by
    intro a A hA
    by_cases ha : a = 1
    · rw [ha, map_one, map_one] at hA
      rcases (Hyperbolic.moebius_eq_one_iff A).1 hA with rfl | rfl <;> norm_num
    set z := (ε a).toAdd with hz
    have hz0 : z.1 * z.1 + z.2 * z.2 ≠ 0 := fun h => ha (ε.injective (by
      have h1 : z.1 * z.1 = 0 ∧ z.2 * z.2 = 0 :=
        (add_eq_zero_iff_of_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).1 h
      rw [map_one]
      exact Multiplicative.toAdd.injective (Prod.ext (mul_self_eq_zero.1 h1.1)
        (mul_self_eq_zero.1 h1.2))))
    set c := ε.symm (Multiplicative.ofAdd (-z.2, z.1))
    obtain ⟨B, hB⟩ := hS (f (ι c)).2
    refine Hyperbolic.trace_eq_two_or_eq_neg_two_of_moebius_commute S.free
      S.properlyDiscontinuous (B := B) (hA ▸ (f (ι a)).2) (hB ▸ (f (ι c)).2) ?_ ?_
    · have hac : a * c = c * a := ε.injective (by rw [map_mul, map_mul, mul_comm])
      rw [hA, hB]
      show ρ (ι a) * ρ (ι c) = ρ (ι c) * ρ (ι a)
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, hac]
    · intro k l h
      rw [hA, hB] at h
      change ρ (ι a) ^ k * ρ (ι c) ^ l = 1 at h
      rw [← map_zpow, ← map_zpow, ← map_zpow, ← map_zpow, ← map_mul, ← map_mul] at h
      have h0 : a ^ k * c ^ l = 1 := hinj ((hρ (h.trans (map_one ρ).symm)).trans (map_one ι).symm)
      have h1 := congrArg (fun x => (ε x).toAdd) h0
      simp only [map_mul, map_zpow, c, MulEquiv.apply_symm_apply, toAdd_mul, toAdd_zpow,
        toAdd_ofAdd, map_one, toAdd_one, ← hz, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at h1
      refine ⟨(mul_eq_zero.1 (?_ : k * (z.1 * z.1 + z.2 * z.2) = 0)).resolve_right hz0,
        (mul_eq_zero.1 (?_ : l * (z.1 * z.1 + z.2 * z.2) = 0)).resolve_right hz0⟩
      · linear_combination z.1 * h1.1 + z.2 * h1.2
      · linear_combination -z.2 * h1.1 + z.1 * h1.2
  obtain ⟨x, y, hxy⟩ := exists_not_commute hp hker
    (ι := ι.comp ε.symm.toMonoidHom) (hinj.comp ε.symm.injective)
  obtain ⟨c₀, hc₀⟩ := hm
  exact ⟨ρ, fun g => hS (f g).2, fun A hA => hper c₀ A (by rw [hc₀]; exact hA), hper,
    x, y, fun h => hxy (hρ (by rw [map_mul, map_mul]; exact h.eq))⟩

end SmithConjecture
