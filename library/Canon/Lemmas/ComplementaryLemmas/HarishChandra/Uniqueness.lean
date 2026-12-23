/-
The projection of Harish-Chandra for a graded Lie algebra is unique.
-/
import Canon.Algebra.Lie.UniversalEnveloping.HopfAlgebra
import Canon.Lemmas.ComplementaryLemmas.HarishChandra.Projection
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.Induced

/-!
# The projection of Harish-Chandra: uniqueness

Let `L` be a graded Lie algebra whose part `H` of degree zero is commutative, and let `N` be the
part of positive degree.  Then the enveloping algebra of `H` meets the right ideal `N U(L)` in zero,
so an element of `U(L)` is congruent to at most one element of `U(H)`.

For the proof `U(L)` acts from the right on the module induced from the module `U(H)`, on which `N`
acts by zero.

## Main results

* `ComplementaryLemmas.HarishChandra.eq_zero_of_mem_positiveIdeal`: `U(H)` meets `N U(L)` in zero.
-/

open scoped TensorProduct
open LieModule Module LieAlgebra UniversalEnvelopingAlgebra
open FurtherTheory.GinzburgKazhdan.Generation

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace ComplementaryLemmas.HarishChandra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {θ : L}

/-- A Lie algebra acts on its enveloping algebra by the negative of the multiplication on the
right. -/
theorem exists_lieHom_mulRight {H : Type*} [LieRing H] [LieAlgebra K H] :
    ∃ τ : H →ₗ⁅K⁆ Module.End K (UniversalEnvelopingAlgebra K H), ∀ h v, τ h v = -(v * ι K h) :=
  ⟨{ toLinearMap := -((LinearMap.mul K (UniversalEnvelopingAlgebra K H)).flip ∘ₗ (ι K).toLinearMap)
     map_lie' := fun {x y} ↦ LinearMap.ext fun v ↦ by
      change -(v * ι K ⁅x, y⁆) = -(-(v * ι K y) * ι K x) - -(-(v * ι K x) * ι K y)
      rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
      noncomm_ring }, fun h v ↦ rfl⟩

variable [CharZero K]

/-- The parts of a grading for a set of integers and for its complement are complementary. -/
theorem isCompl_gradedPart (htop : gradedPart (K := K) θ Set.univ = ⊤) (S : Set ℤ) :
    IsCompl (gradedPart (K := K) θ S) (gradedPart θ Sᶜ) := by
  refine ⟨((End.eigenspaces_iSupIndep (ad K L θ)).comp Int.cast_injective).disjoint_biSup_biSup
    disjoint_compl_right, codisjoint_iff.2 (Eq.trans ?_ htop)⟩
  rw [← Set.union_compl_self S]
  exact iSup_union.symm

/-- The parts of negative degree and of degree at least zero are complementary. -/
theorem isCompl_oppositeRadical (htop : gradedPart (K := K) θ Set.univ = ⊤) :
    IsCompl (oppositeRadical (K := K) θ).toSubmodule (parabolic θ).toSubmodule := by
  have h := isCompl_gradedPart htop {n | n < 0}
  rwa [show ({n | n < 0} : Set ℤ)ᶜ = {n | 0 ≤ n} from Set.ext fun n ↦ by simp] at h

variable {H : LieSubalgebra K L} [IsLieAbelian H]

/-- The part of degree at least zero maps to the commutative part of degree zero: the projection is
a homomorphism. -/
theorem exists_cartanHom (htop : gradedPart (K := K) θ Set.univ = ⊤)
    (hH : gradedPart (K := K) θ {0} = H.toSubmodule) :
    ∃ π : parabolic (K := K) θ →ₗ⁅K⁆ H, (∀ (h : H) hh, π ⟨h, hh⟩ = h) ∧
      ∀ x ∈ gradedPart (K := K) θ {n | 0 < n}, ∀ hx, π ⟨x, hx⟩ = 0 := by
  have hc : IsCompl H.toSubmodule (gradedPart θ {0}ᶜ) := hH ▸ isCompl_gradedPart htop {0}
  let p : L →ₗ[K] H := H.toSubmodule.projectionOnto (gradedPart θ {0}ᶜ) hc
  have hp (h : H) : p h = h := Submodule.projectionOnto_apply_left hc h
  have hp' {x : L} (hx : x ∈ gradedPart (K := K) θ {n | 0 < n}) : p x = 0 :=
    Submodule.projectionOnto_apply_of_mem_right hc
      (gradedPart_mono (fun n hn ↦ (ne_of_gt hn : n ≠ 0)) hx)
  have hlie (x y : L) (hx : x ∈ gradedPart (K := K) θ {n | 0 ≤ n})
      (hy : y ∈ gradedPart (K := K) θ {n | 0 ≤ n}) : p ⁅x, y⁆ = 0 := by
    obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := Submodule.mem_sup.1 (gradedPart_nonneg.le hx)
    obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := Submodule.mem_sup.1 (gradedPart_nonneg.le hy)
    have h1 : ⁅x₀, y₀⁆ = 0 := congrArg Subtype.val
      (trivial_lie_zero H H ⟨x₀, hH.le hx₀⟩ ⟨y₀, hH.le hy₀⟩)
    have h2 : ⁅x₀, y₁⁆ ∈ gradedPart (K := K) θ {n | 0 < n} :=
      lie_mem_gradedPart (fun m (hm : m = 0) n (hn : 0 < n) ↦ by simpa [hm] using hn) hx₀ hy₁
    have h3 : ⁅x₁, y₀⁆ ∈ gradedPart (K := K) θ {n | 0 < n} :=
      lie_mem_gradedPart (fun m (hm : 0 < m) n (hn : n = 0) ↦ by simpa [hn] using hm) hx₁ hy₀
    have h4 : ⁅x₁, y₁⁆ ∈ gradedPart (K := K) θ {n | 0 < n} :=
      lie_mem_gradedPart (fun m hm n hn ↦ add_pos (α := ℤ) hm hn) hx₁ hy₁
    rw [add_lie, lie_add, lie_add, h1, zero_add, map_add, map_add, hp' h2, hp' h3, hp' h4,
      add_zero, add_zero]
  exact ⟨{ toLinearMap := p ∘ₗ (parabolic (K := K) θ).toSubmodule.subtype
           map_lie' := fun {x y} ↦ (hlie x y x.2 y.2).trans (trivial_lie_zero H H _ _).symm },
    fun h _ ↦ hp h, fun x hx _ ↦ hp' hx⟩

/-- **The projection of Harish-Chandra is unique.**  The enveloping algebra of the commutative part
of degree zero meets the right ideal that the part of positive degree generates in zero. -/
theorem eq_zero_of_mem_positiveIdeal (htop : gradedPart (K := K) θ Set.univ = ⊤)
    (hH : gradedPart (K := K) θ {0} = H.toSubmodule) {u : UniversalEnvelopingAlgebra K H}
    (hu : lift K ((ι K).comp H.incl) u ∈ positiveIdeal (K := K) θ) : u = 0 := by
  obtain ⟨π, hπ, hπ'⟩ := exists_cartanHom htop hH
  obtain ⟨τ, hτ⟩ := exists_lieHom_mulRight (K := K) (H := H)
  obtain ⟨ρ, -, hρ⟩ := exists_lieHom_induced _ _ (isCompl_oppositeRadical htop) (τ.comp π)
  let R := (lift K ρ).toLinearMap ∘ₗ hopfAlgebra.antipode K L
  have hR1 : R 1 = 1 := (congrArg (lift K ρ) (hopfAlgebra.antipode_one K L)).trans (map_one _)
  have hR (a c) : R (a * c) = R c * R a :=
    (congrArg (lift K ρ) (hopfAlgebra.antipode_mul K L a c)).trans (map_mul _ _ _)
  have hRι (x : L) : R (ι K x) = -ρ x := by
    refine (congrArg (lift K ρ) (hopfAlgebra.antipode_ι K L x)).trans ?_
    rw [map_neg, lift_ι_apply]
  have h0 (a) (ha : a ∈ positiveIdeal (K := K) θ) (v) : R a (1 ⊗ₜ v) = 0 := by
    induction ha using Submodule.mul_induction_on' with
    | mem_mul_mem m hm c _ =>
      obtain ⟨x, hx, rfl⟩ := hm
      have hx' : x ∈ parabolic (K := K) θ := gradedPart_mono (fun n hn ↦ le_of_lt (α := ℤ) hn) hx
      have h : R (ι K x) (1 ⊗ₜ v) = 0 := by
        rw [hRι, LinearMap.neg_apply, hρ ⟨x, hx'⟩, LieHom.comp_apply, hπ' x hx, map_zero,
          LinearMap.zero_apply, TensorProduct.tmul_zero, neg_zero]
      rw [hR]
      exact (congrArg (R c) h).trans (map_zero _)
    | add a _ c _ ha hc => rw [map_add, LinearMap.add_apply, ha, hc, add_zero]
  have h1 (u : UniversalEnvelopingAlgebra K H) (v) :
      R (lift K ((ι K).comp H.incl) u) (1 ⊗ₜ v) = 1 ⊗ₜ (v * u) := by
    induction u using induction_left generalizing v with
    | one => rw [map_one, hR1, Module.End.one_apply, mul_one]
    | add a c ha hc => rw [map_add, map_add, LinearMap.add_apply, ha, hc, mul_add,
        TensorProduct.tmul_add]
    | smul r a ha => rw [map_smul, map_smul, LinearMap.smul_apply, ha, mul_smul_comm,
        TensorProduct.tmul_smul]
    | ι_mul h a ha =>
      have h0 : (h : L) ∈ gradedPart (K := K) θ {0} := hH ▸ h.2
      have hh : (h : L) ∈ parabolic (K := K) θ := gradedPart_mono (fun n (hn : n = 0) ↦ hn.ge) h0
      rw [map_mul, hR, lift_ι_apply, LieHom.comp_apply, LieSubalgebra.coe_incl, hRι,
        Module.End.mul_apply, LinearMap.neg_apply, hρ ⟨h, hh⟩, LieHom.comp_apply, hπ, hτ,
        TensorProduct.tmul_neg, neg_neg, ha, mul_assoc]
  have h2 := (h1 u 1).symm.trans (h0 _ hu 1)
  rw [one_mul] at h2
  let ε := lift K (0 : oppositeRadical (K := K) θ →ₗ⁅K⁆ K)
  have h3 := congrArg (fun t ↦ TensorProduct.lid K _ (ε.toLinearMap.rTensor _ t)) h2
  simpa using h3

end ComplementaryLemmas.HarishChandra
