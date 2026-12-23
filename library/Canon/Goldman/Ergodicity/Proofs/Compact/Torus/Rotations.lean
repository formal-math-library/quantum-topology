/-
The rotations of the planes of a maximal torus.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Torus.RootFamily

/-!
# The rotations of the planes of a maximal torus

Let `t` be a maximal abelian subspace and `X₀ ∈ t` a regular vector.  In the family of planes of
`t` each plane has a quarter turn `J i`, extended by zero to its orthogonal, and the bracket with
`x ∈ t` is `∑ i, α i x • J i` on the whole Lie algebra.  This is the form in which the fixed
vectors of products are expanded.

## Main results

* `Goldman.CompactErgodicity.exists_rotations`: the rotations and their functionals.
-/

open LieGroup LieGroup.ChartCalculus Finset
open scoped Manifold ContDiff

noncomputable section

namespace Goldman.CompactErgodicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
  {t : Submodule ℝ E} (habel : ∀ x ∈ t, ∀ y ∈ t, structureForm 𝓘(ℝ, E) G x y = 0)
  (hmax : ∀ y, (∀ x ∈ t, structureForm 𝓘(ℝ, E) G x y = 0) → y ∈ t)
  {X₀ : E} (hX₀ : X₀ ∈ t) (hreg : ∀ y, structureForm 𝓘(ℝ, E) G X₀ y = 0 → y ∈ t)

include hB hsym hpos habel hmax hX₀ hreg in
/-- **The rotations of a maximal torus.**  There are finitely many quarter turns `J i`, one for
each plane, with functionals `α i` positive at `X₀` and pairwise non-proportional on `t`, such
that the bracket with `x ∈ t` is `∑ i, α i x • J i`. -/
theorem exists_rotations :
    ∃ (n : ℕ) (α : Fin n → E →L[ℝ] ℝ) (J : Fin n → E →L[ℝ] E),
      (∀ i, 0 < α i X₀) ∧
      (∀ i j (r : ℝ), (∀ x ∈ t, α i x = r * α j x) → i = j) ∧
      (∀ i, J i ≠ 0) ∧
      (∀ i a b, Bc (J i a) b + Bc a (J i b) = 0) ∧
      (∀ i a, J i (J i (J i a)) = -J i a) ∧
      (∀ i j, i ≠ j → ∀ a, J i (J j a) = 0) ∧
      (∀ i, ∀ x ∈ t, J i x = 0) ∧
      (∀ a, a + ∑ i, J i (J i a) ∈ t) ∧
      (∀ x ∈ t, ∀ a, structureForm 𝓘(ℝ, E) G x a = ∑ i, α i x • J i a) ∧
      ∀ i x z, J i (J i x) = -x → x ≠ 0 → J i (J i z) = -z →
        z ∈ Submodule.span ℝ {x, J i x} := by
  classical
  obtain ⟨n, z, w, α, hone, ht, horth, hrot, hspan, hprop⟩ :=
    exists_rootFamily Bc hB hsym hpos habel hmax hX₀ hreg
  let J : Fin n → E →L[ℝ] E := fun i => (Bc (z i)).smulRight (w i) - (Bc (w i)).smulRight (z i)
  have hJ : ∀ i a, J i a = Bc (z i) a • w i - Bc (w i) a • z i := fun i a => by simp [J]
  have hJz : ∀ i, J i (z i) = w i := fun i => by
    simp [hJ, (hone i).1, hsym (w i) (z i), (hone i).2.2.1]
  have hJw : ∀ i, J i (w i) = -z i := fun i => by simp [hJ, (hone i).2.1, (hone i).2.2.1]
  have hJzw : ∀ i j, i ≠ j → J i (z j) = 0 ∧ J i (w j) = 0 := fun i j hij => by
    simp [hJ, (horth i j hij).1, (horth i j hij).2.1, (horth i j hij).2.2, hsym (w i) (z j),
      (horth j i hij.symm).2.1]
  have hJt : ∀ i, ∀ x ∈ t, J i x = 0 := fun i x hx => by simp [hJ, (ht i x hx).1, (ht i x hx).2]
  have hJ3 : ∀ i a, J i (J i (J i a)) = -J i a := fun i a => by
    rw [hJ i a]
    simp only [map_sub, map_smul, hJz, hJw, map_neg]
    module
  have hJij : ∀ i j, i ≠ j → ∀ a, J i (J j a) = 0 := fun i j hij a => by
    simp [hJ j a, (hJzw i j hij).1, (hJzw i j hij).2]
  have hdec : ∀ a, a + ∑ i, J i (J i a) ∈ t := by
    intro a
    obtain ⟨x, hx, m, hm, rfl⟩ := Submodule.mem_sup.1 (hspan ▸ Submodule.mem_top (x := a))
    suffices h : m + ∑ i, J i (J i m) = 0 by
      simp only [map_add, hJt _ x hx, zero_add]
      rw [add_assoc, h, add_zero]
      exact hx
    induction hm using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [sum_eq_single j (fun i _ hij => by simp [(hJzw i j hij).1]) (by simp), hJz, hJw,
          add_neg_cancel]
      · rw [sum_eq_single j (fun i _ hij => by simp [(hJzw i j hij).2]) (by simp), hJw, map_neg,
          hJz, add_neg_cancel]
    | zero => simp
    | add u v _ _ hu hv =>
      simp only [map_add, sum_add_distrib]
      rw [add_add_add_comm, hu, hv, add_zero]
    | smul c u _ hu => simp only [map_smul, ← smul_sum, ← smul_add, hu, smul_zero]
  refine ⟨n, α, J, fun i => (hone i).2.2.2, fun i j r h => ?_, fun i h => ?_, fun i a b => ?_,
    hJ3, hJij, hJt, hdec, fun x hx a => ?_, fun i x y hx hx0 hy => ?_⟩
  · by_contra hij
    obtain ⟨x, hx, hne⟩ := hprop i j hij r
    exact hne (h x hx)
  · have h' := (hone i).2.1
    rw [← hJz i, h] at h'
    simp at h'
  · simp only [hJ, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hsym a (w i),
      hsym a (z i)]
    ring
  · have h := habel x hx _ (hdec a)
    rw [map_add, map_sum, add_eq_zero_iff_eq_neg, ← sum_neg_distrib] at h
    refine h.trans (sum_congr rfl fun i _ => ?_)
    have hbrJ : ∀ b, structureForm 𝓘(ℝ, E) G x (J i b) = α i x • J i (J i b) := fun b => by
      rw [hJ i b]
      simp only [map_sub, map_smul, (hrot i).fst x hx, (hrot i).snd x hx, hJz, hJw]
      module
    rw [hbrJ, hJ3, smul_neg, neg_neg]
  · -- the plane is two-dimensional
    have hmem : ∀ v, J i (J i v) = -v → ∃ p q : ℝ, v = p • z i + q • w i := fun v hv => by
      refine ⟨-Bc (w i) (J i (-v)), Bc (z i) (J i (-v)), ?_⟩
      conv_lhs => rw [show v = J i (J i (-v)) by simp [hv], hJ]
      module
    obtain ⟨p, q, rfl⟩ := hmem x hx
    obtain ⟨p', q', rfl⟩ := hmem y hy
    have hpq : p ^ 2 + q ^ 2 ≠ 0 := fun h => hx0 (by
      rw [show p = 0 by nlinarith, show q = 0 by nlinarith]; simp)
    simp only [map_add, map_smul, hJz, hJw]
    refine (Submodule.smul_mem_iff _ hpq).1 (Submodule.mem_span_pair.2
      ⟨p' * p + q' * q, q' * p - p' * q, by module⟩)

end Goldman.CompactErgodicity
