/-
The number of turns, along the boundary, of a section cutting out the divisor of a point along a
continuous disc in a symmetric product.
-/
import Canon.Lemmas.HeegaardFloer.ClassMultiplicity

/-!
# Winding about the divisor of a point

Let `q : S^d → X` be a quotient map whose fibres are the orbits of the permutations of the
entries, `w` a point of the surface `S`, and `f` a map of the closed unit disc into `X`.  The
lines of `HeegaardFloer.DivisorLift` have a nowhere vanishing section along `f`; when the
boundary of the disc avoids the divisor of `w`, the number of turns of its first coordinate
depends only on `f` and `w`, and not on how the boundary of the disc is divided into arcs.  So it
serves discs and polygons alike.

## Main results

* `FloerAnalysis.existsUnique_hasDiscWinding`: the number of turns exists and is unique.
* `FloerAnalysis.HasDiscWinding.of_homotopy`: it is unchanged by homotopies whose boundary
  avoids the divisor.
* `FloerAnalysis.hasDiscWinding_of_hasMultiplicity`: for a disc transverse to the divisor it is
  the intersection number.
-/

noncomputable section

namespace FloerAnalysis

open Complex Metric Set Filter HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.DivisorLift
open scoped Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {X : Type*}

/-- The integer `n` is the number of turns, along the unit circle, of the first coordinate of a
section along `f` of the lines of the divisor of `w`. -/
def HasDiscWinding (q : (Fin d → S) → X) (w : S) (f : ℂ → X) (n : ℤ) : Prop :=
  ∃ G : ℂ → Fin (d + 1) → ℂ, ContinuousOn G (closedBall 0 1) ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, ∀ p, q p = f z → ∃ a : ℂ, a ≠ 0 ∧ G z = a • coordVec w p) ∧
      HasWinding (fun z => G z 0) n

variable {q : (Fin d → S) → X} {w : S} {f : ℂ → X} {n m : ℤ}

/-- The scalar of a multiple of a non-zero vector is read off by pairing with the vector. -/
theorem pairing_smul_div {N : ℕ} {c : Fin N → ℂ} (hc : c ≠ 0) (a : ℂ) :
    pairing c (a • c) / pairing c c = a := by
  have : pairing c (a • c) = a * pairing c c := by
    simp only [pairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, mul_div_assoc, div_self (pairing_self_ne_zero hc), mul_one]

/-- A map has at most one number of turns about the divisor. -/
theorem HasDiscWinding.unique (hq : Function.Surjective q) (hn : HasDiscWinding q w f n)
    (hm : HasDiscWinding q w f m) : n = m := by
  obtain ⟨G, hG, hGl, hGw⟩ := hn
  obtain ⟨G', hG', hGl', hGw'⟩ := hm
  set a : ℂ → ℂ := fun z => pairing (G z) (G' z) / pairing (G z) (G z) with ha
  have key : ∀ z ∈ closedBall (0 : ℂ) 1, a z ≠ 0 ∧ G' z = a z • G z ∧ G z ≠ 0 := by
    intro z hz
    obtain ⟨p, hp⟩ := hq (f z)
    obtain ⟨α, hα, hGα⟩ := hGl z hz p hp
    obtain ⟨β, hβ, hGβ⟩ := hGl' z hz p hp
    have hne : G z ≠ 0 := by
      rw [hGα]
      exact smul_ne_zero hα (coordVec_ne_zero w p)
    have hrel : G' z = (β / α) • G z := by rw [hGα, hGβ, smul_smul, div_mul_cancel₀ β hα]
    have haz : a z = β / α := by
      simp only [ha]
      rw [hrel, pairing_smul_div hne]
    rw [haz]
    exact ⟨div_ne_zero hβ hα, hrel, hne⟩
  have hac : ContinuousOn a (closedBall 0 1) := by
    have hi : ∀ (F : ℂ → Fin (d + 1) → ℂ), ContinuousOn F (closedBall 0 1) →
        ∀ i, ContinuousOn (fun z => F z i) (closedBall 0 1) := fun F hF i =>
      (continuous_apply i).comp_continuousOn hF
    refine ContinuousOn.div ?_ ?_ fun z hz => pairing_self_ne_zero (key z hz).2.2
    · exact continuousOn_finsetSum _ fun i _ =>
        (continuous_conj.comp_continuousOn (hi G hG i)).mul (hi G' hG' i)
    · exact continuousOn_finsetSum _ fun i _ =>
        (continuous_conj.comp_continuousOn (hi G hG i)).mul (hi G hG i)
  have h0 := hasWinding_zero_of_forall_ne_zero hac fun z hz => (key z hz).1
  have hmul : HasWinding (fun z => G' z 0) (0 + n) :=
    (h0.mul hGw).congr fun z hz => by
      rw [(key z (mem_closedBall_zero_iff.2 hz.le)).2.1]
      rfl
  simpa using hmul.unique hGw'

/-- Two maps with the same values on the closed disc have the same number of turns. -/
theorem HasDiscWinding.congr {f' : ℂ → X} (h : HasDiscWinding q w f n)
    (he : ∀ z ∈ closedBall (0 : ℂ) 1, f z = f' z) : HasDiscWinding q w f' n := by
  obtain ⟨G, hG, hGl, hGw⟩ := h
  exact ⟨G, hG, fun z hz p hp => hGl z hz p (hp.trans (he z hz).symm), hGw⟩

variable [TopologicalSpace X] [T2Space S]

/-- A continuous disc whose boundary avoids the divisor of `w` has a number of turns about it. -/
theorem exists_hasDiscWinding (hq : Topology.IsQuotientMap q)
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    (hf : ContinuousOn f (closedBall 0 1))
    (hw : ∀ z ∈ sphere (0 : ℂ) 1, ∀ p, q p = f z → ∀ k, p k ≠ w) :
    ∃ n, HasDiscWinding q w f n := by
  obtain ⟨G, hG, hGl⟩ := exists_lift w hq hfib (isCompact_closedBall (0 : ℂ) 1)
    (fun z hz t ht => (convex_closedBall (0 : ℂ) 1).smul_mem_of_zero_mem
      (mem_closedBall_self zero_le_one) hz ht) hf
  obtain ⟨n, hn⟩ := exists_hasWinding (g := fun z => G z 0)
    (((continuous_apply 0).comp_continuousOn hG).mono sphere_subset_closedBall) fun z hz h => by
      have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
      obtain ⟨p, hp, k, hk⟩ := (apply_zero_eq_zero_iff w hq.surjective (hGl z hzb)).1 h
      exact hw z (mem_sphere_zero_iff_norm.2 hz) p hp k hk
  exact ⟨n, G, hG, hGl, hn⟩

/-- A continuous disc whose boundary avoids the divisor has exactly one number of turns about
it. -/
theorem existsUnique_hasDiscWinding (hq : Topology.IsQuotientMap q)
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    (hf : ContinuousOn f (closedBall 0 1))
    (hw : ∀ z ∈ sphere (0 : ℂ) 1, ∀ p, q p = f z → ∀ k, p k ≠ w) :
    ∃! n, HasDiscWinding q w f n := by
  obtain ⟨n, hn⟩ := exists_hasDiscWinding hq hfib hf hw
  exact ⟨n, hn, fun m hm => hm.unique hq.surjective hn⟩

/-- The two ends of a homotopy whose boundaries avoid the divisor turn equally often about it. -/
theorem HasDiscWinding.of_homotopy (hq : Topology.IsQuotientMap q)
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    {F : ℝ × ℂ → X} (hF : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ closedBall 0 1))
    (hw : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ sphere (0 : ℂ) 1, ∀ p, q p = F (s, z) → ∀ k, p k ≠ w)
    (h : HasDiscWinding q w (fun z => F (0, z)) n) :
    HasDiscWinding q w (fun z => F (1, z)) n := by
  have hray : ∀ a ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      t • a ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1 := fun a ha t ht =>
    ((convex_Icc (0 : ℝ) 1).prod (convex_closedBall (0 : ℂ) 1)).smul_mem_of_zero_mem
      (Set.mk_mem_prod (left_mem_Icc.2 zero_le_one) (mem_closedBall_self zero_le_one)) ha ht
  obtain ⟨G, hG, hGl⟩ := exists_lift w hq hfib (isCompact_Icc.prod (isCompact_closedBall 0 1))
    hray hF
  have hGs : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousOn (fun z => G (s, z)) (closedBall 0 1) :=
    fun s hs => hG.comp (by fun_prop) fun z hz => ⟨hs, hz⟩
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 → G (s, z) 0 ≠ 0 := fun s hs z hz h => by
    have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    obtain ⟨p, hp, k, hk⟩ := (apply_zero_eq_zero_iff w hq.surjective (hGl (s, z) ⟨hs, hzb⟩)).1 h
    exact hw s hs z (mem_sphere_zero_iff_norm.2 hz) p hp k hk
  obtain ⟨m, hm⟩ := exists_hasWinding (g := fun z => G (0, z) 0)
    (((continuous_apply 0).comp_continuousOn (hGs 0 (left_mem_Icc.2 zero_le_one))).mono
      sphere_subset_closedBall) (hne 0 (left_mem_Icc.2 zero_le_one))
  have h' : HasDiscWinding q w (fun z => F (0, z)) m :=
    ⟨fun z => G (0, z), hGs 0 (left_mem_Icc.2 zero_le_one),
      fun z hz => hGl (0, z) ⟨left_mem_Icc.2 zero_le_one, hz⟩, hm⟩
  obtain rfl : n = m := h.unique hq.surjective h'
  exact ⟨fun z => G (1, z), hGs 1 (right_mem_Icc.2 zero_le_one),
    fun z hz => hGl (1, z) ⟨right_mem_Icc.2 zero_le_one, hz⟩,
    MultiplicityUnique.hasWinding_of_homotopy (F := fun s z => G (s, z) 0)
      ((continuous_apply 0).comp_continuousOn
        (hG.mono (prod_mono_right sphere_subset_closedBall))) hne hm⟩

/-- A disc that avoids the divisor does not turn about it. -/
theorem hasDiscWinding_zero_of_forall_ne (hq : Topology.IsQuotientMap q)
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    (hf : ContinuousOn f (closedBall 0 1))
    (hw : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ p, q p = f z → ∀ k, p k ≠ w) :
    HasDiscWinding q w f 0 := by
  obtain ⟨n, G, hG, hGl, hn⟩ := exists_hasDiscWinding hq hfib hf
    fun z hz => hw z (sphere_subset_closedBall hz)
  refine ⟨G, hG, hGl, hasWinding_zero_of_forall_ne_zero ((continuous_apply 0).comp_continuousOn hG)
    fun z hz h => ?_⟩
  obtain ⟨p, hp, k, hk⟩ := (apply_zero_eq_zero_iff w hq.surjective (hGl z hz)).1 h
  exact hw z hz p hp k hk

/-- For a disc transverse to the divisor the number of turns is the intersection number. -/
theorem hasDiscWinding_of_hasMultiplicity [ChartedSpace (Fin d → ℂ) X]
    (hq : Topology.IsQuotientMap q)
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    {u : C(closedBall (0 : ℂ) 1, X)} (h : HasMultiplicity q w u n) :
    HasDiscWinding q w (diskExtension u) n := by
  obtain ⟨G, hG, hGl⟩ := exists_lift w hq hfib (isCompact_closedBall (0 : ℂ) 1)
    (fun z hz t ht => (convex_closedBall (0 : ℂ) 1).smul_mem_of_zero_mem
      (mem_closedBall_self zero_le_one) hz ht) (MultiplicityUnique.continuousOn_diskExtension u)
  exact ⟨G, hG, hGl, ClassMultiplicity.hasWinding_of_hasMultiplicity hq hfib h hG hGl⟩

end FloerAnalysis
