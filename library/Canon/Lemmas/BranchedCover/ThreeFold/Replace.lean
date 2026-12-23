/-
Tangle replacement: the three-fold covering of a manifold surgered along a link in symmetric
position.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.BallMap
import Canon.Lemmas.BranchedCover.ThreeFold.LocalModel
import Canon.Lemmas.BranchedCover.ThreeFold.ModelLocal
import Canon.Lemmas.BranchedCover.ThreeFold.TubeSheets

/-!
# Tangle replacement

When `M` is the surgery on the tubes of a lifted link, the standard covering outside the unit
tubes and the folded exchange inside give a simple three-fold model `M → S³` over the branch
circles with the arcs in the balls exchanged.

## Main definitions

* `BranchedCover.LiftedLink.Tubes.replacedCover`.

## Main results

* `BranchedCover.LiftedLink.Tubes.IsGoodRadius.isThreeFoldModel_replacedCover`,
  `BranchedCover.LiftedLink.Tubes.IsGoodRadius.isStandardSlice_replacedCover`.
-/

open Metric Set Function Topology
open scoped ComplexConjugate

noncomputable section

namespace BranchedCover

/-- The polar form of a point of a given modulus and turn. -/
theorem turnPoint_eq_mul_exp (r t : ℝ) :
    turnPoint r t = r * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
  refine Complex.ext ?_ ?_ <;>
    simp only [turnPoint, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring

/-- Outside the unit tube a point of a line is one with both turns half integers. -/
theorem tubeFold_turnPoint_mem_lines_iff {r : ℝ} (hr : r ≠ 0) (u t : ℝ) :
    ((tubeFold (u, turnPoint r t)).2 = 1 ∨ (tubeFold (u, turnPoint r t)).2 = -1) ↔
      (∃ k : ℤ, 2 * t = k) ∧ ∃ k : ℤ, 2 * u = k := by
  rw [tubeFold_snd_eq_one_iff, tubeFold_snd_eq_neg_one_iff]
  have him : (turnPoint r t).im = 0 ↔ ∃ k : ℤ, 2 * t = k := by
    simp only [turnPoint, mul_eq_zero, hr, false_or]
    rw [Real.sin_eq_zero_iff]
    refine exists_congr fun k => ⟨fun h => ?_, fun h => ?_⟩
    · exact mul_left_cancel₀ Real.pi_ne_zero (by linear_combination -h)
    · linear_combination -Real.pi * h
  simp only [him]
  constructor
  · rintro (⟨h, j, hj⟩ | ⟨h, j, hj⟩)
    · exact ⟨h, 2 * j, by rw [hj]; push_cast; ring⟩
    · exact ⟨h, 2 * j + 1, by rw [hj]; push_cast; ring⟩
  · rintro ⟨h, k, hk⟩
    obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := Int.even_or_odd k
    · exact .inl ⟨h, j, by push_cast at hk; linarith⟩
    · exact .inr ⟨h, j, by push_cast at hk; linarith⟩

namespace LiftedLink

variable {L : LiftedLink} (T : L.Tubes) (ρ : ℝ) (n : Fin L.numComponents → ℤ)
  {M : Type*} [TopologicalSpace M] (ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
  (σ : Fin L.numComponents → ℝ × ℂ → M)

/-- The covering map of the surgered space: the folded exchange in the new solid tori, the standard
covering elsewhere. -/
def Tubes.replacedCover (x : M) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  letI := Classical.dec (∃ a : Fin L.numComponents × (ℝ × ℂ), σ a.1 a.2 = x)
  if h : ∃ a : Fin L.numComponents × (ℝ × ℂ), σ a.1 a.2 = x then
    T.ballMap ρ n h.choose.1 (crossFold h.choose.2)
  else cubicCover
    (letI : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨axisPoint (0, 0)⟩
    invFunOn ψ (⋃ i, range fun t => T.sphereTube ρ n i (t, 0))ᶜ x)

/-- The closed ball over the unit tube. -/
def Tubes.ballCore (i : Fin L.numComponents) : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  T.ballMap ρ n i '' (tubeFold '' (Icc 0 1 ×ˢ closedBall 0 1))

/-- The closed ball is compact. -/
theorem Tubes.isCompact_ballCore (i : Fin L.numComponents) : IsCompact (T.ballCore ρ n i) :=
  (isCompact_period.image continuous_tubeFold).image (T.continuous_ballMap ρ n i)

/-- The unit tube lies over the closed ball. -/
theorem Tubes.ballMap_mem_ballCore (i : Fin L.numComponents) {q : ℝ × ℂ} (hq : ‖q.2‖ ≤ 1) :
    T.ballMap ρ n i (tubeFold q) ∈ T.ballCore ρ n i :=
  mem_image_of_mem _ ⟨(Int.fract q.1, q.2),
    ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, mem_closedBall_zero_iff.2 hq⟩,
    tubeFold_eq_iff.2 (.inl ⟨rfl, ⌊q.1⌋, (Int.fract_add_floor _).symm⟩)⟩

variable {T ρ n ψ σ}

namespace Tubes.IsGoodRadius

variable (hg : T.IsGoodRadius ρ) (hM : IsOpenFilling (T.sphereTube ρ n) ψ σ)

include hg in
/-- Off its core a tube misses all cores. -/
theorem sphereTube_notMem_cores (i : Fin L.numComponents) {q : ℝ × ℂ} (hq : q.2 ≠ 0) :
    T.sphereTube ρ n i q ∈ (⋃ i, range fun t => T.sphereTube ρ n i (t, 0))ᶜ := by
  intro hmem
  obtain ⟨j, t, ht⟩ := mem_iUnion.1 hmem
  obtain ⟨rfl, k, hk⟩ := hg.sphereTube_eq_imp ht
  exact hq (by rw [hk])

include hM in
/-- The gluing in terms of turns. -/
theorem sigma_turnPoint (i : Fin L.numComponents) {r : ℝ} (hr : 0 < r) (t u : ℝ) :
    σ i (t, turnPoint r u) = ψ (T.sphereTube ρ n i (u, turnPoint r t)) := by
  simp only [turnPoint_eq_mul_exp]
  exact hM.gluing i t u r hr

include hM in
/-- Whole periods change nothing in a new solid torus. -/
theorem sigma_add_intCast (i : Fin L.numComponents) (t : ℝ) (k : ℤ) (z : ℂ) :
    σ i (t + k, z) = σ i (t, z) := by
  simpa using (show Function.Periodic (fun t => σ i (t, z)) 1 from
    fun t => hM.periodic i t z).int_mul k t

include hg hM in
/-- A new solid torus off its core lies in the image of its punctured old one. -/
theorem exists_sigma_eq (i : Fin L.numComponents) {q : ℝ × ℂ} (hq : q.2 ≠ 0) :
    ∃ u, turnPoint ‖q.2‖ u = q.2 ∧
      T.sphereTube ρ n i (u, turnPoint ‖q.2‖ q.1) ∈ (⋃ i, range fun t => T.sphereTube ρ n i (t, 0))ᶜ ∧
        σ i q = ψ (T.sphereTube ρ n i (u, turnPoint ‖q.2‖ q.1)) := by
  obtain ⟨u, hu⟩ := exists_turnPoint_eq q.2
  have hr : 0 < ‖q.2‖ := norm_pos_iff.2 hq
  refine ⟨u, hu, hg.sphereTube_notMem_cores i ?_, ?_⟩
  · exact norm_ne_zero_iff.1 (by rw [norm_turnPoint hr.le]; exact hr.ne')
  · rw [← sigma_turnPoint hM i hr, hu]

include hM in
/-- The map `ψ` is injective off the cores. -/
theorem injOn_psi : InjOn ψ (⋃ i, range fun t => T.sphereTube ρ n i (t, 0))ᶜ := fun x hx y hy h =>
  Subtype.mk.inj (hM.isOpenEmbedding.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) h)

include hg hM in
/-- The new solid tori are disjoint and each is injectively parametrised up to the period. -/
theorem sigma_eq_imp {i j : Fin L.numComponents} {p q : ℝ × ℂ} (h : σ i p = σ j q) :
    i = j ∧ ∃ k : ℤ, q = (p.1 + k, p.2) := by
  by_cases hp : p.2 = 0
  · by_cases hq : q.2 = 0
    · obtain ⟨rfl, k, hk⟩ := hM.core_eq_imp i j p.1 q.1 (by
        rwa [← hp, Prod.mk.eta, hp, ← hq, Prod.mk.eta])
      exact ⟨rfl, k, Prod.ext hk (hq.trans hp.symm)⟩
    · obtain ⟨u, -, hc, he⟩ := hg.exists_sigma_eq hM j hq
      refine (hM.core_notMem i p.1 ?_).elim
      rw [show (p.1, (0 : ℂ)) = p from Prod.ext rfl hp.symm]
      exact ⟨_, hc, (h.trans he).symm⟩
  · by_cases hq : q.2 = 0
    · obtain ⟨u, -, hc, he⟩ := hg.exists_sigma_eq hM i hp
      refine (hM.core_notMem j q.1 ?_).elim
      rw [show (q.1, (0 : ℂ)) = q from Prod.ext rfl hq.symm]
      exact ⟨_, hc, (h.symm.trans he).symm⟩
    · obtain ⟨u, hu, hc, he⟩ := hg.exists_sigma_eq hM i hp
      obtain ⟨u', hu', hc', he'⟩ := hg.exists_sigma_eq hM j hq
      obtain ⟨rfl, k, hk⟩ :=
        hg.sphereTube_eq_imp (injOn_psi hM hc hc' (he.symm.trans (h.trans he')))
      obtain ⟨hk1, hk2⟩ := Prod.ext_iff.1 hk
      have hr : ‖q.2‖ = ‖p.2‖ := by
        have := congrArg (‖·‖) hk2
        simpa [norm_turnPoint (norm_nonneg _)] using this
      rw [hr] at hk2 hu'
      obtain ⟨m, hm⟩ := exists_int_of_turnPoint_eq (norm_ne_zero_iff.2 hp) hk2.symm
      refine ⟨rfl, m, Prod.ext hm ?_⟩
      rw [← hu, ← hu', show u' = u + k from hk1, turnPoint_add_int]

include hg hM in
/-- In a new solid torus the covering is the folded exchange. -/
theorem replacedCover_sigma (i : Fin L.numComponents) (q : ℝ × ℂ) :
    T.replacedCover ρ n ψ σ (σ i q) = T.ballMap ρ n i (crossFold q) := by
  have h : ∃ a : Fin L.numComponents × (ℝ × ℂ), σ a.1 a.2 = σ i q := ⟨(i, q), rfl⟩
  rw [Tubes.replacedCover, dif_pos h]
  obtain ⟨hi, k, hk⟩ := hg.sigma_eq_imp hM h.choose_spec.symm
  rw [← hi, hk]
  exact congrArg _ (crossFold_eq_of_sameFold (p := q) (q := (q.1 + k, q.2))
    (.inl ⟨rfl, k, rfl⟩)).symm

include hg hM in
/-- Outside the open unit tubes the covering is the standard one. -/
theorem replacedCover_psi {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : ∀ i q, ‖q.2‖ < 1 → T.sphereTube ρ n i q ≠ y) :
    T.replacedCover ρ n ψ σ (ψ y) = cubicCover y := by
  have hyc : y ∈ (⋃ i, range fun t => T.sphereTube ρ n i (t, 0))ᶜ := fun h => by
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 h
    exact hy j (t, 0) (by simp) ht
  by_cases h : ∃ a : Fin L.numComponents × (ℝ × ℂ), σ a.1 a.2 = ψ y
  · obtain ⟨⟨i, q⟩, hiq⟩ := h
    have hq : q.2 ≠ 0 := fun h0 => hM.core_notMem i q.1
      ⟨y, hyc, by rw [← hiq, show q = (q.1, 0) from Prod.ext rfl h0]⟩
    obtain ⟨u, hu, hc, he⟩ := hg.exists_sigma_eq hM i hq
    have hey := injOn_psi hM hc hyc (he.symm.trans hiq)
    have hr : 1 ≤ ‖q.2‖ := le_of_not_gt fun hlt =>
      hy i _ (by simpa [norm_turnPoint (norm_nonneg _)] using hlt) hey
    rw [← hiq, replacedCover_sigma hg hM, show q = (q.1, turnPoint ‖q.2‖ u) from
      Prod.ext rfl hu.symm, crossFold_exchange hr, T.ballMap_tubeFold, hey]
  · rw [Tubes.replacedCover, dif_neg h]
    let : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨axisPoint (0, 0)⟩
    exact congrArg cubicCover ((injOn_psi hM).leftInvOn_invFunOn hyc)

include hM in
/-- A point is in a new solid torus or comes from outside all old tubes. -/
theorem exists_sigma_or_psi (x : M) : (∃ i q, σ i q = x) ∨
    ∃ y, (∀ i q, T.sphereTube ρ n i q ≠ y) ∧ ψ y = x := by
  rcases hM.cover x with ⟨y, hy, rfl⟩ | ⟨i, t, h⟩
  · by_cases h : ∃ i q, T.sphereTube ρ n i q = y
    · obtain ⟨i, ⟨s, z⟩, rfl⟩ := h
      have hz : z ≠ 0 := fun h0 => hy (mem_iUnion.2 ⟨i, s, by rw [h0]⟩)
      obtain ⟨t, ht⟩ := exists_turnPoint_eq z
      refine .inl ⟨i, (t, turnPoint ‖z‖ s), ?_⟩
      rw [sigma_turnPoint hM i (norm_pos_iff.2 hz), ht]
    · exact .inr ⟨y, fun i q hq => h ⟨i, q, hq⟩, rfl⟩
  · exact .inl ⟨i, (t, 0), h⟩

/-- A point of an open set off the closed balls is not covered from a closed unit tube. -/
theorem sphereTube_ne_of_notMem {Z : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hZ : ∀ i, Disjoint Z (T.ballCore ρ n i)) {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : cubicCover y ∈ Z) (i : Fin L.numComponents) {q : ℝ × ℂ} (hq : ‖q.2‖ ≤ 1) :
    T.sphereTube ρ n i q ≠ y := by
  rintro rfl
  rw [← T.ballMap_tubeFold] at hy
  exact (hZ i).ne_of_mem hy (T.ballMap_mem_ballCore ρ n i hq) rfl

include hg hM in
/-- Over an open set off the closed balls the new covering is the standard one. -/
theorem exists_outerChart {Z : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hZo : IsOpen Z)
    (hZn : Z.Nonempty) (hZ : ∀ i, Disjoint Z (T.ballCore ρ n i)) :
    ∃ g : OpenPartialHomeomorph M (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      g.source = T.replacedCover ρ n ψ σ ⁻¹' Z ∧ g.target = cubicCover ⁻¹' Z ∧
        ∀ x ∈ g.source, cubicCover (g x) = T.replacedCover ρ n ψ σ x := by
  set W := cubicCover ⁻¹' Z
  have hWo : IsOpen W := hZo.preimage continuous_cubicCover
  have hne : Nonempty W := by
    obtain ⟨z, hz⟩ := hZn
    obtain ⟨w, rfl⟩ := isThreeFoldModel_cubicCover.surjective z
    exact ⟨⟨w, hz⟩⟩
  have hWc : ∀ y ∈ W, y ∈ (⋃ i, range fun t => T.sphereTube ρ n i (t, 0))ᶜ := fun y hy h => by
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 h
    exact sphereTube_ne_of_notMem hZ hy j (q := (t, 0)) (by simp) ht
  have hpy : ∀ y ∈ W, T.replacedCover ρ n ψ σ (ψ y) = cubicCover y := fun y hy =>
    replacedCover_psi hg hM fun i q hq => sphereTube_ne_of_notMem hZ hy i hq.le
  set ι : W → ((⋃ i, range fun t => T.sphereTube ρ n i (t, 0))ᶜ : Set _) := fun y => ⟨y.1, hWc y.1 y.2⟩
  have hfc : Continuous fun y : W => ψ y.1 :=
    hM.isOpenEmbedding.continuous.comp (continuous_subtype_val.subtype_mk _ : Continuous ι)
  have hfo : IsOpenMap fun y : W => ψ y.1 := by
    intro U hU
    have h1 : IsOpen (ι '' U) := by
      have : ι '' U = Subtype.val ⁻¹' (Subtype.val '' U) := by
        ext ⟨y, hy⟩
        simp [ι]
      rw [this]
      exact (hWo.isOpenMap_subtype_val U hU).preimage continuous_subtype_val
    have h2 := hM.isOpenEmbedding.isOpenMap _ h1
    rwa [image_image] at h2
  set g := fibreHomeomorph (fun y : W => ψ y.1) (fun y : W => y.1) hfc hfo
    continuous_subtype_val hWo.isOpenMap_subtype_val fun a b =>
      ⟨fun h => injOn_psi hM (hWc _ a.2) (hWc _ b.2) h, fun h => congrArg ψ h⟩
  have hgy : ∀ a : W, g (ψ a.1) = a.1 := fun a => fibreHomeomorph_apply a
  refine ⟨g, Subset.antisymm ?_ ?_, Subtype.range_coe, ?_⟩
  · rintro _ ⟨y, rfl⟩
    show T.replacedCover ρ n ψ σ (ψ y.1) ∈ Z
    rw [hpy y.1 y.2]
    exact y.2
  · intro x hx
    rcases exists_sigma_or_psi hM x with ⟨i, q, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [mem_preimage, replacedCover_sigma hg hM] at hx
      have hq : 1 < ‖q.2‖ := lt_of_not_ge fun hle => by
        obtain ⟨q', hq', hq1, -⟩ := exists_crossFold_eq q
        rw [hq'] at hx
        exact (hZ i).ne_of_mem hx (T.ballMap_mem_ballCore ρ n i (hq1 hle)) rfl
      obtain ⟨u, hu, hc, he⟩ :=
        hg.exists_sigma_eq hM i (norm_pos_iff.1 (zero_lt_one.trans hq))
      rw [show q = (q.1, turnPoint ‖q.2‖ u) from Prod.ext rfl hu.symm,
        crossFold_exchange hq.le, T.ballMap_tubeFold] at hx
      exact ⟨⟨_, hx⟩, he.symm⟩
    · rw [mem_preimage, replacedCover_psi hg hM fun i q _ => hy i q] at hx
      exact ⟨⟨y, hx⟩, rfl⟩
  · rintro _ ⟨y, rfl⟩
    rw [hgy, hpy y.1 y.2]

include hg in
/-- Off the closed balls the new branch set is the standard one. -/
theorem mem_newBranch_iff_of_notMem {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : ∀ i, y ∉ T.ballCore ρ n i) : y ∈ T.newBranch ρ n ↔ y ∈ cubicBranch := by
  by_cases h : ∃ i w, T.ballMap ρ n i w = y
  · obtain ⟨i, w, rfl⟩ := h
    obtain ⟨⟨u, z⟩, rfl⟩ := tubeFold_surjective w
    have hz : 1 < ‖z‖ := lt_of_not_ge fun hle => hy i (T.ballMap_mem_ballCore ρ n i hle)
    obtain ⟨t, ht⟩ := exists_turnPoint_eq z
    obtain ⟨r, hr'⟩ : ∃ r, ‖z‖ = r := ⟨_, rfl⟩
    rw [hr'] at ht hz
    have hr : r ≠ 0 := (zero_lt_one.trans hz).ne'
    subst ht
    rw [hg.ballMap_mem_cubicBranch_iff, tubeFold_turnPoint_mem_lines_iff hr]
    constructor
    · rintro (⟨-, hnot⟩ | hmem)
      · exact absurd (mem_iUnion.2 ⟨i, mem_range_self _⟩) hnot
      · obtain ⟨j, _, ⟨v, hv, rfl⟩, hj⟩ := mem_iUnion.1 hmem
        obtain ⟨rfl, hw⟩ := hg.ballMap_eq_imp hj
        rw [← crossFold_exchange hz.le t u, ← crossHomeomorph_tubeFold] at hw
        rw [crossHomeomorph.injective hw, mem_ofPred_eq, tubeFold_turnPoint_mem_lines_iff hr] at hv
        exact hv.symm
    · rintro ⟨ht, hu⟩
      refine .inr (mem_iUnion.2 ⟨i, _, ⟨tubeFold (t, turnPoint r u), ?_, rfl⟩, ?_⟩)
      · exact (tubeFold_turnPoint_mem_lines_iff hr _ _).2 ⟨hu, ht⟩
      · rw [crossHomeomorph_tubeFold, crossFold_exchange hz.le]
  · have h' : y ∉ ⋃ i, range (T.ballMap ρ n i) := fun hh => h <| by
      obtain ⟨i, w, hw⟩ := mem_iUnion.1 hh
      exact ⟨i, w, hw⟩
    refine ⟨?_, fun hy' => .inl ⟨hy', h'⟩⟩
    rintro (⟨hy', -⟩ | hmem)
    · exact hy'
    · obtain ⟨i, v, -, hv⟩ := mem_iUnion.1 hmem
      exact absurd ⟨i, v, hv⟩ h

include hg hM in
/-- Over a ball the new covering is the standard one up to the exchange. -/
theorem exists_conj_ballMap (i : Fin L.numComponents) (w : ℝ × ℂ) :
    ∃ (e : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) M)
      (h : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      T.ballMap ρ n i w ∈ h.target ∧ e.source = cubicCover ⁻¹' h.source ∧
      e.target = T.replacedCover ρ n ψ σ ⁻¹' h.target ∧
      (∀ x ∈ e.source, T.replacedCover ρ n ψ σ (e x) = h (cubicCover x)) ∧
      ∀ z ∈ h.source, (h z ∈ T.newBranch ρ n ↔ z ∈ cubicBranch) := by
  set E := T.ballMap ρ n i with hE
  have hEo : IsOpenEmbedding E := hg.isOpenEmbedding_ballMap
  obtain ⟨s, hs, hsE', hsd, hpre⟩ := hg.exists_sheet n i
  have hsE : ∀ v, cubicCover (s v) = E v := fun v => congrFun hsE' v
  set χ := crossHomeomorph
  have hEχ : IsOpenEmbedding (E ∘ χ) := hEo.comp χ.isOpenEmbedding
  set h := fibreHomeomorph E (E ∘ χ) hEo.continuous hEo.isOpenMap hEχ.continuous hEχ.isOpenMap
    fun a b => by rw [hEo.injective.eq_iff, hEχ.injective.eq_iff]
  have hh : ∀ v, h (E v) = E (χ v) := fun v => fibreHomeomorph_apply v
  have hsc : ∀ v, s v ∈ (⋃ i, range fun t => T.sphereTube ρ n i (t, 0))ᶜ := fun v hv => by
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 hv
    exact (hsd j).ne_of_mem (mem_range_self v) ⟨_, ht⟩ rfl
  have hps : ∀ v, T.replacedCover ρ n ψ σ (ψ (s v)) = E v := fun v => by
    rw [replacedCover_psi hg hM fun j q _ hq => (hsd j).ne_of_mem (mem_range_self v) ⟨q, hq⟩ rfl,
      hsE]
  have hσs : ∀ q v, σ i q ≠ ψ (s v) := fun q v he => by
    by_cases hq : q.2 = 0
    · exact hM.core_notMem i q.1 ⟨_, hsc v, by rw [← he, show q = (q.1, 0) from Prod.ext rfl hq]⟩
    · obtain ⟨u, -, hc, he'⟩ := hg.exists_sigma_eq hM i hq
      exact (hsd i).ne_of_mem (mem_range_self v) ⟨_, injOn_psi hM hc (hsc v) (he'.symm.trans he)⟩
        rfl
  set f : (ℝ × ℂ) ⊕ (ℝ × ℂ) → M := Sum.elim (σ i) fun v => ψ (s (χ v))
  set f' : (ℝ × ℂ) ⊕ (ℝ × ℂ) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    Sum.elim (T.sphereTube ρ n i) s
  have hsheet : IsOpenEmbedding fun v => ψ (s (χ v)) := by
    have h1 : IsOpenEmbedding fun v => (⟨s (χ v), hsc _⟩ : ((⋃ i, range fun t => T.sphereTube ρ n i (t, 0))ᶜ : Set _)) := by
      refine .of_continuous_injective_isOpenMap
        ((hs.continuous.comp χ.continuous).subtype_mk _) (fun a b hab => χ.injective
          (hs.injective (Subtype.mk.inj hab))) fun U hU => ?_
      have : (fun v => (⟨s (χ v), hsc _⟩ : ((⋃ i, range fun t => T.sphereTube ρ n i (t, 0))ᶜ : Set _))) '' U =
          Subtype.val ⁻¹' (s '' (χ '' U)) := by
        ext ⟨y, hy⟩
        simp only [mem_image, mem_preimage, Subtype.mk.injEq]
        exact ⟨fun ⟨v, hv, he⟩ => ⟨χ v, ⟨v, hv, rfl⟩, he⟩,
          fun ⟨_, ⟨v, hv, hv'⟩, he⟩ => ⟨v, hv, by rw [hv', he]⟩⟩
      rw [this]
      exact (hs.isOpenMap _ (χ.isOpenMap U hU)).preimage continuous_subtype_val
    exact hM.isOpenEmbedding.comp h1
  have hfib : ∀ a b, f a = f b ↔ f' a = f' b := by
    have hper : ∀ (t : ℝ) (k : ℤ) (z : ℂ), σ i (t + k, z) = σ i (t, z) :=
      sigma_add_intCast hM i
    rintro (p | v) (q | v')
    · constructor <;> intro he
      · obtain ⟨-, k, rfl⟩ := hg.sigma_eq_imp hM he
        exact (T.sphereTube_add_intCast ρ n i p.1 k p.2).symm
      · obtain ⟨-, k, rfl⟩ := hg.sphereTube_eq_imp he
        exact (hper p.1 k p.2).symm
    · exact iff_of_false (hσs p _) fun he =>
        (hsd i).ne_of_mem (mem_range_self v') ⟨p, he⟩ rfl
    · exact iff_of_false (fun he => hσs q _ he.symm) fun he =>
        (hsd i).ne_of_mem (mem_range_self v) ⟨q, he.symm⟩ rfl
    · exact hsheet.injective.eq_iff.trans hs.injective.eq_iff.symm
  have hσc : IsLocalHomeomorph (σ i) := hM.isLocalHomeomorph i
  set g := fibreHomeomorph f f' (hσc.continuous.sumElim hsheet.continuous)
    (hσc.isOpenMap.sumElim hsheet.isOpenMap)
    ((T.continuous_sphereTube ρ n i).sumElim hs.continuous)
    (hg.isOpenMap_sphereTube.sumElim hs.isOpenMap) hfib
  have hp1 : ∀ a, h (cubicCover (f' a)) = T.replacedCover ρ n ψ σ (f a) := by
    rintro (q | v)
    · show h (cubicCover (T.sphereTube ρ n i q)) = T.replacedCover ρ n ψ σ (σ i q)
      rw [replacedCover_sigma hg hM, ← T.ballMap_tubeFold, hh, crossHomeomorph_tubeFold]
    · show h (cubicCover (s v)) = T.replacedCover ρ n ψ σ (ψ (s (χ v)))
      rw [hps, hsE, hh]
  have htgt : h.target = range E := by
    show range (E ∘ χ) = range E
    exact χ.surjective.range_comp E
  refine ⟨g.symm, h, by rw [htgt]; exact mem_range_self w, (Sum.elim_range _ _).trans hpre.symm,
    ?_, ?_, ?_⟩
  · rw [htgt]
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨a, rfl⟩
      rw [mem_preimage, ← hp1]
      obtain ⟨v, hv⟩ : cubicCover (f' a) ∈ range E := by
        have : f' a ∈ cubicCover ⁻¹' range E := by
          rw [hpre]
          cases a
          exacts [.inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩]
        exact this
      exact ⟨χ v, by rw [← hh, hv]⟩
    · rcases exists_sigma_or_psi hM x with ⟨j, q, rfl⟩ | ⟨y, hy, rfl⟩
      · rw [mem_preimage, replacedCover_sigma hg hM] at hx
        obtain ⟨v, hv⟩ := hx
        obtain rfl := (hg.ballMap_eq_imp hv).1
        exact ⟨.inl q, rfl⟩
      · rw [mem_preimage, replacedCover_psi hg hM fun j q _ => hy j q] at hx
        rcases hpre.subset hx with ⟨q, hq⟩ | ⟨v, hv⟩
        · exact absurd hq (hy i q)
        · exact ⟨.inr (χ.symm v), by simp [f, hv]⟩
  · rintro _ ⟨a, rfl⟩
    have ha : g.symm (f' a) = f a := by
      rw [← fibreHomeomorph_apply (h := hfib) a]
      exact g.left_inv (mem_range_self a)
    rw [ha, hp1]
  · rintro _ ⟨v, rfl⟩
    rw [hh, hg.ballMap_mem_cubicBranch_iff]
    constructor
    · rintro (⟨-, hnot⟩ | hmem)
      · exact absurd (mem_iUnion.2 ⟨i, mem_range_self _⟩) hnot
      · obtain ⟨j, _, ⟨u, hu, rfl⟩, hju⟩ := mem_iUnion.1 hmem
        obtain ⟨rfl, hvu⟩ := hg.ballMap_eq_imp hju
        rwa [← χ.injective hvu]
    · exact fun hv => .inr (mem_iUnion.2 ⟨i, _, mem_image_of_mem _ hv, rfl⟩)

include hg hM in
/-- The replaced map is a simple three-fold model over the new branch set. -/
theorem isThreeFoldModel_replacedCover :
    IsThreeFoldModel (T.replacedCover ρ n ψ σ) (T.newBranch ρ n) := by
  refine isThreeFoldModel_cubicCover.of_locally_conj fun y => ?_
  by_cases h : ∃ i w, T.ballMap ρ n i w = y
  · obtain ⟨i, w, rfl⟩ := h
    exact exists_conj_ballMap hg hM i w
  · set Z := (⋃ i, T.ballCore ρ n i)ᶜ with hZ
    have hZo : IsOpen Z :=
      (isClosed_iUnion_of_finite fun i => (T.isCompact_ballCore ρ n i).isClosed).isOpen_compl
    have hyZ : y ∈ Z := fun hy => h <| by
      obtain ⟨i, v, -, hv⟩ := mem_iUnion.1 hy
      exact ⟨i, v, hv⟩
    obtain ⟨g, hsrc, htgt, heq⟩ := exists_outerChart hg hM hZo ⟨y, hyZ⟩ fun i =>
      disjoint_compl_left.mono_right (subset_iUnion (T.ballCore ρ n) i)
    refine ⟨g.symm, OpenPartialHomeomorph.ofSet Z hZo, hyZ, htgt, hsrc, fun x hx => ?_,
      fun z hz => ?_⟩
    · have := heq _ (g.map_target hx)
      rw [g.right_inv hx] at this
      exact this.symm
    · exact mem_newBranch_iff_of_notMem hg fun i hi => hz (mem_iUnion.2 ⟨i, hi⟩)

include hg hM in
/-- A slab that misses the balls gives a standard slice. -/
theorem isStandardSlice_replacedCover {θ δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (hmiss : ∀ i, Disjoint (axisPoint '' segmentSlab θ δ) (range (T.ballMap ρ n i))) :
    IsStandardSlice (T.replacedCover ρ n ψ σ) (T.newBranch ρ n) θ δ := by
  have hcore : ∀ i, Disjoint (axisPoint '' segmentSlab θ δ) (T.ballCore ρ n i) := fun i =>
    (hmiss i).mono_right (image_subset_range _ _)
  have hne : (axisPoint '' segmentSlab θ δ).Nonempty :=
    ⟨_, (0, θ), ⟨Metric.self_subset_thickening hδ _ ⟨0, by norm_num, by simp⟩,
      by linarith, by linarith⟩, rfl⟩
  obtain ⟨g, hsrc, htgt, heq⟩ := exists_outerChart hg hM
    (isLocalDiffeomorph_axisPoint.isOpenMap _
      (isOpen_thickening.prod isOpen_Ioo)) hne hcore
  refine (isStandardSlice_cubicCover hδ hδπ).of_preimage_homeomorph g hsrc.ge heq htgt.ge ?_
  ext y
  refine and_congr_left fun hy => mem_newBranch_iff_of_notMem hg fun i => ?_
  exact disjoint_left.1 (hcore i) hy

end Tubes.IsGoodRadius

end LiftedLink

end BranchedCover
