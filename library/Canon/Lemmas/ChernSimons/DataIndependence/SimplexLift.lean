/-
Lifts of smooth simplices to smooth principal bundles.
-/
import Canon.Lemmas.Gauge.BundleBase
import Canon.Lemmas.Geometry.Manifold.ClosedFormBoundary

/-!
# Lifts of smooth simplices to principal bundles

A smooth map from a vector space to the base of a smooth principal bundle lifts over every box.
Two lifts over boxes that overlap differ by a smooth map to the group.  This map extends from the
overlap to one of the two boxes, since the overlap is a smooth retract of it, and so the lifts can
be glued.  In particular every smooth simplex of the base lifts.

## Main results

* `PrincipalBundle.IsSmooth.exists_lift_Icc`: lifts over boxes.
* `PrincipalBundle.IsSmooth.exists_simplex_lift`: lifts of smooth simplices.
-/

open Bundle MulOpposite Set Topology
open scoped Manifold ContDiff

universe u

noncomputable section

namespace PrincipalBundle

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- The quotient of two smooth maps to the total space over the same map of the base is smooth. -/
theorem IsSmooth.contMDiffOn_of_smul_eq (hP : P.IsSmooth IM I I') {K : Set N} {s t : N → P.E}
    {g : N → G} (hs : ContMDiffOn IN I' ∞ s K) (ht : ContMDiffOn IN I' ∞ t K)
    (h : ∀ x ∈ K, op (g x) • s x = t x) : ContMDiffOn IN I ∞ g K := by
  intro x hx
  obtain ⟨e, hb, he, hes, -⟩ := hP.exists_trivialization (P.proj (s x))
  have h₁ : s x ∈ e.source := e.mem_source.2 hb
  have h₂ : t x ∈ e.source := e.mem_source.2 (by rwa [← h x hx, P.proj_smul])
  have hes' {p : P.E} (hp : p ∈ e.source) : ContMDiffAt I' I ∞ (fun q => (e q).2) p :=
    contMDiffAt_snd.comp p (hes.contMDiffAt (e.open_source.mem_nhds hp))
  refine (((hes' h₁).comp_contMDiffWithinAt x (hs x hx)).inv.mul
    ((hes' h₂).comp_contMDiffWithinAt x (ht x hx))).congr_of_eventuallyEq_of_mem ?_ hx
  filter_upwards [(hs x hx).continuousWithinAt.preimage_mem_nhdsWithin
    (e.open_source.mem_nhds h₁), self_mem_nhdsWithin] with y hy hyK
  change g y = (e (s y)).2⁻¹ * (e (t y)).2
  rw [← h y hyK, he _ hy, inv_mul_cancel_left]

/-- Lifts over two overlapping parts of a box can be glued. -/
theorem IsSmooth.exists_lift_Icc_of_overlap (hP : P.IsSmooth IM I I') {n : ℕ}
    {f : (Fin n → ℝ) → M} {a b : Fin n → ℝ} {i : Fin n} {u v : ℝ} (hau : a i ≤ u) (huv : u < v)
    (hvb : v ≤ b i)
    (h₁ : ∃ s : (Fin n → ℝ) → P.E, ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I' ∞ s (Icc a b ∩ {x | x i ≤ v}) ∧
      ∀ x ∈ Icc a b ∩ {x | x i ≤ v}, P.proj (s x) = f x)
    (h₂ : ∃ s : (Fin n → ℝ) → P.E, ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I' ∞ s (Icc a b ∩ {x | u ≤ x i}) ∧
      ∀ x ∈ Icc a b ∩ {x | u ≤ x i}, P.proj (s x) = f x) :
    ∃ s : (Fin n → ℝ) → P.E, ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I' ∞ s (Icc a b) ∧
      ∀ x ∈ Icc a b, P.proj (s x) = f x := by
  obtain ⟨s, hs, hsf⟩ := h₁
  obtain ⟨t, ht, htf⟩ := h₂
  have hex : ∀ x ∈ Icc a b ∩ {x | x i ≤ v} ∩ {x | u ≤ x i}, ∃ g : G, op g • t x = s x := fun x hx =>
    P.exists_smul_eq ((htf x ⟨hx.1.1, hx.2⟩).trans (hsf x hx.1).symm)
  choose! g hg using hex
  have hgs : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ g (Icc a b ∩ {x | x i ≤ v} ∩ {x | u ≤ x i}) :=
    hP.contMDiffOn_of_smul_eq (ht.mono fun x hx => ⟨hx.1.1, hx.2⟩) (hs.mono inter_subset_left) hg
  obtain ⟨m, hm⟩ : ∃ m, m = (u + v) / 2 := ⟨_, rfl⟩
  let β : ContDiffBump m := ⟨(v - u) / 4, (v - u) / 2, by linarith, by linarith⟩
  let ρ : (Fin n → ℝ) → Fin n → ℝ := fun x => Function.update x i (m + β (x i) * (x i - m))
  have hρ : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ ρ := by
    refine (contDiff_pi.2 fun j => ?_).contMDiff
    by_cases hj : j = i
    · subst hj
      simp only [ρ, Function.update_self]
      exact contDiff_const.add ((β.contDiff.comp (contDiff_apply ℝ ℝ j)).mul
        ((contDiff_apply ℝ ℝ j).sub contDiff_const))
    · simp only [ρ, Function.update_of_ne hj]
      exact contDiff_apply ℝ ℝ j
  have hρm (x : Fin n → ℝ) (hx : |x i - m| < (v - u) / 4) : ρ x = x := by
    have h1 : β (x i) = 1 := β.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq]; exact hx.le)
    simp only [ρ, h1, one_mul, add_sub_cancel, Function.update_eq_self]
  have hρK (x : Fin n → ℝ) (hx : x ∈ Icc a b) :
      ρ x ∈ Icc a b ∩ {x | x i ≤ v} ∩ {x | u ≤ x i} := by
    have hy : |β (x i) * (x i - m)| ≤ (v - u) / 2 := by
      rcases le_or_gt ((v - u) / 2) |x i - m| with h | h
      · rw [β.zero_of_le_dist (by rwa [Real.dist_eq]), zero_mul, abs_zero]
        linarith
      · rw [abs_mul, abs_of_nonneg β.nonneg]
        exact (mul_le_of_le_one_left (abs_nonneg _) β.le_one).trans h.le
    obtain ⟨hy₁, hy₂⟩ := abs_le.1 hy
    have hu : u ≤ m + β (x i) * (x i - m) := by linarith
    have hv : m + β (x i) * (x i - m) ≤ v := by linarith
    refine ⟨⟨⟨le_update_iff.2 ⟨hau.trans hu, fun j _ => hx.1 j⟩,
      update_le_iff.2 ⟨hv.trans hvb, fun j _ => hx.2 j⟩⟩, ?_⟩, ?_⟩
    · simpa [ρ] using hv
    · simpa [ρ] using hu
  classical
  refine ⟨fun x => if x i ≤ m then s x else op (g (ρ x)) • t x, fun x hx => ?_, fun x hx => ?_⟩
  · have hloc (y : Fin n → ℝ) (hy : y ∈ Icc a b) (hym : |y i - m| < (v - u) / 4) :
        op (g (ρ y)) • t y = s y := by
      rw [hρm y hym]
      have := abs_lt.1 hym
      exact hg y ⟨⟨hy, by simp only [mem_ofPred_eq]; linarith⟩,
        by simp only [mem_ofPred_eq]; linarith⟩
    rcases le_or_gt (x i) m with h | h
    · refine ((hs x ⟨hx, by simp only [mem_ofPred_eq]; linarith⟩).mono_of_mem_nhdsWithin
        (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          (((continuous_apply i).tendsto x).eventually_le_const
            (by linarith : x i < v))))).congr_of_eventuallyEq_of_mem ?_ hx
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (((continuous_apply i).tendsto x).eventually_lt_const
          (by linarith : x i < m + (v - u) / 4))] with y hy hyi
      split_ifs with hym
      · rfl
      · exact hloc y hy (abs_lt.2 ⟨by linarith, by linarith⟩)
    · have ht' : ContMDiffWithinAt 𝓘(ℝ, Fin n → ℝ) I' ∞ t (Icc a b) x :=
        (ht x ⟨hx, by simp only [mem_ofPred_eq]; linarith⟩).mono_of_mem_nhdsWithin
          (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
            (((continuous_apply i).tendsto x).eventually_const_le (by linarith : u < x i))))
      refine (hP.contMDiff_smul.contMDiffAt.comp_contMDiffWithinAt x (ht'.prodMk
        ((hgs (ρ x) (hρK x hx)).comp x hρ.contMDiffAt.contMDiffWithinAt
          hρK))).congr_of_eventuallyEq_of_mem ?_ hx
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (((continuous_apply i).tendsto x).eventually_const_lt
          (by linarith : m - (v - u) / 4 < x i))] with y hy hyi
      split_ifs with hym
      · exact (hloc y hy (abs_lt.2 ⟨by linarith, by linarith⟩)).symm
      · rfl
  · simp only
    split_ifs with h
    · exact hsf x ⟨hx, by simp only [mem_ofPred_eq]; linarith⟩
    · rw [P.proj_smul]
      exact htf x ⟨hx, by simp only [mem_ofPred_eq]; linarith⟩

/-- **A map to the base of a smooth principal bundle lifts over every box.** -/
theorem IsSmooth.exists_lift_Icc (hP : P.IsSmooth IM I I') {n : ℕ} {f : (Fin n → ℝ) → M}
    (hf : ContMDiff 𝓘(ℝ, Fin n → ℝ) IM ∞ f) (a b : Fin n → ℝ) :
    ∃ s : (Fin n → ℝ) → P.E, ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I' ∞ s (Icc a b) ∧
      ∀ x ∈ Icc a b, P.proj (s x) = f x := by
  have hmono {K L : Set (Fin n → ℝ)} (hKL : K ⊆ L) (h : ∃ s : (Fin n → ℝ) → P.E,
      ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I' ∞ s L ∧ ∀ x ∈ L, P.proj (s x) = f x) :
      ∃ s : (Fin n → ℝ) → P.E, ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I' ∞ s K ∧
        ∀ x ∈ K, P.proj (s x) = f x :=
    h.imp fun s hs => ⟨hs.1.mono hKL, fun x hx => hs.2 x (hKL hx)⟩
  have hloc (x : Fin n → ℝ) : ∃ W : Set (Fin n → ℝ), IsOpen W ∧ x ∈ W ∧
      ∃ s : (Fin n → ℝ) → P.E, ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I' ∞ s W ∧
        ∀ x ∈ W, P.proj (s x) = f x := by
    obtain ⟨p, hp⟩ := P.surjective_proj (f x)
    obtain ⟨U, s, hU, hpU, hs, -, hsU⟩ := hP.exists_section p
    exact ⟨f ⁻¹' U, hU.preimage hf.continuous, by rwa [mem_preimage, ← hp], s ∘ f,
      hs.comp hf.contMDiffOn fun _ h => h, fun y hy => hsU _ hy⟩
  choose W hW hxW hsW using hloc
  obtain ⟨δ, hδ, hδW⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := a) (b := b)) hW
    fun x _ => mem_iUnion.2 ⟨x, hxW x⟩
  suffices ∀ (S : Finset (Fin n)) (a' b' : Fin n → ℝ), a ≤ a' → b' ≤ b →
      (∀ j ∉ S, b' j - a' j < δ) → ∃ s : (Fin n → ℝ) → P.E,
        ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I' ∞ s (Icc a' b') ∧ ∀ x ∈ Icc a' b', P.proj (s x) = f x from
    this Finset.univ a b le_rfl le_rfl fun j hj => absurd (Finset.mem_univ j) hj
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro a' b' ha hb hd
    by_cases hab : a' ≤ b'
    · obtain ⟨x, hx⟩ := hδW a' ⟨ha, hab.trans hb⟩
      refine hmono (fun y hy => hx ?_) (hsW x)
      rw [Metric.mem_ball, dist_pi_lt_iff hδ]
      intro j
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hy.1 j))]
      exact (sub_le_sub_right (hy.2 j) _).trans_lt (hd j (Finset.notMem_empty j))
    · rw [Icc_eq_empty hab]
      exact hmono (empty_subset _) (hsW a)
  | insert i S hi ih =>
    suffices ∀ (N : ℕ) (a' b' : Fin n → ℝ), a ≤ a' → b' ≤ b →
        (∀ j ∉ insert i S, b' j - a' j < δ) → b' i - a' i ≤ N * (δ / 4) →
        ∃ s : (Fin n → ℝ) → P.E, ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I' ∞ s (Icc a' b') ∧
          ∀ x ∈ Icc a' b', P.proj (s x) = f x by
      intro a' b' ha hb hd
      obtain ⟨N, hN⟩ := exists_nat_ge ((b' i - a' i) / (δ / 4))
      exact this N a' b' ha hb hd ((div_le_iff₀ (by linarith)).1 hN)
    intro N
    induction N with
    | zero =>
      intro a' b' ha hb hd h0
      refine ih a' b' ha hb fun j hj => ?_
      by_cases hji : j = i
      · subst hji
        have : b' j - a' j ≤ 0 := by simpa using h0
        linarith
      · exact hd j (by simp [hji, hj])
    | succ N ihN =>
      intro a' b' ha hb hd hN
      by_cases hδi : b' i - a' i < δ
      · refine ih a' b' ha hb fun j hj => ?_
        by_cases hji : j = i
        · subst hji; exact hδi
        · exact hd j (by simp [hji, hj])
      · push_cast at hN
        refine hP.exists_lift_Icc_of_overlap (i := i) (u := b' i - δ / 2) (v := b' i - δ / 4)
          (by linarith) (by linarith) (by linarith)
          (hmono (L := Icc a' (Function.update b' i (b' i - δ / 4))) ?_
            (ihN a' _ ha ?_ ?_ ?_))
          (hmono (L := Icc (Function.update a' i (b' i - δ / 2)) b') ?_
            (ih _ b' ?_ hb ?_))
        · exact fun x hx => ⟨hx.1.1, le_update_iff.2 ⟨hx.2, fun j _ => hx.1.2 j⟩⟩
        · exact update_le_iff.2 ⟨by linarith [hb i], fun j _ => hb j⟩
        · intro j hj
          have hji : j ≠ i := fun h => hj (by simp [h])
          rw [Function.update_of_ne hji]
          exact hd j hj
        · rw [Function.update_self]
          linarith
        · exact fun x hx => ⟨update_le_iff.2 ⟨hx.2, fun j _ => hx.1.1 j⟩, hx.1.2⟩
        · exact le_update_iff.2 ⟨by linarith [ha i], fun j _ => ha j⟩
        · intro j hj
          by_cases hji : j = i
          · subst hji
            rw [Function.update_self]
            linarith
          · rw [Function.update_of_ne hji]
            exact hd j (by simp [hji, hj])

/-- **Every smooth simplex of the base of a smooth principal bundle lifts.** -/
theorem IsSmooth.exists_simplex_lift (hP : P.IsSmooth IM I I') {k : ℕ}
    (σ : Manifold.SmoothSimplex IM M k) :
    ∃ τ : Manifold.SmoothSimplex I' P.E k, τ.map hP.contMDiff_proj = σ := by
  obtain ⟨f, hf, rfl⟩ := σ.exists_eq_map_inclusion
  obtain ⟨s, hs, hsf⟩ := hP.exists_lift_Icc hf (fun _ => -1) fun _ => 2
  have hO : {x : Fin (k + 1) → ℝ | ∀ i, x i ∈ Ioo (-1 : ℝ) 2} ⊆
      Icc (fun _ => (-1 : ℝ)) fun _ => 2 :=
    fun x hx => ⟨fun i => (hx i).1.le, fun i => (hx i).2.le⟩
  have hΔ : stdSimplex ℝ (Fin (k + 1)) ⊆ {x | ∀ i, x i ∈ Ioo (-1 : ℝ) 2} := fun x hx i =>
    ⟨by linarith [hx.1 i], by linarith [(mem_Icc_of_mem_stdSimplex hx i).2]⟩
  refine ⟨⟨fun x => s x.1, {x | ∀ i, x i ∈ Ioo (-1 : ℝ) 2}, s, ?_, hΔ, hs.mono hO, fun _ => rfl⟩,
    Subtype.ext (funext fun x => hsf x.1 (hO (hΔ x.2)))⟩
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)

end PrincipalBundle
