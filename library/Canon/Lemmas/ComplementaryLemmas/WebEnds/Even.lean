import Canon.Lemmas.ComplementaryLemmas.WebEnds.Star
import Canon.Lemmas.SurfaceDiagram.LocalModels

/-!
# The number of ends of a web is even

A compact subset of a surface that is near each of its points an arc, a crossing of two arcs or the
end of an arc has an even number of ends.
-/

open Set Topology Skein Skein.SurfaceDiagram
open scoped Manifold ContDiff

namespace ComplementaryLemmas.WebEnds

variable {F : Type*} [TopologicalSpace F] {K : Set F}

/-- A star in a model set `M` is carried to the subset `K` of a space by a chart in which `K` is
`M`. -/
theorem nonempty_star_of_chart {E : Type*} [TopologicalSpace E]
    (e : OpenPartialHomeomorph F E) {p : K} (hp : (p : F) ∈ e.source) {M : Set E}
    (hK : ∀ q ∈ e.source, (q ∈ K ↔ e q ∈ M)) {n : ℕ} (ray : Fin n → ℝ → E)
    (hc : ∀ i, Continuous (ray i)) (h0 : ∀ i, ray i 0 = e p) (hM : ∀ i, ∀ t ≥ 0, ray i t ∈ M)
    (hinj : ∀ i j, ∀ s ≥ 0, ∀ t ≥ 0, ray i s = ray j t → s = t ∧ (s = 0 ∨ i = j))
    (hopen : ∀ r > 0, ∃ U, IsOpen U ∧ M ∩ U = insert (e p) (⋃ i, ray i '' Ioo 0 r)) :
    Nonempty (Star p n) := by
  obtain ⟨r, hr, hrt⟩ : ∃ r > 0, ∀ i, ∀ t ∈ Icc 0 r, ray i t ∈ e.target := by
    have h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, ray i t ∈ e.target :=
      Filter.eventually_all.2 fun i => (hc i).continuousAt.eventually
        (e.open_target.mem_nhds (by rw [h0]; exact e.map_source hp))
    obtain ⟨r, hr, h⟩ := exists_Ico_subset_of_mem_nhds h ⟨1, one_pos⟩
    exact ⟨r / 2, half_pos hr, fun i t ht => h ⟨ht.1, ht.2.trans_lt (half_lt_self hr)⟩ i⟩
  let τ : ℝ → ℝ := fun t => r * projIcc 0 1 zero_le_one t
  have hτ : Continuous τ := continuous_const.mul (continuous_subtype_val.comp continuous_projIcc)
  have hτI (t : ℝ) : τ t ∈ Icc 0 r := ⟨mul_nonneg hr.le (projIcc 0 1 zero_le_one t).2.1,
    mul_le_of_le_one_right hr.le (projIcc 0 1 zero_le_one t).2.2⟩
  have hτ' {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : τ t = r * t := by
    simp only [τ, projIcc_of_mem zero_le_one ht]
  have hmem (i : Fin n) (t : ℝ) : e.symm (ray i (τ t)) ∈ K := by
    have := hrt i _ (hτI t)
    rw [hK _ (e.map_target this), e.right_inv this]
    exact hM i _ (hτI t).1
  refine ⟨⟨fun i t => ⟨e.symm (ray i (τ t)), hmem i t⟩, fun i => ?_, fun i => ?_, ?_, ?_⟩⟩
  · exact (e.continuousOn_symm.comp_continuous ((hc i).comp hτ)
      fun t => hrt i _ (hτI t)).subtype_mk _
  · refine Subtype.ext ?_
    simp only [hτ' (left_mem_Icc.2 zero_le_one), mul_zero, h0, e.left_inv hp]
  · intro i j s t hs ht h
    have h' := hinj i j _ (hτI s).1 _ (hτI t).1
      (e.symm.injOn (hrt i _ (hτI s)) (hrt j _ (hτI t)) (congrArg Subtype.val h))
    rw [hτ' hs, hτ' ht] at h'
    exact ⟨mul_left_cancel₀ hr.ne' h'.1,
      h'.2.imp_left fun h => (mul_eq_zero.1 h).resolve_left hr.ne'⟩
  · intro s hs
    obtain ⟨U, hU, hMU⟩ := hopen (r * s) (mul_pos hr hs.1)
    convert (e.isOpen_inter_preimage hU).preimage (continuous_subtype_val (p := (· ∈ K))) using 1
    ext q
    have hτs {t : ℝ} (ht : t ∈ Ioo 0 s) : τ t = r * t := hτ' ⟨ht.1.le, ht.2.le.trans hs.2⟩
    simp only [mem_insert_iff, mem_iUnion, mem_preimage, mem_inter_iff]
    constructor
    · rintro (rfl | ⟨i, t, ht, rfl⟩)
      · exact ⟨hp, (hMU.ge (mem_insert _ _)).2⟩
      · have := hrt i _ (hτI t)
        refine ⟨e.map_target this, ?_⟩
        rw [e.right_inv this, hτs ht]
        exact (hMU.ge (.inr (mem_iUnion.2 ⟨i, _, ⟨mul_pos hr ht.1,
          mul_lt_mul_of_pos_left ht.2 hr⟩, rfl⟩))).2
    · rintro ⟨hq, hqU⟩
      rcases hMU.le ⟨(hK _ hq).1 q.2, hqU⟩ with h | h
      · exact .inl (Subtype.ext (e.injOn hq hp h))
      · obtain ⟨i, t, ht, h⟩ := mem_iUnion.1 h
        have ht' : t / r ∈ Ioo 0 s := ⟨div_pos ht.1 hr, (div_lt_iff₀' hr).2 ht.2⟩
        refine .inr ⟨i, t / r, ht', Subtype.ext ?_⟩
        change e.symm (ray i (τ (t / r))) = q
        rw [hτs ht', mul_div_cancel₀ _ hr.ne', h, e.left_inv hq]

/-- A point of the plane is given by its two coordinates. -/
theorem plane_ext {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y :=
  PiLp.ext fun i => by fin_cases i <;> assumption

/-- In a plane chart in which `K` is the union of the rays in `n` different directions the set `K`
is a star with `n` legs. -/
theorem nonempty_star_of_directions {p : K}
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (hp : (p : F) ∈ e.source)
    (h0 : e p = 0) {M : Set (EuclideanSpace ℝ (Fin 2))} (hK : ∀ q ∈ e.source, (q ∈ K ↔ e q ∈ M))
    {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin 2)) (hu : ∀ i, ‖u i‖ = 1)
    (hinj : Function.Injective u) (hM : ∀ x, x ∈ M ↔ ∃ i, ∃ t ≥ (0 : ℝ), x = t • u i) :
    Nonempty (Star p n) := by
  have hn (i : Fin n) {t : ℝ} (ht : 0 ≤ t) : ‖t • u i‖ = t := by
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg ht]
  refine nonempty_star_of_chart e hp hK (fun i t => t • u i)
    (fun i => continuous_id.smul continuous_const) (fun i => by rw [zero_smul, h0])
    (fun i t ht => (hM _).2 ⟨i, t, ht, rfl⟩) (fun i j s hs t ht h => ?_)
    fun r hr => ⟨Metric.ball 0 r, Metric.isOpen_ball, ?_⟩
  · have hst : s = t := by rw [← hn i hs, ← hn j ht, h]
    subst hst
    exact ⟨rfl, or_iff_not_imp_left.2 fun h' => hinj (smul_right_injective _ h' h)⟩
  · ext x
    simp only [mem_inter_iff, mem_ball_zero_iff, mem_insert_iff, mem_iUnion, h0]
    constructor
    · rintro ⟨hx, hxr⟩
      obtain ⟨i, t, ht, rfl⟩ := (hM x).1 hx
      rw [hn i ht] at hxr
      rcases ht.eq_or_lt with rfl | ht'
      · exact .inl (zero_smul ..)
      · exact .inr ⟨i, t, ⟨ht', hxr⟩, rfl⟩
    · rintro (rfl | ⟨i, t, ht, rfl⟩)
      · exact ⟨(hK p hp).1 p.2 |> h0.subst, by rwa [norm_zero]⟩
      · exact ⟨(hM _).2 ⟨i, t, ht.1.le, rfl⟩, by rw [hn i ht.1.le]; exact ht.2⟩

variable [ChartedSpace (EuclideanHalfSpace 2) F]

/-- At a point of an arc the set is a star with two legs. -/
theorem nonempty_star_of_isArcAt {p : K} (h : IsArcAt K p) : Nonempty (Star p 2) := by
  obtain ⟨e, -, hp, h0, hK⟩ := isArcAt_iff.1 h
  refine nonempty_star_of_directions e hp h0 (M := {x | x 1 = 0}) hK ![!₂[1, 0], !₂[-1, 0]]
    (fun i => ?_) (fun i j h => ?_) fun x => ⟨fun hx => ?_, ?_⟩
  · fin_cases i <;> simp [EuclideanSpace.norm_eq]
  · have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at this
  · rcases le_total 0 (x 0) with h | h
    · exact ⟨0, x 0, h, plane_ext (by simp) (by simpa using hx)⟩
    · exact ⟨1, -x 0, neg_nonneg.2 h, plane_ext (by simp) (by simpa using hx)⟩
  · rintro ⟨i, t, -, rfl⟩
    fin_cases i <;> simp

/-- At a crossing the set is a star with four legs. -/
theorem nonempty_star_of_isCrossingAt {p : K} {m : Filter.Germ (𝓝 (p : F)) Prop}
    (h : IsCrossingAt K p m) : Nonempty (Star p 4) := by
  obtain ⟨e, -, hp, h0, hK, -⟩ := isCrossingAt_iff.1 h
  refine nonempty_star_of_directions e hp h0 (M := {x | x 0 = 0 ∨ x 1 = 0}) hK
    ![!₂[1, 0], !₂[-1, 0], !₂[0, 1], !₂[0, -1]]
    (fun i => ?_) (fun i j h => ?_) fun x => ⟨?_, ?_⟩
  · fin_cases i <;> simp [EuclideanSpace.norm_eq]
  · have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0 + 2 * x 1) h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at this
  · rintro (hx | hx)
    · rcases le_total 0 (x 1) with h | h
      · exact ⟨2, x 1, h, plane_ext (by simpa using hx) (by simp)⟩
      · exact ⟨3, -x 1, neg_nonneg.2 h, plane_ext (by simpa using hx) (by simp)⟩
    · rcases le_total 0 (x 0) with h | h
      · exact ⟨0, x 0, h, plane_ext (by simp) (by simpa using hx)⟩
      · exact ⟨1, -x 0, neg_nonneg.2 h, plane_ext (by simp) (by simpa using hx)⟩
  · rintro ⟨i, t, -, rfl⟩
    fin_cases i <;> simp

/-- At the end of an arc the set is a star with one leg. -/
theorem nonempty_star_of_isEndAt {p : K} (h : IsEndAt K p) : Nonempty (Star p 1) := by
  obtain ⟨e, -, hp, h0, hK⟩ := isEndAt_iff.1 h
  refine nonempty_star_of_chart e hp (M := {z | z.1 1 = 0}) hK
    (fun _ t => ⟨!₂[|t|, 0], by simp⟩)
    (fun i => ?_) (fun i => ?_) (fun i t _ => ?_) (fun i j s hs t ht hst => ?_) fun r hr =>
    ⟨{z | z.1 0 < r}, isOpen_lt (by fun_prop) continuous_const, ?_⟩
  · exact Continuous.subtype_mk (by fun_prop) _
  · rw [h0]; exact Subtype.ext (plane_ext (by simp; rfl) (by simp; rfl))
  · simp
  · have h0 := congrArg (fun z : EuclideanHalfSpace 2 => z.1 0) hst
    simp only [abs_of_nonneg hs, abs_of_nonneg ht] at h0
    exact ⟨h0, .inr (Subsingleton.elim i j)⟩
  · ext z
    simp only [mem_inter_iff, mem_ofPred_eq, mem_insert_iff, mem_iUnion, h0]
    constructor
    · rintro ⟨h1, h2⟩
      rcases (show 0 ≤ z.1 0 from z.2).eq_or_lt with h | h
      · exact .inl (Subtype.ext (plane_ext h.symm h1))
      · exact .inr ⟨0, z.1 0, ⟨h, h2⟩, Subtype.ext (plane_ext (abs_of_pos h) h1.symm)⟩
    · rintro (rfl | ⟨i, t, ht, rfl⟩)
      · exact ⟨rfl, hr⟩
      · exact ⟨rfl, (abs_of_pos ht.1).trans_lt ht.2⟩

/-- **The number of ends is even.** A compact subset of a Hausdorff surface which is near each of
its points an arc, a crossing of two arcs or the end of an arc has finitely many ends, and their
number is even. -/
theorem even_ncard_isEndAt [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] (hK : IsCompact K)
    (h : ∀ p ∈ K, IsArcAt K p ∨ (∃ m, IsCrossingAt K p m) ∨ IsEndAt K p) :
    {p | IsEndAt K p}.Finite ∧ Even {p | IsEndAt K p}.ncard := by
  classical
  have hfin : {p | IsEndAt K p}.Finite := finite_setOf_isEndAt hK h
  refine ⟨hfin, ?_⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let n : K → ℕ := fun p => if IsEndAt K p then 1 else if IsArcAt K p then 2 else 4
  have hS (p : K) : Nonempty (Star p (n p)) := by
    by_cases h1 : IsEndAt K (p : F)
    · simp only [n, if_pos h1]; exact nonempty_star_of_isEndAt h1
    by_cases h2 : IsArcAt K (p : F)
    · simp only [n, if_neg h1, if_pos h2]; exact nonempty_star_of_isArcAt h2
    · simp only [n, if_neg h1, if_neg h2]
      obtain ⟨m, hm⟩ := ((h p p.2).resolve_left h2).resolve_right h1
      exact nonempty_star_of_isCrossingAt hm
  have hfin' : (((↑) : K → F) ⁻¹' {p | IsEndAt K p}).Finite :=
    Finite.preimage Subtype.val_injective.injOn hfin
  obtain ⟨V, hV, hV'⟩ := exists_even_sum (fun p => (hS p).some) hfin'.toFinset
  rw [← Finset.sum_sdiff hV, Nat.even_add] at hV'
  have h1 : ∑ p ∈ hfin'.toFinset, n p = {p | IsEndAt K p}.ncard := by
    have hn : ∀ p ∈ hfin'.toFinset, n p = 1 := fun p hp => if_pos (hfin'.mem_toFinset.1 hp)
    rw [Finset.sum_congr rfl hn, ← Finset.card_eq_sum_ones, ← ncard_eq_toFinset_card _ hfin',
      ncard_preimage_of_injective_subset_range Subtype.val_injective]
    exact fun p hp => ⟨⟨p, IsEndAt.mem hp⟩, rfl⟩
  rw [← h1]
  refine hV'.1 (Finset.even_sum _ fun p hp => ?_)
  have hp' : ¬ IsEndAt K (p : F) := fun h' =>
    (Finset.mem_sdiff.1 hp).2 (hfin'.mem_toFinset.2 h')
  simp only [n, if_neg hp']
  split_ifs <;> decide

end ComplementaryLemmas.WebEnds
