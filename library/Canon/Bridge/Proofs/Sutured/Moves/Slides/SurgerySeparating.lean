/-
One of the two candidates of a surgery separates the sides of the circle.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Slides.DiscParity
import Canon.Bridge.Proofs.Sutured.Moves.Slides.SurgeryCandidate
import Canon.Lemmas.FloerAnalysis.BP.DiscCircles

/-!
# A separating candidate

The rims of the discs of the two candidates of a surgery and of the disc inside the parallel
cancel in pairs away from the corners.  The last disc holds one centre of the circle and not the
other, so by parity one of the candidates does.

## Main results

* `Sutured.Slides.Capping.ShiftedArc.exists_separating`.
-/

open Set Filter Topology Function Metric Canon
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.Slides.Capping.ShiftedArc

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℝ, ℂ) ∞ X] [T2Space X]
  {n : ℕ} {γ : Fin n → Circle → X} {C : Capping γ}
  {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {d : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {ι : Type*}
  {g : ι → SimpleClosedCurve (𝓡 2) F} {b : SimpleClosedCurve (𝓡 2) F} {G : Type} [Group G]
  {ψ : C.Surface → C.Surface → G} (A : C.ShiftedArc d g b ψ)

/-- The disc of the capped surface inside the parallel. -/
def parallelDisc (z : ℂ) : C.Surface :=
  C.cap (A.index, A.side) (A.height * z)

omit [IsManifold 𝓘(ℝ, ℂ) ∞ X] [T2Space X] [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- It is a disc. -/
theorem isDiscMap_parallelDisc : IsDiscMap A.parallelDisc :=
  ⟨((C.contMDiff_cap _).continuous.comp (by fun_prop)).continuousOn,
    ((C.injective_cap _).comp
      (mul_right_injective₀ (Complex.ofReal_ne_zero.2 A.height_pos.ne'))).injOn⟩

omit [IsManifold 𝓘(ℝ, ℂ) ∞ X] [T2Space X] [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Its rim is the parallel. -/
theorem parallelDisc_sphere : A.parallelDisc '' sphere 0 1 =
    range fun t => C.level (A.index, A.side) (A.parallelPoint t) := by
  have h2 : ∀ w : ℂ, ‖w‖ = 1 → ‖(A.height : ℂ) * w‖ = A.height := fun w hw => by
    rw [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos A.height_pos]
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hw
    refine ⟨Complex.arg ((A.height : ℂ) * w) / (2 * Real.pi), congrArg (C.cap _) ?_⟩
    simpa only [parallelPoint, h2 w hw] using capPolar_arg (z := (A.height : ℂ) * w)
  · rintro ⟨t, rfl⟩
    refine ⟨capPolar (t, 1), by simp [norm_capPolar], congrArg (C.cap _) ?_⟩
    simp [capPolar, parallelPoint]

omit [IsManifold 𝓘(ℝ, ℂ) ∞ X] [IsManifold (𝓡 2) ∞ F] in
/-- **A separating candidate.** -/
theorem exists_separating (hγ : IsCompleteSystem γ) {u₀ u₁ r R : ℝ} (hu : u₀ < u₁)
    (hu' : u₁ < u₀ + 1) (hr : 0 ≤ r) (hrR : r < R) (hRh : R ≤ A.height)
    (hR : 2 * R < u₁ - u₀) (hR' : 2 * R < u₀ + 1 - u₁) (h₀ : A.parallel u₀ = b A.left)
    (h₁ : A.parallel u₁ = b A.right) {f : ℝ × ℝ → F} (hf : IsAnnularBand (𝓡 2) f)
    (hfb : hf.parallel 0 = b) {D₀ D₁ : ℂ → C.Surface} (hD₀ : IsDiscMap D₀) (hD₁ : IsDiscMap D₁)
    (hrim₀ : (D₀ '' sphere 0 1) \ A.cornerDiscs u₀ u₁ r =
      (A.arcImage ∪ A.levelImage u₀ u₁) \ A.cornerDiscs u₀ u₁ r)
    (hrim₁ : (D₁ '' sphere 0 1) \ A.cornerDiscs u₀ u₁ r =
      (A.arcImage ∪ A.levelImage u₁ (u₀ + 1)) \ A.cornerDiscs u₀ u₁ r)
    (hc₀ : ∀ p, C.centre p ∉ D₀ '' sphere 0 1) (hc₁ : ∀ p, C.centre p ∉ D₁ '' sphere 0 1) :
    (∃ s, C.centre (A.index, s) ∈ D₀ '' ball 0 1 ∧ C.centre (A.index, !s) ∉ D₀ '' ball 0 1) ∨
      ∃ s, C.centre (A.index, s) ∈ D₁ '' ball 0 1 ∧ C.centre (A.index, !s) ∉ D₁ '' ball 0 1 := by
  set p : Fin n × Bool := (A.index, A.side) with hp
  have hR0 : 0 < R := hr.trans_lt hrR
  set u : Bool → ℝ := fun j => bif j then u₁ else u₀
  have him : ∀ j, ∀ z ∈ closedBall (A.parallelPoint (u j)) r, 0 < z.im := fun j z hz => by
    have h := (Complex.abs_im_le_norm (z - A.parallelPoint (u j))).trans
      (mem_closedBall_iff_norm.1 hz)
    simp only [parallelPoint, Complex.sub_im, abs_le] at h
    linarith [h.1]
  have him' : ∀ j, ∀ z ∈ ball (A.parallelPoint (u j)) R, 0 < z.im := fun j z hz =>
    (A.im_mem hRh hz).1
  set U : Bool → Set C.Surface := fun j => C.level p '' ball (A.parallelPoint (u j)) R
  set B : Bool → Set C.Surface := fun j => C.level p '' closedBall (A.parallelPoint (u j)) r
  have hBc : ∀ j, IsClosed (B j) := fun j =>
    ((isCompact_closedBall _ _).image (C.continuous_level p)).isClosed
  have hUc : ∀ j, IsCompact (closure (U j)) := fun j =>
    ((isCompact_closedBall _ R).image (C.continuous_level p)).of_isClosed_subset isClosed_closure
      (closure_minimal (image_mono ball_subset_closedBall)
        ((isCompact_closedBall _ R).image (C.continuous_level p)).isClosed)
  have hre : ∀ j, ∀ z ∈ ball (A.parallelPoint (u j)) R, |z.re - u j| < R := fun j z hz => by
    simpa [parallelPoint] using
      (Complex.abs_re_le_norm (z - A.parallelPoint (u j))).trans_lt (mem_ball_iff_norm.1 hz)
  have hinj : ∀ j, InjOn (C.level p) (ball (A.parallelPoint (u j)) R) := fun j z hz w hw e => by
    obtain ⟨h, m, hm⟩ := (C.level_eq_level_iff (him' j z hz) (him' j w hw)).1 e
    obtain ⟨a₁, a₂⟩ := abs_lt.1 (hre j z hz)
    obtain ⟨b₁, b₂⟩ := abs_lt.1 (hre j w hw)
    have e₁ : (m : ℝ) < 1 := by linarith
    have e₂ : (-1 : ℝ) < m := by linarith
    norm_cast at e₁ e₂
    obtain rfl : m = 0 := by omega
    exact Complex.ext (by simpa using hm.symm) h
  have hdis : Pairwise fun j k => Disjoint (U j) (U k) := fun j k hjk => by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    obtain ⟨-, m, hm⟩ := (C.level_eq_level_iff (him' k w hw) (him' j z hz)).1 e
    obtain ⟨a₁, a₂⟩ := abs_lt.1 (hre j z hz)
    obtain ⟨b₁, b₂⟩ := abs_lt.1 (hre k w hw)
    cases j <;> cases k
    · exact hjk rfl
    · have e₁ : (m : ℝ) < 0 := by simp only [u, cond_false, cond_true] at *; linarith
      have e₂ : (-1 : ℝ) < m := by simp only [u, cond_false, cond_true] at *; linarith
      norm_cast at e₁ e₂
      omega
    · have e₁ : (m : ℝ) < 1 := by simp only [u, cond_false, cond_true] at *; linarith
      have e₂ : (0 : ℝ) < m := by simp only [u, cond_false, cond_true] at *; linarith
      norm_cast at e₁ e₂
      omega
    · exact hjk rfl
  have hann : ∀ j, IsPreconnected (U j \ B j) := fun j => by
    rw [show U j \ B j =
        C.level p '' (ball (A.parallelPoint (u j)) R \ closedBall (A.parallelPoint (u j)) r) from
      ((hinj j).image_sdiff_subset (closedBall_subset_ball hrR)).symm]
    exact (FloerAnalysis.BP.isPreconnected_ball_diff_closedBall _ hr).image _
      (C.continuous_level p).continuousOn
  -- closed corners in the model
  set Sc : Set F := C.bandPoint d p ''
    (closedBall (A.parallelPoint u₀) r ∪ closedBall (A.parallelPoint u₁) r)
  have hSc : IsClosed Sc := (((isCompact_closedBall _ _).union (isCompact_closedBall _ _)).image
    (C.continuous_bandPoint d p)).isClosed
  have hScB : ∀ x, d x ∈ Sc → ∃ j, C.incl x ∈ B j := by
    rintro x ⟨z, hz, e⟩
    obtain ⟨j, hj⟩ : ∃ j, z ∈ closedBall (A.parallelPoint (u j)) r :=
      hz.elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
    refine ⟨j, z, hj, ?_⟩
    rw [← (C.incl_symm_bandPoint d p (him j z hj)).2, e, d.symm_apply_apply]
  have hcorner : A.corners u₀ u₁ r ⊆ Sc :=
    image_mono (union_subset_union ball_subset_closedBall ball_subset_closedBall)
  have hWB : ∀ y, (∀ j, y ∉ B j) → y ∉ A.cornerDiscs u₀ u₁ r := by
    rintro _ hy ⟨z, hz | hz, rfl⟩
    · exact hy false ⟨z, ball_subset_closedBall hz, rfl⟩
    · exact hy true ⟨z, ball_subset_closedBall hz, rfl⟩
  have hlev : ∀ t, d.symm (A.parallel t) ∉ ⋃ i, range (γ i) ∧
      C.incl (d.symm (A.parallel t)) = C.level p (A.parallelPoint t) := fun t =>
    C.incl_symm_bandPoint d p (z := A.parallelPoint t) A.height_pos
  have hper : ∀ t, C.level p (A.parallelPoint (t + 1)) = C.level p (A.parallelPoint t) := fun t =>
    (C.level_eq_level_iff A.height_pos A.height_pos).2 ⟨rfl, -1, by simp [parallelPoint]⟩
  -- what a chart off a closed set of the model misses
  have hoff : ∀ {h : ℝ × ℝ → C.Surface} {S : Set F}, Sc ⊆ S →
      (∀ q, ∃ x ∉ ⋃ i, range (γ i), h q = C.incl x ∧ d x ∉ S) →
      Disjoint (range h) (A.cornerDiscs u₀ u₁ r) ∧
      (∀ t, A.parallel t ∈ S → C.level p (A.parallelPoint t) ∉ range h) ∧
      (b.toFun '' Icc A.left A.right ⊆ S → Disjoint (range h) A.arcImage) := by
    intro h S hS hq
    refine ⟨disjoint_left.2 ?_, fun t ht => ?_, fun hb => disjoint_left.2 ?_⟩
    · rintro _ ⟨q, rfl⟩ hW
      obtain ⟨x, hx, e, hxS⟩ := hq q
      rw [e, A.incl_mem_cornerDiscs_iff (hrR.le.trans hRh) hx] at hW
      exact hxS (hS (hcorner hW))
    · rintro ⟨q, e'⟩
      obtain ⟨x, hx, e, hxS⟩ := hq q
      rw [← (hlev t).2, e] at e'
      exact hxS (by rwa [C.injOn_incl hx (hlev t).1 e', d.apply_symm_apply])
    · rintro _ ⟨q, rfl⟩ ⟨t, ht, e'⟩
      obtain ⟨x, hx, e, hxS⟩ := hq q
      rw [e] at e'
      refine hxS (hb ⟨t, Ioo_subset_Icc_self ht, ?_⟩)
      rw [← C.injOn_incl (A.symm_notMem (Ioo_subset_Icc_self ht)) hx e', d.apply_symm_apply]
  have hrimEq : ∀ {h : ℝ × ℝ → C.Surface} {D : ℂ → C.Surface} {P : Set C.Surface},
      Disjoint (range h) (A.cornerDiscs u₀ u₁ r) →
      (D '' sphere 0 1) \ A.cornerDiscs u₀ u₁ r = P \ A.cornerDiscs u₀ u₁ r →
      range h ∩ D '' sphere 0 1 = range h ∩ P := fun {h D P} hd e => by
    ext y
    exact ⟨fun ⟨hy, hy'⟩ => ⟨hy, (e.subset ⟨hy', disjoint_left.1 hd hy⟩).1⟩,
      fun ⟨hy, hy'⟩ => ⟨hy, (e.symm.subset ⟨hy', disjoint_left.1 hd hy⟩).1⟩⟩
  have hrim₂ := A.parallelDisc_sphere
  -- the three local pictures
  have harc : ∀ y ∈ A.arcImage, (∀ j, y ∉ B j) →
      ∃ h : ℝ × ℝ → C.Surface, IsOpenEmbedding h ∧ h (0, 0) = y ∧ ∃ l : Fin 3,
        Disjoint (range h) (![D₀, D₁, A.parallelDisc] l '' sphere 0 1) ∧
          ∀ l', l' ≠ l → range h ∩ ![D₀, D₁, A.parallelDisc] l' '' sphere 0 1 =
            h '' {q | q.2 = 0} := by
    rintro _ ⟨t, ht, rfl⟩ hy
    have htS : b t ∉ Sc ∪ A.parallel.range := by
      rintro (h | h)
      · obtain ⟨j, hj⟩ := hScB (d.symm (b t)) (by rwa [d.apply_symm_apply])
        exact hy j hj
      · exact A.free t ht h
    obtain ⟨h, hh, h0, hq, hline⟩ := A.exists_arcChart hf hfb
      (hSc.union A.parallel.isCompact_range.isClosed) ht htS
    obtain ⟨hd₁, hd₂, -⟩ := hoff subset_union_left hq
    have hd₃ : ∀ t, C.level p (A.parallelPoint t) ∉ range h := fun t => hd₂ t (Or.inr ⟨t, rfl⟩)
    have hpiece : ∀ x₀ x₁, range h ∩ (A.arcImage ∪ A.levelImage x₀ x₁) = h '' {q | q.2 = 0} := by
      intro x₀ x₁
      rw [inter_union_distrib_left, hline, union_eq_left]
      rintro _ ⟨hy, u, -, rfl⟩
      exact absurd hy (hd₃ u)
    refine ⟨h, hh, h0, 2, disjoint_right.2 ?_, fun l' hl' => ?_⟩
    · show ∀ y ∈ A.parallelDisc '' sphere 0 1, y ∉ range h
      rw [hrim₂]
      rintro _ ⟨u, rfl⟩
      exact hd₃ u
    · fin_cases l'
      · exact (hrimEq hd₁ hrim₀).trans (hpiece _ _)
      · exact (hrimEq hd₁ hrim₁).trans (hpiece _ _)
      · exact absurd rfl hl'
  have hpiece : ∀ (x₀ x₁ y₀ y₁ : ℝ) (D D' : ℂ → C.Surface), x₁ ≤ x₀ + 1 →
      (D '' sphere 0 1) \ A.cornerDiscs u₀ u₁ r =
        (A.arcImage ∪ A.levelImage x₀ x₁) \ A.cornerDiscs u₀ u₁ r →
      (D' '' sphere 0 1) \ A.cornerDiscs u₀ u₁ r =
        (A.arcImage ∪ A.levelImage y₀ y₁) \ A.cornerDiscs u₀ u₁ r →
      A.parallel.toFun '' Ioo y₀ y₁ ⊆ A.parallel.toFun '' Icc x₁ (x₀ + 1) →
      (∀ t ∈ Ioo x₀ x₁, A.parallel t ∉ A.parallel.toFun '' Icc x₁ (x₀ + 1)) →
      (∀ t, A.parallel t ∈ A.parallel.toFun '' Icc x₁ (x₀ + 1) ∨
        C.level p (A.parallelPoint t) ∈ A.levelImage x₀ x₁) →
      ∀ y ∈ A.levelImage x₀ x₁, (∀ j, y ∉ B j) →
        ∃ h : ℝ × ℝ → C.Surface, IsOpenEmbedding h ∧ h (0, 0) = y ∧
          Disjoint (range h) (D' '' sphere 0 1) ∧
          range h ∩ D '' sphere 0 1 = h '' {q | q.2 = 0} ∧
          range h ∩ A.parallelDisc '' sphere 0 1 = h '' {q | q.2 = 0} := by
    intro x₀ x₁ y₀ y₁ D D' hx' hD hD' hsub hsep hfull
    rintro _ ⟨t, ht, rfl⟩ hy
    set S := Sc ∪ b.toFun '' Icc A.left A.right ∪ A.parallel.toFun '' Icc x₁ (x₀ + 1)
    have hnSc : A.parallel t ∉ Sc := fun h => by
      obtain ⟨j, hj⟩ := hScB (d.symm (A.parallel t)) (by rwa [d.apply_symm_apply])
      rw [(hlev t).2] at hj
      exact hy j hj
    have htS : A.parallel t ∉ S := by
      rintro ((h | ⟨w, hw, e⟩) | h)
      · exact hnSc h
      · rcases hw.1.eq_or_lt with rfl | hw₀
        · exact hnSc ⟨_, Or.inl (mem_closedBall_self hr), h₀.trans e⟩
        rcases hw.2.eq_or_lt with rfl | hw₁
        · exact hnSc ⟨_, Or.inr (mem_closedBall_self hr), h₁.trans e⟩
        exact A.free w ⟨hw₀, hw₁⟩ ⟨t, e.symm⟩
      · exact hsep t ht h
    obtain ⟨h, hh, h0, hq, hline⟩ := A.exists_parallelChart (x₀ := x₀) (x₁ := x₁)
      ((hSc.union (isCompact_Icc.image b.contMDiff_toFun.continuous).isClosed).union
        (isCompact_Icc.image A.parallel.contMDiff_toFun.continuous).isClosed) hx' htS
      subset_union_right
    obtain ⟨hd₁, hd₂, hd₃⟩ := hoff (subset_union_left.trans subset_union_left) hq
    have hd₃' := hd₃ (subset_union_right.trans subset_union_left)
    refine ⟨h, hh, h0, disjoint_left.2 fun z hz hz' => ?_, ?_, ?_⟩
    · rcases (hD'.subset ⟨hz', disjoint_left.1 hd₁ hz⟩).1 with ha | ⟨w, hw, rfl⟩
      · exact disjoint_left.1 hd₃' hz ha
      · exact hd₂ w (Or.inr (hsub (mem_image_of_mem _ hw))) hz
    · rw [hrimEq hd₁ hD, inter_union_distrib_left, hd₃'.inter_eq, empty_union, hline]
    · rw [hrim₂, ← hline]
      ext z
      refine ⟨fun ⟨hz, w, hw⟩ => ⟨hz, ?_⟩, fun ⟨hz, w, _, hw⟩ => ⟨hz, w, hw⟩⟩
      subst hw
      exact (hfull w).resolve_left fun hm => hd₂ w (Or.inr hm) hz
  -- where a turn lies
  have hturn : ∀ t, ∃ t' ∈ Ico u₀ (u₀ + 1), A.parallel t' = A.parallel t ∧
      C.level p (A.parallelPoint t') = C.level p (A.parallelPoint t) := fun t => by
    obtain ⟨t', ht', e⟩ := A.parallel.periodic.exists_mem_Ico one_pos t u₀
    refine ⟨t', ht', e.symm, ?_⟩
    rw [← (hlev t).2, ← (hlev t').2, e]
  have hyends : ∀ t, (∀ j, C.level p (A.parallelPoint t) ∉ B j) → ∀ t',
      A.parallel t' = A.parallel t →
      t' ≠ u₀ ∧ t' ≠ u₁ := fun t hy t' e => by
    constructor <;> rintro rfl
    · exact hy false ⟨_, mem_closedBall_self hr, by rw [← (hlev _).2, ← (hlev t).2, ← e]; rfl⟩
    · exact hy true ⟨_, mem_closedBall_self hr, by rw [← (hlev _).2, ← (hlev t).2, ← e]; rfl⟩
  have hsepar : ∀ {x₀ x₁ : ℝ}, x₁ < x₀ + 1 →
      ∀ t ∈ Ioo x₀ x₁, A.parallel t ∉ A.parallel.toFun '' Icc x₁ (x₀ + 1) := by
    rintro x₀ x₁ hx' t ht ⟨w, hw, e⟩
    rcases hw.2.eq_or_lt with rfl | hw₁
    · rw [A.parallel.periodic] at e
      exact ht.1.ne (A.parallel.injOn_Ico x₀ ⟨le_rfl, lt_add_of_pos_right _ zero_lt_one⟩
        ⟨ht.1.le, ht.2.trans_le hx'.le⟩ e)
    · exact (ne_of_gt (ht.2.trans_le hw.1)) (A.parallel.injOn_Ico x₀
        ⟨(ht.1.le.trans ht.2.le).trans hw.1, hw₁⟩ ⟨ht.1.le, ht.2.trans_le hx'.le⟩ e)
  have hfull₀ : ∀ t, A.parallel t ∈ A.parallel.toFun '' Icc u₁ (u₀ + 1) ∨
      C.level p (A.parallelPoint t) ∈ A.levelImage u₀ u₁ := fun t => by
    obtain ⟨t', ht', e, e'⟩ := hturn t
    rcases lt_or_ge t' u₁ with h | h
    · rcases ht'.1.eq_or_lt with rfl | h'
      · exact Or.inl ⟨u₀ + 1, ⟨hu'.le, le_rfl⟩, (A.parallel.periodic u₀).trans e⟩
      · exact Or.inr ⟨t', ⟨h', h⟩, e'⟩
    · exact Or.inl ⟨t', ⟨h, ht'.2.le⟩, e⟩
  have hfull₁ : ∀ t, A.parallel t ∈ A.parallel.toFun '' Icc (u₀ + 1) (u₁ + 1) ∨
      C.level p (A.parallelPoint t) ∈ A.levelImage u₁ (u₀ + 1) := fun t => by
    obtain ⟨t', ht', e, e'⟩ := hturn t
    rcases le_or_gt t' u₁ with h | h
    · exact Or.inl ⟨t' + 1, ⟨add_le_add ht'.1 (by norm_num), add_le_add h (by norm_num)⟩,
        (A.parallel.periodic t').trans e⟩
    · exact Or.inr ⟨t', ⟨h, ht'.2⟩, e'⟩
  have hsub₀ : A.parallel.toFun '' Ioo u₁ (u₀ + 1) ⊆ A.parallel.toFun '' Icc u₁ (u₀ + 1) :=
    image_mono Ioo_subset_Icc_self
  have hsub₁ : A.parallel.toFun '' Ioo u₀ u₁ ⊆ A.parallel.toFun '' Icc (u₀ + 1) (u₁ + 1) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨t + 1, ⟨add_le_add ht.1.le (by norm_num), add_le_add ht.2.le (by norm_num)⟩,
        A.parallel.periodic t⟩
  have hlocal : ∀ y, (∀ j, y ∉ B j) → (∃ l, y ∈ ![D₀, D₁, A.parallelDisc] l '' sphere 0 1) →
      ∃ h : ℝ × ℝ → C.Surface, IsOpenEmbedding h ∧ h (0, 0) = y ∧ ∃ l : Fin 3,
        Disjoint (range h) (![D₀, D₁, A.parallelDisc] l '' sphere 0 1) ∧
          ∀ l', l' ≠ l → range h ∩ ![D₀, D₁, A.parallelDisc] l' '' sphere 0 1 =
            h '' {q | q.2 = 0} := by
    intro y hy hyl
    have hcases : y ∈ A.arcImage ∨ y ∈ A.levelImage u₀ u₁ ∨ y ∈ A.levelImage u₁ (u₀ + 1) := by
      obtain ⟨l, hl⟩ := hyl
      fin_cases l
      · exact (hrim₀.subset ⟨hl, hWB y hy⟩).1.imp_right Or.inl
      · exact (hrim₁.subset ⟨hl, hWB y hy⟩).1.imp_right Or.inr
      · obtain ⟨t, rfl⟩ := hrim₂.subset hl
        obtain ⟨t', ht', e, e'⟩ := hturn t
        obtain ⟨hne₀, hne₁⟩ := hyends t hy t' e
        rcases lt_or_gt_of_ne hne₁ with h | h
        · exact Or.inr (Or.inl ⟨t', ⟨lt_of_le_of_ne ht'.1 (Ne.symm hne₀), h⟩, e'⟩)
        · exact Or.inr (Or.inr ⟨t', ⟨h, ht'.2⟩, e'⟩)
    rcases hcases with h | h | h
    · exact harc y h hy
    · obtain ⟨h, hh, h0, hd, hl₀, hl₂⟩ := hpiece u₀ u₁ u₁ (u₀ + 1) D₀ D₁ hu'.le hrim₀ hrim₁ hsub₀
        (hsepar hu') hfull₀ y h hy
      refine ⟨h, hh, h0, 1, hd, fun l' hl' => ?_⟩
      fin_cases l'
      exacts [hl₀, absurd rfl hl', hl₂]
    · obtain ⟨h, hh, h0, hd, hl₁, hl₂⟩ := hpiece u₁ (u₀ + 1) u₀ u₁ D₁ D₀ (by linarith) hrim₁ hrim₀
        hsub₁ (hsepar (by linarith)) hfull₁ y h hy
      refine ⟨h, hh, h0, 0, hd, fun l' hl' => ?_⟩
      fin_cases l'
      exacts [absurd rfl hl', hl₁, hl₂]
  have hcU : ∀ s j, C.centre (A.index, s) ∉ U j := by
    rintro s j ⟨z, hz, e⟩
    rcases eq_or_ne s A.side with rfl | hs
    · have h := congrArg (‖·‖) (C.injective_cap _ e)
      simp only [norm_capPolar, norm_zero, abs_eq_zero] at h
      exact (him' j z hz).ne' h
    · exact disjoint_left.1 (C.disjoint_cap (show (A.index, s) ≠ p from fun h => hs (by
        simpa [hp] using congrArg Prod.snd h))) (mem_range_self 0) ⟨_, e⟩
  have hc₂ : ∀ s, C.centre (A.index, s) ∉ A.parallelDisc '' sphere 0 1 := by
    rintro s ⟨w, hw, e⟩
    rcases eq_or_ne s A.side with rfl | hs
    · have h := C.injective_cap _ e
      simp only [mul_eq_zero, Complex.ofReal_eq_zero, A.height_pos.ne', false_or] at h
      simp [h] at hw
    · exact disjoint_left.1 (C.disjoint_cap (show (A.index, s) ≠ p from fun h => hs (by
        simpa [hp] using congrArg Prod.snd h))) (mem_range_self 0) ⟨_, e⟩
  have hrimc : ∀ s (l : Fin 3),
      C.centre (A.index, s) ∉ ![D₀, D₁, A.parallelDisc] l '' sphere 0 1 := fun s l => by
    fin_cases l
    exacts [hc₀ _, hc₁ _, hc₂ s]
  obtain ⟨l, hl, hsep⟩ := exists_disc_separating C.hasPlaneCharts
    (g := ![D₀, D₁, A.parallelDisc]) (fun l => by
      fin_cases l
      exacts [hD₀, hD₁, A.isDiscMap_parallelDisc]) (U := U) (B := B)
    (fun j => C.isOpen_image_level p isOpen_ball (him' j)) hUc hBc
    (fun j => image_mono (closedBall_subset_ball hrR)) hdis hann hlocal
    (fun y => C.not_isCompact_component hγ y) (p := C.centre p) (q := C.centre (A.index, !A.side))
    (hcU _) (hcU _) (hrimc _) (hrimc _) ⟨0, by simp, by simp [parallelDisc, hp, centre]⟩
    (by
      rintro ⟨w, -, e⟩
      exact disjoint_left.1 (C.disjoint_cap (show (A.index, !A.side) ≠ p by simp [hp]))
        (mem_range_self 0) ⟨_, e⟩)
  fin_cases l
  · exact Or.inl (hsep.elim (fun h => ⟨A.side, h⟩)
      fun h => ⟨!A.side, h.1, by simpa [hp] using h.2⟩)
  · exact Or.inr (hsep.elim (fun h => ⟨A.side, h⟩)
      fun h => ⟨!A.side, h.1, by simpa [hp] using h.2⟩)
  · exact absurd rfl hl

end Sutured.Slides.Capping.ShiftedArc

end
