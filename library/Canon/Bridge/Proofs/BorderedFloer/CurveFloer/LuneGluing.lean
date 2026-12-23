/-
A face of a lune with models attached below its chords is a model of a lune.
-/
import Canon.Bridge.Proofs.BorderedFloer.CurveFloer.LuneModel
import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep

/-!
# Gluing models of lunes to a face

A face of an upper lune lies in the closed half plane under one arc of a transverse line, the peak,
less what is under finitely many arcs inside.  It meets the axis in the base interval and in
chords.  Models of lunes of the reflected line are squeezed into strips below the chords, and a
shear that is the identity over the base lifts the union into the half plane.  The result is a
model of the lune.

## Main definitions

* `BorderedFloer.CurveFloer.IsLuneFace`: the combinatorics of a face, in times of the line.

## Main results

* `BorderedFloer.CurveFloer.IsLuneFace.exists_model`: the glued model.
-/

open Complex Set Filter FloerAnalysis.CPT
open scoped Topology ContDiff Manifold

noncomputable section

namespace BorderedFloer.CurveFloer

/-- A face of an upper lune from the time `s` to the time `t` of the line `ℓ`.  The arcs are the
pieces of `ℓ` between the times `P o` and `Q o`, the peak for `o = none`; the chord `j` is the
interval from the crossing at `t' j` to that at `s' j`. -/
structure IsLuneFace {ι κ : Type*} (ℓ : ℝ → ℂ) (s t : ℝ) (s' t' : ι → ℝ) (P Q : Option κ → ℝ) :
    Prop where
  start_im : (ℓ s).im = 0
  end_im : (ℓ t).im = 0
  re_lt : (ℓ s).re < (ℓ t).re
  arc_im : ∀ o, (ℓ (P o)).im = 0 ∧ (ℓ (Q o)).im = 0
  arc_ne : ∀ o, P o ≠ Q o
  arc_pos : ∀ o, ∀ τ ∈ uIoo (P o) (Q o), 0 < (ℓ τ).im
  arc_ends : ∀ o τ, τ = P o ∨ τ = Q o → τ = s ∨ τ = t ∨ ∃ j, τ = s' j ∨ τ = t' j
  arc_disjoint : Pairwise fun o o' => Disjoint (uIcc (P o) (Q o)) (uIcc (P o') (Q o'))
  face_axis : uIcc (ℓ (P none)).re (ℓ (Q none)).re \
      ⋃ k : κ, uIoo (ℓ (P (some k))).re (ℓ (Q (some k))).re =
    Icc (ℓ s).re (ℓ t).re ∪ ⋃ j, Icc (ℓ (t' j)).re (ℓ (s' j)).re
  chord_le : ∀ j, (ℓ (t' j)).re ≤ (ℓ (s' j)).re
  chord_disjoint :
    Pairwise fun j j' => Disjoint (Icc (ℓ (t' j)).re (ℓ (s' j)).re) (Icc (ℓ (t' j')).re (ℓ (s' j')).re)
  chord_base : ∀ j, Disjoint (Icc (ℓ (t' j)).re (ℓ (s' j)).re) (Icc (ℓ s).re (ℓ t).re)
  cover : uIcc s t = (⋃ o, uIcc (P o) (Q o)) ∪ ⋃ j, uIcc (s' j) (t' j)
  child_disjoint : Pairwise fun j j' => Disjoint (uIcc (s' j) (t' j)) (uIcc (s' j') (t' j'))
  child_arc : ∀ j o, Disjoint (uIoo (s' j) (t' j)) (uIcc (P o) (Q o))
  child_ends : ∀ j, s ∉ uIcc (s' j) (t' j) ∧ t ∉ uIcc (s' j) (t' j)

/-- A point of an interval is an end or lies inside. -/
theorem eq_or_eq_or_mem_uIoo {a b τ : ℝ} (h : τ ∈ uIcc a b) : τ = a ∨ τ = b ∨ τ ∈ uIoo a b := by
  rcases le_total a b with hab | hab
  · rw [uIcc_of_le hab] at h
    rw [uIoo_of_le hab]
    rcases h.1.eq_or_lt with h1 | h1
    · exact .inl h1.symm
    · rcases h.2.eq_or_lt with h2 | h2
      · exact .inr (.inl h2)
      · exact .inr (.inr ⟨h1, h2⟩)
  · rw [uIcc_of_ge hab] at h
    rw [uIoo_of_ge hab]
    rcases h.1.eq_or_lt with h1 | h1
    · exact .inr (.inl h1.symm)
    · rcases h.2.eq_or_lt with h2 | h2
      · exact .inl h2
      · exact .inr (.inr ⟨h1, h2⟩)

/-- A linear map of the plane with nonzero determinant has no kernel. -/
theorem apply_ne_zero_of_planeDet_ne_zero {D : ℂ →L[ℝ] ℂ} (hD : planeDet D ≠ 0) {v : ℂ}
    (hv : v ≠ 0) : D v ≠ 0 := by
  intro h
  rw [apply_eq_re_im D v] at h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [real_smul, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_re, zero_im,
    zero_mul, sub_zero, add_zero] at hr hi
  refine hv (Complex.ext ?_ ?_)
  · have : v.re * planeDet D = 0 := by
      unfold planeDet
      linear_combination (D I).im * hr - (D I).re * hi
    exact (mul_eq_zero.1 this).resolve_right hD
  · have : v.im * planeDet D = 0 := by
      unfold planeDet
      linear_combination (D 1).re * hi - (D 1).im * hr
    exact (mul_eq_zero.1 this).resolve_right hD

/-- Finitely many disjoint intervals, all off a base interval, keep their distance. -/
theorem exists_gap {ι : Type*} [Finite ι] {a b : ι → ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hab : ∀ j, a j ≤ b j) (hd : Pairwise fun j j' => Disjoint (Icc (a j) (b j)) (Icc (a j') (b j')))
    (hb : ∀ j, Disjoint (Icc (a j) (b j)) (Icc x y)) :
    ∃ δ > 0, (∀ j j', j ≠ j' → b j + 3 * δ < a j' ∨ b j' + 3 * δ < a j) ∧
      ∀ j, b j + 3 * δ < x ∨ y + 3 * δ < a j := by
  have key : ∀ {p q r r' : ℝ}, p ≤ q → r ≤ r' → Disjoint (Icc p q) (Icc r r') → q < r ∨ r' < p :=
    fun {p q r r'} h h' hdis => by
      by_contra! hn
      exact disjoint_left.1 hdis (show max p r ∈ Icc p q from ⟨le_max_left _ _, max_le h hn.1⟩)
        ⟨le_max_right _ _, max_le hn.2 h'⟩
  have h1 : ∀ p q : ℝ, p < q → ∀ᶠ δ in 𝓝[>] (0 : ℝ), p + 3 * δ < q := fun p q hpq =>
    nhdsWithin_le_nhds (((by fun_prop : Continuous fun δ : ℝ => p + 3 * δ).tendsto' 0 p
      (by simp)).eventually_lt_const hpq)
  have e1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ jj : ι × ι, jj.1 ≠ jj.2 →
      b jj.1 + 3 * δ < a jj.2 ∨ b jj.2 + 3 * δ < a jj.1 := eventually_all.2 fun jj => by
    by_cases hne : jj.1 = jj.2
    · exact .of_forall fun δ h => absurd hne h
    · rcases key (hab _) (hab _) (hd hne) with h | h
      · exact (h1 _ _ h).mono fun δ hδ _ => .inl hδ
      · exact (h1 _ _ h).mono fun δ hδ _ => .inr hδ
  have e2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, b j + 3 * δ < x ∨ y + 3 * δ < a j :=
    eventually_all.2 fun j => by
      rcases key (hab _) hxy (hb j) with h | h
      · exact (h1 _ _ h).mono fun δ hδ => .inl hδ
      · exact (h1 _ _ h).mono fun δ hδ => .inr hδ
  obtain ⟨δ, ⟨h2, h3⟩, h4⟩ := ((e1.and e2).and self_mem_nhdsWithin).exists
  exact ⟨δ, h4, fun j j' h => h2 (j, j') h, h3⟩

variable {ι κ : Type*} [Finite ι] [Finite κ] {ℓ : ℝ → ℂ} {s t : ℝ} {s' t' : ι → ℝ}
  {P Q : Option κ → ℝ} {u : ι → ℝ → ℂ} {f : ι → ℂ → ℂ} {R : ι → Set ℂ}

omit [Finite ι] in
/-- The closed part of the half plane of a face: under the peak and not under an inner arc. -/
theorem IsLuneFace.exists_facePart (hℓ : IsTransverseLine ℓ) (hF : IsLuneFace ℓ s t s' t' P Q) :
    ∃ W : Set ℂ, IsCompact W ∧ W ⊆ closedUpper ∧
      (∀ z : ℂ, z.im = 0 →
        (z ∈ W ↔ z.re ∈ Icc (ℓ s).re (ℓ t).re ∪ ⋃ j, Icc (ℓ (t' j)).re (ℓ (s' j)).re)) ∧
      (∀ o, ℓ '' uIcc (P o) (Q o) ⊆ W) ∧
      (∀ z ∈ W, (∀ o, z ∉ ℓ '' uIcc (P o) (Q o)) → W ∈ 𝓝[closedUpper] z) ∧
      ∀ C : Set ℂ, Convex ℝ C → IsClosed C → ℓ '' uIcc s t ⊆ C → W ⊆ C := by
  classical
  have hA : ∀ o, Canon.PlaneCurves.IsHalfPlaneArc (timeArc ℓ (P o) (Q o)) := fun o =>
    isHalfPlaneArc_timeArc hℓ (hF.arc_ne o) (hF.arc_pos o) (hF.arc_im o).1 (hF.arc_im o).2
  choose G hG using fun o => exists_isArcRegion (hA o)
  have hcont : ∀ o, ContinuousOn (timeArc ℓ (P o) (Q o)) (Icc 0 1) := fun o =>
    (hℓ.contDiff.continuous.comp (by fun_prop)).continuousOn
  have himg : ∀ o, timeArc ℓ (P o) (Q o) '' Icc 0 1 = ℓ '' uIcc (P o) (Q o) := fun o =>
    image_timeArc ..
  have hup : ∀ o, timeArc ℓ (P o) (Q o) '' Icc 0 1 ⊆ closedUpper := fun o =>
    (hG o).image_subset.trans (hG o).subset_closedUpper
  have hdis : ∀ o o', o ≠ o' →
      Disjoint (timeArc ℓ (P o) (Q o) '' Icc 0 1) (timeArc ℓ (P o') (Q o') '' Icc 0 1) :=
    fun o o' h => by
      rw [himg, himg]
      exact (hF.arc_disjoint h).image hℓ.injective.injOn (subset_univ _) (subset_univ _)
  -- a crossing has only the times with its place
  have hfoot : ∀ {τ τ' : ℝ}, (ℓ τ).im = 0 → (ℓ τ').im = 0 → (ℓ τ).re = (ℓ τ').re → τ = τ' :=
    fun h h' he => hℓ.injective (Complex.ext he (h.trans h'.symm))
  -- the ends of the arcs are on the face
  have hend : ∀ o τ, τ = P o ∨ τ = Q o →
      (ℓ τ).re ∈ uIcc (ℓ (P none)).re (ℓ (Q none)).re \
        ⋃ k : κ, uIoo (ℓ (P (some k))).re (ℓ (Q (some k))).re := fun o τ hτ => by
    rw [hF.face_axis]
    rcases hF.arc_ends o τ hτ with rfl | rfl | ⟨j, hj⟩
    · exact .inl (left_mem_Icc.2 hF.re_lt.le)
    · exact .inl (right_mem_Icc.2 hF.re_lt.le)
    · refine .inr (mem_iUnion.2 ⟨j, ?_⟩)
      rcases hj with rfl | rfl
      exacts [right_mem_Icc.2 (hF.chord_le j), left_mem_Icc.2 (hF.chord_le j)]
  have hnot : ∀ (k : κ) o τ, o ≠ some k → τ = P o ∨ τ = Q o →
      (ℓ τ).re ∉ uIcc (ℓ (P (some k))).re (ℓ (Q (some k))).re := fun k o τ ho hτ hmem => by
    have hτim : (ℓ τ).im = 0 := by
      rcases hτ with rfl | rfl
      exacts [(hF.arc_im o).1, (hF.arc_im o).2]
    have hτo : τ ∈ uIcc (P o) (Q o) := by
      rcases hτ with rfl | rfl
      exacts [left_mem_uIcc, right_mem_uIcc]
    rcases eq_or_eq_or_mem_uIoo hmem with h | h | h
    · exact disjoint_left.1 (hF.arc_disjoint ho) hτo
        (hfoot hτim (hF.arc_im (some k)).1 h ▸ left_mem_uIcc)
    · exact disjoint_left.1 (hF.arc_disjoint ho) hτo
        (hfoot hτim (hF.arc_im (some k)).2 h ▸ right_mem_uIcc)
    · exact (hend o τ hτ).2 (mem_iUnion.2 ⟨k, h⟩)
  set W : Set ℂ :=
    {z | z ∈ G none ∧ ∀ k : κ, z ∈ G (some k) → z ∈ ℓ '' uIcc (P (some k)) (Q (some k))} with hW
  have hWG : W ⊆ G none := fun z hz => hz.1
  refine ⟨W, (hG none).isCompact.of_isClosed_subset ?_ hWG, hWG.trans (hG none).subset_closedUpper,
    fun z hz => ?_, fun o => ?_, fun z hz hno => ?_, fun C hC hCcl hsub => hWG.trans ?_⟩
  · refine isClosed_of_closure_subset fun z hz => ?_
    have hzG : z ∈ G none := (hG none).isCompact.isClosed.closure_subset (closure_mono hWG hz)
    refine ⟨hzG, fun k hk => ?_⟩
    by_contra hka
    have hn := (hG (some k)).mem_nhds z hk (himg (some k) ▸ hka)
    have hcl : IsClosed (ℓ '' uIcc (P (some k)) (Q (some k))) :=
      (isCompact_uIcc.image hℓ.contDiff.continuous).isClosed
    obtain ⟨U, hUo, hzU, hU⟩ := mem_nhdsWithin.1 hn
    obtain ⟨v, ⟨hvU, hvA⟩, hvW⟩ :=
      mem_closure_iff.1 hz _ (hUo.inter hcl.isOpen_compl) ⟨hzU, hka⟩
    exact hvA (hvW.2 k (hU ⟨hvU, (hG none).subset_closedUpper hvW.1⟩))
  · rw [← hF.face_axis, hW, mem_ofPred_eq, (hG none).mem_axis z hz, timeArc_zero, timeArc_one,
      Set.mem_sdiff, mem_iUnion]
    refine and_congr_right fun _ => ⟨fun h ⟨k, hk⟩ => ?_, fun h k hk => ?_⟩
    · have hk' := h k (((hG (some k)).mem_axis z hz).2 (by simpa using uIoo_subset_uIcc_self hk))
      obtain ⟨τ, hτ, rfl⟩ := hk'
      rcases eq_or_eq_or_mem_uIoo hτ with rfl | rfl | hi
      · exact left_notMem_uIoo hk
      · exact right_notMem_uIoo hk
      · exact (hF.arc_pos _ τ hi).ne' hz
    · have hk' : z.re ∈ uIcc (ℓ (P (some k))).re (ℓ (Q (some k))).re := by
        simpa using ((hG (some k)).mem_axis z hz).1 hk
      rcases eq_or_eq_or_mem_uIoo hk' with h1 | h1 | h1
      · exact ⟨_, left_mem_uIcc, Complex.ext h1.symm ((hF.arc_im _).1.trans hz.symm)⟩
      · exact ⟨_, right_mem_uIcc, Complex.ext h1.symm ((hF.arc_im _).2.trans hz.symm)⟩
      · exact absurd ⟨k, h1⟩ h
  · intro z hz
    rw [← himg] at hz
    refine ⟨?_, fun k hk => ?_⟩
    · cases o with
      | none => exact (hG none).image_subset hz
      | some k =>
        exact (hG none).arc_subset (hcont _) (hup _) (hdis _ _ (by simp))
          (by simpa using (hF.arc_im (some k)).1)
          (by simpa using (hend (some k) _ (.inl rfl)).1) hz
    · rcases eq_or_ne o (some k) with rfl | ho
      · exact himg (some k) ▸ hz
      · refine absurd hk (disjoint_left.1 ((hG (some k)).arc_disjoint (hcont o) (hup o)
          (hdis _ _ ho) (by simpa using (hF.arc_im o).1) ?_) hz)
        simpa using hnot k o _ ho (.inl rfl)
  · have h0 : G none ∈ 𝓝[closedUpper] z := (hG none).mem_nhds z hz.1 (himg none ▸ hno none)
    have hk : ∀ k : κ, (G (some k))ᶜ ∈ 𝓝[closedUpper] z := fun k =>
      nhdsWithin_le_nhds ((hG (some k)).isCompact.isClosed.isOpen_compl.mem_nhds
        fun hzk => hno (some k) (hz.2 k hzk))
    filter_upwards [h0, iInter_mem.2 hk] with v hv hvk
    exact ⟨hv, fun k hk' => absurd hk' (mem_iInter.1 hvk k)⟩
  · refine (hG none).subset_of_convex (by simpa using (hF.arc_im none).1) hC hCcl ?_
    rw [himg]
    exact (image_mono fun τ hτ => hF.cover.symm.subset (.inl (mem_iUnion.2 ⟨none, hτ⟩))).trans hsub

/-- **Gluing.** A face with models of the reflected line below its chords is a model of the lune. -/
theorem IsLuneFace.exists_model (hℓ : IsTransverseLine ℓ) (hF : IsLuneFace ℓ s t s' t' P Q)
    (hM : ∀ j, IsLuneModel (fun τ => -ℓ τ) (s' j) (t' j) (u j) (f j) (R j)) :
    ∃ (u₀ : ℝ → ℂ) (f₀ : ℂ → ℂ) (R₀ : Set ℂ), IsLuneModel ℓ s t u₀ f₀ R₀ := by
  classical
  set X := (ℓ s).re with hX
  set Y := (ℓ t).re with hY
  have hXY : X < Y := hF.re_lt
  set a : ι → ℝ := fun j => (ℓ (t' j)).re with ha
  set b : ι → ℝ := fun j => (ℓ (s' j)).re with hb
  have hab : ∀ j, a j < b j := fun j => by simpa using (hM j).re_lt
  obtain ⟨δ, hδ, hgap, hgap0⟩ := exists_gap hXY.le (fun j => (hab j).le) hF.chord_disjoint
    hF.chord_base
  choose w h S S' g hwδ hS using fun j => (hM j).exists_chordChart hδ
  -- the strips
  set strip : ι → Set ℝ := fun j => Icc (a j - w j) (b j + w j) with hstrip
  have huniq : ∀ {r j k}, r ∈ strip j → r ∈ strip k → j = k := fun {r j k} hj hk => by
    by_contra hne
    rcases hgap j k hne with h1 | h1 <;> linarith [hj.1, hj.2, hk.1, hk.2, hwδ j, hwδ k]
  -- the immersion before the shear
  set U₀ : Set ℂ := {z | ∀ j, z.re ∈ strip j → -(h j / 4) < z.im} with hU₀
  set U : ι → Set ℂ := fun j => {z | z.re ∈ Ioo (a j - w j) (b j + w j) ∧ z.im < h j / 3} with hU
  have hU₀o : IsOpen U₀ := by
    simp only [hU₀, ofPred_forall]
    refine isOpen_iInter_of_finite fun j => ?_
    simp only [imp_iff_not_or, ofPred_or]
    exact (isClosed_Icc.preimage continuous_re).isOpen_compl.union
      (isOpen_lt continuous_const continuous_im)
  have hUo : ∀ j, IsOpen (U j) := fun j =>
    (isOpen_Ioo.preimage continuous_re).inter (isOpen_lt continuous_im continuous_const)
  set φ : ℂ → ℂ := fun z =>
    if H : ∃ j, z.re ∈ strip j ∧ z.im ≤ 0 then g H.choose z else z with hφ
  have hφg : ∀ {z : ℂ} {j}, z.re ∈ strip j → z.im ≤ 0 → φ z = g j z := fun {z j} hj hz => by
    have H : ∃ j, z.re ∈ strip j ∧ z.im ≤ 0 := ⟨j, hj, hz⟩
    simp only [hφ, dif_pos H]
    rw [huniq H.choose_spec.1 hj]
  have hφid : ∀ {z : ℂ}, z ∈ U₀ → φ z = z := fun {z} hz => by
    simp only [hφ]
    split_ifs with H
    · refine (hS _).map_eq_self z H.choose_spec.1 ⟨?_, ?_⟩
      · linarith [hz _ H.choose_spec.1, (hS H.choose).height_pos]
      · linarith [H.choose_spec.2, (hS H.choose).height_pos]
    · rfl
  have hφU : ∀ {z : ℂ} {j}, z ∈ U j → φ z = g j z := fun {z j} hz => by
    rcases le_or_gt z.im 0 with hi | hi
    · exact hφg ⟨hz.1.1.le, hz.1.2.le⟩ hi
    · rw [hφid fun k _ => by linarith [(hS k).height_pos],
        (hS j).map_eq_self z ⟨hz.1.1.le, hz.1.2.le⟩ ⟨by linarith [(hS j).height_pos], hz.2⟩]
  -- the children's parts
  set D : ι → Set ℂ := fun j => S j '' R j with hD
  have hDim : ∀ {j z}, z ∈ D j → z.im ≤ 0 := fun {j z} ⟨v, hv, hvz⟩ => by
    have : 0 ≤ v.im := (hM j).subset_closedUpper hv
    rw [← hvz, (hS j).chart_im]
    linarith
  have hDre : ∀ {j z}, z ∈ D j → z.re ∈ Ioo (a j - w j) (b j + w j) := fun {j z} ⟨v, hv, hvz⟩ =>
    hvz ▸ (hS j).chart_re_mem v hv
  have hDU : ∀ j, D j ⊆ U j := fun j z hz =>
    ⟨hDre hz, (hDim hz).trans_lt (by linarith [(hS j).height_pos])⟩
  have hDax : ∀ {j} {z : ℂ}, z.im = 0 → (z ∈ D j ↔ z.re ∈ Icc (a j) (b j)) := fun {j z} hz => by
    have hS'z : S' j z = -z := by
      have h0 := (hS j).chart_eq_neg (-z)
        (by rw [neg_im, hz, neg_zero]; linarith [(hS j).height_pos])
      rw [neg_neg] at h0
      conv_lhs => rw [← h0, (hS j).leftInverse]
    have hmem : z ∈ D j ↔ -z ∈ R j :=
      ⟨fun ⟨v, hv, hvz⟩ => by rw [← hS'z, ← hvz, (hS j).leftInverse]; exact hv,
        fun hz' => ⟨-z, hz', by rw [← hS'z, (hS j).rightInverse]⟩⟩
    rw [hmem, (hM j).mem_axis (-z) (by simp [hz])]
    simp only [neg_re, mem_Icc, neg_le_neg_iff, ha, hb]
    exact and_comm
  obtain ⟨W, hWc, hWup, hWax, hWarc, hWnhds, hWconv⟩ := hF.exists_facePart hℓ
  set R₁ : Set ℂ := W ∪ ⋃ j, D j with hR₁
  have hR₁c : IsCompact R₁ := hWc.union (isCompact_iUnion fun j =>
    (hM j).isCompact.image (hS j).contDiff_chart.continuous)
  have hWU₀ : W ⊆ U₀ := fun z hz j _ => by
    have : 0 ≤ z.im := hWup hz
    linarith [(hS j).height_pos]
  have hR₁O : R₁ ⊆ U₀ ∪ ⋃ j, U j :=
    union_subset_union hWU₀ (iUnion_mono hDU)
  obtain ⟨χ, hχ, hχ1, -, hχO⟩ :=
    Canon.exists_contDiff_bump hR₁c (hU₀o.union (isOpen_iUnion hUo)) hR₁O
  have hφs : ∀ z ∈ U₀ ∪ ⋃ j, U j, ContDiffAt ℝ ∞ φ z := fun z hz => by
    rcases hz with hz | hz
    · exact contDiffAt_id.congr_of_eventuallyEq
        (eventually_of_mem (hU₀o.mem_nhds hz) fun v hv => hφid hv)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
      exact (hS j).contDiff_map.contDiffAt.congr_of_eventuallyEq
        (eventually_of_mem ((hUo j).mem_nhds hj) fun v hv => hφU hv)
  set ψ : ℂ → ℂ := fun z => χ z • φ z with hψ
  have hψs : ContDiff ℝ ∞ ψ := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ tsupport χ
    · exact hχ.contDiffAt.smul (hφs z (hχO hz))
    · refine contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with v hv
      simp [hψ, image_eq_zero_of_notMem_tsupport hv]
  have hψφ : ∀ z ∈ R₁, ψ =ᶠ[𝓝 z] φ := fun z hz => by
    filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hz)] with v hv
    simp [hψ, hv]
  -- the shear
  set β : ℝ → ℝ := fun r => Real.smoothTransition ((r - (Y + δ)) / δ) +
    Real.smoothTransition ((X - δ - r) / δ) with hβ
  have hβ0 : ∀ {r}, r ∈ Icc (X - δ) (Y + δ) → β r = 0 := fun {r} hr => by
    simp only [hβ]
    rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith [hr.2]) hδ.le),
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith [hr.1]) hδ.le), add_zero]
  have hβ1 : ∀ {r j}, r ∈ strip j → β r = 1 := fun {r j} hr => by
    simp only [hβ]
    rcases hgap0 j with h1 | h1
    · have h2 : r < X - 2 * δ := by linarith [hr.2, hwδ j]
      rw [Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le),
        Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hδ]; linarith), zero_add]
    · have h2 : Y + 2 * δ < r := by linarith [hr.1, hwδ j]
      rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hδ]; linarith),
        Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le), add_zero]
  have hβnn : ∀ r, 0 ≤ β r := fun r =>
    add_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  obtain ⟨B, hB⟩ := hR₁c.bddAbove_image (f := fun z : ℂ => |z.im|) continuous_im.abs.continuousOn
  set A := max B 0 + 1 with hA
  have hA0 : 0 < A := by positivity
  set γ : ℝ → ℝ := fun r => A * β r with hγ
  have hγs : ContDiff ℝ ∞ γ := contDiff_const.mul
    ((Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const δ)).add
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const δ)))
  have hγns : ContDiff ℝ ∞ fun r => -γ r := hγs.neg
  set T := shear γ with hT
  set T' := shear fun r => -γ r with hT'
  have hTT : ∀ z, T' (T z) = z := fun z => shear_neg_shear
  have hTT' : ∀ z, T (T' z) = z := fun z => shear_shear_neg
  have hTfix : ∀ {z : ℂ}, z.re ∈ Icc (X - δ) (Y + δ) → T z = z ∧ T' z = z := fun {z} hz => by
    constructor <;> apply Complex.ext <;> simp [hT, hT', hγ, hβ0 hz]
  -- lifted parts of children
  have hDpos : ∀ {j z}, z ∈ D j → 0 < z.im + γ z.re := fun {j z} hz => by
    have h1 : |z.im| ≤ B := hB (mem_image_of_mem _ (.inr (mem_iUnion.2 ⟨j, hz⟩)))
    have h2 := (abs_le.1 (h1.trans (le_max_left B 0))).1
    rw [hγ]
    simp only [hβ1 (Ioo_subset_Icc_self (hDre hz)), hA]
    linarith
  -- the arc before the shear
  set v₀ : ℝ → ℂ := fun τ =>
    if H : ∃ j, τ ∈ uIcc (s' j) (t' j) then S H.choose (u H.choose τ) else ℓ τ with hv₀
  have hchild : ∀ {j τ}, τ ∈ uIcc (s' j) (t' j) → v₀ τ = S j (u j τ) := fun {j τ} hτ => by
    have H : ∃ j, τ ∈ uIcc (s' j) (t' j) := ⟨j, hτ⟩
    simp only [hv₀, dif_pos H]
    rw [hF.child_disjoint.eq (fun hd => disjoint_left.1 hd H.choose_spec hτ)]
  have hchildD : ∀ {j τ}, τ ∈ uIcc (s' j) (t' j) → v₀ τ ∈ D j := fun {j τ} hτ =>
    hchild hτ ▸ mem_image_of_mem _ ((hM j).image_subset (mem_image_of_mem _ hτ))
  have hSnear : ∀ {j τ}, (u j τ = -ℓ τ) → (-ℓ τ).im ≤ h j / 3 → S j (u j τ) = ℓ τ :=
    fun {j τ} he hi => by rw [he, (hS j).chart_eq_neg _ hi, neg_neg]
  have houter : ∀ {τ}, (∀ j, τ ∉ uIoo (s' j) (t' j)) → v₀ τ = ℓ τ := fun {τ} hτ => by
    by_cases H : ∃ j, τ ∈ uIcc (s' j) (t' j)
    · obtain ⟨j, hj⟩ := H
      rw [hchild hj]
      rcases eq_or_eq_or_mem_uIoo hj with rfl | rfl | hi
      · exact hSnear (hM j).arc_eq_start.self_of_nhds
          ((hM j).start_im.trans_le (by linarith [(hS j).height_pos]))
      · exact hSnear (hM j).arc_eq_end.self_of_nhds
          ((hM j).end_im.trans_le (by linarith [(hS j).height_pos]))
      · exact absurd hi (hτ j)
    · simp only [hv₀, dif_neg H]
  have hv₀arc : ∀ {o τ}, τ ∈ uIcc (P o) (Q o) → v₀ τ = ℓ τ := fun {o τ} hτ =>
    houter fun j hj => disjoint_left.1 (hF.child_arc j o) hj hτ
  have hdown : ∀ {j τ}, τ ∈ uIoo (s' j) (t' j) → (v₀ τ).im < 0 := fun {j τ} hτ => by
    rw [hchild (uIoo_subset_uIcc_self hτ), (hS j).chart_im]
    linarith [(hM j).arc_im_pos τ hτ]
  -- every time is an end of a child, inside one, or on an arc
  have hup : ∀ {τ}, τ ∈ uIcc s t → (∀ j, τ ∉ uIoo (s' j) (t' j)) → 0 ≤ (ℓ τ).im := fun {τ} hτ hno =>
    by
    rw [hF.cover] at hτ
    rcases hτ with hτ | hτ
    · obtain ⟨o, ho⟩ := mem_iUnion.1 hτ
      rcases eq_or_eq_or_mem_uIoo ho with rfl | rfl | hi
      exacts [(hF.arc_im o).1.ge, (hF.arc_im o).2.ge, (hF.arc_pos o τ hi).le]
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hτ
      rcases eq_or_eq_or_mem_uIoo hj with rfl | rfl | hi
      · have := (hM j).start_im
        simp only [neg_im, neg_eq_zero] at this
        exact this.ge
      · have := (hM j).end_im
        simp only [neg_im, neg_eq_zero] at this
        exact this.ge
      · exact absurd hi (hno j)
  have hopen : ∀ τ, ∀ᶠ σ in 𝓝 τ, ∀ j, τ ∉ uIcc (s' j) (t' j) → σ ∉ uIcc (s' j) (t' j) := fun τ =>
    eventually_all.2 fun j => by
      by_cases hτ : τ ∈ uIcc (s' j) (t' j)
      · exact .of_forall fun σ hn => absurd hτ hn
      · filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hτ] with σ hσ _ using hσ
  have hv₀s : ContDiff ℝ ∞ v₀ := contDiff_iff_contDiffAt.2 fun τ => by
    by_cases H : ∃ j, τ ∈ uIcc (s' j) (t' j)
    · obtain ⟨j, hj⟩ := H
      have hother : ∀ᶠ σ in 𝓝 τ, ∀ k, σ ∈ uIcc (s' k) (t' k) → k = j := by
        filter_upwards [hopen τ] with σ hσ k hk
        by_contra hne
        exact hσ k (fun hk' => disjoint_left.1 (hF.child_disjoint hne) hk' hj) hk
      rcases eq_or_eq_or_mem_uIoo hj with he | he | hi
      rotate_left 2
      · refine ((hS j).contDiff_chart.comp (hM j).contDiff_arc).contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds hi] with σ hσ
        exact hchild (uIoo_subset_uIcc_self hσ)
      all_goals
        refine hℓ.contDiff.contDiffAt.congr_of_eventuallyEq ?_
        have heq : u j =ᶠ[𝓝 τ] fun σ => -ℓ σ := by
          subst he
          first | exact (hM j).arc_eq_start | exact (hM j).arc_eq_end
        have h0 : (ℓ τ).im = 0 := by
          subst he
          first
            | simpa using (hM j).start_im
            | simpa using (hM j).end_im
        have hsmall : ∀ᶠ σ in 𝓝 τ, (-ℓ σ).im < h j / 3 :=
          (continuous_im.comp hℓ.contDiff.continuous.neg).continuousAt.eventually_lt_const
            (by simpa [h0] using (hS j).height_pos)
        filter_upwards [hother, heq, hsmall] with σ h1 h2 h3
        by_cases hσ : ∃ k, σ ∈ uIcc (s' k) (t' k)
        · obtain ⟨k, hk⟩ := hσ
          obtain rfl := h1 k hk
          rw [hchild hk, hSnear h2 h3.le]
        · simp only [hv₀, dif_neg hσ]
    · refine hℓ.contDiff.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hopen τ] with σ hσ
      simp only [hv₀]
      rw [dif_neg]
      exact fun ⟨k, hk⟩ => hσ k (fun hk' => H ⟨k, hk'⟩) hk
  have hnear : ∀ {τ}, τ = s ∨ τ = t → (T ∘ v₀) =ᶠ[𝓝 τ] ℓ := fun {τ} hτ => by
    have h1 : ∀ j, τ ∉ uIcc (s' j) (t' j) := fun j => by
      rcases hτ with rfl | rfl
      exacts [(hF.child_ends j).1, (hF.child_ends j).2]
    have h2 : (ℓ τ).re ∈ Ioo (X - δ) (Y + δ) := by
      rcases hτ with rfl | rfl <;> constructor <;> linarith
    filter_upwards [hopen τ,
      (continuous_re.comp hℓ.contDiff.continuous).continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds h2)] with σ hσ hr
    have he : v₀ σ = ℓ σ := houter fun j hj => hσ j (h1 j) (uIoo_subset_uIcc_self hj)
    rw [Function.comp_apply, he, (hTfix (Ioo_subset_Icc_self hr)).1]
  have himg : v₀ '' uIcc s t ⊆ R₁ := by
    rintro _ ⟨τ, hτ, rfl⟩
    by_cases H : ∃ j, τ ∈ uIcc (s' j) (t' j)
    · obtain ⟨j, hj⟩ := H
      exact .inr (mem_iUnion.2 ⟨j, hchildD hj⟩)
    · rw [hF.cover] at hτ
      rcases hτ with hτ | hτ
      · obtain ⟨o, ho⟩ := mem_iUnion.1 hτ
        exact .inl (hWarc o (hv₀arc ho ▸ mem_image_of_mem ℓ ho))
      · exact absurd (mem_iUnion.1 hτ) H
  have hTv : ∀ {τ}, τ ∈ uIcc s t → (∀ j, τ ∉ uIoo (s' j) (t' j)) → v₀ τ ∈ closedUpper :=
    fun {τ} hτ hno => by
      show 0 ≤ (v₀ τ).im
      rw [houter hno]
      exact hup hτ hno
  -- assembly
  refine ⟨T ∘ v₀, ψ ∘ T', T '' R₁,
    { start_im := hF.start_im
      end_im := hF.end_im
      re_lt := hXY
      contDiff_arc := (contDiff_shear hγs).comp hv₀s
      injOn_arc := ?_
      deriv_arc_ne := ?_
      arc_im_pos := ?_
      arc_eq_start := hnear (.inl rfl)
      arc_eq_end := hnear (.inr rfl)
      isCompact := hR₁c.image (contDiff_shear hγs).continuous
      subset_closedUpper := ?_
      mem_axis := ?_
      image_subset := ?_
      mem_nhds := ?_
      contDiff_map := hψs.comp (contDiff_shear hγns)
      planeDet_pos := ?_
      map_arc := ?_
      map_eq_self := ?_
      map_subset := ?_ }⟩
  · intro τ hτ σ hσ he
    have he' : v₀ τ = v₀ σ := by simpa [hTT] using congrArg T' he
    by_cases H : ∃ j, τ ∈ uIoo (s' j) (t' j)
    · obtain ⟨j, hj⟩ := H
      obtain ⟨k, hk⟩ : ∃ k, σ ∈ uIoo (s' k) (t' k) := by
        by_contra hno
        push Not at hno
        have h1 : 0 ≤ (v₀ σ).im := hTv hσ hno
        exact absurd (he' ▸ h1) (not_le.2 (hdown hj))
      have hjk : j = k := huniq
        (Ioo_subset_Icc_self (hDre (hchildD (uIoo_subset_uIcc_self hj))))
        (Ioo_subset_Icc_self (hDre (he' ▸ hchildD (uIoo_subset_uIcc_self hk))))
      subst hjk
      rw [hchild (uIoo_subset_uIcc_self hj), hchild (uIoo_subset_uIcc_self hk)] at he'
      exact (hM j).injOn_arc (uIoo_subset_uIcc_self hj) (uIoo_subset_uIcc_self hk)
        (by simpa [(hS j).leftInverse] using congrArg (S' j) he')
    · push Not at H
      by_cases H' : ∃ k, σ ∈ uIoo (s' k) (t' k)
      · obtain ⟨k, hk⟩ := H'
        have h1 : 0 ≤ (v₀ τ).im := hTv hτ H
        exact absurd (he' ▸ h1) (not_le.2 (hdown hk))
      · push Not at H'
        exact hℓ.injective (by rw [← houter H, ← houter H']; exact he')
  · intro τ hτ
    have hd : deriv (T ∘ v₀) τ = fderiv ℝ T (v₀ τ) (deriv v₀ τ) :=
      fderiv_comp_deriv τ ((contDiff_shear hγs).differentiable (by simp) _)
        (hv₀s.differentiable (by simp) _)
    rw [hd]
    refine apply_ne_zero_of_planeDet_ne_zero (by rw [planeDet_fderiv_shear hγs]; norm_num) ?_
    by_cases H : ∃ j, τ ∈ uIcc (s' j) (t' j)
    · obtain ⟨j, hj⟩ := H
      -- `v₀` agrees with the chart of the child on the interval
      have hne : s' j ≠ t' j := fun hst => by simpa [hst] using (hM j).re_lt
      have hu : UniqueDiffWithinAt ℝ (uIcc (s' j) (t' j)) τ :=
        uniqueDiffOn_Icc (min_lt_max.2 hne) τ hj
      rw [← (hv₀s.differentiable (by simp) τ).derivWithin hu,
        derivWithin_congr (f₁ := v₀) (f := S j ∘ u j) (fun σ hσ => hchild hσ) (hchild hj),
        ((hS j).contDiff_chart.differentiable (by simp) _ |>.comp τ
          ((hM j).contDiff_arc.differentiable (by simp) _)).derivWithin hu,
        fderiv_comp_deriv τ ((hS j).contDiff_chart.differentiable (by simp) _)
          ((hM j).contDiff_arc.differentiable (by simp) _)]
      refine apply_ne_zero_of_planeDet_ne_zero (fun h0 => ?_) ((hM j).deriv_arc_ne τ hj)
      have h1 : S' j ∘ S j = id := funext (hS j).leftInverse
      have h2 := planeDet_fderiv_comp (F := S' j) (G := S j) (z := u j τ)
        ((hS j).contDiff_chartInv.differentiable (by simp) _)
        ((hS j).contDiff_chart.differentiable (by simp) _)
      rw [h1, fderiv_id, planeDet_id, h0, mul_zero] at h2
      exact one_ne_zero h2
    · have : v₀ =ᶠ[𝓝 τ] ℓ := by
        filter_upwards [hopen τ] with σ hσ
        simp only [hv₀]
        rw [dif_neg]
        exact fun ⟨k, hk⟩ => hσ k (fun hk' => H ⟨k, hk'⟩) hk
      rw [this.deriv_eq]
      exact hℓ.deriv_ne τ
  · intro τ hτ
    rw [Function.comp_apply, hT, shear_im]
    by_cases H : ∃ j, τ ∈ uIcc (s' j) (t' j)
    · obtain ⟨j, hj⟩ := H
      exact hDpos (hchildD hj)
    · push Not at H
      have hτ' := uIoo_subset_uIcc_self hτ
      rw [hF.cover] at hτ'
      rcases hτ' with h' | h'
      · obtain ⟨o, ho⟩ := mem_iUnion.1 h'
        rw [hv₀arc ho]
        have hend : ∀ σ, σ = P o ∨ σ = Q o → τ ≠ σ := fun σ hσ he => by
          subst he
          rcases hF.arc_ends o τ hσ with rfl | rfl | ⟨j, rfl | rfl⟩
          exacts [left_notMem_uIoo hτ, right_notMem_uIoo hτ, H j left_mem_uIcc,
            H j right_mem_uIcc]
        rcases eq_or_eq_or_mem_uIoo ho with rfl | rfl | hi
        · exact absurd rfl (hend _ (.inl rfl))
        · exact absurd rfl (hend _ (.inr rfl))
        · have := hF.arc_pos o τ hi
          have := hβnn (ℓ τ).re
          have : 0 ≤ γ (ℓ τ).re := mul_nonneg hA0.le this
          linarith
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h'
        exact absurd hj (H j)
  · rintro _ ⟨z, hz, rfl⟩
    show 0 ≤ (T z).im
    rw [hT, shear_im]
    rcases hz with hz | hz
    · have h0 : 0 ≤ z.im := hWup hz
      have : 0 ≤ γ z.re := mul_nonneg hA0.le (hβnn _)
      linarith
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
      exact (hDpos hj).le
  · intro z hz
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [hT, shear_im] at hz
      rw [hT, shear_re]
      rcases hv with hv | hv
      · have h0 : 0 ≤ v.im := hWup hv
        have hγ0 : 0 ≤ γ v.re := mul_nonneg hA0.le (hβnn _)
        rcases (hWax v (by linarith)).1 hv with hseg | hseg
        · exact hseg
        · obtain ⟨j, hj⟩ := mem_iUnion.1 hseg
          have hj' : v.re ∈ strip j :=
            ⟨by linarith [hj.1, (hS j).width_pos], by linarith [hj.2, (hS j).width_pos]⟩
          simp only [hγ, hβ1 hj'] at hz
          linarith
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hv
        exact absurd hz (hDpos hj).ne'
    · intro hseg
      exact ⟨z, .inl ((hWax z hz).2 (.inl hseg)),
        (hTfix ⟨by linarith [hseg.1], by linarith [hseg.2]⟩).1⟩
  · rw [image_comp]
    exact image_mono himg
  · rintro _ ⟨z, hz, rfl⟩ hzu
    have hzu' : z ∉ v₀ '' uIcc s t := fun hmem => hzu (by rw [image_comp]; exact ⟨z, hmem, rfl⟩)
    have hno : ∀ o, z ∉ ℓ '' uIcc (P o) (Q o) := fun o ⟨τ, hτ, hτz⟩ =>
      hzu' ⟨τ, hF.cover.symm.subset (.inl (mem_iUnion.2 ⟨o, hτ⟩)), (hv₀arc hτ).trans hτz⟩
    -- the part of the half plane that the shear lifts to it
    suffices hmain : R₁ ∈ 𝓝[T ⁻¹' closedUpper] z by
      obtain ⟨O, hOo, hzO, hO⟩ := mem_nhdsWithin.1 hmain
      refine mem_nhdsWithin.2 ⟨T' ⁻¹' O, hOo.preimage (contDiff_shear hγns).continuous,
        by rw [mem_preimage, hTT]; exact hzO, ?_⟩
      rintro v ⟨hvO, hvC⟩
      exact ⟨T' v, hO ⟨hvO, by rw [mem_preimage, hTT']; exact hvC⟩, hTT' v⟩
    have hWn : z ∈ W → W ∈ 𝓝[closedUpper] z := fun hzW => hWnhds z hzW hno
    have hDn : ∀ j, z ∈ D j → D j ∈ 𝓝[{v : ℂ | v.im ≤ 0}] z := fun j ⟨v, hv, hvz⟩ => by
      have hvS : S' j z = v := by rw [← hvz, (hS j).leftInverse]
      have hvu : v ∉ u j '' uIcc (s' j) (t' j) := by
        rintro ⟨τ, hτ, rfl⟩
        refine hzu' ⟨τ, hF.cover.symm.subset (.inr (mem_iUnion.2 ⟨j, hτ⟩)), ?_⟩
        rw [hchild hτ, hvz]
      have hS'im : ∀ x, (S' j x).im = -x.im := fun x => by
        have := (hS j).chart_im (S' j x)
        rw [(hS j).rightInverse] at this
        linarith
      have htend : Tendsto (S' j) (𝓝[{v : ℂ | v.im ≤ 0}] z) (𝓝[closedUpper] v) := by
        rw [← hvS]
        refine ((hS j).contDiff_chartInv.continuous.continuousWithinAt).tendsto_nhdsWithin
          fun x (hx : x.im ≤ 0) => ?_
        show 0 ≤ (S' j x).im
        rw [hS'im]
        linarith
      filter_upwards [htend ((hM j).mem_nhds v hv hvu)] with x hx
      exact ⟨S' j x, hx, (hS j).rightInverse x⟩
    rcases lt_trichotomy z.im 0 with hi | hi | hi
    · obtain ⟨j, hj⟩ : ∃ j, z ∈ D j := by
        rcases hz with hz | hz
        · exact absurd (hWup hz) (not_le.2 hi)
        · exact mem_iUnion.1 hz
      obtain ⟨O, hOo, hzO, hO⟩ := mem_nhdsWithin.1 (hDn j hj)
      have hlow : {x : ℂ | x.im < 0} ∈ 𝓝 z :=
        (isOpen_lt continuous_im continuous_const).mem_nhds hi
      refine nhdsWithin_le_nhds (mem_of_superset (inter_mem (hOo.mem_nhds hzO) hlow) fun x hx => ?_)
      exact .inr (mem_iUnion.2 ⟨j, hO ⟨hx.1, show x.im ≤ 0 from le_of_lt hx.2⟩⟩)
    · have hseg : z.re ∈ Icc X Y ∪ ⋃ j, Icc (a j) (b j) := by
        rcases hz with hz | hz
        · exact (hWax z hi).1 hz
        · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
          exact .inr (mem_iUnion.2 ⟨j, (hDax hi).1 hj⟩)
      have hzW : z ∈ W := (hWax z hi).2 hseg
      rcases hseg with hseg | hseg
      · -- over the base the shear does nothing
        have hnear' : ∀ᶠ x in 𝓝 z, x.re ∈ Ioo (X - δ) (Y + δ) :=
          continuous_re.continuousAt.preimage_mem_nhds
            (isOpen_Ioo.mem_nhds ⟨by linarith [hseg.1], by linarith [hseg.2]⟩)
        have hle : 𝓝[T ⁻¹' closedUpper] z ≤ 𝓝[closedUpper] z := by
          refine le_inf inf_le_left (le_principal_iff.2 ?_)
          filter_upwards [nhdsWithin_le_nhds hnear', self_mem_nhdsWithin] with x hx hxT
          rw [mem_preimage, (hTfix (Ioo_subset_Icc_self hx)).1] at hxT
          exact hxT
        exact mem_of_superset (hle (hWn hzW)) subset_union_left
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hseg
        have h1 := hWn hzW
        have h2 := hDn j ((hDax hi).2 hj)
        have h3 : R₁ ∈ 𝓝[closedUpper ∪ {v : ℂ | v.im ≤ 0}] z := by
          rw [nhdsWithin_union]
          exact ⟨mem_of_superset h1 subset_union_left,
            mem_of_superset h2 fun x hx => .inr (mem_iUnion.2 ⟨j, hx⟩)⟩
        have huniv : closedUpper ∪ {v : ℂ | v.im ≤ 0} = univ :=
          eq_univ_of_forall fun x => le_total 0 x.im
        rw [huniv, nhdsWithin_univ] at h3
        exact nhdsWithin_le_nhds h3
    · have hzW : z ∈ W := by
        rcases hz with hz | hz
        · exact hz
        · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
          exact absurd (hDim hj) (not_le.2 hi)
      obtain ⟨O, hOo, hzO, hO⟩ := mem_nhdsWithin.1 (hWn hzW)
      have hhigh : {x : ℂ | 0 < x.im} ∈ 𝓝 z :=
        (isOpen_lt continuous_const continuous_im).mem_nhds hi
      exact nhdsWithin_le_nhds (mem_of_superset (inter_mem (hOo.mem_nhds hzO) hhigh) fun x hx =>
        .inl (hO ⟨hx.1, show 0 ≤ x.im from le_of_lt hx.2⟩))
  · rintro _ ⟨z, hz, rfl⟩
    rw [planeDet_fderiv_comp (hψs.differentiable (by simp) _)
      ((contDiff_shear hγns).differentiable (by simp) _), planeDet_fderiv_shear hγns, mul_one,
      show shear (fun r => -γ r) (T z) = z from hTT z, (hψφ z hz).fderiv_eq]
    rcases hz with hz | hz
    · have he : φ =ᶠ[𝓝 z] id :=
        eventually_of_mem (hU₀o.mem_nhds (hWU₀ hz)) fun v hv => hφid hv
      rw [he.fderiv_eq, fderiv_id, planeDet_id]
      exact one_pos
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
      have he : φ =ᶠ[𝓝 z] g j :=
        eventually_of_mem ((hUo j).mem_nhds (hDU j hj)) fun v hv => hφU hv
      rw [he.fderiv_eq]
      obtain ⟨v, hv, rfl⟩ := hj
      exact (hS j).planeDet_pos v hv
  · intro τ hτ
    rw [Function.comp_apply, Function.comp_apply, hTT,
      (hψφ _ (himg (mem_image_of_mem v₀ hτ))).self_of_nhds]
    by_cases H : ∃ j, τ ∈ uIcc (s' j) (t' j)
    · obtain ⟨j, hj⟩ := H
      rw [hφU (hDU j (hchildD hj)), hchild hj, (hS j).map_chart, (hM j).map_arc τ hj, neg_neg]
    · push Not at H
      have hno : ∀ j, τ ∉ uIoo (s' j) (t' j) := fun j hj => H j (uIoo_subset_uIcc_self hj)
      rw [houter hno, hφid fun j _ => ?_]
      linarith [hup hτ hno, (hS j).height_pos]
  · refine eventually_nhdsSet_iff_forall.2 fun z hz => ?_
    have hzW : z ∈ W := (hWax z hz.1).2 (.inl hz.2)
    have h1 : ∀ᶠ x in 𝓝 z, x.re ∈ Ioo (X - δ) (Y + δ) :=
      continuous_re.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩)
    filter_upwards [h1, hψφ z (.inl hzW), hU₀o.mem_nhds (hWU₀ hzW)] with x hx1 hx2 hx3
    rw [Function.comp_apply, (hTfix (Ioo_subset_Icc_self hx1)).2, hx2, hφid hx3]
  · intro C hC hCcl hsub
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [Function.comp_apply, hTT, (hψφ z hz).self_of_nhds]
    rcases hz with hz | hz
    · rw [hφid (hWU₀ hz)]
      exact hWconv C hC hCcl hsub hz
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
      rw [hφU (hDU j hj)]
      obtain ⟨v, hv, rfl⟩ := hj
      rw [(hS j).map_chart]
      have h1 := (hM j).map_subset (-C) hC.neg hCcl.neg ?_ (mem_image_of_mem _ hv)
      · exact h1
      · rintro _ ⟨τ, hτ, rfl⟩
        rw [Set.mem_neg, neg_neg]
        exact hsub (mem_image_of_mem ℓ (hF.cover.symm.subset (.inr (mem_iUnion.2 ⟨j, hτ⟩))))

end BorderedFloer.CurveFloer
