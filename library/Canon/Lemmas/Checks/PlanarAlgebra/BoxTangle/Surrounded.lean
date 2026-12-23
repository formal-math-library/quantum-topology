import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Frames

/-!
# Lists of slices with a hole are annular tangles

A list of slices with one hole is drawn with vertical strings in the hole. What lies outside the
hole is an annular tangle. It surrounds the tangles that are drawn in the hole.

## Main results

* `Checks.BoxTangle.exists_isSurrounded`: every list of slices with a hole is an annular tangle.
-/

open Set Metric Filter Topology PlanarAlgebra LabelledAnnulusTangle FurtherNotions.PlanarIsotopy
open Checks.LabelledTangle
open PlanarAlgebraB (Holed Valid holes fill shade)
open ShadedPlanar (discs Slice)

noncomputable section

namespace Checks.BoxTangle

universe u

variable {L : ℕ → Type u} {j k p : ℕ} {ι κ : Type} {m : ι → ℕ} {v : ι → ℂ} {r s t : ℝ}
  {A B V : Set ℝ} {S U D : Set ℂ} {x : List (Slice ι)} {g : κ → Sigma L} {f : ι → Sigma L}

/-- The boxes of a storey lie between its two heights. -/
theorem IsStorey.im_mem (h : IsStorey m v s t r A x B S) {i : ι} (hi : i ∈ discs x) :
    (v i).im ∈ Ioo s t := by
  obtain ⟨e, -, h2, -, h3⟩ := h.events
  obtain ⟨g, hg, hgi⟩ := List.mem_filterMap.1 hi
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hg
  have ha' : a < e.length := h2.length_eq ▸ ha
  have h4 : IsUprightEvent m v S x[a] e[a] := (List.forall₂_iff_get.1 h2).2 a ha ha'
  have h5 := h3 _ (List.getElem_mem ha')
  generalize x[a] = g at h4 hgi
  cases g with
  | min p => cases hgi
  | max p => cases hgi
  | disc p j =>
    obtain rfl : j = i := Option.some.inj hgi
    obtain ⟨-, -, h6, -⟩ := h4
    exact h6 ▸ h5

/-- Outside the standard box the strings of a storey over this box are vertical. -/
theorem IsStorey.mem_iff_of_notMem
    (h : IsStorey m v (1 / 4) (3 / 4) (((j : ℝ) + 1) / 2) (places j) x (places j) S) {z : ℂ}
    (hz : z + (((j : ℝ) + 1) / 2 : ℝ) ∉ interior (standardBox j)) :
    z ∈ S ↔ z.re ∈ places j := by
  by_cases h1 : |z.re| < ((j : ℝ) + 1) / 2
  · rw [mem_interior_standardBox, not_and_or] at hz
    obtain ⟨h2, h3⟩ := abs_lt.1 h1
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero] at hz
    replace hz := hz.resolve_left fun h4 => h4 ⟨by linarith, by linarith⟩
    rcases le_or_gt z.im 0 with h4 | h4
    · exact h.below z (by linarith)
    · exact h.above z (by linarith [not_lt.1 fun h5 => hz ⟨h4, h5⟩])
  · exact iff_of_false (fun h2 => h1 (h.abs_re_lt z h2)) fun h2 => h1 (abs_lt_of_mem_places h2)

/-- A point of the hole, seen from the middles of the lower edges. -/
theorem mem_inHole_iff {z : ℂ} : holeBase j k + scale j * z ∈ inHole j k V S ↔
    z ∈ S ∨ (holeBase j k).re + scale j * z.re ∈ V := by
  refine or_congr ⟨?_, fun h => ⟨z, h, rfl⟩⟩ ?_
  · rintro ⟨w, hw, h⟩
    rwa [← mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (scale_pos j).ne') (add_left_cancel h)]
  · rw [lines, mem_ofPred_eq, Complex.add_re, Complex.re_ofReal_mul]

/-- Outside the hole the drawing is that of the frame. -/
theorem mem_frame_iff_of_notMem (h : IsStorey m v (1 / 4) (3 / 4) (((j : ℝ) + 1) / 2) (places j) x
    (places j) S) {z : ℂ} (hz : z ∉ interior (standardBox j)) :
    rescale j z - (((k : ℝ) + 1) / 2 : ℝ) ∈ frame j k V U D S ↔
      rescale j z - (((k : ℝ) + 1) / 2 : ℝ) ∈ frame j k V U D (lines (places j)) := by
  have h1 : rescale j z - (((k : ℝ) + 1) / 2 : ℝ) ∈ inHole j k V S ↔
      rescale j z - (((k : ℝ) + 1) / 2 : ℝ) ∈ inHole j k V (lines (places j)) := by
    rw [rescale_sub, mem_inHole_iff, mem_inHole_iff]
    exact or_congr_left (h.mem_iff_of_notMem (by rwa [sub_add_cancel]))
  simp only [frame, stack, mem_ofPred_eq, h1]

/-- At the height of the hole. -/
theorem mem_frame_iff {z : ℂ} (hz : z.im ∈ Ioo (scale j / 4) (7 / 4 * scale j)) :
    z ∈ frame j k V U D S ↔ z ∈ inHole j k V S := by
  rw [frame, mem_stack_of_lt hz.2, mem_stack_of_gt hz.1]

/-- The heights of the rescaled hole. -/
theorem rescale_im_mem {z : ℂ} (hz : z ∈ standardBox j) :
    (rescale j z).im ∈ Ioo (scale j / 4) (7 / 4 * scale j) := by
  have hj := scale_pos j
  have h1 : (rescale j z).im = scale j * (z.im + 1 / 2) := by
    rw [rescale, Complex.smul_im, smul_eq_mul, Complex.add_im, scale]
  rw [h1]
  obtain ⟨-, h2, h3⟩ := hz
  constructor <;> nlinarith

/-- **The drawing with a storey in its hole** consists of the drawing outside the hole and the one
inside. -/
theorem cut_frame_eq (hV : IsBeside p V {z | |z.re - (holeBase j k).re| ≤ scale j * ((j + 1) / 2)})
    (h : IsStorey m v (1 / 4) (3 / 4) (((j : ℝ) + 1) / 2) (places j) x (places j) S) {q : ℂ ≃ₜ ℂ}
    (hq : ⇑q = rescale j) {d : κ → ℂ ≃ₜ ℂ} {c : ι → ℂ ≃ₜ ℂ}
    (hd : ∀ i, ∀ z ∈ standardBox (g i).1, (d i z).im ∉ Ioo (scale j / 4) (7 / 4 * scale j))
    (hc : ∀ i, ∀ z ∈ standardBox (f i).1, c i z ∈ interior (standardBox j)) :
    cut k (fun i => (g i).1) d
        ((fun z => z - (((k : ℝ) + 1) / 2 : ℝ)) ⁻¹' frame j k V U D (lines (places j))) \
          q '' interior (standardBox j) ∪
      q '' cut j (fun i => (f i).1) c ((fun z => z - (((j : ℝ) + 1) / 2 : ℝ)) ⁻¹' S) =
    cut k (fun i => (Sum.elim g f i).1) (Sum.elim d fun i => (c i).trans q)
      ((fun z => z - (((k : ℝ) + 1) / 2 : ℝ)) ⁻¹' frame j k V U D S) := by
  ext z
  obtain ⟨z, rfl⟩ := q.surjective z
  rw [mem_union, Set.mem_sdiff, q.injective.mem_set_image, q.injective.mem_set_image]
  -- inside the hole
  have h1 : z ∈ standardBox j → (q z ∈ cut k (fun i => (Sum.elim g f i).1)
      (Sum.elim d fun i => (c i).trans q)
      ((fun z => z - (((k : ℝ) + 1) / 2 : ℝ)) ⁻¹' frame j k V U D S) ↔
      z ∈ cut j (fun i => (f i).1) c ((fun z => z - (((j : ℝ) + 1) / 2 : ℝ)) ⁻¹' S)) := fun hz => by
    refine mem_cut_iff Sum.inr hz (hq ▸ interior_subset (rescale_mem_interior hz)) ?_ (fun _ => rfl)
      (fun _ _ _ => rfl) ?_
    · have h2 : (rescale j z - (((k : ℝ) + 1) / 2 : ℝ)).im ∈
          Ioo (scale j / 4) (7 / 4 * scale j) := by simpa using rescale_im_mem hz
      rw [mem_preimage, mem_preimage, hq, mem_frame_iff h2, rescale_sub, mem_inHole_iff,
        or_iff_left]
      refine (hV ⟨_, 0⟩ ?_).1
      rw [mem_ofPred_eq, add_sub_cancel_left, abs_mul, abs_of_pos (scale_pos j), Complex.sub_re,
        Complex.ofReal_re]
      gcongr
      · exact (scale_pos j).le
      · exact abs_le.2 ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    · rintro (i | i) hi ⟨w, hw, h3⟩
      · refine hd i w (interior_subset hw) ?_
        rw [show d i w = q z from h3, hq]
        exact rescale_im_mem hz
      · exact hi ⟨i, rfl⟩
  -- outside the hole
  have h2 : z ∉ interior (standardBox j) → (q z ∈ cut k (fun i => (Sum.elim g f i).1)
      (Sum.elim d fun i => (c i).trans q)
      ((fun z => z - (((k : ℝ) + 1) / 2 : ℝ)) ⁻¹' frame j k V U D S) ↔
      q z ∈ cut k (fun i => (g i).1) d
        ((fun z => z - (((k : ℝ) + 1) / 2 : ℝ)) ⁻¹' frame j k V U D (lines (places j)))) := by
    intro hz
    refine and_congr (and_congr_left fun _ => hq ▸ mem_frame_iff_of_notMem h hz)
      (Sum.forall.trans (and_iff_left fun i => ?_))
    rintro ⟨w, hw, h3⟩
    exact hz (q.injective h3 ▸ hc i w (interior_subset hw))
  by_cases hz : z ∈ interior (standardBox j)
  · rw [h1 (interior_subset hz)]
    tauto
  · rw [h2 hz]
    refine ⟨fun h => h.elim And.left fun h => ?_, fun h => .inl ⟨h, hz⟩⟩
    exact (h2 hz).1 ((h1 h.1.2).2 h)

/-- The abscissas of the strings in the hole. -/
theorem mem_holeEnds_iff {x : ℝ} : (holeBase j k).re + scale j * x ∈ holeEnds j k V ↔
    x ∈ places j ∨ (holeBase j k).re + scale j * x ∈ V := by
  refine or_congr_left ⟨?_, fun h => ⟨x, h, rfl⟩⟩
  rintro ⟨y, hy, h⟩
  rwa [← mul_left_cancel₀ (scale_pos j).ne' (add_left_cancel h)]

/-- Vertical lines in the hole. -/
theorem inHole_lines : inHole j k V (lines (places j)) = lines (holeEnds j k V) := by
  have hj := (Complex.ofReal_ne_zero (z := scale j)).2 (scale_pos j).ne'
  ext z
  obtain ⟨z, rfl⟩ : ∃ w, holeBase j k + scale j * w = z :=
    ⟨(z - holeBase j k) / scale j, by rw [mul_div_cancel₀ _ hj, add_sub_cancel]⟩
  rw [mem_inHole_iff, lines, lines, mem_ofPred_eq, mem_ofPred_eq, Complex.add_re,
    Complex.re_ofReal_mul, mem_holeEnds_iff]

/-- **The frame with vertical strings in its hole** has a strip of vertical strings. -/
theorem IsFrame.hasStrip {u : κ → ℂ} {y y' : List (Slice κ)}
    (hF : IsFrame j k p (fun i => (g i).1) u y y' V U D) (hp : Even p) {T : LabelledBoxTangle L k}
    {d : κ → ℂ ≃ₜ ℂ}
    (hd : ∀ i, ∀ z ∈ standardBox (g i).1, (d i z).im ∉ Ioo (scale j / 4) (7 / 4 * scale j))
    (hT : ConsistsOf T g d (cut k (fun i => (g i).1) d
      ((fun z => z - (((k : ℝ) + 1) / 2 : ℝ)) ⁻¹' frame j k V U D (lines (places j))))) :
    HasStrip T j ((fun x => x + ((k : ℝ) + 1) / 2) '' holeEnds j k V) (scale j / 4)
      (7 / 4 * scale j) := by
  have hj := scale_pos j
  have hre : ∀ z, (rescale j z).re - ((k : ℝ) + 1) / 2 =
      (holeBase j k).re + scale j * (z.re - ((j : ℝ) + 1) / 2) := fun z => by
    simpa using congrArg Complex.re (rescale_sub j k z)
  have hV : ∀ x : ℝ, |x| ≤ ((j : ℝ) + 1) / 2 → (holeBase j k).re + scale j * x ∉ V ∧
      {y ∈ V | y < (holeBase j k).re + scale j * x}.ncard = p := fun x hx => by
    refine hF.beside ⟨_, 0⟩ ?_
    rw [mem_ofPred_eq, add_sub_cancel_left, abs_mul, abs_of_pos hj]
    gcongr
  refine ⟨(((finite_places j).image _).union hF.finite).image _, ?_, fun z => rescale_im_mem,
    fun z hz hz' => ?_, fun z hz => ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have h1 := hF.lower.abs_re_lt ⟨x, scale j / 4⟩ ((hF.lower.above _ le_rfl).2 hx)
    linarith [(abs_lt.1 h1).1]
  · have h1 : z ∉ boxUnion T.size T.chart := fun h => by
      obtain ⟨i, w, hw, rfl⟩ := (hT.mem_boxUnion_iff hz).1 h
      exact hd i w hw hz'
    refine ⟨?_, h1⟩
    have h2 : z ∈ T.curves.support ↔ z ∈ T.strings := (and_iff_left hz).symm
    rw [h2, hT.1, image_add_right, mem_preimage, ← sub_eq_add_neg]
    refine (and_iff_left ?_).trans ((and_iff_left hz).trans ?_)
    · rintro i ⟨w, hw, rfl⟩
      exact hd i w (interior_subset hw) hz'
    · rw [mem_preimage, mem_frame_iff (by simpa using hz'), inHole_lines, lines, mem_ofPred_eq,
        Complex.sub_re, Complex.ofReal_re]
  · have h1 : |z.re - ((j : ℝ) + 1) / 2| ≤ ((j : ℝ) + 1) / 2 :=
      abs_le.2 ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    rw [image_add_right, mem_preimage, ← sub_eq_add_neg, hre, mem_holeEnds_iff,
      or_iff_left (hV _ h1).1]
    exact exists_congr fun i => and_congr_right fun _ => by rw [sub_left_inj]
  · have h1 : {x ∈ (fun x => x + ((k : ℝ) + 1) / 2) '' holeEnds j k V | x < (rescale j 0).re} =
        (fun x => x + ((k : ℝ) + 1) / 2) ''
          {x ∈ V | x < (holeBase j k).re + scale j * (0 - ((j : ℝ) + 1) / 2)} := by
      have h2 := hre 0
      rw [Complex.zero_re] at h2
      ext x
      constructor
      · rintro ⟨⟨x, hx | hx, rfl⟩, h3⟩
        · obtain ⟨x, hx, rfl⟩ := hx
          have h4 : scale j * (0 - ((j : ℝ) + 1) / 2) < scale j * x :=
            mul_lt_mul_of_pos_left (by linarith [(abs_lt.1 (abs_lt_of_mem_places hx)).1]) hj
          simp only at h3
          linarith
        · exact ⟨x, ⟨hx, by simp only at h3; linarith⟩, rfl⟩
      · rintro ⟨x, ⟨hx, h3⟩, rfl⟩
        exact ⟨⟨x, .inr hx, rfl⟩, by simp only; linarith⟩
    rw [h1, ncard_image_of_injective _ (add_left_injective _), (hV _ ?_).2]
    · exact hp
    · rw [zero_sub, abs_neg, abs_of_pos (by positivity)]

/-- White regions have an even number of strings on their left. -/
theorem shade_eq_false_iff : shade false p = false ↔ Even p := by
  induction p with
  | zero => simp [shade]
  | succ p ih => rw [shade, Nat.even_add_one, ← ih, Bool.not_eq_false', Bool.not_eq_false]

/-- **Every list of slices with a hole is an annular tangle.** The tangles that it surrounds belong
to the lists in which the hole is filled. -/
theorem exists_isSurrounded {w : List (PlanarAlgebraB.Slice (Holed L))}
    (hw : Valid false k w k) (hj : holes w = [j]) {I : Type*}
    [Finite I] {t : I → List (PlanarAlgebraB.Slice L)}
    (ht : ∀ i, Valid false j (t i) j) :
    ∃ (A : LabelledAnnulusTangle L j k) (T : I → LabelledBoxTangle L j)
      (T' : I → LabelledBoxTangle L k), ∀ i, HasWord (T i) (t i) ∧
        HasWord (T' i) (fill (t i) w) ∧ A.IsSurrounded (T i) (T' i) := by
  obtain ⟨p, q, a, b, ha, hb, hp, hfill⟩ := exists_fill_valid hw hj
  obtain ⟨n, g, x, y, u, V, U, D, rfl, rfl, hd, hm, hF⟩ := exists_isFrame ha hb
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℂ ≃ₜ ℂ, ⇑ρ = rescale j :=
    let ⟨_, _, _, _, h⟩ := exists_similarity_rescale j
    ⟨_, h⟩
  have hs := scale_pos j
  choose n' f x' v S hl hd' hm' hS hT using fun i => exists_isStorey_middle (ht i)
  have hS' : ∀ i, IsStorey (fun a => (f i a).1) (v i) (1 / 4) (3 / 4) (((j : ℝ) + 1) / 2) (places j)
      (x' i) (places j) (S i) := fun i =>
    { hS i with abs_re_lt := fun z hz => ((hS i).abs_re_lt z hz).trans (by linarith) }
  have key := fun i => hF.eventually_exists_hasWord ha hb hp hd hm (hS' i) (hl i ▸ ht i) (hd' i)
    (hm' i)
  have key₀ := hF.eventually_exists_hasWord (f := (Empty.elim : Empty → Sigma L)) (v := Empty.elim)
    ha hb hp hd hm (x' := []) (isStorey_lines (finite_places j) fun _ => abs_lt_of_mem_places) rfl
    .nil nofun
  have hbox : ∀ᶠ l : ℝ in 𝓝[>] 0, ∀ i, ∀ z ∈ standardBox (g i).1, u i + l * (z - centre (g i).1) ∈
      {z : ℂ | z.im ∉ Icc (scale j / 4) (7 / 4 * scale j)} := eventually_forall_mem_box fun i => by
    refine (isClosed_Icc.preimage Complex.continuous_im).isOpen_compl.mem_nhds fun h => ?_
    have h1 := hm i
    rw [ShadedPlanar.discs_append, List.mem_append] at h1
    rcases h1 with h1 | h1
    · exact (hF.upper.im_mem h1).1.not_ge h.2
    · exact (hF.lower.im_mem h1).2.not_ge h.1
  obtain ⟨l, hl0, h1, h2, h3, h4⟩ := (eventually_mem_nhdsWithin.and (hbox.and (key₀.and
    ((eventually_all.2 key).and (eventually_all.2 fun i =>
      eventually_nhdsGT_zero_mul_left (inv_pos.2 hs) (hT i)))))).exists
  choose d _ hdl using fun a => exists_box (u a + (((k : ℝ) + 1) / 2 : ℝ)) hl0 (g a).1
  choose c _ hcl using fun i b =>
    exists_box (v i b + (((j : ℝ) + 1) / 2 : ℝ)) (mul_pos (inv_pos.2 hs) hl0) (f i b).1
  obtain ⟨T₀, -, hT₀⟩ := h2 (Sum.elim d Empty.elim) (by
    rintro (a | a) z
    exacts [hdl a z, a.elim])
  choose T hTw hTc using fun i => (h4 i).2.2 (c i) (hcl i)
  choose T' hTw' hTc' using fun i => h3 i (Sum.elim d fun b => (c i b).trans ρ) (by
    rintro (a | b) z
    · exact hdl a z
    · have h5 : ((scale j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
      have h6 := rescale_sub j k (c i b z)
      rw [sub_eq_iff_eq_add, hcl] at h6
      refine (congrFun hρ _).trans ((congrArg (rescale j) (hcl i b z)).trans (h6.trans ?_))
      simp only [Sum.elim_inr]
      push_cast
      field_simp
      ring)
  have hd₀ : ∀ a, ∀ z ∈ standardBox (g a).1,
      (d a z).im ∉ Ioo (scale j / 4) (7 / 4 * scale j) := fun a z hz h => by
    refine h1 a z hz (Ioo_subset_Icc_self ?_)
    have h5 := congrArg Complex.im (hdl a z)
    simp only [Complex.add_im, Complex.ofReal_im, add_zero] at h5
    rwa [Complex.add_im, ← h5]
  have hc₀ : ∀ i b, ∀ z ∈ standardBox (f i b).1, c i b z ∈ interior (standardBox j) :=
    fun i b z hz => by
    obtain ⟨h5, h6⟩ := (h4 i).2.1 b z hz
    obtain ⟨h7, h8⟩ := abs_lt.1 h5
    rw [mem_interior_standardBox, hcl, add_right_comm, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, add_zero]
    exact ⟨⟨by linarith, by linarith⟩, by linarith [h6.1], by linarith [h6.2]⟩
  have hT₀' : ConsistsOf T₀ g d (cut k (fun a => (g a).1) d
      ((fun z => z - (((k : ℝ) + 1) / 2 : ℝ)) ⁻¹' frame j k V U D (lines (places j)))) := by
    obtain ⟨h5, τ, hτ⟩ := hT₀
    refine ⟨h5.trans (ext fun z => and_congr_right fun _ => Sum.forall.trans
      (and_iff_left fun i => i.elim)), (Equiv.sumEmpty _ _).symm.trans τ, fun a => hτ (.inl a)⟩
  obtain ⟨A, hA⟩ :=
    (hF.hasStrip (shade_eq_false_iff.1 hp) hd₀ hT₀').exists_annulusTangle hρ hT₀'
  refine ⟨A, T, T', fun i => ⟨hTw i, ?_, hA (hTc i) ?_⟩⟩
  · rw [hfill, ← hl i]
    exact hTw' i
  · rw [cut_frame_eq hF.beside (hS' i) hρ hd₀ (hc₀ i)]
    exact hTc' i

end Checks.BoxTangle

end
