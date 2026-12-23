import Canon.Lemmas.Checks.ShadedTangle.Insertion

/-!
# Gluing shaded tangles is gluing their drawings

`Picture.glue` puts lists of slices in place of the discs of a list of slices. Jones
(*Planar algebras, I*, p.3) glues pictures: an input disc is removed and a tangle of its size is put
there, so that the marked points and the distinguished intervals match. Both agree.

* `eventually_isDrawing_glue`: given a drawing of `T` and drawings of tangles `P j`, let all input
  discs of `T` be small and put small copies of the drawings of the `P j` into them. This is a
  drawing of `T.glue P`.
* `eventually_isDrawing_glueWord`: the same for lists of slices which start from some strands.
-/

open Set Filter Topology ShadedPlanar FurtherNotions FurtherNotions.PlanarIsotopy

noncomputable section

namespace Checks.ShadedTangle

variable {J : Type} {I : J → Type} {Y : J → Colour} {X : ∀ j, I j → Colour} {v : J → ℂ}
  {u : ∀ j, I j → ℂ} {s t r l : ℝ} {A B : Set ℝ} {w : List (Slice J)} {z : ∀ j, List (Slice (I j))}
  {S : Set ℂ} {K : J → Set ℂ} {e : List ℂ} {a b : ℂ} {p n : ℕ} {j : J}

/-- The slice of a vertex is that of its disc. -/
theorem forall₂_name (hw : List.Forall₂ (IsEvent Y v S) w e)
    (he : e.Pairwise fun a b => a.im < b.im) :
    List.Forall₂ (fun g b => IsEvent Y v S g b ∧ g ∈ w ∧ b ∈ e ∧
      ∀ j ∈ discs w, v j = b → g.name? = some j) w e := by
  rw [List.forall₂_iff_get] at hw ⊢
  refine ⟨hw.1, fun i h1 h2 => ⟨hw.2 i h1 h2, List.get_mem .., List.get_mem .., fun j hj h => ?_⟩⟩
  obtain ⟨p, hp⟩ := mem_discs.1 hj
  obtain ⟨⟨i', h3⟩, h4⟩ := List.mem_iff_get.1 hp
  have h5 := hw.2 i' h3 (hw.1 ▸ h3)
  rw [h4] at h5
  have h6 : e.Nodup := he.imp fun hab => ne_of_apply_ne Complex.im hab.ne
  have h7 := (List.Nodup.get_inj_iff h6).1 (h.symm.trans h5.2.2.1)
  simp only [Fin.mk.injEq] at h7
  subst h7
  rw [h4]
  rfl

/-- An event of `S` is one of every set that agrees with `S` near it, with another name of its disc
and with the position which is found there. -/
theorem isEvent_map {κ ι : Type} {X : ι → Colour} {X' : κ → Colour} {f : ι → κ} {v : ι → ℂ}
    {v' : κ → ℂ} {S' : Set ℂ} {g : Slice ι} (h : IsEvent X v S g a)
    (hS : ∀ᶠ b in 𝓝 a, b ∈ S' ↔ b ∈ S) (hp : leftCount S' a = p + g.pos)
    (hX : ∀ i, X' (f i) = X i) (hv : ∀ i, v' (f i) = v i) :
    IsEvent X' v' S' ((g.map f).shift p) a := by
  obtain ⟨ha, -, h⟩ := h
  refine ⟨hS.self_of_nhds.2 ha, hp.trans (by cases g <;> rfl), ?_⟩
  cases g with
  | min q =>
    obtain ⟨f, hf, h1, h2, h⟩ := h
    exact ⟨f, hf, h1, h2, by filter_upwards [h, hS] with b h3 h4 using h4.trans h3⟩
  | max q =>
    obtain ⟨f, hf, h1, h2, h⟩ := h
    exact ⟨f, hf, h1, h2, by filter_upwards [h, hS] with b h3 h4 using h4.trans h3⟩
  | disc q i =>
    refine ⟨(hv i).trans h.1, ?_⟩
    filter_upwards [h.2, hS] with b h3 h4
    rw [h4, h3, hX]

section Events

variable (hw : List.Forall₂ (IsEvent Y v S) w e) (he : e.Pairwise fun a b => a.im < b.im)
  (hl : IsSmall Y v s t r w S e l)
  (hK : ∀ j, IsDrawing (X j) (u j) (-1 / 2) (1 / 2) (1 / 2) ∅ (z j) (ends (2 * (Y j).2)) (K j))
include hl hK

/-- At the height of a minimum or maximum nothing is changed. -/
theorem eventually_mem_insertion_iff (hb : b ∈ e) (hv : ∀ j ∈ discs w, v j ≠ b) :
    ∀ᶠ y in 𝓝 b.im, ∀ c : ℂ, c.im = y → (c ∈ insertion Y v w S K l ↔ c ∈ S) := by
  filter_upwards [Metric.ball_mem_nhds b.im hl.pos] with y hy c hc
  refine mem_insertion_iff_mem hl hK fun j hj => ?_
  have h1 := hl.height j hj b hb (hv j hj).symm
  have h2 := Complex.abs_im_le_norm (c - v j)
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, ← hc] at hy
  rw [Complex.sub_im] at h2
  have h3 := abs_sub_le b.im c.im (v j).im
  linarith [hl.pos]

include hw he in
/-- Near a copy there is the copy. -/
theorem eventually_mem_insertion_iff_mem_image (hj : j ∈ discs w) (ha : ‖(l : ℂ)⁻¹ * (a - v j)‖ < 4)
    (ha' : ((l : ℂ)⁻¹ * (a - v j)).im < 3 / 4) :
    ∀ᶠ b in 𝓝 a, b ∈ insertion Y v w S K l ↔ b ∈ (fun b : ℂ => v j + l * b) '' K j := by
  have hl' : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.pos.ne'
  have h1 : Continuous fun a : ℂ => (l : ℂ)⁻¹ * (a - v j) := by fun_prop
  filter_upwards [h1.norm.continuousAt.eventually (gt_mem_nhds ha),
    (Complex.continuous_im.comp h1).continuousAt.eventually (gt_mem_nhds ha')] with b hb hb'
  have h2 : b = v j + l * ((l : ℂ)⁻¹ * (b - v j)) := by
    rw [mul_inv_cancel_left₀ hl', add_sub_cancel]
  rw [mem_insertion_iff_mem_spread hw he hl hK hj, mem_spread_iff_mem (hK j) hb'.le]
  · nth_rw 2 [h2]
    rw [affine_mem_image hl.pos]
  · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hl.pos.le, ← div_eq_inv_mul,
      div_lt_iff₀ hl.pos] at hb
    exact hb

include hw he in
/-- The events of a copy. -/
theorem isEvent_copy (h : IsDrawing Y v s t r A w B S) (hj : j ∈ discs w) {g : Slice (I j)}
    (ha : IsEvent (X j) (u j) (K j) g a) :
    IsEvent (fun q : Σ j, I j => X q.1 q.2) (fun q => v q.1 + l * u q.1 q.2)
      (insertion Y v w S K l) ((g.map (Sigma.mk j)).shift (leftCount S (v j))) (v j + l * a) := by
  have hl' : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.pos.ne'
  have h1 : (l : ℂ)⁻¹ * (v j + l * a - v j) = a := by
    rw [add_sub_cancel_left, inv_mul_cancel_left₀ hl']
  have ha' : |a.im| < 1 / 2 := abs_lt.2 ⟨by linarith [ha.lt_im (hK j).below], ha.im_lt (hK j).above⟩
  refine isEvent_map (ha.affine hl.pos (v j)) ?_ ?_ (fun _ => rfl) fun _ => rfl
  · refine eventually_mem_insertion_iff_mem_image hw he hl hK hj ?_ ?_ <;> rw [h1]
    · have h2 := Complex.norm_le_abs_re_add_abs_im a
      have h3 := (hK j).abs_re_lt a ha.1
      linarith
    · linarith [le_abs_self a.im]
  · rw [leftCount_insertion hw he hl hK h hj ha.1 ha', ha.2.1]

end Events

/-- The events of the glued drawing which come from the event `b` of the drawing: those of the copy,
if `b` is a vertex, and `b` itself, if it is a minimum or a maximum. -/
def eventsAt (v : J → ℂ) (w : List (Slice J)) (E : J → List ℂ) (l : ℝ) (b : ℂ) : List ℂ :=
  open Classical in
  if h : ∃ j ∈ discs w, v j = b then (E h.choose).map fun c => b + l * c else [b]

section EventsAt

variable {E : J → List ℂ} (hw : List.Forall₂ (IsEvent Y v S) w e)
  (he : e.Pairwise fun a b => a.im < b.im) (hl : IsSmall Y v s t r w S e l)

/-- An event that is no vertex gives itself alone. -/
theorem eventsAt_of_ne (h : ∀ j ∈ discs w, v j ≠ b) : eventsAt v w E l b = [b] :=
  dif_neg fun ⟨j, hj, h1⟩ => h j hj h1

include hw he hl in
/-- The vertex of the disc `j` gives the events of the copy that is put there. -/
theorem eventsAt_vertex (hj : j ∈ discs w) :
    eventsAt v w E l (v j) = (E j).map fun c => v j + l * c := by
  have h : ∃ i ∈ discs w, v i = v j := ⟨j, hj, rfl⟩
  have h1 : h.choose = j := by
    by_contra hne
    have h2 := height_lt hw he hl h.choose_spec.1 hj hne
    rw [h.choose_spec.2, sub_self, abs_zero] at h2
    linarith [hl.pos]
  rw [eventsAt, dif_pos h, h1]

include hw he hl in
/-- The events which come from `b` are near `b`. -/
theorem abs_im_sub_le (hE : ∀ j, ∀ c ∈ E j, |c.im| < 1 / 2) (ha : a ∈ eventsAt v w E l b) :
    a = b ∨ (∃ j ∈ discs w, v j = b) ∧ |a.im - b.im| ≤ l := by
  by_cases h : ∃ j ∈ discs w, v j = b
  · obtain ⟨j, hj, rfl⟩ := h
    rw [eventsAt_vertex hw he hl hj, List.mem_map] at ha
    obtain ⟨c, hc, rfl⟩ := ha
    refine Or.inr ⟨⟨j, hj, rfl⟩, ?_⟩
    rw [Complex.add_im, Complex.im_ofReal_mul, add_sub_cancel_left, abs_mul, abs_of_pos hl.pos]
    exact mul_le_of_le_one_right hl.pos.le (by linarith [hE j c hc])
  · push Not at h
    rw [eventsAt_of_ne h, List.mem_singleton] at ha
    exact Or.inl ha

include hw he hl in
/-- The events of the glued drawing are listed in the order of their heights. -/
theorem pairwise_eventsAt (hE : ∀ j, ∀ c ∈ E j, |c.im| < 1 / 2)
    (hE' : ∀ j, (E j).Pairwise fun a b => a.im < b.im) :
    (e.flatMap (eventsAt v w E l)).Pairwise fun a b => a.im < b.im := by
  have hl0 := hl.pos
  refine List.pairwise_flatMap.2 ⟨fun b hb => ?_, ?_⟩
  · by_cases h : ∃ j ∈ discs w, v j = b
    · obtain ⟨j, hj, rfl⟩ := h
      rw [eventsAt_vertex hw he hl hj]
      refine List.pairwise_map.2 ((hE' j).imp fun hab => ?_)
      rw [Complex.add_im, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
      gcongr
    · push Not at h
      rw [eventsAt_of_ne h]
      exact List.pairwise_singleton ..
  · refine he.imp_of_mem fun {a b} ha hb hab x hx y hy => ?_
    have hne : a ≠ b := ne_of_apply_ne Complex.im hab.ne
    have h3 : |a.im - b.im| = b.im - a.im := by rw [abs_sub_comm, abs_of_pos (sub_pos.2 hab)]
    rcases abs_im_sub_le hw he hl hE hx with rfl | ⟨⟨i, hi, rfl⟩, h1⟩ <;>
      rcases abs_im_sub_le hw he hl hE hy with rfl | ⟨⟨j, hj, rfl⟩, h2⟩
    · exact hab
    · have h4 := hl.height j hj _ ha hne
      have := neg_le_abs (y.im - (v j).im)
      linarith
    · have h4 := hl.height i hi _ hb hne.symm
      have := le_abs_self (x.im - (v i).im)
      rw [abs_sub_comm] at h4
      linarith
    · have h4 := hl.height j hj _ ha hne
      have := neg_le_abs (y.im - (v j).im)
      have := le_abs_self (x.im - (v i).im)
      linarith

include hw he hl in
/-- The events of the glued drawing are the slices of the glued list, in the same order. -/
theorem forall₂_eventsAt (h : IsDrawing Y v s t r A w B S)
    (hK : ∀ j, IsDrawing (X j) (u j) (-1 / 2) (1 / 2) (1 / 2) ∅ (z j) (ends (2 * (Y j).2)) (K j))
    (hE' : ∀ j, List.Forall₂ (IsEvent (X j) (u j) (K j)) (z j) (E j)) :
    List.Forall₂ (IsEvent (fun q : Σ j, I j => X q.1 q.2) (fun q => v q.1 + l * u q.1 q.2)
      (insertion Y v w S K l)) (glueWord z w) (e.flatMap (eventsAt v w E l)) := by
  refine List.rel_flatMap (forall₂_name hw he) fun g b hgb => ?_
  obtain ⟨h1, hg, hb, h2⟩ := hgb
  cases g with
  | min p =>
    have hv : ∀ j ∈ discs w, v j ≠ b := fun j hj h3 => nomatch h2 j hj h3
    rw [eventsAt_of_ne hv]
    have h3 : IsEvent Y v (insertion Y v w S K l) _ b :=
      h1.congr_im (eventually_mem_insertion_iff hl hK hb hv) fun _ _ => rfl
    exact .cons h3 .nil
  | max p =>
    have hv : ∀ j ∈ discs w, v j ≠ b := fun j hj h3 => nomatch h2 j hj h3
    rw [eventsAt_of_ne hv]
    have h3 : IsEvent Y v (insertion Y v w S K l) _ b :=
      h1.congr_im (eventually_mem_insertion_iff hl hK hb hv) fun _ _ => rfl
    exact .cons h3 .nil
  | disc p j =>
    have hj : j ∈ discs w := mem_discs.2 ⟨p, hg⟩
    obtain ⟨-, h3, rfl, -⟩ := h1
    rw [eventsAt_vertex hw he hl hj]
    refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 ((hE' j).imp fun g c hc => ?_))
    have h4 : leftCount S (v j) = p := h3
    exact h4 ▸ isEvent_copy hw he hl hK h hj hc

include hw he hl in
/-- The points of the glued drawing which are no events are regular. -/
theorem isRegularAt_insertion
    (hK : ∀ j, IsDrawing (X j) (u j) (-1 / 2) (1 / 2) (1 / 2) ∅ (z j) (ends (2 * (Y j).2)) (K j))
    (hS : ∀ a ∈ S, a ∈ e ∨ IsRegularAt S a) (hE : ∀ j, ∀ a ∈ K j, a ∈ E j ∨ IsRegularAt (K j) a)
    (ha : a ∈ insertion Y v w S K l) :
    a ∈ e.flatMap (eventsAt v w E l) ∨ IsRegularAt (insertion Y v w S K l) a := by
  have hl' : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.pos.ne'
  by_cases hfar : ∀ j ∈ discs w, 4 * l ≤ ‖a - v j‖
  · have h1 : ∀ᶠ b in 𝓝 a, b ∈ insertion Y v w S K l ↔ b ∈ S := by
      filter_upwards [Metric.ball_mem_nhds a hl.pos] with b hb
      refine mem_insertion_iff_mem hl hK fun j hj => ?_
      rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hb
      linarith [norm_sub_le_norm_sub_add_norm_sub a b (v j), hfar j hj, hl.pos]
    refine (hS a (h1.self_of_nhds.1 ha)).imp (fun h2 => List.mem_flatMap.2 ⟨a, h2, ?_⟩)
      fun h2 => h2.congr h1
    rw [eventsAt_of_ne, List.mem_singleton]
    rintro j hj rfl
    have h3 := hfar j hj
    rw [sub_self, norm_zero] at h3
    linarith [hl.pos]
  · push Not at hfar
    obtain ⟨j, hj, haj⟩ := hfar
    obtain ⟨c, rfl⟩ : ∃ c, v j + l * c = a :=
      ⟨(l : ℂ)⁻¹ * (a - v j), by rw [mul_inv_cancel_left₀ hl', add_sub_cancel]⟩
    have h1 : ∀ᶠ b in 𝓝 (v j + l * c), b ∈ insertion Y v w S K l ↔
        b ∈ (fun b : ℂ => v j + l * b) '' spread (2 * (Y j).2) (K j) := by
      have h2 : Continuous fun a : ℂ => ‖a - v j‖ := by fun_prop
      filter_upwards [h2.continuousAt.eventually (gt_mem_nhds haj)] with b hb
      rw [mem_insertion_iff_mem_spread hw he hl hK hj hb, ← affine_mem_image hl.pos (v j),
        mul_inv_cancel_left₀ hl', add_sub_cancel]
    have hc := (affine_mem_image hl.pos _).1 (h1.self_of_nhds.1 ha)
    rcases lt_or_ge (1 / 2) c.im with h2 | h2
    · exact Or.inr (((isRegularAt_spread (hK j) hc h2).affine hl.pos (v j)).congr h1)
    · have h3 : ∀ᶠ b in 𝓝 c, b ∈ spread (2 * (Y j).2) (K j) ↔ b ∈ K j := by
        filter_upwards [Complex.continuous_im.continuousAt.eventually
          (gt_mem_nhds (show c.im < 3 / 4 by linarith))] with b hb
        exact mem_spread_iff_mem (hK j) hb.le
      obtain ⟨p, hp⟩ := mem_discs.1 hj
      refine (hE j c (h3.self_of_nhds.1 hc)).imp (fun h4 => List.mem_flatMap.2
        ⟨v j, (isEvent_disc hw hp).1, ?_⟩) fun h4 => ((h4.congr h3).affine hl.pos (v j)).congr h1
      rw [eventsAt_vertex hw he hl hj]
      exact List.mem_map_of_mem h4

end EventsAt

/-- The glued drawing is closed. -/
theorem isClosed_insertion (hS : IsClosed S)
    (hK : ∀ j, IsDrawing (X j) (u j) (-1 / 2) (1 / 2) (1 / 2) ∅ (z j) (ends (2 * (Y j).2)) (K j)) :
    IsClosed (insertion Y v w S K l) := by
  have h1 : insertion Y v w S K l = (⋃ j ∈ {j | j ∈ discs w}, {a | ‖a - v j‖ ≤ 2 * l ∧
      (l : ℂ)⁻¹ * (a - v j) ∈ spread (2 * (Y j).2) (K j)}) ∪
      (S ∩ ⋂ j ∈ discs w, {a | 2 * l ≤ ‖a - v j‖}) := by
    ext a
    simp only [insertion, mem_ofPred_eq, mem_union, mem_iUnion, mem_inter_iff, mem_iInter,
      exists_prop]
  have h2 (j : J) : Continuous fun a : ℂ => ‖a - v j‖ := by fun_prop
  have h3 (j : J) : Continuous fun a : ℂ => (l : ℂ)⁻¹ * (a - v j) := by fun_prop
  rw [h1]
  exact ((discs w).finite_toSet.isClosed_biUnion fun j _ => (isClosed_le (h2 j)
    continuous_const).inter ((isClosed_spread (hK j)).preimage (h3 j))).union
    (hS.inter (isClosed_biInter fun j _ => isClosed_le continuous_const (h2 j)))

/-- **Small drawings in place of the vertices** of a drawing of the slices `w` form a drawing of the
slices in which every disc of `w` is replaced by the slices of its drawing. Near the vertex `v j`
the new drawing is the copy of `K j`, and at some distance from the vertices it is `S`. -/
theorem eventually_isDrawing_glueWord (h : IsDrawing Y v s t r A w B S)
    (hK : ∀ j, IsDrawing (X j) (u j) (-1 / 2) (1 / 2) (1 / 2) ∅ (z j) (ends (2 * (Y j).2)) (K j)) :
    ∀ᶠ l : ℝ in 𝓝[>] 0, ∃ S' : Set ℂ,
      IsDrawing (fun q : Σ j, I j => X q.1 q.2) (fun q => v q.1 + l * u q.1 q.2) s t r A
        (glueWord z w) B S' ∧
      (∀ j ∈ discs w, ∀ a : ℂ, |a.re| ≤ 1 / 2 → |a.im| ≤ 1 / 2 → (v j + l * a ∈ S' ↔ a ∈ K j)) ∧
      ∀ a : ℂ, (∀ j ∈ discs w, 2 * l ≤ ‖a - v j‖) → (a ∈ S' ↔ a ∈ S) := by
  obtain ⟨e, he, hw, hreg, hst⟩ := h.exists_events
  choose E hE hEz hEK hEs using fun j => (hK j).exists_events
  have hE' : ∀ j, ∀ c ∈ E j, |c.im| < 1 / 2 := fun j c hc =>
    abs_lt.2 ⟨by linarith [(hEs j c hc).1], (hEs j c hc).2⟩
  filter_upwards [eventually_isSmall h he hw hst] with l hl
  have hfar {a : ℂ} (ha : ∀ j ∈ discs w, 2 * l ≤ |a.im - (v j).im|) :
      a ∈ insertion Y v w S K l ↔ a ∈ S := mem_insertion_iff_mem hl hK fun j hj =>
    (ha j hj).trans (by simpa using Complex.abs_im_le_norm (a - v j))
  refine ⟨insertion Y v w S K l, ⟨isClosed_insertion h.isClosed hK, ?_, fun a ha => ?_,
    fun a ha => ?_, e.flatMap (eventsAt v w E l), pairwise_eventsAt hw he hl hE' hE,
    forall₂_eventsAt hw he hl h hK hEz, fun a ha => isRegularAt_insertion hw he hl hK hreg hEK ha⟩,
    fun j hj a ha ha' => ?_, fun a ha => mem_insertion_iff_mem hl hK ha⟩
  · rintro a (⟨j, hj, h1, -⟩ | ⟨h1, -⟩)
    · have h2 := (hl.inside j hj).1
      have h3 := (Complex.abs_re_le_norm (a - v j)).trans h1
      have h4 := abs_sub_abs_le_abs_sub a.re (v j).re
      rw [Complex.sub_re] at h3
      linarith [hl.pos]
    · exact h.abs_re_lt a h1
  · rw [hfar fun j hj => ?_, h.below a ha]
    have h1 := (hl.inside j hj).2.1
    have h2 := neg_le_abs (a.im - (v j).im)
    linarith [hl.pos]
  · rw [hfar fun j hj => ?_, h.above a ha]
    have h1 := (hl.inside j hj).2.2
    have h2 := le_abs_self (a.im - (v j).im)
    linarith [hl.pos]
  · have hl' : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.pos.ne'
    rw [mem_insertion_iff_mem_spread hw he hl hK hj, add_sub_cancel_left,
      inv_mul_cancel_left₀ hl', mem_spread_iff_mem (hK j)]
    · linarith [le_abs_self a.im]
    · rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.pos.le, mul_comm]
      have h1 := Complex.norm_le_abs_re_add_abs_im a
      exact mul_lt_mul_of_pos_right (by linarith) hl.pos

/-- **Gluing of tangles is gluing of drawings**: in a drawing of `T`, small copies of drawings of
the tangles `P j` in place of the input discs form a drawing of `T.glue P`. -/
theorem eventually_isDrawing_glue {Z : Colour} {T : Picture Y Z} {P : ∀ j, Picture (X j) (Y j)}
    (hT : IsDrawing Y v (-1 / 2) (1 / 2) (1 / 2) ∅ T.word (ends (2 * Z.2)) S)
    (hP : ∀ j, IsDrawing (X j) (u j) (-1 / 2) (1 / 2) (1 / 2) ∅ (P j).word (ends (2 * (Y j).2))
      (K j)) :
    ∀ᶠ l : ℝ in 𝓝[>] 0, ∃ S' : Set ℂ,
      IsDrawing (fun q : Σ j, I j => X q.1 q.2) (fun q => v q.1 + l * u q.1 q.2) (-1 / 2) (1 / 2)
        (1 / 2) ∅ (T.glue P).word (ends (2 * Z.2)) S' ∧
      (∀ j, ∀ a : ℂ, |a.re| ≤ 1 / 2 → |a.im| ≤ 1 / 2 → (v j + l * a ∈ S' ↔ a ∈ K j)) ∧
      ∀ a : ℂ, (∀ j, 2 * l ≤ ‖a - v j‖) → (a ∈ S' ↔ a ∈ S) := by
  filter_upwards [eventually_isDrawing_glueWord hT hP] with l ⟨S', h1, h2, h3⟩
  exact ⟨S', h1, fun j => h2 j (T.mem j), fun a ha => h3 a fun j _ => ha j⟩

end Checks.ShadedTangle

end
