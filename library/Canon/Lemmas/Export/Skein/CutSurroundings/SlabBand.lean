/-
Diagrams pictured in a box as stacks of common diagrams and slabs holding their parts.
-/
import Canon.Lemmas.Export.Skein.CutSurroundings.SlabCut
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.SlabBand

/-!
# Common diagrams around the slabs of a box

Diagrams pictured in an affine box with a band of heights free of coupons outside deform into
stacks of one diagram, slabs of common vertical ribbons and small copies of their parts, and one
diagram.  The geometry is that of `RibbonGraphB.SurfaceDiagram.IsCubePicture.exists_slab`, whose
statement keeps the outer parts as morphisms only.

## Main results

* `Export.exists_diagrams_around_slab`: the common diagrams below and above.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB RibbonGraphB.SurfaceDiagram
open scoped Topology

universe w v u

noncomputable section

namespace Export

/-- A ratio below given positive bounds whose rectangle about a point misses finitely many other
points. -/
theorem exists_ratio_avoiding {Q : Set (ℝ × ℝ)} (hQ : Q.Finite) {c : ℝ × ℝ} (hc : c ∉ Q)
    {s r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    ∃ m : ℝ, 0 < m ∧ s * m ≤ r₁ ∧ m ≤ r₂ ∧
      ∀ a ∈ Q, ¬(|a.1 - c.1| < s * m ∧ |a.2 - c.2| < s * m / 2) := by
  have hlim : Tendsto (fun m : ℝ => s * m) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Continuous.tendsto (f := fun m : ℝ => s * m) (by fun_prop) 0).mono_left
      nhdsWithin_le_nhds
  have hfar : ∀ a ∈ Q, ∀ᶠ m in 𝓝[>] (0 : ℝ), ¬(|a.1 - c.1| < s * m ∧ |a.2 - c.2| < s * m / 2) :=
    fun a ha => (hlim.eventually_lt_const (u := max |a.1 - c.1| |a.2 - c.2|) (by
      by_contra h
      obtain ⟨h1, h2⟩ := max_le_iff.1 (not_lt.1 h)
      exact hc (Prod.ext (sub_eq_zero.1 (abs_nonpos_iff.1 h1))
        (sub_eq_zero.1 (abs_nonpos_iff.1 h2)) ▸ ha))).mono fun m hm hh => by
        rcases max_choice |a.1 - c.1| |a.2 - c.2| with e | e <;> rw [e] at hm
        · linarith [hh.1]
        · linarith [hh.2, abs_nonneg (a.2 - c.2)]
  obtain ⟨m, ⟨⟨hm₁, hm₂⟩, hma⟩, hm₀⟩ := ((((hlim.eventually_le_const h₁).and
    ((eventually_le_nhds h₂).filter_mono nhdsWithin_le_nhds)).and
      (hQ.eventually_all.2 hfar)).and self_mem_nhdsWithin).exists
  exact ⟨m, hm₀, hm₁, hm₂, hma⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B X Y : Boundary C} {n : ℕ} {c : (ℝ × ℝ) × ℝ} {s : ℝ}

/-- Diagrams pictured in a small box free of outside coupons near its heights, with vertical
ribbons beside it and near its ends, are stacks of common diagrams and slabs of the box. -/
theorem exists_diagrams_of_small_box (k : Type w) [CommRing k] {T₃ : Fin n → Diagram A B}
    {T' : Fin n → SurfaceDiagram openSquareOpens A.toSurface B.toSurface}
    {E : Fin n → Diagram X Y} {p : ℝ × ℝ} {w σ δ l u : ℝ}
    (hiso : ∀ i, (T₃ i).toSurface.Isomorphic (T' i)) (i₀ : Fin n)
    (hpic : IsCubePicture (affineBox (p, w) σ) (fun i => (E i).figure) T') (hσ : 0 < σ)
    (hδ : 0 < δ)
    (hpl : ∀ i c', ∀ q ∈ unitSquare,
      δ < ((E i).plaque c' q).2.2 ∧ δ < 1 - ((E i).plaque c' q).2.2)
    (hfree : ∀ i, ∀ v ∈ ((T' i).figure.outside (affineBox (p, w) σ '' Icc 0 1)).2, ∀ q,
      (v.1 q).2 ∉ Ioo l u)
    (hin : ∀ y ∈ Icc (w - σ / 2 - σ * δ) (w + σ / 2 + σ * δ),
      y ∈ Ioo l u ∧ y ∈ Ioo (0 : ℝ) 1)
    {Q A' B' : Boundary C}
    (hsplit : ∀ i, ∀ z ∈ (T' i).figure.1, z.1.2 ∈ Icc (w - σ / 2) (w + σ / 2) →
      z ∈ (Q.toSurface.segments (Icc 0 1)).1 ∨ z.1 ∈ affineBox (p, w) σ '' Icc 0 1)
    (hQ : ∀ i, ∀ z ∈ (Q.toSurface.segments (Icc (w - σ / 2) (w + σ / 2))).1,
      z ∈ (T' i).figure.1)
    (hcut : ∀ (top : Bool) i z, |z.1.2 - (w + σ * (level top - 1 / 2))| ≤ σ * δ →
      (z ∈ (T' i).figure.1 ↔
        z ∈ ((if top then B' else A').toSurface.segments (Icc 0 1)).1)) :
    ∃ (L : Diagram A A') (H : Diagram B' B) (S : Fin n → Diagram A' B'),
      (∀ i, (S i).figure = Q.cylinder ⊔ (E i).figure.map fun x =>
        (p.1 + 2 * σ * (x.1 - 1 / 2), p.2 + σ * (x.2.1 - 1 / 2), x.2.2)) ∧
      ∀ i, (T₃ i).toHom k =
        RibbonCat.stackHom k (L.toHom k) (RibbonCat.stackHom k ((S i).toHom k) (H.toHom k)) := by
  have hσδ : 0 < σ * δ := mul_pos hσ hδ
  have hmid : ∀ top, w + σ * (level top - 1 / 2) ∈ Icc (w - σ / 2) (w + σ / 2) := fun top => by
    cases top <;> simp only [level, Bool.false_eq_true, if_false, if_true] <;>
      constructor <;> linarith
  obtain ⟨hcuts, hsec⟩ : (∀ (top : Bool) i, (T' i).IsCut (w + σ * (level top - 1 / 2))) ∧
      ∀ (top : Bool) i, (if top then B' else A').toSurface.IsSection (T' i).figure
        (w + σ * (level top - 1 / 2)) := by
    refine ⟨fun top i => ⟨(if top then B' else A').toSurface, σ * δ, hσδ, hcut top i,
      fun v hv q => ?_⟩, fun top i => Set.ext fun z => ?_⟩
    · by_cases hmeet : (range v.1 ∩ affineBox (p, w) σ '' Icc 0 1).Nonempty
      · have hv' : v ∈ ((T' i).figure.inside (affineBox (p, w) σ '' Icc 0 1)).2 := ⟨hv, hmeet⟩
        rw [hpic.inside_eq i] at hv'
        obtain ⟨_, ⟨c', rfl⟩, rfl⟩ := hv'
        obtain ⟨e₁, e₂⟩ := hpl i c' q q.2
        have := mul_lt_mul_of_pos_left e₁ hσ
        have := mul_lt_mul_of_pos_left e₂ hσ
        simp only [Function.comp_apply, Set.domRestrict_apply, affineBox, lt_abs]
        cases top <;> simp only [level, Bool.false_eq_true, if_false, if_true]
        exacts [Or.inl (by linarith), Or.inr (by linarith)]
      · by_contra hn
        rw [not_lt, abs_le] at hn
        exact hfree i v ⟨hv, disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hmeet)⟩ q
          (hin _ ⟨by linarith [(hmid top).1], by linarith [(hmid top).2]⟩).1
    · rw [SurfaceBoundary.mem_segments_iff _ (J := Icc 0 1) (singleton_subset_iff.2
        (Ioo_subset_Icc_self (hin _ ⟨by linarith [(hmid top).1],
          by linarith [(hmid top).2]⟩).2))]
      exact and_congr_left fun hz => hcut top i z (by
        rw [hz, sub_self, abs_zero]
        exact hσδ.le)
  have ha : w - σ / 2 = w + σ * (level false - 1 / 2) := by simp [level]; ring
  have hb : w + σ / 2 = w + σ * (level true - 1 / 2) := by simp [level]; ring
  obtain ⟨L, H, S, hS, hTS⟩ := exists_diagrams_of_slab k T₃ T' hiso i₀
    (hin (w - σ / 2) ⟨by linarith, by linarith⟩).2.1 (by linarith : w - σ / 2 < w + σ / 2)
    (hin (w + σ / 2) ⟨by linarith, by linarith⟩).2.2 (X := A') (Y := B')
    (fun i => ha ▸ hcuts false i) (fun i => hb ▸ hcuts true i) (fun i => ha ▸ hsec false i)
    (fun i => hb ▸ hsec true i)
    (fun i => congrArg (SurfaceFigure.mapSpace _) (hpic.inside_eq_below hσ i₀ i))
    (fun i => congrArg (SurfaceFigure.mapSpace _) (hpic.inside_eq_above hσ i₀ i))
  refine ⟨L, H, S, fun i => Figure.toSurface_injective ((hS i).trans ?_), hTS⟩
  exact hpic.slabPart_affineBox hσ Q i
    (fun y hy => Ioo_subset_Icc_self (hin y ⟨by linarith [hy.1], by linarith [hy.2]⟩).2)
    (hsplit i) (hQ i) fun v hv q hq =>
      hfree i v hv q (hin _ ⟨by linarith [hq.1], by linarith [hq.2]⟩).1

/-- **Common diagrams around the slabs.**  Diagrams pictured in an affine box with a band free of
outside coupons deform into stacks of one diagram, slabs of fixed vertical ribbons and small
copies of their parts, and one diagram. -/
theorem exists_diagrams_around_slab (k : Type w) [CommRing k] {l u : ℝ}
    (T : Fin n → Diagram A B) (E : Fin n → Diagram X Y)
    (h : IsCubePicture (affineBox c s) (fun i => (E i).figure) fun i => (T i).toSurface)
    (i₀ : Fin n) (hs : 0 < s) (hl : c.2 ≤ l) (hlu : l < u) (hu : u ≤ c.2 + s / 4)
    (hfree : ∀ i, ∀ w ∈ ((T i).toSurface.figure.outside (affineBox c s '' Icc 0 1)).2, ∀ q,
      (w.1 q).2 ∉ Ioo l u) :
    ∃ (Q : Boundary C), c.1 ∈ openSquare ∧ (∀ a ∈ Q.pts, a.1 ≠ c.1) ∧ ∀ s₀ > (0 : ℝ),
      ∃ σ ∈ Ioc (0 : ℝ) s₀, ∃ (A' B' : Boundary C) (L : Diagram A A') (H : Diagram B' B)
        (S : Fin n → Diagram A' B'),
        A'.pts = Q.pts ∪ (fun a => ((c.1.1 + 2 * σ * (a.1.1 - 1 / 2),
            c.1.2 + σ * (a.1.2 - 1 / 2)), (2 * σ * a.2.1.1, σ * a.2.1.2), a.2.2)) '' X.pts ∧
        B'.pts = Q.pts ∪ (fun a => ((c.1.1 + 2 * σ * (a.1.1 - 1 / 2),
            c.1.2 + σ * (a.1.2 - 1 / 2)), (2 * σ * a.2.1.1, σ * a.2.1.2), a.2.2)) '' Y.pts ∧
        (∀ i, (S i).figure = Q.cylinder ⊔ (E i).figure.map fun x =>
          (c.1.1 + 2 * σ * (x.1 - 1 / 2), c.1.2 + σ * (x.2.1 - 1 / 2), x.2.2)) ∧
        ∃ T' : Fin n → Diagram A B, (∀ i, (T i).IsDeformableTo (T' i)) ∧ ∀ i, (T' i).toHom k =
          RibbonCat.stackHom k (L.toHom k) (RibbonCat.stackHom k ((S i).toHom k) (H.toHom k)) := by
  classical
  obtain ⟨t, e, Q, G, K, he, hte, hte', hG, hKU, hKO, hQc, hseg⟩ :=
    h.exists_band_motion T E i₀ hs hl hlu hu hfree
  obtain ⟨⟨⟨p1, -⟩, p2, -⟩, ⟨p3, -⟩, -⟩ :=
    h.cube.2.2.2 ((0, 0, 0) : ℝ × ℝ × ℝ) ⟨le_rfl, zero_le_one⟩
  obtain ⟨⟨⟨-, r1⟩, -, r2⟩, ⟨-, r3⟩, -⟩ :=
    h.cube.2.2.2 ((1, 1, 1) : ℝ × ℝ × ℝ) ⟨zero_le_one, le_rfl⟩
  simp only [affineBox] at p1 p2 p3 r1 r2 r3
  obtain ⟨δ, hδ, hδ8, hm⟩ := Diagram.exists_common_margin E
  -- the height of the small box inside the band
  set ζ : ℝ := 1 / 2 + (t - c.2) / s with hζ
  have hζe : s * (ζ - 1 / 2) = t - c.2 := by rw [hζ, add_sub_cancel_left]; field_simp
  have hζ₁ : 0 < ζ - 1 / 2 := (mul_pos_iff_of_pos_left hs).1 (by linarith)
  have hζ₂ : ζ - 1 / 2 < 1 / 4 := lt_of_mul_lt_mul_left (by linarith) hs.le
  have hζ' : ζ ∈ Icc (1 / 4 : ℝ) (3 / 4) := ⟨by linarith, by linarith⟩
  have hζδ : ζ ∈ Icc δ (1 - δ) := ⟨by linarith, by linarith⟩
  have hsδ : s * δ ≤ s * (1 / 8) := mul_le_mul_of_nonneg_left hδ8 hs.le
  refine ⟨Q, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, hQc, fun s₀ hs₀ => ?_⟩
  -- the squeeze
  obtain ⟨m, hm₀, hms, hm32, hmQ⟩ := exists_ratio_avoiding (Q.finite.image (·.1)) (c := c.1)
    (fun ⟨a, ha, hac⟩ => hQc a ha hac) (s := s) (lt_min hs₀ (show (0 : ℝ) < e / 4 by linarith))
    (show (0 : ℝ) < 1 / 32 by norm_num)
  obtain ⟨hms₀, hme⟩ := le_min_iff.1 hms
  have hband : ∀ y, |y - t| ≤ e → y ∈ Ioo (c.2 + s * (δ - 1 / 2)) (c.2 + s * (1 / 2 - δ)) :=
    fun y hy => by
      rw [abs_le] at hy
      exact ⟨by linarith, by linarith⟩
  have hsf : (1 - m) ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨T₃, T', hdef, hiso, hpic, hpts, hfree'⟩ := h.exists_squeezed_band hs hδ hδ8 hm
    (sf := 1 - m) ⟨by linarith, hsf.2⟩ (ζ := ζ) hζ' hG hKU (fun p hp => (hKO p hp).1) hband hfree
  rw [sub_sub_cancel] at hpic hfree'
  set σ : ℝ := s * m with hσ
  have hσ₀ : 0 < σ := mul_pos hs hm₀
  set w : ℝ := c.2 + s * ((1 - m) * (ζ - 1 / 2)) with hw
  have hwt : |w - t| ≤ σ / 4 := by
    rw [show w - t = -(s * m * (ζ - 1 / 2)) by rw [hw]; linear_combination hζe, abs_neg,
      abs_mul, abs_of_pos hσ₀, abs_of_pos hζ₁]
    linarith [mul_le_mul_of_nonneg_left hζ₂.le hσ₀.le]
  rw [abs_le] at hwt
  have hσδ : σ * δ ≤ σ * (1 / 8) := mul_le_mul_of_nonneg_left hδ8 hσ₀.le
  have hσδ₀ : 0 < σ * δ := mul_pos hσ₀ hδ
  have hσs : σ ≤ s * (1 / 32) := mul_le_mul_of_nonneg_left hm32 hs.le
  -- heights near the small box lie in the band and between the levels
  have hin : ∀ y ∈ Icc (w - σ / 2 - σ * δ) (w + σ / 2 + σ * δ),
      |y - t| ≤ e ∧ y ∈ Ioo l u ∧ y ∈ Ioo (0 : ℝ) 1 := fun y hy =>
    ⟨abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩,
      ⟨by linarith [hy.1], by linarith [hy.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  have hbox₁ : c.1.1 ∈ Icc σ (1 - σ) := ⟨by linarith, by linarith⟩
  have hbox₂ : c.1.2 ∈ Icc (σ / 2) (1 - σ / 2) := ⟨by linarith, by linarith⟩
  have hmQ' : ∀ a ∈ Q.pts, ¬(|a.1.1 - c.1.1| < σ ∧ |a.1.2 - c.1.2| < σ / 2) :=
    fun a ha => hmQ _ ⟨a, ha, rfl⟩
  obtain ⟨A', hA', hA's⟩ := Q.exists_union_smallCopy X hσ₀ hbox₁ hbox₂ hmQ'
  obtain ⟨B', hB', hB's⟩ := Q.exists_union_smallCopy Y hσ₀ hbox₁ hbox₂ hmQ'
  have hmid : ∀ top, w + σ * (level top - 1 / 2) ∈ Icc (w - σ / 2) (w + σ / 2) := fun top => by
    cases top <;> simp only [level, Bool.false_eq_true, if_false, if_true] <;>
      constructor <;> linarith
  -- near its ends the slab consists of vertical ribbons
  have hcut : ∀ (top : Bool) i z, |z.1.2 - (w + σ * (level top - 1 / 2))| ≤ σ * δ →
      (z ∈ (T' i).figure.1 ↔
        z ∈ ((if top then B' else A').toSurface.segments (Icc 0 1)).1) := by
    intro top i z hz
    obtain ⟨hze, -, hz01⟩ := hin z.1.2 (by
      have := abs_le.1 hz
      exact ⟨by linarith [(hmid top).1], by linarith [(hmid top).2]⟩)
    have hcol := mem_squeezed_column_iff (c := c) (E i) hs hδ hδ8 (sf := 1 - m) hsf (ζ := ζ)
      hζδ (hm i).1 (hm i).2.1 (hm i).2.2.1 top z (by rwa [sub_sub_cancel]) (hband _ hze)
    rw [sub_sub_cancel] at hcol
    rw [hpts i z hze, ← hseg i z hze, hcol]
    cases top
    · exact (or_congr Iff.rfl ⟨fun hd => ⟨Ioo_subset_Icc_self hz01, hd⟩, And.right⟩).trans
        (hA's z).symm
    · exact (or_congr Iff.rfl ⟨fun hd => ⟨Ioo_subset_Icc_self hz01, hd⟩, And.right⟩).trans
        (hB's z).symm
  have hsplit : ∀ i, ∀ z ∈ (T' i).figure.1, z.1.2 ∈ Icc (w - σ / 2) (w + σ / 2) →
      z ∈ (Q.toSurface.segments (Icc 0 1)).1 ∨ z.1 ∈ affineBox (c.1, w) σ '' Icc 0 1 :=
    fun i z hz hzI => by
    have hze := (hin z.1.2 ⟨by linarith [hzI.1], by linarith [hzI.2]⟩).1
    rcases (hpts i z hze).1 hz with h' | ⟨d, hd, -, rfl⟩
    · exact Or.inl ((hseg i z hze).2 h')
    · obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, -⟩ := (hm i).1 d hd
      refine Or.inr ?_
      have := affineBox_mainSqueeze_mem (c := c) (w := w) hs hδ (by linarith) (sf := 1 - m) hsf
        (ζ := ζ) hζδ (x := d.1) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (hband _ hze) (by rw [sub_sub_cancel]; exact hzI)
      rwa [sub_sub_cancel] at this
  have hQ : ∀ i, ∀ z ∈ (Q.toSurface.segments (Icc (w - σ / 2) (w + σ / 2))).1,
      z ∈ (T' i).figure.1 := fun i z hz => by
    have hzI := (SurfaceBoundary.mem_segments_iff _ (fun y hy => Ioo_subset_Icc_self
      (hin y ⟨by linarith [hy.1], by linarith [hy.2]⟩).2.2)).1 hz
    have hze := (hin z.1.2 ⟨by linarith [hzI.2.1], by linarith [hzI.2.2]⟩).1
    exact (hpts i z hze).2 (Or.inl ((hseg i z hze).1 hzI.1))
  obtain ⟨L, H, S, hS, hTS⟩ := exists_diagrams_of_small_box k hiso i₀ hpic hσ₀ hδ (l := l) (u := u)
    (fun i c' q hq => by
      obtain ⟨-, -, e₁, e₂⟩ := (hm i).2.2.2 c' q hq
      exact ⟨by linarith, by linarith⟩) hfree' (fun y hy => (hin y hy).2)
    hsplit hQ hcut
  exact ⟨σ, ⟨hσ₀, hms₀⟩, A', B', L, H, S, hA', hB', hS, T₃, hdef, hTS⟩

end Export

end
