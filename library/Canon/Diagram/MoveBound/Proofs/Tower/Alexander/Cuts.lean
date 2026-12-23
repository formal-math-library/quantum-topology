/-
Cutting the surface of a span along a polygon with a free inside.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Spans
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Discs

/-!
# Cuts

A polygon with a free inside at a height where no part ends cuts the sphere of a clean span into
two discs, each of which with the cell of the polygon is the surface of a smaller clean span.

## Main definitions

* `LowDimensionalTopology.Tower.Layering.prism`, `LowDimensionalTopology.Tower.Layering.IsPartOf`.

## Main statements

* `LowDimensionalTopology.Tower.Layering.exists_cut_at_height`.
-/

open Set Jordan Metric

noncomputable section

namespace LowDimensionalTopology.Tower.Layering

variable {D : Layering} {σ τ : Fin D.tubeCount → Option (ℝ × ℝ)} {e : Fin D.tubeCount}
  {q r s : ℝ × ℝ} {t : ℝ}

/-- The tube of a part with the two cells that close it. -/
def prism (D : Layering) (e : Fin D.tubeCount) (r : ℝ × ℝ) : Set Space3 :=
  tubeSet (D.cornerCount e) (D.corner e) r.1 r.2 ∪ atLevel r.1 '' cell (D.polygon e r.1) ∪
    atLevel r.2 '' cell (D.polygon e r.2)

/-- Every part of the second span lies in one of the first. -/
def IsPartOf (τ σ : Fin D.tubeCount → Option (ℝ × ℝ)) : Prop :=
  ∀ e, ∀ q ∈ τ e, ∃ r ∈ σ e, r.1 ≤ q.1 ∧ q.2 ≤ r.2

/-- The copy of a polygon at a height is a Jordan curve. -/
theorem isJordanCurve_image_polygon (ht : t ∈ Icc (D.level (D.gap e)) (D.level (D.gap e + 1))) :
    IsJordanCurve (atLevel t '' D.polygon e t) := by
  obtain ⟨γ, hγ, hinj, hr⟩ := isJordanCurve_polygon ht
  exact ⟨atLevel t ∘ γ, (continuous_atLevel_right t).comp hγ,
    fun a b h => hinj (atLevel_injective h).2, by rw [range_comp, hr]⟩

/-- A height strictly inside a part is no level. -/
theorem IsSpan.level_ne (hσ : D.IsSpan σ) (hr : r ∈ σ e) (h₁ : r.1 < t) (h₂ : t < r.2) :
    ∀ i, D.level i ≠ t := by
  intro i hi
  have h₃ := D.strictMono_level.lt_iff_lt.1 (((hσ e r hr).1.trans_lt h₁).trans_eq hi.symm)
  have h₄ := D.strictMono_level.lt_iff_lt.1 (hi.trans_lt (h₂.trans_le (hσ e r hr).2.2))
  omega

/-- A connected set in two closed sets that meet only outside it lies in one of them. -/
theorem subset_or_subset {A X Y : Set Space3} (hA : IsPreconnected A) (hX : IsClosed X)
    (hY : IsClosed Y) (h : A ⊆ X ∪ Y) (hd : ∀ x ∈ A, x ∈ X → x ∈ Y → False) : A ⊆ X ∨ A ⊆ Y :=
  isPreconnected_iff_subset_of_disjoint_closed.1 hA X Y hX hY h
    (eq_empty_iff_forall_notMem.2 fun x hx => hd x hx.1 hx.2.1 hx.2.2)

section Height

variable {e₀ : Fin D.tubeCount}

/-- The parts on the side of one half of the cut part, and that half. -/
def sideSpan (D : Layering) (σ : Fin D.tubeCount → Option (ℝ × ℝ)) (X : Set Space3)
    (e₀ : Fin D.tubeCount) (s : ℝ × ℝ) (e : Fin D.tubeCount) : Option (ℝ × ℝ) := by
  classical
  exact if e = e₀ then some s else
    if ∀ q ∈ σ e, tubeSet (D.cornerCount e) (D.corner e) q.1 q.2 ⊆ X then σ e else none

theorem mem_sideSpan {X : Set Space3} : q ∈ D.sideSpan σ X e₀ s e ↔ e = e₀ ∧ q = s ∨
    e ≠ e₀ ∧ q ∈ σ e ∧ tubeSet (D.cornerCount e) (D.corner e) q.1 q.2 ⊆ X := by
  classical
  unfold sideSpan
  split_ifs with h h'
  · simp [h, eq_comm]
  · exact ⟨fun hq => .inr ⟨h, hq, h' q hq⟩, fun hq => (hq.resolve_left fun h'' => h h''.1).2.1⟩
  · simp only [Option.mem_def, reduceCtorEq, false_iff, not_or, not_and]
    exact ⟨fun h'' => absurd h'' h, fun _ hq hsub => h' fun q' hq' => by
      rwa [Option.mem_unique (Option.mem_def.2 hq') (Option.mem_def.2 hq)] at *⟩

/-- One side of a cut at a height where no part ends. -/
theorem body_sideSpan (hσ : D.IsSpan σ) (hc : D.IsClean σ) (hlev : ∀ i, D.level i ≠ t)
    (hfree : ∀ e, e ∉ D.starts σ t ∧ e ∉ D.stops σ t) (hr : r ∈ σ e₀) (hlow : r.1 < t)
    (hhigh : t < r.2)
    (hin : ∀ e, ∀ q ∈ σ e, t ∈ Icc q.1 q.2 →
      Disjoint (inside (D.polygon e₀ t)) (D.polygon e t))
    {X Y : Set Space3} (hX : IsClosed X) (hY : IsClosed Y) (hXY : X ∪ Y = D.body σ)
    (hint : X ∩ Y = atLevel t '' D.polygon e₀ t) {s s' : ℝ × ℝ}
    (hs : s = (r.1, t) ∧ s' = (t, r.2) ∨ s = (t, r.2) ∧ s' = (r.1, t))
    (hsX : tubeSet (D.cornerCount e₀) (D.corner e₀) s.1 s.2 ⊆ X)
    (hsY : tubeSet (D.cornerCount e₀) (D.corner e₀) s'.1 s'.2 ⊆ Y) :
    ∃ τ, D.IsSpan τ ∧ D.IsClean τ ∧ D.body τ = X ∪ atLevel t '' cell (D.polygon e₀ t) ∧
      IsPartOf τ σ ∧ ∀ q ∈ τ e₀, ¬ (q.1 < t ∧ t < q.2) := by
  classical
  obtain ⟨hs1, hsr1, hsr2, hst, hends⟩ : s.1 < s.2 ∧ r.1 ≤ s.1 ∧ s.2 ≤ r.2 ∧
      (s.1 = t ∨ s.2 = t) ∧ ∀ h ≠ t, (s.1 = h → r.1 = h) ∧ (s.2 = h → r.2 = h) ∧
        (r.1 = h → s.1 = h ∨ s'.1 = h) ∧ (r.2 = h → s.2 = h ∨ s'.2 = h) := by
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · dsimp only
      refine ⟨by assumption, by linarith, by linarith, by tauto, fun h hh => ?_⟩
      tauto
  have hcover : ∀ h ∈ Icc r.1 r.2, h ∈ Icc s.1 s.2 ∨ h ∈ Icc s'.1 s'.2 := fun h hh => by
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (le_total h t).imp (fun h' => ⟨hh.1, h'⟩) fun h' => ⟨h', hh.2⟩
    · exact (le_total t h).imp (fun h' => ⟨h', hh.2⟩) fun h' => ⟨hh.1, h'⟩
  have hside : ∀ e ≠ e₀, ∀ q ∈ σ e, tubeSet (D.cornerCount e) (D.corner e) q.1 q.2 ⊆ X ∨
      tubeSet (D.cornerCount e) (D.corner e) q.1 q.2 ⊆ Y := by
    intro e he q hq
    refine subset_or_subset (isPreconnected_sweep isPreconnected_Icc fun h hh =>
      D.isSimple e h (hσ.mem_gap hq hh)) hX hY ?_ fun x hx hxX hxY => ?_
    · rintro x ⟨h, hh, z, hz, rfl⟩
      rw [hXY, atLevel_mem_body]
      exact .inl ⟨e, q, hq, hh, hz⟩
    · obtain ⟨h, hh, z, hz, rfl⟩ := hx
      have hmem := hint.subset ⟨hxX, hxY⟩
      obtain ⟨rfl, hz'⟩ := atLevel_mem_image.1 hmem
      exact (hσ.disjoint_polygon hlev he hq hh hr ⟨hlow.le, hhigh.le⟩).le_bot ⟨hz, hz'⟩
  set τ := D.sideSpan σ X e₀ s with hτdef
  have hτ : ∀ {e q}, q ∈ τ e → (e = e₀ ∧ q = s ∨ e ≠ e₀ ∧ q ∈ σ e) ∧
      tubeSet (D.cornerCount e) (D.corner e) q.1 q.2 ⊆ X := by
    intro e q hq
    rcases mem_sideSpan.1 hq with ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩
    exacts [⟨.inl ⟨rfl, rfl⟩, hsX⟩, ⟨.inr ⟨h1, h2⟩, h3⟩]
  have hpart : IsPartOf τ σ := fun e q hq => by
    rcases (hτ hq).1 with ⟨rfl, rfl⟩ | ⟨-, h⟩
    exacts [⟨r, hr, hsr1, hsr2⟩, ⟨q, h, le_rfl, le_rfl⟩]
  have hτspan : D.IsSpan τ := fun e q hq => by
    rcases (hτ hq).1 with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact ⟨(hσ e r hr).1.trans hsr1, hs1, hsr2.trans (hσ e r hr).2.2⟩
    · exact hσ e q h
  have hstarts : ∀ h ≠ t, ∀ e, e ∈ D.starts τ h → e ∈ D.starts σ h := fun h hh e he => by
    obtain ⟨q, hq, rfl⟩ := D.mem_starts.1 he
    rcases (hτ hq).1 with ⟨rfl, rfl⟩ | ⟨-, hq'⟩
    exacts [D.mem_starts.2 ⟨r, hr, ((hends _ hh).1 rfl)⟩, D.mem_starts.2 ⟨q, hq', rfl⟩]
  have hstops : ∀ h ≠ t, ∀ e, e ∈ D.stops τ h → e ∈ D.stops σ h := fun h hh e he => by
    obtain ⟨q, hq, rfl⟩ := D.mem_stops.1 he
    rcases (hτ hq).1 with ⟨rfl, rfl⟩ | ⟨-, hq'⟩
    exacts [D.mem_stops.2 ⟨r, hr, ((hends _ hh).2.1 rfl)⟩, D.mem_stops.2 ⟨q, hq', rfl⟩]
  have huniq : ∀ e, e ∈ D.starts τ t ∨ e ∈ D.stops τ t → e = e₀ := by
    rintro e (he | he)
    · obtain ⟨q, hq, h⟩ := D.mem_starts.1 he
      rcases (hτ hq).1 with ⟨rfl, -⟩ | ⟨-, hq'⟩
      exacts [rfl, absurd (D.mem_starts.2 ⟨q, hq', h⟩) (hfree e).1]
    · obtain ⟨q, hq, h⟩ := D.mem_stops.1 he
      rcases (hτ hq).1 with ⟨rfl, -⟩ | ⟨-, hq'⟩
      exacts [rfl, absurd (D.mem_stops.2 ⟨q, hq', h⟩) (hfree e).2]
  have hse₀ : s ∈ τ e₀ := mem_sideSpan.2 (.inl ⟨rfl, rfl⟩)
  have he₀t : e₀ ∈ D.starts τ t ∨ e₀ ∈ D.stops τ t :=
    hst.imp (fun h => D.mem_starts.2 ⟨s, hse₀, h⟩) fun h => D.mem_stops.2 ⟨s, hse₀, h⟩
  refine ⟨τ, hτspan, ?_, ?_, hpart, fun q hq => ?_⟩
  · -- clean
    intro h hh e he
    by_cases ht : h = t
    · subst ht
      obtain rfl := huniq e he
      refine ⟨huniq, fun e' hne q hq hq' => ?_⟩
      obtain ⟨q₀, hq₀, hle, hge⟩ := hpart e' q hq
      exact disjoint_union_left.2 ⟨hin e' q₀ hq₀ ⟨hle.trans hq'.1, hq'.2.trans hge⟩,
        hσ.disjoint_polygon hh (Ne.symm hne) hr ⟨hlow.le, hhigh.le⟩ hq₀
          ⟨hle.trans hq'.1, hq'.2.trans hge⟩⟩
    · obtain ⟨h₁, h₂⟩ := hc h hh e (he.imp (hstarts h ht e) (hstops h ht e))
      refine ⟨fun e' he' => h₁ e' (he'.imp (hstarts h ht e') (hstops h ht e')),
        fun e' hne q hq hq' => ?_⟩
      obtain ⟨q₀, hq₀, hle, hge⟩ := hpart e' q hq
      exact h₂ e' hne q₀ hq₀ ⟨hle.trans hq'.1, hq'.2.trans hge⟩
  · -- the surface
    ext x
    obtain ⟨h, z, rfl⟩ := exists_atLevel x
    rw [mem_union, atLevel_mem_body, atLevel_mem_image]
    by_cases ht : h = t
    · subst ht
      rw [cap_eq_cell hτspan he₀t huniq]
      refine ⟨?_, ?_⟩
      · rintro (⟨e, q, hq, hhq, hz⟩ | hz)
        · exact .inl ((hτ hq).2 (atLevel_mem_tubeSet.2 ⟨hhq, hz⟩))
        · exact .inr ⟨rfl, hz⟩
      · rintro (hzX | ⟨-, hz⟩)
        · rcases atLevel_mem_body.1 (hXY.subset (Or.inl hzX)) with ⟨e, q, hq, hhq, hz⟩ | hz
          · by_cases he : e = e₀
            · exact .inr (subset_cell _ (he ▸ hz))
            · rcases hside e he q hq with hsub | hsub
              · exact .inl ⟨e, q, mem_sideSpan.2 (.inr ⟨he, hq, hsub⟩), hhq, hz⟩
              · have hmem := hint.subset
                  ⟨hzX, hsub (atLevel_mem_tubeSet.2 ⟨hhq, hz⟩)⟩
                exact .inr (subset_cell _ (atLevel_mem_image.1 hmem).2)
          · simp [cap_eq_empty hfree] at hz
        · exact .inr hz
    · have hnoXY : ∀ w, atLevel h w ∈ X → atLevel h w ∈ Y → False := fun w h₁ h₂ =>
        ht (atLevel_mem_image.1 (hint.subset ⟨h₁, h₂⟩)).1
      have hfilt : ∀ (e : Fin D.tubeCount),
          (e ∈ D.starts σ h ∧ (e ∈ D.starts τ h ∨ e ∈ D.stops τ h) ↔ e ∈ D.starts τ h) ∧
          (e ∈ D.stops σ h ∧ (e ∈ D.starts τ h ∨ e ∈ D.stops τ h) ↔ e ∈ D.stops τ h) := by
        intro e
        have hnot : ¬ (e ∈ D.starts σ h ∧ e ∈ D.stops σ h) := by
          rintro ⟨h₁, h₂⟩
          obtain ⟨a, ha, hah⟩ := D.mem_starts.1 h₁
          obtain ⟨b, hb, hbh⟩ := D.mem_stops.1 h₂
          obtain rfl := Option.mem_unique ha hb
          exact (hσ e a ha).2.1.ne (hah.trans hbh.symm)
        exact ⟨⟨fun h' => h'.2.resolve_right fun h'' => hnot ⟨h'.1, hstops h ht e h''⟩,
            fun h' => ⟨hstarts h ht e h', .inl h'⟩⟩,
          ⟨fun h' => h'.2.resolve_left fun h'' => hnot ⟨hstarts h ht e h'', h'.1⟩,
            fun h' => ⟨hstops h ht e h', .inr h'⟩⟩⟩
      have hcap : D.cap σ h ∩ atLevel h ⁻¹' X = D.cap τ h := by
        rw [cap, levelFill_inter_of_separated (fun i _ => isCompact_polygon)
          (hX.preimage (continuous_atLevel_right h)) (hY.preimage (continuous_atLevel_right h))
          (disjoint_left.2 fun w h₁ h₂ => hnoXY w h₁ h₂) (fun w hw => ?_)
          (fun e => e ∈ D.starts τ h ∨ e ∈ D.stops τ h) (fun e _ hp w hw => ?_)
          (fun e he hp w hw => ?_), cap]
        · congr 1 <;> ext e <;> rw [Finset.mem_filter]
          exacts [(hfilt e).1, (hfilt e).2]
        · have : atLevel h w ∈ X ∪ Y := hXY.symm.subset (atLevel_mem_body.2 (.inr hw))
          exact this
        · obtain ⟨q, hq, hq', -⟩ := hτspan.exists_mem_of_ends hp
          exact (hτ hq).2 (atLevel_mem_tubeSet.2 ⟨hq', hw⟩)
        · obtain ⟨q, hq, hq', hqe⟩ := hσ.exists_mem_of_ends he
          by_cases hee : e = e₀
          · subst hee
            obtain rfl := Option.mem_unique hr hq
            have hns : s.1 ≠ h ∧ s.2 ≠ h := ⟨fun h' => hp (.inl (D.mem_starts.2 ⟨s, hse₀, h'⟩)),
              fun h' => hp (.inr (D.mem_stops.2 ⟨s, hse₀, h'⟩))⟩
            refine hsY (atLevel_mem_tubeSet.2 ⟨?_, hw⟩)
            have hle' : s'.1 ≤ s'.2 := by
              rcases hs with ⟨-, rfl⟩ | ⟨-, rfl⟩
              exacts [hhigh.le, hlow.le]
            rcases hqe with h' | h'
            · rw [← ((hends h ht).2.2.1 h').resolve_left hns.1]
              exact left_mem_Icc.2 hle'
            · rw [← ((hends h ht).2.2.2 h').resolve_left hns.2]
              exact right_mem_Icc.2 hle'
          · refine ((hside e hee q hq).resolve_left fun hsub => hp ?_)
              (atLevel_mem_tubeSet.2 ⟨hq', hw⟩)
            have hqτ : q ∈ τ e := mem_sideSpan.2 (.inr ⟨hee, hq, hsub⟩)
            exact hqe.imp (fun h' => D.mem_starts.2 ⟨q, hqτ, h'⟩)
              fun h' => D.mem_stops.2 ⟨q, hqτ, h'⟩
      rw [← hcap]
      refine ⟨?_, ?_⟩
      · rintro (⟨e, q, hq, hhq, hz⟩ | hz)
        exacts [.inl ((hτ hq).2 (atLevel_mem_tubeSet.2 ⟨hhq, hz⟩)), .inl hz.2]
      · rintro (hzX | ⟨h', -⟩)
        · rcases atLevel_mem_body.1 (hXY.subset (Or.inl hzX)) with ⟨e, q, hq, hhq, hz⟩ | hz
          · by_cases he : e = e₀
            · subst he
              obtain rfl := Option.mem_unique hr hq
              refine (hcover h hhq).elim (fun h' => .inl ⟨e, s, hse₀, h', hz⟩) fun h' => ?_
              exact (hnoXY z hzX (hsY (atLevel_mem_tubeSet.2 ⟨h', hz⟩))).elim
            · exact (hside e he q hq).elim
                (fun hsub => .inl ⟨e, q, mem_sideSpan.2 (.inr ⟨he, hq, hsub⟩), hhq, hz⟩)
                fun hsub => (hnoXY z hzX (hsub (atLevel_mem_tubeSet.2 ⟨hhq, hz⟩))).elim
          · exact .inr ⟨hz, hzX⟩
        · exact absurd h' ht
  · rintro ⟨h₁, h₂⟩
    rcases (hτ hq).1 with ⟨-, rfl⟩ | ⟨h, -⟩
    · rcases hst with h | h <;> linarith
    · exact h rfl

/-- A polygon with a free inside at a height where no part ends cuts the sphere in two. -/
theorem exists_cut_at_height (hσ : D.IsSpan σ) (hc : D.IsClean σ)
    (hU : Nonempty (D.body σ ≃ₜ sphere (0 : Space3) 1)) (hlev : ∀ i, D.level i ≠ t)
    (hfree : ∀ e, e ∉ D.starts σ t ∧ e ∉ D.stops σ t) (hr : r ∈ σ e₀) (hlow : r.1 < t)
    (hhigh : t < r.2)
    (hin : ∀ e, ∀ q ∈ σ e, t ∈ Icc q.1 q.2 →
      Disjoint (inside (D.polygon e₀ t)) (D.polygon e t)) :
    ∃ σ₁ σ₂ X₁ X₂,
      (D.IsSpan σ₁ ∧ D.IsClean σ₁ ∧ D.body σ₁ = X₁ ∪ atLevel t '' cell (D.polygon e₀ t) ∧
        IsPartOf σ₁ σ ∧ ∀ q ∈ σ₁ e₀, ¬ (q.1 < t ∧ t < q.2)) ∧
      (D.IsSpan σ₂ ∧ D.IsClean σ₂ ∧ D.body σ₂ = X₂ ∪ atLevel t '' cell (D.polygon e₀ t) ∧
        IsPartOf σ₂ σ ∧ ∀ q ∈ σ₂ e₀, ¬ (q.1 < t ∧ t < q.2)) ∧
      IsDiscWithRim X₁ (atLevel t '' D.polygon e₀ t) ∧
      IsDiscWithRim X₂ (atLevel t '' D.polygon e₀ t) ∧
      X₁ ∪ X₂ = D.body σ ∧ X₁ ∩ X₂ = atLevel t '' D.polygon e₀ t ∧
      X₁ ∩ atLevel t '' cell (D.polygon e₀ t) = atLevel t '' D.polygon e₀ t ∧
      X₂ ∩ atLevel t '' cell (D.polygon e₀ t) = atLevel t '' D.polygon e₀ t := by
  set Z := atLevel t '' D.polygon e₀ t with hZdef
  have htr : t ∈ Icc r.1 r.2 := ⟨hlow.le, hhigh.le⟩
  have hZU : Z ⊆ D.body σ := by
    rintro _ ⟨z, hz, rfl⟩
    exact atLevel_mem_body.2 (.inl ⟨e₀, r, hr, htr, hz⟩)
  obtain ⟨X₁, X₂, hX₁, hX₂, hun, hint⟩ := exists_discs_of_isJordanCurve hU hZU
    (isJordanCurve_image_polygon (hσ.mem_gap hr htr))
  set A := atLevel t '' cell (D.polygon e₀ t)
  have hUA : ∀ x ∈ D.body σ, x ∈ A → x ∈ Z := by
    rintro _ hx ⟨z, hz, rfl⟩
    rcases atLevel_mem_body.1 hx with ⟨e, q, hq, hhq, hze⟩ | hze
    · by_cases he : e = e₀
      · exact ⟨z, he ▸ hze, rfl⟩
      · exact ⟨z, hz.resolve_left fun h => (hin e q hq hhq).le_bot ⟨h, hze⟩, rfl⟩
    · simp [cap_eq_empty hfree] at hze
  have hXA : ∀ X, Z ⊆ X → X ⊆ D.body σ → X ∩ A = Z := fun X h₁ h₂ =>
    Subset.antisymm (fun x hx => hUA x (h₂ hx.1) hx.2)
      (subset_inter h₁ (image_mono (subset_cell _)))
  -- the halves of the cut part
  have hlowhalf : ∀ I, IsPreconnected I → (∀ h ∈ I, h ∈ Icc r.1 r.2 ∧ h ≠ t) →
      {x | ∃ h ∈ I, ∃ z ∈ D.polygon e₀ h, atLevel h z = x} ⊆ X₁ ∨
      {x | ∃ h ∈ I, ∃ z ∈ D.polygon e₀ h, atLevel h z = x} ⊆ X₂ := by
    intro I hI hmem
    refine subset_or_subset (isPreconnected_sweep hI fun h hh =>
      D.isSimple e₀ h (hσ.mem_gap hr (hmem h hh).1)) hX₁.isCompact.isClosed
      hX₂.isCompact.isClosed ?_ fun x hx h₁ h₂ => ?_
    · rintro _ ⟨h, hh, z, hz, rfl⟩
      exact hun.symm.subset <| atLevel_mem_body.2 (.inl ⟨e₀, r, hr, (hmem h hh).1, hz⟩)
    · obtain ⟨h, hh, z, -, rfl⟩ := hx
      exact (hmem h hh).2 (atLevel_mem_image.1 (hint.subset ⟨h₁, h₂⟩)).1
  have hhalf : ∀ (a b : ℝ) (I : Set ℝ), (∀ h ∈ Icc a b, h ∈ I ∨ h = t) → ∀ X, Z ⊆ X →
      {x | ∃ h ∈ I, ∃ z ∈ D.polygon e₀ h, atLevel h z = x} ⊆ X →
      tubeSet (D.cornerCount e₀) (D.corner e₀) a b ⊆ X := by
    rintro a b I hI X hZX hsub _ ⟨h, hh, z, hz, rfl⟩
    rcases hI h hh with h' | rfl
    exacts [hsub ⟨h, h', z, hz, rfl⟩, hZX ⟨z, hz, rfl⟩]
  have hIlow : ∀ h ∈ Icc r.1 t, h ∈ Ico r.1 t ∨ h = t := fun h hh =>
    hh.2.lt_or_eq.imp_left fun h' => ⟨hh.1, h'⟩
  have hIhigh : ∀ h ∈ Icc t r.2, h ∈ Ioc t r.2 ∨ h = t := fun h hh =>
    hh.1.lt_or_eq.imp (fun h' => ⟨h', hh.2⟩) Eq.symm
  have hl := hlowhalf _ isPreconnected_Ico fun h hh =>
    ⟨⟨hh.1, hh.2.le.trans hhigh.le⟩, hh.2.ne⟩
  have hh' := hlowhalf _ isPreconnected_Ioc fun h hh =>
    ⟨⟨hlow.le.trans hh.1.le, hh.2⟩, hh.1.ne'⟩
  have hnot : ∀ X Y, IsDiscWithRim X Z → IsDiscWithRim Y Z → X ∪ Y = D.body σ → X ∩ Y = Z →
      tubeSet (D.cornerCount e₀) (D.corner e₀) r.1 t ⊆ X →
      tubeSet (D.cornerCount e₀) (D.corner e₀) t r.2 ⊆ X → False := by
    intro X Y hX hY hXY hXYi h₁ h₂
    set K := (⋃ e, ⋃ (_ : e ≠ e₀), ⋃ q ∈ σ e, tubeSet (D.cornerCount e) (D.corner e) q.1 q.2) ∪
      ⋃ h, ⋃ (_ : h ∈ (univ : Set ℝ)), atLevel h '' D.cap σ h with hKdef
    obtain ⟨z, hz⟩ := (isJordanCurve_polygon (hσ.mem_gap hr htr)).nonempty
    have hzK : atLevel t z ∉ K := by
      simp only [hKdef, mem_union, mem_iUnion, atLevel_mem_tubeSet, atLevel_mem_image,
        exists_prop, mem_univ, true_and, exists_eq_left', cap_eq_empty hfree, notMem_empty,
        or_false, not_exists, not_and]
      intro e he q hq hq' hze
      exact (hσ.disjoint_polygon hlev he hq hq' hr htr).le_bot ⟨hze, hz⟩
    have hzY : atLevel t z ∈ closure (Y \ Z) := by
      rw [hY.isConnected_diff.2]
      exact hY.rim_subset ⟨z, hz, rfl⟩
    obtain ⟨x, hxK, hxY, hxZ⟩ := mem_closure_iff.1 hzY _
      (isCompact_rest (fun e => e ≠ e₀) univ).isClosed.isOpen_compl hzK
    obtain ⟨h, w, rfl⟩ := exists_atLevel x
    refine hxZ (hXYi.subset ⟨?_, hxY⟩)
    rcases atLevel_mem_body.1 (hXY.subset (Or.inr hxY)) with ⟨e, q, hq, hhq, hw⟩ | hw
    · by_cases he : e = e₀
      · subst he
        cases Option.mem_unique hq hr
        rcases le_total h t with h' | h'
        exacts [h₁ (atLevel_mem_tubeSet.2 ⟨⟨hhq.1, h'⟩, hw⟩),
          h₂ (atLevel_mem_tubeSet.2 ⟨⟨h', hhq.2⟩, hw⟩)]
      · exact (hxK <| .inl (mem_iUnion.2 ⟨e, mem_iUnion.2 ⟨he, mem_iUnion₂.2
          ⟨q, hq, atLevel_mem_tubeSet.2 ⟨hhq, hw⟩⟩⟩⟩)).elim
    · exact (hxK <| .inr (mem_iUnion.2 ⟨h, mem_iUnion.2 ⟨mem_univ h, w, hw, rfl⟩⟩)).elim
  have hsub₁ : X₁ ⊆ D.body σ := hun ▸ subset_union_left
  have hsub₂ : X₂ ⊆ D.body σ := hun ▸ subset_union_right
  rcases hl with hl | hl <;> rcases hh' with hh' | hh'
  · exact (hnot X₁ X₂ hX₁ hX₂ hun hint (hhalf _ _ _ hIlow X₁ hX₁.rim_subset hl)
      (hhalf _ _ _ hIhigh X₁ hX₁.rim_subset hh')).elim
  rotate_left 2
  · exact (hnot X₂ X₁ hX₂ hX₁ (union_comm X₁ X₂ ▸ hun) (inter_comm X₁ X₂ ▸ hint)
      (hhalf _ _ _ hIlow X₂ hX₂.rim_subset hl)
      (hhalf _ _ _ hIhigh X₂ hX₂.rim_subset hh')).elim
  all_goals
    first
    | (have hsl := hhalf _ _ _ hIlow X₁ hX₁.rim_subset hl
       have hsh := hhalf _ _ _ hIhigh X₂ hX₂.rim_subset hh'
       obtain ⟨σ₁, h₁⟩ := body_sideSpan hσ hc hlev hfree hr hlow hhigh hin hX₁.isCompact.isClosed
         hX₂.isCompact.isClosed hun hint (s := (r.1, t)) (s' := (t, r.2))
         (.inl ⟨rfl, rfl⟩) hsl hsh
       obtain ⟨σ₂, h₂⟩ := body_sideSpan hσ hc hlev hfree hr hlow hhigh hin hX₂.isCompact.isClosed
         hX₁.isCompact.isClosed ((union_comm X₂ X₁).trans hun) ((inter_comm X₂ X₁).trans hint)
         (s := (t, r.2)) (s' := (r.1, t)) (.inr ⟨rfl, rfl⟩) hsh hsl
       exact ⟨σ₁, σ₂, X₁, X₂, h₁, h₂, hX₁, hX₂, hun, hint, hXA X₁ hX₁.rim_subset hsub₁,
         hXA X₂ hX₂.rim_subset hsub₂⟩)
    | (have hsl := hhalf _ _ _ hIlow X₂ hX₂.rim_subset hl
       have hsh := hhalf _ _ _ hIhigh X₁ hX₁.rim_subset hh'
       obtain ⟨σ₁, h₁⟩ := body_sideSpan hσ hc hlev hfree hr hlow hhigh hin hX₁.isCompact.isClosed
         hX₂.isCompact.isClosed hun hint (s := (t, r.2)) (s' := (r.1, t))
         (.inr ⟨rfl, rfl⟩) hsh hsl
       obtain ⟨σ₂, h₂⟩ := body_sideSpan hσ hc hlev hfree hr hlow hhigh hin hX₂.isCompact.isClosed
         hX₁.isCompact.isClosed ((union_comm X₂ X₁).trans hun) ((inter_comm X₂ X₁).trans hint)
         (s := (r.1, t)) (s' := (t, r.2)) (.inl ⟨rfl, rfl⟩) hsl hsh
       exact ⟨σ₁, σ₂, X₁, X₂, h₁, h₂, hX₁, hX₂, hun, hint, hXA X₁ hX₁.rim_subset hsub₁,
         hXA X₂ hX₂.rim_subset hsub₂⟩)

end Height

end LowDimensionalTopology.Tower.Layering
