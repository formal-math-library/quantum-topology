import Canon.CobordismGeneral.Generation.Proofs.Star.AxisData

/-!
# The margins of the axis of a star

Over a span of the axis a number is a margin when the jets at the points of the span, with second
derivative along the axis a multiple by at most that number of the second derivative of the
profile at any point of the span, all lie in the condition of the star.  For an open condition the
margins form an open set, downward closed and nonempty at each parameter, which depends neither on
the chart nor on the simplex.

## Main definitions

* `CobordismGeneral.Generation.BirthChart.IsAxisMargin`.

## Main results

* `CobordismGeneral.Generation.BirthChart.isOpen_isAxisMargin`, `exists_isAxisMargin`.
* `CobordismGeneral.Generation.BirthChart.isAxisMargin_reindex_iff`: independence and naturality.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism CobordismLow
open scoped Topology ContDiff

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation.BirthChart

variable {j m : ℕ} {k : Fin (j + 2) → ℕ} {a b : SimplexCategory} {p : Fin (j + 2)}
  {Q : CriticalData (j + 2) → Prop}
  {σ : StructuredFamily (fieldStructure (labelType (j + 2))) m k a}
  (C : BirthChart p Q σ) (lo hi : Canon.TopologicalSimplex a.len → ℝ)

/-- A margin of the span from `lo` to `hi` of the axis at a parameter: the second derivative
along the axis may be replaced by multiples up to it of those on the span. -/
def IsAxisMargin (s : Canon.TopologicalSimplex a.len) (θ : ℝ) : Prop :=
  0 < θ ∧ ∀ X ∈ uIcc (lo s) (hi s), ∀ Y ∈ uIcc (lo s) (hi s), ∀ r, |r| ≤ θ →
    Q (ofJet (C.axisData (X, s) (r * C.profileSecond (Y, s))))

variable {C lo hi} {s : Canon.TopologicalSimplex a.len} {θ θ' : ℝ}

/-- Smaller positive numbers are margins. -/
theorem IsAxisMargin.of_le (h : C.IsAxisMargin lo hi s θ) (h₀ : 0 < θ') (hle : θ' ≤ θ) :
    C.IsAxisMargin lo hi s θ' :=
  ⟨h₀, fun X hX Y hY r hr ↦ h.2 X hX Y hY r (hr.trans hle)⟩

variable (hQ : IsOpen {z : SymmetricJet (j + 2) | Q (ofJet z.1)})
  (hlo : Continuous lo) (hhi : Continuous hi)
  (hspan : ∀ s, uIcc (lo s) (hi s) ⊆ C.foldSet s)
include hQ hlo hhi hspan

/-- Near a parameter and a number at which the data are in the condition over the whole span they
are so. -/
theorem eventually_forall_axisData {s : Canon.TopologicalSimplex a.len} {θ : ℝ}
    (h : ∀ X ∈ uIcc (lo s) (hi s), ∀ Y ∈ uIcc (lo s) (hi s), ∀ v ∈ Icc (-1 : ℝ) 1,
      Q (ofJet (C.axisData (X, s) (v * θ * C.profileSecond (Y, s))))) :
    ∀ᶠ w : Canon.TopologicalSimplex a.len × ℝ in 𝓝 (s, θ),
      ∀ X ∈ uIcc (lo w.1) (hi w.1), ∀ Y ∈ uIcc (lo w.1) (hi w.1), ∀ v ∈ Icc (-1 : ℝ) 1,
        Q (ofJet (C.axisData (X, w.1) (v * w.2 * C.profileSecond (Y, w.1)))) := by
  let K : Type := Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Icc (-1 : ℝ) 1
  let at_ : ℝ → Canon.TopologicalSimplex a.len → ℝ := fun u s ↦ (1 - u) * lo s + u * hi s
  have hmem : ∀ (u : Icc (0 : ℝ) 1) (s : Canon.TopologicalSimplex a.len),
      at_ u s ∈ uIcc (lo s) (hi s) := fun u s ↦
    convex_uIcc (lo s) (hi s) left_mem_uIcc right_mem_uIcc (by linarith [u.2.2]) u.2.1 (by ring)
  let g : (Canon.TopologicalSimplex a.len × ℝ) × K →
      (ℝ × Canon.TopologicalSimplex a.len) × ℝ := fun w ↦
    ((at_ w.2.1 w.1.1, w.1.1), (w.2.2.2 : ℝ) * w.1.2 * C.profileSecond (at_ w.2.2.1 w.1.1, w.1.1))
  have hs : Continuous fun w : (Canon.TopologicalSimplex a.len × ℝ) × K ↦ w.1.1 :=
    continuous_fst.comp continuous_fst
  have hat : ∀ {e : K → Icc (0 : ℝ) 1}, Continuous e →
      Continuous fun w : (Canon.TopologicalSimplex a.len × ℝ) × K ↦ (at_ (e w.2) w.1.1, w.1.1) :=
    fun {e} he ↦ (((continuous_const.sub (continuous_subtype_val.comp (he.comp continuous_snd))).mul
      (hlo.comp hs)).add ((continuous_subtype_val.comp (he.comp continuous_snd)).mul
        (hhi.comp hs))).prodMk hs
  have hg : Continuous g :=
    (hat continuous_fst).prodMk (((continuous_subtype_val.comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd))).mul
        (continuous_snd.comp continuous_fst)).mul
          (C.continuous_profileSecond.comp (hat (continuous_fst.comp continuous_snd))))
  have hJ : Continuous fun w : (Canon.TopologicalSimplex a.len × ℝ) × K ↦
      C.axisData (g w).1 (g w).2 :=
    C.continuousOn_axisData.comp_continuous hg fun w ↦ hspan _ (hmem _ _)
  have hopen : IsOpen {w : (Canon.TopologicalSimplex a.len × ℝ) × K |
      Q (ofJet (C.axisData (g w).1 (g w).2))} :=
    hQ.preimage (hJ.subtype_mk fun w ↦ C.axisData_symm _ _)
  have hk : ∀ᶠ w : Canon.TopologicalSimplex a.len × ℝ in 𝓝 (s, θ), ∀ z ∈ (univ : Set K),
      (w, z) ∈ {w : (Canon.TopologicalSimplex a.len × ℝ) × K |
        Q (ofJet (C.axisData (g w).1 (g w).2))} :=
    isCompact_univ.eventually_forall_of_forall_eventually fun z _ ↦
      hopen.mem_nhds (h _ (hmem _ _) _ (hmem _ _) _ z.2.2.2)
  filter_upwards [hk] with w hw X hX Y hY v hv
  have hpar : ∀ {X}, X ∈ uIcc (lo w.1) (hi w.1) → ∃ u : Icc (0 : ℝ) 1, at_ u w.1 = X :=
    fun {X} hX ↦ by
      rw [← segment_eq_uIcc, segment_eq_image] at hX
      obtain ⟨u, hu, rfl⟩ := hX
      exact ⟨⟨u, hu⟩, rfl⟩
  obtain ⟨u, rfl⟩ := hpar hX
  obtain ⟨u', rfl⟩ := hpar hY
  exact hw (u, u', ⟨v, hv⟩) trivial

/-- **The margins form an open set.** -/
theorem isOpen_isAxisMargin :
    IsOpen {w : Canon.TopologicalSimplex a.len × ℝ | C.IsAxisMargin lo hi w.1 w.2} := by
  refine isOpen_iff_eventually.2 fun w hw ↦ ?_
  filter_upwards [eventually_forall_axisData hQ hlo hhi hspan (s := w.1) (θ := w.2)
      fun X hX Y hY v hv ↦ hw.2 X hX Y hY _ (by
        rw [abs_mul, abs_of_pos hw.1]
        exact mul_le_of_le_one_left hw.1.le (abs_le.2 hv)),
    continuous_snd.continuousAt.eventually_const_lt hw.1] with z hz hpos
  refine ⟨hpos, fun X hX Y hY r hr ↦ ?_⟩
  have hv : r / z.2 ∈ Icc (-1 : ℝ) 1 := abs_le.1 (by
    rw [abs_div, abs_of_pos hpos]
    exact (div_le_one hpos).2 hr)
  simpa [div_mul_cancel₀ _ hpos.ne'] using hz X hX Y hY _ hv

/-- **Every parameter has a margin**: without second derivative the data are in the condition. -/
theorem exists_isAxisMargin (s : Canon.TopologicalSimplex a.len) :
    ∃ θ, C.IsAxisMargin lo hi s θ := by
  have h := eventually_forall_axisData hQ hlo hhi hspan (s := s) (θ := 0) fun X hX Y hY v _ ↦ by
    rw [mul_zero, zero_mul]
    exact C.mem_axisData (hspan s hX) left_mem_uIcc
  obtain ⟨θ, hθ, hθs⟩ := (((Continuous.prodMk_right s).continuousAt.eventually h).filter_mono
    nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))).exists
  refine ⟨θ, hθs, fun X hX Y hY r hr ↦ ?_⟩
  have hv : r / θ ∈ Icc (-1 : ℝ) 1 := abs_le.1 (by
    rw [abs_div, abs_of_pos hθs]
    exact (div_le_one hθs).2 hr)
  simpa [div_mul_cancel₀ _ (show θ ≠ 0 from ne_of_gt hθs)] using hθ X hX Y hY _ hv

omit hQ hlo hhi in
/-- Margins do not depend on the chart. -/
theorem isAxisMargin_congr (C' : BirthChart p Q σ) (s : Canon.TopologicalSimplex a.len) (θ : ℝ) :
    C'.IsAxisMargin lo hi s θ ↔ C.IsAxisMargin lo hi s θ := by
  refine and_congr Iff.rfl (forall₂_congr fun X hX ↦ forall₂_congr fun Y hY ↦
    forall₂_congr fun r _ ↦ ?_)
  rw [C.profileSecond_congr C' (hspan _ hY), C.axisData_congr C' (hspan _ hX)]

omit hQ hlo hhi in
/-- **Margins depend neither on the chart nor on the simplex**: those of any chart of a pullback
are those of the chart at the image of the parameter. -/
theorem isAxisMargin_reindex_iff (f : b ⟶ a)
    {τ : StructuredFamily (fieldStructure (labelType (j + 2))) m k b}
    (hτ : τ = σ.reindex some (fun _ ↦ OrderHom.id) f) (C₁ : BirthChart p Q τ)
    {lo' hi' : Canon.TopologicalSimplex b.len → ℝ} {s : Canon.TopologicalSimplex b.len}
    (hlo' : lo' s = lo (Canon.TopologicalSimplex.map f s))
    (hhi' : hi' s = hi (Canon.TopologicalSimplex.map f s)) (θ : ℝ) :
    C₁.IsAxisMargin lo' hi' s θ ↔ C.IsAxisMargin lo hi (Canon.TopologicalSimplex.map f s) θ := by
  subst hτ
  have hspan' : ∀ t, uIcc (lo (Canon.TopologicalSimplex.map f t))
      (hi (Canon.TopologicalSimplex.map f t)) ⊆ (C.reindex f).foldSet t := fun t X hX ↦
    C.foldSet_reindex f t ▸ hspan _ hX
  refine Iff.trans ?_ (((C.reindex f).isAxisMargin_congr
    (lo := fun t ↦ lo (Canon.TopologicalSimplex.map f t))
    (hi := fun t ↦ hi (Canon.TopologicalSimplex.map f t)) hspan' C₁ s θ).trans ?_)
  · simp only [IsAxisMargin, hlo', hhi']
  refine and_congr Iff.rfl (forall₂_congr fun X hX ↦ forall₂_congr fun Y hY ↦
    forall₂_congr fun r _ ↦ ?_)
  rw [C.axisData_reindex f (hspan' s hX)]
  rfl

end CobordismGeneral.Generation.BirthChart
