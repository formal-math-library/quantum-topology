/-
The pictures of the two bends of a cube.
-/
import Canon.Lemmas.DefectTQFT.Gray.Bend.Picture
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Dagger
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Tame
import Canon.Lemmas.DefectTQFT.Gray.Frame.Framed

/-!
# The pictures of the bends

The cube bent into a valley and the one bent into an arch are diagrams read along levels: bent
pictures that only see the nearest point of the unit cube and show on its boundary the spheres of
their ends.

## Main definitions and results

* `DefectTQFT.valleyLevel`, `DefectTQFT.archLevel`.
* `DefectTQFT.isBentPicture_coevMark`, `DefectTQFT.isBentPicture_evMark`.
* `DefectTQFT.eqOn_coevMark`, `DefectTQFT.eqOn_evMark`.
-/

noncomputable section

open Set Filter Topology

namespace DefectTQFT

universe u

/-- The rise of a bend from the height `1 / 4` to `3 / 4`. -/
def bendRise (z : ℝ) : ℝ := max 0 (min 1 (innerCoord z))

/-- The level shown by a valley at a point of the middle and last coordinates. -/
def valleyLevel (p : ℝ × ℝ) : ℝ := bendRise p.2 - |2 * p.1 - 1|

/-- The level shown by an arch at a point of the middle and last coordinates. -/
def archLevel (p : ℝ × ℝ) : ℝ := |2 * p.1 - 1| + bendRise p.2

/-- Where a bend rises strictly. -/
theorem bendRise_of_mem {z : ℝ} (h : bendRise z ∈ Ioo (0 : ℝ) 1) :
    z ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ bendRise z = 2 * z - 1 / 2 := by
  simp only [bendRise, innerCoord, mem_Ioo] at h ⊢
  grind

/-- The rise of a bend is continuous. -/
theorem continuous_bendRise : Continuous bendRise := by
  unfold bendRise innerCoord
  fun_prop

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {f g : SurfaceWord A.data a b} (X : FoldedSequence f g)

/-- A word shows no lines. -/
theorem SurfaceWord.reverseLine_drawing_eq (f : SurfaceWord A.data a b) (x : ℝ) :
    (f.drawing x).reverseLine = f.drawing x :=
  reverseLine_stackMark _ _ _ _ _

/-- Outside the open square a diagram shows neither lines nor creases. -/
theorem drawing_plain {x v : ℝ} (h : x ∉ Ioo (0 : ℝ) 1 ∨ v ∉ Ioo (0 : ℝ) 1) :
    (X.drawing FoldedLabel.glyph x v).stratum.1 ≠ 1 ∧
      ∀ c, X.drawing FoldedLabel.glyph x v ≠ .crease c := by
  obtain ⟨m, hm, e⟩ : ∃ m : Mark D.Label, (m.stratum.1 ≠ 1 ∧ ∀ c, m ≠ .crease c) ∧
      X.drawing FoldedLabel.glyph x v = m := by
    have plain : ∀ (w : SurfaceWord A.data a b),
        (w.drawing x).stratum.1 ≠ 1 ∧ ∀ c, w.drawing x ≠ .crease c := fun w =>
      ⟨stratum_stackMark_ne_one _ _ _, fun c e => by
        rcases stackMark_cases (s := A.source) (t := A.target) a (evenlySpaced w.letters) x with
          ⟨p, -, -, h⟩ | ⟨u, h⟩ <;>
        · rw [SurfaceWord.drawing, h] at e
          simp at e⟩
    rcases h with h | h
    · rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
      rcases h with h | h
      · exact ⟨.bulk b, by simp [Mark.stratum], (X.drawingAt_outside _ _ x).2 h⟩
      · exact ⟨.bulk a, by simp [Mark.stratum], (X.drawingAt_outside _ _ x).1 h⟩
    · rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
      rcases h with h | h
      · exact ⟨_, plain g, X.drawing_of_nonpos _ h x⟩
      · exact ⟨_, plain f, X.drawing_of_one_le _ h x⟩
  exact e ▸ hm

/-- The valley is the diagram read along its levels. -/
theorem coevMark_eq_levelMark :
    coevMark X = levelMark (X.drawing FoldedLabel.glyph) valleyLevel {p | p.1 ≤ 1 / 2} :=
  funext fun q => by simp [coevMark, valleyMark, levelMark, valleyLevel, bendRise, innerClamp]

/-- The arch is the diagram read along its levels. -/
theorem evMark_eq_levelMark :
    evMark X = levelMark (X.drawing FoldedLabel.glyph) archLevel {p | 1 / 2 ≤ p.1} :=
  funext fun q => by simp [evMark, archMark, levelMark, archLevel, bendRise, innerClamp]

/-- The dagger followed by the diagram, drawn: a valley. -/
theorem drawing_dagger_comp (x y : ℝ) :
    (StepSequence.comp (FoldedSequence.dagger X) X).drawing FoldedLabel.glyph x y =
      if y < 1 / 2 then X.drawing FoldedLabel.glyph x (2 * y)
      else (X.drawing FoldedLabel.glyph x (2 - 2 * y)).reverseLine := by
  have hd : (StepSequence.gens (FoldedSequence.dagger X)).length = X.gens.length :=
    FoldedSequence.length_gens_dagger X
  simp only [StepSequence.drawing, StepSequence.length_gens_comp, hd, Nat.cast_add,
    StepSequence.drawingAt_comp,
    FoldedSequence.drawingAt_dagger (fun s => FoldedLabel.glyph_dagger s)]
  by_cases hn : X.gens.length = 0
  · have e0 : ∀ τ, X.drawingAt FoldedLabel.glyph τ x = g.drawing x := fun τ => by
      obtain _ | ⟨p, s⟩ := X
      · rfl
      · simp [StepSequence.gens] at hn
    simp only [e0, SurfaceWord.reverseLine_drawing_eq, ite_self]
  have hpos : (0 : ℝ) < X.gens.length := by exact_mod_cast Nat.pos_of_ne_zero hn
  by_cases h : y < 1 / 2
  · rw [if_pos h, if_neg (by nlinarith)]
    congr 1
    ring
  · rw [if_neg h, if_pos (by nlinarith [not_lt.1 h])]
    congr 2
    ring

/-- The diagram followed by its dagger, drawn: an arch. -/
theorem drawing_comp_dagger (x y : ℝ) :
    (StepSequence.comp X (FoldedSequence.dagger X)).drawing FoldedLabel.glyph x y =
      if 1 / 2 ≤ y then X.drawing FoldedLabel.glyph x (2 * y - 1)
      else (X.drawing FoldedLabel.glyph x (1 - 2 * y)).reverseLine := by
  have hd : (StepSequence.gens (FoldedSequence.dagger X)).length = X.gens.length :=
    FoldedSequence.length_gens_dagger X
  simp only [StepSequence.drawing, StepSequence.length_gens_comp, hd, Nat.cast_add,
    StepSequence.drawingAt_comp,
    FoldedSequence.drawingAt_dagger (fun s => FoldedLabel.glyph_dagger s)]
  by_cases hn : X.gens.length = 0
  · have e0 : ∀ τ, X.drawingAt FoldedLabel.glyph τ x = g.drawing x := fun τ => by
      obtain _ | ⟨p, s⟩ := X
      · rfl
      · simp [StepSequence.gens] at hn
    simp only [e0, SurfaceWord.reverseLine_drawing_eq, ite_self]
  have hpos : (0 : ℝ) < X.gens.length := by exact_mod_cast Nat.pos_of_ne_zero hn
  by_cases h : 1 / 2 ≤ y
  · rw [if_pos h, if_pos (by nlinarith)]
    congr 1
    ring
  · rw [if_neg h, if_neg (by nlinarith [not_le.1 h])]
    congr 2
    ring

/-- A valley only sees the nearest point of the cube. -/
theorem coevMark_clamp (r : Fin 3 → ℝ) : coevMark X (boxClamp 0 1 r) = coevMark X r := by
  have hd := fun x v => (X.drawing_clamp FoldedLabel.glyph x v).symm
  simp only [coevMark, valleyMark, boxClamp, Pi.zero_apply, Pi.one_apply, innerClamp, innerCoord]
  by_cases h : r 1 ∈ Icc (0 : ℝ) 1
  · simp only [min_eq_right h.2, max_eq_right h.1]
    rw [show max 0 (min 1 (2 * max 0 (min 1 (r 2)) - 1 / 2)) = max 0 (min 1 (2 * r 2 - 1 / 2)) by
        grind,
      hd (max 0 (min 1 (r 0))), hd (r 0),
      show max 0 (min 1 (max 0 (min 1 (r 0)))) = max 0 (min 1 (r 0)) by grind]
  · have key : ∀ x v, v ≤ 0 → X.drawing FoldedLabel.glyph x v = g.drawing x := fun x v hv =>
      X.drawing_of_nonpos _ hv x
    have h1 : 1 ≤ |2 * r 1 - 1| := by simp only [mem_Icc] at h; grind
    have h2 : 1 ≤ |2 * max 0 (min 1 (r 1)) - 1| := by simp only [mem_Icc] at h; grind
    rw [key _ _ (by grind), key _ _ (by grind)]
    simp only [SurfaceWord.reverseLine_drawing_eq, ite_self, SurfaceWord.drawing_clamp]

/-- An arch only sees the nearest point of the cube. -/
theorem evMark_clamp (r : Fin 3 → ℝ) : evMark X (boxClamp 0 1 r) = evMark X r := by
  have hd := fun x v => (X.drawing_clamp FoldedLabel.glyph x v).symm
  simp only [evMark, archMark, boxClamp, Pi.zero_apply, Pi.one_apply, innerClamp, innerCoord]
  by_cases h : r 1 ∈ Icc (0 : ℝ) 1
  · simp only [min_eq_right h.2, max_eq_right h.1]
    rw [show max 0 (min 1 (2 * max 0 (min 1 (r 2)) - 1 / 2)) = max 0 (min 1 (2 * r 2 - 1 / 2)) by
        grind,
      hd (max 0 (min 1 (r 0))), hd (r 0),
      show max 0 (min 1 (max 0 (min 1 (r 0)))) = max 0 (min 1 (r 0)) by grind]
  · have key : ∀ x v, 1 ≤ v → X.drawing FoldedLabel.glyph x v = f.drawing x := fun x v hv =>
      X.drawing_of_one_le _ hv x
    have h1 : 1 ≤ |2 * r 1 - 1| := by simp only [mem_Icc] at h; grind
    have h2 : 1 ≤ |2 * max 0 (min 1 (r 1)) - 1| := by simp only [mem_Icc] at h; grind
    rw [key _ _ (by grind), key _ _ (by grind)]
    simp only [SurfaceWord.reverseLine_drawing_eq, ite_self, SurfaceWord.drawing_clamp]

/-- On the boundary a valley shows the sphere under the dagger followed by the diagram. -/
theorem eqOn_coevMark : EqOn (coevMark X)
    (sphereMark FoldedLabel.glyph .nil (StepSequence.comp (FoldedSequence.dagger X) X))
    cubeBoundary := by
  intro q hq
  have low : ∀ x v, v ≤ 0 → X.drawing FoldedLabel.glyph x v = g.drawing x := fun x v hv =>
    X.drawing_of_nonpos _ hv x
  simp only [sphereMark, coevMark, valleyMark]
  by_cases h2 : q 2 = 1
  · rw [if_pos h2, drawing_dagger_comp,
      show innerClamp q 2 = 1 by norm_num [innerClamp, innerCoord, h2]]
    rcases lt_trichotomy (q 1) (1 / 2) with h | h | h
    · rw [if_pos h.le, if_pos h, abs_of_nonpos (by linarith)]
      congr 1; ring
    · rw [h, if_pos le_rfl, if_neg (lt_irrefl _)]
      norm_num [X.drawing_of_one_le FoldedLabel.glyph (le_refl (1 : ℝ)),
        SurfaceWord.reverseLine_drawing_eq]
    · rw [if_neg h.not_ge, if_neg h.not_gt, abs_of_nonneg (by linarith)]
      congr 2; ring
  · rw [if_neg h2]
    have hnil : ∀ x, (StepSequence.nil (G := FoldedLabel) (f := g)).drawing FoldedLabel.glyph x
        (q 1) = g.drawing x := fun _ => rfl
    obtain ⟨hbox, i, hi⟩ := hq
    have h0 := abs_nonneg (2 * q 1 - 1)
    rcases eq_or_ne (q 2) 0 with h | h
    · rw [if_pos h, hnil, low _ _ (by norm_num [innerClamp, innerCoord, h]),
        SurfaceWord.reverseLine_drawing_eq, ite_self]
    rw [if_neg h]
    fin_cases i <;> simp at hi
    · have e : ∀ v, X.drawing FoldedLabel.glyph (q 0) v = g.drawing (q 0) := fun v => by
        rcases hi with hi | hi
        · exact ((X.drawingAt_outside FoldedLabel.glyph _ _).2 hi.le).trans
            ((g.drawing_outside _).2 hi.le).symm
        · exact ((X.drawingAt_outside FoldedLabel.glyph _ _).1 hi.ge).trans
            ((g.drawing_outside _).1 hi.ge).symm
      simp only [e, SurfaceWord.reverseLine_drawing_eq, ite_self]
    · have h1 : |2 * q 1 - 1| = 1 := by rcases hi with hi | hi <;> norm_num [hi]
      rw [low _ _ (by simp [innerClamp, h1]), SurfaceWord.reverseLine_drawing_eq,
        ite_self, ite_self]
    · exact absurd hi (not_or.2 ⟨h, h2⟩)

/-- On the boundary an arch shows the sphere over the diagram followed by its dagger. -/
theorem eqOn_evMark : EqOn (evMark X)
    (sphereMark FoldedLabel.glyph (StepSequence.comp X (FoldedSequence.dagger X)) .nil)
    cubeBoundary := by
  intro q hq
  have high : ∀ x v, 1 ≤ v → X.drawing FoldedLabel.glyph x v = f.drawing x := fun x v hv =>
    X.drawing_of_one_le _ hv x
  have hnil : ∀ x, (StepSequence.nil (G := FoldedLabel) (f := f)).drawing FoldedLabel.glyph x
      (q 1) = f.drawing x := fun _ => rfl
  have h0 := abs_nonneg (2 * q 1 - 1)
  simp only [sphereMark, evMark, archMark]
  by_cases h2 : q 2 = 1
  · rw [if_pos h2, hnil, high _ _ (by norm_num [innerClamp, innerCoord, h2]),
      SurfaceWord.reverseLine_drawing_eq, ite_self]
  rw [if_neg h2]
  by_cases h : q 2 = 0
  · rw [if_pos h, drawing_comp_dagger,
      show innerClamp q 2 = 0 by norm_num [innerClamp, innerCoord, h], add_zero]
    by_cases h1 : 1 / 2 ≤ q 1
    · rw [if_pos h1, if_pos h1, abs_of_nonneg (by linarith)]
    · rw [if_neg h1, if_neg h1, abs_of_nonpos (by linarith), neg_sub]
  rw [if_neg h]
  obtain ⟨hbox, i, hi⟩ := hq
  fin_cases i <;> simp at hi
  · have e : ∀ v, X.drawing FoldedLabel.glyph (q 0) v = f.drawing (q 0) := fun v => by
      rcases hi with hi | hi
      · exact ((X.drawingAt_outside FoldedLabel.glyph _ _).2 hi.le).trans
          ((f.drawing_outside _).2 hi.le).symm
      · exact ((X.drawingAt_outside FoldedLabel.glyph _ _).1 hi.ge).trans
          ((f.drawing_outside _).1 hi.ge).symm
    simp only [e, SurfaceWord.reverseLine_drawing_eq, ite_self]
  · have h1 : |2 * q 1 - 1| = 1 := by rcases hi with hi | hi <;> norm_num [hi]
    rw [high _ _ (by simp [innerClamp, h1]), SurfaceWord.reverseLine_drawing_eq, ite_self, ite_self]
  · exact absurd hi (not_or.2 ⟨h, h2⟩)

/-- The valley is a bent picture. -/
theorem isBentPicture_coevMark :
    IsBentPicture (coevMark X) {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} := by
  rw [coevMark_eq_levelMark]
  refine isBentPicture_levelMark
    (X.isRegularPicture FoldedLabel.glyph FoldedLabel.isLineOrTurn_glyph)
    (fun x v => drawing_plain X)
    ((continuous_bendRise.comp continuous_snd).sub (by fun_prop)) (fun p hp => ?_)
    (fun p hp hfr => ?_) fun z ρ _ => ?_
  · have hr : bendRise p.2 = valleyLevel p + |2 * p.1 - 1| := by simp [valleyLevel]
    have habs := abs_nonneg (2 * p.1 - 1)
    rcases lt_or_ge (bendRise p.2) 1 with h | h
    · obtain ⟨-, e⟩ := bendRise_of_mem ⟨by linarith [hp.1], h⟩
      refine ⟨fun v => (p.1, 1 / 4 + (v + |2 * p.1 - 1|) / 2), Prod.ext rfl (by grind),
        by fun_prop, ?_⟩
      filter_upwards [Ioo_mem_nhds hp.1
        (by linarith : valleyLevel p < 1 - |2 * p.1 - 1|)] with v hv
      simp only [valleyLevel, bendRise, innerCoord, mem_Ioo] at hv ⊢
      grind
    · have h1 : bendRise p.2 = 1 := le_antisymm (max_le zero_le_one (min_le_left _ _)) h
      have key : ∀ s : ℝ, |s| = 1 → p.1 = 1 / 2 + s * (1 - valleyLevel p) / 2 →
          ∃ g : ℝ → ℝ × ℝ, g (valleyLevel p) = p ∧ ContinuousAt g (valleyLevel p) ∧
            ∀ᶠ v in 𝓝 (valleyLevel p), valleyLevel (g v) = v := fun s hs e => by
        refine ⟨fun v => (1 / 2 + s * (1 - v) / 2, p.2), Prod.ext e.symm rfl, by fun_prop, ?_⟩
        filter_upwards [Iio_mem_nhds hp.2] with v hv
        simp only [valleyLevel, h1]
        rw [show 2 * (1 / 2 + s * (1 - v) / 2) - 1 = s * (1 - v) by ring, abs_mul, hs, one_mul,
          abs_of_pos (sub_pos.2 hv)]
        ring
      rcases le_total p.1 (1 / 2) with hy | hy
      · exact key (-1) (by norm_num) (by rw [abs_of_nonpos (by linarith)] at hr; linarith)
      · exact key 1 (by norm_num) (by rw [abs_of_nonneg (by linarith)] at hr; linarith)
  · have h1 : p.1 = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const hfr
    have hr : bendRise p.2 = valleyLevel p := by simp [valleyLevel, h1]
    obtain ⟨hz, e⟩ := bendRise_of_mem (hr ▸ hp)
    refine ⟨by rw [h1]; norm_num, ⟨by linarith [hz.1], by linarith [hz.2]⟩, 1, one_ne_zero,
      .of_forall fun p' hp' => ?_⟩
    have habs := abs_nonneg (2 * p'.1 - 1)
    simp only [valleyLevel, bendRise, innerCoord, mem_Ioo] at hp' hp hz e hr ⊢
    grind
  · refine ((finite_singleton (1 / 2 + (bendRise z - ρ) / 2)).union
      (finite_singleton (1 / 2 - (bendRise z - ρ) / 2))).subset fun y hy => ?_
    simp only [mem_ofPred_eq, valleyLevel] at hy
    simp only [mem_union, mem_singleton_iff]
    grind

/-- The arch is a bent picture. -/
theorem isBentPicture_evMark :
    IsBentPicture (evMark X) {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} := by
  rw [evMark_eq_levelMark]
  refine isBentPicture_levelMark
    (X.isRegularPicture FoldedLabel.glyph FoldedLabel.isLineOrTurn_glyph)
    (fun x v => drawing_plain X)
    (Continuous.add (by fun_prop) (continuous_bendRise.comp continuous_snd)) (fun p hp => ?_)
    (fun p hp hfr => ?_) fun z ρ _ => ?_
  · have hr : bendRise p.2 = archLevel p - |2 * p.1 - 1| := by simp [archLevel]
    have habs := abs_nonneg (2 * p.1 - 1)
    rcases lt_or_ge 0 (bendRise p.2) with h | h
    · obtain ⟨-, e⟩ := bendRise_of_mem ⟨h, by linarith [hp.2]⟩
      refine ⟨fun v => (p.1, 1 / 4 + (v - |2 * p.1 - 1|) / 2), Prod.ext rfl (by grind),
        by fun_prop, ?_⟩
      filter_upwards [Ioo_mem_nhds (by linarith : |2 * p.1 - 1| < archLevel p) hp.2] with v hv
      simp only [archLevel, bendRise, innerCoord, mem_Ioo] at hv ⊢
      grind
    · have h1 : bendRise p.2 = 0 := le_antisymm h (le_max_left _ _)
      have key : ∀ s : ℝ, |s| = 1 → p.1 = 1 / 2 + s * archLevel p / 2 →
          ∃ g : ℝ → ℝ × ℝ, g (archLevel p) = p ∧ ContinuousAt g (archLevel p) ∧
            ∀ᶠ v in 𝓝 (archLevel p), archLevel (g v) = v := fun s hs e => by
        refine ⟨fun v => (1 / 2 + s * v / 2, p.2), Prod.ext e.symm rfl, by fun_prop, ?_⟩
        filter_upwards [Ioi_mem_nhds hp.1] with v hv
        simp only [archLevel, h1]
        rw [show 2 * (1 / 2 + s * v / 2) - 1 = s * v by ring, abs_mul, hs, one_mul,
          abs_of_pos hv, add_zero]
      rcases le_total p.1 (1 / 2) with hy | hy
      · exact key (-1) (by norm_num) (by rw [abs_of_nonpos (by linarith)] at hr; linarith)
      · exact key 1 (by norm_num) (by rw [abs_of_nonneg (by linarith)] at hr; linarith)
  · have h1 : p.1 = 1 / 2 := (frontier_le_subset_eq continuous_const continuous_fst hfr).symm
    have hr : bendRise p.2 = archLevel p := by simp [archLevel, h1]
    obtain ⟨hz, e⟩ := bendRise_of_mem (hr ▸ hp)
    refine ⟨by rw [h1]; norm_num, ⟨by linarith [hz.1], by linarith [hz.2]⟩, -1,
      neg_ne_zero.2 one_ne_zero, .of_forall fun p' hp' => ?_⟩
    have habs := abs_nonneg (2 * p'.1 - 1)
    simp only [archLevel, bendRise, innerCoord, mem_Ioo] at hp' hp hz e hr ⊢
    grind
  · refine ((finite_singleton (1 / 2 + (ρ - bendRise z) / 2)).union
      (finite_singleton (1 / 2 - (ρ - bendRise z) / 2))).subset fun y hy => ?_
    simp only [mem_ofPred_eq, archLevel] at hy
    simp only [mem_union, mem_singleton_iff]
    grind

end DefectTQFT

end
