import Canon.HigherFusion.Ribbon.Proofs.PlaceClasses

/-!
# Classes between places in other frames

A box frame gives at each point of the simplex a rectangle that contains the gaps between the
outer intervals.  A family has classes between places in any box frame, and sliding from one frame
to another while the height waits intertwines them.

## Main definitions

* `HigherFusion.Ribbon.BoxFrame`: the frames, with the standard one, pullbacks and selections.
* `HigherFusion.Ribbon.HasFrameConfig`, `HigherFusion.Ribbon.JoinsFramed`: configurations and
  classes between places in a frame.
* `HigherFusion.Ribbon.SlidesFrame`: the class of a slide between two frames at a place.

## Main results

* `HigherFusion.Ribbon.SlidesFrame.comp_reverse`: slides are invertible.
* `HigherFusion.Ribbon.SlidesFrame.natural`: slides intertwine the classes between places.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

open HigherBord TangleB

variable {k k' : Fin 3 → ℕ} {l m : ℕ}

/-- A rectangle at each point of the simplex, containing the gaps between the outer intervals. -/
structure BoxFrame (I : ∀ i, IntSimplex (k i) l) where
  /-- The lower corner. -/
  left : Fin 2 → ExtSimplex l → ℝ
  /-- The sides. -/
  width : Fin 2 → ExtSimplex l → ℝ
  smooth_left : ∀ j, ExtSimplex.IsSmooth (left j)
  smooth_width : ∀ j, ExtSimplex.IsSmooth (width j)
  width_pos : ∀ j p, 0 < width j p
  contains : ∀ (j : Fin 2) p, left j p ≤ (I j.castSucc).b 0 p ∧
    (I j.castSucc).a (Fin.last _) p ≤ left j p + width j p

namespace BoxFrame

variable {I : ∀ i, IntSimplex (k i) l}

/-- The standard frame. -/
def standard (I : ∀ i, IntSimplex (k i) l) : BoxFrame I where
  left j := frameLeft (I j.castSucc)
  width j := frameWidth (I j.castSucc)
  smooth_left _ := (isSmooth_frame _).1
  smooth_width _ := (isSmooth_frame _).2.1
  width_pos _ := frameWidth_pos _
  contains _ := frame_contains _

/-- The frame of pulled back intervals. -/
def spatial (F : BoxFrame I) (f : Fin (m + 1) → Fin (l + 1)) :
    BoxFrame fun i => (I i).spatial f where
  left j p := F.left j (ExtSimplex.map f p)
  width j p := F.width j (ExtSimplex.map f p)
  smooth_left j := (F.smooth_left j).comp_map f
  smooth_width j := (F.smooth_width j).comp_map f
  width_pos j _ := F.width_pos j _
  contains j _ := F.contains j _

/-- The frame of selected intervals. -/
def reindex (F : BoxFrame I) {g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)}
    (hg : KeepsFrame g) : BoxFrame fun i => (I i).reindex (g i) where
  left := F.left
  width := F.width
  smooth_left := F.smooth_left
  smooth_width := F.smooth_width
  width_pos := F.width_pos
  contains j p := by
    simp only [IntSimplex.reindex, (hg j).1, (hg j).2]
    exact F.contains j p

end BoxFrame

/-- A sweep in a frame that slides from `F` to `G` as `e` grows from zero to one. -/
def framedSweep (I : ∀ i, IntSimplex (k i) l) (F G : BoxFrame I) (e : ℝ × ℝ → ℝ)
    (i : Fin 3 → Fin (k 2 + 1)) (ρ : ℝ × ℝ → ExtSimplex l) (c : Fin 2 → ℝ × ℝ → ℝ) :
    PathChart l where
  level := (sweep I i ρ c).level
  speed := (sweep I i ρ c).speed
  point := ρ
  left j z := (1 - e z) * F.left j (ρ z) + e z * G.left j (ρ z)
  width j z := (1 - e z) * F.width j (ρ z) + e z * G.width j (ρ z)

/-- A sweep in a sliding frame is a reading where the frame stands still during the climbs. -/
theorem IsSweep.isReading_framed {I : ∀ i, IntSimplex (k i) l} {i : Fin 3 → Fin (k 2 + 1)}
    {ρ : ℝ × ℝ → ExtSimplex l} {c : Fin 2 → ℝ × ℝ → ℝ} (hc : IsSweep i ρ c) (F G : BoxFrame I)
    {e : ℝ × ℝ → ℝ} (he : ContDiff ℝ ∞ e) (hmem : ∀ z, e z ∈ Icc (0 : ℝ) 1)
    (hmoves : ∀ j z, fderiv ℝ (c j) z (0, 1) ≠ 0 → fderiv ℝ e z (0, 1) = 0)
    (hbottom : ∀ u, ∀ t < (1 / 4 : ℝ), e (u, t) = e (0, 0))
    (htop : ∀ u, ∀ t, (3 / 4 : ℝ) < t → e (u, t) = e (0, 1)) :
    IsReading I (framedSweep I F G e i ρ c) := by
  have h := hc.isReading (I := I)
  have hmix : ∀ {f g : ExtSimplex l → ℝ}, ExtSimplex.IsSmooth f → ExtSimplex.IsSmooth g →
      ContDiff ℝ ∞ fun z => (1 - e z) * f (ρ z) + e z * g (ρ z) := fun hf hg =>
    ((contDiff_const.sub he).mul (hf.comp_curve hc.smooth_point)).add
      (he.mul (hg.comp_curve hc.smooth_point))
  have hstill : ∀ {f g : ExtSimplex l → ℝ}, ExtSimplex.IsSmooth f → ExtSimplex.IsSmooth g →
      ∀ z, fderiv ℝ (fun z => (ρ z).1) z (0, 1) = 0 → fderiv ℝ e z (0, 1) = 0 →
      fderiv ℝ (fun z => (1 - e z) * f (ρ z) + e z * g (ρ z)) z (0, 1) = 0 := by
    intro f g hf hg z h0 h1
    have df := ((hf.comp_curve hc.smooth_point).differentiable (by simp) z).hasFDerivAt
    have dg := ((hg.comp_curve hc.smooth_point).differentiable (by simp) z).hasFDerivAt
    have de := (he.differentiable (by simp) z).hasFDerivAt
    refine (congrArg (fun L => L (0, 1)) (((de.const_sub 1).mul df).add (de.mul dg)).fderiv).trans
        ?_
    simp [fderiv_comp_point hf hc.smooth_point h0, fderiv_comp_point hg hc.smooth_point h0, h1]
  refine
    { smooth := h.smooth
      smooth_point := h.smooth_point
      smooth_left := fun j => hmix (F.smooth_left j) (G.smooth_left j)
      smooth_width := fun j => hmix (F.smooth_width j) (G.smooth_width j)
      continuous_speed := h.continuous_speed
      width_pos := fun j z => ?_
      contains := fun u t _ j => ?_
      climb_or_wait := fun u t ht => ?_
      between := h.between
      waits := h.waits
      bottom := fun u t ht => ?_
      top := fun u t ht => ?_ }
  · exact convex_Ioi (0 : ℝ) (F.width_pos j (ρ z)) (G.width_pos j (ρ z))
      (sub_nonneg.2 (hmem z).2) (hmem z).1 (sub_add_cancel 1 (e z))
  · have f := F.contains j (ρ (u, t))
    have g := G.contains j (ρ (u, t))
    have h1 := sub_nonneg.2 (hmem (u, t)).2
    have h0 := (hmem (u, t)).1
    refine ⟨?_, ?_⟩ <;> simp only [framedSweep] <;>
      nlinarith [mul_le_mul_of_nonneg_left f.1 h1, mul_le_mul_of_nonneg_left g.1 h0,
        mul_le_mul_of_nonneg_left f.2 h1, mul_le_mul_of_nonneg_left g.2 h0]
  · refine (h.climb_or_wait u t ht).imp (fun ⟨h0, h1, h2, _⟩ => ⟨h0, h1, h2, fun j => ?_⟩) id
    have he0 : fderiv ℝ e (u, t) (0, 1) = 0 := by
      by_contra hne
      have e : ∀ j, fderiv ℝ (c j) (u, t) (0, 1) = 0 := fun j => by
        by_contra h
        exact hne (hmoves j _ h)
      have hz : (sweep I i ρ c).speed (u, t) = 0 := by simp [sweep, e]
      linarith
    exact ⟨hstill (F.smooth_left j) (G.smooth_left j) _ h2 he0,
      hstill (F.smooth_width j) (G.smooth_width j) _ h2 he0⟩
  · obtain ⟨e1, e2, e3, -⟩ := h.bottom u t ht
    exact ⟨e1, e2, e3, fun j => by simp only [framedSweep, hbottom u t ht, (hc.bottom u t ht).1,
      and_self]⟩
  · obtain ⟨e1, e2, e3, -⟩ := h.top u t ht
    exact ⟨e1, e2, e3, fun j => by simp only [framedSweep, htop u t ht, (hc.top u t ht).1,
      and_self]⟩

/-- Waiting at a place in a frame. -/
def restFramed {I : ∀ i, IntSimplex (k i) l} (F : BoxFrame I) (p : ExtSimplex l)
    (i : Fin (k 2 + 1)) : PathChart l where
  level _ := middle (I 2) i p
  speed _ := 0
  point _ := p
  left j _ := F.left j p
  width j _ := F.width j p

/-- The sweep between two places in a frame. -/
def framedPlace {I : ∀ i, IntSimplex (k i) l} (F : BoxFrame I) (p q : ExtSimplex l)
    (i j : Fin (k 2 + 1)) : PathChart l :=
  framedSweep I F F (fun _ => 0) ![i, j, j]
    (fun z => wayPoint p q q (step (fun _ => 8) (fun _ => 5 / 2) z) 0)
    fun _ => step (fun _ => 8) fun _ => 9 / 2

/-- The slide from one frame to another at a place. -/
def frameSlide {I : ∀ i, IntSimplex (k i) l} (F G : BoxFrame I) (p : ExtSimplex l)
    (i : Fin (k 2 + 1)) : PathChart l :=
  framedSweep I F G (step (fun _ => 8) fun _ => 5 / 2) (fun _ => i) (fun _ => p) fun _ _ => 0

variable {I : ∀ i, IntSimplex (k i) l} {F G : BoxFrame I} {p q : ExtSimplex l}
  {i j : Fin (k 2 + 1)}

/-- In the standard frame these are the sweeps between places. -/
theorem framedPlace_standard : framedPlace (BoxFrame.standard I) p q i j = placeSweep I p q i j :=
    by
  simp [framedPlace, framedSweep, placeSweep, sweep, BoxFrame.standard]

/-- Standing at one place is a sweep. -/
theorem isSweep_const {n : ℕ} (p : ExtSimplex l) (i : Fin n) :
    IsSweep (fun _ => i) (fun _ => p) fun _ _ => 0 :=
  { mono := ⟨le_rfl, le_rfl⟩
    smooth_point := contDiff_const
    smooth := fun _ => contDiff_const
    deriv_nonneg := by simp
    flat := by simp
    mem := by simp
    second_le := by simp
    moves := by simp
    bottom := by simp
    top := by simp }

/-- Steps lie between zero and one. -/
theorem step_mem (α β : ℝ → ℝ) (z : ℝ × ℝ) : step α β z ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- A slide is a reading. -/
theorem isReading_frameSlide : IsReading I (frameSlide F G p i) := by
  refine (isSweep_const p i).isReading_framed F G isWindow_move.smooth_step.1 (step_mem _ _)
    (fun j z h => absurd (by simp) h) (fun u t ht => ?_) fun u t ht => ?_
  · rw [(isWindow_move.step_before ht.le).2,
      (isWindow_move.step_before (u := 0) (t := 0) (by norm_num)).2]
  · rw [(isWindow_move.step_after ht.le).2,
      (isWindow_move.step_after (u := 0) (t := 1) (by norm_num)).2]

/-- The sweep between places in a frame is a reading. -/
theorem isReading_framedPlace (hij : i ≤ j) : IsReading I (framedPlace F p q i j) := by
  have h := isSweep_phases (p := p) (q := q) (r := q) (i := ![i, j, j]) ⟨hij, le_rfl⟩
    (w := fun _ => 0) (γ := fun _ _ => 9 / 2) isWindow_move isWindow_move (fun _ => isWindow_climb)
    contDiff_const (fun _ => le_rfl) fun _ _ => ⟨by norm_num, .inr (by norm_num)⟩
  refine IsSweep.isReading_framed ?_ F F contDiff_const (by simp) (fun _ _ _ => by simp)
    (fun _ _ _ => rfl) fun _ _ _ => rfl
  convert h using 2
  exact ExtSimplex.ext (by simp [wayPoint])

/-- The ends of a sweep between places in a frame. -/
theorem framedPlace_rest : (framedPlace F p q i j).rest (0, 0) = restFramed F p i ∧
    (framedPlace F p q i j).rest (0, 1) = restFramed F q j := by
  have hp : wayPoint p q q 0 0 = p := ExtSimplex.ext (by simp [wayPoint])
  have hq : wayPoint p q q 1 0 = q := ExtSimplex.ext (by simp [wayPoint])
  constructor
  · simp [PathChart.rest, framedPlace, framedSweep, sweep, restFramed, hp,
      (isWindow_move.step_before (u := 0) (t := 0) (by norm_num)).2,
      (isWindow_climb.step_before (u := 0) (t := 0) (by norm_num)).2]
  · simp [PathChart.rest, framedPlace, framedSweep, sweep, restFramed, hq,
      (isWindow_move.step_after (u := 0) (t := 1) (by norm_num)).2,
      (isWindow_climb.step_after (u := 0) (t := 1) (by norm_num)).2]

/-- The ends of a slide. -/
theorem frameSlide_rest : (frameSlide F G p i).rest (0, 0) = restFramed F p i ∧
    (frameSlide F G p i).rest (0, 1) = restFramed G p i := by
  constructor
  · simp [PathChart.rest, frameSlide, framedSweep, sweep, restFramed,
      (isWindow_move.step_before (u := 0) (t := 0) (by norm_num)).2]
  · simp [PathChart.rest, frameSlide, framedSweep, sweep, restFramed,
      (isWindow_move.step_after (u := 0) (t := 1) (by norm_num)).2]

variable {σ : OrientedTangSimplex k l} {a b : ℕ} {P₀ : PointConfig a} {P₁ : PointConfig b}
  {S₀ : Straightening P₀} {S₁ : Straightening P₁}

/-- The configuration of a family at a place in a frame. -/
def HasFrameConfig (σ : OrientedTangSimplex k l) (F : BoxFrame σ.I) (p : ExtSimplex l)
    (i : Fin (k 2 + 1)) (P : PointConfig a) : Prop :=
  IsEndOf σ (restFramed F p i) (0, 0) P

/-- The class between two places in a frame. -/
def JoinsFramed (σ : OrientedTangSimplex k l) (F : BoxFrame σ.I) (p q : ExtSimplex l)
    (i j : Fin (k 2 + 1)) (S₀ : Straightening P₀) (S₁ : Straightening P₁)
    (f : FramedHom S₀.word S₁.word) : Prop :=
  ReadsAs σ (framedPlace F p q i j) S₀ S₁ 0 f

/-- The class of the slide from one frame to another at a place. -/
def SlidesFrame (σ : OrientedTangSimplex k l) (F G : BoxFrame σ.I) (p : ExtSimplex l)
    (i : Fin (k 2 + 1)) (S₀ : Straightening P₀) (S₁ : Straightening P₁)
    (f : FramedHom S₀.word S₁.word) : Prop :=
  ReadsAs σ (frameSlide F G p i) S₀ S₁ 0 f

/-- In the standard frame the classes are those between places. -/
theorem joinsFramed_standard {p q : ExtSimplex l} {i j : Fin (k 2 + 1)}
    {f : FramedHom S₀.word S₁.word} :
    JoinsFramed σ (BoxFrame.standard σ.I) p q i j S₀ S₁ f ↔ JoinsPlaces σ p q i j S₀ S₁ f := by
  rw [JoinsFramed, framedPlace_standard, JoinsPlaces]

section Existence

variable {F G : BoxFrame σ.I} {p q : ExtSimplex l} {i j : Fin (k 2 + 1)}

/-- A family has a configuration at every place in every frame. -/
theorem exists_hasFrameConfig (σ : OrientedTangSimplex k l) (F : BoxFrame σ.I) (p : ExtSimplex l)
    (i : Fin (k 2 + 1)) : ∃ (n : ℕ) (P : PointConfig n), HasFrameConfig σ F p i P := by
  have h := (isReading_framedPlace (F := F) (p := p) (q := p) (le_refl i)).exists_isEndOf
    ((isReading_framedPlace (F := F) (p := p) (q := p) (le_refl i)).waits 0 0 (by norm_num)
      (by simp))
  unfold IsEndOf at h
  rw [framedPlace_rest.1] at h
  exact h

/-- Between places there is a class in every frame. -/
theorem HasFrameConfig.exists_joinsFramed (hij : i ≤ j) (h₀ : HasFrameConfig σ F p i P₀)
    (h₁ : HasFrameConfig σ F q j P₁) (S₀ : Straightening P₀) (S₁ : Straightening P₁) :
    ∃ f, JoinsFramed σ F p q i j S₀ S₁ f := by
  refine (isReading_framedPlace hij).exists_readsAs ?_ ?_ S₀ S₁ (by simp)
  · unfold IsEndOf; rw [framedPlace_rest.1]; exact h₀
  · unfold IsEndOf; rw [framedPlace_rest.2]; exact h₁

/-- Between two frames at a place there is the class of a slide. -/
theorem HasFrameConfig.exists_slidesFrame (h₀ : HasFrameConfig σ F p i P₀)
    (h₁ : HasFrameConfig σ G p i P₁) (S₀ : Straightening P₀) (S₁ : Straightening P₁) :
    ∃ f, SlidesFrame σ F G p i S₀ S₁ f := by
  refine isReading_frameSlide.exists_readsAs ?_ ?_ S₀ S₁ (by simp)
  · unfold IsEndOf; rw [frameSlide_rest.1]; exact h₀
  · unfold IsEndOf; rw [frameSlide_rest.2]; exact h₁

/-- The configurations at the ends of a slide. -/
theorem SlidesFrame.hasConfig {f : FramedHom S₀.word S₁.word}
    (h : SlidesFrame σ F G p i S₀ S₁ f) :
    HasFrameConfig σ F p i P₀ ∧ HasFrameConfig σ G p i P₁ := by
  obtain ⟨h₀, h₁⟩ := ReadsAs.isEndOf h
  unfold IsEndOf at h₀ h₁
  rw [frameSlide_rest.1] at h₀
  rw [frameSlide_rest.2] at h₁
  exact ⟨h₀, h₁⟩

/-- One class of a slide. -/
theorem SlidesFrame.unique {f f' : FramedHom S₀.word S₁.word}
    (h : SlidesFrame σ F G p i S₀ S₁ f) (h' : SlidesFrame σ F G p i S₀ S₁ f') : f = f' :=
  ReadsAs.unique h h'

end Existence

/-- **A slide and the slide back compose to the identity.** -/
theorem SlidesFrame.comp_reverse {F G : BoxFrame σ.I} {p : ExtSimplex l} {i : Fin (k 2 + 1)}
    {f : FramedHom S₀.word S₁.word} (hf : SlidesFrame σ F G p i S₀ S₁ f)
    {g : FramedHom S₁.word S₀.word} (hg : SlidesFrame σ G F p i S₁ S₀ g) :
    FramedHom.comp f g = FramedHom.strands S₀.word := by
  set st := Real.smoothTransition
  have hcomp := ReadsAs.concat hf hg (frameSlide_rest.2.trans frameSlide_rest.1.symm)
  have v₀ : IsWindow (fun _ => 64) fun _ => 37 / 2 :=
    ⟨contDiff_const, contDiff_const, fun _ => by norm_num, fun _ => by norm_num,
      fun _ => by norm_num⟩
  have v₁ : IsWindow (fun _ => 64) fun _ => 85 / 2 :=
    ⟨contDiff_const, contDiff_const, fun _ => by norm_num, fun _ => by norm_num,
      fun _ => by norm_num⟩
  let e : ℝ × ℝ → ℝ := fun z => (1 - st z.1) *
    (step (fun _ => 64) (fun _ => 37 / 2) z - step (fun _ => 64) (fun _ => 85 / 2) z)
  have hmem : ∀ z, e z ∈ Icc (0 : ℝ) 1 := fun z => by
    have h1 := step_mem (fun _ => (64 : ℝ)) (fun _ => 37 / 2) z
    have h2 := step_mem (fun _ => (64 : ℝ)) (fun _ => 85 / 2) z
    have h3 : step (fun _ => 64) (fun _ => 85 / 2) z ≤ step (fun _ => 64) (fun _ => 37 / 2) z :=
      Real.smoothTransition.monotone (by simp only [lineTime]; linarith)
    have h4 := Real.smoothTransition.le_one z.1
    have h5 := Real.smoothTransition.nonneg z.1
    constructor <;> simp only [e, st] <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hE := (isSweep_const p i).isReading_framed F G (e := e)
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
      (v₀.smooth_step.1.sub v₁.smooth_step.1)) hmem (fun j z h => absurd (by simp) h)
    (fun u t ht => by
      simp only [e, (v₀.step_before ht.le).2, (v₁.step_before ht.le).2,
        (v₀.step_before (u := 0) (t := 0) (by norm_num)).2,
        (v₁.step_before (u := 0) (t := 0) (by norm_num)).2]
      simp)
    fun u t ht => by
      simp only [e, (v₀.step_after ht.le).2, (v₁.step_after ht.le).2,
        (v₀.step_after (u := 0) (t := 1) (by norm_num)).2,
        (v₁.step_after (u := 0) (t := 1) (by norm_num)).2]
      simp
  have hstart := hcomp.congr_slice (u' := 0) hE fun t => by
    have eA : 8 * (8 * t - 2) - 5 / 2 = 64 * t - (37 / 2 : ℝ) := by ring
    have eB : 8 * (8 * t - 5) - 5 / 2 = 64 * t - (85 / 2 : ℝ) := by ring
    have hst0 : st 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
    simp only [PathChart.concat, frameSlide, framedSweep, sweep, e, step, lineTime, hst0]
    split_ifs with ht
    · have z₁ : (64 : ℝ) * t - 85 / 2 ≤ 0 := by linarith
      simp [eA, Real.smoothTransition.zero_of_nonpos z₁]
    · have z₁ : (1 : ℝ) ≤ 64 * t - 37 / 2 := by linarith [not_le.1 ht]
      simp [eB, Real.smoothTransition.one_of_one_le z₁]
      exact ⟨⟨by ring, by ring⟩, by ring, by ring⟩
  have hP : IsEndOf σ (restFramed F p i) (0, 0) P₀ := (SlidesFrame.hasConfig hf).1
  have hconst : IsReading σ.I (restFramed F p i) := by
    have h := (isReading_framedPlace (F := F) (p := p) (q := p) (le_refl i)).rest₀
    rwa [framedPlace_rest.1] at h
  have hend := hstart.of_family.congr_slice (u' := 0) hconst fun t => by
    have hst1 : st 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
    simp [framedSweep, sweep, restFramed, e, hst1]
  exact hend.2.eq_strands hP

/-- **Slides intertwine the classes between places.** -/
theorem SlidesFrame.natural {c d : ℕ} {Q₀ : PointConfig c} {Q₁ : PointConfig d}
    {T₀ : Straightening Q₀} {T₁ : Straightening Q₁} {F G : BoxFrame σ.I} {p q : ExtSimplex l}
    {i j : Fin (k 2 + 1)} (hij : i ≤ j) {f : FramedHom S₀.word S₁.word}
    (hf : JoinsFramed σ F p q i j S₀ S₁ f) {g : FramedHom T₀.word T₁.word}
    (hg : JoinsFramed σ G p q i j T₀ T₁ g) {φ : FramedHom S₀.word T₀.word}
    (hφ : SlidesFrame σ F G p i S₀ T₀ φ) {ψ : FramedHom S₁.word T₁.word}
    (hψ : SlidesFrame σ F G q j S₁ T₁ ψ) : FramedHom.comp f ψ = FramedHom.comp φ g := by
  set st := Real.smoothTransition
  have hst0 : st 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have hst1 : st 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have hst : ∀ u, 0 ≤ st u ∧ st u ≤ 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hA := ReadsAs.concat hf hψ (framedPlace_rest.2.trans frameSlide_rest.1.symm)
  have hB := ReadsAs.concat hφ hg (frameSlide_rest.2.trans framedPlace_rest.1.symm)
  -- a move, a climb and a slide shared between an early and a late time
  have phases : ∀ {μ κ E L w : ℝ → ℝ}, IsWindow (fun _ => 64) μ → IsWindow (fun _ => 64) κ →
      IsWindow (fun _ => 64) E → IsWindow (fun _ => 64) L → ContDiff ℝ ∞ w →
      (∀ u, w u ∈ Icc (0 : ℝ) 1) → (∀ u, μ u + 1 ≤ κ u) →
      (∀ u, E u + 1 ≤ κ u ∨ κ u + 1 ≤ E u) → (∀ u, L u + 1 ≤ κ u ∨ κ u + 1 ≤ L u) →
      IsReading σ.I (framedSweep σ.I F G
        (fun z => (1 - w z.1) * step (fun _ => 64) L z + w z.1 * step (fun _ => 64) E z)
        ![i, j, j] (fun z => wayPoint p q q (step (fun _ => 64) μ z) 0)
        fun _ => step (fun _ => 64) κ) := by
    intro μ κ E L w hμ hκ hE hL hw hw01 hμκ hEκ hLκ
    have hs : IsSweep ![i, j, j] (fun z => wayPoint p q q (step (fun _ => 64) μ z) 0)
        fun _ => step (fun _ => 64) κ := by
      convert isSweep_phases (p := p) (q := q) (r := q) (i := ![i, j, j]) ⟨hij, le_rfl⟩
        (w := fun _ => 0) (γ := fun _ => κ) hμ hμ (fun _ => hκ) contDiff_const (fun _ => le_rfl)
        (fun _ u => ⟨hμκ u, .inr (hμκ u)⟩) using 2
      exact ExtSimplex.ext (by simp [wayPoint])
    have he : ContDiff ℝ ∞ fun z : ℝ × ℝ =>
        (1 - w z.1) * step (fun _ => 64) L z + w z.1 * step (fun _ => 64) E z :=
      ((contDiff_const.sub (hw.comp contDiff_fst)).mul hL.smooth_step.1).add
        ((hw.comp contDiff_fst).mul hE.smooth_step.1)
    refine hs.isReading_framed F G he (fun z => ?_) (fun _ z hz => ?_) (fun u t ht => ?_)
      fun u t ht => ?_
    · exact convex_Icc (0 : ℝ) 1 (step_mem _ _ z) (step_mem _ _ z)
        (sub_nonneg.2 (hw01 _).2) (hw01 _).1 (sub_add_cancel 1 (w z.1))
    · have hin : 0 < lineTime (fun _ => 64) κ z ∧ lineTime (fun _ => 64) κ z < 1 := by
        constructor <;> by_contra h
        · exact hz (hκ.step_still (.inl (not_lt.1 h)))
        · exact hz (hκ.step_still (.inr (not_lt.1 h)))
      simp only [lineTime] at hin
      have still : ∀ {ν : ℝ → ℝ}, IsWindow (fun _ => 64) ν →
          (∀ u, ν u + 1 ≤ κ u ∨ κ u + 1 ≤ ν u) →
          HasDerivAt (fun t => step (fun _ => 64) ν (z.1, t)) 0 z.2 := by
        intro ν hν hsep
        have h0 := hν.step_still (z := z) ((hsep z.1).elim
          (fun s => .inr (by simp only [lineTime]; linarith))
          fun s => .inl (by simp only [lineTime]; linarith))
        have := (hν.smooth_step.1.differentiable (by simp) (z.1, z.2)).hasFDerivAt.comp_hasDerivAt
          z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
        rwa [Prod.mk.eta, h0] at this
      have hd := (he.differentiable (by simp) (z.1, z.2)).hasFDerivAt.comp_hasDerivAt z.2
        ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
      refine hd.unique ?_
      simpa [comp_def, Pi.add_def] using
        ((still hL hLκ).const_mul (1 - w z.1)).add ((still hE hEκ).const_mul (w z.1))
    · simp only [(hL.step_before ht.le).2, (hE.step_before ht.le).2,
        (hL.step_before (u := 0) (t := 0) (by norm_num)).2,
        (hE.step_before (u := 0) (t := 0) (by norm_num)).2]
      simp
    · simp only [(hL.step_after ht.le).2, (hE.step_after ht.le).2,
        (hL.step_after (u := 0) (t := 1) (by norm_num)).2,
        (hE.step_after (u := 0) (t := 1) (by norm_num)).2]
      simp
  have win : ∀ {β : ℝ → ℝ}, ContDiff ℝ ∞ β → (∀ u, 16 ≤ β u ∧ β u ≤ 47) →
      IsWindow (fun _ => 64) β := fun hβ h =>
    ⟨contDiff_const, hβ, fun _ => by norm_num, fun u => by linarith [(h u).1],
      fun u => by linarith [(h u).2]⟩
  have hl : ∀ x y : ℝ, ContDiff ℝ ∞ fun u => x + y * st u := fun x y =>
    contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
  have early : IsWindow (fun _ => 64) fun _ => (37 / 2 : ℝ) :=
    win contDiff_const fun _ => by norm_num
  have late : IsWindow (fun _ => 64) fun _ => (85 / 2 : ℝ) :=
    win contDiff_const fun _ => by norm_num
  have hst01 : ∀ u, st u ∈ Icc (0 : ℝ) 1 := hst
  have h1 := phases (μ := fun u => 37 / 2 + 23 / 2 * st u) (κ := fun u => 41 / 2 + 23 / 2 * st u)
    (E := fun _ => 85 / 2) (L := fun _ => 85 / 2) (w := fun _ => 0)
    (win (hl _ _) fun u => ⟨by linarith [hst u], by linarith [hst u]⟩)
    (win (hl _ _) fun u => ⟨by linarith [hst u], by linarith [hst u]⟩) late late contDiff_const
    (fun _ => by simp) (fun u => by linarith) (fun u => .inr (by linarith [hst u]))
    fun u => .inr (by linarith [hst u])
  have h2 := phases (μ := fun _ => 30) (κ := fun _ => 32) (E := fun _ => 37 / 2)
    (L := fun _ => 85 / 2) (w := st) (win contDiff_const fun _ => by norm_num)
    (win contDiff_const fun _ => by norm_num) early late Real.smoothTransition.contDiff hst01
    (fun _ => by norm_num) (fun _ => .inl (by norm_num)) fun _ => .inr (by norm_num)
  have h3 := phases (μ := fun u => 30 + 25 / 2 * st u) (κ := fun u => 32 + 25 / 2 * st u)
    (E := fun _ => 37 / 2) (L := fun _ => 37 / 2) (w := fun _ => 1)
    (win (hl _ _) fun u => ⟨by linarith [hst u], by linarith [hst u]⟩)
    (win (hl _ _) fun u => ⟨by linarith [hst u], by linarith [hst u]⟩) early early contDiff_const
    (fun _ => by simp) (fun u => by linarith) (fun u => .inl (by linarith [hst u]))
    fun u => .inl (by linarith [hst u])
  have hrate : ∀ {α β : ℝ → ℝ}, IsWindow α β → ∀ u t, fderiv ℝ (step α β) (u, t) (0, 1) =
      deriv st (α u * t - β u) * α u := fun h u t => h.smooth_step.2 (u, t)
  have wκ₁ : IsWindow (fun _ => 64) fun u => 41 / 2 + 23 / 2 * st u :=
    win (hl _ _) fun u => ⟨by linarith [hst u], by linarith [hst u]⟩
  have wκ₂ : IsWindow (fun _ => 64) fun _ => (32 : ℝ) := win contDiff_const fun _ => by norm_num
  have wκ₃ : IsWindow (fun _ => 64) fun u => 32 + 25 / 2 * st u :=
    win (hl _ _) fun u => ⟨by linarith [hst u], by linarith [hst u]⟩
  have s1 := hA.congr_slice (u' := 0) h1 fun t => by
    simp only [PathChart.concat, framedPlace, frameSlide, framedSweep, sweep]
    simp only [hrate wκ₁, hrate isWindow_climb]
    simp only [step, lineTime, hst0, mul_zero, add_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have eA : 8 * (8 * t - 2) - 5 / 2 = 64 * t - (37 / 2 : ℝ) := by ring
    have eC : 8 * (8 * t - 2) - 9 / 2 = 64 * t - (41 / 2 : ℝ) := by ring
    have eB : 8 * (8 * t - 5) - 5 / 2 = 64 * t - (85 / 2 : ℝ) := by ring
    split_ifs with ht
    · have z₁ : (64 : ℝ) * t - 85 / 2 ≤ 0 := by linarith
      simp only [eA, eC, Real.smoothTransition.zero_of_nonpos z₁, sub_zero, one_mul, zero_mul,
        add_zero]
      exact ⟨trivial, by ring, trivial, fun _ => ⟨trivial, trivial⟩⟩
    · have z₁ : (1 : ℝ) ≤ 64 * t - 37 / 2 := by linarith [not_le.1 ht]
      have z₂ : (1 : ℝ) ≤ 64 * t - 41 / 2 := by linarith [not_le.1 ht]
      have z₃ : deriv st (64 * t - 41 / 2) = 0 := Real.deriv_smoothTransition_of_one_le z₂
      have hq : wayPoint p q q 1 0 = q := ExtSimplex.ext (by simp [wayPoint])
      simp only [eB, z₃, Real.smoothTransition.one_of_one_le z₁,
        Real.smoothTransition.one_of_one_le z₂, hq, fderiv_const_apply, zero_apply, mul_zero,
        zero_mul, add_zero, mul_one, sub_zero, one_mul]
      exact ⟨by ring, trivial, trivial, fun _ => ⟨trivial, trivial⟩⟩
  have s2 := s1.of_family.congr_slice (u' := 0) h2 fun t => by
    have n₁ : (37 / 2 : ℝ) + 23 / 2 = 30 := by norm_num
    have n₂ : (41 / 2 : ℝ) + 23 / 2 = 32 := by norm_num
    simp only [framedSweep, sweep]
    simp only [hrate wκ₁, hrate wκ₂]
    simp only [step, lineTime, hst0, hst1, mul_one, sub_zero, one_mul, zero_mul, add_zero, n₁, n₂]
    exact ⟨trivial, trivial, trivial, fun _ => ⟨trivial, trivial⟩⟩
  have s3 := s2.of_family.congr_slice (u' := 0) h3 fun t => by
    simp only [framedSweep, sweep]
    simp only [hrate wκ₂, hrate wκ₃]
    simp only [step, lineTime, hst0, hst1, mul_zero, add_zero, sub_self, zero_mul, one_mul,
      zero_add]
    exact ⟨trivial, trivial, trivial, fun _ => ⟨trivial, trivial⟩⟩
  have s4 := s3.of_family.congr_slice (u' := 0) hB.1 fun t => by
    have n₁ : (30 : ℝ) + 25 / 2 = 85 / 2 := by norm_num
    have n₂ : (32 : ℝ) + 25 / 2 = 89 / 2 := by norm_num
    simp only [PathChart.concat, framedPlace, frameSlide, framedSweep, sweep]
    simp only [hrate wκ₃, hrate isWindow_climb]
    simp only [step, lineTime, hst1, mul_one, sub_self, zero_mul, one_mul, zero_add, n₁, n₂,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have eA : 8 * (8 * t - 2) - 5 / 2 = 64 * t - (37 / 2 : ℝ) := by ring
    have eB : 8 * (8 * t - 5) - 5 / 2 = 64 * t - (85 / 2 : ℝ) := by ring
    have eD : 8 * (8 * t - 5) - 9 / 2 = 64 * t - (89 / 2 : ℝ) := by ring
    split_ifs with ht
    · have z₁ : (64 : ℝ) * t - 85 / 2 ≤ 0 := by linarith
      have z₂ : (64 : ℝ) * t - 89 / 2 ≤ 0 := by linarith
      have z₃ : deriv st (64 * t - 89 / 2) = 0 := Real.deriv_smoothTransition_of_nonpos z₂
      have hp : wayPoint p q q 0 0 = p := ExtSimplex.ext (by simp [wayPoint])
      simp only [eA, z₃, Real.smoothTransition.zero_of_nonpos z₁,
        Real.smoothTransition.zero_of_nonpos z₂, hp, mul_zero, zero_mul, add_zero]
      exact ⟨trivial, trivial, trivial, fun _ => ⟨trivial, trivial⟩⟩
    · have z₁ : (1 : ℝ) ≤ 64 * t - 37 / 2 := by linarith [not_le.1 ht]
      simp only [eB, eD, Real.smoothTransition.one_of_one_le z₁, sub_zero, sub_self, one_mul,
        zero_mul, zero_add, add_zero]
      exact ⟨trivial, by ring, trivial, fun j => ⟨trivial, trivial⟩⟩
  exact ReadsAs.unique s4 hB

section Transfer

variable {c : ℕ} {Q : PointConfig c} {T : Straightening Q}

/-- The slides of a pullback are slides at the image places. -/
theorem SlidesFrame.of_spatial {f : Fin (m + 1) → Fin (l + 1)} {F G : BoxFrame σ.I}
    {p' : ExtSimplex m} {i' : Fin (k 2 + 1)} {φ : FramedHom S₀.word T.word}
    (h : SlidesFrame (σ.spatial f) (F.spatial f) (G.spatial f) p' i' S₀ T φ) :
    SlidesFrame σ F G (ExtSimplex.map f p') i' S₀ T φ :=
  ReadsAs.of_spatial h

/-- The slides of a restriction are slides in the selected intervals. -/
theorem SlidesFrame.of_reindex {g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)}
    (hg : KeepsFrame g) {F G : BoxFrame σ.I} {p : ExtSimplex l} {i' : Fin (k' 2 + 1)}
    {φ : FramedHom S₀.word T.word}
    (h : SlidesFrame (σ.reindex g) (F.reindex hg) (G.reindex hg) p i' S₀ T φ) :
    SlidesFrame σ F G p (g 2 i') S₀ T φ :=
  ReadsAs.of_reindex (D := frameSlide F G p (g 2 i')) h isReading_frameSlide fun _ hy =>
    (isReading_frameSlide (F := F.reindex hg) (G := G.reindex hg) (p := p) (i := i')).mem_reindex
      hg hy

/-- The classes of a restriction in a frame are those between the selected intervals. -/
theorem JoinsFramed.of_reindex {g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)}
    (hg : KeepsFrame g) {F : BoxFrame σ.I} {p q : ExtSimplex l} {i' j' : Fin (k' 2 + 1)}
    (hij : i' ≤ j') {φ : FramedHom S₀.word T.word}
    (h : JoinsFramed (σ.reindex g) (F.reindex hg) p q i' j' S₀ T φ) :
    JoinsFramed σ F p q (g 2 i') (g 2 j') S₀ T φ := by
  have e : framedPlace (F.reindex hg) p q i' j' = framedPlace F p q (g 2 i') (g 2 j') := by
    simp only [framedPlace, framedSweep, sweep, BoxFrame.reindex, middle, IntSimplex.reindex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hr : IsReading σ.I (framedPlace F p q (g 2 i') (g 2 j')) :=
    isReading_framedPlace ((g 2).monotone hij)
  have hr' : IsReading (σ.reindex g).I (framedPlace F p q (g 2 i') (g 2 j')) :=
    e ▸ isReading_framedPlace hij
  have h' : ReadsAs (σ.reindex g) (framedPlace F p q (g 2 i') (g 2 j')) S₀ T 0 φ := e ▸ h
  exact ReadsAs.of_reindex h' hr fun _ hy => hr'.mem_reindex hg hy

end Transfer

end HigherFusion.Ribbon
