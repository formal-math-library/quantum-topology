import Canon.Lemmas.DefectTQFT.Gray.Drawing.CrossingDiagram
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Tame
import Canon.Lemmas.DefectTQFT.Gray.Engine.Normal
import Canon.Lemmas.DefectTQFT.Gray.Frame.Movie
import Canon.Lemmas.DefectTQFT.Gray.Frame.WindowSlide
import Mathlib.Topology.Compactness.Compact

/-!
# The crossing as a movie

The crossing cube is the image of a flat movie of two lanes on the unit cube, which shows on the
boundary the sphere of the two orders of the factors: the lanes exchange their windows between
two margins at the bottom and at the top.

## Main definitions and results

* `DefectTQFT.crossPos`, `DefectTQFT.crossTime`, `DefectTQFT.crossCells`.
* `DefectTQFT.exists_crossingMovie`.
-/

noncomputable section

open Set Filter Topology

namespace DefectTQFT

universe u

/-- The start, less a quarter, of the window of a lane of the crossing at a level. -/
def crossPos (l : ℕ) (ζ : ℝ) : ℝ := if l = 0 then ζ else 1 - ζ

/-- The time of a lane: the ramp of the middle window. -/
def crossTime (_ : ℕ) (v : ℝ) : ℝ := ramp (3 / 4) (5 / 4) v

/-- Positions of windows at levels of the unit interval lie in the unit interval. -/
theorem crossPos_mem (l : ℕ) {ζ : ℝ} (h : ζ ∈ Icc (0 : ℝ) 1) : crossPos l ζ ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := h
  unfold crossPos
  split_ifs <;> constructor <;> linarith

/-- The time of a window slid to the middle is the clamped coordinate of the window. -/
theorem crossTime_windowSlide {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (l : ℕ) (v : ℝ) :
    crossTime l (windowSlide 2 (1 / 2 - p) v) = max 0 (min 1 (innerCoord (v - p))) := by
  have h := ramp_windowSlide_two (p := p) (p' := 1 / 2) hp ⟨by norm_num, by norm_num⟩ v
  rw [show (1 : ℝ) / 4 + 1 / 2 = 3 / 4 by norm_num, show (3 : ℝ) / 4 + 1 / 2 = 5 / 4 by
    norm_num] at h
  rw [crossTime, h, ramp]
  congr 2
  simp only [innerCoord]
  ring

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}

/-- The lanes of the crossing: the diagram of `Y` at the back and that of `X` in front. -/
def crossCells (X : StepSequence G f f') (Y : StepSequence G g g') (l : ℕ) :
    (Fin 3 → ℝ) → Mark D.Label :=
  if l = 0 then diagramCell glyph Y else diagramCell glyph X

/-- A diagram does not see the time beyond the unit interval. -/
theorem StepSequence.drawing_clampY (X : StepSequence G f f') (x t : ℝ) :
    X.drawing glyph x (max 0 (min 1 t)) = X.drawing glyph x t := by
  rw [← X.drawing_clamp glyph x (max 0 (min 1 t)), ← X.drawing_clamp glyph x t]
  congr 1
  rcases clamp_cases t with h | ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]

/-- A continuous height that is at most negative at `0` is not positive near `0`, uniformly in a
compact parameter. -/
theorem exists_pos_forall_le {E : Type*} [TopologicalSpace E] {K : Set E} (hK : IsCompact K)
    {S : ℝ × E → ℝ} (hS : Continuous S) (h0 : ∀ v ∈ K, S (0, v) < 0) :
    ∃ η > 0, ∀ x ∈ Icc (0 : ℝ) η, ∀ v ∈ K, S (x, v) ≤ 0 := by
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ v ∈ K, S (x, v) ≤ 0 :=
    hK.eventually_forall_of_forall_eventually fun v hv =>
      ((hS.continuousAt (x := (0, v))).eventually_lt continuousAt_const (h0 v hv)).mono
        fun _ hz => le_of_lt hz
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε / 2, half_pos hε, fun x hx => h ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
  linarith [hx.2]

/-- The crossing cube is carried to a movie whose clocks slide a window map between the
windows of the crossing. -/
theorem exists_crossingBoxMap (X : StepSequence G f f') (Y : StepSequence G g g')
    {ha : ℝ × ℝ × ℝ → ℝ} {E : ℕ → ℝ × ℝ → ℝ} (hM : IsMovie 1 ha E) {V : ℝ × ℝ → ℝ}
    (hVpa : IsPiecewiseAffine V) (hVm : ∀ z, StrictMono fun y => V (y, z))
    (hVle : ∀ z, ∀ y ≤ 0, V (y, z) = y) (hVge : ∀ z y, 1 ≤ y → V (y, z) = y + 1)
    (hVs : ∀ z, Function.Surjective fun y => V (y, z)) {ζ : ℝ → ℝ}
    (hζpa : IsPiecewiseAffine fun w : ℝ × ℝ => ζ w.2) (hζ : ∀ z, ζ z ∈ Icc (0 : ℝ) 1)
    (hζ₀ : ζ 0 = 0) (hζ₁ : ζ 1 = 1)
    (hE : ∀ l y z, E l (y, z) = windowSlide 2 (1 / 2 - crossPos l (ζ z)) (V (y, z))) :
    ∃ T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ),
      KeepsMarks T (boxWithHoles ![2, 2, 1] []) (crossingMark glyph X Y)
        (movieMark 1 (crossCells glyph X Y) crossTime ha E) ∧
      T '' boxWithHoles ![2, 2, 1] [] = Icc 0 1 ∧
      ∃ U : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), (∀ q, U q = T (![2, 2, 1] * q)) ∧
        IsSphereSymmetry U U.symm := by
  -- the map from the box
  let bl : ℕ → ℝ × ℝ → ℝ := fun l p =>
    fibreInverse V (windowSlide 2 (crossPos l (ζ p.2) - crossPos l p.2) p.1, p.2)
  have hVb : ∀ l v z, V (bl l (v, z), z) =
      windowSlide 2 (crossPos l (ζ z) - crossPos l z) v := fun l v z =>
    apply_fibreInverse (f := V) hVs _ _
  have hbl : ∀ l ≤ 1, IsPiecewiseAffine (bl l) := fun l _ => by
    refine (isPiecewiseAffine_fibreInverse hVpa hVm hVs).comp
      (((isPiecewiseAffine_windowSlide 2).comp
      (IsPiecewiseAffine.prodMk ?_ IsPiecewiseAffine.fst)).prodMk IsPiecewiseAffine.snd)
    unfold crossPos
    by_cases hl : l = 0 <;> simp only [hl, if_true, if_false]
    exacts [hζpa.sub IsPiecewiseAffine.snd, ((IsPiecewiseAffine.const 1).sub hζpa).sub
      ((IsPiecewiseAffine.const 1).sub IsPiecewiseAffine.snd)]
  have hblm : ∀ l ≤ 1, ∀ z, StrictMono fun v => bl l (v, z) := fun l _ z v v' hv => by
    refine (hVm z).lt_iff_lt.1 ?_
    show V (bl l (v, z), z) < V (bl l (v', z), z)
    rw [hVb, hVb]
    exact strictMono_windowSlide _ _ hv
  have hbl₀ : ∀ l ≤ 1, ∀ z, ∀ v ≤ 0, bl l (v, z) = v + 0 := fun l _ z v hv => by
    refine (hVm z).injective ?_
    show V (bl l (v, z), z) = V (v + 0, z)
    rw [hVb, windowSlide_of_nonpos _ _ hv, add_zero, hVle z v hv]
  have hbl₂ : ∀ l ≤ 1, ∀ z v, 2 ≤ v → bl l (v, z) = v + -1 := fun l _ z v hv => by
    refine (hVm z).injective ?_
    show V (bl l (v, z), z) = V (v + -1, z)
    rw [hVb, windowSlide_of_ge _ _ hv, hVge z (v + -1) (by linarith)]
    ring
  let α : ℝ × ℝ × ℝ → ℝ := fun p => innerCoord p.1
  set ν := movieMark 1 (crossCells glyph X Y) crossTime ha E with hνdef
  have hαpa : IsPiecewiseAffine α :=
    (IsPiecewiseAffine.fst.const_mul 2).sub (IsPiecewiseAffine.const (1 / 2))
  have hαm : ∀ y z : ℝ, StrictMono fun x => α (x, y, z) := fun y z x x' hx => by
    simp only [α, innerCoord]; linarith
  obtain ⟨T, Bm, hT, hT', hTq, hBm, hB₀, hB₁, hBl, hBc, hG⟩ := exists_frameMap hαpa hM.height
    hαm hM.height_mono (fun y z u => ⟨(u + 1 / 2) / 2, by simp only [α, innerCoord]; ring⟩)
    hM.height_surjective (c := id) IsPiecewiseAffine.id strictMono_id Function.surjective_id
    zero_le_two hbl hblm hbl₀ hbl₂
  let Gs : ℝ → (ℕ → ℝ) → ℝ → Mark D.Label := fun u v _ => laneMark 1 (crossCells glyph X Y) u v 0
  have hends : ∀ l ≤ 1, ∀ x v v' w, x ≤ 0 ∨ 1 ≤ x →
      crossCells glyph X Y l ![x, v, w] = crossCells glyph X Y l ![x, v', w] := fun l _ => by
    unfold crossCells
    by_cases hl : l = 0 <;> simp only [hl, if_true, if_false]
    exacts [fun x v v' w h => diagramCell_ends glyph Y x v v' w h,
      fun x v v' w h => diagramCell_ends glyph X x v v' w h]
  have hbox : ∀ q ∈ boxWithHoles ![2, 2, 1] [], q 2 ∈ Icc (0 : ℝ) 1 := fun q hq => by
    simpa using hq.1 2
  have eT : ∀ q ∈ boxWithHoles ![2, 2, 1] [], ν (T q) = crossingMark glyph X Y q := by
    intro q hq
    have h := hG Gs (fun u w v v' hv => isSlice_laneMark hends u 0 v v' hv)
      (fun l p => crossTime l (E l (bl l p, p.2))) (fun l p => crossTime l (E l p)) id id
      (fun _ => rfl) (fun l _ y z => rfl) q
    have hq2 := hbox q hq
    have ht : ∀ l, crossTime l (E l (bl l (q 1, q 2), q 2)) =
        max 0 (min 1 (innerCoord (q 1 - crossPos l (q 2)))) := fun l => by
      rw [hE, hVb, crossTime_windowSlide (crossPos_mem l (hζ (q 2)))]
      have h := ramp_windowSlide_two (crossPos_mem l hq2) (crossPos_mem l (hζ (q 2))) (q 1)
      simp only [ramp] at h
      convert h using 3 <;> simp only [innerCoord] <;> ring
    refine h.trans ?_
    rw [crossingMark_eq_lanes]
    simp only [Gs, α, ht, laneMark_succ, laneMark_zero, crossCells, Nat.cast_zero, mul_zero,
      zero_add, one_ne_zero, if_true, if_false, diagramCell, Matrix.cons_val_zero,
      Matrix.cons_val_one, StepSequence.drawing_clampY, crossPos]
  have htimeT : ∀ q ∈ boxWithHoles ![2, 2, 1] [], (crossingMark glyph X Y q).stratum.1 = 2 →
      ∃ l : ℕ, l ≤ 1 ∧ α (q 0, q 1, q 2) ∈ Icc (2 * (l : ℝ)) (2 * l + 1) := by
    intro q _ hq2
    by_contra hn
    simp only [not_exists, not_and] at hn
    rw [crossingMark_eq_lanes, stratum_laneMark_of_gap (fun l _ x v w hx => ?_)
      (u := innerCoord (q 0)) (fun l hl => hn l hl)] at hq2
    · exact absurd hq2 (by decide)
    · by_cases hl : l = 0 <;> simp only [hl, if_true, if_false, diagramCell] <;>
      · rcases hx with hx | hx
        · rw [Matrix.cons_val_zero, StepSequence.drawing,
            (StepSequence.drawingAt_outside glyph _ _ _).2 hx]; rfl
        · rw [Matrix.cons_val_zero, StepSequence.drawing,
            (StepSequence.drawingAt_outside glyph _ _ _).1 hx]; rfl
  have hbox' : T '' boxWithHoles ![2, 2, 1] [] = Icc 0 1 := by
    have := image_box_of_frameMap (y₀ := 0) (y₁ := 2) (d₀ := 0) (d₁ := -1) (z₀ := 0) (z₁ := 1)
      hαm hM.height_mono strictMono_id hTq hBm (fun u z => hB₀ u z 0 le_rfl)
      (fun u z => hB₁ u z 2 le_rfl) (x₀ := 0) (x₁ := 2) (x₀' := 0) (x₁' := 1)
      (U₀ := -(1 / 2)) (U₁ := 7 / 2)
      (fun y z => ⟨by simp [α, innerCoord], by rw [hM.height_le y z 0 le_rfl]; ring⟩)
      (fun y z => ⟨by simp only [α, innerCoord]; norm_num,
        by rw [hM.height_ge y z 1 le_rfl]; norm_num⟩)
    have e₀ : (![0, 0, 0] : Fin 3 → ℝ) = 0 := funext fun i => by fin_cases i <;> rfl
    have e₁ : (![1, 1, 1] : Fin 3 → ℝ) = 1 := funext fun i => by fin_cases i <;> rfl
    have eb : boxWithHoles ![2, 2, 1] [] = Icc (![0, 0, 0] : Fin 3 → ℝ) ![2, 2, 1] := by
      ext q
      simp [boxWithHoles, Pi.le_def, Fin.forall_fin_succ]
      tauto
    norm_num at this
    rw [eb, ← e₁, ← e₀] at *
    simpa using this
  refine ⟨T, keepsMarks_frameMap hT hT' hαpa.continuous hαm hM.height_mono strictMono_id hTq hB₁
    hBl hblm eT htimeT, hbox', ?_⟩
  -- the same map read on the cube
  obtain ⟨Sc, hSc, hSc', hScq⟩ := exists_axisMap (g := fun i x => (![2, 2, 1] : Fin 3 → ℝ) i * x)
    (fun i => IsPiecewiseAffine.id.const_mul _)
    (fun i x x' h => mul_lt_mul_of_pos_left h (by fin_cases i <;> norm_num))
    fun i y => ⟨y / (![2, 2, 1] : Fin 3 → ℝ) i, mul_div_cancel₀ _ (by fin_cases i <;> norm_num)⟩
  refine ⟨Sc.trans T, fun q => congrArg T (funext (hScq q)), ?_⟩
  have hU : ∀ q, (Sc.trans T) q = T (![2, 2, 1] * q) := fun q => congrArg T (funext (hScq q))
  -- a face goes onto itself
  have face : ∀ q : Fin 3 → ℝ, ∀ i, ((Sc.trans T) q i = 0 ↔ q i = 0) ∧
      ((Sc.trans T) q i = 1 ↔ q i = 1) := fun q i => by
    rw [hU]
    obtain ⟨r, hr⟩ : ∃ r, r = ![2, 2, 1] * q := ⟨_, rfl⟩
    rw [← hr]
    have er0 : r 0 = 2 * q 0 := by simp [hr]
    have er1 : r 1 = 2 * q 1 := by simp [hr]
    have er2 : r 2 = q 2 := by simp [hr]
    fin_cases i
    · have h0 : ha (T r 0, T r 1, T r 2) = α (r 0, r 1, r 2) := (hTq r).1
      constructor
      · show T r 0 = 0 ↔ q 0 = 0
        rw [← (hM.height_mono (T r 1) (T r 2)).injective.eq_iff]
        simp only [h0, hM.height_le _ _ 0 le_rfl, α, innerCoord, er0]
        constructor <;> intro h <;> linarith
      · show T r 0 = 1 ↔ q 0 = 1
        rw [← (hM.height_mono (T r 1) (T r 2)).injective.eq_iff]
        simp only [h0, hM.height_ge _ _ 1 le_rfl, α, innerCoord, er0]
        norm_num
        constructor <;> intro h <;> linarith
    · have h0 := (hTq r).2.1
      constructor
      · show T r 1 = 0 ↔ q 1 = 0
        have e := hB₀ (α (r 0, r 1, r 2)) (r 2) 0 le_rfl
        simp only [add_zero] at e
        rw [h0]
        conv_lhs => rw [← e, (hBm _ _).injective.eq_iff]
        simp [er1]
      · show T r 1 = 1 ↔ q 1 = 1
        have e := hB₁ (α (r 0, r 1, r 2)) (r 2) 2 le_rfl
        norm_num at e
        rw [h0]
        conv_lhs => rw [← e, (hBm _ _).injective.eq_iff]
        norm_num [er1]
    · constructor <;>
      · show T r 2 = _ ↔ _
        rw [(hTq r).2.2]
        simp [er2]
  have himg : ∀ q, (Sc.trans T) q ∈ Icc (0 : Fin 3 → ℝ) 1 ↔ q ∈ Icc (0 : Fin 3 → ℝ) 1 := fun q => by
    have hb : boxWithHoles ![2, 2, 1] [] = Sc '' Icc (0 : Fin 3 → ℝ) 1 := by
      ext r
      constructor
      · intro hr
        refine ⟨Sc.symm r, ?_, Sc.apply_symm_apply r⟩
        have e : ∀ i, r i = (![2, 2, 1] : Fin 3 → ℝ) i * Sc.symm r i := fun i => by
          conv_lhs => rw [← Sc.apply_symm_apply r]
          exact hScq _ i
        constructor <;> intro i <;> have h := hr.1 i <;> rw [e i] at h <;> fin_cases i <;>
          simp at h ⊢ <;> linarith [h.1, h.2]
      · rintro ⟨p, hp, rfl⟩
        refine ⟨fun i => ?_, fun o ho => by simp at ho⟩
        rw [hScq]
        have h0 := hp.1 i
        have h1 := hp.2 i
        fin_cases i <;> simp at h0 h1 ⊢ <;> constructor <;> linarith
    have key : (Sc.trans T) '' Icc (0 : Fin 3 → ℝ) 1 = Icc 0 1 := by
      show (T ∘ Sc) '' _ = _; rw [image_comp, ← hb, hbox']
    conv_lhs => rw [← key]
    exact (Sc.trans T).injective.mem_set_image
  refine IsSphereSymmetry.of_cubeMap (hT.comp hSc) (hSc'.comp hT')
    ⟨fun q hq => (himg q).2 hq, fun q _ i hi => ((face q i).1).2 hi,
      fun q _ i hi => ((face q i).2).2 hi⟩
    ⟨fun q hq => (himg _).1 (by rwa [Homeomorph.apply_symm_apply]),
      fun q _ i hi => ((face _ i).1).1 (by rwa [Homeomorph.apply_symm_apply]),
      fun q _ i hi => ((face _ i).2).1 (by rwa [Homeomorph.apply_symm_apply])⟩ ?_
  rintro ⟨i, cc⟩ q hq q' hq' hl j hj
  rw [hU, hU]
  have e₁ : q' 1 = q 1 := hl 1 (by decide)
  have e₂ : q' 2 = q 2 := hl 2 (by decide)
  obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hj
  fin_cases j
  · show T (![2, 2, 1] * q') 1 = T (![2, 2, 1] * q) 1
    rw [(hTq _).2.1, (hTq _).2.1]
    have hf := hq.2
    simp only [Pi.mul_apply, e₁, e₂]
    fin_cases i
    · cases cc <;> simp at hf
      · rw [hB₀ _ _ _ (by simp [hf]), hB₀ _ _ _ (by simp [hf])]
      · rw [hB₁ _ _ _ (by simp [hf]), hB₁ _ _ _ (by simp [hf])]
    · have hz : q 2 = 0 ∨ q 2 = 1 := by
        cases cc <;> simp at hf
        exacts [.inl hf, .inr hf]
      have key : ∀ u v, Bm (u, v, q 2) = fibreInverse V (v, q 2) := fun u v =>
        hBc v (q 2) _ (fun l _ => by
          simp only [bl]
          rcases hz with hz | hz <;>
            simp only [hz, hζ₀, hζ₁, sub_self, windowSlide_zero]) u
      simp [key]
  · show T (![2, 2, 1] * q') 2 = T (![2, 2, 1] * q) 2
    rw [(hTq _).2.2, (hTq _).2.2]
    simp [e₂]

variable (hglyph : glyph.IsLineOrTurn)

include hglyph in
/-- A movie of the lanes of a crossing is regular. -/
theorem isRegularPicture_crossMovie (X : StepSequence G f f') (Y : StepSequence G g g')
    {ha : ℝ × ℝ × ℝ → ℝ} {E : ℕ → ℝ × ℝ → ℝ} (hM : IsMovie 1 ha E) :
    IsRegularPicture (movieMark 1 (crossCells glyph X Y) crossTime ha E) (Icc 0 1) := by
  -- the times without clamping, which the diagrams do not see
  set τ : ℕ → ℝ × ℝ → ℝ := fun l w => 2 * E l w - 3 / 2 with hτ
  have same : ∀ l x v w, crossCells glyph X Y l ![x, crossTime l v, 0] =
      crossCells glyph X Y l ![x, 2 * v - 3 / 2, w] := fun l x v w => by
    rw [show crossTime l v = max 0 (min 1 (2 * v - 3 / 2)) by
      simp only [crossTime, ramp]; ring_nf]
    unfold crossCells
    split_ifs <;> simp [diagramCell, StepSequence.drawing_clampY]
  have hcont : ∀ l ≤ 1, Continuous (τ l) := fun l hl =>
    ((hM.clock l hl).continuous.const_mul 2).sub continuous_const
  have hmono : ∀ l ≤ 1, ∀ z, StrictMono fun y => τ l (y, z) := fun l hl z y y' h => by
    have : E l (y, z) < E l (y', z) := hM.clock_mono l hl z h
    simp only [hτ]
    linarith
  have hsurj : ∀ l ≤ 1, ∀ z, Function.Surjective fun y => τ l (y, z) := fun l hl z u => by
    obtain ⟨y, hy⟩ := hM.clock_surjective hl z ((u + 3 / 2) / 2)
    exact ⟨y, by simp only at hy; simp only [hτ, hy]; ring⟩
  refine (isRegularPicture_laneMark (T := fun _ => univ) (P := crossCells glyph X Y)
    (a := fun q => ha (q 0, q 1, q 2)) (h := id) (τ := τ)
    (hM.height.continuous.comp (by fun_prop))
    (fun q r e₁ e₂ e => (hM.height_mono (q 1) (q 2)).injective (by simpa [e₁, e₂] using e))
    continuous_id 1 hcont (fun l _ => ?_) (fun _ _ _ _ => mem_univ _) (fun l hl q _ hgap => ?_)
    (fun l hl q _ x _ => ?_) fun l hl q _ _ y e => (hmono l hl (q 2)).injective e).congr
    fun q _ => ?_
  · unfold crossCells
    split_ifs <;> exact StepSequence.isRegularPicture glyph hglyph _
  · obtain rfl : l = 0 := Nat.lt_one_iff.1 hl
    simp only [crossCells, zero_add, one_ne_zero, if_true, if_false, diagramCell,
      Matrix.cons_val_zero, Matrix.cons_val_one, StepSequence.drawing]
    simp only [Nat.cast_zero, mul_zero, zero_add] at hgap
    exact ((Y.drawingAt_outside glyph _ _).1 (by simp; linarith [hgap.1])).trans
      ((X.drawingAt_outside glyph _ _).2 (by simp; linarith [hgap.2])).symm
  · refine ⟨fun w => (fibreInverse (τ l) w, w.2), ?_, ?_, fun w => ?_⟩
    · exact ((continuous_fibreInverse (hcont l hl) (hmono l hl) (hsurj l hl)).prodMk
        continuous_snd).continuousAt
    · exact Prod.ext (fibreInverse_apply (hmono l hl) _ _) rfl
    · exact Prod.ext (apply_fibreInverse (hsurj l hl) _ _) rfl
  · simp only [movieMark, laneMark_succ, laneMark_zero, id, hτ]
    split_ifs <;> exact same _ _ _ _

include hglyph in
/-- The crossing cube is carried to a flat movie with the sphere of the two orders on the
boundary; height and clocks are steady near both ends, where each lane has done the share of
its steps that the diagram has done, and the height is steady beyond the middle axis. -/
theorem exists_crossingMovie (X : StepSequence G f f') (Y : StepSequence G g g') :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 16 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ (ha : ℝ × ℝ × ℝ → ℝ) (E : ℕ → ℝ × ℝ → ℝ) (T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)),
      IsMovie 1 ha E ∧
      IsRegularPicture (movieMark 1 (crossCells glyph X Y) crossTime ha E) (Icc 0 1) ∧
      IsFlat δ (movieMark 1 (crossCells glyph X Y) crossTime ha E) ∧
      EqOn (movieMark 1 (crossCells glyph X Y) crossTime ha E)
        (sphereMark glyph ((X.box (.nil (f := g))).comp (StepSequence.box (.nil (f := f')) Y))
          ((StepSequence.box (.nil (f := f)) Y).comp (X.box (.nil (f := g'))))) cubeBoundary ∧
      (∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ y z, (∀ x, ha (x, y, z) =
          ha (x, y, max ε (min (1 - ε) z))) ∧ ∀ l, E l (y, z) = E l (y, max ε (min (1 - ε) z))) ∧
      (∀ e : Bool, ∀ y, let m := X.gens.length; let n := Y.gens.length
        stepShare m ((1 - crossTime 1 (E 1 (y, if e then 1 else 0))) * m) =
            stepShare m ((1 - y) * (m + n) - if e then (n : ℝ) else 0) ∧
          stepShare n ((1 - crossTime 0 (E 0 (y, if e then 1 else 0))) * n) =
            stepShare n ((1 - y) * (m + n) - if e then 0 else (m : ℝ))) ∧
      (∀ x y z z', y ≤ 0 ∨ 1 ≤ y → ha (x, y, z) = ha (x, y, z')) ∧
      KeepsMarks T (boxWithHoles ![2, 2, 1] []) (crossingMark glyph X Y)
        (movieMark 1 (crossCells glyph X Y) crossTime ha E) ∧
      T '' boxWithHoles ![2, 2, 1] [] = Icc 0 1 ∧
      ∃ U : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), (∀ q, U q = T (![2, 2, 1] * q)) ∧
        IsSphereSymmetry U U.symm := by
  obtain ⟨B, hlo, hhi, hc₁, hw₁, hc₂, hw₂, hmid⟩ := exists_blockBands
  obtain ⟨V₀, S₀, V01, V02, V03, V04, S01, S02, S03, S04, S05, S06, sh₀, e₀⟩ :=
    StepSequence.exists_crossingDiagram glyph hlo hhi hc₁ hw₁ hc₂ hw₂ hmid X Y false
  obtain ⟨V₁, S₁, V11, V12, V13, V14, S11, S12, S13, S14, S15, S16, sh₁, e₁⟩ :=
    StepSequence.exists_crossingDiagram glyph hlo hhi hc₁ hw₁ hc₂ hw₂ hmid X Y true
  -- the margins
  have hsmall : ∀ {S : ℝ × ℝ → ℝ}, IsPiecewiseAffine S → (∀ v, ∀ x ≤ 0, S (x, v) = x - 1 / 2) →
      (∀ v x, 1 ≤ x → S (x, v) = x + 5 / 2) →
      ∃ η > 0, ∀ v ∈ Icc (0 : ℝ) 2, (∀ x ∈ Icc (0 : ℝ) η, S (x, v) ≤ 0) ∧
        ∀ x ∈ Icc (1 - η) 1, 3 ≤ S (x, v) := by
    intro S hS h0 h1
    obtain ⟨η, hη, hη'⟩ := exists_pos_forall_le (isCompact_Icc (a := (0 : ℝ)) (b := 2))
      hS.continuous fun v _ => by rw [h0 v 0 le_rfl]; norm_num
    obtain ⟨ε, hε, hε'⟩ := exists_pos_forall_le (isCompact_Icc (a := (0 : ℝ)) (b := 2))
      (S := fun z => 3 - S (1 - z.1, z.2))
      (continuous_const.sub (hS.continuous.comp (by fun_prop))) fun v _ => by
        rw [sub_zero, h1 v 1 le_rfl]; norm_num
    refine ⟨min η ε, lt_min hη hε, fun v hv => ⟨fun x hx =>
      hη' x ⟨hx.1, hx.2.trans (min_le_left _ _)⟩ v hv, fun x hx => ?_⟩⟩
    have := hε' (1 - x) ⟨by linarith [hx.2], by linarith [hx.1, min_le_right η ε]⟩ v hv
    simpa using this
  obtain ⟨η₀, hη₀, hS₀⟩ := hsmall S01 S03 S04
  obtain ⟨η₁, hη₁, hS₁⟩ := hsmall S11 S13 S14
  obtain ⟨ξ, hξ, hVξ⟩ : ∃ ξ > 0, ∀ y ≤ ξ, (V₀ y ≤ 1 / 4 ∧ V₁ y ≤ 1 / 4) ∧
      7 / 4 ≤ V₀ (1 - y) ∧ 7 / 4 ≤ V₁ (1 - y) := by
    have h4 : ∀ᶠ y in 𝓝 (0 : ℝ), (V₀ y < 1 / 4 ∧ V₁ y < 1 / 4) ∧
        7 / 4 < V₀ (1 - y) ∧ 7 / 4 < V₁ (1 - y) := by
      refine ((V01.continuous.continuousAt.eventually_lt continuousAt_const ?_).and
        (V11.continuous.continuousAt.eventually_lt continuousAt_const ?_)).and
        ((continuousAt_const.eventually_lt ((V01.continuous.comp (by fun_prop :
          Continuous fun y : ℝ => 1 - y)).continuousAt) ?_).and
        (continuousAt_const.eventually_lt ((V11.continuous.comp (by fun_prop :
          Continuous fun y : ℝ => 1 - y)).continuousAt) ?_))
      · rw [V03 0 le_rfl]; norm_num
      · rw [V13 0 le_rfl]; norm_num
      · simp only [Function.comp_apply, sub_zero, V04 1 le_rfl]; norm_num
      · simp only [sub_zero, V14 1 le_rfl]; norm_num
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h4
    refine ⟨ε / 2, half_pos hε, fun y hy => ?_⟩
    obtain ⟨⟨a₁, a₂⟩, a₃, a₄⟩ :=
      h (y := ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
    exact ⟨⟨(V02.monotone hy).trans a₁.le, (V12.monotone hy).trans a₂.le⟩,
      a₃.le.trans (V02.monotone (by linarith)), a₄.le.trans (V12.monotone (by linarith))⟩
  refine ⟨min (1 / 16) (min (min η₀ η₁) ξ / 2), lt_min (by norm_num)
    (half_pos (lt_min (lt_min hη₀ hη₁) hξ)), min_le_left _ _, fun δ h0 hδ => ?_⟩
  have hδ₁ : δ ≤ 1 / 16 := hδ.trans (min_le_left _ _)
  have h2 : 2 * δ ≤ min (min η₀ η₁) ξ := by linarith [hδ.trans (min_le_right _ _)]
  simp only [le_min_iff] at h2
  obtain ⟨⟨h2₀, h2₁⟩, h2ξ⟩ := h2
  set ζ : ℝ → ℝ := ramp (2 * δ) (1 - 2 * δ) with hζdef
  have hlt : 2 * δ < 1 - 2 * δ := by linarith
  have hζ : ∀ z, ζ z ∈ Icc (0 : ℝ) 1 := ramp_mem _ _
  have hζ₀ : ζ 0 = 0 := ramp_of_le hlt (by linarith)
  have hζ₁ : ζ 1 = 1 := ramp_of_ge hlt (by linarith)
  have hζpa : IsPiecewiseAffine fun w : ℝ × ℝ => ζ w.2 :=
    (isPiecewiseAffine_ramp _ _).comp IsPiecewiseAffine.snd
  -- the window map, the height and the clocks
  set V : ℝ × ℝ → ℝ := fun w => blend 2 (ζ w.2) (V₀ w.1) (V₁ w.1) with hVdef
  have hVgap : ∀ y, |V₀ y - V₁ y| ≤ 2 := fun y => by
    simpa using abs_sub_le_of_bounds (lo := 0) (hi := 2) zero_le_two V02.monotone V12.monotone
      (fun y hy => by rw [V03 y hy, add_zero]) (fun y hy => by rw [V13 y hy, add_zero])
      (fun y hy => by rw [V04 y hy]; ring) (fun y hy => by rw [V14 y hy]; ring) y
  have hVpa : IsPiecewiseAffine V := IsPiecewiseAffine.blend 2 hζpa
    (V01.comp IsPiecewiseAffine.fst) (V11.comp IsPiecewiseAffine.fst)
  have hVm : ∀ z, StrictMono fun y => V (y, z) := fun z =>
    blend_strictMono (f := V₀) (g := V₁) 2 (ζ z) V02 V12
  have hVle : ∀ z, ∀ y ≤ 0, V (y, z) = y := fun z y hy => by
    simp [hVdef, V03 y hy, V13 y hy, blend_self]
  have hVge : ∀ z y, 1 ≤ y → V (y, z) = y + 1 := fun z y hy => by
    simp [hVdef, V04 y hy, V14 y hy, blend_self]
  have hVs : ∀ z, Function.Surjective fun y => V (y, z) := fun z w =>
    mem_range_of_exists_le_of_exists_ge (hVpa.continuous.comp (by fun_prop))
      ⟨min 0 w, (hVle z _ (min_le_left _ _)).trans_le (min_le_right _ _)⟩
      ⟨max 1 (w - 1), le_of_le_of_eq (by linarith [le_max_right 1 (w - 1)])
        (hVge z _ (le_max_left _ _)).symm⟩
  set ha : ℝ × ℝ × ℝ → ℝ := fun p =>
    blend 4 (ζ p.2.2) (S₀ (p.1, V₀ p.2.1)) (S₁ (p.1, V₁ p.2.1)) with hadef
  set E : ℕ → ℝ × ℝ → ℝ := fun l w => windowSlide 2 (1 / 2 - crossPos l (ζ w.2)) (V w) with hEdef
  have hagap : ∀ x v v', |S₀ (x, v) - S₁ (x, v')| ≤ 4 := fun x v v' => by
    have := abs_sub_le_of_bounds (lo := -1 / 2) (hi := 7 / 2) (by norm_num) (S02 v).monotone
      (S12 v').monotone (fun x hx => by rw [S03 v x hx]; ring)
      (fun x hx => by rw [S13 v' x hx]; ring) (fun x hx => by rw [S04 v x hx]; ring)
      (fun x hx => by rw [S14 v' x hx]; ring) x
    norm_num at this ⊢
    exact this
  have hM : IsMovie 1 ha E := by
    refine ⟨⟨IsPiecewiseAffine.blend 4
      (hζpa.comp IsPiecewiseAffine.snd)
      (S01.comp (IsPiecewiseAffine.fst.prodMk (V01.comp (IsPiecewiseAffine.fst.comp
        IsPiecewiseAffine.snd))))
      (S11.comp (IsPiecewiseAffine.fst.prodMk (V11.comp (IsPiecewiseAffine.fst.comp
        IsPiecewiseAffine.snd)))),
      fun y z => blend_strictMono (f := fun x => S₀ (x, V₀ y)) (g := fun x => S₁ (x, V₁ y)) 4 (ζ z)
        (S02 _) (S12 _),
      fun y z x hx => by simp only [hadef, S03 _ x hx, S13 _ x hx, blend_self],
      fun y z x hx => by
        simp only [hadef, S04 _ x hx, S14 _ x hx, blend_self]; norm_num⟩,
      fun l _ => ?_, fun l _ z _ _ hy => strictMono_windowSlide _ _ (hVm z hy),
      fun l _ z y hy => ?_, fun l _ z y hy => ?_⟩
    · refine (isPiecewiseAffine_windowSlide 2).comp
        (((IsPiecewiseAffine.const (1 / 2 : ℝ)).sub ?_).prodMk hVpa)
      unfold crossPos
      by_cases hl : l = 0 <;> simp only [hl, if_true, if_false]
      exacts [hζpa, (IsPiecewiseAffine.const 1).sub hζpa]
    · simp only [hEdef, hVle z y hy, windowSlide_of_nonpos _ _ hy]
    · simp only [hEdef, hVge z y hy]
      exact windowSlide_of_ge _ _ (by linarith)
  have htime : ∀ l y z, crossTime l (E l (y, z)) =
      max 0 (min 1 (innerCoord (V (y, z) - crossPos l (ζ z)))) := fun l y z =>
    crossTime_windowSlide (crossPos_mem l (hζ z)) l _
  set ν := movieMark 1 (crossCells glyph X Y) crossTime ha E with hνdef
  have hν : ∀ q, ν q = if 3 / 2 ≤ ha (q 0, q 1, q 2) then
      X.drawing glyph (ha (q 0, q 1, q 2) - 2) (innerCoord (V (q 1, q 2) - (1 - ζ (q 2))))
      else Y.drawing glyph (ha (q 0, q 1, q 2)) (innerCoord (V (q 1, q 2) - ζ (q 2))) := fun q => by
    simp only [hνdef, movieMark, laneMark_succ, laneMark_zero, crossCells, Nat.cast_zero, mul_zero,
      zero_add, one_ne_zero, if_true, if_false, diagramCell, Matrix.cons_val_zero,
      Matrix.cons_val_one, htime, StepSequence.drawing_clampY, crossPos]
  -- near the two ends of the first axis
  have hout : ∀ q ∈ Icc (0 : Fin 3 → ℝ) 1, (q 0 ≤ 2 * δ → ν q = .bulk c) ∧
      (1 - 2 * δ ≤ q 0 → ν q = .bulk a) := fun q hq => by
    have hv : ∀ {W : ℝ → ℝ}, StrictMono W → (∀ y ≤ 0, W y = y) → (∀ y, 1 ≤ y → W y = y + 1) →
        W (q 1) ∈ Icc (0 : ℝ) 2 := fun {W} hW h0 h1 =>
      ⟨(h0 0 le_rfl).symm.trans_le (hW.monotone (hq.1 1)),
        (hW.monotone (hq.2 1)).trans_eq ((h1 1 le_rfl).trans (by norm_num))⟩
    constructor <;> intro hx
    · have : ha (q 0, q 1, q 2) ≤ 0 :=
        (blend_mem_Icc (l := min (S₀ (q 0, V₀ (q 1))) (S₁ (q 0, V₁ (q 1)))) (u := 0)
          ⟨min_le_left _ _, (hS₀ _ (hv V02 V03 V04)).1 _ ⟨hq.1 0, hx.trans h2₀⟩⟩
          ⟨min_le_right _ _, (hS₁ _ (hv V12 V13 V14)).1 _ ⟨hq.1 0, hx.trans h2₁⟩⟩).2
      rw [hν, if_neg (by linarith)]
      exact (Y.drawingAt_outside glyph _ _).2 this
    · have : 3 ≤ ha (q 0, q 1, q 2) :=
        (blend_mem_Icc (l := 3) (u := max (S₀ (q 0, V₀ (q 1))) (S₁ (q 0, V₁ (q 1))))
          ⟨(hS₀ _ (hv V02 V03 V04)).2 _ ⟨by linarith, hq.2 0⟩, le_max_left _ _⟩
          ⟨(hS₁ _ (hv V12 V13 V14)).2 _ ⟨by linarith, hq.2 0⟩, le_max_right _ _⟩).1
      rw [hν, if_pos (by linarith)]
      exact (X.drawingAt_outside glyph _ _).1 (by linarith)
  -- near the two ends of the middle axis
  have hside : ∀ q, (q 1 ≤ 2 * δ → ν q = (f'.comp g').drawing (q 0)) ∧
      (1 - 2 * δ ≤ q 1 → ν q = (f.comp g).drawing (q 0)) := fun q => by
    constructor <;> intro hy
    · obtain ⟨⟨h₀, h₁⟩, -⟩ := hVξ (q 1) (hy.trans h2ξ)
      have hV4 : V (q 1, q 2) ≤ 1 / 4 :=
        (blend_mem_Icc (l := min (V₀ (q 1)) (V₁ (q 1))) (u := 1 / 4) ⟨min_le_left _ _, h₀⟩
          ⟨min_le_right _ _, h₁⟩).2
      rw [hν, SurfaceWord.drawing_comp B.pos₁ B.pos₂ B.le_mid B.mid_le f' g' (B.isSplit _ _)]
      simp only [hadef, S05 _ h₀, S15 _ h₁, blend_self, hmid, hc₁, hw₁, hc₂, hw₂, div_one, sub_zero]
      have := hζ (q 2)
      rw [X.drawing_of_nonpos glyph (by simp only [innerCoord]; linarith [this.1, this.2]),
        Y.drawing_of_nonpos glyph (by simp only [innerCoord]; linarith [this.1, this.2])]
    · obtain ⟨-, h₀, h₁⟩ := hVξ (1 - q 1) (by linarith)
      simp only [sub_sub_cancel] at h₀ h₁
      have hV4 : 7 / 4 ≤ V (q 1, q 2) :=
        (blend_mem_Icc (l := 7 / 4) (u := max (V₀ (q 1)) (V₁ (q 1))) ⟨h₀, le_max_left _ _⟩
          ⟨h₁, le_max_right _ _⟩).1
      rw [hν, SurfaceWord.drawing_comp B.pos₁ B.pos₂ B.le_mid B.mid_le f g (B.isSplit _ _)]
      simp only [hadef, S06 _ h₀, S16 _ h₁, blend_self, hmid, hc₁, hw₁, hc₂, hw₂, div_one, sub_zero]
      have := hζ (q 2)
      rw [X.drawing_of_one_le glyph (by simp only [innerCoord]; linarith [this.1, this.2]),
        Y.drawing_of_one_le glyph (by simp only [innerCoord]; linarith [this.1, this.2])]
  -- the ends
  have hend : ∀ q : Fin 3 → ℝ,
      (q 2 = 0 → ν q = ((X.box (.nil (f := g))).comp
        (StepSequence.box (.nil (f := f')) Y)).drawing glyph (q 0) (q 1)) ∧
      (q 2 = 1 → ν q = ((StepSequence.box (.nil (f := f)) Y).comp
        (X.box (.nil (f := g')))).drawing glyph (q 0) (q 1)) := fun q => by
    constructor <;> intro hz
    · have h := e₀ (q 0) (q 1) 0
      simp only [Bool.false_eq_true, if_false] at h
      rw [h, hν]
      simp only [hadef, hVdef, hz, hζ₀, blend_zero (hagap _ _ _), blend_zero (hVgap _),
        laneMark_succ, laneMark_zero, Nat.cast_zero, mul_zero, zero_add, one_ne_zero, if_true,
        if_false, diagramCell, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    · have h := e₁ (q 0) (q 1) 0
      simp only [if_true] at h
      rw [h, hν]
      simp only [hadef, hVdef, hz, hζ₁, blend_one, laneMark_succ, laneMark_zero, Nat.cast_zero,
        mul_zero, zero_add, one_ne_zero, if_true, if_false, diagramCell, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_self, sub_zero]
  obtain ⟨T, hT⟩ := exists_crossingBoxMap glyph X Y hM hVpa hVm hVle hVge hVs hζpa hζ hζ₀ hζ₁
    fun _ _ _ => rfl
  refine ⟨ha, E, T, hM, isRegularPicture_crossMovie glyph hglyph X Y hM, ?_, ?_, ?_, ?_, ?_, hT⟩
  · -- flat
    rw [← hνdef]
    intro q hq
    have hq' : q ∈ Icc (0 : Fin 3 → ℝ) 1 := ⟨fun i => (hq i).1, fun i => (hq i).2⟩
    have hp : flatPoint δ q ∈ Icc (0 : Fin 3 → ℝ) 1 :=
      ⟨fun i => le_max_of_le_left (show (0 : ℝ) ≤ 2 * δ by linarith),
        fun i => max_le (show 2 * δ ≤ (1 : ℝ) by linarith)
        ((min_le_left _ _).trans (show 1 - 2 * δ ≤ (1 : ℝ) by linarith))⟩
    have hc : ∀ i, (q i ≤ 2 * δ → flatPoint δ q i = 2 * δ) ∧
        (1 - 2 * δ ≤ q i → flatPoint δ q i = 1 - 2 * δ) ∧
        (2 * δ ≤ q i → q i ≤ 1 - 2 * δ → flatPoint δ q i = q i) := fun i => by
      simp only [flatPoint]
      refine ⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩
      · rw [min_eq_right (by linarith), max_eq_left h]
      · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      · rw [min_eq_right h', max_eq_right h]
    by_cases hx : q 0 ≤ 2 * δ
    · rw [(hout q hq').1 hx, (hout _ hp).1 ((hc 0).1 hx).le]
    by_cases hx' : 1 - 2 * δ ≤ q 0
    · rw [(hout q hq').2 hx', (hout _ hp).2 ((hc 0).2.1 hx').ge]
    have ex : flatPoint δ q 0 = q 0 := (hc 0).2.2 (le_of_not_ge hx) (le_of_not_ge hx')
    by_cases hy : q 1 ≤ 2 * δ
    · rw [(hside q).1 hy, (hside _).1 ((hc 1).1 hy).le, ex]
    by_cases hy' : 1 - 2 * δ ≤ q 1
    · rw [(hside q).2 hy', (hside _).2 ((hc 1).2.1 hy').ge, ex]
    have ey : flatPoint δ q 1 = q 1 := (hc 1).2.2 (le_of_not_ge hy) (le_of_not_ge hy')
    have ez : ζ (flatPoint δ q 2) = ζ (q 2) := by
      rcases le_total (q 2) (2 * δ) with h | h
      · rw [(hc 2).1 h, hζdef, ramp_of_le hlt h, ramp_of_le hlt le_rfl]
      rcases le_total (1 - 2 * δ) (q 2) with h' | h'
      · rw [(hc 2).2.1 h', hζdef, ramp_of_ge hlt h', ramp_of_ge hlt le_rfl]
      · rw [(hc 2).2.2 h h']
    simp only [hν, hadef, hVdef, ex, ey, ez]
  · -- the boundary
    rw [← hνdef]
    intro q hq
    have hq' : q ∈ Icc (0 : Fin 3 → ℝ) 1 := ⟨fun i => (hq.1 i).1, fun i => (hq.1 i).2⟩
    rw [← cubeClamp_of_mem hq']
    obtain ⟨i, hi⟩ := hq.2
    fin_cases i <;> rcases hi with hi | hi <;> simp at hi
    · rw [sphereMark_behind glyph _ _ hi.le, cubeClamp_of_mem hq', (hout q hq').1 (by linarith)]
    · rw [sphereMark_front glyph _ _ hi.ge, cubeClamp_of_mem hq', (hout q hq').2 (by linarith)]
    · rw [sphereMark_low glyph _ _ hi.le, cubeClamp_of_mem hq', (hside q).1 (by linarith)]
    · rw [sphereMark_high glyph _ _ hi.ge, cubeClamp_of_mem hq', (hside q).2 (by linarith)]
    · rw [sphereMark_below glyph _ _ hi.le, cubeClamp_of_mem hq', (hend q).1 hi]
    · rw [sphereMark_above glyph _ _ hi.ge, cubeClamp_of_mem hq', (hend q).2 hi]
  · -- steady near the ends
    refine ⟨2 * δ, by linarith, by linarith, fun y z => ?_⟩
    have e : ζ (max (2 * δ) (min (1 - 2 * δ) z)) = ζ z := by
      rcases le_total z (2 * δ) with h | h
      · rw [max_eq_left ((min_le_right _ _).trans h), hζdef, ramp_of_le hlt le_rfl,
          ramp_of_le hlt h]
      rcases le_total (1 - 2 * δ) z with h' | h'
      · rw [min_eq_left h', max_eq_right hlt.le, hζdef, ramp_of_ge hlt le_rfl, ramp_of_ge hlt h']
      · rw [min_eq_right h', max_eq_right h]
    exact ⟨fun x => by simp only [hadef, e], fun l => by simp only [hEdef, hVdef, e]⟩
  · -- the shares at the ends
    intro e y m n
    cases e
    · simp only [Bool.false_eq_true, if_false]
      rw [htime 1, htime 0, stepShare_clamp, stepShare_clamp]
      simp only [hVdef, hζ₀, blend_zero (hVgap _), crossPos, one_ne_zero, if_true, if_false,
        sub_zero]
      simpa using sh₀ y
    · simp only [if_true]
      rw [htime 1, htime 0, stepShare_clamp, stepShare_clamp]
      simp only [hVdef, hζ₁, blend_one, crossPos, one_ne_zero, if_true, if_false, sub_self,
        sub_zero]
      simpa using sh₁ y
  · -- steady beyond the middle axis
    rintro x y z z' (hy | hy)
    · simp only [hadef, V03 y hy, V13 y hy, S05 y (by linarith), S15 y (by linarith), blend_self]
    · simp only [hadef, V04 y hy, V14 y hy, S06 (y + 1) (by linarith), S16 (y + 1) (by linarith),
        blend_self]

end DefectTQFT

end
