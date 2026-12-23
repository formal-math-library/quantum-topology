import Canon.Lemmas.DefectTQFT.Gray.Crossing.CubeFrame
import Canon.Lemmas.DefectTQFT.Gray.Crossing.Laws
import Canon.Lemmas.DefectTQFT.Gray.Crossing.StripHeight
import Canon.Lemmas.DefectTQFT.Gray.Lanes.IdBall

/-!
# A strip on the right of a lane ball

A product strip on the right of a ball of two lanes is a ball of two lanes, the back one
whiskered, with the same shares.

## Main results

* `DefectTQFT.Presentation.IsLaneBall.rightStrip`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

/-- Clamping to a smaller interval twice is clamping once. -/
theorem clampLevel_idem {ε : ℝ} (hε : ε ≤ 1 / 2) (z : ℝ) :
    max ε (min (1 - ε) (max ε (min (1 - ε) z))) = max ε (min (1 - ε) z) := by
  grind

/-- A level clamped within `2 δ` of the ends keeps its flat point. -/
theorem flatPoint_clampLevel {δ ε z : ℝ} (hε : ε ≤ 2 * δ) (hδ : δ ≤ 1 / 4) :
    max (2 * δ) (min (1 - 2 * δ) z) = max (2 * δ) (min (1 - 2 * δ) (max ε (min (1 - ε) z))) := by
  grind

/-- The stretched clamped levels of the two ends are near them. -/
theorem stretched_level_ends {t ε ε₀ : ℝ} (ht : t ≤ 1 / 4) (hε : 0 ≤ ε) (hεε : ε ≤ ε₀)
    (hε₀ : ε₀ ≤ 1 / 2) :
    max ε₀ (min (1 - ε₀) (max 0 (min 1 (stretchCoord t (max ε (min (1 - ε) 0)))))) =
        max ε₀ (min (1 - ε₀) 0) ∧
      max ε₀ (min (1 - ε₀) (max 0 (min 1 (stretchCoord t (max ε (min (1 - ε) 1)))))) =
        max ε₀ (min (1 - ε₀) 1) := by
  have lo : max ε (min (1 - ε) (0 : ℝ)) = ε := max_eq_left ((min_le_right _ _).trans hε)
  have hi : max ε (min (1 - ε) (1 : ℝ)) = 1 - ε := by
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  have h₁ : stretchCoord t ε ≤ ε := by
    simp only [stretchCoord]
    exact min_le_iff.2 (.inr (max_le le_rfl (by linarith)))
  have h₂ : 1 - ε ≤ stretchCoord t (1 - ε) := by
    simp only [stretchCoord]
    exact le_min (by linarith) (le_max_left _ _)
  have h₀ : 0 ≤ ε₀ := hε.trans hεε
  rw [lo, hi]
  constructor
  · rw [max_eq_left (a := ε₀) ((min_le_right _ _).trans (max_le h₀
      ((min_le_right _ _).trans (h₁.trans hεε)))),
      max_eq_left (a := ε₀) ((min_le_right _ _).trans h₀)]
  · rw [min_eq_left (a := 1 - ε₀) (le_max_of_le_right (le_min (by linarith) (by linarith))),
      min_eq_left (a := 1 - ε₀) (by linarith)]

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c d : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
  {X : StepSequence G f f'} {Y : StepSequence G g g'}

/-- Two lanes read at `J (R q)` and times `v`, in front of straight surfaces at the height `R`,
are a movie of two lanes, the back one whiskered. -/
theorem exists_bandFrame_right (k : SurfaceWord A.data c d) {h : ℝ × ℝ × ℝ → ℝ}
    {σ : ℕ → ℝ × ℝ → ℝ} (hh : IsLaneFrame X Y h σ) {R : ℝ × ℝ × ℝ → ℝ} {J v ζ : ℝ → ℝ}
    {ε x₀ : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (pR : IsPiecewiseAffine R)
    (mR : ∀ w, StrictMono fun x => R (x, w)) (R0 : ∀ w, R (0, w) < -(1 / 2))
    (R1 : ∀ w, 7 / 2 ≤ R (1, w))
    (Rz : ∀ x y z, R (x, y, z) = R (x, y, max ε (min (1 - ε) z)))
    (pJ : IsPiecewiseAffine J) (mJ : StrictMono J) (J0 : J (3 / 2) = x₀) (hx₀ : x₀ < 0)
    (J1 : ∀ r, 7 / 2 ≤ r → 1 ≤ J r) (pv : IsPiecewiseAffine v) (mv : StrictMono v)
    (v0 : v 0 ≤ 0) (v1 : 1 ≤ v 1) (pζ : IsPiecewiseAffine ζ)
    (ζz : ∀ z, ζ z = ζ (max ε (min (1 - ε) z))) :
    ∃ (h' : ℝ × ℝ × ℝ → ℝ) (σ' : ℕ → ℝ × ℝ → ℝ),
      IsLaneFrame X (Y.box (.nil (f := k))) h' σ' ∧
      (∀ q ∈ Icc (0 : Fin 3 → ℝ) 1, laneMovie glyph X (Y.box (.nil (f := k))) h' σ' q =
        if 3 / 2 ≤ R (q 0, q 1, q 2) then
          (if 3 / 2 ≤ h (J (R (q 0, q 1, q 2)), max 0 (min 1 (v (q 1))), ζ (q 2))
          then X.drawingAt glyph (σ 1 (v (q 1), ζ (q 2)))
            (h (J (R (q 0, q 1, q 2)), max 0 (min 1 (v (q 1))), ζ (q 2)) - 2)
          else Y.drawingAt glyph (σ 0 (v (q 1), ζ (q 2)))
            (h (J (R (q 0, q 1, q 2)), max 0 (min 1 (v (q 1))), ζ (q 2))))
        else k.drawing (R (q 0, q 1, q 2))) ∧
      ∀ l ≤ 1, ∀ y, ∀ e : Bool,
        stepShare (laneLength X Y l) (σ' l (y, if e then 1 else 0)) =
          stepShare (laneLength X Y l)
            (σ l (v (max 0 (min 1 y)), ζ (if e then 1 else 0))) := by
  obtain ⟨B', hlo, hhi, hb₁, hw₁, hb₂, hw₂, hbm⟩ := exists_blockBands
  obtain ⟨S₀, s1, s2, s3, s4, -, -, -, sd⟩ := StepSequence.exists_whiskerRight_straightening glyph
    B'.lo_le B'.le_mid B'.mid_le B'.le_hi B'.pos₁ B'.pos₂ k (fun n => B'.isSplit n _) Y
  rw [hlo] at s3
  rw [hhi] at s4
  have s3' : ∀ τ, ∀ x ≤ 0, S₀ (x, τ) = x - 1 / 2 := fun τ x hx => by rw [s3 τ x hx]; ring
  have s4' : ∀ τ x, 1 ≤ x → S₀ (x, τ) = x + 5 / 2 := fun τ x hx => by rw [s4 τ x hx]; ring
  set τ : ℕ → ℝ × ℝ → ℝ := fun l w => σ l (v w.1, ζ w.2) with hτdef
  have pτ : ∀ l ≤ 1, IsPiecewiseAffine (τ l) := fun l hl => (hh.time l hl).comp
    ((pv.comp IsPiecewiseAffine.fst).prodMk (pζ.comp IsPiecewiseAffine.snd))
  have pc : IsPiecewiseAffine fun y : ℝ => max 0 (min 1 y) := (IsPiecewiseAffine.const 0).max
    ((IsPiecewiseAffine.const (1 : ℝ)).min IsPiecewiseAffine.id)
  obtain ⟨H, pH, mH, H0, H1, Heq, hband⟩ := exists_bandHeight_right pR mR R0 R1
    (G := fun x w => h (x, max 0 (min 1 (v w.1)), ζ w.2)) pJ mJ J0 hx₀ J1
    (hh.height.comp (IsPiecewiseAffine.fst.prodMk
      ((pc.comp (pv.comp (IsPiecewiseAffine.fst.comp IsPiecewiseAffine.snd))).prodMk
        (pζ.comp (IsPiecewiseAffine.snd.comp IsPiecewiseAffine.snd)))))
    (fun w => hh.height_mono _ _) (fun w => hh.height_le _ _)
    (fun w x hx => (hh.height_ge _ _ x hx).trans (by norm_num)) s1 s2 s3' s4' (pτ 0 zero_le_one)
  have ll : ∀ l, laneLength X (Y.box (.nil (f := k))) l = laneLength X Y l := fun l => by
    have := StepSequence.length_gens_box_nil Y k
    simp only [laneLength, this]
  obtain ⟨h', σ', hF, hmark, hshare⟩ := exists_laneFrame_of_cube glyph (X := X)
    (Y := Y.box (.nil (f := k))) pH (fun y _ z _ => (mH (y, z)).strictMonoOn _)
    (fun y _ z _ => H0 (y, z)) (fun y _ z _ => H1 (y, z)) pτ
    (fun l hl z _ => (show StrictAnti fun y => τ l (y, z) from
      fun y y' e => hh.time_anti l hl (ζ z) (mv e)).strictAntiOn _)
    (fun l hl z _ => by
      rw [ll]; exact (hh.time_zero l hl _).trans ((hh.time_anti l hl _).antitone v0))
    (fun l hl z _ => ((hh.time_anti l hl _).antitone v1).trans (hh.time_one l hl _))
    ⟨ε, hε, hε2, fun y _ z _ => ⟨fun x _ => Heq x _ _ (Rz x y z)
      (fun s => by simp only [← ζz z]) (by simp only [hτdef, ← ζz z]),
      fun l _ => by simp only [hτdef, ← ζz z]⟩⟩
  refine ⟨h', σ', hF, fun q hq => ?_, fun l hl y e => ?_⟩
  · obtain ⟨Z, x, hlow, hhigh, hx, hH⟩ := hband (q 0) (q 1, q 2)
    rw [hmark q hq, hH]
    refine ((threeBands_right glyph (X := X) (Y := Y) (k := k)
      (S := fun x => S₀ (x, τ 0 (q 1, q 2))) (t₁ := τ 1 (q 1, q 2)) (s2 _) (s4' _)
      (fun x => ?_) hlow hhigh hx).symm.trans rfl)
    refine (sd _ x).trans ?_
    rw [hbm, hb₁, hw₁, hb₂, hw₂, sub_zero, div_one, div_one]
  · have := hshare l hl y e
    rwa [ll] at this

/-- The height of a strip of two charts, stretched, at the level `ζ`. -/
theorem exists_stripHeight {t : ℝ} (ht0 : 0 < t) (ht8 : t ≤ 1 / 8) {e e' : D.Label 3}
    {j j' : SurfaceWord A.data a e} {l l' : SurfaceWord A.data e e'} {B : Bands}
    {U W : StepSequence G j j'} {K K' : StepSequence G l l'} {V : ℝ → ℝ} {S S' : ℝ × ℝ → ℝ}
    (hS : IsBoxChart glyph B U K V S) (hS' : IsBoxChart glyph B W K' V S') {ζ : ℝ → ℝ}
    (pζ : IsPiecewiseAffine ζ) :
    IsPiecewiseAffine (fun w : ℝ × ℝ × ℝ => laneStretch t (blend 4 (ζ w.2.2)
        (S (stretchCoord t w.1, V (stretchCoord t w.2.1)))
        (S' (stretchCoord t w.1, V (stretchCoord t w.2.1))))) ∧
      (∀ w : ℝ × ℝ, StrictMono fun x => laneStretch t (blend 4 (ζ w.2)
        (S (stretchCoord t x, V (stretchCoord t w.1)))
        (S' (stretchCoord t x, V (stretchCoord t w.1))))) ∧
      (∀ w : ℝ × ℝ, laneStretch t (blend 4 (ζ w.2)
        (S (stretchCoord t 0, V (stretchCoord t w.1)))
        (S' (stretchCoord t 0, V (stretchCoord t w.1)))) < -(1 / 2)) ∧
      ∀ w : ℝ × ℝ, 7 / 2 ≤ laneStretch t (blend 4 (ζ w.2)
        (S (stretchCoord t 1, V (stretchCoord t w.1)))
        (S' (stretchCoord t 1, V (stretchCoord t w.1)))) := by
  have pst := isPiecewiseAffine_stretchCoord t
  refine ⟨?_, fun w x x' e => strictMono_laneStretch t (blend_lt_blend
    (hS.mono_height _ (strictMono_stretchCoord t e))
    (hS'.mono_height _ (strictMono_stretchCoord t e))), fun w => ?_, fun w => ?_⟩
  · have pp := (pst.comp (IsPiecewiseAffine.fst (E := ℝ) (F := ℝ × ℝ))).prodMk
      (hS.pa_middle.comp (pst.comp (IsPiecewiseAffine.fst.comp IsPiecewiseAffine.snd)))
    exact (isPiecewiseAffine_laneStretch t).comp (IsPiecewiseAffine.blend 4
      (pζ.comp (IsPiecewiseAffine.snd.comp IsPiecewiseAffine.snd))
      (hS.pa_height.comp pp) (hS'.pa_height.comp pp))
  · rw [stretchCoord_zero ht0.le (by linarith), hS.height_of_le _ _ (by linarith),
      hS'.height_of_le _ _ (by linarith), blend_self]
    linarith [(laneStretch_of_outside ht0.le ht8 (x := -(2 * t) - 1 / 2)).1 (by linarith)]
  · rw [stretchCoord_one ht0.le (by linarith), hS.height_of_ge _ _ (by linarith),
      hS'.height_of_ge _ _ (by linarith), blend_self]
    linarith [(laneStretch_of_outside ht0.le ht8 (x := 1 + 2 * t + 5 / 2)).2.1 (by linarith)]

/-- Two lanes of cells of which the front one is a stretched movie, at a point of a strip. -/
theorem laneCells_movie_right {k : SurfaceWord A.data c d} {h : ℝ × ℝ × ℝ → ℝ}
    {σ : ℕ → ℝ × ℝ → ℝ} (hh : IsLaneFrame X Y h σ) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 4)
    {T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hT : ∀ r i, T r i = stretchCoord t (r i))
    (hcube : ∀ r ∈ Icc (0 : Fin 3 → ℝ) 1, laneMovie glyph X Y h σ (T.symm (cubeClamp (T r))) =
      laneMovie glyph X Y h σ r) {I : ℝ → ℝ} (hIs : ∀ s, stretchCoord t (I s) = s)
    {r : Fin 3 → ℝ} {R m n : ℝ} (e₀ : r 0 = R) (e₁ : r 1 - 2 = stretchCoord t m)
    (e₂ : r 2 = stretchCoord t n) :
    laneCells (diagramCell glyph (.nil : StepSequence G k k))
        (fun r => laneMovie glyph X Y h σ (T.symm (cubeClamp r))) r =
      if 3 / 2 ≤ R then
        (if 3 / 2 ≤ h (I (R - 2), max 0 (min 1 m), max 0 (min 1 n))
        then X.drawingAt glyph (σ 1 (m, max 0 (min 1 n)))
          (h (I (R - 2), max 0 (min 1 m), max 0 (min 1 n)) - 2)
        else Y.drawingAt glyph (σ 0 (m, max 0 (min 1 n)))
          (h (I (R - 2), max 0 (min 1 m), max 0 (min 1 n))))
      else k.drawing R := by
  simp only [laneCells, e₀]
  by_cases hw : 3 / 2 ≤ R
  · have hP : r - laneCorner = T ![I (R - 2), m, n] := by
      funext i
      fin_cases i
      · simp [hT, laneCorner, e₀, hIs]
      · simp [hT, laneCorner, ← e₁]
      · simp [hT, laneCorner, e₂]
    rw [if_pos hw, if_pos hw, hP, laneMovie_unstretch glyph hh ht0 ht hT hcube]
    rfl
  · rw [if_neg hw, if_neg hw]
    simp only [diagramCell, e₀]
    rfl

namespace Presentation

variable {P : Presentation glyph} {F F' : SurfaceWord A.data a c} {U W : StepSequence G F F'}
  {s : 𝟙_ (DefectObj D) ⟶ P.sphere U W} {p q : ℕ → ℝ → ℝ} (hglyph : glyph.IsLineOrTurn)

include hglyph in
/-- A product strip on the right of a lane ball is a lane ball with the same shares. -/
theorem IsLaneBall.rightStrip (hs : P.IsLaneBall X Y s p q) (k : SurfaceWord A.data c d) :
    P.IsLaneBall X (Y.box (.nil (f := k)))
      (s ≫ (ρ_ _).inv ≫ (P.sphere U W ◁ (P.idBall (.nil : StepSequence G k k)).toHom) ≫
        (P.box U W (.nil (f := k)) (.nil (f := k))).toHom) p q := by
  obtain ⟨c₁, h, σ, hc₁, hc₁', hh, hsh, -, hatom⟩ := hs.exists_atom
  obtain ⟨ε₀, hε₀, hε₀', hst⟩ := hh.steady
  set N : ℕ := max U.gens.length W.gens.length
  set κ : ℝ := 1 / (4 * ((N : ℝ) + 1)) with hκdef
  have hκ : 0 < κ := by positivity
  have hκ4 : κ ≤ 1 / 4 := by
    rw [hκdef]; exact one_div_le_one_div_of_le (by norm_num)
      (by linarith [(N.cast_nonneg : (0:ℝ) ≤ N)])
  have hκn : ∀ m ≤ N, κ * (m : ℝ) ≤ 1 / 4 := fun m hm => by
    have hmN : (m : ℝ) ≤ N := Nat.cast_le.2 hm
    rw [hκdef, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨B, hB⟩ := exists_isBlockBands
  obtain ⟨V, hV, hVm, hV0, hV1, hVe⟩ := exists_middle hκ hκ4 (e := 1) ⟨zero_le_one, le_rfl⟩
  have hmid : Monotone fun y => innerCoord (V y - 1) := fun y y' e => by
    have := hVm.monotone e
    simp only [innerCoord]; linarith
  obtain ⟨S, hS⟩ := exists_isBoxChart_nilRight glyph hB U k hV hVm hV0 hV1
    (stepShare_eq_of_eqOn_middle (hκn _ (le_max_left _ _)) (by linarith) hmid hVe)
  obtain ⟨S', hS'⟩ := exists_isBoxChart_nilRight glyph hB W k hV hVm hV0 hV1
    (stepShare_eq_of_eqOn_middle (hκn _ (le_max_right _ _)) (by linarith) hmid hVe)
  set Z₀ : StepSequence G k k := .nil
  obtain ⟨k₂, hk₂, -, H₂⟩ := exists_isFrameNormal_idBall glyph hglyph Z₀
  obtain ⟨k₃, hk₃, -, H₃⟩ := hS.exists_isFrameNormal_cells glyph hglyph hB hS'
  obtain ⟨k₅, hk₅, -, H₅⟩ := exists_diagramCell_stretch glyph Z₀
  set t := min (min c₁ (κ / 2)) (min k₂ (min k₃ k₅)) with ht
  have ht0 : 0 < t := by simp [ht, hc₁, hκ, hk₂, hk₃, hk₅]
  obtain ⟨⟨t₁, t₄⟩, t₂, t₃, t₅⟩ : (t ≤ c₁ ∧ t ≤ κ / 2) ∧ t ≤ k₂ ∧ t ≤ k₃ ∧ t ≤ k₅ := by simp [ht]
  have ht8 : t ≤ 1 / 8 := t₁.trans hc₁'
  obtain ⟨T, hTA, hT⟩ := exists_stretch (c := t) (by linarith)
  obtain ⟨L, hLA, hL⟩ := exists_laneMap ht0.le ht8
  obtain ⟨Φ, f2, f1, f0, -, hW⟩ := H₃ t ht0 t₃ T hTA hT
  obtain ⟨hext, hcube, hA⟩ := hatom t ht0 t₁ T hTA hT
  set M : (Fin 3 → ℝ) → Mark D.Label :=
    fun r => laneMovie glyph X Y h σ (T.symm (cubeClamp r)) with hMdef
  let o : (DefectObj.empty D).complex.Space → Fin 3 → ℝ := fun _ => 0
  obtain ⟨hfill, -⟩ := (hW _ _ _ _ (P.box_isBall U W Z₀ Z₀)).fill_atoms
    (isTame_sphereMark glyph hglyph U W) (isRegularPicture_sphereMark glyph hglyph U W).steady
    (isTame_sphereMark glyph hglyph Z₀ Z₀) (isRegularPicture_sphereMark glyph hglyph Z₀ Z₀).steady
    ht0 ht8 hT hLA hL (hA o) hext
    (fun r => congrArg (fun r => laneMovie glyph X Y h σ (T.symm r))
      (cubeClamp_of_mem
        ⟨fun i => cubeClamp_nonneg r i, fun i => max_le zero_le_one (min_le_left _ _)⟩))
    (fun r hr => absurd (mem_univ r) hr) (fun _ => ⟨le_rfl, zero_le_one⟩)
    (H₂ t ht0 t₂ T hTA hT (P.idBall_isBall Z₀) o)
    (fun r hr => diagramCell_stretch_eq glyph (H₅ t ht0.le t₅) hT hr)
    (diagramCell_clamp glyph Z₀) (fun r hr => absurd (mem_univ r) hr)
    fun _ => ⟨le_rfl, zero_le_one⟩
  have hn := hfill.rightUnitor_inv
  obtain ⟨δ, hN⟩ := hn.normal
  obtain ⟨I, hI, hIm, hIs, hIy, hIT⟩ := exists_unstretch (t := t) (by linarith)
  obtain ⟨v, hv, hvm, hv0, hv1, hvdef, hvid⟩ := exists_laneTime ht0 ht8 (κ := κ) (by linarith)
    hV hVm hV0 hV1 (.inr rfl) hVe hI hIm hIy
  set ε : ℝ := min (2 * δ) ε₀
  have hεδ : ε ≤ 2 * δ := min_le_left _ _
  have hε₀ε : ε ≤ ε₀ := min_le_right _ _
  have hε : 0 < ε := lt_min (by linarith [hN.margin_pos]) hε₀
  have hε2 : ε ≤ 1 / 2 := hε₀ε.trans hε₀'
  set cz : ℝ → ℝ := fun z => max ε (min (1 - ε) z) with hcz
  set cl : ℝ → ℝ := fun y => max 0 (min 1 y) with hcl
  set st := stretchCoord t with hstdef
  have pcz : IsPiecewiseAffine cz := (IsPiecewiseAffine.const _).max
    ((IsPiecewiseAffine.const _).min IsPiecewiseAffine.id)
  have pst : IsPiecewiseAffine st := isPiecewiseAffine_stretchCoord t
  have pcl : IsPiecewiseAffine cl := (IsPiecewiseAffine.const _).max
    ((IsPiecewiseAffine.const _).min IsPiecewiseAffine.id)
  have hczz : ∀ z, cz (cz z) = cz z := fun z => clampLevel_idem hε2 z
  obtain ⟨pR, mR, R0, R1⟩ := exists_stripHeight ht0 ht8 hS hS' (ζ := fun z => st (cz z))
    (pst.comp pcz)
  obtain ⟨h', σ', hF, hmark, hshare⟩ := exists_bandFrame_right (glyph := glyph) k hh hε hε2 pR mR
    R0 R1 (fun x y z => by simp only [show max ε (min (1 - ε) z) = cz z from rfl, hczz])
    (J := fun r => I (r - 2)) (ζ := fun z => cl (st (cz z)))
    (hI.comp (IsPiecewiseAffine.id.sub (IsPiecewiseAffine.const 2)))
    (fun r r' e => hIm (sub_lt_sub_right e 2)) (x₀ := I (3 / 2 - 2)) rfl
    ((hIm (show (3 / 2 : ℝ) - 2 < st 0 by
      rw [hstdef, stretchCoord_zero ht0.le (by linarith)]; linarith)).trans_eq (hIy 0))
    (fun r hr => (hIy 1).symm.trans_le (hIm.monotone (by
      rw [hstdef, stretchCoord_one ht0.le (by linarith)]; linarith)))
    hv hvm hv0 hv1 (pcl.comp (pst.comp pcz))
    (fun z => by simp only [show max ε (min (1 - ε) z) = cz z from rfl, hczz])
  have ll : ∀ l, laneLength X (Y.box (.nil (f := k))) l = laneLength X Y l := fun l => by
    have := StepSequence.length_gens_box_nil Y k
    simp only [laneLength, this]
  have hmark' : EqOn (fun r => laneCells (diagramCell glyph Z₀) M ((Φ.trans L) r))
      (laneMovie glyph X (Y.box (.nil (f := k))) h' σ') (Icc 0 1) := fun r hr => by
    rw [hmark r hr]
    set r' : Fin 3 → ℝ := ![r 0, r 1, cz (r 2)] with hr'
    have hflat : laneCells (diagramCell glyph Z₀) M ((Φ.trans L) r) =
        laneCells (diagramCell glyph Z₀) M ((Φ.trans L) r') := by
      refine hN.isDiagram.flat.eq_of_flatPoint_eq (fun i => ⟨hr.1 i, hr.2 i⟩) (fun i => ?_) ?_
      · fin_cases i
        exacts [⟨hr.1 0, hr.2 0⟩, ⟨hr.1 1, hr.2 1⟩,
          ⟨le_max_of_le_left hε.le, max_le (by linarith) ((min_le_left _ _).trans (by linarith))⟩]
      · funext i
        fin_cases i <;> simp only [flatPoint, hr', Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val]
        exact flatPoint_clampLevel hεδ hN.margin_le
    simp only [hflat]
    refine (laneCells_movie_right hh ht0.le (by linarith) hT hcube hIs
      (m := v (r 1)) (n := st (cz (r 2))) ?_ ?_ ?_).trans rfl
    · show L (Φ r') 0 = _
      simp [hL, f0, hT, hr', blend_self, hstdef]
    · show L (Φ r') 1 - 2 = _
      simp [hL, f1, hT, hr', blend_self, hstdef, hvdef]
      exact (hIs _).symm
    · show L (Φ r') 2 = _
      simp [hL, f2, hT, hr', hstdef]
  have hcubeX : {r : Fin 3 → ℝ | (∀ i, r i ∈ Icc (0 : ℝ) 1) ∧
      (Φ.trans L) r ∈ lanePart univ univ} = Icc 0 1 := Set.ext fun r =>
    ⟨fun hr => ⟨fun i => (hr.1 i).1, fun i => (hr.1 i).2⟩, fun hr => ⟨fun i => ⟨hr.1 i, hr.2 i⟩,
      (le_or_gt (3 / 2) ((Φ.trans L) r 0)).imp (⟨·, mem_univ _⟩) (⟨·, mem_univ _⟩)⟩⟩
  have hlen : ∀ {F₁ F₂ : SurfaceWord A.data a c} (U' : StepSequence G F₁ F₂),
      (U'.box (.nil (f := k))).gens.length = U'.gens.length :=
    fun U' => StepSequence.length_gens_box_nil U' k
  refine ⟨⟨δ, h', σ', hF, fun ρ => ?_, fun r hr => ?_, fun l hl y => ?_⟩,
    fun l hl t' t'' e => hs.share_below l hl t' t'' (by rwa [hlen] at e),
    fun l hl t' t'' e => hs.share_above l hl t' t'' (by rwa [hlen] at e)⟩
  · rw [rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc]
    obtain rfl : ρ = fun x => (Φ.trans L).symm (o x + laneCorner) := funext fun x =>
      absurd x.2.2.2.1
      (by simp [DefectObj.empty, StratifiedComplex.faces, StratifiedComplex.empty])
    exact (hcubeX ▸ hN).congr_picture hmark'.symm
  · exact (hmark' ⟨fun i => (hr.1 i).1, fun i => (hr.1 i).2⟩).symm.trans (hn.boundary hr)
  · rw [hlen, hlen, ll]
    have hy : Monotone fun y => v (cl y) := fun y y' e =>
      hvm.monotone (max_le_max le_rfl (min_le_min le_rfl e))
    have hyid : ∀ y ∈ Icc κ (1 - κ), v (cl y) = y := fun y hy => by
      simp only [hcl]
      rw [min_eq_right (by linarith [hy.2]), max_eq_right (by linarith [hy.1]), hvid y hy]
    obtain ⟨low, high⟩ := stretched_level_ends (t := t) (by linarith) hε.le hε₀ε hε₀'
    constructor
    · have := hshare l hl y false
      rw [if_neg Bool.false_ne_true] at this
      rw [this]
      show stepShare _ (σ l (v (cl y), cl (st (cz 0)))) = _
      rw [(hst _ _).2 l hl, show max ε₀ (min (1 - ε₀) (cl (st (cz 0)))) = max ε₀ (min (1 - ε₀) 0)
        from low, ← (hst _ 0).2 l hl, (hsh l hl _).1]
      exact hs.share_below l hl _ _
        (stepShare_eq_of_eqOn_middle (hκn _ (le_max_left _ _)) (by linarith) hy hyid y)
    · have := hshare l hl y true
      rw [if_pos rfl] at this
      rw [this]
      show stepShare _ (σ l (v (cl y), cl (st (cz 1)))) = _
      rw [(hst _ _).2 l hl, show max ε₀ (min (1 - ε₀) (cl (st (cz 1)))) = max ε₀ (min (1 - ε₀) 1)
        from high, ← (hst _ 1).2 l hl, (hsh l hl _).2]
      exact hs.share_above l hl _ _
        (stepShare_eq_of_eqOn_middle (hκn _ (le_max_right _ _)) (by linarith) hy hyid y)

end Presentation

end DefectTQFT

end
