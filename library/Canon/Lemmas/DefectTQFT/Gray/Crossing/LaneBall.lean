import Canon.Lemmas.DefectTQFT.Gray.Crossing.LaneMovie
import Canon.Lemmas.DefectTQFT.Gray.Engine.Normal
import Canon.DefectTQFT.Gray.Presentation

/-!
# Closed balls that are movies of two lanes

A closed ball is a lane ball when it is in normal form in a movie of two lanes; the shares of the
lanes at its two ends are told by the shares of the two sequences of its sphere. A lane ball is
determined by its sphere and these shares.

## Main definitions and results

* `DefectTQFT.Presentation.IsLaneBall`, `DefectTQFT.Presentation.IsLaneBall.eq`.
* `DefectTQFT.IsLaneFrame.exists_soft`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
  {X : StepSequence G f f'} {Y : StepSequence G g g'}

/-- Times can be taken to be translations outside the unit interval. -/
theorem IsLaneFrame.exists_soft {h : ℝ × ℝ × ℝ → ℝ} {σ : ℕ → ℝ × ℝ → ℝ}
    (hh : IsLaneFrame X Y h σ) :
    ∃ σ' : ℕ → ℝ × ℝ → ℝ, IsLaneFrame X Y h σ' ∧
      (∀ l ≤ 1, ∀ z, (∀ y ≤ 0, σ' l (y, z) = laneLength X Y l + 1 / 8 - y) ∧
        ∀ y, 1 ≤ y → σ' l (y, z) = 7 / 8 - y) ∧
      ∀ l ≤ 1, ∀ w, stepShare (laneLength X Y l) (σ' l w) =
        stepShare (laneLength X Y l) (σ l w) := by
  have key : ∀ l, ∃ Φ : ℝ → ℝ → ℝ, l ≤ 1 →
      IsPiecewiseAffine (fun p : ℝ × ℝ => Φ p.1 (σ l p)) ∧
      (∀ z, StrictAnti fun y => Φ y (σ l (y, z))) ∧
      (∀ z, ∀ y ≤ 0, Φ y (σ l (y, z)) = laneLength X Y l + 1 / 8 - y) ∧
      (∀ z y, 1 ≤ y → Φ y (σ l (y, z)) = 7 / 8 - y) ∧
      ∀ y z, stepShare (laneLength X Y l) (Φ y (σ l (y, z))) =
        stepShare (laneLength X Y l) (σ l (y, z)) := fun l => by
    by_cases hl : l ≤ 1
    · obtain ⟨Φ, hΦ⟩ := exists_softTime (hh.time l hl) (hh.time_anti l hl) (hh.time_zero l hl)
        (hh.time_one l hl)
      exact ⟨Φ, fun _ => hΦ⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hl⟩
  choose Φ hΦ using key
  obtain ⟨ε, hε, hε2, hs⟩ := hh.steady
  refine ⟨fun l p => Φ l p.1 (σ l p),
    { toIsMovieHeight := hh.toIsMovieHeight
      time := fun l hl => (hΦ l hl).1
      time_anti := fun l hl z => (hΦ l hl).2.1 z
      time_zero := fun l hl z => ((hΦ l hl).2.2.1 z 0 le_rfl).ge.trans' (by rw [sub_zero])
      time_one := fun l hl z => ((hΦ l hl).2.2.2.1 z 1 le_rfl).trans_le (by norm_num)
      steady := ⟨ε, hε, hε2, fun y z =>
        ⟨(hs y z).1, fun l hl => congrArg (Φ l y) ((hs y z).2 l hl)⟩⟩ },
    fun l hl z => ⟨(hΦ l hl).2.2.1 z, (hΦ l hl).2.2.2.1 z⟩, fun l hl w => (hΦ l hl).2.2.2.2 w.1 w.2⟩

namespace Presentation

variable (P : Presentation glyph)

/-- The closed ball is in normal form in a movie of the lanes of `X` and `Y`; the shares of the
lanes at the time `t` of the two sequences of its sphere are `p` and `q`, which only see the share
of these sequences. -/
structure IsLaneBall (X : StepSequence G f f') (Y : StepSequence G g g') {d e : D.Label 3}
    {F F' : SurfaceWord A.data d e} {U W : StepSequence G F F'}
    (s : 𝟙_ (DefectObj D) ⟶ P.sphere U W) (p q : ℕ → ℝ → ℝ) : Prop where
  exists_movie : ∃ (δ : ℝ) (h : ℝ × ℝ × ℝ → ℝ) (σ : ℕ → ℝ × ℝ → ℝ), IsLaneFrame X Y h σ ∧
    (∀ ρ : (DefectObj.empty D).complex.Space → Fin 3 → ℝ,
      IsNormal s δ (fun x => ((P.sphereChart U W).toHomeomorph x).1) (Icc 0 1)
        (laneMovie glyph X Y h σ) ρ) ∧
    EqOn (laneMovie glyph X Y h σ) (sphereMark glyph U W) cubeBoundary ∧
    ∀ l ≤ 1, ∀ y, stepShare (laneLength X Y l) (σ l (y, 0)) = p l ((1 - y) * U.gens.length) ∧
      stepShare (laneLength X Y l) (σ l (y, 1)) = q l ((1 - y) * W.gens.length)
  share_below : ∀ l ≤ 1, ∀ t t',
    stepShare U.gens.length t = stepShare U.gens.length t' → p l t = p l t'
  share_above : ∀ l ≤ 1, ∀ t t',
    stepShare W.gens.length t = stepShare W.gens.length t' → q l t = q l t'

variable {P} {d e : D.Label 3} {F F' : SurfaceWord A.data d e} {U W U' W' : StepSequence G F F'}
  {s s' : 𝟙_ (DefectObj D) ⟶ P.sphere U W} {p q p' q' : ℕ → ℝ → ℝ}

/-- Only the shares of the two lanes matter. -/
theorem IsLaneBall.congr (hs : P.IsLaneBall X Y s p q) (hp : ∀ l ≤ 1, ∀ t, p' l t = p l t)
    (hq : ∀ l ≤ 1, ∀ t, q' l t = q l t) : P.IsLaneBall X Y s p' q' := by
  obtain ⟨δ, h, σ, hh, hn, hb, hsh⟩ := hs.exists_movie
  refine ⟨⟨δ, h, σ, hh, hn, hb, fun l hl y => ?_⟩, fun l hl t t' e => ?_, fun l hl t t' e => ?_⟩
  · rw [hp l hl, hq l hl]
    exact hsh l hl y
  · rw [hp l hl, hp l hl]
    exact hs.share_below l hl t t' e
  · rw [hq l hl, hq l hl]
    exact hs.share_above l hl t t' e

/-- A lane ball read on equal sequences is a lane ball. -/
theorem IsLaneBall.cast (hs : P.IsLaneBall X Y s p q) (eU : U = U') (eW : W = W')
    (e : P.sphere U W = P.sphere U' W') : P.IsLaneBall X Y (s ≫ eqToHom e) p q := by
  subst eU eW
  simpa using hs

/-- Lane balls on the same sphere with the same shares are equal. -/
theorem IsLaneBall.eq (hs : P.IsLaneBall X Y s p q) (hs' : P.IsLaneBall X Y s' p q) : s = s' := by
  obtain ⟨δ, h, σ, hh, hn, hb, hsh⟩ := hs.exists_movie
  obtain ⟨δ', h', σ', hh', hn', hb', hsh'⟩ := hs'.exists_movie
  obtain ⟨T, hT, hX, hc, hc', hl⟩ := IsLaneFrame.exists_map glyph hh hh' fun z hz l hl y => by
    rcases hz with rfl | rfl
    exacts [(hsh l hl y).1.trans (hsh' l hl y).1.symm, (hsh l hl y).2.trans (hsh' l hl y).2.symm]
  refine (hn fun _ => 0).eq_of_map (hn' fun _ => T 0) hT hX hc hc' hl (fun r hr => ?_) fun _ => rfl
  have hr' := mem_cubeBoundary_iff_mem_cubeFrontier.2 hr
  rw [hb hr', hb' hr']

end Presentation

end DefectTQFT

end
