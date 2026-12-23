/-
A product strip on the left of a lane ball.
-/
import Canon.Lemmas.DefectTQFT.Gray.Crossing.RightStrip

/-!
# A strip on the left of a lane ball

A product strip on the left of a ball of two lanes is a ball of two lanes, the front one
whiskered, with the same shares.

## Main results

* `DefectTQFT.exists_bandHeight_left`, `DefectTQFT.Presentation.IsLaneBall.leftStrip`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

/-- The height `R` of straight surfaces and, up to `J (R w)`, the height `G` of two lanes behind
them, read in bands `S₀` at time `θ`. -/
theorem exists_bandHeight_left {R : ℝ × ℝ × ℝ → ℝ} {G : ℝ → ℝ × ℝ → ℝ} {J : ℝ → ℝ}
    {S₀ : ℝ × ℝ → ℝ} {θ : ℝ × ℝ → ℝ} {x₀ : ℝ}
    (pR : IsPiecewiseAffine R) (mR : ∀ w, StrictMono fun x => R (x, w))
    (R0 : ∀ w, R (0, w) < -(1 / 2)) (R1 : ∀ w, 7 / 2 < R (1, w))
    (pJ : IsPiecewiseAffine J) (mJ : StrictMono J) (J0 : J (3 / 2) = x₀) (hx₀ : 1 < x₀)
    (J1 : ∀ r, r ≤ -(1 / 2) → J r ≤ 0)
    (pG : IsPiecewiseAffine fun w : ℝ × ℝ × ℝ => G w.1 w.2) (mG : ∀ w, StrictMono fun x => G x w)
    (G0 : ∀ w, ∀ x ≤ 0, G x w = x - 1 / 2) (G1 : ∀ w x, 1 ≤ x → G x w = x + 5 / 2)
    (pS : IsPiecewiseAffine S₀) (mS : ∀ τ, StrictMono fun x => S₀ (x, τ))
    (S0 : ∀ τ, ∀ x ≤ 0, S₀ (x, τ) = x - 1 / 2) (S1 : ∀ τ x, 1 ≤ x → S₀ (x, τ) = x + 5 / 2)
    (pθ : IsPiecewiseAffine θ) :
    ∃ H : ℝ × ℝ × ℝ → ℝ, IsPiecewiseAffine H ∧ (∀ w, StrictMono fun x => H (x, w)) ∧
      (∀ w, H (0, w) < 0) ∧ (∀ w, 3 < H (1, w)) ∧
      (∀ x w w', R (x, w) = R (x, w') → (∀ s, G s w = G s w') → θ w = θ w' →
        H (x, w) = H (x, w')) ∧
      ∀ x w, ∃ Z X, (3 / 2 ≤ R (x, w) → Z = R (x, w)) ∧
        (R (x, w) < 3 / 2 → (G (J (R (x, w))) w ≤ 3 → Z = G (J (R (x, w))) w - 2) ∧
          (3 < G (J (R (x, w))) w → Z ∈ Icc (1 : ℝ) (3 / 2))) ∧
        S₀ (X, θ w) = Z ∧ H (x, w) = 2 + X - (1 - ramp (-1) 0 Z) / 2 := by
  have hsurj : ∀ τ, Function.Surjective fun x => S₀ (x, τ) := fun τ z =>
    mem_range_of_exists_le_of_exists_ge (pS.continuous.comp (by fun_prop))
      ⟨min 0 (z + 1 / 2), by
        show S₀ (_, τ) ≤ z
        rw [S0 τ _ (min_le_left _ _)]; linarith [min_le_right 0 (z + 1 / 2)]⟩
      ⟨max 1 (z - 5 / 2), by
        show z ≤ S₀ (_, τ)
        rw [S1 τ _ (le_max_left _ _)]; linarith [le_max_right 1 (z - 5 / 2)]⟩
  set u₀ : ℝ := x₀ + 5 / 2 with hu₀
  set ν : ℝ := 1 / (2 * (u₀ - 3))
  have hν0 : 0 < ν := one_div_pos.2 (by linarith)
  have hν1 : ν * (2 * (u₀ - 3)) = 1 := div_mul_cancel₀ _ (by linarith)
  set u : ℝ × ℝ × ℝ → ℝ := fun p => G (min (J (R p)) x₀) p.2 with hu
  set Z : ℝ × ℝ × ℝ → ℝ := fun p =>
    max (R p) (3 / 2) + min (u p - 7 / 2) (ν * (u p - u₀)) with hZ
  have hhigh : ∀ p, 3 / 2 ≤ R p → Z p = R p := fun p hp => by
    have hge : x₀ ≤ J (R p) := J0 ▸ mJ.monotone hp
    simp only [hZ, hu, min_eq_right hge, max_eq_left hp, G1 _ x₀ hx₀.le]
    rw [min_eq_right (by rw [← hu₀]; nlinarith), ← hu₀, sub_self, mul_zero, add_zero]
  have hlow : ∀ p, R p < 3 / 2 → (G (J (R p)) p.2 ≤ 3 → Z p = G (J (R p)) p.2 - 2) ∧
      (3 < G (J (R p)) p.2 → Z p ∈ Icc (1 : ℝ) (3 / 2)) := fun p hp => by
    have hle : J (R p) ≤ x₀ := J0 ▸ mJ.monotone hp.le
    have hle' : G (J (R p)) p.2 ≤ u₀ := by
      have : G (J (R p)) p.2 ≤ G x₀ p.2 := (mG p.2).monotone hle
      linarith [G1 p.2 x₀ hx₀.le]
    simp only [hZ, hu, min_eq_left hle, max_eq_right hp.le]
    refine ⟨fun h0 => ?_, fun h0 => ⟨?_, ?_⟩⟩
    · rw [min_eq_left (by nlinarith)]; ring
    · have := le_min (show -(1 / 2) ≤ G (J (R p)) p.2 - 7 / 2 by linarith)
        (show -(1 / 2) ≤ ν * (G (J (R p)) p.2 - u₀) by nlinarith)
      linarith
    · nlinarith [min_le_right (G (J (R p)) p.2 - 7 / 2) (ν * (G (J (R p)) p.2 - u₀))]
  have hZm : ∀ w, StrictMono fun x => Z (x, w) := fun w x x' e => by
    have hR := mR w e
    simp only at hR
    have h₁ : u (x, w) ≤ u (x', w) :=
      (mG w).monotone (min_le_min (mJ.monotone hR.le) le_rfl)
    simp only [hZ]
    rcases lt_or_ge (3 / 2) (R (x', w)) with e' | e'
    · exact add_lt_add_of_lt_of_le (lt_max_of_lt_left (max_lt hR e'))
        (min_le_min (by linarith) (by nlinarith))
    · have h₂ : u (x, w) < u (x', w) := mG w (by
        rw [min_eq_left (show J (R (x', w)) ≤ x₀ from J0 ▸ mJ.monotone e')]
        exact (min_le_left _ _).trans_lt (mJ hR))
      exact add_lt_add_of_le_of_lt (max_le_max hR.le le_rfl)
        (min_lt_min (by linarith) (by nlinarith))
  refine ⟨fun p => 2 + fibreInverse S₀ (Z p, θ p.2) - (1 - ramp (-1) 0 (Z p)) / 2, ?_,
    fun w x x' e => ?_, fun w => ?_, fun w => ?_, fun x w w' e₁ e₂ e₃ => ?_,
    fun x w => ⟨Z (x, w), _, hhigh (x, w), hlow (x, w), apply_fibreInverse hsurj _ _, rfl⟩⟩
  · have pu : IsPiecewiseAffine u :=
      pG.comp (((pJ.comp pR).min (IsPiecewiseAffine.const _)).prodMk IsPiecewiseAffine.snd)
    have pZ : IsPiecewiseAffine Z := (pR.max (IsPiecewiseAffine.const _)).add
      ((pu.sub (IsPiecewiseAffine.const _)).min ((pu.sub (IsPiecewiseAffine.const _)).const_mul ν))
    refine ((IsPiecewiseAffine.const (2 : ℝ)).add ((isPiecewiseAffine_fibreInverse pS mS hsurj).comp
      (pZ.prodMk (pθ.comp IsPiecewiseAffine.snd)))).sub ?_
    simpa only [div_eq_mul_inv, Function.comp_def] using
      ((IsPiecewiseAffine.const (1 : ℝ)).sub
        ((isPiecewiseAffine_ramp (-1) 0).comp pZ)).mul_const (2 : ℝ)⁻¹
  · have := monotone_ramp (by norm_num : (-1 : ℝ) < 0) (hZm w e).le
    have : fibreInverse S₀ (Z (x, w), θ w) < fibreInverse S₀ (Z (x', w), θ w) :=
      (mS (θ w)).lt_iff_lt.1 (by
        rw [apply_fibreInverse hsurj, apply_fibreInverse hsurj]
        exact hZm w e)
    simp only
    linarith
  · have hJ := J1 _ (R0 w).le
    have hz := (hlow (0, w) (by linarith [R0 w])).1 (by rw [G0 _ _ hJ]; linarith)
    have hz' : Z (0, w) ≤ -(5 / 2) := by rw [hz, G0 _ _ hJ]; linarith
    have hle : fibreInverse S₀ (Z (0, w), θ w) ≤ -2 := (mS (θ w)).le_iff_le.1 (by
      rw [apply_fibreInverse hsurj, S0 _ (-2) (by norm_num)]; linarith)
    simp only
    rw [ramp_of_le (by norm_num) (by linarith)]
    linarith
  · have hz := hhigh (1, w) (by linarith [R1 w])
    have hlt : 1 < fibreInverse S₀ (Z (1, w), θ w) := (mS (θ w)).lt_iff_lt.1 (by
      rw [apply_fibreInverse hsurj, S1 _ 1 le_rfl, hz]; linarith [R1 w])
    simp only
    rw [ramp_of_ge (by norm_num) (by linarith [R1 w])]
    linarith
  · simp only [hZ, hu, e₁, e₂, e₃]

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c d : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
  {X : StepSequence G f f'} {Y : StepSequence G g g'}

/-- Two lanes read at `J (R q)` and times `v`, behind straight surfaces at the height `R`,
are a movie of two lanes, the front one whiskered. -/
theorem exists_bandFrame_left (k : SurfaceWord A.data d a) {h : ℝ × ℝ × ℝ → ℝ}
    {σ : ℕ → ℝ × ℝ → ℝ} (hh : IsLaneFrame X Y h σ) {R : ℝ × ℝ × ℝ → ℝ} {J v ζ : ℝ → ℝ}
    {ε x₀ : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (pR : IsPiecewiseAffine R)
    (mR : ∀ w, StrictMono fun x => R (x, w)) (R0 : ∀ w, R (0, w) < -(1 / 2))
    (R1 : ∀ w, 7 / 2 < R (1, w))
    (Rz : ∀ x y z, R (x, y, z) = R (x, y, max ε (min (1 - ε) z)))
    (pJ : IsPiecewiseAffine J) (mJ : StrictMono J) (J0 : J (3 / 2) = x₀) (hx₀ : 1 < x₀)
    (J1 : ∀ r, r ≤ -(1 / 2) → J r ≤ 0) (pv : IsPiecewiseAffine v) (mv : StrictMono v)
    (v0 : v 0 ≤ 0) (v1 : 1 ≤ v 1) (pζ : IsPiecewiseAffine ζ)
    (ζz : ∀ z, ζ z = ζ (max ε (min (1 - ε) z))) :
    ∃ (h' : ℝ × ℝ × ℝ → ℝ) (σ' : ℕ → ℝ × ℝ → ℝ),
      IsLaneFrame (StepSequence.box (.nil (f := k)) X) Y h' σ' ∧
      (∀ q ∈ Icc (0 : Fin 3 → ℝ) 1, laneMovie glyph (StepSequence.box (.nil (f := k)) X) Y h' σ' q =
        if 3 / 2 ≤ R (q 0, q 1, q 2) then k.drawing (R (q 0, q 1, q 2) - 2)
        else if 3 / 2 ≤ h (J (R (q 0, q 1, q 2)), max 0 (min 1 (v (q 1))), ζ (q 2))
          then X.drawingAt glyph (σ 1 (v (q 1), ζ (q 2)))
            (h (J (R (q 0, q 1, q 2)), max 0 (min 1 (v (q 1))), ζ (q 2)) - 2)
          else Y.drawingAt glyph (σ 0 (v (q 1), ζ (q 2)))
            (h (J (R (q 0, q 1, q 2)), max 0 (min 1 (v (q 1))), ζ (q 2)))) ∧
      ∀ l ≤ 1, ∀ y, ∀ e : Bool,
        stepShare (laneLength X Y l) (σ' l (y, if e then 1 else 0)) =
          stepShare (laneLength X Y l)
            (σ l (v (max 0 (min 1 y)), ζ (if e then 1 else 0))) := by
  obtain ⟨B', hlo, hhi, hb₁, hw₁, hb₂, hw₂, hbm⟩ := exists_blockBands
  obtain ⟨S₀, s1, s2, s3, s4, -, -, -, sd⟩ := StepSequence.exists_whiskerLeft_straightening glyph
    B'.lo_le B'.le_mid B'.mid_le B'.le_hi B'.pos₁ B'.pos₂ k (fun n => B'.isSplit _ n) X
  rw [hlo] at s3
  rw [hhi] at s4
  have s3' : ∀ τ, ∀ x ≤ 0, S₀ (x, τ) = x - 1 / 2 := fun τ x hx => by rw [s3 τ x hx]; ring
  have s4' : ∀ τ x, 1 ≤ x → S₀ (x, τ) = x + 5 / 2 := fun τ x hx => by rw [s4 τ x hx]; ring
  set τ : ℕ → ℝ × ℝ → ℝ := fun l w => σ l (v w.1, ζ w.2) with hτdef
  have pτ : ∀ l ≤ 1, IsPiecewiseAffine (τ l) := fun l hl => (hh.time l hl).comp
    ((pv.comp IsPiecewiseAffine.fst).prodMk (pζ.comp IsPiecewiseAffine.snd))
  have pc : IsPiecewiseAffine fun y : ℝ => max 0 (min 1 y) := (IsPiecewiseAffine.const 0).max
    ((IsPiecewiseAffine.const (1 : ℝ)).min IsPiecewiseAffine.id)
  obtain ⟨H, pH, mH, H0, H1, Heq, hband⟩ := exists_bandHeight_left pR mR R0 R1
    (G := fun x w => h (x, max 0 (min 1 (v w.1)), ζ w.2)) pJ mJ J0 hx₀ J1
    (hh.height.comp (IsPiecewiseAffine.fst.prodMk
      ((pc.comp (pv.comp (IsPiecewiseAffine.fst.comp IsPiecewiseAffine.snd))).prodMk
        (pζ.comp (IsPiecewiseAffine.snd.comp IsPiecewiseAffine.snd)))))
    (fun w => hh.height_mono _ _) (fun w => hh.height_le _ _)
    (fun w x hx => (hh.height_ge _ _ x hx).trans (by norm_num)) s1 s2 s3' s4' (pτ 1 le_rfl)
  have ll : ∀ l, laneLength (StepSequence.box (.nil (f := k)) X) Y l = laneLength X Y l :=
    fun l => by
    have := StepSequence.length_gens_nil_box k X
    simp only [laneLength, this]
  obtain ⟨h', σ', hF, hmark, hshare⟩ := exists_laneFrame_of_cube glyph
    (X := StepSequence.box (.nil (f := k)) X) (Y := Y) pH
    (fun y _ z _ => (mH (y, z)).strictMonoOn _)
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
  · obtain ⟨Z, x, hhigh, hlow, hx, hH⟩ := hband (q 0) (q 1, q 2)
    rw [hmark q hq, hH]
    refine ((threeBands_left glyph (X := X) (Y := Y) (k := k)
      (S := fun x => S₀ (x, τ 1 (q 1, q 2))) (t₀ := τ 0 (q 1, q 2)) (s2 _) (s3' _)
      (fun x => ?_) hhigh hlow hx).symm.trans rfl)
    refine (congrArg (fun Z : StepSequence G (k.comp f) (k.comp f') =>
      Z.drawingAt glyph (τ 1 (q 1, q 2)) x) (StepSequence.nil_box k X)).trans ?_
    refine (sd _ x).trans ?_
    rw [hbm, hb₁, hw₁, hb₂, hw₂, sub_zero, div_one, div_one]
  · have := hshare l hl y e
    rwa [ll] at this

/-- Two lanes of cells of which the back one is a stretched movie, at a point of a strip. -/
theorem laneCells_movie_left {k : SurfaceWord A.data d a} {h : ℝ × ℝ × ℝ → ℝ}
    {σ : ℕ → ℝ × ℝ → ℝ} (hh : IsLaneFrame X Y h σ) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 4)
    {T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hT : ∀ r i, T r i = stretchCoord t (r i))
    (hcube : ∀ r ∈ Icc (0 : Fin 3 → ℝ) 1, laneMovie glyph X Y h σ (T.symm (cubeClamp (T r))) =
      laneMovie glyph X Y h σ r) {I : ℝ → ℝ} (hIs : ∀ s, stretchCoord t (I s) = s)
    {r : Fin 3 → ℝ} {R m n : ℝ} (e₀ : r 0 = R) (e₁ : r 1 = stretchCoord t m)
    (e₂ : r 2 = stretchCoord t n) :
    laneCells (fun r => laneMovie glyph X Y h σ (T.symm (cubeClamp r)))
        (diagramCell glyph (.nil : StepSequence G k k)) r =
      if 3 / 2 ≤ R then k.drawing (R - 2)
      else if 3 / 2 ≤ h (I R, max 0 (min 1 m), max 0 (min 1 n))
        then X.drawingAt glyph (σ 1 (m, max 0 (min 1 n)))
          (h (I R, max 0 (min 1 m), max 0 (min 1 n)) - 2)
        else Y.drawingAt glyph (σ 0 (m, max 0 (min 1 n)))
          (h (I R, max 0 (min 1 m), max 0 (min 1 n))) := by
  simp only [laneCells, e₀]
  by_cases hw : 3 / 2 ≤ R
  · rw [if_pos hw, if_pos hw]
    simp only [diagramCell, Pi.sub_apply, laneCorner, e₀, Matrix.cons_val_zero]
    rfl
  · have hP : r = T ![I R, m, n] := by
      funext i
      fin_cases i
      · simp [hT, e₀, hIs]
      · simp [hT, ← e₁]
      · simp [hT, e₂]
    rw [if_neg hw, if_neg hw, hP, laneMovie_unstretch glyph hh ht0 ht hT hcube]
    rfl

namespace Presentation

variable {P : Presentation glyph} {F F' : SurfaceWord A.data a c} {U W : StepSequence G F F'}
  {s : 𝟙_ (DefectObj D) ⟶ P.sphere U W} {p q : ℕ → ℝ → ℝ} (hglyph : glyph.IsLineOrTurn)

include hglyph in
/-- A product strip on the left of a lane ball is a lane ball with the same shares. -/
theorem IsLaneBall.leftStrip (hs : P.IsLaneBall X Y s p q) (k : SurfaceWord A.data d a) :
    P.IsLaneBall (StepSequence.box (.nil (f := k)) X) Y
      (s ≫ (λ_ _).inv ≫ ((P.idBall (.nil : StepSequence G k k)).toHom ▷ P.sphere U W) ≫
        (P.box (.nil (f := k)) (.nil (f := k)) U W).toHom) p q := by
  obtain ⟨c₁, h, σ, hc₁, hc₁', hh, hsh, -, hatom⟩ := hs.exists_atom
  obtain ⟨ε₀, hε₀, hε₀', hst⟩ := hh.steady
  set N : ℕ := max U.gens.length W.gens.length
  set κ : ℝ := 1 / (4 * ((N : ℝ) + 1)) with hκdef
  have hκ : 0 < κ := by positivity
  have hκ4 : κ ≤ 1 / 4 := by
    rw [hκdef]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [(N.cast_nonneg : (0:ℝ) ≤ N)])
  have hκn : ∀ m ≤ N, κ * (m : ℝ) ≤ 1 / 4 := fun m hm => by
    have hmN : (m : ℝ) ≤ N := Nat.cast_le.2 hm
    rw [hκdef, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨B, hB⟩ := exists_isBlockBands
  obtain ⟨V, hV, hVm, hV0, hV1, hVe⟩ := exists_middle hκ hκ4 (e := 0) ⟨le_rfl, zero_le_one⟩
  have hmid : Monotone fun y => innerCoord (V y) := fun y y' e => by
    have := hVm.monotone e
    simp only [innerCoord]; linarith
  have hVe' : ∀ y ∈ Icc κ (1 - κ), innerCoord (V y) = y := fun y hy => by
    simpa using hVe y hy
  obtain ⟨S, hS⟩ := exists_isBoxChart_nilLeft glyph hB k U hV hVm hV0 hV1
    (stepShare_eq_of_eqOn_middle (hκn _ (le_max_left _ _)) (by linarith) hmid hVe')
  obtain ⟨S', hS'⟩ := exists_isBoxChart_nilLeft glyph hB k W hV hVm hV0 hV1
    (stepShare_eq_of_eqOn_middle (hκn _ (le_max_right _ _)) (by linarith) hmid hVe')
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
  obtain ⟨hfill, -⟩ := (hW _ _ _ _ (P.box_isBall Z₀ Z₀ U W)).fill_atoms
    (isTame_sphereMark glyph hglyph Z₀ Z₀) (isRegularPicture_sphereMark glyph hglyph Z₀ Z₀).steady
    (isTame_sphereMark glyph hglyph U W) (isRegularPicture_sphereMark glyph hglyph U W).steady
    ht0 ht8 hT hLA hL (H₂ t ht0 t₂ T hTA hT (P.idBall_isBall Z₀) o)
    (fun r hr => diagramCell_stretch_eq glyph (H₅ t ht0.le t₅) hT hr)
    (diagramCell_clamp glyph Z₀) (fun r hr => absurd (mem_univ r) hr)
    (fun _ => ⟨le_rfl, zero_le_one⟩) (hA o) hext
    (fun r => congrArg (fun r => laneMovie glyph X Y h σ (T.symm r))
      (cubeClamp_of_mem
        ⟨fun i => cubeClamp_nonneg r i, fun i => max_le zero_le_one (min_le_left _ _)⟩))
    (fun r hr => absurd (mem_univ r) hr) fun _ => ⟨le_rfl, zero_le_one⟩
  have hn := hfill.leftUnitor_inv
  obtain ⟨δ, hN⟩ := hn.normal
  obtain ⟨I, hI, hIm, hIs, hIy, hIT⟩ := exists_unstretch (t := t) (by linarith)
  obtain ⟨v, hv, hvm, hv0, hv1, hvdef, hvid⟩ := exists_laneTime ht0 ht8 (κ := κ) (by linarith)
    hV hVm hV0 hV1 (.inl rfl) hVe hI hIm hIy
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
  have R1' : ∀ w : ℝ × ℝ, 7 / 2 < laneStretch t (blend 4 (st (cz w.2))
      (S (stretchCoord t 1, V (stretchCoord t w.1)))
      (S' (stretchCoord t 1, V (stretchCoord t w.1)))) := fun w => by
    rw [stretchCoord_one ht0.le (by linarith), hS.height_of_ge _ _ (by linarith),
      hS'.height_of_ge _ _ (by linarith), blend_self]
    linarith [(laneStretch_of_outside ht0.le ht8 (x := 1 + 2 * t + 5 / 2)).2.1 (by linarith)]
  obtain ⟨h', σ', hF, hmark, hshare⟩ := exists_bandFrame_left (glyph := glyph) k hh hε hε2 pR mR
    R0 R1' (fun x y z => by simp only [show max ε (min (1 - ε) z) = cz z from rfl, hczz])
    (J := I) (ζ := fun z => cl (st (cz z))) hI hIm (x₀ := I (3 / 2)) rfl
    ((hIy 1).symm.trans_lt (hIm (by
      rw [hstdef, stretchCoord_one ht0.le (by linarith)]; linarith)))
    (fun r hr => (hIm.monotone (show r ≤ st 0 by
      rw [hstdef, stretchCoord_zero ht0.le (by linarith)]; linarith)).trans_eq (hIy 0))
    hv hvm hv0 hv1 (pcl.comp (pst.comp pcz))
    (fun z => by simp only [show max ε (min (1 - ε) z) = cz z from rfl, hczz])
  have ll : ∀ l, laneLength (StepSequence.box (.nil (f := k)) X) Y l = laneLength X Y l :=
    fun l => by
    have := StepSequence.length_gens_nil_box k X
    simp only [laneLength, this]
  have hmark' : EqOn (fun r => laneCells M (diagramCell glyph Z₀) ((Φ.trans L) r))
      (laneMovie glyph (StepSequence.box (.nil (f := k)) X) Y h' σ') (Icc 0 1) := fun r hr => by
    rw [hmark r hr]
    set r' : Fin 3 → ℝ := ![r 0, r 1, cz (r 2)] with hr'
    have hflat : laneCells M (diagramCell glyph Z₀) ((Φ.trans L) r) =
        laneCells M (diagramCell glyph Z₀) ((Φ.trans L) r') := by
      refine hN.isDiagram.flat.eq_of_flatPoint_eq (fun i => ⟨hr.1 i, hr.2 i⟩) (fun i => ?_) ?_
      · fin_cases i
        exacts [⟨hr.1 0, hr.2 0⟩, ⟨hr.1 1, hr.2 1⟩,
          ⟨le_max_of_le_left hε.le, max_le (by linarith) ((min_le_left _ _).trans (by linarith))⟩]
      · funext i
        fin_cases i <;> simp only [flatPoint, hr', Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val]
        exact flatPoint_clampLevel hεδ hN.margin_le
    simp only [hflat]
    refine (laneCells_movie_left hh ht0.le (by linarith) hT hcube hIs
      (m := v (r 1)) (n := st (cz (r 2))) ?_ ?_ ?_).trans rfl
    · show L (Φ r') 0 = _
      simp [hL, f0, hT, hr', blend_self, hstdef]
    · show L (Φ r') 1 = _
      simp [hL, f1, hT, hr', blend_self, hstdef, hvdef]
      exact (hIs _).symm
    · show L (Φ r') 2 = _
      simp [hL, f2, hT, hr', hstdef]
  have hcubeX : {r : Fin 3 → ℝ | (∀ i, r i ∈ Icc (0 : ℝ) 1) ∧
      (Φ.trans L) r ∈ lanePart univ univ} = Icc 0 1 := Set.ext fun r =>
    ⟨fun hr => ⟨fun i => (hr.1 i).1, fun i => (hr.1 i).2⟩, fun hr => ⟨fun i => ⟨hr.1 i, hr.2 i⟩,
      (le_or_gt (3 / 2) ((Φ.trans L) r 0)).imp (⟨·, mem_univ _⟩) (⟨·, mem_univ _⟩)⟩⟩
  have hlen : ∀ {F₁ F₂ : SurfaceWord A.data a c} (U' : StepSequence G F₁ F₂),
      (StepSequence.box (.nil (f := k)) U').gens.length = U'.gens.length :=
    fun U' => StepSequence.length_gens_nil_box k U' 
  refine ⟨⟨δ, h', σ', hF, fun ρ => ?_, fun r hr => ?_, fun l hl y => ?_⟩,
    fun l hl t' t'' e => hs.share_below l hl t' t'' (by rwa [hlen] at e),
    fun l hl t' t'' e => hs.share_above l hl t' t'' (by rwa [hlen] at e)⟩
  · rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc]
    obtain rfl : ρ = fun x => (Φ.trans L).symm (o x) := funext fun x => absurd x.2.2.2.1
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
