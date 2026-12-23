/-
The crossing with surfaces behind the front sequence.
-/
import Canon.Lemmas.DefectTQFT.Gray.Crossing.CubeFrame
import Canon.Lemmas.DefectTQFT.Gray.Crossing.Laws
import Canon.Lemmas.DefectTQFT.Gray.Crossing.StripBands
import Canon.Lemmas.DefectTQFT.Gray.FibreInverse

/-!
# Crossings past surfaces between the two sequences

Surfaces between the two lanes of a movie may be read with the front sequence or with the back
one. So the crossing of a sequence with surfaces behind it is the crossing with these surfaces in
front of the other sequence.

## Main results

* `DefectTQFT.Presentation.IsLaneBall.regroup`, `DefectTQFT.Presentation.crossing_box_left`.
-/

noncomputable section

open Set Function CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c d : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f f' : SurfaceWord A.data a b} {k k' : SurfaceWord A.data c d}
  {g : SurfaceWord A.data b c} {X : StepSequence G f f'} {W : StepSequence G k k'}

/-- Surfaces between two lanes are read with the back lane instead of the front one. -/
theorem IsLaneFrame.exists_regroup {h : ℝ × ℝ × ℝ → ℝ} {σ : ℕ → ℝ × ℝ → ℝ}
    (F : IsLaneFrame (X.box (.nil (f := g))) W h σ) :
    ∃ (h' : ℝ × ℝ × ℝ → ℝ) (σ' : ℕ → ℝ × ℝ → ℝ),
      IsLaneFrame X (StepSequence.box (.nil (f := g)) W) h' σ' ∧
      (∀ q ∈ Icc (0 : Fin 3 → ℝ) 1,
        laneMovie glyph X (StepSequence.box (.nil (f := g)) W) h' σ' q =
          laneMovie glyph (X.box (.nil (f := g))) W h σ q) ∧
      ∀ l ≤ 1, ∀ y, ∀ e : Bool,
        stepShare (laneLength X (StepSequence.box (.nil (f := g)) W) l)
            (σ' l (y, if e then 1 else 0)) =
          stepShare (laneLength (X.box (.nil (f := g))) W l) (σ l (y, if e then 1 else 0)) := by
  obtain ⟨B, hlo, hhi, hc₁, hw₁, hc₂, hw₂, hmid⟩ := exists_blockBands
  obtain ⟨S₁, p1, m1, l1, u1, -, -, -, d1⟩ :=
    StepSequence.exists_whiskerRight_straightening glyph B.lo_le B.le_mid B.mid_le B.le_hi
      B.pos₁ B.pos₂ g (fun n => B.isSplit n _) X
  obtain ⟨S₀, p0, m0, l0, u0, -, -, -, d0⟩ :=
    StepSequence.exists_whiskerLeft_straightening glyph B.lo_le B.le_mid B.mid_le B.le_hi
      B.pos₁ B.pos₂ g (fun n => B.isSplit _ n) W
  rw [hlo] at l1 l0
  rw [hhi] at u1 u0
  simp only [hmid, hc₁, hw₁, hc₂, hw₂, sub_zero, div_one] at d1 d0
  have s0 : ∀ t, Surjective fun x => S₀ (x, t) := fun t v =>
    mem_range_of_exists_le_of_exists_ge (p0.continuous.comp (by fun_prop))
      ⟨min 0 (v + 1 / 2), by
        rw [l0 t _ (min_le_left _ _)]; linarith [min_le_right 0 (v + 1 / 2)]⟩
      ⟨max 1 (v - 5 / 2), by
        rw [u0 t _ (le_max_left _ _)]; linarith [le_max_right 1 (v - 5 / 2)]⟩
  -- the height below the lanes is doubled, to lie strictly below the bands at the edge
  set r : ℝ × ℝ × ℝ → ℝ := fun p => min (h p) (2 * h p) with hr
  set u : ℝ × ℝ × ℝ → ℝ := fun p => S₁ (max (r p) (3 / 2) - 2, σ 1 (p.2.1, p.2.2)) with hu
  set Z : ℝ × ℝ × ℝ → ℝ := fun p =>
    min (r p) (3 / 2) + max (u p + 2) (2 + u p * (1 / 2)) - 3 / 2 with hZ
  set x' : ℝ × ℝ × ℝ → ℝ := fun p => fibreInverse S₀ (Z p, σ 0 (p.2.1, p.2.2)) with hx'
  set H : ℝ × ℝ × ℝ → ℝ := fun p => x' p + ramp 3 4 (Z p) * (1 / 2) with hH
  have hσ : ∀ l ≤ 1, IsPiecewiseAffine fun p : ℝ × ℝ × ℝ => σ l (p.2.1, p.2.2) := fun l hl =>
    (F.time l hl).comp ((IsPiecewiseAffine.fst.comp IsPiecewiseAffine.snd).prodMk
      (IsPiecewiseAffine.snd.comp IsPiecewiseAffine.snd))
  have c₀ : ∀ v : ℝ, IsPiecewiseAffine fun _ : ℝ × ℝ × ℝ => v := fun v =>
    IsPiecewiseAffine.const v
  have pr : IsPiecewiseAffine r := F.height.min (F.height.const_mul 2)
  have pu : IsPiecewiseAffine u := p1.comp (((pr.max (c₀ _)).sub (c₀ _)).prodMk (hσ 1 le_rfl))
  have pZ : IsPiecewiseAffine Z :=
    ((pr.min (c₀ _)).add ((pu.add (c₀ _)).max ((c₀ _).add (pu.mul_const _)))).sub (c₀ _)
  have pH : IsPiecewiseAffine H :=
    ((isPiecewiseAffine_fibreInverse p0 m0 s0).comp (pZ.prodMk (hσ 0 zero_le_one))).add
      (((isPiecewiseAffine_ramp 3 4).comp pZ).mul_const _)
  have mr : ∀ y z, StrictMono fun x => r (x, y, z) := fun y z x x' hx =>
    lt_min ((min_le_left _ _).trans_lt (F.height_mono y z hx))
      ((min_le_right _ _).trans_lt (by
        have := F.height_mono y z hx
        simp only at this
        linarith))
  have ulow : ∀ p, r p ≤ 3 / 2 → u p = -1 := fun p hp => by
    simp only [hu, max_eq_right hp, l1 _ _ (show (3 / 2 : ℝ) - 2 ≤ 0 by norm_num)]
    norm_num
  have uge : ∀ p, -1 ≤ u p := fun p => by
    have := (m1 (σ 1 (p.2.1, p.2.2))).monotone
      (show (3 / 2 : ℝ) - 2 ≤ max (r p) (3 / 2) - 2 by linarith [le_max_right (r p) (3 / 2)])
    change S₁ _ ≤ S₁ _ at this
    rw [l1 _ _ (show (3 / 2 : ℝ) - 2 ≤ 0 by norm_num)] at this
    simp only [hu]
    linarith
  have mZ : ∀ y z, StrictMono fun x => Z (x, y, z) := fun y z x x' hx => by
    have e := mr y z hx
    simp only at e
    have hu' : u (x, y, z) ≤ u (x', y, z) :=
      (m1 (σ 1 (y, z))).monotone (sub_le_sub_right (max_le_max e.le le_rfl) 2)
    simp only [hZ]
    rcases lt_or_ge (r (x, y, z)) (3 / 2) with h₁ | h₁
    · have : min (r (x, y, z)) (3 / 2) < min (r (x', y, z)) (3 / 2) := by grind
      have := max_le_max (show u (x, y, z) + 2 ≤ u (x', y, z) + 2 by linarith)
        (show 2 + u (x, y, z) * (1 / 2) ≤ 2 + u (x', y, z) * (1 / 2) by linarith)
      linarith
    · rw [min_eq_right h₁, min_eq_right (h₁.trans e.le)]
      have : u (x, y, z) < u (x', y, z) := by
        refine m1 (σ 1 (y, z)) ?_
        rw [max_eq_left h₁, max_eq_left (h₁.trans e.le)]
        linarith
      have := max_lt_max (show u (x, y, z) + 2 < u (x', y, z) + 2 by linarith)
        (show 2 + u (x, y, z) * (1 / 2) < 2 + u (x', y, z) * (1 / 2) by linarith)
      linarith
  have ex : ∀ p, S₀ (x' p, σ 0 (p.2.1, p.2.2)) = Z p := fun p => apply_fibreInverse s0 _ _
  have mH : ∀ y z, StrictMono fun x => H (x, y, z) := fun y z x w hx => by
    have e := mZ y z hx
    simp only at e
    have h₁ : x' (x, y, z) < x' (w, y, z) := (m0 (σ 0 (y, z))).lt_iff_lt.1 (by
      have := ex (x, y, z); have := ex (w, y, z); simp only at *; linarith)
    have := monotone_ramp (by norm_num : (3 : ℝ) < 4) e.le
    simp only [hH]
    linarith
  have lX := StepSequence.length_gens_box_nil X g
  have lW := StepSequence.length_gens_nil_box g W
  have hlen : ∀ l, laneLength X (StepSequence.box (.nil (f := g)) W) l =
      laneLength (X.box (.nil (f := g))) W l := fun l => by
    simp only [laneLength, lX, lW]
  -- below both lanes
  have H₀ : ∀ y z, H (0, y, z) < 0 := fun y z => by
    have e : r (0, y, z) = -1 := by
      simp only [hr, F.height_le y z 0 le_rfl]; norm_num
    have eZ : Z (0, y, z) = -1 := by
      simp only [hZ, e, ulow _ (e.trans_le (by norm_num))]; norm_num
    have ex0 : x' (0, y, z) = -(1 / 2) := (m0 (σ 0 (y, z))).injective (by
      have := ex (0, y, z)
      simp only at this ⊢
      rw [this, l0 _ _ (by norm_num), eZ]
      norm_num)
    simp only [hH, eZ, ex0, ramp_of_le (by norm_num : (3 : ℝ) < 4) (by norm_num : (-1 : ℝ) ≤ 3)]
    norm_num
  -- above both lanes
  have H₁ : ∀ y z, 3 < H (1, y, z) := fun y z => by
    have e : r (1, y, z) = 7 / 2 := by
      simp only [hr, F.height_ge y z 1 le_rfl]; norm_num
    have eu : u (1, y, z) = 4 := by
      simp only [hu, e]
      rw [max_eq_left (by norm_num : (3 / 2 : ℝ) ≤ 7 / 2), u1 _ _ (by norm_num)]
      norm_num
    have eZ : Z (1, y, z) = 6 := by
      simp only [hZ, e, eu]; norm_num
    have ex0 : x' (1, y, z) = 7 / 2 := (m0 (σ 0 (y, z))).injective (by
      have := ex (1, y, z)
      simp only at this ⊢
      rw [this, u0 _ _ (by norm_num), eZ]
      norm_num)
    simp only [hH, eZ, ex0, ramp_of_ge (by norm_num : (3 : ℝ) < 4) (by norm_num : (4 : ℝ) ≤ 6)]
    norm_num
  obtain ⟨ε, hε, hε2, hst⟩ := F.steady
  have Hst : ∀ x y z, H (x, y, z) = H (x, y, max ε (min (1 - ε) z)) := fun x y z => by
    simp only [hH, hx', hZ, hu, hr]
    rw [(hst y z).1 x, (hst y z).2 1 le_rfl, (hst y z).2 0 zero_le_one]
  obtain ⟨h', σ', F', hmov, hsh⟩ := exists_laneFrame_of_cube (X := X)
    (Y := StepSequence.box (.nil (f := g)) W) glyph (H := H) (τ := σ) pH
    (fun y _ z _ => (mH y z).strictMonoOn _) (fun y _ z _ => H₀ y z) (fun y _ z _ => H₁ y z)
    F.time (fun l hl z _ => (F.time_anti l hl z).strictAntiOn _)
    (fun l hl z _ => by rw [hlen]; exact F.time_zero l hl z)
    (fun l hl z _ => F.time_one l hl z)
    ⟨ε, hε, hε2, fun y _ z _ => ⟨fun x _ => Hst x y z, fun l hl => (hst y z).2 l hl⟩⟩
  refine ⟨h', σ', F', fun q hq => ?_, fun l hl y e => ?_⟩
  · rw [hmov q hq, laneMovie_apply]
    set p : ℝ × ℝ × ℝ := (q 0, q 1, q 2)
    set t₁ := σ 1 (q 1, q 2)
    set t₀ := σ 0 (q 1, q 2)
    have eW : StepSequence.box (.nil (f := g)) W = W.whiskerLeft g := StepSequence.nil_box g W
    have key := threeBands (X := X) (Y := (.nil : StepSequence G g g)) glyph
      (κ := W.drawingAt glyph t₀)
      (N := (StepSequence.box (.nil (f := g)) W).drawingAt glyph t₀)
      (S := fun x => S₀ (x, t₀)) (m0 t₀)
      (fun x hx => by rw [u0 _ x hx]; ring) (t₀ := t₀) (t₁ := t₁)
      (fun x => by rw [eW, d0 t₀ x]; rfl)
      (r := r p) (u := u p) (Z := Z p) (x := x' p)
      (fun hp => by simp only [hZ, ulow p hp.le, min_eq_left hp.le]; norm_num)
      (fun hp => by
        refine ⟨fun h₁ => ?_, fun h₁ => ?_⟩
        · simp only [hZ, min_eq_right hp]
          rw [max_eq_left (by linarith)]; ring
        · simp only [hZ, min_eq_right hp]
          rw [max_eq_right (by linarith)]
          exact ⟨by linarith [uge p], by linarith⟩)
      (ex p)
    have eH : H p = x' p + ramp 3 4 (Z p) / 2 := by simp only [hH]; ring
    rw [eH, ← key]
    rcases lt_or_ge (h p) (3 / 2) with h₁ | h₁
    · rw [if_neg (not_le.2 h₁), if_neg (not_le.2 ((min_le_left _ _).trans_lt h₁))]
      rcases le_total 0 (h p) with h₂ | h₂
      · rw [show r p = h p from min_eq_left (by linarith)]
      · rw [(W.drawingAt_outside glyph _ _).2 ((min_le_left _ _).trans h₂),
          (W.drawingAt_outside glyph _ _).2 h₂]
    · have er : r p = h p := min_eq_left (by linarith)
      rw [if_pos h₁, if_pos (h₁.trans_eq er.symm)]
      have eu : u p = S₁ (h p - 2, t₁) := by simp only [hu, er, max_eq_left h₁]; rfl
      rw [eu]
      exact (d1 t₁ (h p - 2)).symm
  · rw [hsh l hl y e, hlen]
    exact stepShare_clamp_time (τ := fun v => σ l (v, if e then 1 else 0))
      (F.time_anti l hl _).antitone (F.time_zero l hl _) (F.time_one l hl _) y

namespace Presentation

variable {P : Presentation glyph}

/-- A lane ball with surfaces behind its front sequence is a lane ball with these surfaces in
front of its back sequence. -/
theorem IsLaneBall.regroup {e₁ e₂ : D.Label 3} {K K' : SurfaceWord A.data e₁ e₂}
    {U V : StepSequence G K K'} {s : 𝟙_ (DefectObj D) ⟶ P.sphere U V} {p q : ℕ → ℝ → ℝ}
    (hs : P.IsLaneBall (X.box (.nil (f := g))) W s p q) :
    P.IsLaneBall X (StepSequence.box (.nil (f := g)) W) s p q := by
  obtain ⟨δ, h, σ, hh, hn, hb, hsh⟩ := hs.exists_movie
  obtain ⟨h', σ', hh', hm, hs'⟩ := hh.exists_regroup (glyph := glyph)
  refine ⟨⟨δ, h', σ', hh', fun ρ => (hn ρ).congr_picture hm, fun r hr => ?_, fun l hl y => ?_⟩,
    hs.share_below, hs.share_above⟩
  · rw [hm r ⟨fun i => (hr.1 i).1, fun i => (hr.1 i).2⟩, hb hr]
  · exact ⟨(hs' l hl y false).trans (hsh l hl y).1, (hs' l hl y true).trans (hsh l hl y).2⟩

/-- A lane ball read on sequences over equal words. -/
theorem IsLaneBall.cast_words {j j' : SurfaceWord A.data b c} {Y : StepSequence G j j'}
    {e₁ e₂ : D.Label 3} {K K' L L' : SurfaceWord A.data e₁ e₂}
    {U V : StepSequence G K K'} {U' V' : StepSequence G L L'}
    {s : 𝟙_ (DefectObj D) ⟶ P.sphere U V} {p q : ℕ → ℝ → ℝ}
    (hs : P.IsLaneBall X Y s p q) (eK : K = L) (eK' : K' = L') (eU : HEq U U') (eV : HEq V V')
    (e : P.sphere U V = P.sphere U' V') : P.IsLaneBall X Y (s ≫ eqToHom e) p q := by
  subst eK eK'
  exact hs.cast (eq_of_heq eU) (eq_of_heq eV) e

variable (P) in
/-- The crossing with surfaces behind the front sequence is that with these surfaces in front of
the back sequence. -/
theorem crossing_box_left (hglyph : glyph.IsLineOrTurn) (X : StepSequence G f f')
    (g : SurfaceWord A.data b c) (W : StepSequence G k k')
    (e : P.sphere (((X.box (.nil (f := g))).box (.nil (f := k))).comp
          (StepSequence.box (.nil (f := f'.comp g)) W))
        ((StepSequence.box (.nil (f := f.comp g)) W).comp
          ((X.box (.nil (f := g))).box (.nil (f := k')))) =
      P.sphere ((X.box (.nil (f := g.comp k))).comp
          (StepSequence.box (.nil (f := f')) (StepSequence.box (.nil (f := g)) W)))
        ((StepSequence.box (.nil (f := f)) (StepSequence.box (.nil (f := g)) W)).comp
          (X.box (.nil (f := g.comp k'))))) :
    (P.crossing (X.box (.nil (f := g))) W).toHom ≫ eqToHom e =
      (P.crossing X (StepSequence.box (.nil (f := g)) W)).toHom := by
  have lX := StepSequence.length_gens_box_nil X g
  have lW := StepSequence.length_gens_nil_box g W
  have ea : ∀ (u : SurfaceWord A.data a b) (v : SurfaceWord A.data c d),
      (u.comp g).comp v = u.comp (g.comp v) := fun u v => SurfaceWord.comp_assoc u g v
  have hX : ∀ v : SurfaceWord A.data c d, HEq ((X.box (.nil (f := g))).box (.nil (f := v)))
      (X.box (.nil (f := g.comp v))) := fun v =>
    StepSequence.box_assoc X (.nil (f := g)) (.nil (f := v))
  have hW : ∀ u : SurfaceWord A.data a b, HEq (StepSequence.box (.nil (f := u.comp g)) W)
      (StepSequence.box (.nil (f := u)) (StepSequence.box (.nil (f := g)) W)) := fun u =>
    StepSequence.box_assoc (.nil (f := u)) (.nil (f := g)) W
  refine IsLaneBall.eq
    ((((P.isLaneBall_crossing hglyph (X.box (.nil (f := g))) W).regroup).cast_words (ea _ _)
      (ea _ _) (StepSequence.comp_heq (ea _ _) (ea _ _) (ea _ _) (hX _) (hW _))
      (StepSequence.comp_heq (ea _ _) (ea _ _) (ea _ _) (hW _) (hX _)) e).congr
      (fun l _ t => ?_) fun l _ t => ?_)
    (P.isLaneBall_crossing hglyph X (StepSequence.box (.nil (f := g)) W))
  all_goals simp only [crossingShare, lX, lW]

end Presentation

end DefectTQFT

end
