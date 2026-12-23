/-
Twist pairs in row position cut into slabs.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Twist.Standard
import Canon.Lemmas.StatementNotions.BlowDown.GraphShift
import Canon.Lemmas.FiniteTypeFoundations.QTangle.TwistedCircle
import Canon.Lemmas.Tangle.Ribbon.StackingTangles
import Canon.Lemmas.Tangle.Ribbon.FTFunctor
import Canon.Lemmas.Tangle.FramedReverse
import Canon.Lemmas.Tangle.SlabOfFace

/-!
# Twist pairs in row position cut into slabs

A twist pair in row position is cut at the two levels `3 h / 2` below and above the circle.  Below
and above, the two tangles have the same parts; between, the tangle with the circle is a model,
whose class is a hypothesis here, and the tangle without it is the turned cable beside vertical
strands.  So, after the circle is run in the sense of its sign, the two classes have a common
lower and a common upper factor.

## Main results

* `FiniteTypeFoundations.RelativeKirby.IsRowTwist.exists_factorisation_of_model`
-/

open Set Real CategoryTheory MonoidalCategory
open TangleB (RibbonCat FramedHom)
open TangleB (Curve.graphRays Curve.graphFrames Curve.spunPath)
open StatementNotions.BlowDown

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

/-- The circle moved down by `b` is the circle at the lower height. -/
theorem add_eq_ringPoint_iff (x₀ r z₀ b t : ℝ) (p : ℝ × ℝ × ℝ) :
    p + (0, 0, b) = ringPoint x₀ r z₀ t ↔ p = ringPoint x₀ r (z₀ - b) t := by
  rw [← eq_sub_iff_add_eq]
  simp [ringPoint]

variable {a k : ℕ}

variable {S : FramedTangleB a (k + 1)} {S' : FramedTangleB a k} {j : Fin (k + 1)} {ε : ℤ}
  {x₀ r z₀ h : ℝ} {cable Rc : List (ℝ × Bool)}

/-- The vertical strands of a twist pair in row position do not meet the circle. -/
theorem IsRowTwist.notMem_range_circle (hS : IsRowTwist S S' j ε x₀ r z₀ h cable Rc)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hq : q ∈ ⋃ b ∈ cable ++ Rc, Curve.graphRays S.height (fun _ => (b.1, 0)) b.2) :
    q.1 ∉ range (S.circle j) := by
  simp only [mem_iUnion] at hq
  obtain ⟨b, hb, z, -, c, -, rfl⟩ := hq
  rintro ⟨t, ht⟩
  rw [hS.circle_eq] at ht
  obtain ⟨hx, hy, -⟩ : x₀ + r * cos (2 * π * t) = b.1 ∧ r * sin (2 * π * t) = 0 ∧ z₀ = z := by
    simpa [ringPoint] using ht
  have hsin : sin (2 * π * t) = 0 := (mul_eq_zero.1 hy).resolve_left hS.pos.1.ne'
  have hcos := Real.abs_cos_eq_one_iff.2 (Real.sin_eq_zero_iff.1 hsin)
  have habs : |b.1 - x₀| = r := by
    rw [← hx, add_sub_cancel_left, abs_mul, hcos, mul_one, abs_of_pos hS.pos.1]
  rcases List.mem_append.1 hb with hb | hb
  · exact (hS.cable_mem b hb).ne habs
  · have := (hS.right_mem b hb).1
    linarith [le_abs_self (b.1 - x₀)]

/-- Run in the sense of its sign, the circle of a twist pair in row position gives the image of
the model near its height and changes nothing away from it. -/
theorem IsRowTwist.mem_reverse_iff (hS : IsRowTwist S S' j ε x₀ r z₀ h cable Rc)
    {rv : Fin (k + 1) → Bool} (hrv : ∀ l, l ≠ j → rv l = false)
    (hε : ε = if rv j then -1 else 1) (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    (|q.1.2.2 - z₀| ≤ 2 * h →
      (q ∈ (S.reverse (fun _ => false) rv).toTangleB.orientedCarrier ↔
        q ∈ ringRays x₀ r z₀ ε ∪
          ⋃ b ∈ cable ++ Rc, Curve.graphRays S.height (fun _ => (b.1, 0)) b.2)) ∧
    (h ≤ |q.1.2.2 - z₀| → (q ∈ (S.reverse (fun _ => false) rv).toTangleB.orientedCarrier ↔
      q ∈ S.toTangleB.orientedCarrier)) := by
  have hc : S.circle j = ringPoint x₀ r z₀ := funext hS.circle_eq
  have key : q ∈ (S.reverse (fun _ => false) rv).toTangleB.orientedCarrier ↔
      q ∈ ringRays x₀ r z₀ ε ∨ (q ∈ S.toTangleB.orientedCarrier ∧ q.1 ∉ range (S.circle j)) := by
    rw [mem_orientedCarrier_reverse_iff S hrv, hc, mem_ringRays_iff hS.pos.1 _ hε]
  refine ⟨fun hq => key.trans ?_, fun hq => key.trans ?_⟩
  · refine or_congr_right ?_
    constructor
    · rintro ⟨hq', hn⟩
      rcases (hS.mem_iff q hq).1 hq' with ⟨t, c, -, rfl⟩ | hV
      · exact absurd ⟨t, hS.circle_eq t⟩ hn
      · exact hV
    · exact fun hV => ⟨(hS.mem_iff q hq).2 (Or.inr hV), hS.notMem_range_circle hV⟩
  · have hn : ∀ t, q.1 ≠ ringPoint x₀ r z₀ t := fun t e => by
      rw [e, show (ringPoint x₀ r z₀ t).2.2 = z₀ from rfl, sub_self, abs_zero] at hq
      linarith [hS.pos.2.2]
    constructor
    · rintro (⟨t, c, -, rfl⟩ | ⟨hq', -⟩)
      · exact absurd rfl (hn t)
      · exact hq'
    · exact fun hq' => Or.inr ⟨hq', fun ⟨t, ht⟩ => hn t (ht.symm.trans (hS.circle_eq t))⟩

/-- A framed tangle with the parts of a twist pair in row position away from the circle is cut
at the two levels. -/
theorem IsRowTwist.exists_slabs (hS : IsRowTwist S S' j ε x₀ r z₀ h cable Rc) {a' c' : ℕ}
    (T : FramedTangleB a' c') (hh : T.height = S.height)
    (hoff : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), h ≤ |q.1.2.2 - z₀| →
      (q ∈ T.toTangleB.orientedCarrier ↔ q ∈ S.toTangleB.orientedCarrier) ∧
        (q ∈ T.framing ↔ q ∈ S.framing)) :
    ∃ (a₁ c₁ a₂ c₂ a₃ c₃ a₄ c₄ : ℕ) (A : FramedTangleB a₁ c₁) (M : FramedTangleB a₂ c₂)
      (B : FramedTangleB a₃ c₃) (AM : FramedTangleB a₄ c₄),
      A.IsSlabOf T 0 (z₀ - 3 * h / 2) ∧ M.IsSlabOf T (z₀ - 3 * h / 2) (z₀ + 3 * h / 2) ∧
      B.IsSlabOf T (z₀ + 3 * h / 2) T.height ∧ M.IsProduct A AM ∧ B.IsProduct AM T := by
  obtain ⟨-, -, hlo, hhi⟩ := hS.inside
  obtain ⟨-, -, hh0⟩ := hS.pos
  have hv : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), h ≤ |q.1.2.2 - z₀| → |q.1.2.2 - z₀| ≤ 2 * h →
      (q ∈ T.toTangleB.orientedCarrier → q.1.2.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2.1 = 0) ∧
        (q ∈ T.framing → q.2 = (0, -1, 0)) := by
    intro q hq hq'
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · rcases (hS.mem_iff q hq').1 ((hoff q hq).1.1 hm) with ⟨t, c, -, rfl⟩ | hV
      · simp only [ringPoint, sub_self, abs_zero] at hq
        linarith
      · simp only [mem_iUnion] at hV
        obtain ⟨b, -, z, -, c, -, rfl⟩ := hV
        cases b.2 <;> simp
    · rcases (hS.frame_iff q hq').1 ((hoff q hq).2.1 hm) with ⟨t, rfl⟩ | hV
      · simp only [ringPoint, sub_self, abs_zero] at hq
        linarith
      · simp only [mem_iUnion] at hV
        obtain ⟨b, -, z, -, rfl⟩ := hV
        simp
  have cut : ∀ u v ζ : ℝ, ζ ∈ Ioo u v →
      (∀ z ∈ Ioo u v, h ≤ |z - z₀| ∧ |z - z₀| ≤ 2 * h) →
      T.toTangleB.IsVerticalAt ζ ∧ T.IsFlatAt ζ := fun u v ζ hζ hz =>
    ⟨FramedTangleB.isVerticalAt_of_forall_mem_orientedCarrier_of_mem_Ioo hζ
        fun q hq hqz => (hv q (hz _ hqz).1 (hz _ hqz).2).1 hq,
      FramedTangleB.isFlatAt_of_forall_mem_framing_of_mem_Ioo hζ
        fun q hq hqz => (hv q (hz _ hqz).1 (hz _ hqz).2).2 hq⟩
  have h₁ : T.toTangleB.IsVerticalAt (z₀ - 3 * h / 2) ∧ T.IsFlatAt (z₀ - 3 * h / 2) :=
    cut (z₀ - 2 * h) (z₀ - h) _ ⟨by linarith, by linarith⟩ fun z hz =>
      ⟨le_abs.2 (Or.inr (by linarith [hz.2])), abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩
  have h₂ : T.toTangleB.IsVerticalAt (z₀ + 3 * h / 2) ∧ T.IsFlatAt (z₀ + 3 * h / 2) :=
    cut (z₀ + h) (z₀ + 2 * h) _ ⟨by linarith, by linarith⟩ fun z hz =>
      ⟨le_abs.2 (Or.inl (by linarith [hz.1])), abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩
  obtain ⟨_, _, A, hA⟩ := FramedTangleB.exists_isSlabOf_of_face (T := T) le_rfl
    (z₁ := z₀ - 3 * h / 2) (by linarith) (by rw [hh]; linarith) (Or.inl rfl) (Or.inr h₁)
  obtain ⟨_, _, M, hM⟩ := FramedTangleB.exists_isSlabOf_of_face (T := T)
    (z₀ := z₀ - 3 * h / 2) (z₁ := z₀ + 3 * h / 2) (by linarith) (by linarith)
    (by rw [hh]; linarith) (Or.inr h₁) (Or.inr h₂)
  obtain ⟨_, _, B, hB⟩ := FramedTangleB.exists_isSlabOf_of_face (T := T)
    (z₀ := z₀ + 3 * h / 2) (z₁ := T.height) (by linarith) (by rw [hh]; linarith) le_rfl
    (Or.inr h₂) (Or.inl rfl)
  obtain ⟨_, _, AM, hAM⟩ := FramedTangleB.exists_isSlabOf_of_face (T := T) le_rfl
    (z₁ := z₀ + 3 * h / 2) (by linarith) (by rw [hh]; linarith) (Or.inl rfl) (Or.inr h₂)
  exact ⟨_, _, _, _, _, _, _, _, A, M, B, AM, hA, hM, hB,
    hA.isProduct hM hAM (by linarith) (by linarith),
    hAM.isProduct hB T.isSlabOf_self (by linarith) (by rw [hh]; linarith)⟩

/-- Parts of two framed tangles at heights at which the tangles agree have the same classes. -/
theorem isClassOf_of_isSlabOf {v w : List Bool} {a₀ c₀ a₁ c₁ a₂ c₂ a₃ c₃ : ℕ}
    {T : FramedTangleB a₀ c₀} {T' : FramedTangleB a₁ c₁} {X : FramedTangleB a₂ c₂}
    {X' : FramedTangleB a₃ c₃} {u u' : ℝ} (hX : X.IsSlabOf T u u') (hX' : X'.IsSlabOf T' u u')
    (hw : T'.width = T.width)
    (hag : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q.1.2.2 ∈ Icc u u' →
      (q ∈ T'.toTangleB.orientedCarrier ↔ q ∈ T.toTangleB.orientedCarrier) ∧
        (q ∈ T'.framing ↔ q ∈ T.framing))
    {f : FramedHom v w} (hf : f.IsClassOf X) : f.IsClassOf X' := by
  obtain ⟨hXe, rfl⟩ := hf
  have hzz : ∀ p : ℝ × ℝ × ℝ, p.2.2 ∈ Icc 0 (u' - u) → (p + (0, 0, u)).2.2 ∈ Icc u u' :=
    fun p hp => ⟨by simpa using hp.1, by show p.2.2 + u ≤ u'; linarith [hp.2]⟩
  have hoc : X'.toTangleB.orientedCarrier = X.toTangleB.orientedCarrier := by
    ext ⟨p, v⟩
    rw [hX'.2.2.1, hX.2.2.1]
    exact and_congr_left fun hp => (hag _ (hzz p hp)).1
  have hfr : X'.framing = X.framing := by
    ext ⟨p, v⟩
    rw [hX'.2.2.2, hX.2.2.2]
    exact and_congr_left fun hp => (hag _ (hzz p hp)).2
  have hwX : X'.width = X.width := hX'.1.trans (hw.trans hX.1.symm)
  have hhX : X'.height = X.height := hX'.2.1.trans hX.2.1.symm
  have hcar : X'.toTangleB.carrier = X.toTangleB.carrier := by
    rw [← X'.toTangleB.image_fst_orientedCarrier, ← X.toTangleB.image_fst_orientedCarrier, hoc]
  obtain ⟨rfl, rfl⟩ := TangleB.eq_and_eq_of_carrier_eq hwX hhX hcar
  have i := TangleB.isReparam_of_orientedCarrier_eq hwX hhX hoc
  have he : X'.HasEnds v w := ⟨i.botWord_eq.trans hXe.1, i.topWord_eq.trans hXe.2⟩
  exact ⟨he, FramedHom.mk_eq_mk_of_carrier hXe he hwX.symm hhX.symm hoc.symm hfr.symm⟩

/-- **A twist pair in row position factors through the turned cable with its circle**, once the
part with the circle has the class of the model. -/
theorem IsRowTwist.exists_factorisation_of_model
    (hS : IsRowTwist S S' j ε x₀ r z₀ h cable Rc)
    (hmodel : ∀ {a' c' : ℕ} (X : FramedTangleB a' c'), X.width = S.width → X.height = 3 * h →
      X.toTangleB.orientedCarrier = ringRays x₀ r (3 * h / 2) ε ∪
        ⋃ b ∈ cable ++ Rc, Curve.graphRays (3 * h) (fun _ => (b.1, 0)) b.2 →
      X.framing = ringFrames x₀ r (3 * h / 2) h ε ∪
        ⋃ b ∈ cable ++ Rc, Curve.graphFrames (3 * h) (fun _ => (b.1, 0)) (fun _ => 0) →
      (FramedHom.stacking.tensor
        (FramedHom.stacking.real ((RibbonCat.twistWordAut (cable.map Prod.snd) ^ (-ε)).hom ≫
          RibbonCat.twistedCircle ε (cable.map Prod.snd)))
        (FramedHom.strands (Rc.map Prod.snd))).IsClassOf X) :
    ∃ (rv : Fin (k + 1) → Bool) (v t w p : List Bool)
      (L : RibbonCat.ofList v ⟶ RibbonCat.ofList w ⊗ RibbonCat.ofList p)
      (U : RibbonCat.ofList w ⊗ RibbonCat.ofList p ⟶ RibbonCat.ofList t),
      (FramedHom.stacking.real
        (L ≫ RibbonCat.twistedCircle ε w ▷ RibbonCat.ofList p ≫ U)).IsClassOf
          (S.reverse (fun _ => false) rv) ∧
      (FramedHom.stacking.real (L ≫ U)).IsClassOf S' := by
  obtain ⟨hr, hr1, hh0⟩ := hS.pos
  obtain ⟨hrx, hxW, hlo, hhi⟩ := hS.inside
  let rv : Fin (k + 1) → Bool := fun l => decide (l = j ∧ ε = -1)
  have hrv : ∀ l, l ≠ j → rv l = false := fun l hl => by simp [rv, hl]
  have hεrv : ε = if rv j then -1 else 1 := by
    rcases hS.sign with e | e <;> simp [rv, e]
  let T : FramedTangleB a (k + 1) := S.reverse (fun _ => false) rv
  have hTfr : T.framing = S.framing := S.pairs_reverse _ _
  have hToff : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), h ≤ |q.1.2.2 - z₀| →
      (q ∈ T.toTangleB.orientedCarrier ↔ q ∈ S.toTangleB.orientedCarrier) ∧
        (q ∈ T.framing ↔ q ∈ S.framing) := fun q hq =>
    ⟨(hS.mem_reverse_iff hrv hεrv q).2 hq, by rw [hTfr]⟩
  obtain ⟨_, _, _, _, _, _, _, _, A, M, B, AM, hA, hM, hB, hAM, hBT⟩ :=
    hS.exists_slabs T rfl hToff
  obtain ⟨_, _, _, _, _, _, _, _, A', M', B', AM', hA', hM', hB', hAM', hBT'⟩ :=
    hS.exists_slabs S' hS.size_eq.2 hS.off_iff
  -- the middle parts
  have hb : (0 : ℝ) ≤ z₀ - 3 * h / 2 := by linarith
  have hD : z₀ - 3 * h / 2 + 3 * h ≤ S.height := by linarith
  have hlen : z₀ + 3 * h / 2 - (z₀ - 3 * h / 2) = 3 * h := by ring
  have hmid : z₀ - (z₀ - 3 * h / 2) = 3 * h / 2 := by ring
  have hwin : ∀ p : ℝ × ℝ × ℝ, p.2.2 ∈ Icc 0 (3 * h) →
      |(p + (0, 0, z₀ - 3 * h / 2)).2.2 - z₀| ≤ 2 * h := fun p hp => by
    show |p.2.2 + (z₀ - 3 * h / 2) - z₀| ≤ 2 * h
    exact abs_le.2 ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hring : ∀ t, (ringPoint x₀ r (3 * h / 2) t).2.2 ∈ Icc (0 : ℝ) (3 * h) := fun t =>
    ⟨by show (0 : ℝ) ≤ 3 * h / 2; linarith, by show 3 * h / 2 ≤ 3 * h; linarith⟩
  have hMcl := hmodel M hM.1 (hM.2.1.trans hlen) ?_ ?_
  rotate_left
  · ext ⟨p, v⟩
    rw [hM.2.2.1, hlen]
    constructor
    · rintro ⟨hq, hp⟩
      rcases ((hS.mem_reverse_iff hrv hεrv _).1 (hwin p hp)).1 hq with ⟨t, c, hc, e⟩ | hV
      · obtain ⟨e1, rfl⟩ := Prod.mk.inj e
        rw [add_eq_ringPoint_iff, hmid] at e1
        exact Or.inl ⟨t, c, hc, by rw [e1]⟩
      · simp only [mem_iUnion] at hV
        obtain ⟨b, hbm, hV⟩ := hV
        exact Or.inr (mem_biUnion hbm ((mem_graphRays_shift hb hD _ _ p v).1 ⟨hV, hp⟩))
    · rintro (⟨t, c, hc, e⟩ | hV)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        refine ⟨((hS.mem_reverse_iff hrv hεrv _).1 (hwin _ (hring t))).2 ?_, hring t⟩
        exact Or.inl ⟨t, c, hc, Prod.ext
          ((add_eq_ringPoint_iff ..).2 (by rw [hmid])) rfl⟩
      · simp only [mem_iUnion] at hV
        obtain ⟨b, hbm, hV⟩ := hV
        obtain ⟨hq, hp⟩ := (mem_graphRays_shift hb hD (fun _ => (b.1, 0)) _ p v).2 hV
        exact ⟨((hS.mem_reverse_iff hrv hεrv _).1 (hwin p hp)).2
          (Or.inr (mem_biUnion hbm hq)), hp⟩
  · ext ⟨p, v⟩
    rw [hM.2.2.2, hlen, hTfr]
    constructor
    · rintro ⟨hq, hp⟩
      rcases (hS.frame_iff _ (hwin p hp)).1 hq with ⟨t, e⟩ | hV
      · obtain ⟨e1, rfl⟩ := Prod.mk.inj e
        rw [add_eq_ringPoint_iff, hmid] at e1
        exact Or.inl ⟨t, by rw [e1]⟩
      · simp only [mem_iUnion] at hV
        obtain ⟨b, hbm, hV⟩ := hV
        exact Or.inr (mem_biUnion hbm ((mem_graphFrames_shift hb hD _ _ p v).1 ⟨hV, hp⟩))
    · rintro (⟨t, e⟩ | hV)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        refine ⟨(hS.frame_iff _ (hwin _ (hring t))).2 ?_, hring t⟩
        exact Or.inl ⟨t, Prod.ext ((add_eq_ringPoint_iff ..).2 (by rw [hmid])) rfl⟩
      · simp only [mem_iUnion] at hV
        obtain ⟨b, hbm, hV⟩ := hV
        obtain ⟨hq, hp⟩ :=
          (mem_graphFrames_shift hb hD (fun _ => (b.1, 0)) (fun _ => 0) p v).2 hV
        exact ⟨(hS.frame_iff _ (hwin p hp)).2 (Or.inr (mem_biUnion hbm hq)), hp⟩
  let φ : ℝ → ℝ := fun z => twistPhase (-ε) z₀ h (z + (z₀ - 3 * h / 2))
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ :=
    contDiff_const.mul (smoothTransition.contDiff.comp
      ((((contDiff_id.add contDiff_const).sub contDiff_const).div_const h |>.add
        contDiff_const).div_const 2))
  have hφ0 : φ 0 = 0 := by
    show 2 * π * _ * smoothTransition _ = 0
    rw [smoothTransition.zero_of_nonpos, mul_zero]
    field_simp
    linarith
  have hφ1 : φ (3 * h) = ((-ε : ℤ) : ℝ) * (2 * π) := by
    show 2 * π * _ * smoothTransition _ = _
    rw [smoothTransition.one_of_one_le]
    · ring
    · field_simp
      linarith
  have hM'cl := FramedHom.isClassOf_tensor_twistWordAut_zpow_of_sets (X := M') (Lc := [])
    (cable := cable) (Rc := Rc) (x₀ := x₀) (R := r) (H := 3 * h) (φ := φ) (k := -ε)
    hS.sorted (by simp) hS.cable_mem
    (fun q hq => by rw [hM'.1, hS.size_eq.1]; exact hS.right_mem q hq) hr hr1.le hrx
    (by rw [hM'.1, hS.size_eq.1]; exact hxW) (by linarith) (hM'.2.1.trans hlen) hφ hφ0 hφ1 ?_ ?_
  rotate_left
  · ext ⟨p, v⟩
    rw [hM'.2.2.1, hlen, List.nil_append]
    constructor
    · rintro ⟨hq, hp⟩
      rcases (hS.twisted_iff _ (hwin p hp)).1 hq with hV | hV <;>
        simp only [mem_iUnion] at hV <;> obtain ⟨b, hbm, hV⟩ := hV
      · exact Or.inl (mem_biUnion hbm ((mem_graphRays_shift hb hD _ _ p v).1 ⟨hV, hp⟩))
      · exact Or.inr (mem_biUnion hbm ((mem_graphRays_shift hb hD _ _ p v).1 ⟨hV, hp⟩))
    · rintro (hV | hV) <;> simp only [mem_iUnion] at hV <;> obtain ⟨b, hbm, hV⟩ := hV
      · obtain ⟨hq, hp⟩ := (mem_graphRays_shift hb hD (fun _ => (b.1, 0)) _ p v).2 hV
        exact ⟨(hS.twisted_iff _ (hwin p hp)).2 (Or.inl (mem_biUnion hbm hq)), hp⟩
      · obtain ⟨hq, hp⟩ := (mem_graphRays_shift hb hD
          (Curve.spunPath x₀ b.1 (twistPhase (-ε) z₀ h)) _ p v).2 hV
        exact ⟨(hS.twisted_iff _ (hwin p hp)).2 (Or.inr (mem_biUnion hbm hq)), hp⟩
  · ext ⟨p, v⟩
    rw [hM'.2.2.2, hlen, List.nil_append]
    constructor
    · rintro ⟨hq, hp⟩
      rcases (hS.twisted_frame_iff _ (hwin p hp)).1 hq with hV | hV <;>
        simp only [mem_iUnion] at hV <;> obtain ⟨b, hbm, hV⟩ := hV
      · exact Or.inl (mem_biUnion hbm ((mem_graphFrames_shift hb hD _ _ p v).1 ⟨hV, hp⟩))
      · exact Or.inr (mem_biUnion hbm ((mem_graphFrames_shift hb hD _ _ p v).1 ⟨hV, hp⟩))
    · rintro (hV | hV) <;> simp only [mem_iUnion] at hV <;> obtain ⟨b, hbm, hV⟩ := hV
      · obtain ⟨hq, hp⟩ :=
          (mem_graphFrames_shift hb hD (fun _ => (b.1, 0)) (fun _ => 0) p v).2 hV
        exact ⟨(hS.twisted_frame_iff _ (hwin p hp)).2 (Or.inl (mem_biUnion hbm hq)), hp⟩
      · obtain ⟨hq, hp⟩ := (mem_graphFrames_shift hb hD
          (Curve.spunPath x₀ b.1 (twistPhase (-ε) z₀ h)) (twistPhase (-ε) z₀ h) p v).2 hV
        exact ⟨(hS.twisted_frame_iff _ (hwin p hp)).2 (Or.inr (mem_biUnion hbm hq)), hp⟩
  erw [FramedHom.stacking.strands_nil_tensor] at hM'cl
  -- the lower and the upper parts
  have hAe : A.HasEnds T.botWord (cable.map Prod.snd ++ Rc.map Prod.snd) :=
    ⟨hAM.1.botWord_eq.symm.trans hBT.1.botWord_eq.symm,
      hAM.1.botWord_eq_topWord.symm.trans hMcl.1.1⟩
  have hBe : B.HasEnds (cable.map Prod.snd ++ Rc.map Prod.snd) T.topWord :=
    ⟨hBT.1.botWord_eq_topWord.trans (hAM.1.topWord_eq.trans hMcl.1.2),
      hBT.1.topWord_eq.symm⟩
  have hA'cl : (FramedHom.mk A hAe).IsClassOf A' :=
    isClassOf_of_isSlabOf hA hA' hS.size_eq.1 (fun q hq => by
      have hz : h ≤ |q.1.2.2 - z₀| := le_abs.2 (Or.inr (by linarith [hq.2]))
      exact ⟨(hS.off_iff q hz).1.trans (hToff q hz).1.symm,
        (hS.off_iff q hz).2.trans (hToff q hz).2.symm⟩) (FramedHom.isClassOf_mk A hAe)
  have hB'cl : (FramedHom.mk B hBe).IsClassOf B' := by
    have eT : T.height = S'.height := hS.size_eq.2.symm
    refine isClassOf_of_isSlabOf hB (eT ▸ hB') hS.size_eq.1 (fun q hq => ?_)
      (FramedHom.isClassOf_mk B hBe)
    have hz : h ≤ |q.1.2.2 - z₀| := le_abs.2 (Or.inl (by linarith [hq.1]))
    exact ⟨(hS.off_iff q hz).1.trans (hToff q hz).1.symm,
      (hS.off_iff q hz).2.trans (hToff q hz).2.symm⟩
  have hbij := FramedHom.stacking.bijective_real FramedHom.stacking.exists_wordClass_eq
    FramedHom.stacking.ofWord_eq_of_wordClass_eq
  obtain ⟨L₀, hL₀⟩ := (hbij (RibbonCat.ofList T.botWord)
    (RibbonCat.ofList (cable.map Prod.snd) ⊗ RibbonCat.ofList (Rc.map Prod.snd))).2
      (FramedHom.mk A hAe)
  obtain ⟨U₀, hU₀⟩ := (hbij
    (RibbonCat.ofList (cable.map Prod.snd) ⊗ RibbonCat.ofList (Rc.map Prod.snd))
    (RibbonCat.ofList T.topWord)).2 (FramedHom.mk B hBe)
  let θ := (RibbonCat.twistWordAut (cable.map Prod.snd) ^ (-ε)).hom
  let C := RibbonCat.twistedCircle ε (cable.map Prod.snd)
  let pR := RibbonCat.ofList (Rc.map Prod.snd)
  refine ⟨rv, T.botWord, T.topWord, cable.map Prod.snd, Rc.map Prod.snd, L₀ ≫ θ ▷ pR, U₀, ?_, ?_⟩
  · have e : (L₀ ≫ θ ▷ pR) ≫ C ▷ pR ≫ U₀ = (L₀ ≫ (θ ≫ C) ▷ pR) ≫ U₀ := by
      simp [MonoidalCategory.comp_whiskerRight]
    rw [e, FramedHom.stacking.real_comp, FramedHom.stacking.real_comp,
      FramedHom.stacking.real_whiskerRight, hL₀, hU₀]
    exact FramedHom.stacking.isClassOf_comp
      (FramedHom.stacking.isClassOf_comp (FramedHom.isClassOf_mk A hAe) hMcl hAM)
      (FramedHom.isClassOf_mk B hBe) hBT
  · rw [FramedHom.stacking.real_comp, FramedHom.stacking.real_comp,
      FramedHom.stacking.real_whiskerRight, hL₀, hU₀]
    exact FramedHom.stacking.isClassOf_comp
      (FramedHom.stacking.isClassOf_comp hA'cl hM'cl hAM') hB'cl hBT'

end FiniteTypeFoundations.RelativeKirby

end
