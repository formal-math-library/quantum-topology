/-
Balls put between the hemispheres of a filling.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.Absorption.Defs
import Canon.Lemmas.FurtherTheory.FRSGluing.ArcReading
import Canon.Lemmas.FurtherTheory.FRSGluing.BallAbsorption
import Canon.Lemmas.FurtherTheory.FRSGluing.PushOff

/-!
# Balls as lenses between the hemispheres

In the gluing of a filling with a gluing cobordism the balls that fill the spheres of a twice cut
surface are put as lenses between the identified hemispheres, and the filling is pushed off them.

## Main definitions

* `FurtherTheory.FRSGluing.Matches T P σ`: the caps of `P` are the hemispheres of `T`.
* `FurtherTheory.FRSGluing.lensMap`: the map of the filling and the balls.

## Main results

* `FurtherTheory.FRSGluing.lensMap_eq_iff`: the points that are identified.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR Manifold Set Filter Topology
open DefectTQFT.FRS
open DefectTQFT.RoundSphere
open DefectTQFT.RoundSheets (spacePoint)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FurtherTheory.FRSGluing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E S H : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ} {U U' : ι → C}

/-- The caps of `P` are the hemispheres of the twice cut surface. -/
def Matches (T : TwiceCut E f ε U U' S H) (P : ArcPairs S) (σ : ι ≃ Fin P.num) : Prop :=
  ∀ i b, ∀ p ∈ hemisphere b, P.cap (σ i) b p = T.cap i b (ofSpace p)

/-- The point of the hemisphere `b` over the first two coordinates of a point of the ball. -/
def lensPoint (b : Bool) (q : ℝ × ℝ × ℝ) : S2 :=
  ofSpace (capPoint b !₂[q.1, q.2.1])

theorem capPoint_mem_hemisphere {b : Bool} {q : ℝ × ℝ × ℝ} (hq : q ∈ roundBall) :
    capPoint b !₂[q.1, q.2.1] ∈ hemisphere b := by
  have hq' : q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 ≤ 1 := hq
  have h := Real.sq_sqrt (show 0 ≤ 1 - (q.1 ^ 2 + q.2.1 ^ 2) by nlinarith [sq_nonneg q.2.2])
  have hs := side_mul_self b
  refine ⟨?_, ?_⟩
  · show q.1 ^ 2 + q.2.1 ^ 2 + (side b * √(1 - (q.1 ^ 2 + q.2.1 ^ 2))) ^ 2 = 1
    rw [mul_pow, h, pow_two (side b), hs]
    ring
  · show 0 ≤ side b * (side b * √(1 - (q.1 ^ 2 + q.2.1 ^ 2)))
    rw [← mul_assoc, hs, one_mul]
    exact Real.sqrt_nonneg _

theorem spacePoint_lensPoint {b : Bool} {q : ℝ × ℝ × ℝ} (hq : q ∈ roundBall) :
    spacePoint (lensPoint b q) = (q.1, q.2.1, side b * √(1 - (q.1 ^ 2 + q.2.1 ^ 2))) :=
  spacePoint_ofSpace_of_sqLength (p := capPoint b !₂[q.1, q.2.1])
    (capPoint_mem_hemisphere hq).1

theorem height_lensPoint {b : Bool} {q : ℝ × ℝ × ℝ} (hq : q ∈ roundBall) :
    height (lensPoint b q) = side b * √(1 - (q.1 ^ 2 + q.2.1 ^ 2)) :=
  congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (spacePoint_lensPoint hq)

theorem height_lensPoint_nonneg {b : Bool} {q : ℝ × ℝ × ℝ} (hq : q ∈ roundBall) :
    0 ≤ side b * height (lensPoint b q) := by
  rw [height_lensPoint hq, ← mul_assoc, side_mul_self, one_mul]
  exact Real.sqrt_nonneg _

/-- A point of the ball is not higher than the hemisphere over it. -/
theorem abs_le_height_lensPoint {b : Bool} {q : ℝ × ℝ × ℝ} (hq : q ∈ roundBall) :
    |q.2.2| ≤ |height (lensPoint b q)| := by
  have hq' : q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 ≤ 1 := hq
  rw [abs_height_eq (height_lensPoint_nonneg hq), height_lensPoint hq, ← mul_assoc, side_mul_self,
    one_mul]
  exact Real.abs_le_sqrt (by linarith)

/-- The points of the sphere are those whose height is that of the hemisphere. -/
theorem exists_spacePoint_of_abs_eq {b : Bool} {q : ℝ × ℝ × ℝ} (hq : q ∈ roundBall)
    (h : |height (lensPoint b q)| = |q.2.2|) (hb : side b * q.2.2 ≤ 0) :
    spacePoint (mirror (lensPoint b q)) = q := by
  rw [abs_height_eq (height_lensPoint_nonneg hq), height_lensPoint hq, ← mul_assoc, side_mul_self,
    one_mul] at h
  rw [spacePoint_mirror, spacePoint_lensPoint hq, h, flipZ]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  have : |q.2.2| = -(side b * q.2.2) := by
    rw [← abs_of_nonpos hb, abs_mul]
    cases b <;> simp [side]
  rw [this, mul_neg, ← mul_assoc, side_mul_self]
  ring

variable {T : TwiceCut E f ε U U' S H} {P : ArcPairs S} {σ : ι ≃ Fin P.num}

theorem Matches.cap_eq (hσ : Matches T P σ) {i : ι} {b : Bool} {u : S2}
    (hu : 0 ≤ side b * height u) : P.cap (σ i) b (spacePoint u) = T.cap i b u := by
  rw [hσ i b _ ⟨DefectTQFT.RoundSheets.sqLength_spacePoint u, hu⟩,
    DefectTQFT.RoundSheets.ofSpace_spacePoint]

/-- The identification of the caps on the sphere. -/
theorem Matches.identified_iff (hσ : Matches T P σ) {y y' : S.surface.carrier} :
    P.Identified y y' ↔ ∃ i u, 0 ≤ height u ∧
      ((y = T.cap i true u ∧ y' = T.cap i false (mirror u)) ∨
        (y' = T.cap i true u ∧ y = T.cap i false (mirror u))) := by
  have h1 : ∀ i u, 0 ≤ height u → P.cap (σ i) true (spacePoint u) = T.cap i true u ∧
      P.cap (σ i) false (flipZ (spacePoint u)) = T.cap i false (mirror u) := fun i u hu =>
    ⟨hσ.cap_eq (by simpa [side] using hu), by
      rw [← spacePoint_mirror]
      exact hσ.cap_eq (by simpa [side] using hu)⟩
  constructor
  · rintro ⟨n, p, hp, h⟩
    obtain ⟨i, rfl⟩ := σ.surjective n
    obtain ⟨u, rfl⟩ : ∃ u, spacePoint u = p := ⟨ofSpace p, spacePoint_ofSpace_of_sqLength hp.1⟩
    have hu : 0 ≤ height u := by simpa [side, height] using hp.2
    obtain ⟨e1, e2⟩ := h1 i u hu
    rw [e1, e2] at h
    exact ⟨i, u, hu, h⟩
  · rintro ⟨i, u, hu, h⟩
    obtain ⟨e1, e2⟩ := h1 i u hu
    rw [← e1, ← e2] at h
    exact ⟨σ i, _, ⟨DefectTQFT.RoundSheets.sqLength_spacePoint u,
      by simpa [side, height] using hu⟩, h⟩

variable {R R' : DecoratedSurface C} {A : DecoratedCobordism R S} {B : DecoratedCobordism R' H}
  {c d : ℝ}

/-- The lens of a ball in the collar over the caps. -/
theorem Matches.signedCollar_eq (hσ : Matches T P σ) (hc : 0 < c) (i : ι) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ roundBall) : P.signedCollar A (σ i) (-(c * q.2.2), !₂[q.1, q.2.1]) =
      A.toBordismB.outCollar (halfLineMk (c * |q.2.2|),
        T.cap i (decide (q.2.2 ≤ 0)) (lensPoint (decide (q.2.2 ≤ 0)) q)) := by
  have h1 : decide (0 ≤ -(c * q.2.2)) = decide (q.2.2 ≤ 0) := by
    refine decide_eq_decide.2 ?_
    rw [neg_nonneg, ← not_lt, ← not_lt, mul_pos_iff_of_pos_left hc]
  rw [ArcPairs.signedCollar, h1]
  refine congrArg A.toBordismB.outCollar (Prod.ext (congrArg halfLineMk ?_) ?_)
  · show |-(c * q.2.2)| = _
    rw [abs_neg, abs_mul, abs_of_pos hc]
  · exact hσ i _ _ (capPoint_mem_hemisphere hq)

variable (T P σ A B)

/-- The filling `A` pushed off the lenses and the balls of `B` put there. -/
def lensMap {X : Type} (Q : A.toBordismB.carrier → X)
    (Ψ : B.toBordismB.carrier → ι × (ℝ × ℝ × ℝ)) (d c : ℝ) :
    A.toBordismB.carrier ⊕ B.toBordismB.carrier → X :=
  Sum.elim (Q ∘ T.pieces.pushOff A.toBordismB d c) fun b =>
    Q (P.signedCollar A (σ (Ψ b).1) (-(c * (Ψ b).2.2.2), !₂[(Ψ b).2.1, (Ψ b).2.2.1]))

theorem lensPoint_spacePoint {b : Bool} {v : S2} (h : side b * height v ≤ 0) :
    lensPoint b (spacePoint v) = mirror v := by
  have hs := DefectTQFT.RoundSheets.sqLength_spacePoint v
  have hq : spacePoint v ∈ roundBall := hs.le
  have h1 : 1 - ((spacePoint v).1 ^ 2 + (spacePoint v).2.1 ^ 2) = (-(side b * height v)) ^ 2 := by
    have h2 : (spacePoint v).1 ^ 2 + (spacePoint v).2.1 ^ 2 + height v ^ 2 = 1 := hs
    linear_combination -h2 - height v ^ 2 * side_mul_self b
  refine spacePoint_injective ?_
  rw [spacePoint_lensPoint hq, spacePoint_mirror, h1, Real.sqrt_sq (by linarith)]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show side b * -(side b * height v) = -height v
  linear_combination -height v * side_mul_self b

variable {T P σ A} {B : DecoratedCobordism DecoratedSurface.empty H}
  {coupon : ∀ i, (U' i)ᘁ ⟶ U i} {Ψ : B.toBordismB.carrier → ι × (ℝ × ℝ × ℝ)} {δ : ℝ}
  {X : Type} {Q : A.toBordismB.carrier → X}

theorem lensMap_inl_outEnd {i : ι} {b : Bool} {u : S2} (hu : 0 ≤ side b * height u) :
    lensMap T P σ A B Q Ψ d c (Sum.inl (A.toBordismB.outEnd (T.cap i b u))) =
      Q (A.toBordismB.outCollar (halfLineMk (c * |height u|), T.cap i b u)) := by
  refine congrArg Q ((T.pieces.pushOff_outCollar A.toBordismB le_rfl _).trans ?_)
  rw [lensDepth_zero, show T.cap i b u = T.pieces.cap i b u from rfl, T.pieces.capHeight_cap hu]

theorem lensMap_inr_outEnd (hσ : Matches T P σ) (hc : 0 < c)
    (hB : IsArcReading T.sphere U U' coupon B Ψ δ) (i : ι) (v : S2) :
    lensMap T P σ A B Q Ψ d c (Sum.inr (B.toBordismB.outEnd (T.sphere i v))) =
      Q (A.toBordismB.outCollar (halfLineMk (c * |height v|),
        T.cap i (decide (height v ≤ 0)) (mirror v))) := by
  have h1 := hσ.signedCollar_eq (A := A) hc i (q := spacePoint v)
    (DefectTQFT.RoundSheets.sqLength_spacePoint v).le
  rw [lensPoint_spacePoint (by
    change side (decide (height v ≤ 0)) * height v ≤ 0
    rcases le_or_gt (height v) 0 with h | h
    · simp [h, side]
    · simpa [not_le.2 h, side] using h.le)] at h1
  show Q _ = _
  rw [hB.outEnd i v]
  exact congrArg Q h1

theorem decide_side_mul {h : ℝ} : side (decide (h ≤ 0)) * h ≤ 0 := by
  rcases le_or_gt h 0 with h' | h'
  · simp [h', side]
  · simpa [not_le.2 h', side] using h'.le

section Fibres

variable (hσ : Matches T P σ) (hB : IsArcReading T.sphere U U' coupon B Ψ δ)
  (hQ : ∀ a b, Q a = Q b ↔ a = b ∨ ∃ y y', a = A.toBordismB.outEnd y ∧
    b = A.toBordismB.outEnd y' ∧ P.Identified y y')
  (hc : 0 < c)
include hσ hB hQ hc

/-- Points that are identified in the twice cut surface have one image. -/
theorem lensMap_eq_of_isGlued {a b : A.toBordismB.carrier ⊕ B.toBordismB.carrier}
    (h : T.IsGlued A B a b) : lensMap T P σ A B Q Ψ d c a = lensMap T P σ A B Q Ψ d c b := by
  obtain ⟨i, s, u, hu, rfl, rfl⟩ := h
  rw [lensMap_inl_outEnd hu, lensMap_inr_outEnd hσ hc hB, height_mirror, abs_neg, mirror_mirror]
  by_cases h0 : height u = 0
  · rw [h0, abs_zero, mul_zero]
    simp only [neg_zero, le_refl, decide_true]
    cases s
    · refine (hQ _ _).2 (Or.inr ⟨_, _, rfl, rfl, hσ.identified_iff.2 ⟨i, u, h0.ge, Or.inr
        ⟨rfl, by rw [mirror_of_height_eq_zero h0]⟩⟩⟩)
    · rfl
  · rw [show decide (-height u ≤ 0) = s from ?_]
    cases s
    · have : height u < 0 := lt_of_le_of_ne (by simpa [side] using hu) h0
      simp [this]
    · simpa [side] using hu

variable (hd : 0 < d) (hm : ∀ h ∈ Icc (0 : ℝ) 1, StrictMono (lensDepth d c h))
include hd hm

omit hσ hB hQ in
/-- A point that is pushed to a depth not greater than the height lies on the end. -/
theorem eq_outEnd_of_pushOff_eq {a : A.toBordismB.carrier} {τ : ℝ} (hτ : 0 ≤ τ)
    {y : S.surface.carrier} (hy : τ ≤ c * T.pieces.capHeight y)
    (h : T.pieces.pushOff A.toBordismB d c a = A.toBordismB.outCollar (halfLineMk τ, y)) :
    a = A.toBordismB.outEnd y ∧ τ = c * T.pieces.capHeight y := by
  obtain ⟨t, ht, rfl, e⟩ := T.pieces.exists_of_pushOff_eq A.toBordismB hd hc.le hm hτ h
  have hmono := hm _ ⟨T.pieces.capHeight_nonneg y, T.pieces.capHeight_le_one y⟩
  have h0 : lensDepth d c (T.pieces.capHeight y) t ≤ lensDepth d c (T.pieces.capHeight y) 0 := by
    rw [e, lensDepth_zero]
    exact hy
  obtain rfl : t = 0 := le_antisymm (hmono.le_iff_le.1 h0) ht
  rw [lensDepth_zero] at e
  exact ⟨rfl, e.symm⟩

omit hσ hB hQ in
theorem eq_outEnd_of_pushOff_eq_outEnd {a : A.toBordismB.carrier} {y : S.surface.carrier}
    (h : T.pieces.pushOff A.toBordismB d c a = A.toBordismB.outEnd y) :
    a = A.toBordismB.outEnd y ∧ T.pieces.capHeight y = 0 := by
  obtain ⟨h1, h2⟩ := eq_outEnd_of_pushOff_eq hc hd hm le_rfl
    (mul_nonneg hc.le (T.pieces.capHeight_nonneg y)) h
  exact ⟨h1, (mul_eq_zero.1 h2.symm).resolve_left hc.ne'⟩

omit hB in
theorem exists_isGlued_of_inl_eq {a a' : A.toBordismB.carrier}
    (h : lensMap T P σ A B Q Ψ d c (Sum.inl a) = lensMap T P σ A B Q Ψ d c (Sum.inl a')) :
    a = a' ∨ ∃ x, T.IsGlued A B (Sum.inl a) x ∧ T.IsGlued A B (Sum.inl a') x := by
  rcases (hQ _ _).1 h with h | ⟨y, y', h, h', hid⟩
  · exact Or.inl (T.pieces.pushOff_injective A.toBordismB hd hc.le hm h)
  · obtain ⟨rfl, hy⟩ := eq_outEnd_of_pushOff_eq_outEnd hc hd hm h
    obtain ⟨rfl, hy'⟩ := eq_outEnd_of_pushOff_eq_outEnd hc hd hm h'
    obtain ⟨i, u, hu, hor⟩ := hσ.identified_iff.1 hid
    have h0 : height u = 0 := by
      have h1 : T.pieces.capHeight (T.cap i true u) = |height u| :=
        T.pieces.capHeight_cap (by simpa [side] using hu)
      rcases hor with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact abs_eq_zero.1 (h1.symm.trans hy)
      · exact abs_eq_zero.1 (h1.symm.trans hy')
    have hg : ∀ b, T.IsGlued A B (Sum.inl (A.toBordismB.outEnd (T.cap i b u)))
        (Sum.inr (B.toBordismB.outEnd (T.sphere i (mirror u)))) := fun b =>
      ⟨i, b, u, by simp [h0], rfl, rfl⟩
    rw [mirror_of_height_eq_zero h0] at hor
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨_, hg true, hg false⟩
    · exact Or.inr ⟨_, hg false, hg true⟩

theorem isGlued_of_inl_eq_inr {a : A.toBordismB.carrier} {b : B.toBordismB.carrier}
    (h : lensMap T P σ A B Q Ψ d c (Sum.inl a) = lensMap T P σ A B Q Ψ d c (Sum.inr b)) :
    T.IsGlued A B (Sum.inl a) (Sum.inr b) := by
  obtain ⟨i, q, hb⟩ : ∃ i q, Ψ b = (i, q) := ⟨_, _, rfl⟩
  have hq : q ∈ roundBall := (hB.range_eq.subset ⟨b, hb⟩).2
  have h1 : Q (T.pieces.pushOff A.toBordismB d c a) = Q (P.signedCollar A (σ i)
      (-(c * q.2.2), !₂[q.1, q.2.1])) := by
    simpa only [lensMap, Sum.elim_inl, Sum.elim_inr, hb, Function.comp_apply] using h
  rw [hσ.signedCollar_eq hc i hq] at h1
  set β := decide (q.2.2 ≤ 0) with hβ
  set u := lensPoint β q
  have hu := height_lensPoint_nonneg (b := β) hq
  have hcap : T.pieces.capHeight (T.cap i β u) = |height u| := T.pieces.capHeight_cap hu
  have hend : |height u| = |q.2.2| → b = B.toBordismB.outEnd (T.sphere i (mirror u)) := fun e =>
    hB.injective (hb.trans (by
      rw [hB.outEnd, exists_spacePoint_of_abs_eq hq e decide_side_mul]))
  rcases (hQ _ _).1 h1 with h1 | ⟨y, y', h1, h2, hid⟩
  · obtain ⟨rfl, e⟩ := eq_outEnd_of_pushOff_eq hc hd hm (mul_nonneg hc.le (abs_nonneg _)) (by
      rw [hcap]
      exact mul_le_mul_of_nonneg_left (abs_le_height_lensPoint hq) hc.le) h1
    rw [hcap] at e
    exact ⟨i, β, u, hu, rfl, congrArg Sum.inr (hend (mul_left_cancel₀ hc.ne' e).symm)⟩
  · obtain ⟨rfl, hy⟩ := eq_outEnd_of_pushOff_eq_outEnd hc hd hm h1
    obtain ⟨e1, rfl⟩ := Prod.ext_iff.1 (A.toBordismB.injective_outCollar h2)
    have e2 := congrArg halfLineCoord e1
    dsimp only at e2
    rw [halfLineCoord_mk_of_nonneg (mul_nonneg hc.le (abs_nonneg _)),
      halfLineCoord_mk_of_nonneg le_rfl] at e2
    have hz : q.2.2 = 0 := abs_eq_zero.1 ((mul_eq_zero.1 e2).resolve_left hc.ne')
    have hβ1 : β = true := by simp [hβ, hz]
    obtain ⟨j, v, hv, hor⟩ := hσ.identified_iff.1 hid
    have hu' := mem_polarCap_of_nonneg T.pieces.width.1 hu
    rcases hor with ⟨-, e⟩ | ⟨e, rfl⟩
    · have := (T.pieces.cap_injective i j β false u hu' (mirror v)
        (mem_polarCap_of_nonneg T.pieces.width.1 (by simpa [side] using hv)) e).2.1
      rw [hβ1] at this
      exact Bool.noConfusion this
    · obtain ⟨rfl, -, e'⟩ := T.pieces.cap_injective i j β true u hu' v
        (mem_polarCap_of_nonneg T.pieces.width.1 (by simpa [side] using hv)) e
      rw [← e'] at hy ⊢
      have h0 : height u = 0 := by
        have h3 : T.pieces.capHeight (T.cap i false (mirror u)) = |height (mirror u)| :=
          T.pieces.capHeight_cap (by rw [e']; simpa [side] using hv)
        rw [height_mirror, abs_neg] at h3
        exact abs_eq_zero.1 (h3.symm.trans hy)
      refine ⟨i, false, u, by simp [h0], by rw [mirror_of_height_eq_zero h0],
        congrArg Sum.inr (hend ?_)⟩
      rw [h0, hz]

omit hd hm in
theorem eq_of_inr_eq {b b' : B.toBordismB.carrier}
    (h : lensMap T P σ A B Q Ψ d c (Sum.inr b) = lensMap T P σ A B Q Ψ d c (Sum.inr b')) :
    b = b' := by
  obtain ⟨i, q, hb⟩ : ∃ i q, Ψ b = (i, q) := ⟨_, _, rfl⟩
  obtain ⟨i', q', hb'⟩ : ∃ i q, Ψ b' = (i, q) := ⟨_, _, rfl⟩
  have hq : q ∈ roundBall := (hB.range_eq.subset ⟨b, hb⟩).2
  have hq' : q' ∈ roundBall := (hB.range_eq.subset ⟨b', hb'⟩).2
  have h1 : Q (P.signedCollar A (σ i) (-(c * q.2.2), !₂[q.1, q.2.1])) =
      Q (P.signedCollar A (σ i') (-(c * q'.2.2), !₂[q'.1, q'.2.1])) := by
    simpa only [lensMap, Sum.elim_inr, hb, hb'] using h
  rw [hσ.signedCollar_eq hc i hq, hσ.signedCollar_eq hc i' hq'] at h1
  have hu := height_lensPoint_nonneg (b := decide (q.2.2 ≤ 0)) hq
  have hu' := height_lensPoint_nonneg (b := decide (q'.2.2 ≤ 0)) hq'
  have hz : ∀ {z : ℝ}, 0 ≤ c * |z| := mul_nonneg hc.le (abs_nonneg _)
  rcases (hQ _ _).1 h1 with h1 | ⟨y, y', h1, h2, hid⟩
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (A.toBordismB.injective_outCollar h1)
    have e3 := congrArg halfLineCoord e1
    dsimp only at e3
    rw [halfLineCoord_mk_of_nonneg hz, halfLineCoord_mk_of_nonneg hz] at e3
    have e4 := mul_left_cancel₀ hc.ne' e3
    obtain ⟨rfl, e5, e6⟩ := T.pieces.cap_injective i i' _ _ _
      (mem_polarCap_of_nonneg T.pieces.width.1 hu) _
      (mem_polarCap_of_nonneg T.pieces.width.1 hu') e2
    have e7 := congrArg spacePoint e6
    rw [spacePoint_lensPoint hq, spacePoint_lensPoint hq'] at e7
    refine hB.injective (hb.trans (hb'.trans (congrArg _ ?_)).symm)
    refine Prod.ext (congrArg Prod.fst e7).symm (Prod.ext
      (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e7).symm ?_)
    have e8 := decide_eq_decide.1 e5
    rcases le_or_gt q.2.2 0 with h0 | h0
    · rw [abs_of_nonpos h0, abs_of_nonpos (e8.1 h0)] at e4
      linarith
    · rw [abs_of_pos h0, abs_of_pos (not_le.1 fun h => not_le.2 h0 (e8.2 h))] at e4
      exact e4.symm
  · obtain ⟨e1, rfl⟩ := Prod.ext_iff.1 (A.toBordismB.injective_outCollar h1)
    obtain ⟨e1', rfl⟩ := Prod.ext_iff.1 (A.toBordismB.injective_outCollar h2)
    have key : ∀ {z : ℝ}, (halfLineMk (c * |z|) : EuclideanHalfSpace 1) = halfLineMk 0 →
        decide (z ≤ 0) = true := fun {z} e => by
      have e2 := congrArg halfLineCoord e
      rw [halfLineCoord_mk_of_nonneg hz, halfLineCoord_mk_of_nonneg le_rfl] at e2
      simp [abs_eq_zero.1 ((mul_eq_zero.1 e2).resolve_left hc.ne')]
    obtain ⟨j, v, hv, hor⟩ := hσ.identified_iff.1 hid
    have hv' : mirror v ∈ polarCap ε false :=
      mem_polarCap_of_nonneg T.pieces.width.1 (by simpa [side] using hv)
    rcases hor with ⟨-, e⟩ | ⟨-, e⟩
    · have := (T.pieces.cap_injective _ _ _ _ _ (mem_polarCap_of_nonneg T.pieces.width.1 hu') _
        hv' e).2.1
      exact absurd ((key e1').symm.trans this) (by simp)
    · have := (T.pieces.cap_injective _ _ _ _ _ (mem_polarCap_of_nonneg T.pieces.width.1 hu) _
        hv' e).2.1
      exact absurd ((key e1).symm.trans this) (by simp)

/-- **The map identifies what is identified in the twice cut surface.** -/
theorem lensMap_eq_iff (a b : A.toBordismB.carrier ⊕ B.toBordismB.carrier) :
    lensMap T P σ A B Q Ψ d c a = lensMap T P σ A B Q Ψ d c b ↔
      ∃ x, (a = x ∨ T.IsGlued A B a x) ∧ (b = x ∨ T.IsGlued A B b x) := by
  constructor
  · intro h
    rcases a with a | a <;> rcases b with b | b
    · rcases exists_isGlued_of_inl_eq hσ hQ hc hd hm h with rfl | ⟨x, h1, h2⟩
      · exact ⟨_, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨x, Or.inr h1, Or.inr h2⟩
    · exact ⟨_, Or.inr (isGlued_of_inl_eq_inr hσ hB hQ hc hd hm h), Or.inl rfl⟩
    · exact ⟨_, Or.inl rfl, Or.inr (isGlued_of_inl_eq_inr hσ hB hQ hc hd hm h.symm)⟩
    · rw [eq_of_inr_eq hσ hB hQ hc h]
      exact ⟨_, Or.inl rfl, Or.inl rfl⟩
  · rintro ⟨x, h1, h2⟩
    have key : ∀ {a}, a = x ∨ T.IsGlued A B a x →
        lensMap T P σ A B Q Ψ d c a = lensMap T P σ A B Q Ψ d c x := fun {a} h =>
      h.elim (fun h => h ▸ rfl) (lensMap_eq_of_isGlued hσ hB hQ hc)
    exact (key h1).trans (key h2).symm

end Fibres

end FurtherTheory.FRSGluing

end
