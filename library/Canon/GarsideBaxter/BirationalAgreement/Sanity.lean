import Canon.GarsideBaxter.BirationalAgreement
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Tests of birational equality in a chart

A birational self-map of the torus is the same as one with a rational inverse on both sides:
`isBirationalSelfMap_of_inverse` gives the dominance back from an inverse, and squaring, constants
and the shift of infinitely many coordinates are no birational maps.

The main example is the moduli space of three distinct points of the affine line up to affine
maps, with the coordinate `(c - a) / (b - a)`: the cyclic shift of the points is `x ↦ 1 / (1 - x)`
and is neither the identity nor defined on all of the torus.
-/

namespace GarsideBaxter.BirationalSanity

open MvPolynomial

/-- Three distinct points of the affine line. -/
abbrev Triple (K : Type) [Field K] : Type :=
  {v : Fin 3 → K // v 0 ≠ v 1 ∧ v 1 ≠ v 2 ∧ v 2 ≠ v 0}

/-- Two triples differ by an affine map. -/
def IsAffineImage (K : Type) [Field K] (v w : Triple K) : Prop :=
  ∃ s t : K, s ≠ 0 ∧ ∀ i, w.1 i = s * v.1 i + t

/-- The ratio that is the coordinate of a triple. -/
def HasRatio (K : Type) [Field K] (v : Triple K) (x : Unit → K) : Prop :=
  v.1 2 - v.1 0 = x () * (v.1 1 - v.1 0)

/-- The cyclic shift of a triple. -/
def IsShift (K : Type) [Field K] (v w : Triple K) : Prop :=
  ∀ i, w.1 i = v.1 (i + 1)

/-- The objects of a torus chart: its points. -/
abbrev TorusPoint (K : Type) [Field K] : Type :=
  {x : Unit → K // x () ≠ 0}

/-- A point is its own coordinate. -/
def IsCoordinate (K : Type) [Field K] (a : TorusPoint K) (x : Unit → K) : Prop :=
  a.1 = x

/-- A field of characteristic zero has a point outside the zeros of every non-zero polynomial:
the variables in the rational functions. -/
theorem generic_point (I : Type) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (x : I → K),
      (∀ i, x i ≠ 0) ∧ ∀ p : MvPolynomial I ℚ, p ≠ 0 → MvPolynomial.aeval x p ≠ 0 := by
  have hinj := IsFractionRing.injective (MvPolynomial I ℚ) (FractionRing (MvPolynomial I ℚ))
  have : CharZero (FractionRing (MvPolynomial I ℚ)) :=
    charZero_of_injective_ringHom
      (f := (algebraMap (MvPolynomial I ℚ) (FractionRing (MvPolynomial I ℚ))).comp C)
      (hinj.comp (C_injective I ℚ))
  refine ⟨_, inferInstance, this, fun i => algebraMap (MvPolynomial I ℚ) _ (X i),
    fun i h => X_ne_zero i (hinj (h.trans (map_zero _).symm)), fun p hp h => hp (hinj ?_)⟩
  have key : algebraMap (MvPolynomial I ℚ) (FractionRing (MvPolynomial I ℚ)) =
      (MvPolynomial.aeval fun i => algebraMap (MvPolynomial I ℚ)
        (FractionRing (MvPolynomial I ℚ)) (X i)).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => (RingHom.congr_fun (RingHom.ext_rat
      ((algebraMap (MvPolynomial I ℚ) (FractionRing (MvPolynomial I ℚ))).comp C)
      (algebraMap ℚ _)) r).trans (aeval_C _ r).symm) fun i => by simp
  rw [map_zero, key]
  exact h

/-- A polynomial evaluated at quotients of polynomials is such a quotient, the denominator not
zero where theirs are not. -/
theorem exists_aeval_div {I : Type*} (N D : I → MvPolynomial I ℚ) (p : MvPolynomial I ℚ) :
    ∃ A B : MvPolynomial I ℚ, ∀ (K : Type) [Field K] [CharZero K] (x y : I → K),
      (∀ i, aeval x (D i) ≠ 0 ∧ y i = aeval x (N i) / aeval x (D i)) →
        aeval x B ≠ 0 ∧ aeval y p = aeval x A / aeval x B := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C a, 1, fun K _ _ x y _ => by simp⟩
  | add p₁ p₂ h₁ h₂ =>
    obtain ⟨A, B, h⟩ := h₁
    obtain ⟨A', B', h'⟩ := h₂
    refine ⟨A * B' + B * A', B * B', fun K _ _ x y hy => ?_⟩
    obtain ⟨hB, hA⟩ := h K x y hy
    obtain ⟨hB', hA'⟩ := h' K x y hy
    simp only [map_add, map_mul, hA, hA']
    exact ⟨mul_ne_zero hB hB', div_add_div _ _ hB hB'⟩
  | mul_X p₁ j h₁ =>
    obtain ⟨A, B, h⟩ := h₁
    refine ⟨A * N j, B * D j, fun K _ _ x y hy => ?_⟩
    obtain ⟨hB, hA⟩ := h K x y hy
    simp only [map_mul, aeval_X, hA, (hy j).2]
    exact ⟨mul_ne_zero hB (hy j).1, div_mul_div_comm _ _ _ _⟩

/-- The textbook form of birationality gives the notion: rational maps `f` and `g`, each undoing
the other on an open set over `ℚ`. -/
theorem isBirationalSelfMap_of_inverse {I : Type} {f g : ∀ (K : Type) [Field K], (I → K) → I → K}
    {q q' : MvPolynomial I ℚ} {N D N' D' : I → MvPolynomial I ℚ} (hq : q ≠ 0) (hq' : q' ≠ 0)
    (hf : ∀ (K : Type) [Field K] [CharZero K] (x : I → K), (∀ i, x i ≠ 0) → aeval x q ≠ 0 → ∀ i,
      (aeval x (D i) ≠ 0 ∧ f K x i ≠ 0 ∧ f K x i = aeval x (N i) / aeval x (D i)) ∧
        aeval (f K x) (D' i) ≠ 0 ∧ aeval (f K x) (N' i) / aeval (f K x) (D' i) = x i)
    (hg : ∀ (K : Type) [Field K] [CharZero K] (y : I → K), (∀ i, y i ≠ 0) → aeval y q' ≠ 0 →
      (∀ i, g K y i ≠ 0) ∧ aeval (g K y) q ≠ 0 ∧ f K (g K y) = y) :
    IsBirationalSelfMap f := by
  refine ⟨fun p hp => ?_, q, N, D, N', D', hq, hf⟩
  obtain ⟨A, B, hAB⟩ := exists_aeval_div N D p
  obtain ⟨K₀, _, _, y, hy, hgen⟩ := generic_point I
  obtain ⟨hne, hqg, hfg⟩ := hg K₀ y hy (hgen q' hq')
  have hA : A ≠ 0 := fun h0 => by
    have := (hAB K₀ (g K₀ y) y fun i => ⟨(hf K₀ _ hne hqg i).1.1, by
      rw [← (hf K₀ _ hne hqg i).1.2.2, hfg]⟩).2
    rw [h0, map_zero, zero_div] at this
    exact hgen p hp this
  refine ⟨q * A, mul_ne_zero hq hA, fun K _ _ x hx h => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at h
  obtain ⟨hB, hval⟩ := hAB K x (f K x) fun i => ⟨(hf K x hx h.1 i).1.1, (hf K x hx h.1 i).1.2.2⟩
  rw [hval]
  exact div_ne_zero h.2 hB

/-- The identity is birational. -/
theorem isBirationalSelfMap_id {I : Type} : IsBirationalSelfMap (I := I) fun _ _ x => x :=
  ⟨fun p hp => ⟨p, hp, fun _ _ _ _ _ h => h⟩, 1, X, 1, X, 1, one_ne_zero,
    fun _ _ _ x hx _ i => by simpa using hx i⟩

/-- The inversion of the multiplicative group is birational. -/
theorem isBirationalSelfMap_inv {I : Type} :
    IsBirationalSelfMap (I := I) fun _ _ x i => (x i)⁻¹ :=
  isBirationalSelfMap_of_inverse (g := fun _ _ y i => (y i)⁻¹) (q := 1) (q' := 1)
    (N := 1) (D := X) (N' := 1) (D' := X) one_ne_zero one_ne_zero
    (fun _ _ _ x hx _ i => by simp [hx i])
    fun _ _ _ y hy _ => ⟨fun i => inv_ne_zero (hy i), by simp, funext fun i => inv_inv (y i)⟩

/-- The map `x ↦ (1 - x)⁻¹` is birational, with the inverse `y ↦ (y - 1) / y`. -/
theorem isBirationalSelfMap_shift :
    IsBirationalSelfMap fun _ _ (x : Unit → _) _ => (1 - x ())⁻¹ := by
  have hne : ∀ a : ℚ, a ≠ 0 → ∀ p : MvPolynomial Unit ℚ,
      MvPolynomial.eval (fun _ => (2 : ℚ)) p = a → p ≠ 0 := fun a ha p hp h0 =>
    ha (by rw [← hp, h0, map_zero])
  refine isBirationalSelfMap_of_inverse (g := fun _ _ y _ => (y () - 1) / y ())
    (q := 1 - X ()) (q' := X () - 1) (N := 1) (D := fun _ => 1 - X ())
    (N' := fun _ => X () - 1) (D' := fun _ => X ())
    (hne (-1) (by norm_num) _ (by norm_num)) (hne 1 one_ne_zero _ (by norm_num))
    (fun K _ _ x _ hq i => ?_) fun K _ _ y hy hq => ?_
  · simp only [map_sub, map_one, aeval_X] at hq
    obtain rfl : i = () := rfl
    simp only [Pi.one_apply, map_sub, map_one, aeval_X]
    refine ⟨⟨hq, inv_ne_zero hq, (one_div _).symm⟩, inv_ne_zero hq, ?_⟩
    field_simp
    ring
  · simp only [map_sub, map_one, aeval_X] at hq
    refine ⟨fun _ => div_ne_zero hq (hy ()), ?_, funext fun _ => ?_⟩
    · simp only [map_sub, map_one, aeval_X]
      rw [one_sub_div (hy ())]
      simp [hy ()]
    · have := hy ()
      rw [one_sub_div this]
      simp

/-- The cyclic shift of three points is `x ↦ (1 - x)⁻¹` in the ratio. -/
theorem cyclic_shift :
    IsBirationallyEqual (Obj := Triple) IsAffineImage HasRatio IsShift
      fun _ _ x _ => (1 - x ())⁻¹ := by
  refine ⟨isBirationalSelfMap_shift, X () - 1, fun h => ?_, fun K _ _ x hx hq => ?_⟩
  · have := congrArg (MvPolynomial.eval fun _ => (2 : ℚ)) h
    norm_num at this
  have h0 : x () ≠ 0 := hx ()
  have h1 : x () ≠ 1 := by simpa [sub_eq_zero] using hq
  refine ⟨⟨⟨![0, 1, x ()], by simp [h0, h1.symm]⟩, by simp [HasRatio]⟩,
    fun a b y ha hb => ⟨fun ⟨s, t, hs, hst⟩ => ?_, ?_⟩,
    fun a ha => ⟨⟨⟨fun i => a.1 (i + 1), by simpa using ⟨a.2.2.1, a.2.2.2, a.2.1⟩⟩,
      fun _ => rfl⟩, fun b hb => ?_, fun b b' hb hb' =>
        ⟨1, 0, one_ne_zero, fun i => by simp [hb i, hb' i]⟩⟩⟩
  · funext
    refine mul_right_cancel₀ (sub_ne_zero.2 b.2.1.symm) ?_
    simp only [HasRatio] at ha hb
    rw [← hb, hst 2, hst 1, hst 0]
    linear_combination s * ha
  · rintro rfl
    have hd : a.1 1 - a.1 0 ≠ 0 := sub_ne_zero.2 a.2.1.symm
    refine ⟨(b.1 1 - b.1 0) / (a.1 1 - a.1 0),
      b.1 0 - (b.1 1 - b.1 0) / (a.1 1 - a.1 0) * a.1 0,
      div_ne_zero (sub_ne_zero.2 b.2.1.symm) hd, fun i => ?_⟩
    simp only [HasRatio] at ha hb
    fin_cases i <;> simp <;> field_simp
    · ring
    · linear_combination (a.1 1 - a.1 0) * hb - (b.1 1 - b.1 0) * ha
  · simp only [HasRatio] at ha ⊢
    rw [hb 0, hb 1, hb 2]
    change a.1 0 - a.1 1 = (1 - x ())⁻¹ * (a.1 2 - a.1 1)
    have h1' : 1 - x () ≠ 0 := sub_ne_zero.2 h1.symm
    field_simp
    linear_combination -ha

/-- The inversion of the multiplicative group. -/
theorem inversion :
    IsBirationallyEqual (Obj := TorusPoint) (fun _ _ => Eq) IsCoordinate
      (fun _ _ a b => b.1 () = (a.1 ())⁻¹) fun _ _ x i => (x i)⁻¹ :=
  ⟨isBirationalSelfMap_inv, 1, one_ne_zero, fun _ _ _ x hx _ => ⟨⟨⟨x, hx ()⟩, rfl⟩,
    fun _ _ _ ha hb => ⟨fun e => (Eq.symm hb).trans ((congrArg Subtype.val e).symm.trans ha),
      fun e => Subtype.ext (Eq.trans ha (Eq.trans e.symm (Eq.symm hb)))⟩,
    fun a ha => ⟨⟨⟨fun _ => (a.1 ())⁻¹, inv_ne_zero a.2⟩, rfl⟩,
      fun _ hb => funext fun _ => hb.trans (congrArg (fun y => (y ())⁻¹) ha),
      fun _ _ hb hb' => Subtype.ext (funext fun _ => hb.trans hb'.symm)⟩⟩⟩

/-- If each object has one coordinate vector, two maps equal to the same correspondence agree
outside the zeros of one non-zero polynomial. -/
theorem eq_outside {I : Type} {Obj : ∀ (K : Type) [Field K], Type}
    {iso : ∀ (K : Type) [Field K], Obj K → Obj K → Prop}
    {coord : ∀ (K : Type) [Field K], Obj K → (I → K) → Prop}
    {R : ∀ (K : Type) [Field K], Obj K → Obj K → Prop}
    {f g : ∀ (K : Type) [Field K], (I → K) → I → K}
    (hcoord : ∀ (K : Type) [Field K] a x y, coord K a x → coord K a y → x = y)
    (hf : IsBirationallyEqual iso coord R f) (hg : IsBirationallyEqual iso coord R g) :
    ∃ q : MvPolynomial I ℚ, q ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (x : I → K),
      (∀ i, x i ≠ 0) → MvPolynomial.aeval x q ≠ 0 → f K x = g K x := by
  obtain ⟨-, q, hq, hf⟩ := hf
  obtain ⟨-, q', hq', hg⟩ := hg
  refine ⟨q * q', mul_ne_zero hq hq', fun K _ _ x hx h => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at h
  obtain ⟨⟨a, ha⟩, -, hR⟩ := hf K x hx h.1
  obtain ⟨b, hb⟩ := (hR a ha).1
  exact hcoord K b _ _ ((hR a ha).2.1 b hb) (((hg K x hx h.2).2.2 a ha).2.1 b hb)

/-- Birational self-maps compose. -/
theorem isBirationalSelfMap_comp {I : Type} {f g : ∀ (K : Type) [Field K], (I → K) → I → K}
    (hf : IsBirationalSelfMap f) (hg : IsBirationalSelfMap g) :
    IsBirationalSelfMap fun K _ x => g K (f K x) := by
  obtain ⟨hdom, q₁, N₁, D₁, N₁', D₁', hq₁, hf⟩ := hf
  obtain ⟨hdom', q₂, N₂, D₂, N₂', D₂', hq₂, hg⟩ := hg
  obtain ⟨q₃, hq₃, hq₃'⟩ := hdom q₂ hq₂
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨p', hp', hgp⟩ := hdom' p hp
    obtain ⟨p'', hp'', hfp⟩ := hdom p' hp'
    refine ⟨q₁ * p'', mul_ne_zero hq₁ hp'', fun K _ _ x hx h => ?_⟩
    rw [map_mul, mul_ne_zero_iff] at h
    exact hgp K _ (fun i => (hf K x hx h.1 i).1.2.1) (hfp K x hx h.2)
  choose A B hAB using fun i => exists_aeval_div N₁ D₁ (N₂ i)
  choose A' B' hAB' using fun i => exists_aeval_div N₁ D₁ (D₂ i)
  choose P Q hPQ using fun i => exists_aeval_div N₂' D₂' (N₁' i)
  choose P' Q' hPQ' using fun i => exists_aeval_div N₂' D₂' (D₁' i)
  refine ⟨q₁ * q₃, fun i => A i * B' i, fun i => B i * A' i, fun i => P i * Q' i,
    fun i => Q i * P' i, mul_ne_zero hq₁ hq₃, fun K _ _ x hx h i => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at h
  have hx' : ∀ j, f K x j ≠ 0 := fun j => (hf K x hx h.1 j).1.2.1
  have h' := hg K (f K x) hx' (hq₃' K x hx h.2)
  have e : ∀ j, aeval x (D₁ j) ≠ 0 ∧ f K x j = aeval x (N₁ j) / aeval x (D₁ j) :=
    fun j => ⟨(hf K x hx h.1 j).1.1, (hf K x hx h.1 j).1.2.2⟩
  have e' : ∀ j, aeval (g K (f K x)) (D₂' j) ≠ 0 ∧
      f K x j = aeval (g K (f K x)) (N₂' j) / aeval (g K (f K x)) (D₂' j) :=
    fun j => ⟨(h' j).2.1, (h' j).2.2.symm⟩
  obtain ⟨hB, hA⟩ := hAB i K x _ e
  obtain ⟨hB', hA'⟩ := hAB' i K x _ e
  obtain ⟨hQ, hP⟩ := hPQ i K _ _ e'
  obtain ⟨hQ', hP'⟩ := hPQ' i K _ _ e'
  have hA'0 : aeval x (A' i) ≠ 0 := fun h0 => (h' i).1.1 (by rw [hA', h0, zero_div])
  have hP'0 : aeval (g K (f K x)) (P' i) ≠ 0 := fun h0 =>
    (hf K x hx h.1 i).2.1 (by rw [hP', h0, zero_div])
  simp only [map_mul]
  refine ⟨⟨mul_ne_zero hB hA'0, (h' i).1.2.1, ?_⟩, mul_ne_zero hQ hP'0, ?_⟩
  · rw [(h' i).1.2.2, hA, hA', div_div_div_eq]
  · rw [← (hf K x hx h.1 i).2.2, hP, hP', div_div_div_eq]

/-- Birational equalities compose. -/
theorem comp {I : Type} {Obj : ∀ (K : Type) [Field K], Type}
    {iso : ∀ (K : Type) [Field K], Obj K → Obj K → Prop}
    {coord : ∀ (K : Type) [Field K], Obj K → (I → K) → Prop}
    {R R' : ∀ (K : Type) [Field K], Obj K → Obj K → Prop}
    {f g : ∀ (K : Type) [Field K], (I → K) → I → K}
    (huniq : ∀ (K : Type) [Field K] a b x, coord K a x → coord K b x → iso K a b)
    (hf : IsBirationallyEqual iso coord R f) (hg : IsBirationallyEqual iso coord R' g) :
    IsBirationallyEqual iso coord (fun K _ a c => ∃ b, R K a b ∧ R' K b c)
      fun K _ x => g K (f K x) := by
  refine ⟨isBirationalSelfMap_comp hf.1 hg.1, ?_⟩
  obtain ⟨⟨hdom, q₀, _, _, _, _, hq₀, hne⟩, q₁, hq₁, hf⟩ := hf
  obtain ⟨-, q₂, hq₂, hg⟩ := hg
  obtain ⟨q₃, hq₃, hopen⟩ := hdom q₂ hq₂
  refine ⟨q₀ * (q₁ * q₃), mul_ne_zero hq₀ (mul_ne_zero hq₁ hq₃), fun K _ _ x hx h => ?_⟩
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at h
  obtain ⟨hex, hchart, hR⟩ := hf K x hx h.2.1
  have hR' := (hg K _ (fun i => (hne K x hx h.1 i).1.2.1) (hopen K x hx h.2.2)).2.2
  refine ⟨hex, hchart, fun a ha => ?_⟩
  have himage : ∀ b c, R K a b → R' K b c → coord K c (g K (f K x)) := fun b c hb hc =>
    (hR' b ((hR a ha).2.1 b hb)).2.1 c hc
  refine ⟨?_, fun c ⟨b, hb, hbc⟩ => himage b c hb hbc,
    fun c c' ⟨b, hb, hbc⟩ ⟨b', hb', hbc'⟩ => huniq K c c' _ (himage b c hb hbc) (himage b' c' hb' hbc')⟩
  obtain ⟨b, hb⟩ := (hR a ha).1
  obtain ⟨c, hc⟩ := (hR' b ((hR a ha).2.1 b hb)).1
  exact ⟨c, b, hb, hc⟩

/-- The cyclic shift of three points is not the identity. -/
theorem cyclic_shift_ne_id :
    ¬IsBirationallyEqual (Obj := Triple) IsAffineImage HasRatio IsShift fun _ _ x => x := by
  intro h
  have hcoord : ∀ (K : Type) [Field K] (a : Triple K) (x y : Unit → K),
      HasRatio K a x → HasRatio K a y → x = y := fun K _ a x y hx hy =>
    funext fun _ => mul_right_cancel₀ (sub_ne_zero.2 a.2.1.symm) (hx.symm.trans hy)
  obtain ⟨q, hq, hEq⟩ := eq_outside hcoord cyclic_shift h
  obtain ⟨K, _, _, x, hx, hgen⟩ := generic_point Unit
  have hval := congrFun (hEq K x hx (hgen q hq)) ()
  have hp : (X () : MvPolynomial Unit ℚ) * X () - X () + 1 ≠ 0 := fun h0 => by
    have := congrArg (MvPolynomial.eval fun _ => (2 : ℚ)) h0
    norm_num at this
  refine hgen _ hp ?_
  have h1 : 1 - x () ≠ 0 := fun h1 => by
    rw [h1, inv_zero] at hval
    exact hx () hval.symm
  have := congrArg (fun y => y * (1 - x ())) hval
  simp only [inv_mul_cancel₀ h1] at this
  simp only [map_add, map_sub, map_mul, map_one, aeval_X]
  linear_combination this

/-- The isomorphisms themselves are the identity map. -/
theorem affine_image_id :
    IsBirationallyEqual (Obj := Triple) IsAffineImage HasRatio IsAffineImage fun _ _ x => x := by
  obtain ⟨-, q, hq, h⟩ := cyclic_shift
  refine ⟨isBirationalSelfMap_id, q, hq, fun K _ _ x hx hxq => ⟨(h K x hx hxq).1, (h K x hx hxq).2.1, fun a ha =>
    ⟨⟨a, 1, 0, one_ne_zero, fun i => by simp⟩, fun b hb => ?_, fun b b' hb hb' => ?_⟩⟩⟩
  · obtain ⟨s, t, -, e⟩ := hb
    simp only [HasRatio] at ha ⊢
    rw [e 0, e 1, e 2]
    linear_combination s * ha
  · obtain ⟨s, t, hs, e⟩ := hb
    obtain ⟨s', t', hs', e'⟩ := hb'
    refine ⟨s' / s, t' - s' / s * t, div_ne_zero hs' hs, fun i => ?_⟩
    rw [e i, e' i]
    field_simp
    ring

/-- Squaring is a rational map of the multiplicative group but not a birational one: `x` and `-x`
have one image. -/
theorem not_squaring :
    ¬IsBirationallyEqual (Obj := TorusPoint) (fun _ _ => Eq) IsCoordinate
      (fun _ _ a b => b.1 () = a.1 () * a.1 ()) fun _ _ x i => x i * x i := by
  rintro ⟨⟨-, q, N, D, N', D', hq, h⟩, -⟩
  obtain ⟨K, _, _, x, hx, hgen⟩ := generic_point Unit
  let σ : MvPolynomial Unit ℚ →ₐ[ℚ] MvPolynomial Unit ℚ := aeval fun i => -X i
  have hσσ : ∀ p, σ (σ p) = p := fun p => AlgHom.congr_fun (show σ.comp σ = AlgHom.id ℚ _ from
    MvPolynomial.algHom_ext fun i => by simp [σ]) p
  have hσ : ∀ p, aeval x (σ p) = aeval (fun i => -x i) p := fun p =>
    AlgHom.congr_fun (show (aeval x).comp σ = aeval (fun i => -x i) from
      MvPolynomial.algHom_ext fun i => by simp [σ]) p
  have hq' : σ q ≠ 0 := fun h0 => hq (by rw [← hσσ q, h0, map_zero])
  have h1 := (h K x hx (hgen q hq) ()).2.2
  have h2 := (h K (fun i => -x i) (fun i => neg_ne_zero.2 (hx i))
    (fun h0 => hgen _ hq' ((hσ q).trans h0)) ()).2.2
  simp only [neg_mul_neg] at h2
  have h3 : x () = -x () := h1.symm.trans h2
  exact hx () (CharZero.eq_neg_self_iff.1 h3)

/-- A constant is no birational map. -/
theorem not_constant :
    ¬IsBirationallyEqual (Obj := TorusPoint) (fun _ _ => Eq) IsCoordinate
      (fun _ _ _ b => b.1 () = 1) fun _ _ _ _ => 1 := by
  rintro ⟨⟨hdom, -⟩, -⟩
  obtain ⟨q, hq, h⟩ := hdom (X () - 1) fun h0 => by
    have := congrArg (MvPolynomial.eval fun _ => (2 : ℚ)) h0
    norm_num at this
  obtain ⟨K, _, _, x, hx, hgen⟩ := generic_point Unit
  exact h K x hx (hgen q hq) (by simp)

/-- The absolute value of a real number is no birational map, however it is continued to the other
fields: it is not rational. -/
theorem not_abs (f : ∀ (K : Type) [Field K], (Unit → K) → Unit → K)
    (hf : ∀ x : Unit → ℝ, f ℝ x () = |x ()|) :
    ¬IsBirationallyEqual (Obj := TorusPoint) (fun _ _ => Eq) IsCoordinate
      (fun K _ a b => b.1 = f K a.1) f := by
  rintro ⟨⟨-, q, N, D, N', D', hq, h⟩, -⟩
  obtain ⟨t, ht, hqt, hqt'⟩ : ∃ t : ℝ, 0 < t ∧ aeval (fun _ : Unit => t) q ≠ 0 ∧
      aeval (fun _ : Unit => -t) q ≠ 0 := by
    by_contra hno
    push Not at hno
    let σ : MvPolynomial Unit ℚ →ₐ[ℚ] MvPolynomial Unit ℚ := aeval fun i => -X i
    have hσσ : ∀ p, σ (σ p) = p := fun p => AlgHom.congr_fun (show σ.comp σ = AlgHom.id ℚ _ from
      MvPolynomial.algHom_ext fun i => by simp [σ]) p
    have hz : q * σ q = 0 := by
      refine MvPolynomial.funext_set (fun _ => Set.Ioi (0 : ℚ)) (fun _ => Set.Ioi_infinite 0)
        fun y hy => ?_
      have hy0 : (0 : ℝ) < ((y () : ℚ) : ℝ) := Rat.cast_pos.2 (hy () (Set.mem_univ _))
      have he : ∀ (r : ℚ) (p : MvPolynomial Unit ℚ),
          aeval (fun _ : Unit => ((r : ℚ) : ℝ)) p = ((MvPolynomial.eval (fun _ => r) p : ℚ) : ℝ) :=
        fun r p => by
          induction p using MvPolynomial.induction_on with
          | C a => simp
          | add a b ha hb => simp [ha, hb]
          | mul_X a i ha => simp [ha]
      have hyy : y = fun _ => y () := rfl
      rw [map_zero, map_mul, mul_eq_zero]
      rcases eq_or_ne (aeval (fun _ : Unit => ((y () : ℚ) : ℝ)) q) 0 with h0 | h0
      · left
        rw [he] at h0
        rw [hyy]
        exact_mod_cast h0
      · right
        have h1 := hno _ hy0 h0
        rw [show -((y () : ℚ) : ℝ) = (((-y ()) : ℚ) : ℝ) by push_cast; rfl, he] at h1
        rw [show MvPolynomial.eval y (σ q) = MvPolynomial.eval (fun _ => -y ()) q from
          RingHom.congr_fun (show (MvPolynomial.eval y).comp σ.toRingHom =
              MvPolynomial.eval (fun _ => -y ()) from
            MvPolynomial.ringHom_ext (fun r => by simp [σ]) fun i => by simp [σ]) q]
        exact_mod_cast h1
    rcases mul_eq_zero.1 hz with h0 | h0
    · exact hq h0
    · exact hq (by rw [← hσσ q, h0, map_zero])
  have h1 := h ℝ (fun _ => t) (fun _ => ht.ne') hqt ()
  have h2 := h ℝ (fun _ => -t) (fun _ => neg_ne_zero.2 ht.ne') hqt' ()
  have e1 : f ℝ (fun _ => t) = fun _ => t := funext fun _ => (hf _).trans (abs_of_pos ht)
  have e2 : f ℝ (fun _ => -t) = fun _ => t :=
    funext fun _ => (hf _).trans ((abs_neg t).trans (abs_of_pos ht))
  rw [e1] at h1
  rw [e2] at h2
  have h3 : t = -t := h1.2.2.symm.trans h2.2.2
  linarith

/-- The shift of infinitely many coordinates is undone by rational functions but is not dominant,
so it is no birational map. -/
theorem not_shift :
    ¬IsBirationallyEqual (I := ℕ) (Obj := fun K _ => {x : ℕ → K // ∀ i, x i ≠ 0}) (fun _ _ => Eq)
      (fun _ _ a x => a.1 = x)
      (fun _ _ a b => b.1 0 = 1 ∧ ∀ i, b.1 (i + 1) = a.1 i)
      fun _ _ x i => Nat.casesOn i 1 x := by
  rintro ⟨⟨hdom, -⟩, -⟩
  obtain ⟨q, hq, h⟩ := hdom (X 0 - 1) fun h0 => by
    have := congrArg (MvPolynomial.eval fun _ => (2 : ℚ)) h0
    norm_num at this
  obtain ⟨K, _, _, x, hx, hgen⟩ := generic_point ℕ
  exact h K x hx (hgen q hq) (by simp)

/-- In the chart of the torus on itself, the graph of a map `g` is equal to `f` exactly when `g`
maps a dense open subset over `ℚ` to the torus and is `f` there. -/
theorem torus_iff (g f : ∀ (K : Type) [Field K], (Unit → K) → Unit → K) :
    IsBirationallyEqual (Obj := TorusPoint) (fun _ _ => Eq) IsCoordinate
        (fun K _ a b => b.1 = g K a.1) f ↔
      IsBirationalSelfMap f ∧ ∃ q : MvPolynomial Unit ℚ, q ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (x : Unit → K),
        (∀ i, x i ≠ 0) → MvPolynomial.aeval x q ≠ 0 → g K x () ≠ 0 ∧ g K x = f K x := by
  constructor
  · rintro ⟨hbir, q, hq, h⟩
    refine ⟨hbir, q, hq, fun K _ _ x hx hxq => ?_⟩
    obtain ⟨⟨a, rfl : a.1 = x⟩, -, hR⟩ := h K x hx hxq
    obtain ⟨⟨b, hb⟩, hcoord, -⟩ := hR a rfl
    exact ⟨hb ▸ b.2, hb.symm.trans (hcoord b hb)⟩
  · rintro ⟨hbir, q, hq, h⟩
    refine ⟨hbir, q, hq, fun K _ _ x hx hxq => ⟨⟨⟨x, hx ()⟩, rfl⟩,
      fun _ _ _ ha hb => ⟨fun e => (Eq.symm hb).trans ((congrArg Subtype.val e).symm.trans ha),
        fun e => Subtype.ext (Eq.trans ha (Eq.trans e.symm (Eq.symm hb)))⟩, fun a ha => ?_⟩⟩
    obtain ⟨hne, hgf⟩ := h K x hx hxq
    subst ha
    exact ⟨⟨⟨g K a.1, hne⟩, rfl⟩, fun _ hb => hb.trans hgf,
      fun _ _ hb hb' => Subtype.ext (hb.trans hb'.symm)⟩

/-- A chart without objects carries no birational map. -/
theorem not_empty_chart :
    ¬IsBirationallyEqual (I := Unit) (Obj := TorusPoint) (fun _ _ => Eq)
      (fun _ _ _ _ => False) (fun _ _ => Eq) fun _ _ x => x := by
  rintro ⟨-, q, hq, h⟩
  obtain ⟨K, _, _, x, hx, hgen⟩ := generic_point Unit
  obtain ⟨⟨-, ha⟩, -⟩ := h K x hx (hgen q hq)
  exact ha

/-- A chart that forgets a datum is not birational. -/
theorem not_forgetful_chart :
    ¬IsBirationallyEqual (I := Unit) (Obj := fun K _ => TorusPoint K × Bool) (fun _ _ => Eq)
      (fun K _ a x => IsCoordinate K a.1 x) (fun _ _ => Eq) fun _ _ x => x := by
  rintro ⟨-, q, hq, h⟩
  obtain ⟨K, _, _, x, hx, hgen⟩ := generic_point Unit
  exact absurd (((h K x hx (hgen q hq)).2.1 (⟨_, hx ()⟩, true) (⟨_, hx ()⟩, false) x rfl rfl).2 rfl)
    (by simp)

/-- A chart that gives a class many coordinates is no chart. -/
theorem not_multivalued_chart :
    ¬IsBirationallyEqual (I := Unit) (Obj := fun _ _ => Unit) (fun _ _ => Eq)
      (fun _ _ _ _ => True) (fun _ _ => Eq) fun _ _ x => x := by
  rintro ⟨-, q, hq, h⟩
  obtain ⟨K, _, _, x, hx, hgen⟩ := generic_point Unit
  have := congrFun (((h K x hx (hgen q hq)).2.1 () () (fun _ => 0) trivial trivial).1 rfl) ()
  exact hx () this.symm

/-- A correspondence without values is no birational map. -/
theorem not_empty_correspondence :
    ¬IsBirationallyEqual (I := Unit) (Obj := TorusPoint) (fun _ _ => Eq) IsCoordinate
      (fun _ _ _ _ => False) fun _ _ x => x := by
  rintro ⟨-, q, hq, h⟩
  obtain ⟨K, _, _, x, hx, hgen⟩ := generic_point Unit
  obtain ⟨⟨a, ha⟩, -, hR⟩ := h K x hx (hgen q hq)
  obtain ⟨b, hb⟩ := (hR a ha).1
  exact hb

/-- A correspondence with many values is no birational map. -/
theorem not_multivalued :
    ¬IsBirationallyEqual (I := Unit) (Obj := TorusPoint) (fun _ _ => Eq) IsCoordinate
      (fun _ _ _ _ => True) fun _ _ x => x := by
  rintro ⟨-, q, hq, h⟩
  obtain ⟨K, _, _, x, hx, hgen⟩ := generic_point Unit
  obtain ⟨⟨a, ha⟩, -, hR⟩ := h K x hx (hgen q hq)
  have h1 := congrFun ((hR a ha).2.1 ⟨fun _ => 1, one_ne_zero⟩ trivial) ()
  have h2 := congrFun ((hR a ha).2.1 ⟨fun _ => -1, neg_ne_zero.2 one_ne_zero⟩ trivial) ()
  exact absurd (h1.trans h2.symm) (by norm_num)

end GarsideBaxter.BirationalSanity
