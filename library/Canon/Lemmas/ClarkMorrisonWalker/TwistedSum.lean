/-
The twisted colour sum kills the local relations at `ω ^ 2 = -1`.
-/
import Canon.Lemmas.ClarkMorrisonWalker.TwistedPlug
import Mathlib.Tactic.LinearCombination

/-!
# The value of closed surfaces at a square root of minus one

If `I * I = -1` and `2 * μ * μ = 1`, the twisted colour sum in degree zero respects the relations
with parameter `I`: it is one for the empty surface and for a sphere with a dot.  So a scalar that
kills the empty surface goes to zero in every such ring, and over the Gaussian integers at `ω = i`
no scalar but zero does.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.twistSum_eq_zero_of_degree_pos`;
* `ClarkMorrisonWalker.Twist.linearCombination_gradedTwist`: the relations are respected;
* `ClarkMorrisonWalker.Twist.map_mul_gradedTwist_eq_zero`: the sum detects multiples;
* `ClarkMorrisonWalker.DisCob.smul_id_empty_eq_zero_iff`: scalars act faithfully over `ℤ[i]`.
-/

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

open Sum CategoryTheory

namespace Twist

/-- A product of powers is the power by the sum. -/
theorem prod_zpow {α G : Type} [CommGroup G] (s : Finset α) (g : G) (f : α → ℤ) :
    ∏ a ∈ s, g ^ f a = g ^ ∑ a ∈ s, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]

variable {K : Type} [CommRing K] {μ I : Kˣ}

/-- Reversing the colour of a region. -/
theorem weight_not (hI : I * I = -1) (c : Bool) (χ : ℤ) (d : ℕ) :
    weight μ I (!c) χ d =
      weight μ I c χ d * (I ^ χ * (-1) ^ d) * (if c then 1 else (-1) ^ χ) := by
  have hd : ((-1 : Kˣ) ^ d) * (-1) ^ d = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  cases c
  · simp only [weight, discUnit, dotUnit, Bool.not_false, Bool.false_eq_true, if_false, if_true,
      one_pow, mul_one]
    calc μ ^ χ = μ ^ χ * ((I * I) ^ χ * (-1) ^ χ) * ((-1) ^ d * (-1) ^ d) := by
          rw [hI, ← mul_zpow, neg_mul_neg, one_mul, one_zpow, hd, mul_one, mul_one]
      _ = _ := by simp only [mul_zpow, mul_comm, mul_left_comm, mul_assoc]
  · simp only [weight, discUnit, dotUnit, Bool.not_true, Bool.false_eq_true, if_false, if_true,
      one_pow, mul_one]
    simp only [mul_zpow, mul_comm, mul_assoc]

end Twist

namespace DisorientedSurface

open Twist

section closed

variable (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)

/-- A colouring with the colours of one component reversed. -/
def reverseAt (k : Y.Component) (col : Y.Colouring) : Y.Colouring :=
  ⟨fun r => if Y.compOf r = k then !col.1 r else col.1 r, fun z => by
    simp only [Y.compOf_side z true, Y.compOf_side z false]
    split_ifs
    · exact congrArg (!·) (col.2 z)
    · exact col.2 z⟩

variable {K : Type} [CommRing K] {μ I : Kˣ}

/-- Reversing a component multiplies the weight by `I` to its Euler characteristic less twice its
dots. -/
theorem weight_reverseAt (hI : I * I = -1) (k : Y.Component) (col : Y.Colouring) :
    Y.regionsWeight μ I (Y.reverseAt k col).1 * Y.seamsWeight (Y.reverseAt k col).1 =
      Y.regionsWeight μ I col.1 * Y.seamsWeight col.1 *
        (I ^ fiberSum Y.euler Y.compOf k * (-1) ^ fiberSum Y.dots Y.compOf k) := by
  have := Fintype.ofFinite Y.Region
  have := Fintype.ofFinite Y.Seam
  let extra : Y.Region → Kˣ := fun r =>
    if Y.compOf r = k then (if col.1 r then 1 else (-1) ^ Y.euler r) else 1
  have hreg : Y.regionsWeight μ I (Y.reverseAt k col).1 = Y.regionsWeight μ I col.1 *
      (I ^ fiberSum Y.euler Y.compOf k * (-1) ^ fiberSum Y.dots Y.compOf k) * ∏ r, extra r := by
    unfold regionsWeight fiberSum
    simp only [finprod_eq_prod_of_fintype, finsum_eq_sum_of_fintype]
    rw [← prod_zpow, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    show weight μ I (if Y.compOf r = k then !col.1 r else col.1 r) _ _ = _
    by_cases h : Y.compOf r = k
    · simp only [extra, if_pos h]
      exact weight_not hI _ _ _
    · simp only [extra, if_neg h, zpow_zero, pow_zero, mul_one]
  have hseam : Y.seamsWeight (K := K) (Y.reverseAt k col).1 =
      Y.seamsWeight col.1 * ∏ z, if Y.seamComp z = k then (-1 : Kˣ) else 1 := by
    unfold seamsWeight
    simp only [finprod_eq_prod_of_fintype]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun z _ => ?_
    show seamSign (if Y.compOf _ = k then !col.1 _ else col.1 _) = _
    simp only [Y.compOf_side z true]
    split_ifs with h
    · cases col.1 (Y.regionOf (inr (inr (z, true)))) <;> simp [seamSign]
    · rw [mul_one]
  have hextra : (∏ r, extra r) = ∏ z, if Y.seamComp z = k then (-1 : Kˣ) else 1 := by
    let φ : Y.Seam × Bool → Y.Region := fun x => Y.regionOf (inr (inr x))
    have hsign : ∀ r, ((-1 : Kˣ)) ^ Y.euler r = ∏ _x : {x // φ x = r}, (-1 : Kˣ) := fun r => by
      obtain ⟨g, hg⟩ := Y.exists_genus r
      rw [show Y.euler r = 2 * (1 - (g : ℤ)) - (Nat.card (Y.BoundaryCurve r) : ℤ) by rw [hg]; ring,
        natCard_boundaryCurve_closed, zpow_sub, zpow_mul, show ((-1 : Kˣ) ^ (2 : ℤ)) = 1 by simp,
        one_zpow, one_mul, zpow_natCast, ← inv_pow, inv_neg, inv_one, Nat.card_eq_fintype_card,
        Finset.prod_const, Finset.card_univ]
    let g : Y.Seam × Bool → Kˣ := fun x =>
      if Y.compOf (φ x) = k ∧ col.1 (φ x) = false then -1 else 1
    calc (∏ r, extra r) = ∏ r, ∏ x : {x // φ x = r}, g x.1 := by
          refine Finset.prod_congr rfl fun r _ => ?_
          rw [Finset.prod_congr rfl fun x _ => show g x.1 =
            if Y.compOf r = k ∧ col.1 r = false then -1 else 1 by simp only [g, x.2]]
          by_cases h : Y.compOf r = k <;> cases hc : col.1 r <;> simp [extra, h, hc, hsign]
      _ = ∏ x, g x := by
          rw [← Fintype.prod_sigma']
          exact (Equiv.sigmaFiberEquiv φ).prod_comp g
      _ = _ := by
          rw [Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun z _ => ?_
          simp only [Fintype.prod_bool, g, φ, Y.compOf_side z, col.2 z]
          by_cases h : Y.seamComp z = k <;>
            cases col.1 (Y.regionOf (inr (inr (z, true)))) <;> simp [h]
  rw [hreg, hseam, hextra]
  have hsq : (∏ z, if Y.seamComp z = k then (-1 : Kˣ) else 1) *
      (∏ z, if Y.seamComp z = k then (-1 : Kˣ) else 1) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun z _ => by split_ifs <;> simp
  generalize (∏ z, if Y.seamComp z = k then (-1 : Kˣ) else 1) = e at hsq ⊢
  generalize I ^ fiberSum Y.euler Y.compOf k * (-1) ^ fiberSum Y.dots Y.compOf k = w
  generalize Y.regionsWeight μ I col.1 = x
  generalize Y.seamsWeight (K := K) col.1 = y
  calc x * w * e * (y * e) = x * y * w * (e * e) := by
        simp only [mul_comm, mul_left_comm]
    _ = _ := by rw [hsq, mul_one]

/-- **A closed surface of positive degree has twisted sum zero.** -/
theorem twistSum_eq_zero_of_degree_pos (hI : I * I = -1) (h : 0 < Y.degree) :
    Y.twistSum μ I = 0 := by
  have := Fintype.ofFinite Y.Component
  have := Fintype.ofFinite Y.Region
  obtain ⟨k, hk⟩ : ∃ k, 0 < fiberSum Y.euler Y.compOf k - 2 * (Y.dotsOn k : ℤ) := by
    by_contra hne
    push Not at hne
    have := Finset.sum_nonpos (s := Finset.univ) fun k _ => hne k
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum] at this
    rw [dotsOn, ← finsum_eq_sum_of_fintype, ← finsum_eq_sum_of_fintype, finsum_fiberSum,
      finsum_fiberSum] at this
    rw [degree, eulerChar, natCard_entry,
      show Nat.card DisorientedSmoothing.empty.Sink = 0 from Nat.card_of_isEmpty (α := PEmpty),
      show Nat.card DisorientedSmoothing.empty.Source = 0 from Nat.card_of_isEmpty (α := PEmpty),
      ← Nat.cast_finsum] at h
    · push_cast at h this
      omega
  obtain ⟨g, hg⟩ := Y.exists_euler_component k
  have he : fiberSum Y.euler Y.compOf k = 2 := by omega
  have hd : fiberSum Y.dots Y.compOf k = 0 := by
    have : Y.dotsOn k = fiberSum Y.dots Y.compOf k := rfl
    omega
  let _ : Fintype Y.Colouring := Fintype.ofFinite _
  rw [twistSum, finsum_eq_sum_of_fintype]
  refine Finset.sum_involution (fun col _ => Y.reverseAt k col) (fun col _ => ?_)
    (fun col _ _ hc => ?_) (fun _ _ => Finset.mem_univ _) fun col _ => ?_
  · rw [Y.weight_reverseAt hI k col, he, hd, pow_zero, mul_one,
      show I ^ (2 : ℤ) = -1 by rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, pow_two, hI]]
    simp
  · obtain ⟨r, rfl⟩ := Quot.exists_rep k
    have := congrFun (congrArg Subtype.val hc) r
    simp [reverseAt] at this
  · refine Subtype.ext (funext fun r => ?_)
    by_cases hr : Y.compOf r = k <;> simp [reverseAt, hr]

end closed

end DisorientedSurface

namespace Twist

open DisorientedSurface LocalPicture

variable {K : Type} [CommRing K] {μ I : Kˣ}

/-- The colours on the curves of a picture, in the order of its colourings. -/
theorem pictureTwist_eq {M : DisorientedSmoothing}
    (P : DisorientedSurface M DisorientedSmoothing.empty) {ι : Type} [Fintype ι]
    (e : ι ≃ P.Colouring) (β : (M.Circle → Bool) × (M.Mark × Bool → Bool)) :
    P.pictureTwist μ I β = ∑ i, if β = P.curveColour (e i).1 then
      ((P.regionsWeight μ I (e i).1 * P.seamsWeight (e i).1 : Kˣ) : K) else 0 := by
  let _ : Fintype P.Colouring := Fintype.ofFinite _
  rw [pictureTwist, finsum_eq_sum_of_fintype]
  exact (e.sum_comp _).symm

local instance (C : Type) [Finite C] : IsEmpty (DisorientedSmoothing.ofCircles C).Mark :=
  inferInstanceAs (IsEmpty (PEmpty ⊕ PEmpty))

local instance : IsEmpty DisorientedSmoothing.empty.Mark :=
  inferInstanceAs (IsEmpty (PEmpty ⊕ PEmpty))

local instance : IsEmpty DisorientedSmoothing.empty.Circle := inferInstanceAs (IsEmpty PEmpty)

/-- Without marks colours on curves are colours on circles. -/
theorem colours_eq_iff {M : DisorientedSmoothing} [IsEmpty M.Mark]
    (β γ : (M.Circle → Bool) × (M.Mark × Bool → Bool)) : β = γ ↔ β.1 = γ.1 :=
  ⟨congrArg Prod.fst, fun h => Prod.ext h (funext fun x => isEmptyElim x.1)⟩

/-- A sphere with dots. -/
theorem pictureTwist_sphere (d : ℕ)
    (β : (DisorientedSmoothing.empty.Circle → Bool) ×
      (DisorientedSmoothing.empty.Mark × Bool → Bool)) :
    (sphere.withDots fun _ => d).pictureTwist μ I β =
      (weight μ I true 2 d : K) + (weight μ I false 2 d : K) := by
  let P := sphere.withDots fun _ => d
  let e : Bool ≃ P.Colouring :=
    ⟨fun c => ⟨fun _ => c, fun z => z.elim⟩, fun p => p.1 (), fun _ => rfl, fun _ => rfl⟩
  rw [pictureTwist_eq P e, Fintype.sum_bool]
  have hs : ∀ c, P.regionsWeight μ I (e c).1 * P.seamsWeight (e c).1 = weight μ I c 2 d := fun c => by
    show (∏ᶠ _r : Unit, weight μ I c 2 d) * (∏ᶠ z : PEmpty, _) = _
    rw [finprod_of_isEmpty (α := PEmpty), mul_one, finprod_eq_prod_of_fintype, Fintype.prod_unique]
  rw [if_pos ((colours_eq_iff _ _).2 (funext fun c => isEmptyElim c)),
    if_pos ((colours_eq_iff _ _).2 (funext fun c => isEmptyElim c)), hs, hs]

/-- The empty picture. -/
theorem pictureTwist_product
    (β : (DisorientedSmoothing.empty.Circle → Bool) ×
      (DisorientedSmoothing.empty.Mark × Bool → Bool)) :
    (DisorientedSurface.product DisorientedSmoothing.empty).pictureTwist μ I β = 1 := by
  let P := DisorientedSurface.product DisorientedSmoothing.empty
  have : IsEmpty P.Region := inferInstanceAs (IsEmpty (PEmpty ⊕ PEmpty × Bool))
  have : IsEmpty P.Seam := inferInstanceAs (IsEmpty (PEmpty ⊕ PEmpty))
  let e : Unit ≃ P.Colouring := ⟨fun _ => ⟨isEmptyElim, fun z => isEmptyElim z⟩, fun _ => (),
    fun _ => rfl, fun p => Subtype.ext (funext fun r => isEmptyElim r)⟩
  rw [pictureTwist_eq P e, Fintype.sum_unique,
    if_pos ((colours_eq_iff _ _).2 (funext fun c => isEmptyElim c))]
  simp [regionsWeight, seamsWeight, finprod_of_isEmpty]

/-- Discs with dots: the weights of the given colours. -/
theorem pictureTwist_discs (C : Type) [Fintype C] (d : C → ℕ)
    (β : ((DisorientedSmoothing.ofCircles C).Circle → Bool) ×
      ((DisorientedSmoothing.ofCircles C).Mark × Bool → Bool)) :
    ((discs C).withDots d).pictureTwist μ I β =
      ((∏ c : C, weight μ I (β.1 c) 1 (d c) : Kˣ) : K) := by
  let P := (discs C).withDots d
  let e : (C → Bool) ≃ P.Colouring :=
    ⟨fun p => ⟨p, fun z => z.elim⟩, fun p => p.1, fun _ => rfl, fun _ => rfl⟩
  let _ : Fintype (C → Bool) := Fintype.ofFinite _
  rw [pictureTwist_eq P e]
  refine (Fintype.sum_eq_single (show C → Bool from β.1) fun p hp => if_neg fun h =>
    hp (congrArg Prod.fst h).symm).trans ?_
  refine (if_pos (show β = P.curveColour _ from
    Prod.ext rfl (funext fun x => isEmptyElim x.1))).trans (congrArg Units.val ?_)
  show (∏ᶠ r : C, weight μ I (β.1 r) 1 (d r)) * (∏ᶠ z : PEmpty, _) = _
  rw [finprod_of_isEmpty (α := PEmpty), mul_one, finprod_eq_prod_of_fintype]

/-- A tube: one if its ends have one colour. -/
theorem pictureTwist_tube
    (β : ((DisorientedSmoothing.ofCircles Bool).Circle → Bool) ×
      ((DisorientedSmoothing.ofCircles Bool).Mark × Bool → Bool)) :
    tube.pictureTwist μ I β = if β.1 true = β.1 false then 1 else 0 := by
  let e : Bool ≃ tube.Colouring :=
    ⟨fun c => ⟨fun _ => c, fun z => z.elim⟩, fun p => p.1 (), fun _ => rfl, fun _ => rfl⟩
  have hs : ∀ c, tube.regionsWeight μ I (e c).1 * tube.seamsWeight (e c).1 = 1 := fun c => by
    show (∏ᶠ _r : Unit, weight μ I c 0 0) * (∏ᶠ z : PEmpty, _) = _
    rw [finprod_of_isEmpty (α := PEmpty), mul_one, finprod_eq_prod_of_fintype, Fintype.prod_unique,
      weight_zero]
  have hc : ∀ c, β = tube.curveColour (e c).1 ↔ β.1 true = c ∧ β.1 false = c := fun c => by
    rw [colours_eq_iff]
    exact ⟨fun h => ⟨congrFun h true, congrFun h false⟩,
      fun h => funext fun x => by cases x; exacts [h.2, h.1]⟩
  rw [pictureTwist_eq tube e, Fintype.sum_bool, hs, hs, if_congr (hc true) rfl rfl,
    if_congr (hc false) rfl rfl]
  cases β.1 true <;> cases β.1 false <;> simp

/-- A disc with a small seam. -/
theorem pictureTwist_seamDisc (b : Bool) (d : Bool → ℕ)
    (β : ((DisorientedSmoothing.ofCircles Unit).Circle → Bool) ×
      ((DisorientedSmoothing.ofCircles Unit).Mark × Bool → Bool)) :
    ((seamDisc b).withDots d).pictureTwist μ I β =
      ((weight μ I (!β.1 ()) 1 (d true) * weight μ I (β.1 ()) 0 (d false) *
        seamSign (if b then !β.1 () else β.1 ()) : Kˣ) : K) := by
  let P := (seamDisc b).withDots d
  let e : Bool ≃ P.Colouring :=
    { toFun := fun c => ⟨fun r : Bool => if r then !c else c, fun z => by
        cases b <;> cases c <;> rfl⟩
      invFun := fun p => p.1 false
      left_inv := fun c => rfl
      right_inv := fun p => Subtype.ext (funext fun (r : Bool) => by
        have h := p.2 ()
        cases r
        · rfl
        · show (!p.1 false) = p.1 true
          cases b
          · change p.1 true = !p.1 false at h
            exact h.symm
          · change p.1 false = !p.1 true at h
            rw [h, Bool.not_not]) }
  have hs : ∀ c, P.regionsWeight μ I (e c).1 * P.seamsWeight (e c).1 =
      weight μ I (!c) 1 (d true) * weight μ I c 0 (d false) *
        seamSign (if b then !c else c) := fun c => by
    show (∏ᶠ r : Bool, weight μ I (if r then !c else c) (if r then 1 else 0) (d r)) *
      (∏ᶠ _z : Unit, seamSign (if (true == b : Bool) = true then !c else c)) = _
    rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, Fintype.prod_bool,
      Fintype.prod_unique]
    cases b <;> rfl
  rw [pictureTwist_eq P e]
  refine (Fintype.sum_eq_single (β.1 ()) fun c hc => if_neg fun h =>
    hc (congrFun (congrArg Prod.fst h) ()).symm).trans ?_
  exact (if_pos (show β = P.curveColour _ from
    Prod.ext rfl (funext fun x => isEmptyElim x.1))).trans (congrArg Units.val (hs _))

/-- The colouring of the facing seams with a colour on the fringe side. -/
def facingColour (c : Bool) : facingSeams.Colouring :=
  ⟨fun r : Option Bool => Option.elim r c fun _ => !c, fun z => by cases z <;> rfl⟩

/-- The colouring of the turned seams with a colour on the fringe side. -/
def turnedColour (c : Bool) : turnedSeams.Colouring :=
  ⟨fun r : Option Bool => Option.elim r (!c) fun _ => c, fun z => by cases z <;> rfl⟩

/-- The two colourings of facing seams. -/
def facingEquiv : Bool ≃ facingSeams.Colouring where
  toFun := facingColour
  invFun p := p.1 none
  left_inv _ := rfl
  right_inv p := Subtype.ext (funext fun (r : Option Bool) => by
    rcases r with _ | z
    · rfl
    · exact (p.2 z).symm)

/-- The two colourings of turned seams. -/
def turnedEquiv : Bool ≃ turnedSeams.Colouring where
  toFun := turnedColour
  invFun p := !p.1 none
  left_inv c := Bool.not_not c
  right_inv p := Subtype.ext (funext fun (r : Option Bool) => by
    rcases r with _ | z
    · exact Bool.not_not _
    · have h : p.1 none = !p.1 (some z) := p.2 z
      show (!p.1 none) = p.1 (some z)
      rw [h, Bool.not_not])

/-- The facing and the turned colourings give the same colours on the curves. -/
theorem curveColour_facing (c : Bool) :
    facingSeams.curveColour (facingColour c).1 = turnedSeams.curveColour (turnedColour c).1 := by
  refine Prod.ext (funext fun x => x.elim) (funext ?_)
  rintro ⟨(s | s), i⟩ <;> cases s <;> cases i <;> rfl

section plug

variable {U M : DisorientedSmoothing}
  (a : DisorientedSurface DisorientedSmoothing.empty (U.disjointUnion M))
  (b : DisorientedSurface U DisorientedSmoothing.empty)
  (P : DisorientedSurface M DisorientedSmoothing.empty)

/-- If all seams of the picture have colour `c`, the seams of the other colour are those outside. -/
theorem natCard_other_colour
    (x : {x : a.OutsideColouring b × P.Colouring // a.outsideColour b x.1 = P.curveColour x.2.1})
    (c : Bool) (hP : ∀ z, x.1.2.1 (P.regionOf (inr (inr (z, true)))) = c) :
    Nat.card {q // a.joinedColour b P x q = !c} =
      Nat.card {q // a.outerColour b x.1.1 q = !c} := by
  let f : a.JoinedSeam b P → Option {q // a.outerColour b x.1.1 q = !c} :=
    Quot.lift (Sum.elim (fun q => if h : a.outerColour b x.1.1 q = !c then some ⟨q, h⟩ else none)
      fun _ => none) (by
        rintro _ _ ⟨m, rfl, rfl⟩
        refine dif_neg ?_
        have h : a.outerColour b x.1.1 (Quot.mk _ (inl (a.seamOf (inr (Sum.map inr inr m))))) = c :=
          (congrFun (congrArg Prod.snd x.2) (m, true)).trans (hP (P.seamOf (inl m)))
        rw [h]
        cases c <;> simp)
  refine Nat.card_congr (Equiv.ofBijective
    (fun q : {q // a.outerColour b x.1.1 q = !c} =>
      (⟨Quot.mk _ (inl q.1), q.2⟩ : {q // a.joinedColour b P x q = !c})) ⟨?_, ?_⟩).symm
  · intro p q h
    have hp : f (Quot.mk _ (inl p.1)) = some p := dif_pos p.2
    have hq : f (Quot.mk _ (inl q.1)) = some q := dif_pos q.2
    exact Option.some.inj (hp.symm.trans ((congrArg (fun y => f y.1) h).trans hq))
  · rintro ⟨q, hq⟩
    induction q using Quot.ind with | _ q => ?_
    rcases q with q | z
    · exact ⟨⟨q, hq⟩, rfl⟩
    · exfalso
      have h : x.1.2.1 (P.regionOf (inr (inr (z, true)))) = !c := hq
      rw [hP z] at h
      cases c <;> cases h

end plug

/-- Facing seams count `-I` times turned ones in every closed surface. -/
theorem twistSum_plug_facingSeams (hI : I * I = -1) {U : DisorientedSmoothing}
    (a : DisorientedSurface DisorientedSmoothing.empty (U.disjointUnion fourMarks))
    (b : DisorientedSurface U DisorientedSmoothing.empty) :
    (a.plug b facingSeams).twistSum μ I = -(I : K) * (a.plug b turnedSeams).twistSum μ I := by
  let _ : Fintype (a.OutsideColouring b) := Fintype.ofFinite _
  let _ : Fintype facingSeams.Colouring := Fintype.ofFinite _
  let _ : Fintype turnedSeams.Colouring := Fintype.ofFinite _
  rw [twistSum_plug, twistSum_plug, Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [← facingEquiv.sum_comp, ← turnedEquiv.sum_comp, ← mul_assoc, mul_comm (-(I : K)), mul_assoc,
    Finset.mul_sum (a := -(I : K))]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun c _ => ?_)
  by_cases h : a.outsideColour b o = turnedSeams.curveColour (turnedColour c).1
  · have h' : a.outsideColour b o = facingSeams.curveColour (facingColour c).1 :=
      h.trans (curveColour_facing c).symm
    refine (dif_pos h').trans (Eq.trans ?_ (congrArg (-(I : K) * ·) (dif_pos h)).symm)
    have hf := natCard_other_colour a b facingSeams ⟨(o, facingColour c), h'⟩ c fun z => by
      cases z <;> rfl
    have ht := natCard_other_colour a b turnedSeams ⟨(o, turnedColour c), h⟩ c fun z => by
      cases z <;> rfl
    have hsplit : ∀ (P : DisorientedSurface fourMarks DisorientedSmoothing.empty)
        (x : {x : a.OutsideColouring b × P.Colouring //
          a.outsideColour b x.1 = P.curveColour x.2.1}),
        Nat.card (a.plug b P).Seam =
          Nat.card {q // a.joinedColour b P x q = c} +
            Nat.card {q // a.joinedColour b P x q = !c} := fun P x => by
      rw [Nat.card_congr (a.joinedSeamEquiv b P), ← Nat.card_sum]
      exact Nat.card_congr ((Equiv.sumCompl fun q => a.joinedColour b P x q = c).symm.trans
        (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun q => by
          cases a.joinedColour b P x q <;> cases c <;> simp)))
    replace hf : Nat.card {q // a.joinedColour b facingSeams ⟨(o, facingColour c), h'⟩ q = !c} =
        Nat.card {q // a.joinedColour b turnedSeams ⟨(o, turnedColour c), h⟩ q = !c} :=
      hf.trans ht.symm
    have hfs := hsplit facingSeams ⟨(o, facingColour c), h'⟩
    have hts := hsplit turnedSeams ⟨(o, turnedColour c), h⟩
    have hseams : a.joinedSeams b facingSeams (K := K) ⟨(o, facingColour c), h'⟩ =
        seamSign c * a.joinedSeams b turnedSeams ⟨(o, turnedColour c), h⟩ := by
      rw [joinedSeams, joinedSeams, finprod_seamSign, finprod_seamSign]
      cases c
      · rw [show seamSign (K := K) false = 1 from rfl, one_mul]
        exact congrArg _ hf
      · rw [show seamSign (K := K) true = -1 from rfl]
        rcases natCard_seam_plug_facingSeams b a with hn | hn
        · rw [← pow_succ']
          exact congrArg _ (by omega)
        · have hs : Nat.card {q // a.joinedColour b turnedSeams ⟨(o, turnedColour true), h⟩ q
              = true} = Nat.card {q // a.joinedColour b facingSeams ⟨(o, facingColour true), h'⟩ q
              = true} + 1 := by omega
          rw [hs, pow_succ', ← mul_assoc, neg_mul_neg, one_mul, one_mul]
    have hw : ∀ (P : DisorientedSurface fourMarks DisorientedSmoothing.empty) (f : Option Bool → Bool),
        (∏ r : Option Bool, weight μ I (f r) 1 0) =
          discUnit μ I (f none) * (discUnit μ I (f (some true)) * discUnit μ I (f (some false))) :=
      fun _ f => by simp [Fintype.prod_option, weight]
    have hwf : facingSeams.regionsWeight μ I (facingColour c).1 =
        discUnit μ I c * (discUnit μ I (!c) * discUnit μ I (!c)) :=
      (finprod_eq_prod_of_fintype (α := Option Bool) _).trans (hw facingSeams _)
    have hwt : turnedSeams.regionsWeight μ I (turnedColour c).1 =
        discUnit μ I (!c) * (discUnit μ I c * discUnit μ I c) :=
      (finprod_eq_prod_of_fintype (α := Option Bool) _).trans (hw turnedSeams _)
    change ((facingSeams.regionsWeight μ I (facingColour c).1 : Kˣ) : K) *
        ((a.joinedSeams b facingSeams ⟨(o, facingColour c), h'⟩ : Kˣ) : K) =
      -(I : K) * (((turnedSeams.regionsWeight μ I (turnedColour c).1 : Kˣ) : K) *
        ((a.joinedSeams b turnedSeams ⟨(o, turnedColour c), h⟩ : Kˣ) : K))
    rw [hseams, hwf, hwt]
    have hI' : (I : K) * I = -1 := by rw [← Units.val_mul, hI]; simp
    cases c <;> simp only [Units.val_mul, discUnit, seamSign, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, if_false, if_true, Units.val_neg, Units.val_one]
    · linear_combination (((a.joinedSeams b turnedSeams ⟨(o, turnedColour false), h⟩ : Kˣ) : K) *
        (μ : K) * μ * μ * I) * hI'
    · ring
  · refine (dif_neg fun h' => h (h'.trans (curveColour_facing c))).trans ?_
    exact ((congrArg (-(I : K) * ·) (dif_neg h)).trans (mul_zero _)).symm

variable {R : Type} [CommRing R] [Algebra R K]

/-- Relations whose picture sums vanish are respected. -/
theorem linearCombination_of_picture {U M : DisorientedSmoothing} [IsEmpty M.Mark]
    (q : DisorientedSurface M DisorientedSmoothing.empty →₀ R) {n : ℤ}
    (hn : ∀ P ∈ q.support, P.degree = n)
    (hp : ∀ β, Finsupp.linearCombination R
      (fun P : DisorientedSurface M DisorientedSmoothing.empty => P.pictureTwist μ I β) q = 0)
    (a : DisorientedSurface DisorientedSmoothing.empty (U.disjointUnion M))
    (b : DisorientedSurface U DisorientedSmoothing.empty) :
    Finsupp.linearCombination R (fun P => (a.plug b P).gradedTwist μ I) q = 0 := by
  let _ : Fintype (a.OutsideColouring b) := Fintype.ofFinite _
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  by_cases h : a.degree + b.degree + n = 0
  · have key : ∀ P ∈ q.support, q P • (a.plug b P).gradedTwist μ I =
        ∑ o : a.OutsideColouring b, ((a.outsideRegions b μ I o * a.outsideSeams b o : Kˣ) : K) *
          (q P • P.pictureTwist μ I (a.outsideColour b o)) := fun P hP => by
      rw [gradedTwist, if_pos (by rw [degree_plug, hn P hP, h]), twistSum_plug_of_isEmpty,
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun o _ => (mul_smul_comm _ _ _).symm
    rw [Finset.sum_congr rfl key, Finset.sum_comm]
    refine Finset.sum_eq_zero fun o _ => ?_
    rw [← Finset.mul_sum]
    refine mul_eq_zero_of_right _ ?_
    exact (Finsupp.linearCombination_apply _ _).symm.trans (hp _)
  · exact Finset.sum_eq_zero fun P hP => by
      rw [gradedTwist, if_neg (by rw [degree_plug, hn P hP]; exact h), smul_zero]

variable {ω : Rˣ}

/-- **The twisted sums in degree zero of the pictures of a relation, plugged anywhere, add up to
zero.** -/
theorem linearCombination_gradedTwist (hI : I * I = -1) (hμ : 2 * ((μ : K) * μ) = 1)
    (hω : algebraMap R K ω = I) {r : LocalCombination R} (hr : r ∈ localRelations R ω)
    {U : DisorientedSmoothing}
    (a : DisorientedSurface DisorientedSmoothing.empty (U.disjointUnion r.1))
    (b : DisorientedSurface U DisorientedSmoothing.empty) :
    Finsupp.linearCombination R (fun P => (a.plug b P).gradedTwist μ I) r.2 = 0 := by
  obtain ⟨n, hn⟩ := exists_degree_localRelations hr
  have hI' : (I : K) * I = -1 := by rw [← Units.val_mul, hI]; simp
  have hω' : algebraMap R K ((ω⁻¹ : Rˣ) : R) = -(I : K) := by
    calc algebraMap R K ((ω⁻¹ : Rˣ) : R)
        = -((I : K) * I) * algebraMap R K ((ω⁻¹ : Rˣ) : R) := by rw [hI', neg_neg, one_mul]
      _ = -(I : K) * algebraMap R K ((ω : R) * (ω⁻¹ : Rˣ)) := by rw [map_mul, hω]; ring
      _ = _ := by simp
  have hs0 : ∀ i, seamDisc i = (seamDisc i).withDots fun _ => 0 := fun _ => rfl
  have hd0 : disc = (discs Unit).withDots fun _ => 0 := rfl
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine linearCombination_of_picture _ hn (fun β => ?_) a b
    rw [Finsupp.linearCombination_single, one_smul,
      show sphere.pictureTwist μ I β = _ from pictureTwist_sphere 0 β]
    simp [weight, discUnit]
    linear_combination ((μ : K) * μ) * hI'
  · refine linearCombination_of_picture _ hn (fun β => ?_) a b
    simp only [map_sub, Finsupp.linearCombination_single, one_smul, pictureTwist_sphere,
      pictureTwist_product]
    simp [weight, discUnit, dotUnit]
    linear_combination hμ - ((μ : K) * μ) * hI'
  · rw [Finsupp.linearCombination_single, one_smul, gradedTwist]
    split_ifs with h
    · have hdeg : ∀ d : ℕ, (disc.withDots fun _ => d).degree = 1 - 2 * (d : ℤ) := fun d => by
        simp [DisorientedSurface.degree, DisorientedSurface.eulerChar, disc, discs,
          DisorientedSmoothing.ofCircles, DisorientedSmoothing.empty, DisorientedSurface.withDots,
          finsum_eq_sum_of_fintype]
      rw [degree_plug, hdeg] at h
      have hpos : 0 < (a.plug b (disc.withDots fun _ => 0)).degree := by
        rw [degree_plug, hdeg]
        push_cast at h ⊢
        omega
      refine Eq.trans ?_ (twistSum_eq_zero_of_degree_pos (μ := μ) _ hI hpos)
      let _ : Fintype (a.OutsideColouring b) := Fintype.ofFinite _
      rw [twistSum_plug_of_isEmpty, twistSum_plug_of_isEmpty]
      refine Finset.sum_congr rfl fun o _ => congrArg (_ * ·) ?_
      erw [pictureTwist_discs Unit (fun _ => 2), pictureTwist_discs Unit (fun _ => 0)]
      cases (a.outsideColour b o).1 () <;> simp [weight, dotUnit]
    · rfl
  · refine linearCombination_of_picture _ hn (fun β => ?_) a b
    simp only [map_sub, Finsupp.linearCombination_single, one_smul, discPair,
      pictureTwist_tube]
    erw [pictureTwist_discs Bool, pictureTwist_discs Bool]
    simp only [Fintype.prod_bool]
    cases β.1 true <;> cases β.1 false <;> simp [weight, discUnit, dotUnit]
    · linear_combination -hμ + (2 * (μ : K) * μ) * hI'
    · linear_combination -hμ
  · refine linearCombination_of_picture _ hn (fun β => ?_) a b
    simp only [map_sub, Finsupp.linearCombination_single, Algebra.smul_def, map_one, one_mul, hω]
    erw [hs0, hd0, pictureTwist_seamDisc, pictureTwist_discs Unit]
    rcases hc : β.1 () <;> simp [hc, weight, discUnit, dotUnit, seamSign]
    linear_combination (-(μ : K)) * hI'
  · refine linearCombination_of_picture _ hn (fun β => ?_) a b
    simp only [map_sub, Finsupp.linearCombination_single, Algebra.smul_def, map_one, one_mul, hω']
    erw [hs0, hd0, pictureTwist_seamDisc, pictureTwist_discs Unit]
    rcases hc : β.1 () <;> simp [hc, weight, discUnit, dotUnit, seamSign]
    linear_combination (μ : K) * hI'
  · simp only [map_sub, Finsupp.linearCombination_single, Algebra.smul_def, map_one, one_mul, hω',
      sub_eq_zero]
    have hdeg : (a.plug b facingSeams).degree = (a.plug b turnedSeams).degree := by
      rw [degree_plug, degree_plug]
      exact congrArg _ rfl
    rw [gradedTwist, gradedTwist, hdeg, mul_ite, mul_zero, twistSum_plug_facingSeams hI]
  · refine linearCombination_of_picture _ hn (fun β => ?_) a b
    simp only [map_sub, Finsupp.linearCombination_single, Algebra.smul_def, map_one, one_mul, map_pow, hω',
      pictureTwist_seamDisc]
    rw [show (-(I : K)) ^ 2 = -1 by linear_combination hI']
    rcases hc : β.1 () <;> simp [weight, discUnit, dotUnit, seamSign]
  · refine linearCombination_of_picture _ hn (fun β => ?_) a b
    simp only [map_sub, Finsupp.linearCombination_single, Algebra.smul_def, map_one, one_mul, map_pow, hω',
      pictureTwist_seamDisc]
    rw [show (-(I : K)) ^ 2 = -1 by linear_combination hI']
    rcases hc : β.1 () <;> simp [weight, discUnit, dotUnit, seamSign]

/-- The twisted sum in degree zero of a closed cobordism. -/
def cobordismTwist (μ I : Kˣ) :
    DisorientedCobordism DisorientedSmoothing.empty DisorientedSmoothing.empty → K :=
  Quotient.lift (fun Y => Y.gradedTwist μ I) fun _ _ h => h.gradedTwist_eq μ I

/-- The twisted sum of a combination of closed cobordisms. -/
def combinationTwist (μ I : Kˣ) :
    (Free.of R DisorientedSmoothing.empty ⟶ Free.of R DisorientedSmoothing.empty) →ₗ[R] K :=
  Finsupp.linearCombination R (cobordismTwist μ I)

/-- The twisted sum vanishes on what vanishes modulo the relations. -/
theorem combinationTwist_eq_zero (hI : I * I = -1) (hμ : 2 * ((μ : K) * μ) = 1)
    (hω : algebraMap R K ω = I)
    {z : Free.of R DisorientedSmoothing.empty ⟶ Free.of R DisorientedSmoothing.empty}
    (hz : z ∈ relationSpan (localRelations R ω) _ _) : combinationTwist μ I z = 0 := by
  induction hz using Submodule.span_induction with
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]
  | mem z hz =>
    obtain ⟨⟨M, q⟩, hr, U, f, g, rfl⟩ := hz
    induction f using Finsupp.induction_linear with
    | zero => rw [Limits.zero_comp, map_zero]
    | add f f' hf hf' => rw [Preadditive.add_comp, map_add, hf, hf', add_zero]
    | single A c =>
      induction g using Finsupp.induction_linear with
      | zero => rw [Limits.comp_zero, Limits.comp_zero, map_zero]
      | add g g' hg hg' => rw [Preadditive.comp_add, Preadditive.comp_add, map_add, hg, hg',
          add_zero]
      | single B d =>
        induction A using Quotient.ind with | _ A => ?_
        induction B using Quotient.ind with | _ B => ?_
        have key := linearCombination_gradedTwist hI hμ hω hr A B
        refine Eq.trans ?_ ((congrArg ((c * d) • ·) key).trans (smul_zero _))
        clear key hr
        show combinationTwist μ I (_ ≫ glueRelation U ⟨M, q⟩ ≫ _) = (c * d) • _
        unfold glueRelation
        induction q using Finsupp.induction_linear with
        | zero => simp
        | add q q' hq hq' =>
          rw [Finsupp.mapDomain_add]
          erw [Preadditive.add_comp, Preadditive.comp_add]
          rw [map_add, hq, hq', map_add, smul_add]
        | single P e =>
          rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single]
          refine (congrArg (combinationTwist μ I)
            (ClosedValue.single_comp_single₃ _ _ _ c e d)).trans ?_
          refine (Finsupp.linearCombination_single _ _ _).trans ?_
          rw [mul_comm e d, ← mul_assoc c, mul_smul]
          rfl

/-- **The twisted sum detects multiples of closed surfaces.** -/
theorem map_mul_gradedTwist_eq_zero (hI : I * I = -1) (hμ : 2 * ((μ : K) * μ) = 1)
    (hω : algebraMap R K ω = I)
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty) {c : R}
    (h : c • (DisCob.ofSurface Y : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) = 0) :
    algebraMap R K c * Y.gradedTwist μ I = 0 := by
  let s : Free.of R DisorientedSmoothing.empty ⟶ Free.of R DisorientedSmoothing.empty :=
    Finsupp.single (DisorientedCobordism.mk Y) c
  have hs : (DisCob.classFunctor R ω).map s = (DisCob.classFunctor R ω).map 0 :=
    (DisCob.map_single _ c).trans (h.trans ((DisCob.classFunctor R ω).map_zero _ _).symm)
  have h₀ : combinationTwist μ I (s - 0) = 0 := combinationTwist_eq_zero hI hμ hω
    ((CategoryTheory.Quotient.functor_map_eq_iff (relationRel ω) s 0).1 hs)
  rw [sub_zero] at h₀
  rw [← Algebra.smul_def]
  exact (Finsupp.linearCombination_single R (v := cobordismTwist μ I) c
    (DisorientedCobordism.mk Y)).symm.trans h₀

/-- The empty surface has twisted sum one in degree zero. -/
theorem gradedTwist_product (μ I : Kˣ) :
    (DisorientedSurface.product DisorientedSmoothing.empty).gradedTwist μ I = 1 := by
  let Y := DisorientedSurface.product DisorientedSmoothing.empty
  have : IsEmpty Y.Region := inferInstanceAs (IsEmpty (PEmpty ⊕ PEmpty × Bool))
  have : IsEmpty Y.Seam := inferInstanceAs (IsEmpty (PEmpty ⊕ PEmpty))
  let _ : Unique Y.Colouring :=
    ⟨⟨⟨isEmptyElim, fun z => isEmptyElim z⟩⟩, fun p => Subtype.ext (funext fun r => isEmptyElim r)⟩
  rw [gradedTwist, if_pos (DisorientedSurface.degree_product _), twistSum, finsum_unique]
  simp [regionsWeight, seamsWeight, finprod_of_isEmpty]

end Twist

end ClarkMorrisonWalker

end
