/-
The parity parts of the Kirby colour and the fermion at levels two modulo four.
-/
import Canon.Bridge.Proofs.SpinModular.SU2.ThreadSign
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.SelectComponents
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.ThreadedKauffman
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.ThreadingHom
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.LevelKirbyShell
import Canon.Other.Proofs.Lemmas.Skein.SpaceMinusOne
import Canon.Other.Proofs.Lemmas.Skein.Threading.SignTransparency
import Canon.Other.Proofs.Lemmas.QuantumInvariant.OddColourVanishing
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# The parity parts of the Kirby colour

Let `A` be a root of unity of order `4 r`, where `r` is a multiple of four.  The Kirby colour of
level `2 r` splits into the colours of either parity.  The fermion, here the polynomial
`- T_r / 2`, which is `S_{r - 2}` modulo `S_{r - 1}`, may be deleted from a component of a link in
space at the cost of the sign of the framing number of the component and its linking with the
parities of the colours, and it fixes each parity part of the Kirby colour.

## Main definitions

* `Canon.SpinModular.paritySign`: the character `d ↦ (-1) ^ d` of `ℤ/2`.
* `Canon.SpinModular.HasParity d P`: the polynomial `P` has the parity `d`.
* `Canon.SpinModular.spinKirbyColour a r d`: the part of parity `d` of the Kirby colour.
* `Canon.SpinModular.fermionColour r`: the polynomial `- T_r / 2`.

## Main results

* `Canon.SpinModular.levelKirbyColour_eq_sum_spinKirbyColour`
* `Canon.SpinModular.threadValue_fermion_mul_set`
* `Canon.SpinModular.threadValue_spinKirbyColour_eq_zero`
-/

noncomputable section

open Polynomial Function
open scoped Manifold

namespace Canon.SpinModular

open Canon.Skein Canon.Skein.SpaceBracket

/-- The character `d ↦ (-1) ^ d` of `ℤ/2`. -/
def paritySign : AddChar (ZMod 2) ℂ :=
  AddChar.zmodChar 2 (by norm_num : (-1 : ℂ) ^ 2 = 1)

/-- The sign of an integer modulo two. -/
theorem paritySign_intCast (n : ℤ) : paritySign (n : ZMod 2) = (-1 : ℂ) ^ n := by
  rw [← zsmul_one, AddChar.map_zsmul_eq_zpow]
  simp [paritySign, AddChar.zmodChar_apply, ZMod.val_one]

/-- The sign of one is `-1`. -/
theorem paritySign_one : paritySign 1 = -1 := by
  simp [paritySign, AddChar.zmodChar_apply, ZMod.val_one]

/-- The sign of a sum is the product of the signs. -/
theorem paritySign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    paritySign (∑ c ∈ s, f c) = ∏ c ∈ s, paritySign (f c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, AddChar.map_add_eq_mul, ih]

/-- The polynomial `P` has the parity `d`: changing the sign of `X` multiplies it by `(-1) ^ d`. -/
def HasParity (d : ZMod 2) (P : ℂ[X]) : Prop :=
  P.comp (-X) = paritySign d • P

/-- `X` is odd. -/
theorem hasParity_X : HasParity 1 (X : ℂ[X]) := by
  simp [HasParity, paritySign_one]

/-- `1` is even. -/
theorem hasParity_one : HasParity 0 (1 : ℂ[X]) := by
  simp [HasParity]

/-- A change of the sign of `X` by a parity acts on a polynomial of given parity by a sign. -/
theorem HasParity.comp_sign {d : ZMod 2} {P : ℂ[X]} (h : HasParity d P) (l : ℤ) :
    P.comp (C ((-1 : ℂ) ^ l) * X) = paritySign ((l : ZMod 2) * d) • P := by
  rcases Int.even_or_odd l with hl | hl
  · rw [hl.neg_one_zpow, (ZMod.intCast_eq_zero_iff_even.2 hl), map_one, one_mul, comp_X, zero_mul,
      AddChar.map_zero_eq_one, one_smul]
  · rw [hl.neg_one_zpow, (ZMod.intCast_eq_one_iff_odd.2 hl), map_neg, map_one, neg_one_mul,
      one_mul]
    exact h

/-- The part of parity `d` of the Kirby colour of level `2 r`. -/
def spinKirbyColour (a : ℂˣ) (r : ℕ) (d : ZMod 2) : ℂ[X] :=
  ∑ i ∈ Finset.range (r - 1),
    (if (i : ZMod 2) = d then ProductToSum.circleWeight a (i : ℤ) else 0) •
      Chebyshev.S ℂ (i : ℤ)

/-- The two parts add up to the Kirby colour. -/
theorem levelKirbyColour_eq_sum_spinKirbyColour (a : ℂˣ) (r : ℕ) :
    levelKirbyColour a (2 * r) = ∑ d : ZMod 2, spinKirbyColour a r d := by
  simp only [spinKirbyColour]
  rw [levelKirbyColour_even, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul, Finset.sum_ite_eq Finset.univ (i : ZMod 2), if_pos (Finset.mem_univ _),
    smul_eq_C_mul]

/-- The part of parity `d` has parity `d`. -/
theorem hasParity_spinKirbyColour (a : ℂˣ) (r : ℕ) (d : ZMod 2) :
    HasParity d (spinKirbyColour a r d) := by
  rw [HasParity, spinKirbyColour, Polynomial.sum_comp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comp]
  split_ifs with h
  · rw [chebyshevS_comp_neg_X, ← h, smul_comm (paritySign _),
      ← Int.cast_natCast (R := ZMod 2), paritySign_intCast,
      zpow_natCast, smul_eq_C_mul ((-1 : ℂ) ^ i), map_pow, map_neg, map_one]
  · simp

/-- At an exponent `2 r` with `A ^ (2 r) = -1` and even `r` the circle weights are symmetric. -/
theorem circleWeight_symm {a : ℂˣ} {r i : ℕ} (hr : Even r) (ha : (a : ℂ) ^ (2 * r) = -1)
    (ha4 : (a : ℂ) ^ 4 ≠ 1) (hi : i + 2 ≤ r) :
    ProductToSum.circleWeight a ((r - 2 - i : ℕ) : ℤ) = ProductToSum.circleWeight a (i : ℤ) := by
  have hreg : ((a ^ (2 : ℤ) : ℂˣ) : ℂ) - ((a ^ (-2 : ℤ) : ℂˣ) : ℂ) ≠ 0 := fun h => ha4 <| by
    simp [zpow_neg, zpow_ofNat] at h
    field_simp at h
    linear_combination h
  refine mul_left_cancel₀ hreg ?_
  rw [ProductToSum.circleWeight, ProductToSum.circleWeight, ProductToSum.mul_eval_chebyshevS,
    ProductToSum.mul_eval_chebyshevS]
  have h2 : a ^ (2 * (r : ℤ)) = -1 := Units.ext (by
    rw [show (2 * (r : ℤ)) = ((2 * r : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    simpa using ha)
  have hsign : (-1 : ℂˣ) ^ ((r - 2 - i : ℕ) : ℤ) = (-1) ^ (i : ℤ) := by
    obtain ⟨m, hm⟩ := hr
    rw [show ((r - 2 - i : ℕ) : ℤ) = (i : ℤ) + 2 * ((m : ℤ) - 1 - i) by omega, zpow_add, zpow_mul]
    simp
  have e1 : a ^ (2 * ((r - 2 - i : ℕ) : ℤ) + 2) = -a ^ (-(2 * (i : ℤ) + 2)) := by
    rw [show 2 * ((r - 2 - i : ℕ) : ℤ) + 2 = 2 * (r : ℤ) + -(2 * (i : ℤ) + 2) by omega, zpow_add,
      h2, neg_one_mul]
  have e2 : a ^ (-(2 * ((r - 2 - i : ℕ) : ℤ) + 2)) = -a ^ (2 * (i : ℤ) + 2) := by
    rw [zpow_neg, e1, inv_neg, zpow_neg, inv_inv]
  rw [hsign, e1, e2]
  simp only [Units.val_neg]
  ring

/-- The polynomial `- T_r / 2`, equal to the fermion `S_{r - 2}` modulo `S_{r - 1}`. -/
def fermionColour (r : ℕ) : ℂ[X] :=
  (-(1 / 2) : ℂ) • Chebyshev.C ℂ (r : ℤ)

/-- The fermion is even, for even `r`. -/
theorem hasParity_fermionColour {r : ℕ} (hr : Even r) : HasParity 0 (fermionColour r) := by
  rw [HasParity, fermionColour, smul_comp, chebyshevC_comp_neg_X, hr.neg_one_pow, one_mul,
    AddChar.map_zero_eq_one, one_smul]

variable {a : ℂˣ} {r : ℕ}

/-- The facts on the root used below. -/
structure IsSpinRoot (r : ℕ) (a : ℂˣ) : Prop where
  /-- The level is a multiple of four. -/
  four_dvd : 4 ∣ r
  /-- The level is positive. -/
  pos : 0 < r
  /-- The root has order `4 r`. -/
  primitive : IsPrimitiveRoot (a : ℂ) (4 * r)

namespace IsSpinRoot

variable (ha : IsSpinRoot r a)
include ha

theorem pow_two_mul : (a : ℂ) ^ (2 * r) = -1 :=
  (ha.primitive.pow (a := 2 * r) (b := 2) (by have := ha.pos; omega) (by ring)).eq_neg_one_of_two_right

theorem pow_four_ne_one : (a : ℂ) ^ 4 ≠ 1 :=
  ha.primitive.pow_ne_one_of_pos_of_lt (by norm_num)
    (by have := Nat.le_of_dvd ha.pos ha.four_dvd; omega)

theorem even : Even r := by
  obtain ⟨m, hm⟩ := ha.four_dvd
  exact ⟨2 * m, by omega⟩

theorem units_pow_four_mul : a ^ (4 * r) = 1 :=
  Units.ext (by simpa using ha.primitive.pow_eq_one)

theorem zpow_two_ne : ((a ^ (2 : ℤ) : ℂˣ) : ℂ) ≠ ((a ^ (-2 : ℤ) : ℂˣ) : ℂ) := fun h =>
  ha.pow_four_ne_one <| by
    simp [zpow_neg, zpow_ofNat] at h
    field_simp at h
    linear_combination h

/-- The threading of `T_r` sends the skein at `1` to the skein at `a`. -/
theorem units_pow_sq : a ^ r ^ 2 = 1 := by
  obtain ⟨m, hm⟩ := ha.four_dvd
  rw [show r ^ 2 = 4 * r * m by rw [hm]; ring, pow_mul, ha.units_pow_four_mul, one_pow]

/-- Modulo `S_{r - 1}` the fermion fixes each parity part of the Kirby colour. -/
theorem dvd_fermionColour_mul_spinKirbyColour_sub (d : ZMod 2) :
    Chebyshev.S ℂ ((r : ℤ) - 1) ∣
      fermionColour r * spinKirbyColour a r d - spinKirbyColour a r d := by
  obtain ⟨m, hm⟩ := ha.even
  have hr := ha.pos
  have h := dvd_chebyshevC_mul_colourSum_sub r
    (fun i : ℕ => if (i : ZMod 2) = d then ProductToSum.circleWeight a (i : ℤ) else 0)
    fun i hi => by
      rw [ha.even.neg_one_pow, one_mul]
      refine (if_congr ?_ (circleWeight_symm ha.even ha.pow_two_mul ha.pow_four_ne_one
        (by omega)) rfl)
      rw [show ((r - 2 - i : ℕ) : ZMod 2) = (i : ZMod 2) from
        (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by omega)]
  rw [ha.even.neg_one_pow, mul_one, ← show spinKirbyColour a r d = ∑ i ∈ Finset.range (r - 1),
      (if (i : ZMod 2) = d then ProductToSum.circleWeight a (i : ℤ) else 0) •
        Chebyshev.S ℂ (i : ℤ) from rfl] at h
  have e : fermionColour r * spinKirbyColour a r d - spinKirbyColour a r d =
      (-(1 / 2) : ℂ) • (Chebyshev.C ℂ (r : ℤ) * spinKirbyColour a r d -
        (-2 : ℂ) • spinKirbyColour a r d) := by
    rw [fermionColour, smul_mul_assoc, smul_sub, smul_smul]
    norm_num
  rw [e, smul_eq_C_mul]
  exact h.mul_left _

/-- A knot in space threaded with `T_r` has the value `-2 (-1) ^ f`, `f` its framing number. -/
theorem threadValue_update_chebyshev (F : SpatialFramedLink)
    (i : Fin F.toFramedLink.numComponents) :
    threadValue a F.toFramedLink (update (fun _ => 1) i (Chebyshev.C ℂ (r : ℤ))) =
      -2 * paritySign (F.framingNumber i : ZMod 2) := by
  classical
  let f : Fin 1 ↪ Fin F.toFramedLink.numComponents := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  set G := F.selectComponents f
  set K := G.toFramedLink
  refine (threadValue_sublink a F.toFramedLink f _
    fun c hc => update_of_ne (fun e => hc ⟨0, e.symm⟩) _ _).trans ?_
  rw [show (fun c : Fin 1 => update (fun _ => (1 : ℂ[X])) i (Chebyshev.C ℂ (r : ℤ)) (f c)) =
      fun _ => Chebyshev.C ℂ (r : ℤ) from funext fun _ => update_self ..]
  show threadValue a K (fun _ => Chebyshev.C ℂ (r : ℤ)) = _
  have h4 : IsPrimitiveRoot ((a : ℂ) ^ 4) r :=
    ha.primitive.pow (by have := ha.pos; omega) rfl
  obtain ⟨Ch, hCh⟩ : ∃ Ch : SkeinModule (standardOrientation 3) ℂ 1 →ₗ[ℂ]
      SkeinModule (standardOrientation 3) ℂ a, ∀ Y, SkeinModule.IsThreading (standardOrientation 3)
        a (Chebyshev.C ℂ (r : ℤ)) Y (Ch (SkeinModule.mk _ ℂ 1 Y)) :=
    ha.units_pow_sq ▸ SkeinModule.exists_linearMap_isThreading (o := standardOrientation 3) ha.pos
      h4 fun L LA LB x xA xB => SkeinModule.threaded_kauffmanTriple ha.pos h4 L LA LB x xA xB
  set e₀ : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := FramedLink.emptyLink _ _
  have : IsEmpty (Fin e₀.numComponents) := Fin.isEmpty'
  have hempty : Ch (SkeinModule.mk _ ℂ 1 e₀) = SkeinModule.mk _ ℂ a e₀ :=
    (hCh e₀).unique (SkeinModule.isThreading_of_numComponents_eq_zero rfl)
  have hone : spaceBracket (1 : ℂˣ) (SkeinModule.mk _ ℂ 1 K) =
      -2 * paritySign (F.framingNumber i : ZMod 2) := by
    have hneg := threadValue_chebyshev_neg G (-1) fun _ => 1
    rw [neg_neg] at hneg
    simp only [Nat.cast_one, Chebyshev.S_one, one_mul] at hneg
    erw [threadValue_X, threadValue_X] at hneg
    rw [spaceBracket_mk, hneg, ← spaceBracket_mk (A := (-1 : ℂˣ)) G.toFramedLink,
      mk_eq_smul_empty_atMinusOne, map_smul, spaceBracket_empty, smul_eq_mul, mul_one,
      paritySign_intCast]
    rw [show G.toFramedLink.numComponents = 1 from rfl, pow_one]
    refine (mul_comm _ _).trans (congrArg _ ?_)
    exact Fintype.prod_subsingleton _ (0 : Fin 1)
  have hmk : SkeinModule.mk (standardOrientation 3) ℂ (1 : ℂˣ) K =
      spaceBracket (1 : ℂˣ) (SkeinModule.mk _ ℂ 1 K) • SkeinModule.mk _ ℂ 1 e₀ :=
    sub_eq_zero.1 (eq_zero_of_spaceBracket_eq_zero (by
      rw [map_sub, map_smul, spaceBracket_empty, smul_eq_mul, mul_one, sub_self]))
  rw [← spaceBracket_threadEach]
  refine (congrArg (spaceBracket a)
    (SkeinModule.isThreading_iff_eq_threadEach.1 (hCh K)).symm).trans ?_
  rw [hmk, map_smul, hempty, map_smul, spaceBracket_empty, smul_eq_mul, mul_one, hone]

open Classical in
/-- The fermion on a component multiplies a bracket with colours of given parities by a sign. -/
theorem threadValue_fermion_mul (F : SpatialFramedLink) (i : Fin F.toFramedLink.numComponents)
    {e : Fin F.toFramedLink.numComponents → ZMod 2}
    {P : Fin F.toFramedLink.numComponents → ℂ[X]} (hP : ∀ c, HasParity (e c) (P c)) :
    threadValue a F.toFramedLink (fun c => (if c = i then fermionColour r else 1) * P c) =
      paritySign ((F.framingNumber i : ZMod 2) + ∑ c, (F.linkingMatrix c i : ZMod 2) * e c) *
        threadValue a F.toFramedLink P := by
  have h := F.threadValue_chebyshev_mul ha.pow_two_mul i P
  rw [ha.threadValue_update_chebyshev F i] at h
  have e1 : (fun c => (if c = i then fermionColour r else 1) * P c) = fun c =>
      (if c = i then (-(1 / 2) : ℂ) else 1) •
        ((if c = i then Chebyshev.C ℂ (r : ℤ) else 1) * P c) := funext fun c => by
    split_ifs <;> simp [fermionColour]
  have e2 : (fun c => (P c).comp (C ((-1 : ℂ) ^ F.linkingMatrix c i) * X)) =
      fun c => paritySign ((F.linkingMatrix c i : ZMod 2) * e c) • P c :=
    funext fun c => (hP c).comp_sign _
  rw [e1, threadValue_smul, h, e2]
  erw [threadValue_smul a F.toFramedLink (fun c => paritySign ((F.linkingMatrix c i : ZMod 2) * e c)) P]
  rw [Fintype.prod_ite_eq' i]
  erw [AddChar.map_add_eq_mul, paritySign_sum]
  ring_nf
  exact mul_right_comm _ _ _

/-- The fermion on several components multiplies a bracket with colours of given parities by the
product of the signs of the components. -/
theorem threadValue_fermion_mul_set (F : SpatialFramedLink)
    (s : Finset (Fin F.toFramedLink.numComponents))
    {e : Fin F.toFramedLink.numComponents → ZMod 2}
    {P : Fin F.toFramedLink.numComponents → ℂ[X]} (hP : ∀ c, HasParity (e c) (P c)) :
    threadValue a F.toFramedLink (fun c => (if c ∈ s then fermionColour r else 1) * P c) =
      (∏ i ∈ s, paritySign ((F.framingNumber i : ZMod 2) +
          ∑ c, (F.linkingMatrix c i : ZMod 2) * e c)) *
        threadValue a F.toFramedLink P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, mul_assoc, ← ih,
      ← ha.threadValue_fermion_mul F i (e := e)
        (P := fun c => (if c ∈ s then fermionColour r else 1) * P c) fun c => ?_]
    · refine congrArg (threadValue a F.toFramedLink) (funext fun c => ?_)
      rcases eq_or_ne c i with rfl | hc <;> simp [*]
    · rw [HasParity, mul_comp, hP c]
      split_ifs with hc
      · rw [show (fermionColour r).comp (-X) = _ from hasParity_fermionColour ha.even, AddChar.map_zero_eq_one, one_smul, mul_smul_comm]
      · rw [one_comp, mul_smul_comm]

open Classical in
/-- A component coloured by a parity part of the Kirby colour, beside colours of given parities,
makes the bracket zero unless its linking with the parities is its framing number modulo two. -/
theorem threadValue_spinKirbyColour_eq_zero (F : SpatialFramedLink)
    (i : Fin F.toFramedLink.numComponents) {e : Fin F.toFramedLink.numComponents → ZMod 2}
    {P : Fin F.toFramedLink.numComponents → ℂ[X]} (hP : ∀ c, HasParity (e c) (P c))
    (hi : P i = spinKirbyColour a r (e i))
    (hne : (F.framingNumber i : ZMod 2) + ∑ c, (F.linkingMatrix c i : ZMod 2) * e c ≠ 0) :
    threadValue a F.toFramedLink P = 0 := by
  have h : threadValue a F.toFramedLink
      (fun c => (if c = i then fermionColour r else 1) * P c) =
        threadValue a F.toFramedLink P :=
    threadValue_eq_of_dvd_sub ha.pos ha.units_pow_four_mul ha.zpow_two_ne _ fun c => by
      rcases eq_or_ne c i with rfl | hc
      · rw [if_pos rfl, hi]
        exact ha.dvd_fermionColour_mul_spinKirbyColour_sub _
      · simp [hc]
  rw [ha.threadValue_fermion_mul F i hP, (by decide : ∀ d : ZMod 2, d ≠ 0 → d = 1) _ hne,
    paritySign_one] at h
  linear_combination (-(1 / 2) : ℂ) * h

end IsSpinRoot

end Canon.SpinModular

end
