/-
The free actions of the group of order nine on the flat 3-torus and on part of the flat 4-torus.
-/
import Canon.Lemmas.CassonGordon.Trefoil.Sections
import Canon.Lemmas.Manifold.FlatTorusPiCircle
import Canon.Lemmas.Manifold.QuotientManifold
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Flat quotients for the trefoil

The group of order nine acts on the first two coordinates of the 3-torus by `deck` and shifts the
last by thirds; the quotient is the torus bundle with monodromy the turn.  On the 4-torus it acts
by `deck` on the first pair and by the turns on the second, freely where the slope of the second
pair is nonzero.

## Main definitions

* `Knot.CassonGordon.Hex.Bundle`: the quotient of the 3-torus.
* `Knot.CassonGordon.Hex.Upper`: the open part of the 4-torus where the action is free.

## Main results

* The manifold instances of the quotients, and `Knot.CassonGordon.Hex.contMDiff_toBundle`.
-/

open Set Function Topology
open scoped Manifold ContDiff
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj proj_surjective latticeMap contMDiff_of_comp_proj)

noncomputable section

namespace Knot.CassonGordon.Hex

/-- The first pair of coordinates. -/
def fibre {d : ℕ} (q : FlatTorus (d + 2)) : FlatTorus 2 := fun i => q (Fin.castLE (by omega) i)

/-- The second pair of coordinates on the 4-torus. -/
def base (q : FlatTorus 4) : FlatTorus 2 := fun i => q (Fin.natAdd 2 i)

/-- A point of the 3-torus from a point of the plane torus and a time. -/
def join₃ (p : FlatTorus 2) (t : AddCircle (1 : ℝ)) : FlatTorus 3 := ![p 0, p 1, t]

/-- A point of the 4-torus from two points of the plane torus. -/
def join₄ (p b : FlatTorus 2) : FlatTorus 4 := ![p 0, p 1, b 0, b 1]

@[simp] theorem fibre_join₃ (p : FlatTorus 2) (t : AddCircle (1 : ℝ)) :
    fibre (d := 1) (join₃ p t) = p := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem join₃_time (p : FlatTorus 2) (t : AddCircle (1 : ℝ)) : join₃ p t 2 = t := rfl

@[simp] theorem join₃_fibre (q : FlatTorus 3) : join₃ (fibre (d := 1) q) (q 2) = q := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem fibre_join₄ (p b : FlatTorus 2) : fibre (d := 2) (join₄ p b) = p := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem base_join₄ (p b : FlatTorus 2) : base (join₄ p b) = b := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem join₄_fibre_base (q : FlatTorus 4) : join₄ (fibre (d := 2) q) (base q) = q := by
  funext i
  fin_cases i <;> rfl

/-- Two coordinates of a Euclidean space as a point of the plane. -/
def pick {d : ℕ} (a b : Fin d) (x : EuclideanSpace ℝ (Fin d)) : Plane :=
  WithLp.toLp 2 ![x a, x b]

theorem contDiff_pick {d : ℕ} (a b : Fin d) : ContDiff ℝ ∞ (pick a b) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [pick] <;> fun_prop

theorem fibre_proj₃ (x : EuclideanSpace ℝ (Fin 3)) :
    fibre (d := 1) (proj x) = proj (pick 0 1 x) := by
  funext i
  fin_cases i <;> rfl

theorem fibre_proj₄ (x : EuclideanSpace ℝ (Fin 4)) :
    fibre (d := 2) (proj x) = proj (pick 0 1 x) := by
  funext i
  fin_cases i <;> rfl

theorem base_proj (x : EuclideanSpace ℝ (Fin 4)) : base (proj x) = proj (pick 2 3 x) := by
  funext i
  fin_cases i <;> rfl

theorem continuous_fibre {d : ℕ} : Continuous (fibre (d := d)) :=
  continuous_pi fun _ => continuous_apply _

theorem continuous_base : Continuous base := continuous_pi fun _ => continuous_apply _

/-- The deck maps lift to affine maps of the plane. -/
theorem exists_affine_deck (g : Deck) :
    ∃ (A : Plane →L[ℝ] Plane) (c : Plane), ∀ y, deck g (proj y) = proj (A y + c) := by
  have h : ∀ k : ℕ, ∃ A : Plane →L[ℝ] Plane, ∀ y, turn^[k] (proj y) = proj (A y) := fun k => by
    induction k with
    | zero => exact ⟨ContinuousLinearMap.id ℝ _, fun y => rfl⟩
    | succ k ih =>
      obtain ⟨A, hA⟩ := ih
      exact ⟨(latticeMap turnMatrix).comp A, fun y => by
        rw [Function.iterate_succ_apply', hA, turn_proj]; rfl⟩
  obtain ⟨A, hA⟩ := h g.2.val
  obtain ⟨c, hc⟩ := proj_surjective (d := 2) (g.1.val • cusp)
  exact ⟨A, c, fun y => by rw [deck, hA, ← hc, Manifold.FlatTorus.proj_add]⟩

/-- The action on the 3-torus. -/
def deck₃ (g : Deck) (q : FlatTorus 3) : FlatTorus 3 :=
  join₃ (deck g (fibre (d := 1) q)) (q 2 + ((g.2.val : ℝ) / 3 : ℝ))

/-- The action on the 4-torus. -/
def deck₄ (g : Deck) (q : FlatTorus 4) : FlatTorus 4 :=
  join₄ (deck g (fibre (d := 2) q)) (deck (0, g.2) (base q))

/-- Thirds add modulo one as the residues do. -/
theorem coe_third_add (i j : ZMod 3) :
    (((i + j).val : ℝ) / 3 : ℝ) = ((i.val : ℝ) / 3 : ℝ) + ((j.val : ℝ) / 3 : ℝ) ∨
      (((i + j).val : ℝ) / 3 : ℝ) + 1 = ((i.val : ℝ) / 3 : ℝ) + ((j.val : ℝ) / 3 : ℝ) := by
  have h : ∀ a b : ZMod 3, (a + b).val = a.val + b.val ∨ (a + b).val + 3 = a.val + b.val := by
    decide
  rcases h i j with h | h
  · left; rw [h]; push_cast; ring
  · right
    have : ((i + j).val : ℝ) + 3 = i.val + j.val := by exact_mod_cast h
    linarith

theorem third_add (i j : ZMod 3) :
    ((((i + j).val : ℝ) / 3 : ℝ) : AddCircle (1 : ℝ)) =
      (((i.val : ℝ) / 3 : ℝ) : AddCircle (1 : ℝ)) +
        (((j.val : ℝ) / 3 : ℝ) : AddCircle (1 : ℝ)) := by
  rw [← AddCircle.coe_add]
  rcases coe_third_add i j with h | h
  · rw [h]
  · rw [← h, AddCircle.coe_add_period]

theorem contMDiff_deck₃ (g : Deck) : ContMDiff (𝓡 3) (𝓡 3) ∞ (deck₃ g) := by
  obtain ⟨A, c, hA⟩ := exists_affine_deck g
  refine contMDiff_of_comp_proj ?_
  have h : deck₃ g ∘ proj = proj ∘ fun x : EuclideanSpace ℝ (Fin 3) => WithLp.toLp 2
      ![(A (pick 0 1 x) + c) 0, (A (pick 0 1 x) + c) 1,
        x 2 + (g.2.val : ℝ) / 3] := by
    funext x
    rw [comp_apply, deck₃, fibre_proj₃, hA]
    funext i
    fin_cases i <;> rfl
  rw [h]
  refine (Manifold.FlatTorus.contMDiff_proj ∞).comp (ContDiff.contMDiff ?_)
  have := contDiff_pick (d := 3) 0 1
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp <;> fun_prop

theorem contMDiff_deck₄ (g : Deck) : ContMDiff (𝓡 4) (𝓡 4) ∞ (deck₄ g) := by
  obtain ⟨A, c, hA⟩ := exists_affine_deck g
  obtain ⟨B, e, hB⟩ := exists_affine_deck (0, g.2)
  refine contMDiff_of_comp_proj ?_
  have h : deck₄ g ∘ proj = proj ∘ fun x : EuclideanSpace ℝ (Fin 4) => WithLp.toLp 2
      ![(A (pick 0 1 x) + c) 0, (A (pick 0 1 x) + c) 1,
        (B (pick 2 3 x) + e) 0, (B (pick 2 3 x) + e) 1] := by
    funext x
    rw [comp_apply, deck₄, fibre_proj₄, base_proj, hA, hB]
    funext i
    fin_cases i <;> rfl
  rw [h]
  refine (Manifold.FlatTorus.contMDiff_proj ∞).comp (ContDiff.contMDiff ?_)
  have := contDiff_pick (d := 4) 0 1
  have := contDiff_pick (d := 4) 2 3
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp <;> fun_prop

instance : MulAction (Multiplicative Deck) (FlatTorus 3) where
  smul g := deck₃ g.toAdd
  one_smul q := by
    show deck₃ 0 q = q
    simp [deck₃, deck_zero]
  mul_smul g h q := by
    show deck₃ (g.toAdd + h.toAdd) q = deck₃ g.toAdd (deck₃ h.toAdd q)
    rw [deck₃, deck₃, deck₃, fibre_join₃, join₃_time, deck_deck, Prod.snd_add, third_add]
    congr 1
    abel

theorem smul_bundle (g : Multiplicative Deck) (q : FlatTorus 3) : g • q = deck₃ g.toAdd q := rfl

instance : ContinuousConstSMul (Multiplicative Deck) (FlatTorus 3) :=
  ⟨fun g => (contMDiff_deck₃ g.toAdd).continuous⟩

/-- The action on the 3-torus is free. -/
theorem deck₃_eq_self {g : Deck} {q : FlatTorus 3} (h : deck₃ g q = q) : g = 0 := by
  have h2 : q 2 + ((g.2.val : ℝ) / 3 : ℝ) = q 2 := congrFun h 2
  have hj : g.2 = 0 := by
    rw [add_eq_left, AddCircle.coe_eq_zero_iff] at h2
    obtain ⟨n, hn⟩ := h2
    rw [zsmul_one] at hn
    have h3 : (3 * n : ℤ) = (g.2.val : ℤ) := by
      have : (3 * n : ℝ) = (g.2.val : ℝ) := by rw [hn]; ring
      exact_mod_cast this
    have := ZMod.val_lt g.2
    exact (ZMod.val_eq_zero _).1 (by omega)
  refine deck_eq_self_of_snd_eq_zero hj (q := fibre (d := 1) q) ?_
  have h4 := congrArg (fibre (d := 1)) h
  rwa [deck₃, fibre_join₃] at h4

instance : IsCancelSMul (Multiplicative Deck) (FlatTorus 3) :=
  isCancelSMul_iff_eq_one_of_smul_eq.2 fun _ _ h =>
    Multiplicative.toAdd.injective (deck₃_eq_self h)

/-- The torus bundle over the circle with monodromy the turn. -/
abbrev Bundle : Type := MulAction.orbitRel.Quotient (Multiplicative Deck) (FlatTorus 3)

instance : IsManifold (𝓡 3) ∞ Bundle :=
  MulAction.isManifold_orbitRelQuotient fun g => contMDiff_deck₃ g.toAdd

/-- The projection onto the bundle. -/
def toBundle : FlatTorus 3 → Bundle := Quotient.mk _

theorem isLocalDiffeomorph_toBundle : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ toBundle :=
  MulAction.isLocalDiffeomorph_quotientMk fun g => contMDiff_deck₃ g.toAdd

theorem contMDiff_toBundle : ContMDiff (𝓡 3) (𝓡 3) ∞ toBundle :=
  isLocalDiffeomorph_toBundle.contMDiff

theorem toBundle_eq_iff {q q' : FlatTorus 3} :
    toBundle q = toBundle q' ↔ ∃ g : Deck, deck₃ g q' = q :=
  Quotient.eq''.trans ⟨fun ⟨g, h⟩ => ⟨g.toAdd, h⟩, fun ⟨g, h⟩ => ⟨Multiplicative.ofAdd g, h⟩⟩

instance : CompactSpace Bundle := Quotient.compactSpace

/-- The part of the 4-torus over the nonzero slopes. -/
def Upper : TopologicalSpace.Opens (FlatTorus 4) :=
  ⟨{q | slope (base q) ≠ 0}, isOpen_slope_ne_zero.preimage continuous_base⟩

theorem mem_upper {q : FlatTorus 4} : q ∈ Upper ↔ slope (base q) ≠ 0 := Iff.rfl

theorem slope_base_deck₄ (g : Deck) (q : FlatTorus 4) :
    slope (base (deck₄ g q)) = omega ^ g.2.val * slope (base q) := by
  simp [deck₄, deck]

theorem deck₄_mem (g : Deck) {q : FlatTorus 4} (hq : q ∈ Upper) : deck₄ g q ∈ Upper := by
  rw [mem_upper, slope_base_deck₄]
  exact mul_ne_zero (pow_ne_zero _ omega_ne_zero) hq

instance : MulAction (Multiplicative Deck) Upper where
  smul g q := ⟨deck₄ g.toAdd q, deck₄_mem _ q.2⟩
  one_smul q := Subtype.ext (by
    show deck₄ 0 (q : FlatTorus 4) = q
    simp [deck₄, Prod.mk_zero_zero, deck_zero])
  mul_smul g h q := Subtype.ext (by
    show deck₄ (g.toAdd + h.toAdd) (q : FlatTorus 4) = deck₄ g.toAdd (deck₄ h.toAdd q)
    rw [deck₄, deck₄, deck₄, fibre_join₄, base_join₄, deck_deck, deck_deck, Prod.snd_add]
    rfl)

theorem coe_smul_upper (g : Multiplicative Deck) (q : Upper) :
    ((g • q : Upper) : FlatTorus 4) = deck₄ g.toAdd q := rfl

theorem contMDiff_smul_upper (g : Multiplicative Deck) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (g • · : Upper → Upper) :=
  (ContMDiff.subtypeVal_comp_iff Upper _).1 ((contMDiff_deck₄ g.toAdd).comp contMDiff_subtype_val)

instance : ContinuousConstSMul (Multiplicative Deck) Upper :=
  ⟨fun g => (contMDiff_smul_upper g).continuous⟩

instance : LocallyCompactSpace Upper := Upper.isOpen.locallyCompactSpace

/-- The action on the upper part is free. -/
theorem deck₄_eq_self {g : Deck} {q : FlatTorus 4} (hq : q ∈ Upper) (h : deck₄ g q = q) :
    g = 0 := by
  have h1 : omega ^ g.2.val = 1 := by
    have h' := slope_base_deck₄ g q
    rw [h] at h'
    exact mul_right_cancel₀ hq (h'.symm.trans (one_mul _).symm)
  have hj : g.2 = 0 := phase_eq_one_iff.1 (Circle.ext (by rw [coe_phase, h1, Circle.coe_one]))
  refine deck_eq_self_of_snd_eq_zero hj (q := fibre (d := 2) q) ?_
  have h4 := congrArg (fibre (d := 2)) h
  rwa [deck₄, fibre_join₄] at h4

instance : IsCancelSMul (Multiplicative Deck) Upper :=
  isCancelSMul_iff_eq_one_of_smul_eq.2 fun _ q h =>
    Multiplicative.toAdd.injective (deck₄_eq_self q.2 (congrArg Subtype.val h))

end Knot.CassonGordon.Hex

end
