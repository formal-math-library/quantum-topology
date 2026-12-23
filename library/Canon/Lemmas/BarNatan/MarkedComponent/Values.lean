/-
The values of cobordisms whose boundary circles are closed by disks.
-/
import Canon.Lemmas.BarNatan.DottedFourTu
import Canon.Lemmas.BarNatan.MarkedComponent.Functions
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.DiscBasisValues

/-!
# Closing the boundary circles of a cobordism by disks

When the boundary circles of a cobordism are closed by disks, some of them with a dot, a closed
surface is left.  The field theory of the Frobenius algebra `ℤ[h][x]/(x² - hx)` gives it a value in
`ℤ[h]`.  The value respects the relations `S`, `T` and `4Tu`, so it is defined on the morphisms of
`BarNatan.Cob3l k`.

## Main definitions and results

* `BarNatan.closeValue S C`: the value of `C`, with a dot for each port in `S`.
* `BarNatan.respectsFourTube_closeValue`: it respects the three relations.
-/

open Finset Polynomial Published3 KhovanovB
open scoped QuadraticAlgebra

namespace BarNatan

open ComparisonTheorems.WehrliEmbedded
open Cobordism (oldPort newPort)

variable {k : ℕ} {O O' : Smoothing k}

/-! ### Values of a component -/

/-- A torus has the value two. -/
theorem componentValue_one_zero_zero {R : Type*} [CommRing R] (h t : R) :
    componentValue h t 1 0 0 = 2 := by
  simp [componentValue, rankTwoCounit, two_mul, one_add_one_eq_two]

/-- A component of genus `g` with `n + 1` dots has the value `h ^ (g + n)`. -/
theorem componentValue_succ {R : Type*} [CommRing R] (h : R) (g n : ℕ) :
    componentValue h 0 g (n + 1) 0 = h ^ (g + n) := by
  have hω : (ω : QuadraticAlgebra R 0 h) * ω = algebraMap R _ h * ω := by
    rw [QuadraticAlgebra.omega_mul_omega_eq_add]
    simp [Algebra.smul_def]
  have h1 : ∀ n : ℕ, (ω : QuadraticAlgebra R 0 h) ^ (n + 1) = algebraMap R _ (h ^ n) * ω := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, mul_assoc, hω, ← mul_assoc, ← map_mul, ← pow_succ]
  have h2 : ∀ g : ℕ, (ω : QuadraticAlgebra R 0 h) * (2 * ω - algebraMap R _ h) ^ g =
      algebraMap R _ (h ^ g) * ω := by
    intro g
    induction g with
    | zero => simp
    | succ g ih =>
      rw [pow_succ, ← mul_assoc, ih, pow_succ, map_mul]
      linear_combination 2 * algebraMap R _ (h ^ g) * hω
  rw [componentValue, pow_zero, mul_one, h1, mul_assoc, h2, ← mul_assoc, ← map_mul, ← pow_add,
    add_comm n, ← Algebra.smul_def, map_smul]
  simp [rankTwoCounit]

/-! ### The values of dotted cobordisms -/

/-- The value in `ℤ[h]` of the closed surface that is left of the dotted cobordism `C` when its
boundary circles are closed by disks, with one dot for each port in `S` on its component. -/
noncomputable def dottedValue (S : Finset (Port O O')) (C : DottedCobordism O O') : ℤ[X] :=
  dottedEntry X 0 (reread (circlesEquiv O O') C) S ∅

/-- Neck cutting for the values. -/
theorem dottedValue_neckOff (S : Finset (Port O O')) (D : DottedCobordism (O.addLoops 2) O') :
    dottedValue S D.neckOff = dottedValue S (D.capOff ![1, 0]) + dottedValue S (D.capOff ![0, 1]) -
      X * dottedValue S (D.capOff ![0, 0]) := by
  have hold : ∀ x, circlesEquivTwo O O' (oldPort 2 x) = oldPort 2 (circlesEquiv O O' x) := by
    rintro (i | x | i)
    · exact i.elim0
    · rfl
    · exact Fin.elim0 i
  have hnew : ∀ j, circlesEquivTwo O O' (newPort _ _ j) = newPort O O' j := fun _ => rfl
  unfold dottedValue
  rw [← neckOff_reread _ _ hold hnew, ← capOff_reread _ _ hold hnew, ← capOff_reread _ _ hold hnew,
    ← capOff_reread _ _ hold hnew, ← DottedCobordism.neck_comp, ← DottedCobordism.caps_comp,
    ← DottedCobordism.caps_comp, ← DottedCobordism.caps_comp]
  exact dottedEntry_neck_comp _ _ _ _ _

/-- The value of a cobordism with a tube between two of four further loops and disks on the other
two. -/
theorem dottedValue_tube_comp (S : Finset (Port O O')) {a b : Fin 4} (hab : a ≠ b)
    (D : DottedCobordism (O.addLoops 4) O') :
    dottedValue S ((DottedCobordism.ofCobordism (Cobordism.tube O a b)).comp D) =
      dottedValue S ((DottedCobordism.caps O fun j => if j = a then 1 else 0).comp D) +
        dottedValue S ((DottedCobordism.caps O fun j => if j = b then 1 else 0).comp D) -
        X * dottedValue S ((DottedCobordism.caps O fun _ => 0).comp D) := by
  have hcaps : ∀ (d : Fin 2 → ℕ) (e : Fin 4 → ℕ),
      (∀ j, (if j = a then d 0 else if j = b then d 1 else 0) = e j) →
      ((DottedCobordism.ofCobordism (Cobordism.spread O a b)).comp D).capOff d =
        (DottedCobordism.caps O e).comp D := fun d e h => by
    rw [← DottedCobordism.caps_comp, ← DottedCobordism.comp_assoc,
      DottedCobordism.caps_comp_spread O hab, funext h]
  rw [← DottedCobordism.neck_comp_spread O hab, DottedCobordism.comp_assoc,
    DottedCobordism.neck_comp, dottedValue_neckOff,
    hcaps ![1, 0] (fun j => if j = a then 1 else 0) fun j => by simp,
    hcaps ![0, 1] (fun j => if j = b then 1 else 0) fun j => ?_,
    hcaps ![0, 0] (fun _ => 0) fun j => by simp]
  by_cases hj : j = a
  · simp [hj, hab]
  · simp [hj]

/-! ### The values of cobordisms -/

/-- The value in `ℤ[h]` of the closed surface that is left of the cobordism `C` when its boundary
circles are closed by disks, with one dot for each port in `S` on its component. -/
noncomputable def closeValue (S : Finset (Port O O')) (C : Cobordism O O') : ℤ[X] :=
  dottedValue S (DottedCobordism.ofCobordism C)

/-- **The value respects the relations `S`, `T` and `4Tu`.** -/
theorem respectsFourTube_closeValue (S : Finset (Port O O')) :
    RespectsFourTube (closeValue S) where
  sphere C hC := dottedEntry_eq_zero_of_mem_closed X 0 _
    (Multiset.mem_map_of_mem (fun g => (g, 0)) hC) _ _
  torus C := by
    unfold closeValue
    rw [DottedCobordism.ofCobordism_addClosed]
    refine (dottedEntry_addClosed X 0 (reread (circlesEquiv O O') _) 1 0 _ _).trans ?_
    rw [componentValue_one_zero_zero, two_mul]
    rfl
  fourTube D := by
    unfold closeValue
    simp only [DottedCobordism.ofCobordism_comp]
    rw [dottedValue_tube_comp S (by decide), dottedValue_tube_comp S (by decide),
      dottedValue_tube_comp S (by decide), dottedValue_tube_comp S (by decide)]
    ring

/-- The value of a cobordism whose components are the fibres of a labelling of its ports. -/
theorem closeValue_eq_prod {L : Type*} [DecidableEq L] (S : Finset (Port O O')) (C : Cobordism O O')
    (f : Port O O' → L) (g : L → ℕ) (hf : ∀ x y, C.rel.r x y ↔ f x = f y)
    (hg : ∀ x, C.genus x = g (f x)) :
    closeValue S C = (∏ c ∈ univ.image f, componentValue X 0 (g c) #{x ∈ S | f x = c} 0) *
      (C.closed.map fun c => componentValue (X : ℤ[X]) 0 c 0 0).prod := by
  refine (dottedEntry_eq_prod_label X 0 (reread (circlesEquiv O O') (DottedCobordism.ofCobordism C))
    (fun x => f (circlesEquiv O O' x)) g (fun _ => 0) (fun x y => hf _ _) (fun x => hg _)
    (fun x => rfl) S ∅).trans ?_
  have himg : univ.image (fun x => f (circlesEquiv O O' x)) = univ.image f := by
    ext c
    simp only [mem_image, mem_univ, true_and]
    exact (circlesEquiv O O').exists_congr_left.trans (by simp)
  have h0 : ∀ s : Finset (Smoothing.circles 0).Loop, s.card = 0 := fun s =>
    card_eq_zero.2 (eq_empty_of_forall_notMem fun l => Fin.elim0 l)
  have hcl : (reread (circlesEquiv O O') (DottedCobordism.ofCobordism C)).closed =
      C.closed.map fun g => (g, 0) := rfl
  rw [himg, hcl, Multiset.map_map]
  refine congrArg₂ (· * ·) (prod_congr rfl fun c _ => ?_) rfl
  rw [h0, zero_add]
  rfl

end BarNatan
