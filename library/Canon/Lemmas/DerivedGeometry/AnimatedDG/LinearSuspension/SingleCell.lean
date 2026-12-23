import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.CellCoordinates
import Canon.Lemmas.DerivedGeometry.Cells.Basic

/-!
# Coordinates of an extension by one cell

In the extension of a dg algebra by one cell every element is uniquely a sum of powers of the cell
times elements of the base, a cell of odd degree occurring at most once.  With the opposite of the
cell as generator this gives cell coordinates, which move along isomorphisms under the base.

* `DerivedGeometry.CellCoordinates.singleCell`: the coordinates.
* `DerivedGeometry.CellCoordinates.ofIso`: their transport.
-/

universe u

open CategoryTheory CommDGAlgCat

noncomputable section

namespace DerivedGeometry

attribute [local instance] CellExtension.order

variable {k : Type u} [CommRing k]

namespace CellCoordinates

/-- Coordinates move along an isomorphism under the base. -/
def ofIso {R R' R'' : CommDGAlgCat.{u} k} {i : R ⟶ R'} {i' : R ⟶ R''} {n : ℕ}
    (c : CellCoordinates i n) (e : R' ≅ R'') (he : i ≫ e.hom = i') : CellCoordinates i' n where
  gen := e.hom.hom.toAlgHom c.gen
  gen_mem := e.hom.hom.map_mem c.gen_mem
  exists_d_gen := by
    obtain ⟨z, hz⟩ := c.exists_d_gen
    refine ⟨z, ?_⟩
    rw [← e.hom.hom.map_d, ← hz, ← he]
    rfl
  coeff r := c.coeff r ∘ₗ e.inv.hom.toAlgHom.toLinearMap
  coeff_mem hx r := c.coeff_mem (e.inv.hom.map_mem hx) r
  coeff_gen_pow_mul r s b := by
    have h : ∀ y : R'.obj.carrier, e.inv.hom.toAlgHom (e.hom.hom.toAlgHom y) = y :=
      fun y => congrArg (fun f : R' ⟶ R' => f.hom.toAlgHom y) e.hom_inv_id
    subst he
    show c.coeff r (e.inv.hom.toAlgHom
      (e.hom.hom.toAlgHom c.gen ^ s * e.hom.hom.toAlgHom (i.hom.toAlgHom b))) = _
    rw [← map_pow, ← map_mul, h]
    exact c.coeff_gen_pow_mul r s b
  exists_expansion x := by
    obtain ⟨N, hN, hx⟩ := c.exists_expansion (e.inv.hom.toAlgHom x)
    refine ⟨N, hN, ?_⟩
    subst he
    refine (congrArg (fun f : R'' ⟶ R'' => f.hom.toAlgHom x) e.inv_hom_id).symm.trans ?_
    show e.hom.hom.toAlgHom (e.inv.hom.toAlgHom x) = _
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_pow]
    rfl

section SingleCell

variable {ι : Type u} [Unique ι] (B : CommDGAlgCat.{u} k) (n : ℕ)

/-- The exponent of a power of the cell, when it is allowed. -/
def powerExponent (r : ℕ) (h : Odd n → r ≤ 1) :
    FreeExtension.Exponent (fun _ : ι => n) :=
  ⟨Finsupp.single (default : ι) r, fun i hi => by
    rw [Unique.eq_default i]
    rw [Finsupp.single_eq_same]
    exact h hi⟩

/-- The coefficient of a power of the opposite of the cell. -/
def singleCoeff (r : ℕ) :
    FreeExtension B (fun _ : ι => n) →ₗ[k] B.obj.carrier :=
  if h : Odd n → r ≤ 1 then
    ((-1 : k) ^ r) •
      ((CommDGAlgCat.degreeSign B ^ (r * n)) ∘ₗ FreeExtension.coeff (powerExponent n r h))
  else 0

variable {B}

theorem degreeSign_pow_pow (p : ℕ) (b : B.obj.carrier) :
    (CommDGAlgCat.degreeSign B ^ p) ((CommDGAlgCat.degreeSign B ^ p) b) = b := by
  have h : CommDGAlgCat.degreeSign B * CommDGAlgCat.degreeSign B = 1 :=
    LinearMap.ext degreeSign_degreeSign
  rw [← Module.End.mul_apply, ← (Commute.refl (CommDGAlgCat.degreeSign B)).mul_pow, h, one_pow,
    Module.End.one_apply]

variable [LinearOrder ι]

/-- The powers of the cell are the monomials. -/
theorem gen_pow_eq_monomial (s : ℕ) :
    FreeExtension.gen B (fun _ : ι => n) (default : ι) ^ s =
      FreeExtension.monomial B (fun _ : ι => n) (Finsupp.single (default : ι) s) 1 := by
  induction s with
  | zero => rw [pow_zero, Finsupp.single_zero]; rfl
  | succ s ih =>
    rw [pow_succ, ih, FreeExtension.gen,
      FreeExtension.monomial_mul_monomial_of_mem _ _ _ (SetLike.one_mem_graded B.obj.deg),
      FreeExtension.crossing_eq_zero (fun i _ j _ => le_of_eq (Subsingleton.elim i j)),
      ← Finsupp.single_add, mul_one, Nat.cast_zero, mul_zero, add_zero, Int.negOnePow_zero,
      Units.val_one, one_smul]

/-- A power of the opposite of the cell times an element of the base, as a term. -/
theorem neg_gen_pow_mul (s : ℕ) (b : B.obj.carrier) :
    (-FreeExtension.gen B (fun _ : ι => n) (default : ι)) ^ s *
        FreeExtension.monomial B (fun _ : ι => n) 0 b =
      ((-1 : k) ^ s) • FreeExtension.monomial B (fun _ : ι => n)
        (Finsupp.single (default : ι) s) ((CommDGAlgCat.degreeSign B ^ (s * n)) b) := by
  rw [neg_pow, mul_assoc, gen_pow_eq_monomial, FreeExtension.monomial_mul_monomial,
    FreeExtension.crossing_zero_right, Nat.cast_zero, Int.negOnePow_zero, Units.val_one, one_smul,
    add_zero, FreeExtension.weight_single, one_mul, Algebra.smul_def, map_pow, map_neg, map_one]

theorem singleCoeff_pow_mul (r s : ℕ) (b : B.obj.carrier) :
    singleCoeff B n r ((-FreeExtension.gen B (fun _ : ι => n) (default : ι)) ^ s *
        FreeExtension.monomial B (fun _ : ι => n) 0 b) =
      if r = s ∧ (Odd n → r ≤ 1) then b else 0 := by
  rw [neg_gen_pow_mul n s b]
  by_cases hr : Odd n → r ≤ 1
  swap
  · rw [singleCoeff, dif_neg hr, LinearMap.zero_apply, if_neg fun h => hr h.2]
  rw [singleCoeff, dif_pos hr, LinearMap.smul_apply, LinearMap.comp_apply, map_smul]
  by_cases hrs : r = s
  · subst hrs
    rw [if_pos ⟨rfl, hr⟩, show FreeExtension.coeff (powerExponent n r hr)
      (FreeExtension.monomial B (fun _ : ι => n) (Finsupp.single (default : ι) r)
        ((CommDGAlgCat.degreeSign B ^ (r * n)) b)) = _ from
      FreeExtension.coeff_monomial_self (powerExponent n r hr) _, map_smul, degreeSign_pow_pow,
      smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  · rw [if_neg fun h => hrs h.1, FreeExtension.coeff_monomial_of_ne, smul_zero, map_zero,
      smul_zero]
    exact fun h => hrs ((Finsupp.single_injective _ h).symm)

theorem exists_singleCoeff_expansion (x : FreeExtension B (fun _ : ι => n)) :
    ∃ N : ℕ, (∀ r, N ≤ r → singleCoeff B n r x = 0) ∧
      x = ∑ r ∈ Finset.range N,
        (-FreeExtension.gen B (fun _ : ι => n) (default : ι)) ^ r *
          FreeExtension.monomial B (fun _ : ι => n) 0 (singleCoeff B n r x) := by
  induction x using FreeExtension.induction_homogeneous with
  | zero => exact ⟨0, fun r _ => map_zero _, rfl⟩
  | add p q hp hq =>
    obtain ⟨N, hN, hp⟩ := hp
    obtain ⟨M, hM, hq⟩ := hq
    refine ⟨max N M, fun r hr => by
      rw [map_add, hN r (le_of_max_le_left hr), hM r (le_of_max_le_right hr), add_zero], ?_⟩
    rw [sum_range_eq_of_le (le_max_left N M) fun r hr => by
      rw [hN r hr, map_zero, mul_zero]] at hp
    rw [sum_range_eq_of_le (le_max_right N M) fun r hr => by
      rw [hM r hr, map_zero, mul_zero]] at hq
    rw [Finset.sum_congr rfl fun r _ => by rw [map_add, map_add, mul_add], Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) hp hq
  | mono e i a _ =>
    obtain ⟨s, rfl⟩ : ∃ s, e = Finsupp.single (default : ι) s :=
      ⟨e (default : ι), Finsupp.ext fun u => by
        rw [Unique.eq_default u]; rw [Finsupp.single_eq_same]⟩
    have key : FreeExtension.monomial B (fun _ : ι => n)
        (Finsupp.single (default : ι) s) a =
        (-FreeExtension.gen B (fun _ : ι => n) (default : ι)) ^ s *
          FreeExtension.monomial B (fun _ : ι => n) 0
            (((-1 : k) ^ s) • (CommDGAlgCat.degreeSign B ^ (s * n)) a) := by
      rw [neg_gen_pow_mul, map_smul, degreeSign_pow_pow, map_smul, smul_smul, ← mul_pow,
        neg_one_mul, neg_neg, one_pow, one_smul]
    rw [key]
    generalize ((-1 : k) ^ s) • (CommDGAlgCat.degreeSign B ^ (s * n)) a = b
    refine ⟨s + 1, fun r hr => by rw [singleCoeff_pow_mul, if_neg (by omega)], ?_⟩
    rw [Finset.sum_eq_single_of_mem s (Finset.self_mem_range_succ s)
      fun r _ hrs => by
        rw [singleCoeff_pow_mul, if_neg fun h => hrs h.1, map_zero, mul_zero],
      singleCoeff_pow_mul]
    by_cases hs : Odd n → s ≤ 1
    · rw [if_pos ⟨rfl, hs⟩]
    · rw [if_neg fun h => hs h.2, map_zero, mul_zero, neg_gen_pow_mul,
        FreeExtension.monomial_of_not_isAllowed fun h => hs fun hn => by
          simpa using h (default : ι) hn, smul_zero]

end SingleCell

variable [Algebra ℚ k] (B : CommDGAlgCat.{u} k) (n : ℕ) (z : B.obj.carrier)
  (hz : z ∈ B.obj.deg ((n : ℤ) - 1)) (hdz : B.obj.d z = 0)

/-- The extension by one cell. -/
abbrev singleExtension : CellExtension B :=
  CellExtension.ofCycles B (fun _ : PUnit.{u + 1} => n) (fun _ => z) (fun _ => hz) fun _ => hdz

/-- **The coordinates of an extension by one cell**, with the opposite of the cell as generator. -/
def singleCell : CellCoordinates (singleExtension B n z hz hdz).incl n where
  gen := -(singleExtension B n z hz hdz).gen PUnit.unit
  gen_mem := neg_mem ((singleExtension B n z hz hdz).gen_mem PUnit.unit)
  exists_d_gen := ⟨-z, by
    rw [map_neg, map_neg]
    exact congrArg Neg.neg (CellExtension.ofCycles_d_gen _ _ _ _ PUnit.unit).symm⟩
  coeff := singleCoeff (ι := PUnit.{u + 1}) B n
  coeff_mem {N x} hx r := by
    change FreeExtension B (fun _ : PUnit.{u + 1} => n) at x
    show singleCoeff (ι := PUnit.{u + 1}) B n r x ∈ B.obj.deg (N - n * r)
    by_cases hr : Odd n → r ≤ 1
    · rw [singleCoeff, dif_pos hr, LinearMap.smul_apply, LinearMap.comp_apply]
      refine Submodule.smul_mem _ _ ?_
      have h := FreeExtension.mem_deg.1 hx (powerExponent n r hr)
      rw [show N - ((FreeExtension.weight (fun _ : PUnit.{u + 1} => n)
          (powerExponent n r hr).1 : ℕ) : ℤ) = N - (n : ℤ) * r by
        simp [powerExponent, mul_comm]] at h
      rw [FreeExtension.degreeSign_pow_apply _ h]
      exact zsmul_mem h _
    · rw [singleCoeff, dif_neg hr, LinearMap.zero_apply]
      exact zero_mem _
  coeff_gen_pow_mul :=
    @singleCoeff_pow_mul k _ PUnit.{u + 1} _ B n (singleExtension B n z hz hdz).order
  exists_expansion :=
    @exists_singleCoeff_expansion k _ PUnit.{u + 1} _ B n (singleExtension B n z hz hdz).order

end CellCoordinates

end DerivedGeometry

end
