/-
The Kirby colour on the standard meridians of a handlebody at a root of unity of twice odd order.
-/
import Canon.Bridge.Proofs.WRT.SO3Implementers.CurveOperator
import Canon.Bridge.Proofs.WRT.SO3Implementers.OddTwistPolynomial
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CurveSectors
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalSpanning
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SurjectiveQuotient
import Canon.Lemmas.WRT.OddLevelStabilizer
import Canon.WRT.Pair

/-!
# The Kirby colour on the standard meridians

Let `p = 2m + 1` and let `A` be any primitive `2p`-th root of unity in `ℂ`. The Kirby colour of
the even colours takes the value `p / ‖A² - A⁻²‖²` at the loop value and vanishes at the values
of a loop round the other colours below `m`. So on a meridian it is a multiple of the polynomial
that keeps the vacuum, and on all meridians of the standard handlebody it projects to the line of
the empty link.

## Main results

* `WRT.colouredStabilizer_levelColours`: the value of the Kirby colour on the unknot.
* `WRT.standard_meridian_line`: a meridian multiplies the empty link by the loop value, and the
  Kirby colour on all meridians projects onto the line of the empty link.
-/

noncomputable section

open CategoryTheory Finset Polynomial Canon
open Canon.ChebyshevVacuum (eigenvalue sub_mul_eval_S)
open Canon.Skein.Encircling (loopEigen)
open Canon.StandardSurface (arcCurve)
open scoped Manifold ContDiff

namespace WRT

variable {m g : ℕ} {A : ℂˣ}

/-- The product of multiples is the multiple of the product. -/
private theorem prod_map_eq_pow_smul {ι R B : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
    {f f' : ι → B} {c : R} (h : ∀ i, f i = c • f' i) (l : List ι) :
    (l.map f).prod = c ^ l.length • (l.map f').prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.length_cons, ih, h,
      smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ']

/-- The odd powers below a period, with their inverses, are all the powers but the first. -/
private theorem sum_odd_pow_add_inv {u v : ℂ} (huv : u * v = 1) (hu : u ^ (2 * m + 1) = 1)
    (h1 : u ≠ 1) :
    ∑ s ∈ range m, (u ^ (2 * s + 1) + v ^ (2 * s + 1)) = -1 := by
  have hv : ∀ k ≤ 2 * m + 1, v ^ k = u ^ (2 * m + 1 - k) := fun k hk => by
    calc v ^ k = u ^ (2 * m + 1 - k + k) * v ^ k := by rw [Nat.sub_add_cancel hk, hu, one_mul]
      _ = u ^ (2 * m + 1 - k) * (u * v) ^ k := by rw [pow_add, mul_pow, mul_assoc]
      _ = _ := by rw [huv, one_pow, mul_one]
  have hgeom : ∀ n : ℕ, (u - 1) * ∑ s ∈ range n, (u ^ (2 * s + 1) + u ^ (2 * (s + 1))) =
      u ^ (2 * n + 1) - u := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, mul_add, ih]; ring
  have hrefl : ∑ s ∈ range m, v ^ (2 * s + 1) = ∑ s ∈ range m, u ^ (2 * (s + 1)) := by
    rw [← sum_range_reflect (fun s => u ^ (2 * (s + 1))) m]
    refine sum_congr rfl fun s hs => ?_
    rw [mem_range] at hs
    rw [hv _ (by omega)]
    congr 1
    omega
  rw [sum_add_distrib, hrefl, ← sum_add_distrib]
  refine mul_left_cancel₀ (sub_ne_zero.2 h1) ((hgeom m).trans ?_)
  rw [hu]
  ring

/-- The square of a primitive root of order `2p` has order `p`. -/
private theorem orderOf_sq (hA : IsPrimitiveRoot A (2 * (2 * m + 1))) :
    orderOf (A ^ 2) = 2 * m + 1 := by
  rw [orderOf_pow' A two_ne_zero, ← hA.eq_orderOf, Nat.gcd_mul_right_left,
    Nat.mul_div_cancel_left _ two_pos]

/-- The values of the Kirby colour of the even colours at the values of the loops, times the
differences of the parameters and their inverses. -/
private theorem sub_mul_sub_mul_eval_twistedColor (j : ℕ) :
    (((A ^ 2 : ℂˣ) : ℂ) - (((A ^ 2)⁻¹ : ℂˣ) : ℂ)) *
        ((((A ^ 2) ^ (j + 1) : ℂˣ) : ℂ) - ((((A ^ 2) ^ (j + 1))⁻¹ : ℂˣ) : ℂ)) *
        (twistedColor A (levelColours (2 * m + 1)) 0).eval (eigenvalue (A ^ 2) j) =
      ∑ s ∈ range m, ((((A ^ 2) ^ (j + 2) : ℂˣ) : ℂ) ^ (2 * s + 1) +
          ((((A ^ 2) ^ (j + 2))⁻¹ : ℂˣ) : ℂ) ^ (2 * s + 1)) -
        ∑ s ∈ range m, ((((A ^ 2) ^ j : ℂˣ) : ℂ) ^ (2 * s + 1) +
          ((((A ^ 2) ^ j)⁻¹ : ℂˣ) : ℂ) ^ (2 * s + 1)) := by
  set q := A ^ 2
  have hev : eigenvalue q j =
      -(((q ^ (j + 1) : ℂˣ) : ℂ) + (((q ^ (j + 1))⁻¹ : ℂˣ) : ℂ)) := by
    simp [eigenvalue, ← inv_pow]
  have hlevel : levelColours (2 * m + 1) = (range (2 * m)).filter Even := by
    rw [levelColours, if_neg (by simp [parity_simps]), Nat.add_sub_cancel]
  rw [twistedColor, hlevel, eval_finsetSum, mul_sum, ← sum_sub_distrib]
  refine sum_nbij' (fun i => i / 2) (fun s => 2 * s) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_range, Nat.even_iff] at hi ⊢
    omega
  · intro s hs
    simp only [mem_filter, mem_range, Nat.even_iff] at hs ⊢
    omega
  · intro i hi
    simp only [mem_filter, mem_range, Nat.even_iff] at hi
    omega
  · intro s _
    omega
  · intro i hi
    simp only [mem_filter, mem_range] at hi
    obtain ⟨s, rfl⟩ := hi.2
    have h2 : (s + s) / 2 = s := by omega
    have hsign : ((-1 : ℂ) ^ (s + s)) = 1 := Even.neg_one_pow ⟨s, rfl⟩
    have h0 := sub_mul_eval_S q (s + s)
    have hj := sub_mul_eval_S (q ^ (j + 1)) (s + s)
    rw [← hev] at hj
    rw [hsign, one_mul] at h0 hj
    have hδ : -((q : ℂˣ) : ℂ) - ((q⁻¹ : ℂˣ) : ℂ) = -((q : ℂ) + ((q⁻¹ : ℂˣ) : ℂ)) := by ring
    rw [h2, eval_mul, eval_C, zpow_zero, Units.val_one, mul_one, hδ]
    calc _ = (((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) *
          (Chebyshev.S ℂ (s + s : ℕ)).eval (-((q : ℂ) + ((q⁻¹ : ℂˣ) : ℂ)))) *
        ((((q ^ (j + 1) : ℂˣ) : ℂ) - (((q ^ (j + 1))⁻¹ : ℂˣ) : ℂ)) *
          (Chebyshev.S ℂ (s + s : ℕ)).eval (eigenvalue q j)) := by ring
      _ = _ := by
        rw [h0, hj, ← inv_pow q (j + 1), ← inv_pow q (j + 2), ← inv_pow q j,
          show s + s + 1 = 2 * s + 1 by omega]
        simp only [Units.val_pow_eq_pow_val]
        have hqq : (q : ℂ) ^ (2 * s + 1) * ((q⁻¹ : ℂˣ) : ℂ) ^ (2 * s + 1) = 1 := by
          rw [← mul_pow, q.mul_inv, one_pow]
        simp only [← pow_mul, pow_add, pow_one, pow_two]
        linear_combination
          (-((((q : ℂ) ^ (2 * s + 1)) ^ j) + ((((q⁻¹ : ℂˣ) : ℂ) ^ (2 * s + 1)) ^ j))) * hqq

/-- A meridian multiplies the empty link by the loop value. -/
private theorem apply_arcCurve_vector_empty (i : Fin g)
    (hδ : -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0) :
    bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g)
        (Canon.SkeinAlgebra.mk _ ℂ A (arcCurve g true i.isLt).flatLift)
        (bhmvStateSpace.vector ℂ A (FramedLink.emptyLink (𝓡 3) _)) =
      (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) •
        bhmvStateSpace.vector ℂ A (FramedLink.emptyLink (𝓡 3) _) := by
  set δ := -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 with hδA
  have h0 : PlanarMatching.petalSize (0 : Fin g → ℕ) = 0 := by
    simp [StrandShift.petalSize_eq_rowOffset, StrandShift.rowOffset]
  have hb : StrandShift.bundleEnd (0 : Fin g → ℕ) (2 * (i : ℕ)) = 0 := by
    simp [StrandShift.bundleEnd]
  obtain ⟨D⟩ : Nonempty (PlanarMatching 0 (PlanarMatching.petalSize (0 : Fin g → ℕ))) :=
    h0.symm ▸ ⟨PlanarMatching.id 0⟩
  have hP : TL.IsInternalClasp (TL.jonesWenzl δ 0) :=
    (TL.isJonesWenzl_jonesWenzl fun l _ hl => absurd hl (by omega)).isInternalClasp
  have h := BHMVPlanar.hasBunchSectors_arcCurve
    (isTQFTOperator_bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g)) hδA hδ
    (0 : Fin g → ℕ) i.isLt 0 0 (by rw [h0, hb]; rfl) (TL.jonesWenzl δ 0) hP (TL.diagram δ D)
    (𝟙 _) (𝟙 _)
  have hone : (TL.jonesWenzl δ 0).asHom = 𝟙 (TLCat.of δ 0) := rfl
  have hvec : Submodule.mkQ _ (BHMVPlanar.petalVector A δ (0 : Fin g → ℕ) (TL.diagram δ D)) =
      bhmvStateSpace.vector ℂ A (FramedLink.emptyLink (𝓡 3) _) := by
    refine congrArg Submodule.Quotient.mk
      (BHMVPlanar.petalVector_diagram (L := FramedLink.emptyLink _ _) ?_)
    have : IsEmpty (Fin (PlanarMatching.petalSize (0 : Fin g → ℕ))) :=
      ⟨fun k => Nat.not_lt_zero _ (k.2.trans_eq h0)⟩
    simp [BHMVPlanar.petalNet, Skein.Encircling.capSet, Skein.Encircling.planarLift,
      BHMVPlanar.inSpace, FramedLink.support, FramedLink.emptyLink, FramedLink.map]
  rw [hone] at h
  simp only [Category.comp_id, TL.tensorHom_id_id, Category.id_comp, eqToHom_trans,
    eqToHom_refl] at h
  rw [hvec] at h
  rw [h, show loopEigen A 0 = δ by simp [Skein.Encircling.loopEigen, hδA]]

variable (hm : 1 ≤ m) (hA : IsPrimitiveRoot A (2 * (2 * m + 1)))
include hA

/-- The powers of the square of the root below the order are not one. -/
private theorem sq_pow_ne_one {k : ℕ} (hk : 0 < k) (hk' : k < 2 * m + 1) :
    (((A ^ 2) ^ k : ℂˣ) : ℂ) ≠ 1 := fun h =>
  pow_ne_one_of_lt_orderOf hk.ne' (by rw [orderOf_sq hA]; exact hk') (Units.val_eq_one.1 h)

/-- The powers of the square of the root are roots of unity of order `p`. -/
private theorem sq_pow_pow_eq_one (k : ℕ) : (((A ^ 2) ^ k : ℂˣ) : ℂ) ^ (2 * m + 1) = 1 := by
  rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul, ← orderOf_sq hA,
    pow_orderOf_eq_one, one_pow, Units.val_one]

/-- The Kirby colour vanishes at the values of the loops round the colours `0 < j < m`. -/
private theorem eval_twistedColor_eigenvalue {j : ℕ} (hj : 0 < j) (hjm : j < m) :
    (twistedColor A (levelColours (2 * m + 1)) 0).eval (eigenvalue (A ^ 2) j) = 0 := by
  have hne : ∀ k, 0 < k → 2 * k < 2 * m + 1 →
      (((A ^ 2) ^ k : ℂˣ) : ℂ) - ((((A ^ 2) ^ k)⁻¹ : ℂˣ) : ℂ) ≠ 0 := fun k h1 h2 h =>
    sq_pow_ne_one hA (k := k * 2) (by omega) (by omega) <| by
      rw [pow_mul, pow_two, Units.val_mul]
      nth_rw 2 [sub_eq_zero.1 h]
      exact Units.mul_inv _
  have h := sub_mul_sub_mul_eval_twistedColor (A := A) (m := m) j
  rw [sum_odd_pow_add_inv (Units.mul_inv _) (sq_pow_pow_eq_one hA _)
      (sq_pow_ne_one hA (by omega) (by omega)),
    sum_odd_pow_add_inv (Units.mul_inv _) (sq_pow_pow_eq_one hA _)
      (sq_pow_ne_one hA (by omega) (by omega)), sub_self] at h
  refine (mul_eq_zero.1 h).resolve_left (mul_ne_zero ?_ (hne _ (by omega) (by omega)))
  simpa only [pow_one] using hne 1 one_pos (by omega)

include hm

/-- **The Kirby colour on the unknot.** At any primitive `2p`-th root of unity, `p = 2m + 1`, the
unknot with framing `0` coloured by the Kirby colour has the value `p / ‖A² - A⁻²‖²`. -/
theorem colouredStabilizer_levelColours :
    colouredStabilizer A (levelColours (2 * m + 1)) 0 =
      ((((2 * m + 1 : ℕ) : ℝ) / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ ^ 2 : ℝ) : ℂ) := by
  have hev : eigenvalue (A ^ 2) 0 = -((A ^ 2 : ℂˣ) : ℂ) - (((A ^ 2)⁻¹ : ℂˣ) : ℂ) := by
    simp [eigenvalue]; ring
  have h := sub_mul_sub_mul_eval_twistedColor (A := A) (m := m) 0
  rw [sum_odd_pow_add_inv (Units.mul_inv _) (sq_pow_pow_eq_one hA _)
      (sq_pow_ne_one hA (by omega) (by omega)), hev] at h
  simp only [zero_add, pow_one, pow_zero, inv_one, Units.val_one, one_pow, sum_const, card_range,
    nsmul_eq_mul, ← inv_pow, Units.val_pow_eq_pow_val] at h
  have hd : (A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0 := fun h0 => by
    rw [h0, zero_mul, zero_mul] at h
    have h2 : ((2 * m + 1 : ℕ) : ℂ) = 0 := by push_cast; linear_combination h
    exact absurd (Nat.cast_eq_zero.1 h2) (by omega)
  have hconj : starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ) := by
    rw [Units.val_inv_eq_inv_val, Complex.inv_eq_conj]
    exact (IsPrimitiveRoot.coe_units_iff.2 hA).norm'_eq_one (by omega)
  have hnorm : ((‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ ^ 2 : ℝ) : ℂ) =
      -((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sub, map_pow, map_pow, ← hconj,
      Complex.conj_conj]
    ring
  rw [Complex.ofReal_div, hnorm, Complex.ofReal_natCast,
    eq_div_iff (neg_ne_zero.2 (pow_ne_zero 2 hd))]
  rw [colouredStabilizer]
  simp only [← inv_pow, Units.val_pow_eq_pow_val]
  push_cast at h ⊢
  linear_combination -h

/-- The Kirby colour of a meridian is a multiple of the polynomial that keeps the vacuum. -/
private theorem exists_aeval_twistedColor_eq_smul :
    ∃ c : ℂ, ∀ i : Fin g,
      aeval (bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g)
          (Canon.SkeinAlgebra.mk _ ℂ A (arcCurve g true i.isLt).flatLift))
          (twistedColor A (levelColours (2 * m + 1)) 0) =
        c • aeval (bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g)
          (Canon.SkeinAlgebra.mk _ ℂ A (arcCurve g true i.isLt).flatLift))
          (∏ j ∈ Finset.Ico 1 m, (X - C (eigenvalue (A ^ 2) j))) := by
  set w := twistedColor A (levelColours (2 * m + 1)) 0
  set P : ℂ[X] := ∏ j ∈ Finset.Ico 1 m, (X - C (eigenvalue (A ^ 2) j))
  have hP0 : P.eval (eigenvalue (A ^ 2) 0) ≠ 0 :=
    ChebyshevVacuum.eval_prod_ne_zero (Or.inl (orderOf_sq hA))
  refine ⟨w.eval (eigenvalue (A ^ 2) 0) / P.eval (eigenvalue (A ^ 2) 0), fun i => ?_⟩
  set Ψ := bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g)
  have hker : ∀ Q : ℂ[X], aeval (Canon.SkeinAlgebra.mk (StandardCollar.orientation g) ℂ A
      (arcCurve g true i.isLt).flatLift) Q ∈
        Canon.QuantumRep.nullSkeinIdeal (StandardCollar.orientation g) ℂ A →
      aeval (Ψ (Canon.SkeinAlgebra.mk _ ℂ A (arcCurve g true i.isLt).flatLift)) Q = 0 :=
    fun Q hQ => by
      have h0 := (Canon.QuantumRep.mem_nullSkeinIdeal _ ℂ A).1 hQ (StandardCollar.surface g) [g]
        (StandardCollar.collar g) (StandardCollar.isBoundaryCollar g) id contMDiff_id
        Function.injective_id (isOrientationPreserving_id _)
      change Ψ (Canon.SkeinAlgebra.inducedMap ℂ A contMDiff_id Function.injective_id
        (isOrientationPreserving_id (StandardCollar.orientation g)) _) = 0 at h0
      rwa [Canon.SkeinAlgebra.map_id_apply, ← aeval_algHom_apply] at h0
  obtain ⟨hS, hC⟩ := HeegaardSplitting.aeval_flatLift_chebyshev_mem_nullSkeinIdeal
    (oF := Manifold.Orientation.ofOther (StandardCollar.orientation g)) hm
    (IsPrimitiveRoot.coe_units_iff.2 hA) (arcCurve g true i.isLt)
  rw [Manifold.Orientation.toOther_ofOther] at hS hC
  have h := Skein.aeval_eq_zero_of_eval_loopEigen_of_odd hA (hker _ hS) (hker _ hC)
    (Q := w - C (w.eval (eigenvalue (A ^ 2) 0) / P.eval (eigenvalue (A ^ 2) 0)) * P)
    fun j hj => by
      rw [show loopEigen A j = eigenvalue (A ^ 2) j from
        (BHMVPlanar.eigenvalue_sq (K := ℂ) j).symm, eval_sub, eval_mul, eval_C, sub_eq_zero]
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact (div_mul_cancel₀ _ hP0).symm
      · have hPj : P.eval (eigenvalue (A ^ 2) j) = 0 := by
          rw [eval_prod]
          exact prod_eq_zero (i := j) (Finset.mem_Ico.2 ⟨hj0, hj⟩) (by simp)
        rw [eval_twistedColor_eigenvalue hA hj0 hj, hPj, mul_zero]
  rwa [map_sub, map_mul, aeval_C, ← Algebra.smul_def, sub_eq_zero] at h

/-- The product of the vacuum polynomials at the standard meridians projects onto the line of the
empty link. -/
private theorem prod_meridians_mem
    {l : List (Fin g)} (hl : l.Nodup) (hmem : ∀ i, i ∈ l) (v : bhmvStateSpace ℂ A [g]) :
    (l.map fun i : Fin g => aeval (bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g)
        (Canon.SkeinAlgebra.mk _ ℂ A (arcCurve g true i.isLt).flatLift))
        (∏ j ∈ Finset.Ico 1 m, (X - C (eigenvalue (A ^ 2) j)))).prod v ∈
      ℂ ∙ bhmvStateSpace.vector ℂ A (FramedLink.emptyLink (𝓡 3) _) := by
  have hord : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)) := IsPrimitiveRoot.coe_units_iff.2 hA
  have hq := orderOf_sq hA
  set Ψ := bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g)
  have hΨ : ∀ L, IsTQFTOperator (StandardCollar.isBoundaryCollar g) L
      (Ψ (Canon.SkeinAlgebra.mk _ ℂ A L)) :=
    isTQFTOperator_bhmvRepresentation ℂ A _
  obtain ⟨-, z, -, hz⟩ := BHMVPlanar.exists_adds_meridians_longitudes hΨ
  let e : Fin g → (k : Fin [g].length) × Fin [g][(k : ℕ)] := fun i => ⟨0, i⟩
  have hsurj : ∀ q, ∃ i, e i = q := fun ⟨k, j⟩ => by
    obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) k 0
    exact ⟨j, rfl⟩
  choose f hf using hsurj
  have hinj : Function.Injective e := fun i j h => eq_of_heq (Sigma.mk.inj_iff.1 h).2
  have hfe : ∀ i, f (e i) = i := fun i => hinj (hf (e i))
  have h := BHMVPlanar.prod_meridians_mem_vacuum_line (K := ℂ) (A := A) (genera := [g]) (M := m)
    hm (Or.inl hq) (fun _ q => ⟨Ψ (z q), hz q,
      BHMVPlanar.aeval_longitude_eq_one ⟨m, rfl⟩ (by omega) hord (hz q)⟩)
    (hl.map hinj) (fun q => List.mem_map.2 ⟨f q, hmem _, hf q⟩)
    (T := fun q => Ψ (Canon.SkeinAlgebra.mk _ ℂ A (arcCurve g true (f q).isLt).flatLift))
    (fun q => by
      have h := BHMVPlanar.adds_flatLift_arcCurve (Φ := Ψ) (f q).isLt hΨ
      conv_lhs => rw [← hf q]
      exact h) v
  simpa [List.map_map, Function.comp_def, hfe] using h

/-- **The Kirby colour on the standard meridians.** A meridian multiplies the empty link by the
loop value, and the product over all meridians of the Kirby colour maps every vector of the state
space of the standard handlebody into the line of the empty link. -/
theorem standard_meridian_line :
    (∀ i : Fin g, bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g)
        (Canon.SkeinAlgebra.mk _ ℂ A (arcCurve g true i.isLt).flatLift)
        (bhmvStateSpace.vector ℂ A (FramedLink.emptyLink (𝓡 3) _)) =
      (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) •
        bhmvStateSpace.vector ℂ A (FramedLink.emptyLink (𝓡 3) _)) ∧
    ∀ l : List (Fin g), l.Nodup → (∀ i, i ∈ l) → ∀ v,
      (l.map fun i : Fin g =>
          aeval (bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g)
              (Canon.SkeinAlgebra.mk _ ℂ A (arcCurve g true i.isLt).flatLift))
            (twistedColor A (levelColours (2 * m + 1)) 0)).prod v ∈
        ℂ ∙ bhmvStateSpace.vector ℂ A (FramedLink.emptyLink (𝓡 3) _) := by
  have hord : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)) := IsPrimitiveRoot.coe_units_iff.2 hA
  refine ⟨fun i => apply_arcCurve_vector_empty i fun h0 => ?_, fun l hl hmem v => ?_⟩
  · have h4 : (((A ^ 2) ^ 2 : ℂˣ) : ℂ) = -1 := by
      have hAA : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := A.mul_inv
      push_cast
      linear_combination (-(A : ℂ) ^ 2) * h0 - ((A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) + 1) * hAA
    have h := sq_pow_pow_eq_one hA 2
    rw [h4, Odd.neg_one_pow ⟨m, rfl⟩] at h
    norm_num at h
  obtain ⟨c, hc⟩ := exists_aeval_twistedColor_eq_smul (g := g) hm hA
  rw [prod_map_eq_pow_smul hc, LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (prod_meridians_mem hm hA hl hmem v)

end WRT

end
