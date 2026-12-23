/-
The universal invariant of sliced bottom tangles in the two presentations of the h-adic quantum
group over series in a square root.
-/
import Canon.Bridge.Proofs.Hopf.BeadNaturality
import Canon.Bridge.Proofs.Hopf.UniversalInvariant
import Canon.Bridge.Proofs.QuantumGroup.Formal.Equiv
import Canon.Lemmas.Hadic.BeadProductLevel
import Canon.Lemmas.Hadic.BottomTangleInvariant
import Canon.Lemmas.Hopf.TangleBeads
import Canon.Lemmas.QuantumGroup.HadicPBW.BaseAlgebra
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClaspInvariant
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Evaluation

/-!
# The universal invariants of bottom tangles in `U_√h` in the two parts of the library

When the antipode, the R-matrix and the balanced element correspond, the universal invariant of a
sliced word is the universal invariant of its bottom tangle diagram: both agree, modulo every
power of `h`, with the product of the truncated beads.

## Main definitions

* `Bridge.UhFormal.polyClass`: the class in `U_√h` of a polynomial over the symbols.

## Main statements

* `Bridge.UhFormal.power_bottomTangleInvariant`: the two universal invariants agree.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup Canon.BeadCalculus
open scoped TensorProduct

namespace Bridge.UhFormal

open QuantumGroup (CartanDatum UhB UhSqrt)
open Diagram.Sliced (bottomBeads)

variable {I : Type*} {k : Type*} [Field k] [CharZero k] [Algebra ℚ k] {C : CartanDatum I} {n : ℕ}

variable (C) in
/-- The class in `U_√h` of a series over the symbols of the other part of the library, with `ℏ = X ^ 2`. -/
abbrev formalClass (u : PowerSeries (Free I k)) : U k C :=
  ofFormal C (Canon.FormalQuantumGroup.mk C.toOther.a (scaling k C) u)

/-- Series that agree below `ℏ ^ K` have classes congruent modulo `X ^ K`. -/
theorem mk_formalClass_congr {K : ℕ} {u v : PowerSeries (Free I k)}
    (h : ∀ m < K, coeff m u = coeff m v) :
    Hadic.Truncation.mk k (U k C) K (formalClass C u) =
      Hadic.Truncation.mk k (U k C) K (formalClass C v) := by
  obtain ⟨w, hw⟩ := (X_pow_dvd_iff (n := K) (φ := u - v)).2 fun m hm ↦ by
    rw [map_sub, h m hm, sub_self]
  rw [← sub_eq_zero, ← map_sub, formalClass, formalClass, ← map_sub, ← map_sub, hw]
  refine (Hadic.Truncation.mk_eq_zero_iff k).2
    ⟨(X : k⟦X⟧) ^ K • seriesMk C (Canon.HAdic.squareParameter (k := k) w), ?_⟩
  rw [ofFormal_mk, map_mul, map_mul, Canon.HAdic.squareParameter_X_pow, map_pow, seriesMk_X,
    smul_pow, one_pow, smul_one_mul, smul_smul, ← pow_add, two_mul]

variable (C) in
/-- The class in `U_√h` of a polynomial over the symbols of the other part of the library. -/
def polyClass : Polynomial (Free I k) →ₐ[k] U k C where
  toRingHom := ((ofFormal C).comp
    (Canon.FormalQuantumGroup.mk C.toOther.a (scaling k C)).toRingHom).comp
      (polySeries (k := k) (Free I k)).toRingHom
  commutes' c := by
    change formalClass C (polySeries (k := k) (Free I k) (algebraMap k _ c)) = _
    refine (single k C).injective ?_
    rw [AlgHom.commutes, single_ofFormal, IsScalarTower.algebraMap_apply k k⟦X⟧ (U k C),
      AlgEquiv.commutes, AlgHom.commutes (Canon.FormalQuantumGroup.mk _ _), AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply k k⟦X⟧]

theorem polyClass_apply (p : Polynomial (Free I k)) :
    polyClass C p = formalClass C (p : PowerSeries (Free I k)) :=
  rfl

/-- A polynomial in a leg. -/
theorem legHom_polyClass (i : Fin n) (p : Polynomial (Free I k)) :
    legHom C i (polyClass C p) =
      rootTensorValue C.toOther.a (scaling k C) n (Canon.LegMerge.inLeg i p) := by
  rw [polyClass_apply, formalClass, legHom_ofFormal, rootTensorValue_inLeg]

/-- The classes of a tensor of polynomials in the completed tensor power. -/
theorem power_mapPower (x : ⨂[k] _ : Fin n, Polynomial (Free I k)) :
    power k C n (Hadic.toCompletion k _ (mapPower k⟦X⟧ (polyClass C).toLinearMap n x)) =
      rootTensorValue C.toOther.a (scaling k C) n x := by
  let f : (⨂[k] _ : Fin n, Polynomial (Free I k)) →ₐ[k] Power k C n :=
    Canon.tensorPowerLift (fun i => ((legHom C i).restrictScalars k).comp (polyClass C))
      fun i j hij x y => commute_legHom (C := C) hij (polyClass C x) (polyClass C y)
  have hf : f = rootTensorValue C.toOther.a (scaling k C) n :=
    PiTensorProduct.algHom_ext fun i => AlgHom.ext fun p => by
      simp only [f, AlgHom.comp_apply]
      erw [Canon.tensorPowerLift_single]
      exact legHom_polyClass i p
  rw [← hf]
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul_tprod r v =>
    rw [map_smul (mapPower k⟦X⟧ (polyClass C).toLinearMap n), mapPower_tprod,
      ← algebraMap_smul k⟦X⟧ r (PiTensorProduct.tprod k⟦X⟧ _), map_smul (Hadic.toCompletion k _),
      map_smul (power k C n), map_smul f, ← algebraMap_smul k⟦X⟧ r (f _)]
    congr 1
    rw [power_tprod]
    simp [f, Canon.tensorPowerLift]

variable [Fintype I] [DecidableEq I] {w : List I}
  (h : IsStandardData C.toOther (scaling k C) w)

omit [Fintype I] [DecidableEq I] in
/-- A truncated two-tensor has the class of its series modulo `X ^ K`. -/
theorem mk_mapSquare_pairTrunc {K : ℕ} (u : PowerSeries (⨂[k] _ : Fin 2, Free I k))
    (R : Hadic.completedTensor k (U k C) (U k C))
    (hR : square k C R =
      rootMk C.toOther.a (scaling k C) 2 (Canon.HAdic.squareParameter (k := k) u)) :
    Hadic.Truncation.mk k _ K (Hadic.toCompletion k _
        (mapSquare k⟦X⟧ (polyClass C).toLinearMap (pairTrunc K u))) =
      Hadic.Truncation.mk k _ K R := by
  have hsq : ∀ z : Polynomial (Free I k) ⊗[k] Polynomial (Free I k),
      square k C (Hadic.toCompletion k _ (mapSquare k⟦X⟧ (polyClass C).toLinearMap z)) =
        rootMk C.toOther.a (scaling k C) 2
          (Canon.HAdic.squareParameter (k := k) (pairSeries z)) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      rw [mapSquare_tmul, pairSeries_tmul, map_mul, map_mul, ← rootLeg_mk, ← rootLeg_mk]
      refine (square_tmul _ _).trans ?_
      simp only [AlgHom.toLinearMap_apply, polyClass_apply, formalClass, legHom_ofFormal]
    | add x y hx hy => simp only [map_add, hx, hy]
  obtain ⟨y, hy⟩ := mem_powerMultiples.1 (rootMk_squareParameter_sub_mem (a := C.toOther.a)
    (d := scaling k C) (fun m hm => coeff_pairSeries_pairTrunc u (N := K) hm))
  rw [← sub_eq_zero, ← map_sub]
  refine (Hadic.Truncation.mk_eq_zero_iff k).2 ⟨(X : k⟦X⟧) ^ K • (square k C).symm y, ?_⟩
  rw [smul_smul, ← pow_add, ← two_mul, ← map_smul, hy, ← hsq, ← hR, ← map_sub,
    AlgEquiv.symm_apply_apply]

omit [Fintype I] [DecidableEq I] in
/-- The truncated antipode agrees with the antipode modulo `X ^ K`. -/
theorem mk_single_polyClass_antipodeTrunc {S : U k C →ₗ[k⟦X⟧] U k C}
    (hS : ∀ u, S (formalClass C u) = formalClass C (antipodeLinear (scaling k C) u)) (K : ℕ)
    (i : Fin n) (p : Polynomial (Free I k)) :
    Hadic.Truncation.mk k (⨂[k⟦X⟧] _ : Fin n, U k C) K (PiTensorProduct.singleAlgHom
        (R := k⟦X⟧) (A := fun _ => U k C) i (polyClass C (antipodeTrunc (scaling k C) K p))) =
      Hadic.Truncation.mk k (⨂[k⟦X⟧] _ : Fin n, U k C) K (PiTensorProduct.singleAlgHom
        (R := k⟦X⟧) (A := fun _ => U k C) i (S (polyClass C p))) := by
  refine Hadic.mk_algHom_congr k K
    (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => U k C) i) ?_
  rw [polyClass_apply, polyClass_apply, hS]
  exact mk_formalClass_congr fun m hm => coeff_antipodeTrunc _ p hm

variable (D : Canon.CartanDatum I) (s : I → kˣ) in
omit [CharZero k] [DecidableEq I] in
/-- The series of `g ^ e` and `g ^ (-e)` are inverse to each other. -/
theorem balancedSeries_mul_neg (e : ℤ) :
    balancedSeries D s w e * balancedSeries D s w (-e) = 1 := by
  have : ∑ i, (((-(-e) * ∑ r : Fin w.length, D.wordRoot w r i : ℤ) : k) * half s i) •
        freeH (k := k) i =
      -∑ i, (((-e * ∑ r : Fin w.length, D.wordRoot w r i : ℤ) : k) * half s i) •
        freeH (k := k) i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← neg_smul]; push_cast; ring_nf
  rw [balancedSeries, balancedSeries, this, expSeries_mul_neg]

variable (n) in
/-- The product of the truncated beads along the strands of a code. -/
def truncatedProduct (K : ℕ) (code : List (List Diagram.Sliced.Bead)) :
    ⨂[k] _ : Fin n, Polynomial (Free I k) :=
  PiTensorProduct.lift
    (Hopf.beadMul k (antipodeTrunc (scaling k C) K) n
      (Hopf.beadSlots code).length
      (Hopf.beadSlots code))
    (List.ofFn (Hopf.slotElement k (pairTrunc K (rMatrixSeries C.toOther (scaling k C) w h))
      (pairTrunc K (rMatrixInvSeries C.toOther (scaling k C) w h))
      (PowerSeries.trunc K (balancedSeries C.toOther (scaling k C) w 1))
      (PowerSeries.trunc K (balancedSeries C.toOther (scaling k C) w (-1)))
      (Hopf.beadSlots code).length
      (Hopf.beadSlots code))).prod

/-- The universal invariant of the diagram of a word is congruent to the product of the truncated
beads. -/
theorem rootUniversalInvariant_sub_mem (K : ℕ) {d : List (List Diagram.Elementary)}
    (hd : Diagram.Sliced.IsBottomTangle d n) :
    rootUniversalInvariant C.toOther (scaling k C) w h hd.toDiagram -
        rootTensorValue C.toOther.a (scaling k C) n
          (truncatedProduct n h K (bottomBeads d n)) ∈
      powerMultiples C.toOther.a (scaling k C) n (2 * K) := by
  have hcr : crossingTrunc C.toOther (scaling k C) w h K =
      fun o => if o then pairTrunc K (rMatrixSeries C.toOther (scaling k C) w h)
        else pairTrunc K (rMatrixInvSeries C.toOther (scaling k C) w h) :=
    funext fun o => by cases o <;> rfl
  have hval : Canon.powerMap (polySeries (k := k) (Free I k)) n
      (truncatedProduct n h K (bottomBeads d n)) =
      truncValue (scaling k C) C.toOther h K hd.toDiagram := by
    rw [← Hopf.tangleBeads_eq_bottomBeads hd, truncatedProduct, truncValue, hcr]
    exact congrArg (Canon.powerMap (polySeries (k := k) (Free I k)) n)
      (hd.readFrom_decorate_eq_lift_beadMul
        ⟨antipodeTrunc (scaling k C) K,
          PowerSeries.trunc K (balancedSeries C.toOther (scaling k C) w 1),
          PowerSeries.trunc K (balancedSeries C.toOther (scaling k C) w (-1))⟩ _ _).symm
  change rootMk C.toOther.a (scaling k C) n (Canon.HAdic.squareParameter (k := k) _) -
    rootMk C.toOther.a (scaling k C) n
      (Canon.HAdic.squareParameter (k := k) (Canon.powerMap _ n _)) ∈ _
  rw [hval]
  exact rootMk_squareParameter_sub_mem fun m hm =>
    coeff_universalInvariantSeries (scaling k C) C.toOther h _ hm

variable {S : U k C →ₗ[k⟦X⟧] U k C} {R : Hadic.completedTensor k (U k C) (U k C)} {g : U k C}
  (hS : ∀ u, S (formalClass C u) = formalClass C (antipodeLinear (scaling k C) u))
  (hR : square k C R = rootMk C.toOther.a (scaling k C) 2
    (Canon.HAdic.squareParameter (k := k) (rMatrixSeries C.toOther (scaling k C) w h)))
  (hg : g = formalClass C (balancedSeries C.toOther (scaling k C) w 1))

include hR in
/-- The inverse of the R-matrix. -/
theorem square_ringInverse :
    square k C (Ring.inverse R) = rootMk C.toOther.a (scaling k C) 2
      (Canon.HAdic.squareParameter (k := k)
        (rMatrixInvSeries C.toOther (scaling k C) w h)) := by
  obtain ⟨hR'R, hRR'⟩ := rMatrixInvSeries_mul_rMatrixSeries C.toOther (scaling k C) w h
  refine (congrArg _ (Hopf.ringInverse_eq_of_mul_eq_one (y := (square k C).symm
    (rootMk C.toOther.a (scaling k C) 2 (Canon.HAdic.squareParameter (k := k)
      (rMatrixInvSeries C.toOther (scaling k C) w h)))) ?_ ?_)).trans
      ((square k C).apply_symm_apply _) <;>
    refine (square k C).injective ?_ <;>
    simp only [map_mul, map_one, AlgEquiv.apply_symm_apply, hR] <;> rw [← map_mul, ← map_mul]
  · rw [hRR', map_one, map_one]
  · rw [hR'R, map_one, map_one]

include hS hR hg in
/-- The bead product of a word is congruent to the product of the truncated beads. -/
theorem mk_beadProduct_bottomBeads (K : ℕ) (d : List (List Diagram.Elementary)) :
    Hadic.Truncation.mk k _ K (Hadic.beadProduct k S R g n (bottomBeads d n)) =
      Hadic.Truncation.mk k _ K (Hadic.toCompletion k _
        (mapPower k⟦X⟧ (polyClass C).toLinearMap n
          (truncatedProduct n h K (bottomBeads d n)))) := by
  have hginv : Ring.inverse g =
      formalClass C (balancedSeries C.toOther (scaling k C) w (-1)) := by
    refine Hopf.ringInverse_eq_of_mul_eq_one ?_ ?_ <;> rw [hg, formalClass, formalClass, ← map_mul,
      ← map_mul]
    · rw [balancedSeries_mul_neg, map_one, map_one]
    · have := balancedSeries_mul_neg C.toOther (scaling k C) (w := w) (-1)
      rw [neg_neg] at this
      rw [this, map_one, map_one]
  have htr : ∀ e, Hadic.Truncation.mk k (U k C) K
      (formalClass C (balancedSeries C.toOther (scaling k C) w e)) =
        Hadic.Truncation.mk k (U k C) K (polyClass C
          (PowerSeries.trunc K (balancedSeries C.toOther (scaling k C) w e))) := fun e => by
    rw [polyClass_apply]
    exact mk_formalClass_congr fun m hm => by simp [coeff_trunc, hm]
  rw [Hadic.mk_beadProduct k K S R g _ _
    (mk_mapSquare_pairTrunc (rMatrixSeries C.toOther (scaling k C) w h) R hR)
    (mk_mapSquare_pairTrunc (rMatrixInvSeries C.toOther (scaling k C) w h) _
      (square_ringInverse h hR))]
  refine Hadic.mk_algHom_congr k K (T := Hadic.completedPower k (U k C) n)
    (Hadic.toCompletion k (⨂[k⟦X⟧] _ : Fin n, U k C)) ?_
  set slots := Hopf.beadSlots (bottomBeads d n) with hslots
  rw [truncatedProduct, Hopf.apply_mapPower_lift_beadMul (k' := k⟦X⟧) (polyClass C) (S' := S)
      (Hadic.Truncation.mk k (⨂[k⟦X⟧] _ : Fin n, U k C) K)
      (fun i a => mk_single_polyClass_antipodeTrunc hS K i a), Hopf.mapPower_listProd,
    List.map_ofFn]
  refine Hadic.mk_linearMap_congr k K _ ?_
  rw [map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun p => ?_))
  simp only [Function.comp_apply, Hopf.mapPower_slotElement, ← hslots]
  rcases hp : slots[p.val]? with _ | ⟨i, ⟨c, _ | _, inv, anti⟩ | inv⟩
  all_goals simp only [Hopf.slotElement, hp]
  · rfl
  refine Hadic.mk_algHom_congr k K
    (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => U k C) p) ?_
  cases inv <;> simp only [Bool.false_eq_true, if_false, if_true]
  exacts [hg ▸ htr 1, hginv ▸ htr (-1)]

include hS hR hg in
/-- When the antipode, the R-matrix and the balanced element correspond, the universal invariant
of a sliced word is that of its bottom tangle diagram. -/
theorem power_bottomTangleInvariant {d : List (List Diagram.Elementary)}
    (hd : Diagram.Sliced.IsBottomTangle d n) :
    power k C n (Hadic.bottomTangleInvariant k S R g d n) =
      rootUniversalInvariant C.toOther (scaling k C) w h hd.toDiagram := by
  rw [Hadic.bottomTangleInvariant_eq_beadProduct k S R g hd]
  refine sub_eq_zero.1 (rootPower_eq_zero _ fun K => ?_)
  obtain ⟨y, hy⟩ := (Hadic.Truncation.mk_eq_zero_iff k).1
    ((map_sub (Hadic.Truncation.mk k (Hadic.completedPower k (U k C) n) K) _ _).trans
      (sub_eq_zero.2 (mk_beadProduct_bottomBeads h hS hR hg K d)))
  obtain ⟨y', hy'⟩ := mem_powerMultiples.1 (rootUniversalInvariant_sub_mem h K hd)
  refine ⟨power k C n y - (X : k⟦X⟧) ^ K • y', ?_⟩
  rw [smul_sub, smul_smul, ← pow_add, ← two_mul, hy', ← map_smul, hy, map_sub, power_mapPower]
  abel

end Bridge.UhFormal
