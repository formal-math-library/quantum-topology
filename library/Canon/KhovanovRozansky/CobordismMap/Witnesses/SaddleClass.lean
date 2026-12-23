import Canon.KhovanovRozansky.CobordismMap.Witnesses.Saddle
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# The classes of the saddle

What `η` does to the classes of a circle when the marks are erased, for the tests of the maps
assigned to movies.
-/

noncomputable section

namespace KhovanovRozansky.Test

open CategoryTheory MatrixFactorization MvPolynomial

open scoped DirectSum

attribute [local instance] isEmpty_position uniquePosition isEmpty_markVar isEmpty_minimalVar
    isEmpty_dart_circles

variable (n : ℕ)

/-- The entries of the factors of the arcs of the circle. -/
theorem dEntry_src (i : Fin 4) (h g : Fin 2) :
    fourMarks.dEntry n (srcPos i) h g = rename src (arcEntry n i (i + 1) h g) := by
  rw [LinkMarking.dEntry, (linkArcs_get_pos i).1]
  fin_cases h <;> fin_cases g <;> simp [arcEntry, arcPoly, map_sum]

/-- The coefficients of the differential of the factorizations on the circle with four marks. -/
theorem factorDifferential_src (v : fourMarks.Chain n) (e : Fin 4 → Fin 2) :
    fourMarks.factorDifferential n v (srcGen n e) =
      ∑ i : Fin 4, paritySign (before e i) • ∑ h : Fin 2,
        rename src (arcEntry n i (i + 1) (e i) h) * v (srcGen n (Function.update e i h)) := by
  classical
  rw [LinkMarking.factorDifferential_apply, ← srcPos_bijective.sum_comp]
  refine Finset.sum_congr rfl fun i _ => congrArg₂ (fun (s : ℤ) x => s • x) (congrArg paritySign ?_)
    (Finset.sum_congr rfl fun h _ => ?_)
  · exact (Fintype.sum_bijective (M := ZMod 2) srcPos srcPos_bijective
      (fun j => if j < i then ((e j : ℕ) : ZMod 2) else 0) _ fun j =>
        if_congr (show j.val < i.val ↔ 0 + j.val < 0 + i.val by omega) rfl rfl).symm
  · exact congrArg₂ (· * ·) (dEntry_src n i _ h) (congrArg v (srcGen_update n e i h))

/-- On a crossingless diagram whose differentials vanish only the zero chain of degree `0`
represents zero. -/
theorem eq_zero_of_represents_zero {X : Σ P : Diagram.PD, P.Orientation}
    (hdeg : ∀ v, (minimalMarking X).IsInDegree n 0 v)
    (hd : ∀ v, (minimalMarking X).factorDifferential n v = 0) {ε : ZMod 2} {j : ℤ}
    {v : (minimalMarking X).Chain n} (h : Represents n X ε 0 j v 0) : v = 0 := by
  obtain ⟨hx, c, hc, hc'⟩ := h
  have hneg : ∀ y : (linkTerm n X (-1)).Gen →₀ ℚ, y = 0 := fun y => by
    obtain ⟨u, hu, rfl⟩ := (linkCoordinates_bijOn n X (-1)).2.2 (Set.mem_univ y)
    exact linkCoordinates_eq_zero n (hdeg u) (by decide)
  have hK : (linkComplex n X.1 X.2 ε j).d (-1) 0 = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    obtain ⟨x, rfl⟩ := (linkTerm n X (-1)).cohomologyClass_surjective ε j a
    obtain rfl : x = 0 := Subtype.ext (hneg x.1)
    exact (congrArg ((linkComplex n X.1 X.2 ε j).d (-1) 0).hom (map_zero _)).trans (map_zero _)
  have := (linkComplex n X.1 X.2 ε j).isIso_homologyπ (-1) 0 (by simp) hK
  have hc0 : c = 0 := (ModuleCat.mono_iff_injective _).1
    (inferInstanceAs (Mono ((linkComplex n X.1 X.2 ε j).homologyπ 0)))
    ((parityInclusion_injective n ε 0 j (hc'.trans (map_zero _).symm)).trans (map_zero _).symm)
  rw [hc0, map_zero] at hc
  obtain ⟨y, hy⟩ := (GradedFactorization.cohomologyClass_eq_zero_iff _ _ _ _).1 hc.symm
  obtain ⟨u, -, rfl⟩ := (linkCoordinates_bijOn n X 0).2.2 (Set.mem_univ y)
  refine (linkCoordinates_bijOn n X 0).2.1 (hdeg v) (hdeg 0) ?_
  exact hy.symm.trans ((linkCoordinates_factorDifferential (n := n) (X := X) 0 u).symm.trans
    (congrArg (linkCoordinates n X 0) (hd u)))

/-- The sums of monomials on the marks `0, 1, 2` and on `0, 2, 3`. -/
def liftPoly (i : Fin 4) : MvPolynomial (Fin 4) ℚ :=
  if i = 0 ∨ i = 1 then tripleGeomSum n (X 3) (X 0) (X 2) else tripleGeomSum n (X 1) (X 2) (X 0)

/-- The coefficients of a cycle over the class `1` of the circle with four marks. -/
def liftCoeff (e : Fin 4 → Fin 2) : MvPolynomial (Fin 4) ℚ :=
  match e 0, e 1, e 2, e 3 with
  | 1, 0, 0, 0 | 0, 1, 0, 0 | 0, 0, 1, 0 | 0, 0, 0, 1 => 1
  | 0, 1, 1, 1 => -liftPoly n 0
  | 1, 0, 1, 1 => -liftPoly n 1
  | 1, 1, 0, 1 => -liftPoly n 2
  | 1, 1, 1, 0 => -liftPoly n 3
  | _, _, _, _ => 0

/-- A cycle over the class `p` of the circle with four marks. -/
def fourLift (p : MvPolynomial (Fin 4) ℚ) : fourMarks.Chain n :=
  ∑ e : Fin 4 → Fin 2, Finsupp.single (srcGen n e) (rename src (p * liftCoeff n e))

theorem fourLift_apply (p : MvPolynomial (Fin 4) ℚ) (e : Fin 4 → Fin 2) :
    fourLift n p (srcGen n e) = rename src (p * liftCoeff n e) := by
  classical
  have hinj : Function.Injective (srcGen n) := fun u v h => funext fun i => congrFun h (srcPos i)
  rw [fourLift, Finsupp.finsetSum_apply, Finset.sum_eq_single e]
  · rw [Finsupp.single_eq_same]
  · exact fun e' _ h => Finsupp.single_eq_of_ne fun e'' => h (hinj e'').symm
  · exact fun h => absurd (Finset.mem_univ _) h

set_option maxHeartbeats 1000000 in
theorem factorDifferential_fourLift (p : MvPolynomial (Fin 4) ℚ) :
    fourMarks.factorDifferential n (fourLift n p) = 0 := by
  refine Finsupp.ext fun γ => ?_
  rw [eq_srcGen n γ]
  generalize srcVal n γ = e
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, e = ![a, b, c, d] :=
    ⟨e 0, e 1, e 2, e 3, by funext i; fin_cases i <;> rfl⟩
  rw [factorDifferential_src, Finsupp.zero_apply]
  simp only [fourLift_apply, ← map_mul, ← map_sum, ← map_zsmul]
  refine (congrArg (rename src) ?_).trans (map_zero _)
  have two0 : (1 : ZMod 2) + 1 = 0 := rfl
  have h01 := sub_mul_tripleGeomSum_right n (X 1 : MvPolynomial (Fin 4) ℚ) (X 2) (X 0)
  have h23 := sub_mul_tripleGeomSum_right n (X 3 : MvPolynomial (Fin 4) ℚ) (X 0) (X 2)
  have h012 := sub_mul_tripleGeomSum_left n (X 1 : MvPolynomial (Fin 4) ℚ) (X 2) (X 0)
  have h023 := sub_mul_tripleGeomSum_left n (X 3 : MvPolynomial (Fin 4) ℚ) (X 0) (X 2)
  rw [arcPoly_comm n (X 1 : MvPolynomial (Fin 4) ℚ) (X 2)] at h01
  rw [arcPoly_comm n (X 3 : MvPolynomial (Fin 4) ℚ) (X 0)] at h23
  rw [arcPoly_comm n (X 0 : MvPolynomial (Fin 4) ℚ) (X 2)] at h023
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Fin.sum_univ_four, Fin.sum_univ_two, arcEntry, before, paritySign, two0, liftCoeff,
      liftPoly, Function.update] <;>
    first
      | ring1
      | linear_combination p * h01
      | linear_combination -p * h01
      | linear_combination p * h23
      | linear_combination -p * h23
      | linear_combination p * (h012 - h023)
      | linear_combination -p * (h012 - h023)
      | linear_combination p * (h023 + h23 - h012 - h01)
      | linear_combination p * (h023 - h012 - h01)
      | linear_combination p * (h023 + h23 - h012)
      | linear_combination -p * tripleGeomSum n (X 3) (X 0) (X 2) * h01 -
          p * tripleGeomSum n (X 1) (X 2) (X 0) * h23

/-- The choices that survive the erasing on the circle with four marks. -/
theorem survivor_fourMarks (hm : ∀ l, 0 < fourMarks.loopMarks l)
    (μ : (minimalMarking (circles 1)).Index n) :
    fourMarks.survivor n hm μ = srcGen n ![0, 0, 0, 1] := by
  classical
  funext r
  obtain ⟨j, rfl⟩ := srcPos_surjective r
  show (if fourMarks.IsClosingArc _ then (1 : Fin 2) else 0) = ![0, 0, 0, 1] j
  have hclose : fourMarks.IsClosingArc ⟨j, j.isLt.trans_le (by decide +kernel)⟩ ↔ j = 3 := by
    constructor
    · rintro ⟨l, fi, la, hfi, hla, h⟩
      rw [(linkArcs_get_pos j).1] at h
      have hl :=
        (Sigma.mk.inj_iff.1 (Sum.inr_injective (Sum.inr_injective (congrArg Prod.fst h)))).2
      have : (la : ℕ) + 1 = 4 := hla
      have hj : j = la := eq_of_heq (hl.trans (by rfl))
      omega
    · rintro rfl
      exact ⟨(0 : Fin 1), (0 : Fin 4), (3 : Fin 4), rfl, rfl, by rw [(linkArcs_get_pos 3).1]; rfl⟩
  simp only [hclose]
  fin_cases j <;> rfl

/-- The choices that survive the erasing on the two circles with two marks each. -/
theorem survivor_twoCircles (hm : ∀ l, 0 < twoCircles.loopMarks l)
    (μ : (minimalMarking (circles 2)).Index n) :
    twoCircles.survivor n hm μ = tgtGen n ![0, 1, 0, 1] := by
  classical
  funext r
  obtain ⟨j, rfl⟩ := tgtPos_surjective r
  show (if twoCircles.IsClosingArc _ then (1 : Fin 2) else 0) = ![0, 1, 0, 1] j
  have hclose : twoCircles.IsClosingArc ⟨j, j.isLt.trans_le (by decide +kernel)⟩ ↔
      j = 1 ∨ j = 3 := by
    constructor
    · rintro ⟨l, fi, la, hfi, hla, h⟩
      rw [(linkArcs_get_pos j).2] at h
      have hl : (tgt j : twoCircles.MarkVar) = _ := congrArg Prod.fst h
      have : (la : ℕ) + 1 = 2 := hla
      have e := congrArg (fun x : twoCircles.MarkVar =>
        Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun y => (y.2 : ℕ)) x) hl
      have e2 : ((![0, 1, 0, 1] j : Fin 2) : ℕ) = (la : ℕ) := e
      fin_cases j <;> simp at e2 ⊢ <;> omega
    · rintro (rfl | rfl)
      · exact ⟨(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), rfl, rfl, by rw [(linkArcs_get_pos 1).2]; rfl⟩
      · exact ⟨(1 : Fin 2), (0 : Fin 2), (1 : Fin 2), rfl, rfl, by rw [(linkArcs_get_pos 3).2]; rfl⟩
  simp only [hclose]
  fin_cases j <;> rfl

/-- Erasing the marks of the two circles. -/
theorem forget_twoCircles (v : twoCircles.Chain n) (p : MvPolynomial (Fin 4) ℚ)
    (hp : v (tgtGen n ![0, 1, 0, 1]) = rename tgt p) (μ : (minimalMarking (circles 2)).Index n) :
    twoCircles.forget n v μ =
      C ((pairUp p).coeff (LinkMarking.loopExponent n μ)) := by
  have hm : ∀ l, 0 < twoCircles.loopMarks l := fun _ => two_pos
  rw [LinkMarking.forget_apply hm, survivor_twoCircles, hp]
  have h : twoCircles.collapse.comp (rename tgt) =
      ((mapAlgHom (Algebra.ofId ℚ (MvPolynomial (minimalMarking (circles 2)).MarkVar ℚ))).comp
        pairUp) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, rename_X, LinkMarking.collapse, aeval_X, AlgHom.comp_apply, pairUp,
      aeval_X]
    fin_cases i <;> simp <;> rfl
  have h' := DFunLike.congr_fun h p
  rw [AlgHom.comp_apply, AlgHom.comp_apply] at h'
  rw [h']
  exact coeff_map _ _ _

/-- Erasing the marks of the circle with four marks. -/
theorem forget_fourMarks_coeff (v : fourMarks.Chain n) (p : MvPolynomial (Fin 4) ℚ)
    (hp : v (srcGen n ![0, 0, 0, 1]) = rename src p) (k : Fin n) :
    fourMarks.forget n v (circleGen n k) = C ((oneUp (pairUp p)).coeff (k : ℕ)) := by
  have hm : ∀ l, 0 < fourMarks.loopMarks l := fun _ => by norm_num [circleMarking]
  rw [LinkMarking.forget_apply hm, survivor_fourMarks, hp]
  have h : fourMarks.collapse.comp (rename src) =
      ((Polynomial.aeval (R := ℚ) (X (0 : Fin 1) :
        MvPolynomial (Fin 1) (MvPolynomial (minimalMarking (circles 1)).MarkVar ℚ))).comp
          (oneUp.comp pairUp)) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, rename_X, LinkMarking.collapse, aeval_X, AlgHom.comp_apply,
      AlgHom.comp_apply, pairUp, aeval_X]
    fin_cases i <;> simp [oneUp] <;> rfl
  have h' := DFunLike.congr_fun h p
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply] at h'
  rw [h']
  have hexp : LinkMarking.loopExponent n (circleGen n k) = Finsupp.single (0 : Fin 1) (k : ℕ) := by
    refine Finsupp.ext fun l => ?_
    obtain ⟨q, rfl⟩ := (LinkMarking.get_marklessLoops_bijective (X := circles 1)).2 l
    rw [LinkMarking.loopExponent_get, Subsingleton.elim (α := Fin 1)
      ((minimalMarking (circles 1)).marklessLoops.get q) 0, Finsupp.single_eq_same]
    rfl
  rw [hexp]
  classical
  generalize oneUp (pairUp p) = Q
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, MvPolynomial.coeff_add, hP, hQ, Polynomial.coeff_add, map_add]
  | monomial m c =>
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_apply, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X_pow, Polynomial.coeff_monomial]
    simp only [(Finsupp.single_injective (0 : Fin 1)).eq_iff]
    split_ifs <;> simp [MvPolynomial.algebraMap_eq]

/-- Where the saddle survives: the sum of the two sums of monomials times those coefficients
where one of the changed arcs has its odd generator. -/
theorem saddleChainMap_survivor (v : fourMarks.Chain n) :
    saddleChainMap n 0 v (tgtGen n ![0, 1, 0, 1]) =
      rename tgt (saddlePoly n (X 0) (X 1) (X 2) + saddlePoly n (X 1) (X 2) (X 3)) *
          rename saddleMarks (v (srcGen n ![0, 0, 0, 1])) +
        rename tgt (saddlePoly n (X 0) (X 2) (X 3) + saddlePoly n (X 0) (X 1) (X 3)) *
          rename saddleMarks (v (srcGen n ![0, 1, 0, 0])) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, Finsupp.add_apply, hv, hw, mul_add]; ring
  | single γ p =>
    have hinj : Function.Injective (srcGen n) := fun u v h => funext fun i => congrFun h (srcPos i)
    rw [eq_srcGen n γ, saddleChainMap_single, Finsupp.smul_apply, saddleImage_apply, smul_eq_mul]
    simp only [Finsupp.single_apply, hinj.eq_iff]
    generalize srcVal n γ = e
    obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, e = ![a, b, c, d] :=
      ⟨e 0, e 1, e 2, e 3, by funext i; fin_cases i <;> rfl⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [saddleEntry, innerEntry, outerSign, paritySign, saddleMatrices,
        funext_iff, Fin.forall_fin_succ] <;> ring

/-- Where each circle has one variable, a cycle has the same coefficient at the two changed
arcs. -/
theorem pairUp_coefficients_eq {v : fourMarks.Chain n} (hv : fourMarks.factorDifferential n v = 0)
    {q q' : MvPolynomial (Fin 4) ℚ} (hq : v (srcGen n ![0, 0, 0, 1]) = rename src q)
    (hq' : v (srcGen n ![0, 1, 0, 0]) = rename src q') : pairUp q' = pairUp q := by
  classical
  have hsurj : ∀ e, ∃ p, v (srcGen n e) = rename src p := fun e =>
    (rename_surjective src (fun x => (mark_cases x).imp fun _ h => h.symm) _).imp fun _ h => h.symm
  choose p hp using hsurj
  have h := DFunLike.congr_fun hv (srcGen n fun _ => 0)
  rw [factorDifferential_src] at h
  have u₁ : Function.update (fun _ : Fin 4 => (0 : Fin 2)) 1 1 = ![0, 1, 0, 0] := by decide
  have u₃ : Function.update (fun _ : Fin 4 => (0 : Fin 2)) 3 1 = ![0, 0, 0, 1] := by decide
  simp only [hp, ← map_mul, ← map_sum, ← map_zsmul, Finsupp.zero_apply] at h
  have hs : Function.Injective src := fun i j h =>
    Fin.ext (congrArg (fun p : Σ _ : Fin 1, Fin 4 => (p.2 : ℕ))
      (Sum.inr_injective (Sum.inr_injective h)))
  obtain rfl : q = p ![0, 0, 0, 1] := rename_injective _ hs (hq.symm.trans (hp _))
  obtain rfl : q' = p ![0, 1, 0, 0] := rename_injective _ hs (hq'.symm.trans (hp _))
  have h' := congrArg pairUp ((rename_injective _ hs) (h.trans (map_zero (rename src)).symm))
  simp [Fin.sum_univ_four, Fin.sum_univ_two, arcEntry, before, paritySign, pairUp, u₁, u₃] at h'
  have hne : (X 1 - X 0 : MvPolynomial (Fin 2) ℚ) ≠ 0 :=
    sub_ne_zero.2 fun e => absurd (X_injective e) (by decide)
  exact mul_left_cancel₀ hne (by rw [pairUp, aeval_eq_bind₁]; linear_combination h')

/-- A cycle has, with one variable on each circle, the same coefficient at the two changed arcs,
and the saddle takes it to twice the sum in `η` times that. -/
theorem pairUp_cycle {v : fourMarks.Chain n} (hv : fourMarks.factorDifferential n v = 0) :
    ∃ q q' : MvPolynomial (Fin 4) ℚ, v (srcGen n ![0, 0, 0, 1]) = rename src q ∧
      saddleChainMap n 0 v (tgtGen n ![0, 1, 0, 1]) = rename tgt q' ∧
      pairUp q' = splitPoly n * (2 * pairUp q) := by
  classical
  have hsurj : ∀ e, ∃ q, v (srcGen n e) = rename src q := fun e =>
    (rename_surjective src (fun x => (mark_cases x).imp fun _ h => h.symm) _).imp fun _ h => h.symm
  choose q hq using hsurj
  have hc : ∀ x, saddleMarks (src x) = tgt x := fun x => rfl
  have hcomp : ∀ r : MvPolynomial (Fin 4) ℚ,
      rename saddleMarks (rename src r) = rename tgt r := fun r => by
    rw [rename_rename]
    exact congrArg (fun f => rename f r) (funext hc)
  refine ⟨q ![0, 0, 0, 1], _, hq _, by
    rw [saddleChainMap_survivor, hq, hq, hcomp, hcomp, ← map_mul, ← map_mul, ← map_add], ?_⟩
  have heq : pairUp (q ![0, 1, 0, 0]) = pairUp (q ![0, 0, 0, 1]) :=
    pairUp_coefficients_eq n hv (hq _) (hq _)
  have hP : pairUp (saddlePoly n (X 0) (X 2) (X 3) + saddlePoly n (X 0) (X 1) (X 3)) =
      splitPoly n := by
    have e : ∀ x y z, pairUp (saddlePoly n x y z) =
        C (1 / 2) * tripleGeomSum n (pairUp x) (pairUp y) (pairUp z) := fun x y z => by
      simp [saddlePoly, tripleGeomSum, map_sum]
    have hp : pairUp (X 0) = X 0 ∧ pairUp (X 1) = X 0 ∧ pairUp (X 2) = X 1 ∧
        pairUp (X 3) = X 1 := by simp [pairUp]
    simp only [splitPoly, map_add, e, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
    ring
  rw [map_add, map_mul, map_mul, hP, heq, ← splitPoly]
  ring

/-- A cycle over a power of `X` on the circle with four marks, in the tridegree of that power. -/
theorem hasTridegree_fourLift (hn : 0 < n) (c : ℚ) (k : ℕ) :
    fourMarks.HasTridegree n 1 0 (2 * (k : ℤ) + 1 - n) (fourLift n (C c * X 0 ^ k)) := by
  classical
  intro γ a ha
  rw [eq_srcGen n γ, fourLift_apply] at ha
  rw [eq_srcGen n γ]
  generalize srcVal n γ = e at ha ⊢
  obtain ⟨d1, d2, d3⟩ := degrees_srcGen n e
  refine ⟨d1.trans ?_, d2, ?_⟩
  · obtain ⟨x, y, z, w, rfl⟩ : ∃ x y z w, e = ![x, y, z, w] :=
      ⟨e 0, e 1, e 2, e 3, by funext i; fin_cases i <;> rfl⟩
    fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;>
      simp [liftCoeff] at ha <;> simp [Fin.sum_univ_four] <;> decide
  · have hT : ∀ i j l : Fin 4,
      (tripleGeomSum n (X i : MvPolynomial (Fin 4) ℚ) (X j) (X l)).IsHomogeneous
        (n - 1) := fun i j l => by
      refine IsHomogeneous.sum _ _ _ fun u hu => IsHomogeneous.sum _ _ _ fun v hv => ?_
      have h : u + v + (n - 1 - u - v) = n - 1 := by
        simp only [Finset.mem_range] at hu hv
        omega
      have hm := ((isHomogeneous_X_pow (R := ℚ) i u).mul (isHomogeneous_X_pow (R := ℚ) j v)).mul
        (isHomogeneous_X_pow (R := ℚ) l (n - 1 - u - v))
      rwa [h] at hm
    have hw : ∑ i, ((e i : ℕ) : ℤ) = 1 ∧ (liftCoeff n e).IsHomogeneous 0 ∨
        ∑ i, ((e i : ℕ) : ℤ) = 3 ∧ (liftCoeff n e).IsHomogeneous (n - 1) ∨ liftCoeff n e = 0 := by
      obtain ⟨x, y, z, w, rfl⟩ : ∃ x y z w, e = ![x, y, z, w] :=
        ⟨e 0, e 1, e 2, e 3, by funext i; fin_cases i <;> rfl⟩
      fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;>
        simp [liftCoeff, liftPoly, Fin.sum_univ_four, isHomogeneous_one, (hT _ _ _).neg]
    have key : ∀ m, (liftCoeff n e).IsHomogeneous m → a.degree = k + m := fun m hm => by
      by_contra hne
      refine mem_support_iff.1 ha
        ((((isHomogeneous_X_pow (R := ℚ) (0 : Fin 4) k).C_mul c).mul hm).rename_isHomogeneous
          (f := src) |>.coeff_eq_zero ?_)
      exact hne
    rw [d3, degreeOf]
    rcases hw with ⟨hs, hm⟩ | ⟨hs, hm⟩ | h0
    · rw [hs, key _ hm]; push_cast; ring
    · rw [hs, key _ hm]; push_cast [Nat.cast_sub hn]; ring
    · simp [h0] at ha

/-- Every cycle of the circle without marks lifts to the circle with four marks. -/
theorem lift_fourMarks (hn : 0 < n) {ε : ZMod 2} {i j : ℤ}
    {v : (minimalMarking (circles 1)).Chain n}
    (hv : (minimalMarking (circles 1)).IsCycle n ε i j v) :
    ∃ u, fourMarks.IsCycle n ε i j u ∧ fourMarks.forget n u = v := by
  classical
  by_cases h : v = 0
  · exact ⟨0, ⟨fun γ a ha => by simp at ha, map_zero _, by rw [map_zero]; exact zero_mem _⟩,
      by rw [h, map_zero]⟩
  obtain ⟨k, c, rfl, rfl, rfl, rfl⟩ := eq_smul_circleGen n hv.1 h
  refine ⟨fourLift n (C c * X 0 ^ (k : ℕ)), ⟨hasTridegree_fourLift n hn c k,
    factorDifferential_fourLift n _, by rw [edgeDifferential_fourMarks]; exact zero_mem _⟩,
    Finsupp.ext fun μ => ?_⟩
  rw [eq_circleGen n μ]
  generalize (show Fin n from μ (.inr (.inr ⟨0, by decide +kernel⟩))) = l
  rw [forget_fourMarks_coeff n _ _ (fourLift_apply n _ _) l, Finsupp.smul_apply]
  have hl : liftCoeff n ![0, 0, 0, 1] = 1 := by simp [liftCoeff]
  rw [hl, mul_one, map_mul, map_mul, map_pow, map_pow]
  simp [pairUp, oneUp, Polynomial.coeff_X_pow, MvPolynomial.smul_eq_C_mul]
  by_cases hkl : l = k
  · subst hkl
    simp
  · rw [Finsupp.single_eq_of_ne fun e => hkl (congrFun e (.inr (.inr ⟨0, by decide +kernel⟩)))]
    simp [Fin.val_inj, hkl]

/-- The saddle takes a cycle over zero to one that erases to zero. -/
theorem forget_saddleChainMap_eq_zero {v : fourMarks.Chain n}
    (hv : fourMarks.factorDifferential n v = 0) (h0 : fourMarks.forget n v = 0) :
    twoCircles.forget n (saddleChainMap n 0 v) = 0 := by
  obtain ⟨q, q', hq, hq', he⟩ := pairUp_cycle n hv
  refine Finsupp.ext fun μ => ?_
  rw [forget_twoCircles n _ q' hq', he, coeff_splitPoly_mul n _ (fun k hk => ?_) _
    (fun l => LinkMarking.loopExponent_lt n μ l), map_zero, Finsupp.zero_apply]
  have h := forget_fourMarks_coeff n v q hq ⟨k, hk⟩
  rw [h0, Finsupp.zero_apply, eq_comm, MvPolynomial.C_eq_zero] at h
  rw [map_mul, map_ofNat, ← Polynomial.C_ofNat, Polynomial.coeff_C_mul, h, mul_zero]

/-- On crossingless circles without marks every chain has cohomological degree zero and the
differential of the factorizations is zero. -/
theorem minimal_two_trivial :
    (∀ v : (minimalMarking (circles 2)).Chain n, (minimalMarking (circles 2)).IsInDegree n 0 v) ∧
      ∀ v : (minimalMarking (circles 2)).Chain n,
        (minimalMarking (circles 2)).factorDifferential n v = 0 := by
  have hr : ∀ r : (minimalMarking (circles 2)).Position, ∃ q, r = .inr (.inr q) := by
    rintro (c | a | q)
    · exact c.elim0
    · exact Fin.elim0 (α := _) (Fin.cast (by decide +kernel) a)
    · exact ⟨q, rfl⟩
  refine ⟨fun v γ _ => ?_, fun v => ?_⟩
  · rw [(LinkMarking.degrees_indexEquiv _ n γ).2.1]
    refine Finset.sum_eq_zero fun r _ => ?_
    obtain ⟨q, rfl⟩ := hr r
    rfl
  · induction v using Finsupp.induction_linear with
    | zero => exact map_zero _
    | add v w hv hw => rw [map_add, hv, hw, add_zero]
    | single γ p =>
      rw [← mul_one p, ← smul_eq_mul, ← Finsupp.smul_single, map_smul,
        LinkMarking.factorDifferential_single]
      rw [Finset.sum_eq_zero, smul_zero]
      intro r _
      obtain ⟨q, rfl⟩ := hr r
      simp [LinkMarking.dEntry]

/-- The leading coefficient of the sum in `η`. -/
theorem coeff_splitPoly (hn : 0 < n) :
    (splitPoly n).coeff (Finsupp.single 0 (n - 1)) = ((n : ℚ) + 1) / 2 := by
  classical
  rw [splitPoly_eq, coeff_C_mul, coeff_sum, Finset.sum_eq_single 0]
  · simp [coeff_X_pow]
  · intro i _ hi
    rw [X_pow_eq_monomial, coeff_monomial_mul', if_neg]
    intro h
    have := h 1
    simp at this
    exact hi this
  · exact fun h => absurd (Finset.mem_range.2 hn) h

end KhovanovRozansky.Test

end
