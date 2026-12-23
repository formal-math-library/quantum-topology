import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.Homology
import Canon.Lemmas.DerivedGeometry.DGExamples.OddClosedGenerator
import Canon.Lemmas.DerivedGeometry.EtaleLift.AdjoinOdd
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Koszul.Classical

/-!
# The origin of the line and its derived self-intersection

The two models used for derived fibres over the origin of the line `Spec ℚ[t]`: the line itself
with evaluation at the origin, and the resolution `ℚ[t, u]`, `d u = t`, of the origin with its map
to `ℚ[ε]`, `|ε| = 1`, which sends `u` to `ε`.

* `DerivedGeometry.DGExamples.lineMap`, `DerivedGeometry.DGExamples.lineGenerators`,
  `DerivedGeometry.DGExamples.lineIso`: the line;
* `DerivedGeometry.DGExamples.pointResolution` and `DerivedGeometry.DGExamples.pointIso`,
  `DerivedGeometry.DGExamples.exists_pointFibreMap`: the origin.
-/

noncomputable section

namespace DerivedGeometry.DGExamples

open CategoryTheory CommDGAlgCat MvPolynomial

/-- Evaluation at the origin of the line. -/
def lineMap : (polynomialDGAlgebra ℚ 1).1 ⟶ groundAlgebra ℚ :=
  ObjectProperty.homMk
    { toAlgHom := aeval fun _ => 0
      map_mem := fun {n x} hx => by
        by_cases hn : n = 0
        · subst hn
          simp [groundDeg]
        · rw [eq_zero_of_mem_degreeZeroDeg hn hx, map_zero]
          exact zero_mem _
      map_d := fun _ => map_zero _ }

theorem lineMap_X (i : Fin 1) :
    lineMap.hom.toAlgHom (X i : MvPolynomial (Fin 1) ℚ) = 0 :=
  aeval_X _ i

/-- The polynomials in one variable, as cycles of degree zero. -/
def lineCycles : MvPolynomial (Fin 1) ℚ →ₐ[ℚ] (polynomialDGAlgebra ℚ 1).1.zeroCycles :=
  (AlgHom.id ℚ (MvPolynomial (Fin 1) ℚ)).codRestrict
    (zeroCycles (polynomialDGAlgebra ℚ 1).1) fun _ => ⟨mem_degreeZeroDeg_zero _, rfl⟩

/-- The homology of the line in degree zero is the polynomial algebra. -/
def lineIso : (polynomialDGAlgebra ℚ 1).1.zeroHomology ≃ₐ[ℚ] MvPolynomial (Fin 1) ℚ :=
  (AlgEquiv.ofBijective ((polynomialDGAlgebra ℚ 1).1.toZeroHomology.comp lineCycles)
    ⟨(injective_iff_map_eq_zero _).2 fun p hp => by
      obtain ⟨y, -, hy⟩ := Ideal.Quotient.eq_zero_iff_mem.1 hp
      exact hy.symm,
    fun h => by
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective h
      exact ⟨z.1, congrArg (polynomialDGAlgebra ℚ 1).1.toZeroHomology
        (Subtype.ext rfl : lineCycles z.1 = z)⟩⟩).symm

theorem lineIso_toZeroHomology (z : (polynomialDGAlgebra ℚ 1).1.zeroCycles) :
    lineIso ((polynomialDGAlgebra ℚ 1).1.toZeroHomology z) = z.1 :=
  (AlgEquiv.symm_apply_eq _).2
    ((congrArg (polynomialDGAlgebra ℚ 1).1.toZeroHomology (Subtype.ext rfl)) :
      (polynomialDGAlgebra ℚ 1).1.toZeroHomology z =
        (polynomialDGAlgebra ℚ 1).1.toZeroHomology (lineCycles z.1))

/-- The variable as the generator of the polynomial algebra. -/
theorem exists_lineGenerators : ∃ G : FreeGenerators (polynomialDGAlgebra ℚ 1).1,
    ∃ i, G.degree i = 0 ∧ G.gen i = (X 0 : MvPolynomial (Fin 1) ℚ) := by
  let r : (Fin 1 →₀ ℕ) ≃ {e : ULift.{0} (Fin 1) →₀ ℕ // ∀ i, Odd (0 : ℕ) → e i ≤ 1} :=
    (Finsupp.domCongr Equiv.ulift.symm).toEquiv.trans
      (Equiv.subtypeUnivEquiv fun e i h => absurd h (by decide)).symm
  refine ⟨⟨ULift.{0} (Fin 1), inferInstance, fun i => X i.down, fun _ => 0,
    fun _ => mem_degreeZeroDeg_zero _, (basisMonomials (Fin 1) ℚ).reindex r, fun e => ?_⟩,
    ⟨0⟩, rfl, rfl⟩
  rw [Module.Basis.reindex_apply, coe_basisMonomials]
  show monomial (r.symm e) 1 = orderedMonomial _ e.1
  rw [orderedMonomial, ← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset,
    monomial_eq, C_1, one_mul]
  show Finsupp.prod (Finsupp.domCongr Equiv.ulift e.1) _ = Finsupp.prod e.1 _
  exact Finsupp.prod_equivMapDomain _ _ _

/-- The coordinate of the line, as the equation of its origin. -/
abbrev originEquation : Fin 1 → MvPolynomial (Fin 1) ℚ :=
  fun _ => X 0

/-- The resolution `ℚ[t, u]` of the origin, `d u = t`. -/
abbrev pointResolution : CommDGAlgCat.{0} ℚ :=
  Koszul.algebra originEquation

/-- The map of the coordinate into the resolution. -/
def pointCoordinateMap : (polynomialDGAlgebra ℚ 1).1 ⟶ pointResolution :=
  ObjectProperty.homMk
    { toAlgHom := Presentation.substitution (Koszul.coordinate originEquation)
      map_mem := fun {n x} hx => by
        by_cases hn : n = 0
        · subst hn
          exact Presentation.substitution_mem _ _
        · rw [eq_zero_of_mem_degreeZeroDeg hn hx, map_zero]
          exact zero_mem _
      map_d := fun p => (map_zero _).trans (Presentation.d_substitution _ p).symm }

theorem pointCoordinateMap_X (i : Fin 1) :
    pointCoordinateMap.hom.toAlgHom (X i : MvPolynomial (Fin 1) ℚ) =
      (Koszul.generators originEquation).gen (Koszul.varIndex originEquation i) :=
  Presentation.substitution_X _ i

/-- The equation vanishes in the homology of the resolution. -/
theorem classMap_X : Presentation.classMap (Koszul.coordinate originEquation) (X 0) = 0 := by
  rw [← RingHom.mem_ker, Koszul.ker_classMap]
  exact Ideal.subset_span ⟨0, rfl⟩

theorem bijective_ofId_point :
    Function.Bijective (Algebra.ofId ℚ pointResolution.zeroHomology) := by
  have hnt : Nontrivial pointResolution.zeroHomology := by
    refine ⟨⟨1, 0, fun h => ?_⟩⟩
    have h1 : (1 : MvPolynomial (Fin 1) ℚ) ∈
        RingHom.ker (Presentation.classMap (Koszul.coordinate originEquation)) := by
      rw [RingHom.mem_ker, map_one, h]
    rw [Koszul.ker_classMap, Set.range_unique, Ideal.mem_span_singleton'] at h1
    obtain ⟨a, ha⟩ := h1
    simpa using congrArg constantCoeff ha
  refine ⟨(algebraMap ℚ pointResolution.zeroHomology).injective, fun h => ?_⟩
  obtain ⟨p, rfl⟩ := Koszul.classMap_surjective originEquation h
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨a, ((Presentation.classMap _).commutes a).symm⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
  | mul_X p i _ =>
    refine ⟨0, ?_⟩
    rw [map_zero, map_mul, Subsingleton.elim i 0, classMap_X, mul_zero]

/-- The homology of the resolution in degree zero is `ℚ`. -/
def pointIso : pointResolution.zeroHomology ≃ₐ[ℚ] ℚ :=
  (AlgEquiv.ofBijective _ bijective_ofId_point).symm

theorem pointIso_coordinate (i : Fin 1) :
    pointIso (pointResolution.toZeroHomology (Koszul.coordinate originEquation i)) = 0 := by
  refine (congrArg pointIso ?_).trans (map_zero pointIso)
  rw [← classMap_X, Subsingleton.elim i 0]
  exact congrArg _ (aeval_X _ _).symm

/-- The resolution has no homology outside degree zero. -/
theorem pointResolution_vanishes {n : ℤ} (hn : n ≠ 0) :
    (DGModule.self pointResolution.obj).HomologyVanishes n := by
  intro z hz
  rcases lt_or_gt_of_ne hn with h | h
  · rw [(Koszul.generators originEquation).eq_zero_of_neg h hz.1]
    exact zero_mem _
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le h.le
    obtain ⟨w, hw, rfl⟩ := Koszul.exists_d_eq_of_mul_eq_one originEquation
      (φ := Presentation.classMap (Koszul.coordinate originEquation))
      (Koszul.classMap_surjective _) (Koszul.ker_classMap _)
      (N := (1 : Matrix (Fin 1) (Fin 1) pointResolution.zeroHomology))
      (by
        ext i j
        simp [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.one_apply])
      (q := q) (by omega) hz.1 hz.2
    exact ⟨w, hw, rfl⟩

/-- The map to the self-intersection kills the coordinate and sends `u` to `ε`. -/
theorem exists_pointFibreMap : ∃ φ : pointResolution ⟶ closedOddDual,
    (∀ i, φ.hom.toAlgHom
        ((Koszul.generators originEquation).gen (Koszul.varIndex originEquation i)) = 0) ∧
      φ.hom.toAlgHom
        ((Koszul.generators originEquation).gen (Koszul.eqIndex originEquation 0)) =
          (DualNumber.eps : DualNumber ℚ) := by
  obtain ⟨φ, h0, h1⟩ := Koszul.exists_hom originEquation (A := closedOddDual) (fun _ => 0)
    (fun _ => (DualNumber.eps : DualNumber ℚ)) (fun _ => oddEps_mem) fun _ => by
      rw [Presentation.substitution_X]
      rfl
  exact ⟨φ, h0, h1 0⟩

/-- Modulo the coordinate every element of the resolution is `a + b u`. -/
theorem pointResolution_sub_mem (r : pointResolution.obj.carrier) :
    ∃ a b : ℚ, r - (a • (1 : pointResolution.obj.carrier) +
        b • (Koszul.generators originEquation).gen (Koszul.eqIndex originEquation 0)) ∈
      Ideal.span ({(Koszul.generators originEquation).gen (Koszul.varIndex originEquation 0)} :
        Set pointResolution.obj.carrier) := by
  set G := Koszul.generators originEquation with hG
  set t := G.gen (Koszul.varIndex originEquation 0) with ht
  set u := G.gen (Koszul.eqIndex originEquation 0) with hu
  induction r using G.induction_on with
  | hone => exact ⟨1, 0, by simp⟩
  | hzero => exact ⟨0, 0, by simp⟩
  | hadd r r' h h' =>
    obtain ⟨a, b, h⟩ := h
    obtain ⟨a', b', h'⟩ := h'
    refine ⟨a + a', b + b', ?_⟩
    convert add_mem h h' using 1
    module
  | hsmul c r h =>
    obtain ⟨a, b, h⟩ := h
    refine ⟨c * a, c * b, ?_⟩
    convert Ideal.mul_mem_left _ (algebraMap ℚ pointResolution.obj.carrier c) h using 1
    rw [← Algebra.smul_def, smul_sub, smul_add, smul_smul, smul_smul]
  | hgen i r h =>
    obtain ⟨a, b, h⟩ := h
    rcases Koszul.index_cases originEquation i with ⟨l, rfl⟩ | ⟨j, rfl⟩
    · obtain rfl : l = 0 := Subsingleton.elim _ _
      refine ⟨0, 0, ?_⟩
      simp only [zero_smul, add_zero, sub_zero]
      rw [mul_comm_of_deg_zero (G.gen_mem (Koszul.varIndex originEquation 0))]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      refine ⟨0, a, ?_⟩
      have huu : u * u = 0 :=
        mul_self_eq_zero_of_odd (a := 1) odd_one (G.gen_mem (Koszul.eqIndex originEquation 0))
      have key := Ideal.mul_mem_left _ u h
      rw [mul_sub, mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm, mul_one, huu,
        smul_zero, add_zero] at key
      simpa using key

/-- The map of the constants into a dg algebra. -/
def constantsMap {k : Type} [CommRing k] (U : CommDGAlgCat.{0} k) :
    (polynomialDGAlgebra k 0).1 ⟶ U :=
  ObjectProperty.homMk
    { toAlgHom := (Algebra.ofId k U.obj.carrier).comp (isEmptyAlgEquiv k (Fin 0)).toAlgHom
      map_mem := fun {n x} hx => by
        by_cases hn : n = 0
        · subst hn
          exact SetLike.algebraMap_mem_graded _ _
        · rw [eq_zero_of_mem_degreeZeroDeg hn hx, map_zero]
          exact zero_mem _
      map_d := fun p => (map_zero _).trans (by
        show (0 : U.obj.carrier) = U.obj.d (algebraMap k U.obj.carrier _)
        rw [Algebra.algebraMap_eq_smul_one, map_smul, DGAlgCat.d_unit, smul_zero]) }

/-- The range of the coordinate of the resolution. -/
theorem range_pointCoordinate :
    (Set.range fun i : Fin 1 =>
      pointCoordinateMap.hom.toAlgHom (X i : MvPolynomial (Fin 1) ℚ)) =
      {(Koszul.generators originEquation).gen (Koszul.varIndex originEquation 0)} := by
  rw [Set.range_unique, Fin.default_eq_zero, pointCoordinateMap_X]

/-- The map of the resolution of the origin to the self-intersection. -/
def pointFibreMap : pointResolution ⟶ closedOddDual :=
  exists_pointFibreMap.choose

theorem pointFibreMap_gen :
    (∀ i, pointFibreMap.hom.toAlgHom
        ((Koszul.generators originEquation).gen (Koszul.varIndex originEquation i)) = 0) ∧
      pointFibreMap.hom.toAlgHom
        ((Koszul.generators originEquation).gen (Koszul.eqIndex originEquation 0)) =
          (DualNumber.eps : DualNumber ℚ) :=
  exists_pointFibreMap.choose_spec

/-- The image of a multiple of `u`. -/
theorem pointFibreMap_smul (b : ℚ) :
    pointFibreMap.hom.toAlgHom
        (b • (Koszul.generators originEquation).gen (Koszul.eqIndex originEquation 0)) =
      (b • DualNumber.eps : DualNumber ℚ) := by
  rw [map_smul, pointFibreMap_gen.2]
  rfl

/-- Every class of the self-intersection comes from the resolution modulo the coordinate. -/
theorem pointFibreMap_surjective (n : ℤ) (y : closedOddDual.obj.carrier)
    (hy : y ∈ (DGModule.self closedOddDual.obj).cycles n) :
    ∃ x ∈ pointResolution.obj.deg n,
      pointResolution.obj.d x ∈ Ideal.span (Set.range fun i : Fin 1 =>
        pointCoordinateMap.hom.toAlgHom (X i : MvPolynomial (Fin 1) ℚ)) ∧
      pointFibreMap.hom.toAlgHom x - y ∈ (DGModule.self closedOddDual.obj).boundaries n := by
  by_cases h0 : n = 0
  · subst h0
    obtain ⟨c, hc⟩ := (hy.1 : y ∈ oddGrading 0)
    refine ⟨algebraMap ℚ pointResolution.obj.carrier c, ?_, ?_, ?_⟩
    · rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (SetLike.one_mem_graded _)
    · rw [Algebra.algebraMap_eq_smul_one, map_smul, DGAlgCat.d_unit, smul_zero]
      exact zero_mem _
    · rw [show pointFibreMap.hom.toAlgHom (algebraMap ℚ pointResolution.obj.carrier c) = y from
        (pointFibreMap.hom.toAlgHom.commutes c).trans hc, sub_self]
      exact zero_mem _
  by_cases h1 : n = 1
  · subst h1
    let b : ℚ := TrivSqZeroExt.snd (y : DualNumber ℚ)
    have hf : TrivSqZeroExt.fst (y : DualNumber ℚ) = 0 := mem_oddGrading_one.1 hy.1
    have key : b • (DualNumber.eps : DualNumber ℚ) = y := by
      ext <;> simp [hf, b]
    have hu := (Koszul.generators originEquation).gen_mem (Koszul.eqIndex originEquation 0)
    rw [Koszul.degree_eqIndex, Nat.cast_one] at hu
    refine ⟨b • (Koszul.generators originEquation).gen (Koszul.eqIndex originEquation 0),
      Submodule.smul_mem (pointResolution.obj.deg 1) b hu, ?_, ?_⟩
    · rw [map_smul, Koszul.d_gen_eq, Presentation.substitution_X, ← Koszul.gen_varIndex,
        range_pointCoordinate, Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · rw [show pointFibreMap.hom.toAlgHom
          (b • (Koszul.generators originEquation).gen (Koszul.eqIndex originEquation 0)) = y from
        (pointFibreMap_smul b).trans key, sub_self]
      exact zero_mem _
  · obtain rfl : y = 0 := (Submodule.mem_bot ℚ).1 ((oddGrading_eq_bot h0 h1).le hy.1)
    exact ⟨0, zero_mem _, by rw [map_zero]; exact zero_mem _, by
      rw [map_zero, sub_zero]; exact zero_mem _⟩

/-- An element that goes to a boundary is zero modulo the coordinate. -/
theorem pointFibreMap_injective (n : ℤ) (x : pointResolution.obj.carrier)
    (hb : pointFibreMap.hom.toAlgHom x ∈ (DGModule.self closedOddDual.obj).boundaries n) :
    ∃ w ∈ pointResolution.obj.deg (n + 1),
      x - pointResolution.obj.d w ∈ Ideal.span (Set.range fun i : Fin 1 =>
        pointCoordinateMap.hom.toAlgHom (X i : MvPolynomial (Fin 1) ℚ)) := by
  obtain ⟨z, -, hz⟩ := hb
  refine ⟨0, zero_mem _, ?_⟩
  rw [map_zero, sub_zero, range_pointCoordinate]
  obtain ⟨a, b, hab⟩ := pointResolution_sub_mem x
  have hker : ∀ r ∈ Ideal.span ({(Koszul.generators originEquation).gen
      (Koszul.varIndex originEquation 0)} : Set pointResolution.obj.carrier),
      pointFibreMap.hom.toAlgHom r = 0 := fun r hr => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    rw [map_mul, pointFibreMap_gen.1, mul_zero]
  have h : pointFibreMap.hom.toAlgHom x =
      a • (1 : DualNumber ℚ) + b • (DualNumber.eps : DualNumber ℚ) := by
    refine sub_eq_zero.1 (Eq.trans ?_ (hker _ hab))
    rw [map_sub, map_add, map_smul, map_smul, map_one, pointFibreMap_gen.2]
    rfl
  rw [← hz] at h
  have h' : a • (1 : DualNumber ℚ) + b • (DualNumber.eps : DualNumber ℚ) = 0 := h.symm
  have ha := congrArg TrivSqZeroExt.fst h'
  have hb' := congrArg TrivSqZeroExt.snd h'
  simp at ha hb'
  rwa [ha, hb', zero_smul, zero_smul, add_zero, sub_zero] at hab

/-- The coordinate of the resolution is not zero. -/
theorem gen_varIndex_ne_zero :
    (Koszul.generators originEquation).gen (Koszul.varIndex originEquation 0) ≠ 0 := by
  intro h
  classical
  set G := Koszul.generators originEquation
  let : LinearOrder G.Index := G.order
  refine G.basis.ne_zero ⟨Finsupp.single (Koszul.varIndex originEquation 0) 1, fun j hj => ?_⟩ ?_
  · by_cases e : j = Koszul.varIndex originEquation 0
    · simp [e]
    · simp [Finsupp.single_eq_of_ne e]
  · rw [G.basis_eq, orderedMonomial]
    simpa [Finsupp.support_single] using h

end DerivedGeometry.DGExamples

end
