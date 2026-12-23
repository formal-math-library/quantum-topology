import Canon.DerivedGeometry.DG.Differentials.Sanity
import Canon.DerivedGeometry.QuasiSmooth.DerivedFibre
import Canon.Lemmas.DerivedGeometry.DGExamples.OriginFibre
import Canon.Lemmas.DerivedGeometry.EtaleLift.ZeroHomologyMap
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Fibre.CoordinateRegular
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.CoordinateUnique
import Canon.Lemmas.DerivedGeometry.SingularSupport.OddGeneratorClass

/-!
# Tests of presentations of derived fibres and of their coordinate classes

The functions on a fibre kill the equations, so a unit equation has no fibre with nonzero
functions.  The origin of the line is the fibre of `t` on `ℚ[t]`, and `ℚ[ε]`, `|ε| = 1`, that of
`0` on `ℚ`; conversely `ℚ` is no fibre of `0` on `ℚ`, the fibre product being derived, and `ℚ[ε]`
none of `t` on `ℚ[t]`.  Over a smooth algebra each coordinate has exactly one class and these
generate.  At the origin of the line the coordinate class is zero; in the self-intersection it is
a class other than zero that generates.
-/

noncomputable section

namespace DerivedGeometry.DerivedFibreSanity

open CategoryTheory CommDGAlgCat MvPolynomial DG DGModule DGExamples

attribute [local instance] FreeGenerators.order

section General

variable {k : Type} [CommRing k] {R : Type} [CommRing R] [Algebra k R] {m : ℕ} {φ : Fin m → R}
  {A : {A : CommDGAlgCat.{0} k // IsSemifree A}} {θ : R →ₐ[k] A.1.zeroHomology}

/-- The functions on the fibre kill the equations. -/
theorem theta_equation (P : DerivedFibrePresentation φ A θ) (i : Fin m) : θ (φ i) = 0 := by
  rw [← P.equations_class i]
  refine (DFunLike.congr_fun P.map_class _).trans ?_
  refine Eq.trans ?_ (map_zero A.1.toZeroHomology)
  exact congrArg A.1.toZeroHomology (Subtype.ext (P.map_equations i))

/-- A coordinate as a cycle of degree zero. -/
theorem coordinate_mem (P : DerivedFibrePresentation φ A θ) (i : Fin m) :
    P.equations.hom.toAlgHom (X i : MvPolynomial (Fin m) k) ∈ P.model.1.obj.deg 0 ∧
      P.model.1.obj.d (P.equations.hom.toAlgHom (X i : MvPolynomial (Fin m) k)) = 0 :=
  ⟨P.equations.hom.map_mem (mem_degreeZeroDeg_zero _),
    ((P.equations.hom.map_d _).symm.trans (map_zero _) :)⟩

/-- A coordinate is a nonzerodivisor in the model. -/
theorem coordinate_mul_injective (P : DerivedFibrePresentation φ A θ) (i : Fin m)
    {v : P.model.1.obj.carrier}
    (h : P.equations.hom.toAlgHom (X i : MvPolynomial (Fin m) k) * v = 0) : v = 0 := by
  obtain ⟨ι, o, x, deg, hx, ⟨b, hb⟩, σ, -, hσ⟩ := P.equations_free
  let G : FreeGenerators P.model.1 := ⟨ι, o, x, deg, hx, b, hb⟩
  have h1 := G.repr_gen_mul (hσ i).2 v
  rw [show G.gen (σ i) * v = 0 from (congrArg (· * v) (hσ i).1).trans h, map_zero] at h1
  exact G.basis.repr.map_eq_zero_iff.1
    ((Finsupp.mapDomain_injective (G.raise_injective _)) (h1.symm.trans Finsupp.mapDomain_zero.symm))

end General

section OneEquation

variable {R : Type} [CommRing R] [Algebra ℚ R] {φ : Fin 1 → R}
  {A : {A : CommDGAlgCat.{0} ℚ // IsSemifree A}} {θ : R →ₐ[ℚ] A.1.zeroHomology}

/-- An element of degree `n` in the ideal of the coordinate is a multiple of it by one of degree
`n`. -/
theorem exists_mul_coordinate (P : DerivedFibrePresentation φ A θ) {n : ℤ}
    {x : P.model.1.obj.carrier} (hx : x ∈ P.model.1.obj.deg n)
    (h : x ∈ Ideal.span (Set.range fun i =>
      P.equations.hom.toAlgHom (X i : MvPolynomial (Fin 1) ℚ))) :
    ∃ v ∈ P.model.1.obj.deg n,
      x = v * P.equations.hom.toAlgHom (X 0 : MvPolynomial (Fin 1) ℚ) := by
  rw [Set.range_unique, Fin.default_eq_zero, Ideal.mem_span_singleton'] at h
  obtain ⟨a, ha⟩ := h
  refine ⟨DirectSum.decompose P.model.1.obj.deg a n, SetLike.coe_mem _, ?_⟩
  rw [← DirectSum.coe_decompose_mul_add_of_right_mem P.model.1.obj.deg (coordinate_mem P 0).1,
    add_zero, ha, DirectSum.decompose_of_mem_same _ hx]

/-- The differential of a multiple of the coordinate. -/
theorem d_mul_coordinate (P : DerivedFibrePresentation φ A θ) {n : ℤ}
    {v : P.model.1.obj.carrier} (hv : v ∈ P.model.1.obj.deg n) :
    P.model.1.obj.d (v * P.equations.hom.toAlgHom (X 0 : MvPolynomial (Fin 1) ℚ)) =
      P.model.1.obj.d v * P.equations.hom.toAlgHom (X 0 : MvPolynomial (Fin 1) ℚ) := by
  rw [P.model.1.obj.d_mul _ hv, (coordinate_mem P 0).2, mul_zero, smul_zero, add_zero]

end OneEquation

/-- The origin is the fibre of the coordinate on the line. -/
abbrev lineOrigin : DerivedFibrePresentation originEquation
    ⟨groundAlgebra ℚ, isSemifree_groundAlgebra ℚ⟩
    ((zeroHomologyMap lineMap).comp lineIso.symm.toAlgHom) where
  model := polynomialDGAlgebra ℚ 1
  iso := lineIso
  vanishes n hn x hx := by
    obtain rfl : x = 0 :=
      eq_zero_of_mem_degreeZeroDeg (k := ℚ) (A := MvPolynomial (Fin 1) ℚ) hn hx.1
    exact zero_mem _
  equations := 𝟙 _
  equations_class i := (lineIso_toZeroHomology _).trans (by rw [Subsingleton.elim i 0]; rfl)
  equations_free := by
    obtain ⟨G, j, hd, hj⟩ := exists_lineGenerators
    exact ⟨G.Index, G.order, G.gen, G.degree, G.gen_mem, ⟨G.basis, G.basis_eq⟩, fun _ => j,
      fun _ _ _ => Subsingleton.elim _ _, fun l => ⟨by rw [hj, Subsingleton.elim l 0]; rfl, hd⟩⟩
  map := lineMap
  map_equations := lineMap_X
  map_class := AlgHom.ext fun h => congrArg (zeroHomologyMap lineMap) (lineIso.symm_apply_apply h)
  map_surjective n y hy := by
    by_cases hn : n = 0
    · subst hn
      refine ⟨(C y : MvPolynomial (Fin 1) ℚ), mem_degreeZeroDeg_zero _, Ideal.zero_mem _, ?_⟩
      rw [show lineMap.hom.toAlgHom (C y : MvPolynomial (Fin 1) ℚ) = y from aeval_C _ y, sub_self]
      exact zero_mem _
    · obtain rfl : y = 0 := eq_zero_of_mem_groundDeg ℚ hn hy.1
      exact ⟨0, zero_mem _, by rw [map_zero]; exact zero_mem _, by
        rw [map_zero, sub_zero]; exact zero_mem _⟩
  map_injective n x hx _ hb := by
    obtain ⟨z, -, hz⟩ := hb
    refine ⟨0, zero_mem _, ?_⟩
    rw [map_zero, sub_zero, Set.range_unique, Fin.default_eq_zero, Ideal.mem_span_singleton']
    have h0 : aeval (fun _ : Fin 1 => (0 : ℚ)) (x : MvPolynomial (Fin 1) ℚ) = 0 := hz.symm
    have key : ∀ p : MvPolynomial (Fin 1) ℚ, ∃ a, a * X 0 = p - C (aeval (fun _ => (0 : ℚ)) p) :=
      fun p => by
        induction p using MvPolynomial.induction_on with
        | C a => exact ⟨0, by simp⟩
        | add p q hp hq =>
          obtain ⟨a, ha⟩ := hp
          obtain ⟨b, hb⟩ := hq
          exact ⟨a + b, by rw [add_mul, ha, hb, map_add, map_add]; ring⟩
        | mul_X p i _ => exact ⟨p, by rw [Subsingleton.elim i 0]; simp⟩
    obtain ⟨a, ha⟩ := key x
    exact ⟨a, by rw [h0, map_zero, sub_zero] at ha; exact ha⟩

/-- The self-intersection of the origin in the line is the fibre of `0` on the point. -/
abbrev selfIntersection : DerivedFibrePresentation (fun _ : Fin 1 => (0 : ℚ))
    ⟨closedOddDual, isSemifree_closedOddDual⟩
    ((zeroHomologyMap pointFibreMap).comp pointIso.symm.toAlgHom) where
  model := ⟨pointResolution, (Koszul.generators originEquation).Index,
    (Koszul.generators originEquation).order, _, _, (Koszul.generators originEquation).gen_mem,
    fun i hi => mul_self_eq_zero_of_odd hi ((Koszul.generators originEquation).gen_mem i),
    (Koszul.generators originEquation).basis, (Koszul.generators originEquation).basis_eq⟩
  iso := pointIso
  vanishes _ hn := pointResolution_vanishes hn
  equations := pointCoordinateMap
  equations_class i := by
    refine Eq.trans (congrArg pointIso (congrArg pointResolution.toZeroHomology
      (Subtype.ext (pointCoordinateMap_X i) :
        zeroCyclesMap pointCoordinateMap (polynomialCycle i) =
          Koszul.coordinate originEquation i))) (pointIso_coordinate i)
  equations_free :=
    ⟨(Koszul.generators originEquation).Index, (Koszul.generators originEquation).order, _, _,
      (Koszul.generators originEquation).gen_mem,
      ⟨(Koszul.generators originEquation).basis, (Koszul.generators originEquation).basis_eq⟩,
      fun i => Koszul.varIndex originEquation i,
      fun _ _ h => (Koszul.varIndex_inj _).1 h,
      fun i => ⟨(pointCoordinateMap_X i).symm, rfl⟩⟩
  map := pointFibreMap
  map_equations i :=
    (congrArg pointFibreMap.hom.toAlgHom (pointCoordinateMap_X i)).trans (pointFibreMap_gen.1 i)
  map_class := AlgHom.ext fun h => congrArg (zeroHomologyMap pointFibreMap) (pointIso.symm_apply_apply h)
  map_surjective := pointFibreMap_surjective
  map_injective n x _ _ hb := pointFibreMap_injective n x hb

/-- A resolution of `R` presents itself as the fibre of the empty family on `R`. -/
theorem exists_presentation_self {k : Type} [CommRing k] {R : Type} [CommRing R] [Algebra k R]
    (U : {U : CommDGAlgCat.{0} k // IsSemifree U}) (e : U.1.zeroHomology ≃ₐ[k] R)
    (hU : ∀ n : ℤ, n ≠ 0 → (DGModule.self U.1.obj).HomologyVanishes n) :
    ∃ P : DerivedFibrePresentation (![] : Fin 0 → R) U e.symm.toAlgHom, P.model = U := by
  obtain ⟨ι, o, x, deg, hx, -, b, hb⟩ := id U.2
  refine ⟨⟨U, e, hU, constantsMap U.1, fun i => i.elim0,
    ⟨ι, o, x, deg, hx, ⟨b, hb⟩, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
    𝟙 _, fun i => i.elim0, ?_, fun n y hy => ⟨y, hy.1, ?_, ?_⟩, fun n z _ _ hz => ?_⟩, rfl⟩
  · rw [zeroHomologyMap_id]
    exact AlgHom.ext fun h => e.symm_apply_apply h
  · rw [show U.1.obj.d y = 0 from hy.2]
    exact zero_mem _
  · rw [show (𝟙 U.1 : U.1 ⟶ U.1).hom.toAlgHom y - y = 0 from sub_self y]
    exact zero_mem _
  · obtain ⟨w, hw, e'⟩ := hz
    exact ⟨w, hw, by rw [show U.1.obj.d w = z from e', sub_self]; exact zero_mem _⟩

/-- A fibre of the empty family has no higher homology, so `ℚ[ε]` is none. -/
theorem isEmpty_closedOdd_empty_family (θ : ℚ →ₐ[ℚ] closedOddDual.zeroHomology) :
    IsEmpty (DerivedFibrePresentation (![] : Fin 0 → ℚ)
      ⟨closedOddDual, isSemifree_closedOddDual⟩ θ) := by
  refine ⟨fun P => ?_⟩
  obtain ⟨x, hx, hdx, y, -, hy⟩ := P.map_surjective 1 (DualNumber.eps : DualNumber ℚ)
    ⟨oddEps_mem, closedOdd_d _⟩
  rw [Set.range_eq_empty, Ideal.span_empty, Ideal.mem_bot] at hdx
  obtain ⟨z, -, hz⟩ := P.vanishes 1 one_ne_zero (show x ∈ _ from ⟨hx, hdx⟩)
  have h : P.map.hom.toAlgHom x = (0 : DualNumber ℚ) :=
    ((congrArg P.map.hom.toAlgHom hz).symm.trans (P.map.hom.map_d z)).trans (closedOdd_d _)
  have h' := (h.symm.trans (sub_eq_zero.1 (hy.symm.trans (closedOdd_d y)))).symm
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h' : (1 : ℚ) = 0)

/-- A unit equation has no fibre with nonzero functions. -/
theorem isEmpty_unit_equation (θ : ℚ →ₐ[ℚ] closedOddDual.zeroHomology) :
    IsEmpty (DerivedFibrePresentation (fun _ : Fin 1 => (1 : ℚ))
      ⟨closedOddDual, isSemifree_closedOddDual⟩ θ) :=
  ⟨fun P => by
    have h := theta_equation P 0
    rw [map_one] at h
    have := nontrivial_zeroHomology_closedOdd
    exact one_ne_zero h⟩

/-- The point is no fibre of `0` on the point: the fibre product is derived. -/
theorem isEmpty_ground_zero_equation (θ : ℚ →ₐ[ℚ] (groundAlgebra ℚ).zeroHomology) :
    IsEmpty (DerivedFibrePresentation (fun _ : Fin 1 => (0 : ℚ))
      ⟨groundAlgebra ℚ, isSemifree_groundAlgebra ℚ⟩ θ) := by
  refine ⟨fun P => ?_⟩
  obtain ⟨htm, htd⟩ := coordinate_mem P 0
  have ht0 := P.iso.injective ((P.equations_class 0).trans (map_zero P.iso).symm)
  obtain ⟨u, hu, hdu⟩ := Ideal.Quotient.eq_zero_iff_mem.1 ht0
  change P.model.1.obj.d u = P.equations.hom.toAlgHom (X 0 : MvPolynomial (Fin 1) ℚ) at hdu
  have hmap : P.map.hom.toAlgHom u = 0 :=
    eq_zero_of_mem_groundDeg ℚ one_ne_zero (P.map.hom.map_mem hu)
  obtain ⟨w, hw, huw⟩ := P.map_injective 1 u hu
    (by rw [hdu]; exact Ideal.subset_span ⟨0, rfl⟩) (by rw [hmap]; exact zero_mem _)
  obtain ⟨v, hv, e⟩ := exists_mul_coordinate P
    (sub_mem hu (show P.model.1.obj.d w ∈ P.model.1.obj.deg 1 by
      simpa using P.model.1.obj.d_mem hw)) huw
  have h := congrArg P.model.1.obj.d e
  rw [map_sub, P.model.1.obj.d_d, sub_zero, hdu, d_mul_coordinate P hv] at h
  have h1 : 1 - P.model.1.obj.d v = 0 := coordinate_mul_injective P 0 (by
    rw [mul_comm_of_deg_zero htm, sub_mul, one_mul, ← h, sub_self])
  have h2 : P.model.1.toZeroHomology 1 = 0 := Ideal.Quotient.eq_zero_iff_mem.2
    ⟨v, hv, (sub_eq_zero.1 h1).symm⟩
  rw [map_one] at h2
  exact one_ne_zero (α := ℚ) (by simpa using congrArg P.iso h2)

/-- The self-intersection is no fibre of the coordinate on the line. -/
theorem isEmpty_line_closedOdd
    (θ : MvPolynomial (Fin 1) ℚ →ₐ[ℚ] closedOddDual.zeroHomology) :
    IsEmpty (DerivedFibrePresentation originEquation
      ⟨closedOddDual, isSemifree_closedOddDual⟩ θ) := by
  refine ⟨fun P => ?_⟩
  obtain ⟨htm, htd⟩ := coordinate_mem P 0
  obtain ⟨x, hx, hdx, y, -, hy⟩ := P.map_surjective 1 (DualNumber.eps : DualNumber ℚ)
    ⟨oddEps_mem, closedOdd_d _⟩
  have hxe : P.map.hom.toAlgHom x = (DualNumber.eps : DualNumber ℚ) :=
    sub_eq_zero.1 (hy.symm.trans (closedOdd_d y))
  obtain ⟨v, hv, e⟩ := exists_mul_coordinate P (n := 0) (by simpa using P.model.1.obj.d_mem hx) hdx
  have hdv : P.model.1.obj.d v = 0 := coordinate_mul_injective P 0 (by
    rw [mul_comm_of_deg_zero htm, ← d_mul_coordinate P hv, ← e, P.model.1.obj.d_d])
  let c : P.model.1.zeroCycles := ⟨v, hv, hdv⟩
  have hc : P.iso (P.model.1.toZeroHomology c) * X 0 = 0 := by
    rw [show (X 0 : MvPolynomial (Fin 1) ℚ) = originEquation 0 from rfl,
      ← P.equations_class 0, ← map_mul, ← map_mul]
    refine (congrArg P.iso (Ideal.Quotient.eq_zero_iff_mem.2 ⟨x, hx, e⟩)).trans (map_zero _)
  have hc0 := P.iso.injective
    (((mul_eq_zero.1 hc).resolve_right (X_ne_zero 0)).trans (map_zero P.iso).symm)
  obtain ⟨w, hw, hdw⟩ := Ideal.Quotient.eq_zero_iff_mem.1 hc0
  have hdw' : P.model.1.obj.d w = v := hdw
  obtain ⟨z, -, hz⟩ := P.vanishes 1 one_ne_zero
    (show x - w * P.equations.hom.toAlgHom (X 0 : MvPolynomial (Fin 1) ℚ) ∈
        (DGModule.self P.model.1.obj).cycles 1 from
      ⟨show x - _ ∈ P.model.1.obj.deg 1 from
          sub_mem hx (by simpa using SetLike.mul_mem_graded hw htm),
        show P.model.1.obj.d (x - _) = 0 by
          rw [map_sub, d_mul_coordinate P hw, hdw', e, sub_self]⟩)
  have h := congrArg P.map.hom.toAlgHom hz
  have h' : closedOddDual.obj.d (P.map.hom.toAlgHom z) = P.map.hom.toAlgHom
      (x - w * P.equations.hom.toAlgHom (X 0 : MvPolynomial (Fin 1) ℚ)) :=
    (P.map.hom.map_d z).symm.trans h
  rw [map_sub, map_mul, P.map_equations, mul_zero, sub_zero, hxe] at h'
  replace h := h'
  exact one_ne_zero ((congrArg TrivSqZeroExt.snd h).symm : (1 : ℚ) = 0)

/-! ### Coordinate classes -/

/-- When the differential of an algebra vanishes, so does that of its differentials. -/
theorem d_differentials_eq_zero {R : CommDGAlgCat.{0} ℚ} (h : ∀ a, R.obj.d a = 0)
    (w : (differentials R).carrier) : (differentials R).d w = 0 := by
  induction DifferentialsSanity.differentials_generated w using AddSubgroup.closure_induction with
  | mem u hu =>
    obtain ⟨a, b, rfl⟩ := hu
    induction a using DirectSum.Decomposition.inductionOn R.obj.deg with
    | zero => rw [zero_smul, map_zero]
    | add a a' ha ha' => rw [add_smul, map_add, ha, ha', add_zero]
    | homogeneous a =>
      rw [(differentials R).d_smul _ a.2, ← DifferentialsSanity.universalDerivation_d, h, h,
        zero_smul, map_zero, smul_zero, smul_zero, add_zero]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | neg x _ hx => rw [map_neg, hx, neg_zero]

/-- The image of a partial derivative along a map, when both differentials vanish. -/
theorem exists_partialDerivative {R B : CommDGAlgCat.{0} ℚ} (f : R ⟶ B) (G : FreeGenerators R)
    {j : G.Index} (hd : G.degree j = 0) (hR : ∀ a, R.obj.d a = 0) (hB : ∀ b, B.obj.d b = 0) :
    ∃ s ∈ gradedHom (differentials R) ((DGModule.self B.obj).restrictScalars f.hom) 0,
      (∀ x, homD (differentials R) ((DGModule.self B.obj).restrictScalars f.hom) 0 s x = 0) ∧
      s (universalDerivation R (G.gen j)) = (1 : B.obj.carrier) := by
  let s : (differentials R).carrier →+
      ((DGModule.self B.obj).restrictScalars f.hom).carrier :=
    AddMonoidHom.mk' (fun w => f.hom.toAlgHom (G.coordinates w j)) fun v w =>
      (congrArg f.hom.toAlgHom ((congrArg (fun z => z j) (map_add G.coordinates v w)).trans
        (Finsupp.add_apply _ _ _))).trans (map_add f.hom.toAlgHom _ _)
  refine ⟨s, ⟨fun {d x} hx => ?_, fun {e a} ha x => ?_⟩, fun x => ?_, ?_⟩
  · show f.hom.toAlgHom (G.coordinates x j) ∈ B.obj.deg (d + 0)
    have := f.hom.map_mem (G.coordinates_mem hx j)
    rwa [hd, Nat.cast_zero, sub_zero, ← add_zero d] at this
  · show f.hom.toAlgHom (G.coordinates (a • x) j) =
      ((0 * e).negOnePow : ℤ) • (f.hom.toAlgHom a * f.hom.toAlgHom (G.coordinates x j))
    rw [show G.coordinates (a • x) = a • G.coordinates x from
      map_smul G.ofDifferentials.toLinearMap a x, Finsupp.smul_apply, smul_eq_mul, map_mul]
    simp
  · show B.obj.d (f.hom.toAlgHom (G.coordinates x j)) -
      ((0 : ℤ).negOnePow : ℤ) • f.hom.toAlgHom (G.coordinates ((differentials R).d x) j) =
        (0 : B.obj.carrier)
    rw [hB, d_differentials_eq_zero hR, map_zero, Finsupp.zero_apply, map_zero, smul_zero,
      sub_zero]
  · show f.hom.toAlgHom (G.coordinates (universalDerivation R (G.gen j)) j) = _
    rw [G.universalDerivation_eq_combineD, G.coordinates_combineD, G.partialD_gen,
      Finsupp.single_eq_same, map_one]

/-- At the origin of the line the coordinate class is zero: the value at `0` of the derivative. -/
theorem isCoordinateClass_line : lineOrigin.IsCoordinateClass 0 0 := by
  obtain ⟨G, j, hj0, hj⟩ := exists_lineGenerators
  obtain ⟨s, hs, hd, h1⟩ :=
    exists_partialDerivative lineMap G hj0 (fun _ => rfl) fun _ => rfl
  rw [hj] at h1
  refine ⟨0, rfl, s, hs, fun x => hd x, fun l => ?_⟩
  obtain rfl : l = 0 := Subsingleton.elim _ _
  exact h1.trans (if_pos rfl).symm

/-- Over the self-intersection no map of degree zero out of the differentials of the resolution
that is one on the differential of the coordinate is closed. -/
theorem homD_ne_zero
    {s : (differentials pointResolution).carrier →+
      ((DGModule.self closedOddDual.obj).restrictScalars pointFibreMap.hom).carrier}
    (hs : s (universalDerivation pointResolution
      (pointCoordinateMap.hom.toAlgHom (X 0 : MvPolynomial (Fin 1) ℚ))) = (1 : DualNumber ℚ)) :
    homD (differentials pointResolution)
      ((DGModule.self closedOddDual.obj).restrictScalars pointFibreMap.hom) 0 s
      (universalDerivation pointResolution
        ((Koszul.generators originEquation).gen (Koszul.eqIndex originEquation 0))) ≠ 0 := by
  rw [homD_apply, ← DifferentialsSanity.universalDerivation_d, Koszul.d_gen_eq,
    Presentation.substitution_X, ← Koszul.gen_varIndex, ← pointCoordinateMap_X, hs]
  intro h
  have h' : (0 : DualNumber ℚ) - ((0 : ℤ).negOnePow : ℤ) • (1 : DualNumber ℚ) = 0 := h
  rw [Int.negOnePow_zero, Units.val_one, one_smul, zero_sub, neg_eq_zero] at h'
  exact one_ne_zero h'

/-- In the self-intersection the coordinate class is not zero. -/
theorem exists_not_isCoordinateClass_zero :
    ∃ (θ : ℚ →ₐ[ℚ] closedOddDual.zeroHomology)
      (P : DerivedFibrePresentation (fun _ : Fin 1 => (0 : ℚ))
        ⟨closedOddDual, isSemifree_closedOddDual⟩ θ), ¬P.IsCoordinateClass 0 0 := by
  refine ⟨_, selfIntersection, ?_⟩
  rintro ⟨g, hg, s, -, hd, hs⟩
  obtain ⟨h, hh, e⟩ := (homClass_eq_zero_iff g).1 hg
  have g0 : g.1 = 0 := eq_zero_of_mem_homBoundaries_closedOdd ⟨h, hh, e⟩
  exact homD_ne_zero ((hs 0).trans (if_pos rfl)) ((hd _).trans (DFunLike.congr_fun g0 _))

/-- On a derived fibre of a smooth algebra every coordinate has exactly one class, and these
classes generate all classes of degree two. -/
theorem existsUnique_isCoordinateClass {k : Type} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k]
    {R : Type} [CommRing R] [Algebra k R] [Algebra.Smooth k R] {m : ℕ} {φ : Fin m → R}
    {A : {A : CommDGAlgCat.{0} k // IsSemifree A}} {θ : R →ₐ[k] A.1.zeroHomology}
    (P : DerivedFibrePresentation φ A θ) :
    (∀ i, ∃! c, P.IsCoordinateClass i c) ∧
      Submodule.span A.1.zeroHomology {c | ∃ i, P.IsCoordinateClass i c} = ⊤ := by
  obtain ⟨c, hc, hsurj, -⟩ := P.exists_coordinateClasses
  refine ⟨fun i => ⟨c i, hc i, fun c' h => P.eq_of_isCoordinateClass h (hc i)⟩,
    eq_top_iff.2 fun ξ _ => ?_⟩
  obtain ⟨a, rfl⟩ := hsurj ξ
  rw [Fintype.linearCombination_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hc i⟩)

/-- In the self-intersection of the point the coordinate has a class, it is not zero, and every
class is a multiple of it. -/
theorem exists_isCoordinateClass_ne_zero :
    ∃ (θ : ℚ →ₐ[ℚ] closedOddDual.zeroHomology)
      (P : DerivedFibrePresentation (fun _ : Fin 1 => (0 : ℚ))
        ⟨closedOddDual, isSemifree_closedOddDual⟩ θ),
      ∃ c ≠ 0, P.IsCoordinateClass 0 c ∧ Submodule.span closedOddDual.zeroHomology {c} = ⊤ := by
  refine ⟨_, selfIntersection, ?_⟩
  obtain ⟨c, hc, hu⟩ := (existsUnique_isCoordinateClass selfIntersection).1 0
  refine ⟨c, fun h => ?_, hc, eq_top_iff.2 ?_⟩
  · obtain ⟨g, hg, s, -, hd, hs⟩ := h ▸ hc
    have g0 : g.1 = 0 := eq_zero_of_mem_homBoundaries_closedOdd ((homClass_eq_zero_iff g).1 hg)
    exact homD_ne_zero ((hs 0).trans (if_pos rfl)) ((hd _).trans (DFunLike.congr_fun g0 _))
  · refine (existsUnique_isCoordinateClass selfIntersection).2.symm.le.trans
      (Submodule.span_mono ?_)
    rintro c' ⟨i, hi⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hu c' hi

end DerivedGeometry.DerivedFibreSanity

end
