import Canon.CharacterVariety.IdealPoint
import Canon.Lemmas.AlgebraicSet.CurvePrimes
import Canon.Lemmas.CharacterVariety.CoordinateRingSL
import Canon.Lemmas.CharacterVariety.Cyclic
import Canon.Other.Proofs.CharacterVariety.CurveLift

/-!
# Curves of characters as prime ideals, and lifts of their ideal points

A curve of characters `C` gives the prime ideal of the functions that vanish on it, which is the
ideal of a curve in the sense of `Canon.CharacterVariety.IsCurve`, and a point of its smooth
projective model gives a valuation subring of the residue field of that prime. A curve `D` of
representations gives, along the surjection `CharacterVariety.toCoordinateRing` of the universal
representation algebra onto the ring of functions on the representations, a prime ideal of the
universal algebra with the same function field.

## Main statements

* `CharacterVariety.isIdealPoint_ring`: an ideal point is an ideal point of the prime ideal.
* `CharacterVariety.IsLift.isLift_liftPlace`: a lift of an ideal point gives a lift in the sense
  of `Canon.CharacterVariety.IsLift`.
* `CharacterVariety.map_tautologicalRepresentation`: the two tautological representations of a
  curve of representations agree.
* `CharacterVariety.exists_isLift_of_isIdealPoint`: for a finitely generated group every ideal
  point of a curve of characters has a lift.
-/

open Matrix AlgebraicSet Topology

namespace AlgebraicSet

variable {k : Type*} [Field k] {V : Type*}

/-- The valuation ring of a place of a field is not the whole field. -/
theorem Place.ring_ne_top {K : Type*} [Field K] [Algebra k K] (x : Place k K) : x.ring ≠ ⊤ := by
  intro htop
  refine IsDiscreteValuationRing.not_a_field x.ring (le_bot_iff.1 fun a ha => ?_)
  by_contra h0
  have ha0 : (a : K) ≠ 0 := fun h => h0 (Subtype.ext h)
  refine (IsLocalRing.mem_maximalIdeal a).1 ha (isUnit_iff_exists_inv.2 ⟨⟨(a : K)⁻¹, ?_⟩, ?_⟩)
  · exact (SetLike.ext_iff.1 htop _).2 trivial
  · exact Subtype.ext (mul_inv_cancel₀ ha0)

/-- The coordinate ring of an irreducible curve, in an algebraic set whose regular functions
separate the points, has Krull dimension one. -/
theorem Curve.ringKrullDim_quotient [IsAlgClosed k] (A : Subalgebra k (V → k))
    (hsep : ∀ x y : V, (∀ f : A, (f : V → k) x = (f : V → k) y) → x = y) (C : Curve A) :
    ringKrullDim (A ⧸ vanishingIdeal A C.carrier) = 1 := by
  have := C.krullDimLE_one_quotient A hsep
  refine le_antisymm ((Ring.krullDimLE_iff).1 this) ?_
  have hnot : ¬ IsField (A ⧸ vanishingIdeal A C.carrier) := fun h =>
    Curve.not_isMaximal_ideal A hsep C (Ideal.Quotient.maximal_of_isField _ h)
  by_contra hlt
  have hle : ringKrullDim (A ⧸ vanishingIdeal A C.carrier) ≤ (0 : ℕ) := by
    rw [not_le] at hlt
    generalize ringKrullDim (A ⧸ vanishingIdeal A C.carrier) = d at hlt ⊢
    induction d with
    | bot => exact bot_le
    | coe d => norm_cast at hlt ⊢; exact (Order.lt_one_iff.1 hlt).le
  have := (Ring.krullDimLE_iff).2 hle
  exact hnot (Ring.KrullDimLE.isField_of_isDomain (R := A ⧸ vanishingIdeal A C.carrier))

end AlgebraicSet

namespace CharacterVariety

variable {G : Type*} [Group G]

/-! ### A curve of characters -/

/-- The ideal of a curve of characters, in the coordinate ring of the character variety. -/
noncomputable def curveIdeal (C : Curve (characterCoordinateRing G)) :
    Ideal (Canon.CharacterVariety.coordinateRing G) :=
  vanishingIdeal (characterCoordinateRing G) C.carrier

/-- The ideal of a curve of characters is prime. -/
instance curveIdeal_isPrime (C : Curve (characterCoordinateRing G)) : (curveIdeal C).IsPrime :=
  Curve.instIsPrimeVanishingIdeal C

/-- The ideal of a curve of characters is the ideal of a curve. -/
theorem isCurve_curveIdeal (C : Curve (characterCoordinateRing G)) :
    Canon.CharacterVariety.IsCurve (curveIdeal C) where
  isPrime := curveIdeal_isPrime C
  finiteType := C.finiteType
  dim_eq_one :=
    C.ringKrullDim_quotient _ characterCoordinateRing.eq_of_forall_apply_eq

/-- An ideal point of a curve of characters is an ideal point of its ideal. -/
theorem isIdealPoint_ring {C : Curve (characterCoordinateRing G)}
    {x : Place ℂ C.functionField} (hx : C.IsIdealPoint x) :
    Canon.CharacterVariety.IsIdealPoint (curveIdeal C) x.ring where
  isCurve := isCurve_curveIdeal C
  algebraMap_mem := x.algebraMap_mem
  ne_top := x.ring_ne_top
  exists_pole := hx

/-- A trace function is regular at a point of a curve of characters exactly when it is regular at
the valuation ring of that point. -/
theorem isRegularAt_regularTraceFunction_iff (C : Curve (characterCoordinateRing G))
    (x : Place ℂ C.functionField) (γ : G) :
    Canon.CharacterVariety.IsRegularAt (curveIdeal C) x.ring
        (Canon.CharacterVariety.regularTraceFunction G γ) ↔
      curveTrace C γ ∈ x.ring :=
  Iff.rfl

/-- The map of function fields induced by the character map is the pull-back on regular
functions. -/
theorem functionFieldMap_restrict {n : ℕ} (D : Curve (coordinateRingSL n G))
    (C : Curve (characterCoordinateRingSL n G))
    (h : @closure _ (zariskiTopology (characterCoordinateRingSL n G))
        (characterMapSL '' D.carrier) = C.carrier) (f : characterCoordinateRingSL n G) :
    functionFieldMap D C h (algebraMap _ C.functionField f) =
      algebraMap _ D.functionField (characterComap n G f) :=
  Ideal.ResidueField.map_algebraMap _ _ _ _ _

/-! ### A curve of representations -/

variable (G) in
/-- The homomorphism from the universal representation algebra onto the ring of regular functions
on the representations: it is given by the tautological representation. -/
noncomputable def toCoordinateRing :
    Canon.CharacterVariety.representationRing G →ₐ[ℂ] coordinateRing G :=
  Canon.CharacterVariety.evalRepresentation (tautologicalRep 2 G)

/-- The image of a generator of the universal representation algebra is an entry function. -/
theorem toCoordinateRing_universalMatrix (g : G) (i j : Fin 2) :
    toCoordinateRing G (Canon.CharacterVariety.universalMatrix G g i j) = entryFunction g i j :=
  Canon.CharacterVariety.evalRepresentation_universalMatrix (tautologicalRep 2 G) g i j

/-- The regular functions on the representations are images of universal ones. -/
theorem toCoordinateRing_surjective : Function.Surjective (toCoordinateRing G) := by
  rw [← AlgHom.range_eq_top, eq_top_iff]
  refine (coordinateRingSL.adjoin_range_entryFunction (G := G) (n := 2)).ge.trans
    (Algebra.adjoin_le ?_)
  rintro _ ⟨⟨g, i, j⟩, rfl⟩
  exact ⟨_, toCoordinateRing_universalMatrix g i j⟩

/-- The ideal in the universal representation algebra of a curve of representations. -/
noncomputable def liftIdeal (D : Curve (coordinateRing G)) :
    Ideal (Canon.CharacterVariety.representationRing G) :=
  (vanishingIdeal (coordinateRing G) D.carrier).comap (toCoordinateRing G).toRingHom

/-- The ideal in the universal representation algebra of a curve of representations is prime. -/
instance liftIdeal_isPrime (D : Curve (coordinateRing G)) : (liftIdeal D).IsPrime :=
  Ideal.comap_isPrime _ _

/-- The comparison of the two function fields of a curve of representations. -/
noncomputable def toFunctionField (D : Curve (coordinateRing G)) :
    (liftIdeal D).ResidueField →+* D.functionField :=
  Ideal.ResidueField.map _ _ (toCoordinateRing G).toRingHom rfl

/-- The comparison of function fields on a universal regular function. -/
theorem toFunctionField_algebraMap (D : Curve (coordinateRing G))
    (f : Canon.CharacterVariety.representationRing G) :
    toFunctionField D (algebraMap _ (liftIdeal D).ResidueField f) =
      algebraMap (coordinateRing G) D.functionField (toCoordinateRing G f) :=
  Ideal.ResidueField.map_algebraMap _ _ _ _ _

/-- The comparison of function fields is onto. -/
theorem toFunctionField_surjective (D : Curve (coordinateRing G)) :
    Function.Surjective (toFunctionField D) := by
  intro z
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective
    (coordinateRing G ⧸ vanishingIdeal (coordinateRing G) D.carrier) z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨a, rfl⟩ := toCoordinateRing_surjective a
  obtain ⟨b, rfl⟩ := toCoordinateRing_surjective b
  exact ⟨algebraMap _ _ a / algebraMap _ _ b, by
    rw [map_div₀, toFunctionField_algebraMap, toFunctionField_algebraMap]
    rfl⟩

/-- A point of the smooth projective model of a curve of representations, as a valuation subring
of the residue field of its ideal in the universal representation algebra. -/
noncomputable def liftPlace (D : Curve (coordinateRing G)) (y : Place ℂ D.functionField) :
    ValuationSubring (liftIdeal D).ResidueField :=
  y.ring.comap (toFunctionField D)

/-- Membership in the valuation subring of a point of a curve of representations. -/
theorem mem_liftPlace {D : Curve (coordinateRing G)} {y : Place ℂ D.functionField}
    {z : (liftIdeal D).ResidueField} : z ∈ liftPlace D y ↔ toFunctionField D z ∈ y.ring :=
  Iff.rfl

/-- The ideal in the universal representation algebra of a curve of representations is the ideal
of a curve. -/
theorem isCurve_liftIdeal (D : Curve (coordinateRing G)) :
    Canon.CharacterVariety.IsCurve (liftIdeal D) := by
  let φ : Canon.CharacterVariety.representationRing G →ₐ[ℂ]
      coordinateRing G ⧸ vanishingIdeal (coordinateRing G) D.carrier :=
    (Ideal.Quotient.mkₐ ℂ _).comp (toCoordinateRing G)
  have hφ : Function.Surjective φ :=
    Ideal.Quotient.mk_surjective.comp toCoordinateRing_surjective
  have hker : RingHom.ker φ = liftIdeal D := by
    ext f
    exact Ideal.Quotient.eq_zero_iff_mem
  let e := (Ideal.quotientEquivAlgOfEq ℂ hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hφ)
  refine ⟨inferInstance, ?_, ?_⟩
  · exact Algebra.FiniteType.equiv D.finiteType e.symm
  · exact (ringKrullDim_eq_of_ringEquiv
        (S := coordinateRing G ⧸ vanishingIdeal (coordinateRing G) D.carrier) e.toRingEquiv).trans
      (D.ringKrullDim_quotient _ coordinateRing.eq_of_forall_apply_eq)

/-- An ideal point of a curve of representations is an ideal point of its ideal in the universal
representation algebra. -/
theorem isIdealPoint_liftPlace {D : Curve (coordinateRing G)} {y : Place ℂ D.functionField}
    (hy : D.IsIdealPoint y) :
    Canon.CharacterVariety.IsIdealPoint (liftIdeal D) (liftPlace D y) where
  isCurve := isCurve_liftIdeal D
  algebraMap_mem c := by
    rw [mem_liftPlace,
      IsScalarTower.algebraMap_apply ℂ (Canon.CharacterVariety.representationRing G),
      toFunctionField_algebraMap, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
    exact y.algebraMap_mem c
  ne_top htop := y.ring_ne_top <| eq_top_iff.2 fun z _ => by
    obtain ⟨w, rfl⟩ := toFunctionField_surjective D z
    exact mem_liftPlace.1 (htop.symm ▸ trivial)
  exists_pole := by
    obtain ⟨f, hf⟩ := hy
    obtain ⟨f, rfl⟩ := toCoordinateRing_surjective f
    refine ⟨f, fun h => hf ?_⟩
    have h' := mem_liftPlace.1 h
    rw [toFunctionField_algebraMap] at h'
    exact h' 

variable (G) in
/-- The pull-back of a regular function on the character variety to the representations. -/
noncomputable def pullBack : Canon.CharacterVariety.coordinateRing G →ₐ[ℂ] coordinateRing G :=
  characterComap 2 G

/-- The pull-back to the representations of a polynomial in the trace functions is the image of
the same polynomial in the traces of the universal representation. -/
theorem pullBack_characterPolynomialMap (p : MvPolynomial G ℂ) :
    pullBack G (Canon.CharacterVariety.characterPolynomialMap G p) =
      toCoordinateRing G (Canon.CharacterVariety.representationPolynomialMap G p) := by
  have h : (pullBack G).comp (Canon.CharacterVariety.characterPolynomialMap G) =
      (toCoordinateRing G).comp (Canon.CharacterVariety.representationPolynomialMap G) := by
    refine MvPolynomial.algHom_ext fun g => ?_
    simp only [AlgHom.comp_apply, Canon.CharacterVariety.characterPolynomialMap,
      Canon.CharacterVariety.representationPolynomialMap, MvPolynomial.aeval_X]
    change _ = toCoordinateRing G (Canon.CharacterVariety.universalMatrix G g).trace
    rw [Matrix.trace_fin_two, map_add, toCoordinateRing_universalMatrix,
      toCoordinateRing_universalMatrix]
    exact Subtype.ext (funext fun ρ => Matrix.trace_fin_two _)
  exact DFunLike.congr_fun h p

/-- A lift of an ideal point of a curve of characters gives a lift in terms of the ideals. -/
theorem IsLift.isLift_liftPlace {C : Curve (characterCoordinateRing G)}
    {x : Place ℂ C.functionField} {D : Curve (coordinateRing G)}
    {y : Place ℂ D.functionField} (h : IsLift D y C x) :
    Canon.CharacterVariety.IsLift (curveIdeal C) x.ring (liftIdeal D) (liftPlace D y) := by
  obtain ⟨hx, hy, hcl, hring⟩ := h
  let i : (curveIdeal C).ResidueField →+* D.functionField := functionFieldMap D C hcl
  have hring' : x.ring = (y.ring.comap i : ValuationSubring (curveIdeal C).ResidueField) := hring
  have hi : ∀ p, i (algebraMap _ _ (Canon.CharacterVariety.characterPolynomialMap G p)) =
      toFunctionField D
        (algebraMap _ _ (Canon.CharacterVariety.representationPolynomialMap G p)) := fun p =>
    (functionFieldMap_restrict D C hcl _).trans <|
      (congrArg (algebraMap (coordinateRing G) D.functionField)
        (pullBack_characterPolynomialMap p)).trans (toFunctionField_algebraMap D _).symm
  refine ⟨isIdealPoint_ring hx, isIdealPoint_liftPlace hy, ?_, fun f g _ => ?_⟩
  · ext p
    change Canon.CharacterVariety.characterPolynomialMap G p ∈ curveIdeal C ↔
      toCoordinateRing G (Canon.CharacterVariety.representationPolynomialMap G p) ∈
        vanishingIdeal (coordinateRing G) D.carrier
    rw [← pullBack_characterPolynomialMap]
    exact SetLike.ext_iff.1 (ideal_eq_comap_of_closure_eq D C hcl) _
  · rw [mem_liftPlace, map_div₀, ← hi, ← hi, ← map_div₀ i]
    exact SetLike.ext_iff.1 hring' _

/-- The tautological representations of a curve of representations over its two function fields
agree. -/
theorem map_tautologicalRepresentation (D : Curve (coordinateRing G)) (γ : G) :
    SpecialLinearGroup.map (toFunctionField D)
        (Canon.CharacterVariety.tautologicalRepresentation (liftIdeal D) γ) =
      curveTautologicalRep D γ := by
  ext i j
  exact (toFunctionField_algebraMap D (Canon.CharacterVariety.universalMatrix G γ i j)).trans
    (congrArg _ (toCoordinateRing_universalMatrix γ i j))

/-- For a finitely generated group, every ideal point of a curve of characters has a lift. -/
theorem exists_isLift_of_isIdealPoint [Group.FG G] (C : Curve (characterCoordinateRing G))
    (x : Place ℂ C.functionField) (hx : C.IsIdealPoint x) :
    ∃ (D : Curve (coordinateRing G)) (y : Place ℂ D.functionField), IsLift D y C x := by
  obtain ⟨D, hid, y, hcl, hy⟩ := exists_curve_place_comap_eq (coordinateRing G)
    (characterCoordinateRing G) (characterComap 2 G) coordinateRing.eq_of_forall_apply_eq
    coordinateRing.exists_forall_eq_apply characterCoordinateRing.eq_of_forall_apply_eq
    characterCoordinateRing.exists_forall_eq_apply characterMapB (fun _ _ => rfl)
    (fun χ => by
      obtain ⟨_, ρ, rfl⟩ := χ
      exact ⟨ρ, rfl⟩) C x
  obtain ⟨f, hf⟩ := hx
  refine ⟨D, y, ⟨f, hf⟩, ⟨characterComap 2 G f, fun hmem => hf ?_⟩, hcl, hy⟩
  rw [hy, ValuationSubring.mem_comap]
  erw [Ideal.ResidueField.map_algebraMap]
  exact hmem

end CharacterVariety
