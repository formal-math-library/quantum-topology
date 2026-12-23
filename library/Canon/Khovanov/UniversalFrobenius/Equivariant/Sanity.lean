/-
Tests of the cohomological notions of the universal rank two Frobenius system.
-/
import Canon.Khovanov.UniversalFrobenius.Equivariant
import Canon.Lemmas.FurtherTheory.FibreIntegration.Examples
import Canon.Lemmas.FurtherTheory.FibreIntegration.Oriented
import Canon.Lemmas.FurtherTheory.FibreIntegration.RotationClass
import Canon.Lemmas.FurtherTheory.FibreIntegration.UnitaryRingIso
import Canon.Lemmas.Khovanov.Equivariant.Chern
import Canon.Lemmas.Khovanov.Equivariant.PointClass
import Canon.Lemmas.Khovanov.Equivariant.PointRing
import Canon.Lemmas.Khovanov.Equivariant.ProjectiveLine
import Canon.Lemmas.Khovanov.Equivariant.PuncturedPlane
import Canon.Lemmas.Khovanov.Equivariant.QuotientDeterminant
import Canon.Lemmas.Khovanov.Equivariant.SphereClass
import Canon.Lemmas.SingularCohomology.RingMap

/-!
# Tests of the `U(2)`-equivariant cohomology of a point and of the projective line

* The pull-back from `BU(2)` is bijective for a point, and its composite with the restriction to
  a fibre of `EU(2) ×_{U(2)} ℂP^1` factors through a point of `BU(2)`.
* The Chern classes of the defining representation exist and are unique; the first pulls back to
  the Euler class of the determinant on the punctured plane, which has no torsion, so neither zero
  nor its negative is a first Chern class; they generate the ring freely, the second pulls back to
  `q (c₁ - q)` on the projective line and to the Euler class of the plane bundle on `ℂ²`, and its
  negative is no second Chern class.
* The quotient bundle has exactly one first Chern class; it restricts to the class of a point, so
  it is not zero and its negative is no such class; along `v ↦ [v]` it pulls back to the Euler
  class of the determinant.
* The class of a point is unique and only the multiple `1` of it is one.
* For `U(2)` integration along the fibre exists and is unique; it takes the Chern class of the
  quotient bundle to `1` and its square to `c₁`, so neither zero nor the negative is one; its
  kernel is the image of `H^*(BU(2))`; it is a Frobenius form over `H^*(BU(2))`; the action
  behind it is the one on lines, which moves `[1 : 0]`.
* Every class of degree two of the sphere is a multiple of the class of a point.
* For every group integration is unique, vanishes below degree two and on classes from `BG`, is
  linear over `H^*(BG)`, has on each class of degree two the values given by its restrictions to
  the fibres, and takes `π^* b + π^* c ⌣ ψ` to `c` for every global angular cochain `ψ`.
* It exists exactly when every element fixes the class of a point, so for every path connected
  group, the rotation group `U(2)/Z ≅ SO(3)` among them, for which no class of degree two restricts
  to the class of a point on every fibre, and not for the antipodal action of `ℤ/2`.
* For the trivial group it is the form `1 ↦ 0`, `X ↦ 1` of Khovanov's system `F₁`.
-/

namespace KhovanovB

open AlgebraicTopology MulAction Topology DirectSum FurtherTheory
open scoped LinearAlgebra.Projectivization

attribute [local instance] pointAction

/-- The projection `EG ×_G pt → BG` is a homeomorphism. -/
theorem isHomeomorph_borelProjection_punit {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulAction G PUnit] [ContinuousSMul G PUnit] :
    IsHomeomorph (borelProjection PUnit (G := G)) := by
  refine ⟨(borelProjection PUnit (G := G)).continuous, fun S hS => ?_, ?_, fun b => ?_⟩
  · have h : borelProjection PUnit (G := G) '' S =
        MilnorJoin.proj _ '' {e | BorelConstruction.mk e PUnit.unit ∈ S} := by
      ext b
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨e, x, rfl⟩ := BorelChart.exists_mk y
        exact ⟨e, hy, rfl⟩
      · rintro ⟨e, he, rfl⟩
        exact ⟨_, he, rfl⟩
    rw [h]
    exact MilnorJoin.isOpenMap_proj _
      (hS.preimage (BorelChart.continuous_mk.comp (continuous_id.prodMk continuous_const)))
  · intro y y' h
    obtain ⟨e, x, rfl⟩ := BorelChart.exists_mk y
    obtain ⟨e', x', rfl⟩ := BorelChart.exists_mk y'
    obtain ⟨g, hg⟩ := MilnorJoin.proj_eq_proj_iff.1
      (h : MilnorJoin.proj G e = MilnorJoin.proj _ e')
    exact (BorelChart.mk_eq_mk_iff.2 ⟨g, hg, rfl⟩).symm
  · obtain ⟨e, rfl⟩ := MilnorJoin.surjective_proj b
    exact ⟨BorelConstruction.mk e PUnit.unit, rfl⟩

/-- The projection is onto `BU(2)` for every non-empty space, here the projective line. -/
theorem surjective_borelProjection_projectiveLine :
    Function.Surjective (borelProjection (ℙ ℂ (Fin 2 → ℂ))
      (G := Matrix.unitaryGroup (Fin 2) ℂ)) := fun b => by
  obtain ⟨e, rfl⟩ := MilnorJoin.surjective_proj b
  exact ⟨BorelConstruction.mk e basePoint, rfl⟩

/-- Give-back. For a point and any topological group the pull-back is bijective, so
`H^*_G(pt) = H^*(BG)`. -/
theorem bijective_equivariantPullback_punit {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulAction G PUnit] [ContinuousSMul G PUnit] :
    Function.Bijective (equivariantPullback PUnit (G := G)) :=
  singularCohomologyRingMap_bijective ℤ
    isHomeomorph_borelProjection_punit.homeomorph.toHomotopyEquiv

/-- Example. For the circle group acting on a point the pull-back is bijective, which is the
source's `R₇ = H^*(BU(1))`. -/
theorem bijective_equivariantPullback_circle :
    haveI : ContinuousSMul Circle PUnit := ⟨continuous_of_const fun _ _ => rfl⟩
    Function.Bijective (equivariantPullback PUnit (G := Circle)) :=
  haveI : ContinuousSMul Circle PUnit := ⟨continuous_of_const fun _ _ => rfl⟩
  bijective_equivariantPullback_punit

/-- The pull-back is that along the projection in each degree. -/
theorem equivariantPullback_of (X : Type) [TopologicalSpace X]
    [MulAction (Matrix.unitaryGroup (Fin 2) ℂ) X]
    [ContinuousSMul (Matrix.unitaryGroup (Fin 2) ℂ) X] (n : ℕ)
    (c : singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ n) :
    equivariantPullback X
        (DirectSum.of (fun k => singularCohomologyB ℤ
          (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ k) n c) =
      DirectSum.of (fun k => singularCohomologyB ℤ
        (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) X) ℤ k) n
        (singularCohomologyB.map ℤ ℤ n (borelProjection X) c) :=
  singularCohomologyRingMap_of ℤ _ n c

/-- Restricted to a fibre, a class from `BU(2)` is that of its restriction to the point under
the fibre. -/
theorem map_fibreInclusion_equivariantPullback
    (e : MilnorJoin.Point (Matrix.unitaryGroup (Fin 2) ℂ))
    (b : ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ n) :
    singularCohomologyRingMap ℤ (fibreInclusion e) (equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) b) =
      singularCohomologyRingMap ℤ (ContinuousMap.const (ℙ ℂ (Fin 2 → ℂ))
        (MilnorJoin.proj (Matrix.unitaryGroup (Fin 2) ℂ) e)) b :=
  singularCohomologyRingMap_map ℤ _ _ b

/-- **The Chern classes of the defining representation exist and are unique.** -/
theorem existsUnique_isUnitaryChernClasses :
    ∃! c : singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ 2 ×
        singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ 4,
      IsUnitaryChernClasses c.1 c.2 :=
  ⟨(chernOne, chernTwo), (isUnitaryChernClasses_iff _ _).2 ⟨rfl, rfl⟩,
    fun _ h => Prod.ext_iff.2 ((isUnitaryChernClasses_iff _ _).1 h)⟩

/-- The Euler class of the determinant on the punctured plane has no torsion. -/
theorem eq_zero_of_smul_detEuler {k : ℤ} (h : k • detEuler puncturedPlane = 0) : k = 0 := by
  have h' : Polynomial.aeval (DirectSum.of (fun n => singularCohomologyB ℤ
      (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) puncturedPlane) ℤ n) 2
        (detEuler puncturedPlane)) (k • Polynomial.X : Polynomial ℤ) = 0 := by
    rw [map_zsmul, Polynomial.aeval_X, ← map_zsmul, h, map_zero]
  have := congrArg (Polynomial.coeff · 1)
    (bijective_aeval_detEuler.1 (h'.trans (map_zero _).symm))
  simpa using this

/-- The first Chern class pulls back to the Euler class of the determinant, here on the punctured
plane. -/
theorem isEulerClass_det_of_isUnitaryChernClasses
    {c₁ : singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ 2}
    {c₂ : singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ 4}
    (h : IsUnitaryChernClasses c₁ c₂) :
    (detBundle puncturedPlane).IsEulerClass 1
      (singularCohomologyB.map ℤ ℤ 2 (borelProjection puncturedPlane) c₁) := by
  rw [((isUnitaryChernClasses_iff c₁ c₂).1 h).1, map_borelProjection_chernOne]
  exact (isEulerClass_unitaryDetRep_iff _ _).2 rfl

/-- Only the multiple `1` of the first Chern class is one; so it is not zero and its negative is
no first Chern class. -/
theorem isUnitaryChernClasses_smul_iff
    {c₁ : singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ 2}
    {c₂ : singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ 4}
    (h : IsUnitaryChernClasses c₁ c₂) (k : ℤ) : IsUnitaryChernClasses (k • c₁) c₂ ↔ k = 1 := by
  refine ⟨fun hk => ?_, fun hk => by rwa [hk, one_smul]⟩
  have e := congrArg (singularCohomologyB.map ℤ ℤ 2 (borelProjection puncturedPlane))
    ((((isUnitaryChernClasses_iff _ _).1 hk).1).trans ((isUnitaryChernClasses_iff _ _).1 h).1.symm)
  rw [map_zsmul, ((isUnitaryChernClasses_iff c₁ c₂).1 h).1, map_borelProjection_chernOne] at e
  have := eq_zero_of_smul_detEuler (k := k - 1)
    (by rw [sub_zsmul, one_zsmul, e, add_neg_cancel])
  omega

/-- The second Chern class pulls back to the Euler class of the plane bundle, here on `ℂ²`. -/
theorem isEulerClass_plane_of_isUnitaryChernClasses
    {c₁ : singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ 2}
    {c₂ : singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ 4}
    (h : IsUnitaryChernClasses c₁ c₂) :
    (GVectorBundle.ofRepresentation (Fin 2 → ℂ) (GVectorBundle.unitaryRep 2)
      (GVectorBundle.continuous_unitaryRep 2)).IsEulerClass 2
      (singularCohomologyB.map ℤ ℤ 4 (borelProjection (Fin 2 → ℂ)) c₂) := by
  rw [((isUnitaryChernClasses_iff c₁ c₂).1 h).2, map_borelProjection_chernTwo]
  exact (BorelChart.isEulerClass_unitaryRep_iff _).2 rfl

/-- **The ring of `BU(2)` is polynomial on the two Chern classes.** -/
theorem bijective_evenEval_of_isUnitaryChernClasses
    {c₁ : singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ 2}
    {c₂ : singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ 4}
    (h : IsUnitaryChernClasses c₁ c₂) :
    Function.Bijective (evenEval ℤ ![2, 4] (even_pair even_two ⟨2, rfl⟩) (classPair ℤ c₁ c₂)) := by
  rw [((isUnitaryChernClasses_iff c₁ c₂).1 h).1, ((isUnitaryChernClasses_iff c₁ c₂).1 h).2]
  exact bijective_evenEval_chern bijective_aeval_detEuler

/-- **`c₂ = X (c₁ - X)`**: on `ℂP^1` the two classes are the elementary symmetric functions of
the Chern classes `c₁ - q` and `q` of the tautological line and the quotient. -/
theorem map_borelProjection_eq_cup
    {c₁ : singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ 2}
    {c₂ : singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ 4}
    (h : IsUnitaryChernClasses c₁ c₂)
    {q : singularCohomologyB ℤ
      (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ 2}
    (hq : IsQuotientChernClass q) :
    singularCohomologyB.map ℤ ℤ 4 (borelProjection (ℙ ℂ (Fin 2 → ℂ))) c₂ =
      cupProductB (LinearMap.mul ℤ ℤ)
        (singularCohomologyB.map ℤ ℤ 2 (borelProjection (ℙ ℂ (Fin 2 → ℂ))) c₁ - q) q := by
  rw [((isUnitaryChernClasses_iff c₁ c₂).1 h).1, ((isUnitaryChernClasses_iff c₁ c₂).1 h).2,
    (isQuotientChernClass_iff q).1 hq]
  exact map_borelProjection_chernTwo_eq_cup

/-- Only the multiple `1` of the second Chern class is one; so its negative, the source's `t`, is
no second Chern class. -/
theorem isUnitaryChernClasses_smul_two_iff
    {c₁ : singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ 2}
    {c₂ : singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ 4}
    (h : IsUnitaryChernClasses c₁ c₂) (k : ℤ) : IsUnitaryChernClasses c₁ (k • c₂) ↔ k = 1 := by
  refine ⟨fun hk => ?_, fun hk => by rwa [hk, one_smul]⟩
  have e : (c₁, k • c₂) = (c₁, c₂) := existsUnique_isUnitaryChernClasses.unique hk h
  have e2 : k • c₂ = c₂ := congrArg Prod.snd e
  have h' := (bijective_evenEval_of_isUnitaryChernClasses h).1
    (a₁ := (k - 1) • MvPolynomial.X 1) (a₂ := 0) (by
      rw [map_zsmul, evenEval_X, map_zero]
      show (k - 1) • DirectSum.of
        (fun n => singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ n) 4 c₂
          = 0
      rw [← map_zsmul, sub_zsmul, one_zsmul, e2, add_neg_cancel, map_zero])
  have := congrArg (MvPolynomial.coeff (Finsupp.single 1 1)) h'
  rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_X, MvPolynomial.coeff_zero] at this
  simp at this
  omega

/-- **The quotient bundle has exactly one first Chern class.** -/
theorem existsUnique_isQuotientChernClass : ∃! q, IsQuotientChernClass q :=
  ⟨_, (isQuotientChernClass_iff _).2 rfl, fun _ h => (isQuotientChernClass_iff _).1 h⟩

/-- Along `v ↦ [v]` the Chern class of the quotient bundle pulls back to that of the determinant,
as `ℂ² = L ⊕ Q` with `L` trivial there. -/
theorem isEulerClass_det_of_isQuotientChernClass
    {q : singularCohomologyB ℤ
      (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ 2}
    (h : IsQuotientChernClass q) :
    (detBundle puncturedPlane).IsEulerClass 1
      (singularCohomologyB.map ℤ ℤ 2 (BorelChart.mapSpace lineOf lineOf_smul) q) := by
  rw [(isQuotientChernClass_iff q).1 h, map_lineOf_quotientEuler]
  exact (isEulerClass_unitaryDetRep_iff _ _).2 rfl

/-- The cohomology ring of a space with a point is not zero. -/
theorem one_ne_zero_singularCohomologyRing {X : Type} [TopologicalSpace X] [Nonempty X] :
    (1 : ⨁ n, singularCohomologyB ℤ X ℤ n) ≠ 0 := fun h => by
  have h0 : (Submodule.Quotient.mk (constantCocycle ℤ X (1 : ℤ)) : singularCohomologyB ℤ X ℤ 0) =
      0 := DirectSum.of_injective (β := fun k => singularCohomologyB ℤ X ℤ k) 0
    (h.trans (map_zero _).symm)
  have hz : (Submodule.Quotient.mk (constantCocycle ℤ X (0 : ℤ)) : singularCohomologyB ℤ X ℤ 0) =
      0 := (Submodule.Quotient.mk_eq_zero _).2 (zero_mem _)
  exact one_ne_zero (mk_constantCocycle_injective (R := ℤ) (X := X) (h0.trans hz.symm))

/-- A vertex of `EU(2)`. -/
noncomputable abbrev basicPoint : MilnorJoin.Point (Matrix.unitaryGroup (Fin 2) ℂ) :=
  MilnorJoin.vertex 1

/-- A multiple of a point class is one only for the multiplier `1`. -/
theorem isPointClass_smul_iff {w : singularCohomologyB ℤ (ℙ ℂ (Fin 2 → ℂ)) ℤ 2}
    (hw : IsPointClass w) (k : ℤ) : IsPointClass (k • w) ↔ k = 1 := by
  refine ⟨fun h => ?_, fun h => by rwa [h, one_smul]⟩
  have h' := existsUnique_isPointClass.unique h hw
  have := eq_zero_of_smul_isPointClass hw (k := k - 1)
    (by rw [sub_zsmul, one_zsmul, h', add_neg_cancel])
  omega

/-- Zero is no point class. -/
theorem not_isPointClass_zero : ¬ IsPointClass 0 := fun h =>
  absurd ((isPointClass_smul_iff h 0).1 (by rwa [zero_smul])) zero_ne_one

/-- A multiple of the Chern class of the quotient bundle is one only for the multiplier `1`; in
particular neither zero nor the negative is one. -/
theorem isQuotientChernClass_smul_iff
    {q : singularCohomologyB ℤ
      (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ 2}
    (hq : IsQuotientChernClass q) (k : ℤ) : IsQuotientChernClass (k • q) ↔ k = 1 := by
  refine ⟨fun h => ?_, fun h => by rwa [h, one_smul]⟩
  have h1 := isPointClass_map_fibreInclusion hq basicPoint
  have h2 := isPointClass_map_fibreInclusion h basicPoint
  rw [map_smul] at h2
  exact (isPointClass_smul_iff h1 k).1 h2

/-- Zero is not the Chern class of the quotient bundle. -/
theorem not_isQuotientChernClass_zero : ¬ IsQuotientChernClass 0 := fun h =>
  absurd ((isQuotientChernClass_smul_iff h 0).1 (by rwa [zero_smul])) zero_ne_one

/-- **Integration along the fibre exists and is unique.** -/
theorem existsUnique_fibreIntegration :
    ∃! f : (⨁ n, singularCohomologyB ℤ
        (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ n) →+
      ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ n,
      IsFibreIntegration f :=
  existsUnique_isFibreIntegration ((isQuotientChernClass_iff _).2 rfl)

/-- For `U(2)` the cohomology of the sphere is free on `1` and the quotient's Chern class. -/
theorem bijective_pullback_add_mul_quotient :
    Function.Bijective fun p : (⨁ n, singularCohomologyB ℤ
        (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ n) × (⨁ n, singularCohomologyB ℤ
        (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ n) =>
      linePullback p.1 + linePullback p.2 * ringClass quotientEuler :=
  bijective_pullback_add_mul (bijective_evenEval_chern bijective_aeval_detEuler)
    bijective_evenEval_projectiveLine map_borelProjection_chernTwo_eq_cup

variable {f : (⨁ n, singularCohomologyB ℤ
        (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ n) →+
      ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ n}

/-- Value. Integration takes the Chern class of the quotient bundle to `1`, the source's
`ε (X) = 1`. -/
theorem isFibreIntegration_quotient (hf : IsFibreIntegration f)
    {q : singularCohomologyB ℤ
      (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ 2}
    (hq : IsQuotientChernClass q) :
    f (DirectSum.of (fun j => singularCohomologyB ℤ
      (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ j) 2 q) = 1 :=
  apply_class_eq_one hf (isPointClass_map_fibreInclusion hq)

/-- Value. Some integration along the fibre takes the Chern class of the quotient bundle to `1`:
the orientation of the fibre is the complex one. -/
theorem exists_fibreIntegration_quotient_eq_one :
    ∃ f : (⨁ n, singularCohomologyB ℤ
        (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ n) →+
      ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ n,
      IsFibreIntegration f ∧ ∀ q, IsQuotientChernClass q →
        f (DirectSum.of (fun j => singularCohomologyB ℤ
          (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ j) 2 q) = 1 :=
  existsUnique_fibreIntegration.exists.imp fun _ hf => ⟨hf, fun _ => isFibreIntegration_quotient hf⟩

/-- Integration is zero on the classes from `BU(2)`. -/
theorem isFibreIntegration_pullback (hf : IsFibreIntegration f)
    (b : ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ n) :
    f (equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) b) = 0 :=
  apply_equivariantPullback hf b

/-- The zero map is no integration along the fibre. -/
theorem not_isFibreIntegration_zero :
    ¬ IsFibreIntegration
      (0 : (⨁ n, singularCohomologyB ℤ
        (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ n) →+
      ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ n) := by
  intro hf
  obtain ⟨q, hq, -⟩ := existsUnique_isQuotientChernClass
  have : Nonempty (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) :=
    ⟨MilnorJoin.proj _ basicPoint⟩
  exact one_ne_zero_singularCohomologyRing (isFibreIntegration_quotient hf hq).symm

/-- Value. A class of `BU(2)` times the Chern class of the quotient bundle integrates to that
class. -/
theorem isFibreIntegration_pullback_mul_quotient (hf : IsFibreIntegration f)
    {q : singularCohomologyB ℤ
      (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ 2}
    (hq : IsQuotientChernClass q)
    (b : ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ n) :
    f (equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) b * DirectSum.of (fun j => singularCohomologyB ℤ
      (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ j) 2 q) = b := by
  rw [apply_equivariantPullback_mul hf, isFibreIntegration_quotient hf hq, mul_one]

/-- Value. The square of the Chern class of the quotient bundle integrates to `c₁`, the source's
`ε (X²) = h`. -/
theorem isFibreIntegration_quotient_sq (hf : IsFibreIntegration f) :
    f (DirectSum.of (fun j => singularCohomologyB ℤ
        (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ j) 2 quotientEuler *
      DirectSum.of (fun j => singularCohomologyB ℤ
        (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ j) 2 quotientEuler) =
      DirectSum.of (fun k => singularCohomologyB ℤ
        (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ k) 2 chernOne := by
  obtain ⟨φ, ψ, h₀, -, h₂, -, -, -, hε⟩ := exists_equivariant_ringEquiv
    (bijective_evenEval_chern bijective_aeval_detEuler) bijective_evenEval_projectiveLine
    map_borelProjection_chernTwo_eq_cup
  refine (congrArg f ((congrArg₂ (· * ·) h₂ h₂).symm.trans (map_mul ψ _ _).symm)).trans ?_
  rw [hε f ((isQuotientChernClass_iff _).2 rfl) hf, ← h₀]
  congr 1
  simp [rankTwoCounit]

/-- Property. The classes that integrate to zero are those from `BU(2)`. -/
theorem isFibreIntegration_eq_zero_iff (hf : IsFibreIntegration f)
    (x : ⨁ n, singularCohomologyB ℤ
      (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ n) :
    f x = 0 ↔ ∃ b, x = equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) b := by
  refine ⟨fun h => ?_, fun ⟨b, hb⟩ => hb ▸ isFibreIntegration_pullback hf b⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := bijective_pullback_add_mul_quotient.2 x
  refine ⟨a, ?_⟩
  have hb : b = 0 := (apply_add hf ((isQuotientChernClass_iff _).2 rfl) a b).symm.trans h
  subst hb
  simp

/-- Non-example. The negative of an integration along the fibre, which belongs to the other
orientation of the sphere, is none. -/
theorem not_isFibreIntegration_neg (hf : IsFibreIntegration f) : ¬ IsFibreIntegration (-f) := by
  intro hg
  have hq := (isQuotientChernClass_iff quotientEuler).2 rfl
  have h := isFibreIntegration_quotient hg hq
  rw [AddMonoidHom.neg_apply, isFibreIntegration_quotient hf hq,
    ← map_one (evenEval ℤ ![2, 4] (even_pair even_two ⟨2, rfl⟩) (classPair ℤ chernOne chernTwo)),
    ← map_neg] at h
  have := congrArg (MvPolynomial.coeff 0) ((bijective_evenEval_chern bijective_aeval_detEuler).1 h)
  simp at this

/-- The action of the Borel construction of the sphere sends a line to its image under the
matrix, so it is not trivial: the matrix that swaps the coordinates takes `[1 : 0]` to `[0 : 1]`. -/
theorem smul_submodule_and_smul_basePoint_ne (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    (∀ x : ℙ ℂ (Fin 2 → ℂ),
      (g • x).submodule = x.submodule.map (Matrix.toLin' (g : Matrix (Fin 2) (Fin 2) ℂ))) ∧
      ((g : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; 1, 0] → g • basePoint ≠ basePoint) := by
  have h : ∀ x : ℙ ℂ (Fin 2 → ℂ),
      (g • x).submodule = x.submodule.map (Matrix.toLin' (g : Matrix (Fin 2) (Fin 2) ℂ)) :=
    fun x => by
    induction x using Projectivization.ind with | _ v hv =>
    rw [Projectivization.smul_mk, Projectivization.submodule_mk, Projectivization.submodule_mk,
      Submodule.map_span, Set.image_singleton]
    rfl
  refine ⟨h, fun hg e => ?_⟩
  have e' := (h basePoint).symm.trans (congrArg Projectivization.submodule e)
  rw [basePoint, Projectivization.submodule_mk, Submodule.map_span, Set.image_singleton,
    Matrix.toLin'_apply, hg] at e'
  have hmem : !![0, 1; 1, 0].mulVec ![(1 : ℂ), 0] ∈ Submodule.span ℂ {![(1 : ℂ), 0]} :=
    e' ▸ Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  have := congrFun hc 1
  simp at this

/-- Property. Every class of the second cohomology of the sphere is a multiple of the class of a
point. -/
theorem exists_eq_smul_of_isPointClass {w : singularCohomologyB ℤ (ℙ ℂ (Fin 2 → ℂ)) ℤ 2}
    (hw : IsPointClass w) (x : singularCohomologyB ℤ (ℙ ℂ (Fin 2 → ℂ)) ℤ 2) :
    ∃ k : ℤ, x = k • w :=
  exists_eq_smul_isPointClass hw x

/-- Property. For `U(2)` integration along the fibre is a Frobenius form: every additive map from
`H^*_{U(2)}(ℂP^1)` to `H^*(BU(2))` that is linear over the base is `x ↦ ε (a x)` for exactly one
class `a`. -/
theorem existsUnique_frobeniusForm
    {f : (⨁ n, singularCohomologyB ℤ
        (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ n) →+
      ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ n}
    (hf : IsFibreIntegration f)
    (g : (⨁ n, singularCohomologyB ℤ
        (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ n) →+
      ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ n)
    (hg : ∀ b x, g (equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) b * x) = b * g x) :
    ∃! a, ∀ x, f (a * x) = g x :=
  existsUnique_pairing hf ((isQuotientChernClass_iff quotientEuler).2 rfl)
    bijective_pullback_add_mul_quotient (fun x y => by
      obtain ⟨p, rfl⟩ := bijective_evenEval_projectiveLine.2 x
      obtain ⟨r, rfl⟩ := bijective_evenEval_projectiveLine.2 y
      rw [← map_mul, ← map_mul, mul_comm]) g hg

section AnyGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MulAction G (ℙ ℂ (Fin 2 → ℂ))] [ContinuousSMul G (ℙ ℂ (Fin 2 → ℂ))]
  {f g : (⨁ n, singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ n) →+
    ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base G) ℤ n}

/-- Uniqueness. For every group there is at most one integration along the fibre. -/
theorem isFibreIntegration_unique (hf : IsFibreIntegration f) (hg : IsFibreIntegration g) :
    f = g :=
  eq_of_isFibreIntegration hf hg

/-- Give-back. For any group, a class `X` of degree two that restricts to the class of a point on
every fibre integrates to `1`, and `π^* a + π^* b X` to `b`. -/
theorem isFibreIntegration_apply_add (hf : IsFibreIntegration f)
    {x : singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ 2}
    (hx : ∀ e : MilnorJoin.Point G,
      IsPointClass (singularCohomologyB.map ℤ ℤ 2 (fibreInclusion e) x))
    (a b : ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base G) ℤ n) :
    f (equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) a + equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) b *
      DirectSum.of (fun k => singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ k) 2 x) =
        b :=
  apply_pullback_add_mul_class hf hx a b

/-- Property. For any group integration is linear over the cohomology of the base. -/
theorem isFibreIntegration_linear (hf : IsFibreIntegration f)
    (b : ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base G) ℤ n)
    (x : ⨁ n, singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ n) :
    f (equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) b * x) = b * f x :=
  apply_equivariantPullback_mul hf b x

/-- Property. For any group the classes from `BG` integrate to zero. -/
theorem isFibreIntegration_pullback_eq_zero (hf : IsFibreIntegration f)
    (b : ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base G) ℤ n) :
    f (equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) b) = 0 :=
  apply_equivariantPullback hf b

/-- Property. Integration lowers degrees by two, being zero below degree two. -/
theorem isFibreIntegration_degree (hf : IsFibreIntegration f) (n : ℕ)
    (x : singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ (n + 2)) :
    ∃ y, f (DirectSum.of (fun k => singularCohomologyB ℤ
        (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ k) (n + 2) x) =
      DirectSum.of (fun k => singularCohomologyB ℤ (MilnorJoin.Base G) ℤ k) n y := by
  obtain ⟨ψ, hψ, -⟩ := hf.2
  obtain ⟨b, c, h, rfl⟩ := exists_combination hψ n x
  exact ⟨_, apply_of_isGlobalAngular hf hψ h⟩

/-- Property. On a class of degree two that is `k` times the class of a point on a fibre, the
value at that point of the base is `k`. -/
theorem isFibreIntegration_value_two (hf : IsFibreIntegration f) (e : MilnorJoin.Point G)
    {x : singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ 2} {k : ℤ}
    {w : singularCohomologyB ℤ (ℙ ℂ (Fin 2 → ℂ)) ℤ 2} (hw : IsPointClass w)
    (hx : singularCohomologyB.map ℤ ℤ 2 (fibreInclusion e) x = k • w) :
    singularCohomologyRingMap ℤ
        (ContinuousMap.const (MilnorJoin.Base G) (MilnorJoin.proj G e))
        (f (DirectSum.of
          (fun j => singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ j) 2 x)) =
      k • 1 :=
  map_const_apply_two hf e hw hx

/-- Property. The value does not depend on the angular cochain: `π^* b + π^* c ⌣ ψ` goes to the
class of `c` for every global angular cochain `ψ`. -/
theorem isFibreIntegration_value (hf : IsFibreIntegration f)
    {ψ : singularCochain (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ 2} (hψ : IsGlobalAngularCochain ψ)
    {n : ℕ} {b : singularCochain (MilnorJoin.Base G) ℤ (n + 2)}
    {c : singularCocyclesB ℤ (MilnorJoin.Base G) ℤ n}
    (h : combination ψ b c.1 ∈
      singularCocyclesB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ (n + 2)) :
    f (DirectSum.of (fun k => singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ k) (n + 2)
        (Submodule.Quotient.mk ⟨_, h⟩)) =
      DirectSum.of (fun k => singularCohomologyB ℤ (MilnorJoin.Base G) ℤ k) n
        (Submodule.Quotient.mk c) :=
  apply_of_isGlobalAngular hf hψ h

/-- **Existence.** A group has an integration along the fibre exactly when each of its elements
fixes the class of a point, that is preserves the orientation, and then it has exactly one. -/
theorem existsUnique_isFibreIntegration_iff_orientation :
    (∃! f : (⨁ n, singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ n) →+
      ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base G) ℤ n, IsFibreIntegration f) ↔
    ∀ (g : G) w, IsPointClass w → IsPointClass (singularCohomologyB.map ℤ ℤ 2
      (⟨fun x => g • x, continuous_const_smul g⟩ : C(ℙ ℂ (Fin 2 → ℂ), ℙ ℂ (Fin 2 → ℂ))) w) :=
  exists_isFibreIntegration_iff_preserves

/-- Example. Every path connected group acting on the sphere, such as `SO(3)`, has exactly one
integration along the fibre. -/
theorem existsUnique_fibreIntegration_of_pathConnected [PathConnectedSpace G] :
    ∃! f : (⨁ n, singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ n) →+
      ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base G) ℤ n, IsFibreIntegration f :=
  existsUnique_isFibreIntegration_of_pathConnected

end AnyGroup

/-- The group `U(2)/Z ≅ SO(3)` of the maps that unitary matrices induce on the projective line. -/
abbrev RotationQuotient : Type :=
  Matrix.unitaryGroup (Fin 2) ℂ ⧸
    (MulAction.toPermHom (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))).ker

/-- The action of the rotation group on the sphere. -/
@[instance_reducible]
noncomputable def rotationAction : MulAction RotationQuotient (ℙ ℂ (Fin 2 → ℂ)) :=
  MulAction.compHom _
    (QuotientGroup.kerLift (MulAction.toPermHom (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))))

/-- The rotations act continuously. -/
theorem continuousSMul_rotationAction :
    letI := rotationAction
    ContinuousSMul RotationQuotient (ℙ ℂ (Fin 2 → ℂ)) := by
  let := rotationAction
  exact ⟨(QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).continuous_comp_iff.1
    (show Continuous fun p : Matrix.unitaryGroup (Fin 2) ℂ × ℙ ℂ (Fin 2 → ℂ) => p.1 • p.2
      from continuous_smul)⟩

/-- Example. The rotation group `U(2)/Z ≅ SO(3)` has exactly one integration along the fibre. -/
theorem existsUnique_isFibreIntegration_rotation :
    letI := rotationAction
    haveI := continuousSMul_rotationAction
    ∃! f : (⨁ n, singularCohomologyB ℤ (borelSpace RotationQuotient (ℙ ℂ (Fin 2 → ℂ))) ℤ n) →+
      ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base RotationQuotient) ℤ n, IsFibreIntegration f := by
  let := rotationAction
  have := continuousSMul_rotationAction
  have := pathConnectedSpace_unitaryGroup
  have : PathConnectedSpace RotationQuotient :=
    Quotient.mk''_surjective.pathConnectedSpace continuous_quotient_mk'
  exact existsUnique_isFibreIntegration_of_pathConnected

/-- Example. For the rotation group no class of degree two restricts to the class of a point on
every fibre, though it has an integration: its angular cochains are no cocycles. -/
theorem not_exists_pointClass_rotation :
    letI := rotationAction
    ¬ ∃ q : singularCohomologyB ℤ (borelSpace RotationQuotient (ℙ ℂ (Fin 2 → ℂ))) ℤ 2,
      ∀ e : MilnorJoin.Point RotationQuotient,
        IsPointClass (singularCohomologyB.map ℤ ℤ 2 (fibreInclusion e) q) := by
  let := rotationAction
  exact not_exists_pointClass_of_quotient (QuotientGroup.mk' _) continuous_quotient_mk'
    (fun _ _ => rfl) fun g => (QuotientGroup.eq_one_iff _).2
      (MonoidHom.mem_ker.2 (Equiv.ext fun x => detScalar_smul g x))

/-- The action of `ℤ/2` by the antipodal map, which exchanges orthogonal lines. -/
@[instance_reducible]
noncomputable def antipodalAction : MulAction ℤˣ (ℙ ℂ (Fin 2 → ℂ)) where
  smul u x := if u = 1 then x else KhovanovB.flip x
  one_smul _ := if_pos rfl
  mul_smul u v x := by
    show (if u * v = 1 then x else KhovanovB.flip x) = if u = 1 then
      (if v = 1 then x else KhovanovB.flip x) else
        KhovanovB.flip (if v = 1 then x else KhovanovB.flip x)
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp [flip_flip]

/-- The antipodal action is continuous. -/
theorem continuousSMul_antipodalAction :
    letI := antipodalAction
    ContinuousSMul ℤˣ (ℙ ℂ (Fin 2 → ℂ)) := by
  let := antipodalAction
  refine ⟨continuous_prod_of_discrete_left.2 fun u => ?_⟩
  show Continuous fun x : ℙ ℂ (Fin 2 → ℂ) => if u = 1 then x else KhovanovB.flip x
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp only [if_true]
    exact continuous_id
  · simpa using KhovanovB.flip.continuous

/-- Non-example. The antipodal map reverses the orientation of the sphere, so no map is an
integration along the fibre for its action. -/
theorem not_isFibreIntegration_antipodal :
    letI := antipodalAction
    haveI := continuousSMul_antipodalAction
    ∀ f : (⨁ n, singularCohomologyB ℤ (borelSpace ℤˣ (ℙ ℂ (Fin 2 → ℂ))) ℤ n) →+
      ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base ℤˣ) ℤ n, ¬ IsFibreIntegration f := by
  let := antipodalAction
  have := continuousSMul_antipodalAction
  intro f hf
  obtain ⟨ψ, hψ, -⟩ := hf.2
  obtain ⟨w, hw⟩ := existsUnique_isPointClass.exists
  have h := preservesPointClass_of_isGlobalAngular hψ (-1) w hw
  rw [show actionMap (-1 : ℤˣ) = KhovanovB.flip from ContinuousMap.ext fun x => rfl,
    map_flip_isPointClass hw, ← neg_one_zsmul] at h
  exact absurd ((isPointClass_smul_iff hw (-1)).1 h) (by decide)

/-- Example. For the trivial group acting on the sphere integration along the fibre exists and is
unique, it takes `1` to `0` and some class `X` to `1`, and the zero map is none: this is the
source's system `F₁`, with `ε` the integration over the fundamental cycle of the sphere. -/
theorem existsUnique_isFibreIntegration_trivialGroup :
    letI : MulAction PUnit.{1} (ℙ ℂ (Fin 2 → ℂ)) :=
      { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    haveI : ContinuousSMul PUnit.{1} (ℙ ℂ (Fin 2 → ℂ)) := ⟨continuous_snd⟩
    (∃! f : (⨁ n, singularCohomologyB ℤ (borelSpace PUnit.{1} (ℙ ℂ (Fin 2 → ℂ))) ℤ n) →+
      ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base PUnit.{1}) ℤ n, IsFibreIntegration f) ∧
      ∀ f : (⨁ n, singularCohomologyB ℤ (borelSpace PUnit.{1} (ℙ ℂ (Fin 2 → ℂ))) ℤ n) →+
          ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base PUnit.{1}) ℤ n, IsFibreIntegration f →
        f 1 = 0 ∧ (∃ X, f X = 1) ∧
        ¬ IsFibreIntegration (G := PUnit.{1}) 0 := by
  let : MulAction PUnit.{1} (ℙ ℂ (Fin 2 → ℂ)) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have : ContinuousSMul PUnit.{1} (ℙ ℂ (Fin 2 → ℂ)) := ⟨continuous_snd⟩
  refine ⟨existsUnique_isFibreIntegration_of_subsingleton, fun f hf => ?_⟩
  obtain ⟨w, hw⟩ := existsUnique_isPointClass.exists
  have hx := fun e => isPointClass_map_secondCoordinate (G := PUnit.{1}) hw e
  refine ⟨by rw [← DirectSum.of_zero_one]; exact hf.1 0 two_pos _,
    ⟨_, apply_class_eq_one hf hx⟩, fun hg => ?_⟩
  have : Nonempty (MilnorJoin.Base PUnit.{1}) := ⟨MilnorJoin.proj _ (MilnorJoin.vertex 1)⟩
  exact one_ne_zero_singularCohomologyRing (X := MilnorJoin.Base PUnit.{1})
    (apply_class_eq_one hg hx).symm

end KhovanovB
