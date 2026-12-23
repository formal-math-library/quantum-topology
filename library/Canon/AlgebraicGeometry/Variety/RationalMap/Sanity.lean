import Canon.AlgebraicGeometry.Variety.RationalMap
import Canon.AlgebraicGeometry.Variety.RationalMap.Widening.NonReducedSource
import Canon.AlgebraicGeometry.Variety.RationalMap.Widening.FurtherChecks2
import Canon.Lemmas.AlgebraicGeometry.DoubledLine
import Canon.Lemmas.AlgebraicGeometry.GeometricallyReducedExamples
import Canon.Lemmas.AlgebraicGeometry.PlaneMinusOrigin
import Canon.NT.Witnesses.AlgebraicGeometry.Curve.Basic
import Mathlib.FieldTheory.Finite.Basic

namespace AlgebraicGeometry.VarietyRationalMapSanity

universe u

open CategoryTheory Limits TensorProduct RationalMapNonReducedSource FieldExamples

attribute [local instance] fatPointOver

/-- The scheme-theoretic form of the definition: a variety over `k` is a `k`-scheme of finite type
(locally of finite type and quasi-compact) that is geometrically reduced and separated. -/
theorem isAlgebraicVariety_iff {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    IsAlgebraicVariety f ↔
      LocallyOfFiniteType f ∧ QuasiCompact f ∧ GeometricallyReduced f ∧ IsSeparated f :=
  ⟨fun h => ⟨h.toLocallyOfFiniteType, h.toQuasiCompact, h.toGeometricallyReduced, h.toIsSeparated⟩,
    fun ⟨h1, h2, h3, h4⟩ => { toLocallyOfFiniteType := h1, toQuasiCompact := h2,
                               toGeometricallyReduced := h3, toIsSeparated := h4 }⟩

/-- Affine varieties: `Spec A` is a variety over `k` exactly when `A` is an affine `k`-algebra, a
finitely generated `k`-algebra such that `kᵃˡ ⊗ A` is reduced for the algebraic closure `kᵃˡ` of
`k`. -/
theorem isAlgebraicVariety_spec_iff {k : Type u} [Field k] (A : Type u) [CommRing A]
    [Algebra k A] :
    IsAlgebraicVariety (Spec.map (CommRingCat.ofHom (algebraMap k A))) ↔
      Algebra.FiniteType k A ∧ _root_.IsReduced (AlgebraicClosure k ⊗[k] A) := by
  rw [← Algebra.isGeometricallyReduced_field_iff]
  constructor
  · intro h
    exact ⟨(locallyOfFiniteType_Spec_map_iff A).mp h.toLocallyOfFiniteType,
      (Algebra.isGeometricallyReduced_field_iff k A).mpr
        ((geometricallyReduced_Spec_map_iff A).mp h.toGeometricallyReduced (AlgebraicClosure k))⟩
  · rintro ⟨h1, h2⟩
    exact { toLocallyOfFiniteType := (locallyOfFiniteType_Spec_map_iff A).mpr h1
            toQuasiCompact := inferInstance
            toGeometricallyReduced := (geometricallyReduced_Spec_map_iff A).mpr
              fun K _ _ => isReduced_tensorProduct_of_isGeometricallyReduced A K
            toIsSeparated := inferInstance }

/-- The point `Spec k` is a variety over `k`. -/
theorem isAlgebraicVariety_point (k : Type u) [Field k] :
    IsAlgebraicVariety (𝟙 (Spec (.of k))) := by
  have : GeometricallyReduced (𝟙 (Spec (.of k))) := ⟨fun K _ y Z fst snd h ↦ by
    have := h.isIso_snd_of_isIso
    exact isReduced_of_isOpenImmersion snd⟩
  have : IsPrevariety (𝟙 (Spec (.of k))) := by constructor
  constructor

/-- The affine line `𝔸¹_k` is a variety over `k`. -/
theorem isAlgebraicVariety_affineLine (k : Type u) [Field k] :
    IsAlgebraicVariety (𝔸(PUnit.{u+1}; Spec (.of k)) ↘ Spec (.of k)) where
  toLocallyOfFiniteType := inferInstance
  toQuasiCompact := inferInstance
  toGeometricallyReduced := inferInstance
  toIsSeparated := inferInstance

/-- Two points `Spec (k × k)` form a variety over `k` that is not connected. -/
theorem isAlgebraicVariety_twoPoints (k : Type u) [Field k] :
    IsAlgebraicVariety (Spec.map (CommRingCat.ofHom (algebraMap k (k × k)))) ∧
      ¬ ConnectedSpace (Spec (CommRingCat.of (k × k))) := by
  constructor
  · exact { toLocallyOfFiniteType := (locallyOfFiniteType_Spec_map_iff _).mpr inferInstance
            toQuasiCompact := inferInstance
            toGeometricallyReduced := (geometricallyReduced_Spec_map_iff _).mpr
              fun K _ _ => isReduced_tensorProduct_prod K
            toIsSeparated := inferInstance }
  · intro h
    have hc : IsClopen (PrimeSpectrum.basicOpen ((1, 0) : k × k) : Set (PrimeSpectrum (k × k))) :=
      PrimeSpectrum.isClopen_basicOpen_of_mul_add (1, 0) (0, 1) (by simp) (by simp)
    let P : PrimeSpectrum (k × k) := ⟨RingHom.ker (RingHom.fst k k), RingHom.ker_isPrime _⟩
    let Q : PrimeSpectrum (k × k) := ⟨RingHom.ker (RingHom.snd k k), RingHom.ker_isPrime _⟩
    have hP : P ∈ (PrimeSpectrum.basicOpen ((1, 0) : k × k) : Set (PrimeSpectrum (k × k))) := by
      simp [P, RingHom.mem_ker]
    have hQ : Q ∉ (PrimeSpectrum.basicOpen ((1, 0) : k × k) : Set (PrimeSpectrum (k × k))) := by
      simp [Q, RingHom.mem_ker]
    have hpre : PreconnectedSpace (PrimeSpectrum (k × k)) := h.toPreconnectedSpace
    rcases isClopen_iff.mp hc with h0 | h1
    · rw [h0] at hP
      exact hP
    · rw [h1] at hQ
      exact hQ trivial

/-- The plane without the origin is a variety over `k` that is not affine. -/
theorem isAlgebraicVariety_planeMinusOrigin (k : Type u) [Field k] :
    IsAlgebraicVariety ((PlaneMinusOrigin.punctured k).ι ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 2) k)))) ∧
      ¬ IsAffine (PlaneMinusOrigin.punctured k : Scheme) := by
  refine ⟨?_, PlaneMinusOrigin.not_isAffine_punctured k⟩
  have : GeometricallyReduced
      (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 2) k)))) :=
    (geometricallyReduced_Spec_map_iff _).mpr
      fun K _ _ => isReduced_tensorProduct_mvPolynomial _ K
  have : LocallyOfFiniteType
      (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 2) k)))) :=
    (locallyOfFiniteType_Spec_map_iff _).mpr inferInstance
  have : CompactSpace (PlaneMinusOrigin.punctured k : Scheme) :=
    isCompact_iff_compactSpace.mp
      ((PrimeSpectrum.isCompact_basicOpen _).union (PrimeSpectrum.isCompact_basicOpen _))
  exact { toLocallyOfFiniteType := inferInstance
          toQuasiCompact := (quasiCompact_iff_compactSpace _).mpr this
          toGeometricallyReduced := geometricallyReduced_comp_of_isOpenImmersion _ _
          toIsSeparated := inferInstance }

open NT.Witnesses.AlgebraicGeometry.Curve.Basic in
/-- The projective line `ℙ¹ = Proj k[X₀, X₁]` is a variety over `k`, and a complete one: its
structure morphism is proper. -/
theorem isAlgebraicVariety_projectiveLine (k : Type u) [Field k] :
    IsAlgebraicVariety (projectiveLineHom k) ∧ IsProper (projectiveLineHom k) :=
  ⟨{ }, inferInstance⟩

/-- The fat point `Spec ℚ[ε]` is of finite type and separated over `ℚ` but not reduced, so it is no
variety. -/
theorem not_isAlgebraicVariety_fatPoint : ¬ IsAlgebraicVariety (fatPoint ↘ Spec (.of ℚ)) :=
  RationalMapNonReducedSource.not_isAlgebraicVariety_fatPoint

/-- The fat point is an algebraic scheme over `ℚ` (of finite type): what it lacks to be a variety
is reducedness alone. -/
theorem isAlgebraicScheme_fatPoint : IsAlgebraicScheme (fatPoint ↘ Spec (.of ℚ)) := by
  have hfin : Module.Finite ℚ (DualNumber ℚ) := inferInstanceAs (Module.Finite ℚ (ℚ × ℚ))
  have hft : LocallyOfFiniteType (fatPoint ↘ Spec (.of ℚ)) := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℚ (DualNumber ℚ))))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.FiniteType.of_finite (RingHom.finite_algebraMap.2 hfin)
  have hqc : QuasiCompact (fatPoint ↘ Spec (.of ℚ)) := by
    change QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap ℚ (DualNumber ℚ))))
    infer_instance
  exact { toLocallyOfFiniteType := hft, toQuasiCompact := hqc }

open Polynomial in
/-- Geometrically reduced asks more than reduced. Over `𝔽₂(t)` the ring `𝔽₂(t)[T]/(T² - t)` is a
field, finite over `𝔽₂(t)`: its spectrum is a reduced, separated scheme of finite type. It is not
a variety, because a square root of `t` in the algebraic closure gives a nonzero nilpotent. -/
theorem isField_and_not_isAlgebraicVariety_sqrt :
    IsField (AdjoinRoot (X ^ 2 - C RatFunc.X : (RatFunc (ZMod 2))[X])) ∧
      ¬ IsAlgebraicVariety (Spec.map (CommRingCat.ofHom (algebraMap (RatFunc (ZMod 2))
        (AdjoinRoot (X ^ 2 - C RatFunc.X : (RatFunc (ZMod 2))[X]))))) := by
  have : Fact (Irreducible (X ^ 2 - C RatFunc.X : (RatFunc (ZMod 2))[X])) :=
    ⟨irreducible_X_sq_sub_C_X (ZMod 2)⟩
  refine ⟨Field.toIsField _, fun h => ?_⟩
  exact not_isReduced_tensorProduct_adjoinRoot 2 RatFunc.X (AlgebraicClosure (RatFunc (ZMod 2)))
    ((isAlgebraicVariety_spec_iff _).mp h).2

open DoubledLine in
/-- Separatedness is part of the definition. The affine line with a doubled origin, two copies of
the affine line glued along the complement of the origin, is a prevariety over `k`: two affine
lines cover it. It is not separated, so it is not a variety. -/
theorem isPrevariety_and_not_isAlgebraicVariety_doubledLine (k : Type u) [Field k] :
    IsPrevariety (toSpec k) ∧ ¬ IsSeparated (toSpec k) ∧ ¬ IsAlgebraicVariety (toSpec k) :=
  ⟨{ toLocallyOfFiniteType := locallyOfFiniteType_toSpec k
     toQuasiCompact := (quasiCompact_iff_compactSpace _).mpr (compactSpace_doubledLine k)
     toGeometricallyReduced := geometricallyReduced_toSpec k },
    not_isSeparated_toSpec k, fun h => not_isSeparated_toSpec k h.toIsSeparated⟩

open DoubledLine in
/-- The doubled origin: the two charts of the line with a doubled origin are open immersions of
the affine line that agree away from the origin and send the origin to two different points. -/
theorem chart_doubledLine (k : Type u) [Field k] :
    (punctured k).ι ≫ chart k true = (punctured k).ι ≫ chart k false ∧
      chart k true (origin k) ≠ chart k false (origin k) :=
  ⟨punctured_ι_chart k, chart_origin_ne k⟩

/-- A variety is a finite union of affine varieties: the disjoint union of countably many points
is not a variety. -/
theorem not_isAlgebraicVariety_countablePoints (k : Type u) [Field k] :
    ¬ IsAlgebraicVariety (Sigma.desc fun _ : ULift.{u} ℕ => 𝟙 (Spec (CommRingCat.of k))) :=
  fun h => not_compactSpace_sigma_Spec k ((quasiCompact_iff_compactSpace _).mp h.toQuasiCompact)

/-- A variety is an algebraic scheme. -/
theorem isAlgebraicScheme_of_isAlgebraicVariety {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsAlgebraicVariety f] : IsAlgebraicScheme f where

/-- A variety is a reduced scheme. -/
theorem isReduced {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k))
    [IsAlgebraicVariety f] : IsReduced X :=
  isReduced_of_isAlgebraicVariety f

/-- The underlying space of a variety is quasi-compact: finitely many affine opens cover it. -/
theorem compactSpace {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [IsAlgebraicVariety f] : CompactSpace X :=
  (quasiCompact_iff_compactSpace f).1 inferInstance

/-- The closed points of a variety carry its topology: restriction to the closed points is a
bijection on open sets. This is the passage from the scheme to the ringed space of the source,
whose points are the closed points. -/
theorem bijective_opens_closedPoints {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsAlgebraicVariety f] :
    Function.Bijective (fun U : X.Opens ↦ (⟨Subtype.val ⁻¹' (U : Set X),
      U.isOpen.preimage continuous_subtype_val⟩ : TopologicalSpace.Opens (closedPoints X))) :=
  VarietyRationalMapFurtherChecks2.bijective_opens_closedPoints f

/-- The separation axiom at work: two partial maps between varieties are equivalent exactly when
they agree on the intersection of their domains. -/
theorem partialMap_equiv_iff {k : Type} [Field k] {X Y : Scheme.{0}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [IsAlgebraicVariety (X ↘ Spec (.of k))]
    [IsAlgebraicVariety (Y ↘ Spec (.of k))] {φ ψ : X.PartialMap Y} [φ.IsOver (Spec (.of k))]
    [ψ.IsOver (Spec (.of k))] :
    φ.equiv ψ ↔
      (φ.restrict _ (φ.2.inter_of_isOpen_left ψ.2 φ.domain.2) inf_le_left).hom =
      (ψ.restrict _ (φ.2.inter_of_isOpen_left ψ.2 φ.domain.2) inf_le_right).hom :=
  partialMap_equiv_iff_of_isAlgebraicVariety (k := k)

end AlgebraicGeometry.VarietyRationalMapSanity
