import Canon.AlgebraicTopology.Manifold.Boundary

open CategoryTheory Opposite Simplicial

namespace CategoryTheory.SemiSimplicialObject.BoundaryWideningFundamentalCycle

/-- The constant semi-simplicial set on a point: one simplex in each dimension, all faces equal;
in dimension `1` the one-vertex circle. -/
abbrev pointComplex : SemiSimplicialObject Type := (Functor.const _).obj PUnit

/-- Over every commutative ring `R`, the edge of the one-vertex circle is a fundamental cycle in
dimension `1`: its coefficient `1` is a unit and its boundary is `v - v = 0`. -/
theorem isFundamentalCycle_pointComplex_one (R : Type) [CommRing R] :
    IsFundamentalCycle R pointComplex 1 (Finsupp.single PUnit.unit 1) := by
  refine ⟨fun σ => ?_, ?_⟩
  · change IsUnit ((Finsupp.single PUnit.unit (1 : R)) PUnit.unit)
    simp
  · change (boundaryMap R pointComplex 0).hom _ = 0
    have hδ : ∀ j : Fin 2, pointComplex.δ j = pointComplex.map
        (SemiSimplexCategory.homEquiv.symm j.succAboveOrderEmb : ⦋0⦌ₛ ⟶ ⦋0 + 1⦌ₛ).op := by
      intro j
      unfold δ
      congr 2
    have happ : ∀ c : pointComplex.obj (op ⦋0 + 1⦌ₛ) →₀ R,
        (boundaryMap R pointComplex 0).hom c = ∑ j : Fin 2, (-1 : R) ^ (j : ℕ) •
          Finsupp.mapDomain (pointComplex.map (SemiSimplexCategory.homEquiv.symm
            j.succAboveOrderEmb : ⦋0⦌ₛ ⟶ ⦋0 + 1⦌ₛ).op :
              pointComplex.obj (op ⦋0 + 1⦌ₛ) → pointComplex.obj (op ⦋0⦌ₛ)) c := by
      intro c
      simp only [boundaryMap, chainComplex, alternatingFaceMapComplex, ChainComplex.of_d,
        ModuleCat.hom_sum, ModuleCat.hom_zsmul]
      erw [LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      erw [LinearMap.smul_apply]
      rw [← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one, ← hδ]
      rfl
    rw [happ]
    simp [Fin.sum_univ_two]
    rfl

/-- The ring `ℤ/3` is ring-isomorphic neither to `ℤ` (it is finite) nor to `ℤ/2` (it has three
elements). -/
theorem zmod_three_not_int_not_zmod_two :
    ¬ Nonempty (ZMod 3 ≃+* ℤ) ∧ ¬ Nonempty (ZMod 3 ≃+* ZMod 2) := by
  refine ⟨fun ⟨e⟩ => ?_, fun ⟨e⟩ => ?_⟩
  · have : Finite ℤ := Finite.of_equiv (ZMod 3) e.toEquiv
    exact not_finite ℤ
  · have h := Fintype.card_congr e.toEquiv
    rw [ZMod.card, ZMod.card] at h
    omega

/-- The witness and the failed hypothesis at the same instance: over `ℤ/3` the edge of the
one-vertex circle is a fundamental cycle, and `ℤ/3` is neither `ℤ` nor `ℤ/2`. -/
theorem widening_witness :
    IsFundamentalCycle (ZMod 3) pointComplex 1 (Finsupp.single PUnit.unit 1) ∧
      ¬ Nonempty (ZMod 3 ≃+* ℤ) ∧ ¬ Nonempty (ZMod 3 ≃+* ZMod 2) :=
  ⟨isFundamentalCycle_pointComplex_one (ZMod 3), zmod_three_not_int_not_zmod_two⟩

/-- Over `ℤ` the edge of `pointComplex` in dimension `1` is a fundamental cycle; `pointComplex` is
not the Δ-complex of a closed `1`-manifold, so this is not Hatcher's case itself. -/
theorem isFundamentalCycle_pointComplex_one_int :
    IsFundamentalCycle ℤ pointComplex 1 (Finsupp.single PUnit.unit 1) :=
  isFundamentalCycle_pointComplex_one ℤ

end CategoryTheory.SemiSimplicialObject.BoundaryWideningFundamentalCycle
