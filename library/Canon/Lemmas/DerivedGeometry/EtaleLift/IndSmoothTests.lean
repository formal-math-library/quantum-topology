import Canon.Lemmas.DerivedGeometry.EtaleLift.ExactTests
import Canon.Lemmas.DerivedGeometry.EtaleLift.LinearComplexMap
import Canon.Lemmas.DerivedGeometry.EtaleLift.ResolutionUnion
import Canon.Lemmas.DerivedGeometry.ReducedPoints.KoszulDiscrete
import Canon.Lemmas.GeometricCanonicalBasis.CurveModel.SpreadingOut
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.OriginCoordinates.SmoothIndecomposables
import Mathlib.RingTheory.Smooth.Field

/-!
# Tests of directed unions of smooth algebras

The tests of the resolution of an algebra `C` over a field `k` of characteristic zero are null, if
`C` is formally smooth and the union of its smooth subalgebras.  These algebras need not be of
finite type: an example is a smooth algebra over an algebraic extension of `k`.

## Main results

* `DerivedGeometry.nullTests_resolution_of_union`
* `DerivedGeometry.exists_smooth_subalgebra_of_isAlgebraic`
* `DerivedGeometry.nullTests_resolution_of_isAlgebraic`
-/

universe u

open CategoryTheory CommDGAlgCat

noncomputable section

namespace DerivedGeometry

open CellExtension

attribute [local instance] CellExtension.order

variable {k : Type u} [Field k] [Algebra ℚ k] {C : Type u} [CommRing C] [Algebra k C]

/-- `H₀` of the resolution of a formally smooth algebra is formally smooth. -/
theorem formallySmooth_mapZeroHomology_resolution_incl [Algebra.FormallySmooth k C] :
    (mapZeroHomology
      (Factorization.extension (fromGround (ofAlgebra k C))).incl).toRingHom.FormallySmooth := by
  let eG := RingEquiv.ofBijective (algebraMap k (groundAlgebra k).zeroHomology)
    bijective_algebraMap_zeroHomology_groundAlgebra
  let eR := (AlgEquiv.ofBijective (zeroHomologyProj (k := k) C)
    (bijective_zeroHomologyProj C)).symm.toRingEquiv
  have e : (mapZeroHomology (Factorization.extension (fromGround (ofAlgebra k C))).incl).toRingHom =
      eR.toRingHom.comp ((algebraMap k C).comp eG.symm.toRingHom) := by
    refine RingHom.ext fun t => ?_
    obtain ⟨c, rfl⟩ := eG.surjective t
    refine ((mapZeroHomology _).commutes c).trans ?_
    show _ = eR (algebraMap k C (eG.symm (eG c)))
    rw [eG.symm_apply_apply]
    exact ((AlgEquiv.ofBijective (zeroHomologyProj (k := k) C)
      (bijective_zeroHomologyProj C)).symm.commutes c).symm
  rw [e]
  exact ((RingHom.FormallySmooth.of_bijective (f := eG.symm.toRingHom) eG.symm.bijective).comp
    (RingHom.formallySmooth_algebraMap.2 inferInstance)).comp
      (RingHom.FormallySmooth.of_bijective (f := eR.toRingHom) eR.bijective)

/-- The projection of `H₀` of the resolution is natural. -/
theorem zeroHomologyProj_mapZeroHomology {A : Type u} [CommRing A] [Algebra k A] (g : A →ₐ[k] C)
    (t : (semifreeResolution (ofAlgebra k A)).zeroHomology) :
    zeroHomologyProj C (mapZeroHomology (resolutionMap (ofAlgebraMap g)) t) =
      g (zeroHomologyProj A t) := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective t
  exact congrArg (fun F : semifreeResolution (ofAlgebra k A) ⟶ ofAlgebra k C =>
    F.hom.toAlgHom z.1) (resolutionMap_proj (ofAlgebraMap g))

omit [Algebra ℚ k] in
theorem mapZeroHomology_classZero {A B : CommDGAlgCat.{u} k} (GA : FreeGenerators A)
    (GB : FreeGenerators B) (F : A ⟶ B) (x : A.obj.carrier) :
    mapZeroHomology F (GA.classZero x) = GB.classZero (F.hom.toAlgHom x) :=
  congrArg B.toZeroHomology (Subtype.ext (map_decompose F x 0))

/-- The smooth subalgebras of an algebra. -/
abbrev SmoothSubalgebra (k C : Type u) [Field k] [CommRing C] [Algebra k C] : Type u :=
  {A : Subalgebra k C // Algebra.Smooth k A}

omit [Algebra ℚ k] in
/-- The square of a subalgebra. -/
theorem subalgebraSquare (A : Subalgebra k C) :
    𝟙 (groundAlgebra k) ≫ fromGround (ofAlgebra k C) =
      fromGround (ofAlgebra k A) ≫ ofAlgebraMap A.val :=
  groundAlgebra_hom_ext _ _

section Union

variable (hC : ∀ S : Finset C, ∃ A : Subalgebra k C, (S : Set C) ⊆ A ∧ Algebra.Smooth k A)
include hC

omit [Algebra ℚ k] in
theorem exists_smoothSubalgebra_ge (A₁ A₂ : SmoothSubalgebra k C) :
    ∃ A : SmoothSubalgebra k C, A₁.1 ≤ A.1 ∧ A₂.1 ≤ A.1 := by
  classical
  have h : ∀ A : SmoothSubalgebra k C, A.1.FG := fun A =>
    have := A.2
    A.1.fg_iff_finiteType.2 inferInstance
  obtain ⟨S₁, h₁⟩ := h A₁
  obtain ⟨S₂, h₂⟩ := h A₂
  obtain ⟨A, hA, hs⟩ := hC (S₁ ∪ S₂)
  rw [Finset.coe_union, Set.union_subset_iff] at hA
  exact ⟨⟨A, hs⟩, h₁ ▸ Algebra.adjoin_le hA.1, h₂ ▸ Algebra.adjoin_le hA.2⟩

/-- A cell of the resolution comes from a smooth subalgebra. -/
theorem exists_smoothSubalgebra_mapIndex
    (p : (Factorization.extension (fromGround (ofAlgebra k C))).Index) :
    ∃ A : SmoothSubalgebra k C, p ∈ Set.range (Factorization.mapIndex (subalgebraSquare A.1)) := by
  obtain ⟨A₀, -, h₀⟩ := hC ∅
  have : Nonempty (SmoothSubalgebra k C) := ⟨⟨A₀, h₀⟩⟩
  refine Factorization.exists_mapIndex_eq (D := fun A : SmoothSubalgebra k C => ofAlgebra k A.1)
    (fun A => subalgebraSquare A.1) (fun A => Subtype.val_injective) (fun A₁ A₂ => ?_)
    (fun m c hc => ?_) p
  · obtain ⟨A, h₁, h₂⟩ := exists_smoothSubalgebra_ge hC A₁ A₂
    exact ⟨A, ofAlgebraMap (Subalgebra.inclusion h₁), ofAlgebraMap (Subalgebra.inclusion h₂),
      groundAlgebra_hom_ext _ _, groundAlgebra_hom_ext _ _, rfl, rfl⟩
  · obtain ⟨A, hA, hs⟩ := hC {c}
    refine ⟨⟨A, hs⟩, ⟨c, hA (by simp)⟩, ?_, rfl⟩
    by_cases hm : (m : ℤ) = 0
    · rw [hm]
      exact mem_degreeZeroDeg_zero _
    · obtain rfl := eq_zero_of_mem_degreeZeroDeg hm hc
      exact zero_mem ((ofAlgebra k A).obj.deg m)

/-- An element of the linear complex comes from a smooth subalgebra. -/
theorem exists_smoothSubalgebra_cellsMap
    (x : (Factorization.extension (fromGround (ofAlgebra k C))).Index →₀
      (semifreeResolution (ofAlgebra k C)).zeroHomology) :
    ∃ (A : SmoothSubalgebra k C) (y : _), cellsMap (Factorization.mapIndex (subalgebraSquare A.1))
      (mapZeroHomology (resolutionMap (ofAlgebraMap A.1.val))).toRingHom y = x := by
  classical
  have : IsDirected (SmoothSubalgebra k C) (· ≤ ·) := ⟨exists_smoothSubalgebra_ge hC⟩
  obtain ⟨A₀, -, h₀⟩ := hC ∅
  have : Nonempty (SmoothSubalgebra k C) := ⟨⟨A₀, h₀⟩⟩
  choose A₁ h₁ using exists_smoothSubalgebra_mapIndex hC
  choose A₂ h₂ h₂' using fun c : C => hC {c}
  obtain ⟨M, hM⟩ := (x.support.image A₁ ∪
    x.support.image fun i => ⟨A₂ (zeroHomologyProj C (x i)), h₂' _⟩).exists_le
  refine ⟨M, exists_cellsMap_eq fun i hi => ⟨?_, ?_⟩⟩
  · have hle := hM _ (Finset.mem_union_left _ (Finset.mem_image_of_mem A₁ hi))
    exact Factorization.range_mapIndex_le (D := fun A : SmoothSubalgebra k C => ofAlgebra k A.1)
      (fun A => subalgebraSquare A.1) (fun A => Subtype.val_injective)
      (ofAlgebraMap (Subalgebra.inclusion hle)) (groundAlgebra_hom_ext _ _) rfl (h₁ i)
  · have hle := hM _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
    obtain ⟨t, ht⟩ := (bijective_zeroHomologyProj (k := k) M.1).2
      ⟨zeroHomologyProj C (x i), hle (h₂ _ (by simp))⟩
    refine ⟨t, (bijective_zeroHomologyProj (k := k) C).1 ?_⟩
    exact (zeroHomologyProj_mapZeroHomology M.1.val t).trans (congrArg _ ht)

/-- **The linear complex of the resolution of a union of smooth algebras is exact.** -/
theorem mem_range_differentialD_of_union
    (GA : FreeGenerators (Factorization.extension (fromGround (ofAlgebra k C))).total) (m : ℕ)
    {x : (Factorization.extension (fromGround (ofAlgebra k C))).Index →₀
      (semifreeResolution (ofAlgebra k C)).zeroHomology}
    (hx : degreeProj _ _ ((m : ℤ) + 1) x = x)
    (hdx : differentialD _ GA.classZero (fun _ => GA.classZero_of_ne) x = 0) :
    x ∈ LinearMap.range (differentialD _ GA.classZero fun _ => GA.classZero_of_ne) := by
  obtain ⟨A, y, rfl⟩ := exists_smoothSubalgebra_cellsMap hC x
  have := A.2
  obtain ⟨GB⟩ : Nonempty (FreeGenerators (Factorization.extension
      (fromGround (ofAlgebra k A.1))).total) :=
    FreeGenerators.nonempty_of_isSemifree (isSemifree_semifreeResolution (ofAlgebra k A.1))
  let F := resolutionMap (ofAlgebraMap A.1.val)
  have hF : (Factorization.extension (fromGround (ofAlgebra k A.1))).incl ≫ F = 𝟙 _ ≫ _ :=
    Factorization.incl_map _ _ _ _ _
  have hχ : Function.Injective (mapZeroHomology F).toRingHom :=
    Function.Injective.of_comp (f := zeroHomologyProj C) (by
      have e : zeroHomologyProj C ∘ (mapZeroHomology F).toRingHom = A.1.val ∘ zeroHomologyProj A.1 :=
        funext (zeroHomologyProj_mapZeroHomology A.1.val)
      rw [e]
      exact Subtype.val_injective.comp (bijective_zeroHomologyProj A.1).1)
  exact cellsMap_mem_range_differentialD (fun _ => GB.classZero_of_ne)
    (fun _ => GA.classZero_of_ne) hF (Factorization.map_gen_eq (subalgebraSquare A.1))
    (mapZeroHomology_classZero GB GA F)
    (Factorization.injective_mapIndex (subalgebraSquare A.1) Subtype.val_injective) hχ
    (fun _ => rfl) (fun y hy hdy => mem_range_differentialD _ GB.classZero
      (fun _ => GB.classZero_of_ne) GB.classZero_d {1} Ideal.span_singleton_one
      (fun _ _ N _ _ _ _ _ => nullTests_of_isFlatMap_of_smooth GB (isSemifree_groundAlgebra k)
        (isFlatMap_resolution_incl A.1) (smooth_mapZeroHomology_resolution_incl A.1)
        (j := m + 1) (Nat.le_add_left 1 m) N) hy hdy) hx hdx

/-- **The tests of positive degree of a formally smooth union of smooth algebras are null.** -/
theorem nullTests_resolution_of_union [Algebra.FormallySmooth k C]
    (GA : FreeGenerators (Factorization.extension (fromGround (ofAlgebra k C))).total) {j : ℕ}
    (hj : 1 ≤ j) :
    NullTests (Factorization.extension (fromGround (ofAlgebra k C))).incl GA.classZero j :=
  nullTests_of_exact _ GA.classZero (fun _ => GA.classZero_of_ne) GA.classZero_d
    (projective_cokernel GA groundAlgebra_deg_eq_zero formallySmooth_mapZeroHomology_resolution_incl)
    (fun m _ => mem_range_differentialD_of_union hC GA m) hj

end Union

section Algebraic

variable (K : Type u) [Field K] [Algebra k K] [Algebra.IsAlgebraic k K] [Algebra K C]
  [IsScalarTower k K C] [Algebra.Smooth K C]
include K

open ComparisonTheorems.GeometricCanonicalBasis Filter in
/-- **Smooth algebras over an algebraic extension** of a field of characteristic zero are unions of
smooth algebras over the field. -/
theorem exists_smooth_subalgebra_of_isAlgebraic (S : Finset C) :
    ∃ A : Subalgebra k C, (S : Set C) ⊆ A ∧ Algebra.Smooth k A := by
  have := algebraRat.charZero k
  obtain ⟨T, hT, h⟩ := exists_smooth_adjoin k (K := K) (B := C)
  obtain ⟨U, hU⟩ := (mem_iInf_finite _).1 (h.and ((eventually_all_finset S).2 fun c _ =>
    eventually_mem_adjoin k (hT ▸ Algebra.mem_top : c ∈ Algebra.adjoin K (T : Set C))))
  rw [iInf_principal_finset, mem_principal] at hU
  let L := Algebra.adjoin k (U : Set K)
  obtain ⟨hs, hS⟩ := @hU L (Set.mem_iInter₂.2 fun _ hx => Algebra.subset_adjoin hx)
  have hL : Algebra.FiniteType k L := L.fg_iff_finiteType.1 ⟨U, rfl⟩
  have : Algebra.Smooth k L :=
    let _ : Field L := (Subalgebra.isField_of_algebraic L).toField
    ⟨Algebra.FormallySmooth.of_perfectField, Algebra.FinitePresentation.of_finiteType.1 hL⟩
  exact ⟨(Algebra.adjoin L (T : Set C)).restrictScalars k, hS,
    Algebra.Smooth.comp k L (Algebra.adjoin L (T : Set C))⟩

/-- **The tests of positive degree of a smooth algebra over an algebraic extension** are null over
the smaller field. -/
theorem nullTests_resolution_of_isAlgebraic
    (GA : FreeGenerators (Factorization.extension (fromGround (ofAlgebra k C))).total) {j : ℕ}
    (hj : 1 ≤ j) :
    NullTests (Factorization.extension (fromGround (ofAlgebra k C))).incl GA.classZero j := by
  have := algebraRat.charZero k
  have := Algebra.FormallyEtale.of_isSeparable k K
  have := Algebra.FormallySmooth.comp k K C
  exact nullTests_resolution_of_union (exists_smooth_subalgebra_of_isAlgebraic K) GA hj

end Algebraic

end DerivedGeometry

end
