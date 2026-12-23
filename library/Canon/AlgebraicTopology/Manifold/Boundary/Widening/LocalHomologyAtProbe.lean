import Canon.AlgebraicTopology.Manifold.Boundary

open CategoryTheory Limits Opposite Simplicial

universe u

namespace TopCat.BoundaryWideningLocalHomology

/-- The local homology of any space `X` at any point `x`, in degree `-1` and with coefficients in
any commutative ring `R`, is the zero module: the normalized singular chains of `X` vanish in
negative degrees, and so do their quotients. -/
theorem isZero_localHomologyAt_neg_one (R : Type u) [CommRing R] (X : TopCat.{u}) (x : X) :
    IsZero (localHomologyAt R X x (-1)) := by
  have h0 : IsZero (((normalizedSingularChainFunctor R).obj X).X (-1)) :=
    HomologicalComplex.isZero_extend_X _ _ _ fun i h => by
      change (i : ℤ) = -1 at h
      omega
  have he : Epi ((cokernel.π ((normalizedSingularChainFunctor R).map
      (pair X ({x} : Set X)ᶜ).hom)).f (-1)) :=
    (HomologicalComplex.eval _ _ (-1)).map_epi _
  exact ShortComplex.isZero_homology_of_isZero_X₂ _ (@IsZero.of_epi _ _ _ _ _ _ he h0)

/-- The degree `-1` at which `isZero_localHomologyAt_neg_one` evaluates the groups lies outside
Hatcher's range `n ≥ 0`. -/
theorem not_zero_le_neg_one : ¬ (0 : ℤ) ≤ -1 := by
  omega

/-- Witness at the point `ℝ⁰` over `ℤ`: the group `H_{-1}(ℝ⁰, ℝ⁰ - 0; ℤ)` is defined and is zero,
while its degree `-1` is not `≥ 0`. -/
theorem widening_witness :
    IsZero (localHomologyAt ℤ (TopCat.of (EuclideanSpace ℝ (Fin 0))) 0 (-1)) ∧
      ¬ (0 : ℤ) ≤ -1 :=
  ⟨isZero_localHomologyAt_neg_one ℤ _ _, not_zero_le_neg_one⟩

/-- The local homology of the one-point space at its point, in degree `0` and with coefficients
in any commutative ring `R`, is `R`: the point has one nondegenerate singular simplex, in
dimension `0`, and its complement is empty. -/
theorem nonempty_localHomologyAt_point_zero_iso (R : Type) [CommRing R] :
    Nonempty (localHomologyAt R (TopCat.of PUnit.{1}) PUnit.unit ((0 : ℕ) : ℤ) ≅
      ModuleCat.of R R) := by
  have hdim : (toSSet.obj (TopCat.of PUnit.{1})).HasDimensionLT 1 :=
    { degenerate_eq_top := fun n hn => by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        refine Set.eq_univ_of_forall fun x => ?_
        have hs : Subsingleton ((toSSet.obj (TopCat.of PUnit.{1})) _⦋m + 1⦌) :=
          ⟨fun a b => (toSSetObjEquiv _ _).injective (ContinuousMap.ext fun _ => rfl)⟩
        let y := (toSSetObjEquiv (TopCat.of PUnit.{1}) (op ⦋m⦌)).symm
          (ContinuousMap.const _ PUnit.unit)
        rw [Subsingleton.elim x ((toSSet.obj (TopCat.of PUnit.{1})).σ 0 y)]
        exact (toSSet.obj (TopCat.of PUnit.{1})).σ_mem_degenerate 0 y }
  have hE : IsEmpty (TopCat.of ({PUnit.unit}ᶜ : Set (TopCat.of PUnit.{1}))) :=
    ⟨fun y => y.2 (Subsingleton.elim _ _)⟩
  have hE0 : (toSSet.obj (TopCat.of ({PUnit.unit}ᶜ : Set (TopCat.of PUnit.{1})))).HasDimensionLT
      0 :=
    { degenerate_eq_top := fun _ _ => Set.eq_univ_of_forall fun x =>
        isEmptyElim ((toSSetObjEquiv _ _ x) (Classical.arbitrary _)) }
  have hchains : ∀ k : ℤ, IsZero ((normalizedSingularChains R
      (TopCat.of ({PUnit.unit}ᶜ : Set (TopCat.of PUnit.{1})))).X k) := by
    intro k
    rcases k with n | n
    · exact ((toSSet.obj _).isZero_normalizedChainComplex_X_of_hasDimensionLT
        (ModuleCat.of R R) n 0).of_iso (((toSSet.obj _).normalizedChainComplex _).extendXIso
          ComplexShape.embeddingDownNatToInt (i := n) rfl)
    · exact HomologicalComplex.isZero_extend_X _ _ _ fun i h => by
        change Int.ofNat i = Int.negSucc n at h; cases h
  have hU : Unique ((toSSet.obj (TopCat.of PUnit.{1})).nonDegenerate 0) :=
    { default := ⟨(toSSetObjEquiv (TopCat.of PUnit.{1}) (op ⦋0⦌)).symm
          (ContinuousMap.const _ PUnit.unit), by rw [SSet.nondegenerate_zero]; trivial⟩
      uniq := fun a => Subtype.ext ((toSSetObjEquiv _ _).injective
        (ContinuousMap.ext fun _ => rfl)) }
  have hf : (normalizedSingularChainFunctor R).map
      (pair (TopCat.of PUnit.{1}) {PUnit.unit}ᶜ).hom = 0 :=
    HomologicalComplex.hom_ext _ _ fun k => (hchains k).eq_of_src _ _
  have := cokernel.π_of_zero hf
  have h1 : IsZero ((normalizedSingularChains R (TopCat.of PUnit.{1})).X 1) :=
    ((toSSet.obj (TopCat.of PUnit.{1})).isZero_normalizedChainComplex_X_of_hasDimensionLT
      (ModuleCat.of R R) 1 1).of_iso
        (((toSSet.obj (TopCat.of PUnit.{1})).normalizedChainComplex _).extendXIso
          ComplexShape.embeddingDownNatToInt (i := 1) rfl)
  have hm : IsZero ((normalizedSingularChains R (TopCat.of PUnit.{1})).X (-1)) :=
    HomologicalComplex.isZero_extend_X _ _ _ fun i h => by
      change Int.ofNat i = Int.negSucc 0 at h; cases h
  exact ⟨((HomologicalComplex.homologyFunctor _ _ ((0 : ℕ) : ℤ)).mapIso
    (asIso (cokernel.π
      ((normalizedSingularChainFunctor R).map
        (pair (TopCat.of PUnit.{1}) {PUnit.unit}ᶜ).hom)))).symm ≪≫
    ((normalizedSingularChains R (TopCat.of PUnit.{1})).isoHomologyπ 1 _ (by
      simp only [CharP.cast_eq_zero, ChainComplex.prev, zero_add])
      (h1.eq_of_src _ _)).symm ≪≫
    (normalizedSingularChains R (TopCat.of PUnit.{1})).iCyclesIso _ (-1) (by
      simp only [CharP.cast_eq_zero, ChainComplex.next, zero_sub, Int.reduceNeg])
      (hm.eq_of_tgt _ _) ≪≫
    ((toSSet.obj (TopCat.of PUnit.{1})).normalizedChainComplex _).extendXIso
      ComplexShape.embeddingDownNatToInt (i := 0) rfl ≪≫
    IsColimit.coconePointUniqueUpToIso
      (s := (toSSet.obj (TopCat.of PUnit.{1})).cofanNormalizedChainComplex (ModuleCat.of R R) 0)
      ((toSSet.obj (TopCat.of PUnit.{1})).isColimitCofanNormalizedChainComplex
        (ModuleCat.of R R) 0)
      (colimit.isColimit _) ≪≫
    coproductUniqueIso fun (_ : (toSSet.obj (TopCat.of PUnit.{1})).nonDegenerate 0) =>
      ModuleCat.of R R⟩

/-- The ring `ℤ/2` is not ring-isomorphic to `ℤ`: it is finite. -/
theorem not_nonempty_zmod_two_ringEquiv_int : ¬ Nonempty (ZMod 2 ≃+* ℤ) := fun ⟨e⟩ => by
  have : Finite ℤ := Finite.of_equiv (ZMod 2) e.toEquiv
  exact not_finite ℤ

/-- Witness off Hatcher's coefficients, not degenerate: over `ℤ/2` the group
`H_0(pt, pt - pt; ℤ/2)` is defined and is `ℤ/2`, while `ℤ/2` is not `ℤ`. -/
theorem widening_witness_zmod_two :
    Nonempty (localHomologyAt (ZMod 2) (TopCat.of PUnit.{1}) PUnit.unit ((0 : ℕ) : ℤ) ≅
      ModuleCat.of (ZMod 2) (ZMod 2)) ∧ ¬ Nonempty (ZMod 2 ≃+* ℤ) :=
  ⟨nonempty_localHomologyAt_point_zero_iso (ZMod 2), not_nonempty_zmod_two_ringEquiv_int⟩

/-- Hatcher's case back: `H_0(pt, pt - pt; ℤ) ≅ ℤ`. -/
theorem nonempty_localHomologyAt_point_zero_iso_int :
    Nonempty (localHomologyAt ℤ (TopCat.of PUnit.{1}) PUnit.unit ((0 : ℕ) : ℤ) ≅
      ModuleCat.of ℤ ℤ) :=
  nonempty_localHomologyAt_point_zero_iso ℤ

end TopCat.BoundaryWideningLocalHomology
