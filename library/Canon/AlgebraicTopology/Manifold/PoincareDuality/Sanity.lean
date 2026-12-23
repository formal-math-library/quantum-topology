import Canon.AlgebraicTopology.Manifold.PoincareDuality
import Canon.Lemmas.SingularHomology.NormalizedChainValues
import Canon.Lemmas.SingularHomology.Augmentation
import Canon.Lemmas.SingularHomology.CompactSupportEuclidean
import Canon.Lemmas.SingularHomology.NormalizedEuclidean
import Canon.Lemmas.SingularHomology.PairTools
import Canon.Lemmas.SingularHomology.TotallyDisconnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Tests: singular chains of pairs, relative homology and cohomology, orientations

Tests for the functor of normalized singular chains `TopCat.normalizedSingularChainFunctor`, the
pairs `TopCat.pair` with their inclusions `TopCat.pairRestrict`, the functor
`TopCat.homCochainFunctor`, the relative chains `TopCat.relativeSingularChains`, relative
singular homology and cohomology `TopCat.relativeSingularHomologyFunctor`,
`TopCat.relativeSingularCohomologyFunctor`, fundamental classes `TopCat.IsFundamentalClassAt`,
orientations `TopCat.ROrientation`, and cohomology with compact supports
`TopCat.compactlySupportedSingularCohomology`.

* The chain functor takes the value `TopCat.normalizedSingularChains` and sends the chain
  of a singular simplex `σ` to the chain of `f ∘ σ`.
* The pair `(X, A)` is the inclusion of `A`, with image `A`; the inclusions of pairs are
  functorial in `A`.
* `H_n(X, X) = 0`, `H_0(pt, ∅; R) ≅ R` and `H_n(pt, ∅; R) = 0` for `n ≠ 0`.
* The chains of a subspace `A` are a subcomplex of the chains of `X`, with quotient the relative
  chains. For a totally disconnected space, such as two points, and the complement of a point
  the relative chains are `R` in degree `0`; so `H_0 ≅ R`, `H^0 ≅ π`, and the other groups
  vanish.
* `H_n(ℝⁿ, ℝⁿ - 0; R) ≅ R` and `H_k(ℝⁿ, ℝⁿ - 0; R) = 0` for `k ≠ n`, while `H_n(ℝⁿ; R) = 0` for
  `n ≠ 0`: relative homology is not a quotient of the homology of the space. The fundamental
  classes of `ℝⁿ` at the origin are the free generators of `H_n(ℝⁿ, ℝⁿ - 0; R)`, and there is
  none in another dimension.
* The fundamental classes of the one-point space in dimension `0` are the free generators of
  `H_0(pt; R)`; there is none in a positive dimension. Accordingly the point is `R`-orientable in
  dimension `0` only.
* For a compact space `H_c^q(M; π) ≅ H^q(M, ∅; π)`; so `H_c^0(pt; π) ≅ π` and `H_c^q(pt; π) = 0`
  for `q ≠ 0`.
* Over a field, cohomology is dual to homology, so `H^n(ℝⁿ, ℝⁿ - 0; π) ≅ π` and the other degrees
  vanish; `H_c^0(M; π) = 0` for a non-compact path-connected `M`, such as `ℝ`.
* Over a field `H_c^n(ℝⁿ; π) ≅ π` and the other degrees vanish, so for `n ≠ 0` cohomology with
  compact supports is not part of the cohomology of the space.
-/

namespace TopCat.PoincareDualitySanity

open CategoryTheory Limits Opposite Simplicial

universe u

variable (R : Type u) [CommRing R]

/-! ### The chain functor -/

/-- The chain functor takes the value `C_*(X; R)` of `normalizedSingularChains`. -/
theorem normalizedSingularChainFunctor_obj (X : TopCat.{u}) :
    (normalizedSingularChainFunctor R).obj X = normalizedSingularChains R X :=
  rfl

/-- The chain map of a continuous map `f` sends the chain of a singular simplex `σ` to the chain
of the simplex `f ∘ σ`. -/
theorem normalizedSingularChainFunctor_map_normalizedSimplexChain {X Y : TopCat.{u}} (f : X ⟶ Y)
    {n : ℕ} (σ : (toSSet.obj X) _⦋n⦌) :
    (((normalizedSingularChainFunctor R).map f).f n).hom (normalizedSimplexChain R X σ) =
      normalizedSimplexChain R Y ((toSSet.map f).app _ σ) :=
  extendMap_normalizedChainComplexMap_normalizedSimplexChain R f σ

/-- The chains of the empty space vanish. -/
theorem isZero_normalizedSingularChainFunctor_obj_of_isEmpty (X : TopCat.{u}) [IsEmpty X] :
    IsZero ((normalizedSingularChainFunctor R).obj X) :=
  isZero_normalizedSingularChainComplex_of_isEmpty R X

/-- The chains of a one-point space are the coefficients in degree `0`. -/
theorem normalizedSingularChainFunctor_obj_point_zero :
    Nonempty (((normalizedSingularChainFunctor R).obj (of PUnit.{u + 1})).X 0 ≅ ModuleCat.of R R) :=
  ⟨normalizedSingularChainComplexXZeroIso R (of PUnit.{u + 1})⟩

/-- The chains of a one-point space vanish in positive degrees: the chains are normalized. -/
theorem isZero_normalizedSingularChainFunctor_obj_point_succ (n : ℕ) :
    IsZero (((normalizedSingularChainFunctor R).obj (of PUnit.{u + 1})).X ((n + 1 : ℕ) : ℤ)) :=
  isZero_normalizedSingularChainComplex_X_succ_of_subsingleton R (of PUnit.{u + 1}) n

/-! ### Pairs -/

/-- The pair `(X, A)` has the subspace `A` as its source. -/
theorem pair_left (X : TopCat.{u}) (A : Set X) : (pair X A).left = of A :=
  rfl

/-- The pair `(X, A)` has the space `X` as its target. -/
theorem pair_right (X : TopCat.{u}) (A : Set X) : (pair X A).right = X :=
  rfl

/-- The map of the pair `(X, A)` is the inclusion of `A`. -/
theorem pair_hom_apply (X : TopCat.{u}) (A : Set X) (a : A) : (pair X A).hom a = a.1 :=
  rfl

/-- The image of the map of the pair `(X, A)` is `A`. -/
theorem range_pair_hom (X : TopCat.{u}) (A : Set X) : Set.range (pair X A).hom = A :=
  Subtype.range_coe

/-- The map of a pair is injective. -/
theorem pair_hom_injective (X : TopCat.{u}) (A : Set X) : Function.Injective (pair X A).hom :=
  Subtype.val_injective

/-- The pair `(X, X)` is an isomorphism. -/
theorem isIso_pair_univ_hom (X : TopCat.{u}) : IsIso (pair X Set.univ).hom :=
  (isoOfHomeo (X := of (Set.univ : Set X)) (Y := X) (Homeomorph.Set.univ X)).isIso_hom

/-- The pair `(pt, ∅)` is not an isomorphism. -/
theorem not_isIso_pair_empty_hom : ¬ IsIso (pair (of PUnit.{u + 1}) ∅).hom := fun _ ↦
  (inv (pair (of PUnit.{u + 1}) ∅).hom PUnit.unit).2

/-- The inclusion of pairs `(X, A) → (X, B)` is the identity of `X`. -/
theorem pairRestrict_right (X : TopCat.{u}) {A B : Set X} (h : A ⊆ B) :
    (pairRestrict X h).right = 𝟙 X :=
  rfl

/-- The inclusion of pairs `(X, A) → (X, B)` is the inclusion of `A` in `B` on the subspaces. -/
theorem pairRestrict_left_apply (X : TopCat.{u}) {A B : Set X} (h : A ⊆ B) (a : A) :
    (pairRestrict X h).left a = ⟨a.1, h a.2⟩ :=
  rfl

/-- The inclusion of pairs `(X, A) → (X, B)` carries the subspace onto `A`, the smaller one. -/
theorem range_pairRestrict_left (X : TopCat.{u}) {A B : Set X} (h : A ⊆ B) :
    Set.range ((pairRestrict X h).left ≫ (pair X B).hom) = A :=
  Set.ext fun x ↦ ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

/-- The inclusion of the pair `(X, A)` in itself is the identity. -/
theorem pairRestrict_refl (X : TopCat.{u}) (A : Set X) :
    pairRestrict X (subset_refl A) = 𝟙 (pair X A) :=
  Arrow.hom_ext _ _ (by ext; rfl) (by ext; rfl)

/-- Inclusions of pairs compose. -/
theorem pairRestrict_comp (X : TopCat.{u}) {A B C : Set X} (h : A ⊆ B) (h' : B ⊆ C) :
    pairRestrict X h ≫ pairRestrict X h' = pairRestrict X (h.trans h') :=
  Arrow.hom_ext _ _ (by ext; rfl) (by ext; rfl)

/-- The inclusion of pairs is the only map of pairs `(X, A) → (X, B)` over the identity of `X`. -/
theorem pairRestrict_unique (X : TopCat.{u}) {A B : Set X} (h : A ⊆ B)
    (f : pair X A ⟶ pair X B) (hf : f.right = 𝟙 X) : f = pairRestrict X h := by
  refine Arrow.hom_ext _ _ ?_ hf
  ext a
  have hw := ConcreteCategory.congr_hom (Arrow.w f) a
  rw [hf] at hw
  exact Subtype.ext hw

/-- A map of pairs `(X, A) → (X, B)` over the identity of `X` exists exactly when `A ⊆ B`: the
inclusions of pairs go from the smaller subspace to the larger. -/
theorem exists_hom_pair_over_id_iff (X : TopCat.{u}) (A B : Set X) :
    (∃ f : pair X A ⟶ pair X B, f.right = 𝟙 X) ↔ A ⊆ B := by
  refine ⟨fun ⟨f, hf⟩ a ha => ?_, fun h => ⟨pairRestrict X h, rfl⟩⟩
  have hw := ConcreteCategory.congr_hom (Arrow.w f) (⟨a, ha⟩ : A)
  rw [hf] at hw
  have hw' : (f.left ⟨a, ha⟩).1 = a := hw
  have hm : (f.left ⟨a, ha⟩).1 ∈ B := (f.left ⟨a, ha⟩).2
  rwa [hw'] at hm

/-! ### The functor `Hom(-, π)` -/

section Hom

variable (π : ModuleCat.{u} R)

/-- The value of `Hom(-, π)` at a chain complex `C` is `ChainComplex.homCochainComplex`. -/
theorem homCochainFunctor_obj (C : ChainComplex (ModuleCat.{u} R) ℤ) :
    (homCochainFunctor R π).obj (op C) = C.homCochainComplex π :=
  rfl

/-- The cochains of degree `p` are the linear maps `C_p → π`. -/
theorem homCochainFunctor_obj_X (C : ChainComplex (ModuleCat.{u} R) ℤ) (p : ℤ) :
    ((homCochainFunctor R π).obj (op C)).X p = ModuleCat.of R (C.X p →ₗ[R] π) :=
  rfl

/-- The differential from degree `p` sends `f` to `(-1)^p f ∘ d`. -/
theorem homCochainFunctor_obj_d_apply (C : ChainComplex (ModuleCat.{u} R) ℤ) (p q : ℤ)
    (f : C.X p →ₗ[R] π) :
    (((homCochainFunctor R π).obj (op C)).d p q).hom f =
      (p.negOnePow : ℤ) • (f ∘ₗ (C.d q p).hom) :=
  rfl

/-- A chain map acts on cochains by composition: the functor is contravariant. -/
theorem homCochainFunctor_map_f_apply {C D : ChainComplex (ModuleCat.{u} R) ℤ} (φ : C ⟶ D)
    (p : ℤ) (f : D.X p →ₗ[R] π) :
    (((homCochainFunctor R π).map φ.op).f p).hom f = f ∘ₗ (φ.f p).hom :=
  rfl

/-- `Hom(0, π) = 0`. -/
theorem isZero_homCochainFunctor_obj (C : ChainComplex (ModuleCat.{u} R) ℤ) (hC : IsZero C) :
    IsZero ((homCochainFunctor R π).obj (op C)) := by
  rw [IsZero.iff_id_eq_zero]
  ext p : 1
  have : Subsingleton (C.X p) :=
    ModuleCat.subsingleton_of_isZero ((HomologicalComplex.eval _ _ p).map_isZero hC)
  have : Subsingleton (C.X p →ₗ[R] π) :=
    ⟨fun f g ↦ LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
  exact (ModuleCat.isZero_of_subsingleton (ModuleCat.of R (C.X p →ₗ[R] π))).eq_of_src _ _

/-- If every `q`-chain is a boundary, then no non-zero cochain of degree `q` is a cocycle. -/
theorem injective_homCochainFunctor_obj_d (C : ChainComplex (ModuleCat.{u} R) ℤ) (q : ℤ)
    (h : Function.Surjective (C.d (q + 1) q).hom) :
    Function.Injective (((homCochainFunctor R π).obj (op C)).d q (q + 1)).hom := by
  intro (f : C.X q →ₗ[R] π) (g : C.X q →ₗ[R] π) hfg
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := h x
  have e : (q.negOnePow : ℤ) • f ((C.d (q + 1) q).hom y) =
      (q.negOnePow : ℤ) • g ((C.d (q + 1) q).hom y) := LinearMap.congr_fun hfg y
  rcases Int.units_eq_one_or q.negOnePow with hq | hq <;> simpa [hq] using e

/-- For the complex `R` in degree `0`, the cochains of degree `0` with values in `π` are `π`:
evaluation at the unit is a linear equivalence. -/
theorem homCochainFunctor_obj_single_X_zero :
    Nonempty (((homCochainFunctor R π).obj (op ((HomologicalComplex.single (ModuleCat.{u} R)
      (ComplexShape.down ℤ) 0).obj (ModuleCat.of R R)))).X 0 ≃ₗ[R] π) :=
  ⟨(LinearEquiv.congrLeft π R (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0
    (ModuleCat.of R R)).toLinearEquiv).trans (LinearMap.ringLmapEquivSelf R R π)⟩

end Hom

/-! ### Relative chains, homology and cohomology -/

section Relative

/-- The relative chains of a pair are the quotient `C_*(X; R)/C_*(A; R)`. -/
theorem relativeSingularChains_eq (P : Arrow TopCat.{u}) :
    relativeSingularChains R P = cokernel ((normalizedSingularChainFunctor R).map P.hom) :=
  rfl

/-- Relative homology is the homology of the relative chains. -/
theorem relativeSingularHomologyFunctor_obj (n : ℤ) (P : Arrow TopCat.{u}) :
    (relativeSingularHomologyFunctor R n).obj P = (relativeSingularChains R P).homology n :=
  rfl

/-- Relative cohomology with coefficients in `π` is the cohomology of the cochains
`Hom(C_*(X)/C_*(A), π)`. -/
theorem relativeSingularCohomologyFunctor_obj (π : ModuleCat.{u} R) (q : ℤ)
    (P : Arrow TopCat.{u}) :
    (relativeSingularCohomologyFunctor R π q).obj (op P) =
      ((relativeSingularChains R P).homCochainComplex π).homology q :=
  rfl

/-- The relative chains of a pair vanish when the inclusion is an isomorphism. -/
theorem isZero_relativeSingularChains_of_isIso (P : Arrow TopCat.{u}) [IsIso P.hom] :
    IsZero (relativeSingularChains R P) :=
  isZero_cokernel_of_epi _

/-- `H_n(X, X; R) = 0`. -/
theorem isZero_relativeSingularHomologyFunctor_obj_pair_univ (X : TopCat.{u}) (n : ℤ) :
    IsZero ((relativeSingularHomologyFunctor R n).obj (pair X Set.univ)) :=
  have := isIso_pair_univ_hom X
  ShortComplex.isZero_homology_of_isZero_X₂ _ ((HomologicalComplex.eval _ _ n).map_isZero
    (isZero_relativeSingularChains_of_isIso R (pair X Set.univ)))

/-- `H^q(X, X; π) = 0`. -/
theorem isZero_relativeSingularCohomologyFunctor_obj_pair_univ (π : ModuleCat.{u} R)
    (X : TopCat.{u}) (q : ℤ) :
    IsZero ((relativeSingularCohomologyFunctor R π q).obj (op (pair X Set.univ))) :=
  have := isIso_pair_univ_hom X
  ShortComplex.isZero_homology_of_isZero_X₂ _ ((HomologicalComplex.eval _ _ q).map_isZero
    (isZero_homCochainFunctor_obj R π _
      (isZero_relativeSingularChains_of_isIso R (pair X Set.univ))))

/-- The quotient map `C_*(X; R) → C_*(X, ∅; R)` is an isomorphism. -/
theorem isIso_cokernel_π_pair_empty (X : TopCat.{u}) :
    IsIso (cokernel.π ((normalizedSingularChainFunctor R).map (pair X ∅).hom)) := by
  have h0 : (normalizedSingularChainFunctor R).map (pair X ∅).hom = 0 :=
    (isZero_normalizedSingularChainComplex_of_isEmpty R (of (∅ : Set X))).eq_of_src _ _
  rw [h0]
  infer_instance

/-- `H_n(X, ∅; R)` is the homology of `C_*(X; R)`. -/
noncomputable def relativeHomologyPairEmptyIso (X : TopCat.{u}) (n : ℤ) :
    (normalizedSingularChains R X).homology n ≅
      (relativeSingularHomologyFunctor R n).obj (pair X ∅) :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso
    (@asIso _ _ _ _ (cokernel.π ((normalizedSingularChainFunctor R).map (pair X ∅).hom))
      (isIso_cokernel_π_pair_empty R X))

/-- `H_0(pt, ∅; R) ≅ R`. -/
theorem relativeSingularHomologyFunctor_obj_point_zero :
    Nonempty ((relativeSingularHomologyFunctor R 0).obj (pair (of PUnit.{u + 1}) ∅) ≅
      ModuleCat.of R R) :=
  ⟨(relativeHomologyPairEmptyIso R (of PUnit.{u + 1}) 0).symm ≪≫
    normalizedSingularChainComplexHomologyZeroIso R (of PUnit.{u + 1})⟩

/-- `H_n(pt, ∅; R) = 0` for `n ≠ 0`. -/
theorem isZero_relativeSingularHomologyFunctor_obj_point {n : ℤ} (hn : n ≠ 0) :
    IsZero ((relativeSingularHomologyFunctor R n).obj (pair (of PUnit.{u + 1}) ∅)) :=
  (isZero_normalizedSingularChainComplex_homology_of_ne_zero R (of PUnit.{u + 1}) hn).of_iso
    (relativeHomologyPairEmptyIso R (of PUnit.{u + 1}) n).symm

/-- `H^q(X, ∅; π)` is the cohomology of `Hom(C_*(X; R), π)`. -/
noncomputable def relativeCohomologyPairEmptyIso (π : ModuleCat.{u} R) (X : TopCat.{u}) (q : ℤ) :
    (relativeSingularCohomologyFunctor R π q).obj (op (pair X ∅)) ≅
      ((normalizedSingularChains R X).homCochainComplex π).homology q :=
  (HomologicalComplex.homologyFunctor _ _ q).mapIso ((homCochainFunctor R π).mapIso
    (@asIso _ _ _ _ (cokernel.π ((normalizedSingularChainFunctor R).map (pair X ∅).hom))
      (isIso_cokernel_π_pair_empty R X)).op)

/-- `H^0(pt, ∅; π) ≅ π`. -/
theorem relativeSingularCohomologyFunctor_obj_point_zero (π : ModuleCat.{u} R) :
    Nonempty ((relativeSingularCohomologyFunctor R π 0).obj
      (op (pair (of PUnit.{u + 1}) ∅)) ≅ π) :=
  ⟨relativeCohomologyPairEmptyIso R π (of PUnit.{u + 1}) 0 ≪≫
    normalizedSingularChainComplexHomCochainHomologyZeroIso R (of PUnit.{u + 1}) π⟩

/-- `H^q(pt, ∅; π) = 0` for `q ≠ 0`. -/
theorem isZero_relativeSingularCohomologyFunctor_obj_point (π : ModuleCat.{u} R) {q : ℤ}
    (hq : q ≠ 0) :
    IsZero ((relativeSingularCohomologyFunctor R π q).obj (op (pair (of PUnit.{u + 1}) ∅))) :=
  (isZero_normalizedSingularChainComplex_homCochainComplex_homology_of_ne_zero R
    (of PUnit.{u + 1}) π hq).of_iso (relativeCohomologyPairEmptyIso R π (of PUnit.{u + 1}) q)

end Relative

/-! ### Pairs with an empty subspace -/

section EmptySubspace

variable {X : TopCat.{u}}

/-- For an empty subspace `A`, the quotient map `C_*(X; R) → C_*(X, A; R)` is an isomorphism. -/
theorem isIso_cokernel_π_pair_of_isEmpty (A : Set X) [IsEmpty A] :
    IsIso (cokernel.π ((normalizedSingularChainFunctor R).map (pair X A).hom)) := by
  have h0 : (normalizedSingularChainFunctor R).map (pair X A).hom = 0 :=
    (isZero_normalizedSingularChainComplex_of_isEmpty R (of A)).eq_of_src _ _
  rw [h0]
  infer_instance

/-- `H_n(X, A; R)` is the homology of `C_*(X; R)` when `A` is empty. -/
noncomputable def relativeHomologyIsoOfIsEmpty (A : Set X) [IsEmpty A] (n : ℤ) :
    (normalizedSingularChains R X).homology n ≅
      (relativeSingularHomologyFunctor R n).obj (pair X A) :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso
    (@asIso _ _ _ _ (cokernel.π ((normalizedSingularChainFunctor R).map (pair X A).hom))
      (isIso_cokernel_π_pair_of_isEmpty R A))

/-- For empty subspaces `A ⊆ B`, the map `H_n(X, A; R) → H_n(X, B; R)` of the inclusion of pairs
is the identity of the homology of `C_*(X; R)`. -/
theorem relativeHomologyIsoOfIsEmpty_hom_map {A B : Set X} [IsEmpty A] [IsEmpty B] (h : A ⊆ B)
    (n : ℤ) :
    (relativeHomologyIsoOfIsEmpty R A n).hom ≫
        (relativeSingularHomologyFunctor R n).map (pairRestrict X h) =
      (relativeHomologyIsoOfIsEmpty R B n).hom := by
  have key : cokernel.π ((normalizedSingularChainFunctor R).map (pair X A).hom) ≫
      (coker _).map ((normalizedSingularChainFunctor R).mapArrow.map (pairRestrict X h)) =
      cokernel.π ((normalizedSingularChainFunctor R).map (pair X B).hom) := by
    refine (cokernel.π_desc _ _ _).trans ?_
    exact (congrArg (· ≫ cokernel.π ((normalizedSingularChainFunctor R).map (pair X B).hom))
      ((normalizedSingularChainFunctor R).map_id X)).trans (Category.id_comp _)
  exact ((HomologicalComplex.homologyFunctor _ _ n).map_comp _ _).symm.trans
    (congrArg (HomologicalComplex.homologyFunctor _ _ n).map key)

/-- For empty subspaces `A ⊆ B`, the map `H_n(X, A; R) → H_n(X, B; R)` of the inclusion of pairs
is bijective. -/
theorem bijective_map_pairRestrict_of_isEmpty {A B : Set X} [IsEmpty A] [IsEmpty B] (h : A ⊆ B)
    (n : ℤ) :
    Function.Bijective ((relativeSingularHomologyFunctor R n).map (pairRestrict X h)).hom := by
  have e : (relativeSingularHomologyFunctor R n).map (pairRestrict X h) =
      (relativeHomologyIsoOfIsEmpty R A n).inv ≫ (relativeHomologyIsoOfIsEmpty R B n).hom := by
    rw [← relativeHomologyIsoOfIsEmpty_hom_map R h n, Iso.inv_hom_id_assoc]
  rw [e]
  exact ConcreteCategory.bijective_of_isIso _

end EmptySubspace

/-! ### Fundamental classes -/

section Fundamental

/-- A linear bijection carries free generators to free generators, and only them. -/
theorem bijective_toSpanSingleton_apply_iff {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (hf : Function.Bijective f) (z : M) :
    Function.Bijective (LinearMap.toSpanSingleton R N (f z)) ↔
      Function.Bijective (LinearMap.toSpanSingleton R M z) := by
  have hc : ⇑(LinearMap.toSpanSingleton R N (f z)) = f ∘ LinearMap.toSpanSingleton R M z := by
    ext r
    simp only [LinearMap.toSpanSingleton_apply, Function.comp_apply, map_smul]
  rw [hc]
  exact Function.Bijective.of_comp_iff' hf _

/-- The image of the unit under an isomorphism `R ≅ N` is a free generator of `N`. -/
theorem bijective_toSpanSingleton_of_iso {N : ModuleCat.{u} R} (e : ModuleCat.of R R ≅ N) :
    Function.Bijective (LinearMap.toSpanSingleton R N (e.hom.hom 1)) := by
  have hc : ⇑(LinearMap.toSpanSingleton R N (e.hom.hom 1)) = e.hom.hom := by
    ext r
    rw [LinearMap.toSpanSingleton_apply, ← map_smul, smul_eq_mul, mul_one]
  rw [hc]
  exact ConcreteCategory.bijective_of_isIso e.hom

/-- Degenerate case: every class is a fundamental class at the empty set. -/
theorem isFundamentalClassAt_empty (M : TopCat.{u}) (n : ℕ)
    (z : (relativeSingularHomologyFunctor R n).obj (pair M (∅ : Set M)ᶜ)) :
    IsFundamentalClassAt R M n ∅ z :=
  fun _ hx ↦ hx.elim

/-- On the one-point space a class of `H_0(pt, ∅; R)` is a fundamental class at the whole space
exactly when it is a free generator. -/
theorem isFundamentalClassAt_point_iff
    (z : (relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).obj
      (pair (of PUnit.{u + 1}) (Set.univ : Set (of PUnit.{u + 1}))ᶜ)) :
    IsFundamentalClassAt R (of PUnit.{u + 1}) 0 Set.univ z ↔
      Function.Bijective (LinearMap.toSpanSingleton R _ z) := by
  have : IsEmpty ↥((Set.univ : Set (of PUnit.{u + 1}))ᶜ) := ⟨fun a ↦ a.2 (Set.mem_univ _)⟩
  have key : ∀ (x : of PUnit.{u + 1}) (hx : x ∈ (Set.univ : Set (of PUnit.{u + 1}))),
      Function.Bijective (LinearMap.toSpanSingleton R _
        (((relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).map (pairRestrict (of PUnit.{u + 1})
          (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 hx)))).hom z)) ↔
      Function.Bijective (LinearMap.toSpanSingleton R _ z) := by
    intro x hx
    have : IsEmpty ↥(({x} : Set (of PUnit.{u + 1}))ᶜ) :=
      ⟨fun a ↦ a.2 (Subsingleton.elim _ _)⟩
    exact bijective_toSpanSingleton_apply_iff R _
      (bijective_map_pairRestrict_of_isEmpty R _ _) z
  exact ⟨fun h ↦ (key PUnit.unit (Set.mem_univ _)).1 (h PUnit.unit (Set.mem_univ _)),
    fun h x hx ↦ (key x hx).2 h⟩

/-- The one-point space has a fundamental class in dimension `0`. -/
theorem exists_isFundamentalClassAt_point :
    ∃ z, IsFundamentalClassAt R (of PUnit.{u + 1}) 0 Set.univ z := by
  have : IsEmpty ↥((Set.univ : Set (of PUnit.{u + 1}))ᶜ) := ⟨fun a ↦ a.2 (Set.mem_univ _)⟩
  exact ⟨_, (isFundamentalClassAt_point_iff R _).2 (bijective_toSpanSingleton_of_iso R
    ((normalizedSingularChainComplexHomologyZeroIso R (of PUnit.{u + 1})).symm ≪≫
      relativeHomologyIsoOfIsEmpty R _ 0))⟩

/-- The zero class is not a fundamental class of the one-point space. -/
theorem not_isFundamentalClassAt_point_zero [Nontrivial R] :
    ¬ IsFundamentalClassAt R (of PUnit.{u + 1}) 0 Set.univ 0 := fun h ↦
  one_ne_zero (((isFundamentalClassAt_point_iff R 0).1 h).1 (a₁ := (1 : R)) (a₂ := 0)
    (by simp only [LinearMap.toSpanSingleton_zero, LinearMap.zero_apply]))

/-- The fundamental classes of the one-point space form one orbit of the units of `R`: for a
fundamental class `z`, the multiple `r • z` is a fundamental class exactly when `r` is a unit. -/
theorem isFundamentalClassAt_point_smul_iff
    (z : (relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).obj
      (pair (of PUnit.{u + 1}) (Set.univ : Set (of PUnit.{u + 1}))ᶜ))
    (hz : IsFundamentalClassAt R (of PUnit.{u + 1}) 0 Set.univ z) (r : R) :
    IsFundamentalClassAt R (of PUnit.{u + 1}) 0 Set.univ (r • z) ↔ IsUnit r := by
  rw [isFundamentalClassAt_point_iff] at hz ⊢
  have hc : ⇑(LinearMap.toSpanSingleton R _ (r • z)) =
      LinearMap.toSpanSingleton R _ z ∘ (· * r) := by
    ext s
    simp only [LinearMap.toSpanSingleton_apply, Function.comp_apply, mul_smul]
  rw [hc, Function.Bijective.of_comp_iff' hz, IsUnit.isUnit_iff_mulRight_bijective]

/-- A fundamental class generates: over the integers twice a fundamental class of the one-point
space is not one, although it still spans a copy of the integers. -/
theorem not_isFundamentalClassAt_point_two_smul :
    ∀ z, IsFundamentalClassAt (ULift.{u} ℤ) (of PUnit.{u + 1}) 0 Set.univ z →
      ¬ IsFundamentalClassAt (ULift.{u} ℤ) (of PUnit.{u + 1}) 0 Set.univ (z + z) := fun z hz h ↦ by
  rw [← two_smul (ULift.{u} ℤ) z] at h
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.1
    ((isFundamentalClassAt_point_smul_iff (ULift.{u} ℤ) z hz _).1 h)
  have h2 : (2 : ℤ) * v.down = 1 := congrArg ULift.down hv
  omega

/-- The homology of the one-point space relative to an empty subspace vanishes in degrees other
than `0`. -/
theorem isZero_relativeSingularHomologyFunctor_obj_point_of_isEmpty
    (A : Set (of PUnit.{u + 1})) [IsEmpty A] {n : ℤ} (hn : n ≠ 0) :
    IsZero ((relativeSingularHomologyFunctor R n).obj (pair (of PUnit.{u + 1}) A)) :=
  (isZero_normalizedSingularChainComplex_homology_of_ne_zero R (of PUnit.{u + 1}) hn).of_iso
    (relativeHomologyIsoOfIsEmpty R A n).symm

/-- The one-point space has no fundamental class in a positive dimension: the dimension
matters. -/
theorem not_isFundamentalClassAt_point_succ [Nontrivial R] (n : ℕ)
    (z : (relativeSingularHomologyFunctor R ((n + 1 : ℕ) : ℤ)).obj
      (pair (of PUnit.{u + 1}) (Set.univ : Set (of PUnit.{u + 1}))ᶜ)) :
    ¬ IsFundamentalClassAt R (of PUnit.{u + 1}) (n + 1) Set.univ z := fun h ↦ by
  have : IsEmpty ↥(({PUnit.unit} : Set (of PUnit.{u + 1}))ᶜ) :=
    ⟨fun a ↦ a.2 (Subsingleton.elim _ _)⟩
  have := ModuleCat.subsingleton_of_isZero
    (isZero_relativeSingularHomologyFunctor_obj_point_of_isEmpty R
      (({PUnit.unit} : Set (of PUnit.{u + 1}))ᶜ) (n := ((n + 1 : ℕ) : ℤ)) (by omega))
  have := (h PUnit.unit (Set.mem_univ _)).1.subsingleton
  exact not_subsingleton R this

end Fundamental

/-! ### Orientations -/

section Orientation

open TopologicalSpace

variable {M : TopCat.{u}}

/-- The restriction maps `H_k(M, A; R) → H_k(M, B; R) → H_k(M, C; R)` compose to the restriction
`H_k(M, A; R) → H_k(M, C; R)`. -/
theorem map_pairRestrict_map_pairRestrict {A B C : Set M} (h : A ⊆ B) (h' : B ⊆ C) (k : ℤ)
    (z : (relativeSingularHomologyFunctor R k).obj (pair M A)) :
    ((relativeSingularHomologyFunctor R k).map (pairRestrict M h')).hom
        (((relativeSingularHomologyFunctor R k).map (pairRestrict M h)).hom z) =
      ((relativeSingularHomologyFunctor R k).map (pairRestrict M (h.trans h'))).hom z := by
  have e : pairRestrict M h ≫ pairRestrict M h' = pairRestrict M (h.trans h') :=
    Arrow.hom_ext _ _ (by ext; rfl) (by ext; rfl)
  rw [← e, Functor.map_comp]
  rfl

/-- A fundamental class at the whole space restricts to an orientation: the cover consists of all
open sets, with the restrictions of the class. -/
noncomputable def orientationOfFundamentalClass {n : ℕ}
    (z : (relativeSingularHomologyFunctor R n).obj (pair M (Set.univ : Set M)ᶜ))
    (hz : IsFundamentalClassAt R M n Set.univ z) : ROrientation R M n where
  cover := Set.univ
  isCover x := ⟨⊤, Set.mem_univ _, Set.mem_univ x⟩
  cls U _ := ((relativeSingularHomologyFunctor R n).map
    (pairRestrict M (Set.compl_subset_compl.2 (Set.subset_univ (U : Set M))))).hom z
  isFundamental U _ x hx := by
    have e := map_pairRestrict_map_pairRestrict R
      (Set.compl_subset_compl.2 (Set.subset_univ (U : Set M)))
      (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 hx)) n z
    exact e ▸ hz x (Set.mem_univ x)
  compat U V _ _ _ :=
    (map_pairRestrict_map_pairRestrict R _ _ n z).trans
      (map_pairRestrict_map_pairRestrict R _ _ n z).symm

/-- The orientation of a fundamental class is covered by all open sets. -/
theorem orientationOfFundamentalClass_cover {n : ℕ}
    (z : (relativeSingularHomologyFunctor R n).obj (pair M (Set.univ : Set M)ᶜ))
    (hz : IsFundamentalClassAt R M n Set.univ z) :
    (orientationOfFundamentalClass R z hz).cover = Set.univ :=
  rfl

/-- The one-point space has an `R`-orientation in dimension `0`. -/
theorem nonempty_rOrientation_point_zero : Nonempty (ROrientation R (of PUnit.{u + 1}) 0) :=
  (exists_isFundamentalClassAt_point R).elim fun z hz ↦ ⟨orientationOfFundamentalClass R z hz⟩

/-- The one-point space has no `R`-orientation in a positive dimension: a set of the cover
contains the point, and `H_{n+1}(pt, pt - pt; R) = 0` has no free generator. -/
theorem isEmpty_rOrientation_point_succ [Nontrivial R] (n : ℕ) :
    IsEmpty (ROrientation R (of PUnit.{u + 1}) (n + 1)) := ⟨fun o ↦ by
  obtain ⟨U, hU, hx⟩ := o.isCover PUnit.unit
  have : IsEmpty ↥(({PUnit.unit} : Set (of PUnit.{u + 1}))ᶜ) :=
    ⟨fun a ↦ a.2 (Subsingleton.elim _ _)⟩
  have := ModuleCat.subsingleton_of_isZero
    (isZero_relativeSingularHomologyFunctor_obj_point_of_isEmpty R
      (({PUnit.unit} : Set (of PUnit.{u + 1}))ᶜ) (n := ((n + 1 : ℕ) : ℤ)) (by omega))
  have := (o.isFundamental U hU PUnit.unit hx).1.subsingleton
  exact not_subsingleton R this⟩

/-- Degenerate case: the empty space has an `R`-orientation in every dimension, with the empty
cover. -/
theorem nonempty_rOrientation_of_isEmpty (M : TopCat.{u}) [IsEmpty M] (n : ℕ) :
    Nonempty (ROrientation R M n) :=
  ⟨{ cover := ∅
     isCover := fun x ↦ isEmptyElim x
     cls := fun _ hU ↦ (Set.notMem_empty _ hU).elim
     isFundamental := fun _ hU ↦ (Set.notMem_empty _ hU).elim
     compat := fun _ _ hU ↦ (Set.notMem_empty _ hU).elim }⟩

end Orientation

/-! ### Cohomology with compact supports -/

section CompactSupport

open TopologicalSpace

/-- For a compact space `M` the colimit is attained at `K = M`:
`H_c^q(M; π) = H^q(M, M - M; π)`. -/
noncomputable def compactlySupportedIsoOfCompactSpace (M : TopCat.{u}) [CompactSpace M]
    (π : ModuleCat.{u} R) (q : ℤ) :
    compactlySupportedSingularCohomology R M π q ≅
      (relativeSingularCohomologyFunctor R π q).obj
        (op (pair M (((⊤ : Compacts M) : Set M))ᶜ)) :=
  (colimit.isColimit _).coconePointUniqueUpToIso
    (colimitOfDiagramTerminal isTerminalTop
      (compactComplementPairs M ⋙ relativeSingularCohomologyFunctor R π q))

/-- For a compact space, cohomology with compact supports is the cohomology of the space:
`H_c^q(M; π) ≅ H^q(M, ∅; π)`. -/
theorem nonempty_compactlySupportedSingularCohomology_iso_of_compactSpace (M : TopCat.{u})
    [CompactSpace M] (π : ModuleCat.{u} R) (q : ℤ) :
    Nonempty (compactlySupportedSingularCohomology R M π q ≅
      (relativeSingularCohomologyFunctor R π q).obj (op (pair M ∅))) :=
  ⟨compactlySupportedIsoOfCompactSpace R M π q ≪≫
    eqToIso (by rw [Compacts.coe_top, Set.compl_univ])⟩

/-- `H_c^0(pt; π) ≅ π`. -/
theorem nonempty_compactlySupportedSingularCohomology_point_zero_iso (π : ModuleCat.{u} R) :
    Nonempty (compactlySupportedSingularCohomology R (of PUnit.{u + 1}) π 0 ≅ π) :=
  (nonempty_compactlySupportedSingularCohomology_iso_of_compactSpace R (of PUnit.{u + 1}) π
    0).elim fun e ↦ (relativeSingularCohomologyFunctor_obj_point_zero R π).elim fun e' ↦
      ⟨e ≪≫ e'⟩

/-- `H_c^q(pt; π) = 0` for `q ≠ 0`. -/
theorem isZero_compactlySupportedSingularCohomology_point (π : ModuleCat.{u} R) {q : ℤ}
    (hq : q ≠ 0) : IsZero (compactlySupportedSingularCohomology R (of PUnit.{u + 1}) π q) :=
  (nonempty_compactlySupportedSingularCohomology_iso_of_compactSpace R (of PUnit.{u + 1}) π
    q).elim fun e ↦ (isZero_relativeSingularCohomologyFunctor_obj_point R π hq).of_iso e

/-- Degenerate case: the empty space has no cohomology with compact supports. -/
theorem isZero_compactlySupportedSingularCohomology_of_isEmpty (M : TopCat.{u}) [IsEmpty M]
    (π : ModuleCat.{u} R) (q : ℤ) : IsZero (compactlySupportedSingularCohomology R M π q) :=
  have : CompactSpace M := inferInstance
  (nonempty_compactlySupportedSingularCohomology_iso_of_compactSpace R M π q).elim fun e ↦
    IsZero.of_iso ((isZero_relativeSingularCohomologyFunctor_obj_pair_univ R π M q).of_iso
      (eqToIso (by rw [Set.eq_empty_of_isEmpty (Set.univ : Set M)]))) e

end CompactSupport

/-! ### Pairs with a proper subspace -/

section ProperPair

/-- The chains of a subspace are a subcomplex of the chains of the space: the chain map of the
inclusion is a monomorphism. -/
theorem mono_normalizedSingularChainFunctor_map_pair_hom (X : TopCat.{u}) (A : Set X) :
    Mono ((normalizedSingularChainFunctor R).map (pair X A).hom) :=
  (HomologicalComplex.extendCokernelShortComplex_shortExact ComplexShape.embeddingDownNatToInt
    ((normalizedSingularChainFunctorNat R).map (pair X A).hom)).mono_f

/-- The sequence `0 → C_*(A; R) → C_*(X; R) → C_*(X, A; R) → 0` of a pair is exact. -/
theorem shortExact_relativeSingularChains (X : TopCat.{u}) (A : Set X) :
    (ShortComplex.mk ((normalizedSingularChainFunctor R).map (pair X A).hom)
      (cokernel.π _ : _ ⟶ relativeSingularChains R (pair X A))
      (cokernel.condition _)).ShortExact :=
  have := mono_normalizedSingularChainFunctor_map_pair_hom R X A
  HomologicalComplex.cokernelShortComplex_shortExact _

/-- A proper pair: for a totally disconnected space `X` and a point `x₀` the relative chains of
`(X, X - x₀)` are `R` in degree `0`. -/
theorem nonempty_relativeSingularChains_pair_compl_singleton_iso (X : TopCat.{u})
    [TotallyDisconnectedSpace X] (x₀ : X) :
    Nonempty (relativeSingularChains R (pair X {x₀}ᶜ) ≅
      (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.down ℤ) 0).obj
        (ModuleCat.of R R)) :=
  ⟨cokernelSubspaceChainMapComplSingletonIso R X x₀⟩

/-- Two points modulo one of them: the relative chains are `R` in degree `0`, neither the chains
`R²` of the two points nor zero. -/
theorem nonempty_relativeSingularChains_pair_bool_iso :
    Nonempty (relativeSingularChains R (pair (of (ULift.{u} Bool)) {ULift.up false}) ≅
      (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.down ℤ) 0).obj
        (ModuleCat.of R R)) := by
  have h : ({ULift.up false} : Set (of (ULift.{u} Bool))) = {ULift.up true}ᶜ := by
    ext ⟨b⟩
    cases b <;> simp
  rw [h]
  exact nonempty_relativeSingularChains_pair_compl_singleton_iso R _ _

/-- `H_0(X, X - x₀; R) ≅ R` for a totally disconnected space `X`. -/
theorem nonempty_relativeSingularHomologyFunctor_obj_pair_compl_singleton_iso (X : TopCat.{u})
    [TotallyDisconnectedSpace X] (x₀ : X) :
    Nonempty ((relativeSingularHomologyFunctor R 0).obj (pair X {x₀}ᶜ) ≅ ModuleCat.of R R) :=
  ⟨relativeSingularHomologyZeroIsoOfTotallyDisconnectedSpace R X x₀⟩

/-- `H_n(X, X - x₀; R) = 0` for `n ≠ 0` and a totally disconnected space `X`. -/
theorem isZero_relativeSingularHomologyFunctor_obj_pair_compl_singleton (X : TopCat.{u})
    [TotallyDisconnectedSpace X] (x₀ : X) {n : ℤ} (hn : n ≠ 0) :
    IsZero ((relativeSingularHomologyFunctor R n).obj (pair X {x₀}ᶜ)) :=
  TopCat.isZero_relativeSingularHomologyFunctor_obj_pair_compl_singleton R X x₀ hn

/-- `H_n(X, ∅; R) = 0` for a contractible space `X` and `n ≠ 0`. -/
theorem isZero_relativeSingularHomologyFunctor_obj_pair_of_contractibleSpace (X : TopCat.{u})
    [ContractibleSpace X] (A : Set X) [IsEmpty A] {n : ℕ} (hn : n ≠ 0) :
    IsZero ((relativeSingularHomologyFunctor R (n : ℤ)).obj (pair X A)) := by
  have h1 : IsZero (((singularChainFunctor R).obj X).homology n) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of R R) hn X
  have := HomologicalComplex.isIso_homologyMap_cokernel_π_of_isZero_X
    ((singularChainFunctor R).map (pair X A).hom)
    (fun i ↦ AlgebraicTopology.isZero_singularChainComplexFunctor_X_of_isEmpty _ (of A) i) n
  exact (h1.of_iso (asIso (HomologicalComplex.homologyMap
    (cokernel.π ((singularChainFunctor R).map (pair X A).hom)) n)).symm).of_iso
      (relativeSingularHomologyIso R (pair X A).hom n)

/-- The complex with `R` in degree `0` and zero in every other degree. -/
noncomputable abbrev coefficientComplex : ChainComplex (ModuleCat.{u} R) ℤ :=
  (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.down ℤ) 0).obj (ModuleCat.of R R)

/-- The complex `Hom(R, π)`, for `R` in degree `0`, has cohomology `π` in degree `0`. -/
noncomputable def coefficientComplexHomCochainHomologyZeroIso (π : ModuleCat.{u} R) :
    ((coefficientComplex R).homCochainComplex π).homology 0 ≅ π :=
  (((coefficientComplex R).homCochainComplex π).isoHomologyπ (-1) 0 (by simp)
      ((isZero_homCochainComplex_X R _ π (HomologicalComplex.isZero_single_obj_X
        (ComplexShape.down ℤ) 0 (ModuleCat.of R R) (-1) (by norm_num))).eq_of_src _ _)).symm ≪≫
    ((coefficientComplex R).homCochainComplex π).iCyclesIso 0 1 (by simp)
      ((isZero_homCochainComplex_X R _ π (HomologicalComplex.isZero_single_obj_X
        (ComplexShape.down ℤ) 0 (ModuleCat.of R R) 1 (by norm_num))).eq_of_tgt _ _) ≪≫
    ((LinearEquiv.congrLeft π R (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0
      (ModuleCat.of R R)).toLinearEquiv).trans (LinearMap.ringLmapEquivSelf R R π)).toModuleIso

/-- `H^0(X, X - x₀; π) ≅ π` for a totally disconnected space `X`: a cochain of the pair is a
function on the points of `X` that vanishes away from `x₀`. -/
theorem nonempty_relativeSingularCohomologyFunctor_obj_pair_compl_singleton_iso
    (π : ModuleCat.{u} R) (X : TopCat.{u}) [TotallyDisconnectedSpace X] (x₀ : X) :
    Nonempty ((relativeSingularCohomologyFunctor R π 0).obj (op (pair X {x₀}ᶜ)) ≅ π) :=
  ⟨(HomologicalComplex.homologyFunctor _ _ 0).mapIso ((homCochainFunctor R π).mapIso
      (cokernelSubspaceChainMapComplSingletonIso R X x₀).symm.op) ≪≫
    coefficientComplexHomCochainHomologyZeroIso R π⟩

/-- `H^q(X, X - x₀; π) = 0` for `q ≠ 0` and a totally disconnected space `X`. -/
theorem isZero_relativeSingularCohomologyFunctor_obj_pair_compl_singleton
    (π : ModuleCat.{u} R) (X : TopCat.{u}) [TotallyDisconnectedSpace X] (x₀ : X) {q : ℤ}
    (hq : q ≠ 0) :
    IsZero ((relativeSingularCohomologyFunctor R π q).obj (op (pair X {x₀}ᶜ))) :=
  (ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_homCochainComplex_X R _ π
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℤ) 0 (ModuleCat.of R R) q
      hq))).of_iso ((HomologicalComplex.homologyFunctor _ _ q).mapIso
        ((homCochainFunctor R π).mapIso (cokernelSubspaceChainMapComplSingletonIso R X x₀).symm.op))

end ProperPair

end TopCat.PoincareDualitySanity

namespace TopCat.PoincareDualitySanity

open CategoryTheory Limits Opposite

/-! ### Euclidean space modulo the complement of the origin -/

section Euclidean

variable (R : Type) [CommRing R]

/-- `H_n(ℝⁿ, ℝⁿ - 0; R) ≅ R`. -/
theorem nonempty_relativeSingularHomologyFunctor_obj_pair_euclidean_iso (n : ℕ) :
    Nonempty ((relativeSingularHomologyFunctor R (n : ℤ)).obj
      (pair (of (Fin n → ℝ)) {0}ᶜ) ≅ ModuleCat.of R R) :=
  nonempty_relativeSingularHomologyFunctor_obj_pair_pi_compl_zero_iso R n

/-- `H_k(ℝⁿ, ℝⁿ - 0; R) = 0` for `k ≠ n`. -/
theorem isZero_relativeSingularHomologyFunctor_obj_pair_euclidean {n : ℕ} {k : ℤ} (hk : k ≠ n) :
    IsZero ((relativeSingularHomologyFunctor R k).obj (pair (of (Fin n → ℝ)) {0}ᶜ)) :=
  isZero_relativeSingularHomologyFunctor_obj_pair_pi_compl_zero R hk

/-- Relative homology is not a quotient of the homology of the space: for `n ≠ 0` the map
`H_n(ℝⁿ; R) → H_n(ℝⁿ, ℝⁿ - 0; R)` is not surjective, as `H_n(ℝⁿ; R) = 0`. -/
theorem not_surjective_map_pairRestrict_euclidean [Nontrivial R] {n : ℕ} (hn : n ≠ 0) :
    ¬ Function.Surjective ((relativeSingularHomologyFunctor R (n : ℤ)).map
      (pairRestrict (of (Fin n → ℝ)) (Set.empty_subset {0}ᶜ))).hom := fun h ↦ by
  have : IsEmpty ↥(∅ : Set (of (Fin n → ℝ))) := ⟨fun a ↦ a.2⟩
  have := ModuleCat.subsingleton_of_isZero
    (isZero_relativeSingularHomologyFunctor_obj_pair_of_contractibleSpace R (of (Fin n → ℝ)) ∅
      hn)
  obtain ⟨e⟩ := nonempty_relativeSingularHomologyFunctor_obj_pair_euclidean_iso R n
  have := h.subsingleton
  exact not_subsingleton R (e.toLinearEquiv.symm.injective.subsingleton)

/-- At the origin of `ℝⁿ` a class of `H_k(ℝⁿ, ℝⁿ - 0; R)` is a fundamental class exactly when it
is a free generator. -/
theorem isFundamentalClassAt_euclidean_zero_iff (n k : ℕ)
    (z : (relativeSingularHomologyFunctor R (k : ℤ)).obj (pair (of (Fin n → ℝ)) {0}ᶜ)) :
    IsFundamentalClassAt R (of (Fin n → ℝ)) k {0} z ↔
      Function.Bijective (LinearMap.toSpanSingleton R _ z) := by
  constructor
  · intro h
    have h0 := h 0 rfl
    rwa [pairRestrict_refl, CategoryTheory.Functor.map_id] at h0
  · intro h x hx
    obtain rfl : x = 0 := hx
    rw [pairRestrict_refl, CategoryTheory.Functor.map_id]
    exact h

/-- The origin of `ℝⁿ` has a fundamental class in dimension `n`. -/
theorem exists_isFundamentalClassAt_euclidean_zero (n : ℕ) :
    ∃ z, IsFundamentalClassAt R (of (Fin n → ℝ)) n {0} z := by
  obtain ⟨e⟩ := nonempty_relativeSingularHomologyFunctor_obj_pair_euclidean_iso R n
  exact ⟨_, (isFundamentalClassAt_euclidean_zero_iff R n n _).2
    (bijective_toSpanSingleton_of_iso R e.symm)⟩

/-- The origin of `ℝⁿ` has no fundamental class in a dimension `k ≠ n`: the dimension is that
of the space. -/
theorem not_isFundamentalClassAt_euclidean_zero [Nontrivial R] {n k : ℕ} (hk : k ≠ n)
    (z : (relativeSingularHomologyFunctor R (k : ℤ)).obj (pair (of (Fin n → ℝ)) {0}ᶜ)) :
    ¬ IsFundamentalClassAt R (of (Fin n → ℝ)) k {0} z := fun h ↦ by
  have := ModuleCat.subsingleton_of_isZero
    (isZero_relativeSingularHomologyFunctor_obj_pair_euclidean R (n := n) (k := (k : ℤ))
      (by exact_mod_cast hk))
  have := ((isFundamentalClassAt_euclidean_zero_iff R n k z).1 h).1.subsingleton
  exact not_subsingleton R this

end Euclidean

/-! ### Cohomology over a field and compact supports of a non-compact space -/

section FieldDuality

universe u

variable {k : Type u} [Field k]

/-- Over a field, the functionals that vanish on the image, modulo those that factor through the
next map, are the functionals on the homology of the sequence `V₁ → V₂ → V₃`. -/
theorem nonempty_dualHomology_linearEquiv {V₁ V₂ V₃ P : Type u} [AddCommGroup V₁] [Module k V₁]
    [AddCommGroup V₂] [Module k V₂] [AddCommGroup V₃] [Module k V₃] [AddCommGroup P] [Module k P]
    (f : V₁ →ₗ[k] V₂) (g : V₂ →ₗ[k] V₃) (hgf : ∀ x, g (f x) = 0) :
    Nonempty (((LinearMap.ker (LinearMap.lcomp k P f)) ⧸
        (LinearMap.range (LinearMap.lcomp k P g)).submoduleOf (LinearMap.ker (LinearMap.lcomp k P f)))
      ≃ₗ[k] ((LinearMap.ker g ⧸ (LinearMap.range f).submoduleOf (LinearMap.ker g)) →ₗ[k] P)) := by
  classical
  let N := (LinearMap.range f).submoduleOf (LinearMap.ker g)
  let Φ : LinearMap.ker (LinearMap.lcomp k P f) →ₗ[k] ((LinearMap.ker g ⧸ N) →ₗ[k] P) :=
    { toFun := fun φ => N.liftQ (φ.1.comp (LinearMap.ker g).subtype) (by
        rintro x ⟨y, hy⟩
        have h : φ.1 (f y) = 0 := LinearMap.congr_fun φ.2 y
        rw [show f y = x.1 from hy] at h
        exact h)
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
  have hker : LinearMap.ker Φ =
      (LinearMap.range (LinearMap.lcomp k P g)).submoduleOf _ := by
    ext φ
    constructor
    · intro h
      have h0 : LinearMap.ker g ≤ LinearMap.ker φ.1 := fun x hx =>
        LinearMap.congr_fun h (Submodule.Quotient.mk (⟨x, hx⟩ : LinearMap.ker g))
      obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend
        (((LinearMap.ker g).liftQ φ.1 h0).comp g.quotKerEquivRange.symm.toLinearMap)
      refine ⟨ψ, LinearMap.ext fun x => ?_⟩
      have := LinearMap.congr_fun hψ ⟨g x, x, rfl⟩
      refine this.trans ?_
      exact congrArg (((LinearMap.ker g).liftQ φ.1 h0))
        (g.quotKerEquivRange_symm_apply_image x ⟨x, rfl⟩)
    · rintro ⟨ψ, hψ⟩
      refine LinearMap.mem_ker.2 ?_
      ext x
      have h := LinearMap.congr_fun hψ x.1
      simp only [LinearMap.lcomp_apply, Submodule.subtype_apply] at h
      simpa [Φ, LinearMap.mem_ker.1 x.2] using h.symm
  have hsurj : Function.Surjective Φ := fun θ => by
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (θ.comp N.mkQ)
    refine ⟨⟨φ, LinearMap.ext fun y => ?_⟩, ?_⟩
    · have h := LinearMap.congr_fun hφ (⟨f y, hgf y⟩ : LinearMap.ker g)
      have h0 : N.mkQ (⟨f y, hgf y⟩ : LinearMap.ker g) = 0 :=
        (Submodule.Quotient.mk_eq_zero N).2 ⟨y, rfl⟩
      simpa [h0] using h
    · ext x
      exact LinearMap.congr_fun hφ x
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (Φ.quotKerEquivOfSurjective hsurj)⟩

/-- A subquotient does not change when its two submodules are replaced by equal ones. -/
theorem nonempty_quotient_equiv_of_eq {V : Type u} [AddCommGroup V] [Module k V]
    {A A' B B' : Submodule k V} (hA : A = A') (hB : B = B') :
    Nonempty ((A ⧸ B.submoduleOf A) ≃ₗ[k] (A' ⧸ B'.submoduleOf A')) := by
  subst hA hB
  exact ⟨LinearEquiv.refl k _⟩

/-- Over a field, the cohomology of the cochains with values in `π` is dual to homology. -/
theorem nonempty_homCochainComplex_homology_iso (C : ChainComplex (ModuleCat.{u} k) ℤ)
    (π : ModuleCat.{u} k) (q : ℤ) :
    Nonempty ((C.homCochainComplex π).homology q ≅
      ModuleCat.of k ((C.homology q : ModuleCat.{u} k) →ₗ[k] π)) := by
  let S := C.sc' (q + 1) q (q - 1)
  have hS : C.homology q ≅ S.homology :=
    ShortComplex.homologyMapIso (C.isoSc' (q + 1) q (q - 1) (by simp) (by simp))
  have hT : (C.homCochainComplex π).homology q ≅
      ((C.homCochainComplex π).sc' (q - 1) q (q + 1)).homology :=
    ShortComplex.homologyMapIso
      ((C.homCochainComplex π).isoSc' (q - 1) q (q + 1) (by simp) (by simp))
  obtain ⟨e⟩ := nonempty_dualHomology_linearEquiv (P := π) S.f.hom S.g.hom
    (fun x => by
      have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom S.zero) x
      exact h)
  let T := (C.homCochainComplex π).sc' (q - 1) q (q + 1)
  have hsign : ∀ {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
      (p : ℤ) (L : V →ₗ[k] W), LinearMap.ker ((p.negOnePow : ℤ) • L) = LinearMap.ker L ∧
        LinearMap.range ((p.negOnePow : ℤ) • L) = LinearMap.range L := by
    intro V W _ _ _ _ p L
    rcases Int.units_eq_one_or p.negOnePow with h | h <;>
      simp [h, LinearMap.ker_neg, LinearMap.range_neg]
  have hk : LinearMap.ker T.g.hom = LinearMap.ker (LinearMap.lcomp k π S.f.hom) :=
    (hsign q (LinearMap.lcomp k π (C.d (q + 1) q).hom)).1
  have hr : LinearMap.range T.f.hom = LinearMap.range (LinearMap.lcomp k π S.g.hom) :=
    (hsign (q - 1) (LinearMap.lcomp k π (C.d q (q - 1)).hom)).2
  let eT := T.moduleCatHomologyIso.toLinearEquiv
  let eS := S.moduleCatHomologyIso.toLinearEquiv
  have hN : ∀ (U : ShortComplex (ModuleCat.{u} k)), LinearMap.range U.moduleCatToCycles =
      (LinearMap.range U.f.hom).submoduleOf (LinearMap.ker U.g.hom) := fun U => by
    ext x
    exact ⟨fun ⟨y, hy⟩ => ⟨y, congrArg Subtype.val hy⟩, fun ⟨y, hy⟩ => ⟨y, Subtype.ext hy⟩⟩
  let eR := LinearEquiv.congrLeft π k
    ((Submodule.quotEquivOfEq _ _ (hN S)).symm.trans (eS.symm.trans hS.symm.toLinearEquiv))
  have hq : Nonempty ((LinearMap.ker T.g.hom ⧸ LinearMap.range T.moduleCatToCycles) ≃ₗ[k]
      ((C.homology q : ModuleCat.{u} k) →ₗ[k] π)) := by
    obtain ⟨e'⟩ := nonempty_quotient_equiv_of_eq hk hr
    exact ⟨((Submodule.quotEquivOfEq _ _ (hN T)).trans e').trans (e.trans eR)⟩
  obtain ⟨eq'⟩ := hq
  exact ⟨hT ≪≫ T.moduleCatHomologyIso ≪≫ eq'.toModuleIso⟩

end FieldDuality

section FieldValues

variable (k : Type) [Field k] (π : ModuleCat.{0} k)

/-- `H^n(ℝⁿ, ℝⁿ - 0; π) ≅ π` over a field: the degree of a relative class is that of its
cochains. -/
theorem nonempty_relativeSingularCohomologyFunctor_obj_pair_euclidean_iso (n : ℕ) :
    Nonempty ((relativeSingularCohomologyFunctor k π (n : ℤ)).obj
      (op (pair (of (Fin n → ℝ)) {0}ᶜ)) ≅ π) := by
  obtain ⟨e⟩ := nonempty_homCochainComplex_homology_iso
    (relativeSingularChains k (pair (of (Fin n → ℝ)) {0}ᶜ)) π n
  obtain ⟨e'⟩ := nonempty_relativeSingularHomologyFunctor_obj_pair_pi_compl_zero_iso k n
  exact ⟨e ≪≫ ((LinearEquiv.congrLeft π k e'.toLinearEquiv).trans
    (LinearMap.ringLmapEquivSelf k k π)).toModuleIso⟩

/-- `H^q(ℝⁿ, ℝⁿ - 0; π) = 0` for `q ≠ n` over a field. -/
theorem isZero_relativeSingularCohomologyFunctor_obj_pair_euclidean {n : ℕ} {q : ℤ}
    (hq : q ≠ n) :
    IsZero ((relativeSingularCohomologyFunctor k π q).obj
      (op (pair (of (Fin n → ℝ)) {0}ᶜ))) := by
  obtain ⟨e⟩ := nonempty_homCochainComplex_homology_iso
    (relativeSingularChains k (pair (of (Fin n → ℝ)) {0}ᶜ)) π q
  have : Subsingleton ((relativeSingularChains k (pair (of (Fin n → ℝ)) {0}ᶜ)).homology q) :=
    ModuleCat.subsingleton_of_isZero
      (isZero_relativeSingularHomologyFunctor_obj_pair_pi_compl_zero k (n := n) hq)
  exact IsZero.of_iso (ModuleCat.isZero_of_subsingleton _) e

/-- `H_0(X, A; k) = 0` for a path-connected space `X` and a non-empty subspace `A`. -/
theorem isZero_relativeSingularHomologyFunctor_zero_of_pathConnected (X : TopCat.{0})
    [PathConnectedSpace X] (A : Set X) (hA : A.Nonempty) :
    IsZero ((relativeSingularHomologyFunctor k 0).obj (pair X A)) := by
  obtain ⟨a, ha⟩ := hA
  have hf : Mono ((singularChainFunctor k).map (pair X A).hom) :=
    ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} k)).obj
      (ModuleCat.of k k)).map_mono _
  have hS : (ShortComplex.mk ((singularChainFunctor k).map (pair X A).hom) (cokernel.π _)
      (cokernel.condition _)).ShortExact := {
    exact := ShortComplex.exact_cokernel _
    mono_f := hf
    epi_g := inferInstance }
  let j : of PUnit.{1} ⟶ (pair X A).left := ofHom ⟨fun _ => ⟨a, ha⟩, continuous_const⟩
  let H := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) 0).obj (ModuleCat.of k k)
  have h1 : IsIso (H.map (j ≫ (pair X A).hom)) :=
    have : PathConnectedSpace (pair X A).right := ‹PathConnectedSpace X›
    AlgebraicTopology.isIso_singularHomologyFunctor_zero_map _ _
  have h2 : Epi (H.map (pair X A).hom) := by
    rw [H.map_comp] at h1
    exact epi_of_epi (H.map j) _
  exact (hS.isZero_homology_X₃_zero h2).of_iso
    (relativeSingularHomologyIso k (pair X A).hom 0)

/-- `H_c^0(M; π) = 0` for a non-compact path-connected space `M` over a field: a cochain with
compact support vanishes somewhere. So the colimit runs over compact subsets only, the group
over all subsets being `H^0(M; π)`. -/
theorem isZero_compactlySupportedSingularCohomology_zero_of_noncompact (M : TopCat.{0})
    [PathConnectedSpace M] [NoncompactSpace M] :
    IsZero (compactlySupportedSingularCohomology k M π 0) := by
  have hK : ∀ K : TopologicalSpace.Compacts M,
      IsZero ((compactComplementPairs M ⋙ relativeSingularCohomologyFunctor k π 0).obj K) := by
    intro K
    obtain ⟨e⟩ := nonempty_homCochainComplex_homology_iso
      (relativeSingularChains k (pair M (K : Set M)ᶜ)) π 0
    have hne : ((K : Set M)ᶜ).Nonempty :=
      Set.nonempty_compl.2 fun h => noncompact_univ M (h ▸ K.isCompact)
    have : Subsingleton ((relativeSingularChains k (pair M (K : Set M)ᶜ)).homology 0) :=
      ModuleCat.subsingleton_of_isZero
        (isZero_relativeSingularHomologyFunctor_zero_of_pathConnected k M _ hne)
    exact IsZero.of_iso (ModuleCat.isZero_of_subsingleton _) e
  rw [IsZero.iff_id_eq_zero]
  exact colimit.hom_ext fun K => (hK K).eq_of_src _ _

/-- `H_c^0(ℝ; π) = 0`. -/
theorem isZero_compactlySupportedSingularCohomology_real :
    IsZero (compactlySupportedSingularCohomology k (of ℝ) π 0) :=
  isZero_compactlySupportedSingularCohomology_zero_of_noncompact k π _

/-- `H_c^n(ℝⁿ; π) ≅ π` over a field: the colimit of the groups `H^n(ℝⁿ, ℝⁿ - K; π)` is attained
at the origin. It is not their image in `H^n(ℝⁿ; π)`, which is zero for `n ≠ 0`. -/
theorem nonempty_compactlySupportedSingularCohomology_euclidean_iso (n : ℕ) :
    Nonempty (compactlySupportedSingularCohomology k (of (Fin n → ℝ)) π (n : ℤ) ≅ π) := by
  obtain ⟨e⟩ := nonempty_relativeSingularCohomologyFunctor_obj_pair_euclidean_iso k π n
  have := isIso_ι_singleton_zero_compactlySupportedCohomology k π (Fin n → ℝ) (n : ℤ)
  exact ⟨(asIso (colimit.ι (compactComplementPairs (of (Fin n → ℝ)) ⋙
    relativeSingularCohomologyFunctor k π (n : ℤ))
      ({(0 : Fin n → ℝ)} : TopologicalSpace.Compacts (Fin n → ℝ)))).symm ≪≫ e⟩

/-- `H_c^q(ℝⁿ; π) = 0` for `q ≠ n` over a field. -/
theorem isZero_compactlySupportedSingularCohomology_euclidean {n : ℕ} {q : ℤ} (hq : q ≠ n) :
    IsZero (compactlySupportedSingularCohomology k (of (Fin n → ℝ)) π q) :=
  have := isIso_ι_singleton_zero_compactlySupportedCohomology k π (Fin n → ℝ) q
  (isZero_relativeSingularCohomologyFunctor_obj_pair_euclidean k π hq).of_iso
    (asIso (colimit.ι (compactComplementPairs (of (Fin n → ℝ)) ⋙
      relativeSingularCohomologyFunctor k π q)
        ({(0 : Fin n → ℝ)} : TopologicalSpace.Compacts (Fin n → ℝ)))).symm

/-- `H^n(ℝⁿ; π) = 0` for `n ≠ 0` over a field, although `H_c^n(ℝⁿ; π) ≅ π`: the groups with
compact supports do not embed in the cohomology of the space. -/
theorem isZero_relativeSingularCohomologyFunctor_obj_pair_empty_euclidean {n : ℕ} (hn : n ≠ 0) :
    IsZero ((relativeSingularCohomologyFunctor k π (n : ℤ)).obj
      (op (pair (of (Fin n → ℝ)) ∅))) := by
  obtain ⟨e⟩ := nonempty_homCochainComplex_homology_iso
    (relativeSingularChains k (pair (of (Fin n → ℝ)) ∅)) π n
  have : IsEmpty ↥(∅ : Set (of (Fin n → ℝ))) := ⟨fun a ↦ a.2⟩
  have : Subsingleton ((relativeSingularChains k (pair (of (Fin n → ℝ)) ∅)).homology (n : ℤ)) :=
    ModuleCat.subsingleton_of_isZero
      (isZero_relativeSingularHomologyFunctor_obj_pair_of_contractibleSpace k
        (of (Fin n → ℝ)) ∅ hn)
  exact IsZero.of_iso (ModuleCat.isZero_of_subsingleton _) e

end FieldValues

end TopCat.PoincareDualitySanity
