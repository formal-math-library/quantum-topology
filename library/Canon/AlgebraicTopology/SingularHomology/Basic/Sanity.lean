import Canon.AlgebraicTopology.SingularHomology.Basic
import Canon.AlgebraicTopology.RelativeSingularChainComplex
import Canon.Lemmas.SingularHomology.PairTools
import Canon.Lemmas.SingularHomology.SimplexChain

/-!
# Tests for the relative singular chain complex of a pair of spaces

* The chains of the subspace, the chains of the space and the relative chains form a short exact
  sequence of chain complexes, and of modules in every degree (`shortExact_complexes`,
  `exact_chains`).
* The class of a singular simplex of the subspace is zero; over a nontrivial ring the class of
  any other singular simplex is not (`simplexClass_comp_map`, `simplexClass_ne_zero`).
* The boundary of the class of a simplex is the alternating sum of the classes of its faces
  (`d_simplexClass`).
* The standard simplex modulo its boundary: the identity simplex is a relative cycle and its
  class is not zero (`d_simplexClass_identity`, `simplexClass_identity_ne_zero`).
* A space modulo itself: the complex is zero (`isZero_self`).  A space modulo the empty set: the
  complex is the singular chain complex of the space (`isIso_quotientMap_ofTopCat`).
* A point modulo the empty set: every module of chains is free of rank one
  (`nonempty_point_linearEquiv`).
* For a subset of a space, the complex is isomorphic to
  `AlgebraicTopology.relativeSingularChainComplex`, the relative singular chain complex of a pair
  of subsets (`nonempty_iso_relativeSingularChainComplex`).
-/

namespace TopPair.SingularChainComplexSanity

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology

universe u

section General

variable (R : Type u) [CommRing R] (P : TopPair.{u})

/-- The chain map `S_*(A; R) → S_*(X; R)` induced by the inclusion of the subspace of a pair
`(X, A)`. -/
noncomputable def inclusionMap :
    (TopCat.singularChainComplex R).obj P.snd ⟶ (TopCat.singularChainComplex R).obj P.fst :=
  (TopCat.singularChainComplex R).map P.map

/-- The quotient chain map `S_*(X; R) → S_*(X, A; R)`. -/
noncomputable def quotientMap :
    (TopCat.singularChainComplex R).obj P.fst ⟶ TopPair.singularChainComplex R P :=
  cokernel.π _

/-- The singular chain `1 · s` of a singular simplex `s` of a space, a continuous map from the
standard simplex. -/
noncomputable def ofSimplex (X : TopCat.{u}) (n : ℕ) (s : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    ((TopCat.singularChainComplex R).obj X).X n :=
  (SSet.ιChainComplex (C := ModuleCat.{u} R) (R := ModuleCat.of R R) (TopCat.toSSet.obj X)
    ((TopCat.toSSetObjEquiv X (op ⦋n⦌)).symm s)).hom 1

/-- The class in `S_n(X, A; R)` of a singular `n`-simplex of `X`. -/
noncomputable def simplexClass (n : ℕ) (s : C(stdSimplex ℝ (Fin (n + 1)), P.fst)) :
    (TopPair.singularChainComplex R P).X n :=
  ((quotientMap R P).f n).hom (ofSimplex R P.fst n s)

/-- The chains of the subspace embed in the chains of the space. -/
theorem mono_inclusionMap : Mono (inclusionMap R P) := by
  have h1 : Mono P.map := by
    rw [TopCat.mono_iff_injective]
    exact P.isEmbedding_map.injective
  unfold inclusionMap
  exact Functor.map_mono _ _

/-- The sequence `0 → S_*(A; R) → S_*(X; R) → S_*(X, A; R) → 0` of chain complexes is short
exact. -/
theorem shortExact_complexes :
    ∃ w, (ShortComplex.mk (inclusionMap R P) (quotientMap R P) w).ShortExact := by
  refine ⟨cokernel.condition _, ?_⟩
  have h2 := mono_inclusionMap R P
  have h3 : Epi (quotientMap R P) := by
    unfold quotientMap
    infer_instance
  exact ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel _)

/-- In every degree `0 → S_n(A; R) → S_n(X; R) → S_n(X, A; R) → 0` is an exact sequence of
modules. -/
theorem exact_chains (n : ℕ) :
    Function.Injective ((inclusionMap R P).f n).hom ∧
      LinearMap.range ((inclusionMap R P).f n).hom = LinearMap.ker ((quotientMap R P).f n).hom ∧
      Function.Surjective ((quotientMap R P).f n).hom := by
  obtain ⟨w, hS'⟩ := shortExact_complexes R P
  have hS := hS'.map_of_exact (HomologicalComplex.eval _ _ n)
  exact ⟨hS.moduleCat_injective_f, hS.exact.moduleCat_range_eq_ker, hS.moduleCat_surjective_g⟩

open Classical in
/-- The coefficient of a singular simplex `t` in a singular chain, as a morphism of modules. -/
noncomputable def coeffHom (X : TopCat.{u}) (n : ℕ) (t : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    ((TopCat.singularChainComplex R).obj X).X n ⟶ ModuleCat.of R R :=
  Sigma.desc fun x : (TopCat.toSSet.obj X) _⦋n⦌ =>
    if TopCat.toSSetObjEquiv X (op ⦋n⦌) x = t then 𝟙 (ModuleCat.of R R) else 0

open Classical in
/-- The coefficient functional on the summand of a singular simplex. -/
theorem ι_coeffHom (X : TopCat.{u}) (n : ℕ) (t : C(stdSimplex ℝ (Fin (n + 1)), X))
    (x : (TopCat.toSSet.obj X) _⦋n⦌) :
    SSet.ιChainComplex (C := ModuleCat.{u} R) (R := ModuleCat.of R R) (TopCat.toSSet.obj X) x ≫
        coeffHom R X n t =
      if TopCat.toSSetObjEquiv X (op ⦋n⦌) x = t then 𝟙 (ModuleCat.of R R) else 0 :=
  Sigma.ι_desc _ _

open Classical in
/-- The coefficient of `t` in the chain of a simplex `s` is `1` if `s = t` and `0` otherwise. -/
theorem coeffHom_ofSimplex (X : TopCat.{u}) (n : ℕ) (t s : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    (coeffHom R X n t).hom (ofSimplex R X n s) = if s = t then 1 else 0 := by
  have h := congrArg (fun g => g.hom (1 : R))
    (ι_coeffHom R X n t ((TopCat.toSSetObjEquiv X (op ⦋n⦌)).symm s))
  simp only [Equiv.apply_symm_apply] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · split_ifs <;> rfl

/-- The coefficient of a singular simplex `t` of `X` that is not a singular simplex of the
subspace vanishes on the chains of the subspace. -/
theorem inclusionMap_coeffHom (n : ℕ) (t : C(stdSimplex ℝ (Fin (n + 1)), P.fst))
    (ht : ∀ t' : C(stdSimplex ℝ (Fin (n + 1)), P.snd), P.map.hom.comp t' ≠ t) :
    (inclusionMap R P).f n ≫ coeffHom R P.fst n t = 0 := by
  classical
  refine SSet.chainComplex_hom_ext fun x => ?_
  have h1 := SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map P.map) (ModuleCat.of R R) x
  have h2 : SSet.ιChainComplex (C := ModuleCat.{u} R) (R := ModuleCat.of R R)
      (TopCat.toSSet.obj P.snd) x ≫ (inclusionMap R P).f n ≫ coeffHom R P.fst n t =
      (SSet.ιChainComplex (C := ModuleCat.{u} R) (R := ModuleCat.of R R)
        (TopCat.toSSet.obj P.snd) x ≫
          (SSet.chainComplexMap (TopCat.toSSet.map P.map) (ModuleCat.of R R)).f n) ≫
        coeffHom R P.fst n t := (Category.assoc _ _ _).symm
  refine h2.trans ?_
  rw [h1]
  refine (ι_coeffHom R P.fst n t _).trans ?_
  refine (if_neg ?_).trans comp_zero.symm
  exact ht (TopCat.toSSetObjEquiv P.snd (op ⦋n⦌) x)

/-- Over a nontrivial ring the class of a singular simplex of `X` that is not a singular simplex
of the subspace is not zero. -/
theorem simplexClass_ne_zero [Nontrivial R] (n : ℕ) (s : C(stdSimplex ℝ (Fin (n + 1)), P.fst))
    (hs : ∀ t : C(stdSimplex ℝ (Fin (n + 1)), P.snd), P.map.hom.comp t ≠ s) :
    simplexClass R P n s ≠ 0 := by
  classical
  intro h0
  have hker : ofSimplex R P.fst n s ∈ LinearMap.ker ((quotientMap R P).f n).hom := h0
  rw [← (exact_chains R P n).2.1] at hker
  obtain ⟨y, hy⟩ := hker
  have h1 := congrArg (fun g => g.hom y) (inclusionMap_coeffHom R P n s hs)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  rw [hy, coeffHom_ofSimplex, if_pos rfl] at h1
  exact one_ne_zero h1

/-- The chain map induced by a continuous map sends the chain of a singular simplex `s` to the
chain of the composite. -/
theorem map_ofSimplex {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ)
    (s : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    (((TopCat.singularChainComplex R).map f).f n).hom (ofSimplex R X n s) =
      ofSimplex R Y n (f.hom.comp s) := by
  unfold ofSimplex
  have := SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map f)
    (ModuleCat.of R R) ((TopCat.toSSetObjEquiv X (op ⦋n⦌)).symm s)
  have h2 := congrArg (fun g => g.hom (1 : R)) this
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  exact h2

/-- The class of a singular simplex of the subspace is zero. -/
theorem simplexClass_comp_map (n : ℕ) (t : C(stdSimplex ℝ (Fin (n + 1)), P.snd)) :
    simplexClass R P n (P.map.hom.comp t) = 0 := by
  unfold simplexClass
  rw [← map_ofSimplex]
  have h := congrArg (fun g => (g.f n).hom (ofSimplex R P.snd n t))
    (cokernel.condition ((TopCat.singularChainComplex R).map P.map))
  exact h

/-- The boundary of the chain of a singular simplex is the alternating sum of the chains of its
faces. -/
theorem d_ofSimplex (X : TopCat.{u}) (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 2)), X)) :
    (((TopCat.singularChainComplex R).obj X).d (n + 1) n).hom (ofSimplex R X (n + 1) σ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • ofSimplex R X n (σ.comp (stdFace i)) := by
  unfold ofSimplex
  have := SSet.ιChainComplex_d (C := ModuleCat.{u} R) (R := ModuleCat.of R R)
    (TopCat.toSSet.obj X) ((TopCat.toSSetObjEquiv X (op ⦋n + 1⦌)).symm σ)
  have h2 := congrArg (fun f => f.hom (1 : R)) this
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum, ModuleCat.hom_smul,
    LinearMap.sum_apply, LinearMap.smul_apply] at h2
  exact h2

/-- The boundary of the class of a singular simplex is the alternating sum of the classes of its
faces. -/
theorem d_simplexClass (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 2)), P.fst)) :
    ((TopPair.singularChainComplex R P).d (n + 1) n).hom (simplexClass R P (n + 1) σ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • simplexClass R P n (σ.comp (stdFace i)) := by
  have hc := congrArg (fun f => f.hom (ofSimplex R P.fst (n + 1) σ))
    ((quotientMap R P).comm (n + 1) n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
  unfold simplexClass
  rw [hc, d_ofSimplex, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_zsmul _ _ _

/-- A space modulo itself: the relative singular chain complex is zero. -/
theorem isZero_self (X : TopCat.{u}) :
    IsZero (TopPair.singularChainComplex R (TopPair.of (𝟙 X) Topology.IsEmbedding.id)) := by
  have h1 : (TopCat.singularChainComplex R).map (TopPair.of (𝟙 X) Topology.IsEmbedding.id).map =
      𝟙 _ := CategoryTheory.Functor.map_id _ _
  have : Epi ((TopCat.singularChainComplex R).map
      (TopPair.of (𝟙 X) Topology.IsEmbedding.id).map) := by
    rw [h1]
    exact (inferInstance : Epi (𝟙 ((TopCat.singularChainComplex R).obj X)))
  exact isZero_cokernel_of_epi _

/-- A space modulo the empty set: the relative singular chain complex is the singular chain
complex of the space, the quotient map being an isomorphism. -/
theorem isIso_quotientMap_ofTopCat (X : TopCat.{u}) :
    IsIso (quotientMap R (TopPair.ofTopCat X)) :=
  HomologicalComplex.isIso_cokernel_π_of_isZero_X _ fun i =>
    isZero_singularChainComplexFunctor_X_of_isEmpty _ (TopCat.of PEmpty.{u + 1}) i

/-- A point modulo the empty set: every module of relative chains is free of rank one. -/
theorem nonempty_point_linearEquiv (n : ℕ) :
    Nonempty ((TopPair.singularChainComplex R
      (TopPair.ofTopCat (TopCat.of PUnit.{u + 1}))).X n ≃ₗ[R] R) := by
  have := isIso_quotientMap_ofTopCat R (TopCat.of PUnit.{u + 1})
  have e1 := (HomologicalComplex.eval _ _ n).mapIso
    (asIso (quotientMap R (TopPair.ofTopCat (TopCat.of PUnit.{u + 1}))))
  have e2 := (HomologicalComplex.eval _ _ n).mapIso
    (singularChainComplexFunctorIsoOfTotallyDisconnectedSpace (ModuleCat.{u} R)
      (ModuleCat.of R R) (TopCat.of PUnit.{u + 1}))
  have e3 := coproductUniqueIso (fun _ : PUnit.{u + 1} => ModuleCat.of R R)
  exact ⟨(e1.symm ≪≫ e2 ≪≫ e3).toLinearEquiv⟩

end General

section Simplex

variable (R : Type) [CommRing R]

/-- The standard `n`-simplex and its boundary, the set of its points with a vanishing
coordinate, as a pair of spaces. -/
noncomputable abbrev simplexPair (n : ℕ) : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (stdSimplex ℝ (Fin (n + 1))))
    {x | ∃ i, (x : Fin (n + 1) → ℝ) i = 0}

/-- Example.  In the relative singular chain complex of the standard simplex modulo its boundary
the identity singular simplex is a relative cycle: the boundary of its class is zero. -/
theorem d_simplexClass_identity (n : ℕ) :
    ((TopPair.singularChainComplex R (simplexPair (n + 1))).d (n + 1) n).hom
      (simplexClass R (simplexPair (n + 1)) (n + 1) (ContinuousMap.id _)) = 0 := by
  refine (d_simplexClass R (simplexPair (n + 1)) n _).trans ?_
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 := simplexClass_comp_map R (simplexPair (n + 1)) n
    (⟨fun x => ⟨stdFace i x, ⟨i, stdFace_apply_self i x⟩⟩,
      (stdFace i).continuous.subtype_mk _⟩ :
      C(stdSimplex ℝ (Fin (n + 1)), (simplexPair (n + 1)).snd))
  exact (congrArg (fun z => (-1 : ℤ) ^ (i : ℕ) • z) h0).trans (smul_zero _)

/-- The class of the identity singular simplex of the standard simplex modulo its boundary is not
zero, over a nontrivial ring. -/
theorem simplexClass_identity_ne_zero [Nontrivial R] (n : ℕ) :
    simplexClass R (simplexPair n) n (ContinuousMap.id _) ≠ 0 := by
  refine simplexClass_ne_zero R (simplexPair n) n _ fun t ht => ?_
  have hmem : (fun _ : Fin (n + 1) => ((n : ℝ) + 1)⁻¹) ∈ stdSimplex ℝ (Fin (n + 1)) := by
    refine ⟨fun _ => by positivity, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  have h1 : ((t ⟨_, hmem⟩).1 : Fin (n + 1) → ℝ) = fun _ => ((n : ℝ) + 1)⁻¹ :=
    congrArg (fun f : C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (n + 1))) =>
      (f ⟨_, hmem⟩).1) ht
  obtain ⟨i, hi⟩ := (t ⟨_, hmem⟩).2
  have h2 := congrFun h1 i
  have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  exact hpos.ne (hi.symm.trans h2)

end Simplex

section Link

variable (R : Type u) [CommRing R] {X : Type u} [TopologicalSpace X] (A : Set X)

/-- For a subset `A` of a space `X`, the relative singular chain complex of the pair `(X, A)`
is isomorphic to the relative singular chain complex
`AlgebraicTopology.relativeSingularChainComplex` of the pair of subsets `A ⊆ Set.univ` of `X`. -/
theorem nonempty_iso_relativeSingularChainComplex :
    Nonempty (TopPair.singularChainComplex R (TopPair.ofSubset (X := TopCat.of X) A) ≅
      relativeSingularChainComplex R Set.univ A (Set.subset_univ A)) := by
  obtain ⟨η⟩ : Nonempty ((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R) ≅
      (singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R (ULift.{u} R))) :=
    ⟨(singularChainComplexFunctor (ModuleCat.{u} R)).mapIso
      (ULift.moduleEquiv (R := R) (M := R)).symm.toModuleIso⟩
  obtain ⟨h, hcomp⟩ : ∃ h : TopCat.of X ≅ TopCat.of (Set.univ : Set X),
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of A ⟶ TopCat.of X) ≫ h.hom =
        TopCat.ofHom (restrictPair (ContinuousMap.id X)
          (fun _ hx => Set.subset_univ A hx : Set.MapsTo (ContinuousMap.id X) A Set.univ)) :=
    ⟨TopCat.isoOfHomeo (Homeomorph.Set.univ X).symm, rfl⟩
  have w : ((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of A ⟶ TopCat.of X) ≫
      (η.app (TopCat.of X) ≪≫ ((singularChainComplexFunctor (ModuleCat.{u} R)).obj
        (ModuleCat.of R (ULift.{u} R))).mapIso h).hom =
      (η.app (TopCat.of A)).hom ≫ inclusionChainMap R Set.univ A (Set.subset_univ A) := by
    rw [Iso.trans_hom, Iso.app_hom, Iso.app_hom, Functor.mapIso_hom, ← Category.assoc,
      η.hom.naturality, Category.assoc, ← Functor.map_comp, hcomp]
    rfl
  exact ⟨cokernel.mapIso _ _ (η.app _) (η.app _ ≪≫ Functor.mapIso _ h) w⟩

end Link

end TopPair.SingularChainComplexSanity
