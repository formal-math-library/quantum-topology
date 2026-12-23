import Canon.AlgebraicTopology.SingularChainComplex
import Canon.AlgebraicTopology.RelativeHomology
import Canon.Lemmas.SingularHomology.PairTools
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.Augmentation
import Canon.Lemmas.SingularHomology.PairExcision
import Canon.Lemmas.SingularHomology.PairIsoNaturality
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Topology

/-!
# Tests for relative singular homology

Values and properties of `AlgebraicTopology.relativeHomology`: the pair `(A, A)`, the pair
`(A, ∅)`, a point, the basis of the relative chains, the short exact sequence of chains and the
long exact sequence of a pair, functoriality, naturality of the connecting map, excision, the
unit interval relative to its two end points, and the comparison with the functor of pairs
`TopCat.relativeSingularHomologyFunctor`.
-/

namespace AlgebraicTopology.RelativeHomologySanity

open CategoryTheory Limits

universe u v

variable (R : Type v) [CommRing R] {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- `H_n(A, A; R) = 0`. -/
theorem isZero_relativeHomology_self (A : Set X) (n : ℕ) :
    IsZero (relativeHomology R A A (le_refl A) n) := by
  have h1 : inclusionChainMap R A A (le_refl A) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
  have : Epi (inclusionChainMap R A A (le_refl A)) := by rw [h1]; infer_instance
  exact HomologicalComplex.isZero_homology_cokernel_of_epi _ n

/-- `H_n(A, ∅; R)` is the singular homology of the subspace `A`: the comparison map from
Mathlib's singular homology is an isomorphism. -/
theorem isIso_fromAbsolute_relativeHomology_empty (A : Set X) (n : ℕ) :
    IsIso (relativeHomology.fromAbsolute R A ∅ (Set.empty_subset A) n) :=
  HomologicalComplex.isIso_homologyMap_cokernel_π_of_isZero_X _ (fun i =>
    isZero_singularChainComplexFunctor_X_of_isEmpty _ (TopCat.of (∅ : Set X)) i) n

/-- In every degree the sequence `0 → S_n(B; R) → S_n(A; R) → S_n(A, B; R) → 0` of chains is
short exact. -/
theorem shortExact_chains (A B : Set X) (h : B ⊆ A) (n : ℕ) :
    ((pairShortComplex R A B h).map (HomologicalComplex.eval _ _ n)).ShortExact :=
  (pairShortComplex_shortExact R A B h).map_of_exact (HomologicalComplex.eval _ _ n)

/-- The relative homology `H_n(A, B; R)` is the homology of a complex of free modules: the
relative chains `S_n(A, B; R)` have as a basis the images of the singular `n`-simplices of `A`
whose image is not contained in `B`. -/
theorem relativeHomology_eq_homology_and_exists_basis (A B : Set X) (h : B ⊆ A) (n : ℕ) :
    relativeHomology R A B h n = (relativeChainComplex R A B h).homology n ∧
      ∃ b : Module.Basis {s : C(stdSimplex ℝ (Fin (n + 1)), A) // ¬ ∀ x, (s x : X) ∈ B} R
          ((relativeChainComplex R A B h).X n),
        ∀ s, b s = ((toRelativeChainComplex R A B h).f n).hom
          (singularChainComplexB.ofSimplex R n s.1) :=
  ⟨rfl, relativeChainComplex.exists_basis R A B h n⟩

/-- The relative homology `H_n(A, B; R)` is the homology of the third term of a sequence
`0 → S_*(B; R) → S_*(A; R) → S_*(A, B; R) → 0` of chain complexes that is short exact, in every
degree `m` as a sequence of modules of chains. -/
theorem relativeHomology_eq_homology_and_shortExact_chains (A B : Set X) (h : B ⊆ A) (n m : ℕ) :
    relativeHomology R A B h n = (pairShortComplex R A B h).X₃.homology n ∧
      (pairShortComplex R A B h).f = inclusionChainMap R A B h ∧
      ((pairShortComplex R A B h).map (HomologicalComplex.eval _ _ m)).ShortExact :=
  ⟨rfl, rfl, (pairShortComplex_shortExact R A B h).map_of_exact (HomologicalComplex.eval _ _ m)⟩

/-- The long sequence of the pair is exact at `H_n(A)`. -/
theorem exact_relativeHomology_at_absolute (A B : Set X) (h : B ⊆ A) (n : ℕ) :
    ∃ w, (ShortComplex.mk (HomologicalComplex.homologyMap (inclusionChainMap R A B h) n)
      (relativeHomology.fromAbsolute R A B h n) w).Exact :=
  ⟨_, (pairShortComplex_shortExact R A B h).homology_exact₂ n⟩

/-- The long sequence of the pair is exact at `H_{n+1}(A, B)`. -/
theorem exact_relativeHomology_at_relative (A B : Set X) (h : B ⊆ A) (n : ℕ) :
    ∃ w, (ShortComplex.mk (relativeHomology.fromAbsolute R A B h (n + 1))
      (relativeHomology.boundary R A B h n) w).Exact :=
  ⟨_, (pairShortComplex_shortExact R A B h).homology_exact₃ (n + 1) n rfl⟩

/-- The long sequence of the pair is exact at `H_n(B)`. -/
theorem exact_relativeHomology_at_subspace (A B : Set X) (h : B ⊆ A) (n : ℕ) :
    ∃ w, (ShortComplex.mk (relativeHomology.boundary R A B h n)
      (HomologicalComplex.homologyMap (inclusionChainMap R A B h) n) w).Exact :=
  ⟨_, (pairShortComplex_shortExact R A B h).homology_exact₁ (n + 1) n rfl⟩

/-- The long sequence of the pair ends with a surjection `H_0(A) → H_0(A, B)`. -/
theorem surjective_fromAbsolute_relativeHomology_zero (A B : Set X) (h : B ⊆ A) :
    Function.Surjective (relativeHomology.fromAbsolute R A B h 0).hom :=
  have : Epi (relativeHomology.fromAbsolute R A B h 0) :=
    (pairShortComplex_shortExact R A B h).epi_homologyMap_g_zero
  (ModuleCat.epi_iff_surjective _).1 inferInstance

/-- The homology of a point, as the relative homology of the pair `(point, ∅)`, is `R` in
degree `0`. -/
theorem nonempty_relativeHomology_punit_zero_linearEquiv :
    Nonempty (relativeHomology R (Set.univ : Set PUnit.{u + 1}) ∅ (Set.empty_subset _) 0
      ≃ₗ[R] R) := by
  have := isIso_fromAbsolute_relativeHomology_empty R (Set.univ : Set PUnit.{u + 1}) 0
  exact ⟨(asIso (relativeHomology.fromAbsolute R (Set.univ : Set PUnit.{u + 1}) ∅
      (Set.empty_subset _) 0)).toLinearEquiv.symm.trans
    ((singularHomologyZeroLinearEquivOfPathConnected (ModuleCat.of R (ULift.{u} R))
      (Set.univ : Set PUnit.{u + 1})).trans ULift.moduleEquiv)⟩

/-- The relative homology of the pair `(point, ∅)` vanishes in positive degrees. -/
theorem isZero_relativeHomology_punit_succ (n : ℕ) :
    IsZero (relativeHomology R (Set.univ : Set PUnit.{u + 1}) ∅ (Set.empty_subset _) (n + 1)) := by
  have := isIso_fromAbsolute_relativeHomology_empty R (Set.univ : Set PUnit.{u + 1}) (n + 1)
  exact IsZero.of_iso (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ (n + 1)
      (ModuleCat.of R (ULift.{u} R)) (TopCat.of (Set.univ : Set PUnit.{u + 1})) n.succ_ne_zero)
    (asIso (relativeHomology.fromAbsolute R (Set.univ : Set PUnit.{u + 1}) ∅
      (Set.empty_subset _) (n + 1))).symm

/-- The map induced on relative homology by the identity is the identity. -/
theorem relativeHomology_map_id (A B : Set X) (h : B ⊆ A) (n : ℕ) :
    relativeHomology.map R (ContinuousMap.id X) h h (Set.mapsTo_id A) (Set.mapsTo_id B) n =
      𝟙 _ := by
  have key : relativeChainMap R (ContinuousMap.id X) h h (Set.mapsTo_id A) (Set.mapsTo_id B) =
      𝟙 _ := by
    have : Epi (toRelativeChainComplex R A B h) :=
      inferInstanceAs (Epi (cokernel.π (inclusionChainMap R A B h)))
    refine (cancel_epi (toRelativeChainComplex R A B h)).1 ((cokernel.π_desc _ _ _).trans ?_)
    have h1 : singularChainMap R (restrictPair (ContinuousMap.id X) (Set.mapsTo_id A)) = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    rw [h1, Category.id_comp, Category.comp_id]
    rfl
  exact (congrArg (fun φ => HomologicalComplex.homologyMap φ n) key).trans
    (HomologicalComplex.homologyMap_id _ _)

/-- The chain map of a composite is the composite of the chain maps. -/
theorem singularChainMap_comp_eq (f : C(X, Y)) (g : C(Y, Z)) :
    singularChainMap R (g.comp f) = singularChainMap R f ≫ singularChainMap R g :=
  CategoryTheory.Functor.map_comp _ _ _

/-- The map induced on relative homology by a composite is the composite of the induced maps. -/
theorem relativeHomology_map_comp (f : C(X, Y)) (g : C(Y, Z)) {A B : Set X} {A' B' : Set Y}
    {A'' B'' : Set Z} (h : B ⊆ A) (h' : B' ⊆ A') (h'' : B'' ⊆ A'') (hA : Set.MapsTo f A A')
    (hB : Set.MapsTo f B B') (hA' : Set.MapsTo g A' A'') (hB' : Set.MapsTo g B' B'') (n : ℕ) :
    relativeHomology.map R (g.comp f) h h'' (hA'.comp hA) (hB'.comp hB) n =
      relativeHomology.map R f h h' hA hB n ≫ relativeHomology.map R g h' h'' hA' hB' n := by
  have key : relativeChainMap R (g.comp f) h h'' (hA'.comp hA) (hB'.comp hB) =
      relativeChainMap R f h h' hA hB ≫ relativeChainMap R g h' h'' hA' hB' := by
    have : Epi (toRelativeChainComplex R A B h) :=
      inferInstanceAs (Epi (cokernel.π (inclusionChainMap R A B h)))
    refine (cancel_epi (toRelativeChainComplex R A B h)).1 ((cokernel.π_desc _ _ _).trans ?_)
    have h1 : singularChainMap R ((restrictPair g hA').comp (restrictPair f hA)) =
        singularChainMap R (restrictPair f hA) ≫ singularChainMap R (restrictPair g hA') :=
      singularChainMap_comp_eq R _ _
    have h2 : toRelativeChainComplex R A B h ≫ relativeChainMap R f h h' hA hB =
        singularChainMap R (restrictPair f hA) ≫ toRelativeChainComplex R A' B' h' :=
      cokernel.π_desc _ _ _
    have h3 : toRelativeChainComplex R A' B' h' ≫ relativeChainMap R g h' h'' hA' hB' =
        singularChainMap R (restrictPair g hA') ≫ toRelativeChainComplex R A'' B'' h'' :=
      cokernel.π_desc _ _ _
    rw [reassoc_of% h2, h3]
    exact (congrArg (· ≫ toRelativeChainComplex R A'' B'' h'') h1).trans (Category.assoc _ _ _)
  exact (congrArg (fun φ => HomologicalComplex.homologyMap φ n) key).trans
    (HomologicalComplex.homologyMap_comp _ _ _)

/-- The connecting map of the long exact sequence is natural in maps of pairs. -/
theorem boundary_comp_homologyMap (f : C(X, Y)) {A B : Set X} {A' B' : Set Y} (h : B ⊆ A)
    (h' : B' ⊆ A') (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') (n : ℕ) :
    relativeHomology.boundary R A B h n ≫
        HomologicalComplex.homologyMap (singularChainMap R (restrictPair f hB)) n =
      relativeHomology.map R f h h' hA hB (n + 1) ≫ relativeHomology.boundary R A' B' h' n :=
  relativeHomology.boundary_naturality R f h h' hA hB n

/-- Excision: if the closure of `Z` in `A` lies in the interior of `B` in `A`, then the inclusion
of the pair `(A \ Z, B \ Z)` into `(A, B)` induces isomorphisms on relative homology. -/
theorem isIso_map_relativeHomology_sdiff {A B Z O : Set X} (h : B ⊆ A) (hO : IsOpen O)
    (hZO : closure Z ∩ A ⊆ O) (hOB : O ∩ A ⊆ B) (n : ℕ) :
    IsIso (relativeHomology.map R (ContinuousMap.id X)
      (Set.sdiff_subset_sdiff_left h : B \ Z ⊆ A \ Z) h (fun _ hx => hx.1) (fun _ hx => hx.1) n) :=
  relativeHomology.isIso_map_excision R h hO hZO hOB n

/-- The relative homology of the pairs `(X, A)` is that of the functor of pairs
`TopCat.relativeSingularHomologyFunctor`, which uses normalized chains: the two are isomorphic, and
the isomorphisms commute with the maps of the inclusions of pairs `(X, A) → (X, B)`. -/
theorem exists_iso_relativeSingularHomologyFunctor (R : Type u) [CommRing R] (X : TopCat.{u})
    (n : ℕ) :
    ∃ e : ∀ A : Set X, (TopCat.relativeSingularHomologyFunctor R (n : ℤ)).obj (TopCat.pair X A) ≅
        relativeHomology R (Set.univ : Set X) A (Set.subset_univ A) n,
      ∀ {A B : Set X} (h : A ⊆ B),
        (TopCat.relativeSingularHomologyFunctor R (n : ℤ)).map (TopCat.pairRestrict X h) ≫
            (e B).hom =
          (e A).hom ≫ relativeHomology.map R (ContinuousMap.id X) (Set.subset_univ A)
            (Set.subset_univ B) (Set.mapsTo_univ _ _) (fun _ hx => h hx) n :=
  ⟨fun A => TopCat.relativeSingularHomologyPairIso R X A n,
    fun h => TopCat.relativeSingularHomologyPairIso_hom_naturality R X h n⟩

/-- The two end points of the unit interval lie in it. -/
theorem endpoints_subset_Icc : ({0, 1} : Set ℝ) ⊆ Set.Icc 0 1 := by
  rintro x (rfl | rfl) <;> simp

/-- The first relative homology of the unit interval modulo its two end points is free of rank
one: `H_1([0, 1], {0, 1}; R) ≃ R`. -/
theorem nonempty_relativeHomology_Icc_endpoints_one_linearEquiv :
    Nonempty (relativeHomology R (Set.Icc (0 : ℝ) 1) {0, 1} endpoints_subset_Icc 1 ≃ₗ[R] R) := by
  have hc : ContractibleSpace (Set.Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have hp : PathConnectedSpace (Set.Icc (0 : ℝ) 1) :=
    isPathConnected_iff_pathConnectedSpace.1 ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  have hA : IsZero ((singularChainComplexB R (Set.Icc (0 : ℝ) 1)).homology 1) :=
    isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of R (ULift.{0} R))
      one_ne_zero (Set.Icc (0 : ℝ) 1)
  have hK := (pairShortComplex_shortExact R (Set.Icc (0 : ℝ) 1) {0, 1}
    endpoints_subset_Icc).isLimitKernelForkδ 1 0 rfl hA
    ((TopCat.of (Set.Icc (0 : ℝ) 1)).singularHomology₀ε (ModuleCat.of R (ULift.{0} R)))
    (inferInstance : Mono ((TopCat.of (Set.Icc (0 : ℝ) 1)).singularHomology₀ε
      (ModuleCat.of R (ULift.{0} R))))
  obtain ⟨i, w, ⟨hi⟩⟩ := exists_isLimit_kernelFork_singularHomology₀ε
    (TopCat.of (({0, 1} : Set ℝ) : Type)) (ModuleCat.of R (ULift.{0} R))
    (a := ZerothHomotopy.mk ⟨0, by simp⟩) (b := ZerothHomotopy.mk ⟨1, by simp⟩)
    (fun hab => by
      have := ZerothHomotopy.mk_injective_of_totallyDisconnectedSpace hab
      simp at this)
    (fun c => by
      induction c using ZerothHomotopy.rec with
      | mk x =>
        obtain ⟨x, rfl | rfl⟩ := x
        · exact Or.inl rfl
        · exact Or.inr rfl)
  obtain ⟨e⟩ := KernelFork.nonempty_iso_of_isLimit
    (singularHomologyFunctor_map_singularHomology₀ε (TopCat.ofHom (restrictPair
      (ContinuousMap.id ℝ) (fun _ hx => endpoints_subset_Icc hx))) (ModuleCat.of R (ULift.{0} R)))
    hK hi
  exact ⟨e.toLinearEquiv.trans ULift.moduleEquiv⟩

/-- The relative homology of the unit interval modulo its end points vanishes in every degree
other than `1`. -/
theorem isZero_relativeHomology_Icc_endpoints_of_ne_one (n : ℕ) (hn : n ≠ 1) :
    IsZero (relativeHomology R (Set.Icc (0 : ℝ) 1) {0, 1} endpoints_subset_Icc n) := by
  have hc : ContractibleSpace (Set.Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have hp : PathConnectedSpace (Set.Icc (0 : ℝ) 1) :=
    isPathConnected_iff_pathConnectedSpace.1 ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  have hS := pairShortComplex_shortExact R (Set.Icc (0 : ℝ) 1) {0, 1} endpoints_subset_Icc
  have hA : ∀ m : ℕ, IsZero ((singularChainComplexB R (Set.Icc (0 : ℝ) 1)).homology (m + 1)) :=
    fun m => isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of R (ULift.{0} R))
      m.succ_ne_zero (Set.Icc (0 : ℝ) 1)
  match n, hn with
  | 0, _ =>
    have : Nonempty (({0, 1} : Set ℝ) : Type) := ⟨⟨0, by simp⟩⟩
    refine hS.isZero_homology_X₃_zero ?_
    have h2 := singularHomologyFunctor_map_singularHomology₀ε (TopCat.ofHom (restrictPair
      (ContinuousMap.id ℝ) (fun _ hx => endpoints_subset_Icc hx))) (ModuleCat.of R (ULift.{0} R))
    have h3 := TopCat.epi_singularHomology₀ε_of_nonempty (TopCat.of (({0, 1} : Set ℝ) : Type))
      (ModuleCat.of R (ULift.{0} R))
    rw [← h2] at h3
    have h4 : Epi (((singularHomologyFunctor (ModuleCat.{v} R) 0).obj
        (ModuleCat.of R (ULift.{0} R))).map (TopCat.ofHom (restrictPair (ContinuousMap.id ℝ)
          (fun _ hx => endpoints_subset_Icc hx)))) := (epi_comp_iff_of_isIso _ _).1 h3
    exact h4
  | m + 2, _ =>
    exact IsZero.of_iso (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ (m + 1)
        (ModuleCat.of R (ULift.{0} R)) (TopCat.of (({0, 1} : Set ℝ) : Type)) m.succ_ne_zero)
      (hS.δIso (m + 2) (m + 1) rfl (hA (m + 1)) (hA m))

/-- Link. On the pairs `(X, A)` of a space and a subspace the functor
`TopCat.relativeSingularHomologyFunctor`, which is the homology of normalized chains, takes the
values `H_n(X, A; R)`, with the maps that the inclusions of subspaces induce. -/
theorem exists_relativeSingularHomologyFunctor_obj_pair_iso (R : Type u) [CommRing R]
    (X : TopCat.{u}) (n : ℕ) :
    ∃ e : ∀ A : Set X, (TopCat.relativeSingularHomologyFunctor R n).obj (TopCat.pair X A) ≅
        relativeHomology R Set.univ A (Set.subset_univ A) n,
      ∀ (A B : Set X) (h : A ⊆ B),
        (TopCat.relativeSingularHomologyFunctor R n).map (TopCat.pairRestrict X h) ≫ (e B).hom =
          (e A).hom ≫ relativeHomology.map R (ContinuousMap.id X) (Set.subset_univ A)
            (Set.subset_univ B) (Set.mapsTo_univ _ _) (fun _ hx => h hx) n :=
  ⟨fun A => TopCat.relativeSingularHomologyPairIso R X A n, fun _ _ h =>
    TopCat.relativeSingularHomologyPairIso_hom_naturality R X h n⟩

end AlgebraicTopology.RelativeHomologySanity
