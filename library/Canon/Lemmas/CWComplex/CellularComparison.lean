/-
Cellular homology and singular homology of a finite-dimensional CW complex and of its coverings.
-/
import Canon.Lemmas.CWComplex.CellularBasis
import Canon.Lemmas.CWComplex.CellularChain
import Canon.Lemmas.CWComplex.EulerPoincare
import Canon.Lemmas.SingularHomology.Pair
import Canon.Lemmas.SingularHomology.PairExcision
import Canon.Lemmas.Torsion.Bridge
import Mathlib.Topology.CWComplex.Classical.Finite
import Canon.Lemmas.CWComplex.CellularComparison.Core

/-!
# Cellular homology is singular homology

For a finite-dimensional CW complex `X`, and for a covering `p : E → X` of it with a group of
deck transformations acting transitively on the fibres, the homology of the cellular chain
complex `Topology.RelCWComplex.cellularChainComplexB R p Set.univ` is the singular homology of
the total space: the relation `Topology.RelCWComplex.IsCellularRepresentative` between the two
is the graph of a linear equivalence.

The proof is the classical one.  The relative homology of the preimages of consecutive skeleta
is concentrated in the degree of the cells
(`Topology.RelCWComplex.relativeHomology_liftedSkeletonLT_succ`); hence the homology of the
preimage of the skeleton of the cells of dimension less than `n` vanishes from degree `n` on,
the homology in degree `n` of the preimage of the `(n + 1)`-skeleton is that of the whole
space, and the exact sequences of the pairs of consecutive skeleta identify it with the cycles
modulo the boundaries of the cellular chain complex.

## Main results

* `Topology.RelCWComplex.IsCellularRepresentative.add`, `.smul`,
  `Topology.RelCWComplex.isCellularRepresentative_zero`: the relation is linear.
* `Topology.RelCWComplex.existsUnique_isCellularRepresentative_of_isZero`: the relation is the
  graph of a bijection, for a filtration with relative homology concentrated in the degree of
  the cells.
* `Topology.RelCWComplex.exists_linearEquiv_isCellularRepresentative_id`,
  `Topology.RelCWComplex.exists_linearEquiv_isCellularRepresentative`: the linear equivalence
  for a finite-dimensional CW complex and for its coverings.
* `Topology.RelCWComplex.exists_basis_isCellularRepresentative_id`: a basis of the singular
  homology corresponds to a basis of the cellular homology.
-/

open CategoryTheory Limits Set Metric AlgebraicTopology

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X]

/-- The maps induced on homology by the inclusions of subsets `B ⊆ A ⊆ A'` compose. -/
theorem inclusionHomologyMap_comp {A' A B : Set X} (h : B ⊆ A) (h' : A ⊆ A') (n : ℕ) :
    inclusionHomologyMap R A B h n ≫ inclusionHomologyMap R A' A h' n =
      inclusionHomologyMap R A' B (h.trans h') n := by
  unfold inclusionHomologyMap
  rw [← HomologicalComplex.homologyMap_comp]
  congr 1
  unfold inclusionChainMap
  rw [← singularChainMap_comp]
  rfl

/-- The inclusion of a subset that is the whole space is bijective on homology. -/
theorem bijective_homologyMap_subtype_val_of_eq_univ (A : Set X) (hA : A = univ) (n : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap
      (singularChainMap R (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X))) n).hom := by
  subst hA
  have h1 := quasiIso_singularChainMap_of_homotopyEquiv R
    (⟨Subtype.val, continuous_subtype_val⟩ : C((univ : Set X), X))
    (Homeomorph.Set.univ X).toHomotopyEquiv (fun _ => rfl)
  have h2 : IsIso (HomologicalComplex.homologyMap
      (singularChainMap R (⟨Subtype.val, continuous_subtype_val⟩ : C((univ : Set X), X))) n) :=
    inferInstance
  exact ConcreteCategory.bijective_of_isIso _

/-- The map induced on homology by the inclusion of a subset `B` in the space factors through
the homology of any larger subset `A`. -/
theorem inclusionHomologyMap_comp_homologyMap_subtype_val {A B : Set X} (h : B ⊆ A) (n : ℕ) :
    inclusionHomologyMap R A B h n ≫ HomologicalComplex.homologyMap
        (singularChainMap R (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X))) n =
      HomologicalComplex.homologyMap
        (singularChainMap R (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))) n := by
  unfold inclusionHomologyMap inclusionChainMap
  rw [← HomologicalComplex.homologyMap_comp, ← singularChainMap_comp]
  rfl

end AlgebraicTopology

namespace Topology.RelCWComplex

section Comparison

variable (R : Type v) [CommRing R] {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]
  [T2Space X] [CWComplex (univ : Set X)] (p : E → X)

omit [TopologicalSpace E] in
/-- The preimage of the skeleton of the cells of dimension less than `0` is empty. -/
theorem liftedSkeletonLT_zero_eq_empty : liftedSkeletonLT p (univ : Set X) 0 = ∅ := by
  unfold liftedSkeletonLT
  rw [Nat.cast_zero, CWComplex.skeletonLT_zero_eq_empty, Set.preimage_empty]

/-- The image in the cellular chains of a homology class of the preimage of a skeleton is a
cycle of the cellular chain complex. -/
theorem isCycle_fromAbsolute (n : ℕ)
    (y : (singularChainComplexB R (liftedSkeletonLT p (univ : Set X) (n + 1))).homology n) :
    IsCycle R (cellularChainComplexB R p (univ : Set X)) n
      ((relativeHomology.fromAbsolute R (liftedSkeletonLT p (univ : Set X) (n + 1))
        (liftedSkeletonLT p (univ : Set X) n) (liftedSkeletonLT_subset_succ p univ n) n).hom
          y) := by
  rcases n with _ | m
  · exact isCycle_zero R _
  · refine (isCycle_succ_iff R m _).2 ?_
    rw [cellularChainComplex_dB]
    have h1 := relativeHomology.fromAbsolute_comp_boundary R
      (liftedSkeletonLT p (univ : Set X) (m + 2)) (liftedSkeletonLT p (univ : Set X) (m + 1))
      (liftedSkeletonLT_subset_succ p univ (m + 1)) m
    have h2 := congrArg (fun f => f.hom y) h1
    change (relativeHomology.fromAbsolute R _ _ (liftedSkeletonLT_subset_succ p univ m) m).hom
      ((relativeHomology.boundary R _ _ (liftedSkeletonLT_subset_succ p univ (m + 1)) m).hom
        ((relativeHomology.fromAbsolute R _ _
          (liftedSkeletonLT_subset_succ p univ (m + 1)) (m + 1)).hom y)) = 0
    have h3 : (relativeHomology.boundary R _ _ (liftedSkeletonLT_subset_succ p univ (m + 1))
        m).hom ((relativeHomology.fromAbsolute R _ _
          (liftedSkeletonLT_subset_succ p univ (m + 1)) (m + 1)).hom y) = 0 := h2
    rw [h3, map_zero]

/-- The zero classes of cellular and of singular homology correspond to each other. -/
theorem isCellularRepresentative_zero (n : ℕ) : IsCellularRepresentative R p n 0 0 :=
  ⟨0, (congrArg (cycleClass R (cellularChainComplexB R p (univ : Set X)) n)
    (map_zero _)).trans (cycleClass_zero R n), map_zero _⟩

variable {R p} in
/-- The correspondence between cellular and singular homology classes is additive. -/
theorem IsCellularRepresentative.add {n : ℕ}
    {a a' : (cellularChainComplexB R p (univ : Set X)).homology n}
    {ξ ξ' : (singularChainComplexB R E).homology n} (h : IsCellularRepresentative R p n a ξ)
    (h' : IsCellularRepresentative R p n a' ξ') :
    IsCellularRepresentative R p n (a + a') (ξ + ξ') := by
  obtain ⟨y, rfl, rfl⟩ := h
  obtain ⟨y', rfl, rfl⟩ := h'
  exact ⟨y + y', (congrArg (cycleClass R (cellularChainComplexB R p (univ : Set X)) n)
    (map_add _ y y')).trans (cycleClass_add R n _ _ (isCycle_fromAbsolute R p n y)
      (isCycle_fromAbsolute R p n y')), map_add _ y y'⟩

variable {R p} in
/-- The correspondence between cellular and singular homology classes is compatible with
multiplication by scalars. -/
theorem IsCellularRepresentative.smul {n : ℕ}
    {a : (cellularChainComplexB R p (univ : Set X)).homology n}
    {ξ : (singularChainComplexB R E).homology n} (r : R)
    (h : IsCellularRepresentative R p n a ξ) : IsCellularRepresentative R p n (r • a) (r • ξ) := by
  obtain ⟨y, rfl, rfl⟩ := h
  exact ⟨r • y, (congrArg (cycleClass R (cellularChainComplexB R p (univ : Set X)) n)
    (map_smul _ r y)).trans (cycleClass_smul R n r _ (isCycle_fromAbsolute R p n y)),
    map_smul _ r y⟩

variable {p}

/-- If the relative homology of consecutive lifted skeleta is concentrated in the degree of the
cells, the inclusion of a lifted skeleton in the next one is bijective on homology away from two
degrees. -/
theorem bijective_inclusionHomologyMap_liftedSkeletonLT
    (hrel : ∀ n k, k ≠ n → IsZero (relativeHomology R (liftedSkeletonLT p (univ : Set X) (n + 1))
      (liftedSkeletonLT p (univ : Set X) n) (liftedSkeletonLT_subset_succ p univ n) k))
    (m k : ℕ) (hk : k ≠ m) (hk1 : k + 1 ≠ m) :
    Function.Bijective (inclusionHomologyMap R (liftedSkeletonLT p (univ : Set X) (m + 1))
      (liftedSkeletonLT p (univ : Set X) m) (liftedSkeletonLT_subset_succ p univ m) k).hom := by
  have h1 := ModuleCat.isZero_iff_subsingleton.1 (hrel m k hk)
  have h2 := ModuleCat.isZero_iff_subsingleton.1 (hrel m (k + 1) hk1)
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun x => ?_⟩
  · obtain ⟨z, rfl⟩ := (relativeHomology.inclusionHomologyMap_eq_zero_iff R _ _
      (liftedSkeletonLT_subset_succ p univ m) k y).1 hy
    rw [Subsingleton.elim z 0, map_zero]
  · exact (relativeHomology.fromAbsolute_eq_zero_iff R _ _
      (liftedSkeletonLT_subset_succ p univ m) k x).1 (Subsingleton.elim _ _)

/-- If the relative homology of consecutive lifted skeleta is concentrated in the degree of the
cells, the homology of the preimage of the skeleton of the cells of dimension less than `n`
vanishes from degree `n` on. -/
theorem subsingleton_homology_liftedSkeletonLT
    (hrel : ∀ n k, k ≠ n → IsZero (relativeHomology R (liftedSkeletonLT p (univ : Set X) (n + 1))
      (liftedSkeletonLT p (univ : Set X) n) (liftedSkeletonLT_subset_succ p univ n) k))
    (n k : ℕ) (hk : n ≤ k) :
    Subsingleton ((singularChainComplexB R (liftedSkeletonLT p (univ : Set X) n)).homology k) := by
  induction n with
  | zero =>
    have hBe : IsEmpty ↥(liftedSkeletonLT p (univ : Set X) 0) :=
      Set.isEmpty_coe_sort.2 (liftedSkeletonLT_zero_eq_empty p)
    exact ModuleCat.isZero_iff_subsingleton.1 (ShortComplex.isZero_homology_of_isZero_X₂ _
      (isZero_singularChainComplexFunctor_X_of_isEmpty _
        (TopCat.of ↥(liftedSkeletonLT p (univ : Set X) 0)) k))
  | succ n ih =>
    have := ih (by omega)
    exact (bijective_inclusionHomologyMap_liftedSkeletonLT R hrel n k (by omega)
      (by omega)).2.subsingleton

/-- If the relative homology of consecutive lifted skeleta is concentrated in the degree of the
cells, the inclusion of the preimage of the skeleton of the cells of dimension at most `n + 1`
in the preimage of any larger skeleton is bijective on homology in degree `n`. -/
theorem bijective_inclusionHomologyMap_liftedSkeletonLT_add
    (hrel : ∀ n k, k ≠ n → IsZero (relativeHomology R (liftedSkeletonLT p (univ : Set X) (n + 1))
      (liftedSkeletonLT p (univ : Set X) n) (liftedSkeletonLT_subset_succ p univ n) k))
    (n d : ℕ) (h : liftedSkeletonLT p (univ : Set X) (n + 2) ⊆
      liftedSkeletonLT p (univ : Set X) (n + 2 + d)) :
    Function.Bijective (inclusionHomologyMap R (liftedSkeletonLT p (univ : Set X) (n + 2 + d))
      (liftedSkeletonLT p (univ : Set X) (n + 2)) h n).hom := by
  induction d with
  | zero =>
    have h1 : inclusionHomologyMap R (liftedSkeletonLT p (univ : Set X) (n + 2 + 0))
        (liftedSkeletonLT p (univ : Set X) (n + 2)) h n = 𝟙 _ := by
      unfold inclusionHomologyMap
      have h2 : inclusionChainMap R (liftedSkeletonLT p (univ : Set X) (n + 2 + 0))
          (liftedSkeletonLT p (univ : Set X) (n + 2)) h = 𝟙 _ := singularChainMap_id R
      rw [h2, HomologicalComplex.homologyMap_id]
    rw [h1]
    exact Function.bijective_id
  | succ d ih =>
    have h' : liftedSkeletonLT p (univ : Set X) (n + 2) ⊆
        liftedSkeletonLT p (univ : Set X) (n + 2 + d) := fun x hx =>
      Set.preimage_mono (skeletonLT_mono (by exact_mod_cast (by omega : n + 2 ≤ n + 2 + d))) hx
    have h1 := inclusionHomologyMap_comp R h' (liftedSkeletonLT_subset_succ p univ (n + 2 + d)) n
    have h2 := bijective_inclusionHomologyMap_liftedSkeletonLT R hrel (n + 2 + d) n (by omega)
      (by omega)
    have h3 : (inclusionHomologyMap R (liftedSkeletonLT p (univ : Set X) (n + 2 + (d + 1)))
        (liftedSkeletonLT p (univ : Set X) (n + 2)) h n).hom =
        (inclusionHomologyMap R (liftedSkeletonLT p (univ : Set X) (n + 2 + d + 1))
          (liftedSkeletonLT p (univ : Set X) (n + 2 + d))
          (liftedSkeletonLT_subset_succ p univ (n + 2 + d)) n).hom ∘ₗ
        (inclusionHomologyMap R (liftedSkeletonLT p (univ : Set X) (n + 2 + d))
          (liftedSkeletonLT p (univ : Set X) (n + 2)) h' n).hom := by
      rw [← ModuleCat.hom_comp, h1]
      rfl
    rw [h3]
    exact h2.comp (ih h')

/-- **Cellular and singular homology.**  Let `p : E → X` be a map to a CW complex such that
the relative homology of the preimages of consecutive skeleta is concentrated in the degree of
the cells, and such that the preimage of some skeleton is all of `E`.  Then the relation
`IsCellularRepresentative` between the homology of the cellular chain complex of `E` and the
singular homology of `E` is the graph of a bijection: every cellular class corresponds to
exactly one singular class, and every singular class to exactly one cellular class. -/
theorem existsUnique_isCellularRepresentative_of_isZero
    (hrel : ∀ n k, k ≠ n → IsZero (relativeHomology R (liftedSkeletonLT p (univ : Set X) (n + 1))
      (liftedSkeletonLT p (univ : Set X) n) (liftedSkeletonLT_subset_succ p univ n) k))
    (N : ℕ) (hN : liftedSkeletonLT p (univ : Set X) N = univ) (n : ℕ) :
    (∀ a, ∃! ξ, IsCellularRepresentative R p n a ξ) ∧
      ∀ ξ, ∃! a, IsCellularRepresentative R p n a ξ := by
  -- the map to the cellular chains is injective
  have hj : Function.Injective (relativeHomology.fromAbsolute R
      (liftedSkeletonLT p (univ : Set X) (n + 1)) (liftedSkeletonLT p (univ : Set X) n)
      (liftedSkeletonLT_subset_succ p univ n) n).hom := by
    have := subsingleton_homology_liftedSkeletonLT R hrel n n le_rfl
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨y, rfl⟩ := (relativeHomology.fromAbsolute_eq_zero_iff R _ _
      (liftedSkeletonLT_subset_succ p univ n) n x).1 hx
    rw [Subsingleton.elim y 0, map_zero]
  -- its values are cycles
  have hcyc := isCycle_fromAbsolute R p n
  -- and every cycle is a value
  have hsurj : ∀ z, IsCycle R (cellularChainComplexB R p (univ : Set X)) n z →
      ∃ y, (relativeHomology.fromAbsolute R (liftedSkeletonLT p (univ : Set X) (n + 1))
        (liftedSkeletonLT p (univ : Set X) n) (liftedSkeletonLT_subset_succ p univ n) n).hom
          y = z := by
    intro z hz
    rcases n with _ | m
    · have hBe : IsEmpty ↥(liftedSkeletonLT p (univ : Set X) 0) :=
        Set.isEmpty_coe_sort.2 (liftedSkeletonLT_zero_eq_empty p)
      exact (relativeHomology.bijective_fromAbsolute_of_isEmpty R
        (liftedSkeletonLT_subset_succ p univ 0) 0).2 z
    · have h1 := (isCycle_succ_iff R m z).1 hz
      rw [cellularChainComplex_dB] at h1
      have h2 : (relativeHomology.fromAbsolute R _ _ (liftedSkeletonLT_subset_succ p univ m)
          m).hom ((relativeHomology.boundary R _ _ (liftedSkeletonLT_subset_succ p univ (m + 1))
            m).hom z) = 0 := h1
      have := subsingleton_homology_liftedSkeletonLT R hrel m m le_rfl
      obtain ⟨y, hy⟩ := (relativeHomology.fromAbsolute_eq_zero_iff R _ _
        (liftedSkeletonLT_subset_succ p univ m) m _).1 h2
      rw [Subsingleton.elim y 0, map_zero] at hy
      exact (relativeHomology.boundary_eq_zero_iff R _ _
        (liftedSkeletonLT_subset_succ p univ (m + 1)) m z).1 hy.symm
  -- the differential is the connecting map followed by the map to the cellular chains
  have hd : ∀ w : (cellularChainComplexB R p (univ : Set X)).X (n + 1),
      ((cellularChainComplexB R p (univ : Set X)).d (n + 1) n).hom w =
        (relativeHomology.fromAbsolute R (liftedSkeletonLT p (univ : Set X) (n + 1))
          (liftedSkeletonLT p (univ : Set X) n) (liftedSkeletonLT_subset_succ p univ n) n).hom
          ((relativeHomology.boundary R (liftedSkeletonLT p (univ : Set X) (n + 2))
            (liftedSkeletonLT p (univ : Set X) (n + 1))
            (liftedSkeletonLT_subset_succ p univ (n + 1)) n).hom w) := by
    intro w
    rw [cellularChainComplex_dB]
    rfl
  -- the homology of the next skeleton is that of the whole space
  have hbig : liftedSkeletonLT p (univ : Set X) (n + 2 + N) = univ :=
    Set.eq_univ_of_univ_subset (hN ▸ Set.preimage_mono
      (skeletonLT_mono (by exact_mod_cast (by omega : N ≤ n + 2 + N))))
  have hsub : liftedSkeletonLT p (univ : Set X) (n + 2) ⊆
      liftedSkeletonLT p (univ : Set X) (n + 2 + N) := hbig ▸ Set.subset_univ _
  have hV1 := bijective_inclusionHomologyMap_liftedSkeletonLT_add R hrel n N hsub
  have hV2 := bijective_homologyMap_subtype_val_of_eq_univ R _ hbig n
  have hV := hV2.comp hV1
  have hv : ∀ y, (HomologicalComplex.homologyMap (singularChainMap R
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(liftedSkeletonLT p (univ : Set X) (n + 1), E))) n).hom y =
      (HomologicalComplex.homologyMap (singularChainMap R
        (⟨Subtype.val, continuous_subtype_val⟩ :
          C(liftedSkeletonLT p (univ : Set X) (n + 2 + N), E))) n).hom
        ((inclusionHomologyMap R _ _ hsub n).hom
          ((inclusionHomologyMap R _ _ (liftedSkeletonLT_subset_succ p univ (n + 1)) n).hom
            y)) := by
    intro y
    have h1 := inclusionHomologyMap_comp_homologyMap_subtype_val R
      ((liftedSkeletonLT_subset_succ p (univ : Set X) (n + 1)).trans hsub) n
    have h2 := inclusionHomologyMap_comp R (liftedSkeletonLT_subset_succ p (univ : Set X) (n + 1))
      hsub n
    rw [← h2] at h1
    exact (congrArg (fun f => f.hom y) h1).symm
  -- two classes of the skeleton agree in the whole space exactly when they differ by a boundary
  have hvker : ∀ y y', (HomologicalComplex.homologyMap (singularChainMap R
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(liftedSkeletonLT p (univ : Set X) (n + 1), E))) n).hom y =
      (HomologicalComplex.homologyMap (singularChainMap R
        (⟨Subtype.val, continuous_subtype_val⟩ :
          C(liftedSkeletonLT p (univ : Set X) (n + 1), E))) n).hom y' ↔
      ∃ w, (relativeHomology.boundary R (liftedSkeletonLT p (univ : Set X) (n + 2))
        (liftedSkeletonLT p (univ : Set X) (n + 1))
        (liftedSkeletonLT_subset_succ p univ (n + 1)) n).hom w = y - y' := by
    intro y y'
    rw [hv y, hv y']
    constructor
    · intro h
      have h' := hV.1 h
      exact (relativeHomology.inclusionHomologyMap_eq_zero_iff R _ _
        (liftedSkeletonLT_subset_succ p univ (n + 1)) n (y - y')).1
          (by rw [map_sub, h', sub_self])
    · rintro ⟨w, hw⟩
      have h0 := (relativeHomology.inclusionHomologyMap_eq_zero_iff R _ _
        (liftedSkeletonLT_subset_succ p univ (n + 1)) n (y - y')).2 ⟨w, hw⟩
      rw [map_sub, sub_eq_zero] at h0
      rw [h0]
  have hvsurj : ∀ ξ, ∃ y, (HomologicalComplex.homologyMap (singularChainMap R
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(liftedSkeletonLT p (univ : Set X) (n + 1), E))) n).hom y = ξ := by
    intro ξ
    obtain ⟨u, rfl⟩ := hV.2 ξ
    have := ModuleCat.isZero_iff_subsingleton.1 (hrel (n + 1) n (by omega))
    obtain ⟨y, rfl⟩ := (relativeHomology.fromAbsolute_eq_zero_iff R _ _
      (liftedSkeletonLT_subset_succ p univ (n + 1)) n u).1 (Subsingleton.elim _ _)
    exact ⟨y, hv y⟩
  -- the comparison
  have key : ∀ y y', cycleClass R (cellularChainComplexB R p (univ : Set X)) n
      ((relativeHomology.fromAbsolute R (liftedSkeletonLT p (univ : Set X) (n + 1))
        (liftedSkeletonLT p (univ : Set X) n) (liftedSkeletonLT_subset_succ p univ n) n).hom
          y) = cycleClass R (cellularChainComplexB R p (univ : Set X)) n
      ((relativeHomology.fromAbsolute R (liftedSkeletonLT p (univ : Set X) (n + 1))
        (liftedSkeletonLT p (univ : Set X) n) (liftedSkeletonLT_subset_succ p univ n) n).hom
          y') ↔
      (HomologicalComplex.homologyMap (singularChainMap R
        (⟨Subtype.val, continuous_subtype_val⟩ :
          C(liftedSkeletonLT p (univ : Set X) (n + 1), E))) n).hom y =
      (HomologicalComplex.homologyMap (singularChainMap R
        (⟨Subtype.val, continuous_subtype_val⟩ :
          C(liftedSkeletonLT p (univ : Set X) (n + 1), E))) n).hom y' := by
    intro y y'
    rw [cycleClass_eq_cycleClass_iff R n _ _ (hcyc y) (hcyc y'), hvker]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w, hj (((hd w).symm.trans hw).trans (map_sub _ y y').symm)⟩
    · rintro ⟨w, hw⟩
      exact ⟨w, (hd w).trans ((congrArg _ hw).trans (map_sub _ y y'))⟩
  refine ⟨fun a => ?_, fun ξ => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := exists_cycleClass R n a
    obtain ⟨y, rfl⟩ := hsurj z hz
    refine ⟨_, ⟨y, rfl, rfl⟩, ?_⟩
    rintro ξ' ⟨y', h1, rfl⟩
    exact (key y' y).1 h1
  · obtain ⟨y, rfl⟩ := hvsurj ξ
    refine ⟨_, ⟨y, rfl, rfl⟩, ?_⟩
    rintro a' ⟨y', rfl, h2⟩
    exact (key y' y).2 h2

/-- **Cellular and singular homology**, as a linear equivalence.  Under the hypotheses of
`existsUnique_isCellularRepresentative_of_isZero`, the relation `IsCellularRepresentative` is
the graph of a linear equivalence between the homology of the cellular chain complex of `E` and
the singular homology of `E`. -/
theorem exists_linearEquiv_isCellularRepresentative_of_isZero
    (hrel : ∀ n k, k ≠ n → IsZero (relativeHomology R (liftedSkeletonLT p (univ : Set X) (n + 1))
      (liftedSkeletonLT p (univ : Set X) n) (liftedSkeletonLT_subset_succ p univ n) k))
    (N : ℕ) (hN : liftedSkeletonLT p (univ : Set X) N = univ) (n : ℕ) :
    ∃ e : (cellularChainComplexB R p (univ : Set X)).homology n ≃ₗ[R]
        (singularChainComplexB R E).homology n,
      ∀ a ξ, IsCellularRepresentative R p n a ξ ↔ e a = ξ := by
  obtain ⟨h1, h2⟩ := existsUnique_isCellularRepresentative_of_isZero R hrel N hN n
  choose f hf hf' using h1
  choose g hg hg' using h2
  exact ⟨{ toFun := f
           map_add' := fun a a' => (hf' (a + a') _ ((hf a).add (hf a'))).symm
           map_smul' := fun r a => (hf' (r • a) _ ((hf a).smul r)).symm
           invFun := g
           left_inv := fun a => (hg' (f a) a (hf a)).symm
           right_inv := fun ξ => (hf' (g ξ) ξ (hg ξ)).symm },
    fun a ξ => ⟨fun h => (hf' a ξ h).symm, fun h => h ▸ hf a⟩⟩

end Comparison

section Skeleton

variable (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X] [T2Space X]
  [CWComplex (univ : Set X)] [RelCWComplex.FiniteDimensional (univ : Set X)]

/-- **Cellular homology is singular homology.**  For a finite-dimensional CW complex `X`, the
relation `IsCellularRepresentative` is the graph of a linear equivalence between the homology
of the cellular chain complex of `X` and the singular homology of `X`. -/
theorem exists_linearEquiv_isCellularRepresentative_id (n : ℕ) :
    ∃ e : (cellularChainComplexB R (id : X → X) (univ : Set X)).homology n ≃ₗ[R]
        (singularChainComplexB R X).homology n,
      ∀ a ξ, IsCellularRepresentative R (id : X → X) n a ξ ↔ e a = ξ := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set X)) (D := ∅))
  exact exists_linearEquiv_isCellularRepresentative_of_isZero R
    (fun m k hk => (relativeHomology_skeletonLT_succ R (univ : Set X) m).1 k hk) N
    (CWComplex.skeletonLT_eq_of_isEmpty_cell (univ : Set X) N hN) n

/-- For a finite-dimensional CW complex `X`, every basis of the singular homology of `X` in
degree `n` corresponds to a basis of the homology of the cellular chain complex. -/
theorem exists_basis_isCellularRepresentative_id (n : ℕ) {ι : Type*}
    (hS : Module.Basis ι R ((singularChainComplexB R X).homology n)) :
    ∃ hR : Module.Basis ι R
        ((cellularChainComplexB R (id : X → X) (univ : Set X)).homology n),
      ∀ j, IsCellularRepresentative R (id : X → X) n (hR j) (hS j) := by
  obtain ⟨e, he⟩ := exists_linearEquiv_isCellularRepresentative_id R (X := X) n
  refine ⟨hS.map e.symm, fun j => (he _ _).2 ?_⟩
  rw [Module.Basis.map_apply, LinearEquiv.apply_symm_apply]

end Skeleton

section Covering

variable (R : Type v) [CommRing R] {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]
  [T2Space X] [CWComplex (univ : Set X)] [RelCWComplex.FiniteDimensional (univ : Set X)]
  {p : E → X} {G : Type*} [Group G] [MulAction G E] [ContinuousConstSMul G E]

/-- **Cellular homology of a covering space is its singular homology.**  Let `p : E → X` be a
covering of a finite-dimensional CW complex whose group `G` of deck transformations acts
transitively on the fibres.  The relation `IsCellularRepresentative` is the graph of a linear
equivalence between the homology of the cellular chain complex of `E`, with the CW structure
lifted from `X`, and the singular homology of `E`. -/
theorem exists_linearEquiv_isCellularRepresentative (hp : IsQuotientCoveringMap p G)
    (f : Topology.CWComplex.FundamentalFamily p) (n : ℕ) :
    ∃ e : (cellularChainComplexB R p (univ : Set X)).homology n ≃ₗ[R]
        (singularChainComplexB R E).homology n,
      ∀ a ξ, IsCellularRepresentative R p n a ξ ↔ e a = ξ := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set X)) (D := ∅))
  refine exists_linearEquiv_isCellularRepresentative_of_isZero R
    (fun m k hk => (relativeHomology_liftedSkeletonLT_succ R hp f m).1 k hk) N ?_ n
  unfold liftedSkeletonLT
  rw [CWComplex.skeletonLT_eq_of_isEmpty_cell (univ : Set X) N hN, Set.preimage_univ]

end Covering

end Topology.RelCWComplex
