/-
The restriction of the cohomology of a realisation to the stages of the filtration by cells.
-/
import Canon.Lemmas.Burnside.RealizationCellular
import Canon.Lemmas.Burnside.RealizationCells
import Canon.Lemmas.Burnside.RealizationVanishing

/-!
# Classes of a realisation on the stages of its filtration by cells

The quotient of the stages `m + 1` and `m` of the filtration by cells of the realisation of a
`k`-dimensional spatial refinement has cohomology in the degree `k + m` only.  So restriction to
the stage `m + 1` is injective in the degree `k + m`, its image consists of the classes killed by
the connecting homomorphism, and every class of that degree comes from the cells.

## Main results

* `Burnside.SpatialRefinement.injective_skeletonRestriction`,
  `Burnside.SpatialRefinement.exists_skeletonRestriction_eq_iff`: the restriction to a stage.
* `Burnside.SpatialRefinement.representsCellular_iff`: cellular cochains in coordinates of the
  cells.
* `Burnside.SpatialRefinement.surjective_levelMap`, `Burnside.SpatialRefinement.ker_levelMap`:
  the classes of the cells on a stage.
-/

universe u v w

open CategoryTheory HomotopyCoherentDiagram AlgebraicTopology

namespace Burnside

namespace SpatialRefinement

variable (S : Type u) [CommRing S] (M : Type v) [AddCommGroup M] [Module S M] {n k : ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{w}}

/-- The restriction of a class of the realisation to the part over a set of vertices that is
all of the cube is bijective. -/
theorem bijective_pointedMap_restrictHocolimMap_univ (R : SpatialRefinement F k)
    {U : Set (Cube n)} (hU : IsConvex U) (h : IsRestrictable U Set.univ) (hU' : U = Set.univ)
    (q : ℕ) :
    Function.Bijective
      (CubePlus.restrictCohomologyMap S M R.diagram hU isConvex_univ h q) := by
  subst hU'
  refine ⟨fun x y hxy => ?_, fun x => ⟨x, CubePlus.restrictCohomologyMap_self S M _ hU h q x⟩⟩
  rwa [CubePlus.restrictCohomologyMap_self, CubePlus.restrictCohomologyMap_self] at hxy

/-- The restriction of a class of the space of the realisation to the stage `m` of the
filtration by cells. -/
noncomputable def skeletonRestriction (R : SpatialRefinement F k) (m q : ℕ) :
    relativeCohomology S R.realization.space.right M {R.realization.space.pt} q →ₗ[S]
      CubePlus.restrictCohomology S M R.diagram (Cube.below n m)
        (Cube.isCofibreTriple_below n m).isConvex_left q :=
  relativeCohomology.pointedMap S M q (R.skeletonInclusion m)
    (CubePlus.restrictHocolimUnivHomeomorph_pt R.diagram)

/-- The restriction to the stage `m` is the restriction to the stage `m + 1` followed by the
restriction between the two stages. -/
theorem skeletonRestriction_apply (R : SpatialRefinement F k) (m q : ℕ)
    (z : relativeCohomology S R.realization.space.right M {R.realization.space.pt} q) :
    CubePlus.restrictCohomologyMap S M R.diagram (Cube.isCofibreTriple_below n m).isConvex_left
        (Cube.isCofibreTriple_below n m).isConvex
        (Cube.isCofibreTriple_below n m).isRestrictable_left q
        (R.skeletonRestriction S M (m + 1) q z) =
      R.skeletonRestriction S M m q z :=
  relativeCohomology.pointedMap_pointedMap_of_eq S M q _ _ _ _ _ _
    (fun a => congrArg (CubePlus.restrictHocolimUnivHomeomorph R.diagram)
      (CubePlus.restrictHocolimMap_restrictHocolimMap R.diagram _ _ _ _ _ _
        (fun _ hc => (Cube.isCofibreTriple_below n m).subset_left hc.1) a)) z

/-- The restriction to a stage that contains every vertex is bijective. -/
theorem bijective_skeletonRestriction_of_lt (R : SpatialRefinement F k) {m : ℕ} (hm : n < m)
    (q : ℕ) : Function.Bijective (R.skeletonRestriction S M m q) := by
  have hr : IsRestrictable (Cube.below n m) Set.univ := fun _ _ hxy hx _ =>
    ⟨trivial, Cube.mem_below.2
      (lt_of_le_of_lt (Cube.weight_le_of_hom hxy.some) (Cube.mem_below.1 hx))⟩
  have h : ∀ z, R.skeletonRestriction S M m q z =
      CubePlus.restrictCohomologyMap S M R.diagram _ isConvex_univ hr q
        (relativeCohomology.pointedMap S M q
          ⟨CubePlus.restrictHocolimUnivHomeomorph R.diagram,
            (CubePlus.restrictHocolimUnivHomeomorph R.diagram).continuous⟩
          (CubePlus.restrictHocolimUnivHomeomorph_pt R.diagram) z) := fun z =>
    (relativeCohomology.pointedMap_pointedMap_of_eq S M q _ _ _ _ _ _ (fun _ => rfl) z).symm
  rw [show (R.skeletonRestriction S M m q : _ → _) = _ from funext h]
  exact (R.bijective_pointedMap_restrictHocolimMap_univ S M _ hr
    (Set.eq_univ_of_forall fun v => Cube.mem_below.2 (lt_of_le_of_lt v.weight_le hm)) q).comp
    (relativeCohomology.bijective_pointedMap_of_homeomorph S M q _
      (CubePlus.restrictHocolimUnivHomeomorph_pt R.diagram))

/-- The quotient of two stages of the filtration by cells has cohomology in one degree. -/
theorem subsingleton_restrictCohomology_level (R : SpatialRefinement F k) (m i : ℕ)
    (hi : i ≠ k + m) :
    Subsingleton (CubePlus.restrictCohomology S M R.diagram (Cube.level n m)
      (Cube.isCofibreTriple_below n m).isConvex_right i) := by
  have : ∀ v : ↥(Cube.level n m), Subsingleton (CubePlus.restrictCohomology S M R.diagram {v.1}
      (Cube.isConvex_singleton v.1) i) := fun v =>
    R.subsingleton_restrictCohomology_singleton S M v.1 i (by rw [Cube.mem_level.1 v.2]; exact hi)
  exact (CubePlus.restrictCohomologyVertexEquiv S M R.hasCofibreSequences_diagram
    (Cube.isAntichain_level n m) i).injective.subsingleton

/-- The first stage of the filtration by cells is a point. -/
theorem subsingleton_restrictCohomology_below_zero (R : SpatialRefinement F k) (i : ℕ) :
    Subsingleton (CubePlus.restrictCohomology S M R.diagram (Cube.below n 0)
      (Cube.isCofibreTriple_below n 0).isConvex_left i) :=
  CubePlus.subsingleton_restrictCohomology_of_eq_empty S M R.diagram _
    (Set.eq_empty_of_forall_notMem fun _ hv => Nat.not_lt_zero _ (Cube.mem_below.1 hv)) i

/-- Every class of the stage `m + 1` in the degree `k + m` comes from the cells. -/
theorem surjective_levelMap (R : SpatialRefinement F k) (m : ℕ) :
    Function.Surjective (CubePlus.restrictCohomologyMap S M R.diagram
      (Cube.isCofibreTriple_below n m).isConvex (Cube.isCofibreTriple_below n m).isConvex_right
      (Cube.isCofibreTriple_below n m).isRestrictable_right (k + m)) :=
  FilteredCohomology.surjective_j (R := S)
    (A := fun m i => CubePlus.restrictCohomology S M R.diagram (Cube.below n m)
      (Cube.isCofibreTriple_below n m).isConvex_left i)
    (E := fun m i => CubePlus.restrictCohomology S M R.diagram (Cube.level n m)
      (Cube.isCofibreTriple_below n m).isConvex_right i)
    (j := fun m i => CubePlus.restrictCohomologyMap S M R.diagram
      (Cube.isCofibreTriple_below n m).isConvex (Cube.isCofibreTriple_below n m).isConvex_right
      (Cube.isCofibreTriple_below n m).isRestrictable_right i)
    (r := fun m i => CubePlus.restrictCohomologyMap S M R.diagram
      (Cube.isCofibreTriple_below n m).isConvex_left (Cube.isCofibreTriple_below n m).isConvex
      (Cube.isCofibreTriple_below n m).isRestrictable_left i)
    (k := k)
    (fun m i => CubePlus.exact_restrictCohomologyMap_restrictCohomologyMap S M
      R.hasCofibreSequences_diagram (Cube.isCofibreTriple_below n m) i)
    (R.subsingleton_restrictCohomology_below_zero S M)
    (R.subsingleton_restrictCohomology_level S M) m

/-- The classes of the cells that vanish on the stage `m + 1` are the cellular coboundaries. -/
theorem ker_levelMap (R : SpatialRefinement F k) (m : ℕ) :
    LinearMap.ker (CubePlus.restrictCohomologyMap S M R.diagram
      (Cube.isCofibreTriple_below n m).isConvex (Cube.isCofibreTriple_below n m).isConvex_right
      (Cube.isCofibreTriple_below n m).isRestrictable_right (k + m)) =
    FilteredCohomology.coboundaries
      (C := fun m => CubePlus.restrictCohomology S M R.diagram (Cube.level n m)
        (Cube.isCofibreTriple_below n m).isConvex_right (k + m))
      (fun m => CubePlus.cellularDifferential S M R.hasCofibreSequences_diagram m (k + m)) m :=
  FilteredCohomology.ker_j (R := S)
    (A := fun m i => CubePlus.restrictCohomology S M R.diagram (Cube.below n m)
      (Cube.isCofibreTriple_below n m).isConvex_left i)
    (E := fun m i => CubePlus.restrictCohomology S M R.diagram (Cube.level n m)
      (Cube.isCofibreTriple_below n m).isConvex_right i)
    (j := fun m i => CubePlus.restrictCohomologyMap S M R.diagram
      (Cube.isCofibreTriple_below n m).isConvex (Cube.isCofibreTriple_below n m).isConvex_right
      (Cube.isCofibreTriple_below n m).isRestrictable_right i)
    (r := fun m i => CubePlus.restrictCohomologyMap S M R.diagram
      (Cube.isCofibreTriple_below n m).isConvex_left (Cube.isCofibreTriple_below n m).isConvex
      (Cube.isCofibreTriple_below n m).isRestrictable_left i)
    (δ := fun m i => CubePlus.restrictConnecting S M R.hasCofibreSequences_diagram
      (Cube.isCofibreTriple_below n m) i)
    (k := k)
    (fun m i => CubePlus.exact_restrictCohomologyMap_restrictCohomologyMap S M
      R.hasCofibreSequences_diagram (Cube.isCofibreTriple_below n m) i)
    (fun m i => CubePlus.exact_restrictConnecting_restrictCohomologyMap S M
      R.hasCofibreSequences_diagram (Cube.isCofibreTriple_below n m) i)
    (R.subsingleton_restrictCohomology_below_zero S M)
    (R.subsingleton_restrictCohomology_level S M)
    (fun _ => CubePlus.injective_restrictCohomologyMap_zero S M R.hasCofibreSequences_diagram
      (Cube.isCofibreTriple_below n 0)) m

/-- The restriction between two consecutive stages of the filtration is injective outside the
degree of the cells between them. -/
theorem injective_restrict_below (R : SpatialRefinement F k) (m i : ℕ) (hi : i ≠ k + m) :
    Function.Injective (CubePlus.restrictCohomologyMap S M R.diagram
      (Cube.isCofibreTriple_below n m).isConvex_left (Cube.isCofibreTriple_below n m).isConvex
      (Cube.isCofibreTriple_below n m).isRestrictable_left i) := by
  have := R.subsingleton_restrictCohomology_level S M m i hi
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨w, rfl⟩ := (CubePlus.exact_restrictCohomologyMap_restrictCohomologyMap S M
    R.hasCofibreSequences_diagram (Cube.isCofibreTriple_below n m) i x).1 hx
  rw [Subsingleton.elim w 0, _root_.map_zero]

/-- The restriction between two consecutive stages of the filtration is surjective one degree
below those next to the cells between them. -/
theorem surjective_restrict_below (R : SpatialRefinement F k) (m i : ℕ) (hi : i + 1 ≠ k + m) :
    Function.Surjective (CubePlus.restrictCohomologyMap S M R.diagram
      (Cube.isCofibreTriple_below n m).isConvex_left (Cube.isCofibreTriple_below n m).isConvex
      (Cube.isCofibreTriple_below n m).isRestrictable_left i) := by
  have := R.subsingleton_restrictCohomology_level S M m (i + 1) hi
  exact fun a => (CubePlus.exact_restrictCohomologyMap_restrictConnecting S M
    R.hasCofibreSequences_diagram (Cube.isCofibreTriple_below n m) i a).1 (Subsingleton.elim _ _)

/-- Above the degree of its cells, restriction to a stage of the filtration is bijective in the
degree `k + m`, and restriction to the stage `m + 1` is injective. -/
theorem injective_skeletonRestriction (R : SpatialRefinement F k) (m : ℕ) :
    Function.Injective (R.skeletonRestriction S M (m + 1) (k + m)) := by
  suffices h : ∀ t m', n + 1 ≤ m' + t → m + 1 ≤ m' →
      Function.Injective (R.skeletonRestriction S M m' (k + m)) from
    h (n + 1) (m + 1) (by omega) le_rfl
  intro t
  induction t with
  | zero => exact fun m' h _ => (R.bijective_skeletonRestriction_of_lt S M (by omega) _).1
  | succ t ih =>
    intro m' ht hm x y hxy
    rw [← R.skeletonRestriction_apply S M m' (k + m) x,
      ← R.skeletonRestriction_apply S M m' (k + m) y] at hxy
    exact ih (m' + 1) (by omega) (by omega)
      (R.injective_restrict_below S M m' (k + m) (by omega) hxy)

/-- In the degree `k + m`, restriction to a stage of index greater than `m + 1` is
bijective. -/
theorem bijective_skeletonRestriction (R : SpatialRefinement F k) (m : ℕ) :
    Function.Bijective (R.skeletonRestriction S M (m + 2) (k + m)) := by
  suffices h : ∀ t m', n + 1 ≤ m' + t → m + 2 ≤ m' →
      Function.Bijective (R.skeletonRestriction S M m' (k + m)) from
    h (n + 1) (m + 2) (by omega) le_rfl
  intro t
  induction t with
  | zero => exact fun m' h _ => R.bijective_skeletonRestriction_of_lt S M (by omega) _
  | succ t ih =>
    intro m' ht hm
    have hb := Function.Bijective.comp
      ⟨R.injective_restrict_below S M m' (k + m) (by omega),
        R.surjective_restrict_below S M m' (k + m) (by omega)⟩
      (ih (m' + 1) (by omega) (by omega))
    rwa [show (⇑(R.skeletonRestriction S M m' (k + m)) : _ → _) = _ from
      funext fun z => (R.skeletonRestriction_apply S M m' (k + m) z).symm]

/-- A class of the stage `m + 1` in the degree `k + m` comes from the realisation exactly when
the connecting homomorphism kills it. -/
theorem exists_skeletonRestriction_eq_iff (R : SpatialRefinement F k) (m : ℕ)
    (b : CubePlus.restrictCohomology S M R.diagram (Cube.below n (m + 1))
      (Cube.isCofibreTriple_below n (m + 1)).isConvex_left (k + m)) :
    (∃ z, R.skeletonRestriction S M (m + 1) (k + m) z = b) ↔
      CubePlus.restrictConnecting S M R.hasCofibreSequences_diagram
        (Cube.isCofibreTriple_below n (m + 1)) (k + m) b = 0 := by
  have hex := CubePlus.exact_restrictCohomologyMap_restrictConnecting S M
    R.hasCofibreSequences_diagram (Cube.isCofibreTriple_below n (m + 1)) (k + m)
  constructor
  · rintro ⟨z, rfl⟩
    rw [← R.skeletonRestriction_apply S M]
    exact hex.apply_apply_eq_zero _
  · intro hb
    obtain ⟨b', rfl⟩ := (hex b).1 hb
    obtain ⟨z, rfl⟩ := (R.bijective_skeletonRestriction S M m).2 b'
    exact ⟨z, (R.skeletonRestriction_apply S M (m + 1) (k + m) z).symm⟩

/-- Two elements of `𝔽₂` that vanish together are equal. -/
theorem zmod_two_eq_of_zero_iff {a b : ZMod 2} (h : a = 0 ↔ b = 0) : a = b := by
  revert h
  revert a b
  decide

/-- The coordinates of the classes of the cells of weight `m`, for isomorphisms `τ` at the
vertices. -/
noncomputable abbrev cellCoordinates (R : SpatialRefinement F k)
    (τ : ∀ (m : ℕ) (v : Cube n), v.weight = m →
      (CubePlus.restrictCohomology (ZMod 2) (ZMod 2) R.diagram {v} (Cube.isConvex_singleton v)
        (k + m) ≃ₗ[ZMod 2] ((F.obj ⟨v⟩).carrier → ZMod 2))) (m : ℕ) :
    CubePlus.restrictCohomology (ZMod 2) (ZMod 2) R.diagram (Cube.level n m)
      (Cube.isCofibreTriple_below n m).isConvex_right (k + m) ≃ₗ[ZMod 2]
        CubeCochain.Cochain F (ZMod 2) m :=
  (CubePlus.restrictCohomologyVertexEquiv (ZMod 2) (ZMod 2) R.hasCofibreSequences_diagram
    (Cube.isAntichain_level n m) (k + m)).trans
      (LinearEquiv.piCongrRight fun v => τ m v.1 v.2)

/-- In the coordinates of cells given by exact vertex isomorphisms, a cochain represents a class
exactly when the class of its cells restricts to it. -/
theorem representsCellular_iff (R : SpatialRefinement F k) {m : ℕ}
    (τ : ∀ (m : ℕ) (v : Cube n), v.weight = m →
      (CubePlus.restrictCohomology (ZMod 2) (ZMod 2) R.diagram {v} (Cube.isConvex_singleton v)
        (k + m) ≃ₗ[ZMod 2] ((F.obj ⟨v⟩).carrier → ZMod 2)))
    (hτ : ∀ (m : ℕ) (v : Cube n) (hv : v.weight = m) (x : (F.obj ⟨v⟩).carrier) z,
      τ m v hv z x = 0 ↔ CubePlus.restrictCohomologyOfStrictMap (ZMod 2) (ZMod 2)
        (R.cellInclusion v x) (Cube.isConvex_singleton v) (k + m) z = 0)
    (c : CubeCochain.Cochain F (ZMod 2) m)
    (z : relativeCohomology (ZMod 2) R.realization.space.right (ZMod 2)
      {R.realization.space.pt} (k + m)) :
    R.RepresentsCellular m c z ↔
      R.skeletonRestriction (ZMod 2) (ZMod 2) (m + 1) (k + m) z =
        CubePlus.restrictCohomologyMap (ZMod 2) (ZMod 2) R.diagram
          (Cube.isCofibreTriple_below _ m).isConvex (Cube.isCofibreTriple_below _ m).isConvex_right
          (Cube.isCofibreTriple_below _ m).isRestrictable_right (k + m)
          ((R.cellCoordinates τ m).symm c) := by
  rw [R.representsCellular_iff_restrict]
  constructor
  · rintro ⟨w, hw, hwc⟩
    have hc : R.cellCoordinates τ m w = c := funext fun v => funext fun x =>
      zmod_two_eq_of_zero_iff ((hτ m v.1 v.2 x _).trans (hwc v x))
    rw [← hc, LinearEquiv.symm_apply_apply]
    exact hw.symm
  · intro h
    refine ⟨(R.cellCoordinates τ m).symm c, h.symm, fun v x => (hτ m v.1 v.2 x _).symm.trans ?_⟩
    exact iff_of_eq (congrArg (· = 0)
      (congrFun (congrFun ((R.cellCoordinates τ m).apply_symm_apply c) v) x))

end SpatialRefinement

end Burnside
