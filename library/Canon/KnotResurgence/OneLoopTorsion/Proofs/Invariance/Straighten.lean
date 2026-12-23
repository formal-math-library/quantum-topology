import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Prism
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Simplicial

/-!
# Small singular simplices pulled straight

A singular simplex of close points moves along straight lines to the affine simplex on the nearest
vertices of its corners, and a formal homotopy sorts these vertices.  The result is a map from
small chains to simplices with coefficients that commutes with boundaries and is homotopic to the
identity in the singular chains.

## Main definitions

* `SpineCalculus.Singular.straighten`, `SpineCalculus.Singular.LocalSystem.retract`

## Main results

* `SpineCalculus.Singular.LocalSystem.bdry_straightHomotopy`
* `SpineCalculus.Singular.LocalSystem.simplexBdry_retract`
* `SpineCalculus.Singular.LocalSystem.retract_support`
-/

noncomputable section

namespace SpineCalculus.Singular

open Finsupp SingularSubdivision TupleComplex AbstractSimplicialComplex SpineCalculus.Tuples

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X) {k : ℕ}

/-- The nearest vertices of the corners of a singular simplex. -/
def nearTuple (σ : C(Splx k, X)) : Fin (k + 1) → Fin T.numVertices :=
  fun i => near T (σ (vertices k i))

/-- The nearest vertices of the corners of a face. -/
theorem nearTuple_face (σ : C(Splx (k + 1), X)) (i : Fin (k + 2)) :
    nearTuple T (σ.comp (face k i)) = nearTuple T σ ∘ i.succAbove := by
  funext j
  show near T (σ (face k i (vertices k j))) = near T (σ (vertices (k + 1) (i.succAbove j)))
  rw [face_eq_affine, show affine (vertices (k + 1) ∘ i.succAbove) (vertices k j) =
    (vertices (k + 1) ∘ i.succAbove) j from affine_vertex _ j]
  rfl

/-- For a small simplex the nearest vertices lie in every closed face at each of its points. -/
theorem nearTuple_mem {σ : C(Splx k, X)} (hσ : IsSmall (nearSets T) σ) (p : Splx k)
    {s : Finset (Fin T.numVertices)} (hs : coords T (σ p) ∈ closedFace s) (i : Fin (k + 1)) :
    nearTuple T σ i ∈ s :=
  let ⟨_, hU, hσU⟩ := hσ
  near_mem_of_nearSets T hU (hσU ⟨_, rfl⟩) (hσU ⟨p, rfl⟩) hs

/-- For a small simplex the nearest vertices span a simplex of the triangulation. -/
theorem image_nearTuple_mem {σ : C(Splx k, X)} (hσ : IsSmall (nearSets T) σ) :
    Finset.univ.image (nearTuple T σ) ∈ T.faces := by
  obtain ⟨s, hs, hps⟩ := exists_coords_mem_closedFace T (σ (vertices k 0))
  exact T.down_closed s hs _
    (Finset.image_subset_iff.2 fun i _ => nearTuple_mem T hσ _ hps i)
    (Finset.univ_nonempty.image _)

/-- The simplex spanned by the nearest vertices. -/
def nearFace {σ : C(Splx k, X)} (hσ : IsSmall (nearSets T) σ) : T.faces :=
  ⟨Finset.univ.image (nearTuple T σ), image_nearTuple_mem T hσ⟩

/-- The nearest vertices are in the simplex they span. -/
theorem nearTuple_mem_nearFace {σ : C(Splx k, X)} (hσ : IsSmall (nearSets T) σ) (i : Fin (k + 1)) :
    nearTuple T σ i ∈ (nearFace T hσ : Finset (Fin T.numVertices)) :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-- The coordinates along the straight homotopy. -/
def straightCoords (σ : C(Splx k, X)) : C(prismSet k, Fin T.numVertices → ℝ) where
  toFun q :=
    (1 - ((prismCoords k q).2 : ℝ)) • coords T (σ (prismCoords k q).1) +
      ((prismCoords k q).2 : ℝ) • ∑ i, (prismCoords k q).1 i •
        (Pi.single (nearTuple T σ i) 1 : Fin T.numVertices → ℝ)
  continuous_toFun := by
    have h1 : Continuous fun q => ((prismCoords k q).2 : ℝ) :=
      continuous_subtype_val.comp (continuous_snd.comp (prismCoords k).continuous)
    have h2 : Continuous fun q => (prismCoords k q).1 :=
      continuous_fst.comp (prismCoords k).continuous
    exact ((continuous_const.sub h1).smul ((coords T).continuous.comp (σ.continuous.comp h2))).add
      (h1.smul (continuous_finsetSum _ fun i _ =>
        (((continuous_apply i).comp continuous_subtype_val).comp h2).smul continuous_const))

/-- The straight homotopy of a small simplex stays in every closed face at the point moved. -/
theorem straightCoords_mem_closedFace {σ : C(Splx k, X)} (hσ : IsSmall (nearSets T) σ)
    (q : prismSet k) {s : Finset (Fin T.numVertices)}
    (hps : coords T (σ (prismCoords k q).1) ∈ closedFace s) :
    straightCoords T σ q ∈ closedFace s := by
  refine (convex_closedFace s hps
    ((convex_closedFace s).sum_mem (fun i _ => (prismCoords k q).1.2.1 i)
      (stdSimplex.sum_eq_one _) fun i _ => ?_)
    (sub_nonneg.2 (prismCoords k q).2.2.2) (prismCoords k q).2.2.1 (sub_add_cancel _ _))
  exact single_mem_closedFace (nearTuple_mem T hσ _ hps i)

/-- The straight homotopy of a small simplex stays in the realisation. -/
theorem straightCoords_mem {σ : C(Splx k, X)} (hσ : IsSmall (nearSets T) σ) (q : prismSet k) :
    straightCoords T σ q ∈ T.complex.stdRealization :=
  let ⟨_, hs, hps⟩ := exists_coords_mem_closedFace T (σ (prismCoords k q).1)
  closedFace_subset_realization T.complex hs (straightCoords_mem_closedFace T hσ q hps)

open Classical in
/-- The straight homotopy; a simplex that is not small stays where it is. -/
def straighten (k : ℕ) (σ : C(Splx k, X)) : C(prismSet k, X) :=
  if h : IsSmall (nearSets T) σ then
    ⟨fun q => T.toHomeomorph ⟨straightCoords T σ q, straightCoords_mem T h q⟩,
      T.toHomeomorph.continuous.comp ((straightCoords T σ).continuous.subtype_mk _)⟩
  else σ.comp ⟨fun q => (prismCoords k q).1, continuous_fst.comp (prismCoords k).continuous⟩

/-- The coordinates of the straight homotopy of a small simplex. -/
theorem coords_straighten {σ : C(Splx k, X)} (hσ : IsSmall (nearSets T) σ) (q : prismSet k) :
    coords T (straighten T k σ q) = straightCoords T σ q := by
  rw [straighten, dif_pos hσ]
  exact coords_toHomeomorph T _

/-- The straight homotopy starts at the simplex. -/
theorem straighten_comp_level_zero (σ : C(Splx k, X)) :
    (straighten T k σ).comp (level k 0) = σ := by
  by_cases hσ : IsSmall (nearSets T) σ
  · refine ContinuousMap.ext fun p => coords_injective T ?_
    rw [ContinuousMap.comp_apply, coords_straighten T hσ]
    simp [straightCoords, prismCoords_level]
  · rw [straighten, dif_neg hσ]
    rfl

/-- The straight homotopy ends at the straight simplex on the nearest vertices. -/
theorem straighten_comp_level_one {σ : C(Splx k, X)} (hσ : IsSmall (nearSets T) σ) :
    (straighten T k σ).comp (level k 1) = cornerSimplex T (nearFace T hσ) (nearTuple T σ) := by
  refine ContinuousMap.ext fun p => coords_injective T ?_
  rw [ContinuousMap.comp_apply, coords_straighten T hσ,
    coords_cornerSimplex T (nearTuple_mem_nearFace T hσ)]
  simp [straightCoords, prismCoords_level]

/-- The straight homotopy restricts to those of the faces. -/
theorem straighten_face {σ : C(Splx (k + 1), X)} (hσ : IsSmall (nearSets T) σ) (i : Fin (k + 2)) :
    straighten T k (σ.comp (face k i)) = (straighten T (k + 1) σ).comp (sideMap k i) := by
  refine ContinuousMap.ext fun q => coords_injective T ?_
  rw [ContinuousMap.comp_apply, coords_straighten T (hσ.comp _), coords_straighten T hσ]
  have hq : prismCoords (k + 1) (sideMap k i q) =
      (face k i (prismCoords k q).1, (prismCoords k q).2) := prismCoords_level _ _
  simp only [straightCoords, ContinuousMap.coe_mk, hq, ContinuousMap.comp_apply, nearTuple_face,
    Function.comp_apply]
  congr 2
  rw [Fin.sum_univ_succAbove _ i]
  have h0 : (face k i (prismCoords k q).1) i = 0 := AlgebraicTopology.stdFace_apply_self i _
  have h1 : ∀ j, (face k i (prismCoords k q).1) (i.succAbove j) = (prismCoords k q).1 j :=
    fun j => AlgebraicTopology.stdFace_apply_succAbove i _ j
  simp [h0, h1]

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]

namespace LocalSystem

variable (ℒ : LocalSystem R V X)

/-- The transport along the track of the first corner under the straight homotopy. -/
def track (σ : C(Splx k, X)) : V ≃ₗ[R] V :=
  ℒ.segment (convex_prismSet k) (straighten T k σ) (level k 0 (vertices k 0))
    (level k 1 (vertices k 0))

/-- The tracks of a simplex and of its face differ by the transports along the two edges. -/
theorem track_face {σ : C(Splx (k + 1), X)} (hσ : IsSmall (nearSets T) σ) (i : Fin (k + 2))
    (u : V) :
    ℒ.track T (σ.comp (face k i))
        (ℒ.segment (convex_splx (k + 1)) σ (vertices _ 0) (vertices _ (i.succAbove 0)) u) =
      ℒ.cornerTransport T (nearFace T hσ) (nearTuple T σ 0) (nearTuple T σ (i.succAbove 0))
        (ℒ.track T σ u) := by
  set H := straighten T (k + 1) σ
  have hside : ∀ t, sideMap k i (level k t (vertices k 0)) =
      level (k + 1) t (vertices (k + 1) (i.succAbove 0)) := fun t => by
    show level (k + 1) t (face k i (vertices k 0)) = _
    rw [face_eq_affine, show affine (vertices (k + 1) ∘ i.succAbove) (vertices k 0) =
      (vertices (k + 1) ∘ i.succAbove) 0 from affine_vertex _ 0]
    rfl
  have h1 : ℒ.track T (σ.comp (face k i)) = ℒ.segment (convex_prismSet (k + 1)) H
      (level _ 0 (vertices _ (i.succAbove 0))) (level _ 1 (vertices _ (i.succAbove 0))) := by
    rw [track, straighten_face T hσ, ℒ.segment_comp (convex_prismSet k)
      (isAffineBetween_sideMap i), hside, hside]
  have h2 : ℒ.segment (convex_splx (k + 1)) σ (vertices _ 0) (vertices _ (i.succAbove 0)) =
      ℒ.segment (convex_prismSet (k + 1)) H (level _ 0 (vertices _ 0))
        (level _ 0 (vertices _ (i.succAbove 0))) := by
    rw [← ℒ.segment_comp (convex_splx (k + 1)) (isAffineBetween_level 0),
      straighten_comp_level_zero]
  have h3 : ℒ.cornerTransport T (nearFace T hσ) (nearTuple T σ 0) (nearTuple T σ (i.succAbove 0)) =
      ℒ.segment (convex_prismSet (k + 1)) H (level _ 1 (vertices _ 0))
        (level _ 1 (vertices _ (i.succAbove 0))) := by
    rw [← ℒ.segment_comp (convex_splx (k + 1)) (isAffineBetween_level 1),
      straighten_comp_level_one T hσ, cornerSimplex,
      ℒ.segment_comp (convex_splx (k + 1)) (isAffineBetween_affineIn (convex_closedFace _) _),
      cornerTransport]
    congr 1 <;> exact (affineIn_vertex (convex_closedFace _)
      (corner T (nearFace T hσ) ∘ nearTuple T σ) _).symm
  rw [h1, h2, h3, segment_segment, track, segment_segment]

open Classical in
/-- The formal homotopy that sorts the nearest vertices, realised in their simplex. -/
def sortHomotopy (k : ℕ) : Chains X V k →ₗ[R] Chains X V (k + 1) :=
  Finsupp.lsum R fun σ =>
    if h : IsSmall (nearSets T) σ then
      ℒ.realizeFace T (nearFace T h) (nearTuple T σ 0) (k + 1)
          (modelHomotopy (fun _ v => v 0) (fun l => sortChain l) (fun _ => LinearMap.id) (k + 1)
            (single (nearTuple T σ) 1)) ∘ₗ (ℒ.track T σ).toLinearMap
    else 0

/-- The sorting homotopy on one small simplex. -/
theorem sortHomotopy_single {σ : C(Splx k, X)} (hσ : IsSmall (nearSets T) σ) (u : V) :
    ℒ.sortHomotopy T k (single σ u) =
      ℒ.realizeFace T (nearFace T hσ) (nearTuple T σ 0) (k + 1)
        (modelHomotopy (fun _ v => v 0) (fun l => sortChain l) (fun _ => LinearMap.id) (k + 1)
          (single (nearTuple T σ) 1)) (ℒ.track T σ u) := by
  simp [sortHomotopy, hσ]

/-- The homotopy from the identity to straight sorted simplices. -/
def straightHomotopy (k : ℕ) : Chains X V k →ₗ[R] Chains X V (k + 1) :=
  ℒ.prism (straighten T) k + ℒ.sortHomotopy T k

open Classical in
/-- A small simplex goes to the sorted simplex on the nearest vertices of its corners. -/
def retract (k : ℕ) : Chains X V k →ₗ[R] (T.Simplex k →₀ V) :=
  Finsupp.lsum R fun σ =>
    if h : IsSmall (nearSets T) σ ∧ Function.Injective (nearTuple T σ) then
      ((Equiv.Perm.sign (Tuple.sort (nearTuple T σ)) : ℤˣ) : ℤ) •
        (Finsupp.lsingle
            (⟨(nearFace T h.1).1, (nearFace T h.1).2,
              by simp [nearFace, Finset.card_image_of_injective _ h.2]⟩ : T.Simplex k) ∘ₗ
          ((ℒ.track T σ).trans (ℒ.cornerTransport T (nearFace T h.1) (nearTuple T σ 0)
            (nearTuple T σ (Tuple.sort (nearTuple T σ) 0)))).toLinearMap)
    else 0

/-- The retraction, in the singular chains. -/
theorem ofSimplices_retract_single {σ : C(Splx k, X)} (hσ : IsSmall (nearSets T) σ) (u : V) :
    ofSimplices T R V k (ℒ.retract T k (single σ u)) =
      ℒ.realizeFace T (nearFace T hσ) (nearTuple T σ 0) k
        (sortChain (k + 1) (single (nearTuple T σ) 1)) (ℒ.track T σ u) := by
  rw [retract, Finsupp.lsum_single]
  set w := nearTuple T σ
  by_cases hw : Function.Injective w
  · rw [dif_pos ⟨hσ, hw⟩, LinearMap.smul_apply, map_zsmul, LinearMap.comp_apply,
      Finsupp.lsingle_apply, ofSimplices_single, sortChain_single hw (Tuple.monotone_sort w),
      map_zsmul, LinearMap.smul_apply, realizeFace_single]
    congr 2
    refine (cornerSimplex_vertex T (fun i => nearTuple_mem_nearFace T hσ _) fun i => ?_).symm
    exact congrFun (Finset.orderEmbOfFin_unique _ (fun i => nearTuple_mem_nearFace T hσ _)
      ((Tuple.monotone_sort w).strictMono_of_injective (hw.comp (Equiv.injective _)))).symm i
  · rw [dif_neg fun h => hw h.2, sortChain_single_of_not_injective hw]
    simp

/-- A simplex in the retraction of a small simplex lies in every simplex at each of its points. -/
theorem retract_support {σ : C(Splx k, X)} (hσ : IsSmall (nearSets T) σ) {u : V}
    {s : T.Simplex k} (hs : s ∈ (ℒ.retract T k (single σ u)).support) (p : Splx k)
    {t : Finset (Fin T.numVertices)} (ht : coords T (σ p) ∈ closedFace t) : s.1 ⊆ t := by
  rw [retract, Finsupp.lsum_single] at hs
  split at hs
  · rw [LinearMap.smul_apply] at hs
    rw [Finset.mem_singleton.1 (support_single_subset (Finsupp.support_smul hs))]
    exact Finset.image_subset_iff.2 fun i _ => nearTuple_mem T hσ p ht i
  · simp at hs

omit [CommRing R] [Module R V] in
/-- The straight homotopy of a small simplex in a subcomplex, and the simplex on its nearest
vertices, stay in the subcomplex. -/
theorem straighten_mem {A : Set X}
    (hA : ∀ x ∈ A, ∃ t ∈ T.faces, T.carrier t ⊆ A ∧ x ∈ T.carrier t) {σ : C(Splx k, X)}
    (hσ : IsSmall (nearSets T) σ) (hσA : Set.range σ ⊆ A) :
    (∀ q, straighten T k σ q ∈ A) ∧ ∀ y, faceMap T (nearFace T hσ) y ∈ A := by
  refine ⟨fun q => ?_, fun y => ?_⟩
  · obtain ⟨t, _, htA, ht⟩ := coords_mem_closedFace_of_mem_carrier T hA
      (hσA ⟨(prismCoords k q).1, rfl⟩)
    refine htA ((mem_carrier_iff T).2 ?_)
    rw [coords_straighten T hσ]
    exact straightCoords_mem_closedFace T hσ _ ht
  · obtain ⟨t, _, htA, ht⟩ := coords_mem_closedFace_of_mem_carrier T hA (hσA ⟨vertices k 0, rfl⟩)
    refine htA ((mem_carrier_iff T).2 ?_)
    rw [show coords T (faceMap T _ y) = _ from coords_toHomeomorph T _]
    exact closedFace_mono (Finset.image_subset_iff.2 fun i _ => nearTuple_mem T hσ _ ht i) y.2

/-- The straight homotopy of small chains in a subcomplex stays in it. -/
theorem straightHomotopy_mem_chainsIn {A : Set X}
    (hA : ∀ x ∈ A, ∃ t ∈ T.faces, T.carrier t ⊆ A ∧ x ∈ T.carrier t) {x : Chains X V k}
    (hx : x ∈ chainsIn R V (nearSets T) k) (hxA : x ∈ chainsIn R V {A} k) :
    ℒ.straightHomotopy T k x ∈ chainsIn R V {A} (k + 1) := by
  rw [← sum_single x, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun σ hσ => ?_
  obtain ⟨U, hU, hσA⟩ := hxA hσ
  replace hσA : Set.range σ ⊆ A := hσA.trans (Set.mem_singleton_iff.1 hU).subset
  obtain ⟨h₁, h₂⟩ := straighten_mem T hA (hx hσ) hσA
  rw [straightHomotopy, LinearMap.add_apply, prism, Finsupp.lsum_single,
    ℒ.sortHomotopy_single T (hx hσ), realizeFace, LinearMap.comp_apply]
  refine add_mem
    (ℒ.realize_mem_chainsIn (𝒰 := {A}) _ (fun w _ => ⟨A, rfl, ?_⟩) _)
    (ℒ.realize_mem_chainsIn (𝒰 := {A}) _ (fun w _ => ⟨A, rfl, ?_⟩) _)
  · rintro _ ⟨p, rfl⟩
    exact h₁ _
  · rintro _ ⟨p, rfl⟩
    exact h₂ _

/-- The retraction of small chains in a subcomplex consists of simplices in it. -/
theorem retract_mem_simplicesIn {A : Set X}
    (hA : ∀ x ∈ A, ∃ t ∈ T.faces, T.carrier t ⊆ A ∧ x ∈ T.carrier t) {x : Chains X V k}
    (hx : x ∈ chainsIn R V (nearSets T) k) (hxA : x ∈ chainsIn R V {A} k) :
    ℒ.retract T k x ∈ simplicesIn T R V A k := by
  rw [← sum_single x, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun σ hσ s hs => ?_
  obtain ⟨U, hU, hσA⟩ := hxA hσ
  replace hσA : Set.range σ ⊆ A := hσA.trans (Set.mem_singleton_iff.1 hU).subset
  obtain ⟨t, _, htA, ht⟩ := coords_mem_closedFace_of_mem_carrier T hA (hσA ⟨vertices k 0, rfl⟩)
  exact fun z hz => htA ((mem_carrier_iff T).2
    (closedFace_mono (ℒ.retract_support T (hx hσ) hs _ ht) ((mem_carrier_iff T).1 hz)))

/-- The boundary of the sorting homotopy on one simplex of positive dimension. -/
theorem bdry_sortHomotopy {σ : C(Splx (k + 1), X)} (hσ : IsSmall (nearSets T) σ) (u : V) :
    ℒ.bdry (k + 1) (ℒ.sortHomotopy T (k + 1) (single σ u)) +
        ℒ.sortHomotopy T k (ℒ.bdry k (single σ u)) =
      ofSimplices T R V (k + 1) (ℒ.retract T (k + 1) (single σ u)) -
        ℒ.prismEnd (straighten T) (k + 1) (single σ u) := by
  set w := nearTuple T σ with hw
  set S := nearFace T hσ with hS
  set P := modelHomotopy (V := Fin T.numVertices) (fun _ v => v 0) (fun l => sortChain l)
    (fun _ => LinearMap.id) with hP
  have hface : ∀ i : Fin (k + 2), ℒ.sortHomotopy T k (single (σ.comp (face k i))
      (ℒ.segment (convex_splx (k + 1)) σ (vertices _ 0) (vertices _ (i.succAbove 0)) u)) =
      ℒ.realizeFace T S (w 0) (k + 1) (P (k + 1) (single (w ∘ i.succAbove) 1))
        (ℒ.track T σ u) := fun i => by
    rw [ℒ.sortHomotopy_single T (hσ.comp _), ℒ.track_face T hσ]
    have hsub : (nearFace T (hσ.comp (face k i)) : Finset (Fin T.numVertices)) ⊆
        (S : Finset (Fin T.numVertices)) := Finset.image_subset_iff.2 fun j _ => by
      rw [nearTuple_face]
      exact nearTuple_mem_nearFace T hσ _
    have hent : EntriesIn (P (k + 1) (single (w ∘ i.succAbove) 1))
        ((nearFace T (hσ.comp (face k i)) : Finset (Fin T.numVertices)) :
          Set (Fin T.numVertices)) := by
      refine (entriesIn_modelHomotopy (V := Fin T.numVertices) (fun _ v => v 0)
        (f := fun l => sortChain l) (g := fun _ => LinearMap.id) (fun {l} v => Set.range v)
        (fun v j => Set.range_comp_subset_range _ v)
        (fun l v => show v 0 ∈ Set.range v from ⟨0, rfl⟩)
        (fun l v w' hw' => fun a => (strictMono_of_mem_support_sortChain hw').2 ⟨a, rfl⟩)
        (fun l v => entriesIn_single (fun a => (Set.mem_range_self a)) 1) (k + 1) _).mono ?_
      rintro _ ⟨j, rfl⟩
      rw [hw, ← nearTuple_face]
      exact nearTuple_mem_nearFace T (hσ.comp _) j
    rw [show nearTuple T (σ.comp (face k i)) = w ∘ i.succAbove from nearTuple_face T σ i]
    exact ℒ.realizeFace_mono T hsub
      (nearTuple_face T σ i ▸ nearTuple_mem_nearFace T (hσ.comp (face k i)) 0) hent _
  rw [ℒ.sortHomotopy_single T hσ, bdry_single, map_sum]
  have hlin : ∀ (a : ℤ) c, a • ℒ.realizeFace T S (w 0) (k + 1) c (ℒ.track T σ u) =
      ℒ.realizeFace T S (w 0) (k + 1) (a • c) (ℒ.track T σ u) := fun a c => by
    rw [map_zsmul, LinearMap.smul_apply]
  simp only [map_zsmul, hface]
  simp only [hlin, bdry_realizeFace, ← hS, ← hw, ← hP, ← LinearMap.sum_apply]
  have h := bdry_modelHomotopy (V := Fin T.numVertices) (fun _ v => v 0)
    (f := fun l => sortChain l) (g := fun _ => LinearMap.id) (fun l c => bdry_sortChain l c)
    (fun _ _ => rfl)
    (TupleComplex.hom_ext fun v => sortChain_single_of_strictMono fun a => a.elim0) (k + 1)
    (single w 1)
  simp only [TupleComplex.bdry_single, map_sum, map_zsmul, ← hP] at h
  rw [← LinearMap.add_apply, ← map_sum, ← map_add, h, LinearMap.id_apply, map_sub,
    LinearMap.sub_apply, ← ℒ.ofSimplices_retract_single T hσ,
    prismEnd_single, straighten_comp_level_one T hσ, realizeFace_single, cornerTransport,
    segment_self]
  rfl

/-- The straight homotopy on a small chain of points. -/
theorem bdry_straightHomotopy_zero {x : Chains X V 0} (hx : x ∈ chainsIn R V (nearSets T) 0) :
    ℒ.bdry 0 (ℒ.straightHomotopy T 0 x) = ofSimplices T R V 0 (ℒ.retract T 0 x) - x := by
  rw [← sum_single x, Finsupp.sum]
  simp only [map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [straightHomotopy, LinearMap.add_apply, map_add,
    ℒ.bdry_prism_zero _ σ (straighten_comp_level_zero T σ), ℒ.sortHomotopy_single T (hx hσ),
    bdry_realizeFace]
  have h := bdry_modelHomotopy (V := Fin T.numVertices) (fun _ v => v 0)
    (f := fun l => sortChain l) (g := fun _ => LinearMap.id) (fun l c => bdry_sortChain l c)
    (fun _ _ => rfl)
    (TupleComplex.hom_ext fun v => sortChain_single_of_strictMono fun a => a.elim0) 0
    (single (nearTuple T σ) 1)
  rw [show modelHomotopy (fun _ v => v 0) (fun l => sortChain l) (fun _ => LinearMap.id) 0 = 0
    from rfl, LinearMap.zero_apply, add_zero] at h
  rw [h, map_sub,
    LinearMap.sub_apply, ← ℒ.ofSimplices_retract_single T (hx hσ), prismEnd_single,
    straighten_comp_level_one T (hx hσ), LinearMap.id_apply, realizeFace_single, cornerTransport,
    segment_self]
  simp [track]

/-- **Straightening.** `∂D + D∂ = retraction - identity` on small chains. -/
theorem bdry_straightHomotopy {x : Chains X V (k + 1)}
    (hx : x ∈ chainsIn R V (nearSets T) (k + 1)) :
    ℒ.bdry (k + 1) (ℒ.straightHomotopy T (k + 1) x) + ℒ.straightHomotopy T k (ℒ.bdry k x) =
      ofSimplices T R V (k + 1) (ℒ.retract T (k + 1) x) - x := by
  rw [← sum_single x, Finsupp.sum]
  simp only [map_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [straightHomotopy, straightHomotopy, LinearMap.add_apply, LinearMap.add_apply, map_add,
    add_add_add_comm, ℒ.bdry_prism _ σ (straighten_comp_level_zero T σ)
      (straighten_face T (hx hσ)), ℒ.bdry_sortHomotopy T (hx hσ)]
  abel

/-- The retraction commutes with boundaries on small chains. -/
theorem simplexBdry_retract {x : Chains X V (k + 1)}
    (hx : x ∈ chainsIn R V (nearSets T) (k + 1)) :
    ℒ.simplexBdry T k (ℒ.retract T (k + 1) x) = ℒ.retract T k (ℒ.bdry k x) := by
  apply ofSimplices_injective T R
  rw [← bdry_ofSimplices, ← sub_add_cancel (ofSimplices T R V (k + 1) (ℒ.retract T (k + 1) x)) x,
    ← ℒ.bdry_straightHomotopy T hx, map_add, map_add, bdry_bdry, zero_add]
  have hy := ℒ.bdry_mem_chainsIn hx
  cases k with
  | zero => rw [ℒ.bdry_straightHomotopy_zero T hy, sub_add_cancel]
  | succ k =>
    have h := ℒ.bdry_straightHomotopy T hy
    rw [bdry_bdry, map_zero, add_zero] at h
    rw [h, sub_add_cancel]

end LocalSystem

end SpineCalculus.Singular
