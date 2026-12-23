import Canon.FactorizationHomology.Manifold
import Canon.Lemmas.FactorizationHomology.BodyCompl
import Canon.Lemmas.FactorizationHomology.Lenses
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff

/-!
# Tests for finitary manifolds and spaces of embeddings

## Finitary manifolds

* examples: Euclidean space (`isFinitaryManifold_euclidean`), the empty space
  (`isFinitaryManifold_of_isEmpty`), disjoint unions of two or finitely many finitary manifolds
  (`IsFinitaryManifold.sum`, `isFinitaryManifold_sigma`), the disjoint union of `m` copies of
  `ℝ^n` (`isFinitaryManifold_fin_prod_euclidean`), a point in dimension `0`, and the circle
  `ℝ/ℤ`, a compact manifold, with its cover by three arcs (`isFinitaryManifold_addCircle`);
  the circle does not embed in the line, but the complement of each of its points does
  (`not_exists_injective_addCircle`, `exists_isEmbedding_compl_singleton`); the height function
  `circleHeight` cuts the circle into the complements of two points, and over the open interval
  it is the product of the interval with two points (`circleHeightHomeomorph`);
* invariance under homeomorphism (`IsFinitaryManifold.of_homeomorph`);
* properties: a finitary manifold is Hausdorff, locally Euclidean, second countable and has
  finitely many connected components; it has a finite cover by open sets of which any number have
  an empty or contractible intersection (`exists_contractible_cover`);
* value: the finitary manifolds of dimension `0` are the finite discrete spaces
  (`isFinitaryManifold_zero_iff`);
* non-examples: the discrete space `ℕ` in dimension `0`, a point in dimension `1`, the
  disjoint union of countably many copies of `ℝ^n`, the plane less infinitely many lenses, a
  union of two copies of the plane whose intersection is not one
  (`not_isFinitaryManifold_two_lensCompl`), a union of three copies of the space that meet in pairs
  in copies of the space but not so all three (`not_isFinitaryManifold_three_bodyCompl`), and the
  closed interval `[0, 1]`, a manifold with boundary (`not_isFinitaryManifold_one_Icc`).

## Spaces of embeddings

* the space of embeddings of a point in `Y` is `Y` (`Emb.isHomeomorph_eval_punit`); evaluation
  is jointly continuous on locally compact spaces, and jointly continuous families of embeddings
  are continuous maps to the space of embeddings, so that the translations of the line form a
  continuous path of embeddings; composition is jointly continuous (`Emb.continuous_comp`), so
  that the self-embeddings of a locally compact space form a topological monoid;
* the first axis of the plane is an embedding of the line; a constant map of the line and an
  injective continuous map that is not a homeomorphism onto its image are not embeddings;
* two disjoint open balls embed the disjoint union of two copies of `ℝ^(n+1)` in `ℝ^(n+1)`
  (`nonempty_emb_two_euclidean`), while two copies of the point `ℝ^0` do not embed in `ℝ^0`.

## The category of finitary manifolds

* every finitary manifold is an object (`Mfld.exists_object`); composition is composition of maps,
  and the isomorphisms are the homeomorphisms (`Mfld.nonempty_iso_iff`);
* the circle has no morphism to the line, though it has continuous maps to it
  (`Mfld.isEmpty_hom_circle`), while two disjoint copies of `ℝ^(n+1)` have a morphism to
  `ℝ^(n+1)` that is no isomorphism (`Mfld.exists_hom_not_iso`).
-/

namespace FactorizationHomology

universe u v w

open TopologicalSpace Topology CategoryTheory Set

section Finitary

variable {n : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]

/-- Euclidean space `ℝ^n` is a finitary manifold of dimension `n`: it is covered by itself. -/
theorem isFinitaryManifold_euclidean (n : ℕ) :
    IsFinitaryManifold n (EuclideanSpace ℝ (Fin n)) := by
  refine ⟨inferInstance, 1, fun _ => ⊤, ?_, fun s hs _ => ?_⟩
  · exact top_unique (le_iSup (fun _ : Fin 1 => (⊤ : Opens (EuclideanSpace ℝ (Fin n)))) 0)
  · have h : (⋂ i ∈ s,
        (((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))) = univ := by
      simp
    exact ⟨(Homeomorph.setCongr h).trans (Homeomorph.Set.univ _)⟩

/-- A space without points is a finitary manifold of every dimension. -/
theorem isFinitaryManifold_of_isEmpty (n : ℕ) (M : Type u) [TopologicalSpace M] [IsEmpty M] :
    IsFinitaryManifold n M := by
  refine ⟨inferInstance, 0, Fin.elim0, ?_, fun s hs => ?_⟩
  · exact Subsingleton.elim _ _
  · obtain ⟨i, -⟩ := hs
    exact i.elim0

/-- A space homeomorphic to a finitary manifold is a finitary manifold. -/
theorem IsFinitaryManifold.of_homeomorph (h : IsFinitaryManifold n M) (e : M ≃ₜ N) :
    IsFinitaryManifold n N := by
  obtain ⟨hT, m, U, hU, hint⟩ := h
  refine ⟨e.symm.isEmbedding.t2Space, m, fun i => (U i).comap ⟨e.symm, e.symm.continuous⟩, ?_,
    fun s hs hne => ?_⟩
  · ext y
    have hy : e.symm y ∈ (⨆ i, U i : Opens M) := hU ▸ Opens.mem_top _
    simpa [Opens.mem_iSup] using hy
  · have hset : (⋂ i ∈ s, (((U i).comap ⟨e.symm, e.symm.continuous⟩ : Opens N) : Set N)) =
        e.symm ⁻¹' (⋂ i ∈ s, (U i : Set M)) := by
      ext y
      simp
    have hne' : (⋂ i ∈ s, (U i : Set M)).Nonempty := by
      obtain ⟨y, hy⟩ := hne
      rw [hset] at hy
      exact ⟨e.symm y, hy⟩
    obtain ⟨φ⟩ := hint s hs hne'
    exact ⟨(Homeomorph.setCongr hset).trans ((e.symm.sets rfl).trans φ)⟩

/-- A Hausdorff space with a cover by open sets indexed by any finite type, all of whose
non-empty finite intersections are homeomorphic to `ℝ^n`, is a finitary manifold. -/
theorem isFinitaryManifold_of_finite_cover [T2Space M] {κ : Type*} [Finite κ] (U : κ → Opens M)
    (hU : (⨆ k, U k) = ⊤)
    (hint : ∀ s : Finset κ, s.Nonempty → (⋂ k ∈ s, (U k : Set M)).Nonempty →
      Nonempty ((⋂ k ∈ s, (U k : Set M) : Set M) ≃ₜ EuclideanSpace ℝ (Fin n))) :
    IsFinitaryManifold n M := by
  classical
  let e : κ ≃ Fin (Nat.card κ) := Finite.equivFin κ
  refine ⟨inferInstance, Nat.card κ, fun i => U (e.symm i), ?_, fun s hs hne => ?_⟩
  · rw [← hU]
    exact e.symm.iSup_comp (g := U)
  · have hset : (⋂ i ∈ s, (U (e.symm i) : Set M)) = ⋂ k ∈ s.image e.symm, (U k : Set M) :=
      (Finset.set_biInter_finset_image (f := e.symm) (g := fun k => (U k : Set M))).symm
    rw [hset] at hne
    obtain ⟨φ⟩ := hint (s.image e.symm) (hs.image _) hne
    exact ⟨(Homeomorph.setCongr hset).trans φ⟩

/-- A Hausdorff space with a finite cover by pairwise disjoint open subsets, each of which is a
finitary manifold, is a finitary manifold. -/
theorem isFinitaryManifold_of_disjoint_cover [T2Space M] {ι : Type*} [Finite ι] (V : ι → Set M)
    (hVo : ∀ i, IsOpen (V i)) (hVd : Pairwise (Function.onFun Disjoint V))
    (hVc : ⋃ i, V i = univ) (hV : ∀ i, IsFinitaryManifold n (V i)) :
    IsFinitaryManifold n M := by
  classical
  choose _ m U hU hint using hV
  refine isFinitaryManifold_of_finite_cover (κ := Σ i, Fin (m i))
    (fun k => ⟨Subtype.val '' (U k.1 k.2 : Set (V k.1)),
      (hVo k.1).isOpenMap_subtype_val _ (U k.1 k.2).isOpen⟩) ?_ ?_
  · refine top_unique fun x _ => ?_
    have hx : x ∈ ⋃ i, V i := hVc ▸ mem_univ x
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    have hx' : (⟨x, hi⟩ : V i) ∈ (⨆ a, U i a : Opens (V i)) := hU i ▸ Opens.mem_top _
    obtain ⟨a, ha⟩ := Opens.mem_iSup.1 hx'
    exact Opens.mem_iSup.2 ⟨⟨i, a⟩, ⟨x, hi⟩, ha, rfl⟩
  · intro s hs hne
    obtain ⟨x, hx⟩ := hne
    obtain ⟨k₀, hk₀⟩ := hs
    have hxk : ∀ k ∈ s, x ∈ V k.1 := fun k hk => by
      obtain ⟨z, -, rfl⟩ := mem_iInter₂.1 hx k hk
      exact z.2
    have hall : ∀ k ∈ s, k.1 = k₀.1 := fun k hk => by
      by_contra hne
      exact Set.disjoint_left.1 (hVd hne) (hxk k hk) (hxk k₀ hk₀)
    let s' : Finset (Fin (m k₀.1)) := Finset.univ.filter fun a => (⟨k₀.1, a⟩ : Σ i, Fin (m i)) ∈ s
    have hs' : s'.Nonempty := ⟨k₀.2, by simpa [s'] using hk₀⟩
    have hset : (⋂ k ∈ s, Subtype.val '' (U k.1 k.2 : Set (V k.1))) =
        Subtype.val '' (⋂ a ∈ s', (U k₀.1 a : Set (V k₀.1))) := by
      ext y
      constructor
      · intro hy
        obtain ⟨z, -, rfl⟩ := mem_iInter₂.1 hy k₀ hk₀
        refine ⟨z, mem_iInter₂.2 fun a ha => ?_, rfl⟩
        have ha' : (⟨k₀.1, a⟩ : Σ i, Fin (m i)) ∈ s := by simpa [s'] using ha
        obtain ⟨z', hz', hzz'⟩ := mem_iInter₂.1 hy _ ha'
        rwa [Subtype.ext hzz'] at hz'
      · rintro ⟨z, hz, rfl⟩
        refine mem_iInter₂.2 fun k hk => ?_
        obtain ⟨j, a⟩ := k
        obtain rfl : j = k₀.1 := hall _ hk
        exact ⟨z, mem_iInter₂.1 hz a (by simpa [s'] using hk), rfl⟩
    have hne' : (⋂ a ∈ s', (U k₀.1 a : Set (V k₀.1))).Nonempty := by
      obtain ⟨z, hz, -⟩ := (Set.ext_iff.1 hset x).1 hx
      exact ⟨z, hz⟩
    obtain ⟨φ⟩ := hint k₀.1 s' hs' hne'
    exact ⟨(Homeomorph.setCongr hset).trans
      ((IsEmbedding.subtypeVal.homeomorphImage _).symm.trans φ)⟩

/-- The disjoint union of two finitary manifolds of dimension `n` is a finitary manifold of
dimension `n`. -/
theorem IsFinitaryManifold.sum (hM : IsFinitaryManifold n M) (hN : IsFinitaryManifold n N) :
    IsFinitaryManifold n (M ⊕ N) := by
  have := hM.1
  have := hN.1
  refine isFinitaryManifold_of_disjoint_cover
    (fun b : Bool => cond b (range (Sum.inl : M → M ⊕ N)) (range Sum.inr)) ?_ ?_ ?_ ?_
  · rintro (_ | _)
    · exact isOpen_range_inr
    · exact isOpen_range_inl
  · rintro (_ | _) (_ | _) hne
    · exact absurd rfl hne
    · exact Set.disjoint_left.2 fun x ⟨a, ha⟩ ⟨b, hb⟩ => Sum.inl_ne_inr (hb.trans ha.symm)
    · exact Set.disjoint_left.2 fun x ⟨a, ha⟩ ⟨b, hb⟩ => Sum.inl_ne_inr (ha.trans hb.symm)
    · exact absurd rfl hne
  · refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    rcases x with a | b
    · exact ⟨true, a, rfl⟩
    · exact ⟨false, b, rfl⟩
  · rintro (_ | _)
    · exact hN.of_homeomorph IsEmbedding.inr.toHomeomorph
    · exact hM.of_homeomorph IsEmbedding.inl.toHomeomorph

/-- A finite disjoint union of finitary manifolds of dimension `n` is a finitary manifold of
dimension `n`. -/
theorem isFinitaryManifold_sigma {ι : Type*} [Finite ι] {X : ι → Type u}
    [∀ i, TopologicalSpace (X i)] (h : ∀ i, IsFinitaryManifold n (X i)) :
    IsFinitaryManifold n (Σ i, X i) := by
  have : ∀ i, T2Space (X i) := fun i => (h i).1
  refine isFinitaryManifold_of_disjoint_cover (fun i => range (Sigma.mk i : X i → Σ i, X i))
    (fun i => isOpen_range_sigmaMk) ?_ ?_
    fun i => (h i).of_homeomorph IsEmbedding.sigmaMk.toHomeomorph
  · intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro x ⟨a, rfl⟩ ⟨b, hb⟩
    exact hij (congrArg Sigma.fst hb).symm
  · exact eq_univ_of_forall fun x => mem_iUnion.2 ⟨x.1, x.2, rfl⟩

/-- The disjoint union of `m` copies of `ℝ^n` is a finitary manifold of dimension `n`. -/
theorem isFinitaryManifold_fin_prod_euclidean (m n : ℕ) :
    IsFinitaryManifold n (Fin m × EuclideanSpace ℝ (Fin n)) := by
  refine isFinitaryManifold_of_disjoint_cover
    (fun i : Fin m => (Prod.fst ⁻¹' {i} : Set (Fin m × EuclideanSpace ℝ (Fin n))))
    (fun i => (isOpen_discrete {i}).preimage continuous_fst) ?_ ?_ fun i => ?_
  · intro i j hij
    exact Set.disjoint_left.2 fun x hi hj => hij (hi.symm.trans hj)
  · exact eq_univ_of_forall fun x => mem_iUnion.2 ⟨x.1, rfl⟩
  · refine (isFinitaryManifold_euclidean n).of_homeomorph
      { toFun := fun x => ⟨(i, x), rfl⟩
        invFun := fun p => p.1.2
        left_inv := fun x => rfl
        right_inv := fun p => by
          obtain ⟨⟨j, x⟩, rfl⟩ := p
          rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }

/-- A finitary manifold is Hausdorff. -/
theorem IsFinitaryManifold.t2Space (h : IsFinitaryManifold n M) : T2Space M :=
  h.1

/-- A finitary manifold of dimension `n` has a finite cover by open subsets each of which is
empty or homeomorphic to `ℝ^n`. -/
theorem IsFinitaryManifold.exists_cover (h : IsFinitaryManifold n M) :
    ∃ (m : ℕ) (U : Fin m → Opens M), (∀ x, ∃ i, x ∈ U i) ∧
      ∀ i, (U i : Set M).Nonempty → Nonempty (U i ≃ₜ EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨-, m, U, hU, hint⟩ := h
  refine ⟨m, U, fun x => ?_, fun i hi => ?_⟩
  · have hx : x ∈ (⨆ i, U i : Opens M) := hU ▸ Opens.mem_top x
    exact Opens.mem_iSup.1 hx
  · have hset : (⋂ j ∈ ({i} : Finset (Fin m)), (U j : Set M)) = U i := by simp
    obtain ⟨φ⟩ := hint {i} (Finset.singleton_nonempty i) (hset ▸ hi)
    exact ⟨(Homeomorph.setCongr hset.symm).trans φ⟩

/-- A finitary manifold of dimension `n` is locally Euclidean: every point has an open
neighbourhood homeomorphic to `ℝ^n`. -/
theorem IsFinitaryManifold.exists_chart (h : IsFinitaryManifold n M) (x : M) :
    ∃ U : Opens M, x ∈ U ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨m, U, hU, hint⟩ := h.exists_cover
  obtain ⟨i, hi⟩ := hU x
  exact ⟨U i, hi, hint i ⟨x, hi⟩⟩

/-- A finitary manifold is second countable. -/
theorem IsFinitaryManifold.secondCountableTopology (h : IsFinitaryManifold n M) :
    SecondCountableTopology M := by
  obtain ⟨m, U, hU, hint⟩ := h.exists_cover
  have hsc : ∀ i, SecondCountableTopology (U i : Set M) := fun i => by
    rcases (U i : Set M).eq_empty_or_nonempty with hi | hi
    · have : IsEmpty (U i : Set M) := isEmpty_coe_sort.2 hi
      infer_instance
    · obtain ⟨φ⟩ := hint i hi
      exact φ.secondCountableTopology
  exact secondCountableTopology_of_countable_cover (fun i => (U i).isOpen)
    (eq_univ_of_forall fun x => mem_iUnion.2 (hU x))

/-- A finitary manifold has finitely many connected components. -/
theorem IsFinitaryManifold.finite_connectedComponents (h : IsFinitaryManifold n M) :
    Finite (ConnectedComponents M) := by
  obtain ⟨m, U, hU, hint⟩ := h.exists_cover
  have hconn : ∀ i, IsPreconnected (U i : Set M) := fun i => by
    rcases (U i : Set M).eq_empty_or_nonempty with hi | hi
    · rw [hi]
      exact isPreconnected_empty
    · obtain ⟨φ⟩ := hint i hi
      have : ConnectedSpace (U i : Set M) := φ.symm.surjective.connectedSpace φ.symm.continuous
      exact isPreconnected_iff_preconnectedSpace.2 inferInstance
  classical
  choose p hp using fun i : {i : Fin m // (U i : Set M).Nonempty} => i.2
  refine Finite.of_surjective (fun i : {i : Fin m // (U i : Set M).Nonempty} =>
    (p i : ConnectedComponents M)) fun c => ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨i, hi⟩ := hU x
  refine ⟨⟨i, x, hi⟩, ?_⟩
  exact ConnectedComponents.coe_eq_coe'.2
    ((hconn i).subset_connectedComponent hi (hp ⟨i, x, hi⟩))

/-- A finitary manifold has a finite good cover: finitely many open sets such that the
intersection of any number of them is empty or contractible. -/
theorem exists_contractible_cover {X : Type} [TopologicalSpace X] (h : IsFinitaryManifold n X) :
    ∃ (m : ℕ) (U : Fin m → Opens X), (⨆ i, U i) = ⊤ ∧
      ∀ s : Finset (Fin m), s.Nonempty → (⋂ i ∈ s, (U i : Set X)).Nonempty →
        ContractibleSpace (⋂ i ∈ s, (U i : Set X) : Set X) := by
  obtain ⟨-, m, U, hU, hint⟩ := h
  exact ⟨m, U, hU, fun s hs hne => (hint s hs hne).elim fun e => e.contractibleSpace⟩

/-- The finitary manifolds of dimension `0` are exactly the finite discrete spaces. -/
theorem isFinitaryManifold_zero_iff :
    IsFinitaryManifold 0 M ↔ Finite M ∧ DiscreteTopology M := by
  constructor
  · intro h
    obtain ⟨m, U, hU, hint⟩ := h.exists_cover
    have hsub : ∀ i, (U i : Set M).Subsingleton := fun i => by
      rcases (U i : Set M).eq_empty_or_nonempty with hi | hi
      · rw [hi]
        exact subsingleton_empty
      · obtain ⟨φ⟩ := hint i hi
        have : Subsingleton (U i : Set M) := φ.injective.subsingleton
        exact (subsingleton_coe _).1 this
    constructor
    · classical
      choose p hp using fun i : {i : Fin m // (U i : Set M).Nonempty} => i.2
      refine Finite.of_surjective p fun x => ?_
      obtain ⟨i, hi⟩ := hU x
      exact ⟨⟨i, x, hi⟩, hsub i (hp ⟨i, x, hi⟩) hi⟩
    · refine discreteTopology_iff_isOpen_singleton.2 fun x => ?_
      obtain ⟨i, hi⟩ := hU x
      have : (U i : Set M) = {x} :=
        Subset.antisymm (fun y hy => hsub i hy hi) (singleton_subset_iff.2 hi)
      exact this ▸ (U i).isOpen
  · rintro ⟨hfin, hdisc⟩
    refine isFinitaryManifold_of_disjoint_cover (fun x : M => ({x} : Set M))
      (fun x => isOpen_discrete _) (fun x y hxy => disjoint_singleton.2 hxy)
      (eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, rfl⟩) fun x => ?_
    exact (isFinitaryManifold_euclidean 0).of_homeomorph (Homeomorph.homeomorphOfUnique _ _)

/-- A point is a finitary manifold of dimension `0`. -/
theorem isFinitaryManifold_zero_punit : IsFinitaryManifold 0 PUnit.{u + 1} :=
  isFinitaryManifold_zero_iff.2 ⟨inferInstance, inferInstance⟩

/-- The discrete space `ℕ`, a manifold of dimension `0` with infinitely many points, is not
finitary. -/
theorem not_isFinitaryManifold_zero_nat : ¬ IsFinitaryManifold 0 ℕ := by
  intro h
  have := (isFinitaryManifold_zero_iff.1 h).1
  exact _root_.not_finite ℕ

/-- A non-empty finite space is not a finitary manifold of positive dimension. -/
theorem not_isFinitaryManifold_succ_of_finite (n : ℕ) [Finite M] [Nonempty M] :
    ¬ IsFinitaryManifold (n + 1) M := by
  intro h
  obtain ⟨U, -, ⟨φ⟩⟩ := h.exists_chart (Classical.arbitrary M)
  have : Finite (EuclideanSpace ℝ (Fin (n + 1))) := Finite.of_injective _ φ.symm.injective
  exact _root_.not_finite (EuclideanSpace ℝ (Fin (n + 1)))

/-- A point is not a finitary manifold of dimension `1`. -/
theorem not_isFinitaryManifold_one_punit : ¬ IsFinitaryManifold 1 PUnit.{u + 1} :=
  not_isFinitaryManifold_succ_of_finite 0

/-- The disjoint union of countably many copies of `ℝ^n`, a manifold of dimension `n` with
infinitely many components, is not finitary. -/
theorem not_isFinitaryManifold_nat_prod_euclidean (n : ℕ) :
    ¬ IsFinitaryManifold n (ℕ × EuclideanSpace ℝ (Fin n)) := by
  intro h
  have := h.finite_connectedComponents
  have hsurj : Function.Surjective
      (continuous_fst (X := ℕ) (Y := EuclideanSpace ℝ (Fin n))).connectedComponentsLift :=
    fun k => ⟨((k, 0) : ℕ × EuclideanSpace ℝ (Fin n)),
      Continuous.connectedComponentsLift_apply_coe _ _⟩
  have : Finite ℕ := Finite.of_surjective _ hsurj
  exact _root_.not_finite ℕ

/-- The union of the open upper half-plane and the region below the graph of the sine is a union of
two copies of the plane and is not finitary: the intersections in a cover must be planes too. -/
theorem not_isFinitaryManifold_two_lensCompl : ¬ IsFinitaryManifold 2 lensCompl := by
  rintro ⟨-, m, U, hU, hint⟩
  exact not_exists_finite_good_cover_lensCompl
    ⟨m, U, hU, fun t ht hne => Or.inl (hint t ht hne)⟩

/-- The union of the regions `0 < y`, `0 < z` and `y + z < sin x` of the space is not finitary,
although the three regions and the intersections of two of them are copies of the space: the
intersections of three members of a cover must be copies of the space too. -/
theorem not_isFinitaryManifold_three_bodyCompl : ¬ IsFinitaryManifold 3 bodyCompl := fun h =>
  not_exists_contractible_cover_bodyCompl (exists_contractible_cover h)

/-- A Hausdorff space with a finite cover by open sets homeomorphic to `ℝ^n`, in which the
intersection of two members is empty or homeomorphic to `ℝ^n` and three different members have
no common point, is a finitary manifold. -/
theorem isFinitaryManifold_of_cover_of_triple_empty [T2Space M] {m : ℕ} (U : Fin m → Opens M)
    (hU : ∀ x, ∃ i, x ∈ U i)
    (h1 : ∀ i, Nonempty (U i ≃ₜ EuclideanSpace ℝ (Fin n)))
    (h2 : ∀ i j, i < j → ((U i : Set M) ∩ U j).Nonempty →
      Nonempty (((U i : Set M) ∩ U j : Set M) ≃ₜ EuclideanSpace ℝ (Fin n)))
    (h3 : ∀ i j k, i < j → j < k → (U i : Set M) ∩ U j ∩ U k = ∅) :
    IsFinitaryManifold n M := by
  refine ⟨inferInstance, m, U, top_unique fun x _ => Opens.mem_iSup.2 (hU x), fun s hs hne => ?_⟩
  obtain ⟨x, hx⟩ := hne
  have hxs : ∀ i ∈ s, x ∈ U i := fun i hi => mem_iInter₂.1 hx i hi
  set i := s.min' hs with hi
  have his : i ∈ s := s.min'_mem hs
  by_cases hs1 : s = {i}
  · have hset : (⋂ a ∈ s, (U a : Set M)) = U i := by rw [hs1]; simp
    obtain ⟨φ⟩ := h1 i
    exact ⟨(Homeomorph.setCongr hset).trans φ⟩
  · have hs' : (s.erase i).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      exact hs1 (Finset.Subset.antisymm (fun a ha => by
        by_contra hai
        have : a ∈ s.erase i := Finset.mem_erase.2 ⟨fun h' => hai (by simp [h']), ha⟩
        simp [h] at this) (Finset.singleton_subset_iff.2 his))
    set j := (s.erase i).min' hs' with hj
    have hjs' : j ∈ s.erase i := (s.erase i).min'_mem hs'
    have hjs : j ∈ s := Finset.mem_of_mem_erase hjs'
    have hij : i < j := lt_of_le_of_ne (s.min'_le j hjs) (Finset.ne_of_mem_erase hjs').symm
    by_cases hs2 : s = {i, j}
    · have hset : (⋂ a ∈ s, (U a : Set M)) = (U i : Set M) ∩ U j := by
        rw [hs2]
        ext y
        simp
      obtain ⟨φ⟩ := h2 i j hij ⟨x, hxs i his, hxs j hjs⟩
      exact ⟨(Homeomorph.setCongr hset).trans φ⟩
    · exfalso
      have : ∃ k ∈ s, k ≠ i ∧ k ≠ j := by
        by_contra hcon
        push Not at hcon
        refine hs2 (Finset.Subset.antisymm (fun a ha => ?_) ?_)
        · by_cases hai : a = i
          · simp [hai]
          · simp [hcon a ha hai]
        · intro a ha
          rcases Finset.mem_insert.1 ha with rfl | ha
          · exact his
          · rw [Finset.mem_singleton.1 ha]; exact hjs
      obtain ⟨k, hks, hki, hkj⟩ := this
      have hjk : j < k := lt_of_le_of_ne
        ((s.erase i).min'_le k (Finset.mem_erase.2 ⟨hki, hks⟩)) hkj.symm
      have hmem : x ∈ (U i : Set M) ∩ U j ∩ U k := ⟨⟨hxs i his, hxs j hjs⟩, hxs k hks⟩
      rw [h3 i j k hij hjk] at hmem
      exact hmem

/-- The closed interval `[0, 1]`, a manifold with boundary, is not a finitary manifold of
dimension `1`: no neighbourhood of the end point `0` is homeomorphic to the line, because
removing `0` from it leaves a connected set, while removing a point disconnects the line. -/
theorem not_isFinitaryManifold_one_Icc : ¬ IsFinitaryManifold 1 (Icc (0 : ℝ) 1) := by
  intro h
  obtain ⟨U, h0, ⟨e⟩⟩ := h.exists_chart ⟨0, left_mem_Icc.2 zero_le_one⟩
  let φ : U ≃ₜ ℝ := e.trans ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
    (Homeomorph.funUnique (Fin 1) ℝ))
  let ι : U → ℝ := fun u => ((u : Icc (0 : ℝ) 1) : ℝ)
  have hι : IsInducing ι := IsInducing.subtypeVal.comp IsInducing.subtypeVal
  let u₀ : U := ⟨⟨0, left_mem_Icc.2 zero_le_one⟩, h0⟩
  have hconn : _root_.IsPreconnected (univ : Set U) := by
    have h1 : _root_.IsPreconnected (φ.symm '' (univ : Set ℝ)) :=
      isPreconnected_univ.image φ.symm φ.symm.continuous.continuousOn
    rwa [image_univ, φ.symm.surjective.range_eq] at h1
  have hT : (ι '' univ).OrdConnected := (hconn.image ι hι.continuous.continuousOn).ordConnected
  have hA : _root_.IsPreconnected {u : U | ι u ≠ 0} := by
    rw [← hι.isPreconnected_image]
    have himg : ι '' {u : U | ι u ≠ 0} = ι '' univ ∩ Ioi 0 := by
      ext t
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨⟨u, mem_univ u, rfl⟩, lt_of_le_of_ne u.1.2.1 (Ne.symm hu)⟩
      · rintro ⟨⟨u, -, rfl⟩, ht⟩
        exact ⟨u, ne_of_gt ht, rfl⟩
    rw [himg]
    exact (hT.inter ordConnected_Ioi).isPreconnected
  have hB : _root_.IsPreconnected ({φ u₀}ᶜ : Set ℝ) := by
    have himg : φ '' {u : U | ι u ≠ 0} = {φ u₀}ᶜ := by
      ext t
      constructor
      · rintro ⟨u, hu, rfl⟩ heq
        have : u = u₀ := φ.injective heq
        exact hu (by rw [this])
      · intro ht
        refine ⟨φ.symm t, fun h0' => ht ?_, φ.apply_symm_apply t⟩
        have : φ.symm t = u₀ := Subtype.ext (Subtype.ext h0')
        rw [← this, φ.apply_symm_apply]
        rfl
    rw [← himg]
    exact hA.image φ φ.continuous.continuousOn
  have hmem : φ u₀ ∈ ({φ u₀}ᶜ : Set ℝ) :=
    hB.ordConnected.out (x := φ u₀ - 1) (y := φ u₀ + 1) (by simp) (by simp)
      ⟨by linarith, by linarith⟩
  exact hmem rfl

end Finitary

section Circle

/-- A space homeomorphic to the real line is homeomorphic to `ℝ^1`. -/
theorem nonempty_homeomorph_euclidean_one {X : Type*} [TopologicalSpace X] (e : X ≃ₜ ℝ) :
    Nonempty (X ≃ₜ EuclideanSpace ℝ (Fin 1)) :=
  ⟨e.trans ((Homeomorph.funUnique (Fin 1) ℝ).symm.trans
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.toHomeomorph)⟩

/-- A non-empty open interval of the real line is homeomorphic to the real line. -/
theorem nonempty_homeomorph_Ioo {a b : ℝ} (hab : a < b) : Nonempty (Ioo a b ≃ₜ ℝ) := by
  have hr : 0 < (b - a) / 2 := by linarith
  have e := (OpenPartialHomeomorph.univBall ((a + b) / 2) ((b - a) / 2) :
    OpenPartialHomeomorph ℝ ℝ).toHomeomorphSourceTarget
  refine ⟨((Homeomorph.setCongr ?_).trans e.symm).trans
    ((Homeomorph.setCongr ?_).trans (Homeomorph.Set.univ ℝ))⟩
  · rw [OpenPartialHomeomorph.univBall_target _ hr, Real.Ioo_eq_ball]
  · exact OpenPartialHomeomorph.univBall_source _ _

/-- The image in the circle `ℝ/ℤ` of an open interval of the real line. -/
def arc (a b : ℝ) : Opens (AddCircle (1 : ℝ)) :=
  ⟨((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo a b, QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo⟩

/-- The image in the circle of a non-empty open interval of length at most `1` is homeomorphic
to `ℝ^1`. -/
theorem nonempty_arc_homeomorph {a b : ℝ} (hab : a < b) (hb : b ≤ a + 1) :
    Nonempty (arc a b ≃ₜ EuclideanSpace ℝ (Fin 1)) := by
  have hf : IsOpenEmbedding fun x : Ioo a b => ((x : ℝ) : AddCircle (1 : ℝ)) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val) (fun x y hxy => ?_)
      (QuotientAddGroup.isOpenMap_coe.comp isOpen_Ioo.isOpenEmbedding_subtypeVal.isOpenMap)
    have hx : (x : ℝ) ∈ Ico a (a + 1) := ⟨x.2.1.le, x.2.2.trans_le hb⟩
    have hy : (y : ℝ) ∈ Ico a (a + 1) := ⟨y.2.1.le, y.2.2.trans_le hb⟩
    exact Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico hx hy).1 hxy)
  have hrange : range (fun x : Ioo a b => ((x : ℝ) : AddCircle (1 : ℝ))) = arc a b := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨e⟩ := nonempty_homeomorph_Ioo hab
  exact nonempty_homeomorph_euclidean_one
    ((Homeomorph.setCongr hrange.symm).trans (hf.isEmbedding.toHomeomorph.symm.trans e))

/-- The intersection of the images in the circle of two open intervals, when the differences
between a point of the second and a point of the first that are integers are all equal to `k`:
it is the image of the intersection of the first interval with the second one moved by `k`. -/
theorem arc_inter_arc {a b c d e f : ℝ} (k : ℤ)
    (hk : ∀ j : ℤ, c - b < j → (j : ℝ) < d - a → j = k) (he : e = max a (c - k))
    (hf : f = min b (d - k)) : (arc a b : Set (AddCircle (1 : ℝ))) ∩ arc c d = arc e f := by
  subst he hf
  ext x
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, ⟨t, ht, hst⟩⟩
    obtain ⟨j, hj⟩ : ∃ j : ℤ, t - s = j := by
      have h := (QuotientAddGroup.eq_iff_sub_mem.1 hst)
      obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1 h
      exact ⟨j, by simpa using hj.symm⟩
    have hjk : j = k :=
      hk j (by rw [← hj]; linarith [hs.2, ht.1]) (by rw [← hj]; linarith [hs.1, ht.2])
    subst hjk
    refine ⟨s, ⟨max_lt hs.1 (by linarith [ht.1]), lt_min hs.2 (by linarith [ht.2])⟩, rfl⟩
  · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
    refine ⟨⟨s, ⟨(le_max_left _ _).trans_lt hs1, hs2.trans_le (min_le_left _ _)⟩, rfl⟩,
      ⟨s + k, ⟨by linarith [(le_max_right a (c - k)).trans_lt hs1],
        by linarith [hs2.trans_le (min_le_right b (d - k))]⟩, ?_⟩⟩
    rw [QuotientAddGroup.eq_iff_sub_mem]
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨k, by simp⟩

/-- The circle `ℝ/ℤ` is a finitary manifold of dimension `1`: the images of the intervals
`(0, 1/2)`, `(1/3, 5/6)` and `(2/3, 7/6)` cover it, the intersection of two of them is the image
of `(1/3, 1/2)`, of `(2/3, 5/6)` or of `(0, 1/6)`, and the three have no common point. -/
theorem isFinitaryManifold_addCircle : IsFinitaryManifold 1 (AddCircle (1 : ℝ)) := by
  have h01 : (arc 0 (1 / 2) : Set (AddCircle (1 : ℝ))) ∩ arc (1 / 3) (5 / 6) =
      arc (1 / 3) (1 / 2) := by
    refine arc_inter_arc 0 (fun j h1 h2 => ?_) (by norm_num) (by norm_num)
    have h3 : (-1 : ℝ) < j := by linarith
    have h4 : (j : ℝ) < 1 := by linarith
    norm_cast at h3 h4
    omega
  have h12 : (arc (1 / 3) (5 / 6) : Set (AddCircle (1 : ℝ))) ∩ arc (2 / 3) (7 / 6) =
      arc (2 / 3) (5 / 6) := by
    refine arc_inter_arc 0 (fun j h1 h2 => ?_) (by norm_num) (by norm_num)
    have h3 : (-1 : ℝ) < j := by linarith
    have h4 : (j : ℝ) < 1 := by linarith
    norm_cast at h3 h4
    omega
  have h02 : (arc 0 (1 / 2) : Set (AddCircle (1 : ℝ))) ∩ arc (2 / 3) (7 / 6) =
      arc 0 (1 / 6) := by
    refine arc_inter_arc 1 (fun j h1 h2 => ?_) (by norm_num) (by norm_num)
    have h3 : (0 : ℝ) < j := by linarith
    have h4 : (j : ℝ) < 2 := by linarith
    norm_cast at h3 h4
    omega
  have h012 : (arc 0 (1 / 2) : Set (AddCircle (1 : ℝ))) ∩ arc (1 / 3) (5 / 6) ∩
      arc (2 / 3) (7 / 6) = ∅ := by
    rw [h01, arc_inter_arc (e := 2 / 3) (f := 1 / 2) 0 (fun j h1 h2 => ?_) (by norm_num)
      (by norm_num)]
    · change ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (2 / 3) (1 / 2) = ∅
      rw [Ioo_eq_empty (by norm_num), image_empty]
    · have h3 : (0 : ℝ) < j := by linarith
      have h4 : (j : ℝ) < 1 := by linarith
      norm_cast at h3 h4
      omega
  refine isFinitaryManifold_of_cover_of_triple_empty
    (![arc 0 (1 / 2), arc (1 / 3) (5 / 6), arc (2 / 3) (7 / 6)] : Fin 3 → Opens (AddCircle (1 : ℝ)))
    (fun x => ?_) (fun i => ?_) (fun i j hij hne => ?_) (fun i j k hij hjk => ?_)
  · obtain ⟨s, hs, rfl⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) x
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · refine ⟨2, 1, by norm_num, ?_⟩
      rw [← h0]
      exact AddCircle.coe_period (1 : ℝ)
    · rcases lt_or_ge s (1 / 2) with h1 | h1
      · exact ⟨0, s, ⟨h0, h1⟩, rfl⟩
      · rcases lt_or_ge s (5 / 6) with h2 | h2
        · exact ⟨1, s, ⟨by linarith, h2⟩, rfl⟩
        · exact ⟨2, s, ⟨by linarith, by linarith [hs.2]⟩, rfl⟩
  · fin_cases i
    · exact nonempty_arc_homeomorph (by norm_num) (by norm_num)
    · exact nonempty_arc_homeomorph (by norm_num) (by norm_num)
    · exact nonempty_arc_homeomorph (by norm_num) (by norm_num)
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | skip
    · change Nonempty
        (((arc 0 (1 / 2) : Set (AddCircle (1 : ℝ))) ∩ arc (1 / 3) (5 / 6) : Set _) ≃ₜ _)
      rw [h01]
      exact nonempty_arc_homeomorph (by norm_num) (by norm_num)
    · change Nonempty
        (((arc 0 (1 / 2) : Set (AddCircle (1 : ℝ))) ∩ arc (2 / 3) (7 / 6) : Set _) ≃ₜ _)
      rw [h02]
      exact nonempty_arc_homeomorph (by norm_num) (by norm_num)
    · change Nonempty
        (((arc (1 / 3) (5 / 6) : Set (AddCircle (1 : ℝ))) ∩ arc (2 / 3) (7 / 6) : Set _) ≃ₜ _)
      rw [h12]
      exact nonempty_arc_homeomorph (by norm_num) (by norm_num)
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> first
      | exact absurd hij (by decide)
      | exact absurd hjk (by decide)
      | exact h012

/-- The point `1/2` of the circle `ℝ/ℤ` is not `0`. -/
theorem addCircle_half_ne_zero : (((1 / 2 : ℝ) : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
  intro h
  have h1 := AddCircle.norm_half_period_eq (1 : ℝ)
  rw [h, norm_zero] at h1
  norm_num at h1

/-- No continuous real function on the circle `ℝ/ℤ` is injective: it takes the same value at
two opposite points.  In particular the circle does not embed in the line. -/
theorem not_exists_injective_addCircle :
    ¬ ∃ g : C(AddCircle (1 : ℝ), ℝ), Function.Injective g := by
  rintro ⟨g, hg⟩
  set c : AddCircle (1 : ℝ) := ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) with hc
  have hcc : c + c = 0 := by
    rw [hc, ← AddCircle.coe_add]
    norm_num
  have hcont : Continuous fun x : AddCircle (1 : ℝ) => g x - g (x + c) := by fun_prop
  have hneg : ∀ x : AddCircle (1 : ℝ), g (x + c) - g (x + c + c) = -(g x - g (x + c)) := by
    intro x
    rw [add_assoc, hcc, add_zero]
    ring
  have hzero : (0 : ℝ) ∈ range fun x : AddCircle (1 : ℝ) => g x - g (x + c) := by
    rcases le_total (g 0 - g (0 + c)) 0 with h | h
    · refine mem_range_of_exists_le_of_exists_ge hcont ⟨0, h⟩ ⟨0 + c, ?_⟩
      rw [hneg]
      linarith
    · refine mem_range_of_exists_le_of_exists_ge hcont ⟨0 + c, ?_⟩ ⟨0, h⟩
      rw [hneg]
      linarith
  obtain ⟨x, hx⟩ := hzero
  have h1 : x = x + c := hg (sub_eq_zero.1 hx)
  exact addCircle_half_ne_zero (left_eq_add.1 h1)

/-- The complement of a point in the circle `ℝ/ℤ` embeds in the line: it is an open interval of
length `1`. -/
theorem exists_isEmbedding_compl_singleton (x : AddCircle (1 : ℝ)) :
    ∃ g : C(({x}ᶜ : Set (AddCircle (1 : ℝ))), ℝ), IsEmbedding g := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  let φ := (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).toHomeomorphSourceTarget.symm
  exact ⟨⟨fun y => (φ y : ℝ), continuous_subtype_val.comp φ.continuous⟩,
    IsEmbedding.subtypeVal.comp φ.isEmbedding⟩

/-- The representative in the interval `(-1/2, 1/2]` of a point of the circle `ℝ/ℤ`. -/
noncomputable def circleLift (x : AddCircle (1 : ℝ)) : ℝ :=
  (AddCircle.equivIoc (1 : ℝ) (-1 / 2) x : ℝ)

theorem circleLift_mem (x : AddCircle (1 : ℝ)) : circleLift x ∈ Ioc (-1 / 2 : ℝ) (1 / 2) := by
  have h := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) x).2
  exact ⟨h.1, by have := h.2; unfold circleLift; linarith⟩

theorem coe_circleLift (x : AddCircle (1 : ℝ)) : ((circleLift x : ℝ) : AddCircle (1 : ℝ)) = x :=
  (AddCircle.equivIoc (1 : ℝ) (-1 / 2)).symm_apply_apply x

theorem circleLift_coe {s : ℝ} (hs : s ∈ Ioc (-1 / 2 : ℝ) (1 / 2)) :
    circleLift (s : AddCircle (1 : ℝ)) = s := by
  have hs' : s ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := ⟨hs.1, by have := hs.2; linarith⟩
  unfold circleLift
  rw [AddCircle.equivIoc_coe_eq hs']

theorem norm_eq_abs_circleLift (x : AddCircle (1 : ℝ)) : ‖x‖ = |circleLift x| := by
  have h := circleLift_mem x
  conv_lhs => rw [← coe_circleLift x]
  refine (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 ?_
  rw [abs_le]
  constructor <;> norm_num <;> linarith [h.1, h.2]

theorem continuousAt_circleLift {x : AddCircle (1 : ℝ)}
    (hx : x ≠ ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) : ContinuousAt circleLift x := by
  have hx' : x ≠ ((-1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    intro h
    apply hx
    rw [h]
    have : (1 / 2 : ℝ) = -1 / 2 + 1 := by norm_num
    rw [this, AddCircle.coe_add_period]
  exact continuousAt_subtype_val.comp (AddCircle.continuousAt_equivIoc (1 : ℝ) (-1 / 2) hx')

/-- The height function on the circle `ℝ/ℤ`: four times the distance to the base point, minus
one.  It is `-1` at the base point `0`, it is `1` at the opposite point `1/2`, and it vanishes
at the two points `±1/4`. -/
noncomputable def circleHeight : C(AddCircle (1 : ℝ), ℝ) :=
  ⟨fun x => 4 * ‖x‖ - 1, by fun_prop⟩

theorem circleHeight_apply (x : AddCircle (1 : ℝ)) : circleHeight x = 4 * ‖x‖ - 1 := rfl

theorem circleHeight_eq (x : AddCircle (1 : ℝ)) : circleHeight x = 4 * |circleLift x| - 1 := by
  rw [circleHeight_apply, norm_eq_abs_circleLift]

theorem circleHeight_mem_Icc (x : AddCircle (1 : ℝ)) : circleHeight x ∈ Icc (-1 : ℝ) 1 := by
  have h1 : ‖x‖ ≤ |(1 : ℝ)| / 2 := AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero
  have h0 := norm_nonneg x
  rw [abs_one] at h1
  rw [circleHeight_apply]
  constructor <;> linarith

theorem circleHeight_lt_one_iff (x : AddCircle (1 : ℝ)) :
    circleHeight x < 1 ↔ x ≠ ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  have h := circleLift_mem x
  rw [circleHeight_eq]
  constructor
  · rintro h1 rfl
    rw [circleLift_coe ⟨by norm_num, le_rfl⟩, abs_of_pos (by norm_num)] at h1
    norm_num at h1
  · intro hx
    have h2 : circleLift x ≠ 1 / 2 := fun h2 => hx (by rw [← h2, coe_circleLift])
    have h3 : circleLift x < 1 / 2 := lt_of_le_of_ne h.2 h2
    have h4 : |circleLift x| < 1 / 2 := abs_lt.2 ⟨by linarith [h.1], h3⟩
    linarith

theorem neg_one_lt_circleHeight_iff (x : AddCircle (1 : ℝ)) : -1 < circleHeight x ↔ x ≠ 0 := by
  rw [circleHeight_apply, ← norm_pos_iff]
  constructor <;> intro h <;> linarith

/-- The first piece of the circle cut by its height function is the complement of the top
point `1/2`. -/
theorem circleHeight_preimage_Ico :
    circleHeight ⁻¹' Ico (-1 : ℝ) 1 = {((1 / 2 : ℝ) : AddCircle (1 : ℝ))}ᶜ := by
  ext x
  simp only [mem_preimage, mem_Ico, mem_compl_iff, mem_singleton_iff]
  exact ⟨fun h => (circleHeight_lt_one_iff x).1 h.2,
    fun h => ⟨(circleHeight_mem_Icc x).1, (circleHeight_lt_one_iff x).2 h⟩⟩

/-- The second piece of the circle cut by its height function is the complement of the base
point `0`. -/
theorem circleHeight_preimage_Ioc :
    circleHeight ⁻¹' Ioc (-1 : ℝ) 1 = {(0 : AddCircle (1 : ℝ))}ᶜ := by
  ext x
  simp only [mem_preimage, mem_Ioc, mem_compl_iff, mem_singleton_iff]
  exact ⟨fun h => (neg_one_lt_circleHeight_iff x).1 h.1,
    fun h => ⟨(neg_one_lt_circleHeight_iff x).2 h, (circleHeight_mem_Icc x).2⟩⟩

theorem abs_circleLift_of_mem_zero {y : AddCircle (1 : ℝ)} (hy : y ∈ circleHeight ⁻¹' {(0 : ℝ)}) :
    |circleLift y| = 1 / 4 := by
  have h : circleHeight y = 0 := hy
  rw [circleHeight_eq] at h
  linarith

theorem abs_circleLift_of_mem_Ioo {x : AddCircle (1 : ℝ)}
    (hx : x ∈ circleHeight ⁻¹' Ioo (-1 : ℝ) 1) : 0 < |circleLift x| ∧ |circleLift x| < 1 / 2 := by
  have h : circleHeight x ∈ Ioo (-1 : ℝ) 1 := hx
  rw [circleHeight_eq] at h
  constructor <;> linarith [h.1, h.2]

theorem ne_half_of_mem_zero {y : AddCircle (1 : ℝ)} (hy : y ∈ circleHeight ⁻¹' {(0 : ℝ)}) :
    y ≠ ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  rw [← circleHeight_lt_one_iff]
  have h : circleHeight y = 0 := hy
  rw [h]
  norm_num

theorem ne_half_of_mem_Ioo {x : AddCircle (1 : ℝ)} (hx : x ∈ circleHeight ⁻¹' Ioo (-1 : ℝ) 1) :
    x ≠ ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) :=
  (circleHeight_lt_one_iff x).1 hx.2

theorem circleHeight_coe {s : ℝ} (hs : s ∈ Ioc (-1 / 2 : ℝ) (1 / 2)) :
    circleHeight (s : AddCircle (1 : ℝ)) = 4 * |s| - 1 := by
  rw [circleHeight_eq, circleLift_coe hs]

theorem abs_div_four_abs {t : ℝ} (ht : 0 < |t|) : |t / (4 * |t|)| = 1 / 4 := by
  rw [abs_div, abs_mul, abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  field_simp

theorem circleHeight_coe_div {t : ℝ} (ht : 0 < |t|) :
    circleHeight ((t / (4 * |t|) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
  have h := abs_div_four_abs ht
  have h' := abs_le.1 h.le
  rw [circleHeight_coe ⟨by linarith [h'.1], by linarith [h'.2]⟩, h]
  norm_num

theorem circleLift_coe_div {t : ℝ} (ht : 0 < |t|) :
    circleLift ((t / (4 * |t|) : ℝ) : AddCircle (1 : ℝ)) = t / (4 * |t|) := by
  have h := abs_div_four_abs ht
  have h' := abs_le.1 h.le
  exact circleLift_coe ⟨by linarith [h'.1], by linarith [h'.2]⟩

theorem abs_add_one_mul {u t : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) (ht : |t| = 1 / 4) :
    |(u + 1) * t| = (u + 1) / 4 := by
  rw [abs_mul, abs_of_pos (by linarith [hu.1]), ht]
  ring

theorem add_one_mul_mem {u t : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) (ht : |t| = 1 / 4) :
    (u + 1) * t ∈ Ioc (-1 / 2 : ℝ) (1 / 2) := by
  have h := abs_add_one_mul hu ht
  have h' : |(u + 1) * t| < 1 / 2 := by rw [h]; linarith [hu.2]
  have h'' := abs_lt.1 h'
  exact ⟨by linarith [h''.1], by linarith [h''.2]⟩

theorem circleHeight_coe_add_one_mul {u t : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) (ht : |t| = 1 / 4) :
    circleHeight (((u + 1) * t : ℝ) : AddCircle (1 : ℝ)) = u := by
  rw [circleHeight_coe (add_one_mul_mem hu ht), abs_add_one_mul hu ht]
  ring

/-- Over the open interval the circle, cut by its height function, is the product of the
interval with the level set over `0`: the point at height `u` on the side of the point
`y = ±1/4` of the level set is `(u + 1) y`. -/
noncomputable def circleHeightHomeomorph :
    (circleHeight ⁻¹' Ioo (-1 : ℝ) 1) ≃ₜ Ioo (-1 : ℝ) 1 × (circleHeight ⁻¹' {(0 : ℝ)}) where
  toFun x := (⟨circleHeight x, x.2⟩,
    ⟨((circleLift x / (4 * |circleLift x|) : ℝ) : AddCircle (1 : ℝ)),
      circleHeight_coe_div (abs_circleLift_of_mem_Ioo x.2).1⟩)
  invFun q := ⟨((((q.1 : ℝ) + 1) * circleLift q.2 : ℝ) : AddCircle (1 : ℝ)), by
    have h := circleHeight_coe_add_one_mul q.1.2 (abs_circleLift_of_mem_zero q.2.2)
    rw [mem_preimage, h]
    exact q.1.2⟩
  left_inv x := by
    have h := (abs_circleLift_of_mem_Ioo x.2).1
    apply Subtype.ext
    simp only
    rw [circleLift_coe_div h, circleHeight_eq]
    conv_rhs => rw [← coe_circleLift x.1]
    congr 1
    field_simp
    ring
  right_inv q := by
    obtain ⟨⟨u, hu⟩, ⟨y, hy⟩⟩ := q
    have ht := abs_circleLift_of_mem_zero hy
    have h1 := circleHeight_coe_add_one_mul hu ht
    have h2 := circleLift_coe (add_one_mul_mem hu ht)
    have h3 := abs_add_one_mul hu ht
    refine Prod.ext (Subtype.ext h1) (Subtype.ext ?_)
    simp only
    rw [h2, h3]
    conv_rhs => rw [← coe_circleLift y]
    congr 1
    have : u + 1 ≠ 0 := by linarith [hu.1]
    field_simp
  continuous_toFun := by
    have hL : Continuous fun x : circleHeight ⁻¹' Ioo (-1 : ℝ) 1 => circleLift x :=
      continuous_iff_continuousAt.2 fun x =>
        (continuousAt_circleLift (ne_half_of_mem_Ioo x.2)).comp continuousAt_subtype_val
    refine (Continuous.subtype_mk (circleHeight.continuous.comp continuous_subtype_val) _).prodMk
      (Continuous.subtype_mk ((AddCircle.continuous_mk' (1 : ℝ)).comp
        (hL.div (continuous_const.mul hL.abs) fun x => ?_)) _)
    exact mul_ne_zero (by norm_num) (abs_circleLift_of_mem_Ioo x.2).1.ne'
  continuous_invFun := by
    have hL : Continuous fun y : circleHeight ⁻¹' {(0 : ℝ)} => circleLift y :=
      continuous_iff_continuousAt.2 fun y =>
        (continuousAt_circleLift (ne_half_of_mem_zero y.2)).comp continuousAt_subtype_val
    refine Continuous.subtype_mk ((AddCircle.continuous_mk' (1 : ℝ)).comp ?_) _
    exact ((continuous_subtype_val.comp continuous_fst).add continuous_const).mul
      (hL.comp continuous_snd)

theorem circleHeightHomeomorph_fst (x : circleHeight ⁻¹' Ioo (-1 : ℝ) 1) :
    ((circleHeightHomeomorph x).1 : ℝ) = circleHeight x := rfl

/-- The level set of the height function over `0` consists of the two points `±1/4`. -/
theorem circleHeight_preimage_zero :
    circleHeight ⁻¹' {(0 : ℝ)} =
      {((1 / 4 : ℝ) : AddCircle (1 : ℝ)), ((-1 / 4 : ℝ) : AddCircle (1 : ℝ))} := by
  ext y
  constructor
  · intro hy
    rcases (abs_eq (by norm_num)).1 (abs_circleLift_of_mem_zero hy) with h | h
    · exact Or.inl (by rw [← h, coe_circleLift])
    · refine Or.inr ?_
      have h' : circleLift y = -1 / 4 := by rw [h]; norm_num
      rw [mem_singleton_iff, ← h', coe_circleLift]
  · rintro (rfl | rfl)
    · have h : circleHeight ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) = 4 * |(1 / 4 : ℝ)| - 1 :=
        circleHeight_coe ⟨by norm_num, by norm_num⟩
      rw [mem_preimage, h, abs_of_pos (by norm_num)]
      norm_num
    · have h : circleHeight ((-1 / 4 : ℝ) : AddCircle (1 : ℝ)) = 4 * |(-1 / 4 : ℝ)| - 1 :=
        circleHeight_coe ⟨by norm_num, by norm_num⟩
      rw [mem_preimage, h, abs_of_neg (by norm_num)]
      norm_num

/-- The level set of the height function over `0` is a manifold of dimension `1 - 1 = 0`: it
is finite, hence discrete. -/
theorem nonempty_chartedSpace_circleHeight_zero :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (1 - 1))) (circleHeight ⁻¹' {(0 : ℝ)})) := by
  have : Finite (circleHeight ⁻¹' {(0 : ℝ)}) := by
    rw [circleHeight_preimage_zero]
    exact Set.finite_coe_iff.2 (Set.toFinite _)
  have : Unique (EuclideanSpace ℝ (Fin (1 - 1))) :=
    show Unique (EuclideanSpace ℝ (Fin 0)) from inferInstance
  exact ⟨ChartedSpace.ofDiscreteTopology⟩

end Circle

section Embeddings

variable {X : Type u} {Y : Type v} {Z : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- An element of the space of embeddings is an injective map. -/
theorem Emb.injective (f : Emb X Y) : Function.Injective f :=
  f.2.injective

/-- The composite of two embeddings is the composite of the maps. -/
theorem Emb.comp_apply (g : Emb Y Z) (f : Emb X Y) (x : X) : Emb.comp g f x = g (f x) :=
  rfl

/-- The identity embedding is the identity map. -/
theorem Emb.id_apply (x : X) : Emb.id X x = x :=
  rfl

/-- Evaluation at a point is a homeomorphism from the space of embeddings of a one-point space
in `Y` to `Y`: the topology of the space of embeddings of a point is that of `Y`. -/
theorem Emb.isHomeomorph_eval_punit (Y : Type v) [TopologicalSpace Y] :
    IsHomeomorph fun f : Emb PUnit.{u + 1} Y => f PUnit.unit :=
  isHomeomorph_iff_exists_homeomorph.2
    ⟨{ toFun := fun f => f.1 PUnit.unit
       invFun := fun y => ⟨ContinuousMap.const _ y, IsEmbedding.of_subsingleton _⟩
       left_inv := fun _ => Subtype.ext (ContinuousMap.ext fun _ => rfl)
       right_inv := fun _ => rfl
       continuous_toFun := (continuous_eval_const PUnit.unit).comp continuous_subtype_val
       continuous_invFun := ContinuousMap.continuous_const'.subtype_mk _ }, rfl⟩

/-- On a locally compact space, evaluation of embeddings is jointly continuous. -/
theorem Emb.continuous_eval [LocallyCompactSpace X] :
    Continuous fun p : Emb X Y × X => p.1 p.2 :=
  (ContinuousEval.continuous_eval (F := C(X, Y))).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

/-- A family of embeddings that is jointly continuous in the parameter and the point is a
continuous map to the space of embeddings. -/
theorem Emb.continuous_of_continuous_uncurry {T : Type*} [TopologicalSpace T] (F : T → Emb X Y)
    (h : Continuous fun p : T × X => F p.1 p.2) : Continuous F :=
  (ContinuousMap.continuous_of_continuous_uncurry (fun t => (F t).1) h).subtype_mk _

/-- Composition of embeddings is jointly continuous when the middle space is locally compact.
So the embeddings of a locally compact space in itself, with the compact-open topology, form a
topological monoid. -/
theorem Emb.continuous_comp [LocallyCompactSpace Y] :
    Continuous fun p : Emb Y Z × Emb X Y => Emb.comp p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  exact ContinuousMap.continuous_comp'.comp
    ((continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst))

/-- The translations of the real line form a continuous path of embeddings. -/
theorem exists_continuous_translations :
    ∃ F : ℝ → Emb ℝ ℝ, Continuous F ∧ ∀ t x, F t x = x + t :=
  ⟨fun t => ⟨⟨fun x => x + t, by fun_prop⟩, (Homeomorph.addRight t).isEmbedding⟩,
    Emb.continuous_of_continuous_uncurry _ (by
      change Continuous fun p : ℝ × ℝ => p.2 + p.1
      fun_prop), fun _ _ => rfl⟩

/-- The inclusion of the line in the plane as the first axis is an embedding. -/
theorem exists_emb_axis : ∃ f : Emb ℝ (ℝ × ℝ), ∀ x, f x = (x, 0) :=
  ⟨⟨⟨fun x => (x, 0), by fun_prop⟩, isEmbedding_prodMkLeft 0⟩, fun _ => rfl⟩

/-- A constant map of the line is not an embedding. -/
theorem not_exists_emb_const : ¬ ∃ f : Emb ℝ ℝ, ∀ x, f x = 0 := by
  rintro ⟨f, hf⟩
  exact zero_ne_one (Emb.injective f ((hf 0).trans (hf 1).symm))

/-- The injective continuous map from the discrete space `ℕ` to the line with values
`0, 1, 1/2, 1/3, …` is not an embedding. -/
theorem not_exists_emb_harmonic :
    ¬ ∃ f : Emb ℕ ℝ, f 0 = 0 ∧ ∀ k : ℕ, f (k + 1) = 1 / ((k : ℝ) + 1) := by
  rintro ⟨f, h0, hf⟩
  obtain ⟨t, ht, hts⟩ := f.2.isInducing.isOpen_iff.1 (isOpen_discrete ({0} : Set ℕ))
  have h0t : (0 : ℝ) ∈ t := by
    have : (0 : ℕ) ∈ f ⁻¹' t := hts ▸ rfl
    simpa [h0] using this
  have hev := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (ht.mem_nhds h0t)
  obtain ⟨k, hk⟩ := hev.exists
  have hmem : (k + 1 : ℕ) ∈ (f.1 : ℕ → ℝ) ⁻¹' t := by
    change f (k + 1) ∈ t
    rw [hf]
    exact hk
  rw [hts] at hmem
  exact Nat.succ_ne_zero k hmem

/-- In a Euclidean space of positive dimension the disjoint union of two copies of the space
embeds in the space, as the disjoint union of two open balls of radius `1` whose centres have
distance `4`. -/
theorem nonempty_emb_two_euclidean (n : ℕ) :
    Nonempty (Emb (Σ _ : Fin 2, EuclideanSpace ℝ (Fin (n + 1)))
      (EuclideanSpace ℝ (Fin (n + 1)))) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let c : Fin 2 → E := ![0, EuclideanSpace.single (0 : Fin (n + 1)) (4 : ℝ)]
  let φ : ∀ i : Fin 2, OpenPartialHomeomorph E E := fun i =>
    OpenPartialHomeomorph.univBall (c i) 1
  have hφ : ∀ i, IsOpenEmbedding (φ i) := fun i =>
    (φ i).isOpenEmbedding (OpenPartialHomeomorph.univBall_source (c i) 1)
  have hmem : ∀ i x, φ i x ∈ Metric.ball (c i) 1 := fun i x => by
    have h : φ i x ∈ (φ i).target :=
      (φ i).map_source (by rw [OpenPartialHomeomorph.univBall_source]; exact Set.mem_univ x)
    rwa [OpenPartialHomeomorph.univBall_target (c i) one_pos] at h
  have h01 : dist (c 0) (c 1) = 4 := by
    change dist (0 : E) (EuclideanSpace.single (0 : Fin (n + 1)) (4 : ℝ)) = 4
    rw [dist_zero_left]
    exact (PiLp.norm_single 2 (fun _ : Fin (n + 1) => ℝ) 0 (4 : ℝ)).trans
      ((Real.norm_eq_abs 4).trans (abs_of_pos (by norm_num)))
  have hdist : ∀ i j : Fin 2, i ≠ j → 4 ≤ dist (c i) (c j) := by
    intro i j hij
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl
    · exact absurd rfl hij
    · exact h01.ge
    · rw [dist_comm]
      exact h01.ge
    · exact absurd rfl hij
  let ψ : (Σ _ : Fin 2, E) → E := fun p => φ p.1 p.2
  have hc : Continuous ψ := continuous_sigma fun i => (hφ i).continuous
  have ho : IsOpenMap ψ := isOpenMap_sigma.2 fun i => (hφ i).isOpenMap
  have hi : Function.Injective ψ := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    have hij : i = j := by
      by_contra hne
      have h1 : dist (φ i x) (c i) < 1 := hmem i x
      have h2 : dist (φ i x) (c j) < 1 := by
        have h3 : φ i x = φ j y := h
        rw [h3]
        exact hmem j y
      have h4 := dist_triangle_left (c i) (c j) (φ i x)
      linarith [hdist i j hne]
    subst hij
    have h3 : φ i x = φ i y := h
    rw [(hφ i).injective h3]
  exact ⟨⟨⟨ψ, hc⟩, (IsOpenEmbedding.of_continuous_injective_isOpenMap hc hi ho).isEmbedding⟩⟩

/-- In dimension `0` this fails: Euclidean space is a point, and two points do not embed in one
point. -/
theorem isEmpty_emb_two_euclidean_zero :
    IsEmpty (Emb (Σ _ : Fin 2, EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0))) := by
  refine ⟨fun e => ?_⟩
  have h : e ⟨(0 : Fin 2), 0⟩ = e ⟨(1 : Fin 2), 0⟩ :=
    Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
  have h2 : (0 : Fin 2) = 1 := (Sigma.mk.inj (Emb.injective e h)).1
  exact absurd h2 (by decide)

end Embeddings

section Category

variable {n : ℕ}

/-- Composition in the category of finitary manifolds is composition of maps. -/
theorem Mfld.comp_apply {L M N : Mfld.{u} n} (f : L ⟶ M) (g : M ⟶ N) (x : L) :
    (f ≫ g).1 x = g.1 (f.1 x) :=
  rfl

/-- The identity of a finitary manifold is the identity map. -/
theorem Mfld.id_apply (M : Mfld.{u} n) (x : M) : (𝟙 M : M ⟶ M).1 x = x :=
  rfl

/-- Two finitary manifolds are isomorphic in the category of manifolds and embeddings exactly
when they are homeomorphic. -/
theorem Mfld.nonempty_iso_iff (M N : Mfld.{u} n) : Nonempty (M ≅ N) ↔ Nonempty (M ≃ₜ N) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨{ toFun := e.hom.1
             invFun := e.inv.1
             left_inv := fun x => congrArg (fun f : M ⟶ M => f.1 x) e.hom_inv_id
             right_inv := fun x => congrArg (fun f : N ⟶ N => f.1 x) e.inv_hom_id
             continuous_toFun := e.hom.1.continuous
             continuous_invFun := e.inv.1.continuous }⟩
  · rintro ⟨e⟩
    exact ⟨{ hom := ⟨⟨e, e.continuous⟩, e.isEmbedding⟩
             inv := ⟨⟨e.symm, e.symm.continuous⟩, e.symm.isEmbedding⟩
             hom_inv_id := Subtype.ext (ContinuousMap.ext e.symm_apply_apply)
             inv_hom_id := Subtype.ext (ContinuousMap.ext e.apply_symm_apply) }⟩

/-- Every finitary manifold is an object of the category. -/
theorem Mfld.exists_object (M : TopCat.{u}) (h : IsFinitaryManifold n M) :
    ∃ N : Mfld.{u} n, N.1 = M :=
  ⟨⟨M, h⟩, rfl⟩

/-- The circle as an object of the category of manifolds of dimension `1`. -/
def circleMfld : Mfld.{0} 1 :=
  ⟨TopCat.of (AddCircle (1 : ℝ)), isFinitaryManifold_addCircle⟩

/-- Euclidean space as an object of the category of manifolds. -/
def euclideanMfld (n : ℕ) : Mfld.{0} n :=
  ⟨TopCat.of (EuclideanSpace ℝ (Fin n)), isFinitaryManifold_euclidean n⟩

/-- The morphisms are embeddings: the circle has none to the line, which receives continuous maps
from it. -/
theorem Mfld.isEmpty_hom_circle : IsEmpty (circleMfld ⟶ euclideanMfld 1) := by
  refine ⟨fun f => not_exists_injective_addCircle
    ⟨(⟨fun v => v 0, by fun_prop⟩ : C(EuclideanSpace ℝ (Fin 1), ℝ)).comp f.1, fun x y h => ?_⟩⟩
  refine Emb.injective f (PiLp.ext fun i => ?_)
  rw [Subsingleton.elim i 0]
  exact h

/-- Not every morphism is an isomorphism: in positive dimension two disjoint copies of a Euclidean
space embed in the space, which is connected. -/
theorem Mfld.exists_hom_not_iso (n : ℕ) :
    ∃ M : Mfld.{0} (n + 1), Nonempty (M ⟶ euclideanMfld (n + 1)) ∧
      IsEmpty (M ≅ euclideanMfld (n + 1)) := by
  refine ⟨⟨TopCat.of (Σ _ : Fin 2, EuclideanSpace ℝ (Fin (n + 1))),
    isFinitaryManifold_sigma fun _ => isFinitaryManifold_euclidean (n + 1)⟩,
    nonempty_emb_two_euclidean n, ⟨fun e => ?_⟩⟩
  obtain ⟨h⟩ := (Mfld.nonempty_iso_iff _ _).1 ⟨e⟩
  let g : EuclideanSpace ℝ (Fin (n + 1)) → Fin 2 := fun x => (h.symm x).1
  have hg : Continuous g := (continuous_sigma fun _ => continuous_const).comp h.symm.continuous
  have h01 : g (h ⟨0, 0⟩) = g (h ⟨1, 0⟩) := PreconnectedSpace.constant inferInstance hg
  simp [g] at h01

end Category

end FactorizationHomology
