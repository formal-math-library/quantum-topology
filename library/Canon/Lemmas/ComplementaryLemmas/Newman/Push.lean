/-
Maps of the homology along subsets.
-/
import Canon.Lemmas.Manifold.HalfSpaceEmbedding
import Canon.Lemmas.SingularHomology.Detection
import Canon.Lemmas.SingularHomology.LocalMap

/-!
# Maps of the homology along subsets

A continuous map `f : X → Y` with `f⁻¹(B) ⊆ A` sends the complement of `A` into the complement of
`B`, so it induces maps `H_i(X | A; R) → H_i(Y | B; R)`.

## Main definitions

* `ComplementaryLemmas.Newman.push R f h i`: the map `H_i(X | A; R) → H_i(Y | B; R)`.

## Main results

* `ComplementaryLemmas.Newman.push_push`, `ComplementaryLemmas.Newman.restrict_push`,
  `ComplementaryLemmas.Newman.push_restrict`: composites.
* `ComplementaryLemmas.Newman.bijective_push_of_isOpenEmbedding`: excision.
* `ComplementaryLemmas.Newman.isDetectedAlong_of_charts`: detection by points, for manifolds.
* `ComplementaryLemmas.Newman.exists_restrict_eq_of_finite`: a local class at one point of a finite set
  comes from a class along the set that vanishes at the other points.
-/

open AlgebraicTopology CategoryTheory Set Topology

universe u v

namespace ComplementaryLemmas.Newman

section Push

variable (R : Type v) [CommRing R] {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {A : Set X} {B : Set Y} {C : Set Z}

/-- The map `H_i(X | A; R) → H_i(Y | B; R)` of a continuous map `f` with `f⁻¹(B) ⊆ A`. -/
noncomputable def push (f : C(X, Y)) (h : f ⁻¹' B ⊆ A) (i : ℕ) :
    homologyAlong R A i →ₗ[R] homologyAlong R B i :=
  (relativeHomology.map R f (subset_univ Aᶜ) (subset_univ Bᶜ) (mapsTo_univ _ _)
    (fun _ hx hfx => hx (h hfx)) i).hom

/-- The map of the identity from the homology along a set to itself is the identity. -/
theorem push_id {f : C(X, X)} (hf : f = ContinuousMap.id X) (h : f ⁻¹' A ⊆ A) (i : ℕ)
    (α : homologyAlong R A i) : push R f h i α = α := by
  subst hf
  exact congrArg (fun φ => φ.hom α) (homologyAlong.restrict_self R A i)

/-- The map of a composite is the composite of the maps. -/
theorem push_push {f : C(X, Y)} {g : C(Y, Z)} {k : C(X, Z)} (hk : g.comp f = k)
    (hf : f ⁻¹' B ⊆ A) (hg : g ⁻¹' C ⊆ B) (i : ℕ) (α : homologyAlong R A i) :
    push R g hg i (push R f hf i α) =
      push R k (hk ▸ (preimage_mono hg).trans hf : k ⁻¹' C ⊆ A) i α := by
  subst hk
  exact (congrArg (fun φ => φ.hom α) (relativeHomology.map_comp R f g (subset_univ Aᶜ)
    (subset_univ Bᶜ) (subset_univ Cᶜ) (mapsTo_univ _ _) (fun _ hx hfx => hx (hf hfx))
    (mapsTo_univ _ _) (fun _ hx hfx => hx (hg hfx)) i)).symm

/-- The restriction of an image. -/
theorem restrict_push {f : C(X, Y)} {B' : Set Y} (hf : f ⁻¹' B ⊆ A) (h : B' ⊆ B) (i : ℕ)
    (α : homologyAlong R A i) :
    (homologyAlong.restrict R h i).hom (push R f hf i α) =
      push R f ((preimage_mono h).trans hf) i α :=
  push_push R (g := ContinuousMap.id Y) rfl hf h i α

/-- The image of a restriction. -/
theorem push_restrict {f : C(X, Y)} {A' : Set X} (h : A' ⊆ A) (hf : f ⁻¹' B ⊆ A') (i : ℕ)
    (α : homologyAlong R A i) :
    push R f hf i ((homologyAlong.restrict R h i).hom α) = push R f (hf.trans h) i α :=
  push_push R (f := ContinuousMap.id X) rfl h hf i α

/-- A map into the complement of `B` induces zero on the homology along `B`. -/
theorem push_eq_zero (f : C(X, Y)) (h : f ⁻¹' B ⊆ A) (hf : ∀ x, f x ∉ B) (i : ℕ)
    (α : homologyAlong R A i) : push R f h i α = 0 := by
  have h0 : f ⁻¹' B ⊆ (∅ : Set X) := fun x hx => (hf x hx).elim
  rw [← push_restrict R (empty_subset A) h0 i α, homologyAlong.eq_zero_of_empty R rfl i
    ((homologyAlong.restrict R (empty_subset A) i).hom α), map_zero]

/-- **Excision.**  An open embedding `g` induces isomorphisms from the homology along the preimage
of a closed subset of its range. -/
theorem bijective_push_of_isOpenEmbedding {g : C(X, Y)} (hg : IsOpenEmbedding g)
    (hB : IsClosed B) (hBg : B ⊆ range g) (hA : A = g ⁻¹' B) (i : ℕ) :
    Function.Bijective (push R g hA.ge i) := by
  have := relativeHomology.isIso_map_of_isOpenEmbedding R g hg hB hBg (congrArg compl hA)
    (fun _ hx hfx => hx (hA.ge hfx)) i
  exact ConcreteCategory.bijective_of_isIso _

end Push

section Detect

variable (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X]

/-- **Detection.**  Along compact subsets of a Hausdorff space with charts in `ℝⁿ`, `n > 0`, the
classes of degree `n` are detected by the points. -/
theorem isDetectedAlong_of_charts [T2Space X] {n : ℕ} [NeZero n]
    (hX : ∀ x : X, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    {K : Set X} (hK : IsCompact K) : IsDetectedAlong R n K := by
  refine (vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts R (fun x => ?_) hK).2
  obtain ⟨e, he⟩ := hX x
  exact ⟨e.source, fun p => EuclideanHalfSpace.expChart n (e p), e.open_source, he,
    ((EuclideanHalfSpace.expChart n).isOpenEmbedding rfl).comp e.isOpenEmbedding_restrict⟩

variable {R}

/-- A local class at a point `x` of a finite set `S` is the restriction of a class along `S` that
vanishes at the other points of `S`. -/
theorem exists_restrict_eq_of_finite [T1Space X] {S : Set X} (hS : S.Finite) {x : X} (hx : x ∈ S)
    (i : ℕ) (μ : homologyAlong R ({x} : Set X) i) :
    ∃ ν : homologyAlong R S i,
      (homologyAlong.restrict R (singleton_subset_iff.2 hx) i).hom ν = μ ∧
      ∀ y (hy : y ∈ S), y ≠ x →
        (homologyAlong.restrict R (singleton_subset_iff.2 hy) i).hom ν = 0 := by
  -- the open set `N` of the points that are not in `S \ {x}`
  have hZ : IsClosed (S \ {x}) := (hS.subset sdiff_subset).isClosed
  let N : Set X := (S \ {x})ᶜ
  have hN : IsOpen N := hZ.isOpen_compl
  have hxN : x ∈ N := fun h => h.2 rfl
  let ι : C(N, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : IsOpenEmbedding ι := hN.isOpenEmbedding_subtypeVal
  have hpre : ({⟨x, hxN⟩} : Set N) = ι ⁻¹' {x} := by
    ext y
    simp [ι, Subtype.ext_iff]
  have hpreS : ι ⁻¹' S ⊆ ({⟨x, hxN⟩} : Set N) := by
    rintro ⟨y, hy⟩ hyS
    by_contra h
    exact hy ⟨hyS, fun h' => h (Subtype.ext h')⟩
  obtain ⟨m, hm⟩ := (bijective_push_of_isOpenEmbedding R hι isClosed_singleton
    (singleton_subset_iff.2 ⟨⟨x, hxN⟩, rfl⟩) hpre i).2 μ
  refine ⟨push R ι hpreS i m, ?_, fun y hy hyx => ?_⟩
  · rw [← hm, restrict_push]
  · rw [restrict_push]
    refine push_eq_zero R _ _ (fun z hz => ?_) i m
    exact z.2 ⟨(show (z : X) = y from hz) ▸ hy, fun h => hyx ((show (z : X) = y from hz) ▸ h)⟩

end Detect

end ComplementaryLemmas.Newman
