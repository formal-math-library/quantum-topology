/-
The chain of a piece embedded in a manifold and its classes.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.CycleClass
import Canon.Lemmas.LowDimensionalTopology.Tower.OrientedChain
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# The chain of an embedded piece

The oriented chain of a complex in space, carried by an embedding of its union, has its boundary
over the frontier and, as one tetrahedron is embedded, nonzero classes at all points over the
interior.

## Main results

* `LowDimensionalTopology.Tower.exists_pieceChain`: the chain.

This file contains auxiliary lemmas only.
-/

open Finsupp Hyperbolic SingularSubdivision Manifold3.Straighten Set Topology
open Manifold3.GromovThurston

noncomputable section

universe u

namespace LowDimensionalTopology.Tower

variable {P : Set (EuclideanSpace ℝ (Fin 3))} {T : Finset (Finset (EuclideanSpace ℝ (Fin 3)))}

/-- The points of an affine simplex are its hull. -/
theorem range_affineSimplexIn {k : ℕ} (u : Fin (k + 1) → EuclideanSpace ℝ (Fin 3))
    (h : convexHull ℝ (range u) ⊆ P) :
    range (affineSimplexIn u h) = Subtype.val ⁻¹' convexHull ℝ (range u) := by
  refine Subset.antisymm (range_subset_iff.2 fun t => affineSimplex_mem_hull u t) fun x hx => ?_
  rw [mem_preimage, mem_convexHull_iff_exists_fintype] at hx
  obtain ⟨ι, _, w, p, hw, hw1, hp, hx⟩ := hx
  choose l hl using hp
  classical
  let t : Splx k := ⟨fun i => ∑ m ∈ Finset.univ.filter (l · = i), w m,
    fun i => Finset.sum_nonneg fun m _ => hw m,
    (Finset.sum_fiberwise Finset.univ l w).trans hw1⟩
  refine ⟨t, Subtype.ext ?_⟩
  rw [affineSimplexIn_apply, ← hx, ← Finset.sum_fiberwise Finset.univ l]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (∑ m ∈ Finset.univ.filter (l · = i), w m) • u i = _
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun m hm => by rw [← hl m, (Finset.mem_filter.1 hm).2]

/-- A complex with nonempty interior has a tetrahedron. -/
theorem exists_card_eq_four
    (hT : ∀ s ∈ T, s.card ≤ 4 ∧ AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 3)))
    (hne : (interior (⋃ s ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))).Nonempty) :
    ∃ s ∈ T, s.card = 4 := by
  classical
  by_contra hno
  push Not at hno
  refine hne.ne_empty ?_
  have h0 : ∀ s ∈ T, interior (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) = ∅ :=
    fun s hs => not_nonempty_iff_eq_empty.1 fun h => hno s hs (by
      have htop := interior_convexHull_nonempty_iff_affineSpan_eq_top.1 h
      have := (hT s hs).2.affineSpan_eq_top_iff_card_eq_finrank_add_one.1
        (by simpa [Subtype.range_coe_subtype] using htop)
      simpa using this)
  clear hno hne hT
  induction T using Finset.induction_on with
  | empty => simp
  | insert s U _ ih =>
    rw [Finset.set_biUnion_insert]
    rw [interior_union_isClosed_of_interior_empty (s.finite_toSet.isClosed_convexHull ℝ)
      (ih fun t ht => h0 t (Finset.mem_insert_of_mem ht))]
    exact h0 s (Finset.mem_insert_self s U)

variable {X : Type u} [TopologicalSpace X]

open scoped Classical in
/-- **The chain of an embedded piece.**  It has its boundary over the frontier and nonzero
classes over the interior. -/
theorem exists_pieceChain (S : CompleteStructure X)
    (hT : ∀ s ∈ T, s.Nonempty ∧ AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 3)) ∧
      ∀ u ⊆ s, u.Nonempty → u ∈ T)
    (hint : ∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ∩
      convexHull ℝ (u : Set _) ⊆ convexHull ℝ ((s : Set (EuclideanSpace ℝ (Fin 3))) ∩ u))
    (hP : P = ⋃ s ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    (hfr : ∀ x ∈ frontier P, ∃ s ∈ T, convexHull ℝ (s : Set _) ⊆ frontier P ∧
      x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    (hc : IsPreconnected (interior P)) (hne : (interior P).Nonempty)
    (jP : C(↥P, X)) (hemb : IsEmbedding jP)
    (hopen : ∀ U : Set P, IsOpen U → U ⊆ Subtype.val ⁻¹' interior P → IsOpen (jP '' U)) :
    ∃ c : SChain X 3,
      (∀ σ ∈ c.support, ∃ (v : Fin 4 → EuclideanSpace ℝ (Fin 3))
          (h : convexHull ℝ (range v) ⊆ P),
        Finset.univ.image v ∈ T ∧ σ = jP.comp (affineSimplexIn v h)) ∧
      (∀ τ ∈ (sbdry X 2 c).support, ∃ (u : Fin 3 → EuclideanSpace ℝ (Fin 3))
          (h : convexHull ℝ (range u) ⊆ P),
        Finset.univ.image u ∈ T ∧ convexHull ℝ (range u) ⊆ frontier P ∧
          τ = jP.comp (affineSimplexIn u h)) ∧
      ∀ p ∈ jP '' (Subtype.val ⁻¹' interior P), relativeClass ({p}ᶜ : Set X) c ≠ 0 := by
  have hcard : ∀ s ∈ T, s.card ≤ 4 := fun s hs => by
    have := (hT s hs).2.1.card_le_finrank_succ
    have h3 := Submodule.finrank_le (vectorSpan ℝ (range ((↑) : s → EuclideanSpace ℝ (Fin 3))))
    simp only [Fintype.card_coe, finrank_euclideanSpace_fin] at this h3
    omega
  obtain ⟨c₀, hsupp, hbdry, hall, huniq⟩ := exists_oriented_chain
    (fun s hs => ⟨(hT s hs).1, hcard s hs, (hT s hs).2.1, (hT s hs).2.2⟩) hint hP hfr
  have hinj : Function.Injective fun σ : C(Splx 3, P) => jP.comp σ := fun σ σ' e =>
    ContinuousMap.ext fun t => hemb.injective (ContinuousMap.congr_fun e t)
  have hpush : ∀ {m : ℕ} (x : SChain P m), ∀ σ ∈ (push jP m x).support,
      ∃ σ' ∈ x.support, jP.comp σ' = σ := fun {m} x σ hσ =>
    Finset.mem_image.1 (mapDomain_support hσ)
  refine ⟨push jP 3 c₀, fun σ hσ => ?_, fun τ hτ => ?_, fun p hp => ?_⟩
  · obtain ⟨σ', hσ', rfl⟩ := hpush c₀ σ hσ
    obtain ⟨v, h, -, hv, rfl⟩ := hsupp σ' hσ'
    exact ⟨v, h, hv, rfl⟩
  · rw [← push_sbdry] at hτ
    obtain ⟨τ', hτ', rfl⟩ := hpush _ τ hτ
    obtain ⟨u, h, hu, hf, rfl⟩ := hbdry τ' hτ'
    exact ⟨u, h, hu, hf, rfl⟩
  -- one embedded tetrahedron
  obtain ⟨s, hs, hs4⟩ := exists_card_eq_four (T := T) (fun s hs => ⟨hcard s hs, (hT s hs).2.1⟩)
    (hP ▸ hne)
  obtain ⟨σ₁, hσ₁, -⟩ := hall s hs hs4
  obtain ⟨v, hvP, hvi, hvT, rfl⟩ := hsupp σ₁ hσ₁
  set σ₁ := affineSimplexIn v hvP with hσ₁def
  let b : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    ⟨v, hvi, hvi.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)⟩
  have hint' : interior (convexHull ℝ (range v)) = {x | ∀ i, 0 < b.coord i x} :=
    b.interior_convexHull
  have hcoord : ∀ (t : Splx 3) i, b.coord i (σ₁ t : EuclideanSpace ℝ (Fin 3)) = t i := fun t i => by
    rw [affineSimplexIn_apply,
      ← Finset.univ.affineCombination_eq_linear_combination _ _ (stdSimplex.sum_eq_one t)]
    exact b.coord_apply_combination_of_mem (Finset.mem_univ i) (stdSimplex.sum_eq_one t)
  have hopenImage : σ₁ '' {t | ∀ i, t i ≠ 0} =
      Subtype.val ⁻¹' interior (convexHull ℝ (range v)) := by
    ext x
    rw [mem_preimage, hint']
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨t, ht, rfl⟩ i
      rw [hcoord]
      exact (stdSimplex.zero_le t i).lt_of_ne (ht i).symm
    · refine ⟨⟨fun i => b.coord i x.1, fun i => (hx i).le, b.sum_coord_apply_eq_one x.1⟩,
        fun i => (hx i).ne', Subtype.ext ?_⟩
      exact b.linear_combination_coord_eq_self x.1
  have := S.t2Space_and_secondCountableTopology.1
  have hσinj : Function.Injective (jP.comp σ₁) := fun t t' e => Subtype.ext <| funext fun i => by
    exact (hcoord t i).symm.trans ((congrArg (fun y : P => b.coord i y.1)
      (hemb.injective e)).trans (hcoord t' i))
  have hjr : ∀ {m : ℕ} (τ : C(Splx m, P)), range (jP.comp τ) = jP '' range τ := fun τ =>
    range_comp jP τ
  refine relativeClass_ne_zero_of_isEmbedding S (push jP 3 c₀)
    (IsInducing.subtypeVal.isPreconnected_image.1 ?_ |>.image _ jP.continuous.continuousOn)
    (fun τ hτ => ?_) (σ₀ := jP.comp σ₁) ?_
    ((jP.comp σ₁).continuous.isClosedEmbedding hσinj).isEmbedding ?_ ?_ (fun σ hσ hne' => ?_) hp
  · rw [Subtype.image_preimage_coe, inter_eq_right.2 interior_subset]
    exact hc
  · rw [← push_sbdry] at hτ
    obtain ⟨τ', hτ', rfl⟩ := hpush _ τ hτ
    obtain ⟨u, h, -, hf, rfl⟩ := hbdry τ' hτ'
    rw [hjr, disjoint_image_iff hemb.injective, range_affineSimplexIn]
    exact (disjoint_interior_frontier.mono_right hf).preimage _
  · show (mapDomain (fun σ => jP.comp σ) c₀) (jP.comp σ₁) ≠ 0
    rw [mapDomain_apply hinj]
    exact Finsupp.mem_support_iff.1 hσ₁
  · rw [ContinuousMap.coe_comp, image_comp, hopenImage]
    exact hopen _ (isOpen_interior.preimage continuous_subtype_val)
      (preimage_mono (interior_mono hvP))
  · rw [ContinuousMap.coe_comp, image_comp, hopenImage]
    exact image_mono (preimage_mono (interior_mono hvP))
  -- the open tetrahedron meets no other
  obtain ⟨σ', hσ', rfl⟩ := hpush c₀ σ hσ
  obtain ⟨v', hv'P, hv'i, hv'T, rfl⟩ := hsupp σ' hσ'
  rw [hjr, ContinuousMap.coe_comp, image_comp, disjoint_image_iff hemb.injective, hopenImage,
    range_affineSimplexIn]
  refine Disjoint.preimage _ (disjoint_left.2 fun x hx hx' => hne' (congrArg jP.comp ?_))
  have hmem := hint _ hvT _ hv'T
    ⟨by simpa using interior_subset hx, by simpa using hx'⟩
  have hsub : range v ⊆ range v' := by
    rintro _ ⟨i, rfl⟩
    by_contra hi
    have hz : b.coord i x = 0 := convexHull_min (t := {y | b.coord i y = 0}) ?_
      ((convex_singleton 0).affine_preimage (b.coord i)) hmem
    · exact (hint' ▸ hx : x ∈ {x | ∀ i, 0 < b.coord i x}) i |>.ne' hz
    · rintro y ⟨hy, hy'⟩
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      have hl : l ≠ i := fun e => hi (by simpa [e] using hy')
      exact b.coord_apply_ne hl.symm
  have heq : range v = range v' := by
    refine eq_of_subset_of_ncard_le hsub ?_ (finite_range v')
    rw [ncard_range_of_injective hvi.injective, ncard_range_of_injective hv'i.injective]
  refine (huniq _ hσ₁ _ hσ' ?_).symm
  rw [range_affineSimplexIn, range_affineSimplexIn, heq]

end LowDimensionalTopology.Tower

end
