/-
Smooth pointed Heegaard diagrams with a collar of their surface.
-/
import Canon.Lemmas.FloerAnalysis.Diag.ChartCrossing
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Manifold3.PointedHeegaardDiagram
import Canon.Surface.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Smooth diagrams with a collar

The output of Morse theory in the form the analysis needs: an abstract oriented smooth surface
`X`, an orientation-preserving product neighbourhood `C : X × ℝ → M` of a Heegaard surface, and
smooth transverse circles and basepoints on `X` whose images at height zero form a pointed
Heegaard diagram.

## Main results

* `FloerAnalysis.Diag.exists_orientation_preserves_collar`: a collar orients its surface.
* `FloerAnalysis.Diag.IsSmoothDiagram.exists_crossing`: at every common point of two circles of a
  smooth diagram they cross in the three-manifold with a sign.
-/

open Set Function Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Diag

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The orientation of the line by the positive direction. -/
abbrev lineOrientation : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℝ)
    ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation

/-- The surface at height zero of a product neighbourhood. -/
abbrev level {X M : Type*} (C : X × ℝ → M) : X → M := fun p => C (p, 0)

variable {X : Type} [TopologicalSpace X] [ChartedSpace E2 X] [IsManifold (𝓡 2) ∞ X]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]

omit [T2Space M] in
/-- A connected orientable surface with a product neighbourhood in an oriented three-manifold has
an orientation for which the neighbourhood preserves the product orientation. -/
theorem exists_orientation_preserves_collar [ConnectedSpace X]
    (o₀ : Manifold.Orientation (𝓡 2) X) (o : Manifold.Orientation (𝓡 3) M) {C : X × ℝ → M}
    (hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C) :
    ∃ oX : Manifold.Orientation (𝓡 2) X, (oX.prod lineOrientation).Preserves o C := by
  have hd : ∀ z, Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C z) := fun z => by
    rw [← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (hC z) (by simp)]
    exact ((hC z).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hs : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) 1 C := hC.contMDiff.of_le (by simp)
  rcases Manifold.Orientation.eq_or_eq_neg (o.comap C hs hd) (o₀.prod lineOrientation) with h | h
  · exact ⟨o₀, h ▸ Manifold.Orientation.preserves_comap o C hs hd⟩
  · refine ⟨-o₀, ?_⟩
    rw [Manifold.Orientation.neg_prod, ← h]
    exact Manifold.Orientation.preserves_comap o C hs hd

/-- The oriented surface `X` with its product neighbourhood `C`, the circles `a`, `b` and the
points `w` on it give a smooth pointed Heegaard diagram of `(M, o)`: the neighbourhood preserves
orientation and has the two handlebodies on its two sides; the circles are smooth, and near a
common point of a lower and an upper circle they are the two axes of a chart. -/
structure IsSmoothDiagram (o : Manifold.Orientation (𝓡 3) M) (g k : ℕ)
    (oX : Manifold.Orientation (𝓡 2) X) (C : X × ℝ → M) (H₁ H₂ : Set M)
    (a b : Fin (g + k - 1) → Circle → X) (w : Fin k → X) : Prop where
  /-- The surface is closed of genus `g`. -/
  isOfType : Surface.IsOfType X g 0 0
  /-- The collar is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C
  /-- The collar is injective. -/
  injective : Injective C
  /-- The collar preserves orientation. -/
  preserves : (oX.prod lineOrientation).Preserves o C
  /-- The lower handlebody is on the non-positive side. -/
  mem_fst_iff : ∀ p t, C (p, t) ∈ H₁ ↔ t ≤ 0
  /-- The upper handlebody is on the non-negative side. -/
  mem_snd_iff : ∀ p t, C (p, t) ∈ H₂ ↔ 0 ≤ t
  /-- The surface at height zero is the Heegaard surface. -/
  range_eq : range (level C) = H₁ ∩ H₂
  /-- The lower circles are smooth. -/
  lower_isSmoothEmbedding : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (a i)
  /-- The upper circles are smooth. -/
  upper_isSmoothEmbedding : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (b j)
  /-- Near a common point two circles are the axes of a chart. -/
  exists_chart : ∀ i j s t, a i s = b j t → ∃ c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X,
    a i s ∈ c.source ∧ c (a i s) = 0 ∧ (∀ᶠ z in 𝓝 (a i s), z ∈ range (a i) ↔ c z 1 = 0) ∧
      ∀ᶠ z in 𝓝 (a i s), z ∈ range (b j) ↔ c z 0 = 0
  /-- The images at height zero are a pointed Heegaard diagram. -/
  isPointed : Manifold3.IsPointedHeegaardDiagram g k H₁ H₂ (fun i => level C ∘ a i)
    (fun j => level C ∘ b j) (level C ∘ w)

namespace IsSmoothDiagram

variable {o : Manifold.Orientation (𝓡 3) M} {g k : ℕ} {oX : Manifold.Orientation (𝓡 2) X}
  {C : X × ℝ → M} {H₁ H₂ : Set M} {a b : Fin (g + k - 1) → Circle → X} {w : Fin k → X}

/-- The surface at height zero is embedded. -/
theorem isEmbedding_level [CompactSpace X] (h : IsSmoothDiagram o g k oX C H₁ H₂ a b w) :
    IsEmbedding (level C) :=
  (Continuous.isClosedEmbedding
    (h.isLocalDiffeomorph.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))
    fun _ _ e => congrArg Prod.fst (h.injective e)).isEmbedding

/-- At every common point a lower and an upper circle cross in the three-manifold with a sign. -/
theorem exists_crossing [T2Space X] (h : IsSmoothDiagram o g k oX C H₁ H₂ a b w)
    (i j : Fin (g + k - 1)) (s t : Circle) (e : level C (a i s) = level C (b j t)) :
    ∃ ε : ℤˣ, Manifold3.IsHeegaardCrossing o H₁ H₂ (level C ∘ a i) (level C ∘ b j) s t ε := by
  have hab : a i s = b j t := congrArg Prod.fst (h.injective e)
  obtain ⟨c, hc, hp, hc0, hA, hB⟩ := h.exists_chart i j s t hab
  exact exists_isHeegaardCrossing_of_chart o h.isLocalDiffeomorph h.injective
    h.isPointed.isHeegaardSplitting h.mem_fst_iff h.mem_snd_iff
    (h.lower_isSmoothEmbedding i).isEmbedding (h.upper_isSmoothEmbedding j).isEmbedding
    hab.symm hc hp hc0 hA hB

/-- Distinct lower circles are disjoint on the surface. -/
theorem lower_disjoint (h : IsSmoothDiagram o g k oX C H₁ H₂ a b w) :
    Pairwise fun i i' => Disjoint (range (a i)) (range (a i')) := fun i i' hne => by
  have := h.isPointed.lower_disjoint hne
  simp only [range_comp] at this ⊢
  exact this.of_image

/-- Distinct upper circles are disjoint on the surface. -/
theorem upper_disjoint (h : IsSmoothDiagram o g k oX C H₁ H₂ a b w) :
    Pairwise fun j j' => Disjoint (range (b j)) (range (b j')) := fun j j' hne => by
  have := h.isPointed.upper_disjoint hne
  simp only [range_comp] at this ⊢
  exact this.of_image

/-- The basepoints are off the circles. -/
theorem basepoint_notMem (h : IsSmoothDiagram o g k oX C H₁ H₂ a b w) (m : Fin k) :
    w m ∉ (⋃ i, range (a i)) ∪ ⋃ j, range (b j) := fun hm => by
  refine (h.isPointed.basepoint_mem m).2 (hm.imp ?_ ?_) <;>
  · intro hm
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 hm
    exact mem_iUnion.2 ⟨i, s, congrArg (level C) hs⟩

/-- Every component of the surface cut along a family of circles holds one basepoint, if this
holds of the images at height zero. -/
theorem existsUnique_basepoint [CompactSpace X] (h : IsSmoothDiagram o g k oX C H₁ H₂ a b w)
    {c : Fin (g + k - 1) → Circle → X}
    (hc : ∀ x ∈ (H₁ ∩ H₂) \ Manifold3.circleSet (fun i => level C ∘ c i),
      ∃! m, (level C ∘ w) m ∈ connectedComponentIn
        ((H₁ ∩ H₂) \ Manifold3.circleSet (fun i => level C ∘ c i)) x)
    (p : X) (hp : p ∉ ⋃ i, range (c i)) :
    ∃! m, w m ∈ connectedComponentIn (⋃ i, range (c i))ᶜ p := by
  have hι := h.isEmbedding_level
  have hset : (H₁ ∩ H₂) \ Manifold3.circleSet (fun i => level C ∘ c i) =
      level C '' (⋃ i, range (c i))ᶜ := by
    rw [image_compl_eq_range_sdiff_image hι.injective, h.range_eq, image_iUnion]
    simp only [Manifold3.circleSet, range_comp]
  rw [hset] at hc
  have hmem := mem_image_of_mem (level C) (mem_compl hp)
  have heq : connectedComponentIn (level C '' (⋃ i, range (c i))ᶜ) (level C p) =
      level C '' connectedComponentIn (⋃ i, range (c i))ᶜ p := by
    refine Subset.antisymm ?_
      (hι.continuous.continuousOn.image_connectedComponentIn_subset (mem_compl hp))
    have hsub := connectedComponentIn_subset (level C '' (⋃ i, range (c i))ᶜ) (level C p)
    have hpre : IsPreconnected (level C ⁻¹'
        connectedComponentIn (level C '' (⋃ i, range (c i))ᶜ) (level C p)) := by
      rw [← hι.toIsInducing.isPreconnected_image,
        image_preimage_eq_of_subset (hsub.trans (image_subset_range _ _))]
      exact isPreconnected_connectedComponentIn
    intro x hx
    obtain ⟨u, -, rfl⟩ := hsub hx
    exact mem_image_of_mem _ (hpre.subset_connectedComponentIn (mem_connectedComponentIn hmem)
      (fun z hz => hι.injective.mem_set_image.1 (hsub hz)) hx)
  have := hc _ hmem
  simp only [heq, comp_apply, hι.injective.mem_set_image] at this
  exact this

end IsSmoothDiagram

end FloerAnalysis.Diag

end
