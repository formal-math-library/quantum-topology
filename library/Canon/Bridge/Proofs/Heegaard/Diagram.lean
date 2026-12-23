/-
Pointed Heegaard diagrams from systems of curves on an embedded surface.
-/
import Canon.Bridge.Proofs.Heegaard.CurveSystem
import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Other.Proofs.Floer.Heegaard.Diagram

/-!
# Pointed Heegaard diagrams from the other part of the library

A system of circles on a surface embedded as the Heegaard surface of a splitting, whose circles
bound discs in the two handlebodies, is a pointed Heegaard diagram of this library. In
particular a diagram of the other part of the library that defines a manifold gives one of this library, on
a splitting of any space homeomorphic to that manifold, with the same niceness and
admissibility.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.isPointedHeegaardDiagram_image`.
* `Canon.Floer.Heegaard.PointedHeegaardDiagram.exists_isPointedHeegaardDiagram`.
-/

open Set Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Floer.Heegaard

namespace CurveSystem

variable {X : Type*} [TopologicalSpace X] {M : Type*} [TopologicalSpace M] {ι : X → M}

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {o : ManifoldOrientation (𝓡 2) X}

/-- A transverse system of circles on an embedded Heegaard surface, with one base point in each
piece of the surface cut along either family and with circles that bound discs in the two
handlebodies, is a pointed Heegaard diagram. -/
theorem isPointedHeegaardDiagram_image [T2Space M] {g k : ℕ} {H₁ H₂ : Set M}
    (hH : Manifold3.IsHeegaardSplitting g H₁ H₂) (hι : IsEmbedding ι)
    (hr : range ι = H₁ ∩ H₂) {c : CurveSystem X (g + k - 1) k} (ht : c.IsTransverse o)
    (hαd : Pairwise (Disjoint on c.alpha)) (hβd : Pairwise (Disjoint on c.beta))
    (hk : 0 < k) (hbase : ∀ i, c.base i ∈ c.complement)
    (hA : ∀ z ∈ (c.alphaUnion)ᶜ, ∃! i, c.base i ∈ connectedComponentIn (c.alphaUnion)ᶜ z)
    (hB : ∀ z ∈ (c.betaUnion)ᶜ, ∃! i, c.base i ∈ connectedComponentIn (c.betaUnion)ᶜ z)
    {α β : Fin (g + k - 1) → Circle → M} (hα : ∀ i, range (α i) = ι '' c.alpha i)
    (hβ : ∀ i, range (β i) = ι '' c.beta i) (hαe : ∀ i, IsEmbedding (α i))
    (hβe : ∀ i, IsEmbedding (β i))
    (hlow : ∀ i, ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ H₁ ∧
      (∀ z : closedBall (0 : ℂ) 1, F z ∈ H₂ ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = α i u)
    (hup : ∀ i, ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ H₂ ∧
      (∀ z : closedBall (0 : ℂ) 1, F z ∈ H₁ ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = β i u) :
    Manifold3.IsPointedHeegaardDiagram g k H₁ H₂ α β (ι ∘ c.base) := by
  have hsetA : Manifold3.circleSet α = ι '' c.alphaUnion := by
    rw [alphaUnion, image_iUnion]
    exact iUnion_congr hα
  have hsetB : Manifold3.circleSet β = ι '' c.betaUnion := by
    rw [betaUnion, image_iUnion]
    exact iUnion_congr hβ
  have hcomp : ∀ {A : Set X} {T : Set M}, T = ι '' A →
      (∀ z ∈ Aᶜ, ∃! i, c.base i ∈ connectedComponentIn Aᶜ z) →
      ∀ x ∈ (H₁ ∩ H₂) \ T,
        ∃! i, (ι ∘ c.base) i ∈ connectedComponentIn ((H₁ ∩ H₂) \ T) x := by
    intro A T hT hu x hx
    subst hT
    rw [← hr, ← image_compl_eq_range_sdiff_image hι.injective] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simp only [← hr, connectedComponentIn_range_sdiff hι A hy, comp_apply,
      hι.injective.mem_set_image]
    exact hu y hy
  refine ⟨hH, hαe, hβe, fun i => ?_, fun i => ?_, fun i j h => ?_, fun i j h => ?_, hlow, hup,
    ?_, hk, fun i j h => ?_, fun i => ?_, hcomp hsetA hA, hcomp hsetB hB⟩
  · exact hα i ▸ hr ▸ image_subset_range _ _
  · exact hβ i ▸ hr ▸ image_subset_range _ _
  · show Disjoint _ _
    rw [hα, hα]
    exact disjoint_image_of_injective hι.injective (hαd h)
  · show Disjoint _ _
    rw [hβ, hβ]
    exact disjoint_image_of_injective hι.injective (hβd h)
  · rw [hsetA, hsetB, ← image_inter hι.injective, ← hr]
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨c', hc', -⟩ := (ht p hp).some.exists_isCrossingChart hι
    exact ⟨c', hc'⟩
  · have hi : c.base i ∈ (c.alphaUnion)ᶜ := fun h' => hbase i (Or.inl h')
    exact (hA _ hi).unique (mem_connectedComponentIn hi)
      (hι.injective h ▸ mem_connectedComponentIn hi)
  · rw [hsetA, hsetB, ← hr, ← image_union]
    exact ⟨mem_range_self _, fun h => hbase i (hι.injective.mem_set_image.1 h)⟩

end CurveSystem

namespace PointedHeegaardDiagram

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

/-- The plane read as the complex numbers. -/
private def planeIso : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr

/-- A circle of a disc system of a handlebody has a parametrisation that extends to a disc
meeting the boundary exactly in the circle. -/
theorem exists_disc_of_boundsDiscSystem {M : Type*} [TopologicalSpace M] {m : ℕ} {U V : Set M}
    {c : Fin m → Set M} (h : BoundsDiscSystem U (U ∩ V) c) (i : Fin m) :
    ∃ γ : Circle → M, IsEmbedding γ ∧ range γ = c i ∧
      ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ U ∧
        (∀ z : closedBall (0 : ℂ) 1, F z ∈ V ↔ ‖(z : ℂ)‖ = 1) ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = γ u := by
  obtain ⟨e, he, -, -⟩ := h
  obtain ⟨hemb, hsub, hF, hc⟩ := he i
  have hL : ∀ z : closedBall (0 : ℂ) 1, planeIso (z : ℂ) ∈ closedBall 0 1 := fun z => by
    rw [mem_closedBall_zero_iff, planeIso.norm_map]
    exact mem_closedBall_zero_iff.1 z.2
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  let j : closedBall (0 : ℂ) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1 :=
    fun z => (⟨planeIso z, hL z⟩, ⟨0, h0⟩)
  have hj : IsEmbedding j := by
    refine (Continuous.isClosedEmbedding ?_ fun z w hzw => ?_).isEmbedding
    · exact ((planeIso.continuous.comp continuous_subtype_val).subtype_mk _).prodMk continuous_const
    · exact Subtype.ext (planeIso.injective
        (congrArg (fun p => (p.1 : EuclideanSpace ℝ (Fin 2))) hzw))
  have hcm : ∀ u : Circle, (u : ℂ) ∈ closedBall (0 : ℂ) 1 := fun u => by
    rw [mem_closedBall_zero_iff, Circle.norm_coe]
  let γ : Circle → M := fun u => e i (j ⟨u, hcm u⟩)
  have hcirc : IsEmbedding fun u : Circle => (u : ℂ) := IsEmbedding.subtypeVal
  have hγ : IsEmbedding γ := (hemb.comp hj).comp (hcirc.codRestrict _ hcm)
  refine ⟨γ, hγ, ?_, e i ∘ j, hemb.comp hj, (range_comp_subset_range _ _).trans hsub,
    fun z => ?_, fun z u hzu => congrArg (e i ∘ j) (Subtype.ext hzu)⟩
  · rw [← hc]
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨j ⟨u, hcm u⟩, ⟨(planeIso.norm_map _).trans (Circle.norm_coe u), rfl⟩, rfl⟩
    · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
      have hu : planeIso.symm (w.1 : EuclideanSpace ℝ (Fin 2)) ∈ Submonoid.unitSphere ℂ := by
        simp [Submonoid.unitSphere, hw1]
      refine ⟨⟨_, hu⟩, congrArg (e i) ?_⟩
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext hw2.symm)
      exact planeIso.apply_symm_apply _
  · have hU : e i (j z) ∈ U := hsub (mem_range_self _)
    have := hF (j z)
    simp only [j, LinearIsometryEquiv.norm_map] at this
    exact ⟨fun hV => this.1 ⟨hU, hV⟩, fun h => (this.2 h).2⟩

/-- A diagram that defines a manifold gives a pointed Heegaard diagram on every space
homeomorphic to the manifold. -/
theorem exists_isPointedHeegaardDiagram {M' : Type*} [TopologicalSpace M'] [T2Space M']
    {M : Type*} [TopologicalSpace M] [T2Space M] (f : M' ≃ₜ M) (H : PointedHeegaardDiagram)
    (hM : H.DefinesManifold M') :
    ∃ (H₁ H₂ : Set M) (α β : Fin (H.genus + H.numBasepoints - 1) → Circle → M)
      (ι : H.surface → M), IsEmbedding ι ∧ range ι = H₁ ∩ H₂ ∧
      (∀ i, range (α i) = ι '' H.curves.alpha i) ∧ (∀ i, range (β i) = ι '' H.curves.beta i) ∧
      Manifold3.IsPointedHeegaardDiagram H.genus H.numBasepoints H₁ H₂ α β
        (ι ∘ H.curves.base) := by
  obtain ⟨ι, U, V, hι, hUV, hr, hU, hV⟩ := hM
  choose a hae har Fa hFae hFas hFav hFab using exists_disc_of_boundsDiscSystem hU
  choose b hbe hbr Fb hFbe hFbs hFbv hFbb using
    exists_disc_of_boundsDiscSystem (V := U) (inter_comm U V ▸ hV)
  have hιf : IsEmbedding (f ∘ ι) := f.isEmbedding.comp hι
  have hr' : range (f ∘ ι) = f '' U ∩ f '' V := by
    rw [range_comp, hr, image_inter f.injective]
  have hα : ∀ i, range (f ∘ a i) = (f ∘ ι) '' H.curves.alpha i := fun i => by
    rw [range_comp, har, image_image]
    rfl
  have hβ : ∀ i, range (f ∘ b i) = (f ∘ ι) '' H.curves.beta i := fun i => by
    rw [range_comp, hbr, image_image]
    rfl
  refine ⟨f '' U, f '' V, fun i => f ∘ a i, fun i => f ∘ b i, f ∘ ι, hιf, hr', hα, hβ,
    CurveSystem.isPointedHeegaardDiagram_image ((Bridge.isHeegaardSplitting_ofOther hUV).image f)
      hιf hr' H.isTransverse H.alpha_disjoint H.beta_disjoint H.numBasepoints_pos
      H.base_mem_complement H.existsUnique_base_alpha H.existsUnique_base_beta hα hβ
      (fun i => f.isEmbedding.comp (hae i)) (fun i => f.isEmbedding.comp (hbe i))
      (fun i => ⟨f ∘ Fa i, f.isEmbedding.comp (hFae i),
        range_comp f (Fa i) ▸ image_mono (hFas i),
        fun z => f.injective.mem_set_image.trans (hFav i z),
        fun z u h => congrArg f (hFab i z u h)⟩)
      (fun i => ⟨f ∘ Fb i, f.isEmbedding.comp (hFbe i),
        range_comp f (Fb i) ▸ image_mono (hFbs i),
        fun z => f.injective.mem_set_image.trans (hFbv i z),
        fun z u h => congrArg f (hFbb i z u h)⟩)⟩

end PointedHeegaardDiagram

end Canon.Floer.Heegaard

end
