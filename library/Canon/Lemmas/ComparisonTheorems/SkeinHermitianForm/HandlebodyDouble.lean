/-
Doubles of the closed first handlebody of a Heegaard splitting.
-/
import Canon.Bordism.Glue
import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.Bordism.LevelCut
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.OverVectorSpace
import Canon.Lemmas.WRT.HeegaardPairing
import Canon.Manifold.Double
import Canon.WRT.QuantumRepresentation.MappingCylinder

/-!
# Doubles of handlebodies

The closed first handlebody `H` of a Heegaard splitting of the 3-sphere is a bordism from the empty
surface, with an embedding `j` in the sphere.  Gluing it to the same bordism with the opposite
orientation gives a closed oriented 3-manifold, which is its double.

## Main results

* `ComparisonTheorems.SkeinHermitianForm.mem_boundary_iff`: the boundary of `H` is the Heegaard surface.
* `ComparisonTheorems.SkeinHermitianForm.isDouble_of_isGluing`: `H` glued to its reverse is a double.
* `ComparisonTheorems.SkeinHermitianForm.exists_isDouble_of_isGluing`, `exists_isDouble`: so `H` has a
  double over `ℝ³`.
* `ComparisonTheorems.SkeinHermitianForm.isLocalDiffeomorphAt_of_mem_lower`: an inclusion of `H` on its
  interior.
* `ComparisonTheorems.SkeinHermitianForm.exists_isDouble_comp`: the two inclusions of a double as maps on
  the sphere.
-/

open scoped Manifold ContDiff
open BordismB Function Metric Set WRT

noncomputable section

namespace ComparisonTheorems.SkeinHermitianForm

section Bordism

variable {S : ClosedOrientedManifold 2} {H : BordismB (ClosedOrientedManifold.empty 2) S}

/-- A gluing of a bordism out of the empty surface and of its reverse is a double. -/
theorem isDouble_of_isGluing
    {X : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
    {k₁ k₂ : H.carrier → X.carrier} (hg : H.IsGluing H.reverse X k₁ k₂) :
    Manifold.IsDouble H.orientation X.orientation k₁ k₂ := by
  have h₁ : H.orientation.Preserves X.orientation k₁ :=
    preserves_of_interior hg.contMDiff_left hg.injective_mfderiv_left fun x hx =>
      hg.preservesAt_left x fun h => ((𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx
        (H.boundary_eq.ge (Or.inr h))
  have h₂ : (-H.orientation).Preserves X.orientation k₂ :=
    preserves_of_interior hg.contMDiff_right hg.injective_mfderiv_right fun x hx =>
      hg.preservesAt_right x fun h => ((𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx
        (H.reverse.boundary_eq.ge (Or.inl h))
  refine ⟨⟨hg.continuous_left.isClosedEmbedding hg.injective_left,
    hg.continuous_right.isClosedEmbedding hg.injective_right, hg.range_union, fun x y => ?_⟩,
    h₁, Manifold.Orientation.neg_preserves_iff.1 h₂⟩
  have hb : x ∈ (𝓡∂ (2 + 1)).boundary H.carrier ↔
      ∃ z, x = H.outCollar (Manifold.halfLineMk 0, z) := by
    rw [H.boundary_eq, mem_union, IsGluing.mem_outSeam_iff]
    exact or_iff_right fun ⟨q, _, _⟩ => isEmptyElim q.2
  rw [hb]
  exact (hg.eq_iff x y).trans ⟨fun ⟨z, hx, hy⟩ => ⟨hx.trans hy.symm, z, hx⟩,
    fun ⟨h, z, hz⟩ => ⟨z, hz, h ▸ hz⟩⟩

/-- A gluing of a bordism out of the empty surface and of its reverse, charted over `ℝ³`, is a
double. -/
theorem exists_isDouble_of_isGluing
    {X : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
    {k₁ k₂ : H.carrier → X.carrier} (hg : H.IsGluing H.reverse X k₁ k₂) :
    ∃ (N : ClosedOrientedManifold 3) (ψ : X.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ N.carrier),
      X.orientation.Preserves N.orientation ψ ∧
        Manifold.IsDouble H.orientation N.orientation (ψ ∘ k₁) (ψ ∘ k₂) := by
  have : BoundarylessManifold (𝓡∂ (2 + 1)) X.carrier :=
    ⟨fun x => ((𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).2 fun hx => by
      rcases X.boundary_eq.le hx with ⟨q, -, -⟩ | ⟨q, -, -⟩ <;> exact isEmptyElim q.2⟩
  let ψ := Manifold.OverVectorSpace.diffeomorph (𝓡∂ (2 + 1)) X.carrier ∞
  have hψ : X.orientation.Preserves (Manifold.OverVectorSpace.orientation X.orientation) ψ :=
    Manifold.OverVectorSpace.preserves_equiv X.orientation
  have := ψ.toHomeomorph.t2Space
  have := ψ.toHomeomorph.compactSpace
  obtain ⟨⟨h₁, h₂, hu, he⟩, ho₁, ho₂⟩ := isDouble_of_isGluing hg
  refine ⟨⟨Manifold.OverVectorSpace (𝓡∂ (2 + 1)) X.carrier,
    Manifold.OverVectorSpace.orientation X.orientation⟩, ψ, hψ,
    ⟨ψ.toHomeomorph.isClosedEmbedding.comp h₁, ψ.toHomeomorph.isClosedEmbedding.comp h₂, ?_,
      fun x y => ?_⟩, fun x => ?_, fun x => ?_⟩
  · rw [range_comp, range_comp, ← image_union, hu, image_univ]
    exact ψ.surjective.range_eq
  · exact ψ.injective.eq_iff.trans (he x y)
  · exact (hψ _).comp (ho₁ x) (ψ.mdifferentiable (by simp) _)
      (hg.contMDiff_left.mdifferentiable (by simp) _)
  · exact (Manifold.Orientation.preserves_neg_neg_iff.2 hψ _).comp (ho₂ x)
      (ψ.mdifferentiable (by simp) _) (hg.contMDiff_right.mdifferentiable (by simp) _)

variable (H) in
/-- A compact bordism out of the empty surface has a double. -/
theorem exists_isDouble :
    ∃ (N : ClosedOrientedManifold 3) (k₁ k₂ : H.carrier → N.carrier),
      ContMDiff (𝓡∂ (2 + 1)) (𝓡 3) ∞ k₁ ∧ ContMDiff (𝓡∂ (2 + 1)) (𝓡 3) ∞ k₂ ∧
        Manifold.IsDouble H.orientation N.orientation k₁ k₂ := by
  obtain ⟨X, k₁, k₂, hg⟩ : ∃ (X : BordismB (.empty 2) (.empty 2)) (k₁ k₂ : H.carrier → X.carrier),
    H.IsGluing H.reverse X k₁ k₂ := exists_isGluing H H.reverse
  obtain ⟨N, ψ, -, h⟩ := exists_isDouble_of_isGluing hg
  exact ⟨N, ψ ∘ k₁, ψ ∘ k₂, ψ.contMDiff.comp hg.contMDiff_left,
    ψ.contMDiff.comp hg.contMDiff_right, h⟩

end Bordism

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} {s : HeegaardSplitting oF g}
  {S : ClosedOrientedManifold 2} {e : F ≃ₘ^∞⟮J, 𝓡 2⟯ S.carrier}
  {H : BordismB (ClosedOrientedManifold.empty 2) S}
  {j : H.carrier → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The boundary of the closed first handlebody is the Heegaard surface. -/
theorem mem_boundary_iff (hj : FurtherNotions.IsFirstHandlebody s e H j) (w : H.carrier) :
    w ∈ (𝓡∂ (2 + 1)).boundary H.carrier ↔ j w ∉ s.lower := by
  obtain ⟨-, -, hi, -, hr, hb⟩ := hj
  rw [H.boundary_eq, mem_union, IsGluing.mem_outSeam_iff,
    or_iff_right fun ⟨q, _, _⟩ => isEmptyElim q.2]
  constructor
  · rintro ⟨y, rfl⟩ h
    obtain ⟨x, rfl⟩ := e.surjective y
    have h1 : s.bicollar (x, 0) ∈ ((s.lower : Set _) ∪ s.upper)ᶜ :=
      s.image_zero ▸ mem_image_of_mem _ (by simp)
    exact h1 (Or.inl (hb x ▸ h))
  · intro h
    have h1 : j w ∈ ((s.lower : Set _) ∪ s.upper)ᶜ := by
      rintro (h2 | h2)
      exacts [h h2, hr.le (mem_range_self w) h2]
    rw [← s.image_zero] at h1
    obtain ⟨⟨x, t⟩, ⟨-, rfl⟩, hx⟩ := h1
    exact ⟨e x, hi (hx.symm.trans (hb x).symm)⟩

/-- A map of the sphere which is smooth and preserves orientation on the closed first handlebody is
a local diffeomorphism on its interior and preserves the orientation of the sphere there. -/
theorem isLocalDiffeomorphAt_of_mem_lower (hj : FurtherNotions.IsFirstHandlebody s e H j)
    {N : ClosedOrientedManifold 3} {o : Manifold.Orientation (𝓡 3) N.carrier}
    {i : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier}
    (hi : ContMDiff (𝓡∂ (2 + 1)) (𝓡 3) ∞ (i ∘ j)) (ho : H.orientation.Preserves o (i ∘ j))
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ s.lower) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ i x ∧ s.orientation.PreservesAt o i x := by
  have hb := mem_boundary_iff hj
  obtain ⟨-, hjs, -, hjo, hjr, -⟩ := hj
  obtain ⟨w, rfl⟩ := hjr.ge fun h => s.isSplittingCollar.disjoint.le_bot ⟨hx, h⟩
  have hw : (𝓡∂ (2 + 1)).IsInteriorPoint w :=
    ((𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint w).2 fun h => (hb w).1 h hx
  have h1 := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp) hw
    (Filter.Eventually.of_forall fun y => hjs y)
    (Manifold.Orientation.PreservesAt.bijective_mfderiv (hjo w))
  have h2 := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp) hw
    (Filter.Eventually.of_forall fun y => hi y)
    (Manifold.Orientation.PreservesAt.bijective_mfderiv (ho w))
  have h3 := Manifold.isLocalDiffeomorphAt_of_comp_right h1 h2
  exact ⟨h3, (hjo w).of_comp_right (ho w) (h3.contMDiffAt.mdifferentiableAt (by simp))
    (hjs.mdifferentiable (by simp) w)⟩

/-- The two inclusions of a double of the closed first handlebody as maps on the sphere. -/
theorem exists_isDouble_comp (hj : FurtherNotions.IsFirstHandlebody s e H j) :
    ∃ (N : ClosedOrientedManifold 3)
      (i₁ i₂ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier),
      ContMDiff (𝓡∂ (2 + 1)) (𝓡 3) ∞ (i₁ ∘ j) ∧ ContMDiff (𝓡∂ (2 + 1)) (𝓡 3) ∞ (i₂ ∘ j) ∧
        Manifold.IsDouble H.orientation N.orientation (i₁ ∘ j) (i₂ ∘ j) := by
  obtain ⟨N, k₁, k₂, h⟩ := exists_isDouble H
  obtain ⟨x⟩ : Nonempty F := (compactSpace_of_bicollar s.isHeegaardSplitting s.isLocalDiffeomorph
    s.injective s.image_zero).2.1.toNonempty
  have h1 (k : H.carrier → N.carrier) : ∃ i, i ∘ j = k :=
    ⟨extend j k fun _ => k (H.outEnd (e x)), funext fun w => hj.2.2.1.extend_apply k _ w⟩
  obtain ⟨i₁, rfl⟩ := h1 k₁
  obtain ⟨i₂, rfl⟩ := h1 k₂
  exact ⟨N, i₁, i₂, h⟩

end ComparisonTheorems.SkeinHermitianForm
