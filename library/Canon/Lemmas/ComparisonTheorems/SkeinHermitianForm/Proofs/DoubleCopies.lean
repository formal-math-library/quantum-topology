/-
The two copies of a handlebody in its double, as maps on the 3-sphere.
-/
import Canon.Bordism.Reverse
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.HandlebodyDouble
import Canon.WRT.SkeinHermitianForm.Double

/-!
# The two copies of a handlebody in its double

The two inclusions of the closed first handlebody in its double are given as maps on the 3-sphere.
They embed the handlebody, and the two copies meet along the Heegaard surface.

## Main results

* `ComparisonTheorems.SkeinHermitianForm.IsHandlebodyDouble.eq_iff`: where the two copies meet.
* `ComparisonTheorems.SkeinHermitianForm.IsHandlebodyDouble.isConnected_univ`: the double is connected.
* `ComparisonTheorems.SkeinHermitianForm.IsHandlebodyDouble.preservesAt`,
  `ComparisonTheorems.SkeinHermitianForm.IsHandlebodyDouble.comp_val`: the two inclusions of the open
  handlebody.
* `ComparisonTheorems.SkeinHermitianForm.IsHandlebodyDouble.reverse`: the double with the opposite
  orientation.
-/

open Set Metric Function WRT
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.SkeinHermitianForm.IsHandlebodyDouble

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} {s : HeegaardSplitting oF g}
  {N : BordismB.ClosedOrientedManifold 3}
  {i₁ i₂ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier}
  (h : IsHandlebodyDouble s N i₁ i₂)
include h

/-- The two inclusions are continuous and injective on the closed handlebody. -/
theorem continuousOn_and_injOn :
    (ContinuousOn i₁ (s.upper : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ ∧
      InjOn i₁ (s.upper : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ) ∧
    ContinuousOn i₂ (s.upper : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ ∧
      InjOn i₂ (s.upper : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ := by
  obtain ⟨S, e, H, j, ⟨-, hj, hji, -, hjr, -⟩, h₁, h₂, ⟨he₁, he₂, -⟩, -⟩ := h
  have hje := (hj.continuous.isClosedEmbedding hji).isEmbedding
  have key : ∀ i : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier, Continuous (i ∘ j) →
      Injective (i ∘ j) → ContinuousOn i (range j) ∧ InjOn i (range j) := fun i hi hi' => by
    refine ⟨?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (hi.comp hje.toHomeomorph.symm.continuous).congr fun x => ?_
      exact congrArg (fun y : range j => i y) (hje.toHomeomorph.apply_symm_apply x)
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
      exact congrArg j (hi' hxy)
  exact ⟨hjr ▸ key i₁ h₁.continuous he₁.injective, hjr ▸ key i₂ h₂.continuous he₂.injective⟩

/-- The two copies of the closed handlebody meet exactly along the Heegaard surface. -/
theorem eq_iff {x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∉ s.upper)
    (hy : y ∉ s.upper) : i₁ x = i₂ y ↔ x = y ∧ x ∉ s.lower := by
  obtain ⟨S, e, H, j, hj, -, -, ⟨-, -, -, he⟩, -⟩ := h
  obtain ⟨x, rfl⟩ := hj.2.2.2.2.1.ge hx
  obtain ⟨y, rfl⟩ := hj.2.2.2.2.1.ge hy
  exact (he x y).trans (and_congr hj.2.2.1.eq_iff.symm (mem_boundary_iff hj x))

/-- The double is connected. -/
theorem isConnected_univ : IsConnected (univ : Set N.carrier) := by
  have hH := s.isHeegaardSplitting
  obtain ⟨x, hx, hx'⟩ := hH.isConnected_inter.nonempty
  obtain ⟨⟨h₁, -⟩, h₂, -⟩ := h.continuousOn_and_injOn
  have hu : i₁ '' (s.upper : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ ∪
      i₂ '' (s.upper : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ = univ := by
    obtain ⟨S, e, H, j, hj, -, -, ⟨-, -, hu, -⟩, -⟩ := h
    rw [← hu, range_comp, range_comp, hj.2.2.2.2.1]
  rw [← hu]
  exact (hH.isConnected_fst.image i₁ h₁).union ⟨i₁ x, mem_image_of_mem i₁ hx, x, hx,
    ((h.eq_iff hx hx).2 ⟨rfl, hx'⟩).symm⟩ (hH.isConnected_fst.image i₂ h₂)

/-- On the open handlebody the two inclusions are local diffeomorphisms, the first preserves the
orientation of the sphere and the second reverses it. -/
theorem preservesAt {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ s.lower) :
    (IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ i₁ x ∧ s.orientation.PreservesAt N.orientation i₁ x) ∧
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ i₂ x ∧
        s.orientation.PreservesAt (-N.orientation) i₂ x := by
  obtain ⟨S, e, H, j, hj, h₁, h₂, -, ho₁, ho₂⟩ := h
  exact ⟨isLocalDiffeomorphAt_of_mem_lower hj h₁ ho₁ hx,
    isLocalDiffeomorphAt_of_mem_lower hj h₂ ho₂ hx⟩

/-- The two inclusions of the open handlebody are disjoint smooth embeddings.  The first preserves
the orientation, and the second reverses it. -/
theorem comp_val :
    (ContMDiff (𝓡 3) (𝓡 3) ∞ (i₁ ∘ (Subtype.val : s.lower → _)) ∧
      Injective (i₁ ∘ (Subtype.val : s.lower → _)) ∧
      s.lowerOrientation.Preserves N.orientation (i₁ ∘ (Subtype.val : s.lower → _))) ∧
    (ContMDiff (𝓡 3) (𝓡 3) ∞ (i₂ ∘ (Subtype.val : s.lower → _)) ∧
      Injective (i₂ ∘ (Subtype.val : s.lower → _)) ∧
      (-s.lowerOrientation).Preserves N.orientation (i₂ ∘ (Subtype.val : s.lower → _))) ∧
    Disjoint (range (i₁ ∘ (Subtype.val : s.lower → _)))
      (range (i₂ ∘ (Subtype.val : s.lower → _))) := by
  have hup : ∀ x : s.lower, (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ s.upper := fun x =>
    s.isSplittingCollar.disjoint.notMem_of_mem_left x.2
  have hs : ∀ (i : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier)
      (o : Manifold.Orientation (𝓡 3) N.carrier), InjOn i (s.upper : Set _)ᶜ →
        (∀ x ∈ s.lower, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ i x ∧
          s.orientation.PreservesAt o i x) →
        ContMDiff (𝓡 3) (𝓡 3) ∞ (i ∘ (Subtype.val : s.lower → _)) ∧
          Injective (i ∘ (Subtype.val : s.lower → _)) ∧
          s.lowerOrientation.Preserves o (i ∘ (Subtype.val : s.lower → _)) := fun i o hi ho =>
    ⟨fun x => (ho x x.2).1.contMDiffAt.comp x contMDiff_subtype_val.contMDiffAt,
      fun x y hxy => Subtype.ext (hi (hup x) (hup y) hxy),
      fun x => (ho x x.2).2.comp (s.preserves_lower x)
        ((ho x x.2).1.contMDiffAt.mdifferentiableAt (by simp))
        (contMDiff_subtype_val.contMDiffAt.mdifferentiableAt (n := ∞) (by simp))⟩
  obtain ⟨⟨-, hi₁⟩, -, hi₂⟩ := h.continuousOn_and_injOn
  obtain ⟨h₂, h₂', h₂o⟩ := hs i₂ _ hi₂ fun x hx => (h.preservesAt hx).2
  refine ⟨hs i₁ _ hi₁ fun x hx => (h.preservesAt hx).1, ⟨h₂, h₂', ?_⟩, ?_⟩
  · rwa [← Manifold.Orientation.preserves_neg_neg_iff, Manifold.Orientation.neg_neg]
  · rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hxy⟩
    exact ((h.eq_iff (hup x) (hup y)).1 hxy.symm).2 x.2

/-- The double with the opposite orientation is a double with the two copies exchanged. -/
theorem reverse : IsHandlebodyDouble s N.reverse i₂ i₁ := by
  obtain ⟨S, e, H, j, hj, h₁, h₂, ⟨hc₁, hc₂, hu, he⟩, ho₁, ho₂⟩ := h
  refine ⟨S, e, H, j, hj, h₂, h₁, ⟨hc₂, hc₁, (union_comm _ _).trans hu, fun x y => ?_⟩, ho₂, ?_⟩
  · exact eq_comm.trans ((he y x).trans
      ⟨fun ⟨h, hb⟩ => ⟨h.symm, h ▸ hb⟩, fun ⟨h, hb⟩ => ⟨h.symm, h ▸ hb⟩⟩)
  · show H.orientation.Preserves (- -N.orientation) (i₁ ∘ j)
    rwa [Manifold.Orientation.neg_neg]

end ComparisonTheorems.SkeinHermitianForm.IsHandlebodyDouble
