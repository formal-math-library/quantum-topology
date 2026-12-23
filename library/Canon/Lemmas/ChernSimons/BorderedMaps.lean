/-
The maps of boundary circles induced by maps of bordered fields.
-/
import Canon.Lemmas.ChernSimons.BorderedFieldCut
import Canon.Lemmas.Manifold.OutwardMap

/-!
# Bordered fields: the maps of the boundary circles

A map of bordered fields induces a map of the boundary circles: smooth, orientation preserving,
over the map of surfaces and carrying one section to the other. An isomorphism induces a
diffeomorphism, and for a disjoint union the circles are the oriented sum of those of the parts.

## Main results

* `ChernSimons.BorderedField.Hom.exists_circleMap`, `ChernSimons.BorderedField.Iso.exists_circleMap`
* `ChernSimons.BorderedField.isUnion_of_isCompl`
* `ChernSimons.BorderedField.IsUnion.exists_circles_sum`
-/

open Bundle MulOpposite Set Function Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.BorderedField

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {W₁ W₂ W' W : BorderedField I G}

/-- The map of the boundary into the surface is injective. -/
theorem injective_incl (W : BorderedField I G) : Injective W.incl :=
  W.isBoundary.2.1.injective

/-- The points of the boundary circles lie on the boundary of the surface. -/
theorem range_incl (W : BorderedField I G) : range W.incl = W.IY.boundary W.carrier :=
  W.isBoundary.2.2.1

/-- A map over the surfaces which carries the boundary section into the boundary section gives
a map of the boundary circles. -/
theorem exists_circle_factor {base : W'.carrier → W.carrier} {map : W'.bundle.E → W.bundle.E}
    (hproj : ∀ q, W.bundle.proj (map q) = base (W'.bundle.proj q))
    (hmaps : MapsTo map (range W'.boundarySection) (range W.boundarySection)) :
    ∃ k : W'.circles.carrier → W.circles.carrier,
      W.incl ∘ k = base ∘ W'.incl ∧ map ∘ W'.boundarySection = W.boundarySection ∘ k := by
  choose k hk using fun x => hmaps (mem_range_self (f := W'.boundarySection) x)
  refine ⟨k, funext fun x => ?_, funext fun x => (hk x).symm⟩
  show W.incl (k x) = base (W'.incl x)
  rw [← W.proj_boundarySection, hk x, hproj, W'.proj_boundarySection]

/-- A map of bordered fields induces a smooth, injective, orientation-preserving map of the
boundary circles, over the map of surfaces, carrying one section to the other. -/
theorem Hom.exists_circleMap (h : Hom W' W) :
    ∃ k : W'.circles.carrier → W.circles.carrier, ContMDiff (𝓡 1) (𝓡 1) ∞ k ∧ Injective k ∧
      W.incl ∘ k = h.base ∘ W'.incl ∧ h.map ∘ W'.boundarySection = W.boundarySection ∘ k ∧
      W'.circles.orientation.Preserves W.circles.orientation k := by
  obtain ⟨k, hk, hks⟩ := exists_circle_factor h.proj_map fun _ ⟨x, hx⟩ =>
    let ⟨y, _, hy⟩ := h.map_boundarySection x
    ⟨y, hx ▸ hy⟩
  have hsm : ContMDiff (𝓡 1) (𝓡 1) ∞ k :=
    contMDiff_circles_of_comp (hk ▸ h.contMDiff_base.comp W'.contMDiff_incl)
  refine ⟨k, hsm, Injective.of_comp (f := W.incl) ?_, hk, hks,
    W'.isBoundary.preserves_of_comp W.isBoundary (h.contMDiff_base.mdifferentiable (by simp))
      h.preserves (hsm.mdifferentiable (by simp)) hk.symm⟩
  rw [hk]
  exact h.injective_base.comp W'.injective_incl

/-- An isomorphism of bordered fields induces an orientation-preserving diffeomorphism of the
boundary circles. -/
theorem Iso.exists_circleMap (h : Iso W' W) :
    ∃ k : W'.circles.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ W.circles.carrier,
      W.incl ∘ k = h.base ∘ W'.incl ∧ h.map ∘ W'.boundarySection = W.boundarySection ∘ k ∧
      W'.circles.orientation.Preserves W.circles.orientation k := by
  obtain ⟨k, hk, hks⟩ := exists_circle_factor h.proj_map
    (mapsTo_iff_image_subset.2 h.image_boundarySection.subset)
  have hsurj : Surjective k := fun y => by
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := h.image_boundarySection.ge (mem_range_self y)
    refine ⟨x, W.injective_incl ?_⟩
    rw [← W.proj_boundarySection, ← W.proj_boundarySection,
      show W.boundarySection (k x) = W.boundarySection y from (congrFun hks x).symm.trans hx]
  have hinj : Injective k := Injective.of_comp (f := W.incl)
    (hk ▸ h.base.injective.comp W'.injective_incl)
  let e : W'.circles.carrier ≃ W.circles.carrier := Equiv.ofBijective k ⟨hinj, hsurj⟩
  have hsm : ContMDiff (𝓡 1) (𝓡 1) ∞ k :=
    contMDiff_circles_of_comp (hk ▸ h.base.contMDiff.comp W'.contMDiff_incl)
  have hinv : W'.incl ∘ e.symm = h.base.symm ∘ W.incl := funext fun y => by
    have hy : W.incl (k (e.symm y)) = h.base (W'.incl (e.symm y)) := congrFun hk _
    rw [show k (e.symm y) = y from e.apply_symm_apply y] at hy
    show W'.incl (e.symm y) = h.base.symm (W.incl y)
    rw [hy, h.base.symm_apply_apply]
  refine ⟨{ toEquiv := e, contMDiff_toFun := hsm, contMDiff_invFun :=
      contMDiff_circles_of_comp (hinv ▸ h.base.symm.contMDiff.comp W.contMDiff_incl) },
    hk, hks, ?_⟩
  exact W'.isBoundary.preserves_of_comp W.isBoundary (h.base.contMDiff.mdifferentiable (by simp))
    h.preserves (hsm.mdifferentiable (by simp)) hk.symm

/-- A map of fields takes exactly the boundary points of its source to the boundary. -/
theorem Hom.mem_range_incl (h : Hom W' W) {z : W'.carrier} (hz : h.base z ∈ range W.incl) :
    z ∈ range W'.incl := by
  rw [W'.range_incl]
  refine (W'.IY.isInteriorPoint_or_isBoundaryPoint z).resolve_left fun hzi => ?_
  have hd : MDifferentiableAt W'.IY W.IY h.base z :=
    (h.contMDiff_base z).mdifferentiableAt (by simp)
  have h1 := hd.isInteriorPoint_of_surjective_mfderiv (h.preserves z).bijective_mfderiv.2 hzi
  rw [W.range_incl] at hz
  exact disjoint_left.1 W.IY.disjoint_interior_boundary h1 hz

/-- Maps of fields onto complementary parts of the surface are a disjoint union: every value of
the boundary section is the image of one of a part. -/
theorem isUnion_of_isCompl (h₁ : Hom W₁ W) (h₂ : Hom W₂ W)
    (hc : IsCompl (range h₁.base) (range h₂.base)) : IsUnion h₁ h₂ := by
  have mapsIn : ∀ {V : BorderedField I G} (h : Hom V W),
      h.map '' range V.boundarySection ⊆ range W.boundarySection := by
    rintro V h _ ⟨_, ⟨x, rfl⟩, rfl⟩
    obtain ⟨y, -, hy⟩ := h.map_boundarySection x
    exact ⟨y, hy⟩
  have covers : ∀ {V : BorderedField I G} (h : Hom V W) (y : W.circles.carrier),
      W.incl y ∈ range h.base → W.boundarySection y ∈ h.map '' range V.boundarySection := by
    rintro V h y ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := h.mem_range_incl (z := z) ⟨y, hz.symm⟩
    obtain ⟨y', hy', hs⟩ := h.map_boundarySection x
    obtain rfl : y' = y := W.injective_incl (hy'.trans hz)
    exact ⟨_, mem_range_self x, hs.symm⟩
  refine ⟨hc, subset_antisymm (union_subset (mapsIn h₁) (mapsIn h₂)) ?_⟩
  rintro _ ⟨y, rfl⟩
  exact (hc.codisjoint.top_le (mem_univ (W.incl y))).imp (covers h₁ y) (covers h₂ y)

/-- The boundary circles of a disjoint union are the oriented sum of those of the two parts. -/
theorem IsUnion.exists_circles_sum {h₁ : Hom W₁ W} {h₂ : Hom W₂ W} (hu : IsUnion h₁ h₂)
    {k₁ : W₁.circles.carrier → W.circles.carrier} {k₂ : W₂.circles.carrier → W.circles.carrier}
    (e₁ : W.incl ∘ k₁ = h₁.base ∘ W₁.incl) (e₂ : W.incl ∘ k₂ = h₂.base ∘ W₂.incl) :
    ∃ Φ : (W₁.circles.carrier ⊕ W₂.circles.carrier) ≃ₘ⟮𝓡 1, 𝓡 1⟯ W.circles.carrier,
      ⇑Φ = Sum.elim k₁ k₂ ∧
        (W₁.circles.orientation.sum W₂.circles.orientation).Preserves W.circles.orientation Φ := by
  have key : ∀ {V : BorderedField I G} (h : Hom V W) {k : V.circles.carrier → W.circles.carrier},
      W.incl ∘ k = h.base ∘ V.incl →
      ContMDiff (𝓡 1) (𝓡 1) ∞ k ∧ Injective k ∧
        V.circles.orientation.Preserves W.circles.orientation k ∧
        range k = W.incl ⁻¹' range h.base := by
    intro V h k e
    obtain ⟨k', hs, hi, he, -, ho⟩ := h.exists_circleMap
    obtain rfl : k = k' := funext fun x =>
      W.injective_incl ((congrFun e x).trans (congrFun he x).symm)
    refine ⟨hs, hi, ho, ext fun y => ⟨?_, fun ⟨z, hz⟩ => ?_⟩⟩
    · rintro ⟨x, rfl⟩
      exact ⟨V.incl x, (congrFun e x).symm⟩
    · obtain ⟨x, rfl⟩ := h.mem_range_incl (z := z) ⟨y, hz.symm⟩
      exact ⟨x, W.injective_incl ((congrFun e x).trans hz)⟩
  obtain ⟨hs₁, hi₁, ho₁, hr₁⟩ := key h₁ e₁
  obtain ⟨hs₂, hi₂, ho₂, hr₂⟩ := key h₂ e₂
  refine Manifold.Orientation.exists_diffeomorph_sum hs₁ hs₂ hi₁ hi₂ ho₁ ho₂ ?_
  rw [hr₁, hr₂]
  exact ⟨hu.1.disjoint.preimage _, codisjoint_iff.2 (by
    show W.incl ⁻¹' range h₁.base ∪ W.incl ⁻¹' range h₂.base = univ
    rw [← preimage_union, show range h₁.base ∪ range h₂.base = univ from hu.1.sup_eq_top,
      preimage_univ])⟩

end ChernSimons.BorderedField

end
