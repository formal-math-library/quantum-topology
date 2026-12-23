import Canon.Manifold3.Heegaard
import Canon.Lemmas.Manifold3.Handlebody

/-!
# Heegaard splittings as gluings of two handlebodies

Ozsváth and Szabó (*Holomorphic disks and topological invariants for closed three-manifolds*,
Section 2.1) define a Heegaard splitting of genus `g` of `Y` as a decomposition `Y = U₀ ∪_Σ U₁`: two
handlebodies are glued along the surface `Σ` that bounds both. `Manifold3.IsHeegaardSplitting`
speaks of two subsets of `Y` instead, and the two agree.

## Main statements

* `Checks.HeegaardSplitting.isHeegaardSplitting_iff_exists_isGluing`: the two forms agree for
  coverings of a Hausdorff space.
-/

open Set Manifold3

namespace Checks.HeegaardSplitting

variable {M : Type*} [TopologicalSpace M] {g : ℕ} {H₁ H₂ : Set M}

/-- The map `p` exhibits `M` as the union `U₀ ∪_Σ U₁` of two copies of the standard handlebody of
genus `g` glued along a homeomorphism `f` of their boundary surfaces: it is a quotient map from the
disjoint union that identifies each boundary point `x` of the first copy with the boundary point
`f x` of the second, and no other two points. -/
structure IsGluing (f : frontier (handlebody g) ≃ₜ frontier (handlebody g))
    (p : handlebody g ⊕ handlebody g → M) : Prop where
  isQuotientMap : Topology.IsQuotientMap p
  injective_inl : Function.Injective (p ∘ Sum.inl)
  injective_inr : Function.Injective (p ∘ Sum.inr)
  inl_eq_inr_iff (x y : handlebody g) : p (.inl x) = p (.inr y) ↔
    ∃ h : (x : ℂ × ℝ) ∈ frontier (handlebody g), (f ⟨x, h⟩ : ℂ × ℝ) = y

/-- A covering of a Hausdorff space by two subsets is a Heegaard splitting exactly when the space is
the gluing of two handlebodies along their boundary surfaces and the subsets are the images of the
handlebodies. -/
theorem isHeegaardSplitting_iff_exists_isGluing [T2Space M] :
    IsHeegaardSplitting g H₁ H₂ ↔
      ∃ (f : frontier (handlebody g) ≃ₜ frontier (handlebody g))
        (p : handlebody g ⊕ handlebody g → M), IsGluing f p ∧
          range (p ∘ Sum.inl) = H₁ ∧ range (p ∘ Sum.inr) = H₂ := by
  have hc : IsCompact (handlebody g) := isCompact_handlebody g
  have : CompactSpace (handlebody g) := isCompact_iff_compactSpace.1 hc
  have hfr : frontier (handlebody g) ⊆ handlebody g := hc.isClosed.frontier_subset
  constructor
  · rintro ⟨hu, ⟨e₁, h₁⟩, e₂, h₂⟩
    have hf₁ (x : frontier (handlebody g)) : (e₁.symm ⟨x, hfr x.2⟩ : M) ∈ H₂ :=
      (h₁ _).2 (by simp)
    have hf₂ (x : frontier (handlebody g)) : (e₂.symm ⟨x, hfr x.2⟩ : M) ∈ H₁ :=
      (h₂ _).2 (by simp)
    let f : frontier (handlebody g) ≃ₜ frontier (handlebody g) :=
      { toFun x := ⟨e₂ ⟨e₁.symm ⟨x, hfr x.2⟩, hf₁ x⟩, (h₂ _).1 (Subtype.coe_prop _)⟩
        invFun x := ⟨e₁ ⟨e₂.symm ⟨x, hfr x.2⟩, hf₂ x⟩, (h₁ _).1 (Subtype.coe_prop _)⟩
        left_inv x := by simp
        right_inv x := by simp
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let p : handlebody g ⊕ handlebody g → M :=
      Sum.elim (Subtype.val ∘ e₁.symm) (Subtype.val ∘ e₂.symm)
    have hr₁ : range (p ∘ Sum.inl) = H₁ := by
      simp [p, range_comp]
    have hr₂ : range (p ∘ Sum.inr) = H₂ := by
      simp [p, range_comp]
    have hp : Continuous p := by fun_prop
    refine ⟨f, p, ⟨?_, ?_, ?_, fun x y => ?_⟩, hr₁, hr₂⟩
    · refine hp.isClosedMap.isQuotientMap hp fun m => ?_
      rcases (hu.symm ▸ mem_univ m : m ∈ H₁ ∪ H₂) with h | h
      · obtain ⟨x, hx⟩ := hr₁.symm ▸ h
        exact ⟨.inl x, hx⟩
      · obtain ⟨x, hx⟩ := hr₂.symm ▸ h
        exact ⟨.inr x, hx⟩
    · exact Subtype.val_injective.comp e₁.symm.injective
    · exact Subtype.val_injective.comp e₂.symm.injective
    · change ((e₁.symm x : H₁) : M) = (e₂.symm y : H₂) ↔ _
      constructor
      · intro h
        have hx : (x : ℂ × ℝ) ∈ frontier (handlebody g) := by
          simpa using (h₁ (e₁.symm x)).1 (h ▸ Subtype.coe_prop _)
        refine ⟨hx, ?_⟩
        simp [f, h]
      · rintro ⟨hx, h⟩
        have : e₂ ⟨e₁.symm x, hf₁ ⟨x, hx⟩⟩ = y := Subtype.ext h
        rw [← this]
        simp
  · rintro ⟨f, p, ⟨hq, hi, hj, hp⟩, rfl, rfl⟩
    have hc₁ : Continuous (p ∘ Sum.inl) := hq.continuous.comp continuous_inl
    have hc₂ : Continuous (p ∘ Sum.inr) := hq.continuous.comp continuous_inr
    let e₁ := (hc₁.isClosedEmbedding hi).isEmbedding.toHomeomorph
    let e₂ := (hc₂.isClosedEmbedding hj).isEmbedding.toHomeomorph
    refine ⟨?_, ⟨e₁.symm, fun x => ?_⟩, e₂.symm, fun x => ?_⟩
    · rw [range_comp, range_comp, ← image_union, range_inl_union_range_inr, image_univ,
        hq.surjective.range_eq]
    · obtain ⟨x, rfl⟩ := e₁.surjective x
      rw [e₁.symm_apply_apply]
      change p (.inl x) ∈ range _ ↔ _
      constructor
      · rintro ⟨y, hy⟩
        exact ((hp x y).1 hy.symm).1
      · intro hx
        exact ⟨⟨f ⟨x, hx⟩, hfr (f ⟨x, hx⟩).2⟩, ((hp x _).2 ⟨hx, rfl⟩).symm⟩
    · obtain ⟨x, rfl⟩ := e₂.surjective x
      rw [e₂.symm_apply_apply]
      change p (.inr x) ∈ range _ ↔ _
      constructor
      · rintro ⟨y, hy⟩
        obtain ⟨hy', h⟩ := (hp y x).1 hy
        exact h ▸ (f _).2
      · intro hx
        exact ⟨⟨f.symm ⟨x, hx⟩, hfr (f.symm ⟨x, hx⟩).2⟩,
          (hp _ x).2 ⟨(f.symm ⟨x, hx⟩).2, by simp⟩⟩

end Checks.HeegaardSplitting
