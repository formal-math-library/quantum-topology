/-
Colourings of a closed set of the plane with prescribed values at marked points.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Colourings of a planar network

The number of locally constant two-colourings of a set of the plane with given values at finitely
many of its points records which of these points lie in one component.  The number of a union of
two closed sets that meet in finitely many points is the sum, over the colourings of these points,
of the products of the numbers of the two parts.

## Main definitions

* `DefectTQFT.FrobeniusNetwork.colourings`: the colourings.

## Main results

* `DefectTQFT.FrobeniusNetwork.card_colourings_union`: the number for a union.
* `DefectTQFT.FrobeniusNetwork.finite_colourings`: there are finitely many for a finite union of
  preconnected sets.
-/

open Set

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

variable {α β : Type*}

/-- The locally constant colourings of `T` with the values `g` at the points `e`. -/
def colourings (T : Set (ℝ × ℝ)) (e : α → ℝ × ℝ) (g : α → Bool) : Set (T → Bool) :=
  {f | IsLocallyConstant f ∧ ∀ i, ∀ h : e i ∈ T, f ⟨e i, h⟩ = g i}

/-- A finite union of preconnected sets has finitely many colourings. -/
theorem finite_colourings {ι : Type*} [Finite ι] (s : ι → Set (ℝ × ℝ)) {T : Set (ℝ × ℝ)}
    (hs : ∀ j, IsPreconnected (s j)) (hT : T = ⋃ j, s j) (e : α → ℝ × ℝ) (g : α → Bool) :
    (colourings T e g).Finite := by
  classical
  let F : (T → Bool) → ι → Option Bool := fun f j =>
    if h : (s j).Nonempty then some (f ⟨h.some, hT ▸ mem_iUnion.2 ⟨j, h.some_mem⟩⟩) else none
  refine Set.Finite.of_finite_image (f := F) (toFinite _) ?_
  intro f hf f' hf' h
  funext ⟨x, hx⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hT ▸ hx)
  have hne : (s j).Nonempty := ⟨x, hj⟩
  have hc := congrFun h j
  simp only [F, dif_pos hne, Option.some.injEq] at hc
  have key : ∀ φ : T → Bool, IsLocallyConstant φ →
      φ ⟨x, hx⟩ = φ ⟨hne.some, hT ▸ mem_iUnion.2 ⟨j, hne.some_mem⟩⟩ := fun φ hφ => by
    have hsub : s j ⊆ T := hT ▸ subset_iUnion s j
    refine hφ.apply_eq_of_isPreconnected (s := Subtype.val ⁻¹' s j) ?_ hj hne.some_mem
    refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hsub]
    exact hs j
  rw [key f hf.1, key f' hf'.1, hc]

/-- **Gluing.** A colouring of a union of two closed sets that meet only at the points `m` is a
colouring of these points with colourings of the two parts. -/
theorem card_colourings_union [Finite β] [Fintype (β → Bool)] {T₁ T₂ : Set (ℝ × ℝ)}
    (h₁ : IsClosed T₁) (h₂ : IsClosed T₂) {m : β → ℝ × ℝ} (hm₁ : ∀ i, m i ∈ T₁)
    (hm₂ : ∀ i, m i ∈ T₂) (hmeet : T₁ ∩ T₂ ⊆ range m) {e : α → ℝ × ℝ} (he : ∀ i, e i ∈ T₂)
    (g : α → Bool) (hf₁ : ∀ h, (colourings T₁ m h).Finite)
    (hf₂ : ∀ h, (colourings T₂ (Sum.elim m e) (Sum.elim h g)).Finite) :
    Nat.card (colourings (T₁ ∪ T₂) e g) = ∑ h : β → Bool,
      Nat.card (colourings T₁ m h) * Nat.card (colourings T₂ (Sum.elim m e) (Sum.elim h g)) := by
  have : ∀ h, Finite (colourings T₁ m h) := fun h => (hf₁ h).to_subtype
  have : ∀ h, Finite (colourings T₂ (Sum.elim m e) (Sum.elim h g)) := fun h => (hf₂ h).to_subtype
  simp_rw [← Nat.card_prod]
  rw [← Nat.card_sigma]
  refine Nat.card_congr ?_
  let r₁ : (↥(T₁ ∪ T₂) → Bool) → T₁ → Bool := fun f x => f ⟨x, Or.inl x.2⟩
  let r₂ : (↥(T₁ ∪ T₂) → Bool) → T₂ → Bool := fun f x => f ⟨x, Or.inr x.2⟩
  have hlc₁ : ∀ f, IsLocallyConstant f → IsLocallyConstant (r₁ f) := fun f hf =>
    hf.comp_continuous (continuous_subtype_val.subtype_mk _)
  have hlc₂ : ∀ f, IsLocallyConstant f → IsLocallyConstant (r₂ f) := fun f hf =>
    hf.comp_continuous (continuous_subtype_val.subtype_mk _)
  classical
  let glue : (T₁ → Bool) → (T₂ → Bool) → ↥(T₁ ∪ T₂) → Bool := fun f f' x =>
    if hx : x.1 ∈ T₁ then f ⟨x, hx⟩ else f' ⟨x, x.2.resolve_left hx⟩
  have hglue₂ : ∀ (h : β → Bool), ∀ f ∈ colourings T₁ m h,
      ∀ f' ∈ colourings T₂ (Sum.elim m e) (Sum.elim h g), ∀ x : T₂,
        glue f f' ⟨x, Or.inr x.2⟩ = f' x := by
    intro h f hf f' hf' x
    simp only [glue]
    split
    · rename_i hx
      obtain ⟨i, hi⟩ := hmeet ⟨hx, x.2⟩
      have e₁ := hf.2 i (hm₁ i)
      have e₂ := hf'.2 (Sum.inl i) (hm₂ i)
      simp only [Sum.elim_inl] at e₂
      have i₁ : (⟨(x : ℝ × ℝ), hx⟩ : T₁) = ⟨m i, hm₁ i⟩ := Subtype.ext hi.symm
      have i₂ : x = ⟨m i, hm₂ i⟩ := Subtype.ext hi.symm
      rw [i₁, i₂, e₁, e₂]
    · rfl
  have hglue : ∀ (h : β → Bool), ∀ f ∈ colourings T₁ m h,
      ∀ f' ∈ colourings T₂ (Sum.elim m e) (Sum.elim h g), glue f f' ∈ colourings (T₁ ∪ T₂) e g := by
    intro h f hf f' hf'
    refine ⟨(IsLocallyConstant.iff_continuous _).2 ?_, fun i hi => ?_⟩
    · refine continuousOn_univ.1 (?_ : ContinuousOn _ univ)
      have hu : (univ : Set ↥(T₁ ∪ T₂)) = (Subtype.val ⁻¹' T₁) ∪ (Subtype.val ⁻¹' T₂) := by
        exact (eq_univ_of_forall fun x => x.2).symm
      rw [hu]
      refine ContinuousOn.union_of_isClosed ?_ ?_ (h₁.preimage continuous_subtype_val)
        (h₂.preimage continuous_subtype_val) <;> rw [continuousOn_iff_continuous_domRestrict]
      · have e : (Subtype.val ⁻¹' T₁).domRestrict (glue f f') = fun x => f ⟨x.1.1, x.2⟩ := by
          funext x
          exact dif_pos x.2
        rw [e]
        exact hf.1.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      · have e : (Subtype.val ⁻¹' T₂).domRestrict (glue f f') = fun x => f' ⟨x.1.1, x.2⟩ := by
          funext x
          exact hglue₂ h f hf f' hf' ⟨x.1.1, x.2⟩
        rw [e]
        exact hf'.1.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    · rw [hglue₂ h f hf f' hf' ⟨e i, he i⟩]
      exact hf'.2 (Sum.inr i) (he i)
  refine
    { toFun := fun f => ⟨fun i => f.1 ⟨m i, Or.inl (hm₁ i)⟩,
        ⟨r₁ f.1, hlc₁ _ f.2.1, fun _ _ => rfl⟩,
        ⟨r₂ f.1, hlc₂ _ f.2.1, fun i hi => ?_⟩⟩
      invFun := fun p => ⟨glue p.2.1.1 p.2.2.1, hglue p.1 _ p.2.1.2 _ p.2.2.2⟩
      left_inv := fun f => ?_
      right_inv := fun p => ?_ }
  · cases i with
    | inl i => rfl
    | inr i => exact f.2.2 i _
  · refine Subtype.ext (funext fun x => ?_)
    simp only [glue, r₁, r₂]
    split <;> rfl
  · obtain ⟨h, ⟨f, hf⟩, ⟨f', hf'⟩⟩ := p
    have e : ∀ (h' : β → Bool) (g₁ : colourings T₁ m h')
        (g₂ : colourings T₂ (Sum.elim m e) (Sum.elim h' g)), h' = h → g₁.1 = f → g₂.1 = f' →
        (⟨h', g₁, g₂⟩ : Σ h : β → Bool, colourings T₁ m h ×
          colourings T₂ (Sum.elim m e) (Sum.elim h g)) = ⟨h, ⟨f, hf⟩, ⟨f', hf'⟩⟩ := by
      rintro _ ⟨_, _⟩ ⟨_, _⟩ rfl rfl rfl
      rfl
    refine e _ _ _ (funext fun i => ?_) (funext fun x => ?_) (funext fun x => ?_)
    · exact (dif_pos (hm₁ i)).trans (hf.2 i _)
    · exact dif_pos x.2
    · exact hglue₂ h f hf f' hf' x

end DefectTQFT.FrobeniusNetwork

end
