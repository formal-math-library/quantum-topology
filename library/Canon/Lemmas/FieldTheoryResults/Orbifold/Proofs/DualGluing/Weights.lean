/-
Euler weights of a glued triangulation.
-/
import Canon.DefectTQFT.Orbifold.DualGraph
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGluing.Triangulation

/-!
# Euler weights under gluing

The weight of the dual stratum of a simplex of a glued triangulation is that in its piece, and
for a simplex of the common end the sum `1 + 1 = 2` of those in the two pieces.  So the factor of
the weights `φ` of the glued triangulation is the product of those of the pieces.

## Main results

* `FieldTheoryResults.Orbifold.IsGluedTriangulation.dualWeight_left`,
  `FieldTheoryResults.Orbifold.IsGluedTriangulation.dualWeight_seam`: the weights.
* `FieldTheoryResults.Orbifold.IsGluedTriangulation.volumeFactor_eq`: the product.
-/

open Function
open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold

variable {X Y Z : BordismB.ClosedOrientedManifold 2} {W₁ : BordismB X Y} {W₂ : BordismB Y Z}
  {W : BordismB X Z} {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
  {τ₃ : OrderedTriangulation Z} {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}
  {t₁ : BordismTriangulation W₁ τ₁ τ₂} {t₂ : BordismTriangulation W₂ τ₂ τ₃}
  {t : BordismTriangulation W τ₁ τ₃}
  {g₁ : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {g₂ : Fin t₂.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}

namespace IsGluedTriangulation

variable (h : IsGluedTriangulation j₁ j₂ t₁ t₂ t g₁ g₂)
include h

/-- A nonempty simplex of the outgoing end of the first piece is not one of its incoming end,
and its image is in neither end of the glued triangulation. -/
theorem dualWeight_seam {s : Finset (Fin τ₂.toTriangulation.numVertices)}
    (hs : s ∈ τ₂.toTriangulation.faces) :
    dualWeight t ((s.image t₁.outVertex).image g₁) = 2 ∧
      dualWeight t₁ (s.image t₁.outVertex) = 1 ∧ dualWeight t₂ (s.image t₂.inVertex) = 1 := by
  classical
  obtain ⟨u, hu⟩ := τ₂.toTriangulation.nonempty_of_mem s hs
  refine ⟨if_neg ?_, if_pos (Or.inr ⟨s, hs, rfl⟩), if_pos (Or.inl ⟨s, hs, rfl⟩)⟩
  have hm : g₁ (t₁.outVertex u) ∈ (s.image t₁.outVertex).image g₁ :=
    Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hu)
  rintro (⟨r, -, e⟩ | ⟨r, -, e⟩) <;> rw [← e] at hm <;>
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hm
  · rw [h.inVertex_eq] at ha
    exact h.isFull_left.ne _ _ (h.isAmalgam.strictMono₀.injective ha)
  · rw [h.outVertex_eq, h.isAmalgam.comm] at ha
    exact h.isFull_right.ne _ _ (h.isAmalgam.strictMono₁.injective ha).symm

/-- Off the common end the weight of a simplex of the first piece is its own. -/
theorem dualWeight_left {e : Finset (Fin t₁.toTriangulation.numVertices)}
    (hne : e.Nonempty) (he : ∀ s ∈ τ₂.toTriangulation.faces, s.image t₁.outVertex ≠ e) :
    dualWeight t (e.image g₁) = dualWeight t₁ e := by
  classical
  unfold dualWeight
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro (⟨r, hr, er⟩ | ⟨r, -, er⟩)
    · refine Or.inl ⟨r, hr, Finset.image_injective h.isAmalgam.strictMono₀.injective ?_⟩
      rw [Finset.image_image, ← h.inVertex_eq, er]
    · rw [h.outVertex_eq, ← Finset.image_image] at er
      obtain ⟨s, rfl, er'⟩ := h.image_eq_image_iff.1 er.symm
      obtain ⟨x, hx⟩ := hne
      obtain ⟨u, hu, -⟩ := Finset.mem_image.1 hx
      obtain ⟨c, -, hc⟩ := Finset.mem_image.1 (er' ▸ Finset.mem_image_of_mem t₂.inVertex hu)
      exact absurd hc.symm (h.isFull_right.ne _ _)
  · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, er⟩)
    · exact Or.inl ⟨r, hr, by rw [h.inVertex_eq, Finset.image_image]⟩
    · exact absurd er (he r hr)

/-- Off the common end the weight of a simplex of the second piece is its own. -/
theorem dualWeight_right {e : Finset (Fin t₂.toTriangulation.numVertices)}
    (hne : e.Nonempty) (he : ∀ s ∈ τ₂.toTriangulation.faces, s.image t₂.inVertex ≠ e) :
    dualWeight t (e.image g₂) = dualWeight t₂ e := by
  classical
  unfold dualWeight
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro (⟨r, -, er⟩ | ⟨r, hr, er⟩)
    · rw [h.inVertex_eq, ← Finset.image_image] at er
      obtain ⟨s, er', rfl⟩ := h.image_eq_image_iff.1 er
      obtain ⟨x, hx⟩ := hne
      obtain ⟨u, hu, -⟩ := Finset.mem_image.1 hx
      obtain ⟨c, -, hc⟩ := Finset.mem_image.1 (er' ▸ Finset.mem_image_of_mem t₁.outVertex hu)
      exact absurd hc (h.isFull_left.ne _ _)
    · refine Or.inr ⟨r, hr, Finset.image_injective h.isAmalgam.strictMono₁.injective ?_⟩
      rw [Finset.image_image, ← h.outVertex_eq, er]
  · rintro (⟨r, hr, er⟩ | ⟨r, hr, rfl⟩)
    · exact absurd er (he r hr)
    · exact Or.inr ⟨r, hr, by rw [h.outVertex_eq, Finset.image_image]⟩

/-- The weights of the vertices add up over the two pieces. -/
theorem sum_dualWeight :
    ∑ v, dualWeight t {v} = (∑ a, dualWeight t₁ {a}) + ∑ b, dualWeight t₂ {b} := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ g₁ fun a => dualWeight t₁ {a},
    ← Finset.sum_fiberwise Finset.univ g₂ fun b => dualWeight t₂ {b}, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hA := h.isAmalgam
  have f₁ : ∀ a, g₁ a = v → (Finset.univ.filter fun x => g₁ x = v) = {a} := fun a ha => by
    ext x; simp [← ha, hA.strictMono₀.injective.eq_iff]
  have f₂ : ∀ b, g₂ b = v → (Finset.univ.filter fun x => g₂ x = v) = {b} := fun b hb => by
    ext x; simp [← hb, hA.strictMono₁.injective.eq_iff]
  by_cases hu : ∃ u, g₁ (t₁.outVertex u) = v
  · obtain ⟨u, hu⟩ := hu
    obtain ⟨e, e₁, e₂⟩ := h.dualWeight_seam (τ₂.toTriangulation.singleton_mem u)
    simp only [Finset.image_singleton, hu] at e e₁ e₂
    rw [f₁ _ hu, f₂ _ ((hA.comm u).symm.trans hu), e, Finset.sum_singleton, Finset.sum_singleton,
      e₁, e₂]
  have no : ∀ a, g₁ a = v → ∀ b, g₂ b ≠ v := fun a ha b hb => by
    obtain ⟨u, rfl, -⟩ := hA.inter a b (ha.trans hb.symm)
    exact hu ⟨u, ha⟩
  rcases hA.cover v with ⟨a, ha⟩ | ⟨b, hb⟩
  · rw [f₁ a ha, Finset.sum_singleton, Finset.sum_filter, Finset.sum_eq_zero (fun b _ =>
      if_neg (no a ha b)), add_zero, ← ha, ← Finset.image_singleton g₁ a]
    refine h.dualWeight_left (Finset.singleton_nonempty a) fun s hs e => hu ?_
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 (e.symm ▸ Finset.mem_singleton_self a)
    exact ⟨w, hw ▸ ha⟩
  · rw [f₂ b hb, Finset.sum_singleton, Finset.sum_filter (fun a => g₁ a = v),
      Finset.sum_eq_zero (fun a _ => if_neg fun ha => no a ha b hb), zero_add, ← hb,
      ← Finset.image_singleton g₂ b]
    refine h.dualWeight_right (Finset.singleton_nonempty b) fun s hs e => hu ?_
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 (e.symm ▸ Finset.mem_singleton_self b)
    exact ⟨w, by rw [hA.comm, hw, hb]⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The factor of the weights `φ` is multiplicative under gluing.** -/
theorem volumeFactor_eq (D : SpecialOrbifoldDatum k θ) :
    D.volumeFactor t = D.volumeFactor t₁ * D.volumeFactor t₂ := by
  simp [SpecialOrbifoldDatum.volumeFactor, h.sum_dualWeight, pow_add]

end IsGluedTriangulation

end FieldTheoryResults.Orbifold

end
