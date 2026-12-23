/-
Elementary rules of the signs of gluing.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TurnConstant

/-!
# Rules of the signs of gluing

The sign of a gluing is determined by the three orientations, changes by the signs by which these
are changed, and only depends on the values of the orientation on normal forms of the strip.

## Main results

* `FarFloer.Signs.IsIncomingSign.unique`, `FarFloer.Signs.IsOutgoingSign.unique`,
  `FarFloer.Signs.IsCornerSign.unique`: the sign is determined.
* `FarFloer.Signs.IsIncomingSign.scale`, `FarFloer.Signs.IsOutgoingSign.scale`,
  `FarFloer.Signs.IsCornerSign.scale`: changed orientations of the triangle.
* `FarFloer.Signs.IsOutgoingSign.congr_strip`: the orientation of the strip on normal forms.
-/

open Set HeegaardFloer SingularInstanton FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {a' a b b' c c' : Fin d → ℝ} {s s' sgn sgn' τ τ' : SignFunction d}
  {κ κ' μ μ' : ℤ}

/-- A sign times orientations of the triangle are orientations. -/
theorem IsTriangleModelSign.const_mul (h : IsTriangleModelSign a b c sgn) {μ : ℤ}
    (hμ : μ = 1 ∨ μ = -1) : IsTriangleModelSign a b c fun S f => μ * sgn S f := by
  refine ⟨fun S f hS hf => ?_, fun S f g hS hf hg => ?_, fun S f g σ hS hSc hf hg hσ => ?_⟩
  · rcases hμ with rfl | rfl <;> rcases h.eq_one_or S f hS hf with e | e <;> simp [e]
  · rw [h.mul_relSign S f g hS hf hg, mul_assoc]
  · rw [h.transport S f g σ hS hSc hf hg hσ]
    ring

/-- Two factors of one sign that is not zero. -/
theorem eq_of_glue_eq {x u v : ℤ} {j : ℕ} (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1)
    (e : κ * ((-1) ^ j * (u * v)) = x) (e' : κ' * ((-1) ^ j * (u * v)) = x) : κ = κ' :=
  mul_right_cancel₀ (b := (-1) ^ j * (u * v))
    (by rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp) (e.trans e'.symm)

/-- **The sign of gluing at the first corner is determined.** -/
theorem IsIncomingSign.unique (h : IsIncomingSign a' a b c s sgn τ κ)
    (h' : IsIncomingSign a' a b c s sgn τ κ') (ha' : IsGeneric a') (ha : IsGeneric a)
    (hb : IsGeneric b) (hc : IsGeneric c) (hs : IsModelSign a' a s)
    (hsgn : IsTriangleModelSign a b c sgn) : κ = κ' := by
  obtain ⟨R, S, hS, hR⟩ := exists_static_trianglePotential a b c
  obtain ⟨f, hf⟩ := exists_isTriangleFraming ha hb hc hS
  obtain ⟨S', f', ρ, hS', hR', hf', -⟩ := exists_static_framed_windowed ha' ha
  obtain ⟨T, hT⟩ := h R S' S f' f hS' (hR'.mono hR.1) hS hR hf' hf
  obtain ⟨T', hT'⟩ := h' R S' S f' f hS' (hR'.mono hR.1) hS hR hf' hf
  exact eq_of_glue_eq (hs.eq_one_or _ _ hS' hf') (hsgn.eq_one_or _ _ hS hf)
    (hT _ (le_max_left T T')).2.symm (hT' _ (le_max_right T T')).2.symm

/-- **The sign of gluing at the last corner is determined.** -/
theorem IsOutgoingSign.unique (h : IsOutgoingSign a b c c' sgn s τ κ)
    (h' : IsOutgoingSign a b c c' sgn s τ κ') (ha : IsGeneric a) (hb : IsGeneric b)
    (hc : IsGeneric c) (hc' : IsGeneric c') (hs : IsModelSign c c' s)
    (hsgn : IsTriangleModelSign a b c sgn) : κ = κ' := by
  obtain ⟨R, S, hS, hR⟩ := exists_static_trianglePotential a b c
  obtain ⟨f, hf⟩ := exists_isTriangleFraming ha hb hc hS
  obtain ⟨S', f', ρ, hS', hR', hf', -⟩ := exists_static_framed_windowed hc hc'
  obtain ⟨T, hT⟩ := h R S S' f f' hS hR hS' (hR'.mono hR.1) hf hf'
  obtain ⟨T', hT'⟩ := h' R S S' f f' hS hR hS' (hR'.mono hR.1) hf hf'
  exact eq_of_glue_eq (hsgn.eq_one_or _ _ hS hf) (hs.eq_one_or _ _ hS' hf')
    (hT _ (le_max_left T T')).2.symm (hT' _ (le_max_right T T')).2.symm

/-- **The sign of gluing at the middle corner is determined.** -/
theorem IsCornerSign.unique (h : IsCornerSign b' b a c s sgn τ κ)
    (h' : IsCornerSign b' b a c s sgn τ κ') (hb' : IsGeneric b') (hb : IsGeneric b)
    (ha : IsGeneric a) (hc : IsGeneric c) (hs : IsModelSign b' b s)
    (hsgn : IsTriangleModelSign a b c sgn) : κ = κ' := by
  obtain ⟨R, S, hS, hR⟩ := exists_static_trianglePotential a b c
  obtain ⟨f, hf⟩ := exists_isTriangleFraming ha hb hc hS
  obtain ⟨S', f', ρ, hS', hR', hf', -⟩ := exists_static_framed_windowed hb' hb
  obtain ⟨T, hT⟩ := h R S S' f f' hS hR hS' (hR'.mono hR.1) hf hf'
  obtain ⟨T', hT'⟩ := h' R S S' f f' hS hR hS' (hR'.mono hR.1) hf hf'
  have e := (hT _ (le_max_left T T')).2.symm
  have e' := (hT' _ (le_max_right T T')).2.symm
  simp only [← mul_assoc ((-1 : ℤ) ^ _) ((-1) ^ _), ← pow_add] at e e'
  exact eq_of_glue_eq (hs.eq_one_or _ _ hS' hf') (hsgn.eq_one_or _ _ hS hf) e e'

/-- **Changed orientations at the first corner.** -/
theorem IsIncomingSign.scale (h : IsIncomingSign a' a b c s sgn sgn' κ)
    (hμ : μ = 1 ∨ μ = -1)
    (hτ : ∀ S f, IsTrianglePotential a b c S → IsTriangleFraming f S → τ S f = μ * sgn S f)
    (hτ' : ∀ S f, IsTrianglePotential a' b c S → IsTriangleFraming f S →
      τ' S f = μ' * sgn' S f) : IsIncomingSign a' a b c s τ τ' (μ' * κ * μ) := by
  intro R S' S f' f hS' hR' hS hR hf' hf
  obtain ⟨T, hT⟩ := h R S' S f' f hS' hR' hS hR hf' hf
  obtain ⟨L, hL⟩ := exists_isTrianglePotential_incoming a' a b c R
  refine ⟨max T L, fun x hx => ?_⟩
  obtain ⟨hF, e⟩ := hT x (le_of_max_le_left hx)
  have hX := (hL x (le_of_max_le_right hx) S' S hS' hR' hS hR).1
  rw [sideField_neg_one] at hX
  refine ⟨hF, ?_⟩
  rw [hτ' _ _ hX hF, e, hτ S f hS hf]
  rcases hμ with rfl | rfl <;> ring

/-- **Changed orientations at the last corner.** -/
theorem IsOutgoingSign.scale (h : IsOutgoingSign a b c c' sgn s sgn' κ)
    (hμ : μ = 1 ∨ μ = -1)
    (hτ : ∀ S f, IsTrianglePotential a b c S → IsTriangleFraming f S → τ S f = μ * sgn S f)
    (hτ' : ∀ S f, IsTrianglePotential a b c' S → IsTriangleFraming f S →
      τ' S f = μ' * sgn' S f) : IsOutgoingSign a b c c' τ s τ' (μ' * κ * μ) := by
  intro R S S' f f' hS hR hS' hR' hf hf'
  obtain ⟨T, hT⟩ := h R S S' f f' hS hR hS' hR' hf hf'
  obtain ⟨L, hL⟩ := exists_isTrianglePotential_outgoing a b c c' R
  refine ⟨max T L, fun x hx => ?_⟩
  obtain ⟨hF, e⟩ := hT x (le_of_max_le_left hx)
  have hX := (hL x (le_of_max_le_right hx) S S' hS hR hS' hR').1
  rw [sideField_one] at hX
  refine ⟨hF, ?_⟩
  rw [hτ' _ _ hX hF, e, hτ S f hS hf]
  rcases hμ with rfl | rfl <;> ring

/-- **Changed orientations at the middle corner.** -/
theorem IsCornerSign.scale (h : IsCornerSign b' b a c s sgn sgn' κ)
    (hμ : μ = 1 ∨ μ = -1)
    (hτ : ∀ S f, IsTrianglePotential a b c S → IsTriangleFraming f S → τ S f = μ * sgn S f)
    (hτ' : ∀ S f, IsTrianglePotential a b' c S → IsTriangleFraming f S →
      τ' S f = μ' * sgn' S f) : IsCornerSign b' b a c s τ τ' (μ' * κ * μ) := by
  intro R S S' f f' hS hR hS' hR' hf hf'
  obtain ⟨T, hT⟩ := h R S S' f f' hS hR hS' hR' hf hf'
  obtain ⟨L, hL⟩ := exists_isTrianglePotential_cornerGlueField hS hR hS' hR'
  refine ⟨max T L, fun x hx => ?_⟩
  obtain ⟨hF, e⟩ := hT x (le_of_max_le_left hx)
  refine ⟨hF, ?_⟩
  rw [hτ' _ _ (hL x (le_of_max_le_right hx)) hF, e, hτ S f hS hf]
  rcases hμ with rfl | rfl <;> ring

/-- Only the values of the orientation on the normal forms of the strip enter. -/
theorem IsOutgoingSign.congr_strip (h : IsOutgoingSign a b c c' sgn s sgn' κ)
    (hs : ∀ S f, IsPotential c c' S → IsModelFraming f S → s' S f = s S f) :
    IsOutgoingSign a b c c' sgn s' sgn' κ := fun R S S' f f' hS hR hS' hR' hf hf' => by
  obtain ⟨T, hT⟩ := h R S S' f f' hS hR hS' hR' hf hf'
  exact ⟨T, fun x hx => by rw [hs S' f' hS' hf']; exact hT x hx⟩

end FarFloer.Signs
