/-
Adjoints compared with the adjoint of a base 1-morphism.
-/
import Canon.Lemmas.BraidedDualizability.DualAbsorption

/-!
# Adjoints along a base adjunction

Let `f` and `p` be 1-morphisms from `a` to `b` with candidate adjunction data `(g, η, ε)` and
`(p', ηp, εp)`, and let `u : p ⟶ f` and `v : f ⟶ p` be 2-morphisms, `d : g ⟶ p'` and
`d' : p' ⟶ g` their candidate mates, all four defined by composites of two 1-morphisms only. Then
`u` and `v` carry the zigzag of `p` to that of `f`, and `d` and `d'` carry the other zigzag. So if
the zigzag of `p` is invertible, some endomorphism `W` of `f` carries its inverse, and an
endomorphism of `f` that fixes `u` and `v` is invertible, then the zigzag of `f` is invertible.

* `nonempty_adjunction_of_isIso_zigzags`: two invertible zigzags give an adjunction.
* `comp_zigzag_eq_of_base`, `zigzag_comp_eq_of_base` and their forms for `cozigzag`.
* `isIso_of_commutes_base`: invertibility along `u` and `v`.
* `nonempty_adjunction_of_base`: the resulting adjunction.
-/

namespace BraidedDualizability.ThreeCells

open CategoryTheory Bicategory Category

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f p : a ⟶ b} {g p' : b ⟶ a}
  {η : 𝟙 a ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 b} {ηp : 𝟙 a ⟶ p ≫ p'} {εp : p' ≫ p ⟶ 𝟙 b}

/-- Two invertible zigzags give an adjunction. -/
theorem nonempty_adjunction_of_isIso_zigzags (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b)
    [IsIso (zigzag η ε)] [IsIso (cozigzag η ε)] : Nonempty (f ⊣ g) := by
  let η' : 𝟙 a ⟶ f ≫ g := η ≫ inv (zigzag η ε) ▷ g
  have hz : zigzag η' ε = 𝟙 f := by
    calc zigzag η' ε
        = 𝟙 f ⊗≫ η ▷ f ⊗≫ (inv (zigzag η ε) ▷ (g ≫ f) ≫ f ◁ ε) ⊗≫ 𝟙 f := by
          simp only [zigzag, η', comp_whiskerRight]; bicategory
      _ = zigzag η ε ≫ inv (zigzag η ε) := by
          rw [← whisker_exchange]; simp only [zigzag]; bicategory
      _ = 𝟙 f := IsIso.hom_inv_id _
  -- the other zigzag detects endomorphisms of `g` through the counit
  have hinj : ∀ j : g ⟶ g, j ≫ cozigzag η ε =
      (ρ_ g).inv ≫ g ◁ η ≫ (α_ g f g).inv ≫ (j ▷ f ≫ ε) ▷ g ≫ (λ_ g).hom := by
    intro j
    calc j ≫ cozigzag η ε
        = 𝟙 g ⊗≫ (j ▷ 𝟙 a ≫ g ◁ η) ⊗≫ ε ▷ g ⊗≫ 𝟙 g := by
          simp only [cozigzag]; bicategory
      _ = _ := by
          rw [← whisker_exchange]; bicategory
  have hε : cozigzag η' ε ▷ f ≫ ε = 𝟙 g ▷ f ≫ ε := by
    calc cozigzag η' ε ▷ f ≫ ε
        = 𝟙 _ ⊗≫ g ◁ η' ▷ f ⊗≫ (ε ▷ (g ≫ f) ≫ 𝟙 b ◁ ε) ⊗≫ 𝟙 _ := by
          simp only [cozigzag]; bicategory
      _ = g ◁ zigzag η' ε ≫ ε := by
          rw [← whisker_exchange]; simp only [zigzag]; bicategory
      _ = _ := by simp [hz]
  have hs : cozigzag η' ε = 𝟙 g := by
    rw [← cancel_mono (cozigzag η ε), hinj, hinj, hε]
  exact ⟨{ unit := η', counit := ε
           left_triangle := by
            calc leftZigzag η' ε = (λ_ f).hom ≫ zigzag η' ε ≫ (ρ_ f).inv := by
                  simp only [zigzag]; bicategory
              _ = (λ_ f).hom ≫ (ρ_ f).inv := by rw [hz, id_comp]
           right_triangle := by
            calc rightZigzag η' ε = (ρ_ g).hom ≫ cozigzag η' ε ≫ (λ_ g).inv := by
                  simp only [cozigzag]; bicategory
              _ = (ρ_ g).hom ≫ (λ_ g).inv := by rw [hs, id_comp] }⟩

section Base

variable {u : p ⟶ f} {v : f ⟶ p} {d : g ⟶ p'} {d' : p' ⟶ g}

/-- A 2-morphism into `f` with a mate out of `g` carries the zigzag. -/
theorem comp_zigzag_eq_of_base (h₁ : η ≫ f ◁ d = ηp ≫ u ▷ p')
    (h₂ : g ◁ u ≫ ε = d ▷ p ≫ εp) : u ≫ zigzag η ε = zigzag ηp εp ≫ u := by
  calc u ≫ zigzag η ε
      = 𝟙 p ⊗≫ (𝟙 a ◁ u ≫ η ▷ f) ⊗≫ f ◁ ε ⊗≫ 𝟙 f := by simp only [zigzag]; bicategory
    _ = 𝟙 p ⊗≫ η ▷ p ⊗≫ f ◁ (g ◁ u ≫ ε) ⊗≫ 𝟙 f := by rw [whisker_exchange]; bicategory
    _ = 𝟙 p ⊗≫ (η ≫ f ◁ d) ▷ p ⊗≫ f ◁ εp ⊗≫ 𝟙 f := by rw [h₂]; bicategory
    _ = 𝟙 p ⊗≫ ηp ▷ p ⊗≫ (u ▷ (p' ≫ p) ≫ f ◁ εp) ⊗≫ 𝟙 f := by rw [h₁]; bicategory
    _ = zigzag ηp εp ≫ u := by rw [← whisker_exchange]; simp only [zigzag]; bicategory

/-- A 2-morphism out of `f` with a mate into `g` carries the zigzag. -/
theorem zigzag_comp_eq_of_base (h₁ : η ≫ v ▷ g = ηp ≫ p ◁ d')
    (h₂ : p' ◁ v ≫ εp = d' ▷ f ≫ ε) : zigzag η ε ≫ v = v ≫ zigzag ηp εp := by
  calc zigzag η ε ≫ v
      = 𝟙 f ⊗≫ η ▷ f ⊗≫ (f ◁ ε ≫ v ▷ 𝟙 b) ⊗≫ 𝟙 p := by simp only [zigzag]; bicategory
    _ = 𝟙 f ⊗≫ (η ≫ v ▷ g) ▷ f ⊗≫ p ◁ ε ⊗≫ 𝟙 p := by rw [whisker_exchange]; bicategory
    _ = 𝟙 f ⊗≫ ηp ▷ f ⊗≫ p ◁ (d' ▷ f ≫ ε) ⊗≫ 𝟙 p := by rw [h₁]; bicategory
    _ = 𝟙 f ⊗≫ (ηp ▷ f ≫ (p ≫ p') ◁ v) ⊗≫ p ◁ εp ⊗≫ 𝟙 p := by rw [← h₂]; bicategory
    _ = v ≫ zigzag ηp εp := by rw [← whisker_exchange]; simp only [zigzag]; bicategory

/-- The mate into `g` carries the other zigzag. -/
theorem comp_cozigzag_eq_of_base (h₁ : η ≫ v ▷ g = ηp ≫ p ◁ d')
    (h₂ : p' ◁ v ≫ εp = d' ▷ f ≫ ε) : d' ≫ cozigzag η ε = cozigzag ηp εp ≫ d' := by
  calc d' ≫ cozigzag η ε
      = 𝟙 p' ⊗≫ (d' ▷ 𝟙 a ≫ g ◁ η) ⊗≫ ε ▷ g ⊗≫ 𝟙 g := by simp only [cozigzag]; bicategory
    _ = 𝟙 p' ⊗≫ p' ◁ η ⊗≫ (d' ▷ f ≫ ε) ▷ g ⊗≫ 𝟙 g := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 p' ⊗≫ p' ◁ (η ≫ v ▷ g) ⊗≫ εp ▷ g ⊗≫ 𝟙 g := by rw [← h₂]; bicategory
    _ = 𝟙 p' ⊗≫ p' ◁ ηp ⊗≫ ((p' ≫ p) ◁ d' ≫ εp ▷ g) ⊗≫ 𝟙 g := by rw [h₁]; bicategory
    _ = cozigzag ηp εp ≫ d' := by
        rw [whisker_exchange]; simp only [cozigzag]; bicategory

/-- The mate out of `g` carries the other zigzag. -/
theorem cozigzag_comp_eq_of_base (h₁ : η ≫ f ◁ d = ηp ≫ u ▷ p')
    (h₂ : g ◁ u ≫ ε = d ▷ p ≫ εp) : cozigzag η ε ≫ d = d ≫ cozigzag ηp εp := by
  calc cozigzag η ε ≫ d
      = 𝟙 g ⊗≫ g ◁ η ⊗≫ (ε ▷ g ≫ 𝟙 b ◁ d) ⊗≫ 𝟙 p' := by
        simp only [cozigzag]; bicategory
    _ = 𝟙 g ⊗≫ g ◁ (η ≫ f ◁ d) ⊗≫ ε ▷ p' ⊗≫ 𝟙 p' := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 g ⊗≫ g ◁ ηp ⊗≫ (g ◁ u ≫ ε) ▷ p' ⊗≫ 𝟙 p' := by rw [h₁]; bicategory
    _ = 𝟙 g ⊗≫ (g ◁ ηp ≫ d ▷ (p ≫ p')) ⊗≫ εp ▷ p' ⊗≫ 𝟙 p' := by rw [h₂]; bicategory
    _ = d ≫ cozigzag ηp εp := by rw [whisker_exchange]; simp only [cozigzag]; bicategory

end Base

/-- If `u` and `v` carry an invertible endomorphism `t` to `φ`, some endomorphism carries the
inverse of `t`, and endomorphisms fixing `u` and `v` are invertible, then `φ` is invertible. -/
theorem isIso_of_commutes_base {u : p ⟶ f} {v : f ⟶ p}
    (hfix : ∀ φ : f ⟶ f, u ≫ φ = u → φ ≫ v = v → IsIso φ) {t : p ⟶ p} [IsIso t] {φ : f ⟶ f}
    (hu : u ≫ φ = t ≫ u) (hv : φ ≫ v = v ≫ t) {W : f ⟶ f} (hWu : u ≫ W = inv t ≫ u)
    (hWv : W ≫ v = v ≫ inv t) : IsIso φ := by
  have h₁ : IsIso (W ≫ φ) := hfix _ (by rw [reassoc_of% hWu, hu, IsIso.inv_hom_id_assoc])
    (by rw [assoc, hv, reassoc_of% hWv, IsIso.inv_hom_id, comp_id])
  have h₂ : IsIso (φ ≫ W) := hfix _ (by rw [reassoc_of% hu, hWu, IsIso.hom_inv_id_assoc])
    (by rw [assoc, hWv, reassoc_of% hv, IsIso.hom_inv_id, comp_id])
  refine ⟨W ≫ inv (φ ≫ W), ?_, ?_⟩
  · rw [← assoc, IsIso.hom_inv_id]
  · have e : inv (W ≫ φ) ≫ W = W ≫ inv (φ ≫ W) := by
      rw [IsIso.inv_comp_eq, assoc, ← assoc φ W (inv (φ ≫ W)), IsIso.hom_inv_id, comp_id]
    rw [← e, assoc, IsIso.inv_hom_id]

/-- The adjunction of `f` obtained along a base adjunction. -/
theorem nonempty_adjunction_of_base [IsIso (zigzag ηp εp)] [IsIso (cozigzag ηp εp)]
    {u : p ⟶ f} {v : f ⟶ p} {d : g ⟶ p'} {d' : p' ⟶ g}
    (h₁ : η ≫ f ◁ d = ηp ≫ u ▷ p') (h₂ : g ◁ u ≫ ε = d ▷ p ≫ εp)
    (h₃ : η ≫ v ▷ g = ηp ≫ p ◁ d') (h₄ : p' ◁ v ≫ εp = d' ▷ f ≫ ε)
    (hf : ∀ φ : f ⟶ f, u ≫ φ = u → φ ≫ v = v → IsIso φ)
    (hg : ∀ φ : g ⟶ g, d' ≫ φ = d' → φ ≫ d = d → IsIso φ)
    (hWf : ∃ W : f ⟶ f, u ≫ W = inv (zigzag ηp εp) ≫ u ∧ W ≫ v = v ≫ inv (zigzag ηp εp))
    (hWg : ∃ W : g ⟶ g,
      d' ≫ W = inv (cozigzag ηp εp) ≫ d' ∧ W ≫ d = d ≫ inv (cozigzag ηp εp)) :
    Nonempty (f ⊣ g) := by
  obtain ⟨W, hW₁, hW₂⟩ := hWf
  obtain ⟨W', hW'₁, hW'₂⟩ := hWg
  have := isIso_of_commutes_base hf (comp_zigzag_eq_of_base h₁ h₂)
    (zigzag_comp_eq_of_base h₃ h₄) hW₁ hW₂
  have := isIso_of_commutes_base hg (comp_cozigzag_eq_of_base h₃ h₄)
    (cozigzag_comp_eq_of_base h₁ h₂) hW'₁ hW'₂
  exact nonempty_adjunction_of_isIso_zigzags η ε

end BraidedDualizability.ThreeCells
