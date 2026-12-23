/-
Adjunctions in a bicategory from a unit and a counit that are universal on one side.
-/
import Canon.Lemmas.BraidedDualizability.AdjointableOfEndomorphism

/-!
# Absorption of zigzags by universal pairs

Let `f : a ⟶ b` and `g : b ⟶ a` be 1-morphisms of a bicategory and `η : 𝟙 a ⟶ f ≫ g`,
`ε : g ≫ f ⟶ 𝟙 b` be such that `j ↦ η ≫ f ◁ j` and `j ↦ g ◁ j ≫ ε` are surjective, as they are
for an adjunction in a bicategory with the same composites. No other property of the composites
of three 1-morphisms is used.

* `IsUniversalPair η ε`: the two surjections.
* `IsUniversalPair.exists_comp_zigzag_eq`: a 2-morphism from a left adjoint to `f` factors
  through the zigzag on `f`.
* `IsUniversalPair.exists_comp_zigzag_eq_id`: if `f ≫ g` is a left adjoint and `f ◁ ε` has a
  section, the zigzag on `f` has a section.
* `IsUniversalPair.nonempty_adjunction`: an invertible zigzag gives `f ⊣ g` when only invertible
  2-morphisms fix the unit.
-/

namespace BraidedDualizability.ThreeCells

open CategoryTheory Bicategory Category

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- The zigzag of a candidate unit and counit, as an endomorphism of the right 1-morphism. -/
def cozigzag (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) : g ⟶ g :=
  (ρ_ g).inv ≫ g ◁ η ≫ (α_ g f g).inv ≫ ε ▷ g ≫ (λ_ g).hom

/-- The unit is universal among 2-morphisms into composites of `f` with a 1-morphism, and the
counit among 2-morphisms out of composites of `g` with a 1-morphism. -/
structure IsUniversalPair (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) : Prop where
  /-- Morphisms out of `g` are those of the unit into composites with `f`. -/
  unit : ∀ g' : b ⟶ a, Function.Surjective fun j : g ⟶ g' => η ≫ f ◁ j
  /-- Morphisms into `f` are those of composites with `g` into the counit. -/
  counit : ∀ f' : a ⟶ b, Function.Surjective fun j : f' ⟶ f => g ◁ j ≫ ε

namespace IsUniversalPair

variable {η : 𝟙 a ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 b} (h : IsUniversalPair η ε)

include h

/-- Every 2-morphism from a left adjoint to `f` factors through the zigzag. -/
theorem exists_comp_zigzag_eq {F : a ⟶ b} {G : b ⟶ a} (adj : F ⊣ G) (c' : F ⟶ f) :
    ∃ c : F ⟶ f, c ≫ zigzag η ε = c' := by
  obtain ⟨d, hd⟩ := (h.unit G) (adj.unit ≫ c' ▷ G)
  obtain ⟨c, hc⟩ := (h.counit F) (d ▷ F ≫ adj.counit)
  have hd' : η ≫ f ◁ d = adj.unit ≫ c' ▷ G := hd
  have hc' : g ◁ c ≫ ε = d ▷ F ≫ adj.counit := hc
  refine ⟨c, ?_⟩
  calc c ≫ zigzag η ε
      = 𝟙 F ⊗≫ (𝟙 a ◁ c ≫ η ▷ f) ⊗≫ f ◁ ε ⊗≫ 𝟙 f := by
        simp only [zigzag]; bicategory
    _ = 𝟙 F ⊗≫ η ▷ F ⊗≫ f ◁ (g ◁ c ≫ ε) ⊗≫ 𝟙 f := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 F ⊗≫ (η ≫ f ◁ d) ▷ F ⊗≫ f ◁ adj.counit ⊗≫ 𝟙 f := by
        rw [hc']; bicategory
    _ = 𝟙 F ⊗≫ adj.unit ▷ F ⊗≫ (c' ▷ (G ≫ F) ≫ f ◁ adj.counit) ⊗≫ 𝟙 f := by
        rw [hd']; bicategory
    _ = 𝟙 F ⊗≫ leftZigzag adj.unit adj.counit ⊗≫ c' := by
        rw [← whisker_exchange]; simp only [leftZigzag]; bicategory
    _ = c' := by rw [adj.left_triangle]; bicategory

/-- If `f ≫ g` is a left adjoint and `f ◁ ε` has a section, the zigzag on `f` has a section. -/
theorem exists_comp_zigzag_eq_id [IsLeftAdjoint (f ≫ g)]
    (hsec : ∃ s : f ⟶ f ≫ g ≫ f, s ≫ f ◁ ε ≫ (ρ_ f).hom = 𝟙 f) :
    ∃ q : f ⟶ f, q ≫ zigzag η ε = 𝟙 f := by
  obtain ⟨s, hs⟩ := hsec
  obtain ⟨k, hk⟩ := exists_factor_unit_right η (fun g' => h.unit g') (f ≫ g) (𝟙 _)
  obtain ⟨t, ht⟩ := h.counit ((f ≫ g) ≫ f) ((α_ g (f ≫ g) f).inv ≫ k ▷ f ≫ ε)
  have ht' : g ◁ t ≫ ε = (α_ g (f ≫ g) f).inv ≫ k ▷ f ≫ ε := ht
  have e := comp_zigzag_eq η ε t k (by rw [ht', Iso.hom_inv_id_assoc])
  rw [← hk, id_whiskerRight, id_comp] at e
  refine ⟨s ≫ (α_ f g f).inv ≫ t, ?_⟩
  simp only [assoc, e, Iso.inv_hom_id_assoc]
  exact hs

omit h in
/-- An invertible zigzag on `f` makes `f` left adjoint to `g` when only invertible 2-morphisms
fix the unit. -/
theorem nonempty_adjunction [IsIso (zigzag η ε)]
    (hη : ∀ j : g ⟶ g, η ≫ f ◁ j = η → IsIso j) : Nonempty (f ⊣ g) := by
  let ε' : g ≫ f ⟶ 𝟙 b := g ◁ inv (zigzag η ε) ≫ ε
  have hz : zigzag η ε' = 𝟙 f := by
    calc zigzag η ε'
        = 𝟙 f ⊗≫ (η ▷ f ≫ (f ≫ g) ◁ inv (zigzag η ε)) ⊗≫ f ◁ ε ⊗≫ 𝟙 f := by
          simp only [zigzag, ε']; bicategory
      _ = inv (zigzag η ε) ≫ zigzag η ε := by
          rw [← whisker_exchange]; simp only [zigzag]; bicategory
      _ = 𝟙 f := IsIso.inv_hom_id _
  have hs₀ : η ≫ f ◁ cozigzag η ε' = η := by
    calc η ≫ f ◁ cozigzag η ε'
        = 𝟙 _ ⊗≫ (η ▷ 𝟙 a ≫ (f ≫ g) ◁ η) ⊗≫ f ◁ ε' ▷ g ⊗≫ 𝟙 _ := by
          simp only [cozigzag]; bicategory
      _ = η ≫ zigzag η ε' ▷ g := by
          rw [← whisker_exchange]; simp only [zigzag]; bicategory
      _ = η := by simp [hz]
  have hs : cozigzag η ε' = 𝟙 g := by
    have := hη _ hs₀
    rw [← cancel_mono (cozigzag η ε'), id_comp]
    calc cozigzag η ε' ≫ cozigzag η ε'
        = 𝟙 g ⊗≫ g ◁ η ⊗≫ (ε' ▷ g ≫ 𝟙 b ◁ cozigzag η ε') ⊗≫ 𝟙 g := by
          simp only [cozigzag]; bicategory
      _ = 𝟙 g ⊗≫ g ◁ (η ≫ f ◁ cozigzag η ε') ⊗≫ ε' ▷ g ⊗≫ 𝟙 g := by
          rw [← whisker_exchange]; bicategory
      _ = cozigzag η ε' := by rw [hs₀]; simp only [cozigzag]; bicategory
  exact ⟨{ unit := η, counit := ε'
           left_triangle := by
            calc leftZigzag η ε' = (λ_ f).hom ≫ zigzag η ε' ≫ (ρ_ f).inv := by
                  simp only [zigzag]; bicategory
              _ = (λ_ f).hom ≫ (ρ_ f).inv := by rw [hz, id_comp]
           right_triangle := by
            calc rightZigzag η ε' = (ρ_ g).hom ≫ cozigzag η ε' ≫ (λ_ g).inv := by
                  simp only [cozigzag]; bicategory
              _ = (ρ_ g).hom ≫ (λ_ g).inv := by rw [hs, id_comp] }⟩

end IsUniversalPair

end BraidedDualizability.ThreeCells
