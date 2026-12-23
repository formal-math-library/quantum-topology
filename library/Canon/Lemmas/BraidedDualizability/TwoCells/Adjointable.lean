/-
Adjoints of all 1-morphisms from units and counits that are universal among composites of two.
-/
import Canon.Lemmas.BraidedDualizability.DualAbsorption

/-!
# Adjointability of all 1-morphisms of a bicategory

A split pair consists of a unit and a counit that are universal among composites of two
1-morphisms, with a section of the counit whiskered by `f` and a retraction of the unit whiskered
by `f`. These conditions do not involve the zigzag, which may fail to be invertible. If every
1-morphism is either member of such a pair and a few 2-morphisms detect that an endomorphism is
invertible, then all 1-morphisms have both adjoints.

* `TwoCells.IsSplitPair`: split pairs.
* `TwoCells.exists_comp_zigzag_eq_id'`: the zigzag has a section when `g ≫ f` has both adjoints.
* `TwoCells.isLeftAdjoint_and_isRightAdjoint`: the criterion for all 1-morphisms.
-/

namespace BraidedDualizability.TwoCells

open CategoryTheory Bicategory Category ThreeCells

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- A universal pair, in which only invertible 2-morphisms fix the unit, whose counit whiskered by
`f` has a section and whose unit whiskered by `f` has a retraction. -/
structure IsSplitPair (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) : Prop
    extends IsUniversalPair η ε where
  /-- Only invertible 2-morphisms fix the unit. -/
  isIso_of_unit : ∀ j : g ⟶ g, η ≫ f ◁ j = η → IsIso j
  /-- The whiskered counit has a section. -/
  exists_section : ∃ s : f ⟶ f ≫ g ≫ f, s ≫ f ◁ ε ≫ (ρ_ f).hom = 𝟙 f
  /-- The whiskered unit has a retraction. -/
  exists_retraction : ∃ r : (f ≫ g) ≫ f ⟶ f, (λ_ f).inv ≫ η ▷ f ≫ r = 𝟙 f

variable {η : 𝟙 a ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 b}

/-- The zigzag has a section when `g ≫ f` has both adjoints and the unit whiskered by `f` has a
retraction. -/
theorem exists_comp_zigzag_eq_id' (h : IsUniversalPair η ε) [IsLeftAdjoint (g ≫ f)]
    [IsRightAdjoint (g ≫ f)] (hret : ∃ r : (f ≫ g) ≫ f ⟶ f, (λ_ f).inv ≫ η ▷ f ≫ r = 𝟙 f) :
    ∃ q : f ⟶ f, q ≫ zigzag η ε = 𝟙 f := by
  obtain ⟨l, hl⟩ := exists_whiskerRight_unit_factor η ε h.counit
  obtain ⟨r₀, hr₀⟩ := hret
  let r : f ≫ g ≫ f ⟶ f := (α_ f g f).inv ≫ r₀
  have hr : ((λ_ f).inv ≫ η ▷ f ≫ (α_ f g f).hom) ≫ r = 𝟙 f := by simpa [r] using hr₀
  let adj := Adjunction.ofIsLeftAdjoint (g ≫ f)
  let t : f ⟶ f ≫ rightAdjoint (g ≫ f) :=
    (ρ_ f).inv ≫ f ◁ adj.unit ≫ (α_ _ _ _).inv ≫ r ▷ rightAdjoint (g ≫ f)
  obtain ⟨k, hk⟩ := h.unit (rightAdjoint (g ≫ f) ≫ g)
    (η ≫ t ▷ g ≫ (α_ f (rightAdjoint (g ≫ f)) g).hom)
  have et := zigzag_comp_eq η ε t k hk
  rw [hl, assoc, ← whisker_exchange] at et
  let φ : g ≫ f ⟶ rightAdjoint (g ≫ f) :=
    k ▷ f ≫ (α_ _ g f).hom ≫ rightAdjoint (g ≫ f) ◁ ε ≫ (ρ_ _).hom
  refine ⟨l ≫ (l ≫ f ◁ φ) ▷ (g ≫ f) ≫ (α_ _ _ _).hom ≫ f ◁ adj.counit ≫ (ρ_ f).hom, ?_⟩
  have hr' : r = t ▷ (g ≫ f) ≫ (α_ _ _ _).hom ≫ f ◁ adj.counit ≫ (ρ_ f).hom := by
    symm
    calc t ▷ (g ≫ f) ≫ (α_ _ _ _).hom ≫ f ◁ adj.counit ≫ (ρ_ f).hom
        = 𝟙 _ ⊗≫ f ◁ adj.unit ▷ (g ≫ f) ⊗≫
            (r ▷ (rightAdjoint (g ≫ f) ≫ g ≫ f) ≫ f ◁ adj.counit) ⊗≫ 𝟙 f := by
          simp only [t]; bicategory
      _ = 𝟙 _ ⊗≫ f ◁ leftZigzag adj.unit adj.counit ⊗≫ r ⊗≫ 𝟙 f := by
          rw [← whisker_exchange]; simp only [leftZigzag]; bicategory
      _ = r := by rw [adj.left_triangle]; bicategory
  rw [← hr, hl, hr']
  calc (l ≫ (l ≫ f ◁ φ) ▷ (g ≫ f) ≫ (α_ _ _ _).hom ≫ f ◁ adj.counit ≫ (ρ_ f).hom) ≫ zigzag η ε
      = l ⊗≫ (l ≫ f ◁ φ) ▷ (g ≫ f) ⊗≫ (f ◁ adj.counit ≫ zigzag η ε ▷ 𝟙 b) ⊗≫ 𝟙 f := by
        bicategory
    _ = l ⊗≫ ((l ≫ f ◁ φ) ≫ zigzag η ε ▷ rightAdjoint (g ≫ f)) ▷ (g ≫ f) ⊗≫
          f ◁ adj.counit ⊗≫ 𝟙 f := by
        rw [whisker_exchange]; bicategory
    _ = (l ≫ zigzag η ε ▷ (g ≫ f)) ≫
          t ▷ (g ≫ f) ≫ (α_ _ _ _).hom ≫ f ◁ adj.counit ≫ (ρ_ f).hom := by
        rw [assoc l (f ◁ φ), ← et]; bicategory

/-- All 1-morphisms have both adjoints if every one is the left and the right member of a split
pair, endomorphisms with a section are invertible, 2-morphisms from the identity of `c` detect
invertible endomorphisms of the endomorphisms of `c` and, for every object `a`, some `P : c ⟶ a`
carries this over to all 1-morphisms out of `a` through its counit. -/
theorem isLeftAdjoint_and_isRightAdjoint (c : B)
    (hleft : ∀ {a b : B} (f : a ⟶ b), ∃ (g : b ⟶ a) (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b),
      IsSplitPair η ε)
    (hright : ∀ {a b : B} (g : b ⟶ a), ∃ (f : a ⟶ b) (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b),
      IsSplitPair η ε)
    (hsec : ∀ {a b : B} {M : a ⟶ b} (s z : M ⟶ M), s ≫ z = 𝟙 M → IsIso z)
    (hpoints : ∀ {M : c ⟶ c} (z : M ⟶ M), (∀ t : 𝟙 c ⟶ M, ∃ k, k ≫ z = t) → IsIso z)
    (hcover : ∀ a : B, ∃ P : c ⟶ a, ∀ (G : a ⟶ c) (ε : G ≫ P ⟶ 𝟙 a),
      (∃ s, s ≫ P ◁ ε ≫ (ρ_ P).hom = 𝟙 P) →
        ∀ {b : B} {M : a ⟶ b} (z : M ⟶ M) (k : G ≫ P ≫ M ⟶ M),
          k ≫ z = (α_ G P M).inv ≫ ε ▷ M ≫ (λ_ M).hom → IsIso z) :
    ∀ {a b : B} (f : a ⟶ b), IsLeftAdjoint f ∧ IsRightAdjoint f := by
  have loop : ∀ {f g : c ⟶ c} {η : 𝟙 c ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 c}, IsSplitPair η ε →
      Nonempty (f ⊣ g) := by
    intro f g η ε h
    have := hpoints (zigzag η ε) fun t =>
      h.toIsUniversalPair.exists_comp_zigzag_eq (Adjunction.id c) t
    exact IsUniversalPair.nonempty_adjunction (ε := ε) h.isIso_of_unit
  have loopL : ∀ M : c ⟶ c, IsLeftAdjoint M := fun M => by
    obtain ⟨g, η, ε, h⟩ := hleft M
    exact IsLeftAdjoint.mk (loop h).some
  have loopR : ∀ M : c ⟶ c, IsRightAdjoint M := fun M => by
    obtain ⟨f, η, ε, h⟩ := hright M
    exact IsRightAdjoint.mk (loop h).some
  have fromC : ∀ {a : B} (f : c ⟶ a), IsLeftAdjoint f := by
    intro a f
    obtain ⟨g, η, ε, h⟩ := hleft f
    have := loopL (f ≫ g)
    obtain ⟨q, hq⟩ := h.toIsUniversalPair.exists_comp_zigzag_eq_id h.exists_section
    have := hsec q _ hq
    exact IsLeftAdjoint.mk (IsUniversalPair.nonempty_adjunction (ε := ε) h.isIso_of_unit).some
  have toC : ∀ {a : B} (f : a ⟶ c), IsLeftAdjoint f := by
    intro a f
    obtain ⟨g, η, ε, h⟩ := hleft f
    have := loopL (g ≫ f)
    have := loopR (g ≫ f)
    obtain ⟨q, hq⟩ := exists_comp_zigzag_eq_id' h.toIsUniversalPair h.exists_retraction
    have := hsec q _ hq
    exact IsLeftAdjoint.mk (IsUniversalPair.nonempty_adjunction (ε := ε) h.isIso_of_unit).some
  have pair : ∀ {a b : B} {f : a ⟶ b} {g : b ⟶ a} {η : 𝟙 a ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 b},
      IsSplitPair η ε → Nonempty (f ⊣ g) := by
    intro a b f g η ε h
    obtain ⟨P, hP⟩ := hcover a
    obtain ⟨G, ηP, εP, h'⟩ := hleft P
    have := toC G
    have := fromC (P ≫ f)
    obtain ⟨k, hk⟩ := h.toIsUniversalPair.exists_comp_zigzag_eq
      ((Adjunction.ofIsLeftAdjoint G).comp (Adjunction.ofIsLeftAdjoint (P ≫ f)))
      ((α_ G P f).inv ≫ εP ▷ f ≫ (λ_ f).hom)
    have := hP G εP h'.exists_section (zigzag η ε) k hk
    exact IsUniversalPair.nonempty_adjunction (ε := ε) h.isIso_of_unit
  intro a b f
  obtain ⟨g, _, _, h⟩ := hleft f
  obtain ⟨e, _, _, h'⟩ := hright f
  exact ⟨IsLeftAdjoint.mk (pair h).some, IsRightAdjoint.mk (pair h').some⟩

end BraidedDualizability.TwoCells
