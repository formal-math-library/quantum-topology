import Canon.Lemmas.CategoryTheory.Monoidal.DualityOfRepresentable
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Pairings which represent maps out of a tensor product

A pairing `e : R ⊗ M ⟶ W` is universal if transposition along it identifies maps `Z ⟶ R` with
maps `Z ⊗ M ⟶ W`; then `R` is the internal hom from `M` to `W`. For a pairing `e : D ⊗ M ⟶ 𝟙`
and an object `W` there is the pairing `pairingAt e W : (W ⊗ D) ⊗ M ⟶ W`; all of these are
universal exactly when `e` is the evaluation of a duality.

## Main results

* `CategoryTheory.exists_exactPairing_of_pairingAt`: universality everywhere gives a duality.
* `CategoryTheory.isTransposeUniversal_pairingAt`: a duality gives universality everywhere.
* `CategoryTheory.IsTransposeUniversal.exists_isIso`: universal pairings into the same object
  are uniquely isomorphic.
* `CategoryTheory.bijective_of_five`: a five lemma for transposition along pairings.
-/

universe v v' u u'

namespace CategoryTheory

open Category Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A pairing `e : R ⊗ M ⟶ W` is universal if transposition along it is bijective on maps into
`R`. -/
def IsTransposeUniversal {R M W : C} (e : R ⊗ M ⟶ W) : Prop :=
  ∀ Z : C, Function.Bijective fun f : Z ⟶ R => f ▷ M ≫ e

/-- The pairing into `W` induced by a pairing into the unit. -/
def pairingAt {D M : C} (e : D ⊗ M ⟶ 𝟙_ C) (W : C) : (W ⊗ D) ⊗ M ⟶ W :=
  (α_ W D M).hom ≫ W ◁ e ≫ (ρ_ W).hom

/-- `pairingAt e` is natural. -/
@[reassoc]
lemma pairingAt_naturality {D M : C} (e : D ⊗ M ⟶ 𝟙_ C) {W W' : C} (g : W ⟶ W') :
    (g ▷ D) ▷ M ≫ pairingAt e W' = pairingAt e W ≫ g := by
  simp only [pairingAt, associator_naturality_left_assoc, ← whisker_exchange_assoc, assoc,
    rightUnitor_naturality]

/-- At the unit, `pairingAt e` is `e`. -/
lemma pairingAt_unit {D M : C} (e : D ⊗ M ⟶ 𝟙_ C) :
    pairingAt e (𝟙_ C) = (λ_ D).hom ▷ M ≫ e := by
  simp only [pairingAt]
  monoidal

/-- The evaluation of an exact pairing is universal at every object. -/
lemma isTransposeUniversal_pairingAt (M D : C) [ExactPairing M D] (W : C) :
    IsTransposeUniversal (pairingAt (ε_ M D) W) := fun Z => by
  exact (tensorRightHomEquiv Z M D W).symm.bijective

/-- A pairing is the evaluation of a duality if it is universal at every object. -/
theorem exists_exactPairing_of_pairingAt {D M : C} (e : D ⊗ M ⟶ 𝟙_ C)
    (h : ∀ W, IsTransposeUniversal (pairingAt e W)) :
    ∃ P : ExactPairing M D, P.evaluation' = e :=
  exists_exactPairing_of_pairingTransposeRight e (h M (𝟙_ C)).2 (h (𝟙_ C) (D ⊗ 𝟙_ C)).1

/-- Universality is invariant under isomorphisms. -/
lemma IsTransposeUniversal.of_iso {R R' M W W' : C} {e : R ⊗ M ⟶ W} (h : IsTransposeUniversal e)
    (i : R' ⟶ R) [IsIso i] (j : W ⟶ W') [IsIso j] {e' : R' ⊗ M ⟶ W'}
    (he : e' = i ▷ M ≫ e ≫ j) : IsTransposeUniversal e' := fun Z => by
  subst he
  refine ⟨fun f g hfg => (cancel_mono i).1 ((h Z).1 ((cancel_mono j).1 ?_)), fun k => ?_⟩
  · simpa [comp_whiskerRight] using hfg
  · obtain ⟨f, hf⟩ := (h Z).2 (k ≫ inv j)
    refine ⟨f ≫ inv i, ?_⟩
    simp only [← comp_whiskerRight_assoc, assoc, IsIso.inv_hom_id, comp_id]
    rw [reassoc_of% hf, IsIso.inv_hom_id, comp_id]

/-- Two universal pairings into the same object are isomorphic. -/
lemma IsTransposeUniversal.exists_isIso {R R' M W : C} {e : R ⊗ M ⟶ W} {e' : R' ⊗ M ⟶ W}
    (h : IsTransposeUniversal e) (h' : IsTransposeUniversal e') :
    ∃ θ : R ⟶ R', IsIso θ ∧ θ ▷ M ≫ e' = e := by
  obtain ⟨θ, hθ⟩ := (h' R).2 e
  obtain ⟨θ', hθ'⟩ := (h R').2 e'
  replace hθ : θ ▷ M ≫ e' = e := hθ
  replace hθ' : θ' ▷ M ≫ e = e' := hθ'
  refine ⟨θ, ⟨θ', (h R).1 ?_, (h' R').1 ?_⟩, hθ⟩
  · change (θ ≫ θ') ▷ M ≫ e = 𝟙 R ▷ M ≫ e
    rw [comp_whiskerRight, assoc, hθ', hθ, id_whiskerRight, id_comp]
  · change (θ' ≫ θ) ▷ M ≫ e' = 𝟙 R' ▷ M ≫ e'
    rw [comp_whiskerRight, assoc, hθ, hθ', id_whiskerRight, id_comp]

/-- Pairings which differ by an isomorphism of their sources are universal at the same objects. -/
lemma IsTransposeUniversal.pairingAt_of_iso {D D' M : C} {e : D ⊗ M ⟶ 𝟙_ C}
    {e' : D' ⊗ M ⟶ 𝟙_ C} (θ : D' ⟶ D) [IsIso θ] (he : θ ▷ M ≫ e = e') {W : C}
    (h : IsTransposeUniversal (pairingAt e W)) : IsTransposeUniversal (pairingAt e' W) :=
  h.of_iso (W ◁ θ) (𝟙 W) (by
    subst he
    simp [pairingAt])

section Functor

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

/-- The image of a pairing under a monoidal functor. -/
def mapPairing {R M W : C} (e : R ⊗ M ⟶ W) : F.obj R ⊗ F.obj M ⟶ F.obj W :=
  μ F R M ≫ F.map e

/-- The image of a pairing into the unit under a monoidal functor. -/
def mapUnitPairing {R M : C} (e : R ⊗ M ⟶ 𝟙_ C) : F.obj R ⊗ F.obj M ⟶ 𝟙_ D :=
  μ F R M ≫ F.map e ≫ η F

/-- A monoidal functor takes transposition along `e` to transposition along its image. -/
lemma map_transpose {R M W : C} (e : R ⊗ M ⟶ W) {Z : C} (f : Z ⟶ R) :
    F.map (f ▷ M ≫ e) = δ F Z M ≫ F.map f ▷ F.obj M ≫ mapPairing F e := by
  rw [Functor.map_comp, Functor.Monoidal.map_whiskerRight, mapPairing, assoc, assoc]

/-- A monoidal functor commutes with `pairingAt`. -/
lemma mapPairing_pairingAt {R M : C} (e : R ⊗ M ⟶ 𝟙_ C) (W : C) :
    mapPairing F (pairingAt e W) =
      δ F W R ▷ F.obj M ≫ pairingAt (mapUnitPairing F e) (F.obj W) := by
  simp only [mapPairing, pairingAt, mapUnitPairing, Functor.map_comp,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_rightUnitor,
    Functor.Monoidal.μ_δ_assoc, assoc, MonoidalCategory.whiskerLeft_comp]
  rw [← μ_natural_right_assoc, Functor.Monoidal.μ_δ_assoc]

end Functor

section Five

variable [Preadditive C] [MonoidalPreadditive C] {M : C} {R₀ R₁ R₂ R₃ R₄ W₀ W₁ W₂ W₃ W₄ : C}

/-- A five lemma: if the pairings at the four outer places of a morphism between exact sequences
are universal, so is the middle one. Exactness is asked for maps out of every object. -/
theorem bijective_of_five {a₀ : R₀ ⟶ R₁} {a₁ : R₁ ⟶ R₂} {a₂ : R₂ ⟶ R₃} {a₃ : R₃ ⟶ R₄}
    {b₀ : W₀ ⟶ W₁} {b₁ : W₁ ⟶ W₂} {b₂ : W₂ ⟶ W₃} {b₃ : W₃ ⟶ W₄}
    {e₀ : R₀ ⊗ M ⟶ W₀} {e₁ : R₁ ⊗ M ⟶ W₁} {e₂ : R₂ ⊗ M ⟶ W₂} {e₃ : R₃ ⊗ M ⟶ W₃}
    {e₄ : R₄ ⊗ M ⟶ W₄} (c₀ : a₀ ▷ M ≫ e₁ = e₀ ≫ b₀) (c₁ : a₁ ▷ M ≫ e₂ = e₁ ≫ b₁)
    (c₂ : a₂ ▷ M ≫ e₃ = e₂ ≫ b₂) (c₃ : a₃ ▷ M ≫ e₄ = e₃ ≫ b₃)
    (ha : a₀ ≫ a₁ = 0) (hb : b₂ ≫ b₃ = 0)
    (hR₂ : ∀ {Z : C} (f : Z ⟶ R₂), f ≫ a₂ = 0 → ∃ g, g ≫ a₁ = f)
    (hR₃ : ∀ {Z : C} (f : Z ⟶ R₃), f ≫ a₃ = 0 → ∃ g, g ≫ a₂ = f)
    (hW₁ : ∀ {Z : C} (f : Z ⟶ W₁), f ≫ b₁ = 0 → ∃ g, g ≫ b₀ = f)
    (hW₂ : ∀ {Z : C} (f : Z ⟶ W₂), f ≫ b₂ = 0 → ∃ g, g ≫ b₁ = f)
    (h₀ : IsTransposeUniversal e₀) (h₁ : IsTransposeUniversal e₁)
    (h₃ : IsTransposeUniversal e₃) (h₄ : IsTransposeUniversal e₄) :
    IsTransposeUniversal e₂ := by
  intro Z
  refine ⟨fun f f' hff => sub_eq_zero.1 ?_, fun q => ?_⟩
  · have h : (f - f') ▷ M ≫ e₂ = 0 := by
      have hsub : (f - f') ▷ M = f ▷ M - f' ▷ M := (tensorRight M).map_sub
      rw [hsub, Preadditive.sub_comp, sub_eq_zero]
      exact hff
    obtain ⟨g, hg⟩ := hR₂ (f - f') ((h₃ Z).1 (by
      change ((f - f') ≫ a₂) ▷ M ≫ e₃ = (0 : Z ⟶ R₃) ▷ M ≫ e₃
      rw [comp_whiskerRight, assoc, c₂, reassoc_of% h, zero_comp,
        MonoidalPreadditive.zero_whiskerRight, zero_comp]))
    obtain ⟨t, ht⟩ := hW₁ (g ▷ M ≫ e₁) (by
      rw [assoc, ← c₁, ← comp_whiskerRight_assoc, hg, h])
    obtain ⟨u, hu⟩ := (h₀ Z).2 t
    have hgu : g = u ≫ a₀ := (h₁ Z).1 (by
      change g ▷ M ≫ e₁ = (u ≫ a₀) ▷ M ≫ e₁
      rw [comp_whiskerRight, assoc, c₀, reassoc_of% hu, ht])
    rw [← hg, hgu, assoc, ha, comp_zero]
  · obtain ⟨g, hg⟩ := (h₃ Z).2 (q ≫ b₂)
    have hg' : g ▷ M ≫ e₃ = q ≫ b₂ := hg
    obtain ⟨h, hh⟩ := hR₃ g ((h₄ Z).1 (by
      change (g ≫ a₃) ▷ M ≫ e₄ = (0 : Z ⟶ R₄) ▷ M ≫ e₄
      rw [comp_whiskerRight, assoc, c₃, reassoc_of% hg', hb, comp_zero,
        MonoidalPreadditive.zero_whiskerRight, zero_comp]))
    obtain ⟨r, hr⟩ := hW₂ (q - h ▷ M ≫ e₂) (by
      rw [Preadditive.sub_comp, assoc, ← c₂, ← comp_whiskerRight_assoc, hh, hg', sub_self])
    obtain ⟨s, hs⟩ := (h₁ Z).2 r
    have hs' : s ▷ M ≫ e₁ = r := hs
    refine ⟨h + s ≫ a₁, ?_⟩
    change (h + s ≫ a₁) ▷ M ≫ e₂ = q
    rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, comp_whiskerRight, assoc, c₁,
      reassoc_of% hs', hr, add_sub_cancel]

end Five

end CategoryTheory
