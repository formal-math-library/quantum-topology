/-
The duality 2-functor of a bicategory with chosen right duals, read off from the coevaluations.
-/
import Canon.CategoryTheory.Bicategory.Free.Quiver

/-!
# The duality 2-functor and the coevaluations

Let every 1-cell `f` of a bicategory have a chosen right dual `f†`, with coevaluation
`coev f : 𝟙 ⟶ f† ≫ f`.  Carqueville, Meusburger and Schaumann describe the 2-functor `(-)†` in the
strict case by three equations between the coevaluations and its values.  Here these equations are
stated in any bicategory, and each of them determines the value of
`CategoryTheory.Bicategory.RightDuals.dualizationOf` that occurs in it:

* `map₂_unop_eq_iff`: `φ†` is the only 2-cell `θ : g† ⟶ f†` that can be slid off one leg of the
  coevaluation onto the other as `φ`;
* `mapComp_hom_unop_eq_iff`: the comparison cell `g† ≫ f† ⟶ (f ≫ g)†` is the only one that carries
  the coevaluation of `g` with that of `f` nested in it to the coevaluation of `f ≫ g`;
* `mapId_hom_unop_eq_iff`: the comparison cell `𝟙 ⟶ 𝟙†` is the only one that carries the identity
  to the coevaluation of `𝟙`.
-/

universe w v u

open CategoryTheory Bicategory Opposite

namespace Checks.DualityFunctor

variable {B : Type u} [Bicategory.{w, v} B]

/-- A 2-cell between left adjoints is determined by its effect on the unit. -/
theorem eq_of_unit_comp_whiskerRight {a b : B} {f g : a ⟶ b} {l m : b ⟶ a} (A : l ⊣ f)
    (A' : m ⊣ g) {θ θ' : m ⟶ l} (h : A'.unit ≫ θ ▷ g = A'.unit ≫ θ' ▷ g) : θ = θ' := by
  apply (conjugateEquiv A A').injective
  have hf := congrArg (f ◁ ·) h
  simp only [Bicategory.whiskerLeft_comp] at hf
  rw [conjugateEquiv_apply', conjugateEquiv_apply', reassoc_of% hf]

/-- A 2-cell between left adjoints is the conjugate of `φ` exactly when the two agree on the
units. -/
theorem conjugateEquiv_symm_eq_iff {a b : B} {f g : a ⟶ b} {l m : b ⟶ a} (A : l ⊣ f)
    (A' : m ⊣ g) (φ : f ⟶ g) (θ : m ⟶ l) :
    (conjugateEquiv A A').symm φ = θ ↔ A'.unit ≫ θ ▷ g = A.unit ≫ l ◁ φ := by
  have key : A'.unit ≫ (conjugateEquiv A A').symm φ ▷ g = A.unit ≫ l ◁ φ := by
    rw [conjugateEquiv_symm_apply']
    calc
      _ = 𝟙 (𝟙 b) ⊗≫ (𝟙 b ◁ A'.unit ≫ A.unit ▷ (m ≫ g)) ⊗≫
            l ◁ φ ▷ m ▷ g ⊗≫ l ◁ A'.counit ▷ g ⊗≫ 𝟙 (l ≫ g) := by bicategory
      _ = 𝟙 (𝟙 b) ⊗≫ A.unit ⊗≫ l ◁ (f ◁ A'.unit ≫ φ ▷ (m ≫ g)) ⊗≫
            l ◁ A'.counit ▷ g ⊗≫ 𝟙 (l ≫ g) := by
        rw [whisker_exchange]; bicategory
      _ = 𝟙 (𝟙 b) ⊗≫ A.unit ⊗≫ l ◁ φ ⊗≫
            l ◁ rightZigzag A'.unit A'.counit ⊗≫ 𝟙 (l ≫ g) := by
        rw [whisker_exchange]; dsimp only [rightZigzag]; bicategory
      _ = _ := by rw [A'.right_triangle]; bicategory
  exact ⟨fun h => h ▸ key, fun h => eq_of_unit_comp_whiskerRight A A' (key.trans h.symm)⟩

variable {dual : ∀ {a b : B}, (a ⟶ b) → (b ⟶ a)} (adj : ∀ {a b : B} (f : a ⟶ b), dual f ⊣ f)

/-- The value of the duality 2-functor on a 2-cell `φ : f ⟶ g` is the only 2-cell
`θ : g† ⟶ f†` for which `φ` after the coevaluation of `f` is `θ` after that of `g`. -/
theorem map₂_unop_eq_iff {a b : B} {f g : a ⟶ b} (φ : f ⟶ g) (θ : dual g ⟶ dual f) :
    ((RightDuals.dualizationOf adj).map₂ φ).unop = θ ↔
      (adj g).unit ≫ θ ▷ g = (adj f).unit ≫ dual f ◁ φ :=
  conjugateEquiv_symm_eq_iff (adj f) (adj g) φ θ

/-- The comparison cell of the duality 2-functor at `f` and `g` is the only 2-cell
`θ : g† ≫ f† ⟶ (f ≫ g)†` that carries the nested coevaluation, `coev f` inside `coev g`, to the
coevaluation of `f ≫ g`. -/
theorem mapComp_hom_unop_eq_iff {a b c : B} (f : a ⟶ b) (g : b ⟶ c)
    (θ : dual g ≫ dual f ⟶ dual (f ≫ g)) :
    ((RightDuals.dualizationOf adj).mapComp f g).hom.unop = θ ↔
      ((adj g).unit ⊗≫ dual g ◁ (adj f).unit ▷ g ⊗≫ θ ▷ (f ≫ g)) = (adj (f ≫ g)).unit := by
  refine (conjugateEquiv_symm_eq_iff (adj (f ≫ g)) ((adj g).comp (adj f)) (𝟙 _) θ).trans ?_
  rw [Bicategory.whiskerLeft_id, Category.comp_id]
  refine Eq.congr_left ?_
  change ((adj g).unit ⊗≫ dual g ◁ (adj f).unit ▷ g ⊗≫ 𝟙 _) ≫ _ = _
  bicategory

/-- The comparison cell of the duality 2-functor at the identity of `a` is the only 2-cell
`θ : 𝟙 a ⟶ (𝟙 a)†` that carries the identity to the coevaluation of `𝟙 a`. -/
theorem mapId_hom_unop_eq_iff (a : B) (θ : 𝟙 a ⟶ dual (𝟙 a)) :
    ((RightDuals.dualizationOf adj).mapId a).hom.unop = θ ↔
      θ ≫ (ρ_ (dual (𝟙 a))).inv = (adj (𝟙 a)).unit := by
  refine (conjugateEquiv_symm_eq_iff (adj (𝟙 a)) (Adjunction.id a) (𝟙 _) θ).trans ?_
  rw [Bicategory.whiskerLeft_id, Category.comp_id]
  refine Eq.congr_left ?_
  change (ρ_ (𝟙 a)).inv ≫ _ = _
  rw [← rightUnitor_inv_naturality]

end Checks.DualityFunctor
