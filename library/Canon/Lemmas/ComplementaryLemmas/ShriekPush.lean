import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor

/-!
# Pullback and left adjoint pushforward along correspondences

Let `F` be a pseudofunctor from a strict bicategory `A` to `B`, read as the `!`-pullback: an arrow
`X ⟶ K` of `A` is a map of spaces from `K` to `X`. A correspondence between `X` and `Y`, that is,
arrows `s : X ⟶ K` and `b : Y ⟶ K` with a left adjoint `l ⊣ F(b)` (the pushforward along `b`), gives
`F(s) ≫ l : F(X) ⟶ F(Y)`.

* `comparison`: from the arrow of a composite correspondence to the composite of two; it exists for
  every commutative square, and is the base-change map of that square (`comparison_eq`).
* `comparison_assoc`, `comparison_counit_left`, `comparison_counit_right`: the comparisons are
  coassociative and counital, so where they are invertible the arrows form a pseudofunctor.
* `isIso_counit`: for an invertible leg `e`, the counit of `l ⊣ F(e)` is invertible.

This mirrors `ComplementaryLemmas.PullPush`, where the pullback is the left adjoint. All cells are compared
through the coevaluation `h ⟶ (h ≫ l) ≫ F(b)` (`coev`).
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace ComplementaryLemmas.ShriekPush

variable {A : Type u₁} {B : Type u₂} [Bicategory.{w₁, v₁} A] [Strict A] [Bicategory.{w₂, v₂} B]
  (F : A ⥤ᵖ B)

/-- For `l ⊣ r`, the coevaluation `h ⟶ (h ≫ l) ≫ r` through the unit. -/
abbrev coev {a b c : B} {l : b ⟶ c} {r : c ⟶ b} (adj : l ⊣ r) (h : a ⟶ b) : h ⟶ (h ≫ l) ≫ r :=
  (ρ_ _).inv ≫ h ◁ adj.unit ≫ (α_ _ _ _).inv

theorem homEquiv₂_eq {a b c : B} {l : b ⟶ c} {r : c ⟶ b} (adj : l ⊣ r) {g : a ⟶ b} {h : a ⟶ c}
    (γ : g ≫ l ⟶ h) : adj.homEquiv₂ γ = coev adj g ≫ γ ▷ r := by
  simp [Adjunction.homEquiv₂_apply]

variable {X Y K K' K'' : A} {s : X ⟶ K} {b : Y ⟶ K} {l : F.obj K ⟶ F.obj Y}

/-- For arrows `s : X ⟶ K`, `b : Y ⟶ K`, an adjunction `l ⊣ F(b)` and `k : K ⟶ K'`, the 2-cell
`F(s ≫ k) ⟶ (F(s) ≫ l) ≫ F(b ≫ k)` through the unit. -/
def coevAt (adj : l ⊣ F.map b) (s : X ⟶ K) (k : K ⟶ K') (u : X ⟶ K') (v : Y ⟶ K') (hu : s ≫ k = u)
    (hv : b ≫ k = v) : F.map u ⟶ (F.map s ≫ l) ≫ F.map v :=
  (F.mapComp' s k u hu).hom ≫ coev adj (F.map s) ▷ F.map k ≫ (α_ _ _ _).hom ≫
    _ ◁ (F.mapComp' b k v hv).inv

theorem coevAt_comp (adj : l ⊣ F.map b) {k : K ⟶ K'} {u : X ⟶ K'} {v : Y ⟶ K'} (hu : s ≫ k = u)
    (hv : b ≫ k = v) {j : K' ⟶ K''} {k' : K ⟶ K''} (hk : k ≫ j = k') {u' : X ⟶ K''}
    {v' : Y ⟶ K''} (hu' : u ≫ j = u') (hv' : v ≫ j = v') (hu'' : s ≫ k' = u')
    (hv'' : b ≫ k' = v') :
    coevAt F adj s k' u' v' hu'' hv'' =
    (F.mapComp' u j u' hu').hom ≫ coevAt F adj s k u v hu hv ▷ F.map j ≫ (α_ _ _ _).hom ≫
      _ ◁ (F.mapComp' v j v' hv').inv := by
  unfold coevAt
  rw [F.mapComp'₀₁₃_hom s k j u k' u' hu hk hu'', F.mapComp'₀₁₃_inv b k j v k' v' hv hk hv'']
  set φ := F.mapComp' k j k' hk
  calc
    _ = (F.mapComp' u j u' hu').hom ⊗≫ (F.mapComp' s k u hu).hom ▷ F.map j ⊗≫
          (F.map s ◁ φ.inv ≫ coev adj (F.map s) ▷ F.map k') ⊗≫
            (F.map s ≫ l) ◁ F.map b ◁ φ.hom ⊗≫
              (F.map s ≫ l) ◁ (F.mapComp' b k v hv).inv ▷ F.map j ⊗≫
                (F.map s ≫ l) ◁ (F.mapComp' v j v' hv').inv := by
      bicategory
    _ = (F.mapComp' u j u' hu').hom ⊗≫ (F.mapComp' s k u hu).hom ▷ F.map j ⊗≫
          coev adj (F.map s) ▷ (F.map k ≫ F.map j) ⊗≫
            (F.map s ≫ l) ◁ F.map b ◁ (φ.inv ≫ φ.hom) ⊗≫
              (F.map s ≫ l) ◁ (F.mapComp' b k v hv).inv ▷ F.map j ⊗≫
                (F.map s ≫ l) ◁ (F.mapComp' v j v' hv').inv := by
      rw [whisker_exchange]
      bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]
      bicategory

theorem coevAt_id (adj : l ⊣ F.map b) :
    coevAt F adj s (𝟙 K) s b (Strict.comp_id s) (Strict.comp_id b) = coev adj (F.map s) := by
  unfold coevAt
  rw [F.mapComp'_comp_id_hom, F.mapComp'_comp_id_inv]
  calc
    _ = 𝟙 _ ⊗≫ (F.map s ◁ (F.mapId K).inv ≫ coev adj (F.map s) ▷ F.map (𝟙 K)) ⊗≫
          (F.map s ≫ l) ◁ F.map b ◁ (F.mapId K).hom ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ coev adj (F.map s) ▷ 𝟙 _ ⊗≫
          (F.map s ≫ l) ◁ F.map b ◁ ((F.mapId K).inv ≫ (F.mapId K).hom) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]
      bicategory

omit [Strict A] in
/-- The counit of an adjunction cancels against the coevaluation. -/
theorem coevAt_counit {e : X ⟶ K} {l : F.obj K ⟶ F.obj X} (adj : l ⊣ F.map e) (k : K ⟶ K')
    (u : X ⟶ K') (hu : e ≫ k = u) :
    coevAt F adj e k u u hu hu ≫ adj.counit ▷ F.map u = (λ_ _).inv := by
  unfold coevAt
  set φ := F.mapComp' e k u hu
  calc
    _ = φ.hom ⊗≫ coev adj (F.map e) ▷ F.map k ⊗≫
          ((F.map e ≫ l) ◁ φ.inv ≫ adj.counit ▷ F.map u) := by
      bicategory
    _ = φ.hom ⊗≫ rightZigzag adj.unit adj.counit ▷ F.map k ⊗≫ 𝟙 _ ◁ φ.inv := by
      rw [whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ 𝟙 _ ◁ (φ.hom ≫ φ.inv) := by
      rw [adj.right_triangle]
      bicategory
    _ = _ := by
      rw [Iso.hom_inv_id]
      bicategory

/-- If `e` is invertible, so is the counit of `l ⊣ F(e)`. -/
theorem isIso_counit {e : X ⟶ K} {l : F.obj K ⟶ F.obj X} (adj : l ⊣ F.map e) {e' : K ⟶ X}
    (h : e ≫ e' = 𝟙 X) (h' : e' ≫ e = 𝟙 K) : IsIso adj.counit := by
  have key₁ := coevAt_counit F adj e' (𝟙 X) h
  have key₂ := coevAt_comp F adj h h h' (Strict.id_comp e) (Strict.id_comp e) (Strict.comp_id e)
    (Strict.comp_id e)
  rw [coevAt_id, F.mapComp'_id_comp_hom, F.mapComp'_id_comp_inv] at key₂
  set E := coevAt F adj e e' (𝟙 X) (𝟙 X) h h
  refine ⟨(F.mapId X).inv ≫ E ≫ _ ◁ (F.mapId X).hom ≫ (ρ_ _).hom, ?_, ?_⟩
  · apply adj.homEquiv₂.injective
    rw [homEquiv₂_eq, homEquiv₂_eq]
    calc
      _ = 𝟙 _ ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ (F.mapId X).inv ▷ F.map e ⊗≫ E ▷ F.map e ⊗≫
            (F.map e ≫ l) ◁ (F.mapId X).hom ▷ F.map e ⊗≫ 𝟙 _ := by
        bicategory
      _ = 𝟙 _ ⊗≫ (F.mapId X).inv ▷ F.map e ⊗≫ E ▷ F.map e ⊗≫
            (F.map e ≫ l) ◁ (F.mapId X).hom ▷ F.map e ⊗≫ 𝟙 _ := by
        rw [adj.right_triangle]
        bicategory
      _ = _ := by
        rw [key₂]
        bicategory
  · calc
      _ = (F.mapId X).inv ≫ E ⊗≫ ((F.map e ≫ l) ◁ (F.mapId X).hom ≫ adj.counit ▷ 𝟙 _) ⊗≫ 𝟙 _ := by
        bicategory
      _ = (F.mapId X).inv ≫ (E ≫ adj.counit ▷ F.map (𝟙 X)) ⊗≫ (F.mapId X).hom := by
        rw [whisker_exchange]
        bicategory
      _ = (F.mapId X).inv ≫ (F.mapId X).hom := by
        rw [key₁]
        bicategory
      _ = _ := Iso.inv_hom_id _

theorem op_toLoc_comp {C : Type u₁} [Category.{v₁} C] {X Y Z : C} {p : X ⟶ Y} {q : Y ⟶ Z}
    {r : X ⟶ Z} (h : p ≫ q = r) : q.op.toLoc ≫ p.op.toLoc = r.op.toLoc :=
  congrArg (fun k => k.op.toLoc) h

omit [Strict A] in
theorem isIso_counit_toLoc {C : Type u₁} [Category.{v₁} C] (F : LocallyDiscrete C ⥤ᵖ B) {X Y : C}
    (e : X ⟶ Y) [IsIso e] {l : F.obj ⟨Y⟩ ⟶ F.obj ⟨X⟩} (adj : l ⊣ F.map e.toLoc) :
    IsIso adj.counit :=
  isIso_counit F adj (e' := (inv e).toLoc) (congrArg Quiver.Hom.toLoc (IsIso.hom_inv_id e))
    (congrArg Quiver.Hom.toLoc (IsIso.inv_hom_id e))

section Comparison

variable {Z K₁ K₂ : A} {s₁ : X ⟶ K₁} {b₁ : Y ⟶ K₁} {s₂ : Y ⟶ K₂} {b₂ : Z ⟶ K₂}
  {b : Z ⟶ K} {l : F.obj K ⟶ F.obj Z} {l₁ : F.obj K₁ ⟶ F.obj Y} {l₂ : F.obj K₂ ⟶ F.obj Z}
  (adj₁ : l₁ ⊣ F.map b₁) (adj₂ : l₂ ⊣ F.map b₂) (adj : l ⊣ F.map b) {a : K₁ ⟶ K} {c : K₂ ⟶ K}
  {m : Y ⟶ K}

/-- The comparison of the arrow of a correspondence `K` between `X` and `Z` with the composite of
those of `K₁` (between `X` and `Y`) and `K₂` (between `Y` and `Z`), for `K` with arrows `a`, `c`
from `K₁` and `K₂` that agree on `Y` (`m`). -/
def comparison (ha : s₁ ≫ a = s) (hm : b₁ ≫ a = m) (hm' : s₂ ≫ c = m) (hc : b₂ ≫ c = b) :
    F.map s ≫ l ⟶ (F.map s₁ ≫ l₁) ≫ F.map s₂ ≫ l₂ :=
  adj.homEquiv₂.symm (coevAt F adj₁ s₁ a s m ha hm ≫ _ ◁ coevAt F adj₂ s₂ c m b hm' hc ≫
    (α_ _ _ _).inv)

omit [Strict A] in
theorem coev_comparison_whiskerRight (ha : s₁ ≫ a = s) (hm : b₁ ≫ a = m) (hm' : s₂ ≫ c = m)
    (hc : b₂ ≫ c = b) :
    coev adj (F.map s) ≫ comparison F adj₁ adj₂ adj ha hm hm' hc ▷ F.map b =
      coevAt F adj₁ s₁ a s m ha hm ≫ _ ◁ coevAt F adj₂ s₂ c m b hm' hc ≫ (α_ _ _ _).inv := by
  rw [← homEquiv₂_eq, comparison, Equiv.apply_symm_apply]

theorem coevAt_comparison_whiskerRight (ha : s₁ ≫ a = s) (hm : b₁ ≫ a = m) (hm' : s₂ ≫ c = m)
    (hc : b₂ ≫ c = b) {k : K ⟶ K'} {u : X ⟶ K'} {v : Z ⟶ K'} (hu : s ≫ k = u) (hv : b ≫ k = v)
    {a' : K₁ ⟶ K'} {c' : K₂ ⟶ K'} {m' : Y ⟶ K'} (hka : a ≫ k = a') (hkc : c ≫ k = c')
    (hkm : m ≫ k = m') (h₁ : s₁ ≫ a' = u) (h₂ : b₁ ≫ a' = m') (h₃ : s₂ ≫ c' = m')
    (h₄ : b₂ ≫ c' = v) :
    coevAt F adj s k u v hu hv ≫ comparison F adj₁ adj₂ adj ha hm hm' hc ▷ F.map v =
      coevAt F adj₁ s₁ a' u m' h₁ h₂ ≫ _ ◁ coevAt F adj₂ s₂ c' m' v h₃ h₄ ≫ (α_ _ _ _).inv := by
  rw [coevAt_comp F adj₁ ha hm hka hu hkm h₁ h₂, coevAt_comp F adj₂ hm' hc hkc hkm hv h₃ h₄]
  set E₁ := coevAt F adj₁ s₁ a s m ha hm
  set E₂ := coevAt F adj₂ s₂ c m b hm' hc
  set φ := F.mapComp' m k m' hkm
  have key := coev_comparison_whiskerRight F adj₁ adj₂ adj ha hm hm' hc
  set θ := comparison F adj₁ adj₂ adj ha hm hm' hc
  unfold coevAt
  set σ := F.mapComp' b k v hv
  calc
    _ = (F.mapComp' s k u hu).hom ⊗≫ coev adj (F.map s) ▷ F.map k ⊗≫
          ((F.map s ≫ l) ◁ σ.inv ≫ θ ▷ F.map v) := by
      bicategory
    _ = (F.mapComp' s k u hu).hom ⊗≫ (coev adj (F.map s) ≫ θ ▷ F.map b) ▷ F.map k ⊗≫
          _ ◁ σ.inv := by
      rw [whisker_exchange]
      bicategory
    _ = (F.mapComp' s k u hu).hom ⊗≫ E₁ ▷ F.map k ⊗≫
          (F.map s₁ ≫ l₁) ◁ 𝟙 (F.map m ≫ F.map k) ⊗≫ (F.map s₁ ≫ l₁) ◁ E₂ ▷ F.map k ⊗≫
            _ ◁ σ.inv := by
      rw [key]
      bicategory
    _ = _ := by
      rw [← φ.inv_hom_id]
      bicategory

/-- Left counit: composing with a correspondence between `Y` and `Y` both of whose legs are `e`. -/
theorem comparison_counit_left {e e' : Y ⟶ K₁} (he : e = e') {l₁ : F.obj K₁ ⟶ F.obj Y}
    (adj₁ : l₁ ⊣ F.map e) {a : K₁ ⟶ K₂} {c : K₂ ⟶ K₂} {m : Y ⟶ K₂} (hc : c = 𝟙 K₂)
    (h₁ : e' ≫ a = s₂) (h₂ : e ≫ a = m) (h₃ : s₂ ≫ c = m) (h₄ : b₂ ≫ c = b₂) :
    comparison F adj₁ adj₂ adj₂ h₁ h₂ h₃ h₄ ≫
      (eqToHom (congrArg F.map he.symm) ▷ l₁ ≫ adj₁.counit) ▷ (F.map s₂ ≫ l₂) = (λ_ _).inv := by
  subst he hc
  obtain rfl := h₁.symm.trans h₂
  apply adj₂.homEquiv₂.injective
  rw [homEquiv₂_eq, homEquiv₂_eq, comp_whiskerRight, ← Category.assoc,
    coev_comparison_whiskerRight, coevAt_id]
  have key := coevAt_counit F adj₁ a s₂ h₁
  set E := coevAt F adj₁ e a s₂ s₂ h₁ h₁
  calc
    _ = E ⊗≫ ((F.map e ≫ l₁) ◁ coev adj₂ (F.map s₂) ≫
          adj₁.counit ▷ ((F.map s₂ ≫ l₂) ≫ F.map b₂)) ⊗≫ 𝟙 _ := by
      simp only [eqToHom_refl]
      bicategory
    _ = (E ≫ adj₁.counit ▷ F.map s₂) ⊗≫ coev adj₂ (F.map s₂) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = _ := by
      rw [key]
      bicategory

/-- Right counit: composing with a correspondence between `Y` and `Y` both of whose legs are `e`. -/
theorem comparison_counit_right {e e' : Y ⟶ K₂} (he : e = e') {l₂ : F.obj K₂ ⟶ F.obj Y}
    (adj₂ : l₂ ⊣ F.map e) {a : K₁ ⟶ K₁} {c : K₂ ⟶ K₁} {m : Y ⟶ K₁} (ha : a = 𝟙 K₁)
    (h₁ : s₁ ≫ a = s₁) (h₂ : b₁ ≫ a = m) (h₃ : e' ≫ c = m) (h₄ : e ≫ c = b₁) :
    comparison F adj₁ adj₂ adj₁ h₁ h₂ h₃ h₄ ≫
      (F.map s₁ ≫ l₁) ◁ (eqToHom (congrArg F.map he.symm) ▷ l₂ ≫ adj₂.counit) = (ρ_ _).inv := by
  subst he ha
  obtain rfl := h₄.symm.trans h₃
  apply adj₁.homEquiv₂.injective
  rw [homEquiv₂_eq, homEquiv₂_eq, comp_whiskerRight, ← Category.assoc,
    coev_comparison_whiskerRight, coevAt_id]
  have key := coevAt_counit F adj₂ c b₁ h₃
  set E := coevAt F adj₂ e c b₁ b₁ h₃ h₃
  calc
    _ = coev adj₁ (F.map s₁) ⊗≫ (F.map s₁ ≫ l₁) ◁ (E ≫ adj₂.counit ▷ F.map b₁) ⊗≫ 𝟙 _ := by
      simp only [eqToHom_refl]
      bicategory
    _ = _ := by
      rw [key]
      bicategory

end Comparison

/-- The coevaluation is dinatural in the left adjoint. -/
theorem coev_whiskerLeft_whiskerRight {a b c : B} {l l' : b ⟶ c} {r r' : c ⟶ b} (adj : l ⊣ r)
    (adj' : l' ⊣ r') (κ : l' ⟶ l) (h : a ⟶ b) :
    coev adj' h ≫ (h ◁ κ) ▷ r' = coev adj h ≫ (h ≫ l) ◁ conjugateEquiv adj adj' κ := by
  rw [conjugateEquiv_apply']
  symm
  calc
    _ = 𝟙 _ ⊗≫ h ◁ (adj.unit ▷ 𝟙 _ ≫ (l ≫ r) ◁ (adj'.unit ≫ κ ▷ r')) ⊗≫
          h ◁ l ◁ adj.counit ▷ r' ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ h ◁ adj'.unit ⊗≫ h ◁ κ ▷ r' ⊗≫ h ◁ leftZigzag adj.unit adj.counit ▷ r' ⊗≫
          𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = _ := by
      rw [adj.left_triangle]
      bicategory

/-- The coevaluation of a composite adjunction. -/
theorem coev_comp {a b c d : B} {l₁ : b ⟶ c} {r₁ : c ⟶ b} (adj₁ : l₁ ⊣ r₁) {l₂ : c ⟶ d}
    {r₂ : d ⟶ c} (adj₂ : l₂ ⊣ r₂) (h : a ⟶ b) :
    coev (adj₁.comp adj₂) h = coev adj₁ h ⊗≫ coev adj₂ (h ≫ l₁) ▷ r₁ ⊗≫ 𝟙 _ := by
  simp only [Adjunction.comp, Adjunction.compUnit]
  bicategory

/-- The coevaluation of a Beck–Chevalley map. -/
theorem coev_mateEquiv_symm_whiskerRight {a b c d : B} {g : a ⟶ c} {h : b ⟶ d} {l₁ : a ⟶ b}
    {r₁ : b ⟶ a} {l₂ : c ⟶ d} {r₂ : d ⟶ c} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (σ : r₁ ≫ g ⟶ h ≫ r₂) :
    coev adj₂ g ≫ (mateEquiv adj₁ adj₂).symm σ ▷ r₂ =
      (λ_ _).inv ≫ adj₁.unit ▷ g ≫ (α_ _ _ _).hom ≫ l₁ ◁ σ ≫ (α_ _ _ _).inv := by
  rw [mateEquiv_symm_apply']
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ (g ◁ adj₂.unit) ≫ adj₁.unit ▷ (g ≫ l₂ ≫ r₂)) ⊗≫ l₁ ◁ σ ▷ (l₂ ≫ r₂) ⊗≫
          l₁ ◁ h ◁ adj₂.counit ▷ r₂ ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ adj₁.unit ▷ g ⊗≫ l₁ ◁ ((r₁ ≫ g) ◁ adj₂.unit ≫ σ ▷ (l₂ ≫ r₂)) ⊗≫
          l₁ ◁ h ◁ adj₂.counit ▷ r₂ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ adj₁.unit ▷ g ⊗≫ l₁ ◁ σ ⊗≫ l₁ ◁ h ◁ rightZigzag adj₂.unit adj₂.counit ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = _ := by
      rw [adj₂.right_triangle]
      bicategory

section BaseChange

variable {Z K₁ K₂ : A} {s₁ : X ⟶ K₁} {b₁ : Y ⟶ K₁} {s₂ : Y ⟶ K₂} {b₂ : Z ⟶ K₂}
  {b : Z ⟶ K} {l : F.obj K ⟶ F.obj Z} {l₁ : F.obj K₁ ⟶ F.obj Y} {l₂ : F.obj K₂ ⟶ F.obj Z}
  {a : K₁ ⟶ K} {c : K₂ ⟶ K} {m : Y ⟶ K} {l₃ : F.obj K ⟶ F.obj K₂}
  (adj₁ : l₁ ⊣ F.map b₁) (adj₂ : l₂ ⊣ F.map b₂) (adj₃ : l₃ ⊣ F.map c) (adj : l ⊣ F.map b)

/-- The comparison is the base-change map of the square `K`, up to the compatibility of pull and
push with composition. -/
theorem comparison_eq (sq : CommSq b₁ s₂ a c) (ha : s₁ ≫ a = s) (hm : b₁ ≫ a = m)
    (hm' : s₂ ≫ c = m) (hc : b₂ ≫ c = b) :
    comparison F adj₁ adj₂ adj ha hm hm' hc =
      (F.mapComp' s₁ a s ha).hom ▷ l ≫
        (F.map s₁ ≫ F.map a) ◁ (conjugateEquiv (adj₃.comp adj₂) adj).symm
          (F.mapComp' b₂ c b hc).inv ⊗≫
            F.map s₁ ◁ (mateEquiv adj₁ adj₃).symm (F.isoMapOfCommSq sq).hom ▷ l₂ ⊗≫ 𝟙 _ := by
  apply adj.homEquiv₂.injective
  rw [homEquiv₂_eq, homEquiv₂_eq, coev_comparison_whiskerRight, F.isoMapOfCommSq_eq sq m hm,
    Iso.trans_hom, Iso.symm_hom]
  set σ := (F.mapComp' b₁ a m hm).inv ≫ (F.mapComp' s₂ c m hm').hom with hσ
  have key₁ := coev_mateEquiv_symm_whiskerRight adj₁ adj₃ σ (g := F.map a)
  set β := (mateEquiv adj₁ adj₃).symm σ
  set τ := (F.mapComp' b₂ c b hc).inv with hτ
  have key₂ := coev_whiskerLeft_whiskerRight (adj₃.comp adj₂) adj
    ((conjugateEquiv (adj₃.comp adj₂) adj).symm τ) (F.map s₁ ≫ F.map a)
  rw [Equiv.apply_symm_apply, coev_comp] at key₂
  set κ := (conjugateEquiv (adj₃.comp adj₂) adj).symm τ
  set γ := (F.mapComp' s₁ a s ha).hom with hγ
  symm
  calc
    _ = 𝟙 _ ⊗≫ (F.map s ◁ adj.unit ≫ γ ▷ (l ≫ F.map b)) ⊗≫ ((F.map s₁ ≫ F.map a) ◁ κ) ▷ F.map b ⊗≫
          F.map s₁ ◁ β ▷ l₂ ▷ F.map b ⊗≫ 𝟙 _ := by
      bicategory
    _ = γ ⊗≫ (coev adj (F.map s₁ ≫ F.map a) ≫ ((F.map s₁ ≫ F.map a) ◁ κ) ▷ F.map b) ⊗≫
          F.map s₁ ◁ β ▷ l₂ ▷ F.map b ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = γ ⊗≫ coev adj₃ (F.map s₁ ≫ F.map a) ⊗≫
          coev adj₂ ((F.map s₁ ≫ F.map a) ≫ l₃) ▷ F.map c ⊗≫
            F.map s₁ ◁ ((F.map a ≫ l₃) ◁ (l₂ ◁ τ) ≫ β ▷ (l₂ ≫ F.map b)) ⊗≫ 𝟙 _ := by
      rw [key₂]
      bicategory
    _ = γ ⊗≫ coev adj₃ (F.map s₁ ≫ F.map a) ⊗≫
          F.map s₁ ◁ ((F.map a ≫ l₃) ◁ adj₂.unit ≫ β ▷ (l₂ ≫ F.map b₂)) ▷ F.map c ⊗≫
            F.map s₁ ◁ l₁ ◁ F.map s₂ ◁ l₂ ◁ τ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = γ ⊗≫ F.map s₁ ◁ (coev adj₃ (F.map a) ≫ β ▷ F.map c) ⊗≫
          F.map s₁ ◁ l₁ ◁ F.map s₂ ◁ adj₂.unit ▷ F.map c ⊗≫
            F.map s₁ ◁ l₁ ◁ F.map s₂ ◁ l₂ ◁ τ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = _ := by
      rw [key₁, hσ]
      unfold coevAt
      bicategory

end BaseChange

section Associativity

variable {X₀ X₁ X₂ X₃ K₁ K₂ K₃ K₁₂ K₂₃ : A}
  {s₁ : X₀ ⟶ K₁} {b₁ : X₁ ⟶ K₁} {s₂ : X₁ ⟶ K₂} {b₂ : X₂ ⟶ K₂} {s₃ : X₂ ⟶ K₃} {b₃ : X₃ ⟶ K₃}
  {s₁₂ : X₀ ⟶ K₁₂} {b₁₂ : X₂ ⟶ K₁₂} {s₂₃ : X₁ ⟶ K₂₃} {b₂₃ : X₃ ⟶ K₂₃} {s : X₀ ⟶ K} {b : X₃ ⟶ K}
  {l₁ : F.obj K₁ ⟶ F.obj X₁} {l₂ : F.obj K₂ ⟶ F.obj X₂} {l₃ : F.obj K₃ ⟶ F.obj X₃}
  {l₁₂ : F.obj K₁₂ ⟶ F.obj X₂} {l₂₃ : F.obj K₂₃ ⟶ F.obj X₃} {l : F.obj K ⟶ F.obj X₃}
  (adj₁ : l₁ ⊣ F.map b₁) (adj₂ : l₂ ⊣ F.map b₂) (adj₃ : l₃ ⊣ F.map b₃)
  (adj₁₂ : l₁₂ ⊣ F.map b₁₂) (adj₂₃ : l₂₃ ⊣ F.map b₂₃) (adj : l ⊣ F.map b)
  {a₁₂ : K₁ ⟶ K₁₂} {c₁₂ : K₂ ⟶ K₁₂} {m₁₂ : X₁ ⟶ K₁₂} {a₂₃ : K₂ ⟶ K₂₃} {c₂₃ : K₃ ⟶ K₂₃}
  {m₂₃ : X₂ ⟶ K₂₃} {a : K₁₂ ⟶ K} {c : K₃ ⟶ K} {m : X₂ ⟶ K} {a' : K₁ ⟶ K} {c' : K₂₃ ⟶ K}
  {m' : X₁ ⟶ K} {k₂ : K₂ ⟶ K}

/-- Coassociativity of the comparisons. -/
theorem comparison_assoc (h₁ : s₁ ≫ a₁₂ = s₁₂) (h₂ : b₁ ≫ a₁₂ = m₁₂) (h₃ : s₂ ≫ c₁₂ = m₁₂)
    (h₄ : b₂ ≫ c₁₂ = b₁₂) (h₅ : s₂ ≫ a₂₃ = s₂₃) (h₆ : b₂ ≫ a₂₃ = m₂₃) (h₇ : s₃ ≫ c₂₃ = m₂₃)
    (h₈ : b₃ ≫ c₂₃ = b₂₃) (h₉ : s₁₂ ≫ a = s) (h₁₀ : b₁₂ ≫ a = m) (h₁₁ : s₃ ≫ c = m)
    (h₁₂ : b₃ ≫ c = b) (h₁₃ : s₁ ≫ a' = s) (h₁₄ : b₁ ≫ a' = m') (h₁₅ : s₂₃ ≫ c' = m')
    (h₁₆ : b₂₃ ≫ c' = b) (ha : a₁₂ ≫ a = a') (hk : c₁₂ ≫ a = k₂) (hk' : a₂₃ ≫ c' = k₂)
    (hc : c₂₃ ≫ c' = c) :
    comparison F adj₁₂ adj₃ adj h₉ h₁₀ h₁₁ h₁₂ ≫
        comparison F adj₁ adj₂ adj₁₂ h₁ h₂ h₃ h₄ ▷ (F.map s₃ ≫ l₃) =
      comparison F adj₁ adj₂₃ adj h₁₃ h₁₄ h₁₅ h₁₆ ≫
        (F.map s₁ ≫ l₁) ◁ comparison F adj₂ adj₃ adj₂₃ h₅ h₆ h₇ h₈ ≫ (α_ _ _ _).inv := by
  apply adj.homEquiv₂.injective
  rw [homEquiv₂_eq, homEquiv₂_eq, comp_whiskerRight, comp_whiskerRight, ← Category.assoc,
    ← Category.assoc, coev_comparison_whiskerRight, coev_comparison_whiskerRight]
  have hm : b₂ ≫ k₂ = m := by rw [← h₁₀, ← h₄, ← hk, Strict.assoc]
  have hm' : s₂ ≫ k₂ = m' := by rw [← h₁₅, ← h₅, ← hk', Strict.assoc]
  have key₁ := coevAt_comparison_whiskerRight F adj₁ adj₂ adj₁₂ h₁ h₂ h₃ h₄ h₉ h₁₀ ha hk
    (m' := m') (by rw [← h₂, ← h₁₄, ← ha, Strict.assoc]) h₁₃ h₁₄ hm' hm
  have key₂ := coevAt_comparison_whiskerRight F adj₂ adj₃ adj₂₃ h₅ h₆ h₇ h₈ h₁₅ h₁₆ hk' hc
    (m' := m) (by rw [← h₆, ← hm, ← hk', Strict.assoc]) hm' hm h₁₁ h₁₂
  set θ₁₂ := comparison F adj₁ adj₂ adj₁₂ h₁ h₂ h₃ h₄
  set θ₂₃ := comparison F adj₂ adj₃ adj₂₃ h₅ h₆ h₇ h₈
  set E₁ := coevAt F adj₁ s₁ a' s m' h₁₃ h₁₄
  set E₃ := coevAt F adj₃ s₃ c m b h₁₁ h₁₂
  calc
    _ = coevAt F adj₁₂ s₁₂ a s m h₉ h₁₀ ⊗≫
          ((F.map s₁₂ ≫ l₁₂) ◁ E₃ ≫ θ₁₂ ▷ ((F.map s₃ ≫ l₃) ≫ F.map b)) ⊗≫ 𝟙 _ := by
      bicategory
    _ = (coevAt F adj₁₂ s₁₂ a s m h₉ h₁₀ ≫ θ₁₂ ▷ F.map m) ⊗≫
          ((F.map s₁ ≫ l₁) ≫ F.map s₂ ≫ l₂) ◁ E₃ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = E₁ ⊗≫ (F.map s₁ ≫ l₁) ◁ (coevAt F adj₂₃ s₂₃ c' m' b h₁₅ h₁₆ ≫ θ₂₃ ▷ F.map b) ⊗≫ 𝟙 _ := by
      rw [key₁, key₂]
      bicategory
    _ = _ := by
      bicategory

end Associativity

end ComplementaryLemmas.ShriekPush
