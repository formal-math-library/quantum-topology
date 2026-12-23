import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor

/-!
# Pull-push along correspondences

Let `F` be a pseudofunctor from a strict bicategory `A` to `B`, read as pushforward. A
correspondence `X ← K → Y` with legs `s`, `b` and a left adjoint `l ⊣ F(s)` (the pullback along
`s`) gives the pull-push `l ≫ F(b) : F(X) ⟶ F(Y)`.

* `comparison`: from the composite of two pull-pushes to the pull-push along a composite
  correspondence; it exists for every commutative square, and is the base-change map of that square
  (`comparison_eq`).
* `comparison_assoc`, `unit_comparison`, `comparison_unit`: the comparisons are associative and
  unital, so where they are invertible the pull-pushes form a pseudofunctor.
* `isIso_unit`: for an invertible leg `e`, the unit of `l ⊣ F(e)` is invertible.

All cells are compared through the evaluation `F(s) ≫ l ≫ h ⟶ h` (`ev`), which makes `l ≫ h` a right
Kan extension of `h` along `F(s)`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace ComplementaryLemmas.PullPush

variable {A : Type u₁} {B : Type u₂} [Bicategory.{w₁, v₁} A] [Strict A] [Bicategory.{w₂, v₂} B]
  (F : A ⥤ᵖ B)

/-- For `l ⊣ r`, the evaluation `r ≫ l ≫ h ⟶ h` through the counit. -/
abbrev ev {a b c : B} {l : a ⟶ b} {r : b ⟶ a} (adj : l ⊣ r) (h : b ⟶ c) : r ≫ l ≫ h ⟶ h :=
  (α_ _ _ _).inv ≫ adj.counit ▷ h ≫ (λ_ _).hom

theorem homEquiv₁_eq {a b c : B} {l : a ⟶ b} {r : b ⟶ a} (adj : l ⊣ r) {g : a ⟶ c} {h : b ⟶ c}
    (γ : g ⟶ l ≫ h) : adj.homEquiv₁ γ = r ◁ γ ≫ ev adj h := by
  simp [Adjunction.homEquiv₁_apply]

variable {X Y K K' K'' : A} {s : K ⟶ X} {b : K ⟶ Y} {l : F.obj X ⟶ F.obj K}

/-- For a span `X ← K → Y` with legs `s`, `b`, an adjunction `l ⊣ F(s)` and `k : K' ⟶ K`, the
2-cell `F(k ≫ s) ≫ l ≫ F(b) ⟶ F(k ≫ b)` through the counit. -/
def evAt (adj : l ⊣ F.map s) (b : K ⟶ Y) (k : K' ⟶ K) (u : K' ⟶ X) (v : K' ⟶ Y) (hu : k ≫ s = u)
    (hv : k ≫ b = v) : F.map u ≫ l ≫ F.map b ⟶ F.map v :=
  (F.mapComp' k s u hu).hom ▷ _ ≫ (α_ _ _ _).hom ≫ F.map k ◁ ev adj (F.map b) ≫
    (F.mapComp' k b v hv).inv

theorem evAt_comp (adj : l ⊣ F.map s) {k : K' ⟶ K} {u : K' ⟶ X} {v : K' ⟶ Y} (hu : k ≫ s = u)
    (hv : k ≫ b = v) {j : K'' ⟶ K'} {k' : K'' ⟶ K} (hk : j ≫ k = k') {u' : K'' ⟶ X}
    {v' : K'' ⟶ Y} (hu' : j ≫ u = u') (hv' : j ≫ v = v') (hu'' : k' ≫ s = u')
    (hv'' : k' ≫ b = v') :
    evAt F adj b k' u' v' hu'' hv'' =
    (F.mapComp' j u u' hu').hom ▷ _ ≫ (α_ _ _ _).hom ≫ F.map j ◁ evAt F adj b k u v hu hv ≫
      (F.mapComp' j v v' hv').inv := by
  unfold evAt
  rw [F.mapComp'₀₂₃_hom j k s k' u u' hk hu hu'', F.mapComp'₀₂₃_inv j k b k' v v' hk hv hv'']
  set φ := F.mapComp' j k k' hk
  calc
    _ = ((F.mapComp' j u u' hu').hom ▷ (l ≫ F.map b)) ⊗≫
          F.map j ◁ (F.mapComp' k s u hu).hom ▷ (l ≫ F.map b) ⊗≫
            (φ.inv ▷ (F.map s ≫ l ≫ F.map b) ≫ F.map k' ◁ ev adj (F.map b)) ⊗≫
              φ.hom ▷ F.map b ⊗≫ F.map j ◁ (F.mapComp' k b v hv).inv ≫
                (F.mapComp' j v v' hv').inv := by
      bicategory
    _ = ((F.mapComp' j u u' hu').hom ▷ (l ≫ F.map b)) ⊗≫
          F.map j ◁ (F.mapComp' k s u hu).hom ▷ (l ≫ F.map b) ⊗≫
            ((F.map j ≫ F.map k) ◁ ev adj (F.map b) ≫ (φ.inv ≫ φ.hom) ▷ F.map b) ⊗≫
              F.map j ◁ (F.mapComp' k b v hv).inv ≫ (F.mapComp' j v v' hv').inv := by
      rw [← whisker_exchange]
      bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]
      bicategory

theorem evAt_id (adj : l ⊣ F.map s) :
    evAt F adj b (𝟙 K) s b (Strict.id_comp s) (Strict.id_comp b) = ev adj (F.map b) := by
  unfold evAt
  rw [F.mapComp'_id_comp_hom, F.mapComp'_id_comp_inv]
  calc
    _ = 𝟙 _ ⊗≫ ((F.mapId K).inv ▷ (F.map s ≫ l ≫ F.map b) ≫ F.map (𝟙 K) ◁ ev adj (F.map b)) ⊗≫
          (F.mapId K).hom ▷ F.map b ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ ev adj (F.map b) ≫ ((F.mapId K).inv ≫ (F.mapId K).hom) ▷ F.map b) ⊗≫
          𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]
      bicategory

omit [Strict A] in
/-- The unit of an adjunction cancels against the evaluation. -/
theorem unit_evAt {e : K ⟶ X} (adj : l ⊣ F.map e) (k : K' ⟶ K) (u : K' ⟶ X) (hu : k ≫ e = u) :
    F.map u ◁ adj.unit ≫ evAt F adj e k u u hu hu = (ρ_ _).hom := by
  unfold evAt
  set φ := F.mapComp' k e u hu
  calc
    _ = (F.map u ◁ adj.unit ≫ φ.hom ▷ (l ≫ F.map e)) ⊗≫ F.map k ◁ ev adj (F.map e) ⊗≫
          φ.inv := by
      bicategory
    _ = φ.hom ▷ 𝟙 _ ⊗≫ F.map k ◁ rightZigzag adj.unit adj.counit ⊗≫ φ.inv := by
      rw [whisker_exchange]
      bicategory
    _ = (φ.hom ≫ φ.inv) ▷ 𝟙 _ ⊗≫ 𝟙 _ := by
      rw [adj.right_triangle]
      bicategory
    _ = _ := by
      rw [Iso.hom_inv_id]
      bicategory

/-- If `e` is invertible, so is the unit of `l ⊣ F(e)`. -/
theorem isIso_unit {e : K ⟶ X} (adj : l ⊣ F.map e) {e' : X ⟶ K} (h : e ≫ e' = 𝟙 K)
    (h' : e' ≫ e = 𝟙 X) : IsIso adj.unit := by
  have key₁ := unit_evAt F adj e' (𝟙 X) h'
  have key₂ := evAt_comp F adj h' h' h (Strict.comp_id e) (Strict.comp_id e) (Strict.id_comp e)
    (Strict.id_comp e)
  rw [evAt_id, F.mapComp'_comp_id_hom, F.mapComp'_comp_id_inv] at key₂
  set E := evAt F adj e e' (𝟙 X) (𝟙 X) h' h'
  refine ⟨(λ_ _).inv ≫ (F.mapId X).inv ▷ _ ≫ E ≫ (F.mapId X).hom, ?_, ?_⟩
  · calc
      _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ adj.unit ≫ (F.mapId X).inv ▷ (l ≫ F.map e)) ⊗≫ E ≫
            (F.mapId X).hom := by
        bicategory
      _ = 𝟙 _ ⊗≫ (F.mapId X).inv ▷ 𝟙 _ ≫ (F.map (𝟙 X) ◁ adj.unit ≫ E) ≫ (F.mapId X).hom := by
        rw [whisker_exchange]
        bicategory
      _ = 𝟙 _ ⊗≫ ((F.mapId X).inv ≫ (F.mapId X).hom) ▷ 𝟙 _ ⊗≫ 𝟙 _ := by
        rw [key₁]
        bicategory
      _ = _ := by
        rw [Iso.inv_hom_id]
        bicategory
  · apply adj.homEquiv₁.injective
    rw [homEquiv₁_eq, homEquiv₁_eq]
    calc
      _ = 𝟙 _ ⊗≫ F.map e ◁ (F.mapId X).inv ▷ (l ≫ F.map e) ⊗≫ F.map e ◁ E ⊗≫
            F.map e ◁ (F.mapId X).hom ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
        bicategory
      _ = 𝟙 _ ⊗≫ F.map e ◁ (F.mapId X).inv ▷ (l ≫ F.map e) ⊗≫ F.map e ◁ E ⊗≫
            F.map e ◁ (F.mapId X).hom ⊗≫ 𝟙 _ := by
        rw [adj.right_triangle]
        bicategory
      _ = _ := by
        rw [key₂]
        bicategory

theorem toLoc_comp {C : Type u₁} [Category.{v₁} C] {X Y Z : C} {p : X ⟶ Y} {q : Y ⟶ Z} {r : X ⟶ Z}
    (h : p ≫ q = r) : p.toLoc ≫ q.toLoc = r.toLoc :=
  congrArg Quiver.Hom.toLoc h

omit [Strict A] in
theorem isIso_unit_toLoc {C : Type u₁} [Category.{v₁} C] (F : LocallyDiscrete C ⥤ᵖ B) {X Y : C}
    (e : X ⟶ Y) [IsIso e] {l : F.obj ⟨Y⟩ ⟶ F.obj ⟨X⟩} (adj : l ⊣ F.map e.toLoc) : IsIso adj.unit :=
  isIso_unit F adj (e' := (inv e).toLoc) (congrArg Quiver.Hom.toLoc (IsIso.hom_inv_id e))
    (congrArg Quiver.Hom.toLoc (IsIso.inv_hom_id e))

section Comparison

variable {Z K₁ K₂ : A} {s₁ : K₁ ⟶ X} {b₁ : K₁ ⟶ Y} {s₂ : K₂ ⟶ Y} {b₂ : K₂ ⟶ Z}
  {b : K ⟶ Z} {l₁ : F.obj X ⟶ F.obj K₁} {l₂ : F.obj Y ⟶ F.obj K₂} (adj₁ : l₁ ⊣ F.map s₁)
  (adj₂ : l₂ ⊣ F.map s₂) (adj : l ⊣ F.map s) {a : K ⟶ K₁} {c : K ⟶ K₂} {m : K ⟶ Y}

/-- The comparison of the pull-push along `X ← K₁ → Y` and `Y ← K₂ → Z` with that along
`X ← K → Z`, for `K` with maps `a`, `c` to `K₁` and `K₂` that agree in `Y` (`m`). -/
def comparison (ha : a ≫ s₁ = s) (hm : a ≫ b₁ = m) (hm' : c ≫ s₂ = m) (hc : c ≫ b₂ = b) :
    (l₁ ≫ F.map b₁) ≫ l₂ ≫ F.map b₂ ⟶ l ≫ F.map b :=
  adj.homEquiv₁.symm ((α_ _ _ _).inv ≫ evAt F adj₁ b₁ a s m ha hm ▷ _ ≫
    evAt F adj₂ b₂ c m b hm' hc)

omit [Strict A] in
theorem whiskerLeft_comparison_ev (ha : a ≫ s₁ = s) (hm : a ≫ b₁ = m) (hm' : c ≫ s₂ = m)
    (hc : c ≫ b₂ = b) :
    F.map s ◁ comparison F adj₁ adj₂ adj ha hm hm' hc ≫ ev adj (F.map b) =
      (α_ _ _ _).inv ≫ evAt F adj₁ b₁ a s m ha hm ▷ _ ≫ evAt F adj₂ b₂ c m b hm' hc := by
  rw [← homEquiv₁_eq, comparison, Equiv.apply_symm_apply]

theorem whiskerLeft_comparison_evAt (ha : a ≫ s₁ = s) (hm : a ≫ b₁ = m) (hm' : c ≫ s₂ = m)
    (hc : c ≫ b₂ = b) {k : K' ⟶ K} {u : K' ⟶ X} {v : K' ⟶ Z} (hu : k ≫ s = u) (hv : k ≫ b = v)
    {a' : K' ⟶ K₁} {c' : K' ⟶ K₂} {m' : K' ⟶ Y} (hka : k ≫ a = a') (hkc : k ≫ c = c')
    (hkm : k ≫ m = m') (h₁ : a' ≫ s₁ = u) (h₂ : a' ≫ b₁ = m') (h₃ : c' ≫ s₂ = m')
    (h₄ : c' ≫ b₂ = v) :
    F.map u ◁ comparison F adj₁ adj₂ adj ha hm hm' hc ≫ evAt F adj b k u v hu hv =
      (α_ _ _ _).inv ≫ evAt F adj₁ b₁ a' u m' h₁ h₂ ▷ _ ≫ evAt F adj₂ b₂ c' m' v h₃ h₄ := by
  rw [evAt_comp F adj₁ ha hm hka hu hkm h₁ h₂, evAt_comp F adj₂ hm' hc hkc hkm hv h₃ h₄]
  set E₁ := evAt F adj₁ b₁ a s m ha hm
  set E₂ := evAt F adj₂ b₂ c m b hm' hc
  set φ := F.mapComp' k m m' hkm
  have key := whiskerLeft_comparison_ev F adj₁ adj₂ adj ha hm hm' hc
  set θ := comparison F adj₁ adj₂ adj ha hm hm' hc
  unfold evAt
  set σ := F.mapComp' k s u hu
  calc
    _ = (F.map u ◁ θ ≫ σ.hom ▷ (l ≫ F.map b)) ⊗≫ F.map k ◁ ev adj (F.map b) ⊗≫
          (F.mapComp' k b v hv).inv := by
      bicategory
    _ = σ.hom ▷ _ ⊗≫ F.map k ◁ (F.map s ◁ θ ≫ ev adj (F.map b)) ⊗≫
          (F.mapComp' k b v hv).inv := by
      rw [whisker_exchange]
      bicategory
    _ = σ.hom ▷ _ ⊗≫ F.map k ◁ E₁ ▷ (l₂ ≫ F.map b₂) ⊗≫
          𝟙 (F.map k ≫ F.map m) ▷ (l₂ ≫ F.map b₂) ⊗≫ F.map k ◁ E₂ ⊗≫ (F.mapComp' k b v hv).inv := by
      rw [key]
      bicategory
    _ = _ := by
      rw [← φ.inv_hom_id]
      bicategory

/-- Left unit: composing with a correspondence `X ← K₁ → X` both of whose legs are `e`. -/
theorem unit_comparison {e e' : K₁ ⟶ Y} (he : e = e') {l₁ : F.obj Y ⟶ F.obj K₁}
    (adj₁ : l₁ ⊣ F.map e) {a : K₂ ⟶ K₁} {c : K₂ ⟶ K₂} {m : K₂ ⟶ Y} (hc : c = 𝟙 K₂)
    (h₁ : a ≫ e = s₂) (h₂ : a ≫ e' = m) (h₃ : c ≫ s₂ = m) (h₄ : c ≫ b₂ = b₂) :
    (adj₁.unit ≫ l₁ ◁ eqToHom (congrArg F.map he)) ▷ (l₂ ≫ F.map b₂) ≫
      comparison F adj₁ adj₂ adj₂ h₁ h₂ h₃ h₄ = (λ_ _).hom := by
  subst he hc
  obtain rfl := h₁.symm.trans h₂
  apply adj₂.homEquiv₁.injective
  rw [homEquiv₁_eq, homEquiv₁_eq, whiskerLeft_comp, Category.assoc, whiskerLeft_comparison_ev,
    evAt_id]
  have key := unit_evAt F adj₁ a s₂ h₁
  calc
    _ = 𝟙 _ ⊗≫ (F.map s₂ ◁ adj₁.unit ≫ evAt F adj₁ e a s₂ s₂ h₁ h₁) ▷ (l₂ ≫ F.map b₂) ⊗≫
          ev adj₂ (F.map b₂) := by
      simp only [eqToHom_refl]
      bicategory
    _ = _ := by
      rw [key]
      bicategory

/-- Right unit: composing with a correspondence `Y ← K₂ → Y` both of whose legs are `e`. -/
theorem comparison_unit {e e' : K₂ ⟶ Y} (he : e = e') {l₂ : F.obj Y ⟶ F.obj K₂}
    (adj₂ : l₂ ⊣ F.map e) {a : K₁ ⟶ K₁} {c : K₁ ⟶ K₂} {m : K₁ ⟶ Y} (ha : a = 𝟙 K₁)
    (h₁ : a ≫ s₁ = s₁) (h₂ : a ≫ b₁ = m) (h₃ : c ≫ e = m) (h₄ : c ≫ e' = b₁) :
    (l₁ ≫ F.map b₁) ◁ (adj₂.unit ≫ l₂ ◁ eqToHom (congrArg F.map he)) ≫
      comparison F adj₁ adj₂ adj₁ h₁ h₂ h₃ h₄ = (ρ_ _).hom := by
  subst he ha
  obtain rfl := h₄.symm.trans h₃
  apply adj₁.homEquiv₁.injective
  rw [homEquiv₁_eq, homEquiv₁_eq, whiskerLeft_comp, Category.assoc, whiskerLeft_comparison_ev,
    evAt_id]
  have key := unit_evAt F adj₂ c b₁ h₃
  calc
    _ = 𝟙 _ ⊗≫ ((F.map s₁ ≫ l₁ ≫ F.map b₁) ◁ adj₂.unit ≫ ev adj₁ (F.map b₁) ▷ (l₂ ≫ F.map e)) ⊗≫
          evAt F adj₂ e c b₁ b₁ h₃ h₃ := by
      simp only [eqToHom_refl]
      bicategory
    _ = 𝟙 _ ⊗≫ ev adj₁ (F.map b₁) ▷ 𝟙 _ ⊗≫
          (F.map b₁ ◁ adj₂.unit ≫ evAt F adj₂ e c b₁ b₁ h₃ h₃) := by
      rw [whisker_exchange]
      bicategory
    _ = _ := by
      rw [key]
      bicategory

end Comparison

/-- The evaluation is dinatural in the left adjoint. -/
theorem whiskerLeft_whiskerRight_ev {a b c : B} {l l' : a ⟶ b} {r r' : b ⟶ a} (adj : l ⊣ r)
    (adj' : l' ⊣ r') (κ : l' ⟶ l) (h : b ⟶ c) :
    r ◁ κ ▷ h ≫ ev adj h = conjugateEquiv adj adj' κ ▷ (l' ≫ h) ≫ ev adj' h := by
  rw [conjugateEquiv_apply']
  symm
  calc
    _ = 𝟙 _ ⊗≫ r ◁ adj'.unit ▷ (l' ≫ h) ⊗≫ r ◁ κ ▷ (r' ≫ l' ≫ h) ⊗≫
          (adj.counit ▷ (r' ≫ l' ≫ h) ≫ 𝟙 b ◁ ev adj' h) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ r ◁ adj'.unit ▷ (l' ≫ h) ⊗≫
          r ◁ (κ ▷ (r' ≫ l' ≫ h) ≫ l ◁ ev adj' h) ⊗≫ adj.counit ▷ h ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ r ◁ leftZigzag adj'.unit adj'.counit ▷ h ⊗≫ r ◁ κ ▷ h ⊗≫ adj.counit ▷ h ⊗≫
          𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = _ := by
      rw [adj'.left_triangle]
      bicategory

/-- The evaluation of a composite adjunction. -/
theorem ev_comp {a b c d : B} {l₁ : a ⟶ b} {r₁ : b ⟶ a} (adj₁ : l₁ ⊣ r₁) {l₂ : b ⟶ c}
    {r₂ : c ⟶ b} (adj₂ : l₂ ⊣ r₂) (h : c ⟶ d) :
    ev (adj₁.comp adj₂) h = 𝟙 _ ⊗≫ r₂ ◁ ev adj₁ (l₂ ≫ h) ⊗≫ ev adj₂ h := by
  simp only [Adjunction.comp, Adjunction.compCounit]
  bicategory

/-- The evaluation of a Beck–Chevalley map. -/
theorem whiskerLeft_mateEquiv_symm_ev {a b c d : B} {g : a ⟶ c} {h : b ⟶ d} {l₁ : a ⟶ b}
    {r₁ : b ⟶ a} {l₂ : c ⟶ d} {r₂ : d ⟶ c} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (σ : r₁ ≫ g ⟶ h ≫ r₂) :
    r₁ ◁ (mateEquiv adj₁ adj₂).symm σ ≫ ev adj₁ h =
      (α_ _ _ _).inv ≫ σ ▷ l₂ ≫ (α_ _ _ _).hom ≫ h ◁ adj₂.counit ≫ (ρ_ _).hom := by
  rw [mateEquiv_symm_apply']
  calc
    _ = 𝟙 _ ⊗≫ r₁ ◁ adj₁.unit ▷ (g ≫ l₂) ⊗≫
          ((r₁ ≫ l₁) ◁ (σ ▷ l₂ ⊗≫ h ◁ adj₂.counit) ≫ adj₁.counit ▷ (h ≫ 𝟙 d)) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ rightZigzag adj₁.unit adj₁.counit ▷ (g ≫ l₂) ⊗≫ σ ▷ l₂ ⊗≫ h ◁ adj₂.counit ⊗≫
          𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = _ := by
      rw [adj₁.right_triangle]
      bicategory

section BaseChange

variable {Z K₁ K₂ : A} {s₁ : K₁ ⟶ X} {b₁ : K₁ ⟶ Y} {s₂ : K₂ ⟶ Y} {b₂ : K₂ ⟶ Z}
  {b : K ⟶ Z} {a : K ⟶ K₁} {c : K ⟶ K₂} {m : K ⟶ Y} {l₁ : F.obj X ⟶ F.obj K₁}
  {l₂ : F.obj Y ⟶ F.obj K₂} {l₃ : F.obj K₁ ⟶ F.obj K} (adj₁ : l₁ ⊣ F.map s₁)
  (adj₂ : l₂ ⊣ F.map s₂) (adj₃ : l₃ ⊣ F.map a) (adj : l ⊣ F.map s)

/-- The comparison is the base-change map of the square `K`, up to the compatibility of pull and
push with composition. -/
theorem comparison_eq (sq : CommSq a c b₁ s₂) (ha : a ≫ s₁ = s) (hm : a ≫ b₁ = m) (hm' : c ≫ s₂ = m)
    (hc : c ≫ b₂ = b) :
    comparison F adj₁ adj₂ adj ha hm hm' hc =
      𝟙 _ ⊗≫ l₁ ◁ (mateEquiv adj₃ adj₂).symm (F.isoMapOfCommSq sq).hom ▷ F.map b₂ ⊗≫
          (conjugateEquiv adj (adj₁.comp adj₃)).symm (F.mapComp' a s₁ s ha).hom ▷
            (F.map c ≫ F.map b₂) ≫ l ◁ (F.mapComp' c b₂ b hc).inv := by
  apply adj.homEquiv₁.injective
  rw [homEquiv₁_eq, homEquiv₁_eq, whiskerLeft_comparison_ev, F.isoMapOfCommSq_eq sq m hm,
    Iso.trans_hom, Iso.symm_hom]
  set σ := (F.mapComp' a b₁ m hm).inv ≫ (F.mapComp' c s₂ m hm').hom with hσ
  have key₁ := whiskerLeft_mateEquiv_symm_ev adj₃ adj₂ σ (h := F.map c)
  set β := (mateEquiv adj₃ adj₂).symm σ
  set τ := (F.mapComp' a s₁ s ha).hom with hτ
  have key₂ := whiskerLeft_whiskerRight_ev adj (adj₁.comp adj₃)
    ((conjugateEquiv adj (adj₁.comp adj₃)).symm τ) (F.map c ≫ F.map b₂)
  rw [Equiv.apply_symm_apply, ev_comp] at key₂
  set κ := (conjugateEquiv adj (adj₁.comp adj₃)).symm τ
  set γ := (F.mapComp' c b₂ b hc).inv with hγ
  symm
  calc
    _ = 𝟙 _ ⊗≫ F.map s ◁ l₁ ◁ β ▷ F.map b₂ ⊗≫ F.map s ◁ κ ▷ (F.map c ≫ F.map b₂) ⊗≫
          ((F.map s ≫ l) ◁ γ ≫ adj.counit ▷ F.map b) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ F.map s ◁ l₁ ◁ β ▷ F.map b₂ ⊗≫ (F.map s ◁ κ ▷ (F.map c ≫ F.map b₂) ≫
          ev adj (F.map c ≫ F.map b₂)) ⊗≫ γ := by
      rw [whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ (F.map s ◁ (l₁ ◁ β ▷ F.map b₂) ≫ τ ▷ (l₁ ≫ (l₃ ≫ F.map c) ≫ F.map b₂)) ⊗≫
          F.map a ◁ ev adj₁ (l₃ ≫ F.map c ≫ F.map b₂) ⊗≫ ev adj₃ (F.map c ≫ F.map b₂) ⊗≫
            γ := by
      rw [key₂]
      bicategory
    _ = 𝟙 _ ⊗≫ τ ▷ (l₁ ≫ (F.map b₁ ≫ l₂) ≫ F.map b₂) ⊗≫
          F.map a ◁ ((F.map s₁ ≫ l₁) ◁ (β ▷ F.map b₂) ≫ adj₁.counit ▷ ((l₃ ≫ F.map c) ≫ F.map b₂))
            ⊗≫ ev adj₃ (F.map c ≫ F.map b₂) ⊗≫ γ := by
      rw [whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ τ ▷ (l₁ ≫ (F.map b₁ ≫ l₂) ≫ F.map b₂) ⊗≫
          F.map a ◁ adj₁.counit ▷ ((F.map b₁ ≫ l₂) ≫ F.map b₂) ⊗≫
            (F.map a ◁ β ≫ ev adj₃ (F.map c)) ▷ F.map b₂ ⊗≫ γ := by
      rw [whisker_exchange]
      bicategory
    _ = _ := by
      rw [key₁, hσ]
      unfold evAt
      bicategory

end BaseChange

section Associativity

variable {X₀ X₁ X₂ X₃ K₁ K₂ K₃ K₁₂ K₂₃ : A}
  {s₁ : K₁ ⟶ X₀} {b₁ : K₁ ⟶ X₁} {s₂ : K₂ ⟶ X₁} {b₂ : K₂ ⟶ X₂} {s₃ : K₃ ⟶ X₂} {b₃ : K₃ ⟶ X₃}
  {s₁₂ : K₁₂ ⟶ X₀} {b₁₂ : K₁₂ ⟶ X₂} {s₂₃ : K₂₃ ⟶ X₁} {b₂₃ : K₂₃ ⟶ X₃} {s : K ⟶ X₀} {b : K ⟶ X₃}
  {l₁ : F.obj X₀ ⟶ F.obj K₁} {l₂ : F.obj X₁ ⟶ F.obj K₂} {l₃ : F.obj X₂ ⟶ F.obj K₃}
  {l₁₂ : F.obj X₀ ⟶ F.obj K₁₂} {l₂₃ : F.obj X₁ ⟶ F.obj K₂₃} {l : F.obj X₀ ⟶ F.obj K}
  (adj₁ : l₁ ⊣ F.map s₁) (adj₂ : l₂ ⊣ F.map s₂) (adj₃ : l₃ ⊣ F.map s₃)
  (adj₁₂ : l₁₂ ⊣ F.map s₁₂) (adj₂₃ : l₂₃ ⊣ F.map s₂₃) (adj : l ⊣ F.map s)
  {a₁₂ : K₁₂ ⟶ K₁} {c₁₂ : K₁₂ ⟶ K₂} {m₁₂ : K₁₂ ⟶ X₁} {a₂₃ : K₂₃ ⟶ K₂} {c₂₃ : K₂₃ ⟶ K₃}
  {m₂₃ : K₂₃ ⟶ X₂} {a : K ⟶ K₁₂} {c : K ⟶ K₃} {m : K ⟶ X₂} {a' : K ⟶ K₁} {c' : K ⟶ K₂₃}
  {m' : K ⟶ X₁} {k₂ : K ⟶ K₂}

/-- Associativity of the comparisons. -/
theorem comparison_assoc (h₁ : a₁₂ ≫ s₁ = s₁₂) (h₂ : a₁₂ ≫ b₁ = m₁₂) (h₃ : c₁₂ ≫ s₂ = m₁₂)
    (h₄ : c₁₂ ≫ b₂ = b₁₂) (h₅ : a₂₃ ≫ s₂ = s₂₃) (h₆ : a₂₃ ≫ b₂ = m₂₃) (h₇ : c₂₃ ≫ s₃ = m₂₃)
    (h₈ : c₂₃ ≫ b₃ = b₂₃) (h₉ : a ≫ s₁₂ = s) (h₁₀ : a ≫ b₁₂ = m) (h₁₁ : c ≫ s₃ = m)
    (h₁₂ : c ≫ b₃ = b) (h₁₃ : a' ≫ s₁ = s) (h₁₄ : a' ≫ b₁ = m') (h₁₅ : c' ≫ s₂₃ = m')
    (h₁₆ : c' ≫ b₂₃ = b) (ha : a ≫ a₁₂ = a') (hk : a ≫ c₁₂ = k₂) (hk' : c' ≫ a₂₃ = k₂)
    (hc : c' ≫ c₂₃ = c) :
    comparison F adj₁ adj₂ adj₁₂ h₁ h₂ h₃ h₄ ▷ (l₃ ≫ F.map b₃) ≫
        comparison F adj₁₂ adj₃ adj h₉ h₁₀ h₁₁ h₁₂ =
      (α_ _ _ _).hom ≫ (l₁ ≫ F.map b₁) ◁ comparison F adj₂ adj₃ adj₂₃ h₅ h₆ h₇ h₈ ≫
        comparison F adj₁ adj₂₃ adj h₁₃ h₁₄ h₁₅ h₁₆ := by
  apply adj.homEquiv₁.injective
  rw [homEquiv₁_eq, homEquiv₁_eq, whiskerLeft_comp, Category.assoc, whiskerLeft_comparison_ev,
    whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc, whiskerLeft_comparison_ev]
  have hm : k₂ ≫ b₂ = m := by rw [← h₁₀, ← h₄, ← hk, Strict.assoc]
  have key₁ := whiskerLeft_comparison_evAt F adj₁ adj₂ adj₁₂ h₁ h₂ h₃ h₄ h₉ h₁₀ ha hk
    (m' := m') (by rw [← h₂, ← h₁₄, ← ha, Strict.assoc]) h₁₃ h₁₄
    (by rw [← h₁₅, ← h₅, ← hk', Strict.assoc]) hm
  have key₂ := whiskerLeft_comparison_evAt F adj₂ adj₃ adj₂₃ h₅ h₆ h₇ h₈ h₁₅ h₁₆ hk' hc
    (m' := m) (by rw [← h₆, ← hm, ← hk', Strict.assoc])
    (by rw [← h₁₅, ← h₅, ← hk', Strict.assoc]) hm h₁₁ h₁₂
  set θ₁₂ := comparison F adj₁ adj₂ adj₁₂ h₁ h₂ h₃ h₄
  set θ₂₃ := comparison F adj₂ adj₃ adj₂₃ h₅ h₆ h₇ h₈
  set E₁ := evAt F adj₁ b₁ a' s m' h₁₃ h₁₄
  set E₃ := evAt F adj₃ b₃ c m b h₁₁ h₁₂
  calc
    _ = 𝟙 _ ⊗≫ (F.map s ◁ θ₁₂ ≫ evAt F adj₁₂ b₁₂ a s m h₉ h₁₀) ▷ (l₃ ≫ F.map b₃) ⊗≫ E₃ := by
      bicategory
    _ = 𝟙 _ ⊗≫ E₁ ▷ ((l₂ ≫ F.map b₂) ≫ l₃ ≫ F.map b₃) ⊗≫
          (F.map m' ◁ θ₂₃ ≫ evAt F adj₂₃ b₂₃ c' m' b h₁₅ h₁₆) := by
      rw [key₁, key₂]
      bicategory
    _ = 𝟙 _ ⊗≫ (E₁ ▷ ((l₂ ≫ F.map b₂) ≫ l₃ ≫ F.map b₃) ≫ F.map m' ◁ θ₂₃) ⊗≫
          evAt F adj₂₃ b₂₃ c' m' b h₁₅ h₁₆ := by
      bicategory
    _ = _ := by
      rw [← whisker_exchange]
      bicategory

end Associativity

end ComplementaryLemmas.PullPush
