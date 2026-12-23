import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Pull-push along correspondences is a lax functor

For a pseudofunctor `F` of direct images, a correspondence `X ← Z → Y` with legs `p` and `q`, and a
left adjoint `p^*` of `p_*`, the pull-push is `q_* p^*`. Two pull-pushes in succession are compared
with the pull-push along any correspondence that maps to both, and the identity is compared with the
pull-push along a correspondence with equal legs. These comparisons satisfy the laws of
associativity and identity without any condition. The first is invertible if base change holds in
the middle.

The proofs use that a map to a pull-push is determined by what it does at the points of the
correspondence.

## Main definitions

* `ComplementaryLemmas.PullPush.compMap`: the comparison for two correspondences.
* `ComplementaryLemmas.PullPush.unitMap`: the comparison for the identity.

## Main results

* `ComplementaryLemmas.PullPush.compMap_assoc`: associativity.
* `ComplementaryLemmas.PullPush.unitMap_whiskerRight_compMap`,
  `ComplementaryLemmas.PullPush.whiskerLeft_unitMap_compMap`: the laws of the identity.
* `ComplementaryLemmas.PullPush.isIso_compMap`: invertibility under base change.
-/

open CategoryTheory Bicategory

namespace ComplementaryLemmas.PullPush

variable {K : Type*} [Bicategory K] [Strict K] {B : Type*} [Bicategory B] (F : K ⥤ᵖ B)

section Point

variable {V W X Y Z : K} {p : Z ⟶ X} {l : F.obj X ⟶ F.obj Z} (adj : l ⊣ F.map p) (q : Z ⟶ Y)

/-- The pull-push along a correspondence takes the direct image along a point of its source to the
direct image along the point of its target. -/
def pointMap (t : W ⟶ Z) (x : W ⟶ X) (y : W ⟶ Y) (hx : t ≫ p = x) (hy : t ≫ q = y) :
    F.map x ≫ l ≫ F.map q ⟶ F.map y :=
  (F.mapComp' t p x hx).hom ▷ (l ≫ F.map q) ≫ (α_ _ _ _).hom ≫
    F.map t ◁ ((α_ _ _ _).inv ≫ adj.counit ▷ F.map q ≫ (λ_ _).hom) ≫ (F.mapComp' t q y hy).inv

/-- The pull-push at a point that factors through another one. -/
theorem pointMap_comp (s : V ⟶ W) (t : W ⟶ Z) (st : V ⟶ Z) (x : W ⟶ X) (y : W ⟶ Y) (x' : V ⟶ X)
    (y' : V ⟶ Y) (hst : s ≫ t = st) (hx : t ≫ p = x) (hy : t ≫ q = y) (hx' : s ≫ x = x')
    (hy' : s ≫ y = y') :
    pointMap F adj q st x' y' (by rw [← hst, Strict.assoc, hx, hx'])
        (by rw [← hst, Strict.assoc, hy, hy']) =
      (F.mapComp' s x x' hx').hom ▷ (l ≫ F.map q) ≫ (α_ _ _ _).hom ≫
        F.map s ◁ pointMap F adj q t x y hx hy ≫ (F.mapComp' s y y' hy').inv := by
  have h₁ := F.mapComp'₀₂₃_hom s t p st x x' hst hx (by rw [← hst, Strict.assoc, hx, hx'])
  have h₂ := F.mapComp'₀₂₃_inv s t q st y y' hst hy (by rw [← hst, Strict.assoc, hy, hy'])
  simp only [pointMap, h₁, h₂]
  generalize (α_ (F.map p) l (F.map q)).inv ≫ adj.counit ▷ F.map q ≫ (λ_ _).hom = κ
  calc
    _ = (F.mapComp' s x x' hx').hom ▷ (l ≫ F.map q) ⊗≫
        F.map s ◁ (F.mapComp' t p x hx).hom ▷ (l ≫ F.map q) ⊗≫
        ((F.mapComp' s t st hst).inv ▷ (F.map p ≫ l ≫ F.map q) ≫ F.map st ◁ κ) ⊗≫
        (F.mapComp' s t st hst).hom ▷ F.map q ⊗≫ F.map s ◁ (F.mapComp' t q y hy).inv ⊗≫
          (F.mapComp' s y y' hy').inv := by bicategory
    _ = (F.mapComp' s x x' hx').hom ▷ (l ≫ F.map q) ⊗≫
        F.map s ◁ (F.mapComp' t p x hx).hom ▷ (l ≫ F.map q) ⊗≫ F.map s ◁ F.map t ◁ κ ⊗≫
        ((F.mapComp' s t st hst).inv ≫ (F.mapComp' s t st hst).hom) ▷ F.map q ⊗≫
          F.map s ◁ (F.mapComp' t q y hy).inv ⊗≫ (F.mapComp' s y y' hy').inv := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]; bicategory

/-- The value of the pull-push at the universal point of a correspondence. -/
theorem pointMap_id : pointMap F adj q (𝟙 Z) p q (Strict.id_comp p) (Strict.id_comp q) =
    (α_ _ _ _).inv ≫ adj.counit ▷ F.map q ≫ (λ_ _).hom := by
  simp only [pointMap, F.mapComp'_id_comp_hom, F.mapComp'_id_comp_inv]
  generalize (α_ (F.map p) l (F.map q)).inv ≫ adj.counit ▷ F.map q ≫ (λ_ _).hom = κ
  calc
    _ = 𝟙 _ ⊗≫ ((F.mapId Z).inv ▷ (F.map p ≫ l ≫ F.map q) ≫ F.map (𝟙 Z) ◁ κ) ⊗≫
        (F.mapId Z).hom ▷ F.map q ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ 𝟙 _ ◁ κ ⊗≫ ((F.mapId Z).inv ≫ (F.mapId Z).hom) ▷ F.map q ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A map to the pull-push is determined by what it does at the universal point. -/
theorem hom_ext_point {G : F.obj X ⟶ F.obj Y} {γ γ' : G ⟶ l ≫ F.map q}
    (h : F.map p ◁ γ ≫ pointMap F adj q (𝟙 Z) p q (Strict.id_comp p) (Strict.id_comp q) =
      F.map p ◁ γ' ≫ pointMap F adj q (𝟙 Z) p q (Strict.id_comp p) (Strict.id_comp q)) :
    γ = γ' := by
  rw [pointMap_id] at h
  exact adj.homEquiv₁.injective (by simpa only [Adjunction.homEquiv₁_apply] using h)

end Point

section Comp

variable {W X Y V Z₁ Z₂ Z₁₂ : K} {p₁ : Z₁ ⟶ X} {q₁ : Z₁ ⟶ Y} {p₂ : Z₂ ⟶ Y} {q₂ : Z₂ ⟶ V}
  {p₁₂ : Z₁₂ ⟶ X} {q₁₂ : Z₁₂ ⟶ V} {l₁ : F.obj X ⟶ F.obj Z₁} {l₂ : F.obj Y ⟶ F.obj Z₂}
  {l₁₂ : F.obj X ⟶ F.obj Z₁₂} (adj₁ : l₁ ⊣ F.map p₁) (adj₂ : l₂ ⊣ F.map p₂)
  (adj₁₂ : l₁₂ ⊣ F.map p₁₂) {u : Z₁₂ ⟶ Z₁} {v : Z₁₂ ⟶ Z₂} (hp : u ≫ p₁ = p₁₂)
  (hm : u ≫ q₁ = v ≫ p₂) (hq : v ≫ q₂ = q₁₂)

/-- The comparison of two pull-pushes in succession with the pull-push along a correspondence that
maps to both. -/
def compMap : (l₁ ≫ F.map q₁) ≫ l₂ ≫ F.map q₂ ⟶ l₁₂ ≫ F.map q₁₂ :=
  adj₁₂.homEquiv₁.symm ((α_ _ _ _).inv ≫
    pointMap F adj₁ q₁ u p₁₂ (u ≫ q₁) hp rfl ▷ (l₂ ≫ F.map q₂) ≫
      pointMap F adj₂ q₂ v (u ≫ q₁) q₁₂ hm.symm hq)

/-- The comparison of two pull-pushes, at the universal point of the correspondence. -/
theorem compMap_pointMap_id :
    F.map p₁₂ ◁ compMap F adj₁ adj₂ adj₁₂ hp hm hq ≫
        pointMap F adj₁₂ q₁₂ (𝟙 Z₁₂) p₁₂ q₁₂ (Strict.id_comp _) (Strict.id_comp _) =
      (α_ _ _ _).inv ≫ pointMap F adj₁ q₁ u p₁₂ (u ≫ q₁) hp rfl ▷ (l₂ ≫ F.map q₂) ≫
        pointMap F adj₂ q₂ v (u ≫ q₁) q₁₂ hm.symm hq := by
  rw [pointMap_id, ← Adjunction.homEquiv₁_apply]
  exact Equiv.apply_symm_apply _ _

/-- The comparison of two pull-pushes, at a point of the correspondence: the pull-pushes act one
after the other. -/
theorem compMap_pointMap (t : W ⟶ Z₁₂) (tu : W ⟶ Z₁) (tv : W ⟶ Z₂) (x : W ⟶ X) (m : W ⟶ Y)
    (y : W ⟶ V) (hu : t ≫ u = tu) (hv : t ≫ v = tv) (hx : tu ≫ p₁ = x) (hm₁ : tu ≫ q₁ = m)
    (hm₂ : tv ≫ p₂ = m) (hy : tv ≫ q₂ = y) :
    F.map x ◁ compMap F adj₁ adj₂ adj₁₂ hp hm hq ≫
        pointMap F adj₁₂ q₁₂ t x y (by rw [← hp, ← Strict.assoc, hu, hx])
          (by rw [← hq, ← Strict.assoc, hv, hy]) =
      (α_ _ _ _).inv ≫ pointMap F adj₁ q₁ tu x m hx hm₁ ▷ (l₂ ≫ F.map q₂) ≫
        pointMap F adj₂ q₂ tv m y hm₂ hy := by
  have h₁₂ := pointMap_comp F adj₁₂ q₁₂ t (𝟙 Z₁₂) t p₁₂ q₁₂ x y (Strict.comp_id t)
    (Strict.id_comp _) (Strict.id_comp _) (by rw [← hp, ← Strict.assoc, hu, hx])
    (by rw [← hq, ← Strict.assoc, hv, hy])
  have h₁ := pointMap_comp F adj₁ q₁ t u tu p₁₂ (u ≫ q₁) x m hu hp rfl
    (by rw [← hp, ← Strict.assoc, hu, hx]) (by rw [← Strict.assoc, hu, hm₁])
  have h₂ := pointMap_comp F adj₂ q₂ t v tv (u ≫ q₁) q₁₂ m y hv hm.symm hq
    (by rw [← Strict.assoc, hu, hm₁]) (by rw [← hq, ← Strict.assoc, hv, hy])
  have h := compMap_pointMap_id F adj₁ adj₂ adj₁₂ hp hm hq
  rw [h₁₂, h₁, h₂]
  generalize pointMap F adj₁ q₁ u p₁₂ (u ≫ q₁) hp rfl = a at *
  generalize pointMap F adj₂ q₂ v (u ≫ q₁) q₁₂ hm.symm hq = b at *
  generalize pointMap F adj₁₂ q₁₂ (𝟙 Z₁₂) p₁₂ q₁₂ (Strict.id_comp _) (Strict.id_comp _) = c at *
  generalize compMap F adj₁ adj₂ adj₁₂ hp hm hq = k at *
  generalize F.mapComp' t p₁₂ x _ = e
  generalize F.mapComp' t (u ≫ q₁) m _ = n
  generalize F.mapComp' t q₁₂ y _ = r
  calc
    _ = 𝟙 _ ⊗≫ (F.map x ◁ k ≫ e.hom ▷ (l₁₂ ≫ F.map q₁₂)) ⊗≫ F.map t ◁ c ≫ r.inv := by
      bicategory
    _ = 𝟙 _ ⊗≫ e.hom ▷ ((l₁ ≫ F.map q₁) ≫ l₂ ≫ F.map q₂) ⊗≫
        F.map t ◁ (F.map p₁₂ ◁ k ≫ c) ≫ r.inv := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ e.hom ▷ ((l₁ ≫ F.map q₁) ≫ l₂ ≫ F.map q₂) ⊗≫
        F.map t ◁ a ▷ (l₂ ≫ F.map q₂) ⊗≫ (n.inv ≫ n.hom) ▷ (l₂ ≫ F.map q₂) ⊗≫ F.map t ◁ b ≫
          r.inv := by
      rw [h, Iso.inv_hom_id]; bicategory
    _ = _ := by bicategory

end Comp

section Assoc

variable {X Y V U Z₁ Z₂ Z₃ Z₁₂ Z₂₃ Z : K} {p₁ : Z₁ ⟶ X} {q₁ : Z₁ ⟶ Y} {p₂ : Z₂ ⟶ Y} {q₂ : Z₂ ⟶ V}
  {p₃ : Z₃ ⟶ V} {q₃ : Z₃ ⟶ U} {p₁₂ : Z₁₂ ⟶ X} {q₁₂ : Z₁₂ ⟶ V} {p₂₃ : Z₂₃ ⟶ Y} {q₂₃ : Z₂₃ ⟶ U}
  {p : Z ⟶ X} {q : Z ⟶ U} {l₁ : F.obj X ⟶ F.obj Z₁} {l₂ : F.obj Y ⟶ F.obj Z₂}
  {l₃ : F.obj V ⟶ F.obj Z₃} {l₁₂ : F.obj X ⟶ F.obj Z₁₂} {l₂₃ : F.obj Y ⟶ F.obj Z₂₃}
  {l : F.obj X ⟶ F.obj Z} (adj₁ : l₁ ⊣ F.map p₁) (adj₂ : l₂ ⊣ F.map p₂) (adj₃ : l₃ ⊣ F.map p₃)
  (adj₁₂ : l₁₂ ⊣ F.map p₁₂) (adj₂₃ : l₂₃ ⊣ F.map p₂₃) (adj : l ⊣ F.map p)
  {u₁₂ : Z₁₂ ⟶ Z₁} {v₁₂ : Z₁₂ ⟶ Z₂} {u₂₃ : Z₂₃ ⟶ Z₂} {v₂₃ : Z₂₃ ⟶ Z₃} {a : Z ⟶ Z₁₂} {b : Z ⟶ Z₃}
  {c : Z ⟶ Z₁} {d : Z ⟶ Z₂₃}

/-- Three pull-pushes in succession are compared with the pull-push along the composite
correspondence independently of the bracketing. -/
theorem compMap_assoc (hp₁₂ : u₁₂ ≫ p₁ = p₁₂) (hm₁₂ : u₁₂ ≫ q₁ = v₁₂ ≫ p₂) (hq₁₂ : v₁₂ ≫ q₂ = q₁₂)
    (hp₂₃ : u₂₃ ≫ p₂ = p₂₃) (hm₂₃ : u₂₃ ≫ q₂ = v₂₃ ≫ p₃) (hq₂₃ : v₂₃ ≫ q₃ = q₂₃)
    (hp : a ≫ p₁₂ = p) (hm : a ≫ q₁₂ = b ≫ p₃) (hq : b ≫ q₃ = q) (hp' : c ≫ p₁ = p)
    (hm' : c ≫ q₁ = d ≫ p₂₃) (hq' : d ≫ q₂₃ = q) (h₁ : a ≫ u₁₂ = c) (h₂ : a ≫ v₁₂ = d ≫ u₂₃)
    (h₃ : d ≫ v₂₃ = b) :
    compMap F adj₁ adj₂ adj₁₂ hp₁₂ hm₁₂ hq₁₂ ▷ (l₃ ≫ F.map q₃) ≫
        compMap F adj₁₂ adj₃ adj hp hm hq =
      (α_ _ _ _).hom ≫ (l₁ ≫ F.map q₁) ◁ compMap F adj₂ adj₃ adj₂₃ hp₂₃ hm₂₃ hq₂₃ ≫
        compMap F adj₁ adj₂₃ adj hp' hm' hq' := by
  apply hom_ext_point F adj q
  have e₁ := compMap_pointMap_id F adj₁₂ adj₃ adj hp hm hq
  have e₂ := compMap_pointMap F adj₁ adj₂ adj₁₂ hp₁₂ hm₁₂ hq₁₂ a c (a ≫ v₁₂) p (c ≫ q₁) (a ≫ q₁₂)
    h₁ rfl hp' rfl (by rw [← h₁, Strict.assoc, Strict.assoc, hm₁₂]) (by rw [Strict.assoc, hq₁₂])
  have e₃ := compMap_pointMap_id F adj₁ adj₂₃ adj hp' hm' hq'
  have e₄ := compMap_pointMap F adj₂ adj₃ adj₂₃ hp₂₃ hm₂₃ hq₂₃ d (a ≫ v₁₂) b (c ≫ q₁) (a ≫ q₁₂) q
    h₂.symm h₃ (by rw [← h₁, Strict.assoc, Strict.assoc, hm₁₂]) (by rw [Strict.assoc, hq₁₂])
    hm.symm hq
  have e₁' := congrArg (F.map p ◁ compMap F adj₁ adj₂ adj₁₂ hp₁₂ hm₁₂ hq₁₂ ▷ (l₃ ≫ F.map q₃) ≫ ·) e₁
  have e₃' := congrArg
    (F.map p ◁ (l₁ ≫ F.map q₁) ◁ compMap F adj₂ adj₃ adj₂₃ hp₂₃ hm₂₃ hq₂₃ ≫ ·) e₃
  generalize pointMap F adj q (𝟙 Z) p q (Strict.id_comp p) (Strict.id_comp q) = k at *
  generalize compMap F adj₁₂ adj₃ adj hp hm hq = g at *
  generalize compMap F adj₁ adj₂₃ adj hp' hm' hq' = g' at *
  generalize compMap F adj₁ adj₂ adj₁₂ hp₁₂ hm₁₂ hq₁₂ = g₁₂ at *
  generalize compMap F adj₂ adj₃ adj₂₃ hp₂₃ hm₂₃ hq₂₃ = g₂₃ at *
  generalize pointMap F adj₁₂ q₁₂ a p (a ≫ q₁₂) _ _ = m₁ at *
  generalize pointMap F adj₁ q₁ c p (c ≫ q₁) _ _ = m₂ at *
  generalize pointMap F adj₂₃ q₂₃ d (c ≫ q₁) q _ _ = m₃ at *
  generalize pointMap F adj₂ q₂ (a ≫ v₁₂) (c ≫ q₁) (a ≫ q₁₂) _ _ = m₄ at *
  generalize pointMap F adj₃ q₃ b (a ≫ q₁₂) q _ _ = m₅ at *
  calc
    _ = F.map p ◁ g₁₂ ▷ (l₃ ≫ F.map q₃) ≫ F.map p ◁ g ≫ k := by bicategory
    _ = 𝟙 _ ⊗≫ (F.map p ◁ g₁₂ ≫ m₁) ▷ (l₃ ≫ F.map q₃) ⊗≫ m₅ := by rw [e₁']; bicategory
    _ = 𝟙 _ ⊗≫ m₂ ▷ ((l₂ ≫ F.map q₂) ≫ l₃ ≫ F.map q₃) ⊗≫ m₄ ▷ (l₃ ≫ F.map q₃) ≫ m₅ := by
      rw [e₂]; bicategory
    _ = 𝟙 _ ⊗≫ (m₂ ▷ ((l₂ ≫ F.map q₂) ≫ l₃ ≫ F.map q₃) ≫ F.map (c ≫ q₁) ◁ g₂₃) ≫ m₃ := by
      rw [Category.assoc, e₄]; bicategory
    _ = F.map p ◁ (α_ _ _ _).hom ≫ F.map p ◁ (l₁ ≫ F.map q₁) ◁ g₂₃ ≫ F.map p ◁ g' ≫ k := by
      rw [e₃', ← whisker_exchange]; bicategory
    _ = _ := by bicategory

end Assoc

section Unit

variable {W X Y Z₀ Z : K} {p₀ q₀ : Z₀ ⟶ X} {l₀ : F.obj X ⟶ F.obj Z₀} (adj₀ : l₀ ⊣ F.map p₀)
  (h₀ : p₀ = q₀)

/-- The comparison of the identity with the pull-push along a correspondence with equal legs. -/
def unitMap : 𝟙 (F.obj X) ⟶ l₀ ≫ F.map q₀ :=
  adj₀.homEquiv₁.symm ((ρ_ _).hom ≫ F.map₂ (eqToHom h₀))

omit [Strict K] in
/-- The comparison of the identity with a pull-push, at a point of the correspondence. -/
theorem unitMap_pointMap (t : W ⟶ Z₀) (x : W ⟶ X) (hx : t ≫ p₀ = x) :
    F.map x ◁ unitMap F adj₀ h₀ ≫ pointMap F adj₀ q₀ t x x hx (h₀ ▸ hx) = (ρ_ _).hom := by
  subst h₀ hx
  have h : F.map p₀ ◁ unitMap F adj₀ rfl ≫
      ((α_ _ _ _).inv ≫ adj₀.counit ▷ F.map p₀ ≫ (λ_ _).hom) = (ρ_ _).hom := by
    rw [← Adjunction.homEquiv₁_apply]
    refine (Equiv.apply_symm_apply _ _).trans ?_
    simp
  simp only [pointMap]
  generalize (α_ (F.map p₀) l₀ (F.map p₀)).inv ≫ adj₀.counit ▷ F.map p₀ ≫ (λ_ _).hom = c at *
  generalize unitMap F adj₀ rfl = k at *
  generalize F.mapComp' t p₀ (t ≫ p₀) _ = e
  calc
    _ = (F.map (t ≫ p₀) ◁ k ≫ e.hom ▷ (l₀ ≫ F.map p₀)) ⊗≫ F.map t ◁ c ≫ e.inv := by
      bicategory
    _ = e.hom ▷ 𝟙 _ ⊗≫ F.map t ◁ (F.map p₀ ◁ k ≫ c) ≫ e.inv := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (e.hom ≫ e.inv) ⊗≫ 𝟙 _ := by
      rw [h]; bicategory
    _ = _ := by
      rw [Iso.hom_inv_id]; bicategory

/-- The pull-push along a correspondence with equal invertible legs is the identity. -/
theorem isIso_unitMap {e : X ⟶ Z₀} (he : e ≫ p₀ = 𝟙 X) (he' : p₀ ≫ e = 𝟙 Z₀) :
    IsIso (unitMap F adj₀ h₀) := by
  subst h₀
  have e₁ := unitMap_pointMap F adj₀ rfl e (𝟙 X) he
  have e₂ := unitMap_pointMap F adj₀ rfl (𝟙 Z₀) p₀ (Strict.id_comp p₀)
  have e₃ := pointMap_comp F adj₀ p₀ p₀ e (𝟙 Z₀) (𝟙 X) (𝟙 X) p₀ p₀ he' he he (Strict.comp_id p₀)
    (Strict.comp_id p₀)
  rw [F.mapComp'_comp_id_hom, F.mapComp'_comp_id_inv] at e₃
  refine ⟨(λ_ _).inv ≫ (F.mapId X).inv ▷ _ ≫ pointMap F adj₀ p₀ e (𝟙 X) (𝟙 X) he he ≫
    (F.mapId X).hom, ?_, hom_ext_point F adj₀ p₀ ?_⟩
  · generalize pointMap F adj₀ p₀ e (𝟙 X) (𝟙 X) he he = m at *
    generalize unitMap F adj₀ rfl = n at *
    calc
      _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ n ≫ (F.mapId X).inv ▷ (l₀ ≫ F.map p₀)) ≫ m ≫ (F.mapId X).hom := by
        bicategory
      _ = 𝟙 _ ⊗≫ (F.mapId X).inv ▷ 𝟙 _ ⊗≫ (F.map (𝟙 X) ◁ n ≫ m) ≫ (F.mapId X).hom := by
        rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ ((F.mapId X).inv ≫ (F.mapId X).hom) ⊗≫ 𝟙 _ := by rw [e₁]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  · generalize pointMap F adj₀ p₀ e (𝟙 X) (𝟙 X) he he = m at *
    generalize pointMap F adj₀ p₀ (𝟙 Z₀) p₀ p₀ _ _ = k at *
    generalize unitMap F adj₀ rfl = n at *
    calc
      _ = F.map p₀ ◁ ((λ_ _).inv ≫ (F.mapId X).inv ▷ _ ≫ m ≫ (F.mapId X).hom) ≫
          (F.map p₀ ◁ n ≫ k) := by bicategory
      _ = k := by rw [e₂, e₃]; bicategory
      _ = _ := by bicategory

variable {p : Z ⟶ X} {q : Z ⟶ Y} {l : F.obj X ⟶ F.obj Z} (adj : l ⊣ F.map p)

/-- The identity followed by a pull-push is the pull-push. -/
theorem unitMap_whiskerRight_compMap {u : Z ⟶ Z₀} (hp : u ≫ p₀ = p) (hm : u ≫ q₀ = 𝟙 Z ≫ p) :
    unitMap F adj₀ h₀ ▷ (l ≫ F.map q) ≫
      compMap F adj₀ adj adj hp hm (Strict.id_comp q) = (λ_ _).hom := by
  subst h₀ hp
  apply hom_ext_point F adj q
  have e₁ := congrArg (F.map (u ≫ p₀) ◁ unitMap F adj₀ rfl ▷ (l ≫ F.map q) ≫ ·)
    (compMap_pointMap_id F adj₀ adj adj rfl hm (Strict.id_comp q))
  have e₂ := unitMap_pointMap F adj₀ rfl u (u ≫ p₀) rfl
  generalize compMap F adj₀ adj adj rfl hm (Strict.id_comp q) = g at *
  generalize pointMap F adj q (𝟙 Z) (u ≫ p₀) q _ _ = k at *
  generalize pointMap F adj₀ p₀ u (u ≫ p₀) (u ≫ p₀) _ _ = m at *
  generalize unitMap F adj₀ rfl = n at *
  calc
    _ = F.map (u ≫ p₀) ◁ n ▷ (l ≫ F.map q) ≫ F.map (u ≫ p₀) ◁ g ≫ k := by bicategory
    _ = 𝟙 _ ⊗≫ (F.map (u ≫ p₀) ◁ n ≫ m) ▷ (l ≫ F.map q) ≫ k := by rw [e₁]; bicategory
    _ = _ := by rw [e₂]; bicategory

/-- A pull-push followed by the identity is the pull-push. -/
theorem whiskerLeft_unitMap_compMap {Z' : K} {p₁ q₁ : Z' ⟶ Y} {l₁ : F.obj Y ⟶ F.obj Z'}
    (adj₁ : l₁ ⊣ F.map p₁) (h₁ : p₁ = q₁) {v : Z ⟶ Z'} (hm : 𝟙 Z ≫ q = v ≫ p₁) (hq : v ≫ q₁ = q) :
    (l ≫ F.map q) ◁ unitMap F adj₁ h₁ ≫
      compMap F adj adj₁ adj (Strict.id_comp p) hm hq = (ρ_ _).hom := by
  subst h₁ hq
  apply hom_ext_point F adj (v ≫ p₁)
  have e₁ := congrArg (F.map p ◁ (l ≫ F.map (v ≫ p₁)) ◁ unitMap F adj₁ rfl ≫ ·)
    (compMap_pointMap F adj adj₁ adj (Strict.id_comp p) hm rfl (𝟙 Z) (𝟙 Z) v p (v ≫ p₁) (v ≫ p₁)
      (Strict.id_comp _) (Strict.id_comp _) (Strict.id_comp _) (Strict.id_comp _) rfl rfl)
  have e₂ := unitMap_pointMap F adj₁ rfl v (v ≫ p₁) rfl
  generalize compMap F adj adj₁ adj (Strict.id_comp p) hm rfl = g at *
  generalize pointMap F adj (v ≫ p₁) (𝟙 Z) p (v ≫ p₁) _ _ = k at *
  generalize pointMap F adj₁ p₁ v (v ≫ p₁) (v ≫ p₁) _ _ = m at *
  generalize unitMap F adj₁ rfl = n at *
  calc
    _ = F.map p ◁ (l ≫ F.map (v ≫ p₁)) ◁ n ≫ F.map p ◁ g ≫ k := by bicategory
    _ = 𝟙 _ ⊗≫ ((F.map p ≫ l ≫ F.map (v ≫ p₁)) ◁ n ≫ k ▷ (l₁ ≫ F.map p₁)) ≫ m := by
      rw [e₁]; bicategory
    _ = 𝟙 _ ⊗≫ k ▷ 𝟙 _ ⊗≫ F.map (v ≫ p₁) ◁ n ≫ m := by rw [whisker_exchange]; bicategory
    _ = _ := by rw [e₂]; bicategory

end Unit

/-- The conjugate of a map of right adjoints, followed by the counit. -/
theorem whiskerLeft_conjugateEquiv_symm_counit {c d : B} {l₁ l₂ : c ⟶ d} {r₁ r₂ : d ⟶ c}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (φ : r₁ ⟶ r₂) :
    r₁ ◁ (conjugateEquiv adj₁ adj₂).symm φ ≫ adj₁.counit = φ ▷ l₂ ≫ adj₂.counit := by
  rw [conjugateEquiv_symm_apply']
  calc
    _ = 𝟙 _ ⊗≫ r₁ ◁ adj₁.unit ▷ l₂ ⊗≫
        ((r₁ ≫ l₁) ◁ (φ ▷ l₂ ≫ adj₂.counit) ≫ adj₁.counit ▷ 𝟙 _) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ rightZigzag adj₁.unit adj₁.counit ▷ l₂ ⊗≫ φ ▷ l₂ ≫ adj₂.counit := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [adj₁.right_triangle]; bicategory

/-- The mate of a square of right adjoints, followed by the counit. -/
theorem homEquiv₁_mateEquiv_symm {c d e f : B} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c}
    {l₂ : e ⟶ f} {r₂ : f ⟶ e} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (β : r₁ ≫ g ⟶ h ≫ r₂) :
    adj₁.homEquiv₁ ((mateEquiv adj₁ adj₂).symm β) =
      (α_ _ _ _).inv ≫ adj₂.homEquiv₂.symm β := by
  rw [mateEquiv_symm_apply', Adjunction.homEquiv₁_apply, Adjunction.homEquiv₂_symm_apply]
  calc
    _ = 𝟙 _ ⊗≫ r₁ ◁ adj₁.unit ▷ g ▷ l₂ ⊗≫
        ((r₁ ≫ l₁) ◁ (β ▷ l₂ ⊗≫ h ◁ adj₂.counit) ≫ adj₁.counit ▷ (h ≫ 𝟙 _)) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ rightZigzag adj₁.unit adj₁.counit ▷ g ▷ l₂ ⊗≫ β ▷ l₂ ⊗≫ h ◁ adj₂.counit ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [adj₁.right_triangle]; bicategory

section BaseChange

variable {X Y V Z₁ Z₂ Z₁₂ : K} {p₁ : Z₁ ⟶ X} {q₁ : Z₁ ⟶ Y} {p₂ : Z₂ ⟶ Y} {q₂ : Z₂ ⟶ V}
  {p₁₂ : Z₁₂ ⟶ X} {q₁₂ : Z₁₂ ⟶ V} {l₁ : F.obj X ⟶ F.obj Z₁} {l₂ : F.obj Y ⟶ F.obj Z₂}
  {l₁₂ : F.obj X ⟶ F.obj Z₁₂} (adj₁ : l₁ ⊣ F.map p₁) (adj₂ : l₂ ⊣ F.map p₂)
  (adj₁₂ : l₁₂ ⊣ F.map p₁₂) {u : Z₁₂ ⟶ Z₁} {v : Z₁₂ ⟶ Z₂} (hp : u ≫ p₁ = p₁₂)
  (hm : u ≫ q₁ = v ≫ p₂) (hq : v ≫ q₂ = q₁₂) {lu : F.obj Z₁ ⟶ F.obj Z₁₂} (adju : lu ⊣ F.map u)

/-- The comparison of two pull-pushes in succession with the pull-push along their composite is made
of base change in the middle and of the compatibility of inverse and direct images with
composition. -/
theorem compMap_eq : compMap F adj₁ adj₂ adj₁₂ hp hm hq =
    (α_ _ _ _).hom ≫ l₁ ◁ ((α_ _ _ _).inv ≫
      (mateEquiv adju adj₂).symm (F.isoMapOfCommSq ⟨hm⟩).hom ▷ F.map q₂ ≫ (α_ _ _ _).hom) ≫
      (α_ _ _ _).inv ≫
        (conjugateEquiv adj₁₂ (adj₁.comp adju)).symm (F.mapComp' u p₁ p₁₂ hp).hom ▷
          (F.map v ≫ F.map q₂) ≫ l₁₂ ◁ (F.mapComp' v q₂ q₁₂ hq).inv := by
  apply adj₁₂.homEquiv₁.injective
  refine (Equiv.apply_symm_apply _ _).trans ?_
  rw [Adjunction.homEquiv₁_apply]
  have h₁ := whiskerLeft_conjugateEquiv_symm_counit adj₁₂ (adj₁.comp adju)
    (F.mapComp' u p₁ p₁₂ hp).hom
  have h₂ := homEquiv₁_mateEquiv_symm adju adj₂ (F.isoMapOfCommSq ⟨hm⟩).hom
  rw [Adjunction.homEquiv₁_apply, Adjunction.homEquiv₂_symm_apply] at h₂
  have h₃ : (F.isoMapOfCommSq ⟨hm⟩).hom =
      (F.mapComp' u q₁ (u ≫ q₁) rfl).inv ≫ (F.mapComp' v p₂ (u ≫ q₁) hm.symm).hom := by
    rw [F.isoMapOfCommSq_eq ⟨hm⟩ (u ≫ q₁) rfl]; rfl
  simp only [pointMap]
  generalize (conjugateEquiv adj₁₂ (adj₁.comp adju)).symm (F.mapComp' u p₁ p₁₂ hp).hom = c at *
  generalize (mateEquiv adju adj₂).symm (F.isoMapOfCommSq ⟨hm⟩).hom = b at *
  generalize F.isoMapOfCommSq ⟨hm⟩ = σ at *
  generalize F.mapComp' u p₁ p₁₂ hp = φ at *
  generalize F.mapComp' v q₂ q₁₂ hq = r at *
  generalize F.mapComp' u q₁ (u ≫ q₁) rfl = m at *
  generalize F.mapComp' v p₂ (u ≫ q₁) hm.symm = n at *
  symm
  calc
    _ = 𝟙 _ ⊗≫ F.map p₁₂ ◁ l₁ ◁ b ▷ F.map q₂ ⊗≫ (F.map p₁₂ ◁ c) ▷ (F.map v ≫ F.map q₂) ⊗≫
        ((F.map p₁₂ ≫ l₁₂) ◁ r.inv ≫ adj₁₂.counit ▷ F.map q₁₂) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ F.map p₁₂ ◁ l₁ ◁ b ▷ F.map q₂ ⊗≫ (F.map p₁₂ ◁ c ≫ adj₁₂.counit) ▷
        (F.map v ≫ F.map q₂) ⊗≫ r.inv := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ((F.map p₁₂ ≫ l₁) ◁ b ≫ φ.hom ▷ l₁ ▷ (lu ≫ F.map v)) ▷ F.map q₂ ⊗≫
        F.map u ◁ adj₁.counit ▷ lu ▷ (F.map v ≫ F.map q₂) ⊗≫
          adju.counit ▷ (F.map v ≫ F.map q₂) ⊗≫ r.inv := by
      rw [h₁]; dsimp only [Adjunction.comp, Adjunction.compCounit]; bicategory
    _ = 𝟙 _ ⊗≫ φ.hom ▷ l₁ ▷ (F.map q₁ ≫ l₂ ≫ F.map q₂) ⊗≫
        F.map u ◁ ((F.map p₁ ≫ l₁) ◁ b ≫ adj₁.counit ▷ (lu ≫ F.map v)) ▷ F.map q₂ ⊗≫
          adju.counit ▷ (F.map v ≫ F.map q₂) ⊗≫ r.inv := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ φ.hom ▷ l₁ ▷ (F.map q₁ ≫ l₂ ≫ F.map q₂) ⊗≫
        F.map u ◁ adj₁.counit ▷ (F.map q₁ ≫ l₂ ≫ F.map q₂) ⊗≫
          (F.map u ◁ b ≫ (α_ _ _ _).inv ≫ adju.counit ▷ F.map v ≫ (λ_ _).hom) ▷ F.map q₂ ⊗≫
            r.inv := by rw [whisker_exchange]; bicategory
    _ = _ := by rw [h₂, h₃]; bicategory

/-- If base change holds in the middle, two pull-pushes in succession are the pull-push along the
composite correspondence. -/
theorem isIso_compMap (h : IsIso ((mateEquiv adju adj₂).symm (F.isoMapOfCommSq ⟨hm⟩).hom)) :
    IsIso (compMap F adj₁ adj₂ adj₁₂ hp hm hq) := by
  rw [compMap_eq F adj₁ adj₂ adj₁₂ hp hm hq adju]
  infer_instance

end BaseChange

end ComplementaryLemmas.PullPush
