import Canon.Lemmas.CategoryTheory.Monoidal.PulledExterior

/-!
# Pullbacks of arrows between objects from one base

Let symmetric monoidal categories with pullback functors be given over the objects of a category.
An arrow from an exterior product whose second factor comes from a base `O`, to an object that comes
from `O`, pulls back to an arrow between objects that come from a base over `O`.

## Main definitions and results

* `CategoryTheory.TensorPullback.pullFrom`: the pullback.
* `CategoryTheory.TensorPullback.whiskerLeft_comp_pullFrom`,
  `CategoryTheory.TensorPullback.pullFrom_comp_map`: naturality.
* `CategoryTheory.TensorPullback.pullExterior_pullFrom`: pullbacks along compatible maps.
-/
universe v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory.TensorPullback

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  {U O A B V Y Z V₀ : S} {o : U ⟶ O} {t : V ⟶ A} {t₁ : V ⟶ B} {b : B ⟶ U} {m : V ⟶ U} {b₀ : B ⟶ O}
  {m₀ : V ⟶ O} {p : V₀ ⟶ Y} {p₁ : V₀ ⟶ Z} {z : Z ⟶ O} {v : V₀ ⟶ O} {q : V ⟶ V₀} {q₀ : A ⟶ Y}
  {q₁ : B ⟶ Z} {c : 𝒜 A} {c₀ : 𝒜 Y} {M₁ M₂ M₁' M₂' : 𝒜 O} {e₁ e₂ e₁' e₂' : 𝒜 U}
  (hq : q ≫ p = t ≫ q₀) (hq₁ : q ≫ p₁ = t₁ ≫ q₁) (hb : b ≫ o = b₀) (hz : q₁ ≫ z = b₀)
  (hv : q ≫ v = m₀) (hm : m ≫ o = m₀) (κ : c ⟶ (F.map q₀).obj c₀)

section Comp

variable {A B C D : S} {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ D} {fg : A ⟶ C} {gh : B ⟶ D} {fgh : A ⟶ D}
  (w₁ : f ≫ g = fg) (w₂ : g ≫ h = gh) (w₃ : f ≫ gh = fgh) (w₄ : fg ≫ h = fgh) (c : 𝒜 D)

@[reassoc]
theorem comp_inv_comp_map : (F.comp w₁).inv.app ((F.map h).obj c) ≫
    (F.map f).map ((F.comp w₂).hom.app c) ≫ (F.comp w₃).hom.app c = (F.comp w₄).hom.app c := by
  rw [F.comp_assoc w₁ w₂ w₃ w₄]
  exact (F.comp w₁).inv_hom_id_app_assoc _ _

@[reassoc]
theorem map_comp_inv_comp : (F.map f).map ((F.comp w₂).inv.app c) ≫
    (F.comp w₁).hom.app ((F.map h).obj c) =
      (F.comp w₃).hom.app c ≫ (F.comp w₄).inv.app c := by
  rw [← cancel_mono ((F.comp w₄).hom.app c), Category.assoc, Category.assoc,
    ← F.comp_assoc w₁ w₂ w₃ w₄, ← Functor.map_comp_assoc]
  exact ((congrArg (· ≫ _) ((congrArg (F.map f).map ((F.comp w₂).inv_hom_id_app c)).trans
    ((F.map f).map_id _))).trans (Category.id_comp _)).trans
      ((congrArg _ ((F.comp w₄).inv_hom_id_app c)).trans (Category.comp_id _)).symm

end Comp

/-- The pullback of an arrow between objects that come from one base `O`, as an arrow between
objects that come from a base over `O`. -/
def pullFrom (a₁ : e₁ ⟶ (F.map o).obj M₁) (a₂ : (F.map o).obj M₂ ⟶ e₂)
    (θ : (F.map p).obj c₀ ⊗ (F.map p₁).obj ((F.map z).obj M₁) ⟶ (F.map v).obj M₂) :
    (F.map t).obj c ⊗ (F.map t₁).obj ((F.map b).obj e₁) ⟶ (F.map m).obj e₂ :=
  pullExterior hq hq₁ κ ((F.map b).map a₁ ≫ (F.comp hb).hom.app M₁ ≫ (F.comp hz).inv.app M₁) θ
    ((F.comp hv).hom.app M₂ ≫ (F.comp hm).inv.app M₂ ≫ (F.map m).map a₂)

/-- Naturality in the source. -/
theorem whiskerLeft_comp_pullFrom {a₁ : e₁ ⟶ (F.map o).obj M₁} {a₁' : e₁' ⟶ (F.map o).obj M₁'}
    {y : e₁ ⟶ e₁'} {g : M₁ ⟶ M₁'} (h : y ≫ a₁' = a₁ ≫ (F.map o).map g)
    (a₂ : (F.map o).obj M₂ ⟶ e₂)
    (θ : (F.map p).obj c₀ ⊗ (F.map p₁).obj ((F.map z).obj M₁') ⟶ (F.map v).obj M₂) :
    _ ◁ (F.map t₁).map ((F.map b).map y) ≫ pullFrom hq hq₁ hb hz hv hm κ a₁' a₂ θ =
      pullFrom hq hq₁ hb hz hv hm κ a₁ a₂ (_ ◁ (F.map p₁).map ((F.map z).map g) ≫ θ) := by
  have n₁ := (F.comp hb).hom.naturality g
  have n₂ := (F.comp hz).inv.naturality g
  dsimp only [Functor.comp_map, Functor.comp_obj] at n₁ n₂
  rw [pullFrom, pullFrom, whiskerLeft_comp_pullExterior, pullExterior_whiskerLeft_comp,
    ← Functor.map_comp_assoc, h, Functor.map_comp, Category.assoc, Category.assoc, Category.assoc,
    reassoc_of% n₁, n₂]

/-- Naturality in the target. -/
theorem pullFrom_comp_map (a₁ : e₁ ⟶ (F.map o).obj M₁) {a₂ : (F.map o).obj M₂ ⟶ e₂}
    {a₂' : (F.map o).obj M₂' ⟶ e₂'} {y : e₂ ⟶ e₂'} {g : M₂ ⟶ M₂'}
    (h : a₂ ≫ y = (F.map o).map g ≫ a₂')
    (θ : (F.map p).obj c₀ ⊗ (F.map p₁).obj ((F.map z).obj M₁) ⟶ (F.map v).obj M₂) :
    pullFrom hq hq₁ hb hz hv hm κ a₁ a₂ θ ≫ (F.map m).map y =
      pullFrom hq hq₁ hb hz hv hm κ a₁ a₂' (θ ≫ (F.map v).map g) := by
  have n₁ := (F.comp hv).hom.naturality g
  have n₂ := (F.comp hm).inv.naturality g
  dsimp only [Functor.comp_map, Functor.comp_obj] at n₁ n₂
  simp only [pullFrom, pullExterior, Functor.map_comp, Category.assoc]
  rw [reassoc_of% n₁, reassoc_of% n₂, ← Functor.map_comp, ← Functor.map_comp, h]

section Edge

variable {A' B' V' Y' Z' V₀' : S} {t' : V' ⟶ A'} {t₁' : V' ⟶ B'} {b' : B' ⟶ U} {m' : V' ⟶ U}
  {b₀' : B' ⟶ O} {m₀' : V' ⟶ O} {p' : V₀' ⟶ Y'} {p₁' : V₀' ⟶ Z'} {z' : Z' ⟶ O} {v' : V₀' ⟶ O}
  {q' : V' ⟶ V₀'} {q₀' : A' ⟶ Y'} {q₁' : B' ⟶ Z'} {c' : 𝒜 A'} {c₀' : 𝒜 Y'}
  (hq' : q' ≫ p' = t' ≫ q₀') (hq₁' : q' ≫ p₁' = t₁' ≫ q₁') (hb' : b' ≫ o = b₀')
  (hz' : q₁' ≫ z' = b₀') (hv' : q' ≫ v' = m₀') (hm' : m' ≫ o = m₀') (κ' : c' ⟶ (F.map q₀').obj c₀')
  {r : A ⟶ A'} {r₁ : B ⟶ B'} {s : V ⟶ V'} {r₀ : Y ⟶ Y'} {r₀₁ : Z ⟶ Z'} {s₀ : V₀ ⟶ V₀'}
  (ht : s ≫ t' = t ≫ r) (ht₁ : s ≫ t₁' = t₁ ≫ r₁) (hr₁ : r₁ ≫ b' = b) (hs : s ≫ m' = m)
  (hp : s₀ ≫ p' = p ≫ r₀) (hp₁ : s₀ ≫ p₁' = p₁ ≫ r₀₁) (hr₀₁ : r₀₁ ≫ z' = z) (hs₀ : s₀ ≫ v' = v)
  {w : A ⟶ Y'} (hw : q₀ ≫ r₀ = w) (hw' : r ≫ q₀' = w) (hr : q₁ ≫ r₀₁ = r₁ ≫ q₁')
  (hqs : q ≫ s₀ = s ≫ q') {f : c ⟶ (F.map r).obj c'} {f₀ : c₀ ⟶ (F.map r₀).obj c₀'}
  (hf : f ≫ (F.map r).map κ' ≫ (F.comp hw').hom.app c₀' =
    κ ≫ (F.map q₀).map f₀ ≫ (F.comp hw).hom.app c₀')
  (a₁ : e₁ ⟶ (F.map o).obj M₁) (a₂ : (F.map o).obj M₂ ⟶ e₂)
  (θ : (F.map p').obj c₀' ⊗ (F.map p₁').obj ((F.map z').obj M₁) ⟶ (F.map v').obj M₂)

include hf hqs hr in
/-- **Pullbacks of arrows along compatible maps.** -/
theorem pullExterior_pullFrom :
    pullExterior ht ht₁ f ((F.comp hr₁).inv.app e₁)
        (pullFrom hq' hq₁' hb' hz' hv' hm' κ' a₁ a₂ θ) ((F.comp hs).hom.app e₂) =
      pullFrom hq hq₁ hb hz hv hm κ a₁ a₂ (pullExterior hp hp₁ f₀ ((F.comp hr₀₁).inv.app M₁) θ
        ((F.comp hs₀).hom.app M₂)) := by
  have h₁ : (s ≫ q') ≫ p' = t ≫ w := by
    rw [Category.assoc, hq', ← Category.assoc, ht, Category.assoc, hw']
  have h₂ : (s ≫ q') ≫ p₁' = t₁ ≫ r₁ ≫ q₁' := by
    rw [Category.assoc, hq₁', ← Category.assoc, ht₁, Category.assoc]
  rw [pullFrom, pullFrom, pullExterior_comp ht ht₁ f _ _ rfl hw' rfl hq' hq₁' h₁ h₂,
    pullExterior_comp hq hq₁ κ _ _ hqs hw hr hp hp₁ h₁ h₂, hf]
  have h₃ : (r₁ ≫ q₁') ≫ z' = b₀ := by rw [Category.assoc, hz', ← hb', ← Category.assoc, hr₁, hb]
  have h₄ : r₁ ≫ b₀' = b₀ := by rw [← hb', ← Category.assoc, hr₁, hb]
  have h₅ : (s ≫ q') ≫ v' = m₀ := by rw [Category.assoc, hv', ← hm', ← Category.assoc, hs, hm]
  have h₆ : s ≫ m₀' = m₀ := by rw [← hm', ← Category.assoc, hs, hm]
  have n₁ := (F.comp hr₁).inv.naturality a₁
  have n₂ := (F.comp hs).hom.naturality a₂
  dsimp only [Functor.comp_map, Functor.comp_obj] at n₁ n₂
  congr 1
  · rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc, map_comp_inv_comp rfl hz' h₄ h₃, map_comp_inv_comp hr hr₀₁ hz h₃,
      ← reassoc_of% n₁, comp_inv_comp_map_assoc hr₁ hb' h₄ hb, Iso.inv_hom_id_app_assoc]
  · rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, n₂,
      map_comp_inv_comp_assoc hs hm' h₆ hm, comp_inv_comp_map_assoc rfl hv' h₆ h₅,
      comp_inv_comp_map_assoc hqs hs₀ hv h₅]

end Edge

end CategoryTheory.TensorPullback

end
