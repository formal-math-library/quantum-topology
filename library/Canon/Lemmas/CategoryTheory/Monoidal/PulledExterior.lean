import Canon.Lemmas.CategoryTheory.Monoidal.ActedArrow
import Canon.Lemmas.CategoryTheory.Monoidal.PlacedMaps
import Canon.Lemmas.CategoryTheory.Monoidal.StrictPullback

/-!
# Pullbacks of arrows from exterior products

Let symmetric monoidal categories with pullback functors be given over the objects of a category.
An arrow from the exterior product of an object over `A'` and one over `B'` pulls back along maps
`A ⟶ A'` and `B ⟶ B'`.  Pullbacks may be composed, and they are couniversal if the images of the
arrow in the square of the second factor are.

## Main definitions and results

* `CategoryTheory.TensorPullback.pullExterior`: the pullback of an arrow.
* `CategoryTheory.TensorPullback.pullExterior_comp`: composites.
* `CategoryTheory.TensorPullback.whiskerLeft_comp_pullExterior`,
  `CategoryTheory.TensorPullback.pullExterior_whiskerLeft_comp`: naturality in the second factor.
* `CategoryTheory.TensorPullback.bijective_pullExterior`: couniversal arrows, with
  `CategoryTheory.TensorPullback.IsStrict.bijective_pullExterior` for strict pullbacks.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

/-- The factors of a tensor product may be exchanged in a couniversal arrow. -/
theorem bijective_whiskerRight_braiding {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory D] [BraidedCategory D] {F : C ⥤ D} {x y : C} {c z : D}
    {θ : c ⊗ F.obj y ⟶ z} (H : Function.Bijective fun f : x ⟶ y => c ◁ F.map f ≫ θ) :
    Function.Bijective fun f : x ⟶ y => F.map f ▷ c ≫ (β_ _ _).hom ≫ θ := by
  refine Eq.mp (congrArg Function.Bijective (funext fun f => ?_))
    ((β_ (F.obj x) c).symm.homFromEquiv.bijective.comp H)
  simp

namespace TensorPullback

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  {V V' V'' A A' A'' B B' B'' : S} {t : V ⟶ A} {t' : V' ⟶ A'} {t'' : V'' ⟶ A''} {s : V ⟶ V'}
  {s' : V' ⟶ V''} {s'' : V ⟶ V''} {r : A ⟶ A'} {r' : A' ⟶ A''} {r'' : A ⟶ A''} {a : 𝒜 A} {a' : 𝒜 A'}
  {a'' : 𝒜 A''}

section Square

variable (hs : s ≫ s' = s'') (hr : r ≫ r' = r'') (ht : s ≫ t' = t ≫ r) (ht' : s' ≫ t'' = t' ≫ r')
  (ht'' : s'' ≫ t'' = t ≫ r'') (f : a ⟶ (F.map r).obj a') (f' : a' ⟶ (F.map r').obj a'')

@[reassoc]
theorem squareArrow_comp_hom : squareArrow ht f ≫ (F.comp ht).hom.app a' =
    (F.map t).map f ≫ (F.comp rfl).hom.app a' := by
  simp [squareArrow]

/-- Pullbacks of arrows along squares may be composed. -/
theorem squareArrow_comp : squareArrow ht'' (f ≫ (F.map r).map f' ≫ (F.comp hr).hom.app a'') =
    squareArrow ht f ≫ (F.map s).map (squareArrow ht' f') ≫
      (F.comp hs).hom.app ((F.map t'').obj a'') := by
  have h₁ := F.comp_assoc (f := t) rfl hr rfl (by rw [Category.assoc, hr]) a''
  have h₂ := (F.comp (f := t) (g := r) rfl).hom.naturality f'
  dsimp only [Functor.comp_map, Functor.comp_obj] at h₁ h₂
  rw [← cancel_mono ((F.comp ht'').hom.app a''), squareArrow_comp_hom, Category.assoc,
    Category.assoc, map_squareArrow ht' f' ht hs ht'' (by rw [Category.assoc, hr]),
    squareArrow_comp_hom_assoc, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    h₁, reassoc_of% h₂]

theorem squareArrow_comp_map {a₁ : 𝒜 A'} (y : a' ⟶ a₁) : squareArrow ht (f ≫ (F.map r).map y) =
    squareArrow ht f ≫ (F.map s).map ((F.map t').map y) := by
  have h₁ := (F.comp (f := t) (g := r) rfl).hom.naturality y
  have h₂ := (F.comp ht).inv.naturality y
  dsimp only [Functor.comp_map, Functor.comp_obj] at h₁ h₂
  rw [squareArrow, squareArrow, Functor.map_comp, Category.assoc, Category.assoc, Category.assoc,
    reassoc_of% h₁, h₂]

end Square

variable {t₁ : V ⟶ B} {t₁' : V' ⟶ B'} {r₁ : B ⟶ B'} (ht : s ≫ t' = t ≫ r) (ht₁ : s ≫ t₁' = t₁ ≫ r₁)
  {b : 𝒜 B} {b' : 𝒜 B'} (f : a ⟶ (F.map r).obj a') (f₁ : b ⟶ (F.map r₁).obj b') {z : 𝒜 V}
  {z' : 𝒜 V'} (θ : (F.map t').obj a' ⊗ (F.map t₁').obj b' ⟶ z') (g : (F.map s).obj z' ⟶ z)

/-- The pullback of an arrow from an exterior product. -/
def pullExterior : (F.map t).obj a ⊗ (F.map t₁).obj b ⟶ z :=
  (squareArrow ht f ⊗ₘ squareArrow ht₁ f₁) ≫ μ (F.map s) _ _ ≫ (F.map s).map θ ≫ g

/-- **Pullbacks may be composed.** -/
theorem pullExterior_comp {t₁'' : V'' ⟶ B''} {r₁' : B' ⟶ B''} {r₁'' : B ⟶ B''} (hs : s ≫ s' = s'')
    (hr : r ≫ r' = r'') (hr₁ : r₁ ≫ r₁' = r₁'') (ht' : s' ≫ t'' = t' ≫ r')
    (ht₁' : s' ≫ t₁'' = t₁' ≫ r₁') (ht'' : s'' ≫ t'' = t ≫ r'') (ht₁'' : s'' ≫ t₁'' = t₁ ≫ r₁'')
    {b'' : 𝒜 B''} {z'' : 𝒜 V''} (f' : a' ⟶ (F.map r').obj a'') (f₁' : b' ⟶ (F.map r₁').obj b'')
    (θ : (F.map t'').obj a'' ⊗ (F.map t₁'').obj b'' ⟶ z'') (g' : (F.map s').obj z'' ⟶ z') :
    pullExterior ht ht₁ f f₁ (pullExterior ht' ht₁' f' f₁' θ g') g =
      pullExterior ht'' ht₁'' (f ≫ (F.map r).map f' ≫ (F.comp hr).hom.app a'')
        (f₁ ≫ (F.map r₁).map f₁' ≫ (F.comp hr₁).hom.app b'') θ
          ((F.comp hs).inv.app z'' ≫ (F.map s).map g' ≫ g) := by
  have h := NatTrans.IsMonoidal.tensor (τ := (F.comp hs).hom) ((F.map t'').obj a'')
    ((F.map t₁'').obj b'')
  have h' := (F.comp hs).inv.naturality θ
  dsimp only [Functor.comp_map, Functor.comp_obj] at h'
  rw [comp_μ, Category.assoc] at h
  rw [pullExterior, pullExterior, pullExterior, squareArrow_comp hs hr ht ht' ht'',
    squareArrow_comp hs hr₁ ht₁ ht₁' ht₁'', reassoc_of% h', ← tensorHom_comp_tensorHom_assoc,
    ← tensorHom_comp_tensorHom_assoc, ← reassoc_of% h, Iso.hom_inv_id_app_assoc, μ_natural_assoc]
  simp only [Functor.map_comp, Category.assoc]

/-- The pullback is natural in the second factor of the exterior product. -/
theorem whiskerLeft_comp_pullExterior {b₀ : 𝒜 B} (y : b₀ ⟶ b) :
    _ ◁ (F.map t₁).map y ≫ pullExterior ht ht₁ f f₁ θ g =
      pullExterior ht ht₁ f (y ≫ f₁) θ g := by
  have h : (F.map t₁).map y ≫ squareArrow ht₁ f₁ = squareArrow ht₁ (y ≫ f₁) := by
    simp only [squareArrow, Functor.map_comp, Category.assoc]
  rw [pullExterior, pullExterior, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    h]

/-- The pullback is natural in the second factor of the given exterior product. -/
theorem pullExterior_whiskerLeft_comp {b₀ : 𝒜 B'} (f₁ : b ⟶ (F.map r₁).obj b₀) (y : b₀ ⟶ b') :
    pullExterior ht ht₁ f f₁ (_ ◁ (F.map t₁').map y ≫ θ) g =
      pullExterior ht ht₁ f (f₁ ≫ (F.map r₁).map y) θ g := by
  rw [pullExterior, pullExterior, squareArrow_comp_map, Functor.map_comp, Category.assoc,
    ← μ_natural_right_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]

/-- **The pullback of a couniversal arrow** is couniversal if its image in the square of the second
factor is. -/
theorem bijective_pullExterior [IsIso f] [IsIso f₁] [IsIso g] {N : 𝒜 B}
    (H : Function.Bijective fun h : N ⟶ (F.map r₁).obj b' =>
      (F.map t₁).map h ▷ (F.map s).obj ((F.map t').obj a') ≫
        baseChangeArrow (F.comp ht₁ ≪≫ (F.comp rfl).symm) ((β_ _ _).hom ≫ θ)) :
    Function.Bijective fun h : N ⟶ b => _ ◁ (F.map t₁).map h ≫ pullExterior ht ht₁ f f₁ θ g := by
  have : IsIso (squareArrow ht f) := by
    unfold squareArrow
    infer_instance
  let i : (F.map t).obj a ⊗ (F.map t₁).obj N ≅
      (F.map t₁).obj N ⊗ (F.map s).obj ((F.map t').obj a') :=
    β_ _ _ ≪≫ whiskerLeftIso _ (asIso (squareArrow ht f))
  refine Eq.mp (congrArg Function.Bijective (funext fun h => ?_))
    ((i.homFromEquiv (Z := z)).symm.bijective.comp ((asIso g).homToEquiv.bijective.comp
      (H.comp (asIso f₁).homToEquiv.bijective)))
  have h₁ : (F.map t₁).map (h ≫ f₁) ≫ (F.comp ht₁ ≪≫ (F.comp rfl).symm).inv.app b' =
      squareArrow ht₁ (h ≫ f₁) := by
    simp [squareArrow]
  simp only [Function.comp_apply, Iso.homToEquiv_apply, Iso.homFromEquiv_symm_apply, i,
    Iso.trans_hom, whiskerLeftIso_hom, asIso_hom, baseChangeArrow, Category.assoc]
  rw [whiskerLeft_comp_pullExterior, pullExterior, ← comp_whiskerRight_assoc, h₁,
    Functor.map_comp, Category.assoc, Functor.LaxBraided.braided_assoc, ← tensorHom_def'_assoc]
  dsimp only [Functor.comp_obj]
  rw [BraidedCategory.braiding_naturality_assoc, SymmetricCategory.symmetry_assoc]

/-- **Pullbacks of couniversal arrows for strict pullback functors.** -/
theorem IsStrict.bijective_pullExterior (hF : F.IsStrict) [IsIso f] [IsIso f₁] [IsIso g] {N : 𝒜 B}
    (H : ∀ e : F.map t₁' ⋙ F.map s ≅ F.map r₁ ⋙ F.map t₁, (∀ A, ∃ h, e.hom.app A = eqToHom h) →
      Function.Bijective fun h : N ⟶ (F.map r₁).obj b' =>
        (F.map t₁).map h ▷ (F.map s).obj ((F.map t').obj a') ≫
          baseChangeArrow e ((β_ _ _).hom ≫ θ)) :
    Function.Bijective fun h : N ⟶ b => _ ◁ (F.map t₁).map h ≫ pullExterior ht ht₁ f f₁ θ g := by
  refine TensorPullback.bijective_pullExterior ht ht₁ f f₁ θ g (H _ fun c => ?_)
  obtain ⟨h, e⟩ := hF ht₁ c
  obtain ⟨h', e'⟩ := hF (rfl : t₁ ≫ r₁ = _) c
  have e'' : (F.comp (rfl : t₁ ≫ r₁ = _)).inv.app c = eqToHom h'.symm := by
    rw [← cancel_epi ((F.comp (rfl : t₁ ≫ r₁ = _)).hom.app c), Iso.hom_inv_id_app, e',
      eqToHom_trans, eqToHom_refl]
  exact ⟨_, (congrArg₂ (· ≫ ·) e e'').trans (eqToHom_trans h h'.symm)⟩

end TensorPullback

end CategoryTheory

end
