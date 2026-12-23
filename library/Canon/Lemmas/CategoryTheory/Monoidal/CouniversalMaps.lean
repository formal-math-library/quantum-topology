import Canon.Lemmas.CategoryTheory.Monoidal.CouniversalArrows

/-!
# Maps of couniversal arrows

Couniversal arrows from the exterior products of an object `c` with the values of a functor pull
back along maps of spans.  A map of `c` with a map of the values that is compatible with the arrows
pulls back as well.

## Main definitions and results

* `CategoryTheory.TensorPullback.CouniversalArrows.IsMap`: maps of `c` with maps of the values.
* `CategoryTheory.TensorPullback.CouniversalArrows.IsMap.pull`: their pullbacks.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory.TensorPullback

open MonoidalCategory Functor.LaxMonoidal

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}

section Square

variable {V V' A A' B B' : S} {t : V ⟶ A} {t' : V' ⟶ A'} {s : V ⟶ V'} {r : A ⟶ A'} {t₁ : V ⟶ B}
  {t₁' : V' ⟶ B'} {r₁ : B ⟶ B'} (ht : s ≫ t' = t ≫ r) (ht₁ : s ≫ t₁' = t₁ ≫ r₁) {a : 𝒜 A}
  {a' : 𝒜 A'} {b : 𝒜 B} {b' : 𝒜 B'} (f₁ : b ⟶ (F.map r₁).obj b') {z : 𝒜 V} {z' : 𝒜 V'}
  (θ : (F.map t').obj a' ⊗ (F.map t₁').obj b' ⟶ z') (g : (F.map s).obj z' ⟶ z)

/-- Naturality of pullbacks in the first factor. -/
theorem whiskerRight_comp_pullExterior (f : a ⟶ (F.map r).obj a') {a₀ : 𝒜 A} (y : a₀ ⟶ a) :
    (F.map t).map y ▷ _ ≫ pullExterior ht ht₁ f f₁ θ g = pullExterior ht ht₁ (y ≫ f) f₁ θ g := by
  have h : (F.map t).map y ≫ squareArrow ht f = squareArrow ht (y ≫ f) := by
    simp only [squareArrow, Functor.map_comp, Category.assoc]
  rw [pullExterior, pullExterior, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    h]

/-- Naturality in the first factor of the given arrow. -/
theorem pullExterior_whiskerRight_comp {a₀ : 𝒜 A'} (f : a ⟶ (F.map r).obj a₀) (y : a₀ ⟶ a') :
    pullExterior ht ht₁ f f₁ ((F.map t').map y ▷ _ ≫ θ) g =
      pullExterior ht ht₁ (f ≫ (F.map r).map y) f₁ θ g := by
  rw [pullExterior, pullExterior, squareArrow_comp_map, Functor.map_comp, Category.assoc,
    ← μ_natural_left_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]

end Square

namespace CouniversalArrows

variable {κ : Type*} {O Y : S} {Z V : κ → S} {p : ∀ j, V j ⟶ Y}
  {p₁ : ∀ j, V j ⟶ Z j} {z : ∀ j, Z j ⟶ O} {v : ∀ j, V j ⟶ O} {C : Type*} [Category* C]
  {M : C ⥤ 𝒜 O} {c c' : 𝒜 Y} {R R' : C ⥤ C} {θ : CouniversalArrows F p p₁ z v M c R}
  {θ' : CouniversalArrows F p p₁ z v M c' R'}
  {T : Type*} [Category* T] {G : T ⥤ S} {U A : T} {B V' : κ → T} {t : ∀ j, V' j ⟶ A}
  {t₁ : ∀ j, V' j ⟶ B j} {b : ∀ j, B j ⟶ U} {m : ∀ j, V' j ⟶ U} {o : G.obj U ⟶ O}
  {M' : C ⥤ 𝒜 (G.obj U)} {i : M' ≅ M ⋙ F.map o} {q₀ : G.obj A ⟶ Y} {q₁ : ∀ j, G.obj (B j) ⟶ Z j}
  {q : ∀ j, G.obj (V' j) ⟶ V j} {hq : ∀ j, q j ≫ p j = G.map (t j) ≫ q₀}
  {hq₁ : ∀ j, q j ≫ p₁ j = G.map (t₁ j) ≫ q₁ j} {hz : ∀ j, G.map (b j) ≫ o = q₁ j ≫ z j}
  {hv : ∀ j, G.map (m j) ≫ o = q j ≫ v j} {c₁ c₁' : 𝒜 (G.obj A)} {κ₁ : c₁ ⟶ (F.map q₀).obj c}
  {κ₁' : c₁' ⟶ (F.map q₀).obj c'} {h : ∀ j X a, Function.Bijective
      fun g : a ⟶ ((F.along G).map (b j)).obj (M'.obj (R.obj X)) =>
        _ ◁ ((F.along G).map (t₁ j)).map g ≫ θ.pullArrow i hq hq₁ hz hv κ₁ j X}
  {h' : ∀ j X a, Function.Bijective
      fun g : a ⟶ ((F.along G).map (b j)).obj (M'.obj (R'.obj X)) =>
        _ ◁ ((F.along G).map (t₁ j)).map g ≫ θ'.pullArrow i hq hq₁ hz hv κ₁' j X}

variable (θ θ') in
/-- A map of `c` is compatible with a map of the values. -/
def IsMap (φ : c ⟶ c') {X : C} (ρ : R'.obj X ⟶ R.obj X) : Prop :=
  ∀ j, _ ◁ (F.map (p₁ j)).map ((F.map (z j)).map (M.map ρ)) ≫ θ.arrow j X =
    (F.map (p j)).map φ ▷ _ ≫ θ'.arrow j X

/-- **Maps of couniversal arrows** pull back. -/
theorem IsMap.pull {φ : c ⟶ c'} {X : C} {ρ : R'.obj X ⟶ R.obj X} (H : θ.IsMap θ' φ ρ)
    {φ₁ : c₁ ⟶ c₁'} (hφ : φ₁ ≫ κ₁' = κ₁ ≫ (F.map q₀).map φ) :
    (θ.pull i hq hq₁ hz hv κ₁ h).IsMap (θ'.pull i hq hq₁ hz hv κ₁' h') φ₁ ρ := by
  intro j
  refine (whiskerLeft_comp_pullFrom (F := F) (hq j) (hq₁ j) (hz j) rfl rfl (hv j) κ₁
    (i.hom.naturality ρ) _ _).trans ((congrArg (pullFrom (F := F) (hq j) (hq₁ j) (hz j) rfl rfl
      (hv j) κ₁ _ _) (H j)).trans ?_)
  refine (pullExterior_whiskerRight_comp (F := F) (hq j) (hq₁ j) _ _ _ κ₁ φ).trans ?_
  rw [← hφ]
  exact (whiskerRight_comp_pullExterior (F := F) (hq j) (hq₁ j) _ _ _ κ₁' φ₁).symm

end CouniversalArrows

end CategoryTheory.TensorPullback

end
