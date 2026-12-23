import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.ExchangeTransfer
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.ExchangeValues
import Canon.Lemmas.InfinityCat.IteratedExchange

/-!
# Factorisations from an invertible exchange map

Exchanging adjoints twice in an invertible square gives an invertible square of right adjoints, and
the exchange map of the latter is the first exchange map.  So when that exchange map is invertible
and the left adjoint is approximated by objects of a class, maps between values of the right
adjoints have unique factorisations through the class.  For quasi-coherent sheaves on a fibre
product and the class of coherent sheaves this is the step from base change of quasi-coherent
sheaves to that of ind-coherent ones (Gaitsgory–Rozenblyum, *A study in derived algebraic geometry*
I.4, 5.2.2).

## Main results

* `InfinityCat.unique_factorisation_of_exchange`: factorisations from an invertible exchange map.
* `InfinityCat.HoCat.compositeIso_restrict`: restriction of a transformation to full subcategories.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Filter
open SSet.Truncated (HomotopyCategory)
open ProperPushforward (Factorisation)

noncomputable section

namespace InfinityCat

open TwoCells

attribute [local instance] TwoCells.homCategoryQCat

variable {A B C D : SSet.QCat.{u}} {l₁ : A ⟶ B} {r₁ : B ⟶ A} {f₁ : A ⟶ C} {u₁ : C ⟶ A}
  {f₂ : B ⟶ D} {u₂ : D ⟶ B} {l₂ : C ⟶ D} {r₂ : D ⟶ C}
  {adj₁ : InfinityCat.Adjunction l₁ r₁} {adj₂ : InfinityCat.Adjunction l₂ r₂}
  {adj₃ : InfinityCat.Adjunction f₁ u₁} {adj₄ : InfinityCat.Adjunction f₂ u₂}
  {t : A.obj ⊗ Δ[1] ⟶ D.obj} {γ : B.obj ⊗ Δ[1] ⟶ C.obj} {β : D.obj ⊗ Δ[1] ⟶ A.obj}

/-- **The components of an iterated exchange map**: unit, exchange map and counit. -/
theorem IsExchangeMap.component_eq (hβ : IsExchangeMap adj₄ adj₃ r₁ r₂ γ β)
    (γ₀ : ι₀ ≫ γ = (r₁ ≫ f₁).hom) (γ₁ : ι₁ ≫ γ = (f₂ ≫ r₂).hom)
    (β₀ : ι₀ ≫ β = (u₂ ≫ r₁).hom) (β₁ : ι₁ ≫ β = (r₂ ≫ u₁).hom) (y : D.obj _⦋0⦌) :
    HoCat.component β β₀ β₁ y =
      adj₃.homotopyCategoryAdjunction.unit.app
          (HomotopyCategory.mk (r₁.hom.app _ (u₂.hom.app _ y))) ≫
        (HoCat.functor u₁).map (HoCat.component γ γ₀ γ₁ (u₂.hom.app _ y)) ≫
          (HoCat.functor u₁).map ((HoCat.functor r₂).map
            (adj₄.homotopyCategoryAdjunction.counit.app (HomotopyCategory.mk y))) := by
  obtain ⟨β', β₀', β₁', hβ', eβ⟩ := adj₄.exists_isExchangeMap adj₃ r₁ r₂ γ γ₀ γ₁
  have e : twoCell (C := D) (D := A) (f := u₂ ≫ r₁) (g := r₂ ≫ u₁) β β₀ β₁ =
      Bicategory.mateEquiv adj₄.twoCellAdjunction adj₃.twoCellAdjunction
        (twoCell (C := B) (D := C) (f := r₁ ≫ f₁) (g := f₂ ≫ r₂) γ γ₀ γ₁) :=
    (Adjunction.twoCell_eq_of_isExchangeMap hβ hβ').trans eβ
  have h₁ := toHo_twoCell_app (C := D) (D := A) (f := u₂ ≫ r₁) (g := r₂ ≫ u₁) β β₀ β₁ y
  rw [e] at h₁
  refine h₁.symm.trans ((toHo_mateEquiv_app (g := r₁) (h := r₂) adj₄.twoCellAdjunction
    adj₃.twoCellAdjunction _ y).trans ?_)
  refine congrArg₂ (· ≫ ·) (toHo_twoCell_app (C := A) (D := A) (f := 𝟙 A) (g := f₁ ≫ u₁)
    adj₃.unit adj₃.ι₀_unit adj₃.ι₁_unit (r₁.hom.app _ (u₂.hom.app _ y))) (congrArg₂ (· ≫ ·) ?_ ?_)
  · exact congrArg ((HoCat.functor u₁).map) (toHo_twoCell_app (C := B) (D := C) (f := r₁ ≫ f₁)
      (g := f₂ ≫ r₂) γ γ₀ γ₁ (u₂.hom.app _ y))
  · exact congrArg ((HoCat.functor u₁).map) (congrArg ((HoCat.functor r₂).map)
      (toHo_twoCell_app (C := D) (D := D) (f := u₂ ≫ f₂) (g := 𝟙 D)
        adj₄.counit adj₄.ι₀_counit adj₄.ι₁_counit y))

variable {ι : Type*} {l : Filter ι} [l.NeBot]

/-- **Unique factorisations from an invertible exchange map.**  When the exchange map of an
invertible square is invertible and the left adjoint of `a` is approximated by objects of `S`,
maps `r₁ a ⟶ u₁ c` have, uniquely up to steps, factorisations through `S`. -/
theorem unique_factorisation_of_exchange (hγ : IsExchangeMap adj₁ adj₂ f₁ f₂ t γ)
    (hβ : IsExchangeMap adj₄ adj₃ r₁ r₂ γ β) (hγi : IsInvertibleTransformation γ)
    (hβi : IsInvertibleTransformation β)
    {S : ObjectProperty ((truncation 2).obj D.obj).HomotopyCategory}
    {a : ((truncation 2).obj B.obj).HomotopyCategory}
    {c : ((truncation 2).obj C.obj).HomotopyCategory}
    {M : ι → ((truncation 2).obj D.obj).HomotopyCategory}
    (s : ∀ i, (HoCat.functor f₂).obj a ⟶ M i) (hM : ∀ i, S (M i))
    (hc : ∀ᶠ i in l, Function.Bijective fun v : (HoCat.functor r₂).obj (M i) ⟶ c =>
      (HoCat.functor r₂).map (s i) ≫ v)
    (hb : ∀ b, S b → ∀ᶠ i in l, Function.Surjective fun h : M i ⟶ b => s i ≫ h) :
    let e := HoCat.compositeIso (p := u₂) (f := r₁) (p' := r₂) (f' := u₁) β hβ.2.2.1 hβ.2.2.2.1 hβi
    (∀ w : (HoCat.functor r₁).obj a ⟶ (HoCat.functor u₁).obj c,
      ∃ x : Factorisation S (HoCat.functor u₂) (HoCat.functor r₂) a c, x.value e = w) ∧
    ∀ x y : Factorisation S (HoCat.functor u₂) (HoCat.functor r₂) a c,
      x.value e = y.value e → Relation.EqvGen Factorisation.Step x y := by
  intro e
  let γ' := HoCat.compositeIso (p := r₁) (f := f₁) (p' := f₂) (f' := r₂) γ hγ.2.2.1 hγ.2.2.2.1 hγi
  have he : ∀ b, e.hom.app b =
      adj₃.homotopyCategoryAdjunction.unit.app
          ((HoCat.functor r₁).obj ((HoCat.functor u₂).obj b)) ≫
        (HoCat.functor u₁).map (γ'.hom.app ((HoCat.functor u₂).obj b)) ≫
          (HoCat.functor u₁).map ((HoCat.functor r₂).map
            (adj₄.homotopyCategoryAdjunction.counit.app b)) := fun b => by
    obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective b
    exact IsExchangeMap.component_eq hβ _ _ _ _ y
  have : IsIso (Factorisation.exchange e adj₄.homotopyCategoryAdjunction
      adj₃.homotopyCategoryAdjunction a) := by
    rw [Factorisation.exchange_eq_of_mate e adj₄.homotopyCategoryAdjunction
      adj₃.homotopyCategoryAdjunction γ'.hom he a]
    infer_instance
  exact ⟨fun w => Factorisation.exists_value_eq (l := l) s e adj₄.homotopyCategoryAdjunction
      adj₃.homotopyCategoryAdjunction hM hc w,
    fun x y h => Factorisation.eqvGen_of_value_eq (l := l) s e adj₄.homotopyCategoryAdjunction
      adj₃.homotopyCategoryAdjunction hM hc hb h⟩

/-- A commutative square of functors commutes on homotopy categories. -/
theorem HoCat.functor_square {P Q P' Q' : SSet.QCat.{u}} {a₀ : P ⟶ Q} {i : Q ⟶ Q'} {j : P ⟶ P'}
    {a : P' ⟶ Q'} (h : a₀ ≫ i = j ≫ a) :
    HoCat.functor j ⋙ HoCat.functor a = HoCat.functor a₀ ⋙ HoCat.functor i := by
  have hc : ∀ {P Q R : SSet.QCat.{u}} (f : P ⟶ Q) (g : Q ⟶ R),
      HoCat.functor (f ≫ g) = HoCat.functor f ⋙ HoCat.functor g :=
    fun f g => congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f.hom g.hom)
  rw [← hc, ← hc, h]

variable {A₀ B₀ C₀ D₀ : SSet.QCat.{u}} {iA : A₀ ⟶ A} {iB : B₀ ⟶ B} {iC : C₀ ⟶ C} {iD : D₀ ⟶ D}
  {p₀ : D₀ ⟶ B₀} {f₀ : B₀ ⟶ A₀} {f₀' : D₀ ⟶ C₀} {g₀ : C₀ ⟶ A₀}
  {β₀ : D₀.obj ⊗ Δ[1] ⟶ A₀.obj}

/-- The components of the restriction of a transformation to full subcategories preserved by the
functors of the square. -/
theorem HoCat.compositeIso_restrict (hp : p₀ ≫ iB = iD ≫ u₂) (hf : f₀ ≫ iA = iB ≫ r₁)
    (hf' : f₀' ≫ iC = iD ≫ r₂) (hg : g₀ ≫ iA = iC ≫ u₁)
    (hβ : β₀ ≫ iA.hom = (iD.hom ▷ Δ[1]) ≫ β) (b₀ : ι₀ ≫ β₀ = (p₀ ≫ f₀).hom)
    (b₁ : ι₁ ≫ β₀ = (f₀' ≫ g₀).hom) (hβ₀ : IsInvertibleTransformation β₀)
    (b₀' : ι₀ ≫ β = (u₂ ≫ r₁).hom) (b₁' : ι₁ ≫ β = (r₂ ≫ u₁).hom)
    (hβ' : IsInvertibleTransformation β) (b : ((truncation 2).obj D₀.obj).HomotopyCategory) :
    (eqToIso (HoCat.functor_square hf)).inv.app ((HoCat.functor p₀).obj b) ≫
      (HoCat.functor r₁).map ((eqToIso (HoCat.functor_square hp)).inv.app b) ≫
        (HoCat.compositeIso (p := u₂) (f := r₁) (p' := r₂) (f' := u₁) β b₀' b₁' hβ').hom.app
          ((HoCat.functor iD).obj b) ≫
          (HoCat.functor u₁).map ((eqToIso (HoCat.functor_square hf')).hom.app b) ≫
            (eqToIso (HoCat.functor_square hg)).hom.app ((HoCat.functor f₀').obj b) =
      (HoCat.functor iA).map ((HoCat.compositeIso (p := p₀) (f := f₀) (p' := f₀') (f' := g₀) β₀ b₀
        b₁ hβ₀).hom.app b) := by
  obtain ⟨k, rfl⟩ := HomotopyCategory.mk_surjective b
  simp only [eqToIso.hom, eqToIso.inv, eqToHom_app, eqToHom_map, eqToHom_trans_assoc,
    eqToHom_trans]
  refine eqToHom_homMk_eqToHom _ _ ?_ _ _
  refine (HoCat.component_whiskerRight β iD.hom k).symm.trans ?_
  exact (congrArg (fun m => SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ m)) hβ).symm.trans
    (HoCat.component_comp_map β₀ iA.hom k)

end InfinityCat

end
