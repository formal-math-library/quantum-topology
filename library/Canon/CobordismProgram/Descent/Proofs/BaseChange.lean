import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.BaseChange
import Canon.Lemmas.HigherCat.MonoWeakEquivalence

/-!
# Base change and maps that are weak equivalences over every base

The base change of `π : X ⟶ B` along `a : A ⟶ B` is the subcomplex of `X ⊗ A` of pairs over the
same simplex of `B`. It commutes with base change and with pushouts. A map over `B` is a universal
equivalence when all its base changes are weak homotopy equivalences.

## Main definitions

* `CobordismProgram.Descent.IsUniversal`: the base change along every map is a weak homotopy
  equivalence.

## Main results

* `CobordismProgram.Descent.isPushout_map`: base change preserves pushouts.
* `CobordismProgram.Descent.IsUniversal.postcomp`: universal equivalences are universal over
  every base under the given one.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet (baseChange.complex baseChange.map)

namespace CobordismProgram.Descent

open HigherCat

variable {X Y Z A A' B B' : SSet.{u}}

/-- A map that is bijective in every degree is an isomorphism. -/
theorem isIso_of_bijective (f : X ⟶ Y) (h : ∀ l, Function.Bijective (f.app l)) : IsIso f := by
  have : ∀ l, IsIso (f.app l) := fun l ↦ (isIso_iff_bijective _).2 (h l)
  exact NatIso.isIso_of_isIso_app f

/-- A map that is bijective in every degree is a weak homotopy equivalence. -/
theorem isWeakEquivalence_of_bijective (f : X ⟶ Y) (h : ∀ l, Function.Bijective (f.app l)) :
    IsWeakEquivalence f :=
  have := isIso_of_bijective f h
  isWeakEquivalence_of_isIso f

/-- The projection of a base change to the source. -/
def toSource (a : A ⟶ B) (π : X ⟶ B) : (baseChange.complex a π : SSet.{u}) ⟶ X where
  app _ := ↾fun z ↦ z.1.1
  naturality _ _ _ := rfl

/-- The projection of a base change to the new base. -/
def toBase (a : A ⟶ B) (π : X ⟶ B) : (baseChange.complex a π : SSet.{u}) ⟶ A where
  app _ := ↾fun z ↦ z.1.2
  naturality _ _ _ := rfl

/-- The base change is the fibre product. -/
theorem isPullback (a : A ⟶ B) (π : X ⟶ B) : IsPullback (toSource a π) (toBase a π) π a := by
  have w : toSource a π ≫ π = toBase a π ≫ a := by
    ext l z
    exact z.2
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w
    (fun s ↦ SSet.Subcomplex.lift (lift s.fst s.snd) ?_) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun s m h₁ h₂ ↦ ?_)⟩⟩
  · rintro l - ⟨x, rfl⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app s.condition l) x
  · refine (cancel_mono (baseChange.complex a π).ι).1
      (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · exact h₁.trans (show s.fst = _ from rfl)
    · exact h₂.trans (show s.snd = _ from rfl)

/-- Base change carries injective maps to injective maps. -/
theorem map_injective (a : A ⟶ B) {π : X ⟶ B} {π' : Y ⟶ B} (i : X ⟶ Y) (h : i ≫ π' = π)
    (l : SimplexCategoryᵒᵖ) (hi : Function.Injective (i.app l)) :
    Function.Injective ((baseChange.map a i h).app l) := fun z z' e ↦ by
  have e' := congrArg Subtype.val e
  exact Subtype.ext (Prod.ext (hi (congrArg (fun p : (Y ⊗ A).obj l ↦ p.1) e'))
    (congrArg (fun p : (Y ⊗ A).obj l ↦ p.2) e'))

/-- The base change of a base change maps to the base change along the composite. -/
def compMap (a : A ⟶ B) (b : A' ⟶ A) (π : X ⟶ B) :
    (baseChange.complex b (toBase a π) : SSet.{u}) ⟶ baseChange.complex (b ≫ a) π :=
  SSet.Subcomplex.lift (lift (toSource b (toBase a π) ≫ toSource a π) (toBase b (toBase a π))) (by
    rintro l - ⟨⟨⟨⟨⟨x, t⟩, ht⟩, t'⟩, ht'⟩, rfl⟩
    change t = b.app l t' at ht'
    subst ht'
    exact ht)

/-- The base change of a base change is the base change along the composite. -/
theorem compMap_bijective (a : A ⟶ B) (b : A' ⟶ A) (π : X ⟶ B) (l : SimplexCategoryᵒᵖ) :
    Function.Bijective ((compMap a b π).app l) := by
  refine ⟨?_, fun ⟨⟨x, t'⟩, hx⟩ ↦ ⟨⟨(⟨(x, b.app l t'), hx⟩, t'), rfl⟩, rfl⟩⟩
  rintro ⟨⟨⟨⟨x, t⟩, ht⟩, t'⟩, h⟩ ⟨⟨⟨⟨y, r⟩, hr⟩, r'⟩, h'⟩ e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg Subtype.val e)
  change t = b.app l t' at h
  change r = b.app l t' at h'
  subst h h'
  rfl

/-- A map over a base is a universal equivalence when its base change along every map is a weak
homotopy equivalence. -/
def IsUniversal (f : X ⟶ Y) (π : Y ⟶ B) : Prop :=
  ∀ ⦃A : SSet.{u}⦄ (a : A ⟶ B), IsWeakEquivalence (baseChange.map a (π := f ≫ π) (π' := π) f rfl)

/-- Base changes of a universal equivalence, with the structure map of the source given. -/
theorem IsUniversal.isWeakEquivalence_map {f : X ⟶ Y} {π : Y ⟶ B} (hf : IsUniversal f π)
    {π' : X ⟶ B} (h : f ≫ π = π') (a : A ⟶ B) :
    IsWeakEquivalence (baseChange.map a f h) := by
  subst h
  exact hf a

/-- A universal equivalence is a weak homotopy equivalence. -/
theorem IsUniversal.isWeakEquivalence {f : X ⟶ Y} {π : Y ⟶ B} (hf : IsUniversal f π) :
    IsWeakEquivalence f := by
  have key : ∀ {W : SSet.{u}} (ρ : W ⟶ B), IsWeakEquivalence (toSource (𝟙 B) ρ) := fun ρ ↦
    have := (isPullback (𝟙 B) ρ).isIso_fst_of_isIso
    isWeakEquivalence_of_isIso _
  refine (key (f ≫ π)).of_comp_left ?_
  exact (hf (𝟙 B)).comp (key π)

/-- A composite of universal equivalences is one. -/
theorem IsUniversal.comp {f : X ⟶ Y} {g : Y ⟶ Z} {π : Z ⟶ B} (hf : IsUniversal f (g ≫ π))
    (hg : IsUniversal g π) : IsUniversal (f ≫ g) π := fun _ a ↦ by
  exact (hf.isWeakEquivalence_map (Category.assoc f g π).symm a).comp (hg a)

/-- Two out of three: a universal equivalence followed by a map. -/
theorem IsUniversal.of_comp_left {f : X ⟶ Y} {g : Y ⟶ Z} {π : Z ⟶ B}
    (hf : IsUniversal f (g ≫ π)) (hfg : IsUniversal (f ≫ g) π) : IsUniversal g π := fun _ a ↦ by
  exact (hf.isWeakEquivalence_map (Category.assoc f g π).symm a).of_comp_left (hfg a)

/-- Two out of three: a map followed by a universal equivalence. -/
theorem IsUniversal.of_comp_right {f : X ⟶ Y} {g : Y ⟶ Z} {π : Z ⟶ B}
    (hg : IsUniversal g π) (hfg : IsUniversal (f ≫ g) π) : IsUniversal f (g ≫ π) := fun _ a ↦ by
  refine (hg a).of_comp_right ?_
  exact hfg.isWeakEquivalence_map rfl a

/-- A universal equivalence over a base is universal over every base under it. -/
theorem IsUniversal.postcomp {f : X ⟶ Y} {π : Y ⟶ B} (hf : IsUniversal f π) (h : B ⟶ B') :
    IsUniversal f (π ≫ h) := fun A a ↦ by
  let a' : (baseChange.complex a h : SSet.{u}) ⟶ B := toSource a h
  let c : ∀ {W : SSet.{u}} (ρ : W ⟶ B) (ρ' : W ⟶ B') (_ : ρ ≫ h = ρ'),
      (baseChange.complex a' ρ : SSet.{u}) ⟶ baseChange.complex a ρ' := fun {W} ρ ρ' e ↦
    SSet.Subcomplex.lift (lift (toSource a' ρ) (toBase a' ρ ≫ toBase a h)) (by
      rintro l - ⟨⟨⟨x, ⟨⟨b, t⟩, ht⟩⟩, hx⟩, rfl⟩
      subst e
      exact (congrArg (h.app l) hx).trans ht)
  have hc : ∀ {W : SSet.{u}} (ρ : W ⟶ B) (ρ' : W ⟶ B') (e : ρ ≫ h = ρ'),
      IsWeakEquivalence (c ρ ρ' e) := fun {W} ρ ρ' e ↦ by
    refine isWeakEquivalence_of_bijective _ fun l ↦ ⟨?_, fun ⟨⟨x, t⟩, hx⟩ ↦ ?_⟩
    · rintro ⟨⟨x, ⟨⟨b, t⟩, ht⟩⟩, hb⟩ ⟨⟨x', ⟨⟨b', t'⟩, ht'⟩⟩, hb'⟩ he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg Subtype.val he)
      change ρ.app l x = b at hb
      change ρ.app l x = b' at hb'
      subst hb hb'
      rfl
    · subst e
      exact ⟨⟨(x, ⟨(ρ.app l x, t), hx⟩), rfl⟩, rfl⟩
  refine (hc (f ≫ π) (f ≫ π ≫ h) (Category.assoc _ _ _)).of_comp_left ?_
  have e : c (f ≫ π) (f ≫ π ≫ h) (Category.assoc _ _ _) ≫ baseChange.map a f rfl =
      baseChange.map a' f rfl ≫ c π (π ≫ h) rfl := rfl
  rw [e]
  exact (hf a').comp (hc π (π ≫ h) rfl)

/-- Base change preserves pushouts of simplicial sets over the base. -/
theorem isPushout_map (a : A ⟶ B) {P Q R S : SSet.{u}} {f : P ⟶ Q} {g : P ⟶ R} {k : Q ⟶ S}
    {l : R ⟶ S} (sq : IsPushout f g k l) (π : S ⟶ B) :
    IsPushout (baseChange.map a (π := f ≫ k ≫ π) (π' := k ≫ π) f rfl)
      (baseChange.map a (π := f ≫ k ≫ π) (π' := l ≫ π) g (by rw [sq.w_assoc]))
      (baseChange.map a (π := k ≫ π) (π' := π) k rfl)
      (baseChange.map a (π := l ≫ π) (π' := π) l rfl) := by
  have ext : ∀ {U : SSet.{u}} {φ ψ : (baseChange.complex a π : SSet.{u}) ⟶ U},
      baseChange.map a (π := k ≫ π) (π' := π) k rfl ≫ φ =
        baseChange.map a k rfl ≫ ψ →
      baseChange.map a (π := l ≫ π) (π' := π) l rfl ≫ φ = baseChange.map a l rfl ≫ ψ →
      φ = ψ := fun {U φ ψ} h₁ h₂ ↦ by
    refine SSet.dependentProduct.curry_injective π (sq.hom_ext ?_ ?_)
    · rw [SSet.dependentProduct.comp_curry k rfl, h₁, SSet.dependentProduct.comp_curry k rfl]
    · rw [SSet.dependentProduct.comp_curry l rfl, h₂, SSet.dependentProduct.comp_curry l rfl]
  refine ⟨⟨?_⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s ↦ SSet.dependentProduct.uncurry π
    (sq.desc (SSet.dependentProduct.curry (k ≫ π) s.inl)
      (SSet.dependentProduct.curry (l ≫ π) s.inr) ?_) ?_) ?_ ?_ ?_⟩⟩
  · refine (cancel_mono (baseChange.complex a π).ι).1
      (CartesianMonoidalCategory.hom_ext _ _ ?_ rfl)
    ext m z
    exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.w m) z.1.1
  · rw [SSet.dependentProduct.comp_curry f (π := f ≫ k ≫ π) rfl,
      SSet.dependentProduct.comp_curry g (π := f ≫ k ≫ π) (sq.w_assoc π).symm, s.condition]
  · refine sq.hom_ext ?_ ?_
    · rw [sq.inl_desc_assoc]
      rfl
    · rw [sq.inr_desc_assoc]
      rfl
  · intro s
    refine SSet.dependentProduct.curry_injective (k ≫ π) ?_
    rw [← SSet.dependentProduct.comp_curry k rfl, SSet.dependentProduct.curry_uncurry,
      sq.inl_desc]
  · intro s
    refine SSet.dependentProduct.curry_injective (l ≫ π) ?_
    rw [← SSet.dependentProduct.comp_curry l rfl, SSet.dependentProduct.curry_uncurry,
      sq.inr_desc]
  · intro s m h₁ h₂
    refine ext (h₁.trans ?_) (h₂.trans ?_)
    · refine SSet.dependentProduct.curry_injective (k ≫ π) ?_
      rw [← SSet.dependentProduct.comp_curry k rfl, SSet.dependentProduct.curry_uncurry,
        sq.inl_desc]
    · refine SSet.dependentProduct.curry_injective (l ≫ π) ?_
      rw [← SSet.dependentProduct.comp_curry l rfl, SSet.dependentProduct.curry_uncurry,
        sq.inr_desc]

end CobordismProgram.Descent
