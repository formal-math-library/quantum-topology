import Canon.Lemmas.CobordismLow.DimensionTwo.Bend

/-!
# The exchange principle in two bicategories of endomorphisms

A counit in one bicategory and a 2-morphism in another, which become equal in a common category
under two full and faithful bendings, make the 2-morphism a unit.  In a 3-category the two
bicategories are those of the endomorphisms of the two ends of a 1-morphism with a two-sided
adjoint, and the common category consists of the 2-morphisms between that adjoint and its zigzag;
this is the passage from handles of one index to those of the next.

## Main results

* `CobordismGeneral.Exchange.bijective_counit_comp`
* `CobordismGeneral.Exchange.exists_unit_eq_of_exchange`
-/

universe w v u w' v' u' w₂ u₂

open CategoryTheory Bicategory Bicategory.Adjunction

namespace CobordismGeneral.Exchange

section Counit

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g)

/-- The counit followed by the 2-morphisms out of an endomorphism `e ≅ 𝟙 b` gives every
2-morphism into `e'` once, when whiskering by the right adjoint is bijective on those from `e` to
`e'`. -/
theorem bijective_counit_comp {e e' : b ⟶ b} (α : e ≅ 𝟙 b) {T : Type*} (A : T → (e ⟶ e'))
    (hA : Function.Bijective fun t => A t ▷ g) :
    Function.Bijective fun t => adj.counit ≫ α.inv ≫ A t := by
  refine ((adj.homEquiv₂ (g := g) (h := e')).bijective.of_comp_iff' _).1 ?_
  have h : (adj.homEquiv₂ (g := g) (h := e')) ∘ (fun t => adj.counit ≫ α.inv ≫ A t) =
      (whiskerRightIso α g ≪≫ λ_ g).homFromEquiv (Z := e' ≫ g) ∘ fun t => A t ▷ g := by
    funext t
    simp only [Function.comp_apply, homEquiv₂_apply, Iso.homFromEquiv, Equiv.coe_fn_mk]
    calc
      _ = 𝟙 _ ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ (α.inv ≫ A t) ▷ g := by bicategory
      _ = _ := by rw [adj.right_triangle]; simp; bicategory
  rw [h]
  exact (Equiv.bijective _).comp hA

end Counit

variable {B : Type u} [Bicategory.{w, v} B] {B' : Type u'} [Bicategory.{w', v'} B']
  {a b : B} {f : a ⟶ b} {g : b ⟶ a} {c d : B'} {f' : c ⟶ d} {g' g'' : d ⟶ c}
  {H : Type u₂} [Category.{w₂} H]

/-- **Exchange.** Let `adj : f ⊣ g` in one bicategory and let `f'` have some right adjoint in
another.  Let `R` and `L` be full and faithful functors to one category out of the endomorphisms
of the ends of `g` and `f'`, and `A` carry the 1-morphisms `d ⟶ c` to endomorphisms of `b` so
that `R` after `A` is `L` after composing with `f'`, and `A` followed by composing with `g` is
full and faithful.  Then a 2-morphism `u` which `L` sends to the image under `R` of the counit is
the unit of an adjunction. -/
theorem exists_unit_eq_of_exchange (adj : f ⊣ g) (adj' : f' ⊣ g'') (R : (b ⟶ b) ⥤ H) [R.Full]
    [R.Faithful] (L : (c ⟶ c) ⥤ H) [L.Full] [L.Faithful] (A : (d ⟶ c) ⥤ (b ⟶ b))
    [(A ⋙ (postcomposing b b a).obj g).Full] [(A ⋙ (postcomposing b b a).obj g).Faithful]
    (ν : A ⋙ R ≅ (precomposing c d c).obj f' ⋙ L) (i : L.obj (𝟙 c) ≅ R.obj (g ≫ f))
    (j : L.obj (f' ≫ g') ≅ R.obj (𝟙 b)) {u : 𝟙 c ⟶ f' ≫ g'}
    (hu : L.map u = i.hom ≫ R.map adj.counit ≫ j.inv) :
    ∃ adj'' : f' ⊣ g', adj''.unit = u := by
  refine adj'.exists_unit_eq_of_bijective fun k => ?_
  obtain ⟨α, hα⟩ : ∃ α : A.obj g' ≅ 𝟙 b, R.map α.inv ≫ ν.hom.app g' = j.inv :=
    ⟨(Functor.FullyFaithful.ofFullyFaithful R).preimageIso (ν.app g' ≪≫ j), by
      simp only [Functor.FullyFaithful.preimageIso_inv, Functor.FullyFaithful.map_preimage]
      exact (Category.assoc _ _ _).trans
        ((congrArg (j.inv ≫ ·) (ν.inv_hom_id_app g')).trans (Category.comp_id _))⟩
  have hb : Function.Bijective fun ψ : g' ⟶ k => adj.counit ≫ α.inv ≫ A.map ψ :=
    bijective_counit_comp adj α A.map
      (Functor.FullyFaithful.ofFullyFaithful (A ⋙ (postcomposing b b a).obj g)).homEquiv.bijective
  refine ((Functor.FullyFaithful.ofFullyFaithful L).homEquiv.bijective.of_comp_iff' _).1 ?_
  have e : ((Functor.FullyFaithful.ofFullyFaithful L).homEquiv (X := 𝟙 c) (Y := f' ≫ k)) ∘
      (fun ψ : g' ⟶ k => u ≫ f' ◁ ψ) = (Iso.homCongr i.symm (ν.app k)) ∘
        (Functor.FullyFaithful.ofFullyFaithful R).homEquiv ∘
          fun ψ : g' ⟶ k => adj.counit ≫ α.inv ≫ A.map ψ := funext fun ψ => by
    have h : R.map (A.map ψ) ≫ ν.hom.app k = ν.hom.app g' ≫ L.map (f' ◁ ψ) :=
      ν.hom.naturality ψ
    simp [hu, ← hα, h]
    refine congrArg (i.hom ≫ ·) ?_
    exact (Category.assoc _ _ _).trans (congrArg (R.map adj.counit ≫ ·) (Category.assoc _ _ _))
  rw [e]
  exact (Equiv.bijective _).comp ((Equiv.bijective _).comp hb)

end CobordismGeneral.Exchange
