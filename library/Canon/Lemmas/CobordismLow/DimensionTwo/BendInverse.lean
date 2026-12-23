import Canon.Lemmas.CobordismLow.DimensionTwo.ScalarTransfer
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Bent adjoints are bent equivalences

Let a pseudofunctor `T`, such as tensoring with a dual, be given with 1-morphisms `f` into and
`g` out of `T.obj x`, such as a coevaluation and an evaluation, with fully faithful bendings.
Suppose that the endomorphisms of `x` have the adjoints needed and that an adjoint of `f` is bent
by `g` from `v` and the opposite adjoint of `g` is bent by `f` from `u`.  Then `u` and `v` are
equivalences.  In a bicategory with duals this is the invertibility of the Serre automorphism.

## Main results

* `CategoryTheory.Bicategory.exists_inverse_of_bend_rightAdjoint`: for a right adjoint of `f` and
  a left adjoint of `g`, the two endomorphisms are equivalences.
-/

universe w v u w' v' u'

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u'} [Bicategory.{w', v'} C]
variable {T : Pseudofunctor B C} {x : B} {o : C} {f : o ⟶ T.obj x} {g : T.obj x ⟶ o}
  [(bend T f).Full] [(bend T f).Faithful] [(bendOut T g).Full] [(bendOut T g).Faithful]
  {u v : x ⟶ x}

/-- If the right adjoint of `f` is `v` bent by `g` and the left adjoint of `g` is `u` bent by `f`,
then `u` and `v` are equivalences. -/
theorem exists_inverse_of_bend_rightAdjoint {f' : T.obj x ⟶ o} (hf : f ⊣ f')
    {g' : o ⟶ T.obj x} (hg : g' ⊣ g) [IsLeftAdjoint u] [IsRightAdjoint v]
    (e : (bend T f).obj u ≅ g') (e' : (bendOut T g).obj v ≅ f') :
    (∃ u' : x ⟶ x, Nonempty (𝟙 x ≅ u ≫ u') ∧ Nonempty (u' ≫ u ≅ 𝟙 x)) ∧
      ∃ v' : x ⟶ x, Nonempty (𝟙 x ≅ v ≫ v') ∧ Nonempty (v' ≫ v ≅ 𝟙 x) := by
  let ar : u ⊣ rightAdjoint u := Adjunction.ofIsLeftAdjoint u
  let al : leftAdjoint v ⊣ v := Adjunction.ofIsRightAdjoint v
  have i₁ : T.map (rightAdjoint u) ≫ f' ≅ g :=
    conjugateIsoEquiv (hf.comp (T.mapAdjunction ar)) hg e.symm
  have i₂ : f ≅ g' ≫ T.map (leftAdjoint v) :=
    (conjugateIsoEquiv (hg.comp (T.mapAdjunction al)) hf).symm e'
  have j₁ : (bendOut T g).obj (rightAdjoint u ≫ v) ≅ (bendOut T g).obj (𝟙 x) :=
    whiskerRightIso (T.mapComp _ v) g ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (T.map _) e' ≪≫ i₁ ≪≫
      (λ_ g).symm ≪≫ whiskerRightIso (T.mapId x).symm g
  have j₂ : (bend T f).obj (𝟙 x) ≅ (bend T f).obj (u ≫ leftAdjoint v) :=
    whiskerLeftIso f (T.mapId x) ≪≫ ρ_ f ≪≫ i₂ ≪≫ whiskerRightIso e.symm (T.map _) ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso f (T.mapComp u _).symm
  have k₁ := (bendOut T g).preimageIso j₁
  have k₂ := (bend T f).preimageIso j₂
  exact ⟨⟨leftAdjoint v, ⟨k₂⟩, ⟨(conjugateIsoEquiv (Adjunction.id x) (al.comp ar)).symm k₁.symm⟩⟩,
    ⟨rightAdjoint u, ⟨conjugateIsoEquiv (Adjunction.id x) (ar.comp al) k₂.symm⟩, ⟨k₁⟩⟩⟩

end CategoryTheory.Bicategory
