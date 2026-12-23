import Canon.Lemmas.InfinityCat.CoproductPowers
import Canon.Lemmas.InfinityCat.NerveAsSmall
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.WithTerminal.Cone
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# Čech conerves of étale coverings of algebras

An augmented cosimplicial algebra is the Čech conerve of an étale covering if its augmentation is
étale and faithfully flat and maps out of its `n`-th term are the families of `n + 1` maps out of
its zeroth term that agree on the augmentation.  The translates of the powers of a covering of
`R` are such conerves under every `R`-algebra.

## Main definitions and results

* `DerivedGeometry.IsEtaleConerve F`.
* `DerivedGeometry.HasClassicalEtaleDescent W`: descent for simplicial sets over algebras.
* `DerivedGeometry.isEtaleConerve_translates`.
-/

universe u

open CategoryTheory Limits Simplicial InfinityCat SSet

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The augmentation of an augmented cosimplicial algebra. -/
abbrev conerveAugmentation (F : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k) :
    F.obj WithInitial.star ⟶ F.obj (WithInitial.of ⦋0⦌) :=
  F.map (WithInitial.starInitial.to _)

/-- An augmented cosimplicial algebra is the *Čech conerve of an étale covering*. -/
structure IsEtaleConerve (F : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k) : Prop where
  /-- The augmentation is étale. -/
  etale : (conerveAugmentation F).hom.toRingHom.Etale
  /-- The augmentation is faithfully flat. -/
  faithfullyFlat : (conerveAugmentation F).hom.toRingHom.FaithfullyFlat
  /-- The universal property of the terms. -/
  existsUnique_desc : ∀ (n : ℕ) (T : CommAlgCat.{u} k)
    (g : Fin (n + 1) → (F.obj (WithInitial.of ⦋0⦌) ⟶ T)),
    (∀ i j, conerveAugmentation F ≫ g i = conerveAugmentation F ≫ g j) →
      ∃! h : F.obj (WithInitial.of ⦋n⦌) ⟶ T,
        ∀ i, F.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) ≫ h = g i

/-- An augmented cosimplicial algebra, as a diagram in the nerve of algebras. -/
def conerveDiagram (F : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k) :
    nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ nerve (CommAlgCat.{u} k) :=
  nerveMap (AsSmall.down ⋙ F ⋙
    (AsSmall.up : CommAlgCat.{u} k ⥤ AsSmall.{u + 1} (CommAlgCat.{u} k))) ≫
      nerveOfAsSmall (CommAlgCat.{u} k)

/-- A simplicial set over algebras satisfies descent along étale coverings. -/
def HasClassicalEtaleDescent (W : Over (nerve (CommAlgCat.{u} k))) : Prop :=
  ∀ F : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k, IsEtaleConerve F →
    IsLocalOver W (nerveMap smallAugmentation) (conerveDiagram F)

variable {R : CommAlgCat.{u} k}

/-- The slice under an algebra, as a small category, has finite coproducts. -/
instance hasFiniteCoproducts_asSmall_under :
    HasFiniteCoproducts (AsSmall.{u + 1} (Under R)) :=
  have : (AsSmall.down : AsSmall.{u + 1} (Under R) ⥤ _).IsEquivalence :=
    (AsSmall.equiv (C := Under R)).isEquivalence_inverse
  ⟨fun _ => Adjunction.hasColimitsOfShape_of_equivalence AsSmall.down⟩

/-- The translates of the powers of `s` at `y`, as algebras. -/
abbrev translateAlgebras (s y : AsSmall.{u + 1} (Under R)) :
    AugmentedSimplexCategory ⥤ CommAlgCat.{u} k :=
  (translates (coproductPowers s)).flip.obj y ⋙ AsSmall.down ⋙ Under.forget R

variable (s y : AsSmall.{u + 1} (Under R))

/-- The first translate is the pushout of the two algebras. -/
theorem isPushout_translate_zero :
    IsPushout (AsSmall.down.obj y).hom (AsSmall.down.obj s).hom
      (AsSmall.down.map (coprod.inl : y ⟶ y ⨿ (coproductPowers s).obj ⦋0⦌)).right
      (AsSmall.down.map ((Sigma.ι (fun _ : Fin 1 => s) 0 : s ⟶ (coproductPowers s).obj ⦋0⦌) ≫
        (coprod.inr : _ ⟶ y ⨿ (coproductPowers s).obj ⦋0⦌))).right := by
  let z : s ⟶ (coproductPowers s).obj ⦋0⦌ := Sigma.ι (fun _ : Fin 1 => s) 0
  let inl' : y ⟶ y ⨿ (coproductPowers s).obj ⦋0⦌ := coprod.inl
  let inr' : s ⟶ y ⨿ (coproductPowers s).obj ⦋0⦌ := z ≫ coprod.inr
  refine ⟨⟨(Under.w (AsSmall.down.map inl')).trans (Under.w (AsSmall.down.map inr')).symm⟩,
    ⟨PushoutCocone.isColimitAux' _ fun c => ?_⟩⟩
  let T : AsSmall.{u + 1} (Under R) := AsSmall.up.obj (Under.mk ((AsSmall.down.obj y).hom ≫ c.inl))
  let a : y ⟶ T := ⟨Under.homMk c.inl rfl⟩
  let b : s ⟶ T := ⟨Under.homMk c.inr c.condition.symm⟩
  let b' : (coproductPowers s).obj ⦋0⦌ ⟶ T := Sigma.desc fun _ => b
  have hz : z ≫ b' = b := Sigma.ι_desc _ _
  refine ⟨(AsSmall.down.map (coprod.desc a b')).right, ?_, ?_, fun {m} hm₁ hm₂ => ?_⟩
  · exact congrArg (fun f : y ⟶ T => (AsSmall.down.map f).right)
      (coprod.inl_desc a b' : inl' ≫ coprod.desc a b' = a)
  · exact congrArg (fun f : s ⟶ T => (AsSmall.down.map f).right)
      ((Category.assoc _ _ _).trans ((congrArg (z ≫ ·) (coprod.inr_desc a b')).trans hz) :
        inr' ≫ coprod.desc a b' = b)
  · have hm : (AsSmall.down.obj (y ⨿ (coproductPowers s).obj ⦋0⦌)).hom ≫ m =
        (AsSmall.down.obj T).hom := by
      rw [← Under.w (AsSmall.down.map inl')]
      refine (Category.assoc _ _ _).trans ?_
      exact congrArg ((AsSmall.down.obj y).hom ≫ ·) hm₁
    let M : y ⨿ (coproductPowers s).obj ⦋0⦌ ⟶ T := ⟨Under.homMk m hm⟩
    have : M = coprod.desc a b' := coprod.hom_ext
      ((ULift.ext _ _ (Under.UnderMorphism.ext hm₁)).trans (coprod.inl_desc a b').symm)
      (Sigma.hom_ext _ _ fun i => by
        obtain rfl : i = 0 := Fin.eq_zero i
        refine Eq.trans ?_ ((congrArg (z ≫ ·) (coprod.inr_desc a b')).trans hz).symm
        exact (Category.assoc z _ M).symm.trans (ULift.ext _ _ (Under.UnderMorphism.ext hm₂)))
    exact congrArg
      (fun f : y ⨿ (coproductPowers s).obj ⦋0⦌ ⟶ T => (AsSmall.down.map f).right) this

/-- The functor to rings preserves pushouts of algebras. -/
abbrev underlyingRing : CommAlgCat.{u} k ⥤ CommRingCat.{u} :=
  (commAlgCatEquivUnder (.of k)).functor ⋙ Under.forget _

/-- **The translates of the powers of an étale covering are Čech conerves of étale coverings.** -/
theorem isEtaleConerve_translates (he : (AsSmall.down.obj s).hom.hom.toRingHom.Etale)
    (hf : (AsSmall.down.obj s).hom.hom.toRingHom.FaithfullyFlat) :
    IsEtaleConerve (translateAlgebras s y) := by
  have hp := (isPushout_translate_zero s y).map (underlyingRing (k := k))
  refine ⟨?_, ?_, fun n T g hg => ?_⟩
  · have := RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.2
      RingHom.Etale.isStableUnderBaseChange
    exact MorphismProperty.of_isPushout (P := RingHom.toMorphismProperty RingHom.Etale) hp he
  · have := RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.2
      RingHom.FaithfullyFlat.isStableUnderBaseChange
    exact MorphismProperty.of_isPushout (P := RingHom.toMorphismProperty RingHom.FaithfullyFlat)
      hp hf
  · let X : ℕ → AsSmall.{u + 1} (Under R) := fun m => y ⨿ (coproductPowers s).obj ⦋m⦌
    let inl₀ : y ⟶ X 0 := coprod.inl
    let v : Fin (n + 1) → (X 0 ⟶ X n) := translateVertex s y n
    let T' : AsSmall.{u + 1} (Under R) := AsSmall.up.obj
      (Under.mk ((AsSmall.down.obj y).hom ≫ (AsSmall.down.map inl₀).right ≫ g 0))
    let G : Fin (n + 1) → (X 0 ⟶ T') := fun i => ⟨Under.homMk (g i) (by
      change (AsSmall.down.obj (X 0)).hom ≫ g i =
        (AsSmall.down.obj y).hom ≫ (AsSmall.down.map inl₀).right ≫ g 0
      rw [← Under.w (AsSmall.down.map inl₀)]
      refine (Category.assoc _ _ _).trans ?_
      exact congrArg ((AsSmall.down.obj y).hom ≫ ·) (hg i 0))⟩
    obtain ⟨H, hH, hu⟩ := existsUnique_desc_translate s y n G
      fun i j => ULift.ext _ _ (Under.UnderMorphism.ext (hg i j))
    refine ⟨(AsSmall.down.map H).right,
      fun i => congrArg (fun f : X 0 ⟶ T' => (AsSmall.down.map f).right) (hH i), fun h hh => ?_⟩
    let H' : X n ⟶ T' := ⟨Under.homMk h (by
      change (AsSmall.down.obj (X n)).hom ≫ h =
        (AsSmall.down.obj y).hom ≫ (AsSmall.down.map inl₀).right ≫ g 0
      rw [← Under.w (AsSmall.down.map (inl₀ ≫ v 0))]
      refine (Category.assoc _ _ _).trans ?_
      exact congrArg ((AsSmall.down.obj y).hom ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hh 0))))⟩
    exact congrArg (fun f : X n ⟶ T' => (AsSmall.down.map f).right)
      (hu H' fun i => ULift.ext _ _ (Under.UnderMorphism.ext (hh i)))

end DerivedGeometry
