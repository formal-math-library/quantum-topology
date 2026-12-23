/-
Composition with endofunctors of an arrow module in a presented 3-category.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.DoubleLoops.RegularEnd
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowModule.SecondEnd

/-!
# The twist of composition with endofunctors of an arrow module

In a presented 3-category composites of bimodule functors are recorded up to natural isomorphism
only.  Read on values, composing `K` after `g` is `K (g 𝟙)`, and comparing this with the action of
`C` gives a second lineator of `K`.  It is natural in `K`; as the endofunctors of the arrow module
include all composites through the second end, at the triple `(0, 𝟙, 0)` it differs from the
lineator of `K` by one endomorphism of each acting object, independent of `K`.

* `HigherFusion.postActIso`: composition after a 1-morphism is evaluation.
* `HigherFusion.secondLineator`: the second lineator.
* `HigherFusion.exists_secondLineator_eq`: the comparison.
-/

open CategoryTheory MonoidalCategory TensorCat HigherCat HigherCat.NUpleSimplicialSpace
open FusionFieldTheory FusionFieldTheory.Dualizable CobordismLow.DimensionTwo.DualPart
open HigherFusion.ArrowModule
open FusionFieldTheory.Coherence (Pairs)
open Functor.LaxRightLinear Functor.OplaxRightLinear
open scoped MonoidalRightAction

noncomputable section

namespace HigherFusion

universe w

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) {C : FinTensorCat.{w, w, w + 1} k}

section Post

variable (N Q : FinBimodCat k (FinTensorCat.vect k) C)

/-- The underlying functor of a bimodule functor. -/
def underlying : (N ⟶ Q) ⥤ (N.carrier ⥤ Q.carrier) where
  obj K := K.toFunctor
  map η := η.1
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composing after a 1-morphism out of the regular module category is evaluation. -/
def postActIso :
    (regularHom P N).prod (twoLabelFunctor P N Q) ⋙ Functor.uncurry.obj
        (Bicategory.precomposing (twoPt P (vectRegular C)) (twoPt P N) (twoPt P Q)) ≅
      Functor.uncurry.obj (underlying N Q).flip ⋙ regularHom P Q :=
  let u := regularUnit C
  let e := Functor.isoWhiskerLeft ((evalAt N u).inv.prod (𝟭 (N ⟶ Q)))
      (labelCompIso P (vectRegular C) N Q ≪≫
        Functor.isoWhiskerLeft (Functor.uncurry.obj (Bicategory.precomposing (vectRegular C) N Q))
          ((Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight
            (evalAt Q u).asEquivalence.unitIso (twoLabelFunctor P (vectRegular C) Q)) ≪≫
        Functor.isoWhiskerRight
          (NatIso.ofComponents (fun _ => Iso.refl _)
              (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) :
            Functor.uncurry.obj (Bicategory.precomposing (vectRegular C) N Q) ⋙ evalAt Q u ≅
              (evalAt N u).prod (𝟭 (N ⟶ Q)) ⋙ Functor.uncurry.obj (underlying N Q).flip)
          (regularHom P Q)) ≪≫
    Functor.isoWhiskerRight
      (NatIso.prod (evalAt N u).asEquivalence.counitIso (Iso.refl (𝟭 (N ⟶ Q))))
      (Functor.uncurry.obj (underlying N Q).flip ⋙ regularHom P Q)
  NatIso.ofComponents (fun p => e.app p) fun v => e.hom.naturality v

variable {N Q}

/-- The comparison at one pair. -/
def postApp (n : N.carrier) (K : N ⟶ Q) :
    CategoryStruct.comp ((regularHom P N).obj n) ((twoLabelFunctor P N Q).obj K) ≅
      (regularHom P Q).obj (K.toFunctor.obj n) :=
  (postActIso P N Q).app (n, K)

/-- The comparison is natural in the object. -/
theorem postApp_naturality_left {n n' : N.carrier} (f : n ⟶ n') (K : N ⟶ Q) :
    Bicategory.whiskerRight ((regularHom P N).map f) ((twoLabelFunctor P N Q).obj K) ≫
        (postApp P n' K).hom =
      (postApp P n K).hom ≫ (regularHom P Q).map (K.toFunctor.map f) :=
  app_map_comp_of_uncurry (postActIso P N Q) f K

/-- The comparison is natural in the bimodule functor. -/
theorem postApp_naturality_right (n : N.carrier) {K K' : N ⟶ Q} (η : K ⟶ K') :
    Bicategory.whiskerLeft ((regularHom P N).obj n) ((twoLabelFunctor P N Q).map η) ≫
        (postApp P n K').hom =
      (postApp P n K).hom ≫ (regularHom P Q).map (η.1.app n) :=
  map_comp_app_of_uncurry (postActIso P N Q) n η

attribute [local instance] precompAction in
/-- Composition after an endomorphism of the regular module category, at one pair. -/
def actApp (n : N.carrier) (d : C.carrier) :
    CategoryStruct.comp ((regularEnd P C).obj d).unmop ((regularHom P N).obj n) ≅
      (regularHom P N).obj (n ⊙ᵣ d) :=
  (regularActIso P N).app (d, n)

attribute [local instance] precompAction in
/-- The comparison is natural in the object. -/
theorem actApp_naturality_left {n n' : N.carrier} (f : n ⟶ n') (d : C.carrier) :
    Bicategory.whiskerLeft ((regularEnd P C).obj d).unmop ((regularHom P N).map f) ≫
        (actApp P n' d).hom =
      (actApp P n d).hom ≫ (regularHom P N).map (f ⊵ᵣ d) :=
  map_comp_app_of_uncurry (regularActIso P N) d f

end Post

attribute [local instance] rightAction precompAction

variable {X : C.carrier}

/-- The triple `(0, 𝟙, 0)`. -/
abbrev inclUnit : (bimodule X).carrier :=
  (incl X).obj (𝟙_ C.carrier)

/-- The lineator of `K` at a triple that composition in `A` gives. -/
def secondLineator (n : (bimodule X).carrier) (d : C.carrier) (K : bimodule X ⟶ bimodule X) :
    K.toFunctor.obj (n ⊙ᵣ d) ⟶ K.toFunctor.obj n ⊙ᵣ d :=
  (regularHom P (bimodule X)).preimage
    ((postApp P (n ⊙ᵣ d) K).inv ≫
      Bicategory.whiskerRight (actApp P n d).inv
        ((twoLabelFunctor P (bimodule X) (bimodule X)).obj K) ≫
      (Bicategory.associator _ _ _).hom ≫
      Bicategory.whiskerLeft ((regularEnd P C).obj d).unmop (postApp P n K).hom ≫
      (actApp P (K.toFunctor.obj n) d).hom)

/-- The second lineator is natural in `K`. -/
theorem secondLineator_naturality (n : (bimodule X).carrier) (d : C.carrier)
    {K K' : bimodule X ⟶ bimodule X} (η : K ⟶ K') :
    η.1.app (n ⊙ᵣ d) ≫ secondLineator P n d K' = secondLineator P n d K ≫ η.1.app n ⊵ᵣ d := by
  apply (regularHom P (bimodule X)).map_injective
  simp only [secondLineator, Functor.map_comp, Functor.map_preimage, Category.assoc]
  have h : (regularHom P (bimodule X)).map (η.1.app (n ⊙ᵣ d)) ≫ (postApp P (n ⊙ᵣ d) K').inv =
      (postApp P (n ⊙ᵣ d) K).inv ≫ Bicategory.whiskerLeft _
        ((twoLabelFunctor P (bimodule X) (bimodule X)).map η) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (postApp_naturality_right P _ η).symm
  rw [reassoc_of% h, Bicategory.whisker_exchange_assoc,
    Bicategory.associator_naturality_right_assoc, ← Bicategory.whiskerLeft_comp_assoc,
    postApp_naturality_right, Bicategory.whiskerLeft_comp_assoc, actApp_naturality_left]

omit [PerfectField k] in
/-- At the triples `(0, x, 0)` the inclusion of the second end is invertible. -/
theorem isIso_sndInclTo_app_incl (x : C.carrier) :
    IsIso ((sndInclTo X).1.app ((incl X).obj x)) := by
  refine ⟨𝟙 ((incl X).obj x), ?_, ?_⟩ <;>
    exact CommaMorphism.ext ((Limits.isZero_zero C.carrier).eq_of_src _ _) (Category.id_comp _)

variable (hX : GeneratesByRetracts X)

include hX in
/-- At `(0, 𝟙, 0)` the second lineator is the lineator followed by one endomorphism of the acting
object, the same for every endofunctor that keeps this triple at the second end. -/
theorem exists_secondLineator_eq (d : C.carrier) :
    ∃ χ : d ⟶ d, ∀ K : bimodule X ⟶ bimodule X,
      (∃ x, Nonempty (K.toFunctor.obj inclUnit ≅ (incl X).obj x)) →
        secondLineator P inclUnit d K =
          δᵣ K.toFunctor inclUnit d ≫ K.toFunctor.obj inclUnit ⊴ᵣ χ := by
  let N : FinBimodCat k (FinTensorCat.vect k) C := bimodule X
  let ev := evalAt N (regularUnit C)
  let G : N.carrier ⥤ (N ⟶ N) := ev.inv ⋙ Bicategory.precomp N (sndHom X)
  let Ω : ∀ K : N ⟶ N, K.toFunctor.obj inclUnit ⊙ᵣ d ⟶ K.toFunctor.obj inclUnit ⊙ᵣ d :=
    fun K => μᵣ K.toFunctor inclUnit d ≫ secondLineator P inclUnit d K
  have hΩ : ∀ {K K' : N ⟶ N} (η : K ⟶ K'),
      η.1.app inclUnit ⊵ᵣ d ≫ Ω K' = Ω K ≫ η.1.app inclUnit ⊵ᵣ d := fun {K K'} η => by
    have h : μᵣ K.toFunctor inclUnit d ≫ η.1.app (inclUnit ⊙ᵣ d) =
        η.1.app inclUnit ⊵ᵣ d ≫ μᵣ K'.toFunctor inclUnit d := by
      rw [← cancel_epi (δᵣ K.toFunctor inclUnit d), Functor.RightLinear.δᵣ_comp_μᵣ_assoc,
        reassoc_of% (η.2.2 inclUnit d), Functor.RightLinear.δᵣ_comp_μᵣ, Category.comp_id]
    simp only [Ω, Category.assoc]
    rw [← reassoc_of% h, secondLineator_naturality]
  let c : ∀ n : N.carrier, (G.obj n).toFunctor.obj inclUnit ≅ n :=
    fun n => ev.asEquivalence.counitIso.app n
  let e : ∀ n : N.carrier, n ⊙ᵣ d ⟶ n ⊙ᵣ d :=
    fun n => (c n).inv ⊵ᵣ d ≫ Ω (G.obj n) ≫ (c n).hom ⊵ᵣ d
  have he : ∀ {n n' : N.carrier} (f : n ⟶ n'), f ⊵ᵣ d ≫ e n' = e n ≫ f ⊵ᵣ d := fun {n n'} f => by
    have e₁ : f ≫ (c n').inv = (c n).inv ≫ (G.map f).1.app inclUnit :=
      ev.asEquivalence.counitIso.inv.naturality f
    have e₂ : (G.map f).1.app inclUnit ≫ (c n').hom = (c n).hom ≫ f :=
      ev.asEquivalence.counitIso.hom.naturality f
    simp only [e, Category.assoc]
    rw [← MonoidalRightAction.comp_actionHomLeft_assoc, e₁,
      MonoidalRightAction.comp_actionHomLeft_assoc, reassoc_of% (hΩ (G.map f)),
      ← MonoidalRightAction.comp_actionHomLeft, e₂, MonoidalRightAction.comp_actionHomLeft]
  obtain ⟨χ, hχ⟩ := exists_endo_incl hX e he
  refine ⟨χ, fun K hK => ?_⟩
  obtain ⟨x, ⟨a⟩⟩ := hK
  -- the value at a triple at the second end
  have hincl : ∀ n : N.carrier, Nonempty (n ≅ (incl X).obj x) →
      Ω (G.obj n) = (G.obj n).toFunctor.obj inclUnit ⊴ᵣ χ := by
    rintro n ⟨b⟩
    let m : N.carrier := (incl X).obj x
    let b' : n ≅ m := b
    have hm : e m = m ⊴ᵣ χ := hχ x
    let i := c n ≪≫ b'
    have h₁ : e n = n ⊴ᵣ χ := by
      have h := he b'.hom
      rw [hm, ← MonoidalRightAction.action_exchange] at h
      have h' := congrArg (· ≫ b'.inv ⊵ᵣ d) h
      simpa using h'.symm
    have h := congrArg (fun t => (c n).hom ⊵ᵣ d ≫ t ≫ (c n).inv ⊵ᵣ d) h₁
    simp only [e, Category.assoc, MonoidalRightAction.hom_inv_actionHomLeft_assoc,
      MonoidalRightAction.hom_inv_actionHomLeft, Category.comp_id] at h
    rw [h, ← MonoidalRightAction.action_exchange_assoc,
      MonoidalRightAction.hom_inv_actionHomLeft, Category.comp_id]
  let g := (inclHom X ≫ K : vectRegular C ⟶ N)
  let n := ev.obj g
  let ε : G.obj n ⟶ K :=
    Bicategory.whiskerLeft (sndHom X) (ev.asEquivalence.unitIso.app g).inv ≫
      (Bicategory.associator _ _ _).inv ≫ Bicategory.whiskerRight (sndInclTo X) K ≫
        (Bicategory.leftUnitor K).hom
  have : IsIso (ε.1.app inclUnit) := by
    have : IsIso ((sndInclTo X).1.app inclUnit) := isIso_sndInclTo_app_incl (𝟙_ C.carrier)
    have h₁ : IsIso (ev.map (ev.asEquivalence.unitIso.app g).inv) := inferInstance
    exact IsIso.comp_isIso' h₁ (IsIso.comp_isIso' (IsIso.id _)
      (IsIso.comp_isIso' (K.toFunctor.map_isIso _) (IsIso.id _)))
  have : IsIso (ε.1.app inclUnit ⊵ᵣ d) :=
    inferInstanceAs (IsIso (((MonoidalRightAction.curriedAction C.carrier N.carrier).obj d).map
      (ε.1.app inclUnit)))
  have h := hΩ ε
  rw [hincl n ⟨a⟩, MonoidalRightAction.action_exchange] at h
  have h' := (cancel_epi _).1 h
  simp only [Ω] at h'
  rw [← h', Functor.RightLinear.δᵣ_comp_μᵣ_assoc]

end HigherFusion
