/-
Linear structures on right exact functors whose lineators are coherent on generators.
-/
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.DenseRightLinear

/-!
# Lineators that are coherent on generators

Let a linear monoidal category `A` act on linear categories `P` and `Q`, and let `Φ : P ⥤ Q` be a
right exact linear functor with natural isomorphisms `a ⊙ Φ p ≅ Φ (a ⊙ p)`. On generators of `A` and
`P` let these isomorphisms be the ones by which two functors commute with the actions. Then they
are a linear structure on `Φ`.

* `Checks.exists_leftLinear_of_generators`: left actions.
* `Checks.exists_rightLinear_of_generators`: right actions.

`TensorCat.IsRexDense.exists_leftLinear` also constructs the isomorphisms, for abelian `Q`.
-/

namespace Checks

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

open FurtherTheorems.CentreMonoidality (leftLinearOverMop rightLinearOfMop isRexDense_mopLift)

universe w v₁ u₁ v₂ u₂ v u

section Left

variable {k : Type w} [Field k] {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {Y : Type u₂} [Category.{v₂} Y] [MonoidalLeftAction X Y]
  {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalLeftAction A P]
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalLeftAction A Q]
  {U : X ⥤ A} [U.Monoidal] {V : Y ⥤ P} {Φ : P ⥤ Q}

/-- Let a right exact functor `Φ` have natural isomorphisms `a ⊙ₗ Φ p ≅ Φ (a ⊙ₗ p)`. When they are
the given ones on generators, where `V` and `V ⋙ Φ` commute with the actions, they are the lineators
of a left linear structure. -/
theorem exists_leftLinear_of_generators (hU : IsRexDense k U) (hV : IsRexDense k V)
    (hQ : IsRightExactBilinear k (MonoidalLeftAction.curriedAction A Q))
    (hΦ : IsRightExactLinear k Φ) (l : LeftLinearOver U V) (g : LeftLinearOver U (V ⋙ Φ))
    (e : ∀ (a : A) (p : P), a ⊙ₗ Φ.obj p ≅ Φ.obj (a ⊙ₗ p))
    (hl : ∀ {a a' : A} (f : a ⟶ a') (p : P),
      f ⊵ₗ Φ.obj p ≫ (e a' p).hom = (e a p).hom ≫ Φ.map (f ⊵ₗ p))
    (hr : ∀ (a : A) {p p' : P} (h : p ⟶ p'),
      a ⊴ₗ Φ.map h ≫ (e a p').hom = (e a p).hom ≫ Φ.map (a ⊴ₗ h))
    (he : ∀ x y, (e (U.obj x) (V.obj y)).hom = (generatorLineator l g x y).hom) :
    ∃ _ : Φ.LeftLinear A, ∀ x y,
      Φ.map (l.iso x y).hom ≫ δₗ Φ (U.obj x) (V.obj y) = (g.iso x y).hom := by
  have hΦe := hΦ.preservesEpimorphisms
  have epiR (a : A) {q q' : Q} (f : q ⟶ q') (hf : Epi f) : Epi (a ⊴ₗ f) := by
    have := (hQ.1 a).preservesEpimorphisms
    exact ((MonoidalLeftAction.curriedAction A Q).obj a).map_epi f
  have epiL {a a' : A} (f : a ⟶ a') (hf : Epi f) (q : Q) : Epi (f ⊵ₗ q) := by
    have := (hQ.2 q).preservesEpimorphisms
    exact ((MonoidalLeftAction.curriedAction A Q).flip.obj q).map_epi f
  refine ⟨leftLinearOfLineator Φ (fun a p => (e a p).symm) (fun {a a'} f p => ?_)
    (fun a {p p'} h => ?_) (fun a a' p => ?_) (fun p => ?_), fun x y => ?_⟩
  · change Φ.map (f ⊵ₗ p) ≫ (e a' p).inv = (e a p).inv ≫ f ⊵ₗ Φ.obj p
    rw [Iso.comp_inv_eq, Category.assoc, hl, Iso.inv_hom_id_assoc]
  · change Φ.map (a ⊴ₗ h) ≫ (e a p').inv = (e a p).inv ≫ a ⊴ₗ Φ.map h
    rw [Iso.comp_inv_eq, Category.assoc, hr, Iso.inv_hom_id_assoc]
  · obtain ⟨x, π₁, h₁⟩ := hU.1 a
    obtain ⟨x', π₂, h₂⟩ := hU.1 a'
    obtain ⟨y, π₃, h₃⟩ := hV.1 p
    have e₁ : Epi ((π₁ ▷ U.obj x') ⊵ₗ Φ.obj (V.obj y)) := by
      have := epiL π₁ h₁ (U.obj x' ⊙ₗ Φ.obj (V.obj y))
      rw [MonoidalLeftAction.whiskerRight_actionHomLeft]
      infer_instance
    have e₂ : Epi ((a ◁ π₂) ⊵ₗ Φ.obj (V.obj y)) := by
      have := epiR a _ (epiL π₂ h₂ (Φ.obj (V.obj y)))
      rw [MonoidalLeftAction.whiskerLeft_actionHomLeft]
      infer_instance
    have e₃ : Epi ((a ⊗ a') ⊴ₗ Φ.map π₃) := epiR _ _ (Φ.map_epi π₃)
    have h := lineator_associativity_of_epi₃ hr a a' π₃
      (lineator_associativity_of_epi₂ hl hr a π₂ (V.obj y)
        (lineator_associativity_of_epi₁ hl π₁ (U.obj x') (V.obj y)
          (lineator_associativity_app l g hl hr he x x' y)))
    change (e (a ⊗ a') p).inv ≫ (αₗ a a' (Φ.obj p)).hom =
      Φ.map (αₗ a a' p).hom ≫ (e a (a' ⊙ₗ p)).inv ≫ a ⊴ₗ (e a' p).inv
    rw [Iso.inv_comp_eq, reassoc_of% h]
    simp
  · obtain ⟨y, π, h⟩ := hV.1 p
    have e₁ : Epi (𝟙_ A ⊴ₗ Φ.map π) := epiR _ _ (Φ.map_epi π)
    exact (Iso.inv_comp_eq _).2
      (lineator_unitality_of_epi hr π (lineator_unitality_app l g hl he y))
  · exact (congrArg (Φ.map (l.iso x y).hom ≫ ·) (congrArg Iso.inv (Iso.ext (he x y)))).trans
      (map_iso_hom_comp_generatorLineator_inv l g x y)

end Left

section Right

attribute [local instance] mopPreadditiveStructure mopLinearStructure
  MonoidalLeftAction.monoidalOppositeLeftAction

variable {k : Type w} [Field k] {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {Y : Type u₂} [Category.{v₂} Y] [MonoidalRightAction X Y]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalRightAction B P]
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalRightAction B Q]
  {U : X ⥤ B} [U.Monoidal] {V : Y ⥤ P} {Φ : P ⥤ Q}

/-- Let a right exact functor `Φ` have natural isomorphisms `Φ p ⊙ᵣ b ≅ Φ (p ⊙ᵣ b)`. When they are
the given ones on generators, where `V` and `V ⋙ Φ` commute with the actions, they are the lineators
of a right linear structure. -/
theorem exists_rightLinear_of_generators (hU : IsRexDense k U) (hV : IsRexDense k V)
    (hQ : IsRightExactBilinear k (MonoidalRightAction.curriedAction B Q))
    (hΦ : IsRightExactLinear k Φ) (r : RightLinearOver U V) (g : RightLinearOver U (V ⋙ Φ))
    (e : ∀ (p : P) (b : B), Φ.obj p ⊙ᵣ b ≅ Φ.obj (p ⊙ᵣ b))
    (hr : ∀ (p : P) {b b' : B} (f : b ⟶ b'),
      Φ.obj p ⊴ᵣ f ≫ (e p b').hom = (e p b).hom ≫ Φ.map (p ⊴ᵣ f))
    (hl : ∀ {p p' : P} (h : p ⟶ p') (b : B),
      Φ.map h ⊵ᵣ b ≫ (e p' b).hom = (e p b).hom ≫ Φ.map (h ⊵ᵣ b))
    (he : ∀ y x, (e (V.obj y) (U.obj x)).hom = (g.iso y x).inv ≫ Φ.map (r.iso y x).hom) :
    ∃ _ : Φ.RightLinear B, ∀ y x,
      Φ.map (r.iso y x).hom ≫ δᵣ Φ (V.obj y) (U.obj x) = (g.iso y x).hom := by
  obtain ⟨_, h⟩ := exists_leftLinear_of_generators (A := Bᴹᵒᵖ) (isRexDense_mopLift hU) hV
    ⟨fun b => hQ.1 b.unmop, fun p => (isRightExactLinear_unmopFunctor B).comp (hQ.2 p)⟩ hΦ
    (leftLinearOverMop r) (leftLinearOverMop g) (fun b p => e p b.unmop)
    (fun f p => hr p f.unmop) (fun b _ _ h => hl h b.unmop) fun x y => he y x.unmop
  exact ⟨rightLinearOfMop Φ, fun y x => h (.mop x) y⟩

end Right

end Checks
