/-
Classes of labelled 2-morphisms with a generator are unique at the vector spaces.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.VectCells
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.LoopCalculus
import Canon.Lemmas.TensorCat.LineatorComp
import Canon.Other.Proofs.Lemmas.Category.LaxLinearRigid

/-!
# Free classes out of the identity of the vector spaces

The functor out of a right module category with a generator that carries the generator to a given
object is linear, and it is an equivalence when that object generates too. So, for a loop of the
vector spaces, all 2-morphisms from the identity with a right generator are equal.

* `BraidedDualizability.LevelOne.nonempty_rightLinear_generators`: the functor is linear.
* `BraidedDualizability.LevelOne.eq_of_hasRightGenerator`: uniqueness of the class.
-/

universe v u w w' u'

namespace BraidedDualizability.LevelOne

open CategoryTheory MonoidalCategory PrTensor HigherCat HigherCat.NUpleSimplicialSpace Reading

open Functor.LaxRightLinear Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

attribute [local instance] MonoidalCategory.selRightfAction

section Generators

variable {K M N : Type (u + 1)} [Category.{u} K] [MonoidalCategory K] [Category.{u} M]
  [MonoidalRightAction K M] [Category.{u} N] [MonoidalRightAction K N]

/-- Acting on an object is linear for the regular action. -/
@[instance_reducible]
def actionLeftRightLinear (x : M) : (MonoidalRightAction.actionLeft K x).RightLinear K :=
  Canon.rightLinearOfIso (fun a d => (αᵣ x a d).symm)
    (fun a _ _ f => by
      change (x ⊙ᵣ a) ⊴ᵣ f ≫ (αᵣ x a _).inv = (αᵣ x a _).inv ≫ x ⊴ᵣ (a ◁ f)
      simp)
    (fun f d => by
      change (x ⊴ᵣ f) ⊵ᵣ d ≫ (αᵣ x _ d).inv = (αᵣ x _ d).inv ≫ x ⊴ᵣ (f ▷ d)
      simp)
    (fun a c c' => by
      change (αᵣ x a (c ⊗ c')).inv ≫ x ⊴ᵣ (α_ a c c').inv =
        (αᵣ (x ⊙ᵣ a) c c').hom ≫ (αᵣ x a c).inv ⊵ᵣ c' ≫ (αᵣ x (a ⊗ c) c').inv
      rw [← cancel_epi (αᵣ x a (c ⊗ c')).hom, Iso.hom_inv_id_assoc,
        ← cancel_epi (x ⊴ᵣ (α_ a c c').hom), MonoidalRightAction.actionHom_associator_assoc]
      simp)
    (fun a => by
      change (ρᵣ (x ⊙ᵣ a)).hom = (αᵣ x a (𝟙_ K)).inv ≫ x ⊴ᵣ (ρ_ a).hom
      simp)

/-- The functor out of a right module category with a generator that carries the generator to a
given object is linear. -/
theorem nonempty_rightLinear_generators (x : M) (y : N)
    [(MonoidalRightAction.actionLeft K x).IsEquivalence] :
    Nonempty (((MonoidalRightAction.actionLeft K x).inv ⋙
      MonoidalRightAction.actionLeft K y).RightLinear K) := by
  let E := MonoidalRightAction.actionLeft K x
  let _ := actionLeftRightLinear (K := K) x
  let _ := actionLeftRightLinear (K := K) y
  let e := E.asEquivalence
  let : E.inv.LaxRightLinear K := Canon.rightAdjointLaxRightLinear (F := E) e.toAdjunction
  have h : ∀ (n : M) (d : K), IsIso (μᵣ E.inv n d) := fun n d => by
    change IsIso (e.toAdjunction.homEquiv _ _ _)
    exact (e.unitIso.app (e.inverse.obj n ⊙ᵣ d) ≪≫ e.inverse.mapIso
      ((Functor.RightLinear.μᵣIso E (e.inverse.obj n) d).symm ≪≫
        (MonoidalRightAction.actionRight M d).mapIso (e.counitIso.app n))).isIso_hom
  let : E.inv.RightLinear K :=
    Canon.rightLinearOfIso (fun n d => @asIso _ _ _ _ (μᵣ E.inv n d) (h n d))
    (fun n _ _ f => μᵣ_naturality_right E.inv n f) (fun f d => μᵣ_naturality_left E.inv f d)
    (μᵣ_associativity E.inv) (μᵣ_unitality E.inv)
  exact ⟨TensorCat.rightLinearComp E.inv (MonoidalRightAction.actionLeft K y)⟩

end Generators

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S A}
  {B : Type u'} [Bicategory.{w, w'} B] {C₀ : Comparison P.complete B}

/-- Out of the identity of the vector spaces all 2-morphisms with a right generator are equal. -/
theorem eq_of_hasRightGenerator (hS : S.IsBrFus) {x : vectObj P C₀ ⟶ vectObj P C₀}
    {φ ψ : 𝟙 (vectObj P C₀) ⟶ x} (hφ : HasRightGenerator P φ) (hψ : HasRightGenerator P ψ) :
    φ = ψ := by
  obtain ⟨M, rfl, m, hm⟩ := hφ
  obtain ⟨N, rfl, n, hn⟩ := hψ
  let K := ((oneLabels P).label C₀ x).1.carrier
  have : (MonoidalRightAction.actionLeft K m).IsEquivalence := hm
  have : (MonoidalRightAction.actionLeft K n).IsEquivalence := hn
  obtain ⟨r⟩ := nonempty_rightLinear_generators (K := K) m n
  have hM := M.1.toBimodCatB.rightAction_bilinear.2 m
  have hN := N.1.toBimodCatB.rightAction_bilinear.2 n
  have : (MonoidalRightAction.actionLeft K m).asEquivalence.functor.Additive := hM.1
  have : (MonoidalRightAction.actionLeft K m).asEquivalence.functor.Linear k := hM.2.1
  have hI : IsCocontinuousLinear k (MonoidalRightAction.actionLeft K m).inv :=
    ⟨inferInstanceAs (MonoidalRightAction.actionLeft K m).asEquivalence.inverse.Additive,
      inferInstanceAs ((MonoidalRightAction.actionLeft K m).asEquivalence.inverse.Linear k),
      inferInstance⟩
  exact (oneLabels P).cellHom_injective C₀ (twoClass_eq_of_rightLinear hS P
    (E := (oneLabels P).label C₀ x)
    ((MonoidalRightAction.actionLeft K m).inv ⋙ MonoidalRightAction.actionLeft K n)
    (hI.comp k hN))

end BraidedDualizability.LevelOne
