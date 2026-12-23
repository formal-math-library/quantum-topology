/-
The cocone of families of discs of the half plane in the category itself.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Value
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternValueOneDisc
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Criterion.Universal
import Canon.TensorCat.Ribbon

/-!
# The cocone of the half plane

A balanced braided category gives a cocone on the surface of the pattern without handles whose
value at one disc is the identity: the cocone of the pattern in modules over the unit, forgotten.

## Main definitions

* `FactorizationHomology.Bridge.HalfPlane.cocone`: the cocone.
* `HalfPlane.coconeOneDiscIso`: its value at one disc.
-/

open CategoryTheory Limits MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

universe w v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]

/-- A twist as a balancing. -/
@[instance_reducible]
def balancedOfTwist (θ : 𝟭 A ≅ 𝟭 A) (h : TensorCat.IsTwist θ) : BalancedBraided A where
  twist X := θ.app X
  twist_naturality f := θ.hom.naturality f
  twist_tensor := h

/-- The unit algebra. -/
abbrev unitMon : Mon A := Mon.trivial A

omit [BraidedCategory A] in
/-- A module over the unit is acted on by the unitor. -/
theorem action_eq_leftUnitor (M : (actionMonad (unitMon (A := A)) A).Algebra) :
    M.a = (λ_ M.A).hom := by
  have h : ((λ_ M.A).inv ≫ 𝟙 (𝟙_ A) ▷ M.A) ≫ M.a = 𝟙 M.A := M.unit
  rw [id_whiskerRight, Category.comp_id] at h
  exact (Iso.inv_comp_eq _).1 h |>.trans (Category.comp_id _)

/-- Forgetting the action of the unit is full. -/
instance : (actionMonad (unitMon (A := A)) A).forget.Full where
  map_surjective {M N} f := ⟨⟨f, by
    show 𝟙_ A ◁ f ≫ N.a = M.a ≫ f
    rw [action_eq_leftUnitor, action_eq_leftUnitor]
    exact leftUnitor_naturality f⟩, rfl⟩

/-- Every object is acted on by the unit. -/
instance : (actionMonad (unitMon (A := A)) A).forget.EssSurj where
  mem_essImage X := ⟨(freeModule unitMon).obj X, ⟨λ_ X⟩⟩

/-- Forgetting the action of the unit is an equivalence. -/
instance : (actionMonad (unitMon (A := A)) A).forget.IsEquivalence where

variable [BalancedBraided A]

/-- No handles jump. -/
abbrev noJumps : Fin 0 → (freeModule (unitMon (A := A)) ≅ freeModule unitMon) :=
  fun i => i.elim0

omit [BalancedBraided A] in
/-- Their exchange is vacuous. -/
theorem jumpsExchange_noJumps : pattern.JumpsExchange (noJumps (A := A)) := by
  exact ⟨fun p => p.elim0, fun p => p.elim0⟩

variable (k : Type w) [CommRing k] [Preadditive A] [Linear k A] [MonoidalPreadditive A]
  [MonoidalLinear k A] [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]

/-- Forgetting the action of the unit is linear. -/
instance : (actionMonad (unitMon (A := A)) A).forget.Linear k where

/-- The cocone. -/
def cocone : DiscCocone k A A orientation :=
  (pattern.patternCocone k jumpsExchange_noJumps (fun i => i.elim0) (fun i => i.elim0)).postcomp
    (actionMonad (unitMon (A := A)) A).forget

/-- Its value at one disc. -/
def coconeOneDiscIso (e : DiscEmbeddings orientation 1) : (cocone (A := A) k).oneDisc e ≅ 𝟭 A :=
  Functor.isoWhiskerLeft (DiscTuple.update (fun _ => 𝟙_ A) 0)
    (Functor.isoWhiskerRight (GluingPattern.oneDiscValueIso jumpsExchange_noJumps e)
      (actionMonad (unitMon (A := A)) A).forget) ≪≫
    NatIso.ofComponents (fun x => (λ_ ((DiscTuple.update (fun _ : Fin 1 => 𝟙_ A) 0).obj x 0) ≪≫
      eqToIso (by simp [DiscTuple.update]) : _ ≅ x)) fun {x y} f => by
      show 𝟙_ A ◁ ((DiscTuple.update (fun _ : Fin 1 => 𝟙_ A) 0).map f 0) ≫ (λ_ _).hom ≫
          eqToHom (show (DiscTuple.update (fun _ : Fin 1 => 𝟙_ A) 0).obj y 0 = y by
            simp [DiscTuple.update]) =
        ((λ_ _).hom ≫ eqToHom (show (DiscTuple.update (fun _ : Fin 1 => 𝟙_ A) 0).obj x 0 = x by
            simp [DiscTuple.update])) ≫ f
      rw [leftUnitor_naturality_assoc]
      simp [DiscTuple.update]
      exact congrArg (fun g => _ ≫ _ ≫ g) ((congrArg (f ≫ ·) (eqToHom_trans _ _)).trans
        (Category.comp_id f))

end FactorizationHomology.Bridge.HalfPlane

end
