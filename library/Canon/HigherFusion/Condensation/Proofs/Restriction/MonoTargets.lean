import Canon.HigherFusion.Condensation.Proofs.Existence.MonoBase

/-!
# Maps made monomorphisms, compatibly with restriction

A diagram embeds into an injectively fibrant diagram of contractible spaces, so maps out of it
into a given target become monomorphisms into a levelwise equivalent target, in a way which
remembers whether two of them agree on a part of the source.

## Main results

* `HigherFusion.Condensation.exists_monoTarget`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- The embedding of a diagram into the cofree diagram on its sets with one point added. -/
def toPointedCofreeDiagram (M : NUpleSimplicialSpace.{u} n) :
    M ⟶ cofreeDiagram fun c m => Option ((M.obj c).obj m) where
  app K :=
    { app := fun L => ↾fun x _ m f g => some ((M.map f).app m ((M.obj K).map g x))
      naturality := fun L L' θ => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        funext c m f g
        exact congrArg (fun t => some ((M.map f).app m t))
          (ConcreteCategory.congr_hom ((M.obj K).map_comp θ g) x).symm }
  naturality K K' φ := by
    ext L x
    funext c m f g
    refine congrArg some ?_
    exact congrFun (congrFun (congrFun (congrFun
      (ConcreteCategory.congr_hom (NatTrans.congr_app ((toCofreeDiagram M).naturality φ) L) x)
        c) m) f) g

/-- The embedding is a monomorphism. -/
theorem mono_toPointedCofreeDiagram (M : NUpleSimplicialSpace.{u} n) :
    Mono (toPointedCofreeDiagram M) := by
  have hm := mono_toCofreeDiagram M
  have : ∀ K, Mono ((toPointedCofreeDiagram M).app K) := fun K =>
    (NatTrans.mono_iff_mono_app _).2 fun L => (mono_iff_injective _).2 fun x y h => by
      refine (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1
        ((NatTrans.mono_iff_mono_app _).1 hm K) L) ?_
      funext c m f g
      exact Option.some_injective _ (congrFun (congrFun (congrFun (congrFun h c) m) f) g)
  exact NatTrans.mono_of_mono_app _

/-- **Monomorphisms, compatibly with restriction.** Over an injectively fibrant complete n-fold
Segal space there is a levelwise equivalent one into which the maps out of a given diagram lift
to monomorphisms, two of them that agree after restriction lifting to two that agree there. -/
theorem exists_monoTarget (M : NUpleSimplicialSpace.{u} n) {B : NUpleSimplicialSpace.{u} n}
    (hB : IsCompleteNFoldSegal B) (hB' : Canon.IsInjectivelyFibrant B) :
    ∃ (B' : NUpleSimplicialSpace.{u} n) (p : B' ⟶ B) (up : (M ⟶ B) → (M ⟶ B')),
      IsCompleteNFoldSegal B' ∧ Canon.IsInjectivelyFibrant B' ∧
        (∀ K, IsWeakEquivalence (p.app K)) ∧ (∀ φ, Mono (up φ) ∧ up φ ≫ p = φ) ∧
        ∀ (N : NUpleSimplicialSpace.{u} n) (ι : N ⟶ M) (φ ψ : M ⟶ B),
          ι ≫ φ = ι ≫ ψ → ι ≫ up φ = ι ≫ up ψ := by
  let A := cofreeDiagram fun c m => Option ((M.obj c).obj m)
  have hA : Canon.IsInjectivelyFibrant A := isInjectivelyFibrant_cofreeDiagram _
  have hBA : Canon.IsInjectivelyFibrant (B ⊗ A) := fun S T i hi hw v => by
    obtain ⟨v₁, h₁⟩ := hB' i hi hw (v ≫ fst B A)
    obtain ⟨v₂, h₂⟩ := hA i hi hw (v ≫ snd B A)
    exact ⟨lift v₁ v₂, CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, lift_fst, h₁]) (by rw [Category.assoc, lift_snd, h₂])⟩
  have hp : ∀ K, IsWeakEquivalence ((fst B A).app K) := fun K =>
    isWeakEquivalence_of_rlp_monomorphisms fun S T i hi => ⟨fun {g b} sq => by
      have : Mono i := hi
      obtain ⟨h, hh⟩ := exists_extension_cofreeDiagram_obj
        (fun c m => Option ((M.obj c).obj m)) K i (g ≫ (snd B A).app K)
      exact CommSq.HasLift.mk' ⟨lift (C := SSet.{u}) b h,
        CartesianMonoidalCategory.hom_ext _ _
          ((Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (lift_fst b h)).trans sq.w.symm))
          ((Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (lift_snd b h)).trans hh)),
        lift_fst b h⟩⟩
  refine ⟨B ⊗ A, fst B A, fun φ => lift φ (toPointedCofreeDiagram M), ?_, hBA, hp, fun φ => ?_,
    fun N ι φ ψ h => ?_⟩
  · exact (isCompleteNFoldSegal_iff_of_levelwise (fst B A) hBA.kanComplex_obj
      (fun K => hB.2.1 K.unop) hp).2 hB
  · have := mono_toPointedCofreeDiagram M
    exact ⟨mono_of_mono_fac (lift_snd φ (toPointedCofreeDiagram M)), lift_fst _ _⟩
  · rw [comp_lift, comp_lift, h]

end HigherFusion.Condensation
