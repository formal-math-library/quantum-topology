/-
Composites of bimodule categories restricted along monoidal functors.
-/
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Restrict
import Canon.Lemmas.PrTensor.Bimodule

/-!
# Composites of restricted bimodule categories

* `BraidedDualizability.TensBridge.nonempty_composite_restrictLeft`: restriction of the left
  action passes to composites.
* `BraidedDualizability.TensBridge.nonempty_composite_restrictLeft_regular`: the bimodule
  category of a functor composed with `N` is the restriction of `N`.
-/

namespace BraidedDualizability.TensBridge

open CategoryTheory MonoidalCategory PrTensor TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.OplaxLeftLinear
  Functor.LaxRightLinear Functor.OplaxRightLinear

universe u

variable {k : Type u} [Field k] {C D E X : TensCat k}
variable {F : C.carrier ⥤ D.carrier} [F.Monoidal] {hF : IsCocontinuousLinear k F}

/-- A composite with the source action restricted is a composite of the restrictions. -/
theorem nonempty_composite_restrictLeft {M : BimodCatB D E} {N : BimodCatB E X}
    {Q : BimodCatB D X} (c : BimodCatB.Composite M N Q) :
    Nonempty (BimodCatB.Composite (restrictLeft F hF M) N (restrictLeft F hF Q)) := by
  let S : c.functor.BimoduleStructure D.carrier X.carrier := c.bimoduleStructure
  let G : TensorCat.BalancedFunctor k E.carrier (restrictLeft F hF M).carrier N.carrier
      (restrictLeft F hF Q).carrier := c.functor
  let sl : ∀ n : N.carrier, (G.functor.flip.obj n).LeftLinear C.carrier := fun n =>
    TensorCat.leftLinearOfLineator (G.functor.flip.obj n)
      (fun a (m : M.carrier) => (letI := S.1.1 n
        (Functor.LeftLinear.μₗIso (c.functor.functor.flip.obj n) (F.obj a) m).symm))
      (fun f m => (S.1.1 n).δₗ_naturality_left (F.map f) m)
      (fun a _ _ g => (S.1.1 n).δₗ_naturality_right (F.obj a) g)
      (fun a b (m : M.carrier) => by
        let := S.1.1 n
        change δₗ (c.functor.functor.flip.obj n) (F.obj (a ⊗ b)) m ≫ δ F a b ⊵ₗ _ ≫
            (αₗ (F.obj a) (F.obj b) _).hom =
          (c.functor.functor.flip.obj n).map (δ F a b ⊵ₗ m ≫ (αₗ (F.obj a) (F.obj b) m).hom) ≫
            δₗ (c.functor.functor.flip.obj n) (F.obj a) (F.obj b ⊙ₗ m) ≫
              F.obj a ⊴ₗ δₗ (c.functor.functor.flip.obj n) (F.obj b) m
        rw [Functor.map_comp, Category.assoc, ← δₗ_naturality_left_assoc]
        exact congrArg (_ ≫ ·) (δₗ_associativity _ _ _ _))
      (fun (m : M.carrier) => by
        let := S.1.1 n
        change δₗ (c.functor.functor.flip.obj n) (F.obj (𝟙_ C.carrier)) m ≫ η F ⊵ₗ _ ≫
            (λₗ[D.carrier] _).hom =
          (c.functor.functor.flip.obj n).map (η F ⊵ₗ m ≫ (λₗ[D.carrier] m).hom)
        rw [Functor.map_comp, ← δₗ_naturality_left_assoc]
        exact congrArg (_ ≫ ·) (δₗ_unitality_hom _ _))
  refine ⟨{ functor := G
            bimoduleStructure := ⟨(sl, fun m => S.1.2 m), ?_⟩
            isRelativeDeligneKellyProduct := c.isRelativeDeligneKellyProduct }⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := S.2
  exact ⟨fun a m _ _ g => h₁ (F.obj a) m g, h₂, fun a m n x => h₃ (F.obj a) m n x,
    fun a m b n => h₄ (F.obj a) m b n, h₅⟩

/-- The restricted regular bimodule category composed with `N` is the restriction of `N`. -/
theorem nonempty_composite_restrictLeft_regular (N : BimodCatB D E) :
    Nonempty (BimodCatB.Composite (restrictLeft F hF (BimodCatB.regular D)) N
      (restrictLeft F hF N)) :=
  nonempty_composite_restrictLeft (BimodCatB.Composite.ofLeftAction N)

end BraidedDualizability.TensBridge
