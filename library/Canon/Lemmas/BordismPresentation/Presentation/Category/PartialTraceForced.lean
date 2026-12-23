/-
Transposition at pure tensors is a multiple of the partial trace.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Category.PureTranspose
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.Semisimple.Fusion
import Canon.Lemmas.Pivotal.DualFamily

/-!
# Transposition is a partial trace

Let `b` have scalar endomorphisms.  By the left Rigidity relation the transpose of
`G : u ⊗ b ⟶ u' ⊗ b` at pure tensors is, up to one scalar of `b`, the partial trace of `G` over
`b` for the pairing twisted by a twist `θ`, tensored with the identity.

* `CategoryOfModularObject.exists_transpose_eq_partialTrace`: this description.
-/

universe w v u

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod

namespace BordismPresentation

namespace CategoryOfModularObject

open FinSemisimpleLinCat DeligneSymMonBicat ModularObjectOfCategory TensorCat

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  [RightRigidCategory A.carrier] [MonoidalPreadditive A.carrier] [MonoidalLinear k A.carrier]
  (K : V.BraidedCells A) {Δ : A ⟶ V.monoidal.tensorObj A A}
  (adjm : K.m.functor ⊣ Δ.functor) (adjd : Δ.functor ⊣ K.m.functor)
  (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier)

omit [BraidedCategory A.carrier] [MonoidalPreadditive A.carrier]
  [MonoidalLinear k A.carrier] in
/-- A morphism of products factors through the dual of the second factor. -/
theorem eq_partialTrace_factor {u u' b : A.carrier} (G : u ⊗ b ⟶ u' ⊗ b) :
    G = ((ρ_ u).inv ≫ u ◁ η_ b (bᘁ : A.carrier) ≫ (α_ u b (bᘁ : A.carrier)).inv ≫
          G ▷ (bᘁ : A.carrier) ≫ (α_ u' b (bᘁ : A.carrier)).hom) ▷ b ≫
      ((α_ u' (b ⊗ (bᘁ : A.carrier)) b).hom ≫
        u' ◁ ((α_ b (bᘁ : A.carrier) b).hom ≫ b ◁ ε_ b (bᘁ : A.carrier) ≫ (ρ_ b).hom ≫
          (λ_ b).inv) ≫ (α_ u' (𝟙_ A.carrier) b).inv) ≫ (ρ_ u').hom ▷ b := by
  symm
  calc _ = 𝟙 _ ⊗≫ u ◁ η_ b (bᘁ : A.carrier) ▷ b ⊗≫
        (G ▷ ((bᘁ : A.carrier) ⊗ b) ≫ (u' ⊗ b) ◁ ε_ b (bᘁ : A.carrier)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ u ◁ (η_ b (bᘁ : A.carrier) ▷ b ⊗≫ b ◁ ε_ b (bᘁ : A.carrier)) ⊗≫
        G ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = G := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- By the left Rigidity relation the transpose at pure tensors is a multiple of the partial
trace. -/
theorem exists_transpose_eq_partialTrace
    (h : frobLeft K adjm ≫ frobLeftInvOf K adjd = 𝟙 _) {b : A.carrier}
    (hb : ∀ f : b ⟶ b, ∃ c : k, f = c • 𝟙 b) (hb0 : 𝟙 b ≠ 0) :
    ∃ c : k, ∀ {u u' : A.carrier} (G : u ⊗ b ⟶ u' ⊗ b),
      pureTranspose K adjm adjd G =
        V.box.pureHom
          (c • @Pivotal.rightPartialTrace A.carrier _ _ b (bᘁ : A.carrier) _
            (twistedPairing θ b) u u' G) (𝟙 b) := by
  let _ := twistedPairing θ b
  let E : (b ⊗ (bᘁ : A.carrier)) ⊗ b ⟶ 𝟙_ A.carrier ⊗ b :=
    (α_ b (bᘁ : A.carrier) b).hom ≫ b ◁ ε_ b (bᘁ : A.carrier) ≫ (ρ_ b).hom ≫ (λ_ b).inv
  obtain ⟨e, he, -⟩ := existsUnique_pureHom_id hb hb0 (pureTranspose K adjm adjd E)
  have h1 : Module.finrank k (b ⊗ (bᘁ : A.carrier) ⟶ 𝟙_ A.carrier) = 1 := by
    rw [Semisimple.finrank_tensor_hom_unit (bᘁ : A.carrier) b,
      Semisimple.finrank_end_eq_of_exactPairing b (bᘁ : A.carrier)]
    exact finrank_eq_one (𝟙 b) hb0 fun f => (hb f).imp fun _ hc => hc.symm
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (ε_ (bᘁ : A.carrier) b)
    (Semisimple.evaluation_ne_zero (bᘁ : A.carrier) b
      (Pivotal.id_ne_zero_dual b (bᘁ : A.carrier) hb0))).1 h1 e
  refine ⟨c, fun {u u'} G => ?_⟩
  let g := (ρ_ u).inv ≫ u ◁ η_ b (bᘁ : A.carrier) ≫ (α_ u b (bᘁ : A.carrier)).inv ≫
    G ▷ (bᘁ : A.carrier) ≫ (α_ u' b (bᘁ : A.carrier)).hom
  let M : (u' ⊗ (b ⊗ (bᘁ : A.carrier))) ⊗ b ⟶ (u' ⊗ 𝟙_ A.carrier) ⊗ b :=
    (α_ u' (b ⊗ (bᘁ : A.carrier)) b).hom ≫ u' ◁ E ≫ (α_ u' (𝟙_ A.carrier) b).inv
  have hM := pureTranspose_whiskerLeft K adjm adjd h u' E he
  calc pureTranspose K adjm adjd G
      = pureTranspose K adjm adjd ((g ⊗ₘ 𝟙 b) ≫ M ≫ ((ρ_ u').hom ⊗ₘ 𝟙 b)) := by
        rw [tensorHom_id, tensorHom_id]
        exact congrArg (pureTranspose K adjm adjd) (eq_partialTrace_factor G)
    _ = V.box.pureHom g (𝟙 b) ≫ V.box.pureHom (u' ◁ e) (𝟙 b) ≫
        V.box.pureHom (ρ_ u').hom (𝟙 b) := by rw [pureTranspose_natural, hM]
    _ = _ := by
        rw [← V.box.pureHom_comp, ← V.box.pureHom_comp, Category.comp_id, Category.comp_id]
        congr 1
        rw [← hc]
        simp only [g, Pivotal.rightPartialTrace, MonoidalLinear.whiskerLeft_smul,
          Linear.smul_comp, Linear.comp_smul, Category.assoc]

end CategoryOfModularObject

end BordismPresentation
