import Canon.Lemmas.InfinityCat.CatElements.StrictDiagrams
import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# Triangles between edges of a strict diagram

Let the diagram of infinity-categories of a functor factor through a map `p`.  If the edge of a
morphism is coCartesian for `p`, then the functors of all morphisms over the same edge of the base
factor through that of the morphism.

## Main results

* `ComplementaryLemmas.exists_areNaturallyEquivalent_of_strictDiagram`
* `ComplementaryLemmas.exists_areNaturallyEquivalent_of_isCoCartesianEdge`
-/

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace ComplementaryLemmas

variable {I : Type} [Category.{0} I] {G : I ⥤ CatObj.{0}} {i j k : I} (f : i ⟶ j) (g : i ⟶ k)

/-- A triangle of infinity-categories between two edges of a strict diagram is a factorization. -/
theorem exists_areNaturallyEquivalent_of_strictDiagram (σ : CatInfty.{0} _⦋2⦌)
    (h₂ : CatInfty.{0}.δ 2 σ =
      (strictDiagram G).app (op ⦋1⦌) ⟨(ComposableArrows.mk₁ f : (nerve I) _⦋1⦌)⟩)
    (h₁ : CatInfty.{0}.δ 1 σ =
      (strictDiagram G).app (op ⦋1⦌) ⟨(ComposableArrows.mk₁ g : (nerve I) _⦋1⦌)⟩) :
    ∃ b : (G.obj j).carrier ⟶ (G.obj k).carrier, AreNaturallyEquivalent
      (show (G.obj i).carrier ⟶ (G.obj k).carrier from G.map g)
      ((show (G.obj i).carrier ⟶ (G.obj j).carrier from G.map f) ≫ b) := by
  have key {l : I} (e : i ⟶ l) : CatInfty.{0}.δ 0 ((strictDiagram G).app (op ⦋1⦌)
      ⟨(ComposableArrows.mk₁ e : (nerve I) _⦋1⦌)⟩) =
        (strictDiagram G).app (op ⦋0⦌) ⟨(ComposableArrows.mk₀ l : (nerve I) _⦋0⦌)⟩ :=
    (δ_naturality_apply (strictDiagram G) _ _).symm.trans (congrArg
      (fun x : (nerve I) _⦋0⦌ => (strictDiagram G).app (op ⦋0⦌) ⟨x⟩) (ComposableArrows.ext₀ rfl))
  obtain ⟨b, hb⟩ := Straightening.exists_arrowOfEdge_eq (C := CatObj.{0}) (CatInfty.{0}.δ 0 σ)
    ((SSet.δ_comp_δ_apply (Fin.zero_le (1 : Fin 2)) σ).symm.trans
      ((congrArg (CatInfty.{0}.δ 0) h₂).trans (key f)))
    ((SSet.δ_comp_δ_apply (le_refl (0 : Fin 2)) σ).symm.trans
      ((congrArg (CatInfty.{0}.δ 0) h₁).trans (key g)))
  obtain ⟨e, he₁, he₀⟩ := Straightening.exists_edge_of_arrowOfEdge_eq (C := CatObj.{0}) σ
    (f := G.map f) (g := b) (k := G.map g) ((congrArg Straightening.arrowOfEdge h₂).trans rfl) hb
      ((congrArg Straightening.arrowOfEdge h₁).trans rfl)
  exact ⟨b, CatTransfer.areNaturallyEquivalent_of_edge e he₁ he₀⟩

/-- **If the edge of a morphism is coCartesian for a map through which the diagram factors, then the
functors of the other morphisms over the same edge factor.** -/
theorem exists_areNaturallyEquivalent_of_isCoCartesianEdge {X S : SSet.{1}} {p : X ⟶ S}
    (c : SSet.uliftFunctor.{1, 0}.obj (nerve I) ⟶ X) (Θ : X ⟶ CatInfty.{0})
    (hΘ : c ≫ Θ = strictDiagram G)
    (hfg : (c ≫ p).app (op ⦋1⦌) ⟨(ComposableArrows.mk₁ f : (nerve I) _⦋1⦌)⟩ =
      (c ≫ p).app (op ⦋1⦌) ⟨(ComposableArrows.mk₁ g : (nerve I) _⦋1⦌)⟩)
    (hf : IsCoCartesianEdge p (c.app (op ⦋1⦌) ⟨(ComposableArrows.mk₁ f : (nerve I) _⦋1⦌)⟩)) :
    ∃ b : (G.obj j).carrier ⟶ (G.obj k).carrier, AreNaturallyEquivalent
      (show (G.obj i).carrier ⟶ (G.obj k).carrier from G.map g)
      ((show (G.obj i).carrier ⟶ (G.obj j).carrier from G.map f) ≫ b) := by
  let F₁ : nerve I _⦋1⦌ := ComposableArrows.mk₁ f
  let G₁ : nerve I _⦋1⦌ := ComposableArrows.mk₁ g
  have hs (e : nerve I _⦋1⦌) : X.δ 1 (c.app (op ⦋1⦌) ⟨e⟩) = c.app (op ⦋0⦌) ⟨(nerve I).δ 1 e⟩ :=
    (δ_naturality_apply c 1 ⟨e⟩).symm
  have hGF : (nerve I).δ 1 G₁ = (nerve I).δ 1 F₁ := ComposableArrows.ext₀ rfl
  obtain ⟨σ, h₂, h₁, -⟩ := hf.exists_two_simplex (c.app (op ⦋1⦌) ⟨G₁⟩)
    ((hs G₁).trans ((congrArg (fun x => c.app (op ⦋0⦌) ⟨x⟩) hGF).trans (hs F₁).symm))
    (S.σ 1 (p.app (op ⦋1⦌) (c.app (op ⦋1⦌) ⟨F₁⟩))) (SSet.δ_comp_σ_succ_apply (1 : Fin 2) _)
    ((SSet.δ_comp_σ_self_apply (1 : Fin 2) _).trans hfg)
  have hΘ' (e) : Θ.app (op ⦋1⦌) (c.app (op ⦋1⦌) e) = (strictDiagram G).app (op ⦋1⦌) e :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hΘ (op ⦋1⦌)) e
  exact exists_areNaturallyEquivalent_of_strictDiagram f g (Θ.app (op ⦋2⦌) σ)
    ((δ_naturality_apply Θ 2 σ).symm.trans ((congrArg (Θ.app (op ⦋1⦌)) h₂).trans (hΘ' _)))
    ((δ_naturality_apply Θ 1 σ).symm.trans ((congrArg (Θ.app (op ⦋1⦌)) h₁).trans (hΘ' _)))

end ComplementaryLemmas

end
