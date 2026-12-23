import Canon.Bridge.Proofs.Bordism.Unoriented.Functor
import Canon.Bridge.Proofs.HigherBord.Embedded.Ours
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.Comparison

/-!
# The functor from closed manifolds to bordisms in one direction, at the midpoints

Read in the other part of the library, closed manifolds and bordisms are, symmetric monoidally, the homotopy
category of bordisms in one direction over topological simplices, and a closed manifold or bordism
embedded between midpoints in a vertex of the tuples of bordisms goes to each element with the
restricted manifold and the same midpoints.

## Main definitions

* `HigherBord.IsRestrictedTo x p`: the element is the vertex, read over topological simplices.

## Main results

* `HigherBord.exists_equivalence_of_isEmbedded`.
-/

open CategoryTheory Simplicial Opposite Set
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

/-- The canonical isomorphisms of manifolds embedded at one midpoint follow the diffeomorphisms
over the embeddings. -/
theorem bordismFunctor_map_ofDiffeomorph_comp_midIso {d : ℕ}
    (hP : (PBordOfDim (d + 1) 1).IsSymmetricMonoidalNFoldSegalSpace) {M N : UnorientedBord d}
    (ψ : M.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ N.manifold.carrier)
    {x : ((segalSpaceOne d) _⦋0⦌) _⦋0⦌} {a : M.manifold.carrier → ℕ → ℝ}
    {b : N.manifold.carrier → ℕ → ℝ} (h : IsMidSlice x M.manifold a)
    (h' : IsMidSlice x N.manifold b) (hab : b ∘ ψ = a) :
    (bordismFunctor hP).map (UnorientedBord.ofDiffeomorph ψ) ≫ (midIso hP N x b h').hom =
      (midIso hP M x a h).hom :=
  (Category.assoc _ _ _).symm.trans (congrArg (fun g ↦ CategoryStruct.comp g _)
    (map_ofDiffeomorph_comp (bordismFunctorIso hP) (bordismFunctor_map_comp_iso hP) ψ
      (h.isThickening_midEnd (IntervalGrid.within_refl _))
      (h'.isThickening_midEnd (IntervalGrid.within_refl _)) hab))

end Canon.Bordism

namespace HigherBord

attribute [local instance] Canon.Bordism.kanComplex_segalSpaces_pBordOfDim

variable {k n : ℕ}

/-- The element `x` of the bordisms in one direction over topological simplices has the manifold
of the vertex `p` of the tuples, restricted, and the midpoints of its first and last intervals. -/
def IsRestrictedTo {a : Fin 1 → ℕ} (x : Canon.Bordism.BordismFamilyOfDim n 1 1 a 0)
    {K : (Fin (1 + 0) → SimplexCategory)ᵒᵖ}
    (p : (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).obj K) _⦋0⦌) : Prop :=
  x.part 0 = restrictStd (PBordGamma.total p 0) ∧
    ((x.intervals 0).lo 0 (stdSimplex.vertex 0) + (x.intervals 0).hi 0 (stdSimplex.vertex 0)) / 2 =
      PBordGamma.midpoint p (Fin.addNat 0 0) 0 ∧
    ((x.intervals 0).lo (Fin.last (a 0)) (stdSimplex.vertex 0) +
        (x.intervals 0).hi (Fin.last (a 0)) (stdSimplex.vertex 0)) / 2 =
      PBordGamma.midpoint p (Fin.addNat 0 0) (Fin.last _)

/-- For `n = k + 1` there is a symmetric monoidal equivalence from closed `k`-manifolds and classes
of bordisms to the homotopy category of `n`-dimensional bordisms in one direction, which sends
manifolds and bordisms embedded between midpoints to the restricted elements, compatibly with
diffeomorphisms over the embeddings. -/
theorem exists_equivalence_of_isEmbedded (hn : n = k + 1)
    (hP : (Canon.PBordOfDim n 1).IsSymmetricMonoidalNFoldSegalSpace) :
    ∃ F : Unoriented.BordismB.ClosedManifold k ⥤ (Canon.PBordOfDim n 1).HomotopyCategory hP,
      F.IsEquivalence ∧ Nonempty F.Braided ∧
      ∃ η : ∀ (M : Unoriented.BordismB.ClosedManifold k)
          (x : (((Canon.PBordOfDim n 1).segalSpaces.obj (Canon.SegalGamma.mk 1)) _⦋0⦌) _⦋0⦌)
          (j : M.carrier → TotalInf (1 + 0) 0),
          (∃ K, ∃ p : (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).obj K) _⦋0⦌,
            IsRestrictedTo (n := n) x p ∧ PBordGamma.IsEmbeddedClosedManifold p M j) →
          (F.obj M ≅ ⟨x⟩),
        (∀ (M N : Unoriented.BordismB.ClosedManifold k)
            (φ : M.carrier ≃ₘ^∞⟮𝓡 k, 𝓡 k⟯ N.carrier)
            (x : (((Canon.PBordOfDim n 1).segalSpaces.obj (Canon.SegalGamma.mk 1)) _⦋0⦌) _⦋0⦌)
            (j : M.carrier → TotalInf (1 + 0) 0) (j' : N.carrier → TotalInf (1 + 0) 0) (h) (h'),
            j' ∘ φ = j →
            F.map (Unoriented.BordismB.Hom.mk (Unoriented.BordismB.ofDiffeo φ)) ≫
              (η N x j' h').hom = (η M x j h).hom) ∧
        ∀ (M N : Unoriented.BordismB.ClosedManifold k) (W : Unoriented.BordismB M N)
          (v : (((Canon.PBordOfDim n 1).segalSpaces.obj (Canon.SegalGamma.mk 1)) _⦋1⦌) _⦋0⦌)
          (J : W.carrier → TotalInf (1 + 0) 0) (K : (Fin (1 + 0) → SimplexCategory)ᵒᵖ)
          (q : (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).obj K) _⦋0⦌) (h₀) (h₁),
          IsRestrictedTo (n := n) v q →
          PBordGamma.IsEmbeddedBordism q (Fin.addNat 0 0)
            (PBordGamma.midpoint q (Fin.addNat 0 0) 0)
            (PBordGamma.midpoint q (Fin.addNat 0 0) (Fin.last _)) W J →
          F.map (Unoriented.BordismB.Hom.mk W) ≫
              (η N ((((Canon.PBordOfDim n 1).segalSpaces.obj (Canon.SegalGamma.mk 1)).vertexMap
                ⦋1⦌ 1).app (op ⦋0⦌) v) (J ∘ W.outEnd) h₁).hom =
            (η M ((((Canon.PBordOfDim n 1).segalSpaces.obj (Canon.SegalGamma.mk 1)).vertexMap
                ⦋1⦌ 0).app (op ⦋0⦌) v) (J ∘ W.inEnd) h₀).hom ≫
              Canon.SimplicialSpace.HomotopyCategory.imageEdge
                (hP.isSegalSpace_segalSpaces (Canon.SegalGamma.mk 1))
                ((Canon.GammaSpace.segalSpacesMap (𝟙 (Canon.PBordOfDim n 1))).app
                  (Canon.SegalGamma.mk 1)) v := by
  subst hn
  open Canon.Bordism in
  have hB : (bordismFunctor hP).IsEquivalence :=
    { faithful := faithful_of_isEdgeIn (G := bordismFunctor hP) (bordismFunctorIso hP)
        (bordismFunctor_map_comp_iso hP) fun _ _ _ _ _ _ _ _ ↦ isEquivalent_of_isEdgeIn
      full := full_of_thickeningObjIso (G := bordismFunctor hP) (bordismFunctorIso hP)
        (bordismFunctor_map_comp_iso hP)
        fun M _ _ _ tx ty ↦ congrArg Iso.hom (bordismFunctorIso_trans hP M tx ty)
      essSurj := essSurj_of_isThickening (G := bordismFunctor hP) (bordismFunctorIso hP) }
  obtain ⟨hb, -⟩ := Canon.Bordism.isBordismCompatible_of_imageEdge
    (Canon.Bordism.bordismFunctorIso hP)
    (fun M _ _ _ _ t t' ↦
      (congrArg Iso.hom (Canon.Bordism.bordismFunctorIso_trans hP M t t')).symm)
    (Canon.Bordism.bordismFunctor_map_comp_iso hP)
  refine ⟨Unoriented.BordismB.toUnorientedBord k ⋙ Canon.Bordism.bordismFunctor hP,
    inferInstance, ⟨inferInstance⟩, fun M x j h ↦
      Canon.Bordism.midIso hP ⟨M.toOther⟩ x (fun m ↦ (j m).1) ?_,
    fun M N φ x j j' h h' hφ ↦ ?_, fun M N W v J K q h₀ h₁ hv hW ↦ ?_⟩
  · obtain ⟨K, p, ⟨hx, hc, -⟩, hj⟩ := h
    refine hj.isMidSlice ?_ hx
    rw [← hc]
    show (_ + _) / 2 = (_ + _) / 2
    rw [Canon.Bordism.eq_vertex_zero default]
    rfl
  · refine (congrArg (fun g ↦ (Canon.Bordism.bordismFunctor hP).map g ≫ _)
      (Unoriented.BordismB.Hom.toOther_ofDiffeo φ)).trans ?_
    exact Canon.Bordism.bordismFunctor_map_ofDiffeomorph_comp_midIso hP
      (M := ⟨M.toOther⟩) (N := ⟨N.toOther⟩) φ _ _ (funext fun m ↦ congrArg Prod.fst (congrFun hφ m))
  · obtain ⟨hv', hc₀, hc₁⟩ := hv
    exact (hW.isSlabEmbedding hc₀ hc₁ hv').bordismFunctor_map_comp_midIso hP (M := ⟨M.toOther⟩)
      (N := ⟨N.toOther⟩) _ _

end HigherBord
