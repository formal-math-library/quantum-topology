import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.UniversalObject
import Canon.Lemmas.Checks.InfinityCat.SymmetricMonoidalOperad
import Canon.Lemmas.InfinityCat.PrLTensor.StableAlgebras
import Canon.Lemmas.InfinityCat.Proofs.FullSuboperadAlgebras

/-!
# Commutative algebras among presentable stable infinity-categories

The presentable stable infinity-categories and the functors of several variables between them that
preserve small colimits in each variable form an infinity-operad, a full suboperad of that of
presentable infinity-categories.  Its commutative algebras are the commutative algebras among all
presentable infinity-categories whose underlying infinity-category is stable.

## Main result

* `InfinityCat.PrLTensor.exists_iso_stableAlgebras`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

namespace InfinityCat.PrLTensor

/-- **Stable algebras.**  The commutative algebras among presentable infinity-categories whose
underlying infinity-category is stable are the commutative algebras in the full suboperad that the
stable ones span, the operad of presentable stable infinity-categories. -/
theorem exists_iso_stableAlgebras {D : Set (Color proj.{w, max u (w + 1)})}
    (hD : ∀ C : Color proj.{w, max u (w + 1)}, C ∈ D ↔ SSet.IsStableCategory
      (CatInfty.obj ((inclusion ≫ CatInftyTimes.product).app _ C.1)).obj) :
    ∃ e : commutativeAlgebras ((Published2.fullSuboperad proj D).ι ≫ proj) ≅
        (stableAlgebras.{w, max u (w + 1)} : SSet.{max u (w + 1) + 1}),
      e.hom ≫ stableAlgebras.ι ≫ (operadAlgebras (𝟙 NFin) proj).ι =
        (operadAlgebras (𝟙 NFin) ((Published2.fullSuboperad proj D).ι ≫ proj)).ι ≫
          (ihom NFin).map (Published2.fullSuboperad proj D).ι := by
  have := isSymmetricMonoidal_proj_max.{w, u}
  have hD' {c d : Color proj.{w, max u (w + 1)}} (g : Edge (X := (underlying proj).toSSet) c d)
      (hg : IsInvertibleEdge g) (hd : d ∈ D) : c ∈ D := by
    have h := (CatInfty.obj ((inclusion ≫ CatInftyTimes.product).app _ c.1)).property
    have h' := (CatInfty.obj ((inclusion ≫ CatInftyTimes.product).app _ d.1)).property
    obtain ⟨_, _, γ, h₁, h₂⟩ := CatTransfer.isEquivalence_functor
      ((hg.map (underlying proj).ι).map (inclusion ≫ CatInftyTimes.product))
    exact (hD c).2 (isStableCategory_of_isEquivalence (F := γ) ⟨‹_›, ‹_›, _, h₂.symm, h₁.symm⟩
      ((hD d).1 hd))
  have h := exists_iso_operadAlgebras_fullSuboperad
    (Checks.SymmetricMonoidalOperad.isInfinityOperad (p := 𝟙 NFin.{max u (w + 1) + 1}))
    (Checks.SymmetricMonoidalOperad.isInfinityOperad (p := proj.{w, max u (w + 1)})) hD'
  have hS : {A | ∀ c : Color (𝟙 NFin.{max u (w + 1) + 1}), ∃ d ∈ D,
      ((homVertexEquiv _ PrLTensor.{w, max u (w + 1)}).symm A.1).app _ c.1 = d.1} =
        {A : (operadAlgebras (𝟙 NFin.{max u (w + 1) + 1}) proj).toSSet _⦋0⦌ |
          SSet.IsStableCategory (CatInfty.obj (forgetAlgebra.app _ A)).obj} := by
    ext A
    have hA : IsOperadMap (𝟙 _) proj ((homVertexEquiv _ PrLTensor).symm A.1) :=
      (vertex_mem_fullSubcomplex_iff _).1 A.2.2
    have hv : (evalVertex PrLTensor (NFin.pt 1)).app _ A.1 =
        ((homVertexEquiv _ PrLTensor).symm A.1).app _ (NFin.pt 1) :=
      (congrArg _ (Equiv.apply_symm_apply _ A.1).symm).trans (evalVertex_homVertexEquiv _ _)
    have hf : forgetAlgebra.app _ A = (inclusion ≫ CatInftyTimes.product).app _
        (((homVertexEquiv _ PrLTensor).symm A.1).app _ (NFin.pt 1)) :=
      congrArg ((inclusion ≫ CatInftyTimes.product).app (op ⦋0⦌)) hv
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hf]
    refine ⟨fun h => ?_, fun h c => ?_⟩
    · obtain ⟨d, hd, e⟩ := h ⟨NFin.pt 1, (vertex_mem_fibre_iff _ _ _).2 rfl⟩
      exact e ▸ (hD d).1 hd
    · have hc : c.1 = NFin.pt 1 := (vertex_mem_fibre_iff _ _ _).1 c.2
      refine ⟨⟨_, (vertex_mem_fibre_iff _ _ _).2
        ((congrArg (fun φ => φ.app _ c.1) hA.1).trans hc)⟩, (hD _).2 ?_, rfl⟩
      change SSet.IsStableCategory (CatInfty.obj ((inclusion ≫ CatInftyTimes.product).app _
        (((homVertexEquiv _ PrLTensor).symm A.1).app _ c.1))).obj
      rwa [hc]
  rw [hS] at h
  exact h

end InfinityCat.PrLTensor
