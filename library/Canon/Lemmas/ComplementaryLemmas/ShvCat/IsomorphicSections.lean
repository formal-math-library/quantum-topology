import Canon.Lemmas.InfinityCat.CatTransfer.EdgeEnds
import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionFamilies
import Canon.Lemmas.IntegralTransform.TotalisationConservative

/-!
# Isomorphic coCartesian sections over one parameter

## Main results

* `ComplementaryLemmas.vertexIso_iff_exists_homotopy`: two coCartesian sections over one vertex of the
  parameters are isomorphic exactly when a homotopy over the base with invertible values joins them.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace ComplementaryLemmas

variable {A X S Z : SSet.{u}} {q : X ⟶ S} {g : A ⊗ Z ⟶ S} {t : Z _⦋0⦌}

/-- **Two coCartesian sections over one vertex of the parameters are isomorphic exactly when a
homotopy over the base with invertible values joins them.** -/
theorem vertexIso_iff_exists_homotopy [Quasicategory S] [Quasicategory Z] [InnerFibration q]
    {x y : (fibre (coCartesianSectionsProj q g) t : SSet.{u}) _⦋0⦌} :
    SSet.VertexIso _ x y ↔ ∃ h : A ⊗ Δ[1] ⟶ X, ι₀ ≫ h = (homVertexEquiv A X).symm x.1.1.1 ∧
      ι₁ ≫ h = (homVertexEquiv A X).symm y.1.1.1 ∧
        h ≫ q = fst _ _ ≫ (homVertexEquiv A X).symm x.1.1.1 ≫ q ∧
          IsInvertibleTransformation h := by
  have := quasicategory_of_innerFibration q
  have hp : InnerFibration (coCartesianSectionsProj q g) :=
    innerFibration_familiesProj inferInstance
  have := quasicategory_coCartesianSections_of_innerFibration q g
  have := quasicategory_fibre (coCartesianSectionsProj q g) t
  let F : SSet.{u} := fibre (coCartesianSectionsProj q g) t
  let π : F ⟶ (ihom A).obj X :=
    (fibre (coCartesianSectionsProj q g) t).ι ≫ (coCartesianSections q g).ι ≫ fst _ _
  have hπ (e : F _⦋1⦌) : fibreSections.family (SSet.yonedaEquiv.symm e) =
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (π.app _ e)) := by
    rw [← InfinityCat.yonedaEquiv_symm_app]
    rfl
  have hk (e : F _⦋1⦌) (k : A _⦋0⦌) :
      SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫
        fibreSections.family (SSet.yonedaEquiv.symm e)) =
          (coCartesianSectionsEval q g k).app _ e.1 := by
    have h : lift (SSet.const k) (𝟙 Δ[1]) ≫ fibreSections.family (SSet.yonedaEquiv.symm e) =
        SSet.yonedaEquiv.symm e ≫ Subcomplex.ι _ ≫ coCartesianSectionsEval q g k := by
      rw [fibreSections.family, MonoidalClosed.uncurry_natural_left, coCartesianSectionsEval,
        lift_whiskerLeft_assoc, Category.id_comp, comp_lift_assoc, comp_lift_assoc,
        SSet.comp_const, SSet.comp_const, Category.comp_id]
    rw [h, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have hs (z : F _⦋0⦌) : (homVertexEquiv A X).symm (π.app _ z) =
      lift (𝟙 A) (SSet.const z) ≫ fibreSections.family (𝟙 F) := by
    rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry]
    rfl
  have hsq (z : F _⦋0⦌) : (homVertexEquiv A X).symm (π.app _ z) ≫ q =
      lift (𝟙 A) (SSet.const t) ≫ g := by
    rw [hs, Category.assoc, fibreSections.family_over, lift_fst_assoc, Category.id_comp]
  have hinj {z w : F _⦋0⦌} (h : (homVertexEquiv A X).symm (π.app _ z) =
      (homVertexEquiv A X).symm (π.app _ w)) : z = w :=
    Subtype.ext (Subtype.ext (Prod.ext ((homVertexEquiv A X).symm.injective h)
      (((vertex_mem_fibre_iff _ _ _).1 z.2).trans ((vertex_mem_fibre_iff _ _ _).1 w.2).symm)))
  have hc (z : F _⦋0⦌) (e : A _⦋1⦌) :
      IsCoCartesianEdge q (((homVertexEquiv A X).symm (π.app _ z)).app _ e) := by
    rw [hs, NatTrans.comp_app_apply, lift_id_const_app_one]
    exact fibreSections.isCoCartesianEdge_family (𝟙 F) e z
  constructor
  · rintro ⟨i⟩
    obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i
    have he' := CatTransfer.homVertexEquiv_symm_ends (e.map π)
    have h₀ := (congrArg (ι₀ ≫ ·) (hπ e.edge)).trans he'.1
    have h₁ := (congrArg (ι₁ ≫ ·) (hπ e.edge)).trans he'.2
    refine ⟨_, h₀, h₁, (fibreSections.family_over _).trans (congrArg (fst _ _ ≫ ·) (hsq x).symm),
      fun k => isInvertibleEdge_of_edge_eq
        (f := e.map (Subcomplex.ι _ ≫ coCartesianSectionsEval q g k)) (hk e.edge k).symm (he.map _)⟩
  · rintro ⟨h, h₀, h₁, hq, hh⟩
    obtain ⟨φ, rfl⟩ := fibreSections.exists_family_eq (g := g) (t := t) h
      (hq.trans (congrArg (fst _ _ ≫ ·) (hsq x))) fun e v => by
        obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
        have hi : IsCoCartesianEdge q
            ((lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ h).app _ e) := by
          fin_cases i
          exacts [h₀ ▸ hc x e, h₁ ▸ hc y e]
        rwa [NatTrans.comp_app_apply, lift_id_const_app_one] at hi
    obtain ⟨e, rfl⟩ := SSet.yonedaEquiv.symm.surjective φ
    have he := CatTransfer.homVertexEquiv_symm_ends ((Edge.mk' e).map π)
    let ε : Edge x y := Edge.mk e
      (hinj (he.1.symm.trans ((congrArg (ι₀ ≫ ·) (hπ e)).symm.trans h₀)))
      (hinj (he.2.symm.trans ((congrArg (ι₁ ≫ ·) (hπ e)).symm.trans h₁)))
    have hι : (coCartesianSectionsProj q g).app _ e.1 = Z.σ 0 t :=
      (congrArg (fun f => f.app _ e) (fibre_ι_comp (coCartesianSectionsProj q g) t)).trans
        (const_app_one t e)
    have hε := isInvertibleEdge_coCartesianSections_of_forall (ε.map (Subcomplex.ι _)) hι fun k =>
      hk e k ▸ (isInvertibleEdge_iff_edge _).1 (hh k)
    obtain ⟨e', he', hi⟩ := exists_invertible_fibre_edge ((isInvertibleEdge_iff_edge _).2 hε) hι
    exact nonempty_hoIso_of_edge ε
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' e') (Subtype.ext he') hi)

end ComplementaryLemmas
