import Canon.Lemmas.Bordism.Higher.StrStabilize
import Canon.Lemmas.AdditionalLemmas.StrSegal.Basic
import Canon.Lemmas.AdditionalLemmas.StrSegal.Glue
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Structured bordisms embedded in `ℝ^∞` as a colimit

The families of bordisms with an `(X, E)`-structure embedded in `ℝ^∞ × ℝ^d` are the colimit of the
families embedded in `ℝ^r × ℝ^d`.

## Main definitions

* `AdditionalLemmas.StrSegal.stableCocone F E n d`: the families embedded in `ℝ^∞ × ℝ^d` beneath the
  sequence of those embedded in `ℝ^r × ℝ^d`.

## Main results

* `AdditionalLemmas.StrSegal.nonempty_isColimit_stableCocone`: they are the colimit.
-/

open CategoryTheory Opposite Bundle HigherBord Limits

namespace AdditionalLemmas.StrSegal

variable {X : Type} [TopologicalSpace X] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

variable {F E} in
/-- Adding a coordinate commutes with the spatial structure maps. -/
theorem stabilize_spatial {r n d l m : ℕ} {k : Fin d → ℕ} (f : Fin (m + 1) → Fin (l + 1))
    (σ : StrSimplex F E r n d k l) : (σ.spatial f).stabilize = σ.stabilize.spatial f :=
  ext_graphInf rfl <| by
    rw [StrSimplex.graphInf_stabilize, StrSimplex.graphInf_spatial, StrSimplex.graphInf_spatial,
      StrSimplex.graphInf_stabilize]

variable {F E} in
/-- Adding a coordinate commutes with the selection of intervals. -/
theorem stabilize_reindex {r n d l : ℕ} {k k' : Fin d → ℕ}
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (σ : StrSimplex F E r n d k l) :
    (σ.reindex g).stabilize = σ.stabilize.reindex g :=
  ext_graphInf rfl <| by
    rw [StrSimplex.graphInf_stabilize, StrSimplex.graphInf_reindex, StrSimplex.graphInf_reindex,
      StrSimplex.graphInf_stabilize]
    rfl

/-- The structured bordisms in `ℝ^r × ℝ^d` as structured bordisms in `ℝ^(r+1) × ℝ^d`. -/
noncomputable def ambientStep (r n d : ℕ) : PBordStrV F E r n d ⟶ PBordStrV F E (r + 1) n d where
  app K :=
    { app := fun L => TypeCat.ofHom StrSimplex.stabilize
      naturality := fun L L' m => by
        ext σ : 3
        exact stabilize_spatial m.unop.toOrderHom σ }
  naturality K K' g := by
    ext L σ : 4
    exact stabilize_reindex (fun i => (g.unop i).toOrderHom) σ

/-- A family of structured bordisms embedded in `ℝ^r × ℝ^d` as one embedded in `ℝ^∞ × ℝ^d`. -/
noncomputable def toPBordStr (r n d : ℕ) : PBordStrV F E r n d ⟶ PBordStr F E n d where
  app K :=
    { app := fun L => TypeCat.ofHom fun σ => ⟨(σ.I, σ.graphInf), r, σ, rfl, rfl⟩
      naturality := fun L L' m => by
        ext σ : 3
        exact Subtype.ext (Prod.ext rfl (σ.graphInf_spatial m.unop.toOrderHom)) }
  naturality K K' g := by
    ext L σ : 4
    exact Subtype.ext (Prod.ext rfl (σ.graphInf_reindex _))

/-- The families of structured bordisms embedded in `ℝ^∞ × ℝ^d` beneath the sequence of those
embedded in `ℝ^r × ℝ^d`. -/
noncomputable def stableCocone (n d : ℕ) :
    Cocone (Functor.ofSequence fun r => ambientStep F E r n d) where
  pt := PBordStr F E n d
  ι := NatTrans.ofSequence (fun r => toPBordStr F E r n d) fun r => by
    rw [Functor.ofSequence_map_homOfLE_succ]
    refine Eq.trans ?_ (Category.comp_id _).symm
    ext K L σ : 6
    exact Subtype.ext (Prod.ext rfl σ.graphInf_stabilize)

variable {F E} {n d : ℕ}

/-- **The families of structured bordisms embedded in `ℝ^∞ × ℝ^d` are the colimit** of those
embedded in `ℝ^r × ℝ^d`. -/
theorem nonempty_isColimit_stableCocone (K : (Fin d → SimplexCategory)ᵒᵖ) :
    Nonempty (IsColimit (((evaluation _ _).obj K).mapCocone (stableCocone F E n d))) := by
  refine ⟨evaluationJointlyReflectsColimits _ fun L =>
    Types.FilteredColimit.isColimitOf' _ _ (fun p => ?_) fun r σ τ h => ⟨r, 𝟙 r, congrArg _ ?_⟩⟩
  · obtain ⟨r, σ, hI, hG⟩ := p.2
    exact ⟨r, σ, Subtype.ext (Prod.ext hI.symm hG.symm)⟩
  · have h' := congrArg Subtype.val h
    exact ext_graphInf (congrArg Prod.fst h') (congrArg Prod.snd h')

end AdditionalLemmas.StrSegal
