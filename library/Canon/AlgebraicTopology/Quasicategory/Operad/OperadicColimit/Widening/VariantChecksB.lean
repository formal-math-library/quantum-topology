import Canon.AlgebraicTopology.Quasicategory.Operad.MonoidalStructure
import Canon.AlgebraicTopology.Quasicategory.Algebra.LeftModule.Free
import Canon.AlgebraicTopology.Quasicategory.Operad.TensK
import Canon.AlgebraicTopology.Quasicategory.Operad.Generalized
import Canon.AlgebraicTopology.Quasicategory.Operad.OperadicColimit

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

noncomputable section

namespace SSet

variable {K X C O M : SSet.{u}}

/-- Earlier form of `IsOperadicLeftKanExtension`, kept for reference: for `B ∈ B^⊗` and
`K = (M^⊗_act)_{/B} ×_{M^⊗} A^⊗` (the universal source cone `k`), `F ∘ k : K▷ → C^⊗` is an
operadic `q`-colimit diagram. It omits the condition that `F` be a map of generalized
∞-operads. -/
def IsOperadicLeftKanExtensionOld (pO : O ⟶ finPointedNerve.{u}) (q : C ⟶ O)
    (p : M ⟶ finPointedNerve.{u} ⊗ Δ[1]) (F : M ⟶ C) : Prop :=
  ∀ B : M _⦋0⦌, (p ≫ snd _ _).app _ B = stdSimplex.obj₀Equiv.symm 1 →
    ∀ (K : SSet.{u}) (k : rightCone K ⟶ M), IsSourceCone p B k →
      (∀ (K' : SSet.{u}) (k' : rightCone K' ⟶ M), IsSourceCone p B k' →
        ∃! g : K' ⟶ K, rightConeFunctor.map g ≫ k = k') →
      ∀ k' : rightCone K ⟶ (activeSubcategory (q ≫ pO) : SSet.{u}),
        k' ≫ (activeSubcategory (q ≫ pO)).ι = k ≫ F → IsOperadicColimitDiagram pO q k'

namespace OldBody

/-- For the identity fibration `q = id`, every active diagram is a weak operadic colimit
diagram (`SSet.IsWeakOperadicColimit`, the join-lifting form of HA 3.1.1.2). -/
theorem isWeakOperadicColimit_id_joinLifting (pO : O ⟶ finPointedNerve.{u})
    (p : rightCone K ⟶ (activeSubcategory (𝟙 O ≫ pO) : SSet.{u})) :
    IsWeakOperadicColimit pO (𝟙 O) p := by
  intro n a g _ _ hg
  have hle : Subcomplex.range (g ≫ (activeSubcategory pO).ι) ≤
      activeSubcategory (𝟙 O ≫ pO) := by
    rw [Category.id_comp]
    rintro _ _ ⟨x, rfl⟩
    exact (g.app _ x).2
  refine ⟨Subcomplex.lift _ hle, ?_, ?_⟩
  · rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι, hg, Category.comp_id]
  · rw [Category.comp_id, Subcomplex.lift_ι]

/-- For the identity fibration `q = id`, every active diagram is an operadic colimit diagram. -/
theorem isOperadicColimitDiagram_id (pO : O ⟶ finPointedNerve.{u})
    (p : rightCone K ⟶ (activeSubcategory (𝟙 O ≫ pO) : SSet.{u})) :
    IsOperadicColimitDiagram pO (𝟙 O) p :=
  fun _ T _ => isWeakOperadicColimit_id_joinLifting pO (p ≫ T)

end OldBody

open OldBody

/-- As it stood:
If `B^⊗` has no objects, every `F` is an operadic `q`-left Kan extension. -/
theorem isOperadicLeftKanExtension_of_target_empty_old (pO : O ⟶ finPointedNerve.{u})
    (q : C ⟶ O) (p : M ⟶ finPointedNerve.{u} ⊗ Δ[1]) (F : M ⟶ C)
    (h : ∀ B : M _⦋0⦌, (p ≫ snd _ _).app _ B ≠ stdSimplex.obj₀Equiv.symm 1) :
    IsOperadicLeftKanExtensionOld pO q p F :=
  fun B hB => absurd hB (h B)

/-- Earlier form, kept for reference: for the identity fibration `q = id`, every `F` satisfies
`IsOperadicLeftKanExtensionOld`, since each lift `k'` of `F ∘ k` is an operadic colimit
diagram. -/
theorem isOperadicLeftKanExtension_id_old (pO : O ⟶ finPointedNerve.{u})
    (p : M ⟶ finPointedNerve.{u} ⊗ Δ[1]) (F : M ⟶ O) :
    IsOperadicLeftKanExtensionOld pO (𝟙 O) p F := fun _ _ _ _ _ _ k' _ =>
  isOperadicColimitDiagram_id pO k'

end SSet
