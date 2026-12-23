import Canon.Bridge.Proofs.HigherCat.Morita.UpleSpaces
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Composite
import Canon.InfinityCat.RelativeTensor

/-!
# Good relative tensor products and the uple space of composite algebras

Across a span of trivial fibrations to the relative nerve of an `E_n`-monoidal quasicategory,
good relative tensor products in one direction become bar colimits in that direction.  When
these pass to all directions and composite algebras of the relative nerve are the composite
sections, the uple spaces of composite algebras are uple Segal spaces.

## Main results

* `HigherCat.Bridge.exists_isAlgUple_isNUpleSegal`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat
open Canon (NerveSection MultiSimplex relativeNerve)

namespace HigherCat.Bridge

variable {n : ℕ}

/-- A map over the base into a relative nerve is that of a section. -/
theorem exists_section_of_over {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}
    {I : Fin n → SimplexCategory} (M : NDelta.over.{u} I ⟶ relativeNerve F)
    (hM : M ≫ diagramBase F = NDelta.overProj.{u} I) :
    ∃ s : NerveSection (nerveMap (Over.forget (I : MultiSimplex n)).op) F,
      (overChainIso I).hom ≫ (Canon.RelativeNerve.sectionEquiv s).1 = M := by
  refine ⟨Canon.RelativeNerve.sectionEquiv.symm ⟨(overChainIso I).inv ≫ M, fun m x => ?_⟩, ?_⟩
  · exact congrArg (fun y : ComposableArrows (DeltaN.{u} n)ᵒᵖ m.unop.len => y ⋙ (downFunctor n).op)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hM m) ((overChainIso I).inv.app m x))
  · rw [Equiv.apply_symm_apply, Iso.hom_inv_id_assoc]

variable {C E : SSet.{u}} {p : C ⟶ NDelta.{u} n} [SSet.InnerFibration p]
  (D : Canon.EnMonoidalQuasicategory.{u} n) {φ : E ⟶ C} {ψ : E ⟶ relativeNerve D.diagram}

/-- Good relative tensor products in one direction make the spaces of composite algebras an uple
Segal space, which is linked to the Morita uple space of the rectification. -/
theorem exists_isAlgUple_isNUpleSegal (hn : 1 ≤ n) (hbase : φ ≫ p = ψ ≫ diagramBase D.diagram)
    (tφ : (MorphismProperty.monomorphisms SSet.{u}).rlp φ)
    (tψ : (MorphismProperty.monomorphisms SSet.{u}).rlp ψ)
    (hdir : ∀ i j : Fin n,
      Canon.HasBarColimits ((MultiSimplex.lineThrough i).op ⋙ D.diagram) →
        Canon.HasBarColimits ((MultiSimplex.lineThrough j).op ⋙ D.diagram))
    (hgood : ∀ (j : Fin n) (W : SSet.{u}) (r : W ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal (diagramBase D.diagram) j r →
        (HasGoodRelativeTensorProducts r ↔
          Canon.HasBarColimits ((MultiSimplex.lineThrough j).op ⋙ D.diagram)))
    (hcomp : ∀ (I : Fin n → SimplexCategory)
      (s : NerveSection (nerveMap (Over.forget (I : MultiSimplex n)).op) D.diagram),
      DeltaAlg.IsComposite (diagramBase D.diagram) I
          ((overChainIso I).hom ≫ (Canon.RelativeNerve.sectionEquiv s).1) ↔
        (∀ (j : Fin n) (W : SSet.{u}) (r : W ⟶ NDelta.{u} 1),
          IsUnderlyingMonoidal (diagramBase D.diagram) j r → HasGoodRelativeTensorProducts r) ∧
          s.PreservesCocartesian (MultiSimplex.inert n) ∧ Canon.IsCompositeAlgebra s)
    (k : Fin n) {W : SSet.{u}} (r : W ⟶ NDelta.{u} 1) (hr : IsUnderlyingMonoidal p k r)
    (hg : HasGoodRelativeTensorProducts r) :
    (∀ Y : NUpleSimplicialSpace.{u} (n + 1), IsAlgUple p Y → IsNUpleSegal Y) ∧
    (∀ (j : Fin n) (W : SSet.{u}) (r : W ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p j r → HasGoodRelativeTensorProducts r) ∧
    ∃ Y₀ : NUpleSimplicialSpace.{u} (n + 1), IsAlgUple p Y₀ ∧
      (∀ K, SSet.KanComplex (Y₀.obj K)) ∧ Relation.EqvGen LevelwiseLink Y₀ D.moritaUple := by
  let R := diagramBase D.diagram
  have hbar : ∀ j, Canon.HasBarColimits ((MultiSimplex.lineThrough j).op ⋙ D.diagram) := by
    obtain ⟨W₁, χ, hχ, hr₁⟩ := hr.exists_lift_of_rlp tφ
    rw [hbase] at hr₁
    obtain ⟨W₂, r₂, χ', hχ', e, hr₂⟩ := hr₁.exists_push_of_rlp tψ
    have h₂ : HasGoodRelativeTensorProducts r₂ := by
      rw [← hasGoodRelativeTensorProducts_comp_iff_of_rlp hχ', e,
        hasGoodRelativeTensorProducts_comp_iff_of_rlp hχ]
      exact hg
    exact fun j => hdir k j ((hgood k W₂ r₂ hr₂).1 h₂)
  have hline : D.HasLineBarColimits :=
    Canon.EnMonoidalQuasicategory.hasLineBarColimits_of_hasBarColimits hn D hbar
  have hallR : ∀ (j : Fin n) (W : SSet.{u}) (r : W ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal R j r → HasGoodRelativeTensorProducts r :=
    fun j W r h => (hgood j W r h).2 (hbar j)
  have hallp : ∀ (j : Fin n) (W : SSet.{u}) (r : W ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p j r → HasGoodRelativeTensorProducts r := by
    refine (forall_hasGoodRelativeTensorProducts_comp_iff_of_rlp tφ p).1 ?_
    rw [hbase]
    exact (forall_hasGoodRelativeTensorProducts_comp_iff_of_rlp tψ R).2 hallR
  have : SSet.InnerFibration R := innerFibration_diagramBase D.isQuasicategory
  have : SSet.InnerFibration (φ ≫ p) :=
    (innerFibration_comp_iff_of_rlp tφ p).2 inferInstance
  have cφ : ∀ I (M : NDelta.over.{u} I ⟶ E), M ≫ φ ≫ p = NDelta.overProj.{u} I →
      (DeltaAlg.IsComposite (φ ≫ p) I M ↔ DeltaAlg.IsComposite p I (M ≫ φ)) :=
    fun I M _ => DeltaAlg.isComposite_comp_iff_of_rlp tφ p I M
  have cψ : ∀ I (M : NDelta.over.{u} I ⟶ E), M ≫ φ ≫ p = NDelta.overProj.{u} I →
      (DeltaAlg.IsComposite (φ ≫ p) I M ↔ IsStableAlg D.diagram I (M ≫ ψ)) := by
    intro I M hM
    rw [hbase] at hM ⊢
    rw [DeltaAlg.isComposite_comp_iff_of_rlp tψ R I M]
    obtain ⟨s, hs⟩ := exists_section_of_over (M ≫ ψ) ((Category.assoc _ _ _).trans hM)
    rw [← hs, hcomp I s]
    refine ⟨fun h => ⟨s, (Canon.isStablyComposite_iff hline s).2 h.2, rfl⟩, fun ⟨t, ht, e⟩ => ?_⟩
    obtain rfl := Canon.RelativeNerve.sectionEquiv.injective (Subtype.ext ((cancel_epi _).1 e))
    exact ⟨hallR, (Canon.isStablyComposite_iff hline t).1 ht⟩
  exact ⟨fun Y hY => isNUpleSegal_of_span D rfl hbase.symm tφ tψ cφ cψ hline hY, hallp,
    exists_isAlgUple_of_span D rfl hbase.symm tφ tψ cφ cψ⟩

end HigherCat.Bridge
