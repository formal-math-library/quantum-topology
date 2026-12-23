import Canon.Bridge.Proofs.HigherCat.Morita.UpleSegal
import Canon.Bridge.Proofs.HigherCat.Morita.RelativeNerveSpace
import Canon.Bridge.Proofs.InfinityCat.Powers.BarProducts
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Composite
import Canon.HigherCat.DeltaMonoid
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.MonoidalSpaces
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.FamilyStable

/-!
# The outer values of an `E_{m+n}`-monoidal quasicategory with good relative tensor products

When the value at the unit outer index has bar colimits in every direction, so has every outer
value, being a product of copies of it. Then composite algebras in the relative nerves are the
stably composite sections, composite algebras stay composite along the outer maps, and their
spaces are uple Segal spaces which are products over the cells.

## Main results

* `HigherCat.Bridge.isComposite_iff_isStableAlg`
* `Canon.EnMonoidalQuasicategory.exists_outer_value`
* `HigherCat.Bridge.isNUpleSegal_moritaSpace_outerDiagram`
* `HigherCat.Bridge.isWeakEquivalence_moritaSpace_cells`
-/

universe u

open CategoryTheory Simplicial Opposite Limits InfinityCat
open Canon (MultiSimplex moritaSpace HasStableFamilies)

namespace Canon.EnMonoidalQuasicategory

variable {m n : ℕ}

/-- Every outer value is an `E_n`-monoidal quasicategory with bar colimits in every direction when
the one at the unit outer index has them. -/
theorem exists_outer_value (C : EnMonoidalQuasicategory.{u} (m + n))
    (hbar : ∀ i, HasBarColimits
      ((MultiSimplex.lineThrough i).op ⋙ C.outerDiagram.obj (op (MultiSimplex.one m))))
    (a : (MultiSimplex m)ᵒᵖ) : ∃ E : EnMonoidalQuasicategory.{u} n,
      E.diagram = C.outerDiagram.obj a ∧
        ∀ i, HasBarColimits ((MultiSimplex.lineThrough i).op ⋙ E.diagram) := by
  obtain ⟨D, hD⟩ := C.exists_underlying
  have hF : ∀ j k, SSet.Quasicategory ((C.outerDiagram.obj j).obj k) :=
    fun _ _ ↦ C.isQuasicategory _
  obtain ⟨E, hE⟩ := exists_enMonoidal_of_segal
    (fun c : MultiSimplex.Cell a.unop ↦ (MultiSimplex.cellMap c).op) hF
    (C.segal_outerDiagram a.unop) D hD
  refine ⟨E, hE, fun i ↦ ?_⟩
  rw [hE]
  exact hasBarColimits_of_isCategoricalEquivalence_pi
    (ι := MultiSimplex.Cell a.unop) (fun _ _ ↦ hF _ _)
    (fun c ↦ Functor.whiskerLeft _ (C.outerDiagram.map (MultiSimplex.cellMap c).op))
    (fun _ ↦ hF _ _) (fun k ↦ C.segal_outerDiagram a.unop _) fun _ ↦ hbar i

/-- Composite algebras stay composite along the outer maps. -/
theorem hasStableFamilies_outer (hn : 1 ≤ n) (C : EnMonoidalQuasicategory.{u} (m + n))
    (hbar : ∀ i, HasBarColimits
      ((MultiSimplex.lineThrough i).op ⋙ C.outerDiagram.obj (op (MultiSimplex.one m))))
    (a : (MultiSimplex m)ᵒᵖ) : HasStableFamilies C.outerDiagram a := by
  obtain ⟨D, hD⟩ := C.exists_underlying
  exact hasStableFamilies_outerDiagram_of_good hn C D hD (fun i ↦ by rw [hD]; exact hbar i) a

end Canon.EnMonoidalQuasicategory

namespace HigherCat.Bridge

variable {m n : ℕ}

/-- When tensor stable bar colimits exist along lines and relative tensor products are good,
composite algebras in the relative nerve of an `E_n`-monoidal quasicategory are the stably
composite sections. -/
theorem isComposite_iff_isStableAlg_of_hasLineBarColimits (D : Canon.EnMonoidalQuasicategory.{u} n)
    [IsDeltaMonoidal n (diagramBase D.diagram)] (hline : D.HasLineBarColimits)
    (hall : ∀ (j : Fin n) (W : SSet.{u}) (r : W ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal (diagramBase D.diagram) j r → HasGoodRelativeTensorProducts r)
    (I : Fin n → SimplexCategory) (M : NDelta.over.{u} I ⟶ Canon.relativeNerve D.diagram)
    (hM : M ≫ diagramBase D.diagram = NDelta.overProj.{u} I) :
    DeltaAlg.IsComposite (diagramBase D.diagram) I M ↔ IsStableAlg D.diagram I M := by
  have := D.isQuasicategory
  obtain ⟨s, rfl⟩ := exists_section_of_over M hM
  refine (DeltaAlg.isComposite_sectionAlg_iff s hall).trans
    ⟨fun h => ⟨s, (Canon.isStablyComposite_iff hline s).2 h, rfl⟩, fun ⟨t, ht, e⟩ => ?_⟩
  obtain rfl := Canon.RelativeNerve.sectionEquiv.injective (Subtype.ext ((cancel_epi _).1 e))
  exact (Canon.isStablyComposite_iff hline t).1 ht

variable (hn : 1 ≤ n)

include hn

/-- When good relative tensor products are bar colimits along lines and these exist, composite
algebras in the relative nerve of an `E_n`-monoidal quasicategory are the stably composite
sections. -/
theorem isComposite_iff_isStableAlg (D : Canon.EnMonoidalQuasicategory.{u} n)
    [IsDeltaMonoidal n (diagramBase D.diagram)]
    (hgood : ∀ (j : Fin n) (W : SSet.{u}) (r : W ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal (diagramBase D.diagram) j r →
        (HasGoodRelativeTensorProducts r ↔
          Canon.HasBarColimits ((MultiSimplex.lineThrough j).op ⋙ D.diagram)))
    (hbar : ∀ j, Canon.HasBarColimits ((MultiSimplex.lineThrough j).op ⋙ D.diagram))
    (I : Fin n → SimplexCategory) (M : NDelta.over.{u} I ⟶ Canon.relativeNerve D.diagram)
    (hM : M ≫ diagramBase D.diagram = NDelta.overProj.{u} I) :
    DeltaAlg.IsComposite (diagramBase D.diagram) I M ↔ IsStableAlg D.diagram I M := by
  exact isComposite_iff_isStableAlg_of_hasLineBarColimits D
    (Canon.EnMonoidalQuasicategory.hasLineBarColimits_of_hasBarColimits hn D hbar)
    (fun j W r h => (hgood j W r h).2 (hbar j)) I M hM

variable (C : Canon.EnMonoidalQuasicategory.{u} (m + n))
  (hbar : ∀ i, Canon.HasBarColimits
    ((MultiSimplex.lineThrough i).op ⋙ C.outerDiagram.obj (op (MultiSimplex.one m))))

include hbar

/-- The spaces of composite algebras at the outer indices are uple Segal spaces. -/
theorem isNUpleSegal_moritaSpace_outerDiagram (a : (MultiSimplex m)ᵒᵖ) :
    IsNUpleSegal ((Functor.curry.obj (moritaSpace C.outerDiagram) :
      (MultiSimplex m)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1)).obj a) := by
  have hst := C.hasStableFamilies_outer hn hbar
  obtain ⟨E, hE, hline⟩ := C.exists_outer_value hbar a
  obtain ⟨e⟩ := Canon.nonempty_moritaSpace_iso_moritaUple E hE fun s hs => hst a s hs
  have kM : ∀ K, SSet.KanComplex (((Functor.curry.obj (moritaSpace C.outerDiagram) :
      (MultiSimplex m)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1)).obj a).obj K) :=
    Canon.kanComplex_moritaSpace_obj E hE (hst a)
  refine (isNUpleSegal_iff_of_eqvGen (.rel _ _ (levelwiseLink_of_iso kM e))).2 ?_
  exact isNUpleSegal_of_canon
    (Canon.EnMonoidalQuasicategory.hasLineBarColimits_of_hasBarColimits
      hn E hline).isNUpleSegalSpace

/-- The space of composite algebras at an outer index is the product over its cells. -/
theorem isWeakEquivalence_moritaSpace_cells (J : Fin m → SimplexCategory)
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (Pi.lift fun c : (∀ i, Fin (J i).len) =>
      ((Functor.curry.obj (moritaSpace C.outerDiagram) :
        (MultiSimplex m)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1)).map
          (cellMorphism J c).op).app K) :=
  (isWeakEquivalence_iff _).1 (Canon.isWeakEquivalence_moritaSpace_lift
    (F := C.outerDiagram) (fun c : MultiSimplex.Cell (J : MultiSimplex m) =>
      (MultiSimplex.cellMap c).op) (fun _ _ => C.isQuasicategory _) (C.segal_outerDiagram J)
    (C.hasStableFamilies_outer hn hbar _) (C.hasStableFamilies_outer hn hbar _) K)

end HigherCat.Bridge
