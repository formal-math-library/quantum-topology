import Canon.Bridge.Proofs.HigherCat.Morita.RelativeNerveSpace
import Canon.Bridge.Proofs.HigherCat.Spaces
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.TrivialFibration
import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.SegalSpaces

/-!
# The uple spaces of composite algebras across a span of trivial fibrations

When an infinity-category over `N((Δⁿ)ᵒᵖ)` and the relative nerve of an `E_n`-monoidal
quasicategory are the images of one over the base by trivial fibrations which match the composite
algebras with the stably composite sections, the uple spaces of composite algebras exist, are
linked to the Morita uple space by levelwise weak homotopy equivalences, and are uple Segal
spaces.

## Main results

* `HigherCat.Bridge.isStablyComposite_iff`
* `HigherCat.Bridge.exists_isAlgUple_of_span`
* `HigherCat.Bridge.isNUpleSegal_of_span`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat
open scoped SSet.modelCategoryQuillen
open Canon (NerveSection MultiSimplex relativeNerve)

namespace Canon

variable {n : ℕ} {C : EnMonoidalQuasicategory.{u} n} {k : MultiSimplex n}

/-- With stable colimits along lines the stably composite sections are the composite algebras. -/
theorem isStablyComposite_iff (hline : C.HasLineBarColimits)
    (s : NerveSection (nerveMap (Over.forget k).op) C.diagram) :
    s.IsStablyComposite ↔
      s.PreservesCocartesian (MultiSimplex.inert n) ∧ IsCompositeAlgebra s :=
  ⟨fun h => ⟨h.1, h.isCompositeAlgebra⟩, fun h =>
    (h.2.isLeftExtended hline.hasStableLineColimits h.1).isStablyComposite hline fun e _ he =>
      h.1 (e ⋙ (MultiSimplex.cellularOver k).ι.op) (isStronglyCocartesian_forget_op _ _) he⟩

end Canon

namespace HigherCat.Bridge

variable {n : ℕ}

/-- The relation of being joined by a levelwise weak homotopy equivalence of diagrams of Kan
complexes. -/
abbrev LevelwiseLink (A A' : NUpleSimplicialSpace.{u} n) : Prop :=
  (∀ K, SSet.KanComplex (A.obj K)) ∧ (∀ K, SSet.KanComplex (A'.obj K)) ∧
    ∃ f : A ⟶ A', ∀ K, IsWeakEquivalence (f.app K)

/-- Isomorphic diagrams of Kan complexes are linked. -/
theorem levelwiseLink_of_iso {A A' : NUpleSimplicialSpace.{u} n}
    (kA : ∀ K, SSet.KanComplex (A.obj K)) (e : A ≅ A') : LevelwiseLink A A' :=
  ⟨kA, fun K =>
    have : HomotopicalAlgebra.IsFibrant (A.obj K) := kA K
    HomotopicalAlgebra.isFibrant_of_fibration (e.app K).inv,
    e.hom, fun K => (isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.of_isIso (e.app K).hom)⟩

/-- The uple Segal condition goes along a chain of links. -/
theorem isNUpleSegal_iff_of_eqvGen {A A' : NUpleSimplicialSpace.{u} n}
    (h : Relation.EqvGen LevelwiseLink A A') : IsNUpleSegal A ↔ IsNUpleSegal A' := by
  induction h with
  | rel A A' h =>
    obtain ⟨kA, kA', f, hf⟩ := h
    exact isNUpleSegal_iff_of_levelwise f kA kA' hf
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Restriction along a map of shapes is over the base. -/
theorem overFunctor_map_overProj {I J : Fin n → SimplexCategory} (f : I ⟶ J) :
    (NDelta.overFunctor.{u} n).map f ≫ NDelta.overProj.{u} J = NDelta.overProj.{u} I :=
  rfl

section Properties

variable {C E : SSet.{u}} {p : C ⟶ NDelta.{u} n} {q : E ⟶ NDelta.{u} n}
  {P : ∀ I : Fin n → SimplexCategory, (NDelta.over.{u} I ⟶ C) → Prop}
  {Q : ∀ I : Fin n → SimplexCategory, (NDelta.over.{u} I ⟶ E) → Prop}

variable {φ : E ⟶ C}

/-- A map over the base from the chains of maps into a shape lifts along a trivial fibration. -/
theorem exists_lift_over (hrlp : (MorphismProperty.monomorphisms SSet.{u}).rlp φ)
    {I : Fin n → SimplexCategory} (M : NDelta.over.{u} I ⟶ C) :
    ∃ M' : NDelta.over.{u} I ⟶ E, M' ≫ φ = M := by
  obtain ⟨M', -, hM'⟩ := InfinityCat.exists_lift_of_rlp_mono hrlp
    ((⊥ : (NDelta.over.{u} I).Subcomplex).ι) (SSet.Subcomplex.isInitialBot.to E) M
    (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  exact ⟨M', hM'⟩

/-- A stable property below a map over the base gives one above it. -/
theorem predStable_of_comp (hφ : φ ≫ p = q) (hP : PredStable p P)
    (hPQ : ∀ I (M : NDelta.over.{u} I ⟶ E), M ≫ q = NDelta.overProj.{u} I →
      (Q I M ↔ P I (M ≫ φ))) : PredStable q Q := by
  intro I J f M hM hQ
  have hM' : ((NDelta.overFunctor.{u} n).map f ≫ M) ≫ q = NDelta.overProj.{u} I :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hM).trans (overFunctor_map_overProj f))
  have hMφ : (M ≫ φ) ≫ p = NDelta.overProj.{u} J :=
    (Category.assoc _ _ _).trans ((congrArg (M ≫ ·) hφ).trans hM)
  exact (hPQ I _ hM').2 (Eq.mpr (congrArg (P I) (Category.assoc _ _ _))
    (hP f _ hMφ ((hPQ J M hM).1 hQ)))

/-- A stable property above a trivial fibration over the base gives one below it. -/
theorem predStable_of_rlp (hrlp : (MorphismProperty.monomorphisms SSet.{u}).rlp φ)
    (hφ : φ ≫ p = q) (hQ : PredStable q Q)
    (hPQ : ∀ I (M : NDelta.over.{u} I ⟶ E), M ≫ q = NDelta.overProj.{u} I →
      (Q I M ↔ P I (M ≫ φ))) : PredStable p P := by
  intro I J f M hM hP
  obtain ⟨M', rfl⟩ := exists_lift_over hrlp M
  have hM' : M' ≫ q = NDelta.overProj.{u} J :=
    (congrArg (M' ≫ ·) hφ.symm).trans ((Category.assoc _ _ _).symm.trans hM)
  have hfM : ((NDelta.overFunctor.{u} n).map f ≫ M') ≫ q = NDelta.overProj.{u} I :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hM').trans (overFunctor_map_overProj f))
  exact Eq.mp (congrArg (P I) (Category.assoc _ _ _))
    ((hPQ I _ hfM).1 (hQ f M' hM' ((hPQ J M' hM').2 hP)))

/-- A trivial fibration over the base matching two stable properties links their uple spaces. -/
theorem levelwiseLink_predUple_of_rlp [SSet.InnerFibration p] [SSet.InnerFibration q]
    (hrlp : (MorphismProperty.monomorphisms SSet.{u}).rlp φ) (hφ : φ ≫ p = q)
    (hQ : PredStable q Q) (hP : PredStable p P)
    (hPQ : ∀ I (M : NDelta.over.{u} I ⟶ E), M ≫ q = NDelta.overProj.{u} I →
      (Q I M ↔ P I (M ≫ φ))) : LevelwiseLink (predUple hQ) (predUple hP) :=
  ⟨kanComplex_predUple_obj hQ, kanComplex_predUple_obj hP,
    predUpleMap φ hQ hP hφ fun I M hM => (hPQ I M hM).1, fun K =>
      (isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.of_rlp
        (rlp_predUpleMap φ hQ hP hφ hrlp (fun I M hM => (hPQ I M hM).1)
          (fun I M hM => (hPQ I M hM).2) K))⟩

end Properties

section Span

variable (D : Canon.EnMonoidalQuasicategory.{u} n) {C E : SSet.{u}} {p : C ⟶ NDelta.{u} n}
  [SSet.InnerFibration p] {q : E ⟶ NDelta.{u} n} [SSet.InnerFibration q] {φ : E ⟶ C}
  {ψ : E ⟶ relativeNerve D.diagram}

/-- Across a span of trivial fibrations matching the composite algebras with the stably composite
sections, the uple space of composite algebras exists and is linked to the Morita uple space. -/
theorem exists_isAlgUple_of_span
    (hφ : φ ≫ p = q) (hψ : ψ ≫ diagramBase D.diagram = q)
    (tφ : (MorphismProperty.monomorphisms SSet.{u}).rlp φ)
    (tψ : (MorphismProperty.monomorphisms SSet.{u}).rlp ψ)
    (cφ : ∀ I (M : NDelta.over.{u} I ⟶ E), M ≫ q = NDelta.overProj.{u} I →
      (DeltaAlg.IsComposite q I M ↔ DeltaAlg.IsComposite p I (M ≫ φ)))
    (cψ : ∀ I (M : NDelta.over.{u} I ⟶ E), M ≫ q = NDelta.overProj.{u} I →
      (DeltaAlg.IsComposite q I M ↔ IsStableAlg D.diagram I (M ≫ ψ))) :
    ∃ Y : NUpleSimplicialSpace.{u} (n + 1), IsAlgUple p Y ∧ (∀ K, SSet.KanComplex (Y.obj K)) ∧
      Relation.EqvGen LevelwiseLink Y D.moritaUple := by
  have := innerFibration_diagramBase D.isQuasicategory
  have hR := predStable_isStableAlg D.diagram
  have hq := predStable_of_comp hψ hR cψ
  have hp := predStable_of_rlp tφ hφ hq cφ
  obtain ⟨e⟩ := nonempty_moritaUple_iso_predUple D
  refine ⟨predUple hp, isAlgUple_predUple hp, kanComplex_predUple_obj hp,
    .trans _ (predUple hq) _ (.symm _ _ (.rel _ _ (levelwiseLink_predUple_of_rlp tφ hφ hq hp cφ)))
      (.trans _ (predUple hR) _ (.rel _ _ (levelwiseLink_predUple_of_rlp tψ hψ hq hR cψ))
        (.rel _ _ (levelwiseLink_of_iso (kanComplex_predUple_obj hR) e.symm)))⟩

/-- Across such a span, with stable colimits along lines, every uple space of composite algebras
is an uple Segal space. -/
theorem isNUpleSegal_of_span
    (hφ : φ ≫ p = q) (hψ : ψ ≫ diagramBase D.diagram = q)
    (tφ : (MorphismProperty.monomorphisms SSet.{u}).rlp φ)
    (tψ : (MorphismProperty.monomorphisms SSet.{u}).rlp ψ)
    (cφ : ∀ I (M : NDelta.over.{u} I ⟶ E), M ≫ q = NDelta.overProj.{u} I →
      (DeltaAlg.IsComposite q I M ↔ DeltaAlg.IsComposite p I (M ≫ φ)))
    (cψ : ∀ I (M : NDelta.over.{u} I ⟶ E), M ≫ q = NDelta.overProj.{u} I →
      (DeltaAlg.IsComposite q I M ↔ IsStableAlg D.diagram I (M ≫ ψ)))
    (hline : D.HasLineBarColimits) {Y : NUpleSimplicialSpace.{u} (n + 1)} (hY : IsAlgUple p Y) :
    IsNUpleSegal Y := by
  have := innerFibration_diagramBase D.isQuasicategory
  have hq := predStable_of_comp hψ (predStable_isStableAlg D.diagram) cψ
  have hp := predStable_of_rlp tφ hφ hq cφ
  obtain ⟨Y₀, hY₀, kY₀, hlink⟩ := exists_isAlgUple_of_span D hφ hψ tφ tψ cφ cψ
  obtain ⟨e⟩ := nonempty_iso_predUple hp hY
  obtain ⟨e₀⟩ := nonempty_iso_predUple hp hY₀
  have h : Relation.EqvGen LevelwiseLink Y₀ Y :=
    .rel _ _ (levelwiseLink_of_iso kY₀ (e₀ ≪≫ e.symm))
  rw [← isNUpleSegal_iff_of_eqvGen h, isNUpleSegal_iff_of_eqvGen hlink]
  exact isNUpleSegal_of_canon hline.isNUpleSegalSpace

end Span

end HigherCat.Bridge
