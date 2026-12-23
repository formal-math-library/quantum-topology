import Canon.Bridge.Proofs.HigherCat.Morita.FamilySpan
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Good
import Canon.Bridge.Proofs.HigherCat.Morita.OuterDiagram
import Canon.Bridge.Proofs.InfinityCat.Powers.Fibrations
import Canon.Bridge.Proofs.InfinityCat.Rectification.DeltaPowers
import Canon.Bridge.Proofs.InfinityCat.Rectification.DeltaSpan
import Canon.Bridge.Proofs.InfinityCat.Rectification.ElementsEquivalence

/-!
# Composite algebras in the powers of an infinity-category with `n + m` tensor products

When all the tensor products have good relative tensor products, composite algebras in the powers
formed with the last `m` tensor products are stable under restriction and along the maps between
the powers, and their uple spaces are uple Segal spaces which are products over the cells.

## Main results

* `HigherCat.Bridge.exists_predFamily_slicePower`
-/

universe u

open CategoryTheory Simplicial Opposite Limits InfinityCat
open Canon (MultiSimplex moritaSpace HasStableFamilies)

namespace HigherCat.Bridge

section Iso

variable {n : ℕ} {J : Type} [SmallCategory J] {F G : J ⥤ (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}

/-- The map of families of relative nerves of a transformation of families of diagrams. -/
def diagramFamilyMap (γ : F ⟶ G) : diagramFamily F ⟶ diagramFamily G where
  app j := Canon.RelativeNerve.mapNat (γ.app j)
  naturality j j' f := SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s =>
    show (Canon.RelativeNerve.mapNat (γ.app j')).app m
        ((Canon.RelativeNerve.mapNat (F.map f)).app m s) =
      (Canon.RelativeNerve.mapNat (G.map f)).app m
        ((Canon.RelativeNerve.mapNat (γ.app j)).app m s) from
    Canon.RelativeNerve.Simplex.ext rfl (heq_of_eq (funext fun i =>
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (NatTrans.congr_app (γ.naturality f) (s.base.obj i)) _) (s.fibre i)))

/-- Isomorphic families of diagrams have isomorphic relative nerves. -/
theorem isIso_diagramFamilyMap_app (e : F ≅ G) (j : J) :
    IsIso ((diagramFamilyMap e.hom).app j) := by
  refine ⟨⟨(diagramFamilyMap e.inv).app j, ?_, ?_⟩⟩
  · exact SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s =>
      show (Canon.RelativeNerve.mapNat (e.inv.app j)).app m
          ((Canon.RelativeNerve.mapNat (e.hom.app j)).app m s) = s from
      Canon.RelativeNerve.Simplex.ext rfl (heq_of_eq (funext fun i =>
        ConcreteCategory.congr_hom (NatTrans.congr_app
          (NatTrans.congr_app (e.hom_inv_id_app j) (s.base.obj i)) _) (s.fibre i)))
  · exact SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s =>
      show (Canon.RelativeNerve.mapNat (e.hom.app j)).app m
          ((Canon.RelativeNerve.mapNat (e.inv.app j)).app m s) = s from
      Canon.RelativeNerve.Simplex.ext rfl (heq_of_eq (funext fun i =>
        ConcreteCategory.congr_hom (NatTrans.congr_app
          (NatTrans.congr_app (e.inv_hom_id_app j) (s.base.obj i)) _) (s.fibre i)))

end Iso

variable {n m : ℕ} {C' : SSet.{u}} {p' : C' ⟶ NDelta.{u} (n + m)}
  (hp' : IsDeltaMonoidal (n + m) p')
  (good : ∀ (k : Fin (n + m)) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsUnderlyingMonoidal p' k r → HasGoodRelativeTensorProducts r)

include hp' good

/-- Good relative tensor products give bar colimits in every direction of the rectification. -/
theorem hasBarColimits_enMonoidal (j : Fin (n + m)) :
    Canon.HasBarColimits
      ((MultiSimplex.lineThrough j).op ⋙ (Rectification.enMonoidal hp').diagram) := by
  let E := Rectification.enMonoidal hp'
  obtain ⟨X, φ, ψ, hbase, tφ, tψ⟩ :=
    Rectification.exists_straighten_span hp'.isCoCartesianFibration
  replace hbase : φ ≫ p' = (ψ ≫ (reindexIso _).inv) ≫ diagramBase E.diagram :=
    hbase.trans (comp_reindexIso_inv_diagramBase _ ψ).symm
  replace tψ := rlp_comp_reindexIso_inv _ tψ
  have h₀ : IsUnderlyingMonoidal (diagramBase E.diagram) j
      (diagramBase ((MultiSimplex.lineThrough j).op ⋙ E.diagram)) :=
    ⟨isDeltaMonoidal_diagramBase E, lineNerve E.diagram j, isPullback_lineNerve E.diagram j⟩
  obtain ⟨W₁, χ, hχ, h₁⟩ := h₀.exists_lift_of_rlp tψ
  rw [← hbase] at h₁
  obtain ⟨W₂, r, χ', hχ', e, h₂⟩ := h₁.exists_push_of_rlp tφ
  have hg : HasGoodRelativeTensorProducts
      (diagramBase ((MultiSimplex.lineThrough j).op ⋙ E.diagram)) := by
    rw [← hasGoodRelativeTensorProducts_comp_iff_of_rlp hχ, ← e,
      hasGoodRelativeTensorProducts_comp_iff_of_rlp hχ']
    exact good j W₂ r h₂
  exact (hasGoodRelativeTensorProducts_iff_hasBarColimits E j h₀).1 hg

/-- The value at the unit outer index has bar colimits in every direction. -/
theorem hasBarColimits_outer_one (i : Fin n) :
    Canon.HasBarColimits ((MultiSimplex.lineThrough i).op ⋙
      (Rectification.enMonoidal hp').swapBlocks.outerDiagram.obj (op (MultiSimplex.one m))) := by
  let E := Rectification.enMonoidal hp'
  let L := MultiSimplex.lineJoinIso (m := m) i
  let φ : (MultiSimplex.lineThrough (Fin.castAdd m i)).op ⋙ E.diagram ⟶
      (MultiSimplex.lineThrough i).op ⋙
        E.swapBlocks.outerDiagram.obj (op (MultiSimplex.one m)) :=
    { app := fun x => E.diagram.map (L.hom.app x.unop).op
      naturality := fun x y f => by
        refine (E.diagram.map_comp _ _).symm.trans (Eq.trans ?_ (E.diagram.map_comp _ _))
        exact congrArg E.diagram.map (Quiver.Hom.unop_inj (L.hom.naturality f.unop).symm) }
  refine (Canon.hasBarColimits_iff_of_isCategoricalEquivalence (fun _ => E.isQuasicategory _)
    (fun _ => E.isQuasicategory _) φ fun x => ?_).1 (hasBarColimits_enMonoidal hp' good _)
  have : IsIso (φ.app x) := inferInstanceAs (IsIso (E.diagram.map (L.hom.app x.unop).op))
  exact SSet.isCategoricalEquivalence_of_rlp (MorphismProperty.of_isIso _ _)

variable (hn : 1 ≤ n)

include hn

/-- Composite algebras in the powers form a family of uple Segal spaces which are products over
the cells. -/
theorem exists_predFamily_slicePower :
    ∃ (h : ∀ J : (Fin m → SimplexCategory)ᵒᵖ, PredStable (slicePower.proj n p' J.unop)
        (DeltaAlg.IsComposite (slicePower.proj n p' J.unop)))
      (hmap : ∀ {J J' : (Fin m → SimplexCategory)ᵒᵖ} (f : J ⟶ J') I
        (M : NDelta.over.{u} I ⟶ (slicePowerFunctor n p').obj J),
        M ≫ slicePower.proj n p' J.unop = NDelta.overProj.{u} I →
          DeltaAlg.IsComposite (slicePower.proj n p' J.unop) I M →
            DeltaAlg.IsComposite (slicePower.proj n p' J'.unop) I
              (M ≫ (slicePowerFunctor n p').map f)),
      (∀ J, IsNUpleSegal ((predFamily (X := slicePowerFunctor n p')
        (fun f => slicePowerMap_proj p' f.unop) h hmap).obj J)) ∧
      ∀ (J : Fin m → SimplexCategory) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ),
        IsWeakEquivalence (Pi.lift fun c : (∀ i, Fin (J i).len) =>
          ((predFamily (X := slicePowerFunctor n p')
            (fun f => slicePowerMap_proj p' f.unop) h hmap).map
              (cellMorphism J c).op).app K) := by
  let E := (Rectification.enMonoidal hp').swapBlocks
  let e : Rectification.deltaDiagrams p' ≅ E.outerDiagram := Rectification.deltaDiagramsIso p' hp'
  have hbar := hasBarColimits_outer_one hp' good
  have hcomp : ∀ (a : (MultiSimplex m)ᵒᵖ) I
      (M : NDelta.over.{u} I ⟶ (diagramFamily E.outerDiagram).obj a),
      M ≫ diagramBase (E.outerDiagram.obj a) = NDelta.overProj.{u} I →
        (DeltaAlg.IsComposite (diagramBase (E.outerDiagram.obj a)) I M ↔
          IsStableAlg (E.outerDiagram.obj a) I M) := by
    intro a I
    obtain ⟨D, hD, hline⟩ := E.exists_outer_value hbar a
    have key : ∀ G, D.diagram = G → ∀ M : NDelta.over.{u} I ⟶ Canon.relativeNerve G,
        M ≫ diagramBase G = NDelta.overProj.{u} I →
          (DeltaAlg.IsComposite (diagramBase G) I M ↔ IsStableAlg G I M) := by
      rintro _ rfl
      have := isDeltaMonoidal_diagramBase D
      exact isComposite_iff_isStableAlg hn D
        (fun j _ _ hr => hasGoodRelativeTensorProducts_iff_hasBarColimits D j hr) hline I
    exact key _ hD
  let ψ := Rectification.deltaToRelative p' ≫ diagramFamilyMap e.hom
  have hbase : ∀ J, (Rectification.deltaToPower p').app J ≫ slicePower.proj n p' J.unop =
      ψ.app J ≫ diagramBase (E.outerDiagram.obj J) := fun J =>
    (Rectification.deltaToPower_proj p' J).trans (Eq.symm ((Category.assoc _ _ _).trans
      ((congrArg ((Rectification.deltaToRelative p').app J ≫ ·)
        (mapNat_diagramBase (e.hom.app J))).trans
          (Rectification.deltaToRelative_diagramBase p' J))))
  let π : ∀ J : (MultiSimplex m)ᵒᵖ, (slicePowerFunctor n p').obj J ⟶ NDelta.{u} n :=
    fun J => slicePower.proj n p' J.unop
  have iX : ∀ J, SSet.InnerFibration (π J) :=
    fun J => (isCoCartesianFibration_slicePower_proj hp'.isCoCartesianFibration J.unop).1
  have : ∀ J, SSet.InnerFibration (ψ.app J ≫ diagramBase (E.outerDiagram.obj J)) := fun J => by
    rw [← hbase, Rectification.deltaToPower_proj]
    let G := (Rectification.deltaIndex.{u} n m).obj J
    have sq : IsPullback (pullback.fst p' (nerveMap G)) (pullback.snd p' (nerveMap G)) p'
      (nerveMap G) := IsPullback.of_hasPullback _ _
    have : SSet.InnerFibration (pullback.snd p' (nerveMap G)) :=
      ⟨MorphismProperty.of_isPullback sq hp'.isCoCartesianFibration.1.mem⟩
    obtain ⟨t, ht, -, htr⟩ :=
      Rectification.exists_trivialFibration_sectionsAlong hp'.isCoCartesianFibration sq
    show SSet.InnerFibration (Rectification.alongBase p' G)
    rw [← ht]
    exact (innerFibration_comp_iff_of_rlp htr _).2 inferInstance
  have eψ : ∀ J, SSet.IsCategoricalEquivalence_o (ψ.app J) := fun J => by
    have := isIso_diagramFamilyMap_app e J
    let G := (Rectification.deltaIndex.{u} n m).obj J
    let r := reindexIso (G ⋙ Rectification.straighten p')
    have : IsIso r.inv := ⟨r.hom, r.inv_hom_id, r.hom_inv_id⟩
    have h₁ := (Rectification.isCategoricalEquivalence_alongToRelativeNerve_deltaN
      hp'.isCoCartesianFibration G).comp_isIso r.inv
    exact @SSet.IsCategoricalEquivalence_o.comp_isIso _ _ _
      ((Rectification.deltaToRelative p').app J) h₁ ((diagramFamilyMap e.hom).app J) ‹_›
  obtain ⟨h, hmap, hseg, hprod⟩ := exists_predFamily_of_span
    (F := E.outerDiagram) (fun _ _ => E.isQuasicategory _) (E.hasStableFamilies_outer hn hbar)
    hcomp (X := slicePowerFunctor n p') (π := π)
    (fun f => slicePowerMap_proj p' f.unop) (Rectification.deltaToPower p') ψ hbase
    (Rectification.isCategoricalEquivalence_deltaToPower p' hp'.isCoCartesianFibration) eψ
  exact ⟨h, hmap, fun J => hseg J (isNUpleSegal_moritaSpace_outerDiagram hn E hbar J),
    fun J K => hprod _ K (isWeakEquivalence_moritaSpace_cells hn E hbar J K)⟩

end HigherCat.Bridge
