import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.ArrowExtension
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.EquivalenceCategories
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.FacetFamilies

/-!
# The target of an equivalence of families of calculi

The equivalences of families of calculi over the simplices form a simplicial set over `Brd`, by
their targets.  It is a trivial fibration: a family over the boundary of a simplex with an
equivalence to a family over the whole simplex extends.

## Main result

* `Supplements.rlp_monomorphisms_target`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace Supplements

variable {p : SimplexCategory}

/-- An equivalence of families of calculi, as a diagram of arrows. -/
abbrev calculusArrow (s : (nerve (CalculusFamilies p)) _⦋1⦌) :
    (solidFramings p).Elements ⥤ Arrow SSet.{0} :=
  arrowFunctor (ComposableArrows.hom s).1

/-- The equivalence of families that a diagram of arrows gives. -/
def ofCalculusArrow (G : (solidFramings p).Elements ⥤ Arrow SSet.{0})
    (h : IsCalculusFamily (G ⋙ Arrow.leftFunc)) (h' : IsCalculusFamily (G ⋙ Arrow.rightFunc))
    (hw : ∀ d, IsWeakEquivalence (G.obj d).hom) : (nerve (CalculusFamilies p)) _⦋1⦌ :=
  ComposableArrows.mk₁ (⟨Functor.whiskerLeft G Arrow.leftToRight, hw⟩ :
    (⟨_, h⟩ : CalculusFamilies p) ⟶ ⟨_, h'⟩)

/-- Equivalences of families are determined by their diagrams of arrows. -/
theorem calculusArrow_injective : Function.Injective (calculusArrow (p := p)) := by
  intro s s' h
  have key (s : (nerve (CalculusFamilies p)) _⦋1⦌) : ofCalculusArrow (calculusArrow s)
      (ComposableArrows.left s).property (ComposableArrows.right s).property
        (ComposableArrows.hom s).2 = s := by
    obtain ⟨A, B, f, rfl⟩ := ComposableArrows.mk₁_surjective s
    rfl
  rw [← key s, ← key s']
  congr 1

/-- The operators in the boundary miss a vertex. -/
theorem mem_boundary_iff_isInFacets {n : ℕ} (b : p ⟶ ⦋n⦌) :
    SSet.stdSimplex.objEquiv.symm b ∈ (SSet.boundary.{1} n).obj (op p) ↔
      IsInFacets Set.univ b.toOrderHom := by
  rw [SSet.mem_boundary_iff_notMem_range]
  exact ⟨fun ⟨j, hj⟩ => ⟨j, trivial, hj⟩, fun ⟨j, _, hj⟩ => ⟨j, hj⟩⟩

/-- **The target of an equivalence of families of calculi is a trivial fibration.** -/
theorem rlp_monomorphisms_target : (MorphismProperty.monomorphisms SSet.{1}).rlp
    (calculusNerves.flip.map (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌).op) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {f g} sq => ?_⟩
  let s {p : SimplexCategory} (b : p ⟶ ⦋n⦌) (hb : IsInFacets Set.univ b.toOrderHom) :
      (nerve (CalculusFamilies p)) _⦋1⦌ :=
    f.app (op p) ⟨SSet.stdSimplex.objEquiv.symm b, (mem_boundary_iff_isInFacets b).2 hb⟩
  let m : (nerve (CalculusFamilies ⦋n⦌)) _⦋0⦌ :=
    SSet.yonedaEquiv (X := calculusNerves.flip.obj (op ⦋0⦌)) g
  let M : CalculusFamilies ⦋n⦌ := ComposableArrows.left m
  have hm {p : SimplexCategory} (b : p ⟶ ⦋n⦌) : (nerveMap (CalculusFamilies.restrict b)).app _ m =
      g.app (op p) (SSet.stdSimplex.objEquiv.symm b) :=
    congrArg (fun t : Δ[n] ⟶ calculusNerves.flip.obj (op ⦋0⦌) =>
      t.app (op p) (SSet.stdSimplex.objEquiv.symm b)) (SSet.yonedaEquiv.symm_apply_apply g)
  have hM {p : SimplexCategory} (b : p ⟶ ⦋n⦌) (hb : IsInFacets Set.univ b.toOrderHom) :
      ComposableArrows.right (s b hb) = (CalculusFamilies.restrict b).obj M := by
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op p))
      ⟨SSet.stdSimplex.objEquiv.symm b, (mem_boundary_iff_isInFacets b).2 hb⟩
    exact congrArg (ComposableArrows.left (C := CalculusFamilies p)) (h₁.trans (hm b).symm)
  obtain ⟨G, hG⟩ := exists_facetDiagram (J := Set.univ) (fun b hb => calculusArrow (s b hb)) (by
    intro p q θ b hb
    have h := NatTrans.naturality_apply f θ.op
      ⟨SSet.stdSimplex.objEquiv.symm b, (mem_boundary_iff_isInFacets b).2 hb⟩
    exact congrArg (calculusArrow (p := p)) h)
  have hGM : G ⋙ Arrow.rightFunc = CategoryOfElements.map (facetFramings Set.univ).ι ⋙ M.diagram :=
    ext_facetDiagram fun {p} b hb => (congrArg (· ⋙ Arrow.rightFunc) (hG b hb)).trans
      (congrArg EquivalenceCategory.diagram (hM b hb))
  have hGL : IsInjectivelyFibrant (G ⋙ Arrow.leftFunc) :=
    isInjectivelyFibrant_facetDiagram fun p b hb => by
      have h := (ComposableArrows.left (s b hb)).property
      exact (congrArg (fun H => IsCalculusFamily (H ⋙ Arrow.leftFunc)) (hG b hb)).mpr h
  have hGw (x) : IsWeakEquivalence (G.obj x).hom := by
    obtain ⟨K, x⟩ := x
    obtain ⟨p, b, hb, y, rfl⟩ := facetFramings.exists_over_eq K x
    have h := (ComposableArrows.hom (s b hb)).2 ⟨K, y⟩
    exact (congrArg (fun A : Arrow SSet.{0} => IsWeakEquivalence A.hom)
      (Functor.congr_obj (hG b hb) ⟨K, y⟩)).mpr h
  obtain ⟨G', hG', hGM', hGL', hGw'⟩ := exists_arrowExtension _ hGM hGL M.property.1 hGw
  have hR : IsCalculusFamily (G' ⋙ Arrow.rightFunc) := hGM' ▸ M.property
  have hL : IsCalculusFamily (G' ⋙ Arrow.leftFunc) :=
    hR.of_isWeakEquivalence' hGL' (Functor.whiskerLeft G' Arrow.leftToRight) hGw'
  let t : (calculusNerves.flip.obj (op ⦋1⦌)).obj (op ⦋n⦌) := ofCalculusArrow G' hL hR hGw'
  refine ⟨⟨⟨SSet.yonedaEquiv.symm t, ?_, ?_⟩⟩⟩
  · refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun ⟨b, hb⟩ => ?_
    obtain ⟨b, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective b
    refine calculusArrow_injective (p := k.unop) ?_
    refine Eq.trans ?_ (hG b ((mem_boundary_iff_isInFacets b).1 hb))
    rw [← hG']
    rfl
  · refine (SSet.yonedaEquiv_symm_comp t _).trans (SSet.yonedaEquiv.symm_apply_eq.2 ?_)
    exact ComposableArrows.ext₀ (C := CalculusFamilies ⦋n⦌) (EquivalenceCategory.ext hGM')

end Supplements

end
