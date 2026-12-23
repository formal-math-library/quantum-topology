import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.ShapeCover
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.LeadingBoundary

/-!
# The boundary beside a leading block as algebras of the union of its facets

When the facets of a block have lengths at most one and relative tensor products are good, the
families on the boundary of the stage of the block are, naturally in the other indices, the levels
of the algebras of the union of the facets, and restriction to the boundary is restriction along
the inclusion of the union.

## Main definitions

* `HigherCat.Bridge.leadingBoundaryIso`

## Main results

* `HigherCat.Bridge.nonempty_arrowIso_restriction_shapeSpaceMap`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory
open CartesianMonoidalCategory (fst snd lift)
open Canon (MultiSimplex NerveSection IsStablyCompositeLevel)
open Canon.MultiSimplex (joinLeadingOp)
open Canon.NerveSection (pairMap)
open Canon.SymmetricMonoidalQuasicategory (leadingShape gridDiagramMap)

namespace HigherCat.Bridge

variable {r m : ℕ} {a : MultiSimplex r} {ι : Type} {c : ι → MultiSimplex r} {f : ∀ i, c i ⟶ a}
  {v : MultiSimplex (m + 1)} {P : SSet.{0}} (S : Canon.SymmetricMonoidalQuasicategory.{u})
  {j : Canon.SegalGamma}

/-- Isomorphisms of two maps with a third compose to one of the maps. -/
theorem comm_of_isos {C : Type*} [Category C] {A B A' B' X Y : C} {φ : A ⟶ B} {φ' : X ⟶ Y}
    {ψ : A' ⟶ B'} (e₁ : A ≅ A') (e₂ : B ≅ B') (i₁ : X ≅ A') (i₂ : Y ≅ B')
    (he : e₁.hom ≫ ψ = φ ≫ e₂.hom) (hi : φ' ≫ i₂.hom = i₁.hom ≫ ψ) :
    (e₁ ≪≫ i₁.symm).hom ≫ φ' = φ ≫ (e₂ ≪≫ i₂.symm).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [← reassoc_of% he, Category.assoc, ← i₁.inv_hom_id_assoc ψ, ← hi, Category.assoc,
    Category.assoc, i₂.hom_inv_id, Category.comp_id]

/-- A family on the boundary is a boundary level when it is a level on every facet. -/
theorem isFamily_isBoundaryLevel_iff {n : ℕ} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {m : ℕ}
    (σ : BoundaryStage n m) {v : MultiSimplex (m + 1)}
    (T : NerveSection (fst (σ.boundary v : SSet.{0}) P ≫ σ.boundaryProjection v) F) :
    NerveSection.IsFamily (σ.IsBoundaryLevel F) T ↔
      ∀ i, NerveSection.IsFamily (p := baseProjection ((σ.facetIndex i).obj v))
        IsStablyCompositeLevel (T.restrictBase (σ.facetMap i v)) := by
  refine ⟨fun h i => h.restrictBase _ fun _ hs => hs i, fun h => ?_⟩
  refine NerveSection.IsFamily.of_cover (q := σ.boundaryProjection v)
    (X := fun i => (levelBase n).obj ((σ.facetIndex i).obj v)) (t := T) (F := F)
    (P := σ.IsBoundaryLevel F) (fun i => σ.facetMap i v) (fun {k} y => ?_)
    (P' := fun i => IsStablyCompositeLevel (F := F)
      (k := (MultiSimplex.firstIndices n).obj ((σ.facetIndex i).obj v))
      (b := (σ.facetIndex i).obj v (Fin.last n))) (fun s hs => hs) h
  obtain ⟨i, x, hx⟩ := y.2
  exact ⟨i, x, Subtype.ext hx⟩

/-- Joining in front carries restriction of the shape to restriction beside it. -/
theorem leadingJoin_push_shapeRestrict {k : ℕ} {K X X' : SSet.{0}}
    {q : K ⟶ nerve (MultiSimplex k)ᵒᵖ} {p : X ⟶ nerve (MultiSimplex r)ᵒᵖ} (φ : X' ⟶ X)
    {s : NerveSection q (((S.shapeAlgebras p).gridDiagram k).obj j)}
    {U : NerveSection (pairMap q p ≫ nerveMap (joinLeadingOp k r))
      ((S.gridDiagram (r + k)).obj j)}
    {U' : NerveSection (pairMap q (φ ≫ p) ≫ nerveMap (joinLeadingOp k r))
      ((S.gridDiagram (r + k)).obj j)}
    (hs : S.leadingJoin s = U) (e : U' = U.pullback (K ◁ φ)) :
    S.leadingJoin (s.push ((gridDiagramMap (S.shapeAlgebras p) (S.shapeAlgebras (φ ≫ p))
        (S.shapeRestrict p φ) k).app j)) = U' := by
  subst hs
  exact e.symm

/-- Restriction of algebras of the union of the facets to a facet. -/
noncomputable abbrev leadingFacetRestrict (i : ι) :
    ((S.shapeAlgebras (leadingUnionShape a c f)).gridDiagram m).obj j ⟶
      ((S.shapeAlgebras (leadingShape (c i))).gridDiagram m).obj j :=
  (gridDiagramMap (S.shapeAlgebras (leadingUnionShape a c f))
    (S.shapeAlgebras (leadingUnionFacet a c f i ≫ leadingUnionShape a c f))
    (S.shapeRestrict (leadingUnionShape a c f) (leadingUnionFacet a c f i)) m).app j

variable {T : NerveSection (fst ((joinStage m a c f).boundary v : SSet.{0}) P ≫
  (joinStage m a c f).boundaryProjection v) ((S.gridDiagram (r + m)).obj j)}

/-- A family on the boundary inverts the inert edges of the union of the facets. -/
theorem invertsLeading_leadingBoundaryBlocks
    (hT : ∀ i, NerveSection.IsFamily IsStablyCompositeLevel
      (p := baseProjection ((leadingIndex (c i) m).obj v))
      (T.restrictBase ((joinStage m a c f).facetMap i v))) :
    S.InvertsLeading (leadingBoundaryBlocks S T) := by
  intro u e he
  obtain ⟨i, e', rfl⟩ := exists_leadingUnionFacet_eq a c f e
  have h := invertsLeading_leadingFamilyBlocks S (hT i) u e' he
  rw [leadingFamilyBlocks_restrictBase_facetMap] at h
  exact h

variable {s : NerveSection (fst ((levelBase m).obj v) P ≫ baseProjection v)
  (((S.shapeAlgebras (leadingUnionShape a c f)).gridDiagram m).obj j)}
  (hs : S.leadingJoin s = leadingBoundaryBlocks S T) (hc : ∀ i l, (c i l).len ≤ 1) (hm : 1 ≤ m)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn 1))

include hs

/-- Restricted to a facet a section over the union joins to that of the facet. -/
theorem leadingJoin_push_leadingUnionFacet (i : ι) :
    S.leadingJoin (s.push (leadingFacetRestrict (f := f) S (m := m) (j := j) i)) =
      (leadingFamilyBlocks (a := c i) (v := v) S
        (T.restrictBase ((joinStage m a c f).facetMap i v))) :=
  leadingJoin_push_shapeRestrict S (leadingUnionFacet a c f i) hs
    (leadingFamilyBlocks_restrictBase_facetMap S i)

include hc hm hgood

/-- Beside a block the families on the boundary are the families of levels of algebras of the
union of the facets. -/
theorem isFamily_leadingBoundaryBlocks_iff :
    NerveSection.IsFamily ((joinStage m a c f).IsBoundaryLevel _) T ↔
      NerveSection.IsFamily IsStablyCompositeLevel s := by
  have hcov : ∀ x : (leadingUnion a c f : SSet.{0}) _⦋0⦌,
      ∃ i y, (leadingUnionFacet a c f i).app _ y = x := exists_leadingUnionFacet_eq a c f
  refine (isFamily_isBoundaryLevel_iff (joinStage m a c f) T).trans
    (Iff.trans ?_ (S.isFamily_iff_of_cover hcov hgood hm s).symm)
  exact forall_congr' fun i => isFamily_leadingFamilyBlocks_iff S
    (s := s.push (leadingFacetRestrict (f := f) S (m := m) (j := j) i))
    (leadingJoin_push_leadingUnionFacet S hs i) (hc i) hm hgood

omit hs hc hm hgood

/-- Splitting beside the block commutes with maps of parameters on the boundary. -/
theorem leadingBoundarySplit_along {P' : SSet.{0}} (ψ : P' ⟶ P)
    (h : S.InvertsLeading (leadingBoundaryBlocks S T))
    (h' : S.InvertsLeading (leadingBoundaryBlocks S (T.along ψ))) :
    S.leadingSplit (leadingBoundaryBlocks S (T.along ψ)) h' =
      (S.leadingSplit (leadingBoundaryBlocks S T) h).along ψ :=
  leadingSplit_pullback S ((levelBase m).obj v ◁ ψ) h h' (leadingBoundaryBlocks_along S ψ)

/-- Splitting beside the block commutes with maps of the other block on the boundary. -/
theorem leadingBoundarySplit_restrictBase {v' : MultiSimplex (m + 1)} (g : v' ⟶ v)
    (h : S.InvertsLeading (leadingBoundaryBlocks S T))
    (h' : S.InvertsLeading (leadingBoundaryBlocks (v := v') S
      (T.restrictBase ((joinStage m a c f).boundaryMap g)))) :
    S.leadingSplit (leadingBoundaryBlocks (v := v') S
        (T.restrictBase ((joinStage m a c f).boundaryMap g))) h' =
      (S.leadingSplit (leadingBoundaryBlocks S T) h).restrictBase ((levelBase m).map g) :=
  leadingSplit_pullback S ((levelBase m).map g ▷ P) h h' (leadingBoundaryBlocks_restrictBase S g)

/-- A family on the boundary is one of levels on each facet. -/
theorem isFamily_facet_of_boundarySpace {q : SimplexCategoryᵒᵖ}
    (t : (((joinStage m a c f).boundarySpace ((S.gridDiagram (r + m)).obj j)).obj (op v)).obj q)
    (i : ι) :
    NerveSection.IsFamily IsStablyCompositeLevel
      (p := baseProjection ((leadingIndex (c i) m).obj v))
      (t.1.restrictBase ((joinStage m a c f).facetMap i v)) :=
  (isFamily_isBoundaryLevel_iff (joinStage m a c f) t.1).1 t.2 i

include hc hm hgood

variable (a c f v j) in
/-- Split beside the block, a family on its boundary as a level of algebras of the union. -/
noncomputable def leadingBoundaryLevelsMap :
    ((joinStage m a c f).boundarySpace ((S.gridDiagram (r + m)).obj j)).obj (op v) ⟶
      (levelsSpace (((S.shapeAlgebras (leadingUnionShape a c f)).gridDiagram m).obj j)).obj
        (op v) where
  app _ := ↾fun t => ⟨S.leadingSplit (leadingBoundaryBlocks S t.1)
      (invertsLeading_leadingBoundaryBlocks S (isFamily_facet_of_boundarySpace S t)),
    (isFamily_leadingBoundaryBlocks_iff S (S.leadingJoin_leadingSplit _ _) hc hm hgood).1 t.2⟩
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun t => Subtype.ext
    (leadingBoundarySplit_along S (T := t.1) (SSet.stdSimplex.map g.unop)
      (invertsLeading_leadingBoundaryBlocks S (isFamily_facet_of_boundarySpace S t))
      (invertsLeading_leadingBoundaryBlocks S ((isFamily_isBoundaryLevel_iff (joinStage m a c f)
        (t.1.along (SSet.stdSimplex.map g.unop))).1 (t.2.along (SSet.stdSimplex.map g.unop)))))

theorem isIso_leadingBoundaryLevelsMap :
    IsIso (leadingBoundaryLevelsMap a c f v S j hc hm hgood) := by
  have hJ := bijective_leadingBoundaryParamMap (a := a) (c := c) (f := f) v
  have : ∀ q, IsIso ((leadingBoundaryLevelsMap a c f v S j hc hm hgood).app q) := fun q => by
    refine (isIso_iff_bijective _).2 ⟨fun t t' h => Subtype.ext ?_, fun s => ?_⟩
    · refine pullback_injective_of_bijective (hJ _) ?_
      exact (S.leadingJoin_leadingSplit _ (invertsLeading_leadingBoundaryBlocks S
          (isFamily_facet_of_boundarySpace S t))).symm.trans
        ((congrArg (fun x => S.leadingJoin (Subtype.val x)) h).trans
          (S.leadingJoin_leadingSplit _ (invertsLeading_leadingBoundaryBlocks S
            (isFamily_facet_of_boundarySpace S t'))))
    · obtain ⟨T, hT⟩ := exists_pullback_eq_of_bijective
        (F := (S.gridDiagram (r + m)).obj j)
        (p := fst ((joinStage m a c f).boundary v : SSet.{0}) (SSet.stdSimplex.obj q.unop) ≫
          (joinStage m a c f).boundaryProjection v) (hJ _) (S.leadingJoin s.1)
      have hfam := (isFamily_leadingBoundaryBlocks_iff S hT.symm hc hm hgood).2 s.2
      refine ⟨⟨T, hfam⟩, Subtype.ext (S.leadingJoin_injective ?_)⟩
      exact (S.leadingJoin_leadingSplit (leadingBoundaryBlocks S T)
        (invertsLeading_leadingBoundaryBlocks S
          ((isFamily_isBoundaryLevel_iff (joinStage m a c f) T).1 hfam))).trans hT
  exact NatIso.isIso_of_isIso_app _

/-- The split families on the boundaries are natural in the other indices. -/
theorem leadingBoundaryLevelsMap_natural {v' : MultiSimplex (m + 1)} (g : v' ⟶ v) :
    ((joinStage m a c f).boundarySpace ((S.gridDiagram (r + m)).obj j)).map g.op ≫
        leadingBoundaryLevelsMap a c f v' S j hc hm hgood =
      leadingBoundaryLevelsMap a c f v S j hc hm hgood ≫
        (levelsSpace (((S.shapeAlgebras (leadingUnionShape a c f)).gridDiagram m).obj j)).map
          g.op := by
  refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun t => Subtype.ext ?_
  exact leadingBoundarySplit_restrictBase S (T := t.1) g
    (invertsLeading_leadingBoundaryBlocks S (isFamily_facet_of_boundarySpace S t))
    (invertsLeading_leadingBoundaryBlocks S (isFamily_facet_of_boundarySpace S
      ((((joinStage m a c f).boundarySpace ((S.gridDiagram (r + m)).obj j)).map g.op).app q t)))

variable (a c f m j) in
/-- Beside a block the families on the boundary of its stage are, naturally in the other indices,
the levels of algebras of the union of its facets. -/
noncomputable def leadingBoundaryIso :
    (joinStage m a c f).boundarySpace ((S.gridDiagram (r + m)).obj j) ≅
      levelsSpace (((S.shapeAlgebras (leadingUnionShape a c f)).gridDiagram m).obj j) :=
  NatIso.ofComponents
    (fun v => @asIso _ _ _ _ (leadingBoundaryLevelsMap a c f v.unop S j hc hm hgood)
      (isIso_leadingBoundaryLevelsMap S hc hm hgood))
    fun g => leadingBoundaryLevelsMap_natural S hc hm hgood g.unop

variable (ha : ∀ l, (a l).len ≤ 1)

include ha

variable (a c f m) in
/-- Restriction to the boundary of the stage of a block is restriction of composite algebras to
the union of its facets. -/
theorem nonempty_arrowIso_restriction_shapeSpaceMap :
    Nonempty (Arrow.mk ((joinStage m a c f).restriction
        ((S.gridDiagram (r + m)).obj (Canon.SegalGamma.mk 1))) ≅
      Arrow.mk (shapeSpaceMap S m (leadingShape a) hgood hm (leadingUnion a c f).ι)) := by
  refine ⟨Arrow.isoMk (f := Arrow.mk _) (g := Arrow.mk _)
    (leadingLevelsIso m a S (Canon.SegalGamma.mk 1) ha hm hgood ≪≫
      (shapeSpaceLevelsIso S m (leadingShape a) hgood hm).symm)
    (leadingBoundaryIso m a c f S (Canon.SegalGamma.mk 1) hc hm hgood ≪≫
      (shapeSpaceLevelsIso S m (leadingUnionShape a c f) hgood hm).symm) ?_⟩
  have key : (leadingLevelsIso m a S (Canon.SegalGamma.mk 1) ha hm hgood).hom ≫
        shapeLevelsMap S m (leadingShape a) hgood hm (leadingUnion a c f).ι =
      (joinStage m a c f).restriction ((S.gridDiagram (r + m)).obj (Canon.SegalGamma.mk 1)) ≫
        (leadingBoundaryIso m a c f S (Canon.SegalGamma.mk 1) hc hm hgood).hom := by
    refine NatTrans.ext (funext fun w => SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _
      fun t => Subtype.ext ?_)
    exact (leadingSplit_shapeRestrict S (leadingUnion a c f).ι
      (invertsLeading_leadingFamilyBlocks S t.2)
      (invertsLeading_leadingBoundaryBlocks S (isFamily_facet_of_boundarySpace S
        (((joinStage m a c f).restriction _).app w |>.app q t)))
      (leadingBoundaryBlocks_restriction S t.1)).symm
  exact comm_of_isos _ _ _ _ key
    (shapeSpaceMap_comp_shapeSpaceLevelsIso S m (leadingShape a) hgood hm (leadingUnion a c f).ι)

end HigherCat.Bridge
