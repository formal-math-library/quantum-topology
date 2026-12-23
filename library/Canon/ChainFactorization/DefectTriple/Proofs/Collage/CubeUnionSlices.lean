/-
Cubes below a manifold are cofinal among the unions of plain split cubes over it.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.TaggedSlices
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.CubesBelowUnions
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.DiskSliceColimit
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Tube.UnionIsos

/-!
# Unions of cubes over one piece

The cubes below a manifold go to the unions of their plain split cubes and the manifold to the
union of its one piece.  This meets all unions of plain split cubes up to isomorphism and is a
homotopy equivalence on maps out of them, so it is cofinal on the slices over the manifold.  The
merging of the cubes is a transformation to the inclusion of pieces among unions.

See more: Lurie, *Classification of topological field theories*, Construction 4.1.18.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.partsNerve`, `belowUnionsNerve`: the two maps of coherent nerves.
* `FieldTheoryResults.DefectTriple.isCofinal_partsSlice`: cofinality.
* `FieldTheoryResults.DefectTriple.isNatural_mergeHom`: naturality of the merging.
-/

open CategoryTheory Simplicial SimplicialCategory Opposite SSet InfinityCat FactorizationHomology
  ChainFactorization
open InfinityCat.OperadicNerve (Objects)
open SSet.overVertex (fullSlice)

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- The edge of an isomorphism in a coherent nerve is an equivalence. -/
theorem exists_equivalenceEdge_objVertex {C : Type 1} [Category.{0} C] [SimplicialCategory C]
    {A B : C} (e : A ≅ B) :
    ∃ f : SSet.Edge (CoherentNerve.objVertex A) (CoherentNerve.objVertex B),
      SSet.IsEquivalenceEdge_o f := by
  obtain ⟨h₁⟩ := (nerve.nonempty_compStruct_iff e.hom e.inv (𝟙 A)).2 e.hom_inv_id
  obtain ⟨h₂⟩ := (nerve.nonempty_compStruct_iff e.inv e.hom (𝟙 B)).2 e.inv_hom_id
  rw [nerve.edgeMk_id] at h₁ h₂
  let I : (nerve.edgeMk e.hom).InvStruct := ⟨nerve.edgeMk e.inv, h₁, h₂⟩
  exact ⟨(nerve.edgeMk e.hom).map (CoherentNerve.ofNerve C), ⟨I.map (CoherentNerve.ofNerve C)⟩⟩

/-- Natural morphisms between continuous functors commute with all simplices of maps. -/
theorem isNatural_continuousFunctor {C C' : Type 1} [Category.{0} C] [Category.{0} C']
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
    {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
    {hC' : ∀ X Y Z : C', Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2} {G₀ G₁ : C ⥤ C'}
    (hG₀ : ∀ X Y : C, Continuous fun f : X ⟶ Y => G₀.map f)
    (hG₁ : ∀ X Y : C, Continuous fun f : X ⟶ Y => G₁.map f) (η : G₀ ⟶ G₁) :
    CoherentNerve.IsNatural (F₀ := continuousFunctor (hC := hC) (hC' := hC') G₀ hG₀)
      (F₁ := continuousFunctor (hC := hC) (hC' := hC') G₁ hG₁) fun X => η.app X := by
  intro X Y e x
  refine OperadicNerve.Objects.simplexMap_injective (ContinuousMap.ext fun t => ?_)
  rw [OperadicNerve.Objects.simplexMap_sComp, OperadicNerve.Objects.simplexMap_sComp]
  refine (congrArg₂ (fun a b => a ≫ b) (OperadicNerve.Objects.simplexMap_constSimplex _ e t)
    rfl).trans (Eq.trans ?_ (congrArg₂ (fun a b => a ≫ b) rfl
      (OperadicNerve.Objects.simplexMap_constSimplex _ e t)).symm)
  exact (η.naturality (OperadicNerve.Objects.simplexMap x t)).symm

variable {d n : ℕ} {G : FramedManifold n}

variable (d G) in
/-- The cubes below the manifold as unions of split cubes, on coherent nerves. -/
abbrev partsNerve : belowNerve G ⟶ unionsNerve d n :=
  CoherentNerve.mapOfEnriched (continuousFunctor (hC := (belowClass G).continuous_comp)
    (cubesBelowFunctor d G) continuous_cubesBelowFunctor_map)

variable (d G) in
/-- The pieces below the manifold as unions of one piece, on coherent nerves. -/
abbrev belowUnionsNerve : belowNerve G ⟶ unionsNerve d n :=
  CoherentNerve.mapOfEnriched (continuousFunctor (hC := (belowClass G).continuous_comp)
    (belowUnions d G) continuous_belowUnions_map)

variable (d G) in
/-- The merging, as morphisms between the values of the two functors. -/
def mergeHom : cubesBelowFunctor d G ⟶ belowUnions d G where
  app a := partsMerge d a.down.1
  naturality _ _ f := partsMap_comp_partsMerge f.1 f.2

/-- The merging commutes with all simplices. -/
theorem isNatural_mergeHom :
    CoherentNerve.IsNatural
      (F₀ := continuousFunctor (hC := (belowClass G).continuous_comp)
        (hC' := FormalUnion.continuous_comp DefectPiece.continuous_comp) (cubesBelowFunctor d G)
        continuous_cubesBelowFunctor_map)
      (F₁ := continuousFunctor (hC := (belowClass G).continuous_comp)
        (hC' := FormalUnion.continuous_comp DefectPiece.continuous_comp) (belowUnions d G)
        continuous_belowUnions_map) fun X => (mergeHom d G).app X :=
  isNatural_continuousFunctor _ _ (mergeHom d G)

/-- The manifold goes to the union of its piece. -/
theorem partsNerve_topVertex :
    (partsNerve d G).app _ (topVertex G) = unionVertex (pieceUnion d (Sum.inr G)) :=
  vertex_eq_of_point rfl

/-- Unions of cubes go to unions of plain split cubes. -/
theorem hasAtoms_partsNerve (a : (belowNerve G) _⦋0⦌) (ha : IsCubePiece G a) :
    HasAtoms (fun b => Nonempty (b ≅ DefectPiece.cube d n false true))
      ((partsNerve d G).app _ a) := by
  obtain ⟨k, hk⟩ := ha
  have e : vertexUnion ((partsNerve d G).app _ a) = splitCubes (plainUnion d n k) :=
    congrArg (partsUnion d) hk
  have key : ∀ S : DefectUnion d n, S = splitCubes (plainUnion d n k) →
      DefectUnion.All (fun b => Nonempty (b ≅ DefectPiece.cube d n false true)) S := by
    rintro _ rfl c
    exact ⟨Iso.refl _⟩
  exact key _ e

/-- On maps out of the cubes the map is a weak equivalence. -/
theorem isWeakEquivalence_fibreMap_partsNerve (v w : (belowNerve G) _⦋0⦌) (hv : IsCubePiece G v) :
    Canon.IsWeakEquivalence (fibreMap (partsNerve d G) (SSet.yonedaEquiv.symm v) w) := by
  refine SSet.isWeakEquivalence_fibreMap_of_enrichedFunctor _
    (fun a b => inferInstanceAs (KanComplex (TopCat.toSSet.obj (TopCat.of (a ⟶ b)))))
    (fun a b => inferInstanceAs (KanComplex (TopCat.toSSet.obj (TopCat.of (a ⟶ b)))))
    _ (fun _ _ => rfl) v w ?_
  obtain ⟨E, hE⟩ := exists_homotopyEquiv_cubesBelowFunctor (d := d) (SSet.coneSlice.point v)
    (SSet.coneSlice.point w) hv
  have h' := Canon.IsWeakEquivalence.toSSet_map
    (X := TopCat.of (SSet.coneSlice.point v ⟶ SSet.coneSlice.point w))
    (Y := TopCat.of ((cubesBelowFunctor d G).obj (SSet.coneSlice.point v) ⟶
      (cubesBelowFunctor d G).obj (SSet.coneSlice.point w))) E
  exact (congrArg (fun φ => Canon.IsWeakEquivalence (TopCat.toSSet.map φ))
    (TopCat.hom_ext (ContinuousMap.ext hE) : TopCat.ofHom E.toFun =
      TopCat.ofHom ⟨fun f => (cubesBelowFunctor d G).map f,
        continuous_cubesBelowFunctor_map _ _⟩)).mp h'

/-- **Cubes below the manifold go cofinally to the unions of plain split cubes over its piece.** -/
theorem isCofinal_partsSlice :
    SSet.IsCofinal (partSliceMap (partsNerve d G) hasAtoms_partsNerve (topVertex G)) := by
  have : ∀ a b : EmbClass.Obj.{1} (belowClass G), KanComplex (sHom a b) :=
    fun a b => inferInstanceAs (KanComplex (TopCat.toSSet.obj (TopCat.of (a ⟶ b))))
  have : ∀ a b : Objects (FormalUnion.continuous_comp (UA := DefectPiece.points d n)
      DefectPiece.continuous_comp), KanComplex (sHom a b) :=
    fun a b => inferInstanceAs (KanComplex (TopCat.toSSet.obj (TopCat.of (a ⟶ b))))
  have : Quasicategory (belowNerve G) := CategoryTheory.SimplicialNerve.quasicategory
  have : Quasicategory (unionsNerve d n) := CategoryTheory.SimplicialNerve.quasicategory
  refine isCofinal_partSliceMap hasAtoms_partsNerve
    (fun a b ha _ => ?_) (fun a ha => ?_) fun q hq => ?_
  · rw [← SSet.yonedaEquiv.symm_apply_apply a]
    exact isWeakEquivalence_fibreMap_partsNerve _ b ha
  · rw [← SSet.yonedaEquiv.symm_apply_apply a]
    exact isWeakEquivalence_fibreMap_partsNerve _ _ ha
  · let S := vertexUnion q
    let a : (belowNerve G) _⦋0⦌ := CoherentNerve.vertexOf
      (⟨⟨Sum.inl S.card, (isRect_id_iff _).2 ⟨_, rfl⟩⟩⟩ : EmbClass.Obj.{1} (belowClass G))
    have hS : HasAtoms (fun b => Nonempty (b ≅ DefectPiece.cube d n false true)) q := hq
    let e : S ≅ splitCubes (plainUnion d n S.card) :=
      FormalUnion.isoOfAtoms (k := S.card) fun c => (hS c).some
    let O := Objects (FormalUnion.continuous_comp (UA := DefectPiece.points d n)
      DefectPiece.continuous_comp)
    let S₁ : O := S
    let S₂ : O := splitCubes (plainUnion d n S.card)
    let e' : S₁ ≅ S₂ := e
    obtain ⟨f, hf⟩ := exists_equivalenceEdge_objVertex e'
    have h₀ : unionVertex S = q := vertex_eq_of_point rfl
    have h₁ : unionVertex (splitCubes (plainUnion d n S.card)) = (partsNerve d G).app _ a :=
      vertex_eq_of_point rfl
    exact ⟨a, Edge.mk f.edge (f.src_eq.trans h₀) (f.tgt_eq.trans h₁), ⟨_, rfl⟩,
      isEquivalenceEdge_of_edge_eq (e := f) rfl hf⟩

end FieldTheoryResults.DefectTriple

end
