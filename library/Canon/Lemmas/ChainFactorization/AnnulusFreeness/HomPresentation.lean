/-
The free presentations of the hom functors of the open inclusion.
-/
import Canon.ChainFactorization.OpenCategory.Inclusion
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.Generation
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.PresentationNormalForm
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.UnionCorners

/-!
# The bimodule of annuli is free and splits along unions

For every object `b` of `OC^d_Λ` the hom functor `a ↦ OC^d_Λ(a, b)` on `O^d_Λ` is presented by
the generators of the words at the circles of `b`, free modulo units (Costello, Theorem 6.2.4),
and these presentations split along disjoint unions, so push-forwards along the inclusion of
`O^d_Λ` have a normal form.

* `ChainFactorization.homPresentation`: the presentations.
* `ChainFactorization.openNormalForm`: the normal form.
-/

universe u

noncomputable section

namespace ChainFactorization

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory DerivedExtension AnnulusFreeness
  CellList OpenClosed
open scoped DirectSum

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- A chain as a morphism of `O^d_Λ`. -/
def openHom {X Y : Open K d L} (x : SurfaceChains K d X.obj.boundary Y.obj.boundary) : X ⟶ Y :=
  ObjectProperty.homMk x

/-- An open boundary type as an object of `O^d_Λ`. -/
abbrev openObj (T : OpenClosedBoundary L) (hT : T.numClosed = 0) : Open K d L := ⟨⟨T⟩, hT⟩

/-- The chain of a cell without boundary of degree zero is a closed morphism of degree zero. -/
theorem closedDegZero_openHom {X Y : Open K d L} {l : CellList X.obj.boundary Y.obj.boundary}
    (hl : l.IsNodal) (hdeg : l.degree d = 0) (hb : boundarySum K d l = 0) :
    closedDegZero (Open K d L) (openHom (chainClass K d l) : X ⟶ Y) :=
  ⟨show chainClass K d l ∈ chainsOfDegree K d _ _ 0 from hdeg ▸ chainClass_mem l,
    InducedCategory.hom_ext ((boundaryChain_chainClass hl).trans hb)⟩

/-- The composite of two cells along open boundaries, as morphisms. -/
theorem glueChain_openGlue {α β γ : OpenClosedBoundary L} (hβ : β.numClosed = 0)
    {l : CellList α β} (hl : l.IsNodal) {r : CellList β γ} (hr : r.IsNodal) :
    glueChain K d α β γ (chainClass K d l) (chainClass K d r) = chainClass K d (openGlue l r) :=
  (glueChain_chainClass hl hr).trans (glueSum_eq_chainClass K d hβ l r)

/-- Composing with a generator is grafting, on chains. -/
theorem glueChain_genCell {α β : OpenClosedBoundary L} (hα : α.numClosed = 0) (w : Words β)
    (x : SurfaceChains K d α (cutBoundary β w.1)) :
    glueChain K d α (cutBoundary β w.1) β x (chainClass K d (genCell w.1)) =
      graftChain K d w.1 hα w.2 x :=
  DFunLike.congr_fun (f := (glueChain K d α (cutBoundary β w.1) β).flip
      (chainClass K d (genCell w.1))) (surfaceChains_ext fun _ hφ =>
    ((glueChain_chainClass hφ (isNodal_genCell w.1 w.2)).trans
      (glueSum_genCell K d hα w.2 hφ))) x

section Presentation

variable (b : OpenClosed K d L) (w : Words b.boundary)

/-- The object over which a generator lives. -/
abbrev genTarget : Open K d L := openObj (cutBoundary b.boundary w.1) rfl

/-- The object from which a unit starts. -/
abbrev unitSource (j : Fin (unitCorners w.1).length) : Open K d L :=
  openObj (dropBoundary (cutBoundary b.boundary w.1) (unitSlot w.1 j)) rfl

/-- A unit as a morphism. -/
def unitCellHom (j : Fin (unitCorners w.1).length) : unitSource b w j ⟶ genTarget b w :=
  openHom (chainClass K d (unitCell (cutBoundary b.boundary w.1) (unitSlot w.1 j)))

/-- A merge as a morphism. -/
def mergeCellHom (j : Fin (unitCorners w.1).length) : genTarget b w ⟶ unitSource b w j :=
  openHom (chainClass K d (mergeCell (cutBoundary b.boundary w.1) (unitSlot w.1 j)
    (mergeSlot w.1 j) (mergeSlot_ne_unitSlot w.1 j)))

omit [Field K] [CharZero K] in
theorem isNodal_unitCellHom (j : Fin (unitCorners w.1).length) :
    (unitCell (cutBoundary b.boundary w.1) (unitSlot w.1 j)).IsNodal :=
  isNodal_unitCell _ rfl (unitSlot_src_eq_tgt j)

omit [Field K] [CharZero K] in
theorem isNodal_mergeCellHom (j : Fin (unitCorners w.1).length) :
    (mergeCell (cutBoundary b.boundary w.1) (unitSlot w.1 j) (mergeSlot w.1 j)
      (mergeSlot_ne_unitSlot w.1 j)).IsNodal :=
  isNodal_mergeCell _ _ _ rfl (unitSlot_src_eq_tgt j) (mergeSlot_src j)

theorem unitCellHom_mergeCellHom (j : Fin (unitCorners w.1).length) :
    unitCellHom b w j ≫ mergeCellHom b w j = 𝟙 _ :=
  InducedCategory.hom_ext <|
    (glueChain_openGlue rfl (isNodal_unitCellHom b w j) (isNodal_mergeCellHom b w j)).trans
      (chainClass_unitCell_mergeCell rfl (unitSlot_src_eq_tgt j) (mergeSlot_src j) _)

theorem exchange_unitCellHom {i j : Fin (unitCorners w.1).length} (h : i < j) :
    (mergeCellHom b w i ≫ unitCellHom b w i) ≫ (mergeCellHom b w j ≫ unitCellHom b w j) ≫
        (mergeCellHom b w i ≫ unitCellHom b w i) =
      (mergeCellHom b w i ≫ unitCellHom b w i) ≫ (mergeCellHom b w j ≫ unitCellHom b w j) := by
  obtain ⟨ψ, hψ, e⟩ := exists_exchange (K := K) (d := d) (T := cutBoundary b.boundary w.1) rfl
    (unitSlot_src_eq_tgt i) (unitSlot_src_eq_tgt j) (mergeSlot_src j)
    (mergeSlot_ne_unitSlot w.1 j) (unitSlot_injective.ne (ne_of_lt h))
    (unitSlot_ne_mergeSlot h)
  have hu := isNodal_unitCellHom b w
  have hr := isNodal_mergeCellHom b w
  have key : (unitCellHom b w i ≫ mergeCellHom b w j) ≫ unitCellHom b w j =
      openHom (X := unitSource b w i) (Y := unitSource b w i) (chainClass K d ψ) ≫
        unitCellHom b w i :=
    InducedCategory.hom_ext <| by
      show glueChain K d _ _ _ (glueChain K d _ _ _ (chainClass K d _) (chainClass K d _))
          (chainClass K d _) = glueChain K d _ _ _ (chainClass K d ψ) (chainClass K d _)
      rw [glueChain_openGlue rfl (hu i) (hr j),
        glueChain_openGlue rfl ((hu i).openGlue rfl (hr j)) (hu j),
        glueChain_openGlue rfl hψ (hu i)]
      exact e
  simp only [Category.assoc] at key ⊢
  rw [reassoc_of% key, reassoc_of% (unitCellHom_mergeCellHom b w i)]
  exact congrArg (mergeCellHom b w i ≫ ·) key.symm

/-- The functor of which the generators are elements. -/
abbrev openHomFunctor : ContravariantFunctor.{u, u, u, u} K (Open K d L) :=
  homFunctor (openInclusion K d L) b

theorem act_gen (a : Open K d L) (φ : a ⟶ genTarget b w) :
    (openHomFunctor b).act φ (chainClass K d (genCell w.1)) =
      graftChain K d w.1 a.property w.2 φ.hom :=
  glueChain_genCell a.property w φ.hom

/-- **The hom functor of the inclusion is freely presented by the generators of the words.** -/
def homPresentation : FreePresentation (openHomFunctor b) where
  Index := Words b.boundary
  target := genTarget b
  weight w := CellList.weight w.1
  degree w := wordDegree w.1
  gen w := chainClass K d (genCell w.1)
  gen_mem w := show chainClass K d (genCell w.1) ∈ chainsOfDegree K d _ _ _ from
    degree_genCell w.1 d ▸ chainClass_mem _
  numUnits w := (unitCorners w.1).length
  source := unitSource b
  unit := unitCellHom b
  merge := mergeCellHom b
  unit_mem w j := closedDegZero_openHom (isNodal_unitCellHom b w j) (degree_unitCell _ d)
    (boundarySum_unitCell K d _)
  merge_mem w j := closedDegZero_openHom (isNodal_mergeCellHom b w j) (degree_mergeCell _ _ _ d)
    (boundarySum_mergeCell K d _ _ _)
  unit_merge := unitCellHom_mergeCellHom b
  exchange w := exchange_unitCellHom b w
  act_unit w j := by
    have h := (mem_unitCorners w.1).1 (List.get_mem (unitCorners w.1) j)
    exact (glueChain_openGlue rfl (isNodal_unitCellHom b w j) (isNodal_genCell w.1 w.2)).trans
      (chainClass_openGlue_genCell_eq_zero w.2 h.1 h.2)
  span_gen a := by
    intro x _
    refine Submodule.iSup_induction (R := K)
      (fun w : Words b.boundary => LinearMap.range
        (graftChain (α := a.obj.boundary) K d w.1 a.property w.2))
      (motive := fun x => x ∈ (⨆ w : Words b.boundary, LinearMap.range
        (((openHomFunctor b).act (a := a) (a' := genTarget b w)).flip
          (chainClass K d (genCell w.1)))))
      ((iSup_range_graftChain K d a.property).ge Submodule.mem_top)
      (fun w => ?_) (Submodule.zero_mem _) fun _ _ => Submodule.add_mem _
    rintro _ ⟨y, rfl⟩
    exact le_iSup (fun w : Words b.boundary => LinearMap.range
      (((openHomFunctor b).act (a := a) (a' := genTarget b w)).flip
        (chainClass K d (genCell w.1)))) w ⟨openHom y, act_gen b w a (openHom y)⟩
  relations a z hz w := by
    classical
    let z' := DirectSum.lmap (fun w : Words b.boundary =>
      (fullHom (R := K) _ a (genTarget b w)).toLinearMap) z
    have hz' : DirectSum.toModule K (Words b.boundary) (SurfaceChains K d a.obj.boundary b.boundary)
        (fun w => graftChain (α := a.obj.boundary) K d w.1 a.property w.2) z' = 0 := by
      refine Eq.trans ?_ hz
      refine LinearMap.congr_fun (f := (DirectSum.toModule K (Words b.boundary) _
        (fun w => graftChain (α := a.obj.boundary) K d w.1 a.property w.2)) ∘ₗ DirectSum.lmap
          (fun w : Words b.boundary => (fullHom (R := K) _ a (genTarget b w)).toLinearMap))
        (DirectSum.linearMap_ext _ fun w => LinearMap.ext fun φ => ?_) z
      simp only [LinearMap.comp_apply, DirectSum.lmap_lof, DirectSum.toModule_lof]
      erw [DirectSum.toModule_lof]
      exact (act_gen b w a φ).symm
    have h := (unitCells_le_span K d a.property)
      (mem_unitCells_of_graftChain_eq_zero K d a.property z' hz' w)
    have hle : Submodule.span K {x | ∃ (j : Fin (unitCorners w.1).length)
        (ψ : CellList a.obj.boundary (dropBoundary (cutBoundary b.boundary w.1) (unitSlot w.1 j))),
          ψ.IsNodal ∧ x = chainClass K d (openGlue ψ (unitCell (cutBoundary b.boundary w.1)
            (unitSlot w.1 j)))} ≤
        Submodule.map (fullHom (R := K) _ a (genTarget b w)).toLinearMap
          (⨆ j, LinearMap.range (Linear.rightComp K a (unitCellHom b w j))) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, ψ, hψ, rfl⟩
      exact ⟨_, Submodule.mem_iSup_of_mem j
        ⟨openHom (X := a) (Y := unitSource b w j) (chainClass K d ψ), rfl⟩,
          glueChain_openGlue rfl hψ (isNodal_unitCellHom b w j)⟩
    obtain ⟨y, hy, hy'⟩ := hle h
    have hzw : z' w = (z w).hom := DirectSum.lmap_apply _ _ _
    rwa [show z w = y from InducedCategory.hom_ext (hzw.symm.trans hy'.symm)]
  d_gen w := by
    show boundaryChain K d (cutBoundary b.boundary w.1) b.boundary
      (chainClass K d (genCell w.1)) ∈ _
    rw [boundaryChain_chainClass (isNodal_genCell w.1 w.2)]
    refine Submodule.iSup_induction (R := K)
      (fun w' : Words b.boundary => ⨆ (_ : CellList.weight w'.1 < CellList.weight w.1),
        LinearMap.range (graftChain (α := cutBoundary b.boundary w.1) K d w'.1 rfl w'.2))
      (motive := fun x => x ∈ (⨆ (w' : Words b.boundary)
        (_ : CellList.weight w'.1 < CellList.weight w.1), LinearMap.range
        (((openHomFunctor b).act (a := genTarget b w) (a' := genTarget b w')).flip
          (chainClass K d (genCell w'.1)))))
      (boundarySum_genCell_mem K d w) (fun w' x hx => ?_) (Submodule.zero_mem _)
      fun _ _ => Submodule.add_mem _
    rcases em (CellList.weight w'.1 < CellList.weight w.1) with hw' | hw'
    · rw [iSup_pos hw'] at hx
      obtain ⟨y, rfl⟩ := hx
      exact le_iSup₂ (f := fun (w' : Words b.boundary)
        (_ : CellList.weight w'.1 < CellList.weight w.1) => LinearMap.range
          (((openHomFunctor b).act (a := genTarget b w) (a' := genTarget b w')).flip
            (chainClass K d (genCell w'.1)))) w' hw'
        ⟨openHom (X := genTarget b w) (Y := genTarget b w') y,
          act_gen b w' (genTarget b w) (openHom y)⟩
    · rw [iSup_neg hw', Submodule.mem_bot] at hx
      subst hx
      exact Submodule.zero_mem _

end Presentation

/-- The words of a union are pairs of words. -/
def wordsUnion (β β' : OpenClosedBoundary L) : Words β × Words β' ≃ Words (β.union β') where
  toFun w := ⟨unionWords w.1.1 w.2.1, fun c => by
    induction c using Fin.addCases with
    | left i => exact fun h => w.1.2 i ((Fin.append_left w.1.1 w.2.1 i).symm.trans h)
    | right i => exact fun h => w.2.2 i ((Fin.append_right w.1.1 w.2.1 i).symm.trans h)⟩
  invFun w := (⟨fun c => w.1 (Fin.castAdd _ c), fun c => w.2 _⟩,
    ⟨fun c => w.1 (Fin.natAdd _ c), fun c => w.2 _⟩)
  left_inv w := Prod.ext (Subtype.ext (funext fun c => Fin.append_left w.1.1 w.2.1 c))
    (Subtype.ext (funext fun c => Fin.append_right w.1.1 w.2.1 c))
  right_inv w := Subtype.ext (Fin.append_castAdd_natAdd (f := w.1))

theorem sum_unionWords {β β' : OpenClosedBoundary L} {M : Type*} [AddCommMonoid M]
    (F : List L → M) (w : Fin β.numClosed → List L) (w' : Fin β'.numClosed → List L) :
    ∑ c, F (unionWords w w' c) = ∑ c, F (w c) + ∑ c, F (w' c) := by
  refine (Fin.sum_univ_add (a := β.numClosed) (b := β'.numClosed) _).trans ?_
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ => ?_) (Finset.sum_congr rfl fun c _ => ?_)
  · exact congrArg F (Fin.append_left w w' c)
  · exact congrArg F (Fin.append_right w w' c)

section Unions

variable {T T' T'' γ β β' : OpenClosedBoundary L} {hT : T.numClosed = 0} {hT' : T'.numClosed = 0}
  {hT'' : T''.numClosed = 0}

/-- An identification of a union with a boundary type, as an isomorphism of `O^d_Λ`. -/
def unionIso (hT : T.numClosed = 0) (hT' : T'.numClosed = 0) (hT'' : T''.numClosed = 0)
    (e : BoundaryIso (T.union T') T'') :
    tensorObj (openObj T hT : Open K d L) (openObj T' hT') ≅ openObj T'' hT'' :=
  InducedCategory.isoMk (OpenClosed.relabelIso e)

theorem closedDegZero_unionIso (e : BoundaryIso (T.union T') T'') :
    closedDegZero (Open K d L) (unionIso (K := K) (d := d) hT hT' hT'' e).hom :=
  closedDegZero_openHom (X := tensorObj (openObj T hT) (openObj T' hT')) (Y := openObj T'' hT'')
    (isNodal_relabelling_iso e) (degree_relabelling _ _ _ _ d)
    (show boundarySum K d (relabelling (T.union T') T'' e.closed e.intervals) = 0 by
      rw [boundarySum, boundaryTerms_relabelling, signedSum_nil])

/-- A union of two cells equal to a renamed cell, as an equation of morphisms. -/
theorem tensorHom_eq_map_unionIso_comp {b b' : OpenClosed K d L}
    (e : BoundaryIso (T.union T') T'') {g : CellList T b.boundary}
    {g' : CellList T' b'.boundary} {g'' : CellList T'' (tensorObj b b').boundary}
    (hg : g''.IsNodal)
    (h : chainClass K d (g.disjointUnion g') =
      chainClass K d (g''.reindex e.symm (BoundaryIso.refl (b.boundary.union b'.boundary)))) :
    (tensorHom (R := K)
        (chainClass K d g : (openInclusion K d L).obj (openObj T hT) ⟶ b)
        (chainClass K d g' : (openInclusion K d L).obj (openObj T' hT') ⟶ b')) =
      (openInclusion K d L).map (unionIso hT hT' hT'' e).hom ≫
        (chainClass K d g'' : (openInclusion K d L).obj (openObj T'' hT'') ⟶ tensorObj b b') := by
  show unionChains K d T b.boundary T' b'.boundary (chainClass K d g) (chainClass K d g') =
    glueChain K d _ _ _ (surfaceRelabel K d e) (chainClass K d g'')
  rw [unionChains_chainClass, surfaceRelabel,
    glueChain_chainClass (isNodal_relabelling_iso e) hg,
    glueSum_relabelling_iso_left e hg, h]
  rfl

/-- A renamed union equal to a cell, as an equation of endomorphisms. -/
theorem tensorHom_comp_unionIso (e : BoundaryIso (T.union T') T'')
    {φ : openObj (K := K) (d := d) T hT ⟶ openObj T hT}
    {φ' : openObj (K := K) (d := d) T' hT' ⟶ openObj T' hT'}
    {ψ : openObj (K := K) (d := d) T'' hT'' ⟶ openObj T'' hT''} {l : CellList T T}
    {r : CellList T' T'} {x : CellList T'' T''} (hl : l.IsNodal) (hr : r.IsNodal)
    (hx : x.IsNodal) (hφ : φ.hom = chainClass K d l) (hφ' : φ'.hom = chainClass K d r)
    (hψ : ψ.hom = chainClass K d x)
    (h : chainClass K d ((l.disjointUnion r).reindex e e) = chainClass K d x) :
    tensorHom φ φ' ≫ (unionIso hT hT' hT'' e).hom = (unionIso hT hT' hT'' e).hom ≫ ψ := by
  refine InducedCategory.hom_ext ?_
  show glueChain K d _ _ _ (unionChains K d T T T' T' φ.hom φ'.hom) (surfaceRelabel K d e) =
    glueChain K d _ _ _ (surfaceRelabel K d e) ψ.hom
  rw [hφ, hφ', hψ, unionChains_chainClass, surfaceRelabel,
    glueChain_chainClass (hl.disjointUnion hr) (isNodal_relabelling_iso e),
    glueSum_relabelling_iso_right e (hl.disjointUnion hr),
    glueChain_chainClass (isNodal_relabelling_iso e) hx,
    glueSum_relabelling_iso_left e hx]
  have h' := chainClass_reindex_congr e.symm (BoundaryIso.refl T'')
    (h.trans (chains_one_smul _).symm)
  rwa [reindex_reindex, BoundaryIso.self_trans_symm, BoundaryIso.trans_refl, chains_one_smul]
    at h'

end Unions

/-- The identification of the targets of two generators with that of the joined words. -/
abbrev cutUnionIso (b b' : OpenClosed K d L) (w : Words b.boundary) (w' : Words b'.boundary) :
    tensorObj (genTarget b w) (genTarget b' w') ≅
      genTarget (tensorObj b b') (wordsUnion b.boundary b'.boundary (w, w')) :=
  unionIso (T := cutBoundary b.boundary w.1) (T' := cutBoundary b'.boundary w'.1)
    (T'' := cutBoundary (tensorObj b b').boundary (wordsUnion b.boundary b'.boundary (w, w')).1)
    rfl rfl rfl (cutUnion w.1 w'.1)

/-- The comparison maps of any splitting of the inclusion are identities. -/
theorem splitting_ν (s : Splitting (openInclusion K d L)) (a a' : Open K d L) : s.ν a a' = 𝟙 _ :=
  (Category.id_comp (s.ν a a')).symm.trans (s.μ_ν a a')

/-- The idempotent of a unit, as a chain. -/
theorem hom_unitIdem (b : OpenClosed K d L) (w : Words b.boundary)
    (j : Fin (unitCorners w.1).length) :
    (unitIdem (homPresentation (K := K) (d := d)) (b := b) w j).hom =
      chainClass K d (unitIdemCell w.1 j) :=
  glueChain_openGlue rfl (isNodal_mergeCellHom b w j) (isNodal_unitCellHom b w j)

omit [Field K] [CharZero K] in
theorem isNodal_unitIdemCell (b : OpenClosed K d L) (w : Words b.boundary)
    (j : Fin (unitCorners w.1).length) : (unitIdemCell w.1 j).IsNodal :=
  (isNodal_mergeCellHom b w j).openGlue rfl (isNodal_unitCellHom b w j)

/-- The identity is the chain of strips. -/
theorem hom_id_open (X : Open K d L) :
    InducedCategory.Hom.hom (𝟙 X) = chainClass K d
      (relabelling X.obj.boundary X.obj.boundary (Equiv.refl _) (Equiv.refl _)) := rfl

/-- The idempotent of a unit of the first word goes to that of the joined words. -/
theorem unitIdem_union_left {b b' : OpenClosed K d L} (w : Words b.boundary)
    (w' : Words b'.boundary) (j : Fin (unitCorners w.1).length) :
    tensorHom (unitIdem (homPresentation (K := K) (d := d)) (b := b) w j)
        (𝟙 (genTarget b' w')) ≫ (cutUnionIso b b' w w').hom =
      (cutUnionIso b b' w w').hom ≫
        unitIdem (homPresentation (K := K) (d := d)) (b := tensorObj b b')
          (wordsUnion b.boundary b'.boundary (w, w')) (unitUnion w.1 w'.1 (.inl j)) :=
  tensorHom_comp_unionIso (cutUnion w.1 w'.1)
    (x := unitIdemCell (wordsUnion b.boundary b'.boundary (w, w')).1 (unitUnion w.1 w'.1 (.inl j)))
    (isNodal_unitIdemCell b w j) (isNodal_relabelling_refl _)
    (isNodal_unitIdemCell (tensorObj b b') _ _)
    (hom_unitIdem b w j) (hom_id_open _) (hom_unitIdem (tensorObj b b') _ _)
    (chainClass_idem_union_left w.1 w'.1 j)

/-- The idempotent of a unit of the second word goes to that of the joined words. -/
theorem unitIdem_union_right {b b' : OpenClosed K d L} (w : Words b.boundary)
    (w' : Words b'.boundary) (j : Fin (unitCorners w'.1).length) :
    tensorHom (𝟙 (genTarget b w))
        (unitIdem (homPresentation (K := K) (d := d)) (b := b') w' j) ≫
          (cutUnionIso b b' w w').hom =
      (cutUnionIso b b' w w').hom ≫
        unitIdem (homPresentation (K := K) (d := d)) (b := tensorObj b b')
          (wordsUnion b.boundary b'.boundary (w, w')) (unitUnion w.1 w'.1 (.inr j)) :=
  tensorHom_comp_unionIso (cutUnion w.1 w'.1)
    (x := unitIdemCell (wordsUnion b.boundary b'.boundary (w, w')).1 (unitUnion w.1 w'.1 (.inr j)))
    (isNodal_relabelling_refl _) (isNodal_unitIdemCell b' w' j)
    (isNodal_unitIdemCell (tensorObj b b') _ _)
    (hom_id_open _) (hom_unitIdem b' w' j) (hom_unitIdem (tensorObj b b') _ _)
    (chainClass_idem_union_right w.1 w'.1 j)

/-- **The presentations split along disjoint unions.** -/
def pairingData (s : Splitting (openInclusion K d L)) :
    PairingData (homPresentation (K := K) (d := d)) s where
  pair b b' := wordsUnion b.boundary b'.boundary
  weight_pair w w' := sum_unionWords List.length w.1 w'.1
  degree_pair w w' := sum_unionWords (fun v => (v.length : ℤ) - 1) w.1 w'.1
  relabel {b b'} w w' := cutUnionIso b b' w w'
  relabel_mem w w' := closedDegZero_unionIso (cutUnion w.1 w'.1)
  gen_pair {b b'} w w' := by
    rw [splitting_ν]
    refine (Category.id_comp _).trans ?_
    exact tensorHom_eq_map_unionIso_comp (b := b) (b' := b')
      (T := cutBoundary b.boundary w.1) (T' := cutBoundary b'.boundary w'.1)
      (T'' := cutBoundary (tensorObj b b').boundary (wordsUnion b.boundary b'.boundary (w, w')).1)
      (cutUnion w.1 w'.1) (g := genCell w.1) (g' := genCell w'.1)
      (g'' := genCell (wordsUnion b.boundary b'.boundary (w, w')).1)
      (isNodal_genCell _ (wordsUnion b.boundary b'.boundary (w, w')).2)
      (chainClass_disjointUnion_genCell w.1 w'.1)
  unitIndex w w' := unitUnion w.1 w'.1
  unitIndex_finRange w w' := map_unitUnion_finRange w.1 w'.1
  unit_pair {b b'} w w' x :=
    match x with
    | .inl j => unitIdem_union_left w w' j
    | .inr j => unitIdem_union_right w w' j

/-- **Push-forwards along the inclusion of `O^d_Λ` have a normal form.** -/
def openNormalForm (s : Splitting (openInclusion K d L)) : NormalForm s :=
  (pairingData s).normalForm

end ChainFactorization

end
