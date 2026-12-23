/-
Cofinality of the targets of fine arrows out of marked cubes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Finality.SliceColimit
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.FineArrows
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.PointParts
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.SectionFibres

/-!
# Cofinality of the targets of fine arrows out of marked cubes

Fix the anchors of the centres of some cubes in disjoint boxes.  Both the maps of little cubes
into the boxes and the fine arrows out of the maps with these anchors are covered by the boxes
separating the anchors.  So the targets of these arrows are cofinal in the slice.

## Main results

* `FieldTheoryResults.DefectTriple.isCofinal_fineTarget`

See more: Lurie, *Higher algebra*, proof of Theorem 5.5.2.13.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite CoherentNerve
open HomotopicalAlgebra SSet.modelCategoryQuillen SSet.coneSlice InfinityCat
open SSet.overVertex (fullSlice)
open CartesianMonoidalCategory (fst snd)

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d : ℕ}

instance kanComplex_sHom_cubeFam (m n : CubeFam d) :
    SSet.KanComplex (SimplicialCategory.sHom m n) :=
  inferInstanceAs (SSet.KanComplex (TopCat.toSSet.obj (TopCat.of (m ⟶ n))))

theorem sectionVertexMap_app {A X : SSet.{0}} (v : A _⦋0⦌) (b : ((ihom A).obj X) _⦋0⦌) :
    (SSet.sectionVertexMap b).app _ v = (Canon.evalVertex v X).app _ b := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (Canon.comp_evalVertex
    (SSet.yonedaEquiv.symm b) v) (op ⦋0⦌)) (SSet.stdSimplex.objEquiv.symm (𝟙 _))
  refine Eq.trans ?_ (h.symm.trans (congrArg ((Canon.evalVertex v X).app _)
    (Equiv.apply_symm_apply SSet.yonedaEquiv b)))
  refine congrArg ((uncurry (SSet.yonedaEquiv.symm b)).app (op ⦋0⦌)) (Prod.ext ?_ ?_)
  · exact ((A.map_id_apply _ v).symm.trans (congrArg (fun g => A.map g v)
      (Quiver.Hom.unop_inj (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)))).trans rfl
  · exact SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _

theorem preimage_singVertex_of_injective {A B : TopCat.{0}} (e : A ⟶ B)
    (he : Function.Injective e) (q : A) :
    (SSet.Subcomplex.ofSimplex (singVertex (e q))).preimage (TopCat.toSSet.map e) =
      SSet.Subcomplex.ofSimplex (singVertex q) :=
  Subfunctor.ext (funext fun m => Set.ext fun σ => by
    refine (mem_preimage_singVertex e (e q) σ).trans ?_
    have h := mem_preimage_singVertex (𝟙 A) q σ
    rw [TopCat.toSSet.map_id] at h
    exact (forall_congr' fun t => he.eq_iff).trans h.symm)

variable {y : (SimplicialNerve (CubeFam d)) _⦋0⦌} {P : Fin (cubeCount y) → RectEmb d}
  (hP : AreDisjointBoxes P)

include hP in
/-- The maps into the vertex are covered by those through the separating families. -/
theorem isWeakEquivalence_snd_parts {w : ℕ} {p : Anchors (Fin w) (boxUnion P)}
    (z : (SimplicialNerve (CubeFam d)) _⦋0⦌) :
    Canon.IsWeakEquivalence ((SSet.mappingSimplex fun t : (nerve (SepBoxes p)) _⦋0⦌ =>
      upPart.{0} (factorPart (sepArrows p t) (point z))).ι ≫ snd _ (homSpace z y)) := by
  let φ : Fin 0 → Option (Fin (cubeCount z)) := fun i => i.elim0
  let q : Anchors (Fin 0) (boxUnion P) :=
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  let K := fibreMaps hP (cubeCentres z) φ (fun i => i.elim0) q
  have hmem : ∀ {m : SimplexCategoryᵒᵖ} (σ : (homSpace z y).obj m), σ ∈ K.obj m :=
    fun {m} σ =>
    (mem_preimage_singVertex (TopCat.ofHom (reindexAnchors φ (fun i => i.elim0) (boxUnion P))) q
      ((anchorsMap (cubeCentres z) hP).app m σ)).2 fun _ =>
        Subtype.ext (funext fun i => i.elim0)
  have hle : ∀ t : (nerve (SepBoxes p)) _⦋0⦌,
      (upPart.{0} (factorPart (sepArrows p t) (point z))).preimage K.ι ≤
        (upPart.{0} (factorPart (sepArrows p t) (point z))).preimage K.ι := fun _ => le_rfl
  have : IsIso K.ι := by
    rw [show K = ⊤ from top_le_iff.1 fun _ σ _ => hmem σ]
    infer_instance
  refine (SSet.mappingSimplex.isWeakEquivalence_snd_iff_of_map (g := K.ι)
    (F := fun t : (nerve (SepBoxes p)) _⦋0⦌ =>
      upPart.{0} (factorPart (sepArrows p t) (point z)))
    hle (fun e m s hs => factorPart_arrow_mono hP (boxesAt_mono e) _ _ hs)
    (fun e m s hs => factorPart_arrow_mono hP (boxesAt_mono e) _ _ hs)
    (Canon.IsWeakEquivalence.of_isIso _) fun t => ?_).1
    (isWeakEquivalence_snd_fibreParts hP (cubeCentres z) φ (fun i => i.elim0) q fun _ i => i.elim0)
  have : IsIso (SSet.mappingSimplex.fibreMap hle t) := by
    rw [NatTrans.isIso_iff_isIso_app]
    refine fun m => (isIso_iff_bijective _).2 ⟨fun s s' h => ?_, fun s => ?_⟩
    · exact Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
    · exact ⟨⟨⟨s.1, hmem s.1⟩, s.2⟩, rfl⟩
  exact Canon.IsWeakEquivalence.of_isIso _

variable {Q : (SimplicialNerve (CubeFam d)) _⦋0⦌ → Prop}
  (a : (Δ[0] : SSet.{0}) ⟶ ((SimplicialNerve (CubeFam d)).fullSubcomplex_o Q : SSet.{0}))
  (p : Anchors (Fin (cubeCount (underVertex a))) (boxUnion P))

include hP in
/-- The fine arrows out of the maps with given anchors are covered, over each arrow, by those
landing in the separating families. -/
theorem isWeakEquivalence_fineFibre
    (bb : (Δ[0] : SSet.{0}) ⟶ (SSet.arrowClass (SSet.yonedaEquiv a) IsFineArrow : SSet.{0})) :
    Canon.IsWeakEquivalence ((SSet.mappingSimplex fun t =>
      (sourceArrowsFamily (sepArrows p) (anchorPart hP a p)
        (SSet.arrowClass (SSet.yonedaEquiv a) IsFineArrow) t).preimage
          (SSet.vertexFibre (SSet.arrowsPartToBase (toPart (fullSlice y Q) le_rfl)
            (SSet.intervalVertex 0) (anchorPart hP a p)
            (SSet.arrowClass (SSet.yonedaEquiv a) IsFineArrow)) bb).ι).ι ≫ snd _ _) := by
  let B := SSet.arrowClass (SSet.yonedaEquiv a) IsFineArrow
  let b := SSet.yonedaEquiv (bb ≫ B.ι)
  have hb : b ∈ B.obj _ := (SSet.yonedaEquiv bb).2
  have hid : ∀ g : ⦋0⦌ ⟶ ⦋0⦌, g = 𝟙 _ := fun g => Subsingleton.elim _ _
  have h₀ : (Canon.evalVertex (SSet.intervalVertex 0) _).app _ b = SSet.yonedaEquiv a := by
    refine hb.1.trans ?_
    rw [hid (SimplexCategory.const _ _ 0), op_id, Functor.map_id_apply]
  have hfine : IsFineArrow b := by
    have h := hb.2 0
    rwa [hid (SimplexCategory.const _ _ 0), op_id, Functor.map_id_apply] at h
  let a' : (Δ[0] : SSet.{0}) ⟶ ((SimplicialNerve (CubeFam d)).fullSubcomplex_o Q : SSet.{0}) :=
    SSet.yonedaEquiv.symm
      ((Canon.evalVertex (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) _).app _ b)
  have h₁ : (Canon.evalVertex (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) _).app _ b =
      SSet.yonedaEquiv a' := (Equiv.apply_symm_apply _ _).symm
  obtain ⟨f, hf⟩ := exists_eq_edgeOf (W := underVertex a) (U := underVertex a')
    (SSet.sectionVertexMap b ≫ ((SimplicialNerve (CubeFam d)).fullSubcomplex_o Q).ι)
    ((congrArg Subtype.val ((sectionVertexMap_app _ b).trans h₀) :).trans rfl)
    ((congrArg Subtype.val ((sectionVertexMap_app _ b).trans h₁) :).trans rfl)
  have hff : IsFineHom f := hfine _ _ f hf
  obtain ⟨x', hx'⟩ := exists_marks hff (cubeCentres (underVertex a))
  let η := anchorsMap (cubeCentres (underVertex a)) hP
  let ρ := TopCat.toSSet.map
    (TopCat.ofHom (reindexAnchors (ι := Fin (cubeCount (underVertex a)))
      (κ := Fin (cubeCount (underVertex a'))) (CubeFam.Hom.index f)
      hff (boxUnion P)))
  have hpre : precompHom f y ≫ η = anchorsMap x' hP ≫ ρ := precompHom_anchorsMap hP hff hx'
  have : Fibration η := fibration_anchorsMap _ hP
  have : Fibration (anchorsMap x' hP) := fibration_anchorsMap _ hP
  have : Fibration ρ := Export.SingularFibration.fibration_toSSet_map _
    (isSerreFibration_reindexAnchors (ι := Fin (cubeCount (underVertex a)))
      _ hff (isOpen_boxUnion P))
  have : Fibration (precompHom f y ≫ η) := by rw [hpre]; infer_instance
  have := kanComplex_homSpace (underVertex a) y
  have := kanComplex_homSpace (underVertex a') y
  let pR : ∀ t : (nerve (SepBoxes p)) _⦋0⦌,
      Anchors (Fin (cubeCount (underVertex a))) (boxUnion (boxesAt t).box) :=
    fun t => ⟨p.1, (t.obj 0).2.1, p.2.2⟩
  let φ : ∀ t : (nerve (SepBoxes p)) _⦋0⦌,
      (upPart.{0} (factorPart (sepArrows p t) (point (underVertex a'))) : SSet.{0}) ⟶
        (upPart.{0} (factorPart (sepArrows p t) (point (underVertex a))) : SSet.{0}) := fun t =>
    SSet.Subcomplex.lift (Subfunctor.ι _ ≫ precompHom f y) (by
      rintro m - ⟨g, rfl⟩
      exact sComp_mem_factorPart f _ g.2)
  refine isWeakEquivalence_sourceArrowsFamily_fibre (isGrowing_sepArrows hP) η
    (singVertex (A := TopCat.of (Anchors (Fin (cubeCount (underVertex a))) (boxUnion P))) p)
    (fun t => LittleCubesOperad.vertex d (boxesAt t).card) (fun _ => rfl) B bb f hf h₀ h₁
    (fun t => (boxesAt t).kanComplex_part _) (fun t => (boxesAt t).kanComplex_part _)
    (fun t => (boxesAt t).partAnchors (cubeCentres (underVertex a))) (fun t => singVertex (pR t))
    (fun t => ?_) φ (fun t => SSet.Subcomplex.lift_ι _ _)
    (fun t => (boxesAt t).fibration_partAnchors _) (fun t => ?_) ?_
  · rw [← (boxesAt t).partAnchors_incl]
    exact (congrArg (fun S : (singAnchors _ _).Subcomplex =>
      S.preimage ((boxesAt t).partAnchors (cubeCentres (underVertex a))))
        (preimage_singVertex_of_injective (TopCat.ofHom (anchorsIncl (boxesAt t).boxUnion_subset))
          (isEmbedding_anchorsIncl (boxesAt t).boxUnion_subset).injective (pR t))).symm
  · let R := boxesAt t
    let iR := TopCat.toSSet.map
      (TopCat.ofHom (anchorsIncl (ι := Fin (cubeCount (underVertex a))) R.boxUnion_subset))
    let ρR := TopCat.toSSet.map
      (TopCat.ofHom (reindexAnchors (ι := Fin (cubeCount (underVertex a)))
        (κ := Fin (cubeCount (underVertex a'))) (CubeFam.Hom.index f)
        hff (boxUnion R.box)))
    have : Fibration ρR := Export.SingularFibration.fibration_toSSet_map _
      (isSerreFibration_reindexAnchors (ι := Fin (cubeCount (underVertex a)))
        _ hff (isOpen_boxUnion R.box))
    have : Fibration (R.partAnchors x') := R.fibration_partAnchors _
    have : Mono iR := mono_toSSet_map _ (isEmbedding_anchorsIncl R.boxUnion_subset).injective
    have hφ : φ t ≫ R.partAnchors (cubeCentres (underVertex a)) = R.partAnchors x' ≫ ρR := by
      have hρ : ρR ≫ iR = TopCat.toSSet.map (TopCat.ofHom (anchorsIncl
          (ι := Fin (cubeCount (underVertex a'))) R.boxUnion_subset)) ≫ ρ := by
        rw [← TopCat.toSSet.map_comp, ← TopCat.toSSet.map_comp]
        rfl
      rw [← cancel_mono iR, Category.assoc, Category.assoc, R.partAnchors_incl _ hP, hρ,
        reassoc_of% R.partAnchors_incl x' hP, ← hpre]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ η) (SSet.Subcomplex.lift_ι _ _)).trans (Category.assoc _ _ _))
    rw [hφ]
    infer_instance
  · rw [hpre]
    exact isWeakEquivalence_snd_fibreParts hP x' (CubeFam.Hom.index f) hff p
      fun R j y h => R.2.1 j y h

include hP in
/-- **Cofinality of fine targets.** The targets of the fine arrows out of the maps with given
anchors are cofinal in the slice. -/
theorem isCofinal_fineTarget (hQ : ∀ z, Q z) :
    SSet.IsCofinal (arrowsTarget (anchorPart hP a p)
      (SSet.arrowClass (SSet.yonedaEquiv a) IsFineArrow)) := by
  have := SSet.quasicategory_fullSubcomplex (X := SimplicialNerve (CubeFam d)) Q
  have := SSet.quasicategory_arrowClass (SSet.yonedaEquiv a)
    (IsFineArrow (d := d) (Q := Q))
  let η := anchorsMap (cubeCentres (underVertex a)) hP
  let pv := singVertex (A := TopCat.of (Anchors (Fin (cubeCount (underVertex a))) (boxUnion P))) p
  have : Fibration η := fibration_anchorsMap _ hP
  obtain ⟨hH, -⟩ := contractible_pointPart (Q := Q) η pv (isWeakEquivalence_anchorsMap _ hP)
  have hparts : ∀ t : (nerve (SepBoxes p)) _⦋0⦌,
      SSet.KanComplex ((anchorPart hP a p).preimage (landingFamily (sepArrows p) Q t).ι :
        SSet.{0}) ∧ Canon.IsWeakEquivalence (SSet.toPt_o
          ((anchorPart hP a p).preimage (landingFamily (sepArrows p) Q t).ι : SSet.{0})) :=
    fun t => by
    let R := boxesAt t
    let pR : Anchors (Fin (cubeCount (underVertex a))) (boxUnion R.box) :=
      ⟨p.1, (t.obj 0).2.1, p.2.2⟩
    have : Fibration (R.partAnchors (cubeCentres (underVertex a))) := R.fibration_partAnchors _
    refine contractible_pointPart_preimage η pv (factorPart (sepArrows p t))
      (η' := R.partAnchors (cubeCentres (underVertex a))) (p' := singVertex pR) ?_
      (R.isWeakEquivalence_partAnchors _)
    rw [← R.partAnchors_incl]
    exact (congrArg (fun S : (singAnchors _ _).Subcomplex =>
      S.preimage (R.partAnchors (cubeCentres (underVertex a))))
        (preimage_singVertex_of_injective (TopCat.ofHom (anchorsIncl R.boxUnion_subset))
          (isEmbedding_anchorsIncl R.boxUnion_subset).injective pR)).symm
  refine isCofinal_arrowsTarget (isGrowing_sepArrows hP) (fun _ z _ => hQ z)
    (anchorPart hP a p) (SSet.arrowClass (SSet.yonedaEquiv a) IsFineArrow)
    (fun t => LittleCubesOperad.vertex d (boxesAt t).card) (fun _ => rfl) (SSet.yonedaEquiv a)
    (pointPart_ι_toPart η pv) (SSet.arrowClass_ι_evalVertex _ _)
    (fun t => (hparts t).1) (fun t => (hparts t).2) (fun t => ?_)
    (fun t s => contractionPath_mem_arrowClass hP a p _ t s)
    (fun bb => isWeakEquivalence_fineFibre hP a p bb)
    (fun z => kanComplex_homSpace z y) (fun t z => (boxesAt t).kanComplex_part z)
    (fun e A => factorPart_arrow_mono hP (boxesAt_mono e) A)
    (fun z _ => isWeakEquivalence_snd_parts hP z)
  refine SSet.isClosedClass_arrowClass _ _ _ _ ?_
  let j : ((anchorPart hP a p).preimage (landingFamily (sepArrows p) Q t).ι : SSet.{0}) ⟶
      (anchorPart hP a p : SSet.{0}) :=
    SSet.Subcomplex.lift (Subfunctor.ι _ ≫ (landingFamily (sepArrows p) Q t).ι) (by
      rintro m - ⟨σ, rfl⟩
      exact σ.2)
  show (j ≫ (anchorPart hP a p).ι) ≫ toPart (fullSlice y Q) le_rfl = _
  rw [Category.assoc, pointPart_ι_toPart, SSet.comp_const]

end FieldTheoryResults.DefectTriple
