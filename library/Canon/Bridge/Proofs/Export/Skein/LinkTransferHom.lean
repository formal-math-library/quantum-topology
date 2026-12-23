import Canon.Other.Proofs.Lemmas.Skein.MarkedCapping.AlgHom
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Heights

/-!
# The map of skein algebras along a transfer of links

Where every link of the first marked surface has its ends in the part, carrying links over is a
homomorphism of the skein algebras themselves, with no reduction. A tangle that lies in the part
is carried to the tangle with pointwise the image shadows, heights and framings, so a vertical
tangle stays vertical.

## Main results

* `Export.exists_linkTransferHom`: the homomorphism.
* `Export.isIsotopic_transferExact`: the pointwise image is the link carried over.
-/

noncomputable section

open Set Function Canon Canon.MarkedSurface Canon.Skein
open scoped Manifold ContDiff

namespace Export

variable {S T : Canon.MarkedSurface} (E : LinkTransfer S T)

/-- The loops of a link with its ends in the part lie in the part. -/
theorem loop_mem_source {α : StatedTangle S.punctured} (h : S.IsLinkIn E.source α)
    (i : Fin α.numLoops) (t : ℝ) : (α.loop i t).proj.1 ∈ S.puncturedPart E.source :=
  (α.isTangleBand.mem_of_interior_subset E.carriesLinks_source.interior_subset
    fun i b => h.2 (i, b)).1 i t

/-- The arcs of a link with its ends in the part lie in the part. -/
theorem arc_mem_source {α : StatedTangle S.punctured} (h : S.IsLinkIn E.source α)
    (i : Fin α.numArcs) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (α.arc i t).proj.1 ∈ S.puncturedPart E.source :=
  (α.isTangleBand.mem_of_interior_subset E.carriesLinks_source.interior_subset
    fun i b => h.2 (i, b)).2 i t ht

/-- The link carried over point by point: the same numbering of components, ends and signs. -/
@[reducible] def transferExact (α : StatedTangle S.punctured) (h : S.IsLinkIn E.source α) :
    StatedTangle T.punctured :=
  ((⟨α.toTangle.restrictOpens _ (loop_mem_source E h) fun i _ ht => arc_mem_source E h i ht,
      α.state⟩ : StatedTangle (S.puncturedPart E.source)).map
    E.partDiffeomorph).pushOpens E.isEdgeReflecting_target

variable {α : StatedTangle S.punctured} (h : S.IsLinkIn E.source α)

/-- The pointwise image is the link carried over, up to isotopy. -/
theorem isIsotopic_transferExact : (E.transfer α h).IsIsotopic (transferExact E α h) :=
  E.isIsotopic_transfer h (isOpensPart_restrictOpens α _ _)

/-- The pointwise image is a link with its ends in the target. -/
theorem isLinkIn_transferExact : T.IsLinkIn E.target (transferExact E α h) :=
  E.isLinkIn_push h (isOpensPart_restrictOpens α _ _)

/-- The shadow of the image of a loop is the image of the shadow. -/
theorem transferExact_loop_shadow (i : Fin α.numLoops) (t : ℝ) :
    (((transferExact E α h).loop i t).proj.1 : T.carrier) =
      E.toDiffeomorph ⟨((α.loop i t).proj.1 : S.carrier), loop_mem_source E h i t⟩ :=
  rfl

/-- The shadow of the image of an arc is the image of the shadow. -/
theorem transferExact_arc_shadow (i : Fin α.numArcs) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (((transferExact E α h).arc i t).proj.1 : T.carrier) =
      E.toDiffeomorph ⟨((α.arc i t).proj.1 : S.carrier), arc_mem_source E h i ht⟩ := by
  refine congrArg (fun z => ((E.toDiffeomorph z : E.target) : T.carrier)) (Subtype.ext ?_)
  show (((α.arc i (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)).proj.1) : S.carrier) = _
  rw [projIcc_of_mem _ ht]

/-- A vertical vector is carried to the vertical vector of the same length. -/
theorem transferExact_isVertical (hv : α.toTangle.IsVertical) :
    (transferExact E α h).toTangle.IsVertical := by
  refine ⟨fun i t => ?_, fun i t _ => ?_⟩
  · obtain ⟨c, hc, e⟩ := hv.loop i t
    refine ⟨c, hc, (vector_framedMap E.partDiffeomorph _).trans ?_⟩
    rw [show (FramedPoint.restrictOpens (S.puncturedPart E.source) (α.loop i t)
      (loop_mem_source E h i t)).vector = (α.loop i t).vector from rfl, e]
    exact Prod.ext (map_zero _) rfl
  · obtain ⟨c, hc, e⟩ := hv.arc i _ (projIcc (0 : ℝ) 1 zero_le_one t).2
    refine ⟨c, hc, (vector_framedMap E.partDiffeomorph _).trans ?_⟩
    rw [show (FramedPoint.restrictOpens (S.puncturedPart E.source) (α.arc i _)
      (arc_mem_source E h i (projIcc (0 : ℝ) 1 zero_le_one t).2)).vector =
        (α.arc i (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)).vector from rfl, e]
    exact Prod.ext (map_zero _) rfl

/-- Where every link has its ends in the part, carrying links over is a homomorphism of skein
algebras. -/
theorem exists_linkTransferHom (R : Type*) [CommRing R] (A : Rˣ)
    (hall : ∀ α, S.IsLink α → S.IsLinkIn E.source α) :
    ∃ f : S.MarkedSkeinAlgebra R A →ₐ[R] T.MarkedSkeinAlgebra R A, ∀ α (hα : S.IsLink α),
      f (MarkedSkeinAlgebra.mk R A α hα) = MarkedSkeinAlgebra.mk R A
        (E.transfer α (hall α hα)) (E.isLinkIn_transfer (hall α hα)).1 := by
  classical
  let c : StatedTangle S.punctured → T.MarkedSkeinAlgebra R A := fun α =>
    if h : S.IsLinkIn E.source α then
      MarkedSkeinAlgebra.mk R A (E.transfer α h) (E.isLinkIn_transfer h).1
    else 0
  have hc : ∀ {α}, ∀ h : S.IsLinkIn E.source α, c α =
      MarkedSkeinAlgebra.mk R A (E.transfer α h) (E.isLinkIn_transfer h).1 := fun h => dif_pos h
  have hiso : ∀ α β, α.IsIsotopic β → c α = c β := fun α β hαβ => by
    by_cases hα : S.IsLinkIn E.source α
    · have hβ := E.carriesLinks_source.isLinkIn_of_isIsotopic hα hαβ
      rw [hc hα, hc hβ]
      exact MarkedSkeinAlgebra.mk_eq_of_isIsotopic _ _ (E.transfer_isIsotopic hα hβ hαβ)
    · simp only [c]
      rw [dif_neg hα, dif_neg fun hβ =>
        hα (E.carriesLinks_source.isLinkIn_of_isIsotopic hβ (.symm _ _ hαβ))]
  let q : TangleClass S.punctured → T.MarkedSkeinAlgebra R A := Quotient.lift c hiso
  have hempty : c (StatedTangle.empty S.punctured) = 1 := by
    rw [hc (hall _ (isLink_of_numArcs_eq_zero rfl)), MarkedSkeinAlgebra.mk_eq_of_isIsotopic _
      (isLink_of_numArcs_eq_zero rfl) (E.transfer_empty _)]
    exact map_one (RingQuot.mkAlgHom R (T.skeinRelation R A))
  let φ : (S.linkClasses)ᵐᵒᵖ →* T.MarkedSkeinAlgebra R A :=
    { toFun := fun x => q x.unop.1
      map_one' := hempty
      map_mul' := fun x y => by
        obtain ⟨α, hα, ex⟩ := exists_isLink_of_mem_linkClasses y.unop.2
        obtain ⟨β, hβ, ey⟩ := exists_isLink_of_mem_linkClasses x.unop.2
        rw [MulOpposite.unop_mul, Submonoid.coe_mul, ex, ey]
        show c (α.stack β) = c β * c α
        rw [hc (hall _ (hα.stack hβ)), hc (hall _ hα), hc (hall _ hβ),
          MarkedSkeinAlgebra.mk_mul_mk]
        exact MarkedSkeinAlgebra.mk_eq_of_isIsotopic _ _
          (E.transfer_stack (hall _ hα) (hall _ hβ) _) }
  let g := MonoidAlgebra.lift R _ _ φ
  have hg : ∀ α h, g (S.linkVector R α h) = c α := fun α h => by
    simp only [g, linkVector, MonoidAlgebra.lift_single, one_smul]
    rfl
  have hrel : ∀ ⦃a b⦄, S.skeinRelation R A a b → g a = g b := by
    rintro a b (⟨α, αA, αB, h, hA, hB, ht, rfl, rfl⟩ | ⟨β, α, h, h', ht, rfl, rfl⟩)
    · rw [map_add, map_smul, map_smul, hg, hg, hg, hc (hall _ h), hc (hall _ hA), hc (hall _ hB)]
      exact MarkedSkeinAlgebra.mk_kauffman (E.transfer_kauffman ht _ _ _) _ _ _
    · rw [map_smul, hg, hg, hc (hall _ h), hc (hall _ h')]
      exact MarkedSkeinAlgebra.mk_trivialLoop (E.transfer_trivialLoop ht _ _) _ _
  exact ⟨RingQuot.liftAlgHom R ⟨g, hrel⟩, fun α hα =>
    ((RingQuot.liftAlgHom_mkAlgHom_apply R g hrel _).trans (hg α hα)).trans (hc (hall α hα))⟩

/-- The homomorphism sends the class of a link to that of its pointwise image. -/
theorem exists_linkTransferHom_exact (R : Type*) [CommRing R] (A : Rˣ)
    (hall : ∀ α, S.IsLink α → S.IsLinkIn E.source α) :
    ∃ f : S.MarkedSkeinAlgebra R A →ₐ[R] T.MarkedSkeinAlgebra R A, ∀ α (hα : S.IsLink α),
      f (MarkedSkeinAlgebra.mk R A α hα) = MarkedSkeinAlgebra.mk R A
        (transferExact E α (hall α hα)) (isLinkIn_transferExact E (hall α hα)).1 := by
  obtain ⟨f, hf⟩ := exists_linkTransferHom E R A hall
  exact ⟨f, fun α hα => (hf α hα).trans
    (MarkedSkeinAlgebra.mk_eq_of_isIsotopic _ _ (isIsotopic_transferExact E _))⟩

end Export

end
