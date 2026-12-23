import Canon.Other.Proofs.Lemmas.TQFT.Surface.PieceTransfer

/-!
# A bordism laid into a manifold

An injective, orientation preserving smooth map of a bordism into a manifold, a local
diffeomorphism at the interior points of the bordism, makes a piece of the manifold with an
equivalent bordism: its collars are those of the bordism followed by the map.

## Main results

* `Canon.Bordism.exists_imagePiece`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

variable {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
  [IsManifold (collarModel d) ∞ M] {o : ManifoldOrientation (collarModel d) M}
  {A B : ClosedOrientedManifold d}

/-- A bordism mapped injectively, smoothly and with its orientation into a manifold, by local
diffeomorphisms at its interior points, is equivalent to the piece that is its image. -/
theorem exists_imagePiece (W : Bordism A B) {f : W.carrier → M}
    (hf : ContMDiff (collarModel d) (collarModel d) ∞ f) (hinj : Injective f)
    (hl : ∀ w, (collarModel d).IsInteriorPoint w →
      IsLocalDiffeomorphAt (collarModel d) (collarModel d) ∞ f w)
    (ho : IsOrientationPreserving W.orientation o f) :
    ∃ P : CollaredPiece o A B, P.carrier = range f ∧ P.inMap = f ∘ W.inCollar ∧
      P.outMap = f ∘ W.outCollar ∧ IsEquivalent W P.toBordism := by
  have hhomeo : IsOpenEmbedding (fun w ↦ (⟨f w, mem_range_self w⟩ : range f)) :=
    ((hf.continuous.subtype_mk fun w ↦ mem_range_self w).homeoOfEquivCompactToT2
      (f := Equiv.ofInjective f hinj)).isOpenEmbedding
  have hbd : ∀ w, w ∈ (collarModel d).boundary W.carrier ↔
      w ∈ W.inCollar '' {p | p.2 = 0} ∪ W.outCollar '' {p | p.2 = 0} := fun w ↦ by
    rw [W.boundary_eq]
  have hinner : range f \ ((f ∘ W.inCollar) '' {p | p.2 = 0} ∪
      (f ∘ W.outCollar) '' {p | p.2 = 0}) = f '' (collarModel d).interior W.carrier := by
    rw [image_comp, image_comp, ← image_union, ← image_univ, ← image_sdiff hinj,
      ← W.boundary_eq, ← compl_eq_univ_sdiff, ModelWithCorners.compl_boundary]
  have hpos : ∀ {Y : ClosedOrientedManifold d} {c : Y.Collar → W.carrier},
      IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ c → ∀ p : Y.Collar,
      0 < Manifold.halfLineCoord p.2 → (collarModel d).IsInteriorPoint (c p) := fun hc p hp ↦ by
    refine ((hc p).isInteriorPoint_iff (by simp)).1 ?_
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    exact fun h ↦ hp.ne' (Manifold.boundary_prod_halfLine.le h)
  let P : CollaredPiece o A B :=
    { carrier := range f
      inMap := f ∘ W.inCollar
      outMap := f ∘ W.outCollar
      isCompact_carrier := isCompact_range hf.continuous
      inMap_mem := fun p ↦ mem_range_self _
      outMap_mem := fun p ↦ mem_range_self _
      isOpenEmbedding_inMap := hhomeo.comp W.isOpenEmbedding_inCollar
      isOpenEmbedding_outMap := hhomeo.comp W.isOpenEmbedding_outCollar
      contMDiff_inMap := hf.comp W.isLocalDiffeomorph_inCollar.contMDiff
      contMDiff_outMap := hf.comp W.isLocalDiffeomorph_outCollar.contMDiff
      isLocalDiffeomorphAt_inMap := fun p hp ↦ (W.isLocalDiffeomorph_inCollar p).comp _ _
        (hl _ (hpos W.isLocalDiffeomorph_inCollar p hp))
      isLocalDiffeomorphAt_outMap := fun p hp ↦ (W.isLocalDiffeomorph_outCollar p).comp _ _
        (hl _ (hpos W.isLocalDiffeomorph_outCollar p hp))
      disjoint_maps := by
        rw [disjoint_left]
        rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
        exact disjoint_left.1 W.disjoint_collars ⟨p, rfl⟩ ⟨q, hinj hq⟩
      isOpen_inner := by
        rw [hinner]
        refine isOpen_iff_mem_nhds.2 ?_
        rintro _ ⟨w, hw, rfl⟩
        obtain ⟨Φ, hwΦ, hΦ⟩ := hl w hw
        have hopen : IsOpen (Φ.toOpenPartialHomeomorph ''
            (Φ.source ∩ (collarModel d).interior W.carrier)) :=
          Φ.toOpenPartialHomeomorph.isOpen_image_source_inter
            ((collarModel d).isOpen_interior (M := W.carrier) (n := ∞) (by simp))
        refine mem_of_superset (hopen.mem_nhds ⟨w, ⟨hwΦ, hw⟩, (hΦ hwΦ).symm⟩) ?_
        rintro _ ⟨v, ⟨hvΦ, hv⟩, rfl⟩
        exact ⟨v, hv, hΦ hvΦ⟩
      isInteriorPoint := by
        rw [hinner]
        rintro _ ⟨w, hw, rfl⟩
        exact ((hl w hw).isInteriorPoint_iff (by simp)).1 hw
      isOrientationPreserving_inMap := ho.comp W.isOrientationPreserving_inCollar
        (hf.mdifferentiable (by simp))
        (W.isLocalDiffeomorph_inCollar.mdifferentiable (by simp))
      isOrientationReversing_outMap := (isOrientationPreserving_neg_neg_iff.2 ho).comp
        W.isOrientationReversing_outCollar (hf.mdifferentiable (by simp))
        (W.isLocalDiffeomorph_outCollar.mdifferentiable (by simp)) }
  let φ : W.carrier → P.Space := fun w ↦ ⟨f w, mem_range_self w⟩
  have hφl : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ φ := fun w ↦ by
    by_cases hw : (collarModel d).IsInteriorPoint w
    · refine IsLocalDiffeomorphAt.of_comp (f := P.val) (P.isLocalDiffeomorphAt_val (q := φ w) ?_)
        hhomeo.continuous.continuousAt (hl w hw)
      exact hinner.ge ⟨w, hw, rfl⟩
    · rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, not_not] at hw
      rcases (hbd w).1 hw with ⟨p, -, rfl⟩ | ⟨p, -, rfl⟩
      · exact (W.isLocalDiffeomorph_inCollar p).of_comp_right (P.isLocalDiffeomorph_inIncl p)
      · exact (W.isLocalDiffeomorph_outCollar p).of_comp_right (P.isLocalDiffeomorph_outIncl p)
  have hb : Bijective φ := ⟨fun v w h ↦ hinj (congrArg P.val h),
    fun ⟨_, w, hw⟩ ↦ ⟨w, P.val_injective hw⟩⟩
  refine ⟨P, rfl, rfl, rfl, Manifold.diffeomorphOfBijectiveLocal φ hφl hb, fun w ↦ ?_,
    fun _ ↦ .rfl, fun _ ↦ .rfl⟩
  exact PreservesOrientationAt.of_comp_left (o' := P.orientation) (g := P.val)
    (P.isOrientationPreserving_val _) (ho w) ((P.contMDiff_val _).mdifferentiableAt (by simp))
    ((hφl w).mdifferentiableAt (by simp))

end Canon.Bordism

end
