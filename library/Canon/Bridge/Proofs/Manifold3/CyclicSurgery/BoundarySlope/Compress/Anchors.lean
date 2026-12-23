/-
Base points of a compressed surface that follow those of the surface.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.Band
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.Pinned

/-!
# Anchors of a compression

Paths of the compressed surface between images of points off the rim come from paths off the rim.
A point off the rim is chosen over each component of the compressed surface, on the band for the
components of the centres, and the compressed surface is pinned so that the connecting paths of
these points are those of the surface, except that the component of the second centre, when it is
another one than that of the first, is reached from the first centre across the chart.

## Main definitions

* `CyclicSurgery.Compress.anchor`: a point in each half of the band.

## Main results

* `CyclicSurgery.Compress.exists_map_toComp_eq`: lifting of paths.
* `CyclicSurgery.Compress.exists_pinned_compressed`: the pinning of the compressed surface.
-/

open Set Metric Topology Function Canon
open scoped Manifold ContDiff unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk mk_map trans_assoc symm_trans trans_refl)

noncomputable section

namespace CyclicSurgery.Compress

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {S : Set M}
  {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M} (he : IsCompressionChart S e)
include he

/-- A point in each half of the band. -/
def anchor (b : Bool) : sideSet S e b :=
  ⟨⟨e (EuclideanSpace.single 0 1, if b then 1 / 2 else -(1 / 2)), by
      refine (he.mem_iff _ (he.mem_source ?_ ?_)).2 (by simp)
      · simp
      · cases b <;> norm_num [abs_lt]⟩, by
    have hs : ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)),
        if b then (1 / 2 : ℝ) else -(1 / 2)) ∈ e.source :=
      he.mem_source (by simp) (by cases b <;> norm_num [abs_lt])
    refine ⟨e.map_source hs, ?_⟩
    rw [height, e.left_inv hs]
    cases b <;> norm_num⟩

variable [T2Space M]

/-- The image of a half lies in the component of its centre. -/
theorem mk_toComp_of_mem {b : Bool} (x : sideSet S e b) :
    (ConnectedComponents.mk (toComp he ⟨x, sideSet_subset_restSet he b x.2⟩) :
      ConnectedComponents (compressed S e)) = ConnectedComponents.mk (centre he b) :=
  Pinned.mk_eq_of_path (radialPath he b x)

/-- Every point of the compressed surface but the centres is an image. -/
theorem exists_toComp_eq {y : compressed S e} (hy : (y : M) ∉ compressionCentres e) :
    ∃ z, toComp he z = y := by
  let w := he.cutHomeomorph.symm ⟨y, y.2, hy⟩
  refine ⟨⟨⟨w, w.2.1⟩, w.2.2⟩, Subtype.ext ?_⟩
  have h : (he.cutHomeomorph w : M) = (y : M) :=
    congrArg Subtype.val (he.cutHomeomorph.apply_symm_apply ⟨y, y.2, hy⟩)
  exact h

/-- The image is no centre. -/
theorem toComp_notMem (z : restSet S e) : (toComp he z : M) ∉ compressionCentres e :=
  (he.mapsTo_toCompressed ⟨z.1.2, z.2⟩).2

omit [T2Space M] in
/-- The centres lie inside the compressed surface. -/
theorem centres_subset_interior [IsManifold (𝓡∂ 3) ∞ M]
    (hS' : IsSmoothTwoSidedSurface (compressed S e)) :
    (Subtype.val ⁻¹' compressionCentres e : Set (compressed S e)) ⊆
      manifoldInterior 2 (compressed S e) := fun y hy => by
  obtain ⟨b, rfl⟩ := (mem_centres_iff he y).1 hy
  refine not_not.1 fun hb => ?_
  have hyb := (hS'.mem_boundary_iff (centre he b)).1 hb
  rw [manifoldBoundary_eq_boundary] at hyb
  exact disjoint_left.1 (𝓡∂ 3).disjoint_interior_boundary
    (he.target_subset (centre_mem_target he b)) hyb

variable (hT : IsTopologicalManifoldWithBoundary 2 (compressed S e))
  (hint : (Subtype.val ⁻¹' compressionCentres e : Set (compressed S e)) ⊆
    manifoldInterior 2 (compressed S e))
include hT hint

/-- Paths of the compressed surface between images come from the surface off the rim. -/
theorem exists_map_toComp_eq {z z' : restSet S e} (q : Quotient (toComp he z) (toComp he z')) :
    ∃ δ : Quotient z z', δ.map (toComp he) = q := by
  set P : Set (compressed S e) := Subtype.val ⁻¹' compressionCentres e
  have hP : P.Finite := ((finite_singleton _).insert _).preimage Subtype.val_injective.injOn
  obtain ⟨δ, hδ⟩ := exists_map_compl_eq hT hP hint ⟨_, toComp_notMem he z⟩
    ⟨_, toComp_notMem he z'⟩ q
  induction δ using Path.Homotopic.Quotient.ind with | mk δ => ?_
  let g : C((Pᶜ : Set (compressed S e)), restSet S e) :=
    ⟨fun y => ⟨⟨he.cutHomeomorph.symm ⟨y.1, y.1.2, y.2⟩, (he.cutHomeomorph.symm _).2.1⟩,
      (he.cutHomeomorph.symm _).2.2⟩,
      Continuous.subtype_mk (Continuous.subtype_mk (continuous_subtype_val.comp
        (he.cutHomeomorph.symm.continuous.comp (by fun_prop))) _) _⟩
  have hg : ∀ w : restSet S e, g ⟨toComp he w, toComp_notMem he w⟩ = w := fun w => by
    have h : (he.cutHomeomorph.symm (he.cutHomeomorph ⟨w, w.1.2, w.2⟩) : M) = ((w : S) : M) :=
      congrArg Subtype.val (he.cutHomeomorph.symm_apply_apply ⟨w, w.1.2, w.2⟩)
    exact Subtype.ext (Subtype.ext h)
  refine ⟨mk ((δ.map g.continuous).cast (hg z).symm (hg z').symm), ?_⟩
  rw [← hδ, ← mk_map, ← mk_map]
  refine congrArg mk (Path.ext (funext fun t => Subtype.ext ?_))
  have h : (he.cutHomeomorph (he.cutHomeomorph.symm ⟨(δ t).1, (δ t).1.2, (δ t).2⟩) : M) =
      ((δ t).1 : M) :=
    congrArg Subtype.val (he.cutHomeomorph.apply_symm_apply ⟨(δ t).1, (δ t).1.2, (δ t).2⟩)
  exact h

omit [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M] he hT hint in
/-- A pinning with prescribed connecting paths at a point over each component. -/
theorem exists_pinned {T : Set M} [LocallyPathConnectedSpace T] {x₀ : M}
    (r : ConnectedComponents T → T) (hr : ∀ E, ConnectedComponents.mk (r E) = E)
    (W : ∀ E, Quotient x₀ (r E : M)) :
    ∃ P : Pinned T x₀, P.base = r ∧ ∀ E, P.outTo (r E) = W E := by
  let P₀ : Pinned T x₀ := ⟨r, hr, W⟩
  let L := fun E => (P₀.toPoint (r E)).map (⟨Subtype.val, continuous_subtype_val⟩ : C(T, M))
  let out : ∀ E, Quotient x₀ (r E : M) := fun E =>
    ((W E).trans (L E).symm).cast rfl (congrArg (fun E' => (r E' : M)) (hr E)).symm
  refine ⟨⟨r, hr, out⟩, rfl, fun E => ?_⟩
  have key : ∀ {E' E'' : ConnectedComponents T} (h : E' = E''),
      out E' = (out E'').cast rfl (congrArg (fun E => (r E : M)) h) := by
    rintro E' _ rfl
    simp
  show (out (ConnectedComponents.mk (r E))).trans (L E) = W E
  rw [key (hr E)]
  simp only [out, Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl]
  rw [trans_assoc, symm_trans, trans_refl]

omit hT hint in
/-- The compressed surface can be pinned so that over each component a point off the rim keeps
its connecting path, but a separate component of the second centre hangs on the first across the
chart. -/
theorem exists_pinned_compressed [LocallyPathConnectedSpace S]
    [LocallyPathConnectedSpace (compressed S e)] {x₀ : M} (P : Pinned S x₀) :
    ∃ (P' : Pinned (compressed S e) x₀) (z : ConnectedComponents (compressed S e) → restSet S e),
      (∀ E, ConnectedComponents.mk (toComp he (z E)) = E) ∧
      z (ConnectedComponents.mk (centre he true)) =
        ⟨anchor he true, sideSet_subset_restSet he true (anchor he true).2⟩ ∧
      (∀ E, E = ConnectedComponents.mk (centre he true) ∨
          E ≠ ConnectedComponents.mk (centre he false) →
        P'.outTo (toComp he (z E)) = (P.outTo (z E : S)).trans (slidePath he (z E))) ∧
      (ConnectedComponents.mk (centre he true) ≠
          (ConnectedComponents.mk (centre he false) : ConnectedComponents (compressed S e)) →
        P'.outTo (centre he false) = (P'.outTo (centre he true)).trans
          (chartPath he (centre_mem_target he true) (centre_mem_target he false))) := by
  classical
  set p : ConnectedComponents (compressed S e) := ConnectedComponents.mk (centre he true)
  set q : ConnectedComponents (compressed S e) := ConnectedComponents.mk (centre he false)
  have hex : ∀ E : ConnectedComponents (compressed S e), ∃ z,
      ConnectedComponents.mk (toComp he z) = E ∧
        (E = p → z = ⟨anchor he true, sideSet_subset_restSet he true (anchor he true).2⟩) := by
    intro E
    by_cases hp : E = p
    · exact ⟨_, (mk_toComp_of_mem he _).trans hp.symm, fun _ => rfl⟩
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe E
    by_cases hy : (y : M) ∈ compressionCentres e
    · obtain ⟨b, rfl⟩ := (mem_centres_iff he y).1 hy
      exact ⟨_, mk_toComp_of_mem he (anchor he b), fun h => absurd h hp⟩
    · obtain ⟨z, rfl⟩ := exists_toComp_eq he hy
      exact ⟨z, rfl, fun h => absurd h hp⟩
  choose z hz hzp using hex
  obtain ⟨P₀, -, hP₀⟩ := exists_pinned (fun E => toComp he (z E)) hz
    fun E => (P.outTo (z E : S)).trans (slidePath he (z E))
  let W := ((P₀.outTo (centre he true)).trans
      (chartPath he (centre_mem_target he true) (centre_mem_target he false))).trans
    ((P₀.toPoint (centre he false)).map ⟨Subtype.val, continuous_subtype_val⟩).symm
  let P' : Pinned (compressed S e) x₀ := ⟨P₀.base, P₀.mk_base, fun E =>
    if h : E = q ∧ p ≠ q then W.cast rfl (congrArg (fun E => (P₀.base E : M)) h.1) else P₀.out E⟩
  have hsame : ∀ y : compressed S e, ¬ (ConnectedComponents.mk y = q ∧ p ≠ q) →
      P'.outTo y = P₀.outTo y := fun y hy => by
    show (dite _ _ _ : Quotient x₀ _).trans _ = _
    rw [dif_neg hy]
    rfl
  refine ⟨P', z, hz, hzp p rfl, fun E hE => ?_, fun hne => ?_⟩
  · have hn : ¬ (ConnectedComponents.mk (toComp he (z E)) = q ∧ p ≠ q) := by
      rw [hz E]
      exact fun h => hE.elim (fun h' => h.2 (h'.symm.trans h.1)) fun h' => h' h.1
    rw [hsame _ hn, hP₀]
  · rw [hsame (centre he true) fun h => h.2 h.1]
    have hq : P'.out q = W.cast rfl rfl := dif_pos ⟨rfl, hne⟩
    show (P'.out q).trans ((P₀.toPoint (centre he false)).map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(compressed S e, M))) = _
    rw [hq, Path.Homotopic.Quotient.cast_rfl_rfl, trans_assoc, symm_trans, trans_refl]

end CyclicSurgery.Compress

end
