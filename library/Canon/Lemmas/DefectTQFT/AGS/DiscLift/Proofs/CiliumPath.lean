import Canon.Lemmas.DefectTQFT.AGS.CiliumEnd
import Canon.Lemmas.DefectTQFT.AGS.DiscLift.Proofs.BoundaryKernel
import Canon.Lemmas.DefectTQFT.AGS.EndLoops
import Canon.Lemmas.DefectTQFT.AGS.LoopBasis
import Canon.Lemmas.DefectTQFT.AGS.RimHomotopy
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.Surface.ChordsArcsClosed
import Canon.Lemmas.Surface.FiniteOrderSimple.CoverHomology

/-!
# The path along the cilium

Where the cilium of a fat graph ends, in a plaquette without a puncture, there is a disc, and a path
along the cilium leads to its boundary.  The element around the cilium runs around this disc once.

## Main results

* `DefectTQFT.AGS.nonempty_ciliumDisc`: the disc.
* `DefectTQFT.AGS.CiliumDisc.exists_isCiliumPath`: the path.
-/

open Set Metric Topology Function FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.AGS

/-- A connected set covered by disjoint open sets lies in each of them that it meets. -/
theorem subset_of_subset_iUnion {X ι : Type*} [TopologicalSpace X] {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i)) (hd : Pairwise (Disjoint on U)) {B : Set X} (hB : IsPreconnected B)
    (h : B ⊆ ⋃ i, U i) {i : ι} (hi : (B ∩ U i).Nonempty) : B ⊆ U i := by
  refine hB.subset_left_of_subset_union (hU i) (isOpen_biUnion fun k (_ : k ≠ i) => hU k)
    (disjoint_iUnion₂_right.2 fun k hk => hd (Ne.symm hk)) (fun x hx => ?_) hi
  obtain ⟨k, hk⟩ := mem_iUnion.1 (h hx)
  by_cases hki : k = i
  exacts [Or.inl (hki ▸ hk), Or.inr (mem_biUnion hki hk)]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {o : Manifold.Orientation (𝓡 2) S} {g m : ℕ}

/-- A plaquette without a puncture is a disc in a plane.  Off a compact part of the thickened graph,
a connected part that comes up to the plaquette lies in this plane. -/
theorem exists_filled_plane (hS : Surface.IsOfType S g 0 m) {n : ℕ} {P : Surface.GluingPattern n}
    (e : FatGraph P o) {x : S} (hx : x ∉ range e.toMap)
    (hK : IsCompact (connectedComponentIn (range e.toMap)ᶜ x)) :
    ∃ (δ : EuclideanSpace ℝ (Fin 2) → S) (Q : Set (GluingPattern.Carrier.{0} P)),
      IsOpenEmbedding δ ∧ δ '' closedBall 0 1 = connectedComponentIn (range e.toMap)ᶜ x ∧
      IsCompact Q ∧ ∀ B, IsPreconnected B → Disjoint B Q →
        (closure (e.toMap '' B) ∩ connectedComponentIn (range e.toMap)ᶜ x).Nonempty →
          e.toMap '' B ⊆ range δ := by
  obtain ⟨N, j, d, hj, -, -, hd, hdd, hcov, hd0, hpl⟩ := exists_plaquette_planes hS e
  obtain ⟨i, hi⟩ := hpl x hx
  have : CompactSpace (Surface.standard g) :=
    isCompact_iff_compactSpace.1 (Surface.isCompact_standard g)
  have he := e.isFatGraphEmbedding.1
  have hje : IsOpenEmbedding (j ∘ e.toMap) := hj.comp he
  -- there is no puncture in the plaquette
  have hfull : d i '' closedBall 0 1 ⊆ range j := by
    have h1 : closedBall 0 1 \ {0} ⊆ d i ⁻¹' (j '' connectedComponentIn (range e.toMap)ᶜ x) := by
      rintro v ⟨hv, hv0⟩
      rw [hi]
      exact ⟨mem_image_of_mem _ hv, by_contra fun h =>
        hv0 ((hd i).injective (hd0 i ⟨mem_image_of_mem _ hv, h⟩))⟩
    have h2 := (((hK.image j.continuous).isClosed.preimage (hd i).continuous).closure_subset_iff.2
      h1) (show (0 : EuclideanSpace ℝ (Fin 2)) ∈ _ from ?_)
    · rintro _ ⟨v, hv, rfl⟩
      by_cases hv0 : v = 0
      · exact hv0 ▸ image_subset_range _ _ h2
      · exact image_subset_range _ _ (h1 ⟨hv, hv0⟩)
    · refine closure_mono (sdiff_subset_sdiff_left ball_subset_closedBall) ?_
      exact (dense_compl_singleton _).open_subset_closure_inter isOpen_ball (mem_ball_self one_pos)
  have hr : range (d i) ⊆ range j := by
    rintro _ ⟨v, rfl⟩
    by_contra h
    have h1 : d i v ∈ (range (j ∘ e.toMap))ᶜ := fun ⟨y, hy⟩ => h ⟨_, hy⟩
    rw [hcov, mem_iUnion] at h1
    obtain ⟨i', w, hw, h1⟩ := h1
    obtain rfl : i' = i := by
      by_contra hne
      exact disjoint_left.1 (hdd hne) ⟨w, h1⟩ ⟨v, rfl⟩
    exact h (hfull ⟨w, hw, h1⟩)
  choose δ hδ using fun v => hr (mem_range_self v)
  have hδj : j ∘ δ = d i := funext hδ
  have hδe : IsOpenEmbedding δ := .of_comp δ hj (hδj ▸ hd i)
  have hδK : δ '' closedBall 0 1 = connectedComponentIn (range e.toMap)ᶜ x := by
    refine hj.injective.image_injective ?_
    rw [← image_comp, hδj, hi, inter_eq_left.2 hfull]
  refine ⟨δ, (j ∘ e.toMap) ⁻¹' (⋃ i, range (d i))ᶜ, hδe, hδK, ?_, fun B hB hBQ hBK => ?_⟩
  · refine (hje.isInducing.isCompact_preimage_iff ?_).2
      (isOpen_iUnion fun i => (hd i).isOpen_range).isClosed_compl.isCompact
    rw [compl_subset_comm, hcov]
    exact iUnion_mono fun i => image_subset_range _ _
  · obtain ⟨y, hy, hyK⟩ := hBK
    rw [← hδK] at hyK
    obtain ⟨_, hyr, b, hb, rfl⟩ := mem_closure_iff.1 hy _ hδe.isOpen_range
      (image_subset_range _ _ hyK)
    have hsub := subset_of_subset_iUnion (U := fun i => (j ∘ e.toMap) ⁻¹' range (d i))
      (fun i => (hd i).isOpen_range.preimage hje.continuous) (fun i i' h => (hdd h).preimage _) hB
      (fun c hc => by simpa using disjoint_left.1 hBQ hc) (i := i) ⟨b, hb, ?_⟩
    · rintro _ ⟨c, hc, rfl⟩
      obtain ⟨v, hv⟩ := hsub hc
      exact ⟨v, hj.injective ((hδ v).trans hv)⟩
    · obtain ⟨v, hv⟩ := hyr
      exact ⟨v, (hδ v).symm.trans (congrArg j hv)⟩

/-- There is a disc where the cilium ends. -/
theorem nonempty_ciliumDisc (hS : Surface.IsOfType S g 0 m)
    (e : FatGraph (_root_.AGS.graphPattern g m) o) (he : IsCiliumFilled e) :
    Nonempty (CiliumDisc e) := by
  obtain ⟨x, hx, hxe⟩ := exists_end e (s := 1 / 2) ⟨le_rfl, by norm_num⟩
  have hx' : x ∈ closure (e.toMap '' cilium _) := closure_mono (by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨_, mem_cilium_iff.2 ⟨t, le_of_lt ht, rfl⟩, rfl⟩) hx
  obtain ⟨δ, -, hδ, hδK, -⟩ := exists_filled_plane hS e hxe (he x hx' hxe)
  obtain ⟨d, hd, hde, -, hdV⟩ := exists_plane_centre (δ 0)
    ((hδ.isOpenMap _ isOpen_ball).mem_nhds (mem_image_of_mem δ (mem_ball_self one_pos)))
  exact ⟨⟨d, hde, hd, x, hx', (image_subset_range _ _).trans (hdV.trans
    (hδK ▸ image_mono ball_subset_closedBall))⟩⟩

open StableMappingClass.Closing in
/-- The element around the cilium is no proper power. -/
theorem eq_or_eq_inv_of_zpow_eq {g m : ℕ} {u : FreeGroup (Fin (2 * g + m))} {k : ℤ}
    (h : u ^ k = markedBoundaryWord g m) :
    u = markedBoundaryWord g m ∨ u = (markedBoundaryWord g m)⁻¹ := by
  obtain ⟨v, rfl⟩ := (holesEquiv g m).surjective u
  have hv : v ^ k = (circle g m (Fin.last m))⁻¹ := (holesEquiv g m).injective (by
    rw [map_zpow, h, map_inv, holesEquiv_circle_last, inv_inv])
  obtain ⟨n, rfl⟩ := exists_zpow_eq_of_commute_circle (Fin.last m) (u := v) (by
    rw [← inv_inv (circle g m (Fin.last m)), ← hv]
    exact ((Commute.refl v).zpow_right k).inv_right)
  rw [map_zpow, holesEquiv_circle_last] at h ⊢
  set w := markedBoundaryWord g m
  rw [← zpow_mul, inv_zpow'] at h
  by_cases hw : w = 1
  · exact Or.inl (by rw [hw, inv_one, one_zpow])
  have h1 := (IsMulTorsionFree.zpow_eq_one_iff_right (n := n * -k - 1) hw).1 (by
    rw [zpow_sub_one, mul_neg, h, mul_inv_cancel])
  rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ (sub_eq_zero.1 h1)) with rfl | rfl
  · exact Or.inr (zpow_one _)
  · exact Or.inl (by rw [zpow_neg_one, inv_inv])

namespace CiliumDisc

variable {e : FatGraph (_root_.AGS.graphPattern g m) o} (D : CiliumDisc e)

theorem rim_mem (ζ : Circle) :
    D.toFun (Complex.orthonormalBasisOneI.repr ζ) ∈ (D.toFun '' ball 0 1)ᶜ := by
  rintro ⟨v, hv, h⟩
  rw [D.isOpenEmbedding.injective h, mem_ball_zero_iff, LinearIsometryEquiv.norm_map,
    Circle.norm_coe] at hv
  exact lt_irrefl _ hv

/-- The boundary of the disc, as a closed curve. -/
def rim : C(Circle, D.Compl) :=
  ⟨fun ζ => ⟨_, D.rim_mem ζ⟩, (D.isOpenEmbedding.continuous.comp
    ((LinearIsometryEquiv.continuous _).comp continuous_subtype_val)).subtype_mk _⟩

theorem representsLoop_boundaryLoop :
    RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk D.boundaryLoop)) D.rim := by
  refine representsLoop_fromPath _ _ fun t => Subtype.ext (congrArg D.toFun ?_)
  ext i
  fin_cases i <;> simp [Complex.orthonormalBasisOneI_repr_apply, Complex.exp_re, Complex.exp_im]

variable {D}

/-- A closed curve in a plane around the disc moves, off the disc, into its boundary. -/
theorem exists_homotopic_rim {δ : EuclideanSpace ℝ (Fin 2) → S} (hδ : IsOpenEmbedding δ)
    (hD : D.toFun '' closedBall 0 1 ⊆ range δ) {b : C(Circle, D.Compl)}
    (hb : ∀ z, (b z : S) ∈ range δ) : ∃ θ : C(Circle, Circle), b.Homotopic (D.rim.comp θ) := by
  let L := Complex.orthonormalBasisOneI.repr
  have hL : ∀ z ∈ closedBall (0 : ℂ) 1, L z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun z hz => by rwa [mem_closedBall_zero_iff, L.norm_map, ← mem_closedBall_zero_iff]
  choose! G hG using fun z hz => hD (mem_image_of_mem D.toFun (hL z hz))
  choose b' hb' using hb
  have hGc : ContinuousOn G (closedBall 0 1) := hδ.isInducing.continuousOn_iff.2
    ((D.isOpenEmbedding.continuous.comp L.continuous).continuousOn.congr hG)
  have hbc : Continuous b' := hδ.isInducing.continuous_iff.2
    ((continuous_subtype_val.comp b.continuous).congr fun z => (hb' z).symm)
  obtain ⟨θ, H, h0, h1, hH⟩ := exists_homotopy_rim (f := L.symm ∘ G)
    (L.symm.continuous.comp_continuousOn hGc)
    (fun z hz w hw h => L.injective (D.isOpenEmbedding.injective (by
      rw [← hG z hz, ← hG w hw, L.symm.injective h])))
    (b := ⟨L.symm ∘ b', L.symm.continuous.comp hbc⟩) fun z ⟨w, hw, h⟩ => (b z).2
      ⟨L w, by rwa [mem_ball_zero_iff, L.norm_map, ← mem_ball_zero_iff], by
        rw [← hG w (ball_subset_closedBall hw), ← hb', L.symm.injective h]⟩
  refine ⟨θ, ⟨⟨⟨fun p => ⟨δ (L (H p)), fun ⟨v, hv, h⟩ => hH p ⟨L.symm v, ?_, ?_⟩⟩,
    (hδ.continuous.comp (L.continuous.comp H.continuous)).subtype_mk _⟩, fun z => ?_, fun z => ?_⟩⟩⟩
  · rwa [mem_ball_zero_iff, L.symm.norm_map, ← mem_ball_zero_iff]
  · have hv' : L.symm v ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall (by
      rwa [mem_ball_zero_iff, L.symm.norm_map, ← mem_ball_zero_iff])
    have h' := hG _ hv'
    rw [L.apply_symm_apply, h] at h'
    show L.symm (G (L.symm v)) = H p
    rw [hδ.injective h', L.symm_apply_apply]
  · exact Subtype.ext (by
      show δ (L (H (0, z))) = b z
      rw [h0, ← hb']
      exact congrArg δ (L.apply_symm_apply _))
  · exact Subtype.ext (by
      show δ (L (H (1, z))) = D.toFun (L (θ z))
      rw [h1, ← hG _ (mem_closedBall_zero_iff.2 (Circle.norm_coe _).le)]
      exact congrArg δ (L.apply_symm_apply _))

variable (D) in
/-- A word whose loop is carried by a loop elsewhere represents the latter, as a closed curve. -/
theorem exists_representsLoop {a : FreeGroup (Fin (2 * g + m))} {x : _} {γ : Path (basePoint _) x}
    {β : Path x x} (h : graphClassHom _ a = Concat.mk ((γ.trans β).trans γ.symm)) :
    ∃ b : C(Circle, D.Compl), (∀ z, ∃ t, b z = D.graphMap (β t)) ∧
      RepresentsLoop (Concat.map D.graphMap rfl (graphClassHom _ a)).unop b := by
  obtain ⟨b, hb⟩ := exists_circleMap (β.map D.graphMap.continuous)
  refine ⟨b, fun z => ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
    exact ⟨t, hb t⟩
  have h1 : (Concat.map D.graphMap rfl (graphClassHom _ a)).unop =
      fundamentalGroupMulEquivOfPath (γ.map D.graphMap.continuous).symm
        (fromPath (Path.Homotopic.Quotient.mk (β.map D.graphMap.continuous))) := by
    rw [mulEquivOfPath_symm_fromPath, h]
    refine (mapOfEq_rfl_apply _ _).trans (Path.Homotopic.Quotient.eq.2 ?_)
    beta_reduce
    rw [Path.map_trans, Path.map_trans, Path.map_symm]
    exact ⟨Path.Homotopy.transAssoc _ _ _⟩
  rw [h1]
  exact (representsLoop_mulEquivOfPath_iff _).2 (representsLoop_fromPath _ _ hb)

variable (D) in
/-- **The path along the cilium** to the boundary of the disc. -/
theorem exists_isCiliumPath (hS : Surface.IsOfType S g 0 m) (he : IsCiliumFilled e) :
    ∃ c, D.IsCiliumPath c := by
  obtain ⟨x, hx, hxD⟩ := D.subset_plaquette
  have hxe : x ∉ range e.toMap := connectedComponentIn_nonempty_iff.1
    ⟨_, hxD ⟨0, mem_closedBall_self zero_le_one, rfl⟩⟩
  obtain ⟨δ, Q, hδ, hδK, hQ, hB⟩ := exists_filled_plane hS e hxe (he x hx hxe)
  obtain ⟨y, γ, β, hy, hyQ, -, hβ, hw⟩ := exists_loop_cilium g m hQ
  obtain ⟨t₀, ht₀, rfl⟩ := mem_cilium_iff.1 hy
  -- the loop at the end of the cilium lies in the plane around the disc
  have hβδ : e.toMap '' (range β ∪ ray _ '' {t | t₀.1 ≤ t}) ⊆ range δ := by
    refine hB _ ((isPreconnected_range β.continuous).union (ray _ t₀) ⟨0, β.source⟩
      ⟨t₀, le_refl (t₀ : ℝ), rfl⟩ (isPreconnected_tail _)) (disjoint_left.2 ?_)
      ⟨x, closure_mono ?_ (mem_closure_tail t₀.2.2 hx hxe), mem_connectedComponentIn hxe⟩
    · rintro _ (⟨t, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact hβ t
      · exact hyQ _ (mem_cilium_iff.2 ⟨t, ht₀.trans ht, rfl⟩) (by simpa [ray] using ht)
    · rintro _ ⟨t, ht : (t₀ : ℝ) < t, rfl⟩
      exact ⟨_, Or.inr ⟨t, ht.le, rfl⟩, rfl⟩
  obtain ⟨b, hb, hwb⟩ := D.exists_representsLoop hw
  obtain ⟨θ, hθ⟩ := exists_homotopic_rim hδ (hxD.trans (hδK ▸ image_subset_range _ _)) (b := b)
    fun z => by
      obtain ⟨t, ht⟩ := hb z
      rw [ht]
      exact hβδ ⟨_, Or.inl ⟨t, rfl⟩, rfl⟩
  obtain ⟨v, ⟨q, hq⟩, hvw⟩ := Surface.FiniteOrderSimple.exists_eq_zpow_of_representsLoop_comp
    D.rim θ (hwb.of_homotopic hθ)
  obtain ⟨q', hq'⟩ := D.representsLoop_boundaryLoop
  have hc : fundamentalGroupMulEquivOfPath (q.trans q'.symm) v =
      fromPath (Path.Homotopic.Quotient.mk D.boundaryLoop) := by
    rw [fundamentalGroupMulEquivOfPath_trans, hq, ← hq']
    exact fundamentalGroupMulEquivOfPath_symm_apply q' _
  refine ⟨q.trans q'.symm, ?_⟩
  have hJ := D.bijective_loopHom hS he (q.trans q'.symm)
  obtain ⟨u, hu⟩ := hJ.2 (Concat.mk D.boundaryLoop)
  have hk : u ^ Circle.degree θ = markedBoundaryWord g m := hJ.1 (by
    rw [map_zpow, hu]
    refine MulOpposite.unop_injective ?_
    show fromPath (Path.Homotopic.Quotient.mk D.boundaryLoop) ^ Circle.degree θ =
      fundamentalGroupMulEquivOfPath (q.trans q'.symm)
        (Concat.map D.graphMap rfl (graphClassHom _ (markedBoundaryWord g m))).unop
    rw [hvw, map_zpow, hc])
  rcases eq_or_eq_inv_of_zpow_eq hk with rfl | rfl
  · exact Or.inl hu
  · exact Or.inr (by rw [← hu, map_inv, inv_inv])

end CiliumDisc

end DefectTQFT.AGS
