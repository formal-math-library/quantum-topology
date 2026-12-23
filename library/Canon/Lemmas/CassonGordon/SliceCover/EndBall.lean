/-
The compact core of the completed double covering.
-/
import Canon.Lemmas.CassonGordon.SliceCover.RadialVanishing
import Canon.Lemmas.TopManifold.ProdSlice

/-!
# The part of the completion over a closed ball

For a plane that is a cone outside the open unit ball, the part `V` of the completion `U` over the
closed ball of radius two is path-connected and its homology injects into that of `U`.  At the
points over the sphere of radius two it has half-space charts, coming from the product structure
of the end.

## Main results

* `CassonGordon.pathConnectedSpace_completion`.
* `CassonGordon.pathConnectedSpace_preimage_closedBall`.
* `CassonGordon.injective_map_preimage_closedBall`.
* `CassonGordon.exists_halfSpaceChart_of_collar`.
-/

open Set Metric TopManifold Topology CategoryTheory AlgebraicTopology unitInterval

noncomputable section

namespace CassonGordon

/-- The segment `Ioc 1 2` as an open piece of the half-line, with `2` at its boundary point. -/
def iocToHalfLine (t : ↥(Ioc (1 : ℝ) 2)) : EuclideanHalfSpace 1 :=
  ⟨EuclideanSpace.single 0 (2 - (t : ℝ)), by simp [t.2.2]⟩

theorem isOpenEmbedding_iocToHalfLine : IsOpenEmbedding iocToHalfLine := by
  have hc : Continuous iocToHalfLine := ((PiLp.continuous_toLp 2 _).comp
    ((continuous_single (A := fun _ : Fin 1 ↦ ℝ) 0).comp
      (continuous_const.sub continuous_subtype_val))).subtype_mk _
  have hinv : Continuous fun y : EuclideanHalfSpace 1 => 2 - y.1 0 :=
    continuous_const.sub ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
  refine ⟨IsEmbedding.of_comp hc hinv ?_, ?_⟩
  · have : (fun y : EuclideanHalfSpace 1 => 2 - y.1 0) ∘ iocToHalfLine = Subtype.val :=
      funext fun t => by simp [iocToHalfLine]
    rw [this]
    exact IsEmbedding.subtypeVal
  · have h : range iocToHalfLine = {y : EuclideanHalfSpace 1 | y.1 0 < 1} := by
      ext y
      constructor
      · rintro ⟨t, rfl⟩
        show (EuclideanSpace.single (0 : Fin 1) (2 - (t : ℝ))) 0 < 1
        simp only [PiLp.single_apply, ↓reduceIte]
        linarith [t.2.1]
      · intro hy
        refine ⟨⟨2 - y.1 0, by linarith [show y.1 0 < 1 from hy], by linarith [y.2]⟩,
          Subtype.ext (PiLp.ext fun i => ?_)⟩
        rw [Subsingleton.elim i 0]
        simp [iocToHalfLine]
    rw [h]
    refine isOpen_lt ?_ continuous_const
    exact (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp continuous_subtype_val

/-- **Charts at the end of a collar.**  If the points of height above one form a product with
`Ioi 1`, the height being the second coordinate, then the points of height at most two have
half-space charts at height two, with the boundary point on the hyperplane. -/
theorem exists_halfSpaceChart_of_collar {M U : Type} [TopologicalSpace M] [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {π : U → ℝ} (hπ : Continuous π)
    {Φ : M × ↥(Ioi (1 : ℝ)) → U} (hΦ : IsOpenEmbedding Φ) (hπΦ : ∀ a, π (Φ a) = a.2)
    (hΦr : range Φ = π ⁻¹' Ioi 1) {V : Set U} (hV : ∀ u, u ∈ V ↔ π u ≤ 2) (u : ↥V)
    (hu : π u = 2) :
    ∃ e : OpenPartialHomeomorph ↥V (EuclideanHalfSpace (1 + 3)),
      u ∈ e.source ∧ (e u).1 0 = 0 := by
  let g : M × ↥(Ioc (1 : ℝ) 2) → ↥V := fun a =>
    ⟨Φ (a.1, ⟨a.2, a.2.2.1⟩), (hV _).2 ((hπΦ _).trans_le a.2.2.2)⟩
  have hι : IsEmbedding fun t : ↥(Ioc (1 : ℝ) 2) => (⟨t, t.2.1⟩ : ↥(Ioi (1 : ℝ))) :=
    IsEmbedding.inclusion (fun _ h => h.1)
  have hge : IsEmbedding g := IsEmbedding.of_comp
    ((hΦ.continuous.comp ((continuous_fst).prodMk (hι.continuous.comp continuous_snd))).subtype_mk
      _) continuous_subtype_val (hΦ.isEmbedding.comp (IsEmbedding.id.prodMap hι))
  have hgr : range g = Subtype.val ⁻¹' (π ⁻¹' Ioi 1) := by
    ext v
    constructor
    · rintro ⟨a, rfl⟩
      show 1 < π (Φ _)
      rw [hπΦ]
      exact a.2.2.1
    · intro hv
      obtain ⟨⟨m, t⟩, ha⟩ : (v : U) ∈ range Φ := hΦr ▸ hv
      exact ⟨(m, ⟨t, t.2, (hπΦ (m, t)).symm.trans_le (ha ▸ (hV _).1 v.2)⟩), Subtype.ext ha⟩
  have hgo : IsOpenEmbedding g :=
    ⟨hge, hgr ▸ (isOpen_Ioi.preimage hπ).preimage continuous_subtype_val⟩
  have hur : u ∈ range g := hgr ▸ show (1 : ℝ) < π u by rw [hu]; norm_num
  obtain ⟨a, ha⟩ := hur
  have : Nonempty M := ⟨a.1⟩
  have : Nonempty ↥(Ioc (1 : ℝ) 2) := ⟨a.2⟩
  let χ : OpenPartialHomeomorph (M × ↥(Ioc (1 : ℝ) 2))
      (EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 3)) :=
    ((chartAt (EuclideanSpace ℝ (Fin 3)) a.1).prod
      (isOpenEmbedding_iocToHalfLine.toOpenPartialHomeomorph _)).trans
        (Homeomorph.prodComm _ _).toOpenPartialHomeomorph
  refine ⟨((hgo.toOpenPartialHomeomorph g).symm.trans χ).trans
    (halfSpaceAppend 1 3).toOpenPartialHomeomorph, ?_, ?_⟩
  · have h1 : (hgo.toOpenPartialHomeomorph g).symm (g a) = a :=
      (hgo.toOpenPartialHomeomorph g).left_inv (by simp)
    rw [← ha]
    simp [χ, h1]
  · have h1 : (hgo.toOpenPartialHomeomorph g).symm u = a := by
      rw [← ha]
      exact (hgo.toOpenPartialHomeomorph g).left_inv (by simp)
    have ht : (a.2 : ℝ) = 2 := ((hπΦ (a.1, ⟨a.2, a.2.2.1⟩)).symm.trans
      ((congrArg (fun v : ↥V => π v) ha).trans hu))
    show (halfSpaceAppend 1 3 (χ ((hgo.toOpenPartialHomeomorph g).symm u))).1 0 = 0
    rw [h1]
    show (halfSpaceAppend 1 3 (iocToHalfLine a.2, chartAt (EuclideanSpace ℝ (Fin 3)) a.1 a.1)).1 0
      = 0
    rw [halfSpaceAppend_val, euclideanAppend_apply_zero]
    simp [iocToHalfLine, ht]

variable {f : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)}
  (hf : IsClosedEmbedding f) (hflat : ∀ q, HasFlatChartAt 4 2 (range f) (f q))
  (hcone : ∀ x (c : ℝ), 1 ≤ ‖x‖ → 0 < c → 1 ≤ ‖c • x‖ → (c • x ∈ range f ↔ x ∈ range f))
  {E : Type} [TopologicalSpace E] [PathConnectedSpace E] {p : E → ↥(range f)ᶜ}
  (hp : IsCoveringMap p) (h2 : ∀ x, Nat.card (p ⁻¹' {x}) = 2)

include hf hflat in
omit [PathConnectedSpace E] in
/-- The covering is dense in the completion. -/
theorem denseRange_ofCover (hs : Function.Surjective p) :
    DenseRange (Completion.ofCover : E → Completion p) := by
  intro u
  rcases Completion.exists_eq u with ⟨a, rfl⟩ | ⟨⟨x, hx⟩, rfl⟩
  · exact subset_closure (mem_range_self a)
  · obtain ⟨q, rfl⟩ := hx
    rw [mem_closure_iff_nhds]
    intro O hO
    rw [Completion.nhds_ofBranch, Filter.mem_comap] at hO
    obtain ⟨W, hW, hWO⟩ := hO
    obtain ⟨e, r, hr, hsub, he⟩ := exists_tube_square hf hflat q
    have hq : (q, (0 : EuclideanSpace ℝ (Fin 2))) ∈ e.source :=
      hsub ⟨mem_ball_self hr, mem_ball_self hr⟩
    have hev : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), (q, v) ∈ e.source ∧ e (q, v) ∈ W := by
      refine ((continuous_const.prodMk continuous_id).tendsto 0).eventually
        (Filter.inter_mem (e.open_source.mem_nhds hq) ((e.continuousAt hq) ?_))
      rw [(he (q, 0) hq).2 rfl]
      exact hW
    obtain ⟨v, hv, hv0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := (0 : EuclideanSpace ℝ (Fin 2))) (s := {0}ᶜ))).exists
    obtain ⟨a, ha⟩ := hs ⟨e (q, v), fun h => hv0 ((he (q, v) hv.1).1.1 h)⟩
    exact ⟨Completion.ofCover a, hWO (show (p a : EuclideanSpace ℝ (Fin 4)) ∈ W from ha ▸ hv.2),
      mem_range_self a⟩

include hf hflat hp h2 in
/-- The completion is path-connected. -/
theorem pathConnectedSpace_completion (hs : Function.Surjective p) :
    PathConnectedSpace (Completion p) := by
  let := ChartedSpace.ofForallExistsChart (EuclideanSpace ℝ (Fin 4)) (Completion p)
    (exists_chart_completion hf hflat isAcyclic_univ_of_contractibleSpace hp h2)
  have : LocallyPathConnectedSpace (Completion p) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 4)) _
  have : Nonempty (Completion p) :=
    (inferInstance : Nonempty E).map (Completion.ofCover (p := p))
  have h : IsPreconnected (univ : Set (Completion p)) := by
    rw [← (denseRange_ofCover hf hflat hs).closure_range]
    exact (isPreconnected_range
      (Completion.isOpenEmbedding_ofCover hp.continuous).continuous).closure
  have : PreconnectedSpace (Completion p) := ⟨h⟩
  exact pathConnectedSpace_iff_connectedSpace.2 ⟨inferInstance⟩

omit [PathConnectedSpace E] in
include hcone hp in
/-- The completion retracts into the part over the ball by a homotopy keeping that part. -/
theorem exists_deformation_closedBall :
    ∃ H : C(I × Completion p, Completion p), (∀ u, H (0, u) = u) ∧
      (∀ u, H (1, u) ∈ Completion.proj ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2) ∧
      ∀ t u, u ∈ Completion.proj ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2 →
        H (t, u) ∈ Completion.proj ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2 := by
  obtain ⟨H, h0, hH⟩ := Completion.exists_liftHomotopy hp radialSqueeze radialSqueeze_zero
    (radialSqueeze_mem_iff hcone)
  refine ⟨H, h0, fun u => ?_, fun t u hu => ?_⟩
  · rw [mem_preimage, hH, mem_closedBall_zero_iff]
    exact norm_radialSqueeze_one_le _
  · rw [mem_preimage, mem_closedBall_zero_iff] at hu ⊢
    rw [hH, radialSqueeze, ContinuousMap.coe_mk, max_eq_left hu, div_self (two_ne_zero' ℝ),
      mul_one, sub_add_cancel, one_smul]
    exact hu

include hf hflat hcone hp h2 in
/-- The part over the ball is path-connected. -/
theorem pathConnectedSpace_preimage_closedBall (hs : Function.Surjective p) :
    PathConnectedSpace
      ↥(Completion.proj (p := p) ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2) := by
  have := pathConnectedSpace_completion hf hflat hp h2 hs
  obtain ⟨H, h0, h1, hV⟩ := exists_deformation_closedBall hcone hp
  refine isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_iff.2 ⟨?_, ?_⟩)
  · obtain ⟨u⟩ := (inferInstance : Nonempty (Completion p))
    exact ⟨_, h1 u⟩
  intro x hx y hy
  let r : C(Completion p, Completion p) :=
    H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))
  have hend : ∀ z ∈ Completion.proj ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2,
      JoinedIn (Completion.proj (p := p) ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2) z
        (r z) := fun z hz =>
    ⟨{ toFun := fun t => H (t, z)
       continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
       source' := h0 z
       target' := rfl }, fun t => hV t z hz⟩
  refine (hend x hx).trans (JoinedIn.trans ?_ (hend y hy).symm)
  exact ⟨(PathConnectedSpace.somePath x y).map r.continuous, fun t => h1 _⟩

omit [PathConnectedSpace E] in
include hcone hp in
/-- The homology of the part over the ball injects into that of the completion. -/
theorem injective_map_preimage_closedBall (k : ℕ) :
    Function.Injective ((chainHomology k).map (TopCat.ofHom
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(Completion.proj (p := p) ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2),
          Completion p)))).hom := by
  obtain ⟨H, h0, h1, hV⟩ := exists_deformation_closedBall hcone hp
  let V := Completion.proj (p := p) ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2
  let i : C(↥V, Completion p) := ⟨Subtype.val, continuous_subtype_val⟩
  let r : C(Completion p, ↥V) := ⟨fun u => ⟨H (1, u), h1 u⟩,
    (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have hid : (chainHomology k).map (TopCat.ofHom (r.comp i)) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_id]
    refine singularHomologyFunctor_map_eq_of_homotopic _ k (ContinuousMap.Homotopic.symm ?_)
    exact ⟨{ toFun := fun a => ⟨H (a.1, a.2.1), hV _ _ a.2.2⟩
             continuous_toFun := (H.continuous.comp (continuous_fst.prodMk
               (continuous_subtype_val.comp continuous_snd))).subtype_mk _
             map_zero_left := fun v => Subtype.ext (h0 _)
             map_one_left := fun _ => rfl }⟩
  refine Function.LeftInverse.injective (g := ((chainHomology k).map (TopCat.ofHom r)).hom)
    fun c => ?_
  have := congrArg (fun φ => φ.hom c) hid
  simpa only [TopCat.ofHom_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply] using this

end CassonGordon

end
