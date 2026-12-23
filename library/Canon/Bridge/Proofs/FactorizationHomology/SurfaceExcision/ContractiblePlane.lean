/-
The interior of a contractible surface with corners is a plane.
-/
import Canon.FactorizationHomology.SurfaceOperad
import Canon.Lemmas.Brouwer.Sphere
import Canon.Lemmas.FactorizationHomology.PlaneCoordinates
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.IsotopyEquivalence
import Canon.Lemmas.FactorizationHomology.SurfaceEmbedding
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.Sign
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold.PushInterior
import Canon.Lemmas.Surface.PlaneCylinderType
import Canon.Lemmas.Surface.PuncturedClassification
import Canon.Lemmas.Topology.LocalDegree
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OpenPlane
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SphereClassification
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The interior of a contractible surface is a plane

A contractible surface with corners, framed or oriented, has an embedding of the plane onto its
interior.

Route: a homotopy of paths is pushed off the boundary, so the interior is simply connected; it
is not compact, as it would then be a contractible sphere.  So it is homeomorphic to the plane,
hence diffeomorphic to it with the orientations.  For a framing the differential has positive
determinant in the two framings, and a map of the plane to the linear automorphisms of positive
determinant is homotopic to the identity.

## Main results

* `FactorizationHomology.simplyConnectedSpace_interior`: the interior of a simply connected
  manifold with corners is simply connected.
* `FactorizationHomology.sigmaCompactSpace_of_connectedSpace`: a connected, paracompact, locally
  compact Hausdorff space is σ-compact.
* `FactorizationHomology.Surface.exists_hom_plane_range_eq_interior`: the embedding.
* `FactorizationHomology.Surface.exists_edge_plane`: the edge from the plane to the surface over
  the identity of `⟨1⟩`.
-/

universe u

open CategoryTheory Set Topology Module
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FactorizationHomology

/-! ### Topology -/

/-- The interior of a simply connected manifold with corners is simply connected. -/
theorem simplyConnectedSpace_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]
    [SimplyConnectedSpace M] : SimplyConnectedSpace (J.interior M) := by
  have hfix : ∀ {K : Set M} {P : M → M}, (∀ x, P x = x ∨ x ∈ Kᶜ ∧ P x ∈ Kᶜ) → ∀ x ∈ K, P x = x :=
    fun h x hx => (h x).resolve_right fun h' => h'.1 hx
  have hbd : ∀ {K : Set M}, K ⊆ J.interior M → ∀ L : Set M, L ∩ J.boundary M ⊆ Kᶜ :=
    fun hK L x hx hxK => (J.isInteriorPoint_iff_not_isBoundaryPoint x).1 (hK hxK) hx.2
  have hne : Nonempty (J.interior M) := by
    have : Nonempty M := PathConnectedSpace.nonempty
    obtain ⟨x⟩ := this
    obtain ⟨P, -, -, hP⟩ := ModelWithCorners.exists_push_interior (J := J) (K := {x}) (U := univ)
      isCompact_singleton isOpen_univ (subset_univ _)
    exact ⟨⟨P x, hP x rfl⟩⟩
  rw [simply_connected_iff_paths_homotopic']
  refine ⟨⟨hne, fun a b => ?_⟩, fun {a b} p q => ?_⟩
  · let γ : Path (a : M) (b : M) := PathConnectedSpace.somePath _ _
    have hab : ({(a : M), (b : M)} : Set M) ⊆ J.interior M := by
      rintro x (rfl | rfl)
      exacts [a.2, b.2]
    obtain ⟨P, hP, hPU, hPi⟩ := ModelWithCorners.exists_push_interior (J := J)
      (isCompact_range γ.continuous) (Set.toFinite {(a : M), (b : M)}).isClosed.isOpen_compl
      (hbd hab _)
    refine ⟨⟨⟨fun t => ⟨P (γ t), hPi _ ⟨t, rfl⟩⟩, (hP.comp γ.continuous).subtype_mk _⟩, ?_, ?_⟩⟩
    · refine Subtype.ext ?_
      show P (γ 0) = (a : M)
      rw [γ.source]
      exact hfix hPU _ (mem_insert _ _)
    · refine Subtype.ext ?_
      show P (γ 1) = (b : M)
      rw [γ.target]
      exact hfix hPU _ (mem_insert_of_mem _ rfl)
  · let p' : Path (a : M) (b : M) := p.map continuous_subtype_val
    let q' : Path (a : M) (b : M) := q.map continuous_subtype_val
    obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic p' q'
    have hK : range p' ∪ range q' ⊆ J.interior M := by
      rintro x (⟨t, rfl⟩ | ⟨t, rfl⟩)
      exacts [(p t).2, (q t).2]
    obtain ⟨P, hP, hPU, hPi⟩ := ModelWithCorners.exists_push_interior (J := J)
        (isCompact_range F.continuous)
      ((isCompact_range p'.continuous).union (isCompact_range q'.continuous)).isClosed.isOpen_compl
      (hbd hK _)
    refine ⟨⟨⟨⟨fun x => ⟨P (F x), hPi _ ⟨x, rfl⟩⟩, (hP.comp F.continuous).subtype_mk _⟩,
      fun t => Subtype.ext ?_, fun t => Subtype.ext ?_⟩, fun t x hx => Subtype.ext ?_⟩⟩
    · show P (F (0, t)) = (p t : M)
      rw [F.apply_zero]
      exact hfix hPU _ (.inl ⟨t, rfl⟩)
    · show P (F (1, t)) = (q t : M)
      rw [F.apply_one]
      exact hfix hPU _ (.inr ⟨t, rfl⟩)
    · show P (F (t, x)) = (p x : M)
      rw [F.eq_fst t hx]
      exact hfix hPU _ (.inl ⟨x, rfl⟩)

/-- A connected, paracompact, locally compact Hausdorff space is σ-compact. -/
theorem sigmaCompactSpace_of_connectedSpace (X : Type*) [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] [LocallyCompactSpace X] [ConnectedSpace X] : SigmaCompactSpace X := by
  classical
  choose K hK hxK using fun x : X => exists_compact_mem_nhds x
  obtain ⟨V, hVo, hVc, hVf, hVs⟩ := precise_refinement (fun x : X => interior (K x))
    (fun x => isOpen_interior)
    (eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hxK x)⟩)
  have hVK : ∀ x, closure (V x) ⊆ K x := fun x =>
    closure_minimal ((hVs x).trans interior_subset) (hK x).isClosed
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 (hVc ▸ mem_univ x₀)
  let next : Set X → Set X := fun S => {j | (V j ∩ ⋃ i ∈ S, closure (V i)).Nonempty}
  let A : ℕ → Set X := fun n => next^[n] {i₀}
  have hA : ∀ n, (A n).Finite ∧ IsCompact (⋃ i ∈ A n, closure (V i)) := by
    intro n
    induction n with
    | zero =>
      exact ⟨finite_singleton _, (finite_singleton _).isCompact_biUnion fun i _ =>
        (hK i).of_isClosed_subset isClosed_closure (hVK i)⟩
    | succ n ih =>
      have hf : (A (n + 1)).Finite := by
        show (next^[n + 1] {i₀}).Finite
        rw [Function.iterate_succ_apply']
        exact hVf.finite_nonempty_inter_compact ih.2
      exact ⟨hf, hf.isCompact_biUnion fun i _ =>
        (hK i).of_isClosed_subset isClosed_closure (hVK i)⟩
  refine ⟨⟨fun n => ⋃ i ∈ A n, closure (V i), fun n => (hA n).2, ?_⟩⟩
  set T := ⋃ n, ⋃ i ∈ A n, V i
  have hT : IsClopen T := by
    refine ⟨isClosed_of_closure_subset fun y hy => ?_,
      isOpen_iUnion fun n => isOpen_biUnion fun i _ => hVo i⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hVc ▸ mem_univ y)
    obtain ⟨z, hzj, hzT⟩ := mem_closure_iff.1 hy _ (hVo j) hj
    obtain ⟨n, hn⟩ := mem_iUnion.1 hzT
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hn
    refine mem_iUnion.2 ⟨n + 1, mem_iUnion₂.2 ⟨j, ?_, hj⟩⟩
    show j ∈ next^[n + 1] {i₀}
    rw [Function.iterate_succ_apply']
    exact ⟨z, hzj, mem_iUnion₂.2 ⟨i, hi, subset_closure hzi⟩⟩
  have huniv : T = univ :=
    hT.eq_univ ⟨x₀, mem_iUnion.2 ⟨0, mem_iUnion₂.2 ⟨i₀, rfl, hi₀⟩⟩⟩
  exact eq_univ_of_univ_subset
    (huniv.ge.trans (iUnion_mono fun n => iUnion₂_mono fun i _ => subset_closure))

namespace Surface

variable {s : Bool}

/-- The interior of a contractible surface is homeomorphic to the plane. -/
theorem nonempty_homeomorph_complex_interior (U : Surface.{u} s) [ContractibleSpace U] :
    Nonempty (ℂ ≃ₜ (U.corners.interior U)) := by
  have hI : IsOpen (U.corners.interior U) := U.corners.isOpen_interior (n := ∞) (by simp)
  have := simplyConnectedSpace_interior U.corners U
  have : ParacompactSpace (U.corners.interior U) := U.paracompactSpace_opens ⟨_, hI⟩
  have : LocallyCompactSpace (U.corners.interior U) := hI.locallyCompactSpace
  have : SigmaCompactSpace (U.corners.interior U) := sigmaCompactSpace_of_connectedSpace _
  obtain ⟨N, _, _, _, _, ι, -, hιo, hιr⟩ := Canon.exists_interiorManifold U.corners U
  let e : N ≃ₜ U.corners.interior U :=
    hιo.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr hιr)
  have : SimplyConnectedSpace N := e.toHomotopyEquiv.simplyConnectedSpace
  have : SigmaCompactSpace N := e.isClosedEmbedding.sigmaCompactSpace
  have hN : Canon.manifoldInterior 2 N = univ := Canon.manifoldInterior_eq_univ_of_chartedSpace
  have hnc : ¬ CompactSpace N := by
    intro hc
    obtain ⟨φ⟩ := Canon.nonempty_homeomorph_sphere_of_simplyConnected hN
    have hr : range ι = univ := IsClopen.eq_univ
      ⟨(isCompact_range hιo.continuous).isClosed, hιo.isOpen_range⟩ (range_nonempty ι)
    have g : N ≃ₜ U :=
      hιo.toIsEmbedding.toHomeomorph.trans ((Homeomorph.setCongr hr).trans (Homeomorph.Set.univ U))
    exact Brouwer.not_contractibleSpace_sphere (φ.symm.trans g).contractibleSpace
  obtain ⟨ψ⟩ := (Canon.hasPlaneCharts_of_manifoldInterior_eq_univ hN).nonempty_homeomorph_complex
    hnc
  exact ⟨ψ.trans e⟩

/-- The plane, as a surface, has genus zero and one puncture. -/
theorem isOfType_planeSurface (s : Bool) :
    _root_.Surface.IsOfType (Surface.plane.{u} s) 0 0 1 :=
  _root_.Surface.isOfType_complex.of_homeomorph
    (Complex.equivRealProdCLM.toHomeomorph.trans (planeHomeo s).symm)

/-! ### Framings -/

/-- A framing orients the surface: a standard frame is positive in the chart at a point exactly
when the determinant of the framing there is positive. -/
theorem exists_orientation_framing (M : Surface.{u} true) :
    ∃ o : Manifold.Orientation M.corners M, ∀ p, o.toFun p =
      if 0 < LinearMap.det (M := EuclideanSpace ℝ (Fin 2))
          ((id (M.framing p) : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      then (Manifold.Orientation.euclidean 2).toFun 0
      else -(Manifold.Orientation.euclidean 2).toFun 0 := by
  refine Manifold.Orientation.exists_of_sign _ _ fun x₀ => ?_
  set e := trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace M.corners) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let B : M → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun x =>
    (tangentCoordChange M.corners x x₀ x).comp
      (LinearMap.toContinuousLinearMap
        ((id (M.framing x) : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))
  have hB : ContinuousAt B x₀ := continuousAt_clm_apply.2 fun v => by
    have h2 : Continuous fun x : M => (⟨x, M.framing x v⟩ : TangentBundle M.corners M) :=
      M.isTangentFraming_framing.1.comp (continuous_id.prodMk continuous_const)
    exact ((FiberBundle.continuousAt_totalSpace (F := EuclideanSpace ℝ (Fin 2)) _ (x₀ := x₀)).1
      h2.continuousAt).2
  have hdet : ∀ x, (B x).det = (tangentCoordChange M.corners x x₀ x).det *
      LinearMap.det (M := EuclideanSpace ℝ (Fin 2))
        ((id (M.framing x) : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    fun x => LinearMap.det_comp _ _
  have h0 : tangentCoordChange M.corners x₀ x₀ x₀ = ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.ext fun v => tangentCoordChange_self (mem_extChartAt_source x₀)
  have hne : LinearMap.det (M := EuclideanSpace ℝ (Fin 2))
      ((id (M.framing x₀) : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ≠ 0 :=
    (LinearEquiv.isUnit_det' (M := EuclideanSpace ℝ (Fin 2)) (M.framing x₀)).ne_zero
  have hc : ContinuousAt (fun x => (B x).det * (B x₀).det) x₀ :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp hB).mul continuousAt_const
  have hpos : 0 < (B x₀).det * (B x₀).det := by
    rw [hdet, h0]
    simpa [ContinuousLinearMap.det] using mul_self_pos.2 hne
  filter_upwards [hc.eventually (lt_mem_nhds hpos)] with x hx
  rw [hdet, hdet, h0] at hx
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id, one_mul] at hx
  linarith [hx]

/-- An embedding of the plane in a framed surface whose differential has positive determinant in
the two framings is the map of a framed embedding. -/
theorem exists_hom_of_det_pos {M : Surface.{u} true} {e : C(Surface.plane.{u} true, M)}
    (he : IsEmbedding (Surface.plane.{u} true) M e)
    (hpos : ∀ p, 0 < LinearMap.det (M := EuclideanSpace ℝ (Fin 2))
      ((M.framing (e p)).symm.toLinearMap.comp
        (mfderiv (Surface.plane.{u} true).corners M.corners e p).toLinearMap)) :
    ∃ f : Surface.plane.{u} true ⟶ M, Hom.toContinuousMap f = e := by
  let P := Surface.plane.{u} true
  let E := EuclideanSpace ℝ (Fin 2)
  let A : P → E →L[ℝ] E := fun p => LinearMap.toContinuousLinearMap
    ((M.framing (e p)).symm.toLinearMap.comp (mfderiv P.corners M.corners e p).toLinearMap)
  have hA : Continuous A := continuous_clm_apply.2 fun v => by
    have hsec : Continuous fun p : P => (⟨p, v⟩ : TangentBundle P.corners P) :=
      P.isTangentFraming_framing.1.comp (continuous_id.prodMk continuous_const)
    have ht : Continuous (tangentMap P.corners M.corners e) :=
      (he.2.contMDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_tangentMap le_rfl
    exact continuous_snd.comp (M.isTangentFraming_framing.2.comp (ht.comp hsec))
  let h := planeHomeo.{u} true
  let c : P := h.symm (0, 0)
  obtain ⟨γ, hγ, hγ0, hγ1, hγd⟩ := ContinuousLinearMap.exists_path_of_det_pos (A c) (hpos c)
  let G : P × I → E →L[ℝ] E := fun x =>
    if (x.2 : ℝ) ≤ 1 / 2 then A (h.symm ((1 - 2 * (x.2 : ℝ)) • h x.1))
    else γ (2 * (x.2 : ℝ) - 1)
  have hG : Continuous G := by
    refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_snd) continuous_const ?_
    · exact hA.comp (h.symm.continuous.comp
        ((continuous_const.sub (continuous_const.mul
          (continuous_subtype_val.comp continuous_snd))).smul (h.continuous.comp continuous_fst)))
    · exact hγ.comp ((continuous_const.mul
        (continuous_subtype_val.comp continuous_snd)).sub continuous_const)
    · intro x hx
      rw [hx]
      norm_num
      exact hγ0.symm
  have hdet : ∀ x, (G x).det ≠ 0 := fun x => by
    simp only [G]
    split_ifs
    · exact (hpos _).ne'
    · exact hγd _
  have hunit : ∀ x, IsUnit (G x) := fun x =>
    ⟨ContinuousLinearEquiv.toUnit ((G x).toContinuousLinearEquivOfDetNeZero (hdet x)), rfl⟩
  let K : C(P × I, (E →L[ℝ] E)ˣ) := ⟨fun x => (hunit x).unit,
    Units.isOpenEmbedding_val.isInducing.continuous_iff.2 (hG.congr fun x => rfl)⟩
  refine ⟨(⟨(e, K), he, fun p v => ?_, fun p => Units.ext ?_⟩ : FramedEmbedding P M), rfl⟩
  · show G (p, 0) v = _
    simp only [G]
    rw [if_pos (by norm_num)]
    have hp : h.symm ((1 - 2 * ((0 : I) : ℝ)) • h p) = p := by simp
    rw [hp]
    rfl
  · show G (p, 1) = 1
    simp only [G]
    rw [if_neg (by norm_num)]
    norm_num [hγ1]
    rfl

/-- A surface of genus zero with one puncture and no boundary circle receives an embedding of the
plane onto it. -/
theorem exists_hom_plane_surjective (M : Surface.{u} s)
    (hM : _root_.Surface.IsOfType M 0 0 1) :
    ∃ f : Surface.plane.{u} s ⟶ M, Function.Surjective (Hom.toContinuousMap f) := by
  cases s with
  | false =>
    obtain ⟨Φ, hΦ⟩ := _root_.Surface.exists_diffeomorph_of_isOfType_punctured
      (Surface.plane.{u} false).orientation M.orientation (isOfType_planeSurface false) hM
    exact ⟨(⟨⟨Φ, Φ.continuous⟩, ⟨Φ.injective, Φ.isLocalDiffeomorph⟩, hΦ⟩ :
      OrientedEmbedding _ M), Φ.surjective⟩
  | true =>
    obtain ⟨o, ho⟩ := exists_orientation_framing M
    set w₀ : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := (Manifold.Orientation.euclidean 2).toFun 0
    obtain ⟨Φ, hΦ⟩ := _root_.Surface.exists_diffeomorph_of_isOfType_punctured
      (ModelDisk.orientation.{u} (orthantCorners ∅) w₀) o (isOfType_planeSurface true) hM
    let e : C(Surface.plane.{u} true, M) := ⟨Φ, Φ.continuous⟩
    have he : IsEmbedding (Surface.plane.{u} true) M e := ⟨Φ.injective, Φ.isLocalDiffeomorph⟩
    refine (exists_hom_of_det_pos he ?hdet).elim fun f hf => ⟨f, ?hsurj⟩
    case hsurj =>
      rw [hf]
      exact Φ.surjective
    case hdet =>
      intro p
      obtain ⟨A, hA, hAo⟩ := hΦ p
      let A' : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A
      have hmap : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) A' w₀ =
          o.toFun (Φ p) :=
        (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo
      rw [ho] at hmap
      set F : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := M.framing (Φ p)
      have hA' : (mfderiv (Surface.plane.{u} true).corners M.corners e p).toLinearMap =
          (A' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
        LinearMap.ext fun v => (hA v).symm
      rw [hA']
      show 0 < LinearMap.det ((F.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _).comp
        (A' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))
      rw [LinearMap.det_comp, LinearEquiv.det_coe_symm]
      have hc : Fintype.card (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) =
          finrank ℝ (EuclideanSpace ℝ (Fin 2)) := Fintype.card_fin _
      have hFne := (LinearEquiv.isUnit_det' F).ne_zero
      by_cases hF : 0 < LinearMap.det F.toLinearMap
      · exact mul_pos (inv_pos.2 hF)
          ((_root_.Orientation.map_eq_iff_det_pos w₀ A' hc).1 (hmap.trans (if_pos hF)))
      · replace hmap := hmap.trans (if_neg hF)
        exact mul_pos_of_neg_of_neg (inv_lt_zero.2 (lt_of_le_of_ne (not_lt.1 hF) hFne))
          ((_root_.Orientation.map_eq_neg_iff_det_neg w₀ A' hc).1 hmap)

/-! ### The embedding and the edge -/

/-- A contractible surface has an embedding of the plane, framed or oriented, whose image is its
interior. -/
theorem exists_hom_plane_range_eq_interior (U : Surface.{u} s) [ContractibleSpace U] :
    ∃ f : Surface.plane.{u} s ⟶ U,
      range (Hom.toContinuousMap f) = U.corners.interior U := by
  let O : TopologicalSpace.Opens U :=
    ⟨U.corners.interior U, U.corners.isOpen_interior (n := ∞) (by simp)⟩
  obtain ⟨ψ⟩ := nonempty_homeomorph_complex_interior U
  obtain ⟨f, hf⟩ := exists_hom_plane_surjective (U.restrict O)
    (_root_.Surface.isOfType_complex.of_homeomorph ψ)
  refine ⟨f ≫ U.ofRestrict O, ?_⟩
  ext x
  constructor
  · rintro ⟨p, hp⟩
    rw [← hp]
    rw [Hom.toContinuousMap_comp, ContinuousMap.comp_apply]
    refine Set.mem_of_eq_of_mem (toContinuousMap_ofRestrict U O _) ?_
    exact (Hom.toContinuousMap f p).2
  · intro hx
    obtain ⟨p, hp⟩ := hf ⟨x, hx⟩
    refine ⟨p, ?_⟩
    rw [Hom.toContinuousMap_comp, ContinuousMap.comp_apply]
    exact (toContinuousMap_ofRestrict U O _).trans (congrArg Subtype.val hp)

/-- A contractible surface receives an edge from the plane over the identity of `⟨1⟩`. -/
theorem exists_edge_plane (U : Surface.{u} s) [ContractibleSpace U] :
    ∃ e : SSet.Edge (Mfld2Op.pt (Surface.plane.{u} s)) (Mfld2Op.pt U),
      SSet.yonedaEquiv.symm e.edge ≫ (Mfld2Op.{u} s).2 =
        SSet.const (Mfld2Op.pt U) ≫ (Mfld2Op.{u} s).2 :=
  let ⟨f, _⟩ := exists_hom_plane_range_eq_interior U
  let ⟨e, _, he⟩ := Mfld2Op.exists_edge_over_singleHom f
  ⟨e, he⟩

end Surface

end FactorizationHomology

end
