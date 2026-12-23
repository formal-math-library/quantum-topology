/-
Handles of index one whose belt is null-homotopic.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Components
import Canon.Lemmas.Surface.DiscClassification

/-!
# Null belts

When the belt of a handle of index one is null-homotopic a foot lies on a sphere, and conversely
when the other foot lies off that sphere.  An ascending class links only spheres to spheres, and a
sphere without feet of the handle is linked to a sphere.

## Main definitions

* `BordismPresentation.Handle.footTop`: the top over the component of a foot.

## Main results

* `BordismPresentation.Handle.IsHandlePieces.exists_isOfType_zero`: a null belt has a sphere.
* `BordismPresentation.Handle.IsHandlePieces.nullhomotopic_belt`: a sphere makes the belt null.
* `BordismPresentation.Surgery.Linked.isOfType_zero`: sources of spheres.
* `BordismPresentation.Handle.IsHandlePieces.isOfType_zero_of_linked`: spheres without feet.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology CategoryTheory BordismB
open BordismPresentation.Generation BordismPresentation.Handle BordismPresentation.Surgery

noncomputable section

namespace BordismPresentation

variable {L M : ClosedOrientedManifold 2}

/-- The loops of a sphere component are null. -/
theorem homotopic_refl_of_isOfType_zero {x : L.carrier}
    (hx : Surface.IsOfType (connectedComponent x) 0 0 0) (γ : Path x x) :
    γ.Homotopic (Path.refl x) := by
  obtain ⟨e⟩ :=
    Goldman.nonempty_fundamentalGroup_mulOpposite_mulEquiv hx ⟨x, mem_connectedComponent⟩
  have : Subsingleton (SurfaceGroup 0) := by
    refine (PresentedGroup.mk_surjective _).subsingleton
  have := (MulOpposite.opEquiv.trans e.toEquiv).subsingleton
  have hγ : ∀ t, γ t ∈ connectedComponent x := fun t =>
    (isPreconnected_range γ.continuous).subset_connectedComponent ⟨0, γ.source⟩ ⟨t, rfl⟩
  let γ' : Path (⟨x, mem_connectedComponent⟩ : connectedComponent x)
      ⟨x, mem_connectedComponent⟩ :=
    ⟨⟨fun t => ⟨γ t, hγ t⟩, γ.continuous.subtype_mk _⟩, Subtype.ext γ.source,
      Subtype.ext γ.target⟩
  have h : γ'.Homotopic (Path.refl _) := Path.Homotopic.Quotient.eq.1
    (Subsingleton.elim (α := FundamentalGroup (connectedComponent x) ⟨x, mem_connectedComponent⟩)
      (Path.Homotopic.Quotient.mk γ') (Path.Homotopic.Quotient.mk (Path.refl _)))
  exact h.map ⟨Subtype.val, continuous_subtype_val⟩

/-- A closed surface has a plane around each point. -/
theorem exists_plane_at (c : L.carrier) :
    ∃ P : EuclideanSpace ℝ (Fin 2) → L.carrier, IsOpenEmbedding P ∧ P 0 = c := by
  let φ := chartAt (EuclideanSpace ℝ (Fin 2)) c
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 φ.open_target _ (φ.map_source (mem_chart_source _ c))
  let u := OpenPartialHomeomorph.univBall (φ c) r
  have hu : u.source = univ := OpenPartialHomeomorph.univBall_source (φ c) r
  have hsub : ∀ v, u v ∈ φ.target := fun v =>
    hb ((OpenPartialHomeomorph.univBall_target (φ c) hr) ▸ u.map_source (hu ▸ mem_univ v))
  refine ⟨φ.symm ∘ u, ?_, ?_⟩
  · have h : (u.trans φ.symm).source = univ := by
      refine eq_univ_of_forall fun v => ?_
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨hu ▸ mem_univ v, hsub v⟩
    exact (u.trans φ.symm).isOpenEmbedding h
  · show φ.symm (u 0) = c
    rw [OpenPartialHomeomorph.univBall_apply_zero]
    exact φ.left_inv (mem_chart_source _ c)

/-- A null-homotopic embedded circle bounds the disc of a plane. -/
theorem exists_plane_of_nullhomotopic {γ : C(Circle, L.carrier)} (hγ : IsEmbedding γ)
    (hn : γ.Nullhomotopic) :
    ∃ P : EuclideanSpace ℝ (Fin 2) → L.carrier, IsOpenEmbedding P ∧ range γ = P '' sphere 0 1 := by
  obtain ⟨P, hP, hP0⟩ := exists_plane_at (γ 1)
  let r : C(Circle, EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun u => (discBoundary u : EuclideanSpace ℝ (Fin 2)),
      Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val⟩
  have hr : IsEmbedding r := (r.continuous.isClosedEmbedding fun u v h =>
    Subtype.ext (Complex.orthonormalBasisOneI.repr.injective h)).isEmbedding
  have hrr : range r = sphere 0 1 := by
    refine Subset.antisymm (range_subset_iff.2 fun u => mem_sphere_zero_iff_norm.2
      ((LinearIsometryEquiv.norm_map _ _).trans (Circle.norm_coe u))) fun v hv => ?_
    exact ⟨⟨Complex.orthonormalBasisOneI.repr.symm v, mem_sphere_zero_iff_norm.2
      ((LinearIsometryEquiv.norm_map _ _).trans (mem_sphere_zero_iff_norm.1 hv))⟩,
      Complex.orthonormalBasisOneI.repr.apply_symm_apply v⟩
  let γ₀ : C(Circle, L.carrier) := (⟨P, hP.continuous⟩ : C(_, _)).comp r
  have hγ₀ : γ₀.Nullhomotopic :=
    ((id_nullhomotopic (EuclideanSpace ℝ (Fin 2))).comp_left r).comp_right ⟨P, hP.continuous⟩
  obtain ⟨Q, -, -, -, hQ⟩ := isotopic_of_sameCircle hγ (hP.isEmbedding.comp hr)
    (sameCircle_of_nullhomotopic hn hγ₀ ((isPreconnected_range hP.continuous
      ).subset_connectedComponent ⟨0, hP0⟩ ⟨_, rfl⟩))
  refine ⟨(Q 1).symm ∘ P, (Q 1).symm.isOpenEmbedding.comp hP, ?_⟩
  rw [image_comp, ← hrr, ← range_comp P r, show range (P ∘ r) = Q 1 '' range γ from hQ.symm,
    ← image_comp]
  simp

namespace Handle

/-- The points of the outgoing surface over the component of a foot, off the closed feet. -/
def footTop (W : BordismB L M) (d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier)
    (e : L.carrier × I → W.carrier) (i : Bool) : Set M.carrier :=
  {w | ∃ z ∈ connectedComponent (d i 0), z ∉ feet d ∧ W.outEnd w = e (z, 1)}

end Handle

namespace Handle.IsHandlePieces

variable {W : BordismB L M} {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier}
  {e : L.carrier × I → W.carrier}
  {h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier}
  (H : IsHandlePieces W d e h) {b : C(Circle, M.carrier)}
include H

/-- Outside the radius one a point of the plane of a foot is off the closed feet. -/
theorem notMem_feet (i : Bool) {v : EuclideanSpace ℝ (Fin 2)} (hv : 1 < ‖v‖) :
    d i v ∉ feet d := fun hm => by
  obtain ⟨i', w, hw, he⟩ := mem_iUnion.1 hm
  obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (@H.disc.injective (i', w) (i, v) he)
  linarith [mem_closedBall_zero_iff.1 hw]

/-- The top of the component of a foot, off the closed feet, is preconnected. -/
theorem isPreconnected_footTop (i : Bool) : IsPreconnected (footTop W d e i) := by
  refine isPreconnected_of_forall_pair fun w hw w' hw' => ?_
  obtain ⟨T, hT, hTe, -⟩ := H.exists_topMap
  obtain ⟨a, ha, haf, he⟩ := hw
  obtain ⟨a', ha', ha'f, he'⟩ := hw'
  obtain ⟨γ⟩ := joined_of_mem_connectedComponent
    (connectedComponent_eq ha ▸ ha' : a' ∈ connectedComponent a)
  obtain ⟨q, hq, -⟩ := exists_path_avoid_feet H.disc γ haf ha'f
  refine ⟨range fun t => T ⟨q t, hq t⟩, ?_, ⟨0, injective_outEnd W ?_⟩,
    ⟨1, injective_outEnd W ?_⟩,
    isPreconnected_range (hT.continuous.comp (q.continuous.subtype_mk hq))⟩
  · rintro _ ⟨t, rfl⟩
    refine ⟨q t, ?_, hq t, hTe _⟩
    rw [connectedComponent_eq ha]
    exact (isPreconnected_range q.continuous).subset_connectedComponent ⟨0, q.source⟩ ⟨t, rfl⟩
  · rw [hTe, he]
    exact congrArg (fun z => e (z, 1)) q.source
  · rw [hTe, he']
    exact congrArg (fun z => e (z, 1)) q.target

/-- **The two sides of a null belt.**  Let the belt be the rim of the disc of a plane.  Then the
inside and the outside each hold the top of the component of a foot. -/
theorem exists_footTop_subset
    (hb : ∀ u, W.outEnd (b u) = h (⟨1 / 2, by norm_num, by norm_num⟩, discBoundary u))
    {P : EuclideanSpace ℝ (Fin 2) → M.carrier} (hP : IsOpenEmbedding P)
    (hbP : range b = P '' sphere 0 1) :
    (∃ i, footTop W d e i ⊆ P '' ball 0 1) ∧ ∃ i, footTop W d e i ⊆ (P '' closedBall 0 1)ᶜ := by
  obtain ⟨T, hT, hTe, hTr⟩ := H.exists_topMap
  set U := P '' ball 0 1
  set O := (P '' closedBall 0 1)ᶜ
  have hUo : IsOpen U := hP.isOpenMap _ isOpen_ball
  have hOo : IsOpen O :=
    ((isCompact_closedBall _ _).image hP.continuous).isClosed.isOpen_compl
  have hUO : Disjoint U O := disjoint_left.2 fun y hy hy' =>
    hy' (image_mono ball_subset_closedBall hy)
  have hcover : ∀ S : Set M.carrier, IsPreconnected S → Disjoint S (range b) → S ⊆ U ∨ S ⊆ O :=
    fun S hS hd => hS.subset_or_subset hUo hOo hUO fun y hy => by
      by_cases hy' : y ∈ P '' closedBall 0 1
      · obtain ⟨v, hv, rfl⟩ := hy'
        refine .inl ⟨v, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hv).lt_of_ne fun he => ?_),
          rfl⟩
        exact disjoint_left.1 hd hy (hbP ▸ ⟨v, mem_sphere_zero_iff_norm.2 he, rfl⟩)
      · exact .inr hy'
  have hTb : ∀ a, T a ∉ range b := fun a ⟨u, hu⟩ => by
    have hm : T a ∈ range T := mem_range_self a
    rw [hTr, ← hu] at hm
    exact hm ⟨_, (hb u).symm⟩
  have hA : ∀ i, IsPreconnected (footTop W d e i) := fun i => H.isPreconnected_footTop i
  have hAb : ∀ i, Disjoint (footTop W d e i) (range b) := fun i => disjoint_left.2 fun w hw => by
    obtain ⟨z, -, hz, he⟩ := hw
    rw [show w = T ⟨z, hz⟩ from injective_outEnd W (he.trans (hTe ⟨z, hz⟩).symm)]
    exact hTb _
  obtain ⟨τ, hτ, hband, hmid⟩ := H.exists_openTube
  have hnear : b 1 ∈ interior (W.outEnd ⁻¹' range h) := by
    obtain ⟨-, ⟨⟨θ, s⟩, ⟨-, hs⟩, rfl⟩, hbe⟩ : W.outEnd (b 1) ∈
        W.outEnd '' (τ '' (univ ×ˢ {0})) :=
      hmid ▸ ⟨_, ⟨rfl, (LinearIsometryEquiv.norm_map _ _).trans (Circle.norm_coe 1)⟩,
        (hb 1).symm⟩
    refine interior_maximal ?_ (hτ.isOpenMap _ (isOpen_univ.prod (isOpen_Ioo (a := (-1 : ℝ))
      (b := 1)))) ⟨(θ, s), ⟨trivial, by rw [mem_singleton_iff.1 hs]; norm_num⟩,
        injective_outEnd W hbe⟩
    exact hband ▸ image_mono (prod_mono_right Ioo_subset_Icc_self)
  obtain ⟨v, hv, hvb⟩ : b 1 ∈ P '' sphere 0 1 := hbP ▸ mem_range_self 1
  -- each open side which the belt touches holds the top of a foot
  suffices key : ∀ S' : Set M.carrier, (∀ y ∈ S', y ∉ range b) → (∃ y ∈ interior
      (W.outEnd ⁻¹' range h), y ∈ S') → (S' = U ∨ S' = O) → ∃ i, footTop W d e i ⊆ S' by
    refine ⟨key U (fun y hy hm => ?_) ?_ (.inl rfl), key O (fun y hy hm => ?_) ?_ (.inr rfl)⟩
    · rw [hbP] at hm
      obtain ⟨v', hv', rfl⟩ := hm
      obtain ⟨w, hw, hw'⟩ := hy
      rw [hP.injective hw'] at hw
      linarith [mem_ball_zero_iff.1 hw, mem_sphere_zero_iff_norm.1 hv']
    · have hvc : v ∈ closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
        rw [closure_ball _ one_ne_zero]
        exact sphere_subset_closedBall hv
      obtain ⟨w, hw, hwU⟩ := mem_closure_iff.1 hvc _ (isOpen_interior.preimage hP.continuous)
        (show P v ∈ _ from hvb ▸ hnear)
      exact ⟨P w, hw, w, hwU, rfl⟩
    · rw [hbP] at hm
      exact hy (image_mono sphere_subset_closedBall hm)
    · have hlim : Filter.Tendsto (fun n : ℕ => P ((1 + 1 / ((n : ℝ) + 1)) • v)) Filter.atTop
          (𝓝 (P v)) := by
        have h1 : Filter.Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 1) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_add (1 : ℝ)
        simpa [Function.comp_def] using (hP.continuous.tendsto _).comp (h1.smul_const v)
      obtain ⟨n, hn⟩ := (hlim.eventually_mem (isOpen_interior.mem_nhds
        (show P v ∈ _ from hvb ▸ hnear))).exists
      refine ⟨_, hn, ?_⟩
      rintro ⟨w, hw, he⟩
      rw [hP.injective he] at hw
      have hw' := mem_closedBall_zero_iff.1 hw
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rw [norm_smul, mem_sphere_zero_iff_norm.1 hv, mul_one,
        Real.norm_of_nonneg (by linarith)] at hw'
      linarith
  rintro S' hS'b ⟨y, hy, hyS'⟩ hS'
  obtain ⟨q, hq⟩ := interior_subset hy
  have hqn := (H.mem_range_outEnd_iff q).1 ⟨y, hq.symm⟩
  have hq2 : (q.1 : ℝ) ≠ 1 / 2 := fun he => hS'b y hyS' <| by
    refine ⟨⟨Complex.orthonormalBasisOneI.repr.symm (q.2 : EuclideanSpace ℝ (Fin 2)),
      mem_sphere_zero_iff_norm.2 ((LinearIsometryEquiv.norm_map _ _).trans hqn)⟩,
      injective_outEnd W ((hb _).trans (.trans ?_ hq))⟩
    exact congrArg h (Prod.ext (Subtype.ext he.symm)
      (Subtype.ext (Complex.orthonormalBasisOneI.repr.apply_symm_apply _)))
  obtain ⟨j, hj⟩ : ∃ j, ∀ s ∈ uIcc q.1 (endPoint j), (s : ℝ) ≠ 1 / 2 := by
    rcases lt_or_gt_of_ne hq2 with hlt | hgt
    · exact ⟨false, fun s hs => ne_of_lt (lt_of_le_of_lt
        (Subtype.coe_le_coe.2 (by simpa [endPoint, uIcc_of_ge] using hs : s ≤ q.1)) hlt)⟩
    · exact ⟨true, fun s hs => ne_of_gt (lt_of_lt_of_le hgt
        (Subtype.coe_le_coe.2 (uIcc_of_le (show q.1 ≤ endPoint true from q.1.2.2) ▸ hs).1))⟩
  obtain ⟨v', S, hv', hS, hyS, hvS, hSb⟩ := H.exists_rim_preconnected hq.symm j
  have hd : Disjoint S (range b) := disjoint_left.2 fun z hz ⟨u, hu⟩ => by
    subst hu
    rcases hSb _ hz with ⟨s, hs, he⟩ | ⟨w, -, he⟩
    · exact hj s hs (congrArg (fun p => (p.1 : ℝ)) (H.injective ((hb u).symm.trans he))).symm
    · obtain ⟨k, hk, -⟩ := H.exists_foot (he.symm.trans (hb u))
      have hk' := congrArg Subtype.val hk
      cases k <;> simp [endPoint] at hk'
  refine ⟨j, ?_⟩
  have hm : T ⟨d j v', H.notMem_feet j hv'⟩ ∈ footTop W d e j :=
    ⟨_, (isPreconnected_range (H.disc.isLocalDiffeomorph j).contMDiff.continuous
      ).subset_connectedComponent ⟨0, rfl⟩ ⟨v', rfl⟩, H.notMem_feet j hv', hTe _⟩
  have hTS : T ⟨d j v', H.notMem_feet j hv'⟩ ∈ S := hvS _ (hTe _)
  rcases hS' with rfl | rfl
  · have hSU : S ⊆ U := (hcover S hS hd).resolve_right fun hO =>
      disjoint_left.1 hUO hyS' (hO hyS)
    exact (hcover _ (hA j) (hAb j)).resolve_right fun hO =>
      disjoint_left.1 hUO (hSU hTS) (hO hm)
  · have hSO : S ⊆ O := (hcover S hS hd).resolve_left fun hU =>
      disjoint_left.1 hUO (hU hyS) hyS'
    exact (hcover _ (hA j) (hAb j)).resolve_left fun hU =>
      disjoint_left.1 hUO (hU hm) (hSO hTS)

/-- **A null belt has a sphere at a foot.** -/
theorem exists_isOfType_zero
    (hb : ∀ u, W.outEnd (b u) = h (⟨1 / 2, by norm_num, by norm_num⟩, discBoundary u))
    (hn : b.Nullhomotopic) :
    ∃ i, Surface.IsOfType (connectedComponent (d i 0)) 0 0 0 := by
  have hLp : LocallyPathConnectedSpace L.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) L.carrier
  obtain ⟨P, hP, hbP⟩ := exists_plane_of_nullhomotopic (isEmbedding_of_belt H hb) hn
  obtain ⟨T, hT, hTe, -⟩ := H.exists_topMap
  obtain ⟨⟨i, hiU⟩, -⟩ := H.exists_footTop_subset hb hP hbP
  refine ⟨i, ?_⟩
  obtain ⟨x, hx, hxf⟩ := exists_notMem_feet H.disc (d i 0)
  rw [connectedComponent_eq hx]
  refine isOfType_zero_of_loops fun γ => ?_
  obtain ⟨q, hq, hγq⟩ := exists_path_avoid_feet H.disc γ hxf hxf
  refine hγq.trans ?_
  have hqc : ∀ t, q t ∈ connectedComponent x := fun t =>
    (isPreconnected_range q.continuous).subset_connectedComponent ⟨0, q.source⟩ ⟨t, rfl⟩
  have hqU : ∀ t, T ⟨q t, hq t⟩ ∈ range P := fun t =>
    image_subset_range _ _ (hiU ⟨q t, connectedComponent_eq hx ▸ hqc t, hq t, hTe _⟩)
  choose p hp using hqU
  have hpc : Continuous p := hP.isInducing.continuous_iff.2
    ((hT.continuous.comp (q.continuous.subtype_mk hq)).congr fun t => (hp t).symm)
  let γP : Path (p 0) (p 0) := ⟨⟨p, hpc⟩, rfl, hP.injective <| by
    rw [hp, hp]
    exact congrArg T (Subtype.ext (q.target.trans q.source.symm))⟩
  obtain ⟨r, hr, -⟩ := (IsAscending.of_isOneHandle H.isOneHandle).exists_retraction x
  have hpcc : pathComponent x = connectedComponent x := pathComponent_eq_connectedComponent x
  let G : C(I × I, L.carrier) := ⟨fun st => r (e (q st.2, st.1)), r.continuous.comp
    (H.cylinder.continuous.comp ((q.continuous.comp continuous_snd).prodMk continuous_fst))⟩
  let R : C(EuclideanSpace ℝ (Fin 2), L.carrier) := r.comp (W.outEnd.comp ⟨P, hP.continuous⟩)
  have htopG : ∀ t, R (p t) = G (1, t) := fun t => congrArg r (show W.outEnd (P (p t)) = _ by
    rw [hp]; exact hTe _)
  have hbot : ∀ t, q t = G (0, t) := fun t => by
    show q t = r (e (q t, 0))
    rw [H.cylinder.apply_zero]
    exact (hr _ (hpcc ▸ hqc t)).symm
  let side : Path x (R (p 0)) :=
    ⟨⟨fun s => G (s, 0), G.continuous.comp (Continuous.prodMk_left 0)⟩,
      (hbot 0).symm.trans q.source, (htopG 0).symm⟩
  have hsq := homotopic_of_square G ((hbot 0).symm.trans q.source)
    ((hbot 1).symm.trans q.target) q side ((γP.map R.continuous)) hbot (fun _ => rfl)
    (fun s => by
      show r (e (q 0, s)) = r (e (q 1, s))
      rw [q.source, q.target])
    htopG
  refine hsq.trans (Path.Homotopic.Quotient.eq.1 ?_)
  have h0 : Path.Homotopic.Quotient.mk (γP.map R.continuous) =
      Path.Homotopic.Quotient.mk (Path.refl _) := Path.Homotopic.Quotient.eq.2
    (((SimplyConnectedSpace.paths_homotopic γP (Path.refl _)).map R))
  simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, h0]

/-- A sphere at a foot makes the belt null, when the feet lie in two components. -/
theorem nullhomotopic_belt
    (hb : ∀ u, W.outEnd (b u) = h (⟨1 / 2, by norm_num, by norm_num⟩, discBoundary u)) {i : Bool}
    (hsph : Surface.IsOfType (connectedComponent (d i 0)) 0 0 0)
    (hne : d (!i) 0 ∉ connectedComponent (d i 0)) : b.Nullhomotopic := by
  classical
  obtain ⟨T, hT, hTe, -⟩ := H.exists_topMap
  have hdc : Continuous (d i) := (H.disc.isLocalDiffeomorph i).contMDiff.continuous
  have hde : IsOpenEmbedding (d i) := .of_continuous_injective_isOpenMap hdc
    (fun v w hvw => (Prod.ext_iff.1 (@H.disc.injective (i, v) (i, w) hvw)).2)
    (H.disc.isLocalDiffeomorph i).isOpenMap
  have hdi : ∀ v, d i v ∈ connectedComponent (d i 0) := fun v =>
    (isPreconnected_range hdc).subset_connectedComponent ⟨0, rfl⟩ ⟨v, rfl⟩
  let S := connectedComponent (d i 0)
  let c : S := ⟨d i 0, mem_connectedComponent⟩
  obtain ⟨Φ⟩ : Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    obtain ⟨D, P, -, -, -, hP, ⟨Φ⟩⟩ := hsph
    have : ((⋃ j, D j '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∪
        (P : Set (Surface.standard 0)))ᶜ = univ := by
      simp [Finset.card_eq_zero.1 hP]
    exact ⟨Φ.trans ((Homeomorph.setCongr this).trans
      ((Homeomorph.Set.univ _).trans (Homeomorph.setCongr Surface.standard_zero_eq_sphere)))⟩
  obtain ⟨sg⟩ := Surface.nonempty_homeomorph_compl_singleton_sphere (Φ c)
  have hσ : ({c}ᶜ : Set S) = Φ ⁻¹' {Φ c}ᶜ := by
    ext y; simp
  let κ : ({c}ᶜ : Set S) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    ((Homeomorph.setCongr hσ).trans (Φ.subtype fun y => Iff.rfl)).trans sg
  -- the push off the closed foot
  let push : ({c}ᶜ : Set S) → L.carrier := fun y =>
    if hy : (y : L.carrier) ∈ d i '' closedBall 0 2 then
      d i ((2 / ‖hy.choose‖) • hy.choose) else y
  have hpush_in : ∀ (y : ({c}ᶜ : Set S)) v, v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 →
      d i v = y → push y = d i ((2 / ‖v‖) • v) := fun y v hv hvy => by
    have hy : (y : L.carrier) ∈ d i '' closedBall 0 2 := ⟨v, hv, hvy⟩
    simp only [push, dif_pos hy]
    rw [hde.injective (hy.choose_spec.2.trans hvy.symm)]
  have hne0 : ∀ (y : ({c}ᶜ : Set S)) v, d i v = y → v ≠ 0 := fun y v hvy h0 =>
    y.2 (Subtype.ext (by rw [← hvy, h0]))
  have hpush_out : ∀ y : ({c}ᶜ : Set S), (y : L.carrier) ∉ d i '' ball 0 2 → push y = y := by
    intro y hy
    by_cases hy' : (y : L.carrier) ∈ d i '' closedBall 0 2
    · obtain ⟨v, hv, hvy⟩ := hy'
      have hv2 : ‖v‖ = 2 := le_antisymm (mem_closedBall_zero_iff.1 hv)
        (not_lt.1 fun hlt => hy ⟨v, mem_ball_zero_iff.2 hlt, hvy⟩)
      rw [hpush_in y v hv hvy, hv2, div_self two_ne_zero, one_smul, hvy]
    · exact dif_neg hy'
  have hpc : Continuous push := by
    let s₁ : Set ({c}ᶜ : Set S) := {y | (y : L.carrier) ∈ d i '' closedBall 0 2}
    let s₂ : Set ({c}ᶜ : Set S) := {y | (y : L.carrier) ∉ d i '' ball 0 2}
    have hcont : Continuous fun y : ({c}ᶜ : Set S) => (y : L.carrier) :=
      continuous_subtype_val.comp continuous_subtype_val
    have h₁ : IsClosed s₁ :=
      ((isCompact_closedBall _ _).image hdc).isClosed.preimage hcont
    have h₂ : IsClosed s₂ := ((hde.isOpenMap _ isOpen_ball).isClosed_compl).preimage hcont
    have hu : s₁ ∪ s₂ = univ := eq_univ_of_forall fun y => by
      by_cases hy : (y : L.carrier) ∈ d i '' ball 0 2
      · exact .inl (image_mono ball_subset_closedBall hy)
      · exact .inr hy
    refine continuousOn_univ.1 (hu ▸ ContinuousOn.union_of_isClosed ?_ ?_ h₁ h₂)
    · rw [continuousOn_iff_continuous_domRestrict]
      let v : s₁ → EuclideanSpace ℝ (Fin 2) := fun y => y.2.choose
      have hvy : ∀ y, d i (v y) = (y.1 : L.carrier) := fun y => y.2.choose_spec.2
      have hv : Continuous v := hde.isInducing.continuous_iff.2
        ((hcont.comp continuous_subtype_val).congr fun y => (hvy y).symm)
      refine (hdc.comp (((continuous_const (y := (2 : ℝ))).div hv.norm fun y =>
        norm_ne_zero_iff.2 (hne0 _ _ (hvy y))).smul hv)).congr fun y => ?_
      exact (hpush_in y.1 (v y) y.2.choose_spec.1 (hvy y)).symm
    · exact hcont.continuousOn.congr fun y hy => hpush_out y hy
  have hoff : ∀ y, push y ∉ feet d := fun y => by
    by_cases hy : (y : L.carrier) ∈ d i '' closedBall 0 2
    · obtain ⟨v, hv, hvy⟩ := hy
      rw [hpush_in y v hv hvy]
      refine H.notMem_feet i ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _
        (norm_ne_zero_iff.2 (hne0 y v hvy))]
      norm_num
    · rw [hpush_out y fun h' => hy (image_mono ball_subset_closedBall h')]
      intro hm
      obtain ⟨j, w, hw, he⟩ := mem_iUnion.1 hm
      by_cases hji : j = i
      · subst hji
        exact hy ⟨w, closedBall_subset_closedBall one_le_two hw, he⟩
      · obtain rfl : j = !i := by cases i <;> cases j <;> simp_all
        refine hne ?_
        show d (!i) 0 ∈ connectedComponent (d i 0)
        rw [connectedComponent_eq (show (y : L.carrier) ∈ connectedComponent (d i 0) from y.1.2),
          ← he]
        exact (isPreconnected_range (H.disc.isLocalDiffeomorph (!i)).contMDiff.continuous
          ).subset_connectedComponent ⟨w, rfl⟩ ⟨0, rfl⟩
  let R : C(EuclideanSpace ℝ (Fin 2), M.carrier) := ⟨fun v => T ⟨push (κ.symm v), hoff _⟩,
    hT.continuous.comp ((hpc.comp κ.symm.continuous).subtype_mk _)⟩
  have hrim : Continuous fun u : Circle => (2 : ℝ) • (discBoundary u : EuclideanSpace ℝ (Fin 2)) :=
    (continuous_const (y := (2 : ℝ))).smul
      (Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val)
  have hr2 : ∀ u, ‖(2 : ℝ) • (discBoundary u : EuclideanSpace ℝ (Fin 2))‖ = 2 := fun u => by
    rw [norm_smul, show ‖(discBoundary u : EuclideanSpace ℝ (Fin 2))‖ = 1 from
      (LinearIsometryEquiv.norm_map _ _).trans (Circle.norm_coe u)]
    norm_num
  let c₂ : C(Circle, ({c}ᶜ : Set S)) :=
    ⟨fun u => ⟨⟨d i ((2 : ℝ) • (discBoundary u : EuclideanSpace ℝ (Fin 2))), hdi _⟩, fun he => by
      have h0 := congrArg norm (hde.injective (congrArg Subtype.val he))
      rw [hr2, norm_zero] at h0
      norm_num at h0⟩, ((hdc.comp hrim).subtype_mk _).subtype_mk _⟩
  obtain ⟨z, hz⟩ := (id_nullhomotopic (EuclideanSpace ℝ (Fin 2))).comp_left
    ((κ : C(_, _)).comp c₂)
  obtain ⟨m, hm⟩ : (R.comp ((κ : C(_, _)).comp c₂)).Nullhomotopic :=
    (ContinuousMap.Nullhomotopic.comp_right ⟨z, by simpa using hz⟩ R)
  have hc : ∀ u, W.outEnd (R.comp ((κ : C(_, _)).comp c₂) u) =
      e (d i ((2 : ℝ) • (discBoundary u : EuclideanSpace ℝ (Fin 2))), 1) := fun u => by
    show W.outEnd (T ⟨push (κ.symm (κ (c₂ u))), _⟩) = _
    rw [hTe]
    simp only [Homeomorph.symm_apply_apply]
    rw [hpush_in (c₂ u) _ (mem_closedBall_zero_iff.2 (hr2 u).le) rfl, hr2, div_self two_ne_zero,
      one_smul]
  rcases H.sameCircle_of_radius hb i one_le_two hc with h' | h'
  · exact ⟨m, h'.symm.trans hm⟩
  · refine ⟨m, ?_⟩
    have h'' := h'.symm.trans hm
    rw [← comp_inv_comp_inv b]
    exact h''.comp (ContinuousMap.Homotopic.refl (Homeomorph.inv Circle : C(Circle, Circle)))

/-- A sphere component without feet is linked to a sphere. -/
theorem isOfType_zero_of_linked {x : L ⟶ M} (hx : x = Hom.mk W) {z : L.carrier} {w : M.carrier}
    (hz : ∀ i, d i 0 ∉ connectedComponent z) (hzw : Linked x z w)
    (hsph : Surface.IsOfType (connectedComponent z) 0 0 0) :
    Surface.IsOfType (connectedComponent w) 0 0 0 := by
  have : LocallyConnectedSpace L.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) L.carrier
  obtain ⟨T, hT, hTe, -⟩ := H.exists_topMap
  have hoff : ∀ y ∈ connectedComponent z, y ∉ feet d := fun y hy hm => by
    obtain ⟨i, v, -, rfl⟩ := mem_iUnion.1 hm
    exact hz i (connectedComponent_eq hy ▸ (isPreconnected_range
      (H.disc.isLocalDiffeomorph i).contMDiff.continuous).subset_connectedComponent
        ⟨v, rfl⟩ ⟨0, rfl⟩)
  let j : connectedComponent z → M.carrier := fun y => T ⟨y, hoff y y.2⟩
  have hopen : IsOpenEmbedding (fun y : connectedComponent z =>
      (⟨y, hoff y y.2⟩ : ((feet d)ᶜ : Set L.carrier))) :=
    IsOpenEmbedding.of_comp _ (H.isCompact_feet.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal)
      isOpen_connectedComponent.isOpenEmbedding_subtypeVal
  have hj : IsOpenEmbedding j := hT.comp hopen
  have : CompactSpace (connectedComponent z) :=
    isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : PreconnectedSpace (connectedComponent z) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponent
  let z' : connectedComponent z := ⟨z, mem_connectedComponent⟩
  have hr : range j = connectedComponent (j z') :=
    Subset.antisymm ((isPreconnected_range hj.continuous).subset_connectedComponent ⟨z', rfl⟩)
      (IsClopen.connectedComponent_subset
        ⟨(isCompact_range hj.continuous).isClosed, hj.isOpen_range⟩ ⟨z', rfl⟩)
  have hl : Linked x z (j z') := by
    refine ⟨W, hx, ?_⟩
    rw [show W.outEnd (j z') = e (z, 1) from hTe _,
      connectedComponent_eq (H.cylinder.inEnd_mem_connectedComponent (z, 1))]
    exact mem_connectedComponent
  have hsep : Separated x := fun W' e' => by
    obtain ⟨U, hU⟩ := H.exists_componentMap
    obtain ⟨ψ, -, hout⟩ :=
      BordismB.Equiv.exists_homeomorph (Hom.mk_eq_mk_iff.1 (e'.symm.trans hx))
    exact ⟨U.comp ⟨ψ, ψ.continuous⟩, fun w => (congrArg U (hout w)).trans (hU w)⟩
  rw [connectedComponent_eq (hzw.mem hsep hl), ← hr]
  exact hsph.of_homeomorph hj.isEmbedding.toHomeomorph

end Handle.IsHandlePieces

/-- **An ascending class links only spheres to a sphere.** -/
theorem Surgery.Linked.isOfType_zero {x : L ⟶ M} (hasc : ∀ W, x = Hom.mk W → Handle.IsAscending W)
    (hsep : Separated x) {z : L.carrier} {w : M.carrier} (hzw : Linked x z w)
    (hsph : Surface.IsOfType (connectedComponent w) 0 0 0) :
    Surface.IsOfType (connectedComponent z) 0 0 0 := by
  obtain ⟨W, hx, -⟩ := id hzw
  refine isOfType_zero_of_loops fun γ => ?_
  obtain ⟨y, p, hp⟩ := (hasc W hx).exists_lift z
  have hy : y ∈ connectedComponent w := hzw.mem hsep ⟨W, hx,
    (isPreconnected_range p.continuous).subset_connectedComponent ⟨1, p.target⟩ ⟨0, p.source⟩⟩
  obtain ⟨δ, hδ⟩ := hp γ
  have hδ0 : δ.Homotopic (Path.refl y) :=
    homotopic_refl_of_isOfType_zero (connectedComponent_eq hy ▸ hsph) δ
  have h1 : (γ.map W.inEnd.continuous).Homotopic (Path.refl _) := by
    refine hδ.trans (Path.Homotopic.Quotient.eq.1 ?_)
    have h0 : Path.Homotopic.Quotient.mk (δ.map W.outEnd.continuous) =
        Path.Homotopic.Quotient.mk (Path.refl (W.outEnd y)) :=
      Path.Homotopic.Quotient.eq.2 (hδ0.map W.outEnd)
    simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, h0]
  have : LocallyPathConnectedSpace L.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) L.carrier
  obtain ⟨r, hr, -⟩ := (hasc W hx).exists_retraction z
  have hγ : ∀ t, γ t ∈ pathComponent z := fun t => by
    rw [pathComponent_eq_connectedComponent]
    exact (isPreconnected_range γ.continuous).subset_connectedComponent ⟨0, γ.source⟩ ⟨t, rfl⟩
  have e : z = r (W.inEnd z) := (hr z (mem_pathComponent_self z)).symm
  have h2 := (h1.map r).pathCast e e
  rwa [show ((γ.map W.inEnd.continuous).map r.continuous).cast e e = γ from
      Path.ext (funext fun t => hr _ (hγ t)),
    show ((Path.refl (W.inEnd z)).map r.continuous).cast e e = Path.refl z from
      Path.ext (funext fun t => e.symm)] at h2

end BordismPresentation
