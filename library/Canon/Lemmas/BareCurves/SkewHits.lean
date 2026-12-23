/-
The hits of a surface with a four-chain that leaves the threefold in another direction.
-/
import Canon.Lemmas.BareCurves.ChainHits
import Canon.Lemmas.BareCurves.EdgeDirections
import Canon.Lemmas.BareCurves.HitNumber

/-!
# Hits of a curve that is not tangent to the direction of the chain

A four-chain leaves the threefold in the directions `N V` and `-N V`, and a holomorphic curve in the
directions `N τ` for the tangents `τ` of its boundary.  If `τ` and `V` are independent, there are no
hits near the threefold, and so the number of hits exists.

## Main results

* `BareCurves.IsWall.isApart`, `BareCurves.IsApart.isCompact_hitSet_of_subset`: the hits form a
  compact set.
* `BareCurves.ChainSystem.isApart`, `BareCurves.ChainSystem.hasHits`: the same for clean curves and
  systems of chains.
-/

open Filter Manifold Metric Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The union of the components with boundary is open and closed. -/
theorem isClopen_openPart {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] :
    IsClopen (openPart S) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  have h1 (P : Set S → Prop) : IsOpen {p : S | P (connectedComponent p)} :=
    isOpen_iff_mem_nhds.2 fun p hp => by
      filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := p))] with
        q hq using connectedComponent_eq hq ▸ hp
  exact ⟨⟨h1 fun K => ¬(K ∩ (𝓡∂ 2).boundary S).Nonempty⟩,
    h1 fun K => (K ∩ (𝓡∂ 2).boundary S).Nonempty⟩

section Wall

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {o : Manifold.Orientation (𝓡∂ 4) W} {K : Set S} {f : S → Room} {g : W → Room}
  {U : Opens R3} {j : U → Room} {N : U → R3 →L[ℝ] Room} {V : U → R3} {edge : U ⊕ U → W}

/-- The tangent vectors and the normal vectors of the threefold are independent. -/
theorem IsCore.eq_zero_of_eq (hj : IsCore j N) {m : U} {a b : R3}
    (h : (show R3 →L[ℝ] Room from mfderiv (𝓡 3) 𝓘(ℝ, Room) j m) a = N m b) : b = 0 := by
  have h1 := LinearMap.det_eq_zero_iff_ker_ne_bot.not.1 (hj.det_neg m).ne
  rw [not_not] at h1
  refine neg_eq_zero.1 (congrArg Prod.snd (LinearMap.ker_eq_bot'.1 h1 (a, -b) ?_))
  have h2 : halves ((show R3 →L[ℝ] Room from mfderiv (𝓡 3) 𝓘(ℝ, Room) j m) a + N m (-b)) = 0 := by
    rw [h, map_neg, add_neg_cancel, map_zero]
  exact h2

/-- The tangent vectors of the boundary of a chain are tangent to the threefold. -/
theorem IsWall.exists_mfderiv_eq {P : Set U} (hg : IsWall j N P V o edge g)
    (hj : ContMDiff (𝓡 3) 𝓘(ℝ, Room) ∞ j) (m : U ⊕ U) {v : EuclideanSpace ℝ (Fin 4)}
    (hv : v 0 = 0) : ∃ a : R3,
      (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Room from mfderiv (𝓡∂ 4) 𝓘(ℝ, Room) g (edge m)) v =
        (show R3 →L[ℝ] Room from mfderiv (𝓡 3) 𝓘(ℝ, Room) j (Sum.elim id id m)) a := by
  obtain ⟨he, -, hr, hinj, -⟩ := hg.isBoundary
  have hed := he.mdifferentiable one_ne_zero
  -- the boundary has all tangent vectors of the hyperplane
  let D : R3 →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv (𝓡 3) (𝓡∂ 4) edge m
  let Λ : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 4)).toLinearMap
  have h1 (x : R3) : D x ∈ LinearMap.ker Λ :=
    Manifold.mfderiv_apply_zero_eq_zero (hed m) BoundarylessManifold.isInteriorPoint
      (hr ▸ mem_range_self m : edge m ∈ (𝓡∂ 4).boundary W) x
  have h2 : Module.finrank ℝ R3 = Module.finrank ℝ (LinearMap.ker Λ) := by
    have h3 := Λ.finrank_range_add_finrank_ker
    have h4 : LinearMap.range Λ = ⊤ := LinearMap.range_eq_top.2 fun r =>
      ⟨EuclideanSpace.single 0 r, by simp [Λ]⟩
    rw [h4, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at h3
    rw [finrank_euclideanSpace_fin]
    omega
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h2
    (f := D.toLinearMap.codRestrict _ h1)).1 (fun x y hxy => hinj m (congrArg Subtype.val hxy))
      ⟨v, hv⟩
  have h3 : MDifferentiable (𝓡 3) (𝓡 3) (Sum.elim id id : U ⊕ U → U) :=
    (ContMDiff.sumElim (n := 1) contMDiff_id contMDiff_id).mdifferentiable one_ne_zero
  have h4 : g ∘ edge = j ∘ Sum.elim id id := funext hg.apply_edge
  have h5 := mfderiv_comp m (hg.contMDiff.mdifferentiable (by simp) (edge m)) (hed m)
  rw [h4, mfderiv_comp m (hj.mdifferentiable (by simp) _) (h3 m)] at h5
  refine ⟨(show R3 →L[ℝ] R3 from mfderiv (𝓡 3) (𝓡 3) (Sum.elim id id : U ⊕ U → U) m) x, ?_⟩
  rw [← show D x = v from congrArg Subtype.val hx]
  exact (DFunLike.congr_fun h5 x).symm

omit [BorderedRiemannSurface S] in
/-- **A surface and a chain that leave the threefold in independent directions** do not touch at
their boundaries. -/
theorem IsWall.isApart (hg : IsWall j N univ V o edge g) (hj : IsCore j N)
    (hint : ∀ p ∈ K ∩ (𝓡∂ 2).interior S, f p ∉ range j)
    (hbd : ∀ p ∈ K ∩ (𝓡∂ 2).boundary S, ∀ w, f p = g w → f p ∈ range j)
    (hhol : ∀ p ∈ K ∩ (𝓡∂ 2).boundary S, ∀ m, j m = f p → ∃ σ τ : R3,
      LinearIndependent ℝ ![τ, V m] ∧
      (show Room from mfderiv (𝓡∂ 2) 𝓘(ℝ, Room) f p (EuclideanSpace.single 0 (1 : ℝ))) =
        (show R3 →L[ℝ] Room from mfderiv (𝓡 3) 𝓘(ℝ, Room) j m) σ + N m τ) :
    IsApart j K f g := by
  have hr := hg.isBoundary.2.2.1
  have hedge (w : W) (hw : w ∈ (𝓡∂ 4).boundary W) : g w ∈ range j := by
    rw [← hr] at hw
    obtain ⟨m, rfl⟩ := hw
    exact ⟨_, (hg.apply_edge m).symm⟩
  refine ⟨hedge, fun p hp w hpw => ⟨fun hp' => ?_, fun hw => ?_⟩, fun p hp w hw hpw m hm y q _ _
    ⟨τ', hτ'⟩ => ?_⟩
  · rw [← hr]
    refine hg.mem_range w ?_
    rw [image_univ, ← hpw]
    exact hbd p ⟨hp, hp'⟩ w hpw
  · by_contra hp'
    exact hint p ⟨hp, ((𝓡∂ 2).compl_boundary (M := S)).subset hp'⟩ (hpw ▸ hedge w hw)
  · obtain ⟨σ, τ, hli, hτ⟩ := hhol p hp m hm
    rw [← hr] at hw
    obtain ⟨m', rfl⟩ := hw
    have hmm : Sum.elim id id m' = m :=
      hj.isEmbedding.injective ((hg.apply_edge m').symm.trans (hpw.symm.trans hm.symm))
    obtain ⟨(ν : EuclideanSpace ℝ (Fin 4)), hν, hν'⟩ := hg.exists_ray m' trivial
    have hν0 := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hν).2
    let G : EuclideanSpace ℝ (Fin 4) →L[ℝ] Room := mfderiv (𝓡∂ 4) 𝓘(ℝ, Room) g (edge m')
    let e₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
    obtain ⟨a, ha⟩ := hg.exists_mfderiv_eq hj.contMDiff m' (v := e₀ - (ν 0)⁻¹ • ν)
      (by simp [e₀, hν0.ne])
    obtain ⟨s, hs, hs'⟩ : ∃ s : ℝ, s ≠ 0 ∧ G ν = s • N m (V m) := by
      rcases m' with m' | m'
      · obtain rfl : m' = m := hmm
        exact ⟨-1, by norm_num, hν'.trans (neg_one_smul ℝ _).symm⟩
      · obtain rfl : m' = m := hmm
        exact ⟨1, one_ne_zero, hν'.trans (one_smul ℝ _).symm⟩
    have h1 : G e₀ = (ν 0)⁻¹ • s • N m (V m) +
        (show R3 →L[ℝ] Room from mfderiv (𝓡 3) 𝓘(ℝ, Room) j m) a := by
      subst hmm
      rw [← ha, ← hs', ← map_smul]
      exact (congrArg G (add_sub_cancel ((ν 0)⁻¹ • ν) e₀)).symm.trans (map_add G _ _)
    let T : R3 →L[ℝ] Room := mfderiv (𝓡 3) 𝓘(ℝ, Room) j m
    have h2 : T (τ' + q • a - y • σ) = N m (y • τ + (-(q * ((ν 0)⁻¹ * s))) • V m) := by
      have h3 : T τ' = y • (T σ + N m τ) - q • ((ν 0)⁻¹ • s • N m (V m) + T a) :=
        hτ'.trans (congrArg₂ (fun x z => y • x - q • z) hτ h1)
      rw [map_sub, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h3]
      module
    obtain ⟨h3, h4⟩ := LinearIndependent.pair_iff.1 hli _ _ (hj.eq_zero_of_eq h2)
    refine ⟨h3, (mul_eq_zero.1 (neg_eq_zero.1 h4)).resolve_right
      (mul_ne_zero (inv_ne_zero hν0.ne) hs)⟩

/-- If the surface and the chain do not touch at their boundaries, and the hits lie over a compact
set, they form a compact set. -/
theorem IsApart.isCompact_hitSet_of_subset [T2Space W] (h : IsApart j K f g) (hj : IsCore j N)
    (hK : IsOpen K) {A : Set S} (hA : IsCompact A) (hAK : A ⊆ K)
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Room) ∞ f) (hg : ContMDiff (𝓡∂ 4) 𝓘(ℝ, Room) ∞ g)
    (hfj : ∀ p ∈ K ∩ (𝓡∂ 2).boundary S, f p ∈ range j →
      ∀ᶠ q in 𝓝 p, q ∈ (𝓡∂ 2).boundary S → f q ∈ range j)
    {Y : Set W} (hY : IsCompact Y) (hgY : ∀ p ∈ K, ∀ w, f p = g w → w ∈ Y)
    (hout : hitSet K f g ⊆ A ×ˢ univ) : IsCompact (hitSet K f g) := by
  have hcl : IsClosed {r : S × W | f r.1 = g r.2} :=
    isClosed_eq (hf.continuous.comp continuous_fst) (hg.continuous.comp continuous_snd)
  have hT : IsCompact ((A ×ˢ Y) ∩ {r : S × W | f r.1 = g r.2}) := (hA.prod hY).inter_right hcl
  have hsub : hitSet K f g ⊆ (A ×ˢ Y) ∩ {r : S × W | f r.1 = g r.2} := fun r hr =>
    ⟨⟨(hout hr).1, hgY _ hr.1.1 _ hr.2.2⟩, hr.2.2⟩
  refine hT.of_isClosed_subset (isClosed_of_closure_subset fun r hr => ?_) hsub
  have h0 := closure_minimal hsub hT.isClosed hr
  have h0K := hAK h0.1.1
  have hb := h.mem_boundary r.1 h0K r.2 h0.2
  by_cases hr1 : r.1 ∈ (𝓡∂ 2).boundary S
  · obtain ⟨m, hm⟩ := h.edge_mem r.2 (hb.1 hr1)
    have htf : TendsC1 (𝓡∂ 2) 𝓘(ℝ, Room) (pure ()) (fun _ => f) f K := fun ξ _ =>
      ((hf.continuous_tangentMap (by simp)).tendsto ξ).comp tendsto_snd
    have htg : TendsC1 (𝓡∂ 4) 𝓘(ℝ, Room) (pure ()) (fun _ => g) g univ := fun ξ _ =>
      ((hg.continuous_tangentMap (by simp)).tendsto ξ).comp tendsto_snd
    have h1 := eventually_mem_boundary_of_isCorner hj hK (fun _ => hf.contMDiffOn)
      (fun _ => hg) htf htg h0K hr1 (hb.1 hr1) h0.2 (hm.trans h0.2.symm)
      (h.isCorner r.1 ⟨h0K, hr1⟩ r.2 (hb.1 hr1) h0.2)
      (tendsto_snd.eventually (hfj r.1 ⟨h0K, hr1⟩ ⟨m, hm.trans h0.2.symm⟩))
      (.of_forall fun q => h.edge_mem q.2)
    have h2 : ∀ᶠ q in 𝓝 r, f q.1 = g q.2 → q.1 ∈ (𝓡∂ 2).boundary S := by
      have h3 : Tendsto (fun q : S × W => ((), q)) (𝓝 r) (pure () ×ˢ 𝓝 r) :=
        (tendsto_pure.2 (.of_forall fun _ => rfl)).prodMk tendsto_id
      exact (h3.eventually h1).mono fun q hq hq' => (hq hq').1
    obtain ⟨q, hq, hq'⟩ := mem_closure_iff_nhds.1 hr _ h2
    exact ((𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hq'.1.2, hq hq'.2.2⟩).elim
  · exact ⟨⟨h0K, ((𝓡∂ 2).compl_boundary (M := S)).subset hr1⟩,
      ((𝓡∂ 4).compl_boundary (M := W)).subset (hb.not.1 hr1), h0.2⟩

end Wall

section System

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {F : Set ℂ} {ι : Type} {part : R3 → ι} {J : ℝ → EndoField E X}
  {i : thickening F → X} (C : ChainSystem part J i)
  (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) {t : ℝ} {u : BareMap (range i)}

namespace ChainSystem

include hi

/-- The differential of the threefold in six-space. -/
theorem mfderiv_core {k : ι} (m : C.piece k) :
    (show R3 →L[ℝ] Room from mfderiv (𝓡 3) 𝓘(ℝ, Room) (C.core k) m) =
      (show E →L[ℝ] Room from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Room) C.room (i ⟨m, C.piece_le k m.2⟩)).comp
        (show R3 →L[ℝ] E from mfderiv (𝓡 3) 𝓘(ℝ, E) i ⟨m, C.piece_le k m.2⟩) := by
  let m' : thickening F := ⟨m, C.piece_le k m.2⟩
  have hR := C.contMDiff_room.mdifferentiable (by simp)
  have hc : Continuous (Opens.inclusion (C.piece_le k)) :=
    continuous_subtype_val.subtype_mk fun q => C.piece_le k q.2
  have h1 : HasMFDerivAt (𝓡 3) (𝓡 3) (Opens.inclusion (C.piece_le k)) m
      (ContinuousLinearMap.id ℝ R3) := by
    refine ⟨hc.continuousAt, ?_⟩
    refine ((hasFDerivAt_id _).congr_of_eventuallyEq ?_).hasFDerivWithinAt
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓡 3) m] with y hy
    exact (extChartAt (𝓡 3) m).right_inv hy
  have h5 := mfderiv_comp (I' := 𝓡 3) (f := Opens.inclusion (C.piece_le k)) m
    ((hR _).comp m' (hi.contMDiff.mdifferentiable (by simp) m'))
    h1.mdifferentiableAt
  rw [h1.mfderiv, mfderiv_comp m' (hR _)
    (hi.contMDiff.mdifferentiable (by simp) m')] at h5
  exact h5

/-- The boundary of a curve is tangent to the threefold, and the curve is normal to it. -/
theorem exists_mfderiv_eq (hu' : IsEdgeHolomorphic (J t) u.toFun) {k : ι} {p : u.carrier}
    (hp : p ∈ (𝓡∂ 2).boundary u.carrier)
    {m : C.piece k} (hm : C.core k m = C.room (u.toFun p)) : ∃ τ : R3,
      (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i ⟨m, C.piece_le k m.2⟩ τ) =
        (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ))) ∧
      (show Room from mfderiv (𝓡∂ 2) 𝓘(ℝ, Room) (C.room ∘ u.toFun) p
        (EuclideanSpace.single 1 (1 : ℝ))) =
          (show R3 →L[ℝ] Room from mfderiv (𝓡 3) 𝓘(ℝ, Room) (C.core k) m) τ ∧
      (show Room from mfderiv (𝓡∂ 2) 𝓘(ℝ, Room) (C.room ∘ u.toFun) p
        (EuclideanSpace.single 0 (1 : ℝ))) =
          normalMap C.room (J t) i ⟨m, C.piece_le k m.2⟩ τ := by
  obtain ⟨n, γ, c, hγ, hc, -, -, hcd⟩ := exists_boundaryCurves hi hu'.1 u.mapsTo_boundary
  obtain ⟨⟨j, s⟩, ⟨-, rfl⟩, -⟩ := hγ.2 p hp
  have h1 : i ⟨m, C.piece_le k m.2⟩ = u.toFun (γ j s) := C.isOpenEmbedding_room.injective hm
  have h2 : c j s = ⟨m, C.piece_le k m.2⟩ := hi.isEmbedding.injective ((hc j s).trans h1.symm)
  let m' : thickening F := ⟨m, C.piece_le k m.2⟩
  let I : R3 →L[ℝ] E := mfderiv (𝓡 3) 𝓘(ℝ, E) i m'
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (γ j s)
  let R (x : X) : E →L[ℝ] Room := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Room) C.room x
  obtain ⟨τ, hτ⟩ : ∃ τ, I τ = D (EuclideanSpace.single 1 (1 : ℝ)) := by
    refine ⟨(BorderedRiemannSurface.boundarySpeed (γ j) univ s)⁻¹ •
      deriv (fun t => (c j t : R3)) s, ?_⟩
    rw [map_smul]
    have h3 := hcd j s
    rw [h2] at h3
    exact (congrArg _ h3).trans (inv_smul_smul₀ ((hγ.1 j).2 s).2.2.ne' _)
  have h3 : mfderiv (𝓡∂ 2) 𝓘(ℝ, Room) (C.room ∘ u.toFun) (γ j s) = (R (u.toFun (γ j s))).comp D :=
    mfderiv_comp _ (C.contMDiff_room.mdifferentiable (by simp) _)
      (hu'.1.mdifferentiable (by simp) _)
  refine ⟨τ, hτ, ?_, ?_⟩
  · rw [h3, C.mfderiv_core hi]
    exact (congrArg (R _) hτ.symm).trans (congrArg (fun y => R y (I τ)) h1.symm)
  · rw [h3]
    refine (congrArg (R _) (hu'.2 _ hp)).trans ?_
    let Q (y : X) : E →L[ℝ] Room := (R y).comp (show E →L[ℝ] E from J t y)
    exact (congrArg (Q _) hτ.symm).trans (congrArg (fun y => Q y (I τ)) h1.symm)

/-- **A curve that is not tangent to the direction of a chain** does not touch it at the boundary,
if its interior does not meet the threefold.  The curve is holomorphic at the boundary in other
parameters. -/
theorem isApart_of_notMem {v : BareMap (range i)} (hv : IsEdgeHolomorphic (J t) v.toFun)
    (Φ : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier) (hΦ : v.toFun ∘ Φ = u.toFun)
    (hu' : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) {η : R3} (hη : η ∈ ball 0 1)
    (h : C.IsSkew (t, η) u) (k : ι) {K : Set u.carrier}
    (hu : ∀ p ∈ K ∩ (𝓡∂ 2).interior u.carrier, u.toFun p ∉ range i) :
    IsApart (C.core k) K (C.room ∘ u.toFun) (C.toFun k (t, η)) := by
  have hr := C.isOpenEmbedding_room.injective
  refine (C.isWall k t η hη).isApart (C.isCore t k) (fun p hp hp' => ?_) (fun p hp w hw => ?_)
    fun p hp m hm => ?_
  · obtain ⟨m, hm⟩ := hp'
    exact hu p hp ⟨_, hr hm⟩
  · obtain ⟨m, hm⟩ := u.mapsTo_boundary hp.2
    rw [Function.comp_apply, ← hm]
    refine (room_mem_range_core hi.isEmbedding.injective).2 (not_not.1 fun h1 => ?_)
    exact C.notMem k t η hη w m h1 (hw.symm.trans (congrArg C.room hm.symm))
  · let m' : thickening F := ⟨m, C.piece_le k m.2⟩
    have hm' : i m' = u.toFun p := hr hm
    obtain ⟨τ, σ, μ, -, hμ, h1, h0⟩ := C.exists_edge hi hv Φ (hΦ ▸ hu') hp.2
      (hm'.trans (congrFun hΦ p).symm)
    rw [hΦ] at h1 h0
    let I : R3 →L[ℝ] E := mfderiv (𝓡 3) 𝓘(ℝ, E) i m'
    let R (x : X) : E →L[ℝ] Room := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Room) C.room x
    refine ⟨σ, μ • τ, ?_, ?_⟩
    · obtain ⟨m'', hm'', hli⟩ := h p hp.2
      obtain rfl : m'' = m' := hi.isEmbedding.injective (hm''.trans hm'.symm)
      have h2 : LinearIndependent ℝ ![τ, C.direction (t, η) m] := by
        refine LinearIndependent.of_comp I.toLinearMap ?_
        convert hli using 1
        ext l
        fin_cases l
        · exact h1.symm
        · rfl
      refine LinearIndependent.pair_iff.2 fun a b hab => ?_
      rw [smul_smul] at hab
      have h3 := LinearIndependent.pair_iff.1 h2 _ _ hab
      exact ⟨(mul_eq_zero.1 h3.1).resolve_right hμ, h3.2⟩
    · have h2 : mfderiv (𝓡∂ 2) 𝓘(ℝ, Room) (C.room ∘ u.toFun) p = (R (u.toFun p)).comp
          (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p) :=
        mfderiv_comp _ (C.contMDiff_room.mdifferentiable (by simp) _)
          ((hΦ ▸ hv.1.comp Φ.contMDiff).mdifferentiable (by simp) _)
      let Jm : E →L[ℝ] E := J t (i m')
      have h3 : R (i m') (I σ + μ • Jm (I τ)) = R (i m') (I σ) + R (i m') (Jm (I (μ • τ))) := by
        simp only [map_add, map_smul]
      refine (DFunLike.congr_fun h2 _).trans ((congrArg (R _) h0).trans ?_)
      exact (congrArg (fun x => R x (I σ + μ • Jm (I τ))) hm'.symm).trans
        (h3.trans (congrArg (· + _) (DFunLike.congr_fun (C.mfderiv_core hi m) σ).symm))

/-- **A clean curve that is not tangent to the direction of a chain** does not touch it at the
boundary. -/
theorem isApart (hu' : IsEdgeHolomorphic (J t) u.toFun) (hu : IsClean E u) {η : R3}
    (hη : η ∈ ball 0 1) (h : C.IsSkew (t, η) u) (k : ι) (K : Set u.carrier) :
    IsApart (C.core k) K (C.room ∘ u.toFun) (C.toFun k (t, η)) :=
  C.isApart_of_notMem hi hu' (.refl _ _ _) rfl hu.2.2.1 hη h k fun p hp => hu.2.2.2 p hp.2

/-- **The number of hits exists** for a curve that does not touch a chain at the boundary, if the
hits lie over a compact set. -/
theorem exists_hasHits (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun) {η : R3} (hη : η ∈ ball 0 1)
    (k : ι) {K A : Set u.carrier} (h : IsApart (C.core k) K (C.room ∘ u.toFun) (C.toFun k (t, η)))
    (hK : IsOpen K) (hA : IsCompact A) (hAK : A ⊆ K)
    (hout : hitSet K (C.room ∘ u.toFun) (C.toFun k (t, η)) ⊆ A ×ˢ univ) :
    ∃ n, HasHits (C.orientation k) K (C.room ∘ u.toFun) (C.toFun k (t, η)) n := by
  have hf := C.contMDiff_room.comp hu
  have hg := (C.isWall k t η hη).contMDiff
  obtain ⟨Y, hY, hY'⟩ := C.exists_isCompact k {t} isCompact_singleton (range (C.room ∘ u.toFun))
    (range_comp_subset_range _ _) (isCompact_range hf.continuous)
  refine BareCurves.exists_hasHits hK hf.continuous.continuousOn hg.continuous
    (h.isCompact_hitSet_of_subset (C.isCore t k) hK hA hAK hf hg (fun p hp hp' => ?_) hY
      (fun p _ w hw => hY' t rfl η hη w (hw ▸ mem_range_self p)) hout)
  obtain ⟨m, hm⟩ := hp'
  obtain ⟨O, hO, hO'⟩ := hi.isEmbedding.isInducing.isOpen_iff.1
    ((C.piece k).isOpen.preimage continuous_subtype_val)
  have h1 : i ⟨m, C.piece_le k m.2⟩ = u.toFun p := C.isOpenEmbedding_room.injective hm
  have h2 : u.toFun p ∈ O := h1 ▸ hO'.ge m.2
  filter_upwards [u.continuous_toFun.continuousAt.eventually (hO.mem_nhds h2)] with q hq hq'
  obtain ⟨m', hm'⟩ := u.mapsTo_boundary hq'
  exact ⟨⟨m', hO'.le (show i m' ∈ O from hm' ▸ hq)⟩, congrArg C.room hm'⟩

/-- **The number of hits exists** for a clean curve that is not tangent to the direction of a
chain. -/
theorem hasHits (hu' : IsEdgeHolomorphic (J t) u.toFun) (hu : IsClean E u) {η : R3}
    (hη : η ∈ ball 0 1) (h : C.IsSkew (t, η) u) (k : ι) {K : Set u.carrier} (hK : IsClopen K) :
    HasHits (C.orientation k) K (C.room ∘ u.toFun) (C.toFun k (t, η)) (C.hits k (t, η) u K) := by
  have h1 := C.exists_hasHits hi hu'.1 hη k (C.isApart hi hu' hu hη h k K) hK.isOpen
    hK.isClosed.isCompact subset_rfl fun _ hr => ⟨hr.1.1, mem_univ _⟩
  rw [hits, hitNumber, dif_pos h1]
  exact h1.choose_spec

end ChainSystem

end System

end BareCurves
