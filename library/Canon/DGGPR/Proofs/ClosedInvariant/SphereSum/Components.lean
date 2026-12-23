/-
Components of closed cobordisms cut along a sphere.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.PartProduct
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.CutDiffeomorph
import Canon.DGGPR.Proofs.ClosedInvariant.TradePush
import Canon.DGGPR.Proofs.Spanning.Neck.Decomposition
import Canon.DGGPR.Proofs.Spanning.Neck.Exterior
import Canon.Lemmas.Schoenflies.BallSeparates
import Canon.Lemmas.Skein.CubeChart

/-!
# Components of cuts along a sphere

A relation between a closed cobordism and its cuts along a sphere holds when it holds for the
connected ones: the component of the sphere is cut and the rest is not changed.  A cut of a
connected cobordism has the components of its two balls only, and all cuts along one sphere have
either one component or two.

## Main results

* `DGGPR.Spanning.isCutRelation_of_connected`: the reduction to connected cobordisms.
* `DGGPR.DecoratedCobordism.IsSphereCut.union_connectedComponent_eq_univ`.
* `DGGPR.DecoratedCobordism.IsSphereCut.connectedComponent_iff`.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function
  TopologicalSpace

noncomputable section

universe w v u

namespace DGGPR

variable {C : Type u} [Category.{v} C]

/-- A part of a part is the part in the intersection. -/
theorem BordismFigure.part_part {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (T : BordismFigure C X) (A B : Set X) :
    (T.part A).part B = T.part (A ∩ B) :=
  Prod.ext (Set.ext fun _ => and_assoc) (Set.ext fun _ => and_assoc.trans
    (and_congr_right' forall_and.symm))

/-- The shell is connected. -/
theorem isPreconnected_cutShell : _root_.IsPreconnected cutShell := by
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hsq : ∀ v : EuclideanSpace ℝ (Fin 3), sqRadius (v 0, v 1, v 2) = ‖v‖ ^ 2 := fun v => by
    simp [sqRadius, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  let f : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ := fun v => (4 * v 0, 4 * v 1, 4 * v 2)
  have hf : cutShell = f '' {v | (1 / 4 : ℝ) < ‖v‖ ∧ ‖v‖ < 1} := by
    ext p
    constructor
    · intro hp
      refine ⟨(1 / 4 : ℝ) • Skein.ofCoords3 p, ?_, ?_⟩
      · have hn : ‖Skein.ofCoords3 p‖ ^ 2 = sqRadius p := by
          rw [← hsq]
          simp [Skein.ofCoords3_apply]
        rw [mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        have h0 := norm_nonneg (Skein.ofCoords3 p)
        exact ⟨by nlinarith [hp.1], by nlinarith [hp.2]⟩
      · simp [f, Skein.ofCoords3_apply]
    · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
      have e : sqRadius (f v) = 16 * ‖v‖ ^ 2 := by
        rw [← hsq]
        simp only [f, sqRadius]
        ring
      show sqRadius (f v) ∈ Ioo (1 : ℝ) 16
      rw [e]
      exact ⟨by nlinarith, by nlinarith⟩
  rw [hf]
  exact (Schoenflies.isPreconnected_shell hr (by norm_num)).image _ (by fun_prop)

variable [MonoidalCategory C] [RightRigidCategory C]

namespace DecoratedCobordism.IsSphereCut

variable {X X' X'' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty}
  {e : X'.toBordismB.carrier → X.toBordismB.carrier}
  {e' : X''.toBordismB.carrier → X.toBordismB.carrier}
  {φ φ' : ℝ × ℝ × ℝ → X'.toBordismB.carrier} {ψ ψ' : ℝ × ℝ × ℝ → X''.toBordismB.carrier}
  {F F' G G' : Figure C} (h : X.IsSphereCut X' e φ φ' F F')

include h in
/-- The exterior map is continuous through the first chart in the shell. -/
theorem continuousOn_chart : ContinuousOn (e ∘ φ) cutShell := fun z hz =>
  ((h.exterior.isLocalDiffeomorphAt _ (h.apply_notMem (le_of_le_of_eq hz.2.le (by norm_num))
    hz.1).1).contMDiffAt.continuousAt.comp
      h.chart₁.isLocalDiffeomorph.contMDiff.continuous.continuousAt).continuousWithinAt

include h in
/-- A cut of a connected cobordism has no component away from the balls. -/
theorem union_connectedComponent_eq_univ [ConnectedSpace X.toBordismB.carrier] :
    connectedComponent (φ 0) ∪ connectedComponent (φ' 0) = univ := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) X'.toBordismB.carrier
  refine eq_univ_of_forall fun p => by_contra fun hp => ?_
  set U := connectedComponent p
  have hU : IsClopen U := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have havoid : ∀ {φ₀ : ℝ × ℝ × ℝ → X'.toBordismB.carrier}, Continuous φ₀ →
      p ∉ connectedComponent (φ₀ 0) → Disjoint (range φ₀) U := fun {φ₀} hc hn =>
    disjoint_left.2 fun x ⟨z, hz⟩ hx => hn (by
      have h1 : φ₀ 0 ∈ U := (isPreconnected_range hc).subset_isClopen hU
        ⟨x, ⟨z, hz⟩, hx⟩ (mem_range_self 0)
      rw [← connectedComponent_eq h1]
      exact mem_connectedComponent)
  have h₁ := havoid h.chart₁.isLocalDiffeomorph.contMDiff.continuous fun h' => hp (Or.inl h')
  have h₂ := havoid h.chart₂.isLocalDiffeomorph.contMDiff.continuous fun h' => hp (Or.inr h')
  have hK : ∀ x ∈ U, x ∉ φ '' spaceBall 1 ∪ φ' '' spaceBall 1 := fun x hx hxK =>
    hxK.elim (fun hm => disjoint_left.1 h₁ (image_subset_range _ _ hm) hx)
      fun hm => disjoint_left.1 h₂ (image_subset_range _ _ hm) hx
  have himg : IsClopen (e '' U) :=
    ⟨(hU.1.isCompact.image_of_continuousOn fun x hx =>
      (h.exterior.isLocalDiffeomorphAt x (hK x hx)).contMDiffAt.continuousAt.continuousWithinAt
      ).isClosed, isOpen_iff_mem_nhds.2 fun _ ⟨x, hx, he⟩ => he ▸ by
        obtain ⟨Φ, hΦ, heq⟩ := h.exterior.isLocalDiffeomorphAt x (hK x hx)
        have he' : e =ᶠ[𝓝 x] Φ.toOpenPartialHomeomorph :=
          eventually_of_mem (Φ.open_source.mem_nhds hΦ) heq
        rw [he'.self_of_nhds, ← Φ.toOpenPartialHomeomorph.map_nhds_eq hΦ, ← Filter.map_congr he']
        exact image_mem_map (hU.2.mem_nhds hx)⟩
  have hz : ((2 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ cutShell := by
    show sqRadius _ ∈ Ioo (1 : ℝ) 16
    norm_num [sqRadius]
  obtain ⟨x, hx, hxe⟩ : e (φ (2, 0, 0)) ∈ e '' U :=
    (himg.eq_univ ⟨_, mem_image_of_mem e mem_connectedComponent⟩).superset (mem_univ _)
  have hzK := (h.apply_notMem (le_of_le_of_eq hz.2.le (by norm_num)) hz.1).1
  rcases h.eq_iff x (hK x hx) _ hzK hxe with rfl | ⟨w, -, ⟨rfl, -⟩ | ⟨-, rfl⟩⟩
  exacts [disjoint_left.1 h₁ (mem_range_self _) hx, disjoint_left.1 h₁ (mem_range_self _) hx,
    disjoint_left.1 h₂ (mem_range_self _) hx]

include h in
/-- The balls of all cuts along one sphere lie in one component or in two. -/
theorem connectedComponent_iff (h' : X.IsSphereCut X'' e' ψ ψ' G G')
    (hι : ∀ z ∈ cutShell, e (φ z) = e' (ψ z)) :
    φ' 0 ∈ connectedComponent (φ 0) ↔ ψ' 0 ∈ connectedComponent (ψ 0) := by
  obtain ⟨g, -, hg, -⟩ := h.exists_diffeomorph h' hι
  have h0 : (0 : ℝ × ℝ × ℝ) ∈ spaceBall 4 := by
    show sqRadius 0 ≤ 4 ^ 2
    norm_num [sqRadius]
  rw [← (hg 0 h0).1, ← (hg 0 h0).2]
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · exact g.continuous.image_connectedComponent_subset _ (mem_image_of_mem g hm)
  · have := g.symm.continuous.image_connectedComponent_subset _ (mem_image_of_mem g.symm hm)
    simpa using this

include h in
/-- Over a clopen set with the sphere, the part of a cut is a cut of the part. -/
theorem exists_part {W : Set X.toBordismB.carrier} (hW : IsClopen W)
    (hι : ∀ z ∈ cutShell, e (φ z) ∈ W)
    {P Q : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    {j : P.toBordismB.carrier → X.toBordismB.carrier}
    {i : Q.toBordismB.carrier → X.toBordismB.carrier} (hP : X.IsPart P j) (hQ : X.IsPart Q i)
    (hj : range j = W) (hi : range i = Wᶜ) (hwP : P.weight = X.weight) (hwQ : Q.weight = 0) :
    ∃ (P' Q' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty) (j' : P'.toBordismB.carrier → X'.toBordismB.carrier)
      (i' : Q'.toBordismB.carrier → X'.toBordismB.carrier)
      (e₀ : P'.toBordismB.carrier → P.toBordismB.carrier)
      (φ₀ φ₀' : ℝ × ℝ × ℝ → P'.toBordismB.carrier),
      X'.IsPart P' j' ∧ X'.IsPart Q' i' ∧ range i' = (range j')ᶜ ∧
        X'.weight = P'.weight + Q'.weight ∧ Q'.IsDiffeomorphic Q ∧
        P.IsSphereCut P' e₀ φ₀ φ₀' F F' ∧ ∀ z ∈ cutShell, j (e₀ (φ₀ z)) = e (φ z) := by
  have : IsEmpty (EuclideanHalfSpace 1 ×
      (DecoratedSurface.empty : DecoratedSurface C).surface.carrier) := Prod.isEmpty_right
  set K := φ '' spaceBall 1 ∪ φ' '' spaceBall 1 with hKdef
  have hK : IsOpen Kᶜ := h.exterior.isClosed.isOpen_compl
  have hec : ContinuousOn e Kᶜ := fun x hx =>
    (h.exterior.isLocalDiffeomorphAt x hx).contMDiffAt.continuousAt.continuousWithinAt
  -- the side of the sphere
  set O : Set (ℝ × ℝ × ℝ) := {z | sqRadius z < 16} with hOdef
  have hO : IsOpen O := isOpen_lt continuous_sqRadius continuous_const
  have hO4 : O ⊆ spaceBall 4 := fun z (hz : sqRadius z < 16) =>
    le_of_le_of_eq hz.le (by norm_num)
  have h1O : spaceBall 1 ⊆ O := fun z hz =>
    show sqRadius z < 16 from lt_of_le_of_lt (show sqRadius z ≤ 1 ^ 2 from hz) (by norm_num)
  have hcoll : ∀ p ∈ φ '' O ∪ φ' '' O, p ∉ K → e p ∈ W := by
    rintro p (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) hp
    · exact hι z ⟨not_le.1 fun h' => hp (Or.inl ⟨z, le_of_le_of_eq h' (one_pow 2).symm, rfl⟩), hz⟩
    · have hs : z ∈ cutShell :=
        ⟨not_le.1 fun h' => hp (Or.inr ⟨z, le_of_le_of_eq h' (one_pow 2).symm, rfl⟩), hz⟩
      have ht := mapsTo_sphereTurn_cutShell hs
      have := h.turn _ ht
      rw [sphereTurn_sphereTurn_of_mem hs] at this
      exact this ▸ hι _ ht
  set V : Set X'.toBordismB.carrier := Kᶜ ∩ e ⁻¹' W ∪ (φ '' O ∪ φ' '' O) with hVdef
  have hVo : IsOpen V := (hec.isOpen_inter_preimage hK hW.2).union
    ((h.chart₁.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap _ hO).union
      (h.chart₂.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap _ hO))
  have hVc : Vᶜ = Kᶜ ∩ e ⁻¹' Wᶜ := by
    refine Set.ext fun p => ⟨fun hp => ⟨fun hpK => hp (Or.inr ?_), fun hpW => hp (Or.inl ?_)⟩, ?_⟩
    · exact hpK.imp (fun h' => image_mono h1O h') fun h' => image_mono h1O h'
    · exact ⟨fun hpK => hp (Or.inr (hpK.imp (fun h' => image_mono h1O h')
        fun h' => image_mono h1O h')), hpW⟩
    · rintro ⟨hpK, hpW⟩ (⟨-, hp⟩ | hp)
      exacts [hpW hp, hpW (hcoll p hp hpK)]
  have hV : IsClopen V :=
    ⟨isOpen_compl_iff.1 (hVc ▸ hec.isOpen_inter_preimage hK hW.1.isOpen_compl), hVo⟩
  have hVK : V ∩ Kᶜ = Kᶜ ∩ e ⁻¹' W :=
    Set.ext fun p => ⟨fun ⟨hp, hpK⟩ => ⟨hpK, hp.elim And.right fun hp => hcoll p hp hpK⟩,
      fun hp => ⟨Or.inl hp, hp.1⟩⟩
  obtain ⟨P', j', hP', hj', hwP'⟩ := X'.exists_isPart ⟨V, hVo⟩ hV.1 X.weight
  obtain ⟨Q', i', hQ', hi', hwQ'⟩ :=
    X'.exists_isPart ⟨Vᶜ, hV.1.isOpen_compl⟩ hV.2.isClosed_compl 0
  replace hj' : range j' = V := hj'
  replace hi' : range i' = Vᶜ := hi'
  have hmap : ∀ Z : Set X.toBordismB.carrier,
      X.graph.figure.part Z = (X'.graph.figure.part (Kᶜ ∩ e ⁻¹' Z)).map e := fun Z => by
    rw [← h.exterior.figure, BordismFigure.part_map, BordismFigure.part_part]
  have hd : ∀ {M N : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty} {f : M.toBordismB.carrier → N.toBordismB.carrier},
      IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f →
        ∀ x, Function.Injective (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f x) := fun hf x => by
    rw [← (hf x).mfderivToContinuousLinearEquiv_coe (by simp)]
    exact ((hf x).mfderivToContinuousLinearEquiv (by simp)).injective
  -- the maps of the parts
  have pull : ∀ {M N : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty} {a : M.toBordismB.carrier → X'.toBordismB.carrier}
      {b : N.toBordismB.carrier → X.toBordismB.carrier}
      {f : M.toBordismB.carrier → N.toBordismB.carrier}, X'.IsPart M a → X.IsPart N b →
      (∀ x, a x ∉ K → b (f x) = e (a x)) →
      (∀ x, a x ∉ K → IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f x ∧
        M.toBordismB.orientation.PreservesAt N.toBordismB.orientation f x) ∧
      (range a ∩ Kᶜ = Kᶜ ∩ e ⁻¹' range b → (M.graph.figure.part (a ⁻¹' Kᶜ)).map f =
        N.graph.figure) := by
    intro M N a b f ha hb hf
    have hac := ha.isLocalDiffeomorph.contMDiff.continuous
    have hev : ∀ x, a x ∉ K → e ∘ a =ᶠ[𝓝 x] b ∘ f := fun x hx =>
      eventually_of_mem ((hK.preimage hac).mem_nhds hx) fun y hy => (hf y hy).symm
    have hld : ∀ x, a x ∉ K → IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f x := fun x hx =>
      Manifold.isLocalDiffeomorphAt_of_comp_left hb.injective (hb.isLocalDiffeomorph _)
        (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq ((ha.isLocalDiffeomorph x).comp _ _
          (h.exterior.isLocalDiffeomorphAt _ hx)) (hev x hx))
    refine ⟨fun x hx => ⟨hld x hx, ?_⟩, fun hr => ?_⟩
    · refine (hb.preserves _).of_comp_left (Manifold.Orientation.PreservesAt.congr_of_eventuallyEq
        (f := e ∘ a) ?_ (hev x hx))
        ((hb.isLocalDiffeomorph _).mdifferentiableAt (by simp))
        ((hld x hx).mdifferentiableAt (by simp))
      exact (h.exterior.preservesAt _ hx).comp (ha.preserves x)
        ((h.exterior.isLocalDiffeomorphAt _ hx).mdifferentiableAt (by simp))
        ((ha.isLocalDiffeomorph x).mdifferentiableAt (by simp))
    · apply BordismFigure.map_injective hb.injective (hd hb.isLocalDiffeomorph)
      show BordismFigure.map b _ = BordismFigure.map b _
      rw [← hb.figure, hmap, ← hr, ← BordismFigure.part_part, ha.figure, BordismFigure.part_map,
        BordismFigure.map_map_of_mem f b (M.graph.figure.part (a ⁻¹' Kᶜ)) 
          (fun z hz => (hld _ hz.2).mdifferentiableAt (by simp))
          (fun z _ => (hb.isLocalDiffeomorph _).mdifferentiableAt (by simp)),
        BordismFigure.map_map_of_mem a e (M.graph.figure.part (a ⁻¹' Kᶜ))
          (fun z _ => (ha.isLocalDiffeomorph _).mdifferentiableAt (by simp))
          fun z hz => (h.exterior.isLocalDiffeomorphAt _ hz.2).mdifferentiableAt (by simp)]
      exact BordismFigure.map_congr (fun z hz => (hev _ hz.2).symm)
        fun w hw q => hf _ (hw.2 q)
  -- the rest
  have hiK : ∀ x, i' x ∉ K ∧ e (i' x) ∈ Wᶜ := fun x =>
    hVc.subset (hi'.subset (mem_range_self x))
  rcases isEmpty_or_nonempty P.toBordismB.carrier with hPe | hPne
  · refine absurd (hι (2, 0, 0) ?_) (by simp [← hj, range_eq_empty])
    show sqRadius _ ∈ Ioo (1 : ℝ) 16
    norm_num [sqRadius]
  choose f hf using fun x => hi.superset (hiK x).2
  obtain ⟨hfl, hffig⟩ := pull hQ' hQ fun x _ => hf x
  have hfb : Bijective f := by
    refine ⟨fun x y hxy => hQ'.injective ?_, fun q => ?_⟩
    · have he : e (i' x) = e (i' y) := by rw [← hf x, ← hf y, hxy]
      rcases h.eq_iff _ (hiK x).1 _ (hiK y).1 he with hx | ⟨z, hz, ⟨hx, -⟩ | ⟨-, hx⟩⟩
      · exact hx
      · exact absurd (Or.inr (Or.inl ⟨z, hz.2, hx.symm⟩)) (hi'.subset (mem_range_self x))
      · exact absurd (Or.inr (Or.inr ⟨_, (mapsTo_sphereTurn_cutShell hz).2, hx.symm⟩))
          (hi'.subset (mem_range_self x))
    · obtain ⟨p, hp, hpe⟩ := h.exterior.image_compl.superset (mem_univ (i q))
      obtain ⟨x, rfl⟩ := hi'.superset
        (hVc.superset ⟨hp, show e p ∈ Wᶜ from hpe ▸ hi.subset (mem_range_self q)⟩)
      exact ⟨x, hQ.injective ((hf x).trans hpe)⟩
  have hQd : Q'.IsDiffeomorphic Q := by
    refine ⟨IsLocalDiffeomorph.diffeomorphOfBijective (fun x => (hfl x (hiK x).1).1) hfb,
      ⟨fun x => (hfl x (hiK x).1).2, ⟨1, one_pos, isEmptyElim⟩, ⟨1, one_pos, isEmptyElim⟩⟩,
      ?_, hwQ'.trans hwQ.symm⟩
    show BordismFigure.map f _ = _
    rw [← hffig (by rw [hi, hi', hVc]; ext p; simp +contextual),
      show i' ⁻¹' Kᶜ = univ from eq_univ_of_forall fun x => (hiK x).1, BordismFigure.part_univ]
  -- the side of the sphere is cut
  have hrange : range φ ⊆ range j' ∧ range φ' ⊆ range j' := by
    rw [hj']
    have h0 : (0 : ℝ × ℝ × ℝ) ∈ O := show sqRadius 0 < 16 by norm_num [sqRadius]
    exact ⟨(isPreconnected_range h.chart₁.isLocalDiffeomorph.contMDiff.continuous).subset_isClopen
        hV ⟨_, mem_range_self 0, Or.inr (Or.inl ⟨0, h0, rfl⟩)⟩,
      (isPreconnected_range h.chart₂.isLocalDiffeomorph.contMDiff.continuous).subset_isClopen
        hV ⟨_, mem_range_self 0, Or.inr (Or.inr ⟨0, h0, rfl⟩)⟩⟩
  choose φ₀ hφ₀ using fun z => hrange.1 (mem_range_self z)
  choose φ₀' hφ₀' using fun z => hrange.2 (mem_range_self z)
  let e₀ : P'.toBordismB.carrier → P.toBordismB.carrier := invFun j ∘ e ∘ j'
  have he₀ : ∀ x, j' x ∉ K → j (e₀ x) = e (j' x) := fun x hx => invFun_eq
    (hj.superset (hVK.subset ⟨hj'.subset (mem_range_self x), hx⟩).2)
  obtain ⟨hel, hefig⟩ := pull hP' hP he₀
  have hpre : φ₀ '' spaceBall 1 ∪ φ₀' '' spaceBall 1 = j' ⁻¹' K := by
    rw [hKdef, ← hP'.injective.preimage_image (_ ∪ _), image_union, image_image, image_image]
    simp only [hφ₀, hφ₀']
  have hchart : ∀ {χ : ℝ × ℝ × ℝ → X'.toBordismB.carrier} {χ₀ : ℝ × ℝ × ℝ → P'.toBordismB.carrier},
      IsSpaceChart X'.toBordismB.orientation χ → (∀ z, j' (χ₀ z) = χ z) →
      IsSpaceChart P'.toBordismB.orientation χ₀ ∧ ∀ {G : Figure C},
        X'.graph.figure.part (χ '' spaceBall 4) = Figure.image (𝓡∂ (2 + 1)) χ G →
        P'.graph.figure.part (χ₀ '' spaceBall 4) = Figure.image (𝓡∂ (2 + 1)) χ₀ G := by
    intro χ χ₀ hχ hχ₀
    have heq : j' ∘ χ₀ = χ := funext hχ₀
    have hl : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ₀ := fun z =>
      Manifold.isLocalDiffeomorphAt_of_comp_left hP'.injective (hP'.isLocalDiffeomorph _)
        (by rw [heq]; exact hχ.isLocalDiffeomorph z)
    refine ⟨⟨hl, fun a b hab => hχ.injective (by rw [← hχ₀, ← hχ₀, hab]), fun z =>
      (hP'.preserves _).of_comp_left (by rw [heq]; exact hχ.preserves z)
        ((hP'.isLocalDiffeomorph _).mdifferentiableAt (by simp))
        ((hl z).mdifferentiableAt (by simp))⟩, fun {G} hG => ?_⟩
    apply BordismFigure.map_injective hP'.injective (hd hP'.isLocalDiffeomorph)
    show BordismFigure.map j' _ = BordismFigure.map j' _
    rw [← BordismFigure.part_image hP'.injective hP'.figure, ← image_comp, heq, hG, ← heq,
      Figure.image_comp χ₀ j' G (fun z _ => (hl z.1).mdifferentiableAt (by simp))
        (fun z _ => (hP'.isLocalDiffeomorph _).mdifferentiableAt (by simp))]
    rfl
  have hcohom : Subsingleton (singularCohomologyB ℝ
      (DecoratedSurface.empty : DecoratedSurface C).surface.carrier ℝ 1) :=
    singularCohomologyB.subsingleton_of_isEmpty _ _ _
  obtain ⟨hc₁, hb₁⟩ := hchart h.chart₁ hφ₀
  obtain ⟨hc₂, hb₂⟩ := hchart h.chart₂ hφ₀'
  refine ⟨P', Q', j', i', e₀, φ₀, φ₀', hP', hQ', by rw [hi', hj'],
    by rw [hwP', hwQ', add_zero, h.exterior.weight], hQd,
    { exterior :=
        { isClosed := hpre ▸ h.exterior.isClosed.preimage
            hP'.isLocalDiffeomorph.contMDiff.continuous
          weight := hwP'.trans hwP.symm
          extends_iff := fun a b =>
            ⟨fun _ => ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
              fun _ => ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
          exists_inCollar := ⟨1, one_pos, isEmptyElim⟩
          exists_outCollar := ⟨1, one_pos, isEmptyElim⟩
          isLocalDiffeomorphAt := fun p hp => (hel p (by rwa [hpre] at hp)).1
          preservesAt := fun p hp => (hel p (by rwa [hpre] at hp)).2
          image_compl := ?_
          figure := ?_ }
      chart₁ := hc₁
      chart₂ := hc₂
      disjoint := ?_
      ball₁ := hb₁ h.ball₁
      ball₂ := hb₂ h.ball₂
      collars := ?_
      turn := ?_
      eq_iff := ?_ }, fun z hz => ?_⟩
  · rw [hpre]
    refine eq_univ_of_forall fun q => ?_
    obtain ⟨p, hp, hpe⟩ := h.exterior.image_compl.superset (mem_univ (j q))
    obtain ⟨x, rfl⟩ := hj'.superset
      (show p ∈ V from Or.inl ⟨hp, show e p ∈ W from hpe ▸ hj.subset (mem_range_self q)⟩)
    exact ⟨x, hp, hP.injective ((he₀ x hp).trans hpe)⟩
  · rw [hpre]
    exact hefig (by rw [hj', hj, hVK])
  · refine (disjoint_image_iff hP'.injective).1 ?_
    rw [image_image, image_image]
    simp only [hφ₀, hφ₀']
    exact h.disjoint
  · intro w hw q hq
    have hw' := (congrArg Prod.snd hP'.figure).superset (mem_image_of_mem _ hw)
    refine h.collars _ hw'.1 q ?_
    rcases hq with ⟨z, hz, hzw⟩ | ⟨z, hz, hzw⟩
    exacts [Or.inl ⟨z, hz, (hφ₀ z).symm.trans (congrArg j' hzw)⟩,
      Or.inr ⟨z, hz, (hφ₀' z).symm.trans (congrArg j' hzw)⟩]
  · intro z hz
    have h1 := (h.apply_notMem (le_of_le_of_eq hz.2.le (by norm_num)) hz.1).1
    have ht := mapsTo_sphereTurn_cutShell hz
    have h2 := (h.apply_notMem (le_of_le_of_eq ht.2.le (by norm_num)) ht.1).2
    refine hP.injective ?_
    rw [he₀ _ (by rwa [hφ₀]), he₀ _ (by rwa [hφ₀']), hφ₀, hφ₀']
    exact h.turn z hz
  · intro p hp q hq hpq
    rw [hpre] at hp hq
    have he : e (j' p) = e (j' q) := by rw [← he₀ p hp, ← he₀ q hq, hpq]
    refine (h.eq_iff _ hp _ hq he).imp (fun h' => hP'.injective h') ?_
    simp only [← hφ₀, ← hφ₀', hP'.injective.eq_iff]
    exact id
  · rw [he₀ _ (by
      rw [hφ₀]
      exact (h.apply_notMem (le_of_le_of_eq hz.2.le (by norm_num)) hz.1).1), hφ₀]

end DecoratedCobordism.IsSphereCut

namespace Spanning

variable {k : Type w} [Field k]
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}

/-- **The reduction to connected cobordisms.** A relation between cuts along a sphere that holds
for connected cobordisms holds, for an invariant of diffeomorphic cobordisms that is multiplied
on gluings along the empty surface. -/
theorem isCutRelation_of_connected
    (hcongr : ∀ X X' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, X.IsAdmissible → X'.IsAdmissible → X.IsDiffeomorphic X' → Z X = Z X')
    (hmul : ∀ (M N X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty), M.IsAdmissible → N.IsAdmissible → M.IsGluing N X →
        Z X = Z M * Z N)
    {K : Type*} [Nonempty K] {F₁ F₂ : K → Figure C} {n : ℕ} {sel : Fin n → K} {c : Fin n → k}
    (h : ∀ X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, X.IsAdmissible → ConnectedSpace X.toBordismB.carrier →
      ∀ (ι : ℝ × ℝ × ℝ → X.toBordismB.carrier)
        (X' : K → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
          DecoratedSurface.empty),
        (∀ a, (X' a).IsAdmissible) →
        (∀ a, ∃ (e : (X' a).toBordismB.carrier → X.toBordismB.carrier)
          (φ₁ φ₂ : ℝ × ℝ × ℝ → (X' a).toBordismB.carrier),
            X.IsSphereCut (X' a) e φ₁ φ₂ (F₁ a) (F₂ a) ∧ ∀ p ∈ cutShell, e (φ₁ p) = ι p) →
        Z X = ∑ j, c j * Z (X' (sel j))) :
    IsCutRelation Z F₁ F₂ sel c := by
  intro X hX ι X' hX' hcut
  choose e φ₁ φ₂ hcut hι using hcut
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) X.toBordismB.carrier
  have hz : ((2 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ cutShell := by
    show sqRadius _ ∈ Ioo (1 : ℝ) 16
    norm_num [sqRadius]
  set W := connectedComponent (ι (2, 0, 0))
  have hW : IsClopen W := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  obtain ⟨a₀⟩ := ‹Nonempty K›
  have hιW : ∀ z ∈ cutShell, ι z ∈ W := fun z hz' =>
    (isPreconnected_cutShell.image ι ((hcut a₀).continuousOn_chart.congr fun p hp =>
      (hι a₀ p hp).symm)).subset_connectedComponent ⟨_, hz, rfl⟩ ⟨z, hz', rfl⟩
  obtain ⟨P, j, hP, hj, hwP⟩ := X.exists_isPart ⟨W, hW.2⟩ hW.1 X.weight
  obtain ⟨Q, i, hQ, hi, hwQ⟩ :=
    X.exists_isPart ⟨Wᶜ, hW.1.isOpen_compl⟩ hW.2.isClosed_compl 0
  replace hj : range j = W := hj
  replace hi : range i = Wᶜ := hi
  choose P' Q' j' i' e₀ χ₁ χ₂ hP' hQ' hc hw hQd hcut' hι' using fun a =>
    (hcut a).exists_part hW (fun z hz' => (hι a z hz').symm ▸ hιW z hz') hP hQ hj hi hwP hwQ
  have hPc : ConnectedSpace P.toBordismB.carrier := by
    rw [connectedSpace_iff_univ, ← preimage_range (f := j), hj]
    exact isConnected_connectedComponent.preimage_of_isOpenMap hP.injective
      hP.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap (hj ▸ subset_rfl)
  have key := h P (hP.isAdmissible hX) hPc (fun z => e₀ a₀ (χ₁ a₀ z)) P'
    (fun a => (hP' a).isAdmissible (hX' a))
    fun a => ⟨e₀ a, χ₁ a, χ₂ a, hcut' a, fun z hz' => hP.injective
      (by rw [hι' a z hz', hι' a₀ z hz', hι a z hz', hι a₀ z hz'])⟩
  rw [hmul P Q X (hP.isAdmissible hX) (hQ.isAdmissible hX)
    (DecoratedCobordism.isGluing_of_isPart hP hQ (by rw [hi, hj]) (by rw [hwP, hwQ, add_zero])),
    key, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hmul (P' (sel l)) (Q' (sel l)) (X' (sel l)) ((hP' _).isAdmissible (hX' _))
    ((hQ' _).isAdmissible (hX' _)) (DecoratedCobordism.isGluing_of_isPart (hP' _) (hQ' _) (hc _)
      (hw _)), hcongr _ Q ((hQ' _).isAdmissible (hX' _)) (hQ.isAdmissible hX) (hQd _), mul_assoc]

end Spanning

end DGGPR

end
