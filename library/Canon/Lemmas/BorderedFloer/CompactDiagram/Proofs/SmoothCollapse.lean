/-
The closed surface in which the boundary circle of a compact surface is one point.
-/
import Canon.Bridge.Proofs.Surface.CappingModel
import Canon.Lemmas.BorderedFloer.CompactDiagram.Collapse
import Canon.Lemmas.Manifold.CapEnd
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.InteriorConnected
import Canon.Lemmas.Surface.TypeCompact

/-!
# The closed surface of a compact surface

A compact oriented surface with one boundary circle is mapped to a closed oriented surface, in which
the boundary circle is one point: the interior is an open part of a closed surface whose end is
capped by a disc.

## Main results

* `BorderedFloer.exists_isCollapse_smooth`: the closed surface and the map.
-/

open Set Filter Function Manifold Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace BorderedFloer

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **The boundary circle of a compact surface can be collapsed.** -/
theorem exists_isCollapse_smooth (o : Manifold.Orientation (𝓡∂ 2) S) {g : ℕ}
    (hS : Surface.IsOfType S g 1 0) {c : EuclideanHalfSpace 1 × Circle → S}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (hci : Injective c)
    (hco : (BordismB.halfLine.prod Surface.circleOrientation).Reverses o c)
    (hcb : ∀ x, (𝓡∂ 2).IsBoundaryPoint x ↔ ∃ z, c (halfLineMk 0, z) = x) :
    ∃ (A : BordismB.ClosedOrientedManifold 2) (i : ℂ → A.carrier) (θ : S → A.carrier),
      ConnectedSpace A.carrier ∧ IsCollapse o c A.orientation i θ := by
  classical
  have := hS.t2Space
  have := hS.compactSpace
  have := hS.connectedSpace
  -- the surface in a closed one, as the complement of an open disc
  obtain ⟨p₀⟩ : Nonempty (Canon.HandlebodyProfile.Surface g) := inferInstance
  obtain ⟨ι, e', hι, hιi, hιd, hιo, he', -, hιr, hιb⟩ := QuantumRep.exists_capping_closedModel o hS
    (fun _ => p₀) (injective_of_subsingleton _) (fun _ => univ)
    (fun _ => ⟨isOpen_univ, mem_univ _⟩)
  obtain ⟨he, -, -, -, -⟩ := he' 0
  set e := e' 0
  have hone : ∀ F : Fin 1 → Set (Canon.HandlebodyProfile.Surface g), ⋃ i, F i = F 0 := fun F => by
    ext; simp
  rw [hone] at hιr hιb
  have hint : ∀ y, (𝓡∂ 2).IsInteriorPoint y ↔ ι y ∉ e '' closedBall 0 1 := by
    intro y
    rw [← ball_union_sphere, image_union, mem_union, ← hιb, hιi.mem_set_image,
      ModelWithCorners.boundary, mem_ofPred_eq, (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint]
    have : ι y ∉ e '' ball 0 1 := by
      have h := mem_range_self (f := ι) y
      rwa [hιr] at h
    tauto
  let W : TopologicalSpace.Opens (Canon.HandlebodyProfile.Surface g) :=
    ⟨(e '' closedBall 0 1)ᶜ, ((isCompact_closedBall 0 1).image he.continuous).isClosed.isOpen_compl⟩
  have hW : (W : Set (Canon.HandlebodyProfile.Surface g)) = ι '' (𝓡∂ 2).interior S := by
    ext z
    constructor
    · intro hz
      have : z ∈ range ι := by
        rw [hιr]
        exact fun h => hz (image_mono ball_subset_closedBall h)
      obtain ⟨y, rfl⟩ := this
      exact ⟨y, (hint y).2 hz, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact (hint y).1 hy
  have hιl : ∀ y, (𝓡∂ 2).IsInteriorPoint y → IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡 2) ∞ ι y := fun y hy =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hy
      (Eventually.of_forall fun z => hι z) (hιd y)
  -- the collar in polar coordinates
  have hcint : ∀ p, (𝓡∂ 2).IsInteriorPoint (c p) ↔ 0 < halfLineCoord p.1 := by
    intro p
    rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint, hcb, not_iff_comm, not_lt]
    constructor
    · intro h
      refine ⟨p.2, congrArg c (Prod.ext ?_ rfl)⟩
      rw [← halfLineMk_coord p.1, h.antisymm (halfLineCoord_nonneg _)]
    · rintro ⟨z, hz⟩
      rw [← hci hz, halfLineCoord_mk, max_self]
  let L := Complex.orthonormalBasisOneI.repr
  let κ : EuclideanSpace ℝ (Fin 2) → Canon.HandlebodyProfile.Surface g :=
    fun x => ι (c (clockPolar (L.symm x)))
  have hheight : ∀ x, halfLineCoord (clockPolar (L.symm x)).1 = ‖x‖ := fun x => by
    rw [← norm_clockPoint, clockPoint_clockPolar, L.symm.norm_map]
  have hpos : ∀ x, x ≠ 0 → (𝓡∂ 2).IsInteriorPoint (c (clockPolar (L.symm x))) := fun x hx => by
    rw [hcint, hheight]
    exact norm_pos_iff.2 hx
  have hsymm : ∀ x, x ≠ 0 → L.symm x ≠ 0 := fun x hx => by simpa using hx
  have hLl : ∀ x, IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ L.symm x := fun x =>
    L.symm.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph x
  have hκl : ∀ x, x ≠ 0 → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ κ x := fun x hx =>
    IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
      (hLl x) (isLocalDiffeomorphAt_clockPolar (hsymm x hx))) (hc _)) (hιl _ (hpos x hx))
  have hκi : Injective κ := fun x y h => by
    have h := congrArg clockPoint (hci (hιi h))
    rwa [clockPoint_clockPolar, clockPoint_clockPolar, L.symm.injective.eq_iff] at h
  have hκW : ∀ x, x ≠ 0 → κ x ∈ W := fun x hx => (hint _).1 (hpos x hx)
  have hκz : ∀ y, (𝓡∂ 2).IsInteriorPoint y → ∀ p, c p = y → ι y = κ (L (clockPoint p)) ∧
      L (clockPoint p) ≠ 0 := by
    rintro _ hy p rfl
    have hp := (hcint p).1 hy
    refine ⟨?_, fun h => ?_⟩
    · show _ = ι (c (clockPolar (L.symm (L _))))
      rw [L.symm_apply_apply, clockPolar_clockPoint hp]
    · have h := congrArg norm h
      rw [L.norm_map, norm_clockPoint, norm_zero] at h
      exact hp.ne' h
  have hend : closure (κ '' (ball 0 1 \ {0})) ∩ W ⊆ κ '' {0}ᶜ := by
    have hK : IsCompact (ι '' (c '' ({p | halfLineCoord p ≤ 1} ×ˢ univ))) :=
      (((isCompact_halfLineCoord_le 1).prod isCompact_univ).image
        hc.contMDiff.continuous).image hι.continuous
    rintro z ⟨hz, hzW⟩
    have hz : z ∈ ι '' (c '' ({p | halfLineCoord p ≤ 1} ×ˢ univ)) := by
      refine closure_minimal ?_ hK.isClosed hz
      rintro _ ⟨x, ⟨hx, -⟩, rfl⟩
      refine mem_image_of_mem _ (mem_image_of_mem _ ⟨?_, mem_univ _⟩)
      show halfLineCoord _ ≤ 1
      rw [hheight]
      exact (mem_ball_zero_iff.1 hx).le
    obtain ⟨_, ⟨p, -, rfl⟩, rfl⟩ := hz
    obtain ⟨h, h0⟩ := hκz _ ((hint _).2 hzW) p rfl
    exact ⟨_, h0, h.symm⟩
  have hcompact : IsCompact ((W : Set (Canon.HandlebodyProfile.Surface g)) \
      κ '' (ball 0 1 \ {0})) := by
    have hO : IsOpen (c '' ({p | halfLineCoord p < 1} ×ˢ univ)) := hc.isOpenMap _
      ((isOpen_lt continuous_halfLineCoord continuous_const).prod isOpen_univ)
    convert hO.isClosed_compl.isCompact.image hι.continuous using 1
    rw [hW]
    ext z
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hyκ⟩
      refine mem_image_of_mem _ fun ⟨p, ⟨hp, _⟩, hpy⟩ => hyκ ?_
      obtain ⟨h, h0⟩ := hκz y hy p hpy
      refine ⟨_, ⟨?_, h0⟩, h.symm⟩
      rw [mem_ball_zero_iff, L.norm_map, norm_clockPoint]
      exact hp
    · rintro ⟨y, hy, rfl⟩
      have hyi : (𝓡∂ 2).IsInteriorPoint y := by
        rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint, hcb]
        rintro ⟨w, hw⟩
        refine hy ⟨_, ⟨?_, mem_univ _⟩, hw⟩
        show halfLineCoord _ < 1
        simp
      refine ⟨mem_image_of_mem _ hyi, fun ⟨x, ⟨hx, _⟩, hxy⟩ => hy ⟨_, ⟨?_, mem_univ _⟩, hιi hxy⟩⟩
      show halfLineCoord _ < 1
      rw [hheight]
      exact mem_ball_zero_iff.1 hx
  obtain ⟨A, _, _, _, i, j, _, _, hconn, hil, hii, hjl, hji, hjr, hjκ, horient⟩ :=
    Manifold.exists_capped_orientation (fun x => hκl x.1 x.2) hκi.injOn hκW hend hcompact
  have : ConnectedSpace A := hconn (by
    rw [hW]
    exact isPreconnected_interior.image ι hι.continuous.continuousOn)
  -- the orientation
  have hLs : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ L.symm :=
    L.symm.toContinuousLinearEquiv.contDiff.contMDiff
  let oE := PlanarDomain.planeOrientation.comap L.symm (hLs.of_le (by simp)) fun x =>
    ((hLl x).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hoE : oE.Preserves PlanarDomain.planeOrientation L.symm :=
    Manifold.Orientation.preserves_comap _ _ _ _
  have hκo : ∀ x, x ≠ 0 → oE.PreservesAt (QuantumRep.closedModelOrientation g) κ x := by
    intro x hx
    exact (hιo _).comp ((hco _).of_neg_right.comp
      ((preservesAt_clockPolar (hsymm x hx)).comp (hoE x)
      ((isLocalDiffeomorphAt_clockPolar (hsymm x hx)).contMDiffAt.mdifferentiableAt (by simp))
      (hLs.mdifferentiable (by simp) x)) (hc.contMDiff.mdifferentiable (by simp) _)
      ((IsLocalDiffeomorphAt.comp _ _ (hLl x)
        (isLocalDiffeomorphAt_clockPolar (hsymm x hx))).contMDiffAt.mdifferentiableAt (by simp)))
      (hι.mdifferentiable (by simp) _) ((IsLocalDiffeomorphAt.comp _ _
        (IsLocalDiffeomorphAt.comp _ _ (hLl x) (isLocalDiffeomorphAt_clockPolar (hsymm x hx)))
        (hc _)).contMDiffAt.mdifferentiableAt (by simp))
  obtain ⟨oA, hoi, hoj⟩ := horient oE _ hκo
  let B : BordismB.ClosedOrientedManifold 2 := { carrier := A, orientation := oA }
  -- the quotient map
  have hθ : ∀ y, ∃ z, ((𝓡∂ 2).IsInteriorPoint y → z ≠ i 0 ∧ j z = ι y) ∧
      ((𝓡∂ 2).IsBoundaryPoint y → z = i 0) := by
    intro y
    by_cases hy : (𝓡∂ 2).IsInteriorPoint y
    · have h : ι y ∈ (W : Set _) := (hint y).1 hy
      rw [← hjr] at h
      obtain ⟨z, hz, hzy⟩ := h
      exact ⟨z, fun _ => ⟨hz, hzy⟩, fun h => absurd hy
        (((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint y).1 h)⟩
    · exact ⟨i 0, fun h => absurd h hy, fun _ => rfl⟩
  choose θ hθi hθb using hθ
  have hθl : ∀ y, (𝓡∂ 2).IsInteriorPoint y → IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡 2) ∞ θ y ∧
      j ∘ θ =ᶠ[𝓝 y] ι := by
    intro y hy
    obtain ⟨h1, h2⟩ := hθi y hy
    have hj := hjl ⟨θ y, h1⟩
    have hψ : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡 2) ∞ (hj.localInverse ∘ ι) y :=
      IsLocalDiffeomorphAt.comp _ _ (hιl y hy) (h2 ▸ hj.localInverse_isLocalDiffeomorphAt)
    have hψy : (hj.localInverse ∘ ι) y = θ y := by
      rw [comp_apply, ← h2]
      exact hj.localInverse_left_inv hj.localInverse_mem_target
    have hev : ∀ᶠ y' in 𝓝 y, (𝓡∂ 2).IsInteriorPoint y' :=
      ((𝓡∂ 2).isOpen_interior (by simp : (∞ : ℕ∞ω) ≠ 0)).mem_nhds hy
    have heq : hj.localInverse ∘ ι =ᶠ[𝓝 y] θ := by
      have hright := hj.localInverse_eventuallyEq_right
      rw [h2] at hright
      filter_upwards [hev, hι.continuous.continuousAt.eventually hright,
        hψ.contMDiffAt.continuousAt.eventually_ne (hψy.trans_ne h1)] with y' h3 h4 h5
      exact hji h5 (hθi y' h3).1 (h4.trans (hθi y' h3).2.symm)
    exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hψ heq,
      hev.mono fun y' h => (hθi y' h).2⟩
  refine ⟨B, i ∘ L, θ, ‹_›, ⟨fun u => ?_, hii.comp L.injective, fun u => ?_, fun p => ?_,
    fun z => ?_, fun x y hxy => ?_, fun y hy => ⟨(hθl y hy).1, ?_⟩⟩⟩
  · exact IsLocalDiffeomorphAt.comp _ _
      (L.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph u) (hil _)
  · have hL : PlanarDomain.planeOrientation.PreservesAt oE L u := by
      have h := (hoE (L u)).of_comp_right (ψ := L) (o'' := oE) ?_
        (L.toContinuousLinearEquiv.differentiable.mdifferentiable _)
        (hLs.mdifferentiable (by simp) _)
      · rwa [L.symm_apply_apply] at h
      · have hid : L ∘ L.symm = id := funext L.apply_symm_apply
        rw [hid]
        exact Manifold.Orientation.preservesAt_id _ _
    exact (hoi _).comp hL ((hil _).contMDiffAt.mdifferentiableAt (by simp))
      (L.toContinuousLinearEquiv.differentiable.mdifferentiable _)
  · rcases (halfLineCoord_nonneg p.1).eq_or_lt with h | h
    · have h0 : clockPoint p = 0 := by rw [← norm_eq_zero, norm_clockPoint, h]
      rw [comp_apply, h0, map_zero]
      refine hθb _ ?_
      rw [(𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint, hcint, ← h]
      exact lt_irrefl _
    · obtain ⟨h1, h2⟩ := hθi _ ((hcint p).2 h)
      obtain ⟨h3, h4⟩ := hκz _ ((hcint p).2 h) p rfl
      refine hji h1 (hii.ne h4) ?_
      rw [h2, h3, comp_apply, hjκ _ h4]
  · by_cases hz : z = i 0
    · exact ⟨c (halfLineMk 0, 1), hz ▸ hθb _ ((hcb _).2 ⟨1, rfl⟩)⟩
    · have h : j z ∈ (W : Set _) := hjr ▸ mem_image_of_mem j hz
      rw [hW] at h
      obtain ⟨y, hy, hyz⟩ := h
      obtain ⟨h1, h2⟩ := hθi y hy
      exact ⟨y, hji h1 hz (h2.trans hyz)⟩
  · simp only [(𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint]
    by_cases hx : (𝓡∂ 2).IsInteriorPoint x <;> by_cases hy : (𝓡∂ 2).IsInteriorPoint y
    · exact Or.inl (hιi ((hθi x hx).2.symm.trans ((congrArg j hxy).trans (hθi y hy).2)))
    · exact absurd (hxy.trans (hθb y (((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint y).2 hy)))
        (hθi x hx).1
    · exact absurd (hxy.symm.trans
        (hθb x (((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint x).2 hx))) (hθi y hy).1
    · exact Or.inr ⟨hx, hy⟩
  · have h := (hιo y).congr_of_eventuallyEq (hθl y hy).2.symm
    exact (hoj _ (hθi y hy).1).of_comp_left h
      ((hjl ⟨_, (hθi y hy).1⟩).contMDiffAt.mdifferentiableAt (by simp))
      ((hθl y hy).1.contMDiffAt.mdifferentiableAt (by simp))

end BorderedFloer

end
