/-
Good sheets of taut sutured pieces without sutures to fill.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.ReachingRim
import Canon.Other.Proofs.Lemmas.Manifold.LevelSurfaceEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Base.SphereEdge
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.GoodSheetExists
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.StageInduction

/-!
# Good sheets of pieces without sutures to fill

In a piece that fills none of its sutures a class off the filled sutures is a class; the step
sheet found among banded ones has a rim that reaches the sutures.  A piece with
a class has no spherical edge, so a taut one has a good sheet of a class that is not zero; a taut
piece without a class has a sphere with one suture as its edge.

## Main results

* `Canon.Sutured.Piece.IsTaut.not_hasClassOffFilled_of_sphere`
* `Canon.Sutured.Piece.exists_isGoodSheet_of_filled_eq_empty`
* `Canon.Sutured.Piece.IsTaut.sphere_of_not_hasClassOffFilled`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {P : Piece N}

/-- A taut piece whose edge is a sphere is a ball, so it has no class. -/
theorem IsTaut.not_hasClassOffFilled_of_sphere (hP : P.IsTaut)
    (he : Nonempty (P.edge ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ¬ HasClassOffFilled P := by
  obtain ⟨e⟩ := he
  rintro ⟨g, hg, -, hno⟩
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) _ zero_le_one)
  have hE : IsConnected P.edge :=
    isConnected_iff_connectedSpace.2
      (e.symm.surjective.connectedSpace e.symm.continuous)
  obtain ⟨x, hx⟩ := hE.nonempty
  obtain ⟨b⟩ := P.isCompactSide.nonempty_homeomorph_closedBall hP.spheresBoundBalls
    (show P.height x = 0 from hx)
    (by rw [show {y | P.height y = 0} = P.edge from rfl,
          hE.isPreconnected.connectedComponentIn hx]; exact ⟨e⟩)
  have hside : connectedComponentIn {y | 0 ≤ P.height y} x = P.side :=
    P.isConnected.isPreconnected.connectedComponentIn (show P.height x = 0 from hx).ge
  let q : P.side ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    (Homeomorph.setCongr hside.symm).trans b
  refine hno ?_
  classical
  obtain ⟨θ, hθ, hθe⟩ := exists_circleLift_of_cell
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (convex_closedBall _ _)
    (nonempty_closedBall.2 zero_le_one)
    (j := fun z => if h : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 then
      (q.symm ⟨z, h⟩ : N) else x)
    (by
      refine continuousOn_iff_continuous_domRestrict.2 ((continuous_subtype_val.comp
        q.symm.continuous).congr fun z => ?_)
      simp [domRestrict])
    (fun a ha b hb h => by
      simp only [dif_pos ha, dif_pos hb] at h
      exact congrArg Subtype.val (q.symm.injective (Subtype.ext h)))
    (g := g) (hg.mono (image_subset_iff.2 fun z hz => by
      show _ ∈ P.side
      dsimp only
      rw [dif_pos hz]
      exact (q.symm ⟨z, hz⟩).2))
  have himg : (fun z => if h : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 then
      (q.symm ⟨z, h⟩ : N) else x) '' closedBall 0 1 = P.side := by
    refine Subset.antisymm ?_ fun y hy => ⟨q ⟨y, hy⟩, (q ⟨y, hy⟩).2, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      dsimp only
      rw [dif_pos hz]
      exact (q.symm ⟨z, hz⟩).2
    · simp
  rw [himg] at hθ hθe
  exact ⟨θ, hθ, hθe⟩

/-- A piece with connected edge, a class and nothing to fill has no filled sphere. -/
theorem IsTaut.not_hasFilledSphere (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    (hE : IsConnected P.edge) (hf : P.filled = ∅) (hc : HasClassOffFilled P) :
    ¬ P.HasFilledSphere := by
  rintro ⟨y, hy, hK⟩
  change eulerCharacteristic (closure (connectedComponentIn (P.edge \ P.filledBand 1) y)) +
    (connectedComponentIn (closure (connectedComponentIn (P.edge \ P.filledBand 1) y) \
      connectedComponentIn (P.edge \ P.filledBand 1) y) ''
      (closure (connectedComponentIn (P.edge \ P.filledBand 1) y) \
      connectedComponentIn (P.edge \ P.filledBand 1) y)).ncard = 2 at hK
  have hband : P.filledBand 1 = ∅ := eq_empty_of_forall_notMem fun z ⟨w, hw, _⟩ => by
    simp [hf] at hw
  rw [hband, sdiff_empty] at hy
  rw [show connectedComponentIn (P.edge \ P.filledBand 1) y = P.edge by
      rw [hband, sdiff_empty]; exact hE.isPreconnected.connectedComponentIn hy,
    P.isCompact_edge.isClosed.closure_eq, sdiff_self, image_empty, ncard_empty,
    Nat.cast_zero, add_zero] at hK
  have hcomp : connectedComponentIn {z | P.height z = 0} y = P.edge :=
    hE.isPreconnected.connectedComponentIn hy
  have hor : IsOrientableManifold 2 P.edge :=
    hcomp ▸ P.isCompactSide.isOrientableManifold_edgeComponent hN hy
  have hint : manifoldInterior 2 P.edge = univ := manifoldBoundary_eq_empty_iff.1
    (Chartwise.manifoldBoundary_zeros_eq_empty P.isCompactSide.contMDiff P.isCompactSide.regular)
  have : CompactSpace P.edge := isCompact_iff_compactSpace.1 P.isCompact_edge
  have : ConnectedSpace P.edge := isConnected_iff_connectedSpace.1 hE
  obtain ⟨g, hχ, hgrp⟩ := hor.exists_surfaceGroup hint
  rw [hχ.eulerCharacteristic_eq] at hK
  obtain rfl : g = 0 := by omega
  refine hP.not_hasClassOffFilled_of_sphere ?_ hc
  obtain ⟨d⟩ := hgrp ⟨y, hy⟩
  have hs : Subsingleton (PresentedGroup {SurfaceWord.orientableWord 0}) := by
    refine subsingleton_of_forall_eq 1 fun z => ?_
    induction z using QuotientGroup.induction_on with
    | H w => rw [Subsingleton.elim w 1]; rfl
  have : Subsingleton (FundamentalGroup P.edge ⟨y, hy⟩) := d.toEquiv.subsingleton
  have := hor.1.t2Space
  have : LocallyPathConnectedSpace P.edge := hor.1.locallyPathConnectedSpace
  have hp : PathConnectedSpace P.edge := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : SimplyConnectedSpace P.edge := by
    refine simply_connected_iff_loops_nullhomotopic.2 ⟨hp, fun z γ => ?_⟩
    have : Subsingleton (FundamentalGroup P.edge z) :=
      (FundamentalGroup.fundamentalGroupMulEquivOfPath
        (hp.somePath ⟨y, hy⟩ z)).toEquiv.symm.subsingleton
    exact Path.Homotopic.Quotient.eq.1
      (Subsingleton.elim (FundamentalGroup.fromPath ⟦γ⟧) (FundamentalGroup.fromPath ⟦Path.refl z⟧))
  exact nonempty_homeomorph_sphere_of_simplyConnected hint

/-- A taut piece with connected edge, nothing to fill and a class has a good sheet of a class that
is not zero, whose rim reaches the sutures. -/
theorem exists_isGoodSheet_of_filled_eq_empty [SimplyConnectedSpace N]
    (hN : IsOrientableManifold 3 N) (hP : P.IsTaut) (hE : IsConnected P.edge)
    (hs : P.sutures.Nonempty) (hf : P.filled = ∅) (hc : HasClassOffFilled P) :
    ∃ φ, IsGoodSheet P φ ∧ P.HasReachingRim φ ∧ ¬ IsNullSheet P φ := by
  obtain ⟨φ₀, δ, hφ, hst, hturn, hno, hmono⟩ := exists_turning_sheet hc
  have hns := hP.not_hasFilledSphere hN hE hf hc
  obtain ⟨o, ho, -, hoP, hoM⟩ := exists_isSideChoice_away hN hns hst.2.1
  have hoa : P.SidesAway o := by
    intro s x hx
    cases s
    · exact hoM x hx
    · exact hoP x hx
  have htrivS : NoTrivialCircle (P.edge \ P.filled) (P.sutures \ P.filled) := fun g hg hgU hgS => by
    have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    have hx := (hgS h1).1
    obtain ⟨e⟩ := P.nonempty_homeomorph_circle_of_mem_sutures hx
    have hrim : g '' sphere 0 1 ⊆ connectedComponentIn P.sutures (g 1) :=
      ((isPreconnected_sphere (by simp) _ _).image _
        (hg.continuousOn.mono sphere_subset_closedBall)).subset_connectedComponentIn
          (mem_image_of_mem g h1) (hgS.mono_right sdiff_subset).image_subset
    have hc' : ∀ z : Circle, (z : ℂ) ∈ sphere (0 : ℂ) 1 := fun z => by simp [Circle.norm_coe]
    let i : Circle → connectedComponentIn P.sutures (g 1) := fun z =>
      ⟨g z, hrim (mem_image_of_mem g (hc' z))⟩
    have hi : Continuous i := Continuous.subtype_mk (hg.continuousOn.comp_continuous
      continuous_subtype_val fun z => sphere_subset_closedBall (hc' z)) _
    have hsur := surjective_of_injective_circle (e.continuous.comp hi)
      (e.injective.comp fun z w h => Subtype.ext (hg.injOn (sphere_subset_closedBall
        (hc' z)) (sphere_subset_closedBall (hc' w)) (congrArg Subtype.val h)))
    refine hP.not_hasClassOffFilled_of_sphere (hP.suture_of_disc hN hg hgU hx fun y hy => ?_).2.2 hc
    obtain ⟨z, hz⟩ := hsur (e ⟨y, hy⟩)
    exact ⟨z, sphere_subset_closedBall (hc' z), congrArg Subtype.val (e.injective hz)⟩
  obtain ⟨φ₁, δ₁, e, u, hδ₁, hu, hue, hφ₁, hst₁, heq, hband⟩ := hφ.exists_banded hst ho hmono
  have ho₂ : P.IsSideChoice (δ / 2) o :=
    ⟨ho.contMDiff, ho.mem_Icc, fun x hx h => ho.eventually_eq x hx
      (h.trans (half_le_self hst.1.le))⟩
  have ho₁ : P.IsSideChoice δ₁ o :=
    ⟨ho.contMDiff, ho.mem_Icc, fun x hx h => ho.eventually_eq x hx
      (h.trans (hδ₁.2.trans (half_le_self hst.1.le)))⟩
  have hnormal : ∀ k φ', P.IsSheet φ' → P.IsShifted φ₁ δ₁ o k φ' →
      P.IsNormal φ' ∧ P.HasNormalRim φ' ∧ ¬ P.HasTrivialCircle (P.rim φ') := fun k φ' hφ' hsh => by
    have hb := hband k φ' hφ' hsh
    have ht := hb.not_hasTrivialCircle hN hφ' ho₂ hoa hns
    exact ⟨hb.isNormal hN hφ' ho₂ hoa,
      (hsh.isTurningOnSutures ho₁ hδ₁.1.le (hturn.congr heq)).hasNormalRim hφ' ht htrivS
        (hb.hasCoherentRim hN hφ' ho₂ hoa), ht⟩
  obtain ⟨k, φ, -, hφs, hstep⟩ := Piece.exists_isStepSheet hN hP hE.isPreconnected hφ₁ hst₁ ho₁ 0
    fun k _ φ' hφ' hsh => (hnormal k φ' hφ' hsh).2.2
  obtain ⟨hn, hrim, -⟩ := hnormal k φ hφs.isSheet hφs.isShifted
  refine ⟨φ, ⟨hφs.isSheet, hstep.1, hrim, hn.hasBandRim, .inl ⟨hstep, hn, hs⟩⟩,
    (hband k φ hφs.isSheet hφs.isShifted).hasReachingRim hφs.isSheet fun x hx => by
      rw [hE.isPreconnected.connectedComponentIn hx]
      exact hs.mono fun z hz => ⟨hz.1, hz⟩,
    fun hnull => ?_⟩
  obtain ⟨θ, hθ, he⟩ := hnull
  obtain ⟨θ', hθ', he'⟩ := hφs.isShifted.hasLift_iff.1
    ⟨θ, hθ, fun x hx => by rw [Circle.coe_exp]; exact he x hx⟩
  exact no_angle_mul_exp ((continuousOn_const (c := 2 * π)).mul hu) hno
    ⟨θ', hθ', fun y hy => ((Circle.coe_exp _).symm.trans (he' y hy)).trans (hue y hy)⟩

/-- A taut piece without a class has a sphere as its edge, and one suture if it has one. -/
theorem IsTaut.sphere_of_not_hasClassOffFilled (o : ManifoldOrientation (𝓡 3) N)
    (hP : P.IsTaut) (hs : P.sutures.Nonempty) (hf : P.filled = ∅) (hc : ¬ HasClassOffFilled P) :
    Nonempty (P.edge ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧ IsConnected P.sutures := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hne : ∃ x, P.height x = 0 := ⟨_, hs.some_mem.1⟩
  have hsph : ∃ x, P.height x = 0 ∧ Nonempty (connectedComponentIn {y | P.height y = 0} x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    by_contra hno
    obtain ⟨g, hg, hgl⟩ := P.isCompactSide.exists_circleMap_no_lift_edge o P.isConnected hne
      fun x hx => ⟨fun f => hno ⟨x, hx, ⟨f⟩⟩⟩
    refine hc ⟨g, hg, ⟨fun _ => 0, continuousOn_const, by simp [hf]⟩, fun ⟨θ, hθ, hθg⟩ => hgl ?_⟩
    exact ⟨θ, hθ.mono fun y (hy : P.height y = 0) => hy.ge, fun y hy => hθg y hy.ge⟩
  obtain ⟨x₀, hx₀, hs₀⟩ := hsph
  obtain ⟨e⟩ := Piece.nonempty_edge_homeomorph_sphere hP.spheresBoundBalls
    (show x₀ ∈ P.edge from hx₀) hs₀
  refine ⟨⟨e⟩, ?_⟩
  obtain ⟨x, hx⟩ := hs
  obtain ⟨c, hci, hcr⟩ := exists_circle_range_eq P.isCompact_sutures P.hasArcs_sutures hx
  let γ₀ : Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun z =>
    e ⟨c z, (connectedComponentIn_subset P.sutures x (hcr.subset (mem_range_self z))).1⟩
  obtain ⟨G, -, hG, -, -⟩ := exists_two_sphere_discs (γ := γ₀)
    (e.continuous.comp (c.continuous.subtype_mk _))
    fun a b h => hci (congrArg Subtype.val (e.injective h))
  let f : ℂ → N := fun z => (e.symm (G z) : N)
  have hd : IsDiscMap f :=
    ⟨continuous_subtype_val.comp_continuousOn (e.symm.continuous.comp_continuousOn hG.1),
      fun a ha b hb h => hG.2.1 ha hb (e.symm.injective (Subtype.ext h))⟩
  refine (hP.suture_of_disc (isOrientableManifold_of_manifoldOrientation o) hd
    (fun z _ => ⟨(e.symm (G z)).2, by simp [hf]⟩) hx fun y hy => ?_).1
  obtain ⟨z, rfl⟩ := hcr.symm.subset hy
  obtain ⟨w, hw, hwz⟩ := hG.2.2.symm.subset (mem_range_self z)
  exact ⟨w, sphere_subset_closedBall hw, by simp [f, hwz, γ₀]⟩

end Canon.Sutured.Piece
