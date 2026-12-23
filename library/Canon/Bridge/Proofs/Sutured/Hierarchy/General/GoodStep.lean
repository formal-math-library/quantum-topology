/-
Good step sheets that are not null on the edge.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.StepSheet
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.TautChildren
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.TurningInClass
import Canon.Bridge.Proofs.Sutured.Hierarchy.UnfilledSheet
import Canon.Other.Proofs.Lemmas.Manifold.LevelSurfaceEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Base.SphereEdge
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.Exists
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.GoodSheet

/-!
# The step of the general hierarchy

A taut piece in an oriented manifold, with sutures on every component of the edge, none to fill
and no sphere in the edge, has a class that is not zero on the edge.  The step sheet among the
banded shifts of a turning sheet of this class is good, has no coherent leaf and a reaching rim,
and is not null on the edge; the children along it are taut with sutures on every component of
their edges.

## Main results

* `Canon.Sutured.Piece.exists_isGoodSheet_of_not_hasLiftOn_edge`
* `Canon.Sutured.Piece.exists_isGoodSheet_of_hasEdgeSutures`
* `Canon.Sutured.Piece.IsTaut.sphere_or_exists_isGoodSheet`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ ψ : N → ℂ} {δ : ℝ} {o : N → ℝ} {e : N × ℝ → N}

/-- Being banded depends only on the values on the edge. -/
theorem IsBanded.of_eqOn_edge (h : P.IsBanded δ o e ψ) (he : EqOn φ ψ P.edge) :
    P.IsBanded δ o e φ where
  pos := h.pos
  le_one := h.le_one
  chart := h.chart
  turning x hx := by
    have hC : EqOn φ ψ (connectedComponentIn P.sutures x) := fun y hy =>
      he (connectedComponentIn_subset _ _ hy).1
    obtain ⟨hm, c, θ, hθ, hmono, hθe⟩ := h.turning x hx
    exact ⟨fun hmiss y hy => (hC hy).trans (hm (fun z hz => hC hz ▸ hmiss z hz) y hy),
      c, θ, hθ, hmono, fun t => (hθe t).trans (hC (c.symm (Circle.exp t)).2).symm⟩
  band x hx := by
    obtain ⟨U, h1, h2, h3, h4, h5, h6, h7⟩ := h.band x hx
    refine ⟨U, h1, h2, h3, h4, h5, h6, fun y hy t ht => ?_⟩
    rw [he (h.chart.bijOn.mapsTo (mk_mem_prod (connectedComponentIn_subset _ _ hy) ht)).1,
      he (connectedComponentIn_subset _ _ hy).1]
    exact h7 y hy t ht
  cleared W hW s hloc hne hfar hall := by
    have hX : IsClosed {y | y ∈ P.edge ∧ δ / 4 ≤ |P.sign y|} :=
      (isClosed_eq P.continuous_height continuous_const).inter
        (isClosed_le continuous_const P.continuous_sign.abs)
    refine h.cleared W hW s hloc hne hfar fun x hx => ⟨?_, ?_⟩
    · rw [← he (closure_minimal hW hX hx.1).1]
      exact (hall x hx).1
    · filter_upwards [(hall x hx).2, self_mem_nhdsWithin] with y hy hyX
      rwa [← he hyX.1]

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- With nothing to fill and no sphere in the edge there is no filled sphere. -/
theorem not_hasFilledSphere_of_isEmpty_sphere (hN : IsOrientableManifold 3 N)
    (hf : P.filled = ∅) (hns : ∀ x ∈ P.edge, IsEmpty (connectedComponentIn P.edge x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : ¬ P.HasFilledSphere := by
  rintro ⟨y, hy, hK⟩
  have hband : P.filledBand 1 = ∅ := eq_empty_of_forall_notMem fun z ⟨w, hw, _⟩ => by
    simp [hf] at hw
  rw [hband, sdiff_empty] at hy
  set K := connectedComponentIn P.edge y
  have hKc : IsClosed K := isClosed_of_closure_subset
    (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hy))
      (closure_minimal (connectedComponentIn_subset _ _) P.isCompact_edge.isClosed))
  change eulerCharacteristic (closure (connectedComponentIn (P.edge \ P.filledBand 1) y)) +
    (connectedComponentIn (closure (connectedComponentIn (P.edge \ P.filledBand 1) y) \
      connectedComponentIn (P.edge \ P.filledBand 1) y) ''
      (closure (connectedComponentIn (P.edge \ P.filledBand 1) y) \
      connectedComponentIn (P.edge \ P.filledBand 1) y)).ncard = 2 at hK
  rw [show connectedComponentIn (P.edge \ P.filledBand 1) y = K by rw [hband, sdiff_empty],
    hKc.closure_eq, sdiff_self, image_empty, ncard_empty, Nat.cast_zero, add_zero] at hK
  have hh := P.isCompactSide
  have hor : IsOrientableManifold 2 K := hh.isOrientableManifold_edgeComponent hN hy
  have := (Chartwise.isTopologicalManifoldWithBoundary_zeros hh.contMDiff hh.regular
    hh.isCompact_zeros).locallyPathConnectedSpace
  have hint : manifoldInterior 2 K = univ := manifoldBoundary_eq_empty_iff.1 <|
    (isTopologicalManifoldWithBoundary_borderedLevel (X := K) (B := ∅) hh
      (fun x hx => connectedComponentIn_subset P.edge y hx)
      (fun x hx => connectedComponentIn_mem_nhdsWithin (A := {z | P.height z = 0}) (x := y) hx.1)
      fun x hx => hx.elim).2.trans preimage_empty
  have : CompactSpace K := isCompact_iff_compactSpace.1
    (P.isCompact_edge.of_isClosed_subset hKc (connectedComponentIn_subset _ _))
  have hKconn : IsConnected K := isConnected_connectedComponentIn_iff.2 hy
  have : ConnectedSpace K := isConnected_iff_connectedSpace.1 hKconn
  obtain ⟨g, hχ, hgrp⟩ := hor.exists_surfaceGroup hint
  rw [hχ.eulerCharacteristic_eq] at hK
  obtain rfl : g = 0 := by omega
  let y' : K := ⟨y, mem_connectedComponentIn hy⟩
  obtain ⟨d⟩ := hgrp y'
  have hs : Subsingleton (PresentedGroup {SurfaceWord.orientableWord 0}) := by
    refine subsingleton_of_forall_eq 1 fun z => ?_
    induction z using QuotientGroup.induction_on with
    | H w => rw [Subsingleton.elim w 1]; rfl
  have : Subsingleton (FundamentalGroup K y') := d.toEquiv.subsingleton
  have := hor.1.t2Space
  have : LocallyPathConnectedSpace K := hor.1.locallyPathConnectedSpace
  have hp : PathConnectedSpace K := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : SimplyConnectedSpace K := by
    refine simply_connected_iff_loops_nullhomotopic.2 ⟨hp, fun z γ => ?_⟩
    have : Subsingleton (FundamentalGroup K z) :=
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (hp.somePath y' z)).toEquiv.symm.subsingleton
    exact Path.Homotopic.Quotient.eq.1
      (Subsingleton.elim (FundamentalGroup.fromPath ⟦γ⟧) (FundamentalGroup.fromPath ⟦Path.refl z⟧))
  obtain ⟨f⟩ := nonempty_homeomorph_sphere_of_simplyConnected hint
  exact (hns y hy).false f

/-- With nothing to fill and no sphere in the edge of a taut piece no suture bounds a disc. -/
theorem noTrivialCircle_sutures_of_isEmpty_sphere (hN : IsOrientableManifold 3 N)
    (hP : P.IsTaut) (hns : ∀ x ∈ P.edge, IsEmpty (connectedComponentIn P.edge x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    NoTrivialCircle (P.edge \ P.filled) (P.sutures \ P.filled) := fun g hg hgU hgS => by
  have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have hx := (hgS h1).1
  obtain ⟨c⟩ := P.nonempty_homeomorph_circle_of_mem_sutures hx
  have hrim : g '' sphere 0 1 ⊆ connectedComponentIn P.sutures (g 1) :=
    ((isPreconnected_sphere (by simp) _ _).image _
      (hg.continuousOn.mono sphere_subset_closedBall)).subset_connectedComponentIn
        (mem_image_of_mem g h1) (hgS.mono_right sdiff_subset).image_subset
  have hc' : ∀ z : Circle, (z : ℂ) ∈ sphere (0 : ℂ) 1 := fun z => by simp [Circle.norm_coe]
  let i : Circle → connectedComponentIn P.sutures (g 1) := fun z =>
    ⟨g z, hrim (mem_image_of_mem g (hc' z))⟩
  have hi : Continuous i := Continuous.subtype_mk (hg.continuousOn.comp_continuous
    continuous_subtype_val fun z => sphere_subset_closedBall (hc' z)) _
  have hsur := surjective_of_injective_circle (c.continuous.comp hi)
    (c.injective.comp fun z w h => Subtype.ext (hg.injOn (sphere_subset_closedBall
      (hc' z)) (sphere_subset_closedBall (hc' w)) (congrArg Subtype.val h)))
  obtain ⟨-, -, ⟨f⟩⟩ := hP.suture_of_disc hN hg hgU hx fun y hy => by
    obtain ⟨z, hz⟩ := hsur (c ⟨y, hy⟩)
    exact ⟨z, sphere_subset_closedBall (hc' z), congrArg Subtype.val (c.injective hz)⟩
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) _ zero_le_one)
  have hE : IsConnected P.edge :=
    isConnected_iff_connectedSpace.2 (f.symm.surjective.connectedSpace f.symm.continuous)
  exact (hns _ hx.1).false
    ((Homeomorph.setCongr (hE.isPreconnected.connectedComponentIn hx.1)).trans f)

/-- In a taut piece with sutures on every component of the edge and no filled sphere, a class with
a lift on the filled sutures and none on the edge gives a good step sheet of that class on the
edge, without coherent leaf and with reaching rim, along which the children are taut with sutures on
every component of their edges. -/
theorem exists_isGoodSheet_of_not_hasLiftOn_edge (O : ManifoldOrientation (𝓡 3) N)
    (hP : P.IsTaut) (hE : P.HasEdgeSutures) (hne : P.sutures.Nonempty)
    (hs : ¬ P.HasFilledSphere)
    (htriv : NoTrivialCircle (P.edge \ P.filled) (P.sutures \ P.filled)) {g : N → Circle}
    (hg : ContinuousOn g P.side) (hgf : HasLiftOn g P.filled) (hgE : ¬ HasLiftOn g P.edge) :
    ∃ φ, IsGoodSheet P φ ∧ P.IsStepSheet φ ∧ P.HasNoCoherentLeaf φ ∧ P.HasReachingRim φ ∧
      (∃ L : N → ℝ, ContinuousOn L P.edge ∧
        ∀ x ∈ P.edge, φ x = g x * (Circle.exp (L x) : ℂ)) ∧
      ∀ Q, P.IsChild φ Q → Q.IsTaut ∧ Q.HasEdgeSutures := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hN := isOrientableManifold_of_manifoldOrientation O
  obtain ⟨φt, δ, D, ht, hst, hturn, hD, hDg, hmono⟩ := exists_turning_sheet_of_not_hasLiftOn hg hgf
    fun ⟨θ, hθ, hθg⟩ => hgE ⟨θ, hθ.mono edge_subset_side, fun x hx => hθg x (edge_subset_side hx)⟩
  obtain ⟨o, ho, -, hoP, hoM⟩ := exists_isSideChoice_away hN hs hst.2.1
  have hoa : P.SidesAway o := by
    intro s x hx
    cases s
    · exact hoM x hx
    · exact hoP x hx
  obtain ⟨φ₀, δ₀, e, u, hδ₀, hu, hue, hφ₀, hst₀, heq, hband⟩ := ht.exists_banded hst ho hmono
  have ho₂ : P.IsSideChoice (δ / 2) o :=
    ⟨ho.contMDiff, ho.mem_Icc, fun x hx h => ho.eventually_eq x hx
      (h.trans (by linarith [hst.1]))⟩
  have ho₀ : P.IsSideChoice δ₀ o :=
    ⟨ho.contMDiff, ho.mem_Icc, fun x hx h => ho.eventually_eq x hx
      (h.trans (by linarith [hδ₀.2, hst.1]))⟩
  obtain ⟨φ₁, k, φ, -, -, ⟨ψ, hψ, hψs, hψe⟩, hφ, hstep⟩ :=
    exists_isStepSheet_of_isTaut hN hP hφ₀ hst₀ ho₀ 0 fun k _ φ' hφ' hsh =>
      (hband k φ' hφ' hsh).not_hasTrivialCircle hN hφ' ho₂ hoa hs
  have hb : P.IsBanded (δ / 2) o e φ := (hband k ψ hψ hψs).of_eqOn_edge hψe
  have hleaf := hb.hasNoCoherentLeaf hφ.isSheet
  have hn := hb.isNormal hN hφ.isSheet ho₂ hoa
  have hrim : P.HasNormalRim φ :=
    ((hψs.isTurningOnSutures ho₀ hδ₀.1.le (hturn.congr heq)).congr fun x hx => hψe hx.1)
      |>.hasNormalRim hφ.isSheet (hb.not_hasTrivialCircle hN hφ.isSheet ho₂ hoa hs) htriv
        (hb.hasCoherentRim hN hφ.isSheet ho₂ hoa)
  refine ⟨φ, ⟨hφ.isSheet, hstep.1, hrim, hn.hasBandRim, .inl ⟨hstep, hn, hne⟩⟩, hstep, hleaf,
    hb.hasReachingRim hφ.isSheet hE, ?_,
    fun Q ⟨_, hQ⟩ => hstep.isTaut_of_hasEdgeSutures O hP hE hleaf hQ⟩
  obtain ⟨a, b, v, -, -, hv, hve, -⟩ := hψs
  refine ⟨fun x => D x + 2 * π * u x + 2 * π * v x,
    ((hD.mono edge_subset_side).add (continuousOn_const.mul (hu.mono edge_subset_side))).add
      (continuousOn_const.mul (hv.mono edge_subset_side)), fun x hx => ?_⟩
  rw [hψe hx, hve x (edge_subset_side hx), hue x (edge_subset_side hx),
    hDg x (edge_subset_side hx)]
  simp only [Circle.exp_add, Circle.coe_mul]
  ring

/-- A taut piece with sutures on every component of the edge, none to fill and no sphere in the
edge has a good step sheet not null on the edge, without coherent leaf and with reaching rim,
along which the children are taut with sutures on every component of their edges. -/
theorem exists_isGoodSheet_of_hasEdgeSutures (O : ManifoldOrientation (𝓡 3) N) (hP : P.IsTaut)
    (hE : P.HasEdgeSutures) (hne : P.edge.Nonempty) (hf : P.filled = ∅)
    (hns : ∀ x ∈ P.edge, IsEmpty (connectedComponentIn P.edge x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ φ, IsGoodSheet P φ ∧ P.IsStepSheet φ ∧ P.HasNoCoherentLeaf φ ∧ P.HasReachingRim φ ∧
      (¬ ∃ θ : N → ℝ, ContinuousOn θ P.edge ∧ ∀ x ∈ P.edge, (Circle.exp (θ x) : ℂ) = φ x) ∧
      ∀ Q, P.IsChild φ Q → Q.IsTaut ∧ Q.HasEdgeSutures := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hN := isOrientableManifold_of_manifoldOrientation O
  obtain ⟨x, hx⟩ := hne
  obtain ⟨g, hg, hgE⟩ := P.isCompactSide.exists_circleMap_no_lift_edge O P.isConnected ⟨x, hx⟩ hns
  obtain ⟨φ, h1, h2, h3, h4, ⟨L, hL, hLg⟩, h5⟩ := exists_isGoodSheet_of_not_hasLiftOn_edge O hP hE
    ((hE x hx).mono inter_subset_right) (not_hasFilledSphere_of_isEmpty_sphere hN hf hns)
    (noTrivialCircle_sutures_of_isEmpty_sphere hN hP hns) hg
    ⟨fun _ => 0, continuousOn_const, by simp [hf]⟩ hgE
  refine ⟨φ, h1, h2, h3, h4, fun ⟨θ, hθ, hθe⟩ =>
    hgE ⟨fun y => θ y - L y, hθ.sub hL, fun y hy => Subtype.ext ?_⟩, h5⟩
  rw [Circle.exp_sub, Circle.coe_div, hθe y hy, hLg y hy,
    mul_div_cancel_right₀ _ (Circle.coe_ne_zero _)]

/-- A taut piece with sutures on every component of the edge and none to fill has a sphere with
one suture as its edge, or a good step sheet not null on the edge, without coherent leaf and with
reaching rim, along which the children are taut with sutures on every component of their edges. -/
theorem IsTaut.sphere_or_exists_isGoodSheet (O : ManifoldOrientation (𝓡 3) N) (hP : P.IsTaut)
    (hE : P.HasEdgeSutures) (hne : P.edge.Nonempty) (hf : P.filled = ∅) :
    (Nonempty (P.edge ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧ IsConnected P.sutures) ∨
      ∃ φ, IsGoodSheet P φ ∧ P.IsStepSheet φ ∧ P.HasNoCoherentLeaf φ ∧ P.HasReachingRim φ ∧
        (¬ ∃ θ : N → ℝ, ContinuousOn θ P.edge ∧ ∀ x ∈ P.edge, (Circle.exp (θ x) : ℂ) = φ x) ∧
        ∀ Q, P.IsChild φ Q → Q.IsTaut ∧ Q.HasEdgeSutures := by
  by_cases hns : ∀ x ∈ P.edge, IsEmpty (connectedComponentIn P.edge x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  · exact .inr (exists_isGoodSheet_of_hasEdgeSutures O hP hE hne hf hns)
  push Not at hns
  obtain ⟨x, hx, hs⟩ := hns
  have he := Piece.nonempty_edge_homeomorph_sphere hP.spheresBoundBalls hx hs
  exact .inl (hP.sphere_of_not_hasClassOffFilled O ((hE x hx).mono inter_subset_right) hf
    (hP.not_hasClassOffFilled_of_sphere he))

end Canon.Sutured.Piece

end
