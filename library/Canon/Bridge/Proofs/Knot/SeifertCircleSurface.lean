/-
The surface of Seifert's algorithm as an oriented surface of a link, with its genus.
-/
import Canon.Bridge.Proofs.Diagram.Code
import Canon.Bridge.Proofs.Diagram.ConnectedCode
import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Bridge.Proofs.Knot.SeifertGenus
import Canon.Knot.LinkGenus
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Knot.OrientedSpanNormal
import Canon.Lemmas.Knot.SpanTypeLink
import Canon.Lemmas.Surface.DiscType
import Canon.Other.Proofs.Lemmas.Knot.SeifertAlgorithm.Surface

/-!
# Seifert's algorithm for oriented link codes

A Seifert surface of the period-one form of a link, from the library in period one, is an
oriented surface of the link in the sense of Seifert matrices once its unit normal field is
extended smoothly to space.  For a connected oriented code of the link the surface of Seifert's
algorithm consists of one disc for every Seifert circle and one band for every crossing, so the
rank of its first homology gives its genus.

## Main results

* `Knot.exists_isOrientedSurface_seifertSurface`: the translation of surfaces.
* `Knot.exists_isOrientedSurface_seifertCircles`: an oriented surface of genus `g` with
  `2 g + n + s = c + 2`, for `s` Seifert circles and `c` crossings.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff RealInnerProductSpace Matrix

namespace Knot

variable {n : ℕ} {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The normal field of a Seifert surface of the library in period one induces on every component
of the boundary the direction of the link. -/
theorem det_nonneg_seifertSurface (F : Canon.SeifertSurface k.toPeriodOne)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3))
    (hγ : ∀ s, 0 ≤ s → γ s ∈ F.carrier) (hw : HasDerivWithinAt γ w (Ici 0) 0)
    (i : Fin n) (t : ℝ) (hi : γ 0 = k i t) :
    0 ≤ (Matrix.of ![w.ofLp, (F.normal (γ 0)).ofLp, (deriv (k i) t).ofLp]).det := by
  obtain ⟨U, hU, hxU, f, h, -, hh, he, hh0, -, -, hdh⟩ :=
    F.exists_boundary_chart i (t / (2 * Real.pi))
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  have hs : 2 * Real.pi * (t / (2 * Real.pi)) = t := mul_div_cancel₀ t hp
  have hx : k.toPeriodOne.curve i (t / (2 * Real.pi)) = γ 0 := by
    rw [hi, Link.toPeriodOne_curve, hs]
  have hd : deriv (k.toPeriodOne.curve i) (t / (2 * Real.pi)) =
      (2 * Real.pi) • deriv (k i) t := by
    show deriv (fun s => k i (2 * Real.pi * s)) _ = _
    rw [Link.deriv_curve_comp_const_mul, hs]
  rw [hx] at hxU hh0 hdh
  rw [hd] at hdh
  set v : EuclideanSpace ℝ (Fin 3) := deriv (k i) t
  set ν : EuclideanSpace ℝ (Fin 3) := F.normal (γ 0)
  set c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (ν.ofLp ⨯₃ v.ofLp)
  have hdh' : 0 < fderiv ℝ h (γ 0) c := by
    have e : WithLp.toLp 2 (ν.ofLp ⨯₃ ((2 * Real.pi) • v).ofLp) = (2 * Real.pi) • c := by
      simp [c, map_smul, WithLp.toLp_smul]
    rw [e, map_smul, smul_eq_mul] at hdh
    exact pos_of_mul_pos_right hdh (by positivity)
  have hhd : HasFDerivAt h (fderiv ℝ h (γ 0)) (γ 0) :=
    ((hh.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)).hasFDerivAt
  have hle : ∀ y ∈ F.carrier ∩ U, 0 ≤ h y := fun y hy => (he.subset hy).2.2
  -- the curves of the surface through the point
  have hmin : ∀ (δ : ℝ → EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 3)),
      δ 0 = γ 0 → (∀ s, 0 ≤ s → δ s ∈ F.carrier) → HasDerivWithinAt δ u (Ici 0) 0 →
      0 ≤ fderiv ℝ h (γ 0) u := by
    intro δ u hδ0 hδ hu
    have hcomp : HasDerivWithinAt (fun s => h (δ s)) (fderiv ℝ h (γ 0) u) (Ici 0) 0 :=
      hhd.comp_hasDerivWithinAt_of_eq 0 hu hδ0.symm
    have hloc : IsLocalMinOn (fun s => h (δ s)) (Ici 0) 0 := by
      show ∀ᶠ s in 𝓝[Ici 0] 0, h (δ 0) ≤ h (δ s)
      filter_upwards [hu.continuousWithinAt.preimage_mem_nhdsWithin
        (hU.mem_nhds (hδ0 ▸ hxU)), self_mem_nhdsWithin] with s hsU hs0
      rw [hδ0, hh0]
      exact hle _ ⟨hδ s hs0, hsU⟩
    have h1 := hloc.hasFDerivWithinAt_nonneg hcomp.hasFDerivWithinAt (y := (1 : ℝ))
      (mem_posTangentConeAt_of_segment_subset (by
        rw [zero_add, segment_eq_Icc zero_le_one]
        exact Icc_subset_Ici_self))
    simpa using h1
  have hv : HasDerivAt (k i) v t :=
    ((k.contDiff i).differentiable (by simp) t).hasDerivAt
  have hmem : ∀ s, k i s ∈ F.carrier := fun s => F.image_subset (by
    rw [Link.image_toPeriodOne]
    exact k.apply_mem_carrier i s)
  have h0 : HasDerivWithinAt (fun s => k i (t + s)) v (Ici 0) 0 :=
    ((hv.scomp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add t)
      (by simp)).congr_deriv (by simp)).hasDerivWithinAt
  have h0' : HasDerivWithinAt (fun s => k i (t - s)) (-v) (Ici 0) 0 :=
    ((hv.scomp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_sub t)
      (by simp)).congr_deriv (by simp)).hasDerivWithinAt
  have hv0 : fderiv ℝ h (γ 0) v = 0 := by
    have h1 := hmin _ _ (by simp [hi]) (fun s _ => hmem _) h0
    have h2 := hmin _ _ (by simp [hi]) (fun s _ => hmem _) h0'
    rw [map_neg] at h2
    linarith
  have hvn : ⟪ν, v⟫ = 0 := by
    have h1 := inner_normal_eq_zero F _ _ (fun s _ => hmem _) h0
    rwa [add_zero, ← hi] at h1
  have hwn : ⟪ν, w⟫ = 0 := inner_normal_eq_zero F γ w hγ hw
  have hw0 : 0 ≤ fderiv ℝ h (γ 0) w := hmin γ w rfl hγ hw
  have hnn : ⟪ν, ν⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, F.norm_normal _ (hγ 0 le_rfl), one_pow]
  -- the velocity in the frame of the velocity of the link and the inward direction
  have hdec : ⟪v, v⟫ • w =
      ⟪w, v⟫ • v + (Matrix.of ![w.ofLp, ν.ofLp, v.ofLp]).det • c := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
      at hvn hwn hnn ⊢
    ext j
    fin_cases j <;> simp [c, Matrix.det_fin_three, cross_apply] <;>
      grobner
  have hvv : 0 < ⟪v, v⟫ := real_inner_self_pos.2 (k.deriv_ne_zero i t)
  have key := congrArg (fderiv ℝ h (γ 0)) hdec
  simp only [map_add, map_smul, smul_eq_mul, hv0, mul_zero, zero_add] at key
  exact (mul_nonneg_iff_of_pos_right hdh').1 (key ▸ mul_nonneg hvv.le hw0)

/-- A Seifert surface of the period-one form of a link is an oriented surface of the link, with a
smooth normal field which agrees with its normal on the surface. -/
theorem exists_isOrientedSurface_seifertSurface (F : Canon.SeifertSurface k.toPeriodOne) :
    ∃ ν, IsSeifertMatrix.IsOrientedSurface k F.carrier ν := by
  have hs := isOrientedSpan_seifertSurface F
  obtain ⟨N, hN, hNF⟩ := exists_contDiff_normal_of_charts hs.isCompact.isClosed hs.isSurfaceAt
    hs.isSurfaceWithEdgeAt hs.continuousOn hs.norm_eq_one hs.inner_eq_zero
  refine ⟨N, hs.exists_isOfType_link, hs.isSurfaceAt, hs.isSurfaceWithEdgeAt, hN,
    fun p hp => by rw [hNF p hp]; exact hs.norm_eq_one p hp, fun γ w hγ hw => ?_⟩
  rw [hNF _ (hγ 0 le_rfl)]
  exact ⟨hs.inner_eq_zero γ w hγ hw, fun i t hi => det_nonneg_seifertSurface F γ w hγ hw i t hi⟩

/-- In a connected diagram there are at most as many Seifert circles as one more than the number
of crossings. -/
theorem card_seifertCircle_le {D : Canon.LinkDiagram} {M : Canon.Link}
    (F : Canon.LinkDiagram.ProjectionFrame D M) (hconn : D.toUnorientedDiagram.IsConnected) :
    Nat.card F.SeifertCircle ≤ D.numCrossings + 1 := by
  classical
  let G : SimpleGraph F.SeifertCircle := SimpleGraph.fromRel fun a b =>
    ∃ c, F.endCircle c false = a ∧ F.endCircle c true = b
  have hG : G.Connected := by
    have := F.nonempty_seifertCircle hconn
    refine ⟨fun a b => ?_⟩
    induction F.eqvGen_endCircle hconn a b with
    | rel a b h =>
      by_cases hab : a = b
      · subst hab
        exact .refl _
      · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hab, Or.inl h⟩)
    | refl a => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hsub : G.edgeSet ⊆ range fun c => s(F.endCircle c false, F.endCircle c true) := by
    intro e
    induction e using Sym2.ind with | _ a b => ?_
    intro he
    have hab : G.Adj a b := he
    obtain ⟨-, ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩⟩ := (SimpleGraph.fromRel_adj _ a b).1 hab
    · exact ⟨c, by simp [h1, h2]⟩
    · exact ⟨c, by simp [h1, h2, Sym2.eq_swap]⟩
  have h1 := hG.card_vert_le_card_edgeSet_add_one
  have h2 : Nat.card G.edgeSet ≤ D.numCrossings := by
    refine (Nat.card_mono (finite_range _) hsub).trans ((Finite.card_range_le _).trans ?_)
    simp
  omega

/-- **Seifert's algorithm for a link.**  A link of `ℝ³` with a connected oriented code of `c`
crossings and `s` Seifert circles has an oriented surface of genus `g` with one boundary circle
for each of its `n` components, where `2 g + n + s = c + 2`. -/
theorem exists_isOrientedSurface_seifertCircles
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {D : Diagram.PD} {o : D.Orientation}
    (hD : D.IsDiagramOf o L) (hc : D.IsConnected) :
    ∃ (F : Set (EuclideanSpace ℝ (Fin 3)))
      (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (g : ℕ),
      IsSeifertMatrix.IsOrientedSurface L F ν ∧ Surface.IsOfType F g n 0 ∧
        2 * g + n + Fintype.card (D.Circle (D.seifertResolution o)) = D.numCrossings + 2 := by
  obtain ⟨M, hM, hp⟩ := Diagram.PD.isDiagramOf_iff_represents.1 hD
  obtain ⟨P⟩ := hp.nonempty_frame
  obtain ⟨e, ψ, h, hψ⟩ := (hM.trans P.isIsotopic_bottomLink).symm
  have hconn := hc.toLinkDiagram o
  let S := (P.seifertSurface hconn).map e ψ h hψ
  obtain ⟨ν, hν⟩ := exists_isOrientedSurface_seifertSurface S
  obtain ⟨g, hg⟩ := hν.1
  refine ⟨S.carrier, ν, g, hν, hg, ?_⟩
  -- the first homology is that of discs joined by bands
  let Φ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    { toFun := ψ.toFun 1
      invFun := ψ.invFun 1
      left_inv := ψ.left_inv 1
      right_inv := ψ.right_inv 1
      continuous_toFun := ψ.smooth.continuous.comp (Continuous.prodMk_right 1)
      continuous_invFun := ψ.smooth_inv.continuous.comp (Continuous.prodMk_right 1) }
  have hg' : Surface.IsOfType P.seifertCarrier g n 0 := hg.of_homeomorph (Φ.image _).symm
  have := hg'.locallyPathConnectedSpace
  obtain ⟨x⟩ : Nonempty P.seifertCarrier :=
    (P.seifertSurface hconn).isConnected.nonempty.to_subtype
  obtain ⟨e₁⟩ := (P.isDiscsAndBands hconn).abelianizedFundamentalGroup x
  have hn : 0 < n := S.numComponents_pos
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨e₂⟩ := hg'.nonempty_addEquiv_abelianization x
  have hrank := (e₁.symm.trans e₂).toIntLinearEquiv.finrank_eq
  rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin,
    Nat.card_fin] at hrank
  have hcirc : Nat.card P.SeifertCircle = Fintype.card (D.Circle (D.seifertResolution o)) := by
    rw [P.card_seifertCircle, Diagram.PD.numSeifertCircles_toLinkDiagram, Diagram.PD.card_circle]
  have hle := card_seifertCircle_le P hconn
  rw [hcirc, Diagram.PD.toLinkDiagram_numCrossings] at hrank hle
  omega

end Knot
