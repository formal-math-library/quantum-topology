import Canon.CobordismLow.Framed.Relabelling
import Canon.CobordismLow.Framed.Bordism.Sanity
import Canon.Geometry.Manifold.Bordism.FramedTwo
import Canon.Lemmas.CobordismLow.Arcs
import Canon.Lemmas.CobordismLow.CircleTwistComposite
import Canon.Lemmas.CobordismLow.Companions.StructureBijections
import Canon.Lemmas.CobordismLow.Companions.StructureRelabellings
import Canon.Lemmas.CobordismLow.FrameLines
import Canon.Lemmas.CobordismLow.Transfer.Cell

/-!
# Tests for isomorphisms of framed points and bordisms and for transfers

The exchange of two positive points is an isomorphism and is realised by arcs. The positive and the
negative point, the straight strand and the strand with a turn, and bordisms whose ends are
permuted differently are not isomorphic. A bijection is a framed isomorphism of the sheets over
the plane; a point with a stretched basis has none to the positive one and is joined to it by lines
inverse to each other up to turning angles. A transfer exists, is unique up to isomorphism-isotopy,
and does not change the class along identities.
-/

noncomputable section

namespace CobordismLow.RelabellingSanity

open Set Topology Filter FramedSurface FramedBordism

/-- Framed surfaces carried onto each other by a map that is the identity on them are equal. -/
theorem eq_of_isFramedMap_eqOn {S T : FramedSurface} {f : SurfaceSpace → SurfaceSpace}
    (h : IsFramedMap f S T) (he : EqOn f id S.carrier) (hT : T.carrier ⊆ S.carrier) : S = T :=
  eq_of_isFramedMap (isFramedMap_id S) (h.congr he.symm) (by simp) (by simpa using hT)

/-! ### Bijections -/

/-- The positive and the negative point are not isomorphic: they differ in the second vector. -/
theorem isEmpty_bijection_positive_negative :
    IsEmpty (FramedPoints.positive.Bijection FramedPoints.negative) :=
  ⟨fun e ↦ by
    have h := congrFun (e.frame_toFun (u := 0)
      (by simp [FramedPoints.positive, FramedPoints.singleton])) 1
    have h0 : e.toFun 0 = 0 := by
      simpa [FramedPoints.negative, FramedPoints.singleton] using
        e.mapsTo_toFun (x := 0) (by simp [FramedPoints.positive, FramedPoints.singleton])
    rw [h0] at h
    norm_num [FramedPoints.positive, FramedPoints.negative, FramedPoints.singleton] at h⟩

/-- The bijections of framed points are the framed isomorphisms of their sheets over the plane:
the halation of a point is its plane of heights and times. -/
theorem nonempty_planeMap_sheet_iff {X Y : FramedPoints} :
    Nonempty (PlaneMap X.sheet Y.sheet) ↔ Nonempty (X.Bijection Y) := by
  constructor
  · rintro ⟨P⟩
    have hl : ∀ u, u ∈ X.carrier → P.posInv (0, (0, P.pos (0, (0, u)))) = u := fun u hu ↦
      congrArg (fun q : SurfaceSpace ↦ q.2.2) (P.left_inv (x := (0, (0, u))) hu)
    have hr : ∀ u, u ∈ Y.carrier → P.pos (0, (0, P.posInv (0, (0, u)))) = u := fun u hu ↦
      congrArg (fun q : SurfaceSpace ↦ q.2.2) (P.right_inv (x := (0, (0, u))) hu)
    refine ⟨⟨⟨fun u ↦ ⟨P.pos (0, (0, u)), P.isFramedMap.mapsTo (x := (0, (0, u.1))) u.2⟩,
      fun u ↦ ⟨P.posInv (0, (0, u)), P.isFramedMap_inv.mapsTo (x := (0, (0, u.1))) u.2⟩,
      fun u ↦ Subtype.ext (hl u u.2), fun u ↦ Subtype.ext (hr u u.2)⟩, fun u ↦ funext fun i ↦ ?_⟩⟩
    let q : SurfaceSpace := (0, (0, u.1))
    let L : SurfaceSpace →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × Ambient)).prod
      ((ContinuousLinearMap.fst ℝ ℝ Ambient).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient)))
    have hq : q ∈ X.sheet.carrier := u.2
    have hd : HasFDerivWithinAt L (L.comp (fderivWithin ℝ (overPlane P.pos) X.sheet.carrier q))
        X.sheet.carrier q :=
      (L.hasFDerivAt.comp_hasFDerivWithinAt q
        (P.isFramedMap.differentiableWithinAt hq).hasFDerivWithinAt).congr (fun _ _ ↦ rfl) rfl
    have hv := (X.sheet.isTangentFrame q hq).2.2 i
    have h := (fderivWithin_apply_of_mem_span hd hv).symm.trans
      (fderivWithin_apply_of_mem_span L.hasFDerivWithinAt hv)
    rw [ContinuousLinearMap.comp_apply, P.isFramedMap.fderivWithin_frame hq] at h
    exact h
  · rintro ⟨e⟩
    have key : ∀ {X Y : FramedPoints} (e : X.Bijection Y),
        IsFramedMap (overPlane fun q ↦ e.toFun q.2.2) X.sheet Y.sheet := fun {X Y} e ↦ by
      refine ⟨fun q hq ↦ e.mapsTo_toFun hq, contDiff_fst.contDiffOn.prodMk
        ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk
          (X.contDiffOn_sheet_family (F := fun _ u ↦ e.toFun u) fun _ _ ↦ contDiff_const)),
        fun q hq i ↦ ?_⟩
      have he : (overPlane fun p ↦ e.toFun p.2.2) =ᶠ[𝓝[X.sheet.carrier] q]
          fun p ↦ p + (0, (0, e.toFun q.2.2 - q.2.2)) := by
        filter_upwards [nhdsWithin_le_nhds
          ((sheetChart X.carrier q.2.2 hq).isOpen_source.mem_nhds fun h ↦ h.2 rfl),
          self_mem_nhdsWithin] with p hp hpX
        have : p.2.2 = q.2.2 := by_contra fun h ↦ hp ⟨hpX, h⟩
        simp [overPlane, this, Prod.ext_iff]
      have hd : HasFDerivWithinAt (overPlane fun p ↦ e.toFun p.2.2)
          (ContinuousLinearMap.id ℝ SurfaceSpace) X.sheet.carrier q :=
        ((hasFDerivWithinAt_id q _).add_const _).congr_of_eventuallyEq he (he.self_of_nhdsWithin hq)
      rw [fderivWithin_apply_of_mem_span hd ((X.sheet.isTangentFrame q hq).2.2 i)]
      show X.sheet.frame q i =
        ((Y.frame (e.toFun q.2.2) i).1, ((Y.frame (e.toFun q.2.2) i).2, 0))
      rw [e.frame_toFun hq]
      rfl
    exact ⟨⟨_, _, key e, key e.symm,
      fun q hq ↦ by simp [overPlane, e.symm_toFun_toFun (u := q.2.2) hq],
      fun q hq ↦ by simp [overPlane, e.toFun_symm_toFun (u := q.2.2) hq]⟩⟩

/-- A point with a stretched basis is joined to the positive point by lines that are inverse to
each other up to turning angles, though no bijection keeps the bases: a path of bases is a
bordism and no isomorphism over the plane. -/
theorem exists_inverse_lines_stretched (hv : LinearIndependent ℝ ![((2 : ℝ), (0 : ℝ)), (0, 1)]) :
    (∃ (M : FramedBordism FramedPoints.positive (FramedPoints.singleton 0 ![(2, 0), (0, 1)] hv))
        (N : FramedBordism (FramedPoints.singleton 0 ![(2, 0), (0, 1)] hv) FramedPoints.positive),
      (∃ ψ, IsTurningAngle (cylinder FramedPoints.positive 2 zero_le_two) (M.comp N) ψ) ∧
        ∃ ψ, IsTurningAngle (cylinder (FramedPoints.singleton 0 ![(2, 0), (0, 1)] hv) 2 zero_le_two)
          (N.comp M) ψ) ∧
      IsEmpty (FramedPoints.positive.Bijection
        (FramedPoints.singleton 0 ![(2, 0), (0, 1)] hv)) := by
  refine ⟨FramedPoints.exists_inverse_lines rfl (C := fun _ ↦ ![![2, 0], ![0, 1]])
    (fun u _ ↦ by norm_num [det2]) (fun u hu ↦ ?_), ⟨fun e ↦ ?_⟩⟩
  · funext i
    fin_cases i <;>
      simp_all [recombine, FramedPoints.positive, FramedPoints.singleton, Fin.sum_univ_two]
  · have hm : (0 : Ambient) ∈ FramedPoints.positive.carrier := by
      simp [FramedPoints.positive, FramedPoints.singleton]
    have h := congrFun (e.frame_toFun hm) 0
    rw [show e.toFun 0 = 0 by simpa [FramedPoints.singleton] using e.mapsTo_toFun hm] at h
    norm_num [FramedPoints.positive, FramedPoints.singleton] at h

/-- The positive point has no symmetry but the identity. -/
theorem bijection_positive_eq_refl (e : FramedPoints.positive.Bijection FramedPoints.positive) :
    e = .refl _ := by
  refine FramedPoints.Bijection.ext_toFun fun u hu ↦ ?_
  have hu' := e.mapsTo_toFun hu
  simp [FramedPoints.positive, FramedPoints.singleton] at hu hu'
  rw [FramedPoints.Bijection.toFun_refl, hu]
  rw [hu] at hu'
  exact hu'

/-- Isomorphic framed 0-manifolds have equally many points. -/
theorem card_eq {X Y : FramedPoints} (e : X.Bijection Y) : X.carrier.card = Y.carrier.card := by
  simpa using Fintype.card_congr e.toEquiv

/-- Two positive points can be exchanged. -/
theorem braid_ne_refl :
    FramedPoints.Bijection.braid FramedPoints.positive FramedPoints.positive ≠ .refl _ := fun h ↦ by
  have hu : pointTag 0 (0 : Ambient) ∈
      (FramedPoints.positive.disjUnion FramedPoints.positive).carrier :=
    FramedPoints.pointTag_zero_mem_iff.2 (by simp [FramedPoints.positive, FramedPoints.singleton])
  have := congrArg (fun e ↦ FramedPoints.Bijection.toFun e (pointTag 0 0)) h
  simp only [FramedPoints.Bijection.toFun_braid hu, FramedPoints.Bijection.toFun_refl] at this
  simp [braidPoint, splitPoint_left] at this
  exact pointTag_ne one_ne_zero _ _ this

/-! ### Isomorphisms over the plane and of bordisms -/

/-- The sheets of the positive and of the negative point are not isomorphic over the plane. -/
theorem isEmpty_planeMap_positive_negative :
    IsEmpty (PlaneMap FramedPoints.positive.sheet FramedPoints.negative.sheet) :=
  ⟨fun P ↦ by
    have he : EqOn (overPlane P.pos) id FramedPoints.positive.sheet.carrier := fun q hq ↦ by
      have h := P.isFramedMap.mapsTo hq
      simp [FramedPoints.sheet, FramedPoints.positive, FramedPoints.negative,
        FramedPoints.singleton, overPlane] at h hq ⊢
      rw [h, ← hq]
    have h := congrArg (fun S ↦ FramedSurface.frame S (0, (0, 0)) 1) <| eq_of_isFramedMap_eqOn
      P.isFramedMap he fun q hq ↦ by
        simpa [FramedPoints.sheet, FramedPoints.positive, FramedPoints.negative,
          FramedPoints.singleton] using hq
    simp [FramedPoints.sheet, FramedPoints.positive, FramedPoints.negative,
      FramedPoints.singleton] at h
    norm_num at h⟩

/-- An isomorphism over the plane is injective: two positive sheets do not fold onto one. -/
theorem isEmpty_planeMap_fold :
    IsEmpty (PlaneMap (FramedPoints.positive.disjUnion FramedPoints.positive).sheet
      FramedPoints.positive.sheet) :=
  ⟨fun P ↦ by
    have hmem : ∀ i : ℝ, i = 0 ∨ i = 1 → ((0, (0, pointTag i 0)) : SurfaceSpace) ∈
        (FramedPoints.positive.disjUnion FramedPoints.positive).sheet.carrier := by
      rintro i (rfl | rfl)
      · exact (FramedPoints.pointTag_zero_mem_iff (X := FramedPoints.positive)
          (Y := FramedPoints.positive)).2 (by simp [FramedPoints.positive, FramedPoints.singleton])
      · exact (FramedPoints.pointTag_one_mem_iff (X := FramedPoints.positive)
          (Y := FramedPoints.positive)).2 (by simp [FramedPoints.positive, FramedPoints.singleton])
    have h0 := P.isFramedMap.mapsTo (hmem 0 (.inl rfl))
    have h1 := P.isFramedMap.mapsTo (hmem 1 (.inr rfl))
    simp [FramedPoints.sheet, FramedPoints.positive, FramedPoints.singleton, overPlane] at h0 h1
    have h := (P.left_inv (hmem 0 (.inl rfl))).symm.trans
      ((congrArg (overPlane P.posInv) (by simp [overPlane, h0, h1])).trans
        (P.left_inv (hmem 1 (.inr rfl))))
    exact pointTag_ne zero_ne_one _ _ (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).2⟩

/-- An isomorphism over the plane reaches every point: no sheet is part of a larger one. -/
theorem isEmpty_planeMap_into :
    IsEmpty (PlaneMap FramedPoints.positive.sheet
      (FramedPoints.positive.disjUnion FramedPoints.positive).sheet) :=
  ⟨fun P ↦ by
    have hmem : ∀ i : ℝ, i = 0 ∨ i = 1 → ((0, (0, pointTag i 0)) : SurfaceSpace) ∈
        (FramedPoints.positive.disjUnion FramedPoints.positive).sheet.carrier := by
      rintro i (rfl | rfl)
      · exact (FramedPoints.pointTag_zero_mem_iff (X := FramedPoints.positive)
          (Y := FramedPoints.positive)).2 (by simp [FramedPoints.positive, FramedPoints.singleton])
      · exact (FramedPoints.pointTag_one_mem_iff (X := FramedPoints.positive)
          (Y := FramedPoints.positive)).2 (by simp [FramedPoints.positive, FramedPoints.singleton])
    have h0 := P.isFramedMap_inv.mapsTo (hmem 0 (.inl rfl))
    have h1 := P.isFramedMap_inv.mapsTo (hmem 1 (.inr rfl))
    simp [FramedPoints.sheet, FramedPoints.positive, FramedPoints.singleton, overPlane] at h0 h1
    have h := (P.right_inv (hmem 0 (.inl rfl))).symm.trans
      ((congrArg (overPlane P.pos) (by simp [overPlane, h0, h1])).trans
        (P.right_inv (hmem 1 (.inr rfl))))
    exact pointTag_ne zero_ne_one _ _ (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).2⟩

/-- The strand with a turn and the straight strand have the same points but are not isomorphic:
an isomorphism preserves the framing exactly. -/
theorem isEmpty_relabelling_twist
    (e e' : FramedPoints.positive.Bijection FramedPoints.positive) :
    IsEmpty (Relabelling e e' (Models.twist 1) (Models.twist 0)) :=
  ⟨fun r ↦ by
    have hc := BordismSanity.twist_ne.1
    have he : EqOn (overPlane fun q ↦ r.pos q.2) id (Models.twist 1).toSurface.carrier :=
      fun q hq ↦ by
        have h := r.isFramedMap.mapsTo hq
        have h' := Models.mem_twistSurface.1 hq
        have h'' := Models.mem_twistSurface.1 h
        simp [overPlane] at h'' ⊢
        rw [h'', ← h']
    exact BordismSanity.twist_ne.2
      (FramedBordism.ext rfl (eq_of_isFramedMap_eqOn r.isFramedMap he hc.ge))⟩

/-- An identity bordism is isomorphic to itself only over the same bijection at both ends. -/
theorem isEmpty_relabelling_id_of_ne {X : FramedPoints} (e : X.Bijection X)
    (he : e ≠ .refl X) :
    IsEmpty (Relabelling (.refl X) e (FramedBordism.id X) (FramedBordism.id X)) :=
  ⟨fun r ↦ he <| FramedPoints.Bijection.ext_toFun fun u hu ↦ by
    obtain ⟨δ, hδ, h⟩ := r.exists_collar
    have hq : ((0, (0, u)) : SurfaceSpace) ∈ (FramedBordism.id X).toSurface.carrier := hu
    exact ((h _ hq).2 (show (FramedBordism.id X).length - δ < (0 : ℝ) by simp [hδ])).symm.trans
      ((h _ hq).1 hδ)⟩

/-- An isomorphism keeps the length. -/
theorem isEmpty_relabelling_length :
    IsEmpty (Relabelling (.refl FramedPoints.positive) (.refl FramedPoints.positive)
      (FramedBordism.id FramedPoints.positive) (Models.twist 0)) :=
  ⟨fun r ↦ zero_ne_one r.length_eq⟩

/-- Every bordism is isomorphic to itself. -/
theorem exists_relabelling_refl {X Y : FramedPoints} (M : FramedBordism X Y) :
    Nonempty (Relabelling (.refl X) (.refl Y) M M) :=
  ⟨.refl M⟩

/-- Over any bijection the sheet of length one is isomorphic to some bordism, such as the arcs
that join each point to its image: the two ends may be moved differently. -/
theorem exists_relabelling_permuted {X X' : FramedPoints} (e : X.Bijection X') :
    ∃ M : FramedBordism X X',
      Nonempty (Relabelling (.refl X) e (cylinder X 1 zero_le_one) M) :=
  ⟨_, ⟨.arcs e⟩⟩

/-- An isomorphism out of a sheet is the bijection of the sources at all times. -/
theorem pos_eq_of_sheet {X X' : FramedPoints} {e e' : X.Bijection X'} {L : ℝ} {hL : 0 ≤ L}
    (r : Relabelling e e' (cylinder X L hL) (cylinder X' L hL)) (t : ℝ) {u : Ambient}
    (hu : u ∈ X.carrier) : r.pos (t, u) = e.toFun u :=
  r.pos_eq_of_cylinder hu

/-! ### Transfers -/

variable {X X' Y Y' : FramedPoints} {e : X.Bijection X'} {e' : Y.Bijection Y'}
  {M N : FramedBordism X Y} {M' N' : FramedBordism X' Y'}

/-- Every framed 2-bordism has a transfer, and it has one class. -/
theorem exists_unique_transfer (r : Relabelling e e' M M') (r' : Relabelling e e' N N')
    (S : FramedTwoBordism M N) : ∃ T, FramedTwoBordism.IsTransfer r r' S T ∧
      ∀ T', FramedTwoBordism.IsTransfer r r' S T' → T.IsEquivalent T' :=
  (FramedTwoBordism.exists_isTransfer r r' S).imp fun _ hT ↦
    ⟨hT, fun _ hT' ↦ hT.isEquivalent hT' (.refl S.toSurface)⟩

/-- The transfer of a cylinder is a cylinder. -/
theorem isTransfer_cylinder (r : Relabelling e e' M M') :
    FramedTwoBordism.IsTransfer r r (FramedTwoBordism.id M) (FramedTwoBordism.id M') :=
  FramedTwoBordism.isTransfer_id r

/-- Along identities a transfer does not change the class: the cylinder on a circle whose framing
makes a full turn is not a transfer of the straight one. -/
theorem not_isTransfer_fullTwist :
    ¬ FramedTwoBordism.IsTransfer (Relabelling.refl TwistedCylinder.circle)
      (Relabelling.refl TwistedCylinder.circle) (FramedTwoBordism.id TwistedCylinder.circle)
      (TwistedCylinder.fullTwist 1) := fun h ↦
  TwistedCylinder.not_isEquivalent_fullTwist one_ne_zero
    (h.isEquivalent (FramedTwoBordism.isTransfer_id _) (.refl _))

/-- A transfer of cylinders moves each point of the first relabelling to that of the second along
a path in the curve: it follows the first far below and the second far above. -/
theorem joinedIn_of_isTransfer {r : Relabelling e e' M M'} {r' : Relabelling e e' M M'}
    (h : FramedTwoBordism.IsTransfer r r' (FramedTwoBordism.id M) (FramedTwoBordism.id M'))
    {p : ℝ × Ambient} (hp : ((0, p) : SurfaceSpace) ∈ M.toSurface.carrier) :
    JoinedIn (Prod.snd '' M'.toSurface.carrier) (p.1, r.pos p) (p.1, r'.pos p) := by
  obtain ⟨P, R, δ, hδ, hP⟩ := h
  have hγ : ∀ s, ((s, p) : SurfaceSpace) ∈ M.toSurface.carrier := fun s ↦
    (M.mem_carrier_iff_zero (s, p)).2 hp
  have hc : Continuous fun s ↦ (overPlane P.pos (s, p)).2 :=
    continuous_snd.comp (P.isFramedMap.contDiffOn.continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const) hγ)
  refine (((convex_uIcc (-|R| - 1) (|R| + 1)).isPathConnected nonempty_uIcc).image hc).joinedIn _
    ⟨-|R| - 1, left_mem_uIcc, ?_⟩ _ ⟨|R| + 1, right_mem_uIcc, ?_⟩ |>.mono ?_
  · have e₁ := (hP _ (hγ (-|R| - 1))).2.2.1 (show -|R| - 1 < -R by linarith [le_abs_self R])
    simp [overPlane, e₁]
  · have e₂ := (hP _ (hγ (|R| + 1))).2.2.2 (show R < |R| + 1 by linarith [le_abs_self R])
    simp [overPlane, e₂]
  · rintro _ ⟨s, -, rfl⟩
    exact ⟨_, P.isFramedMap.mapsTo (hγ s), rfl⟩

/-- An isomorphism of bordisms is onto: one TwistedCylinder.circle is no part of two. -/
theorem isEmpty_relabelling_into (e e' : FramedPoints.empty.Bijection
      (FramedPoints.empty.disjUnion FramedPoints.empty)) :
    IsEmpty (Relabelling e e' TwistedCylinder.circle
      (TwistedCylinder.circle.disjUnion TwistedCylinder.circle)) :=
  ⟨fun r ↦ by
    have hmem : ∀ i : ℝ, i = 0 ∨ i = 1 → surfaceTag i (TwistedCylinder.line 0) ∈
        (TwistedCylinder.circle.disjUnion TwistedCylinder.circle).toSurface.carrier := by
      rintro i (rfl | rfl)
      · exact (surfaceTag_mem_disjUnion_left _ _).2 (TwistedCylinder.line_mem 0)
      · exact (surfaceTag_mem_disjUnion_right _ _).2 (TwistedCylinder.line_mem 0)
    have key : ∀ q ∈ TwistedCylinder.circle.toSurface.carrier, q.1 = (0 : ℝ) → q.2.1 = 3 →
        q = TwistedCylinder.line 0 := fun q hq h1 h2 ↦ by
      obtain ⟨ha, hb⟩ := (show q ∈ TwistedCylinder.cylinderSet from hq)
      have hz : axisCoord 0 q.2.2 = 0 := by
        rw [h2] at ha; nlinarith
      rw [hz, zero_smul] at hb
      exact Prod.ext h1 (Prod.ext h2 hb)
    have g0 := key _ (r.isFramedMap_inv.mapsTo (hmem 0 (.inl rfl))) rfl rfl
    have g1 := key _ (r.isFramedMap_inv.mapsTo (hmem 1 (.inr rfl))) rfl rfl
    have h := (r.right_inv (hmem 0 (.inl rfl))).symm.trans
      ((congrArg (overPlane fun q ↦ r.pos q.2) (g0.trans g1.symm)).trans
        (r.right_inv (hmem 1 (.inr rfl))))
    exact pointTag_ne zero_ne_one _ _ (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).2⟩

/-- An isomorphism of bordisms is injective: two circles do not fold onto one. -/
theorem isEmpty_relabelling_fold (e e' : (FramedPoints.empty.disjUnion FramedPoints.empty).Bijection
      FramedPoints.empty) :
    IsEmpty (Relabelling e e' (TwistedCylinder.circle.disjUnion TwistedCylinder.circle)
        TwistedCylinder.circle) :=
  ⟨fun r ↦ by
    have hmem : ∀ i : ℝ, i = 0 ∨ i = 1 → surfaceTag i (TwistedCylinder.line 0) ∈
        (TwistedCylinder.circle.disjUnion TwistedCylinder.circle).toSurface.carrier := by
      rintro i (rfl | rfl)
      · exact (surfaceTag_mem_disjUnion_left _ _).2 (TwistedCylinder.line_mem 0)
      · exact (surfaceTag_mem_disjUnion_right _ _).2 (TwistedCylinder.line_mem 0)
    have key : ∀ q ∈ TwistedCylinder.circle.toSurface.carrier, q.1 = (0 : ℝ) → q.2.1 = 3 →
        q = TwistedCylinder.line 0 := fun q hq h1 h2 ↦ by
      obtain ⟨ha, hb⟩ := (show q ∈ TwistedCylinder.cylinderSet from hq)
      have hz : axisCoord 0 q.2.2 = 0 := by
        rw [h2] at ha; nlinarith
      rw [hz, zero_smul] at hb
      exact Prod.ext h1 (Prod.ext h2 hb)
    have g0 := key _ (r.isFramedMap.mapsTo (hmem 0 (.inl rfl))) rfl rfl
    have g1 := key _ (r.isFramedMap.mapsTo (hmem 1 (.inr rfl))) rfl rfl
    have h := (r.left_inv (hmem 0 (.inl rfl))).symm.trans
      ((congrArg (overPlane fun q ↦ r.posInv q.2) (g0.trans g1.symm)).trans
        (r.left_inv (hmem 1 (.inr rfl))))
    exact pointTag_ne zero_ne_one _ _ (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).2⟩

/-- A transfer follows the relabelling of the source far below and that of the target far above. -/
theorem not_isTransfer_braid_refl :
    ¬ FramedTwoBordism.IsTransfer (Relabelling.braid TwistedCylinder.circle TwistedCylinder.circle)
      ((Relabelling.refl (TwistedCylinder.circle.disjUnion TwistedCylinder.circle)).cast
        (FramedPoints.Bijection.ext fun u ↦
            absurd u.2 (by simp [FramedPoints.disjUnion, FramedPoints.empty]))
        (FramedPoints.Bijection.ext fun u ↦
            absurd u.2 (by simp [FramedPoints.disjUnion, FramedPoints.empty])))
      (FramedTwoBordism.id (TwistedCylinder.circle.disjUnion TwistedCylinder.circle))
      (FramedTwoBordism.id (TwistedCylinder.circle.disjUnion TwistedCylinder.circle)) := by
  rintro ⟨P, R, δ, hδ, h⟩
  set γ : ℝ → SurfaceSpace := fun s ↦ surfaceTag 0 (TwistedCylinder.line s) with hγ
  have hmem : ∀ s, γ s ∈
      (FramedTwoBordism.id (TwistedCylinder.circle.disjUnion
        TwistedCylinder.circle)).toSurface.carrier :=
    fun s ↦ (surfaceTag_mem_disjUnion_left _ _).2 (TwistedCylinder.line_mem s)
  set g : ℝ → ℝ := fun s ↦ firstCoord (P.toFun (γ s)).2.2
  have hcγ : Continuous γ := by
    show Continuous fun s : ℝ ↦ ((s, ((3 : ℝ), pointTag 0 (0 : Ambient))) : SurfaceSpace)
    fun_prop
  have hP : Continuous fun s ↦ P.toFun (γ s) :=
    P.isFramedMap.2.1.continuousOn.comp_continuous hcγ hmem
  have hg : Continuous g := firstCoord.continuous.comp (continuous_snd.comp
    (continuous_snd.comp hP))
  have hval : ∀ s, g s = 0 ∨ g s = 1 := fun s ↦ by
    rcases (mem_disjUnion _ _).1 (P.isFramedMap.mapsTo (hmem s)) with ⟨p, -, hp⟩ | ⟨p, -, hp⟩
    · exact Or.inl ((congrArg (fun q : SurfaceSpace ↦ firstCoord q.2.2) hp).symm.trans
        (firstCoord_pointTag _ _))
    · exact Or.inr ((congrArg (fun q : SurfaceSpace ↦ firstCoord q.2.2) hp).symm.trans
        (firstCoord_pointTag _ _))
  have hlo : g (-R - 1) = 1 := by
    have e := (h _ (hmem (-R - 1))).2.2.1 (show -R - 1 < -R by linarith)
    show firstCoord (P.pos (γ (-R - 1))) = 1
    rw [e]
    show firstCoord (braidPoint (pointTag 0 (0 : Ambient))) = 1
    rw [braidPoint, splitPoint_left, firstCoord_pointTag]
  have hhi : g (R + 1) = 0 := by
    have e := (h _ (hmem (R + 1))).2.2.2 (show R < R + 1 by linarith)
    show firstCoord (P.pos (γ (R + 1))) = 0
    rw [e]
    exact firstCoord_pointTag 0 (0 : Ambient)
  obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (f := g) (a := -R - 1) (b := R + 1) hg.continuousOn
    (show (1 / 2 : ℝ) ∈ uIcc (g (-R - 1)) (g (R + 1)) by
      rw [hlo, hhi, uIcc_of_ge zero_le_one]; constructor <;> norm_num)
  rcases hval s with h' | h' <;> rw [hs] at h' <;> norm_num at h'

/-! ### Composition of isomorphisms and of transfers -/

/-- Isomorphisms over the plane form a groupoid. -/
theorem equivalence_planeMap : Equivalence fun S T : FramedSurface ↦ Nonempty (PlaneMap S T) :=
  ⟨fun S ↦ ⟨PlaneMap.refl S⟩,
    fun ⟨P⟩ ↦ ⟨⟨P.posInv, P.pos, P.isFramedMap_inv, P.isFramedMap, P.right_inv, P.left_inv⟩⟩,
    fun ⟨P⟩ ⟨Q⟩ ↦ ⟨P.trans Q⟩⟩

/-- A sheet is carried onto arcs, which are other points as soon as the bijection moves one. -/
theorem exists_planeMap_moved {X Y : FramedPoints} (e : X.Bijection Y)
    (h : X.carrier ≠ Y.carrier) :
    ∃ T : FramedSurface, T.carrier ≠ X.sheet.carrier ∧ Nonempty (PlaneMap X.sheet T) := by
  refine ⟨(arcs e).toSurface, fun hT ↦ h (Finset.ext fun u ↦ ?_),
    ⟨(Relabelling.arcs e).toPlaneMap⟩⟩
  obtain ⟨δ, hδ, -, hY⟩ := (arcs e).exists_collar
  have hq := (hY (0, ((arcs e).length, u))
    (show (arcs e).length - δ < (arcs e).length by linarith)).1
  rw [hT] at hq
  simpa [FramedPoints.sheet] using hq

/-- Relabellings can be inverted and composed, over the inverse and composite bijections. -/
theorem exists_relabelling_symm_trans {X X' X'' Y Y' Y'' : FramedPoints} {e : X.Bijection X'}
    {e' : Y.Bijection Y'} {f : X'.Bijection X''} {f' : Y'.Bijection Y''} {M : FramedBordism X Y}
    {N : FramedBordism X' Y'} {P : FramedBordism X'' Y''} (r : Relabelling e e' M N)
    (s : Relabelling f f' N P) :
    Nonempty (Relabelling e.symm e'.symm N M) ∧
      Nonempty (Relabelling (e.trans f) (e'.trans f') M P) :=
  ⟨⟨r.symm⟩, ⟨r.trans s⟩⟩

/-- Transfers respect vertical composition. -/
theorem transfer_vertical {X X' Y Y' : FramedPoints} {e : X.Bijection X'} {e' : Y.Bijection Y'}
    {L M N : FramedBordism X Y} {L' M' N' : FramedBordism X' Y'} (r : Relabelling e e' L L')
    (r' : Relabelling e e' M M') (r'' : Relabelling e e' N N') (x : L ⟶ M) (y : M ⟶ N) :
    FramedTwoCell.transfer r r'' (CategoryTheory.CategoryStruct.comp x y) =
      CategoryTheory.CategoryStruct.comp (FramedTwoCell.transfer r r' x)
        (FramedTwoCell.transfer r' r'' y) :=
  FramedTwoCell.transfer_comp r r' r'' x y

/-! ### Only the values on the surfaces count -/

/-- The positions of an isomorphism over the plane may be changed at will off the two surfaces:
maps with the same values on them give an isomorphism again. -/
theorem exists_planeMap_of_eqOn {S T : FramedSurface} (P : PlaneMap S T)
    {f g : SurfaceSpace → Ambient} (hf : EqOn f P.pos S.carrier)
    (hg : EqOn g P.posInv T.carrier) : ∃ Q : PlaneMap S T, Q.pos = f ∧ Q.posInv = g := by
  have hf' : EqOn (overPlane f) (overPlane P.pos) S.carrier := fun q hq ↦ by
    simp [overPlane, hf hq]
  have hg' : EqOn (overPlane g) (overPlane P.posInv) T.carrier := fun q hq ↦ by
    simp [overPlane, hg hq]
  exact ⟨⟨f, g, P.isFramedMap.congr hf', P.isFramedMap_inv.congr hg',
    fun q hq ↦ by rw [hf' hq, hg' (P.isFramedMap.mapsTo hq)]; exact P.left_inv hq,
    fun q hq ↦ by rw [hg' hq, hf' (P.isFramedMap_inv.mapsTo hq)]; exact P.right_inv hq⟩,
    rfl, rfl⟩

/-- An isomorphism over the plane is a homeomorphism of the two surfaces that keeps height and
time and is given by the positions of the images. -/
theorem exists_homeomorph_of_planeMap {S T : FramedSurface} (P : PlaneMap S T) :
    ∃ h : S.carrier ≃ₜ T.carrier, ∀ q : S.carrier,
      heightTime (h q : SurfaceSpace) = heightTime (q : SurfaceSpace) ∧
        (h q : SurfaceSpace).2.2 = P.pos q :=
  ⟨⟨⟨fun q ↦ ⟨_, P.isFramedMap.mapsTo q.2⟩, fun q ↦ ⟨_, P.isFramedMap_inv.mapsTo q.2⟩,
      fun q ↦ Subtype.ext (P.left_inv q.2), fun q ↦ Subtype.ext (P.right_inv q.2)⟩,
    (P.isFramedMap.contDiffOn.continuousOn.comp_continuous continuous_subtype_val
      fun q ↦ q.2).subtype_mk _,
    (P.isFramedMap_inv.contDiffOn.continuousOn.comp_continuous continuous_subtype_val
      fun q ↦ q.2).subtype_mk _⟩, fun _ ↦ ⟨rfl, rfl⟩⟩

/-- Isomorphisms with the same values on the first surface have the same inverse on the second. -/
theorem eqOn_posInv_of_eqOn_pos {S T : FramedSurface} (P Q : PlaneMap S T)
    (h : EqOn P.pos Q.pos S.carrier) : EqOn P.posInv Q.posInv T.carrier := fun q hq ↦ by
  have hp := P.isFramedMap_inv.mapsTo hq
  have e : overPlane Q.pos (overPlane P.posInv q) = q :=
    (show overPlane Q.pos (overPlane P.posInv q) = overPlane P.pos (overPlane P.posInv q) from
      congrArg (fun u ↦ ((q.1, (q.2.1, u)) : SurfaceSpace)) (h hp).symm).trans (P.right_inv hq)
  have := Q.left_inv hp
  rw [e] at this
  exact (congrArg (fun p : SurfaceSpace ↦ p.2.2) this).symm

/-- A transfer depends only on the values of isomorphisms over the plane on the surfaces: it is
witnessed by one whose positions vanish away from them as soon as it is witnessed at all, and by
any with the same values on the surface as a witness. -/
theorem isTransfer_iff_values {X X' Y Y' : FramedPoints} {e : X.Bijection X'}
    {e' : Y.Bijection Y'} {M N : FramedBordism X Y} {M' N' : FramedBordism X' Y'}
    {r : Relabelling e e' M M'} {r' : Relabelling e e' N N'} {S : FramedTwoBordism M N}
    {T : FramedTwoBordism M' N'} :
    FramedTwoBordism.IsTransfer r r' S T ↔
      ∃ P : PlaneMap S.toSurface T.toSurface,
        (∀ q ∉ S.toSurface.carrier, P.pos q = 0) ∧ (∀ q ∉ T.toSurface.carrier, P.posInv q = 0) ∧
        ∀ Q : PlaneMap S.toSurface T.toSurface, EqOn Q.pos P.pos S.toSurface.carrier →
          ∃ R, ∃ δ > 0, ∀ q ∈ S.toSurface.carrier,
            (q.2.1 < δ → Q.pos q = e.toFun q.2.2) ∧ (R < q.2.1 → Q.pos q = e'.toFun q.2.2) ∧
              (q.1 < -R → Q.pos q = r.pos q.2) ∧ (R < q.1 → Q.pos q = r'.pos q.2) := by
  classical
  constructor
  · rintro ⟨P, R, δ, hδ, h⟩
    obtain ⟨P', hp, hp'⟩ := exists_planeMap_of_eqOn P
      (f := S.toSurface.carrier.indicator P.pos) (g := T.toSurface.carrier.indicator P.posInv)
      (fun q hq ↦ indicator_of_mem hq _) (fun q hq ↦ indicator_of_mem hq _)
    refine ⟨P', fun q hq ↦ by rw [hp, indicator_of_notMem hq],
      fun q hq ↦ by rw [hp', indicator_of_notMem hq], fun Q hQ ↦ ⟨R, δ, hδ, fun q hq ↦ ?_⟩⟩
    rw [hQ hq, hp, indicator_of_mem hq]
    exact h q hq
  · rintro ⟨P, -, -, h⟩
    obtain ⟨R, δ, hδ, h'⟩ := h P fun _ _ ↦ rfl
    exact ⟨P, R, δ, hδ, h'⟩

/-- Relabellings, too, may be changed at will away from the bordisms. -/
theorem exists_relabelling_of_eqOn {X X' Y Y' : FramedPoints} {e : X.Bijection X'}
    {e' : Y.Bijection Y'} {M : FramedBordism X Y} {N : FramedBordism X' Y'}
    (r : Relabelling e e' M N) {f g : ℝ × Ambient → Ambient}
    (hf : ∀ q ∈ M.toSurface.carrier, f q.2 = r.pos q.2)
    (hg : ∀ q ∈ N.toSurface.carrier, g q.2 = r.posInv q.2) :
    ∃ s : Relabelling e e' M N, s.pos = f ∧ s.posInv = g := by
  have hf' : EqOn (overPlane fun q ↦ f q.2) (overPlane fun q ↦ r.pos q.2) M.toSurface.carrier :=
    fun q hq ↦ by simp [overPlane, hf q hq]
  have hg' : EqOn (overPlane fun q ↦ g q.2) (overPlane fun q ↦ r.posInv q.2)
      N.toSurface.carrier := fun q hq ↦ by simp [overPlane, hg q hq]
  obtain ⟨δ, hδ, h⟩ := r.exists_collar
  exact ⟨⟨f, g, r.isFramedMap.congr hf', r.isFramedMap_inv.congr hg',
    fun q hq ↦ by rw [hf' hq, hg' (r.isFramedMap.mapsTo hq)]; exact r.left_inv hq,
    fun q hq ↦ by rw [hg' hq, hf' (r.isFramedMap_inv.mapsTo hq)]; exact r.right_inv hq,
    r.length_eq, δ, hδ, fun q hq ↦ by rw [hf q hq]; exact h q hq⟩, rfl, rfl⟩

/-! ### Points with orthonormal frames -/

open Bordism

/-- The columns of an orthogonal matrix, as vectors of the plane of heights and times. -/
def columns (F : Matrix.orthogonalGroup (Fin 2) ℝ) (i : Fin 2) : ℝ × ℝ :=
  ((F : Matrix (Fin 2) (Fin 2) ℝ) 0 i, (F : Matrix (Fin 2) (Fin 2) ℝ) 1 i)

/-- An orthogonal matrix is known by its columns. -/
theorem injective_columns : Function.Injective columns := fun F G h ↦ Subtype.ext <| by
  ext i j
  fin_cases i
  · exact congrArg Prod.fst (congrFun h j)
  · exact congrArg Prod.snd (congrFun h j)

/-- The columns of an orthogonal matrix are a basis. -/
theorem linearIndependent_columns (F : Matrix.orthogonalGroup (Fin 2) ℝ) :
    LinearIndependent ℝ (columns F) := by
  have h := (Matrix.mem_orthogonalGroup_iff' _ _).1 F.2
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h11 := congrFun (congrFun h 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h11
  rw [show columns F = ![columns F 0, columns F 1] from funext fun i ↦ by fin_cases i <;> rfl,
    LinearIndependent.pair_iff]
  intro s t hst
  simp [columns, Prod.ext_iff] at hst
  obtain ⟨h₁, h₂⟩ := hst
  constructor <;> grind

/-- A bijection of the points which carries each orthonormal frame to its columns. -/
def Realises (P : OrthoFramedPoints (Fin 2)) (X : FramedPoints) (φ : P.carrier ≃ X.carrier) :
    Prop :=
  ∀ p, X.frame (φ p) = columns (P.frame p)

/-- Points with orthonormal frames are framed points. -/
theorem exists_realises (P : OrthoFramedPoints (Fin 2)) : ∃ X φ, Realises P X φ := by
  classical
  let f : P.carrier ↪ Ambient :=
    ⟨fun p ↦ pointTag ((Fintype.equivFin P.carrier p : ℕ) : ℝ) 0, fun p q h ↦ by
      have := congrArg firstCoord h
      simp [firstCoord_pointTag] at this
      exact (Fintype.equivFin _).injective (Fin.ext this)⟩
  let X : FramedPoints :=
    { carrier := Finset.univ.map f
      frame := Function.extend f (fun p ↦ columns (P.frame p)) 0
      linearIndependent := fun x hx ↦ by
        obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 hx
        rw [f.injective.extend_apply]
        exact linearIndependent_columns _
      frame_eq_zero := fun x hx ↦ Function.extend_apply' _ _ _ fun ⟨p, hp⟩ ↦
        hx (Finset.mem_map.2 ⟨p, Finset.mem_univ p, hp⟩) }
  refine ⟨X, Equiv.ofBijective (fun p ↦ ⟨f p, by simp [X]⟩)
    ⟨fun p q h ↦ f.injective (congrArg Subtype.val h), fun x ↦ ?_⟩,
    fun p ↦ f.injective.extend_apply (fun p ↦ columns (P.frame p)) 0 p⟩
  obtain ⟨p, -, hp⟩ := Finset.mem_map.1 x.2
  exact ⟨p, Subtype.ext hp⟩

/-- Isomorphisms of points with orthonormal frames are the bijections of their framed points. -/
theorem exists_equiv_iso_bijection {P Q : OrthoFramedPoints (Fin 2)} {X Y : FramedPoints}
    {φ : P.carrier ≃ X.carrier} {ψ : Q.carrier ≃ Y.carrier} (hφ : Realises P X φ)
    (hψ : Realises Q Y ψ) :
    ∃ E : P.Iso Q ≃ X.Bijection Y, ∀ i p, (E i).toEquiv (φ p) = ψ (i.equiv p) :=
  ⟨{ toFun := fun i ↦ ⟨φ.symm.trans (i.equiv.trans ψ), fun x ↦ by
        obtain ⟨p, rfl⟩ := φ.surjective x
        simp [hψ _, hφ p, i.frame_equiv]⟩
     invFun := fun e ↦ ⟨φ.trans (e.toEquiv.trans ψ.symm), fun p ↦ injective_columns <| by
        rw [← hψ _, ← hφ p]
        simpa using e.frame_toEquiv (φ p)⟩
     left_inv := fun i ↦ by
        obtain ⟨f, hf⟩ := i
        rw [OrthoFramedPoints.Iso.mk.injEq]
        exact Equiv.ext fun p ↦ by simp
     right_inv := fun e ↦ FramedPoints.Bijection.ext fun x ↦ by simp },
    fun i p ↦ by simp⟩

/-- The positive and the negative orthonormal point are the positive and the negative point. -/
theorem exists_realises_posPoint_negPoint :
    (∃ φ, Realises OrthoFramedPoints.posPoint FramedPoints.positive φ) ∧
      ∃ φ, Realises OrthoFramedPoints.negPoint FramedPoints.negative φ := by
  have hp : ∀ u, u ∈ FramedPoints.positive.carrier ↔ u = 0 := fun u ↦ by
    simp [FramedPoints.positive, FramedPoints.singleton]
  have hn : ∀ u, u ∈ FramedPoints.negative.carrier ↔ u = 0 := fun u ↦ by
    simp [FramedPoints.negative, FramedPoints.singleton]
  refine ⟨⟨⟨fun _ ↦ ⟨0, (hp 0).2 rfl⟩, fun _ ↦ (), fun _ ↦ rfl,
      fun x ↦ Subtype.ext ((hp _).1 x.2).symm⟩, fun p ↦ ?_⟩,
    ⟨⟨fun _ ↦ ⟨0, (hn 0).2 rfl⟩, fun _ ↦ (), fun _ ↦ rfl,
      fun x ↦ Subtype.ext ((hn _).1 x.2).symm⟩, fun p ↦ ?_⟩⟩
  · show FramedPoints.positive.frame 0 = _
    funext i
    fin_cases i <;>
      simp [columns, OrthoFramedPoints.posPoint, FramedPoints.positive, FramedPoints.singleton]
  · show FramedPoints.negative.frame 0 = _
    funext i
    fin_cases i <;>
      simp [columns, OrthoFramedPoints.negPoint, OrthoFramedPoints.dual, reflectLast,
        OrthoFramedPoints.posPoint, FramedPoints.negative, FramedPoints.singleton]

end CobordismLow.RelabellingSanity

end
