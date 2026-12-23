/-
The framings of all legs with negative germs turned into one half turn.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.LegData
import Canon.DefectTQFT.Proofs.FRS.NormalForm.LegLine
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Leg.LineTurn

/-!
# The turns of the legs

Over each boundary insertion with a negative germ a standard framing is fixed along the line of a
collar, in coordinates of the plane across the line.  A diffeomorphism of `X × ℝ` fixing the
double and all points of a carried settled network turns the classes of the framings of these legs
into the standard ones and keeps all other framings.

## Main definitions

* `DefectTQFT.FRS.LegFrame X d π h b`: coordinates and a positive field along the line over `b`.
* `DefectTQFT.FRS.LegFrame.framing`: the standard framing.

## Main results

* `DefectTQFT.FRS.Network.IsSettled.exists_legTurns`: the diffeomorphism.
-/

open CategoryTheory MonoidalCategory Set Filter Function DGGPR Manifold
open RibbonGraphB (level)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- Coordinates around the line over the insertion `b`, with the sign and a field of its positive
side. -/
structure LegFrame (X : WorldSheet k A) (d : X.carrier → ℝ) (π : X.carrier → X.carrier)
    (h : X.carrier → ℝ) (b : X.Bdry) where
  /-- A collar of the boundary. -/
  base : BoundaryCollar X.carrier
  /-- An arc of its base. -/
  arc : ℝ → base.base.carrier
  /-- The coordinate along the arc. -/
  coord : X.carrier → ℝ
  /-- The collar map of depths. -/
  collar : EuclideanHalfSpace 1 × base.base.carrier → X.carrier
  /-- The collar map of heights. -/
  height : EuclideanHalfSpace 1 × base.base.carrier → X.carrier
  /-- The range of the heights. -/
  range : ℝ
  chart : IsCollarLineChart base d π h (X.bdryPt b) arc coord collar height range
  /-- The sign of the positive side. -/
  sign : ℝ
  /-- The field towards the positive side. -/
  field : X.carrier → EuclideanSpace ℝ (Fin 2)
  sign_sq : sign * sign = 1
  continuousOn_field : ∀ a : ℝ → ℝ, Continuous a → ContinuousOn
    (fun u => (⟨collar (halfLineMk u, arc 0), a u • field (collar (halfLineMk u, arc 0))⟩ :
      TangentBundle (𝓡∂ 2) X.carrier)) (Ioo 0 1)
  side : ∀ x, 0 < d x → d x < 1 → π x = X.bdryPt b →
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) d x (field x) = (0 : ℝ) ∧
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) coord x (field x) = sign ∧
    (∀ v : TangentSpace (𝓡∂ 2) x, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) d x v = (0 : ℝ) →
      mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) coord x v = (0 : ℝ) → v = 0) ∧
    ∀ v w : TangentSpace (𝓡∂ 2) x, (0 : ℝ) < mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) d x w →
      mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) coord x w = (0 : ℝ) → (IsPositivePair X.orientation x v w ↔
        (0 : ℝ) < sign * (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) coord x v))

namespace LegFrame

variable {d : X.carrier → ℝ} {π : X.carrier → X.carrier} {h : X.carrier → ℝ} {b : X.Bdry}

omit [RightRigidCategory C] in
/-- Leg frames exist. -/
theorem nonempty (hd : IsCollar d π) (hh : IsBoundaryDefining h) (b : X.Bdry) :
    Nonempty (LegFrame X d π h b) := by
  obtain ⟨c, γ, Y, C, C₀, ε, hL⟩ :=
    exists_isCollarLineChart X.orientation hd hh (X.bdryPt_boundary b)
  obtain ⟨σ, e, hσ, hc, hs⟩ := hL.exists_lineSide X.orientation hd
  exact ⟨⟨c, γ, Y, C, C₀, ε, hL, σ, e, hσ, hc, hs⟩⟩

variable (F : LegFrame X d π h b)

omit [RightRigidCategory C] in
/-- **The standard framing** along the line: downwards up to the depth `1 / 8`, upwards from
`3 / 8` on, between towards the positive side. -/
def framing (x : X.carrier) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  (Real.sin (legAngle (d x)) • F.field x, Real.cos (legAngle (d x)))

omit [RightRigidCategory C] in
theorem framing_of_le {x : X.carrier} (hx : d x ≤ 1 / 8) : F.framing x = (0, -1) := by
  simp [framing, legAngle_of_le hx]

omit [RightRigidCategory C] in
theorem framing_of_ge {x : X.carrier} (hx : 3 / 8 ≤ d x) : F.framing x = (0, 1) := by
  simp [framing, legAngle_of_ge hx]

omit [RightRigidCategory C] in
/-- Across the line the standard framing has the standard angle. -/
theorem planePart_framing {x : X.carrier} (h0 : 0 ≤ d x) (h1 : d x < 1)
    (hπ : π x = X.bdryPt b) : planePart F.coord x (F.framing x) =
      (F.sign * Real.sin (legAngle (d x)), Real.cos (legAngle (d x))) := by
  rcases h0.eq_or_lt with e | hpos
  · let ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) F.coord x
    rw [F.framing_of_le (by linarith), legAngle_of_le (by linarith), Real.sin_pi, mul_zero,
      Real.cos_pi]
    exact Prod.ext (map_zero ℓ) rfl
  · let ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) F.coord x
    have he : ℓ (F.field x) = F.sign := (F.side x hpos h1 hπ).2.1
    refine Prod.ext ?_ rfl
    show ℓ (Real.sin (legAngle (d x)) • F.field x) = _
    rw [map_smul, he, smul_eq_mul, mul_comm]

omit [RightRigidCategory C] in
/-- The standard framing is continuous along a curve of the line. -/
theorem continuousOn_framing (hd : IsCollar d π) {f : ℝ → X.carrier × ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hline : ∀ s ∈ Icc (0 : ℝ) 1,
      d (f s).1 < 1 ∧ π (f s).1 = X.bdryPt b) :
    ContinuousOn (fun s => (⟨f s, F.framing (f s).1⟩ :
      TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ))) (Icc 0 1) := by
  have hg : ContinuousOn (fun s => d (f s).1) (Icc 0 1) :=
    (hd.1.contMDiff.continuous.comp continuous_fst).comp_continuousOn hf
  have h2 : ContinuousOn (fun s => (⟨(f s).2, Real.cos (legAngle (d (f s).1))⟩ :
      TangentBundle 𝓘(ℝ, ℝ) ℝ)) (Icc 0 1) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp_continuousOn
      ((continuous_snd.comp_continuousOn hf).prodMk
        ((Real.continuous_cos.comp contDiff_legAngle.continuous).comp_continuousOn hg))
  have h1 : ContinuousOn (fun s => (⟨(f s).1, Real.sin (legAngle (d (f s).1)) • F.field (f s).1⟩ :
      TangentBundle (𝓡∂ 2) X.carrier)) (Icc 0 1) := fun s hs => by
    have heq : ∀ t ∈ Icc (0 : ℝ) 1,
        (f t).1 = F.collar (halfLineMk (d (f t).1), F.arc 0) := fun t ht =>
      F.chart.eq_of_proj hd (hline t ht).1.le (hline t ht).2
    rcases lt_or_ge (d (f s).1) (1 / 8) with hlt | hge
    · refine (((Bundle.contMDiff_zeroSection ℝ (fun x : X.carrier => TangentSpace (𝓡∂ 2) x)
        (F := EuclideanSpace ℝ (Fin 2)) (IB := 𝓡∂ 2) (n := ∞)).continuous.comp_continuousOn
          (continuous_fst.comp_continuousOn hf)) s hs).congr_of_eventuallyEq_of_mem ?_ hs
      filter_upwards [(hg s hs).eventually (eventually_lt_nhds hlt)] with t ht
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      show Real.sin (legAngle (d (f t).1)) • F.field (f t).1 = 0
      rw [legAngle_of_le ht.le, Real.sin_pi, zero_smul]
    · have hmem : d (f s).1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, (hline s hs).1⟩
      have hc := (F.continuousOn_field _ (Real.continuous_sin.comp contDiff_legAngle.continuous)
        ).continuousAt (isOpen_Ioo.mem_nhds hmem)
      refine (ContinuousAt.comp_continuousWithinAt (f := fun t => d (f t).1) hc
        (hg s hs)).congr_of_eventuallyEq_of_mem ?_ hs
      filter_upwards [self_mem_nhdsWithin] with t ht
      refine Bundle.TotalSpace.ext (heq t ht) (heq_of_eq ?_)
      show Real.sin (legAngle (d (f t).1)) • F.field (f t).1 = _
      exact congrArg (fun y => Real.sin (legAngle (d (f t).1)) • F.field y) (heq t ht)
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓡∂ 2) (M := X.carrier)
    (I' := 𝓘(ℝ, ℝ)) (M' := ℝ) (n := ∞)).continuous.comp_continuousOn (h1.prodMk h2)

end LegFrame

/-- The standard angle stays in `[0, π]`, so its sine is not negative. -/
theorem sin_legAngle_nonneg (u : ℝ) : 0 ≤ Real.sin (legAngle u) :=
  Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le (sub_nonneg.2 (Real.smoothTransition.le_one _)))
    (mul_le_of_le_one_right Real.pi_pos.le (sub_le_self _ (Real.smoothTransition.nonneg _)))

/-- The boundary insertions with negative germs. -/
def negativeGerms (X : WorldSheet k A) : Set X.Bdry :=
  {b | ¬ IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b)}

namespace Network

variable {D : Double X} {M : DecoratedCobordism DecoratedSurface.empty D.surface}
  {N : Network X} {W : X.Bulk → Net.Disc X.carrier} {depth : X.carrier → ℝ}
  {proj : X.carrier → X.carrier}

/-- With deep coupons of the boundary fields the legs end deep. -/
theorem IsBoundaryLeg.half_lt_depth_end {b : X.Bdry} {r : Fin N.graph.ribbons}
    (hb : N.IsBoundaryLeg b r)
    (hdeep : ∀ c, N.IsLineCoupon c → ∀ q ∈ RibbonGraphB.unitSquare,
      1 / 2 < depth (N.plaque c q)) : 1 / 2 < depth (N.strand r 1).1 := by
  obtain ⟨c, hc, hl⟩ := hb
  have hmem := List.mem_of_getElem? hl
  obtain ⟨c', z, hz, hze⟩ :=
    N.exists_plaque_eq_of_not_isFree (b := (r, true)) fun hfr => hfr.2 c false hmem
  obtain ⟨e', top, hl', hs', -⟩ := N.strand_plaque r c' (level true) (by simp [level]) z hz hze
  obtain rfl : e' = true := by cases e' <;> simp [level] at hs' ⊢
  obtain ⟨rfl, -⟩ := eq_of_mem_legs hmem hl'
  rw [show (1 : ℝ) = level true by simp [level], hze]
  exact hdeep c (Or.inl ⟨b, hc⟩) z hz

/-- An insertion has one leg at most. -/
theorem IsSettled.leg_unique (hN : N.IsSettled D depth proj W) {b : X.Bdry}
    {r r' : Fin N.graph.ribbons} (h : N.IsBoundaryLeg b r) (h' : N.IsBoundaryLeg b r') :
    r = r' := by
  obtain ⟨c, hc, hl⟩ := h
  obtain ⟨c', hc', hl'⟩ := h'
  obtain rfl := (hN.boundaryField b).unique hc hc'
  exact congrArg Prod.fst (Option.some.inj (hl.symm.trans hl'))

/-- A vector without parts across the line is along the leg. -/
theorem IsSettled.exists_eq_smul_velocity (hN : N.IsSettled D depth proj W) {b : X.Bdry}
    {r : Fin N.graph.ribbons} (hb : N.IsBoundaryLeg b r)
    (F : LegFrame X depth proj D.height b) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    {v : EuclideanSpace ℝ (Fin 2) × ℝ} (hv : planePart F.coord (N.strand r s).1 v = 0) :
    ∃ γ : ℝ, v = γ • curveVelocity (N.strand r) s := by
  obtain ⟨hmono, hline⟩ := hN.leg_line hb
  have hsI := Ioc_subset_Icc_self hs
  obtain ⟨hv2, -, hvd⟩ := hN.leg_velocity hb hmono
    (fun t ht => ⟨(hline t ht).1.le, (hline t ht).2⟩) hsI
  have hpos : 0 < depth (N.strand r s).1 :=
    lt_of_le_of_ne (hN.isCollar.1.nonneg _) fun h0 => by
      have h1 := (hN.isCollar.1.eq_zero_iff _).1 h0.symm
      rw [← (𝓡∂ 2).compl_interior] at h1
      exact h1 (hN.inside r hb.isPlanar s hs)
  let ℓd : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) depth (N.strand r s).1
  let ℓY : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) F.coord (N.strand r s).1
  have hvY : ℓY (curveVelocity (N.strand r) s).1 = 0 :=
    congrArg Prod.fst (hN.planePart_leg_velocity hb hmono hline F.chart hsI)
  have hd' : 0 < ℓd (curveVelocity (N.strand r) s).1 := hvd
  have hvY' : ℓY v.1 = 0 := congrArg Prod.fst hv
  set l := ℓd v.1 / ℓd (curveVelocity (N.strand r) s).1
  have hz : v.1 - l • (curveVelocity (N.strand r) s).1 = 0 :=
    (F.side _ hpos (hline s hsI).1 (hline s hsI).2).2.2.1
      (v.1 - l • (curveVelocity (N.strand r) s).1 : EuclideanSpace ℝ (Fin 2))
      (show ℓd _ = 0 by rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hd'.ne', sub_self])
      (show ℓY _ = 0 by rw [map_sub, map_smul, hvY', hvY, smul_zero, sub_zero])
  refine ⟨l, Prod.ext (sub_eq_zero.1 hz) ?_⟩
  show v.2 = l • (curveVelocity (N.strand r) s).2
  rw [hv2, smul_zero]
  exact congrArg Prod.snd hv

/-- A diffeomorphism of `X × ℝ` which fixes what a reframing must fix: it preserves the orientation
and the region and fixes the double, the ribbons and the coupons. -/
def IsStill (N : Network X) (D : Double X)
    (Φ : (X.carrier × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (X.carrier × ℝ)) : Prop :=
  (X.orientation.prod realLine).Preserves (X.orientation.prod realLine) Φ ∧
    (∀ p, (Φ p).2 ^ 2 ≤ D.height (Φ p).1 ↔ p.2 ^ 2 ≤ D.height p.1) ∧
    (∀ p, p.2 ^ 2 = D.height p.1 → Φ p = p) ∧
    (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, Φ (N.strand r s) = N.strand r s) ∧
    ∀ c, ∀ q ∈ RibbonGraphB.unitSquare, Φ (N.plaque c q, 0) = (N.plaque c q, 0)

/-- **The turn of one leg**: a diffeomorphism which fixes the network, is the identity near the
other ribbons and turns the framing of the leg into the standard one. -/
theorem IsSettled.exists_legTurn (hN : N.IsSettled D depth proj W) (hM : IsCarried D N M)
    (hdeep : ∀ c, N.IsLineCoupon c → ∀ q ∈ RibbonGraphB.unitSquare,
      1 / 2 < depth (N.plaque c q))
    {b : X.Bdry} {r : Fin N.graph.ribbons} (hb : N.IsBoundaryLeg b r) (hneg : b ∈ negativeGerms X)
    (F : LegFrame X depth proj D.height b) :
    ∃ Φ, N.IsStill D Φ ∧ (∀ r', r' ≠ r → ∀ s ∈ Icc (0 : ℝ) 1, ⇑Φ =ᶠ[𝓝 (N.strand r' s)] id) ∧
      ∀ s ∈ Ioc (0 : ℝ) 1, ∃ β γ : ℝ, 0 < β ∧
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (N.strand r s) (N.framing r s) :
          EuclideanSpace ℝ (Fin 2) × ℝ) =
          β • F.framing (N.strand r s).1 + γ • curveVelocity (N.strand r) s := by
  obtain ⟨hmono, hline⟩ := hN.leg_line hb
  obtain ⟨p, q, hp, hq, hp0, hne, hst, hen, hdir⟩ := hN.exists_legCoords hM hb hneg hmono hline
    F.chart F.sign_sq fun x h0 h1 hπ => (F.side x h0 h1 hπ).2.2
  set f := N.strand r with hf
  set e := depth (f 1).1
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hf0 : depth (f 0).1 = 0 := by
    rw [hf, (hN.leg b r hb).1]
    exact (hN.isCollar.1.eq_zero_iff _).2 (X.bdryPt_boundary b)
  have he : e ∈ Ioo (1 / 2 : ℝ) 1 := ⟨hb.half_lt_depth_end hdeep, (hline 1 h01).1⟩
  -- the segment is the leg
  have hseg : ∀ x, depth x ≤ e → proj x = X.bdryPt b → ∃ s ∈ Icc (0 : ℝ) 1, f s = (x, 0) := by
    intro x hx hπ
    obtain ⟨s, hs, hse⟩ := intermediate_value_Icc zero_le_one
      ((hN.isCollar.1.contMDiff.continuous.comp continuous_fst).comp_continuousOn
        (N.strand_contMDiffOn r).continuousOn)
      (show depth x ∈ Icc (depth (f 0).1) (depth (f 1).1) from
        ⟨hf0.trans_le (hN.isCollar.1.nonneg x), hx⟩)
    refine ⟨s, hs, Prod.ext ?_ (hN.slice r hb.isPlanar s hs)⟩
    have hse' : depth (f s).1 = depth x := hse
    rw [F.chart.eq_of_proj hN.isCollar (hline s hs).1.le (hline s hs).2, hse',
      ← F.chart.eq_of_proj hN.isCollar (hx.trans he.2.le) hπ]
  set Z : Set (X.carrier × ℝ) := ⋃ r' ∈ {r' | r' ≠ r}, N.strand r' '' Icc 0 1
  have hZ : IsClosed Z := ((toFinite {r' : Fin N.graph.ribbons | r' ≠ r}).isCompact_biUnion
    fun r' _ => isCompact_Icc.image_of_continuousOn (N.strand_contMDiffOn r').continuousOn).isClosed
  set S : Set X.carrier := ⋃ c, N.plaque c '' RibbonGraphB.unitSquare
  have hS : IsClosed S := (isCompact_iUnion fun c =>
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (N.plaque_contMDiffOn c).continuousOn).isClosed
  obtain ⟨Φ, hΦ, hreg, hlev, hid, hfixS, hfixL, hturn⟩ := F.chart.exists_lineTurn X.orientation
    hN.isCollar D.isBoundaryDefining he F.sign_sq hp hq hp0 hne hst hen hZ
    (fun x hx hπ hmem => by
      simp only [Z, mem_iUnion] at hmem
      obtain ⟨r', hr', s', hs', hse'⟩ := hmem
      obtain ⟨s, hs, hse⟩ := hseg x hx hπ
      exact hr' (N.strand_injective r' r s' hs' s hs (hse'.trans hse.symm)).1) hS
    (fun x hmem hx hπ => by
      simp only [S, mem_iUnion] at hmem
      obtain ⟨c, z, hz, rfl⟩ := hmem
      obtain ⟨s, hs, hse⟩ := hseg _ hx hπ
      obtain ⟨e', top, -, hse', -⟩ := N.strand_plaque r c s hs z hz hse
      cases e'
      · have h1 := congrArg Prod.fst hse
        rw [hse', show level false = (0 : ℝ) by simp [level]] at h1
        have h2 := (hN.isCollar.1.eq_zero_iff _).1
          (show depth (N.plaque c z) = 0 from (congrArg depth h1).symm.trans hf0)
        rw [← (𝓡∂ 2).compl_interior] at h2
        exact absurd (N.plaque_interior c z hz) h2
      · have h1 := congrArg Prod.fst hse
        rw [hse', show level true = (1 : ℝ) by simp [level]] at h1
        exact congrArg depth h1.symm)
  refine ⟨Φ, ⟨hΦ, hreg, hlev, fun r' s hs => ?_, fun c z hz =>
    hfixS _ (mem_iUnion.2 ⟨c, mem_image_of_mem _ hz⟩)⟩, fun r' hr' s hs =>
      hid _ (mem_iUnion₂.2 ⟨r', hr', mem_image_of_mem _ hs⟩), fun s hs => ?_⟩
  · by_cases hr' : r' = r
    · rw [hr', show N.strand r s = ((f s).1, 0) from Prod.ext rfl (hN.slice r hb.isPlanar s hs)]
      exact hfixL _ (hmono.monotoneOn hs h01 hs.2) (hline s hs).2
    · exact (hid _ (mem_iUnion₂.2 ⟨r', hr', mem_image_of_mem _ hs⟩)).self_of_nhds
  have hsI := Ioc_subset_Icc_self hs
  have hx : f s = ((f s).1, 0) := Prod.ext rfl (hN.slice r hb.isPlanar s hsI)
  have hpos : 0 < depth (f s).1 := hf0 ▸ hmono h00 hsI hs.1
  obtain ⟨β, hβ, hP⟩ := hdir s hsI
  obtain ⟨β', hβ', hT⟩ := hturn _ hpos (hmono.monotoneOn hsI h01 hs.2) (hline s hsI).2 _ β hβ hP
  rw [← hx] at hT
  set v : EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (f s) (N.framing r s)
  obtain ⟨γ, hγ⟩ := hN.exists_eq_smul_velocity hb F hs
    (v := v - β' • F.framing (f s).1) (by
      show planePart F.coord (f s).1 _ = 0
      rw [map_sub, map_smul, hT, F.planePart_framing hpos.le (hline s hsI).1 (hline s hsI).2,
        sub_self])
  exact ⟨β', γ, hβ', (sub_eq_iff_eq_add'.1 hγ)⟩

/-- **The turns of all legs with negative germs.** -/
theorem IsSettled.exists_legTurns (hN : N.IsSettled D depth proj W) (hM : IsCarried D N M)
    (hdeep : ∀ c, N.IsLineCoupon c → ∀ q ∈ RibbonGraphB.unitSquare,
      1 / 2 < depth (N.plaque c q))
    (F : ∀ b, LegFrame X depth proj D.height b) :
    ∃ Φ, N.IsStill D Φ ∧ ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      ((∀ b ∈ negativeGerms X, ¬ N.IsBoundaryLeg b r) →
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (N.strand r s) (N.framing r s) :
          EuclideanSpace ℝ (Fin 2) × ℝ) = N.framing r s) ∧
      ∀ b ∈ negativeGerms X, N.IsBoundaryLeg b r → 0 < s → ∃ β γ : ℝ, 0 < β ∧
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (N.strand r s) (N.framing r s) :
          EuclideanSpace ℝ (Fin 2) × ℝ) =
          β • (F b).framing (N.strand r s).1 + γ • curveVelocity (N.strand r) s := by
  suffices h : ∀ T : Finset X.Bdry, ↑T ⊆ negativeGerms X → ∃ Φ, N.IsStill D Φ ∧
      ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      ((∀ b ∈ T, ¬ N.IsBoundaryLeg b r) →
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (N.strand r s) (N.framing r s) :
          EuclideanSpace ℝ (Fin 2) × ℝ) = N.framing r s) ∧
      ∀ b ∈ T, N.IsBoundaryLeg b r → 0 < s → ∃ β γ : ℝ, 0 < β ∧
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (N.strand r s) (N.framing r s) :
          EuclideanSpace ℝ (Fin 2) × ℝ) =
          β • (F b).framing (N.strand r s).1 + γ • curveVelocity (N.strand r) s by
    obtain ⟨Φ, h1, h2⟩ := h (toFinite (negativeGerms X)).toFinset (by simp)
    exact ⟨Φ, h1, fun r s hs => by simpa using h2 r s hs⟩
  intro T hT
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨Diffeomorph.refl _ _ ∞, ⟨fun p => ?_, fun p => Iff.rfl, fun p _ => rfl,
      fun r s _ => rfl, fun c q _ => rfl⟩, fun r s _ => ⟨fun _ => ?_, fun b hb => ?_⟩⟩
    · exact Orientation.preservesAt_id _ p
    · rw [Diffeomorph.coe_refl, mfderiv_id]
      rfl
    · exact absurd hb (Finset.notMem_empty b)
  | @insert b₀ T hb₀ ih =>
    rw [Finset.coe_insert, insert_subset_iff] at hT
    obtain ⟨Φ, ⟨hp, hreg, hlev, hstr, hpl⟩, hΦ⟩ := ih hT.2
    obtain ⟨r₀, hr₀⟩ := hN.exists_boundaryLeg b₀
    obtain ⟨Ψ, ⟨hp', hreg', hlev', hstr', hpl'⟩, hnear, hΨ⟩ :=
      hN.exists_legTurn hM hdeep hr₀ hT.1 (F b₀)
    let L : ∀ x, EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ := fun x =>
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Ψ x
    have hchain : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Φ.trans Ψ) (N.strand r s)
          (N.framing r s) : EuclideanSpace ℝ (Fin 2) × ℝ) =
        L (N.strand r s) (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (N.strand r s)
          (N.framing r s) : EuclideanSpace ℝ (Fin 2) × ℝ) := fun r s hs => by
      refine (mfderiv_comp_apply (N.strand r s) (Ψ.mdifferentiable (by simp) _)
        (Φ.mdifferentiable (by simp) _) (N.framing r s)).trans ?_
      exact congrArg (fun x => (L x (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ
        (N.strand r s) (N.framing r s)) : EuclideanSpace ℝ (Fin 2) × ℝ)) (hstr r s hs)
    have hLid : ∀ r, r ≠ r₀ → ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, L (N.strand r s) v = v :=
      fun r hr s hs v => by
        show (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Ψ (N.strand r s) v :
          EuclideanSpace ℝ (Fin 2) × ℝ) = v
        rw [(hnear r hr s hs).mfderiv_eq, mfderiv_id]
        rfl
    refine ⟨Φ.trans Ψ, ⟨fun p => (hp' _).comp (hp p) (Ψ.mdifferentiable (by simp) _)
        (Φ.mdifferentiable (by simp) _), fun p => (hreg' _).trans (hreg p),
        fun p h => (congrArg Ψ (hlev p h)).trans (hlev' p h),
        fun r s hs => (congrArg Ψ (hstr r s hs)).trans (hstr' r s hs),
        fun c q hq => (congrArg Ψ (hpl c q hq)).trans (hpl' c q hq)⟩,
      fun r s hs => ⟨fun hr => ?_, fun b hb hbr hs0 => ?_⟩⟩
    · have hr' : r ≠ r₀ := fun e => hr b₀ (Finset.mem_insert_self _ _) (e ▸ hr₀)
      rw [hchain r s hs, (hΦ r s hs).1 fun b hb => hr b (Finset.mem_insert_of_mem hb)]
      exact hLid r hr' s hs _
    rcases Finset.mem_insert.1 hb with rfl | hbT
    · obtain rfl := hN.leg_unique hbr hr₀
      rw [hchain r s hs, (hΦ r s hs).1 fun b' hb' hl => hb₀ (hbr.unique hl ▸ hb')]
      exact hΨ s ⟨hs0, hs.2⟩
    · have hr' : r ≠ r₀ := fun e => hb₀ (hr₀.unique (e ▸ hbr) ▸ hbT)
      obtain ⟨β, γ, hβ, hv⟩ := (hΦ r s hs).2 b hbT hbr hs0
      exact ⟨β, γ, hβ, (hchain r s hs).trans ((hLid r hr' s hs _).trans hv)⟩

end Network

end DefectTQFT.FRS

end
