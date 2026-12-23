/-
Ribbons of a network read in a connecting manifold, running evenly into the marked points.
-/
import Canon.DefectTQFT.Proofs.FRS.Filling.Compare
import Canon.Lemmas.DefectTQFT.Manifold.CurveLift
import Canon.Lemmas.DefectTQFT.Manifold.EvenEnds
import Canon.Lemmas.DefectTQFT.Manifold.HalfLineRate
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Ribbons fitted to a connecting manifold

A network is fitted to a connecting manifold when the classes of its framings are smooth, it lies
in the region, and near each free end its ribbon lies on the collar line of a marked point, framed
on the side of the pushed vector of the mark.  Each of its ribbons is then, up to a change of
parameter and of the framing within its class, the image of a ribbon of the manifold which runs
evenly along the collar into the marks.

## Main definitions

* `DefectTQFT.FRS.IsFitted D W e N`.

## Main results

* `DefectTQFT.FRS.IsFitted.exists_evenRibbon`.
-/

open CategoryTheory MonoidalCategory Set Filter Function DGGPR Manifold Bundle
open RibbonGraphB (level outward unitSquare)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS


variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C]

namespace Double.IsConnectingManifold

variable {A : C} [MonObj A] {X : WorldSheet k A} {D : Double X}
  {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {e : W.carrier → X.carrier × ℝ}

omit [RightRigidCategory C] in
/-- The boundary of a connecting manifold lies over `t² = h`. -/
theorem sq_eq_of_mem_boundary (he : D.IsConnectingManifold W e) {z : W.carrier}
    (hz : z ∈ (𝓡∂ (2 + 1)).boundary W.carrier) : (e z).2 ^ 2 = D.height (e z).1 := by
  rw [W.boundary_eq] at hz
  rcases hz with ⟨p, -, -⟩ | ⟨p, hp, rfl⟩
  · exact isEmptyElim p.2
  · have hp' : p = (halfLineMk 0, p.2) :=
      Prod.ext (halfLine_ext (show halfLineCoord p.1 = halfLineCoord (halfLineMk 0) by
        rw [halfLineCoord_mk, max_self]; exact hp)) rfl
    have h1 : e (W.outCollar p) = D.incl p.2 := by
      rw [hp']
      exact he.outEnd p.2
    rw [h1]
    exact (D.range_incl ▸ mem_range_self p.2 :
      D.incl p.2 ∈ {q : X.carrier × ℝ | q.2 ^ 2 = D.height q.1})

omit [RightRigidCategory C] in
/-- A point over `t² < h` is interior. -/
theorem isInteriorPoint_of_sq_lt (he : D.IsConnectingManifold W e) {z : W.carrier}
    (hz : (e z).2 ^ 2 < D.height (e z).1) : (𝓡∂ (2 + 1)).IsInteriorPoint z :=
  (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint z).2 fun h =>
    hz.ne (he.sq_eq_of_mem_boundary h)

omit [RightRigidCategory C] in
/-- A point of the outgoing end is no interior point. -/
theorem not_isInteriorPoint_outEnd (s : D.surface.surface.carrier) :
    ¬ (𝓡∂ (2 + 1)).IsInteriorPoint (W.outEnd s) := fun h =>
  (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 h
    (show W.outEnd s ∈ (𝓡∂ (2 + 1)).boundary W.carrier by
      rw [W.boundary_eq]
      exact Or.inr ⟨_, show halfLineCoord (halfLineMk 0) = 0 by simp, rfl⟩)

end Double.IsConnectingManifold

variable {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- The vector of the mark `m` pushed to the depth `σ` of the collar of `W`, read in `X × ℝ`. -/
def pushedVec {D : Double X}
    (W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface)
    (e : W.carrier → X.carrier × ℝ) (m : MarkedPoint C D.surface.surface) (σ : ℝ) :
    EuclideanSpace ℝ (Fin 2) × ℝ :=
  mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e (W.outCollar (halfLineMk σ, m.pt))
    (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => W.outCollar (halfLineMk σ, y)) m.pt m.vec)

/-- The network has smooth classes of framings and lies in the region with its free ends at the
marks, on the collar lines and framed on the side of the pushed vectors. -/
structure IsFitted (D : Double X)
    (W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface)
    (e : W.carrier → X.carrier × ℝ) (N : Network X) : Prop where
  exists_smoothFraming : ∀ r, ∃ ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ,
    ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun s => (⟨N.strand r s, ν s⟩ : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ)))
      (Icc 0 1) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∃ β γ : ℝ, 0 < β ∧
      ν s = β • N.framing r s + γ • curveVelocity (N.strand r) s
  mem_region : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).2 ^ 2 ≤ D.height (N.strand r s).1
  mem_open : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (∀ b, N.graph.IsFree (r, b) → s ≠ level b) →
    (N.strand r s).2 ^ 2 < D.height (N.strand r s).1
  free_end : ∀ b, N.graph.IsFree b → ∃ m ∈ D.surface.marks,
    m.colour = N.colouring.ribbon b.1 ∧ m.positive = N.graph.upward b true ∧
    N.strand b.1 (level b.2) = D.incl m.pt ∧
    ∀ᶠ s in 𝓝[Icc 0 1] (level b.2), ∃ σ β γ : ℝ, 0 < β ∧
      N.strand b.1 s = e (W.outCollar (halfLineMk σ, m.pt)) ∧
      N.framing b.1 s = β • pushedVec W e m σ + γ • curveVelocity (N.strand b.1) s
  marks_covered : ∀ m ∈ D.surface.marks, ∃ b, N.graph.IsFree b ∧
    N.strand b.1 (level b.2) = D.incl m.pt

namespace IsFitted

variable {D : Double X}
  {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {e : W.carrier → X.carrier × ℝ} {N : Network X}

/-- The time from the end `b`, an involution of the interval. -/
private def fromEnd (b : Bool) (s : ℝ) : ℝ :=
  if b then 1 - s else s

private theorem fromEnd_zero (b : Bool) : fromEnd b 0 = level b := by
  cases b <;> simp [fromEnd, level]

private theorem abs_sub_level {b : Bool} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |s - level b| = fromEnd b s := by
  cases b
  · simpa [fromEnd, level] using hs.1
  · rw [show |s - level true| = |1 - s| by rw [abs_sub_comm]; simp [level]]
    simpa [fromEnd] using hs.2

private theorem mapsTo_fromEnd (b : Bool) : MapsTo (fromEnd b) (Icc (0 : ℝ) 1) (Icc 0 1) := by
  intro s hs
  cases b <;> simp [fromEnd] <;> constructor <;> linarith [hs.1, hs.2]

private theorem contDiff_fromEnd (b : Bool) : ContDiff ℝ ∞ (fromEnd b) := by
  cases b
  · exact contDiff_id
  · exact contDiff_const.sub contDiff_id

/-- A free end of a ribbon lifted to the manifold has a coordinate along its collar line. -/
theorem exists_endCoord (he : D.IsConnectingManifold W e) (h : IsFitted D W e N)
    (b : Fin N.graph.ribbons × Bool) (hb : N.graph.IsFree b) {T : ℝ → W.carrier}
    (hT : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ T (Icc 0 1))
    (heT : ∀ s ∈ Icc (0 : ℝ) 1, e (T s) = N.strand b.1 s) :
    ∃ m ∈ D.surface.marks, m.colour = N.colouring.ribbon b.1 ∧
      m.positive = N.graph.upward b true ∧ T (level b.2) = W.outEnd m.pt ∧
      ∃ (u : ℝ → ℝ) (η : ℝ), 0 < η ∧ η ≤ 1 ∧ ContDiffOn ℝ ∞ u (Icc 0 η) ∧ u 0 = 0 ∧
        0 < derivWithin u (Icc 0 η) 0 ∧ ∀ σ ∈ Icc 0 η,
          T (fromEnd b.2 σ) = W.outCollar (halfLineMk (u σ), m.pt) ∧
          ∃ β γ : ℝ, 0 < β ∧ N.framing b.1 (fromEnd b.2 σ) =
            β • pushedVec W e m (u σ) +
              γ • curveVelocity (N.strand b.1) (fromEnd b.2 σ) := by
  obtain ⟨m, hm, hcol, hpos, hend, hev⟩ := h.free_end b hb
  have hl : level b.2 ∈ Icc (0 : ℝ) 1 := by cases b.2 <;> simp [level]
  have hTend : T (level b.2) = W.outEnd m.pt :=
    he.injective ((heT _ hl).trans (hend.trans (he.outEnd m.pt).symm))
  refine ⟨m, hm, hcol, hpos, hTend, ?_⟩
  set p₀ : EuclideanHalfSpace 1 × D.surface.surface.carrier := (halfLineMk 0, m.pt)
  have hloc := W.isLocalDiffeomorph_outCollar p₀
  set u : ℝ → ℝ := fun σ => halfLineCoord (hloc.localInverse (T (fromEnd b.2 σ))).1 with hu
  -- the points near the end
  have hcont : Tendsto (fromEnd b.2) (𝓝[Icc 0 1] 0) (𝓝[Icc 0 1] (level b.2)) := by
    have := ((contDiff_fromEnd b.2).continuous.continuousWithinAt (s := Icc (0 : ℝ) 1)
      (x := (0 : ℝ))).tendsto_nhdsWithin (mapsTo_fromEnd b.2)
    rwa [fromEnd_zero] at this
  have hsrc : ∀ᶠ σ in 𝓝[Icc (0 : ℝ) 1] 0, T (fromEnd b.2 σ) ∈ hloc.localInverse.source :=
    hcont.eventually ((hT _ hl).continuousWithinAt.eventually_mem
      (hTend ▸ hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source))
  have hleft : ∀ᶠ p in 𝓝 p₀, hloc.localInverse (W.outCollar p) = p :=
    hloc.localInverse_eventuallyEq_left.mono fun p hp => hp
  obtain ⟨Vn, hVn, hVnleft⟩ := hleft.exists_mem
  have hsmall : ∀ᶠ σ in 𝓝[Icc (0 : ℝ) 1] 0, T (fromEnd b.2 σ) ∈ W.outCollar '' Vn :=
    hcont.eventually ((hT _ hl).continuousWithinAt.eventually_mem
      (hTend ▸ W.isLocalDiffeomorph_outCollar.isOpenMap.image_mem_nhds hVn))
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hcont.eventually hev).and (hsrc.and hsmall))
  set η' := min (η / 2) 1
  have hη' : 0 < η' := lt_min (half_pos hη) one_pos
  have hin : ∀ σ ∈ Icc 0 η', _ := fun σ hσ => hball (a := σ)
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hσ.1]
        linarith [hσ.2, min_le_left (η / 2) 1],
      hσ.1, hσ.2.trans (min_le_right _ _)⟩
  have hmem : ∀ σ ∈ Icc 0 η', fromEnd b.2 σ ∈ Icc (0 : ℝ) 1 := fun σ hσ =>
    mapsTo_fromEnd b.2 ⟨hσ.1, hσ.2.trans (min_le_right _ _)⟩
  have hkey : ∀ σ ∈ Icc 0 η', T (fromEnd b.2 σ) = W.outCollar (halfLineMk (u σ), m.pt) ∧
      ∃ β γ : ℝ, 0 < β ∧ N.framing b.1 (fromEnd b.2 σ) =
        β • pushedVec W e m (u σ) +
          γ • curveVelocity (N.strand b.1) (fromEnd b.2 σ) := fun σ hσ => by
    obtain ⟨⟨σ', β, γ, hβ, hstr, hfr⟩, -, ⟨p, hp, hpT⟩⟩ := hin σ hσ
    have hT' : T (fromEnd b.2 σ) = W.outCollar (halfLineMk σ', m.pt) :=
      he.injective ((heT _ (hmem σ hσ)).trans hstr)
    have hpeq : p = (halfLineMk σ', m.pt) := W.injective_outCollar (hpT.trans hT')
    have huσ : halfLineMk (u σ) = halfLineMk σ' := by
      simp only [hu, ← hpT, hVnleft p hp, halfLineMk_coord]
      rw [hpeq]
    have hvec : pushedVec W e m (u σ) = pushedVec W e m σ' := by
      unfold pushedVec
      rw [huσ]
    exact ⟨huσ ▸ hT', β, γ, hβ, hvec.symm ▸ hfr⟩
  have hus : ContDiffOn ℝ ∞ u (Icc 0 η') := fun σ hσ => by
    have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ (fun σ => T (fromEnd b.2 σ))
        (Icc 0 η') σ :=
      (hT _ (hmem σ hσ)).comp σ ((contDiff_fromEnd b.2).contMDiff σ).contMDiffWithinAt hmem
    have h2 := (hloc.localInverse.contMDiffOn_toFun.contMDiffAt
      (hloc.localInverse.open_source.mem_nhds (hin σ hσ).2.1)).comp_contMDiffWithinAt σ h1
    exact contMDiffWithinAt_iff_contDiffWithinAt.1
      (contMDiff_halfLineCoord.contMDiffAt.comp_contMDiffWithinAt σ
        (contMDiff_fst.contMDiffAt.comp_contMDiffWithinAt σ h2))
  have hu0 : u 0 = 0 := by
    simp only [hu, fromEnd_zero, hTend]
    rw [show W.outEnd m.pt = W.outCollar p₀ from rfl,
      hVnleft p₀ (mem_of_mem_nhds hVn)]
    simp [p₀]
  refine ⟨u, η', hη', min_le_right _ _, hus, hu0, ?_, hkey⟩
  have hd := ((hus.differentiableOn (by simp)) 0 (left_mem_Icc.2 hη'.le)).hasDerivWithinAt
  have hnn : 0 ≤ derivWithin u (Icc 0 η') 0 := by
    have : (𝓝[Ioc 0 η'] (0 : ℝ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hη'.ne]
      exact left_mem_Icc.2 hη'.le
    refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' fun h => lt_irrefl _ h.1).1
      (hd.mono Ioc_subset_Icc_self)) (eventually_nhdsWithin_of_forall fun σ hσ => ?_)
    rw [slope_def_field, hu0, sub_zero, sub_zero]
    exact div_nonneg (halfLineCoord_nonneg _) hσ.1.le
  refine hnn.lt_of_ne fun h0 => ?_
  -- otherwise the ribbon would stand still at its end
  have hstand : curveVelocity (N.strand b.1) (level b.2) = 0 := by
    set L : EuclideanHalfSpace 1 × D.surface.surface.carrier → X.carrier × ℝ := e ∘ W.outCollar
    have hL : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ L :=
      he.contMDiff.comp W.isLocalDiffeomorph_outCollar.contMDiff
    have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (fun σ => L (halfLineMk (u σ), m.pt)) (Icc 0 η') 0 0 := by
      have hu' : HasFDerivWithinAt u (0 : ℝ →L[ℝ] ℝ) (Icc 0 η') 0 := by
        have := hd.hasFDerivWithinAt
        rw [← h0] at this
        exact this.congr_fderiv (by ext; simp)
      have hline := hasMFDerivWithinAt_halfLineMk_prod (I := 𝓡 2) (s := u 0) (hu0.ge) m.pt
      have h2 := hline.comp 0 (hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 hu')
        fun σ hσ => halfLineCoord_nonneg _
      have h3 := (hL.mdifferentiableAt (by simp) (x := (halfLineMk (u 0), m.pt))).hasMFDerivAt
        |>.comp_hasMFDerivWithinAt 0 h2
      refine h3.congr_mfderiv ?_
      refine ContinuousLinearMap.ext fun t => ?_
      exact (congrArg _ (map_zero ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).prod
        (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))))).trans
        (mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) L (halfLineMk (u 0), m.pt)).map_zero
    have h4 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (fun σ => N.strand b.1 (fromEnd b.2 σ)) (Icc 0 η') 0 0 :=
      h1.congr_mono (fun σ hσ => ((heT _ (hmem σ hσ)).symm.trans (congrArg e (hkey σ hσ).1)))
        ((heT _ (hmem 0 (left_mem_Icc.2 hη'.le))).symm.trans
          (congrArg e (hkey 0 (left_mem_Icc.2 hη'.le)).1)) Subset.rfl
    have hN := ((N.strand_contMDiffOn b.1 _ hl).mdifferentiableWithinAt
      (by simp)).hasMFDerivWithinAt
    rw [← fromEnd_zero b.2] at hN
    have hf : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fromEnd b.2) (Icc 0 η') 0
        ((-outward b.2) • (1 : ℝ →L[ℝ] ℝ)) := by
      refine hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 ?_
      cases b.2
      · simp only [outward, Bool.false_eq_true, if_false, neg_neg, one_smul]
        exact hasFDerivWithinAt_id _ _
      · simp only [outward, if_true]
        exact ((hasFDerivWithinAt_id (𝕜 := ℝ) (0 : ℝ) _).const_sub (1 : ℝ)).congr_fderiv
          (by ext; simp)
    have h5 := hN.comp 0 hf hmem
    have hu' : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) η') 0 :=
      uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc hη' 0 (left_mem_Icc.2 hη'.le))
    have h6 := congrArg (fun T => T (1 : ℝ)) (hu'.eq h5 h4)
    rw [fromEnd_zero] at h6
    have h7 : (-outward b.2) • curveVelocity (N.strand b.1) (level b.2) = 0 := by
      let L' : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
        mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (N.strand b.1) (Icc 0 1) (level b.2)
      refine (L'.map_smul (-outward b.2) 1).symm.trans (Eq.trans ?_ h6)
      exact congrArg L' rfl
    exact (smul_eq_zero.1 h7).resolve_left (by cases b.2 <;> simp [outward])
  exact (N.framing_independent b.1 _ hl).ne_zero 0 hstand

/-- The cut-off at the end `b` of width `δ`. -/
private def endWeight (b : Bool) (δ s : ℝ) : ℝ :=
  1 - Real.smoothTransition (3 * fromEnd b s / δ - 1)

private theorem contDiff_endWeight (b : Bool) (δ : ℝ) : ContDiff ℝ ∞ (endWeight b δ) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul (contDiff_fromEnd b)).div_const δ).sub contDiff_const))

private theorem endWeight_eq_one {b : Bool} {δ s : ℝ} (hδ : 0 < δ) (hs : fromEnd b s ≤ δ / 3) :
    endWeight b δ s = 1 := by
  rw [endWeight, Real.smoothTransition.zero_of_nonpos, sub_zero]
  rw [sub_nonpos, div_le_one hδ]
  linarith

private theorem endWeight_eq_zero {b : Bool} {δ s : ℝ} (hδ : 0 < δ)
    (hs : 2 * δ / 3 ≤ fromEnd b s) : endWeight b δ s = 0 := by
  rw [endWeight, Real.smoothTransition.one_of_one_le, sub_self]
  rw [le_sub_iff_add_le, le_div_iff₀ hδ]
  linarith

private theorem endWeight_mem (b : Bool) (δ s : ℝ) : endWeight b δ s ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

/-- The velocity of a curve in the manifold. -/
private def liftVel (T : ℝ → W.carrier) (s : ℝ) : (EuclideanSpace ℝ (Fin (2 + 1))) :=
  mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) T (Icc 0 1) s (1 : ℝ)

/-- **The ribbon `r` of a fitted network as an even ribbon of the manifold**: after a change of
parameter it is the image of a smooth ribbon, framed within its class, which near the free ends
runs evenly along the collar lines with the pushed vectors as framing. -/
theorem exists_evenRibbon (he : D.IsConnectingManifold W e) (h : IsFitted D W e N)
    (r : Fin N.graph.ribbons) :
    ∃ (T : ℝ → W.carrier) (F : ∀ s, TangentSpace (𝓡∂ (2 + 1)) (T s)) (φ : ℝ → ℝ),
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ T (Icc 0 1) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞
        (fun s => (⟨T s, F s⟩ : TangentBundle (𝓡∂ (2 + 1)) W.carrier)) (Icc 0 1) ∧
      MapsTo φ (Icc 0 1) (Icc 0 1) ∧ SurjOn φ (Icc 0 1) (Icc 0 1) ∧ InjOn φ (Icc 0 1) ∧
      (∀ b, φ (level b) = level b) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, e (T s) = N.strand r (φ s) ∧ ∃ a β γ : ℝ, 0 < a ∧ 0 < β ∧
        (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e (T s)
          (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) T (Icc 0 1) s (1 : ℝ)) :
            EuclideanSpace ℝ (Fin 2) × ℝ) = a • curveVelocity (N.strand r) (φ s) ∧
        (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e (T s) (F s) : EuclideanSpace ℝ (Fin 2) × ℝ) =
          β • N.framing r (φ s) + γ • curveVelocity (N.strand r) (φ s)) ∧
      ∀ b, N.graph.IsFree (r, b) → ∃ m ∈ D.surface.marks,
        m.colour = N.colouring.ribbon r ∧ m.positive = N.graph.upward (r, b) true ∧
        T (level b) = W.outEnd m.pt ∧
        ∃ δ > 0, ∃ c > 0, ∀ s ∈ Icc (0 : ℝ) 1, |s - level b| < δ →
          (⟨T s, F s⟩ : TangentBundle (𝓡∂ (2 + 1)) W.carrier) =
            tangentMap (𝓡 2) (𝓡∂ (2 + 1))
              (fun y => W.outCollar (halfLineMk (c * |s - level b|), y)) ⟨m.pt, m.vec⟩ := by
  classical
  have hrange : ∀ s, ∃ z, e z = N.strand r (projIcc (0 : ℝ) 1 zero_le_one s) := fun s => by
    have := h.mem_region r _ (projIcc (0 : ℝ) 1 zero_le_one s).2
    exact (he.range_eq.symm ▸ this : N.strand r (projIcc (0 : ℝ) 1 zero_le_one s) ∈ range e)
  choose T₀ hT₀ using hrange
  have heT₀ : ∀ s ∈ Icc (0 : ℝ) 1, e (T₀ s) = N.strand r s := fun s hs => by
    rw [hT₀, projIcc_of_mem _ hs]
  have hT₀c : ContinuousOn T₀ (Icc 0 1) :=
    (he.contMDiff.continuous.isClosedEmbedding he.injective).isInducing.continuousOn_iff.2
      ((N.strand_contMDiffOn r).continuousOn.congr heT₀)
  have hT₀s : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ T₀ (Icc 0 1) :=
    contMDiffOn_Icc_of_comp_immersion he.contMDiff (fun z => (he.bijective_mfderiv z).injective)
      hT₀c ((N.strand_contMDiffOn r).congr heT₀)
  -- coordinates at both ends, arbitrary at attached ends
  have hends : ∀ b, ∃ (u : ℝ → ℝ) (η : ℝ), 0 < η ∧ η ≤ 1 ∧ ContDiffOn ℝ ∞ u (Icc 0 η) ∧
      u 0 = 0 ∧ 0 < derivWithin u (Icc 0 η) 0 ∧ (N.graph.IsFree (r, b) → ∃ m ∈ D.surface.marks,
        m.colour = N.colouring.ribbon r ∧ m.positive = N.graph.upward (r, b) true ∧
        T₀ (level b) = W.outEnd m.pt ∧ ∀ σ ∈ Icc 0 η,
          T₀ (fromEnd b σ) = W.outCollar (halfLineMk (u σ), m.pt) ∧
          ∃ β γ : ℝ, 0 < β ∧ N.framing r (fromEnd b σ) =
            β • pushedVec W e m (u σ) + γ • curveVelocity (N.strand r) (fromEnd b σ)) := fun b => by
    by_cases hb : N.graph.IsFree (r, b)
    · obtain ⟨m, hm, hcol, hpos, hend, u, η, hη, hη1, hu, hu0, hup, hσ⟩ :=
        exists_endCoord he h (r, b) hb hT₀s heT₀
      exact ⟨u, η, hη, hη1, hu, hu0, hup, fun _ => ⟨m, hm, hcol, hpos, hend, hσ⟩⟩
    · refine ⟨id, 1, one_pos, le_rfl, contDiffOn_id, rfl, ?_, fun hb' => absurd hb' hb⟩
      rw [derivWithin_id _ _ (uniqueDiffOn_Icc one_pos 0 (left_mem_Icc.2 zero_le_one))]
      exact one_pos
  choose u η hη hη1 hu hu0 hup hfree using hends
  set η₀ := min (η false) (η true) with hη₀
  have hη₀pos : 0 < η₀ := lt_min (hη _) (hη _)
  have hle : ∀ b, η₀ ≤ η b := fun b => by
    cases b
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hup₀ : ∀ b, 0 < derivWithin (u b) (Icc 0 η₀) 0 := fun b => by
    rw [((((hu b).differentiableOn (by simp)) 0 (left_mem_Icc.2 (hη b).le)).hasDerivWithinAt.mono
      (Icc_subset_Icc_right (hle b))).derivWithin (uniqueDiffOn_Icc hη₀pos 0
        (left_mem_Icc.2 hη₀pos.le))]
    exact hup b
  obtain ⟨φ, δ₀, c, hφs, hφmaps, hφ0, hφ1, hφsurj, hφinj, hφd, hδ₀, hδ₀1, hc, hnear⟩ :=
    exists_evenEnds hη₀pos ((hu false).mono (Icc_subset_Icc_right (hle _))) (hu0 _) (hup₀ false)
      ((hu true).mono (Icc_subset_Icc_right (hle _))) (hu0 _) (hup₀ true)
  set δ := min δ₀ (1 / 3) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  set T : ℝ → W.carrier := fun s => T₀ (φ s) with hTdef
  have hTs : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ T (Icc 0 1) :=
    hT₀s.comp hφs.contMDiffOn hφmaps
  have heT : ∀ s ∈ Icc (0 : ℝ) 1, e (T s) = N.strand r (φ s) := fun s hs =>
    heT₀ _ (hφmaps hs)
  -- near the ends the ribbon runs evenly on the collar lines
  have hline : ∀ b (hb : N.graph.IsFree (r, b)), ∀ s ∈ Icc (0 : ℝ) 1, fromEnd b s ≤ δ →
      T s = W.outCollar (halfLineMk (c * fromEnd b s), (hfree b hb).choose.pt) ∧
        ∃ β γ : ℝ, 0 < β ∧ N.framing r (φ s) =
          β • pushedVec W e (hfree b hb).choose (c * fromEnd b s) +
            γ • curveVelocity (N.strand r) (φ s) := fun b hb s hs hsδ => by
    obtain ⟨-, -, -, -, hσ⟩ := (hfree b hb).choose_spec
    have h1 := hnear (fromEnd b s) ⟨(mapsTo_fromEnd b hs).1, hsδ.trans (min_le_left _ _)⟩
    cases b
    · obtain ⟨hT', β, γ, hβ, hf⟩ := hσ (φ s) ⟨h1.1.1, h1.1.2.trans (hle _)⟩
      simp only [fromEnd, Bool.false_eq_true, if_false] at hT' hf h1 ⊢
      rw [h1.2.1] at hT' hf
      exact ⟨hT', β, γ, hβ, hf⟩
    · simp only [fromEnd, if_true, sub_sub_cancel] at h1 ⊢
      obtain ⟨hT', β, γ, hβ, hf⟩ := hσ (1 - φ s) ⟨h1.2.2.1.1, h1.2.2.1.2.trans (hle _)⟩
      simp only [fromEnd, if_true, sub_sub_cancel] at hT' hf
      rw [h1.2.2.2] at hT' hf
      exact ⟨hT', β, γ, hβ, hf⟩
  let de : ℝ → ((EuclideanSpace ℝ (Fin (2 + 1))) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ) := fun s =>
    mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e (T s)
  obtain ⟨ν, hν, hνclass⟩ := h.exists_smoothFraming r
  let F₁ : ℝ → (EuclideanSpace ℝ (Fin (2 + 1))) := fun s =>
    (LinearEquiv.ofBijective (de s).toLinearMap (he.bijective_mfderiv (T s))).symm (ν (φ s))
  have hF₁ : ∀ s, de s (F₁ s) = ν (φ s) := fun s =>
    (LinearEquiv.ofBijective (de s).toLinearMap (he.bijective_mfderiv (T s))).apply_symm_apply _
  have hF₁s : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞
      (fun s => (⟨T s, F₁ s⟩ : TangentBundle (𝓡∂ (2 + 1)) W.carrier)) (Icc 0 1) :=
    contMDiffOn_vector_of_comp_bijective he.contMDiff he.bijective_mfderiv hTs
      ((hν.comp hφs.contMDiffOn hφmaps).congr fun s hs =>
        TotalSpace.ext (heT s hs) (heq_of_eq (hF₁ s)))
  let P : Bool → ℝ → (EuclideanSpace ℝ (Fin (2 + 1))) := fun b s => if hb : N.graph.IsFree (r,
      b) then
    mfderiv (𝓡 2) (𝓡∂ (2 + 1))
      (fun y => W.outCollar (halfLineMk (c * fromEnd b s), y)) (hfree b hb).choose.pt
      (hfree b hb).choose.vec else F₁ s
  let V : Bool → ℝ → (EuclideanSpace ℝ (Fin (2 + 1))) := fun b s => endWeight b δ s • (P b s - F₁ s)
  have hVs : ∀ b, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞
      (fun s => (⟨T s, V b s⟩ : TangentBundle (𝓡∂ (2 + 1)) W.carrier)) (Icc 0 1) := fun b s hs => by
    have hzero : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞
        (fun s => (⟨T s, 0⟩ : TangentBundle (𝓡∂ (2 + 1)) W.carrier)) (Icc 0 1) s :=
      (Bundle.contMDiff_zeroSection (IB := 𝓡∂ (2 + 1)) ℝ
        (TangentSpace (𝓡∂ (2 + 1)) : W.carrier → Type _)
        (n := ∞)).contMDiffAt.comp_contMDiffWithinAt s (hTs s hs)
    by_cases hcase : N.graph.IsFree (r, b) ∧ fromEnd b s < δ
    · obtain ⟨hb, hsδ⟩ := hcase
      have hl : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞
          (fun t => halfLineMk (c * fromEnd b t)) (Icc 0 1) s :=
        contMDiffWithinAt_iff_halfLineCoord_comp.2
          (((contDiff_const.mul (contDiff_fromEnd b)).contMDiff s).contMDiffWithinAt
            |>.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun t ht =>
              halfLineCoord_mk_of_nonneg (mul_nonneg hc.le (mapsTo_fromEnd b ht).1))
            (halfLineCoord_mk_of_nonneg (mul_nonneg hc.le (mapsTo_fromEnd b hs).1)))
      have hev : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] s, t ∈ Icc (0 : ℝ) 1 ∧ fromEnd b t ≤ δ :=
        eventually_mem_nhdsWithin.and (((contDiff_fromEnd b).continuous.continuousWithinAt
          (s := Icc 0 1) (x := s)).eventually (eventually_le_nhds hsδ))
      have hP : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞
          (fun t => (⟨T t, P b t⟩ : TangentBundle (𝓡∂ (2 + 1)) W.carrier)) (Icc 0 1) s := by
        refine (contMDiffWithinAt_vector_collar W.isLocalDiffeomorph_outCollar.contMDiff hl
          (hfree b hb).choose.pt (hfree b hb).choose.vec).congr_of_eventuallyEq
            (hev.mono fun t ht => ?_) ?_
        · refine TotalSpace.ext (hline b hb t ht.1 ht.2).1 (heq_of_eq ?_)
          exact dif_pos hb
        · refine TotalSpace.ext (hline b hb s hs hsδ.le).1 (heq_of_eq ?_)
          exact dif_pos hb
      have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞ (fun t =>
          (⟨T t, (-1 : ℝ) • F₁ t + P b t⟩ : TangentBundle (𝓡∂ (2 + 1)) W.carrier)) (Icc 0 1) s :=
        contMDiffWithinAt_vector_smul_add hs contMDiffWithinAt_const (hF₁s s hs) hP
      have h2 := contMDiffWithinAt_vector_smul_add hs
        ((contDiff_endWeight b δ).contMDiff s).contMDiffWithinAt h1 hzero
      have key : ∀ t, V b t = endWeight b δ t • ((-1 : ℝ) • F₁ t + P b t) + (0 : (EuclideanSpace ℝ
          (Fin (2 + 1)))) := fun t => by
        simp only [V]
        module
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_) ?_ <;>
      · exact TotalSpace.ext rfl (heq_of_eq (key _))
    · have hV : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] s, V b t = 0 := by
        by_cases hb : N.graph.IsFree (r, b)
        · have hlt : 2 * δ / 3 < fromEnd b s := by
            have : δ ≤ fromEnd b s := not_lt.1 fun hlt => hcase ⟨hb, hlt⟩
            linarith
          filter_upwards [(contDiff_fromEnd b).continuous.continuousWithinAt.eventually
            (eventually_gt_nhds hlt)] with t ht
          simp [V, endWeight_eq_zero hδ ht.le]
        · exact Eventually.of_forall fun t => by simp [V, P, hb]
      exact hzero.congr_of_eventuallyEq (hV.mono fun t ht => TotalSpace.ext rfl (heq_of_eq ht))
        (TotalSpace.ext rfl (heq_of_eq (hV.self_of_nhdsWithin hs)))
  let F : ℝ → (EuclideanSpace ℝ (Fin (2 + 1))) := fun s => V false s + (V true s + F₁ s)
  have hFs : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞
      (fun s => (⟨T s, F s⟩ : TangentBundle (𝓡∂ (2 + 1)) W.carrier)) (Icc 0 1) := fun s hs => by
    have h1 := contMDiffWithinAt_vector_smul_add (a := fun _ => (1 : ℝ)) hs
      contMDiffWithinAt_const (hVs true s hs) (hF₁s s hs)
    have h2 := contMDiffWithinAt_vector_smul_add (a := fun _ => (1 : ℝ)) hs
      contMDiffWithinAt_const (hVs false s hs) h1
    have key : ∀ t, F t = (1 : ℝ) • V false t + ((1 : ℝ) • V true t + F₁ t) := fun t => by
      simp only [F, one_smul]
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_) ?_ <;>
    · exact TotalSpace.ext rfl (heq_of_eq (key _))
  -- the class of the framing
  have hclass : ∀ s ∈ Icc (0 : ℝ) 1, ∀ b, ∃ β γ : ℝ, 0 < β ∧
      ν (φ s) + de s (V b s) =
        β • N.framing r (φ s) + γ • curveVelocity (N.strand r) (φ s) := fun s hs b => by
    obtain ⟨β', γ', hβ', hν'⟩ := hνclass _ (hφmaps hs)
    by_cases hcase : N.graph.IsFree (r, b) ∧ fromEnd b s < δ
    · obtain ⟨hb, hsδ⟩ := hcase
      obtain ⟨hT', β, γ, hβ, hf⟩ := hline b hb s hs hsδ.le
      have hP : de s (P b s) = pushedVec W e (hfree b hb).choose (c * fromEnd b s) :=
        (congrArg (de s) (show P b s = _ from dif_pos hb)).trans
          (congrArg (fun z : W.carrier => (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e z :
            (EuclideanSpace ℝ (Fin (2 + 1))) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ) (mfderiv (𝓡 2) (𝓡∂
                (2 + 1))
              (fun y => W.outCollar (halfLineMk (c * fromEnd b s), y)) (hfree b hb).choose.pt
              (hfree b hb).choose.vec)) hT')
      have hP' : de s (P b s) = β⁻¹ • N.framing r (φ s) +
          (-(β⁻¹ * γ)) • curveVelocity (N.strand r) (φ s) := by
        rw [hP, hf, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul]
        module
      obtain ⟨ha0, ha1⟩ := endWeight_mem b δ s
      refine ⟨(1 - endWeight b δ s) * β' + endWeight b δ s * β⁻¹,
        (1 - endWeight b δ s) * γ' + endWeight b δ s * -(β⁻¹ * γ), ?_, ?_⟩
      · have h1 : 0 ≤ (1 - endWeight b δ s) * β' := mul_nonneg (by linarith) hβ'.le
        rcases ha0.eq_or_lt with h0 | h0
        · rw [← h0]; simpa using hβ'
        · have : 0 < endWeight b δ s * β⁻¹ := by positivity
          linarith
      · simp only [V, map_smul, map_sub, hP', hF₁, hν']
        module
    · refine ⟨β', γ', hβ', ?_⟩
      have hV : V b s = 0 := by
        by_cases hb : N.graph.IsFree (r, b)
        · have : δ ≤ fromEnd b s := not_lt.1 fun hlt => hcase ⟨hb, hlt⟩
          simp [V, endWeight_eq_zero hδ (show 2 * δ / 3 ≤ fromEnd b s by linarith)]
        · simp [V, P, hb]
      rw [hV, map_zero, add_zero, hν']
  have hone : ∀ s ∈ Icc (0 : ℝ) 1, ∀ b, fromEnd b s < δ → V (!b) s = 0 := fun s hs b hb => by
    have h3 : δ ≤ 1 / 3 := min_le_right _ _
    have : fromEnd (!b) s = 1 - fromEnd b s := by cases b <;> simp [fromEnd]
    simp [V, endWeight_eq_zero hδ (show 2 * δ / 3 ≤ fromEnd (!b) s by linarith)]
  refine ⟨T, F, φ, hTs, hFs, hφmaps, hφsurj, hφinj, fun b => by cases b <;> simpa [level],
    fun s hs => ⟨heT s hs, ?_⟩, fun b hb => ?_⟩
  · have hvel : (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e (T s) (liftVel T s) : EuclideanSpace ℝ
      (Fin 2) × ℝ) =
        derivWithin φ (Icc 0 1) s • curveVelocity (N.strand r) (φ s) := by
      have hu' : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) s :=
        uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one s hs)
      have h1 := (he.contMDiff.mdifferentiableAt (by simp) (x := T s)).hasMFDerivAt
        |>.comp_hasMFDerivWithinAt s
          ((hTs s hs).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
      have h2 := ((N.strand_contMDiffOn r _ (hφmaps hs)).mdifferentiableWithinAt
        (by simp)).hasMFDerivWithinAt.comp s (hasMFDerivWithinAt_iff_hasFDerivWithinAt.2
          (((hφs.differentiableOn (by simp)) s hs).hasDerivWithinAt).hasFDerivWithinAt) hφmaps
      have h3 := congrArg (fun L => L (1 : ℝ))
        (hu'.eq (h1.congr_mono (fun t ht => (heT t ht).symm) (heT s hs).symm Subset.rfl) h2)
      refine h3.trans ?_
      let L' : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
        mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (N.strand r) (Icc 0 1) (φ s)
      exact (congrArg L' ((one_mul _).trans (mul_one _).symm)).trans
        (L'.map_smul (derivWithin φ (Icc 0 1) s) 1)
    obtain ⟨β₀, γ₀, hβ₀, h₀⟩ := hclass s hs false
    obtain ⟨β₁, γ₁, hβ₁, h₁⟩ := hclass s hs true
    refine ⟨derivWithin φ (Icc 0 1) s, ?_⟩
    rcases lt_or_ge (fromEnd false s) δ with hcase | hcase
    · refine ⟨β₀, γ₀, hφd s hs, hβ₀, hvel, ?_⟩
      rw [← h₀]
      show de s (F s) = _
      simp only [F, map_add, hF₁, show V true s = 0 from hone s hs false hcase, map_zero]
      module
    · refine ⟨β₁, γ₁, hφd s hs, hβ₁, hvel, ?_⟩
      rw [← h₁]
      show de s (F s) = _
      have hV : V false s = 0 := by
        simp [V, endWeight_eq_zero hδ (show 2 * δ / 3 ≤ fromEnd false s by linarith)]
      simp only [F, map_add, hF₁, hV, map_zero]
      module
  · obtain ⟨hm, hcol, hpos, hend, -⟩ := (hfree b hb).choose_spec
    refine ⟨_, hm, hcol, hpos, ?_, δ / 3, by positivity, c, hc, fun s hs hsb => ?_⟩
    · show T₀ (φ (level b)) = _
      rw [show φ (level b) = level b by cases b <;> simpa [level]]
      exact hend
    rw [abs_sub_level hs] at hsb ⊢
    refine TotalSpace.ext (hline b hb s hs (by linarith)).1 (heq_of_eq ?_)
    have h1 : V (!b) s = 0 := hone s hs b (by linarith)
    have h2 : V b s = P b s - F₁ s := by simp [V, endWeight_eq_one hδ hsb.le]
    show V false s + (V true s + F₁ s) = _
    have h3 : V false s + (V true s + F₁ s) = P b s := by
      cases b
      · rw [show V true s = 0 from h1, h2]; abel
      · rw [show V false s = 0 from h1, h2]; abel
    rw [h3]
    exact dif_pos hb

end IsFitted

end DefectTQFT.FRS

end
