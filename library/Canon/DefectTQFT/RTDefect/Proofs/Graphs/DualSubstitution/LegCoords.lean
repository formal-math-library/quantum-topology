/-
Coordinates around a square in which the legs are straight.
-/
import Canon.DefectTQFT.RTDefect.Clauses
import Canon.Lemmas.Clasper.TreeSurgery.SupportedIsotopy
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.FieldTheoryResults.RTDefect.SquareMoves
import Canon.RibbonGraph.InManifold

/-!
# Coordinates around a square with its legs

A positively placed square in a surface, and curves that cross its bases upwards at their ends,
have coordinates near the square in which the square is the unit square, with the same bases, and
each curve is straight near its end, at any given place in the order of the legs of a base.

## Main results

* `FieldTheoryResults.RTDefect.preservesAt_heightMap`: maps of the plane which keep heights.
* `FieldTheoryResults.RTDefect.exists_squareNhd`: a square embeds a neighbourhood.
* `FieldTheoryResults.RTDefect.exists_legCoords`: the coordinates.
-/

open Set Filter Topology Function DefectTQFT.RTDefect
open RibbonGraphB (level unitSquare IsSameCoupon)
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RTDefect

/-- A map of the plane which keeps heights and increases along them preserves the orientation. -/
theorem preservesAt_heightMap {L : ℝ × ℝ → ℝ × ℝ} (hL : ContDiff ℝ ∞ L) (h2 : ∀ q, (L q).2 = q.2)
    (hmono : ∀ b, Monotone fun a => (L (a, b)).1) {q : ℝ × ℝ} (hinj : Injective (fderiv ℝ L q)) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation) L q := by
  set D := fderiv ℝ L q with hDdef
  have hD : HasFDerivAt L D q := (hL.differentiable (by simp) q).hasFDerivAt
  have hsnd : ∀ v, (D v).2 = v.2 := fun v => by
    have h : HasFDerivAt (fun p => (L p).2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp D) q :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp q hD
    simp only [h2] at h
    exact DFunLike.congr_fun (h.unique hasFDerivAt_snd) v
  have hpos : 0 < (D (1, 0)).1 := by
    have hF : HasFDerivAt (fun p => (L p).1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp D) q :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp q hD
    have h : HasDerivAt (fun a => (L (a, q.2)).1) (D (1, 0)).1 q.1 :=
      HasFDerivAt.comp_hasDerivAt (f := fun a => ((a, q.2) : ℝ × ℝ)) q.1 hF
        ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
    refine lt_of_le_of_ne (h.deriv ▸ (hmono q.2).deriv_nonneg) fun e => ?_
    have h0 : D (1, 0) = D 0 := by
      rw [map_zero]
      exact Prod.ext e.symm (hsnd _)
    exact one_ne_zero (congrArg Prod.fst (hinj h0))
  have hf : 2 = Module.finrank ℝ (ℝ × ℝ) := by simp [Module.finrank_prod]
  refine Manifold.Orientation.preservesAt_of_basis_det_pos hf.symm hf.symm
    (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) ?_ ?_ ?_
  · rfl
  · rfl
  · rw [mfderiv_eq_fderiv]
    have key : 0 < (Module.Basis.finTwoProd ℝ).det fun i => D (Module.Basis.finTwoProd ℝ i) := by
      rw [Module.Basis.det_apply, Matrix.det_fin_two]
      simp [Module.Basis.toMatrix_apply, hsnd]
      exact hpos
    exact key

variable {F : BordismB.ClosedOrientedManifold 2} {κ : ℝ × ℝ → F.carrier}

/-- **A square embeds a neighbourhood**: it has an open neighbourhood on which it is injective,
with bijective differentials preserving the orientation. -/
theorem exists_squareNhd (hκ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ κ) (hinj : InjOn κ unitSquare)
    (ho : ∀ q ∈ unitSquare, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation).PreservesAt
      F.orientation κ q) :
    ∃ O : Set (ℝ × ℝ), IsOpen O ∧ unitSquare ⊆ O ∧ InjOn κ O ∧ ∀ q ∈ O,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation).PreservesAt F.orientation κ q ∧
        Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ q) := by
  have hκ1 : ∀ q, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 κ q := fun q =>
    (hκ.of_le (by simp)).contMDiffAt
  have hbij : ∀ q, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation).PreservesAt
      F.orientation κ q → Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ q) := fun q h => by
    obtain ⟨A, hA, -⟩ := h
    exact ⟨fun v w e => A.injective ((hA v).trans (e.trans (hA w).symm)),
      fun v => ⟨A.symm v, (hA _).symm.trans (A.apply_symm_apply v)⟩⟩
  have hloc : ∀ q ∈ unitSquare, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ κ q := fun q hq =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hκ.contMDiffAt)
      (hbij q (ho q hq))
  obtain ⟨T, hT, hQT, hTinj⟩ := InjOn.exists_isOpen_superset hinj (isCompact_Icc.prod isCompact_Icc)
    (fun q _ => hκ.continuous.continuousAt)
    fun q hq => ⟨(hloc q hq).localInverse.target,
      (hloc q hq).localInverse.open_target.mem_nhds (hloc q hq).localInverse_mem_target,
      fun a ha b hb h => by
        rw [← (hloc q hq).localInverse_left_inv ha, ← (hloc q hq).localInverse_left_inv hb, h]⟩
  set P := {q | (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation).PreservesAt
    F.orientation κ q}
  have hP : IsOpen P := isOpen_iff_eventually.2 fun q hq => hq.eventually (hκ1 q)
  exact ⟨T ∩ P, hT.inter hP, fun q hq => ⟨hQT hq, ho q hq⟩, hTinj.mono inter_subset_left,
    fun q hq => ⟨hq.2, hbij q hq.2⟩⟩

/-- A leg is straight in coordinates near its end. -/
def IsStraightLeg (G : ℝ × ℝ → F.carrier) (O : Set (ℝ × ℝ)) (φ : ℝ → F.carrier) (t c : ℝ)
    (top : Bool) : Prop :=
  ∃ (h : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ ContDiff ℝ ∞ h ∧ (∀ s, 0 < deriv h s) ∧ h t = level top ∧
    ∀ s, |s - t| ≤ δ → (c, h s) ∈ O ∧ φ s = G (c, h s)

/-- **Coordinates with straight legs.**  The curves `φ i` cross the bases at their parameters
`t i` at the places `x i`; the increasing maps `g b` of the base `b` take the wanted places `c i`
to them. -/
theorem exists_legCoords {ι : Type*} [Finite ι] (hκ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ κ)
    (hinj : InjOn κ unitSquare)
    (ho : ∀ q ∈ unitSquare, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation).PreservesAt
      F.orientation κ q)
    {φ : ι → ℝ → F.carrier} (hφ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (φ i)) {t x c : ι → ℝ}
    {top : ι → Bool} (hx : ∀ i, x i ∈ Ioo (0 : ℝ) 1)
    (hsep : ∀ i j, i ≠ j → top i = top j → x i ≠ x j)
    (hatt : ∀ i, IsAttachedAt (φ i) κ (t i) (x i) (top i))
    {g : Bool → ℝ → ℝ} (hg : ∀ b, ContDiff ℝ ∞ (g b)) (hg' : ∀ b y, 0 < deriv (g b) y)
    (hg0 : ∀ b, g b 0 = 0) (hg1 : ∀ b, g b 1 = 1) (hgc : ∀ i, g (top i) (c i) = x i) :
    ∃ (G : ℝ × ℝ → F.carrier) (O : Set (ℝ × ℝ)), IsOpen O ∧ unitSquare ⊆ O ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ G ∧ InjOn G O ∧
      (∀ q ∈ O, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation).PreservesAt
        F.orientation G q) ∧
      IsSameCoupon (unitSquare.domRestrict κ) (unitSquare.domRestrict G) ∧
      ∀ i, IsStraightLeg G O (φ i) (t i) (c i) (top i) := by
  classical
  obtain ⟨O, hO, hQO, hOinj, hOp⟩ := exists_squareNhd hκ hinj ho
  have hlev : ∀ b, level b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [level]
  have hxO : ∀ i, ((x i, level (top i)) : ℝ × ℝ) ∈ O := fun i =>
    hQO ⟨Ioo_subset_Icc_self (hx i), hlev _⟩
  -- the legs as graphs
  have hgraph : ∀ i, ∃ (f h : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ ContDiff ℝ ∞ f ∧ f (level (top i)) = x i ∧
      ContDiff ℝ ∞ h ∧ (∀ s, 0 < deriv h s) ∧ h (t i) = level (top i) ∧
      ∀ s, |s - t i| ≤ δ → (f (h s), h s) ∈ O ∧ φ i s = κ (f (h s), h s) := by
    intro i
    set p : ℝ × ℝ := (x i, level (top i)) with hp
    obtain ⟨he, a, β, hβ, hv⟩ := hatt i
    have himg : IsOpen (κ '' O) := (Clasper.SupportedIsotopy.isOpen_image_of_bijective_mfderiv hO
      (fun _ _ => BoundarylessManifold.isInteriorPoint) hκ.contMDiffOn fun q hq => (hOp q hq).2).1
    set V := φ i ⁻¹' (κ '' O)
    have hV : IsOpen V := himg.preimage (hφ i).continuous
    have htV : t i ∈ V := ⟨p, hxO i, he.symm⟩
    set k : ℝ → ℝ × ℝ := invFunOn κ O ∘ φ i with hk
    have hkt : k (t i) = p := by
      show invFunOn κ O (φ i (t i)) = p
      rw [he, hOinj.leftInvOn_invFunOn (hxO i)]
    have hks : ContDiffOn ℝ ∞ k V := by
      refine contMDiffOn_iff_contDiffOn.1 (ContMDiffOn.comp (t := κ '' O) ?_ (hφ i).contMDiffOn
        fun s hs => hs)
      rintro _ ⟨q, hq, rfl⟩
      exact (Clasper.SupportedIsotopy.contMDiffAt_invFunOn hO
        (fun _ _ => BoundarylessManifold.isInteriorPoint) hκ.contMDiffOn hOinj
        (fun q hq => (hOp q hq).2) hq).contMDiffWithinAt
    have hkd : HasDerivAt k (deriv k (t i)) (t i) :=
      ((hks.contDiffAt (hV.mem_nhds htV)).differentiableAt (by simp)).hasDerivAt
    have hw : deriv k (t i) = (a, β) := by
      have hG : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ (k (t i))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ p) := by
        rw [hkt]
        exact (hκ.mdifferentiableAt (by simp)).hasMFDerivAt
      have h1 := hG.comp (t i) hkd.hasFDerivAt.hasMFDerivAt
      have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 2) (φ i) (t i)
          ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ p).comp
            (ContinuousLinearMap.toSpanSingleton ℝ (deriv k (t i)))) := by
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [hV.mem_nhds htV] with s hs
        exact (invFunOn_eq hs).symm
      let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ p
      have hinjL : Injective L := (hOp p (hxO i)).2.injective
      have h3 : L ((1 : ℝ) • deriv k (t i)) = a • L ((1 : ℝ), (0 : ℝ)) + β • L ((0 : ℝ), (1 : ℝ)) :=
        (DFunLike.congr_fun h2.mfderiv (1 : ℝ)).symm.trans hv
      rw [← map_smul, ← map_smul, ← map_add, one_smul] at h3
      rw [hinjL h3]
      simp
    obtain ⟨f, h, δ, hδ, hf, hf0, hh, hh', hht, hs⟩ := exists_crossing_graph hV htV hks hβ
      (by
        have := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (t i) hkd
        rw [hw] at this
        exact this)
    rw [hkt] at hf0 hht
    refine ⟨f, h, δ, hδ, hf, hf0, hh, hh', hht, fun s hs' => ?_⟩
    obtain ⟨hsV, hks'⟩ := hs s hs'
    rw [← hks']
    exact ⟨invFunOn_mem hsV, (invFunOn_eq hsV).symm⟩
  choose f h δ hδ hf hf0 hh hh' hht hs using hgraph
  -- the shear
  obtain ⟨ρ, hρ, hρsep, hρx⟩ : ∃ ρ > 0,
      (∀ i j, i ≠ j → top i = top j → 2 * ρ ≤ |x i - x j|) ∧
      ∀ i, ρ ≤ x i ∧ ρ ≤ 1 - x i := by
    obtain ⟨d, hd, hds⟩ := DefectTQFT.Plane.exists_separation x
    have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 2 * ρ ≤ d ∧ ∀ i, ρ ≤ x i ∧ ρ ≤ 1 - x i := by
      refine Filter.Eventually.and ?_ (eventually_all.2 fun i => ?_)
      · refine Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (half_pos hd)))
          fun ρ (hρ : ρ ≤ d / 2) => ?_
        show 2 * ρ ≤ d
        linarith
      exact mem_nhdsWithin_of_mem_nhds (Filter.inter_mem (Iic_mem_nhds (hx i).1)
        (Iic_mem_nhds (by linarith [(hx i).2] : (0 : ℝ) < 1 - x i)))
    obtain ⟨ρ, ⟨h1, h2⟩, hρ0⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨ρ, hρ0, fun i j hij he => h1.trans (hds i j (hsep i j hij he)), h2⟩
  obtain ⟨H, H', hH, hH', hl, hr, hH2, hHm, hHfix, η, hη, hHc⟩ :=
    DefectTQFT.Plane.exists_shear (e := fun i => level (top i)) (x := x) (c := f)
      (l := fun i _ => x i) hf (fun i => contDiff_const) hf0 (fun i => rfl) hρ
      fun i j hij he => hρsep i j hij (by
        cases hi : top i <;> cases hj : top j <;> first | rfl | (exfalso; simp [level, hi, hj] at he))
  have hH'2 : ∀ q, (H' q).2 = q.2 := fun q => by
    conv_rhs => rw [← hr q, hH2]
  have hsides : ∀ b, (H (0, b)).1 = 0 ∧ (H (1, b)).1 = 1 := fun b => by
    refine ⟨congrArg Prod.fst (hHfix (0, b) fun i => Or.inr ?_),
      congrArg Prod.fst (hHfix (1, b) fun i => Or.inr ?_)⟩
    · rw [zero_sub, abs_neg, abs_of_pos (hx i).1]; exact (hρx i).1
    · rw [abs_of_pos (by linarith [(hx i).2])]; exact (hρx i).2
  have hH'Q : ∀ q, H' q ∈ unitSquare ↔ q ∈ unitSquare := by
    intro q
    conv_rhs => rw [← hr q]
    have key : ∀ a b : ℝ, H (a, b) ∈ unitSquare ↔ ((a, b) : ℝ × ℝ) ∈ unitSquare := fun a b => by
      refine and_congr ?_ (by rw [hH2])
      obtain ⟨e0, e1⟩ := hsides b
      constructor <;> intro hq
      · exact ⟨(hHm b).le_iff_le.1 (e0.trans_le hq.1), (hHm b).le_iff_le.1 (hq.2.trans_eq e1.symm)⟩
      · exact ⟨e0 ▸ (hHm b).monotone hq.1, e1 ▸ (hHm b).monotone hq.2⟩
    exact (key (H' q).1 (H' q).2).symm
  obtain ⟨L, hL, hLi, hL2, hLd, hLQ, hLsides, hLlow, hLhigh⟩ := exists_blend hg hg' hg0 hg1
  set M : ℝ × ℝ → ℝ × ℝ := H' ∘ L with hM
  have hMs : ContDiff ℝ ∞ M := hH'.comp hL
  have hM2 : ∀ q, (M q).2 = q.2 := fun q => (hH'2 _).trans (hL2 q)
  have hMi : Injective M := hr.injective.comp hLi
  have hMmono : ∀ b, StrictMono fun a => (M (a, b)).1 := fun b a a' haa => by
    have h1 : (L (a, b)).1 < (L (a', b)).1 :=
      strictMono_of_deriv_pos (f := fun a => (L (a, b)).1) (fun y => hLd (y, b)) haa
    refine (hHm b).lt_iff_lt.1 ?_
    have e : ∀ y : ℝ, (H ((M (y, b)).1, b)).1 = (L (y, b)).1 := fun y => by
      conv_rhs => rw [← hr (L (y, b))]
      exact congrArg (fun p => (H p).1) (Prod.ext rfl (hM2 (y, b)).symm)
    rw [e, e]
    exact h1
  have hMd : ∀ q, Injective (fderiv ℝ M q) := fun q => by
    rw [hM, fderiv_comp q (hH'.differentiable (by simp) _) (hL.differentiable (by simp) q),
      ContinuousLinearMap.coe_comp]
    refine Injective.comp ?_ (fderiv_heightMap hL hL2 (hLd q)).1.injective
    have h1 : (fderiv ℝ H (H' (L q))).comp (fderiv ℝ H' (L q)) = ContinuousLinearMap.id ℝ _ := by
      rw [← fderiv_comp (L q) (hH.differentiable (by simp) _) (hH'.differentiable (by simp) _),
        show H ∘ H' = id from funext hr, fderiv_id]
    intro v w e
    have e1 := DFunLike.congr_fun h1 v
    have e2 := DFunLike.congr_fun h1 w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e1 e2
    rw [← e1, ← e2, e]
  have hMQ : ∀ q, M q ∈ unitSquare ↔ q ∈ unitSquare := fun q => (hH'Q _).trans (hLQ q)
  refine ⟨κ ∘ M, M ⁻¹' O, hO.preimage hMs.continuous, fun q hq => hQO ((hMQ q).2 hq),
    hκ.comp hMs.contMDiff, fun p hp q hq e => hMi (hOinj hp hq e), fun q hq => ?_, ?_, fun i => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (hOp _ hq).1
      (preservesAt_heightMap hMs hM2 (fun b => (hMmono b).monotone) (hMd q))
      (hκ.mdifferentiableAt (by simp)) (hMs.contMDiff.mdifferentiableAt (by simp))
  · have hcpt : CompactSpace unitSquare :=
      isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
    let e : unitSquare ≃ unitSquare := Equiv.ofBijective (fun q => ⟨M q.1, (hMQ _).2 q.2⟩)
      ⟨fun p q h => Subtype.ext (hMi (congrArg Subtype.val h)), fun q => by
        have hs : ∃ p, M p = q.1 := by
          have hq : H q.1 ∈ unitSquare := (hH'Q _).1 (by rw [hl]; exact q.2)
          obtain ⟨a, -, e⟩ := intermediate_value_Icc (f := fun a => (L (a, q.1.2)).1)
            zero_le_one ((continuous_fst.comp hL.continuous).comp
              (continuous_id.prodMk continuous_const)).continuousOn
            (show (H q.1).1 ∈ Icc (L (0, q.1.2)).1 (L (1, q.1.2)).1 by
              rw [(hLsides _).1, (hLsides _).2]
              exact hq.1)
          refine ⟨(a, q.1.2), ?_⟩
          show H' (L (a, q.1.2)) = q.1
          rw [show L (a, q.1.2) = H q.1 from Prod.ext e (by rw [hL2, hH2]), hl]
        obtain ⟨p, hp⟩ := hs
        exact ⟨⟨p, (hMQ p).1 (hp ▸ q.2)⟩, Subtype.ext hp⟩⟩
    refine ⟨Continuous.homeoOfEquivCompactToT2 (f := e)
      ((hMs.continuous.comp continuous_subtype_val).subtype_mk _), fun q => rfl,
      fun q => ⟨?_, ?_⟩, fun q q' he _ hle => ?_⟩
    · show (M q.1).2 = 0 ↔ _
      rw [hM2]
    · show (M q.1).2 = 1 ↔ _
      rw [hM2]
    · show (M q.1).1 ≤ (M q'.1).1
      rw [show q.1 = (q.1.1, q.1.2) from rfl, show q'.1 = (q'.1.1, q.1.2) from Prod.ext rfl he.symm]
      exact (hMmono _).monotone hle
  · -- the legs
    obtain ⟨ε, hε, hεs⟩ : ∃ ε > 0, ∀ s, dist s (t i) < ε →
        |h i s - level (top i)| < η ∧ |h i s - level (top i)| < 1 / 3 := by
      refine Metric.eventually_nhds_iff.1 ?_
      have ht : Tendsto (fun s => |h i s - level (top i)|) (𝓝 (t i)) (𝓝 0) := by
        simpa [hht i] using (((hh i).continuous.sub
          (continuous_const (y := level (top i)))).abs.tendsto (t i))
      exact (ht.eventually (gt_mem_nhds hη)).and (ht.eventually (gt_mem_nhds (by norm_num)))
    refine ⟨h i, min (δ i) (ε / 2), lt_min (hδ i) (half_pos hε), hh i, hh' i, hht i,
      fun s hs' => ?_⟩
    obtain ⟨hηs, h3⟩ := hεs s (by
      rw [Real.dist_eq]
      linarith [hs'.trans (min_le_right _ _)])
    obtain ⟨hmem, he⟩ := hs i s (hs'.trans (min_le_left _ _))
    have hLs : L (c i, h i s) = (x i, h i s) := by
      have := hgc i
      cases htop : top i <;> rw [htop] at h3 this <;> simp only [level] at h3 <;>
        rw [abs_lt] at h3
      · rw [hLlow _ _ (by simp at h3; linarith), this]
      · rw [hLhigh _ _ (by simp at h3; linarith), this]
    have hMc : M (c i, h i s) = (f i (h i s), h i s) := by
      show H' (L (c i, h i s)) = _
      rw [hLs, ← hHc i _ hηs, hl]
    exact ⟨by rw [mem_preimage, hMc]; exact hmem, by rw [he, comp_apply, hMc]⟩

end FieldTheoryResults.RTDefect

end
