/-
A closed oriented surface cut along a simple closed curve and capped by two discs.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Data
import Canon.Lemmas.Surface.OpenBand

/-!
# Cutting a surface along a curve and capping

The complement of a simple closed curve in a closed oriented surface is the complement of two
disjoint closed discs in another closed oriented surface.  The curve has a shell, an embedding of
the punctured plane that takes the unit circle to it, and the two sides of the circle are
completed to discs.

## Main results

* `Checks.VerticalCut.exists_shell`: the shell of a curve.
* `Checks.VerticalCut.exists_capped`: the capped surface.
-/

open Set Function Filter Topology Metric Manifold
open BordismB (ClosedOrientedManifold)
open BordismB.MarkedSurface (polar)
open FarTopology.ConformalBlocks.CurveGlueing
open scoped Manifold ContDiff

noncomputable section

namespace Checks.VerticalCut

/-- The plane. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

/-- The plane embeds in the disc of radius two, with the closed unit disc taken onto itself. -/
private theorem exists_squash_plane : ∃ r : E₂ → E₂, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ r ∧
    Injective r ∧ (∀ w, ‖r w‖ < 2) ∧ r '' closedBall 0 1 = closedBall 0 1 := by
  let v : OpenPartialHomeomorph E₂ E₂ := OpenPartialHomeomorph.univUnitBall
  obtain ⟨s, hs, hs2⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = 2 :=
    ⟨Real.sqrt 2, Real.sqrt_pos.2 two_pos, Real.sq_sqrt zero_le_two⟩
  have hs1 : 1 < s := by nlinarith
  have hs3 : s < 2 := by nlinarith
  have hvs : v.source = univ := rfl
  have hvt : v.target = ball 0 1 := rfl
  have hsrc : ∀ x, x ∈ v.source := fun x => by rw [hvs]; exact mem_univ x
  have hv : ∀ x, ‖v x‖ < 1 := fun x => by
    have h := v.map_source (hsrc x)
    rw [hvt] at h
    exact mem_ball_zero_iff.1 h
  have hlt : ∀ x, ‖s • v x‖ < s := fun x => by
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_lt_of_lt_one_right hs (hv x)
  have hmt : ∀ y ∈ ball (0 : E₂) s, s⁻¹ • y ∈ ball (0 : E₂) 1 := fun y hy => by
    rw [mem_ball_zero_iff] at hy ⊢
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_lt_iff₀ hs, mul_one]
    exact hy
  have hinv1 : ∀ x, v.symm (s⁻¹ • s • v x) = x := fun x => by
    rw [inv_smul_smul₀ hs.ne']
    exact v.left_inv (hsrc x)
  have hinv2 : ∀ y ∈ ball (0 : E₂) s, s • v (v.symm (s⁻¹ • y)) = y := fun y hy => by
    have h : s⁻¹ • y ∈ v.target := by rw [hvt]; exact hmt y hy
    rw [v.right_inv h, smul_inv_smul₀ hs.ne']
  have h1 : ContDiff ℝ ∞ v := OpenPartialHomeomorph.contDiff_univUnitBall
  have h2 : ContDiffOn ℝ ∞ v.symm (ball 0 1) :=
    OpenPartialHomeomorph.contDiffOn_univUnitBall_symm
  have h1' : ContDiff ℝ ∞ (fun x => s • v x) := h1.const_smul s
  have hsm : ContDiff ℝ ∞ (fun y : E₂ => s⁻¹ • y) := contDiff_const_smul s⁻¹
  have h2' : ContDiffOn ℝ ∞ (fun y => v.symm (s⁻¹ • y)) (ball 0 s) :=
    h2.comp hsm.contDiffOn (fun y hy => hmt y hy)
  let Φ : PartialDiffeomorph (𝓡 2) (𝓡 2) E₂ E₂ ∞ :=
    { toFun := fun x => s • v x
      invFun := fun y => v.symm (s⁻¹ • y)
      source := univ
      target := ball 0 s
      map_source' := fun x _ => mem_ball_zero_iff.2 (hlt x)
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun x _ => hinv1 x
      right_inv' := fun y hy => hinv2 y hy
      open_source := isOpen_univ
      open_target := isOpen_ball
      contMDiffOn_toFun := h1'.contMDiff.contMDiffOn
      contMDiffOn_invFun := h2'.contMDiffOn }
  have hn : ∀ x, ‖s • v x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := fun x => by
    have hq : 0 < Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hq2 : Real.sqrt (1 + ‖x‖ ^ 2) ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hvx : v x = (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • x := rfl
    rw [hvx, norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg hs.le,
      Real.norm_of_nonneg hq.le, mul_left_comm, inv_mul_le_iff₀ hq, mul_one,
      ← sq_le_sq₀ (mul_nonneg hs.le (norm_nonneg x)) hq.le, mul_pow, hs2, hq2,
      ← sq_le_one_iff₀ (norm_nonneg x)]
    constructor <;> intro h <;> linarith
  refine ⟨fun x => s • v x, fun x => ⟨Φ, mem_univ x, fun _ _ => rfl⟩, fun x y h => ?_,
    fun w => (hlt w).trans hs3, ?_⟩
  · have h' := congrArg (fun z => v.symm (s⁻¹ • z)) h
    exact (hinv1 x).symm.trans (h'.trans (hinv1 y))
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_closedBall_zero_iff.2 ((hn x).2 (mem_closedBall_zero_iff.1 hx))
    · intro hy
      have hy' := mem_closedBall_zero_iff.1 hy
      have hys : y ∈ ball (0 : E₂) s := mem_ball_zero_iff.2 (hy'.trans_lt hs1)
      refine ⟨v.symm (s⁻¹ • y), mem_closedBall_zero_iff.2 ((hn _).1 ?_), hinv2 y hys⟩
      rw [hinv2 y hys]
      exact hy'

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E₂ X] [IsManifold (𝓡 2) ∞ X]

/-- A simple closed curve of an oriented surface is the image of the unit circle under an embedding
of the punctured plane. -/
theorem exists_shell (o : Orientation (𝓡 2) X) {γ : ℝ → X} (hγ : Skein.KCF.IsLoop (𝓡 2) γ) :
    ∃ φ : E₂ → X, (∀ x ≠ 0, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ φ x) ∧ InjOn φ {0}ᶜ ∧
      φ '' sphere 0 1 = range γ := by
  obtain ⟨τ, hτ, hper, hinj, hbij, -, hcore, -⟩ :=
    Surface.exists_openBand_subset (by simp) o isOpen_univ hγ (subset_univ _)
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  choose θ hθ using exists_polar_eq
  let φ : E₂ → X := fun x => τ (θ x / (2 * Real.pi), Real.log ‖x‖)
  have hφ : ∀ r t, φ (polar (Real.exp r) t) = τ (t / (2 * Real.pi), r) := fun r t => by
    have hn : ‖polar (Real.exp r) t‖ = Real.exp r := norm_polar (Real.exp_pos r).le t
    obtain ⟨s, hs⟩ : ∃ s, s = θ (polar (Real.exp r) t) := ⟨_, rfl⟩
    have h := hθ (polar (Real.exp r) t)
    rw [hn, ← hs] at h
    have h0 := congrArg (fun x : E₂ => x 0) h
    have h1 := congrArg (fun x : E₂ => x 1) h
    have hang : (t : Real.Angle) = s := Real.Angle.cos_sin_inj
      (mul_left_cancel₀ (Real.exp_pos r).ne' (by simpa [polar] using h0))
      (mul_left_cancel₀ (Real.exp_pos r).ne' (by simpa [polar] using h1))
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
    show τ (θ _ / _, Real.log _) = _
    rw [← hs, hn, Real.log_exp]
    refine Surface.AnnulusExtension.band_eq_of_circleExp_eq hper (Circle.exp_eq_exp.2 ⟨-k, ?_⟩) r
    rw [mul_div_cancel₀ _ hπ, mul_div_cancel₀ _ hπ]
    push_cast
    linarith
  have hexp : ∀ x : E₂, x ≠ 0 → ∃ r t, x = polar (Real.exp r) t := fun x hx =>
    ⟨Real.log ‖x‖, θ x, by rw [Real.exp_log (norm_pos_iff.2 hx)]; exact hθ x⟩
  refine ⟨φ, fun x hx => ?_, fun x hx y hy h => ?_, ?_⟩
  · obtain ⟨r, t, rfl⟩ := hexp x hx
    let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans
      ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ (inv_ne_zero hπ))).prodCongr
        (.refl ℝ ℝ))
    have hL : ∀ q : ℝ × ℝ, L q = (q.2 / (2 * Real.pi), q.1) := fun q => by
      simp [L, div_eq_mul_inv]
    have hτL : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (τ ∘ L) (r, t) :=
      (L.toDiffeomorph.isLocalDiffeomorph (r, t)).comp (𝓡 2) X
        (isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
          (.of_forall fun y => hτ y) (hbij _))
    refine isLocalDiffeomorphAt_of_comp_right (j := fun q : ℝ × ℝ => polar (Real.exp q.1) q.2)
      (w := ((r, t) : ℝ × ℝ)) (isLocalDiffeomorph_polar_exp (r, t)) ?_
    exact isLocalDiffeomorphAt_congr_of_eventuallyEq hτL
      (.of_forall fun q => by simp only [comp_apply, hφ, hL])
  · obtain ⟨r, t, rfl⟩ := hexp x hx
    obtain ⟨s, u, rfl⟩ := hexp y hy
    rw [hφ, hφ] at h
    obtain ⟨h1, k, hk⟩ := hinj _ _ h
    obtain rfl : r = s := h1
    have hu : u = t + k * (2 * Real.pi) := by
      simp only at hk
      field_simp at hk
      linarith
    rw [hu, polar, polar, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨r, t, rfl⟩ := hexp x fun h0 => by simp [h0] at hx
      rw [mem_sphere_zero_iff_norm, norm_polar (Real.exp_pos r).le, Real.exp_eq_one_iff] at hx
      exact ⟨t / (2 * Real.pi), by rw [hφ, hx, hcore]⟩
    · rintro ⟨t, rfl⟩
      refine ⟨polar (Real.exp 0) (2 * Real.pi * t), ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_polar (Real.exp_pos 0).le, Real.exp_zero]
      · rw [hφ, mul_div_cancel_left₀ _ hπ, hcore]

/-- **A closed oriented surface can be cut along a simple closed curve and capped**: the complement
of the curve is that of two disjoint closed discs in another closed oriented surface. -/
theorem exists_capped (X : ClosedOrientedManifold 2) {γ : ℝ → X.carrier}
    (hγ : Skein.KCF.IsLoop (𝓡 2) γ) :
    ∃ (A : ClosedOrientedManifold 2) (g : PartialDiffeomorph (𝓡 2) (𝓡 2) X.carrier A.carrier ∞)
      (D : Bool → E₂ → A.carrier), g.source = (range γ)ᶜ ∧
      (∀ x ∈ g.source, X.orientation.PreservesAt A.orientation g x) ∧
      (∀ k, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (D k)) ∧
      Injective (fun z : Bool × E₂ => D z.1 z.2) ∧
      g.target = (D false '' closedBall 0 1 ∪ D true '' closedBall 0 1)ᶜ := by
  classical
  obtain ⟨φ, hφ, hinj, himg⟩ := exists_shell X.orientation hγ
  have hrank : 1 < Module.rank ℝ E₂ := Module.one_lt_rank_of_one_lt_finrank (by simp)
  have hne : ∀ x ∈ {x : E₂ | (2 : ℝ)⁻¹ < ‖x‖ ∧ ‖x‖ < 2}, x ≠ 0 := fun x hx h0 => by
    have := hx.1; rw [h0, norm_zero] at this; linarith [inv_pos.2 (two_pos (α := ℝ))]
  obtain ⟨A, _, _, _, j, i, _, _, hil, hiinj, hjl, hjinj, hjimg, -, -, hor⟩ :=
    exists_cutCapped (ι := Unit) (φ := fun _ => φ) one_lt_two (fun _ x => hφ x (hne x x.2))
      (fun x hx y hy h => Prod.ext (Subsingleton.elim _ _) (hinj (hne _ hx.2) (hne _ hy.2) h))
  obtain ⟨o₀⟩ := hor hrank ⟨X.orientation⟩
  set d : Bool → E₂ → A := fun k => i ((), k) with hd
  have hdl : ∀ k, ∀ x ∈ ball (0 : E₂) 2, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (d k) x :=
    fun k x hx => hil _ ⟨x, hx⟩
  have hdinj : ∀ {k l : Bool} {x y : E₂}, ‖x‖ < 2 → ‖y‖ < 2 → d k x = d l y → k = l ∧ x = y := by
    intro k l x y hx hy h
    have := hiinj (x₁ := (((), k), x)) ⟨trivial, mem_ball_zero_iff.2 hx⟩
      (x₂ := (((), l), y)) ⟨trivial, mem_ball_zero_iff.2 hy⟩ h
    simpa using this
  -- the complement of the discs
  set O : Set A := (⋃ k, i k '' closedBall 0 1)ᶜ with hO
  have hO' : O = (d false '' closedBall 0 1 ∪ d true '' closedBall 0 1)ᶜ := by
    rw [hO]
    congr 1
    ext x
    simp only [mem_iUnion, mem_union, hd, Prod.exists, Bool.exists_bool]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩
  have hmem : ∀ {k : Bool} {x : E₂}, ‖x‖ < 2 → (d k x ∈ O ↔ 1 < ‖x‖) := by
    intro k x hx
    rw [hO']
    refine ⟨fun h => not_le.1 fun hle => h ?_, fun h hmem => ?_⟩
    · cases k
      · exact Or.inl ⟨x, mem_closedBall_zero_iff.2 hle, rfl⟩
      · exact Or.inr ⟨x, mem_closedBall_zero_iff.2 hle, rfl⟩
    · rcases hmem with ⟨y, hy, he⟩ | ⟨y, hy, he⟩ <;>
      · obtain ⟨-, rfl⟩ := hdinj ((mem_closedBall_zero_iff.1 hy).trans_lt one_lt_two) hx he
        exact absurd (mem_closedBall_zero_iff.1 hy) h.not_ge
  have hcont : ∀ k, ContinuousOn (d k) (ball 0 2) := fun k x hx =>
    (hdl k x hx).contMDiffAt.continuousAt.continuousWithinAt
  have hOo : IsOpen O := by
    have hc : ∀ k, IsClosed (d k '' closedBall 0 1) := fun k =>
      ((isCompact_closedBall _ _).image_of_continuousOn
        ((hcont k).mono (closedBall_subset_ball one_lt_two))).isClosed
    rw [hO']
    exact ((hc false).union (hc true)).isOpen_compl
  -- the orientation
  have hDopen : ∀ k, IsOpen (d k '' ball 0 2) := fun k => isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Φ, hxΦ, hΦ⟩ := hdl k x hx
    have hopen := Φ.open_source.inter (isOpen_ball : IsOpen (ball (0 : E₂) 2))
    refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hopen
      inter_subset_left).mem_nhds ⟨x, ⟨hxΦ, hx⟩, (hΦ hxΦ).symm⟩) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy.2, hΦ hy.1⟩
  have hshell : IsPreconnected {x : E₂ | 1 < ‖x‖ ∧ ‖x‖ < 2} := by
    simpa using isPreconnected_norm_sub_mem_Ioo hrank (0 : E₂) zero_le_one (b := 2)
  obtain ⟨oA, hoA⟩ := exists_orientation_extension o₀ X.orientation hOo (fun x hx => hjl ⟨x, hx⟩)
    (fun k => d k '' ball 0 2) hDopen (fun k l ⟨_, ⟨x, hx, hxe⟩, ⟨y, hy, hye⟩⟩ =>
      (hdinj (mem_ball_zero_iff.1 hx) (mem_ball_zero_iff.1 hy) (hxe.trans hye.symm)).1)
    (fun x hx => by
      rw [hO', notMem_compl_iff] at hx
      rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · exact ⟨false, y, closedBall_subset_ball one_lt_two hy, rfl⟩
      · exact ⟨true, y, closedBall_subset_ball one_lt_two hy, rfl⟩)
    (fun k => by
      rw [show d k '' ball 0 2 ∩ O = d k '' {x | 1 < ‖x‖ ∧ ‖x‖ < 2} from Set.ext fun y =>
        ⟨by rintro ⟨⟨x, hx, rfl⟩, hy⟩
            exact ⟨x, ⟨(hmem (mem_ball_zero_iff.1 hx)).1 hy, mem_ball_zero_iff.1 hx⟩, rfl⟩,
          by rintro ⟨x, ⟨h1, h2⟩, rfl⟩
             exact ⟨⟨x, mem_ball_zero_iff.2 h2, rfl⟩, (hmem h2).2 h1⟩⟩]
      exact hshell.image _ ((hcont k).mono fun x hx => mem_ball_zero_iff.2 hx.2))
  -- the inverse of the map back
  have hjb : BijOn j O (range γ)ᶜ := by
    have h : (⋃ _ : Unit, φ '' sphere (0 : E₂) 1) = range γ := (iUnion_const _).trans himg
    rw [← h, ← hjimg]
    exact hjinj.bijOn_image
  have : Nonempty A := ⟨d true 0⟩
  have hinv : InvOn (invFunOn j O) j O (range γ)ᶜ := hjb.invOn_invFunOn
  have hmaps : MapsTo (invFunOn j O) (range γ)ᶜ O := hjb.surjOn.mapsTo_invFunOn
  have hl : ∀ y ∈ (range γ)ᶜ, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (invFunOn j O) y := fun y hy => by
    have h1 : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (invFunOn j O ∘ j) (invFunOn j O y) :=
      isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl (𝓡 2) A ∞).isLocalDiffeomorph (invFunOn j O y)) (by
          filter_upwards [hOo.mem_nhds (hmaps hy)] with z hz using (hinv.1 hz).symm)
    have h := isLocalDiffeomorphAt_of_comp_right (hjl ⟨_, hmaps hy⟩) h1
    rwa [hinv.2 hy] at h
  have hC : IsOpen (range γ)ᶜ := by
    rw [← himg]
    exact (((isCompact_sphere (0 : E₂) 1).image_of_continuousOn fun x hx =>
      (hφ x fun h0 => by simp [h0] at hx).contMDiffAt.continuousAt.continuousWithinAt).isClosed
        ).isOpen_compl
  let g : PartialDiffeomorph (𝓡 2) (𝓡 2) X.carrier A ∞ :=
    { toFun := invFunOn j O
      invFun := j
      source := (range γ)ᶜ
      target := O
      map_source' := hmaps
      map_target' := hjb.mapsTo
      left_inv' := fun _ h => hinv.2 h
      right_inv' := fun _ h => hinv.1 h
      open_source := hC
      open_target := hOo
      contMDiffOn_toFun := fun y hy => (hl y hy).contMDiffAt.contMDiffWithinAt
      contMDiffOn_invFun := fun x hx => (hjl ⟨x, hx⟩).contMDiffAt.contMDiffWithinAt }
  obtain ⟨r, hr, hri, hr2, hrimg⟩ := exists_squash_plane
  refine ⟨{ carrier := A, orientation := oA }, g, fun k => d k ∘ r, rfl, fun y hy => ?_, fun k w =>
    (hr w).comp (𝓡 2) A (hdl k _ (mem_ball_zero_iff.2 (hr2 w))), fun z w h => ?_, ?_⟩
  · refine Orientation.PreservesAt.of_comp_left (g := j) (hoA _ (hmaps hy)) ?_
      ((hjl ⟨_, hmaps hy⟩).mdifferentiableAt (by simp)) ((hl y hy).mdifferentiableAt (by simp))
    refine (Orientation.preservesAt_id X.orientation y).congr_of_eventuallyEq ?_
    filter_upwards [hC.mem_nhds hy] with z hz using (hinv.2 hz).symm
  · obtain ⟨h1, h2⟩ := hdinj (hr2 _) (hr2 _) h
    exact Prod.ext h1 (hri h2)
  · have h : ∀ k, (d k ∘ r) '' closedBall 0 1 = d k '' closedBall 0 1 := fun k => by
      rw [image_comp, hrimg]
    rw [h, h]
    exact hO'

end Checks.VerticalCut
