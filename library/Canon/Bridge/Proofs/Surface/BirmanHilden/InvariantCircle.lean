/-
An invariant circle round an isolated fixed point of a continuous involution of the plane.
-/
import Canon.Lemmas.Jordan.CurveTheorem
import Canon.Other.Proofs.Lemmas.Manifold.CompactDomain.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveExhaustion
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Smoothable
import Canon.Other.Proofs.Lemmas.Topology.OneManifoldCircle
import Canon.Other.Proofs.Lemmas.Topology.Plane.EnclosingCurve
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Invariant circles round a fixed point

Near an isolated fixed point an involution of the plane is free, so the orbit space of a punctured
neighbourhood is a surface.  On a part of it with compact closure that surface is smoothable, and a
regular level set of a smooth function separating the two ends lifts to finitely many Jordan curves
invariant under the involution.  Two disjoint curves round the fixed point are nested, so a curve
round the point is its own image.

## Main result

* `Canon.PlaneInvolution.exists_invariant_jordanCurve`: the curve.
-/

noncomputable section

open Set Filter Function Topology Metric Module
open scoped Manifold ContDiff

namespace Canon.PlaneInvolution

/-- Near a point with non-vanishing differential a level is a straight line in a chart. -/
private theorem exists_straightening {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {a : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ ∞ u a) (hd : fderiv ℝ u a ≠ 0) :
    ∃ h : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (ℝ × ℝ),
      a ∈ h.source ∧ ∀ y ∈ h.source, (h y).1 = u y := by
  have hs := hu.hasStrictFDerivAt (by simp)
  have hsurj : (fderiv ℝ u a).range = ⊤ := by
    show LinearMap.range (fderiv ℝ u a).toLinearMap = ⊤
    refine LinearMap.range_eq_top.2 ?_
    obtain ⟨v, hv⟩ := ContinuousLinearMap.exists_ne_zero hd
    exact fun t => ⟨(t / fderiv ℝ u a v) • v, by
      rw [map_smul, smul_eq_mul]
      exact div_mul_cancel₀ t hv⟩
  have hker : finrank ℝ (fderiv ℝ u a).ker = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ u a).toLinearMap
    rw [show ((fderiv ℝ u a).toLinearMap).range = ⊤ from hsurj, finrank_top, finrank_self,
      finrank_euclideanSpace_fin] at h
    omega
  let ψ : (fderiv ℝ u a).ker ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by simpa using hker)
  let e := hs.implicitToOpenPartialHomeomorph u (fderiv ℝ u a) hsurj
  refine ⟨e.trans ((Homeomorph.refl ℝ).prodCongr ψ.toHomeomorph).toOpenPartialHomeomorph,
    ⟨hs.mem_implicitToOpenPartialHomeomorph_source hsurj, trivial⟩, fun y hy => ?_⟩
  exact hs.implicitToOpenPartialHomeomorph_fst hsurj y

/-- An open set covered by a smooth family of charts is a smooth surface. -/
private theorem exists_smooth_opens {X : Type*} [TopologicalSpace X]
    {𝒜 : Set (OpenPartialHomeomorph X ℂ)} (h𝒜 : IsSmoothFamily 𝒜) (Y : TopologicalSpace.Opens X)
    (hY : (Y : Set X) ⊆ ⋃ e ∈ 𝒜, e.source) :
    ∃ cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y,
      @IsManifold ℝ _ _ _ _ _ _ (𝓡 2) ∞ Y _ cs := by
  let r : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hcov : ∀ x : Y, ∃ e ∈ 𝒜, (x : X) ∈ e.source := fun x => by
    obtain ⟨e, he, hx⟩ := mem_iUnion₂.1 (hY x.2)
    exact ⟨e, he, hx⟩
  choose χ hχ hxχ using hcov
  let to2 : OpenPartialHomeomorph X ℂ → OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)) :=
    fun e => e.trans r.toHomeomorph.toOpenPartialHomeomorph
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y :=
    { atlas := {c | ∃ e ∈ 𝒜, ∃ hn : Nonempty Y, c = (to2 e).subtypeRestr hn}
      chartAt := fun x => (to2 (χ x)).subtypeRestr ⟨x⟩
      mem_chart_source := fun x => by simpa [to2] using hxχ x
      chart_mem_atlas := fun x => ⟨_, hχ x, ⟨x⟩, rfl⟩ }
  refine ⟨cs, @isManifold_of_contDiffOn ℝ _ _ _ _ _ _ (𝓡 2) ∞ Y _ cs ?_⟩
  rintro _ _ ⟨e, he, hn, rfl⟩ ⟨e', he', -, rfl⟩
  intro z hz
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
    preimage_id_eq, id_eq] at hz ⊢
  set c := (to2 e).subtypeRestr hn
  have hval : ∀ w ∈ c.target, ((c.symm w : Y) : X) = (to2 e).symm w := fun w hw =>
    (to2 e).subtypeRestr_symm_apply hn hw
  obtain ⟨hz₁, hz₂⟩ := hz
  have hze : r.symm z ∈ e.target := by simpa [to2] using hz₁.1
  have hz₂' : e.symm (r.symm z) ∈ e'.source := by
    rw [mem_preimage, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] at hz₂
    replace hz₂ : ((c.symm z : Y) : X) ∈ (to2 e').source := hz₂
    rw [hval z hz₁] at hz₂
    simpa [to2] using hz₂
  have hreg := h𝒜 e' he' _ hz₂' e he (e.map_target hze)
  rw [e.right_inv hze] at hreg
  refine ((r.contDiff.contDiffAt.comp z (hreg.contDiffAt.comp z r.symm.contDiff.contDiffAt)
    ).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [c.open_target.mem_nhds hz₁] with w hw
  show to2 e' ((c.symm w : Y) : X) = _
  rw [hval w hw]
  rfl

/-- The zero set of a function that is a first coordinate near each of its zeros has arcs. -/
private theorem hasArcs_level {X : Set ℂ} {u : ℂ → ℝ} {t : ℝ}
    (hX : ∀ z ∈ X, ∃ P : OpenPartialHomeomorph ℂ (ℝ × ℝ),
      z ∈ P.source ∧ ∀ y ∈ P.source, (P y).1 = u y ∧ (y ∈ X ↔ u y = t)) :
    HasArcs X := by
  rintro ⟨z, hz⟩
  obtain ⟨P, hzP, hP⟩ := hX z hz
  have hfst : (P z).1 = t := by rw [(hP z hzP).1]; exact (hP z hzP).2.1 hz
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 P.open_target (P z) (P.map_source hzP)
  let ψ : ℝ → ℝ := fun s => (P z).2 + ε / Real.pi * Real.arctan s
  have hψ : IsOpenEmbedding ψ :=
    ((Homeomorph.mulLeft₀ (ε / Real.pi) (by positivity)).trans
      (Homeomorph.addLeft (P z).2)).isOpenEmbedding.comp
      (Real.tanPartialHomeomorph.symm.isOpenEmbedding rfl)
  have hψb : ∀ s, |ψ s - (P z).2| < ε := fun s => by
    simp only [ψ, add_sub_cancel_left, abs_mul, abs_of_pos (div_pos hε Real.pi_pos)]
    have h : |Real.arctan s| < Real.pi / 2 :=
      abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan s, Real.arctan_lt_pi_div_two s⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ Real.pi_pos]
    nlinarith [abs_nonneg (Real.arctan s), Real.pi_pos]
  have hin : ∀ s, (t, ψ s) ∈ P.target := fun s => hball (by
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, hfst]
    simpa [hε] using hψb s)
  have hval : ∀ s, u (P.symm (t, ψ s)) = t := fun s => by
    rw [← (hP _ (P.map_target (hin s))).1, P.right_inv (hin s)]
  let g : ℝ → X := fun s => ⟨P.symm (t, ψ s),
    (hP _ (P.map_target (hin s))).2.2 (hval s)⟩
  have hg : Continuous g := (P.continuousOn_symm.comp_continuous
    (continuous_const.prodMk hψ.continuous) hin).subtype_mk _
  refine ⟨g, .of_continuous_injective_isOpenMap hg (fun s s' h => hψ.injective ?_)
    (fun U hU => ?_), 0, Subtype.ext ?_⟩
  · have h' := congrArg P (congrArg Subtype.val h)
    rw [P.right_inv (hin s), P.right_inv (hin s')] at h'
    exact congrArg Prod.snd h'
  · have hO : IsOpen (P.source ∩ P ⁻¹' (univ ×ˢ (ψ '' U))) :=
      P.isOpen_inter_preimage (isOpen_univ.prod (hψ.isOpenMap U hU))
    convert hO.preimage continuous_subtype_val using 1
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨s, hs, hsy⟩
      have hy' : P.symm (t, ψ s) = y := congrArg Subtype.val hsy
      refine ⟨hy' ▸ P.map_target (hin s), trivial, ?_⟩
      show (P y).2 ∈ ψ '' U
      rw [← hy', P.right_inv (hin s)]
      exact mem_image_of_mem ψ hs
    · rintro ⟨hyP, -, s, hs, hsy⟩
      refine ⟨s, hs, Subtype.ext ?_⟩
      show P.symm (t, ψ s) = y
      rw [hsy, show t = (P y).1 by rw [(hP y hyP).1]; exact ((hP y hyP).2.1 hy).symm,
        P.left_inv hyP]
  · show P.symm (t, ψ 0) = z
    rw [show ψ 0 = (P z).2 by simp [ψ], ← hfst, P.left_inv hzP]

/-- Of an invariant family of disjoint Jordan curves, one round the fixed point is invariant,
with the point inside. -/
private theorem image_eq_of_disjoint_or_eq {σ : ℂ → ℂ} {R : ℝ} {r : ℝ}
    (hc : ContinuousOn σ (ball 0 R)) (h0 : σ 0 = 0)
    (hinv : ∀ z ∈ ball (0 : ℂ) r, σ z ∈ ball (0 : ℂ) R ∧ σ (σ z) = z)
    {γ : Circle → ℂ} (hγ : Continuous γ) (hinj : Injective γ) (hsub : range γ ⊆ ball 0 r)
    (hrR : r ≤ R)
    (hin : (0 : ℂ) ∈ Jordan.inside (range γ))
    (hdis : Disjoint (σ '' range γ) (range γ) ∨ σ '' range γ = range γ) :
    σ '' range γ = range γ ∧ σ '' Jordan.inside (range γ) = Jordan.inside (range γ) := by
  set C := range γ
  have hC : IsCompact C := isCompact_range hγ
  have hbR : ball (0 : ℂ) r ⊆ ball 0 R := ball_subset_ball hrR
  -- the inside lies in the ball
  have hball : ∀ K : Set ℂ, IsCompact K → K ⊆ ball 0 r → Jordan.inside K ⊆ ball 0 r := by
    intro K hK hKr z hz
    obtain ⟨ρ, hρ, hKρ⟩ : ∃ ρ < r, K ⊆ closedBall 0 ρ := by
      obtain ⟨ρ, hρ, h⟩ := exists_lt_subset_ball hK.isClosed hKr
      exact ⟨ρ, hρ, h.trans ball_subset_closedBall⟩
    by_contra hcon
    refine disjoint_left.1 (Jordan.disjoint_inside_outside K) hz
      (Jordan.compl_closedBall_subset_outside hKρ fun h => hcon ?_)
    rw [mem_closedBall] at h
    exact mem_ball.2 (h.trans_lt hρ)
  set D := Jordan.inside C
  have hD : D ⊆ ball 0 r := hball C hC hsub
  have hcell : ∀ z ∈ D ∪ C, z ∈ ball (0 : ℂ) r := fun z hz => hz.elim (@hD z) (@hsub z)
  have hσC : IsCompact (σ '' C) := hC.image_of_continuousOn (hc.mono (hsub.trans hbR))
  -- the image of the inside is the inside of the image
  have himg : σ '' D = Jordan.inside (σ '' C) := by
    have hinjσ : InjOn σ (ball 0 r) := fun a ha b hb e => by
      rw [← (hinv a ha).2, e, (hinv b hb).2]
    have hdisj : Disjoint (σ '' D) (σ '' C) := by
      refine disjoint_left.2 ?_
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
      exact disjoint_left.1 (Jordan.disjoint_inside C) ha
        (hinjσ (hsub hb) (hD ha) e ▸ hb)
    have hpre : IsPreconnected (σ '' D) :=
      (Jordan.isConnected_inside_range hγ hinj).isPreconnected.image σ
        (hc.mono (hD.trans hbR))
    have hopen : IsOpen (σ '' D) := isOpen_image_of_planeCharts hasPlaneCharts_plane
      hasPlaneCharts_plane (Jordan.isOpen_inside hC.isClosed) (hc.mono (hD.trans hbR))
      (hinjσ.mono hD)
    have hcl : IsCompact (σ '' (D ∪ C)) := by
      refine IsCompact.image_of_continuousOn ?_ (hc.mono fun z hz => hbR (hcell z hz))
      refine ((Jordan.isBounded_inside hC).union hC.isBounded).isCompact_closure.of_isClosed_subset
        ?_ subset_closure
      rw [← closure_eq_iff_isClosed, closure_union, hC.isClosed.closure_eq]
      refine Subset.antisymm (union_subset (fun z hz => ?_) subset_union_right)
        (union_subset_union_left _ subset_closure)
      rw [closure_eq_self_union_frontier] at hz
      exact hz.imp id fun h => Jordan.frontier_inside_subset hC.isClosed h
    refine Subset.antisymm (fun w hw => ⟨fun h => disjoint_left.1 hdisj hw h, ?_⟩) fun w hw => ?_
    · refine (hcl.isBounded.subset (image_mono subset_union_left)).subset ?_
      intro v hv
      by_contra hv'
      -- the component would leave the compact image
      have hsplit : connectedComponentIn (σ '' C)ᶜ w ⊆ σ '' D ∪ (σ '' (D ∪ C))ᶜ := fun x hx => by
        by_cases h : x ∈ σ '' (D ∪ C)
        · rw [image_union] at h
          exact .inl (h.resolve_right fun h' => connectedComponentIn_subset _ _ hx h')
        · exact .inr h
      exact hv' (isPreconnected_connectedComponentIn.subset_left_of_subset_union hopen
        hcl.isClosed.isOpen_compl (disjoint_compl_right.mono_left (image_mono subset_union_left))
        hsplit ⟨w, mem_connectedComponentIn fun h => disjoint_left.1 hdisj hw h, hw⟩ hv)
    · -- the inside of the image is connected, so it is this component
      obtain ⟨γ', hγ', hinj', hr'⟩ : ∃ γ' : Circle → ℂ, Continuous γ' ∧ Injective γ' ∧
          range γ' = σ '' C := ⟨σ ∘ γ, hc.comp_continuous hγ fun z => hbR (hsub ⟨z, rfl⟩),
        fun a b e => hinj (hinjσ (hsub ⟨a, rfl⟩) (hsub ⟨b, rfl⟩) e), range_comp σ γ⟩
      have h0in : (0 : ℂ) ∈ Jordan.inside (σ '' C) := by
        refine ⟨fun h => disjoint_left.1 hdisj ⟨0, hin, h0⟩ h, ?_⟩
        refine hcl.isBounded.subset ((fun v hv => ?_ : connectedComponentIn (σ '' C)ᶜ 0 ⊆ _))
        by_contra hv'
        have hsplit : connectedComponentIn (σ '' C)ᶜ 0 ⊆ σ '' D ∪ (σ '' (D ∪ C))ᶜ :=
          fun x hx => by
          by_cases h : x ∈ σ '' (D ∪ C)
          · rw [image_union] at h
            exact .inl (h.resolve_right fun h' => connectedComponentIn_subset _ _ hx h')
          · exact .inr h
        exact hv' (image_mono subset_union_left
          (isPreconnected_connectedComponentIn.subset_left_of_subset_union hopen
          hcl.isClosed.isOpen_compl (disjoint_compl_right.mono_left (image_mono subset_union_left))
          hsplit ⟨0, mem_connectedComponentIn fun h => disjoint_left.1 hdisj ⟨0, hin, h0⟩ h,
            ⟨0, hin, h0⟩⟩ hv))
      have hcon : IsPreconnected (Jordan.inside (σ '' C)) :=
        hr' ▸ (Jordan.isConnected_inside_range hγ' hinj').isPreconnected
      have hsub' : Jordan.inside (σ '' C) ⊆ σ '' D ∪ (σ '' (D ∪ C))ᶜ := fun x hx => by
        by_cases h : x ∈ σ '' (D ∪ C)
        · rw [image_union] at h
          exact .inl (h.resolve_right fun h' => hx.1 h')
        · exact .inr h
      exact hcon.subset_left_of_subset_union hopen hcl.isClosed.isOpen_compl
        (disjoint_compl_right.mono_left (image_mono subset_union_left)) hsub'
        ⟨0, h0in, ⟨0, hin, h0⟩⟩ hw
  rcases hdis with hdis | heq
  swap
  · exact ⟨heq, by rw [himg, heq]⟩
  -- two disjoint curves round the point are nested
  exfalso
  have hne : C.Nonempty := range_nonempty γ
  have h0σ : (0 : ℂ) ∈ σ '' D := ⟨0, hin, h0⟩
  have key : D ⊆ σ '' D ∨ σ '' D ⊆ D := by
    -- the image of the curve is connected and misses the curve
    rcases (isPreconnected_range hγ).image σ (hc.mono (hsub.trans hbR))
      |>.subset_or_subset (Jordan.isOpen_inside hC.isClosed) (Jordan.isOpen_outside hC.isClosed)
        (Jordan.disjoint_inside_outside C) (fun x hx => by
          rw [Jordan.inside_union_outside]
          exact fun h => disjoint_left.1 hdis hx h) with h | h
    · -- then the inside of the image avoids the outside
      refine .inr (himg ▸ fun x hx => ?_)
      by_contra hxD
      have hout : Jordan.outside C ∪ C ⊆ (σ '' C)ᶜ := union_subset
        (fun z hz hz' => disjoint_left.1 (Jordan.disjoint_inside_outside C) (h hz') hz)
        (fun z hz hz' => disjoint_left.1 hdis hz' hz)
      have hpre : IsPreconnected (Jordan.outside C ∪ C) := by
        refine (Jordan.isConnected_outside_range hγ).isPreconnected.subset_closure
          subset_union_left (union_subset subset_closure fun z hz => ?_)
        rw [closure_eq_self_union_frontier, Jordan.frontier_outside_range hγ hinj]
        exact .inr hz
      have hxO : x ∈ Jordan.outside C ∪ C := by
        by_cases hxC : x ∈ C
        · exact .inr hxC
        · exact .inl ((Jordan.mem_inside_or_mem_outside hxC).resolve_left hxD)
      exact Jordan.not_isBounded_outside hC ((hx.2.subset
        (hpre.subset_connectedComponentIn hxO hout)).subset subset_union_left)
    · refine .inl fun x hx => himg ▸ ?_
      have hpre : IsPreconnected D := (Jordan.isConnected_inside_range hγ hinj).isPreconnected
      have hDc : D ⊆ (σ '' C)ᶜ := fun z hz hz' =>
        disjoint_left.1 (Jordan.disjoint_inside_outside C) hz (h hz')
      have h0' : (0 : ℂ) ∈ Jordan.inside (σ '' C) := himg ▸ h0σ
      exact Jordan.connectedComponentIn_subset_inside h0'
        (hpre.subset_connectedComponentIn hin hDc hx)
  have hDD : σ '' D = D := by
    rcases key with h | h
    · refine Subset.antisymm ?_ h
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨b, hb, rfl⟩ := h ha
      rwa [(hinv b (hD hb)).2]
    · refine Subset.antisymm h fun a ha => ?_
      exact ⟨σ a, h ⟨a, ha, rfl⟩, (hinv a (hD ha)).2⟩
  -- equal insides have equal frontiers
  obtain ⟨c, hc'⟩ := hne
  have hfr : frontier D = C := Jordan.frontier_inside_range hγ hinj
  have hcfr : c ∈ σ '' C := Jordan.frontier_inside_subset hσC.isClosed
    (by rw [← himg, hDD, hfr]; exact hc')
  exact disjoint_left.1 hdis hcfr hc'

/-- **An invariant circle.** An involution of the plane near an isolated fixed point leaves
invariant a Jordan curve round the point, as near as desired, and its inside. -/
theorem exists_invariant_jordanCurve {σ : ℂ → ℂ} {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hc : ContinuousOn σ (ball 0 R)) (h0 : σ 0 = 0)
    (hinv : ∀ z ∈ ball (0 : ℂ) r, σ z ∈ ball (0 : ℂ) R ∧ σ (σ z) = z)
    (hfix : ∀ z ∈ ball (0 : ℂ) R, σ z = z → z = 0) :
    ∃ γ : Circle → ℂ, Continuous γ ∧ Injective γ ∧ range γ ⊆ ball 0 r ∧
      (0 : ℂ) ∈ Jordan.inside (range γ) ∧ σ '' range γ = range γ ∧
      σ '' Jordan.inside (range γ) = Jordan.inside (range γ) := by
  classical
  -- the punctured invariant neighbourhood and its orbit space
  set W : Set ℂ := {z | z ≠ 0 ∧ z ∈ ball 0 r ∧ σ z ∈ ball 0 r}
  have hWo : IsOpen W := by
    have h1 : IsOpen (ball (0 : ℂ) r ∩ σ ⁻¹' ball 0 r) :=
      (hc.mono (ball_subset_ball hrR)).isOpen_inter_preimage isOpen_ball isOpen_ball
    exact isOpen_ne.inter h1
  have hWσ : ∀ z ∈ W, σ z ∈ W ∧ σ (σ z) = z := fun z ⟨hz0, hz, hσz⟩ =>
    ⟨⟨fun e => hz0 (by rw [← (hinv z hz).2, e, h0]), hσz, by rwa [(hinv z hz).2]⟩, (hinv z hz).2⟩
  let τ : W → W := fun z => ⟨σ z, (hWσ z z.2).1⟩
  have hτc : Continuous τ :=
    ((hc.mono fun z hz => ball_subset_ball hrR hz.2.1).comp_continuous continuous_subtype_val
      fun z => z.2).subtype_mk _
  have hττ : ∀ z, τ (τ z) = z := fun z => Subtype.ext (hWσ z z.2).2
  have hτne : ∀ z, τ z ≠ z := fun z e =>
    z.2.1 (hfix z (ball_subset_ball hrR z.2.2.1) (congrArg Subtype.val e))
  let st : Setoid W :=
    { r := fun a b => b = a ∨ b = τ a
      iseqv := ⟨fun a => .inl rfl, fun {a b} h => by
        rcases h with rfl | rfl
        exacts [.inl rfl, .inr (hττ a).symm], fun {a b c} h h' => by
        rcases h with rfl | rfl <;> rcases h' with rfl | rfl
        exacts [.inl rfl, .inr rfl, .inr rfl, .inl (hττ a)]⟩ }
  let π : W → Quotient st := Quotient.mk st
  have hπ : Continuous π := continuous_quotient_mk'
  have hπτ : ∀ a, π (τ a) = π a := fun a => Quotient.sound (.inr (hττ a).symm)
  have hπe : ∀ a b, π a = π b → b = a ∨ b = τ a := fun a b h => Quotient.exact h
  have hsat : ∀ U : Set W, π ⁻¹' (π '' U) = U ∪ τ ⁻¹' U := fun U => by
    ext a
    refine ⟨fun ⟨b, hb, e⟩ => ?_, fun h => h.elim (fun h => ⟨a, h, rfl⟩)
      fun h => ⟨τ a, h, hπτ a⟩⟩
    rcases hπe a b e.symm with rfl | rfl
    exacts [.inl hb, .inr hb]
  have hπo : IsOpenMap π := fun U hU => by
    show IsOpen (π ⁻¹' (π '' U))
    rw [hsat]
    exact hU.union (hU.preimage hτc)
  have : T2Space (Quotient st) := by
    refine ⟨?_⟩
    rintro ⟨a⟩ ⟨b⟩ hab
    have hab1 : a ≠ b := fun e => hab (congrArg π e)
    have hab2 : τ a ≠ b := fun e => hab ((hπτ a).symm.trans (congrArg π e))
    obtain ⟨U, U', hU, hU', haU, hbU', hUU'⟩ := t2_separation hab1
    obtain ⟨O, O', hO, hO', haO, hbO', hOO'⟩ := t2_separation hab2
    refine ⟨π '' (U ∩ τ ⁻¹' O), π '' (U' ∩ O'), hπo _ (hU.inter (hO.preimage hτc)),
      hπo _ (hU'.inter hO'), ⟨a, ⟨haU, haO⟩, rfl⟩, ⟨b, ⟨hbU', hbO'⟩, rfl⟩,
      disjoint_left.2 ?_⟩
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    rcases hπe x y e.symm with rfl | rfl
    · exact disjoint_left.1 hUU' hx.1 hy.1
    · exact disjoint_left.1 hOO' hx.2 hy.2
  have hloc : ∀ a, ∃ Q : OpenPartialHomeomorph W (Quotient st), a ∈ Q.source ∧
      EqOn Q π Q.source := fun a => by
    obtain ⟨U, U', hU, hU', haU, haU', hUU'⟩ := t2_separation (hτne a).symm
    set O := U ∩ τ ⁻¹' U'
    have hinj : InjOn π O := fun x hx y hy e => by
      rcases hπe x y e with rfl | rfl
      · rfl
      · exact absurd hx.2 (disjoint_left.1 hUU' hy.1)
    have : Nonempty W := ⟨a⟩
    exact ⟨.ofContinuousOpen (hinj.toPartialEquiv π O) hπ.continuousOn hπo
      (hU.inter (hU'.preimage hτc)), ⟨haU, haU'⟩, fun x _ => rfl⟩
  let WO : TopologicalSpace.Opens ℂ := ⟨W, hWo⟩
  have hcharts : HasPlaneCharts (Quotient st) := by
    rintro ⟨a⟩
    obtain ⟨Q, ha, hQ⟩ := hloc a
    refine ⟨Q.symm.trans (WO.openPartialHomeomorphSubtypeCoe ⟨a⟩), ?_⟩
    exact ⟨by rw [show Quot.mk _ a = Q a from (hQ ha).symm]; exact Q.map_source ha, trivial⟩
  have : LocallyCompactSpace W := hWo.locallyCompactSpace
  have : LocallyCompactSpace (Quotient st) :=
    IsOpenQuotientMap.locallyCompactSpace ⟨Quotient.mk_surjective, hπ, hπo⟩
  have : SecondCountableTopology (Quotient st) :=
    TopologicalSpace.Quotient.secondCountableTopology hπo
  -- an invariant compact set separating the point from infinity
  obtain ⟨ρ, hρ, hρW⟩ : ∃ ρ > 0, ∀ z ∈ closedBall (0 : ℂ) ρ, z ∈ ball 0 r ∧ σ z ∈ ball 0 r := by
    have h1 : ball (0 : ℂ) r ∩ σ ⁻¹' ball 0 r ∈ 𝓝 0 :=
      ((hc.mono (ball_subset_ball hrR)).isOpen_inter_preimage isOpen_ball isOpen_ball).mem_nhds
        ⟨mem_ball_self hr, by simp [h0, hr]⟩
    obtain ⟨ρ, hρ, h⟩ := nhds_basis_closedBall.mem_iff.1 h1
    exact ⟨ρ, hρ, fun z hz => h hz⟩
  set G : Set ℂ := closedBall 0 ρ ∪ σ '' closedBall 0 ρ
  have hG : IsCompact G := (isCompact_closedBall _ _).union
    ((isCompact_closedBall _ _).image_of_continuousOn
      (hc.mono fun z hz => ball_subset_ball hrR (hρW z hz).1))
  have hGW : ∀ z ∈ G, z ≠ 0 → z ∈ W := by
    rintro z (hz | ⟨y, hy, rfl⟩) hz0
    · exact ⟨hz0, hρW z hz⟩
    · exact ⟨hz0, (hρW y hy).2, by rw [(hinv y (hρW y hy).1).2]; exact (hρW y hy).1⟩
  have hGint : (0 : ℂ) ∈ interior G :=
    interior_mono subset_union_left (mem_interior.2
      ⟨ball 0 ρ, ball_subset_closedBall, isOpen_ball, mem_ball_self hρ⟩)
  set L₀ : Set ℂ := frontier G
  have hL₀W : L₀ ⊆ W := fun z hz =>
    hGW z (hG.isClosed.frontier_subset hz) fun e => hz.2 (e ▸ hGint)
  have hL₀ : IsCompact L₀ := hG.of_isClosed_subset isClosed_frontier hG.isClosed.frontier_subset
  set K : Set (Quotient st) := π '' (Subtype.val ⁻¹' L₀)
  have hK : IsCompact K :=
    (Subtype.isCompact_iff.2 (by rwa [image_preimage_eq_of_subset
      (by rwa [Subtype.range_coe])] :
        IsCompact (Subtype.val '' (Subtype.val ⁻¹' L₀ : Set W)))).image hπ
  -- a smooth structure near it
  obtain ⟨𝒜, h𝒜, hcov⟩ := exists_isSmoothFamily_of_isCompact hcharts hK
  set Y : TopologicalSpace.Opens (Quotient st) :=
    ⟨⋃ e ∈ 𝒜, e.source, isOpen_biUnion fun e _ => e.open_source⟩
  obtain ⟨cs, hcs⟩ := exists_smooth_opens h𝒜 Y rfl.subset
  have : SigmaCompactSpace Y :=
    have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) Y
    inferInstance
  set K' : Set Y := Subtype.val ⁻¹' K
  have hK' : IsCompact K' := Subtype.isCompact_iff.2 (by
    rwa [image_preimage_eq_of_subset fun x hx => ?_]
    obtain ⟨e, he, hxe⟩ := hcov x hx
    exact ⟨⟨x, mem_iUnion₂.2 ⟨e, he, hxe⟩⟩, rfl⟩)
  obtain ⟨L, hL, hKL, -⟩ :=
    have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) Y
    exists_compact_between hK' isOpen_univ (subset_univ _)
  obtain ⟨f, hf1, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞))
    (𝓡 2) hK'.isClosed hKL
  obtain ⟨t, ht, hreg⟩ := exists_regularValue f.contMDiff
  -- the function upstairs
  let u : ℂ → ℝ := fun z => if h : z ∈ W then
    (if h' : π ⟨z, h⟩ ∈ Y then f ⟨π ⟨z, h⟩, h'⟩ else 0) else 0
  set M : Set W := π ⁻¹' (Subtype.val '' L)
  have hM : IsCompact M := by
    have hclosed : IsClosedMap π := fun S hS => by
      rw [← isOpen_compl_iff, show (π '' S)ᶜ = π '' (π ⁻¹' (π '' S))ᶜ from ?_]
      · have h1 : IsClosed (π ⁻¹' (π '' S)) := by
          rw [hsat]
          exact hS.union (hS.preimage hτc)
        exact hπo _ h1.isOpen_compl
      · rw [← preimage_compl, image_preimage_eq _ Quotient.mk_surjective]
    refine (isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨hπ, hclosed, fun y => ?_⟩
      ).isCompact_preimage (hL.image continuous_subtype_val)
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective y
    exact ((Set.toFinite ({a, τ a} : Set W)).subset fun b hb => by
      rcases hπe a b hb.symm with rfl | rfl <;> simp).isCompact
  have hMc : IsCompact (Subtype.val '' M) := hM.image continuous_subtype_val
  have hu0 : ∀ z ∉ Subtype.val '' M, u z = 0 := fun z hz => by
    simp only [u]
    split_ifs with h h'
    · exact hf0 _ fun hL => hz ⟨⟨z, h⟩, ⟨_, hL, rfl⟩, rfl⟩
    all_goals rfl
  have huY : ∀ (a : W) (h' : π a ∈ Y), u a = f ⟨π a, h'⟩ := fun a h' => by
    simp only [u, dif_pos a.2, Subtype.coe_eta, dif_pos h']
  have huc : Continuous u := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ Subtype.val '' M
    · obtain ⟨a, ⟨y, -, hy⟩, rfl⟩ := hz
      have haY : π a ∈ Y := hy ▸ y.2
      have hO : IsOpen (π ⁻¹' (Y : Set (Quotient st))) := Y.2.preimage hπ
      have h1 : ContinuousAt (u ∘ Subtype.val : W → ℝ) a := by
        refine ContinuousOn.continuousAt ?_ (hO.mem_nhds haY)
        rw [continuousOn_iff_continuous_domRestrict]
        exact (f.contMDiff.continuous.comp ((hπ.comp continuous_subtype_val).subtype_mk
          fun x : π ⁻¹' (Y : Set _) => x.2)).congr fun x => (huY x.1 x.2).symm
      exact (hWo.isOpenEmbedding_subtypeVal.continuousAt_iff).1 h1
    · exact continuousAt_const.congr (eventually_of_mem (hMc.isClosed.isOpen_compl.mem_nhds hz)
        fun x hx => (hu0 x hx).symm)
  have huW : ∀ z, u z ≠ 0 → z ∈ W := fun z hz => by
    by_contra h
    exact hz (by simp [u, h])
  have huσ : ∀ z ∈ W, u (σ z) = u z := fun z hz => by
    simp only [u, dif_pos hz, dif_pos (hWσ z hz).1]
    have e : π ⟨σ z, (hWσ z hz).1⟩ = π ⟨z, hz⟩ := hπτ ⟨z, hz⟩
    by_cases h : π ⟨z, hz⟩ ∈ Y
    · simp only [dif_pos h, dif_pos (e.symm ▸ h : π ⟨σ z, (hWσ z hz).1⟩ ∈ Y)]
      exact congrArg f (Subtype.ext e)
    · simp only [dif_neg h, dif_neg (e.symm ▸ h : π ⟨σ z, (hWσ z hz).1⟩ ∉ Y)]
  set X : Set ℂ := u ⁻¹' {t}
  have hXW : ∀ z ∈ X, z ∈ W := fun z hz => huW z (by rw [show u z = t from hz]; exact ht.1.ne')
  have hXc : IsCompact X := hMc.of_isClosed_subset (isClosed_singleton.preimage huc) fun z hz =>
    by_contra fun h => ht.1.ne' ((show u z = t from hz).symm.trans (hu0 z h))
  -- the level is straight near each of its points
  have hflat : ∀ z ∈ X, ∃ P : OpenPartialHomeomorph ℂ (ℝ × ℝ),
      z ∈ P.source ∧ ∀ y ∈ P.source, (P y).1 = u y ∧ (y ∈ X ↔ u y = t) := by
    intro z hz
    have hzW := hXW z hz
    have hzY : π ⟨z, hzW⟩ ∈ Y := by
      by_contra h
      exact ht.1.ne' ((show u z = t from hz).symm.trans (by simp [u, hzW, h]))
    set v : Y := ⟨π ⟨z, hzW⟩, hzY⟩
    obtain ⟨w, hvw, hd⟩ := hreg v ((huY ⟨z, hzW⟩ hzY).symm.trans hz)
    set c := chartAt (EuclideanSpace ℝ (Fin 2)) w
    have hsm : ContDiffAt ℝ ∞ (f ∘ c.symm) (c v) :=
      contMDiffAt_iff_contDiffAt.1 (f.contMDiff.contMDiffAt.comp (c v)
        ((contMDiffOn_chart_symm (n := ∞) (x := w)).contMDiffAt
          (c.open_target.mem_nhds (c.map_source hvw))))
    obtain ⟨h, hvh, hh⟩ := exists_straightening hsm hd
    obtain ⟨Q, hzQ, hQ⟩ := hloc ⟨z, hzW⟩
    let e₁ : OpenPartialHomeomorph W ℂ := WO.openPartialHomeomorphSubtypeCoe ⟨⟨z, hzW⟩⟩
    let e₂ := Y.openPartialHomeomorphSubtypeCoe ⟨v⟩
    let P := (((e₁.symm.trans Q).trans e₂.symm).trans c).trans h
    have hz₁ : e₁.symm z = ⟨z, hzW⟩ := e₁.left_inv (x := ⟨z, hzW⟩) (by simp [e₁])
    have hv₂ : e₂.symm (π ⟨z, hzW⟩) = v := e₂.left_inv (x := v) (by simp [e₂])
    refine ⟨P, ?_, fun y hy => ?_⟩
    · simp only [P, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage,
        OpenPartialHomeomorph.coe_trans, comp_apply, hz₁, hQ hzQ, hv₂]
      exact ⟨⟨⟨⟨by simpa [e₁, WO] using hzW, hzQ⟩, by simpa [e₂] using hzY⟩, hvw⟩, hvh⟩
    · simp only [P, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage,
        OpenPartialHomeomorph.coe_trans, comp_apply] at hy ⊢
      obtain ⟨⟨⟨⟨hy₁, hyQ⟩, hy₂⟩, hyc⟩, hyh⟩ := hy
      have hyW : y ∈ W := by simpa [e₁, WO] using hy₁
      have hy1 : e₁.symm y = ⟨y, hyW⟩ := e₁.left_inv (x := ⟨y, hyW⟩) (by simp [e₁])
      rw [hy1, hQ (hy1 ▸ hyQ)] at hy₂ hyc hyh ⊢
      have hyY : π ⟨y, hyW⟩ ∈ Y := by simpa [e₂] using hy₂
      have hy2 : e₂.symm (π ⟨y, hyW⟩) = ⟨π ⟨y, hyW⟩, hyY⟩ :=
        e₂.left_inv (x := (⟨π ⟨y, hyW⟩, hyY⟩ : Y)) (by simp [e₂])
      rw [hy2] at hyc hyh ⊢
      refine ⟨?_, Iff.rfl⟩
      rw [hh _ hyh, comp_apply, c.left_inv hyc]
      exact (huY ⟨y, hyW⟩ hyY).symm
  have harcs := hasArcs_level hflat
  -- one of its circles surrounds the point
  have : CompactSpace X := isCompact_iff_compactSpace.1 hXc
  have := harcs.locallyConnectedSpace
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (connectedComponent : X → Set X)
    (fun _ => isOpen_connectedComponent) fun x _ => mem_iUnion.2 ⟨x, mem_connectedComponent⟩
  let ι := {S : Set X // S ∈ connectedComponent '' (s : Set X)}
  have : Finite ι := Finite.Set.finite_image _ _
  let k : ι → Set ℂ := fun S => Subtype.val '' S.1
  have hk : ∀ S, IsCompact (k S) := fun S => by
    obtain ⟨x, -, hx⟩ := S.2
    exact (isClosed_connectedComponent.isCompact.image continuous_subtype_val :
      IsCompact (Subtype.val '' connectedComponent x)) |> fun h => by simpa [k, ← hx] using h
  have hkd : Pairwise (Disjoint on k) := fun S S' hne => by
    obtain ⟨x, -, hx⟩ := S.2
    obtain ⟨x', -, hx'⟩ := S'.2
    refine (disjoint_image_iff Subtype.val_injective).2 (disjoint_left.2 fun y hy hy' => hne ?_)
    rw [← hx] at hy
    rw [← hx'] at hy'
    exact Subtype.ext (hx.symm.trans ((connectedComponent_eq hy).trans
      ((connectedComponent_eq hy').symm.trans hx')))
  have hkU : ⋃ S, k S = X := by
    refine Subset.antisymm (iUnion_subset fun S => Subtype.coe_image_subset X _) fun z hz => ?_
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hs (mem_univ (⟨z, hz⟩ : X)))
    exact mem_iUnion.2 ⟨⟨_, mem_image_of_mem _ hx⟩, ⟨z, hz⟩, hzx, rfl⟩
  have hu00 : u 0 = 0 := by simp [u, W]
  have h0X : (0 : ℂ) ∉ ⋃ S, k S := by
    rw [hkU]
    exact fun h => ht.1.ne' (h.symm.trans hu00)
  have hbdd : Bornology.IsBounded (connectedComponentIn (⋃ S, k S)ᶜ 0) := by
    rw [hkU] at h0X ⊢
    refine hG.isBounded.subset (Subset.trans ?_ interior_subset)
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_interior
      hG.isClosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset) (fun z hz => ?_)
      ⟨0, mem_connectedComponentIn h0X, hGint⟩
    by_contra h
    rw [mem_union, not_or, mem_compl_iff, not_not] at h
    have hzL : z ∈ L₀ := ⟨subset_closure h.2, h.1⟩
    have hz1 : u z = 1 := by
      have hzW := hL₀W hzL
      have hzK : π ⟨z, hzW⟩ ∈ K := ⟨⟨z, hzW⟩, hzL, rfl⟩
      obtain ⟨e, he, hze⟩ := hcov _ hzK
      have hzY : π ⟨z, hzW⟩ ∈ Y := mem_iUnion₂.2 ⟨e, he, hze⟩
      exact (huY ⟨z, hzW⟩ hzY).trans (hf1.self_of_nhdsSet ⟨_, hzY⟩ hzK)
    obtain ⟨x, hx, hxt⟩ := isPreconnected_connectedComponentIn.intermediate_value
      (mem_connectedComponentIn h0X) hz huc.continuousOn
      (show t ∈ Icc (u 0) (u z) from ⟨hu00.le.trans ht.1.le, hz1 ▸ ht.2.le⟩)
    exact connectedComponentIn_subset _ _ hx hxt
  obtain ⟨S, hS⟩ := exists_isBounded_connectedComponentIn hk hkd h0X hbdd
  obtain ⟨x, -, hx⟩ := S.2
  obtain ⟨e⟩ := (harcs.connectedComponent_circle x).2
  let γ : Circle → ℂ := fun z => ((e.symm z : X) : ℂ)
  have hγ : Continuous γ := by fun_prop
  have hinj : Injective γ := fun a b h => e.symm.injective (Subtype.ext (Subtype.ext h))
  have hrange : range γ = k S := by
    show range ((fun y : X => (y : ℂ)) ∘ Subtype.val ∘ e.symm) = Subtype.val '' S.1
    rw [range_comp, range_comp, e.symm.surjective.range_eq, image_univ, Subtype.range_coe, hx]
  have hkX : k S ⊆ X := hkU ▸ subset_iUnion k S
  have hkr : k S ⊆ ball 0 r := fun z hz => (hXW z (hkX hz)).2.1
  have hin : (0 : ℂ) ∈ Jordan.inside (k S) := ⟨fun h => h0X (mem_iUnion.2 ⟨S, h⟩), hS⟩
  have hσX : σ '' k S ⊆ X := by
    rintro _ ⟨z, hz, rfl⟩
    exact (huσ z (hXW z (hkX hz))).trans (hkX hz)
  -- the image is one of the circles
  have hdis : Disjoint (σ '' k S) (k S) ∨ σ '' k S = k S := by
    by_cases h : Disjoint (σ '' k S) (k S)
    · exact .inl h
    refine .inr ?_
    obtain ⟨w, ⟨z, hz, rfl⟩, hw⟩ := not_disjoint_iff.1 h
    have hpre : IsPreconnected (Subtype.val ⁻¹' (σ '' k S) : Set X) := by
      rw [IsInducing.subtypeVal.isPreconnected_image.symm, image_preimage_eq_of_subset (by
        rwa [Subtype.range_coe]), ← hrange]
      exact (isPreconnected_range hγ).image σ (hc.mono fun y hy => ball_subset_ball hrR
        (hkr (hrange ▸ hy)))
    have hsubS : σ '' k S ⊆ k S := fun v hv => by
      obtain ⟨w', hw', hw'eq⟩ := hw
      refine ⟨⟨v, hσX hv⟩, ?_, rfl⟩
      rw [← hx, connectedComponent_eq (hx ▸ hw' : w' ∈ connectedComponent x)]
      exact hpre.subset_connectedComponent (by
        show (w' : ℂ) ∈ σ '' k S
        rw [hw'eq]; exact mem_image_of_mem σ hz) hv
    exact Subset.antisymm hsubS fun v hv =>
      ⟨σ v, hsubS (mem_image_of_mem σ hv), (hinv v (hkr hv)).2⟩
  rw [← hrange] at hkr hin hdis
  obtain ⟨h1, h2⟩ := image_eq_of_disjoint_or_eq hc h0 hinv hγ hinj hkr hrR hin hdis
  exact ⟨γ, hγ, hinj, hkr, hin, h1, h2⟩

end Canon.PlaneInvolution
