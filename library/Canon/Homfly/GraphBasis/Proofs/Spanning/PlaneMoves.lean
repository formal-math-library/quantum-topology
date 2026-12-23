/-
Motions of space along horizontal planes that move finitely many framed points.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.Drawable
import Canon.Lemmas.RibbonGraph.AvoidingPoints
import Canon.Lemmas.RibbonGraph.RowSqueeze
import Canon.Lemmas.RibbonGraph.Surface.Diagram
import Canon.Lemmas.RibbonGraph.Surface.Slicing.StraightenCoords

/-!
# Motions along horizontal planes

A contracting displacement of each horizontal plane with compact support is a supported
diffeomorphism of space.  Finitely many framed points of the open square are carried to any others
by such motions, composed, in a thin slab over the square.

## Main definitions

* `SkeinStructure.GraphBasis.squareSlab`: a slab over the open square.

## Main results

* `SkeinStructure.GraphBasis.exists_shear`: a displacement of planes as a diffeomorphism.
* `SkeinStructure.GraphBasis.exists_motions`: affine displacements near finitely many points.
* `SkeinStructure.GraphBasis.exists_framed_move`: framed points moved in a slab.
-/

open RibbonGraphB Set Filter Function Metric
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace SkeinStructure.GraphBasis

/-- The slab of height `2 * η` about the height `a` over the open square. -/
def squareSlab (a η : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | (p.1, p.2.1) ∈ openSquare ∧ p.2.2 ∈ Ioo (a - η) (a + η)}

/-- The slab is open. -/
theorem isOpen_squareSlab (a η : ℝ) : IsOpen (squareSlab a η) :=
  ((isOpen_Ioo.prod isOpen_Ioo).preimage
    (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)))
    |>.inter (isOpen_Ioo.preimage (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => p.2.2))

/-- **A displacement of the horizontal planes.** -/
theorem exists_shear {D : ℝ × ℝ × ℝ → ℝ × ℝ} (hD : ContDiff ℝ ∞ D)
    (hlip : ∀ h, LipschitzWith (1 / 2) fun x => D (h, x)) {O K : Set (ℝ × ℝ × ℝ)}
    (hK : IsCompact K) (hKO : K ⊆ O) (hout : ∀ p ∉ K, D (p.2.2, p.1, p.2.1) = 0) :
    ∃ g : SpaceDiffeo, IsSupportedIn g O ∧ ∀ p, g p =
      (p.1 + (D (p.2.2, p.1, p.2.1)).1, p.2.1 + (D (p.2.2, p.1, p.2.1)).2, p.2.2) := by
  set f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
    (p.1 + (D (p.2.2, p.1, p.2.1)).1, p.2.1 + (D (p.2.2, p.1, p.2.1)).2, p.2.2) with hf
  have hfs : ContDiff ℝ ∞ f := by fun_prop
  have hfix : ∀ p ∉ K, f p = p := fun p hp => by simp [hf, hout p hp]
  have hinj : Injective f := fun p q h => by
    simp only [hf, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have e : (p.1, p.2.1) = (q.1, q.2.1) :=
      add_smul_injective (hlip q.2.2) (right_mem_Icc.2 zero_le_one)
        (Prod.ext (by simpa [h3] using h1) (by simpa [h3] using h2))
    simp only [Prod.mk.injEq] at e
    exact Prod.ext e.1 (Prod.ext e.2 h3)
  have hdet : ∀ p, 0 < det3 (fderiv ℝ f p (1, 0, 0)) (fderiv ℝ f p (0, 1, 0))
      (fderiv ℝ f p (0, 0, 1)) := fun p => by
    set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (fderiv ℝ D (p.2.2, p.1, p.2.1)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) with hL
    have hslice : HasFDerivAt (fun x => D (p.2.2, x)) L (p.1, p.2.1) :=
      ((hD.differentiable (by simp)) _).hasFDerivAt.comp (p.1, p.2.1)
        (hasFDerivAt_prodMk_right p.2.2 (p.1, p.2.1))
    have hnorm : ‖L‖ < 1 := by
      have := hslice.le_of_lipschitz (hlip p.2.2)
      exact this.trans_lt (by norm_num)
    have hpos := det_id_add_smul_pos hnorm (right_mem_Icc.2 zero_le_one)
    rw [one_smul] at hpos
    set π : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := (fderiv ℝ f p) with hπ
    have hhor : ∀ x y : ℝ, π (x, y, 0) = liftPlane (ContinuousLinearMap.id ℝ _ + L) (x, y, 0) := by
      intro x y
      have hline : HasFDerivAt (fun u : ℝ × ℝ => ((u.1, u.2, p.2.2) : ℝ × ℝ × ℝ))
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0))
          (p.1, p.2.1) :=
        hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const _ _))
      have h1 := (((hfs.differentiable (by simp)) p).hasFDerivAt).comp (p.1, p.2.1) hline
      have h0 := (hasFDerivAt_id (p.1, p.2.1)).add hslice
      have h2 := h0.fst.prodMk (h0.snd.prodMk
        (hasFDerivAt_const (p.2.2 : ℝ) (p.1, p.2.1)))
      have e := congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ => M (x, y)) (h1.unique h2)
      simpa [liftPlane_apply, hπ] using e
    have hvert : (π (0, 0, 1)).2.2 = 1 := by
      have h2 := ((hfs.differentiable (by simp)) p).hasFDerivAt.snd.snd
      have h1 : HasFDerivAt (fun q => (f q).2.2)
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
      exact congrArg (fun M : ℝ × ℝ × ℝ →L[ℝ] ℝ => M (0, 0, 1)) (h2.unique h1)
    have h3 : det3 (π (1, 0, 0)) (π (0, 1, 0)) (π (0, 0, 1)) =
        det3 (π (1, 0, 0)) (π (0, 1, 0)) (0, 0, 1) := by
      rw [hhor 1 0, hhor 0 1]
      simp [det3, liftPlane_apply, hvert]
    rw [h3, hhor 1 0, hhor 0 1, show ((0, 0, 1) : ℝ × ℝ × ℝ) =
      liftPlane (ContinuousLinearMap.id ℝ _ + L) (0, 0, 1) by
        simp [liftPlane_apply, Prod.mk_zero_zero],
      det3_liftPlane]
    simpa [det3] using hpos
  obtain ⟨g, hg⟩ := exists_diffeomorph_of_det3_pos hfs hinj hdet hK hfix
  exact ⟨g, ⟨fun p => hg ▸ hdet p, K, hK, hKO, fun p hp => hg ▸ hfix p hp⟩,
    fun p => congrFun hg p⟩

/-- **Affine displacements near finitely many points.** -/
theorem exists_motions {ι : Type*} [Finite ι] {c : ι → ℝ × ℝ} (hc : Injective c)
    {S : Set (ℝ × ℝ)} (hS : IsOpen S) (hmem : ∀ i, c i ∈ S) {J : Set ℝ} (hJ : IsOpen J) {l : ℝ}
    (hl : l ∈ J) {a : ι → ℝ → ℝ × ℝ} {B : ι → ℝ → (ℝ × ℝ) →L[ℝ] ℝ × ℝ}
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) J) (hB : ∀ i, ContDiffOn ℝ ∞ (B i) J)
    (ha0 : ∀ i, a i l = 0) (hB0 : ∀ i, B i l = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K : Set (ℝ × ℝ)) (D : ℝ × ℝ × ℝ → ℝ × ℝ), IsCompact K ∧ K ⊆ S ∧ ContDiff ℝ ∞ D ∧
      (∀ z : ℝ × ℝ × ℝ, z.2 ∉ K ∨ δ < |z.1 - l| → D z = 0) ∧
      (∀ h, LipschitzWith (1 / 2) fun x => D (h, x)) ∧
      ∀ i, ∀ᶠ z in 𝓝 (l, c i), D z = a i z.1 + B i z.1 (z.2 - c i) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨R, ⟨hR, hRS⟩, hRd⟩ : ∃ R : ℝ, (0 < R ∧ ∀ i, closedBall (c i) R ⊆ S) ∧
      ∀ i j, i ≠ j → 2 * R < dist (c i) (c j) := by
    have h1 : ∀ᶠ R in 𝓝[>] (0 : ℝ), 0 < R := eventually_mem_nhdsWithin
    have h2 : ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ i, closedBall (c i) R ⊆ S := eventually_all.2 fun i =>
      nhdsWithin_le_nhds (eventually_closedBall_subset (hS.mem_nhds (hmem i)))
    have h3 : ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → 2 * R < dist (c i) (c j) :=
      eventually_all.2 fun i => eventually_all.2 fun j => by
        by_cases h : i = j
        · exact Eventually.of_forall fun _ h' => absurd h h'
        · refine nhdsWithin_le_nhds (Eventually.mono ?_ fun R hR _ => hR)
          exact ((continuous_const.mul continuous_id).tendsto (0 : ℝ)).eventually
            (gt_mem_nhds (by simpa using dist_pos.2 (hc.ne h)))
    exact ((h1.and h2).and h3).exists
  choose Di hDs hD0 hDl hDe using fun i =>
    exists_horizontal_motion hJ hl (ha i) (hB i) (ha0 i) (hB0 i) (c i) hR hδ
  have hsep : ∀ i j, ∀ x ∈ closedBall (c i) R, x ∈ closedBall (c j) R → i = j := by
    intro i j x hx hx'
    by_contra h
    have := dist_triangle_left (c i) (c j) x
    linarith [hRd i j h, mem_closedBall.1 hx, mem_closedBall.1 hx']
  have hloc : ∀ i, ∀ x ∈ closedBall (c i) R, ∀ᶠ z : ℝ × ℝ × ℝ in comap Prod.snd (𝓝 x),
      ∑ j, Di j z = Di i z := by
    intro i x hx
    refine Eventually.comap (p := fun y => ∀ j, j ≠ i → y ∉ closedBall (c j) R) ?_ Prod.snd |>.mono
      fun z hz => Finset.sum_eq_single i (fun j _ hj => hD0 j z (Or.inl (hz j hj)))
        fun h => absurd (Finset.mem_univ i) h
    exact eventually_all.2 fun j => by
      by_cases hj : j = i
      · exact Eventually.of_forall fun _ h => absurd hj h
      · exact (isClosed_closedBall.isOpen_compl.mem_nhds fun h => hj (hsep i j x hx h).symm)
          |> fun h => Eventually.mono h fun _ h _ => h
  refine ⟨⋃ i, closedBall (c i) R, fun z => ∑ i, Di i z,
    isCompact_iUnion fun i => isCompact_closedBall _ _, iUnion_subset hRS,
    ContDiff.sum fun i _ => hDs i, ?_, fun h => ?_, fun i => ?_⟩
  · rintro z (hz | hz)
    · exact Finset.sum_eq_zero fun i _ => hD0 i z (Or.inl fun h => hz (mem_iUnion_of_mem i h))
    · exact Finset.sum_eq_zero fun i _ => hD0 i z (Or.inr hz)
  · have hd : ∀ i, Differentiable ℝ fun x => Di i (h, x) := fun i =>
      ((hDs i).differentiable (by simp)).comp ((differentiable_const h).prodMk differentiable_id)
    refine lipschitzWith_of_nnnorm_fderiv_le (Differentiable.fun_sum fun i _ => hd i) fun x => ?_
    by_cases hx : ∃ i, x ∈ closedBall (c i) R
    · obtain ⟨i, hi⟩ := hx
      have he : (fun y => ∑ j, Di j (h, y)) =ᶠ[𝓝 x] fun y => Di i (h, y) :=
        (tendsto_comap_iff.2 (tendsto_id : Tendsto (fun y : ℝ × ℝ => y) (𝓝 x) (𝓝 x)) :
          Tendsto (fun y => (h, y)) (𝓝 x) (comap Prod.snd (𝓝 x))).eventually (hloc i x hi)
      rw [he.fderiv_eq]
      exact norm_fderiv_le_of_lipschitz ℝ (hDl i h)
    · push Not at hx
      have he : (fun y => ∑ j, Di j (h, y)) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [eventually_all.2 fun j =>
          isClosed_closedBall.isOpen_compl.mem_nhds (hx j)] with y hy
        exact Finset.sum_eq_zero fun j _ => hD0 j _ (Or.inl (hy j))
      rw [he.fderiv_eq]
      simp
  · filter_upwards [hDe i, (continuous_snd.tendsto (l, c i)).le_comap
      (hloc i (c i) (mem_closedBall_self hR.le))] with z hz hz'
    rw [← hz]
    exact hz'

/-- The turn of the plane by a right angle. -/
def quarterTurn : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- A diffeomorphism of space that keeps the heights, has support in the slab, and is the map `ρ`
of every plane near the height `a`. -/
def IsPlaneMove (a η : ℝ) (g : SpaceDiffeo) (ρ : ℝ × ℝ → ℝ × ℝ) : Prop :=
  IsSupportedIn g (squareSlab a η) ∧ (∀ x, (g x).2.2 = x.2.2) ∧ ContDiff ℝ ∞ ρ ∧
    ∃ η' > (0 : ℝ), ∀ x : ℝ × ℝ × ℝ, |x.2.2 - a| < η' →
      g x = ((ρ (x.1, x.2.1)).1, (ρ (x.1, x.2.1)).2, x.2.2)

/-- Plane moves compose. -/
theorem IsPlaneMove.trans {a η : ℝ} {g g' : SpaceDiffeo} {ρ ρ' : ℝ × ℝ → ℝ × ℝ}
    (h : IsPlaneMove a η g ρ) (h' : IsPlaneMove a η g' ρ') :
    IsPlaneMove a η (g.trans g') (ρ' ∘ ρ) := by
  obtain ⟨hs, hz, hρ, e, he, heq⟩ := h
  obtain ⟨hs', hz', hρ', e', he', heq'⟩ := h'
  refine ⟨hs.trans hs', fun x => (hz' _).trans (hz x), hρ'.comp hρ, min e e', lt_min he he',
    fun x hx => ?_⟩
  rw [Diffeomorph.coe_trans, Function.comp_apply, heq x (hx.trans_le (min_le_left _ _)),
    heq' _ (by simpa using hx.trans_le (min_le_right _ _))]
  rfl

/-- Plane moves are undone by plane moves. -/
theorem IsPlaneMove.symm {a η : ℝ} {g : SpaceDiffeo} {ρ : ℝ × ℝ → ℝ × ℝ}
    (h : IsPlaneMove a η g ρ) :
    ∃ ρ' : ℝ × ℝ → ℝ × ℝ, IsPlaneMove a η g.symm ρ' ∧ ∀ x, ρ' (ρ x) = x := by
  obtain ⟨hs, hz, -, e, he, heq⟩ := h
  have hz' : ∀ x, (g.symm x).2.2 = x.2.2 := fun x => by
    conv_rhs => rw [← g.apply_symm_apply x, hz]
  set ρ' : ℝ × ℝ → ℝ × ℝ := fun y =>
    ((g.symm (y.1, y.2, a)).1, (g.symm (y.1, y.2, a)).2.1) with hρ'
  have hinv : ∀ x, ρ' (ρ x) = x := fun x => by
    have h0 := heq (x.1, x.2, a) (by simpa using he)
    simp only [hρ']
    rw [← h0, g.symm_apply_apply]
  have hgs : ContDiff ℝ ∞ g.symm := g.symm.contMDiff.contDiff
  refine ⟨ρ', ⟨hs.symm, hz', by fun_prop, e, he, fun x hx => ?_⟩, hinv⟩
  set y := g.symm x with hy
  have hgy : g y = x := g.apply_symm_apply x
  have hy2 : y.2.2 = x.2.2 := hz' x
  have h1 := heq y (by rwa [hy2])
  rw [hgy] at h1
  have h2 : ρ' (x.1, x.2.1) = (y.1, y.2.1) := by
    rw [congrArg (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) h1]
    exact hinv _
  exact Prod.ext (congrArg Prod.fst h2).symm (Prod.ext (congrArg Prod.snd h2).symm hy2)

/-- **Framed points moved in a slab.** -/
theorem exists_framed_move {ι : Type*} [Finite ι] {p q v w : ι → ℝ × ℝ}
    (hp : ∀ i, p i ∈ openSquare) (hq : ∀ i, q i ∈ openSquare) (hpi : Injective p)
    (hqi : Injective q) (hv : ∀ i, v i ≠ 0) (hw : ∀ i, w i ≠ 0) {a η : ℝ} (hη : 0 < η) :
    ∃ (g : SpaceDiffeo) (ρ : ℝ × ℝ → ℝ × ℝ), IsPlaneMove a η g ρ ∧
      ∀ i, ρ (p i) = q i ∧ fderiv ℝ ρ (p i) (v i) = w i := by
  obtain ⟨W, -, -, hW⟩ :=
    MovingPoints.exists_of_ends hp hq hpi hqi hv hw (fun _ => ()) fun _ => true
  let P : ℝ → Prop := fun u => ∃ (g : SpaceDiffeo) (ρ : ℝ × ℝ → ℝ × ℝ), IsPlaneMove a η g ρ ∧
    ∀ i, ρ (p i) = W.pos i u ∧ fderiv ℝ ρ (p i) (v i) = W.frame i u
  suffices hP : IsLocallyConstant P by
    have h0 : P 0 := by
      refine ⟨Diffeomorph.refl _ _ _, id, ⟨.refl _, fun _ => rfl, contDiff_id, 1, one_pos,
        fun _ _ => rfl⟩, fun i => ?_⟩
      simp [(hW i).1, (hW i).2.2.1]
    obtain ⟨g, ρ, hg, hρ⟩ : P 1 := (hP.apply_eq_of_preconnectedSpace 0 1) ▸ h0
    exact ⟨g, ρ, hg, fun i => ⟨(hρ i).1.trans (hW i).2.1, (hρ i).2.trans (hW i).2.2.2⟩⟩
  refine (IsLocallyConstant.iff_eventually_eq P).2 fun u₀ => ?_
  set v₀ : ι → ℝ × ℝ := fun i => W.frame i u₀ with hv₀
  have hn : ∀ i, (v₀ i).1 ^ 2 + (v₀ i).2 ^ 2 ≠ 0 := fun i h0 => by
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h0
    exact W.frame_ne_zero i u₀
      (Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 h1) (pow_eq_zero_iff two_ne_zero |>.1 h2))
  set B : ι → ℝ → (ℝ × ℝ) →L[ℝ] ℝ × ℝ := fun i u =>
    ((((v₀ i).1 * (W.frame i u).1 + (v₀ i).2 * (W.frame i u).2) /
        ((v₀ i).1 ^ 2 + (v₀ i).2 ^ 2)) - 1) • ContinuousLinearMap.id ℝ (ℝ × ℝ) +
      (((v₀ i).1 * (W.frame i u).2 - (v₀ i).2 * (W.frame i u).1) /
        ((v₀ i).1 ^ 2 + (v₀ i).2 ^ 2)) • quarterTurn with hB
  have hBv : ∀ i u, v₀ i + B i u (v₀ i) = W.frame i u := fun i u => by
    have := hn i
    refine Prod.ext ?_ ?_ <;> simp [hB, quarterTurn] <;> field_simp <;> ring
  have hBs : ∀ i, ContDiff ℝ ∞ (B i) := fun i => by
    have := W.frame_contDiff i
    fun_prop
  have hB0 : ∀ i, B i u₀ = 0 := fun i => by
    have := hn i
    simp only [hB, hv₀, mul_comm (W.frame i u₀).2, sub_self, zero_div, zero_smul, add_zero] at *
    rw [div_eq_one_iff_eq this |>.2 (by ring), sub_self, zero_smul]
  obtain ⟨K, D, hK, hKS, hD, hD0, hDl, hDe⟩ := exists_motions
    (c := fun i => W.pos i u₀) (fun i j h => W.pos_injective i j u₀ h)
    (isOpen_Ioo.prod isOpen_Ioo : IsOpen openSquare) (fun i => W.pos_mem i u₀) isOpen_univ
    (mem_univ u₀) (a := fun i u => W.pos i u - W.pos i u₀) (B := B)
    (fun i => ((W.pos_contDiff i).sub contDiff_const).contDiffOn) (fun i => (hBs i).contDiffOn)
    (fun i => sub_self _) hB0 one_pos
  let θ : ContDiffBump a := ⟨η / 4, η / 2, by positivity, by linarith⟩
  have hev : ∀ᶠ u in 𝓝 u₀, ∀ i, ∀ᶠ x in 𝓝 (W.pos i u₀),
      D (u, x) = W.pos i u - W.pos i u₀ + B i u (x - W.pos i u₀) :=
    eventually_all.2 fun i => (show ∀ᶠ z in 𝓝 u₀ ×ˢ 𝓝 (W.pos i u₀), _ from
      nhds_prod_eq (X := ℝ) (Y := ℝ × ℝ) ▸ hDe i).curry
  filter_upwards [hev] with u hu
  obtain ⟨g, hg, hgeq⟩ := exists_shear (D := fun z => θ z.1 • D (u, z.2))
    ((θ.contDiff.comp contDiff_fst).smul (hD.comp (contDiff_const.prodMk contDiff_snd)))
    (fun h => by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [dist_smul₀, Real.norm_of_nonneg θ.nonneg]
      exact (mul_le_of_le_one_left dist_nonneg θ.le_one).trans ((hDl u).dist_le_mul x y))
    (O := squareSlab a η) (K := (fun z : (ℝ × ℝ) × ℝ => (z.1.1, z.1.2, z.2)) ''
      (K ×ˢ Icc (a - η / 2) (a + η / 2)))
    ((hK.prod isCompact_Icc).image (by fun_prop))
    (by
      rintro _ ⟨z, ⟨hz, h1, h2⟩, rfl⟩
      exact ⟨hKS hz, by linarith, by linarith⟩)
    (fun x hx => by
      by_cases hx' : x.2.2 ∈ Icc (a - η / 2) (a + η / 2)
      · simp [hD0 (u, x.1, x.2.1) (Or.inl fun h => hx ⟨((x.1, x.2.1), x.2.2), ⟨h, hx'⟩, rfl⟩)]
      · have h0 : θ x.2.2 = 0 := θ.zero_of_le_dist (by
          rw [Real.dist_eq]
          by_contra h
          obtain ⟨h1, h2⟩ := abs_lt.1 (not_le.1 h)
          exact hx' ⟨by simp only [θ] at h1; linarith, by simp only [θ] at h2; linarith⟩)
        simp [h0])
  have hmove : IsPlaneMove a η g fun x => x + D (u, x) := by
    refine ⟨hg, fun x => by rw [hgeq], by fun_prop, η / 4, by positivity, fun x hx => ?_⟩
    have h1 : θ x.2.2 = 1 := θ.one_of_mem_closedBall (by
      rw [mem_closedBall, Real.dist_eq]; exact hx.le)
    rw [hgeq]
    simp [h1]
  have hval : ∀ i, W.pos i u₀ + D (u, W.pos i u₀) = W.pos i u := fun i => by
    rw [(hu i).self_of_nhds]
    simp
  have hder : ∀ i, fderiv ℝ (fun x => x + D (u, x)) (W.pos i u₀) (W.frame i u₀) =
      W.frame i u := fun i => by
    have h1 : HasFDerivAt (fun x => x + D (u, x))
        (ContinuousLinearMap.id ℝ (ℝ × ℝ) + B i u) (W.pos i u₀) :=
      (hasFDerivAt_id _).add ((((B i u).hasFDerivAt.comp _ ((hasFDerivAt_id _).sub_const
        (W.pos i u₀))).const_add (W.pos i u - W.pos i u₀)).congr_of_eventuallyEq (hu i))
    rw [h1.fderiv]
    exact hBv i u
  obtain ⟨ρ', hback, hinv⟩ := hmove.symm
  have hρ'd : Differentiable ℝ ρ' := hback.2.2.1.differentiable (by simp)
  have hρd : Differentiable ℝ fun x => x + D (u, x) := hmove.2.2.1.differentiable (by simp)
  refine propext ⟨fun ⟨g₀, ρ₀, hg₀, h₀⟩ => ⟨g₀.trans g.symm, ρ' ∘ ρ₀, hg₀.trans hback, fun i => ?_⟩,
    fun ⟨g₀, ρ₀, hg₀, h₀⟩ => ⟨g₀.trans g, _, hg₀.trans hmove, fun i => ?_⟩⟩
  · refine ⟨?_, ?_⟩
    · rw [Function.comp_apply, (h₀ i).1, ← hval i]
      exact hinv _
    · rw [fderiv_comp _ (hρ'd _) (hg₀.2.2.1.differentiable (by simp) _)]
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
      rw [(h₀ i).1, (h₀ i).2, ← hder i, ← hval i]
      have hid : ρ' ∘ (fun x => x + D (u, x)) = id := funext hinv
      have h := fderiv_comp (W.pos i u₀) (hρ'd _) (hρd _)
      rw [hid, fderiv_id] at h
      exact (congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ × ℝ => M (W.frame i u₀)) h).symm
  · refine ⟨?_, ?_⟩
    · rw [Function.comp_apply, (h₀ i).1]
      exact hval i
    · rw [fderiv_comp _ (hρd _) (hg₀.2.2.1.differentiable (by simp) _)]
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
      rw [(h₀ i).1, (h₀ i).2]
      exact hder i

end SkeinStructure.GraphBasis

end
