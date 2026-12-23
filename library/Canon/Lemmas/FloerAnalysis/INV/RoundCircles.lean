/-
Isotopies between the small round circles of discs about one point.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.MOV.IsotopyTrans
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Round circles about a point

In a neighbourhood of a point all round circles of discs centred there, also slightly displaced
ones, are isotopic off the point.  Isotopies of single circles in pairwise disjoint sets together
make an isotopy of the family.

## Main results

* `FloerAnalysis.INV.IsCircleMove`: one circle moves inside a set.
* `FloerAnalysis.INV.IsCircleMove.glue`: moves in disjoint sets make an isotopy of a family.
* `FloerAnalysis.INV.isCircleMove_discs`: round circles of two discs about one point.
-/

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

noncomputable section

namespace FloerAnalysis.INV

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {V : Set S} {c c' c'' : Circle → S}

/-- One circle moves to another by an isotopy inside the set `V`. -/
def IsCircleMove (V : Set S) (c c' : Circle → S) : Prop :=
  IsSmoothCircleIsotopy Vᶜ (fun _ : Fin 1 => c) fun _ : Fin 1 => c'

/-- Only the images of the two circles matter. -/
theorem IsCircleMove.congr (h : IsCircleMove V c c') {d d' : Circle → S}
    (hd : range d = range c) (hd' : range d' = range c') : IsCircleMove V d d' := by
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  exact ⟨F, hF, h0.trans (congrArg range (funext fun _ => hd.symm)),
    h1.trans (congrArg range (funext fun _ => hd'.symm)), ht⟩

/-- A move in a set is a move in every larger set. -/
theorem IsCircleMove.mono (h : IsCircleMove V c c') {W : Set S} (hW : V ⊆ W) :
    IsCircleMove W c c' := by
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  exact ⟨F, hF, h0, h1, fun t hm => ⟨fun i => ⟨((ht t hm).1 i).1,
    ((ht t hm).1 i).2.mono_right (compl_subset_compl.2 hW)⟩, (ht t hm).2⟩⟩

/-- A move can be run backwards. -/
theorem IsCircleMove.symm (h : IsCircleMove V c c') : IsCircleMove V c' c :=
  MOV.isSmoothCircleIsotopy_symm h

/-- Moves can be run one after the other. -/
theorem IsCircleMove.trans [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S] (h : IsCircleMove V c c')
    (h' : IsCircleMove V c' c'') : IsCircleMove V c c'' :=
  MOV.isSmoothCircleIsotopy_trans h h'

/-- An embedded circle can stand still. -/
theorem isCircleMove_refl (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hV : range c ⊆ V) : IsCircleMove V c c :=
  ⟨fun _ p => c p.2, fun _ => hc.contMDiff.comp contMDiff_snd, rfl, rfl, fun _ _ =>
    ⟨fun _ => ⟨hc, disjoint_compl_right.mono_left hV⟩,
      fun i j hij => absurd (Subsingleton.elim i j) hij⟩⟩

/-- **Moves in disjoint sets make an isotopy of the family.** -/
theorem IsCircleMove.glue {n : ℕ} {γ γ' : Fin n → Circle → S} {avoid : Set S}
    {V : Fin n → Set S} (h : ∀ l, IsCircleMove (V l) (γ l) (γ' l))
    (hdis : Pairwise fun i j => Disjoint (V i) (V j)) (hav : ∀ l, Disjoint (V l) avoid) :
    IsSmoothCircleIsotopy avoid γ γ' := by
  choose F hF h0 h1 ht using h
  have hend : ∀ {s : ℝ} {δ : Fin n → Circle → S}, (∀ l, (range fun i => range fun u =>
      F l i (s, u)) = range (range ∘ fun _ : Fin 1 => δ l)) →
      (range fun l => range fun u => F l 0 (s, u)) = range (range ∘ δ) := fun {s δ} h =>
    congrArg range (funext fun l => by
      obtain ⟨i, hi⟩ : range (δ l) ∈ range fun i => range fun u => F l i (s, u) :=
        (h l).symm ▸ mem_range_self (0 : Fin 1)
      rw [Fin.fin_one_eq_zero i] at hi
      exact hi)
  refine ⟨fun l => F l 0, fun l => hF l 0, hend h0, hend h1, fun t hm => ?_⟩
  have hsub : ∀ l, (range fun u => F l 0 (t, u)) ⊆ V l := fun l =>
    disjoint_compl_right_iff_subset.1 ((ht l t hm).1 0).2
  exact ⟨fun l => ⟨((ht l t hm).1 0).1, (hav l).mono_left (hsub l)⟩,
    fun i j hij => (hdis hij).mono (hsub i) (hsub j)⟩

variable [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S] {ψ χ : ℂ → S} {O O' : Set ℂ}

/-- A family of embeddings of the plane read through a disc moves the unit circle. -/
theorem isCircleMove_of_family (hψ : BP.IsDisc ψ O) {T : ℝ → ℂ → ℂ}
    (hT : ContDiff ℝ ∞ (uncurry T)) (hinj : ∀ t ∈ Icc (0 : ℝ) 1, Injective (T t))
    (hdet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, 0 < (fderiv ℝ (T t) z).det)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : Circle, T t u ∈ O ∧ ψ (T t u) ∈ V) :
    IsCircleMove V (fun u : Circle => ψ (T 0 u)) fun u : Circle => ψ (T 1 u) := by
  set τ := Real.smoothTransition
  have hτ : ∀ t, τ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  refine ⟨fun _ p => ψ (T (τ p.1) p.2), fun _ => ?_, ?_, ?_, fun t _ => ⟨fun _ => ⟨?_, ?_⟩,
    fun i j hij => absurd (Subsingleton.elim i j) hij⟩⟩
  · refine hψ.contMDiffOn.comp_contMDiff ?_ fun p => (hmem _ (hτ p.1) p.2).1
    exact hT.contMDiff.comp
      (((Real.smoothTransition.contDiff).contMDiff.comp contMDiff_fst).prodMk_space
        ((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp contMDiff_snd))
  · simp [τ, comp_def]
  · simp [τ, comp_def]
  · have hs := hτ t
    have hTs : ContDiff ℝ ∞ (T (τ t)) := hT.comp (contDiff_const.prodMk contDiff_id)
    have hd : BP.IsDisc (ψ ∘ T (τ t)) (T (τ t) ⁻¹' O) :=
      ⟨hψ.isOpen.preimage hTs.continuous,
        hψ.contMDiffOn.comp hTs.contMDiff.contMDiffOn fun _ hz => hz,
        hψ.injOn.comp (hinj _ hs).injOn fun _ hz => hz, fun z hz =>
          BP.det_mfderiv_comp_pos (hTs.contMDiff.mdifferentiableAt (by simp))
            (hψ.mdifferentiableAt hz) (lt_of_lt_of_eq (hdet _ hs z)
              (congrArg ContinuousLinearMap.det mfderiv_eq_fderiv).symm) (hψ.det_pos _ hz)⟩
    have := hd.isSmoothEmbedding_discCircle (c := 0) fun z hz => by
      have hz' : ‖z‖ = 1 := by simpa using hz
      exact (hmem _ hs ⟨z, by simpa [Submonoid.unitSphere] using hz'⟩).1
    have heq : (fun u : Circle => ψ (T (τ t) u)) = BP.discCircle (ψ ∘ T (τ t)) 0 :=
      funext fun u => by simp [BP.discCircle]
    rw [heq]
    exact this
  · refine disjoint_compl_right_iff_subset.2 ?_
    rintro _ ⟨u, rfl⟩
    exact (hmem _ (hτ t) u).2

/-- The unit circle of a disc moves to a displaced smaller one around the centre. -/
theorem isCircleMove_affine (hψ : BP.IsDisc ψ O) (hO : closedBall (0 : ℂ) 2 ⊆ O) {U : Set S}
    (hU : ψ '' closedBall (0 : ℂ) 2 ⊆ U) {c : ℂ} {ε : ℝ} (hcε : ‖c‖ < ε) (hε1 : ε ≤ 1) :
    IsCircleMove (U \ {ψ 0}) (BP.discCircle ψ 0) fun u => ψ (c + ε • (u : ℂ)) := by
  set ρ : ℝ → ℝ := fun t => 1 + t * (ε - 1) with hρ
  have hε : 0 < ε := (norm_nonneg c).trans_lt hcε
  have hρI : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ρ t ∧ ρ t ≤ 1 ∧ ‖t • c‖ < ρ t := fun t ⟨h0, h1⟩ => by
    refine ⟨by simp only [hρ]; nlinarith, by simp only [hρ]; nlinarith, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg h0]
    simp only [hρ]
    rcases h0.eq_or_lt with rfl | h0'
    · simp
    · nlinarith
  have hcd : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.1 • c + ρ p.1 • p.2 :=
    (contDiff_fst.smul contDiff_const).add
      ((contDiff_const.add (contDiff_fst.mul contDiff_const)).smul contDiff_snd)
  refine (isCircleMove_of_family hψ (T := fun t z => t • c + ρ t • z) hcd
    (fun t ht x y h => smul_right_injective ℂ (hρI t ht).1.ne' (add_left_cancel h))
    (fun t ht z => ?_) fun t ht u => ?_).congr
    (congrArg range (funext fun u => by simp [hρ, BP.discCircle]))
    (congrArg range (funext fun u => by simp [hρ]))
  · have hd : HasFDerivAt (fun z : ℂ => t • c + ρ t • z)
        (ρ t • ContinuousLinearMap.id ℝ ℂ) z :=
      ((hasFDerivAt_id z).const_smul (ρ t)).const_add (t • c)
    rw [hd.fderiv, det_eq_im_conj_mul]
    simp [(hρI t ht).1]
  · obtain ⟨h1, h2, h3⟩ := hρI t ht
    have hn : ‖ρ t • (u : ℂ)‖ = ρ t := by
      rw [norm_smul, Real.norm_of_nonneg h1.le, Circle.norm_coe, mul_one]
    have h4 : t • c + ρ t • (u : ℂ) ∈ closedBall (0 : ℂ) 2 := by
      rw [mem_closedBall_zero_iff]
      linarith [norm_add_le (t • c) (ρ t • (u : ℂ))]
    refine ⟨hO h4, hU (mem_image_of_mem ψ h4), fun h => ?_⟩
    have h0 := hψ.injOn (hO h4) (hO (mem_closedBall_self zero_le_two)) h
    have : ‖ρ t • (u : ℂ)‖ = ‖t • c‖ := by
      rw [eq_neg_of_add_eq_zero_right h0, norm_neg]
    linarith [hn ▸ this]

/-- Near the common centre of two discs their small round circles are isotopic. -/
theorem eventually_isCircleMove_germ (hψ : BP.IsDisc ψ O) (hO : closedBall (0 : ℂ) 2 ⊆ O)
    (hχ : BP.IsDisc χ O') (hO' : (0 : ℂ) ∈ O') (h0 : ψ 0 = χ 0) {U : Set S}
    (hU : ψ '' closedBall (0 : ℂ) 2 ⊆ U) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsCircleMove (U \ {ψ 0}) (fun u : Circle => ψ (ε • (u : ℂ)))
      fun u : Circle => χ (ε • (u : ℂ)) := by
  have himg : IsOpen (ψ '' O) := hψ.isOpen_image hψ.isOpen subset_rfl
  set W : Set ℂ := O' ∩ χ ⁻¹' (ψ '' O)
  have hW : IsOpen W := hχ.contMDiffOn.continuousOn.isOpen_inter_preimage hχ.isOpen himg
  have hm₀ : (0 : ℂ) ∈ O := hO (mem_closedBall_self zero_le_two)
  have h0W : (0 : ℂ) ∈ W := ⟨hO', 0, hm₀, h0⟩
  set G : ℂ → ℂ := fun z => invFunOn ψ O (χ z)
  have hGeq : ∀ z ∈ W, ψ (G z) = χ z := fun z hz => invFunOn_eq hz.2
  have hG : ContDiffOn ℝ ∞ G W := by
    refine contMDiffOn_iff_contDiffOn.1 fun z hz => ?_
    obtain ⟨y, hy, hyz⟩ := hz.2
    have h : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (invFunOn ψ O) (χ z) := hyz ▸
      (Manifold.isLocalDiffeomorphAt_invFunOn hψ.isOpen hψ.injOn hy
        (hψ.isLocalDiffeomorphAt hy)).contMDiffAt
    exact (h.comp z (hχ.contMDiffOn.contMDiffAt (hχ.isOpen.mem_nhds hz.1))).contMDiffWithinAt
  have hG0 : G 0 = 0 := by
    show invFunOn ψ O (χ 0) = 0
    rw [← h0, hψ.injOn.leftInvOn_invFunOn hm₀]
  have hdet : 0 < (fderiv ℝ G 0).det := by
    have hd : DifferentiableAt ℝ G 0 :=
      (hG.contDiffAt (hW.mem_nhds h0W)).differentiableAt (by simp)
    have h1 : ψ ∘ G =ᶠ[𝓝 0] χ := by
      filter_upwards [hW.mem_nhds h0W] with z hz using hGeq z hz
    have h2 := mfderiv_comp (0 : ℂ) (hψ.mdifferentiableAt (invFunOn_mem (f := ψ) (s := O) (b := χ 0) h0W.2)) hd.mdifferentiableAt
    rw [mfderiv_eq_fderiv] at h2
    let A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (G 0)
    let B : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) χ 0
    have e : B = A.comp (fderiv ℝ G 0) := h1.mfderiv_eq.symm.trans h2
    have h3 : 0 < A.det * (fderiv ℝ G 0).det := by
      rw [← BP.det_comp, ← e]
      exact hχ.det_pos 0 hO'
    exact pos_of_mul_pos_right h3 (hψ.det_pos _ (invFunOn_mem (f := ψ) (s := O) (b := χ 0) h0W.2)).le
  obtain ⟨Θ, hΘ, hΘ0, hΘG⟩ := Manifold.exists_supportedFamily_germ hW h0W hG hG0 hdet two_pos
  obtain ⟨δ, hδ, hδG⟩ := Metric.eventually_nhds_iff.1 (hΘG.and (hW.eventually_mem h0W))
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ two_pos)] with ε hε
  have hn : ∀ u : Circle, ‖ε • (u : ℂ)‖ = ε := fun u => by
    rw [norm_smul, Real.norm_of_nonneg hε.1.le, Circle.norm_coe, mul_one]
  have hcd : ContDiff ℝ ∞ fun p : ℝ × ℂ => Θ p.1 (ε • p.2) :=
    hΘ.1.comp (contDiff_fst.prodMk (contDiff_snd.const_smul ε))
  refine (isCircleMove_of_family hψ (T := fun t z => Θ t (ε • z)) hcd
    (fun t _ => (hΘ.bijective t).1.comp (smul_right_injective ℂ hε.1.ne')) (fun t _ z => ?_)
    fun t _ u => ?_).congr (by simp [hΘ.2.1]) (congrArg range (funext fun u => ?_))
  · have hd : HasFDerivAt (fun z : ℂ => Θ t (ε • z))
        ((fderiv ℝ (Θ t) (ε • z)).comp (ε • ContinuousLinearMap.id ℝ ℂ)) z :=
      ((hΘ.contDiff t).differentiable (by simp) (ε • z)).hasFDerivAt.comp z
        ((hasFDerivAt_id z).const_smul ε)
    rw [hd.fderiv, BP.det_comp]
    refine mul_pos (hΘ.det_fderiv_pos t _) ?_
    rw [det_eq_im_conj_mul]
    simp [hε.1]
  · have hmem : Θ t (ε • (u : ℂ)) ∈ ball (0 : ℂ) 2 := hΘ.mapsTo t (by
      rw [mem_ball_zero_iff, hn]
      exact hε.2.trans_le (min_le_right _ _))
    refine ⟨hO (ball_subset_closedBall hmem),
      hU (mem_image_of_mem ψ (ball_subset_closedBall hmem)), fun h => ?_⟩
    have h1 := hψ.injOn (hO (ball_subset_closedBall hmem)) hm₀ h
    have h2 := (hΘ.bijective t).1 (h1.trans (hΘ0 t).symm)
    exact hε.1.ne' ((hn u).symm.trans (by rw [h2, norm_zero]))
  · obtain ⟨h1, h2⟩ := hδG (show dist (ε • (u : ℂ)) 0 < δ by
      rw [dist_zero_right, hn]
      exact hε.2.trans_le (min_le_left _ _))
    exact ((congrArg ψ h1).trans (hGeq _ h2)).symm

/-- **Round circles about one point.**  In a set which holds both discs the unit circle of one
moves off the centre to every circle of the other displaced by less than its radius. -/
theorem isCircleMove_discs (hψ : BP.IsDisc ψ O) (hO : closedBall (0 : ℂ) 2 ⊆ O)
    (hχ : BP.IsDisc χ O') (hO' : closedBall (0 : ℂ) 2 ⊆ O') (h0 : ψ 0 = χ 0) {U : Set S}
    (hU : ψ '' closedBall (0 : ℂ) 2 ⊆ U) (hU' : χ '' closedBall (0 : ℂ) 2 ⊆ U) {c : ℂ}
    (hc : ‖c‖ < 1) : IsCircleMove (U \ {ψ 0}) (BP.discCircle χ 0) (BP.discCircle ψ c) := by
  obtain ⟨ε, hg, hε, hε1⟩ := ((eventually_isCircleMove_germ hψ hO hχ
    (hO' (mem_closedBall_self zero_le_two)) h0 hU).and (Ioo_mem_nhdsGT one_pos)).exists
  have h1 : IsCircleMove (U \ {ψ 0}) (BP.discCircle χ 0) fun u => χ (ε • (u : ℂ)) := by
    simpa [h0] using isCircleMove_affine hχ hO' hU' (c := 0) (ε := ε) (by simpa using hε) hε1.le
  have h2 : IsCircleMove (U \ {ψ 0}) (BP.discCircle ψ 0) fun u => ψ (ε • (u : ℂ)) := by
    simpa using isCircleMove_affine hψ hO hU (c := 0) (ε := ε) (by simpa using hε) hε1.le
  have h3 : IsCircleMove (U \ {ψ 0}) (BP.discCircle ψ 0) (BP.discCircle ψ c) := by
    exact (isCircleMove_affine hψ hO hU (c := c) (ε := 1) hc le_rfl).congr rfl
      (congrArg range (funext fun u => by simp [BP.discCircle]))
  exact h1.trans (hg.symm.trans (h2.symm.trans h3))

end FloerAnalysis.INV
