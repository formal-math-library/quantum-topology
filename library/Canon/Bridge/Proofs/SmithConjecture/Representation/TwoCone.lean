/-
Homomorphisms of the group of a bordered Seifert fibred space from two cone points.
-/
import Canon.Bridge.Proofs.SmithConjecture.Representation.ConeMap
import Canon.Bridge.Proofs.SmithConjecture.Representation.InteriorTube
import Canon.Bridge.Proofs.SmithConjecture.Representation.TubeHom
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.NormalSurfaces.SeifertBase.FibrePower

/-!
# Homomorphisms from two cone points

The cone map sends two points of the space of fibres to `0` and `1` and the boundary to a circle
about both.  For elements `g`, `h` killed by the multiplicities `a`, `b` of the two fibres the
cocycle of the thrice punctured sphere gives a homomorphism of the fundamental group in which
the boundary loops have conjugates of powers of `h g`, and loops near the two fibres, with powers
in the class of the fibre, non-trivial conjugates of powers of `g` and of `h`.

## Main results

* `SmithConjecture.exists_twoConeHom`: the homomorphism.
-/

open Set Topology unitInterval VanKampen Manifold3 OnePoint
open NormalSurfaces.SeifertBase (HalfPlane baseInterior exceptional exists_discChart IsFibrePower
  isFibrePower_of_mem_discChart)
open Canon.Models.RiemannSphereOnePoint (sphereInvHomeomorph sphereInv_coe_of_ne)
open scoped Real

noncomputable section

namespace SmithConjecture

variable {X : Type*} [TopologicalSpace X] {S : SeifertFibration X}

/-- The centre of the circle to which the boundary goes is at distance less than `4/5` from the
images of the cones. -/
theorem norm_coneCentre_lt :
    ‖(1 - Complex.I) / 2‖ < 4 / 5 ∧ ‖(1 - Complex.I) / 2 - 1‖ < 4 / 5 := by
  constructor <;>
  · rw [← abs_norm, ← abs_of_pos (show (0 : ℝ) < 4 / 5 by norm_num)]
    refine sq_lt_sq.1 ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num

/-- **The homomorphisms from two cone points.**  They also kill the loops in the fibre of the
base point. -/
theorem exists_twoConeHom [LocallyPathConnectedSpace X] [PathConnectedSpace X]
    {j : HalfPlane → Quotient S.fibres} (hj : IsOpenEmbedding j)
    (him : ∀ z, j z ∈ baseInterior S ↔ 0 < (z : ℂ).im) {x₀ : X}
    (hx₀ : x₀ ∈ TopManifold.boundary 3 X) :
    ∃ a b : ℕ, (j (conePoint 0) ∈ exceptional S → 2 ≤ a) ∧
      (j (conePoint 1) ∈ exceptional S → 2 ≤ b) ∧
      ∀ {H : Type} [Group H] (g h : H), g ^ a = 1 → h ^ b = 1 →
        ∃ χ : FundamentalGroup X x₀ →* H,
          (∀ l : Path x₀ x₀, (∀ t, l t ∈ TopManifold.boundary 3 X) → ∃ (u : H) (n : ℤ),
            χ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
              u * (h * g) ^ n * u⁻¹) ∧
          (g ≠ 1 → ∃ d, IsFibrePower S d ∧ χ d ≠ 1 ∧
            ∃ (u : H) (n : ℤ), χ d = u * g ^ n * u⁻¹) ∧
          (h ≠ 1 → ∃ d, IsFibrePower S d ∧ χ d ≠ 1 ∧
            ∃ (u : H) (n : ℤ), χ d = u * h ^ n * u⁻¹) ∧
          ∀ l : Path x₀ x₀, (∀ t, S.fibreMk (l t) = S.fibreMk x₀) →
            χ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = 1 := by
  have := S.t2Space
  have := S.t2Space_fibreSpace
  obtain ⟨f, hfj, hfout, hfW⟩ := exists_coneMap hj
  obtain ⟨hP0, hv0, hP1, hv1⟩ := coneMap_conePoint
  let P : Fin 2 → HalfPlane := ![conePoint 0, conePoint 1]
  let N : Fin 2 → Set HalfPlane := ![coneBox ∩ {z | (z : ℂ).re < 1 / 2},
    coneBox ∩ {z | 1 / 2 < (z : ℂ).re}]
  have hbox : IsOpen coneBox :=
    (isOpen_Ioo.preimage (Complex.continuous_re.comp continuous_subtype_val)).inter
      (isOpen_Ioo.preimage (Complex.continuous_im.comp continuous_subtype_val))
  have hN : ∀ i, IsOpen (N i) ∧ N i ⊆ coneBox ∧ P i ∈ N i ∧ ∀ k, k ≠ i → P k ∉ N i := by
    intro i
    fin_cases i
    · refine ⟨hbox.inter (isOpen_lt (Complex.continuous_re.comp continuous_subtype_val)
        continuous_const), inter_subset_left, ⟨hP0, by norm_num [P, conePoint]⟩, fun k hk => ?_⟩
      fin_cases k
      · exact absurd rfl hk
      · rintro ⟨-, h⟩
        norm_num [P, conePoint] at h
    · refine ⟨hbox.inter (isOpen_lt continuous_const
        (Complex.continuous_re.comp continuous_subtype_val)), inter_subset_left,
          ⟨hP1, by norm_num [P, conePoint]⟩, fun k hk => ?_⟩
      fin_cases k
      · rintro ⟨-, h⟩
        norm_num [P, conePoint] at h
      · exact absurd rfl hk
  have hNd : Pairwise fun i k => Disjoint (N i) (N k) := by
    intro i k hik
    refine disjoint_left.2 ?_
    fin_cases i <;> fin_cases k <;> first
      | exact absurd rfl hik
      | (rintro z ⟨-, h1⟩ ⟨-, h2⟩; simp only [mem_ofPred_eq] at h1 h2; linarith)
  choose D hD using fun i => exists_discChart S (j (P i))
  choose p q φ c hφ hc hcφ hcr hcV hc0 using fun i =>
    exists_tube_chart_of_mem_baseInterior S ((him _).2 ((hN i).2.1 (hN i).2.2.1).2.1)
      ((isOpen_interior (s := range (D i).disc)).inter (hj.isOpenMap _ (hN i).1))
      ⟨hD i, mem_image_of_mem j (hN i).2.2.1⟩
  refine ⟨q 0, q 1, fun he => ?_, fun he => ?_, fun {H} _ g h hg hh => ?_⟩
  · refine two_le_of_mem_exceptional (hφ 0) (a := (0, 1)) ?_
    rwa [← hcφ, (tubeProj_eq_zero_iff (p := p 0) (hφ 0).ne_zero).2 rfl, hc0]
  · refine two_le_of_mem_exceptional (hφ 1) (a := (0, 1)) ?_
    rwa [← hcφ, (tubeProj_eq_zero_iff (p := p 1) (hφ 1).ne_zero).2 rfl, hc0]
  obtain ⟨Φ, d, hd, e, hΦ, hd0, hds, hval⟩ := exists_isCocycleOn_thricePunctured g h
  set s : Set (OnePoint ℂ) := {((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞}ᶜ with hs
  have hso : IsOpen s := (((finite_singleton _).insert _).insert _).isClosed.isOpen_compl
  have hscoe : ∀ z : ℂ, (z : OnePoint ℂ) ∈ s ↔ z ≠ 0 ∧ z ≠ 1 := fun z => by simp [hs]
  have hfP : ∀ i, f (j (P i)) = ![0, 1] i := fun i => by
    rw [hfj]
    fin_cases i
    exacts [hv0, hv1]
  let A : ℂ := (1 - Complex.I) / 2
  obtain ⟨hA0, hA1⟩ := norm_coneCentre_lt
  have hcirc : ∀ z : ℂ, ‖z - A‖ = 1 → (z : OnePoint ℂ) ∈ s := by
    intro z hz
    refine (hscoe z).2 ⟨?_, ?_⟩ <;> rintro rfl
    · rw [zero_sub, norm_neg] at hz
      simp only [A] at hz; linarith
    · rw [norm_sub_rev] at hz
      simp only [A] at hz; linarith
  have hkey : ∀ b, ∀ i, f b = f (j (P i)) → b = j (P i) := by
    intro b i hb
    by_cases hbox' : b ∈ j '' coneBox
    · exact (hfW hbox Subset.rfl).1 hbox' (mem_image_of_mem j ((hN i).2.1 (hN i).2.2.1)) hb
    · exfalso
      have h1 : ((f b : ℂ) : OnePoint ℂ) ∈ s := hcirc _ (hfout b hbox')
      rw [hb, hfP, hscoe] at h1
      fin_cases i <;> simp at h1
  let C : Fin 2 → ℂ → OnePoint ℂ := fun i z => ((f (c i z) : ℂ) : OnePoint ℂ)
  have hsub : ∀ i, range (c i) ⊆ j '' coneBox := fun i =>
    (hcV i).trans (inter_subset_right.trans (image_mono (hN i).2.1))
  have hC : ∀ i, IsOpenEmbedding (C i) := fun i =>
    OnePoint.isOpenEmbedding_coe.comp (.of_continuous_injective_isOpenMap
      (f.continuous.comp (hc i).continuous)
      (fun z w hzw => (hc i).injective ((hfW hbox Subset.rfl).1 (hsub i (mem_range_self z))
        (hsub i (mem_range_self w)) hzw))
      fun O hO => by
        rw [show (fun z => f (c i z)) '' O = f '' (c i '' O) from image_comp _ _ _]
        exact (hfW hbox Subset.rfl).2 _ ((image_subset_range _ _).trans (hsub i))
          ((hc i).isOpenMap _ hO))
  have hC0 : ∀ i, C i 0 ∉ s := fun i => by
    simp only [C, hc0, hfP]
    fin_cases i <;> simp [hs]
  have hCs : ∀ i z, z ≠ 0 → C i z ∈ s := by
    intro i z hz
    have key : ∀ k, f (c i z) ≠ f (j (P k)) := fun k h => by
      have h1 := hkey _ k h
      by_cases hki : k = i
      · subst hki
        exact hz ((hc k).injective (h1.trans (hc0 k).symm))
      · obtain ⟨w, hw, hwz⟩ := (hcV i (mem_range_self z)).2
        exact (hN i).2.2.2 k hki (hj.injective (hwz.trans h1) ▸ hw)
    refine (hscoe _).2 ⟨fun h0 => key 0 ?_, fun h1 => key 1 ?_⟩ <;> rw [hfP] <;> assumption
  let pr : C(X, OnePoint ℂ) := ⟨fun x => ((f (S.fibreMk x) : ℂ) : OnePoint ℂ),
    OnePoint.continuous_coe.comp (f.continuous.comp S.continuous_fibreMk)⟩
  have hpr : ∀ i a, pr (φ i a) = C i (tubeProj (p i) (q i) a) := fun i a => by
    show ((f (S.fibreMk (φ i a)) : ℂ) : OnePoint ℂ) = _
    rw [← hcφ]
  have hcov : ∀ x, pr x ∉ s → ∃ i, x ∈ range (φ i) := by
    intro x hx
    have h1 : ∃ i, f (S.fibreMk x) = f (j (P i)) := by
      by_contra hno
      push Not at hno
      exact hx ((hscoe _).2 ⟨fun h => hno 0 (by rw [hfP]; exact h),
        fun h => hno 1 (by rw [hfP]; exact h)⟩)
    obtain ⟨i, hi⟩ := h1
    exact ⟨i, (hcr i).subset ⟨0, (hc0 i).trans (hkey _ i hi).symm⟩⟩
  have hdisj : Pairwise fun i k => Disjoint (range (φ i)) (range (φ k)) := by
    intro i k hik
    rw [← hcr, ← hcr]
    refine Disjoint.preimage _ (Disjoint.mono ((hcV i).trans inter_subset_right)
      ((hcV k).trans inter_subset_right) ?_)
    exact disjoint_image_of_injective hj.injective (hNd hik)
  have hsmall : ∀ y ∈ s, ∃ V ∈ 𝓝 y, ∀ (a : OnePoint ℂ) (l : Path a a),
      (∀ t, l t ∈ V) → Φ _ _ l = 1 := by
    intro y hy
    induction y using OnePoint.rec with
    | infty => simp [hs] at hy
    | coe z =>
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hso.preimage OnePoint.continuous_coe) z hy
      refine ⟨((↑) : ℂ → OnePoint ℂ) '' Metric.ball z ε,
        (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds
          ⟨z, Metric.mem_ball_self hε, rfl⟩, fun a l hl => ?_⟩
      choose v hv hvl using hl
      have hvc : Continuous v := OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.2 (by
        rw [show ((↑) : ℂ → OnePoint ℂ) ∘ v = fun t => l t from funext hvl]
        exact l.continuous)
      have : ContractibleSpace (Metric.ball z ε) :=
        (convex_ball z ε).contractibleSpace ⟨z, Metric.mem_ball_self hε⟩
      have := SimplyConnectedSpace.ofContractible (Metric.ball z ε)
      let g : C(Metric.ball z ε, OnePoint ℂ) :=
        ⟨fun w => ((w : ℂ) : OnePoint ℂ), OnePoint.continuous_coe.comp continuous_subtype_val⟩
      have hv01 : v 1 = v 0 :=
        OnePoint.coe_injective (by rw [hvl, hvl, l.source, l.target])
      let Q : Path (⟨v 0, hv 0⟩ : Metric.ball z ε) ⟨v 0, hv 0⟩ :=
        ⟨⟨fun t => ⟨v t, hv t⟩, hvc.subtype_mk _⟩, rfl, Subtype.ext hv01⟩
      rw [congr_of_forall_eq Φ l (Q.map g.continuous) fun t => (hvl t).symm,
        hΦ.map_eq g (fun w => hball w.2) Q (Path.refl _)]
      exact hΦ.of_forall_eq_const (hball (hv 0)) _ fun t => rfl
  let F : Fin 2 → H := fun i =>
    Φ _ _ ((Path.segment 0 (0 + 2 * π * Complex.I)).map (chartExp (hC i).continuous).continuous)
  have hk3 : ∀ i : Fin 2, d (Fin.castSucc i) 0 = C i 0 ∧
      ![g, h, (h * g)⁻¹] (Fin.castSucc i) = ![g, h] i := fun i => by
    refine ⟨?_, by fin_cases i <;> rfl⟩
    simp only [C, hc0, hfP, hd0]
    fin_cases i <;> rfl
  have hturn : ∀ i, F i ^ q i = 1 := by
    intro i
    obtain ⟨u, n, hu⟩ := hΦ.exists_turn_eq_conj (hC i) (hd (Fin.castSucc i)) (hk3 i).1.symm (hCs i)
      (hds _) 0 (e (Fin.castSucc i))
    have hd' : (![g, h] i) ^ q i = 1 := by
      fin_cases i
      exacts [hg, hh]
    simp only [F]
    rw [hu, hval, (hk3 i).2, conj_pow, ← zpow_natCast, ← zpow_mul, mul_comm n, zpow_mul,
      zpow_natCast, hd', one_zpow, mul_one, mul_inv_cancel]
  have hbd : ∀ x ∈ TopManifold.boundary 3 X, ‖f (S.fibreMk x) - A‖ = 1 := fun x hx =>
    hfout _ fun ⟨z, hz, hzx⟩ => (him z).2 hz.2.1 ⟨x, hx, hzx.symm⟩
  obtain ⟨χ, hχ, hχc⟩ := exists_monoidHom_of_tubes hso hΦ (fun i => (hφ i).isOpenEmbedding) hdisj
    (fun i => (hφ i).ne_zero) hC hpr hC0 hCs hcov hsmall hturn (hcirc _ (hbd x₀ hx₀))
  have loop : ∀ i, ![g, h] i ≠ 1 → ∃ d, IsFibrePower S d ∧ χ d ≠ 1 ∧
      ∃ (u : H) (n : ℤ), χ d = u * ![g, h] i ^ n * u⁻¹ := by
    intro i hi
    let γ : C(Circle, X) := ⟨fun w => φ i (1, w),
      (hφ i).isOpenEmbedding.continuous.comp (continuous_const.prodMk continuous_id)⟩
    let l := FundamentalGroup.circleLoop γ
    have hγs : ∀ w, pr (γ w) ∈ s := fun w => by
      show pr (φ i (1, w)) ∈ s
      rw [hpr]
      exact hCs i _ fun h0 => one_ne_zero ((tubeProj_eq_zero_iff (hφ i).ne_zero).1 h0)
    obtain ⟨c', u, hu⟩ := hχc (γ 1) (hγs 1)
    have hfp : IsFibrePower S (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((c'.trans l).trans c'.symm))) := by
      have h1 : IsFibrePower S (FundamentalGroup.circleClass γ) :=
        isFibrePower_of_mem_discChart (D i) fun w => by
          show S.fibreMk (φ i (1, w)) ∈ _
          rw [← hcφ]
          exact (hcV i (mem_range_self _)).1
      have h2 := h1.mulEquivOfPath c'.symm
      rw [FundamentalGroup.circleClass, FundamentalGroup.fundamentalGroupMulEquivOfPath_mk] at h2
      convert h2 using 2
      simp only [Path.Homotopic.Quotient.mk_trans, Path.symm_symm,
        Path.Homotopic.Quotient.trans_assoc]
      rfl
    obtain ⟨w, hw⟩ : ∃ w : H, Φ _ _ (l.map pr.continuous) = w * F i ^ (-(p i)) * w⁻¹ := by
      refine ⟨Φ _ _ ((Path.segment 0 0).map (chartExp (hC i).continuous).continuous), ?_⟩
      rw [congr_of_forall_eq Φ _
        ((Path.segment 0 (0 + ((-(p i)) : ℤ) * (2 * π * Complex.I))).map
          (chartExp (hC i).continuous).continuous) fun t => ?_,
        hΦ.segment_int_period (fun z => hCs i _ (Complex.exp_ne_zero _)) (fun z => by
          simp [Complex.exp_add, Complex.exp_two_pi_mul_I]) 0 0 (-(p i))]
      change pr (φ i (1, Circle.exp (2 * π * t))) = C i (Complex.exp _)
      rw [hpr]
      congr 1
      simp only [tubeProj, one_pow, one_mul, ← Circle.exp_zsmul, Circle.coe_exp,
        Path.segment_apply, AffineMap.lineMap_apply_module]
      congr 1
      simp
      ring
    obtain ⟨v, n, hv⟩ := hΦ.exists_turn_eq_conj (hC i) (hd (Fin.castSucc i)) (hk3 i).1.symm (hCs i)
      (hds _) 0 (e (Fin.castSucc i))
    obtain ⟨v', n', hv'⟩ := hΦ.exists_turn_eq_conj (hd (Fin.castSucc i)) (hC i) (hk3 i).1 (hds _)
      (hCs i) (e (Fin.castSucc i)) 0
    rw [hval, (hk3 i).2] at hv hv'
    change F i = _ at hv
    change _ = v' * F i ^ n' * v'⁻¹ at hv'
    have hχd := hu l fun t => hγs _
    rw [hw] at hχd
    refine ⟨_, hfp, fun h1 => ?_, u * w * v, n * p i, ?_⟩
    · rw [hχd] at h1
      simp only [conj_eq_one_iff, inv_eq_one, zpow_neg] at h1
      have hF : F i = 1 :=
        eq_one_of_zpow_eq_one (hφ i).isCoprime h1 (by rw [zpow_natCast]; exact hturn i)
      exact hi (hv'.trans (by rw [hF]; simp))
    · rw [hχd, hv, conj_zpow, ← zpow_mul, mul_neg, zpow_neg]
      group
  refine ⟨χ, fun l hl => ?_, loop 0, loop 1, fun l hl => ?_⟩
  swap
  · have hls : ∀ t, pr (l t) = pr x₀ := fun t =>
      congrArg (fun b => ((f b : ℂ) : OnePoint ℂ)) (hl t)
    rw [hχ l fun t => (hls t).symm ▸ hcirc _ (hbd x₀ hx₀)]
    exact inv_eq_one.2
      (hΦ.of_forall_eq_const (hcirc _ (hbd x₀ hx₀)) (l.map pr.continuous) hls)
  -- the circle lies in a chart at infinity
  let ψ : OnePoint ℂ ≃ₜ OnePoint ℂ :=
    sphereInvHomeomorph.trans (Homeomorph.addRight A).onePointCongr
  let Dm : ℂ → ℂ := discMap 0 (5 / 4)
  have hDm : IsOpenEmbedding Dm := isOpenEmbedding_discMap 0 (by norm_num)
  have hDm0 : Dm 0 = 0 := discMap_zero _ _
  let Ci : ℂ → OnePoint ℂ := fun z => ψ ((Dm z : ℂ) : OnePoint ℂ)
  have hCi : IsOpenEmbedding Ci :=
    ψ.isOpenEmbedding.comp (OnePoint.isOpenEmbedding_coe.comp hDm)
  have hCi0 : Ci 0 = ∞ := by simp [Ci, ψ, hDm0, sphereInvHomeomorph]
  have hCiz : ∀ z, z ≠ 0 → Ci z = (((Dm z)⁻¹ + A : ℂ) : OnePoint ℂ) := fun z hz => by
    have : Dm z ≠ 0 := fun h0 => hz (hDm.injective (h0.trans hDm0.symm))
    simp [Ci, ψ, sphereInvHomeomorph, sphereInv_coe_of_ne this]
  have hCis : ∀ z, z ≠ 0 → Ci z ∈ s := fun z hz => by
    have hne : Dm z ≠ 0 := fun h0 => hz (hDm.injective (h0.trans hDm0.symm))
    have hlt : ‖Dm z‖ < 5 / 4 :=
      mem_ball_zero_iff.1 (discMap_mem_ball 0 (by norm_num) z)
    have hinv : 4 / 5 < ‖(Dm z)⁻¹‖ := by
      rw [norm_inv, lt_inv_comm₀ (by norm_num) (norm_pos_iff.2 hne)]
      norm_num [hlt]
    rw [hCiz z hz, hscoe]
    constructor <;> intro h0
    · rw [eq_neg_of_add_eq_zero_left h0, norm_neg] at hinv
      linarith
    · rw [eq_sub_of_add_eq h0, norm_sub_rev] at hinv
      linarith
  have hv : ∀ t, ∃ z, Dm z = (f (S.fibreMk (l t)) - A)⁻¹ := fun t => by
    have hu : (f (S.fibreMk (l t)) - A)⁻¹ ∈ Metric.ball (0 : ℂ) (5 / 4) := by
      rw [mem_ball_zero_iff, norm_inv, hbd _ (hl t)]
      norm_num
    rw [← OpenPartialHomeomorph.univBall_target (0 : ℂ) (by norm_num : (0 : ℝ) < 5 / 4)] at hu
    refine ⟨(OpenPartialHomeomorph.univBall (0 : ℂ) (5 / 4)).symm (f (S.fibreMk (l t)) - A)⁻¹, ?_⟩
    simp only [Dm]
    rw [discMap_eq_univBall (0 : ℂ) (by norm_num : (0 : ℝ) < 5 / 4)]
    exact OpenPartialHomeomorph.right_inv _ hu
  choose v hv using hv
  have hne : ∀ t, f (S.fibreMk (l t)) - A ≠ 0 := fun t h0 => by
    have := hbd _ (hl t)
    rw [h0] at this
    simp at this
  have hvc : Continuous v := hDm.isEmbedding.continuous_iff.2 (by
    rw [show Dm ∘ v = _ from funext hv]
    exact ((f.continuous.comp (S.continuous_fibreMk.comp l.continuous)).sub continuous_const).inv₀
      hne)
  have hv0 : ∀ t, v t ≠ 0 := fun t h0 => by
    have := hv t
    rw [h0, hDm0, eq_comm, inv_eq_zero] at this
    exact hne t this
  obtain ⟨u, n, hu⟩ := hΦ.exists_eq_conj_turn hCi.continuous hCis 0 (l.map pr.continuous) hvc hv0
    (hDm.injective (by rw [hv, hv, l.source, l.target])) fun t => by
      show pr (l t) = _
      rw [hCiz _ (hv0 t), hv, inv_inv, sub_add_cancel]
      rfl
  obtain ⟨u', m, hu'⟩ := hΦ.exists_turn_eq_conj hCi (hd 2) (hCi0.trans (hd0 2).symm) hCis (hds 2)
    0 (e 2)
  rw [hval] at hu'
  rw [hu'] at hu
  refine ⟨u * u', m * n, ?_⟩
  rw [hχ l fun t => hcirc _ (hbd _ (hl t)), hu, conj_zpow, ← zpow_mul,
    show (![g, h, (h * g)⁻¹] 2) = (h * g)⁻¹ from rfl, inv_zpow]
  group

end SmithConjecture
