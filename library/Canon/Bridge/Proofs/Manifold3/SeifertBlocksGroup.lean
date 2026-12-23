/-
The fundamental group of a manifold with Seifert blocks.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertSphere.EndLoops
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.SolidTori
import Canon.Lemmas.Gauge.SeifertLeadingTerm.Classification
import Canon.Lemmas.Manifold3.SeifertBlocks.Coordinates
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarModel
import Mathlib.GroupTheory.NoncommCoprod

/-!
# The presentation of the group of Seifert blocks

In the flattened coordinate the pants times the circle of Seifert blocks are the plane without `0`
and `1` times the circle, and the three solid tori add the relations `x i ^ β i * h ^ α i = 1`,
where `h` is the class of a fibre and `x i` that of the circle around the `i`-th end.

## Main results

* `Manifold3.SeifertBlocks.exists_isPresentation`: connectedness and the presentation.
-/

open Set Function Topology FundamentalGroup
open scoped Manifold ContDiff unitInterval
open Canon.AxisPunctures (complement base lasso endWord endPoint bijective_lift_lasso prod_lasso
  endPoint_mem_complement)

noncomputable section

namespace Manifold3.SeifertBlocks

/-- A loop along a free loop is carried to each element which represents the free loop. -/
theorem exists_transport_eq_of_representsLoop {X : Type*} [TopologicalSpace X] {x₀ x : X}
    {g : FundamentalGroup X x₀} {γ : C(Circle, X)} (p : Path x x)
    (hp : ∀ t : I, γ (Circle.exp (2 * Real.pi * t)) = p t) (h : RepresentsLoop g γ) :
    ∃ c : Path x x₀,
      fundamentalGroupMulEquivOfPath c (fromPath (Path.Homotopic.Quotient.mk p)) = g := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨q', hq'⟩ := representsLoop_fromPath p γ hp
  refine ⟨q'.trans q.symm, ?_⟩
  rw [fundamentalGroupMulEquivOfPath_trans, hq', ← hq, fundamentalGroupMulEquivOfPath_symm_apply]

/-- A map off the circle factor is an open embedding if it is injective and its pullback to the
line is continuous and open. -/
theorem isOpenEmbedding_of_circleExp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y × Circle → X} {g : Y × ℝ → X} (hfg : ∀ y t, f (y, Circle.exp t) = g (y, t))
    (hg : Continuous g) (hgo : IsOpenMap g) (hf : Injective f) : IsOpenEmbedding f := by
  set q : Y × ℝ → Y × Circle := Prod.map id Circle.exp
  have hqs : Surjective q := surjective_id.prodMap fun ζ => ⟨_, Circle.exp_arg ζ⟩
  have hqc : Continuous q := continuous_id.prodMap Circle.exp.continuous
  have hqo : IsOpenMap q := IsOpenMap.id.prodMap isLocalHomeomorph_circleExp.isOpenMap
  have hfq : f ∘ q = g := funext fun p => hfg p.1 p.2
  refine .of_continuous_injective_isOpenMap ?_ hf fun U hU => ?_
  · rw [(hqo.isQuotientMap hqc hqs).continuous_iff, hfq]
    exact hg
  · rw [show f '' U = g '' (q ⁻¹' U) by rw [← hfq, image_comp, image_preimage_eq U hqs]]
    exact hgo _ (hU.preimage hqc)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b)

/-- The plane without `0` and `1`. -/
theorem complement_two : complement 2 = ({0, 1}ᶜ : Set ℂ) := by
  ext z
  simp [complement, Fin.forall_fin_two]

/-- The coordinates are an open embedding of the product with the circle. -/
theorem exists_isOpenEmbedding_chart (hβ : ∀ i, 0 < β i) :
    ∃ G : complement 2 × Circle → M,
      IsOpenEmbedding G ∧ ∀ w φ, G (w, Circle.exp φ) = B.chart (φ, w.1) := by
  let G : complement 2 × Circle → M := fun p => B.chart ((p.2 : ℂ).arg, p.1.1)
  have hm : ∀ w : complement 2, w.1 ∈ ({0, 1}ᶜ : Set ℂ) := fun w => complement_two ▸ w.2
  have hG : ∀ w φ, G (w, Circle.exp φ) = B.chart (φ, w.1) := fun w φ => by
    obtain ⟨m, hm'⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp φ))
    exact (B.chart_eq_iff hβ _ _ (hm w) (hm w)).2 ⟨rfl, m, by linarith⟩
  refine ⟨G, isOpenEmbedding_of_circleExp (g := fun p => B.chart (p.2, p.1.1)) hG ?_ ?_ ?_, hG⟩
  · exact (B.contMDiffOn_chart hβ).continuousOn.comp_continuous
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
      fun p => ⟨mem_univ _, hm p.1⟩
  · let ι : complement 2 × ℝ → ℝ × ℂ := fun p => (p.2, p.1.1)
    have hι : IsOpenEmbedding ι := (Homeomorph.prodComm ℂ ℝ).isOpenEmbedding.comp
      (Canon.AxisPunctures.isOpen_complement.isOpenEmbedding_subtypeVal.prodMap .id)
    refine isOpenMap_iff_nhds_le.2 fun p => le_of_eq ?_
    obtain ⟨Φ, hp, hΦ⟩ := B.isLocalDiffeomorphAt_chart hβ (p := ι p) (hm p.1)
    show 𝓝 (B.chart (ι p)) = Filter.map (B.chart ∘ ι) (𝓝 p)
    rw [← Filter.map_map, hι.map_nhds_eq,
      Filter.map_congr (hΦ.eventuallyEq_of_mem (Φ.open_source.mem_nhds hp)), hΦ hp]
    exact (Φ.toOpenPartialHomeomorph.map_nhds_eq hp).symm
  · rintro ⟨w, ζ⟩ ⟨w', ζ'⟩ h
    obtain ⟨hw, k, hk⟩ := (B.chart_eq_iff hβ _ _ (hm w) (hm w')).1 h
    refine Prod.ext (Subtype.ext hw) ?_
    rw [← Circle.exp_arg ζ, ← Circle.exp_arg ζ']
    exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩

/-- A solid torus is an open embedding of the product of the plane and the circle. -/
theorem exists_isOpenEmbedding_torus (i : Fin 3) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ T : ℂ × Circle → M,
      IsOpenEmbedding T ∧ ∀ w t, T (w, Circle.exp t) = B.torus i (t, (ρ : ℂ) * w) := by
  let T : ℂ × Circle → M := fun p => B.torus i ((p.2 : ℂ).arg, (ρ : ℂ) * p.1)
  have hT : ∀ w t, T (w, Circle.exp t) = B.torus i (t, (ρ : ℂ) * w) := fun w t => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
    exact (B.torus_eq_iff _ _ _ _ _ _).2 ⟨rfl, rfl, m, by linarith⟩
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  let ι : ℂ × ℝ ≃ₜ ℝ × ℂ :=
    (Homeomorph.prodComm ℂ ℝ).trans ((Homeomorph.refl ℝ).prodCongr (Homeomorph.mulLeft₀ _ hρ'))
  refine ⟨T, isOpenEmbedding_of_circleExp (g := B.torus i ∘ ι) hT
    ((B.contMDiff_torus i).continuous.comp ι.continuous)
    ((B.isLocalDiffeomorph_torus i).isLocalHomeomorph.isOpenMap.comp ι.isOpenMap) ?_, hT⟩
  rintro ⟨w, ζ⟩ ⟨w', ζ'⟩ h
  obtain ⟨-, hw, k, hk⟩ := (B.torus_eq_iff _ _ _ _ _ _).1 h
  refine Prod.ext (mul_left_cancel₀ hρ' hw) ?_
  rw [← Circle.exp_arg ζ, ← Circle.exp_arg ζ']
  exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩

/-- Near a cusp lie no punctures. -/
theorem cusp_mem_complement (i : Fin 3) {ξ : ℂ} (h : 0 < ‖ξ‖) (h' : ‖ξ‖ ≤ 1) :
    cusp i ξ ∈ complement 2 := by
  rw [complement_two]
  have h4 : ‖ξ / 4‖ ≤ 1 / 4 := by
    rw [norm_div, Complex.norm_ofNat]
    linarith
  rintro (he | he)
  · revert i
    simp only [cusp, Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Matrix.cons_val, and_true]
    refine ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩
    · simp [norm_pos_iff.1 h] at he
    · simp [norm_pos_iff.1 h] at he
    · rw [eq_neg_of_add_eq_zero_right he, norm_neg, norm_one] at h4
      norm_num at h4
  · rw [mem_singleton_iff] at he
    revert i
    simp only [cusp, Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Matrix.cons_val, and_true]
    refine ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩
    · have := congrArg (‖·‖) he
      simp only [norm_div, Complex.norm_ofNat, norm_one] at this
      rw [div_eq_one_iff_eq h.ne'] at this
      linarith
    · rw [he, norm_one] at h4
      norm_num at h4
    · simp [norm_pos_iff.1 h] at he

set_option maxHeartbeats 1600000 in
/-- **The group of Seifert blocks.**  A manifold with Seifert blocks of positive multiplicities is
connected, and its group is presented by an element `h`, to which the fibres over the pants are
carried, and elements `x i`, to which the circles around the ends are carried. -/
theorem exists_isPresentation (hβ : ∀ i, 0 < β i) :
    PathConnectedSpace M ∧ ∃ (x₀ : M) (h : FundamentalGroup M x₀)
      (x : Fin 3 → FundamentalGroup M x₀), B.IsPresentation x₀ h x := by
  obtain ⟨G, hG, hGc⟩ := B.exists_isOpenEmbedding_chart hβ
  have hm : ∀ w : complement 2, w.1 ∈ ({0, 1}ᶜ : Set ℂ) := fun w => complement_two ▸ w.2
  -- the product
  let U : Set M := range G
  let e : complement 2 × Circle ≃ₜ U := hG.isEmbedding.toHomeomorph
  set x₀ : U := e (base 2, 1)
  let P₁ : C(U, complement 2) := ⟨fun x => (e.symm x).1, continuous_fst.comp e.symm.continuous⟩
  let P₂ : C(U, Circle) := ⟨fun x => (e.symm x).2, continuous_snd.comp e.symm.continuous⟩
  have hb₁ : P₁ x₀ = base 2 := by simp [P₁, x₀]
  have hb₂ : P₂ x₀ = 1 := by simp [P₂, x₀]
  let E₀ : FundamentalGroup U x₀ →*
      FundamentalGroup (complement 2) (base 2) × FundamentalGroup Circle 1 :=
    (mapOfEq P₁ hb₁).prod (mapOfEq P₂ hb₂)
  let eS : C(complement 2 × Circle, U) := ⟨e, e.continuous⟩
  have hE₀S : E₀ ∘ FundamentalGroup.map eS (base 2, 1) = prodMulEquiv (base 2) (1 : Circle) := by
    funext a
    induction a using Quotient.inductionOn with | _ l => ?_
    refine Prod.ext ((mapOfEq_mk P₁ hb₁ (l.map eS.continuous)).trans ?_)
      ((mapOfEq_mk P₂ hb₂ (l.map eS.continuous)).trans ?_) <;>
    exact congrArg (fun z => fromPath (Path.Homotopic.Quotient.mk z))
      (Path.ext (funext fun t => by simp [P₁, P₂, eS]))
  have hE₀ : Bijective E₀ := by
    have hsurj : Bijective (FundamentalGroup.map eS (base 2, 1)) := map_homeomorph_bijective e _
    refine (Bijective.of_comp_iff E₀ hsurj).1 ?_
    rw [hE₀S]
    exact (prodMulEquiv _ _).bijective
  let E := MulEquiv.ofBijective E₀ hE₀
  let inc : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let K : FundamentalGroup (complement 2) (base 2) × FundamentalGroup Circle 1 →*
      FundamentalGroup M x₀.1 := (FundamentalGroup.map inc x₀).comp E.symm.toMonoidHom
  have hK : ∀ a, K (E a) = FundamentalGroup.map inc x₀ a := fun a => by
    simp [K]
  let GC : C(complement 2 × Circle, M) := ⟨G, hG.continuous⟩
  have hKG : ∀ p, K (prodMulEquiv (base 2) (1 : Circle) p) =
      FundamentalGroup.map GC (base 2, 1) p := fun p => by
    rw [← congrFun hE₀S p]
    refine (hK _).trans ?_
    exact (map_comp_apply inc eS _ p).symm
  have hpc : PathConnectedSpace (complement 2) := by
    refine isPathConnected_iff_pathConnectedSpace.1 ?_
    rw [complement_two]
    exact (toFinite _).countable.isPathConnected_compl_of_one_lt_rank
      (by simp [Complex.rank_real_complex])
  have hU : PathConnectedSpace U := e.surjective.pathConnectedSpace e.continuous
  set gen : FundamentalGroup Circle 1 := circleClass (ContinuousMap.id Circle)
  have hgen : Circle.fundamentalGroupEquiv 1 gen = Multiplicative.ofAdd 1 :=
    Circle.fundamentalGroupEquiv_circleClass_id
  have hpow : ∀ z : FundamentalGroup Circle 1,
      z = gen ^ (Circle.fundamentalGroupEquiv 1 z).toAdd := fun z => by
    refine (Circle.fundamentalGroupEquiv 1).injective ?_
    rw [map_zpow, hgen, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  -- the circles at the ends
  let l : Fin 3 → Option (Fin 2) := ![none, some 0, some 1]
  let sg : Fin 3 → ℤ := ![1, -1, -1]
  have h8 : (1 / 8 : ℝ) * ((2 : ℕ) + 4) ≤ 1 := by norm_num
  have hexp : ∀ η : Circle, Complex.exp
      (((2 * Real.pi * ((η : ℂ).arg / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I) = (η : ℂ) := fun η => by
    rw [mul_div_cancel₀ _ (by positivity), ← Circle.coe_exp, Circle.exp_arg]
  let μb : Option (Fin 2) → C(Circle, complement 2) := fun l =>
    ⟨fun ζ => ⟨endPoint l (1 / 8) ((ζ : ℂ).arg / (2 * Real.pi)),
      endPoint_mem_complement l (by norm_num) h8 _⟩, by
      refine Continuous.subtype_mk ?_ _
      cases l <;> simp only [endPoint, hexp] <;> fun_prop⟩
  have hμb : ∀ l (t : ℝ), (μb l (Circle.exp (2 * Real.pi * t))).1 = endPoint l (1 / 8) t := by
    intro l t
    cases l <;> simp only [μb, ContinuousMap.coe_mk, endPoint, hexp, Circle.coe_exp]
  have hrad : ∀ (s : I) (ζ : Circle), ‖(((1 + (s : ℝ)) / 2 : ℝ) : ℂ) * ((ζ⁻¹ : Circle) : ℂ)‖ =
      (1 + s) / 2 := fun s ζ => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [s.2.1])]
  let ν : Fin 3 → C(I × Circle, complement 2) := fun i =>
    ⟨fun p => ⟨cusp i ((((1 + (p.1 : ℝ)) / 2 : ℝ) : ℂ) * ((p.2⁻¹ : Circle) : ℂ)),
      cusp_mem_complement i (by rw [hrad]; linarith [p.1.2.1])
        (by rw [hrad]; linarith [p.1.2.2])⟩, by
      refine Continuous.subtype_mk ?_ _
      have hc : Continuous fun p : I × Circle =>
          (((1 + (p.1 : ℝ)) / 2 : ℝ) : ℂ) * ((p.2⁻¹ : Circle) : ℂ) := by fun_prop
      revert i
      simp only [cusp, Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, Matrix.cons_val, and_true]
      refine ⟨continuous_const.div hc fun p hp => ?_, hc.div_const 4,
        continuous_const.add (hc.div_const 4)⟩
      have := hrad p.1 p.2
      rw [hp, norm_zero] at this
      linarith [p.1.2.1]⟩
  let ν₀ : Fin 3 → C(Circle, complement 2) := fun i =>
    (ν i).comp ⟨fun ζ => (0, ζ), by fun_prop⟩
  let ν₁ : Fin 3 → C(Circle, complement 2) := fun i =>
    (ν i).comp ⟨fun ζ => (1, ζ), by fun_prop⟩
  have hν₀ : ∀ i, ν₀ i = (μb (l i)).comp (Circle.zpowMap (sg i)) := fun i => by
    ext ζ
    have hne := Circle.coe_ne_zero ζ
    show cusp i _ = endPoint (l i) (1 / 8) ((((ζ ^ sg i : Circle)) : ℂ).arg / (2 * Real.pi))
    fin_cases i <;> simp only [l, sg, cusp, endPoint, hexp] <;>
      simp [Circle.coe_inv, zpow_neg] <;> field_simp <;> ring
  have hν : ∀ i, (ν₀ i).Homotopic (ν₁ i) := fun i =>
    ⟨{ toContinuousMap := ν i, map_zero_left := fun _ => rfl, map_one_left := fun _ => rfl }⟩
  -- the tubes
  let u : Fin 3 → ℝ := fun i => -Real.log 2 / β i
  have hk : ∀ i, (0 : ℝ) < β i := fun i => by exact_mod_cast hβ i
  have hu : ∀ i, u i ≤ 0 := fun i =>
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Real.log_nonneg one_le_two)) (hk i).le
  choose T hT hTt using fun i => B.exists_isOpenEmbedding_torus i (Real.exp_pos (u i))
  have hkey : ∀ i (ζ : Circle), T i ((ζ : ℂ), 1) = G (ν₀ i (ζ ^ β i), ζ ^ α i) := by
    intro i ζ
    obtain ⟨θ, rfl⟩ : ∃ θ : ℝ, Circle.exp θ = ζ := ⟨_, Circle.exp_arg ζ⟩
    rw [← Circle.exp_zero, hTt, ← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, hGc,
      Circle.coe_exp, Complex.ofReal_exp, ← Complex.exp_add,
      B.torus_eq_chart hβ i 0 (hu i) θ, mul_zero, add_zero, mul_zero, add_zero]
    refine congrArg (fun w => B.chart (_, w)) (congrArg (cusp i) ?_)
    change _ = (((1 + ((0 : I) : ℝ)) / 2 : ℝ) : ℂ) * (((Circle.exp (β i * θ))⁻¹ : Circle) : ℂ)
    rw [show (β i : ℝ) * u i = -Real.log 2 by simp only [u]; field_simp [(hk i).ne'],
      sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_neg,
      Real.exp_log two_pos, ← Circle.exp_neg, Circle.coe_exp]
    congr 1
    · norm_num
    · push_cast
      ring_nf
  have hoff : ∀ i p, T i p ∈ U ↔ p.1 ≠ 0 := by
    rintro i ⟨w, ζ⟩
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp t = ζ := ⟨_, Circle.exp_arg ζ⟩
    rw [hTt]
    refine ⟨fun hU0 hw => ?_, fun hw => ?_⟩
    · obtain ⟨⟨w', η⟩, hp⟩ := hU0
      rw [← Circle.exp_arg η, hGc, show w = 0 from hw, mul_zero] at hp
      exact B.torus_zero_ne_chart hβ i t _ (hm w') hp.symm
    · obtain ⟨r, θ, hr⟩ : ∃ r θ : ℝ, (Real.exp (u i) : ℂ) * w =
          Complex.exp ((r : ℂ) + (θ : ℂ) * Complex.I) :=
        ⟨(Complex.log _).re, (Complex.log _).im, by
          rw [Complex.re_add_im, Complex.exp_log
            (mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos (u i)).ne') hw)]⟩
      rw [hr, B.torus_exp]
      refine ⟨(⟨flatten β (ring i r ((β i : ℝ) * θ + (b i : ℝ) * t)), complement_two ▸
        (bijOn_flatten hβ).mapsTo (ring_mem_domain _ _ _)⟩,
          Circle.exp ((α i : ℝ) * θ + (a i : ℝ) * t)), (hGc _ _).trans ?_⟩
      exact congrArg (fun w => B.pants (_, w))
        ((injOn_flatten hβ).leftInvOn_invFunOn (ring_mem_domain _ _ _))
  have hdisj : Pairwise fun i j => range (T i) ∩ range (T j) ⊆ U := by
    rintro i j hij x ⟨⟨⟨w, ζ⟩, rfl⟩, ⟨w', ζ'⟩, hp⟩
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp t = ζ := ⟨_, Circle.exp_arg ζ⟩
    obtain ⟨t', rfl⟩ : ∃ t : ℝ, Circle.exp t = ζ' := ⟨_, Circle.exp_arg ζ'⟩
    rw [hTt, hTt] at hp
    exact absurd ((B.torus_eq_iff _ _ _ _ _ _).1 hp).1.symm hij
  have hcov : U ∪ ⋃ i, range (T i) = univ := eq_univ_of_forall fun x => by
    rcases B.exists_eq_chart_or_core hβ x with ⟨φ, z, hz, rfl⟩ | ⟨i, t, rfl⟩
    · exact Or.inl ⟨(⟨z, complement_two ▸ hz⟩, Circle.exp φ), hGc _ _⟩
    · exact Or.inr (mem_iUnion.2 ⟨i, ((0 : ℂ), Circle.exp t), by rw [hTt, mul_zero]⟩)
  have hM : PathConnectedSpace M := by
    have hjU : ∀ x : U, Joined x.1 x₀.1 := fun x =>
      ⟨(PathConnectedSpace.somePath x x₀).map continuous_subtype_val⟩
    have hj : ∀ x : M, Joined x x₀.1 := fun x => by
      rcases (hcov.symm.subset (mem_univ x) : x ∈ U ∪ ⋃ i, range (T i)) with hx | hx
      · exact hjU ⟨x, hx⟩
      · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hx
        exact Joined.trans ⟨(PathConnectedSpace.somePath p ((1 : ℂ), (1 : Circle))).map
          (hT i).continuous⟩ (hjU ⟨_, (hoff i ((1 : ℂ), 1)).2 one_ne_zero⟩)
    exact ⟨⟨x₀.1⟩, fun x y => (hj x).trans (hj y).symm⟩
  -- the elements
  let y : Fin 3 → FundamentalGroup (complement 2) (base 2) :=
    ![lasso 2 1 * lasso 2 0, (lasso 2 0)⁻¹, (lasso 2 1)⁻¹]
  have hend : endWord (n := 2) none = lasso 2 0 * lasso 2 1 := by
    rw [show endWord (n := 2) none = _ from (prod_lasso 2).symm]
    simp
  have hy : ∀ i, ∃ g, g * endWord (l i) ^ sg i * g⁻¹ = y i := by
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, and_true, l, sg, y, Matrix.cons_val, zpow_one, hend]
    refine ⟨⟨lasso 2 1, by group⟩, ⟨1, ?_⟩, ⟨1, ?_⟩⟩ <;>
      rw [one_mul, inv_one, mul_one, zpow_neg_one] <;> rfl
  choose g hg using hy
  let μ : ∀ i, C(Circle, U) := fun i => meridianIn (hT i).continuous (hoff i)
  have hμ : ∀ i ζ, e.symm (μ i ζ) = (ν₀ i (ζ ^ β i), ζ ^ α i) := fun i ζ => by
    rw [e.symm_apply_eq]
    exact Subtype.ext (hkey i ζ)
  have hmer : ∀ i (c : Path (μ i 1) x₀) (δ : FundamentalGroup Circle 1), ∃ a,
      E (fundamentalGroupMulEquivOfPath c (FundamentalGroup.map (μ i) 1 δ)) =
        (a * y i ^ (β i * (Circle.fundamentalGroupEquiv 1 δ).toAdd) * a⁻¹,
          gen ^ (α i * (Circle.fundamentalGroupEquiv 1 δ).toAdd)) := by
    intro i c δ
    have h1 : P₁.comp (μ i) = (μb (l i)).comp (Circle.zpowMap (β i * sg i)) := by
      ext1 ζ
      show (e.symm (μ i ζ)).1 = _
      rw [hμ, hν₀]
      show μb (l i) ((ζ ^ β i) ^ sg i) = μb (l i) (ζ ^ (β i * sg i))
      rw [zpow_mul]
    have h2 : P₂.comp (μ i) = Circle.zpowMap (α i) := by
      ext1 ζ
      show (e.symm (μ i ζ)).2 = _
      rw [hμ]
      rfl
    obtain ⟨c₁, hc₁⟩ := exists_mapOfEq_transport_eq P₁ h1 hb₁ c
    obtain ⟨c₂, hc₂⟩ := exists_mapOfEq_transport_eq P₂ h2 hb₂ c
    obtain ⟨a, ha⟩ := exists_transport_endCircle_zpow_eq_conj (l i) (by norm_num) h8 (μb (l i))
      (hμb (l i)) (β i * sg i) c₁ δ
    refine ⟨a * (g i)⁻¹, Prod.ext (((hc₁ δ).trans ha).trans ?_) ((hc₂ δ).trans ?_)⟩
    · rw [← hg, conj_zpow, ← zpow_mul,
        show sg i * (β i * (Circle.fundamentalGroupEquiv 1 δ).toAdd) =
          β i * sg i * (Circle.fundamentalGroupEquiv 1 δ).toAdd by ring]
      group
    · refine (hpow _).trans (congrArg (gen ^ ·) ?_)
      rw [Circle.fundamentalGroupEquiv_mulEquivOfPath]
      refine (congrArg Multiplicative.toAdd
        (Circle.fundamentalGroupEquiv_map_zpow (α i) 1 δ)).trans ?_
      rw [toAdd_zpow, smul_eq_mul]
  obtain ⟨hsurj, hext⟩ := surjective_and_exists_monoidHom_of_solidTori (hG.isOpen_range) hT hoff
    hdisj hcov x₀
  have hrel : ∀ i, K (y i, 1) ^ β i * K (1, gen) ^ α i = 1 := by
    intro i
    let c : Path (μ i 1) x₀ := PathConnectedSpace.somePath _ _
    obtain ⟨a, ha⟩ := hmer i c gen
    rw [hgen, toAdd_ofAdd, mul_one, mul_one] at ha
    have hkill : FundamentalGroup.map inc x₀
        (fundamentalGroupMulEquivOfPath c (FundamentalGroup.map (μ i) 1 gen)) = 1 := by
      let D : C(ℂ, M) := ⟨fun z => T i (z, 1),
        (hT i).continuous.comp (continuous_id.prodMk continuous_const)⟩
      rw [map_fundamentalGroupMulEquivOfPath]
      have h1 : FundamentalGroup.map (inc.comp (μ i)) 1 gen = 1 := by
        show FundamentalGroup.map (D.comp ⟨((↑) : Circle → ℂ), continuous_subtype_val⟩) 1 gen = 1
        refine (map_comp_apply D _ 1 gen).trans ?_
        exact (congrArg _ (Subsingleton.elim _ 1)).trans (map_one _)
      exact (congrArg _ ((map_comp_apply inc (μ i) 1 gen).symm.trans h1)).trans (map_one _)
    rw [← hK, ha] at hkill
    have hsplit : ((a * y i ^ β i * a⁻¹, gen ^ α i) :
        FundamentalGroup (complement 2) (base 2) × FundamentalGroup Circle 1) =
        (a, 1) * ((y i, 1) ^ β i * (1, gen) ^ α i) * (a, 1)⁻¹ := by
      refine Prod.ext ?_ ?_
      · show _ = a * (y i ^ β i * 1 ^ α i) * a⁻¹
        rw [one_zpow, mul_one]
      · show _ = 1 * (1 ^ β i * gen ^ α i) * 1⁻¹
        rw [one_zpow, one_mul, one_mul, inv_one, mul_one]
    rw [hsplit, map_mul, map_mul, map_inv, conj_eq_one_iff, map_mul, map_zpow, map_zpow] at hkill
    exact hkill
  have hprody : y 0 * y 1 * y 2 = 1 := by
    simp only [y, Matrix.cons_val]
    group
  refine ⟨hM, x₀.1, K (1, gen), fun i => K (y i, 1), fun i => ⟨Commute.map
    (Prod.ext ((Commute.one_left _).eq) ((Commute.one_right _).eq)) K, hrel i⟩, ?_, ?_, ?_, ?_,
    fun G' _ H X hX hprod => ?_⟩
  · show K (y 0, 1) * K (y 1, 1) * K (y 2, 1) = 1
    rw [← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, hprody, one_mul, one_mul]
    exact map_one K
  · -- generation
    set S := insert (K (1, gen)) (range fun i => K (y i, 1))
    let Kl := K.comp (MonoidHom.inl _ (FundamentalGroup Circle 1))
    have hl : ∀ k, Kl (lasso 2 k) ∈ Subgroup.closure S := by
      have h : ∀ i, Kl (y i) ∈ Subgroup.closure S := fun i =>
        Subgroup.subset_closure (mem_insert_of_mem _ ⟨i, rfl⟩)
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · simpa [y] using inv_mem (h 1)
      · simpa [y] using inv_mem (h 2)
    have hmemK : ∀ a, K (a, 1) ∈ Subgroup.closure S := fun a => by
      obtain ⟨u', rfl⟩ := (bijective_lift_lasso 2).2 a
      show Kl.comp (FreeGroup.lift (lasso 2)) u' ∈ _
      induction u' using FreeGroup.induction_on with
      | C1 => rw [map_one]; exact one_mem _
      | of k => simpa using hl k
      | inv_of k hk => rw [map_inv]; exact inv_mem hk
      | mul u v hu hv => rw [map_mul]; exact mul_mem hu hv
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨w, rfl⟩ := hsurj z
    rw [← hK, show E w = ((E w).1, 1) * ((1, gen) : _ × FundamentalGroup Circle 1) ^
      (Circle.fundamentalGroupEquiv 1 (E w).2).toAdd by
        refine Prod.ext ?_ ?_
        · show _ = (E w).1 * 1 ^ _
          rw [one_zpow, mul_one]
        · show _ = 1 * gen ^ _
          rw [one_mul]
          exact hpow _, map_mul, map_zpow]
    exact Subgroup.mul_mem _ (hmemK _) (Subgroup.zpow_mem _
      (Subgroup.subset_closure (mem_insert _ _)) _)
  · -- the fibres
    intro z hz
    let w : complement 2 := ⟨flatten β z, complement_two ▸ (bijOn_flatten hβ).mapsTo hz⟩
    let k : complement 2 → C(Circle, complement 2 × Circle) := fun w =>
      ⟨fun ζ => (w, ζ), by fun_prop⟩
    refine exists_transport_eq_of_representsLoop (γ := GC.comp (k w)) _ (fun t => ?_) ?_
    · refine (hGc w _).trans ?_
      show B.pants (2 * Real.pi * (t : ℝ), unflatten β (flatten β z)) = _
      rw [unflatten, (injOn_flatten hβ).leftInvOn_invFunOn hz, mul_comm]
      rfl
    · have h1 : RepresentsLoop (K (1, gen)) (GC.comp (k (base 2))) := by
        have h := ((representsLoop_circleClass (ContinuousMap.id Circle)).map (k (base 2))).map GC
        have hp : prodMulEquiv (base 2) (1 : Circle)
            (FundamentalGroup.map (k (base 2)) 1 gen) = (1, gen) := rfl
        rw [← hp, hKG]
        exact h
      refine h1.of_homotopic (ContinuousMap.Homotopic.comp (.refl GC) ⟨?_⟩)
      let p := PathConnectedSpace.somePath (base 2) w
      exact { toContinuousMap := ⟨fun q => (p q.1, q.2), by fun_prop⟩
              map_zero_left := fun ζ => by simp [k]
              map_one_left := fun ζ => by simp [k] }
  · -- the circles
    intro i
    let j : C(complement 2, complement 2 × Circle) := ⟨fun w => (w, 1), by fun_prop⟩
    refine exists_transport_eq_of_representsLoop (γ := GC.comp (j.comp (ν₁ i))) _ (fun t => ?_) ?_
    · show G (ν₁ i (Circle.exp (2 * Real.pi * t)), 1) = _
      rw [← Circle.exp_zero, hGc]
      have hfl : (ν₁ i (Circle.exp (2 * Real.pi * t))).1 = flatCircle β i 0 (2 * Real.pi * t) := by
        rw [flatCircle_of_nonpos hβ i le_rfl]
        show cusp i _ = _
        refine congrArg (cusp i) ?_
        show (((1 + ((1 : I) : ℝ)) / 2 : ℝ) : ℂ) *
          (((Circle.exp (2 * Real.pi * t))⁻¹ : Circle) : ℂ) = _
        rw [← Circle.exp_neg, Circle.coe_exp]
        push_cast
        rw [mul_zero, zero_sub, neg_mul]
        norm_num
      rw [chart, hfl, unflatten_flatCircle hβ, mul_comm]
      rfl
    · have h1 : RepresentsLoop (y i) (ν₀ i) := by
        let c : Path (((μb (l i)).comp (Circle.zpowMap (sg i))) 1) (base 2) :=
          PathConnectedSpace.somePath _ _
        obtain ⟨a, ha⟩ := exists_transport_endCircle_zpow_eq_conj (l i) (by norm_num) h8
          (μb (l i)) (hμb (l i)) (sg i) c gen
        rw [hgen, toAdd_ofAdd, mul_one] at ha
        have hc : RepresentsLoop (fundamentalGroupMulEquivOfPath c
            (FundamentalGroup.map ((μb (l i)).comp (Circle.zpowMap (sg i))) 1 gen))
            ((μb (l i)).comp (Circle.zpowMap (sg i))) :=
          (representsLoop_mulEquivOfPath_iff c).2
            ((representsLoop_circleClass (ContinuousMap.id Circle)).map _)
        rw [ha] at hc
        have h0 := hc.conj (g i * a⁻¹)
        rw [show g i * a⁻¹ * (a * endWord (l i) ^ sg i * a⁻¹) * (g i * a⁻¹)⁻¹ =
          g i * endWord (l i) ^ sg i * (g i)⁻¹ by group, hg, ← hν₀] at h0
        exact h0
      have h2 := ((h1.of_homotopic (hν i)).map j).map GC
      have hp : prodMulEquiv (base 2) (1 : Circle) (FundamentalGroup.map j (base 2) (y i)) =
          (y i, 1) := by
        induction y i using Quotient.inductionOn with | _ p => rfl
      show RepresentsLoop (K (y i, 1)) _
      rw [← hp, hKG]
      exact h2
  · -- lifting
    let L := MulEquiv.ofBijective _ (bijective_lift_lasso 2)
    let χ : FundamentalGroup (complement 2) (base 2) →* G' :=
      (FreeGroup.lift ![(X 1)⁻¹, (X 2)⁻¹]).comp L.symm.toMonoidHom
    have hχ : ∀ k, χ (lasso 2 k) = ![(X 1)⁻¹, (X 2)⁻¹] k := fun k => by
      have : L.symm (lasso 2 k) = FreeGroup.of k := L.injective (by simp [L])
      simp [χ, this]
    have hχy : ∀ i, χ (y i) = X i := by
      simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, and_true, y, Matrix.cons_val, map_mul, map_inv, hχ, inv_inv]
      have h0 : X 0 = (X 1 * X 2)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by rw [← mul_assoc]; exact hprod)
      rw [h0, mul_inv_rev]
    have hχH : ∀ a, Commute H (χ a) := fun a => by
      simp only [χ, MonoidHom.comp_apply]
      induction L.symm.toMonoidHom a using FreeGroup.induction_on with
      | C1 => simp
      | of k =>
        rw [FreeGroup.lift_apply_of]
        revert k
        exact Fin.forall_fin_two.2 ⟨(hX 1).1.inv_right, (hX 2).1.inv_right⟩
      | inv_of k hk => rw [map_inv]; exact hk.inv_right
      | mul u v hu hv => rw [map_mul]; exact hu.mul_right hv
    let η : FundamentalGroup Circle 1 →* G' :=
      (zpowersHom G' H).comp (Circle.fundamentalGroupEquiv 1).toMonoidHom
    let θ := χ.noncommCoprod η fun a z => ((hχH a).zpow_left _).symm
    have hθ : ∀ a z, θ (a, z) = χ a * H ^ (Circle.fundamentalGroupEquiv 1 z).toAdd :=
      fun a z => rfl
    have hψ : ∀ i (c : Path (μ i 1) x₀) (δ : FundamentalGroup Circle 1),
        θ (E (fundamentalGroupMulEquivOfPath c (FundamentalGroup.map (μ i) 1 δ))) = 1 := by
      intro i c δ
      obtain ⟨a, ha⟩ := hmer i c δ
      rw [ha, hθ, map_zpow (Circle.fundamentalGroupEquiv 1), hgen, ← ofAdd_zsmul, toAdd_ofAdd,
        smul_eq_mul, mul_one, map_mul, map_mul, map_inv, map_zpow, hχy]
      generalize (Circle.fundamentalGroupEquiv 1 δ).toAdd = k
      have h1 : X i ^ (β i * k) * H ^ (α i * k) = 1 := by
        rw [zpow_mul, zpow_mul, ← ((hX i).1.symm.zpow_zpow _ _).mul_zpow, (hX i).2, one_zpow]
      have h2 : Commute (χ a)⁻¹ (H ^ (α i * k)) := ((hχH a).zpow_left _).symm.inv_left
      rw [mul_assoc, h2.eq, ← mul_assoc, mul_assoc (χ a), h1, mul_one, mul_inv_cancel]
    obtain ⟨φ', hφ'⟩ := hext (θ.comp E.toMonoidHom)
      (fun i => PathConnectedSpace.somePath (μ i 1) x₀) fun i δ => hψ i _ δ
    have hφK : ∀ az, φ' (K az) = θ az := fun az =>
      (hφ' (E.symm az)).trans (congrArg θ (E.apply_symm_apply az))
    refine ⟨φ', ?_, fun i => ?_⟩
    · rw [hφK, hθ, map_one, one_mul, hgen, toAdd_ofAdd, zpow_one]
    · rw [hφK, hθ, hχy, map_one, toAdd_one, zpow_zero, mul_one]

end Manifold3.SeifertBlocks
