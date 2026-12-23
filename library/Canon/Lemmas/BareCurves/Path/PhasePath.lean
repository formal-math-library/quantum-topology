/-
Lemmas only: a path of almost complex structures in the cotangent bundle of three-space.
-/
import Canon.Lemmas.BareCurves.LimitEquation
import Canon.Lemmas.BareCurves.Path.FlatPhase
import Canon.Lemmas.BareCurves.Path.PhaseSmall
import Canon.Lemmas.BareCurves.Path.SlopePath
import Canon.Lemmas.Manifold.Integral.ProductStokes

/-!
# The path in the cotangent bundle of three-space

The curves are bounded by the zero section and a shifted conormal bundle of a knot.

## Main results

* `BareCurves.exists_phasePath`: a path of structures along which the curves are confined, from
  curves in the flat part to curves near the knot.
-/

open KnotContact Manifold Metric Set SkeinCount Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BareCurves

section Image

variable {L L' : Set Phase} {S : Phase ≃L[ℝ] Phase} {s : ℝ}

/-- The differential of a linear image of a map. -/
private theorem mfderiv_image {u : BareMap L} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Phase) ∞ u.toFun)
    (p : u.carrier) (v : EuclideanSpace ℝ (Fin 2)) :
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, Phase) (S ∘ u.toFun) p v : Phase) =
      S (mfderiv (𝓡∂ 2) 𝓘(ℝ, Phase) u.toFun p v : Phase) := by
  have h := mfderiv_comp p S.differentiableAt.mdifferentiableAt (hu.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, S.fderiv] at h
  exact DFunLike.congr_fun h v

/-- Linear images of endomorphisms that are near each other. -/
private theorem le_of_image (hs : 0 < s)
    (hS : ∀ v w, phaseForm ![S v, S w] = s * phaseForm ![v, w]) {A B A' B' : Phase →L[ℝ] Phase}
    (hA : ∀ v, A' (S v) = S (A v)) (hB : ∀ v, B' (S v) = S (B v)) {ε : ℝ}
    (h : ∀ v, phaseForm ![(B - A) v, A ((B - A) v)] ≤ ε ^ 2 * phaseForm ![v, A v]) (v : Phase) :
    phaseForm ![(B' - A') v, A' ((B' - A') v)] ≤ ε ^ 2 * phaseForm ![v, A' v] := by
  obtain ⟨v, rfl⟩ := S.surjective v
  rw [sub_apply, hA, hB, ← map_sub, hA, hS, hS, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h v) hs.le

/-- Curves whose linear images lie in a set. -/
private theorem mem_of_image (hs : 0 < s)
    (hS : ∀ v w, phaseForm ![S v, S w] = s * phaseForm ![v, w]) (hL : MapsTo S L L')
    {J J₁ : EndoField Phase Phase}
    (hJ : ∀ q v : Phase, (J₁ (S q) (S v : Phase) : Phase) = S (J q v : Phase)) {ε A : ℝ}
    {O : Set Phase} (h : ∀ (v : BareMap L') (J' : v.carrier → EndoField Phase Phase),
      (∀ p, IsWithin phase J₁ ε (v.toFun p) (J' p (v.toFun p)) (J₁ (v.toFun p))) →
        v.IsHolomorphic J' → area v phase ≤ s * A → ∀ p, v.toFun p ∈ O)
    (u : BareMap L) (J' : u.carrier → EndoField Phase Phase)
    (hw : ∀ p, IsWithin phase J ε (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p)))
    (hu : u.IsHolomorphic J') (hA : area u phase ≤ A) (p : u.carrier) : S (u.toFun p) ∈ O := by
  let v : BareMap L' :=
    { carrier := u.carrier
      toFun := S ∘ u.toFun
      continuous_toFun := S.continuous.comp u.continuous_toFun
      mapsTo_boundary := hL.comp u.mapsTo_boundary
      isBare := fun p => by
        obtain ⟨q, hq, hne⟩ := u.isBare p
        exact ⟨q, hq, fun h => hne (S.injective h)⟩ }
  let J'' (p : v.carrier) (x : Phase) : Phase →L[ℝ] Phase :=
    (S : Phase →L[ℝ] Phase).comp ((J' p (S.symm x) : Phase →L[ℝ] Phase).comp
      (S.symm : Phase →L[ℝ] Phase))
  have hJ'' (p : u.carrier) (w : Phase) :
      J'' p (S (u.toFun p)) (S w) = S (J' p (u.toFun p) w : Phase) := by
    change S ((J' p (S.symm (S (u.toFun p))) : Phase →L[ℝ] Phase) (S.symm (S w))) = _
    rw [S.symm_apply_apply, S.symm_apply_apply]
  refine h v J'' (fun p w => ?_) ⟨S.contDiff.contMDiff.comp hu.1, fun p => ?_⟩ ?_ p
  · exact le_of_image hs hS (hJ (u.toFun p)) (hJ'' p) (hw p) w
  · exact (mfderiv_image hu.1 p _).trans ((congrArg S (hu.2 p)).trans ((hJ'' p _).symm.trans
      (congrArg (J'' p (S (u.toFun p))) (mfderiv_image hu.1 p _).symm)))
  · have h1 : area v phase = s • area u phase := by
      refine Eq.trans (congrArg (integral (𝓡∂ 2) (BorderedRiemannSurface.orientation u.carrier))
        (funext fun p => ContinuousAlternatingMap.ext fun w => ?_))
          (integral_smul_top _ (by simp) s _)
      refine Eq.trans (congrArg phaseForm (funext fun i => ?_)) ((hS
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, Phase) u.toFun p (w 0)) (mfderiv (𝓡∂ 2) 𝓘(ℝ, Phase) u.toFun p
          (w 1))).trans (congrArg (fun a => s * phaseForm a) (funext fun i => ?_)))
      · fin_cases i <;> exact mfderiv_image hu.1 p _
      · fin_cases i <;> rfl
    rw [h1]
    exact mul_le_mul_of_nonneg_left hA hs.le

end Image

/-- **The path in the cotangent bundle of three-space.**  At its start the curves are in the flat
part; at its end they are near the knot, where the structure is the given one with scaled fibres;
and on the way they are confined. -/
theorem exists_phasePath : ∃ c > 0, ∀ {K : SpaceKnot} {b : ℝ → ℝ} {r κ h A R₀ : ℝ},
    (∀ t, ‖K 0 t‖ < r) → ContDiff ℝ ∞ b → b.Periodic (2 * Real.pi) → 0 < h → 0 < κ → A * κ ≤ c * h →
    (∀ q ∈ knotConormal K b, 4 * h ≤ ‖q.2‖) → ∀ {P : Phase → Phase →L[ℝ] Phase} {U : Set Phase},
    IsOpen U → (∀ t, (K 0 t, 0) ∈ U) → ContDiffOn ℝ ∞ P U → (∀ q ∈ U, (∀ v, P q (P q v) = -v) ∧
      (∀ v w, phaseForm ![P q v, P q w] = phaseForm ![v, w]) ∧
      ∀ v, v ≠ 0 → 0 < phaseForm ![v, P q v]) →
    ∃ (J : ℝ → EndoField Phase Phase) (s ε : ℝ) (K₀ K₁ V : Set Phase), 0 < s ∧ 0 < ε ∧
      (∀ t, IsSmoothFamily J t) ∧ (∀ t, phase.IsTamed (J t)) ∧
      (∃ f₀ : Phase → ℝ, ContDiff ℝ ∞ f₀ ∧ (∀ q, 0 < f₀ q) ∧ ∀ q, J 0 q = slopeStructure (f₀ q)) ∧
      (∀ q, h ≤ ‖q.2‖ → J 0 q = slopeStructure (κ * ‖q.2‖)) ∧
      IsOpen V ∧ (∀ q ∈ V, (q.1, s • q.2) ∈ U ∧ ∀ v : Phase, (J 1 q v : Phase) =
        ((P (q.1, s • q.2) (v.1, s • v.2)).1, s⁻¹ • (P (q.1, s • q.2) (v.1, s • v.2)).2)) ∧
      (∀ t, ∀ y : Space, ‖y‖ ≤ R₀ → (K 0 t, y) ∈ V) ∧ IsCompact K₀ ∧ IsCompact K₁ ∧ K₁ ⊆ V ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ∀ (u : BareMap ({q | q.2 = 0} ∪ knotConormal K b)) (J' : u.carrier → EndoField Phase Phase),
          (∀ p, IsWithin phase (J t) ε (u.toFun p) (J' p (u.toFun p)) (J t (u.toFun p))) →
          u.IsHolomorphic J' → area u phase ≤ A → ∀ p, u.toFun p ∈ K₀ ∧
            (t = 0 → ‖(u.toFun p).1‖ ≤ r + 1 / κ ∧ 2 * h < ‖(u.toFun p).2‖) ∧
            (t = 1 → u.toFun p ∈ K₁) := by
  obtain ⟨c₁, hc₁, hconf⟩ := exists_isCompact_phase
  obtain ⟨c₂, hc₂, hloc⟩ := exists_forall_lt_norm_snd
  refine ⟨min (c₁ / 4) c₂, lt_min (by positivity) hc₂,
    fun {K b r κ h A R₀} hK hb hb' hh hκ hA hKb P U hU hKU hP hP' => ?_⟩
  obtain ⟨J₁, f₁, V, hV, hKV, hVU, hJP, hJ₁, s₀, hs₀, hJ⟩ :=
    exists_isSlopeFamily hK hκ hh hU hKU hP hP'
  have hC₀ : IsCompact (range fun t => ((K 0 t, 0) : Phase)) :=
    Function.Periodic.compact_of_continuous (fun t => by rw [K.periodic]) (by positivity)
      ((K.contDiff 0).continuous.prodMk continuous_const)
  obtain ⟨δ, hδ, hδV⟩ := hC₀.exists_thickening_subset_open hV (range_subset_iff.2 hKV)
  -- a compact neighbourhood of the knot
  obtain ⟨C, hC, hKC, hCV⟩ := exists_compact_between hC₀ hV (range_subset_iff.2 hKV)
  obtain ⟨s₁, hs₁, ε₁, hε₁, hsmall⟩ := exists_forall_mem_of_small (fun t => (hK t).le) hb hb' hJ₁
    one_pos hκ isOpen_interior (range_subset_iff.1 hKC) A
  obtain ⟨s, hs⟩ : ∃ s, s = min (min s₀ s₁) (δ / (|R₀| + 1)) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ lt_min (lt_min hs₀ hs₁) (by positivity)
  obtain ⟨J, f, R, hJf, hf, hJf0, hJ0, hJ1⟩ :=
    hJ s ⟨hs0, hs ▸ (min_le_left _ _).trans (min_le_left _ _)⟩
  obtain ⟨K₀, hK₀, ε₀, hε₀, hconf⟩ := hconf (A := A) (fun t => (hK t).le) hb hb' hJf
    (by positivity) hκ (by
      have h1 := mul_le_mul_of_nonneg_right (hA.trans (mul_le_mul_of_nonneg_right
        (min_le_left _ _) hh.le)) hκ.le
      linarith)
  obtain ⟨ε₂, hε₂, hpos⟩ := exists_forall_pos_of_isWithin (σ := phase) (J := J 0) (by
    obtain ⟨O, hO, h1, -⟩ := hJf.isSmoothFamily 0
    exact h1 0 (mem_of_mem_nhds hO)) (hJf.isTamed 0) hK₀
  let S : Phase ≃L[ℝ] Phase := (ContinuousLinearEquiv.refl ℝ Space).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 s hs0.ne'))
  have hS : ∀ q, S q = (q.1, s • q.2) := fun q => rfl
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (min ε₀ ε₁) (min ε₂ (1 / 10)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ lt_min (lt_min hε₀ hε₁) (lt_min hε₂ (by norm_num))
  refine ⟨J, s, ε, K₀, S ⁻¹' C, S ⁻¹' V, hs0, hε0, hJf.isSmoothFamily, hJf.isTamed,
    ⟨f 0, hf, fun q => (by positivity : 0 < κ * h / 4).trans_le (hJf.le_apply 0 q), hJf0⟩, hJ0,
    hV.preimage S.continuous, fun q hq => ⟨hVU hq, fun v => ?_⟩, fun t y hy => hδV
      (mem_thickening_iff.2 ⟨_, mem_range_self t, ?_⟩), hK₀,
    S.toHomeomorph.isCompact_preimage.2 hC, preimage_mono hCV, fun t ht u J' hw hu huA p => ?_⟩
  · have h1 : (P (q.1, s • q.2) (v.1, s • v.2) : Phase) =
        ((J 1 q v : Phase).1, s • (J 1 q v : Phase).2) :=
      (congrArg (fun A : Phase →L[ℝ] Phase => A (v.1, s • v.2)) (hJP _ hq)).symm.trans (hJ1 q v)
    rw [h1, inv_smul_smul₀ hs0.ne']
    rfl
  · have h1 : s * (|R₀| + 1) ≤ δ := (le_div_iff₀ (by positivity)).1 (hs ▸ min_le_right _ _)
    have h2 : s * ‖y‖ ≤ s * |R₀| := by gcongr; exact hy.trans (le_abs_self _)
    rw [hS, dist_prod_same_left, dist_zero_right, norm_smul, Real.norm_of_nonneg hs0.le]
    linarith
  have hpK := hconf t ht u J' (fun p => isWithin_mono (hJf.isTamed t) hε0.le (hε ▸
    (min_le_left _ _).trans (min_le_left _ _)) (hw p)) hu huA
  refine ⟨hpK p, ?_, ?_⟩
  · rintro rfl
    refine (hloc (fun t => (hK t).le) hh hκ (hA.trans (mul_le_mul_of_nonneg_right
        (min_le_right _ _) hh.le)) hKb hJ0 u J' (fun p => hpos _ (hpK p) _ (isWithin_mono
          (hJf.isTamed 0) hε0.le (hε ▸ (min_le_right _ _).trans (min_le_left _ _)) (hw p)))
          (fun p => isWithin_mono (hJf.isTamed 0) hε0.le (hε ▸ (min_le_right _ _).trans
            (min_le_right _ _)) (hw p)) hu huA p)
  · rintro rfl
    have h1 : S (u.toFun p) ∈ interior C := mem_of_image hs0 (fun v w => ?_) (fun q hq => ?_) hJ1
      (hsmall s ⟨hs0, hs ▸ (min_le_left _ _).trans (min_le_right _ _)⟩) u J'
      (fun p => isWithin_mono (hJf.isTamed 1) hε0.le
        (hε ▸ (min_le_left _ _).trans (min_le_right _ _)) (hw p)) hu huA p
    · exact mem_preimage.2 (interior_subset h1)
    · simp only [phaseForm_apply, liouvillePairing, hS, real_inner_smul_left, mul_sub]
    · rcases hq with hq | ⟨t, hqt, hq⟩
      · exact Or.inl ((congrArg (s • ·) hq).trans (smul_zero s))
      · exact Or.inr ⟨t, hqt, (real_inner_smul_left _ _ _).trans (congrArg (s * ·) hq)⟩

end BareCurves
