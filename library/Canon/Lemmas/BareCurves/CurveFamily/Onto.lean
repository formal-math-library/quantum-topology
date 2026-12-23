/-
The linearised Cauchy-Riemann equations are onto near a given solution.
-/
import Canon.Lemmas.BareCurves.CurveFamily.Solutions
import Canon.Lemmas.BareCurves.CurveFamily.Weights

/-!
# Linearised Cauchy-Riemann equations near a solution

If the linearised equation is onto at one solution, it is onto at all solutions near it. Otherwise
there are solutions that tend to the given one, with forms that are not in the range. Small
multiples of these forms are added to the equation as further parameters. The smooth family of all
solutions then contains the given ones, and its derivatives in these parameters show that the forms
are in the range.

## Main result

* `BareCurves.exists_forall_hasVariation`: the linearised equation is onto at all solutions near
  zero.
-/

open Filter Metric Set SkeinCount Topology
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves

variable {P T S : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup T]
  [NormedSpace ℝ T] {n m d : ℕ} {ρ : ℝ}
  {j : P × (Fin m → ℝ) → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {J : P × (Fin m → ℝ) → S × (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
  {F : T → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)}

variable (P T m) in
/-- The parameters without those of the forms. -/
private def base : (P × T) × (Fin m → ℝ) →L[ℝ] P × (Fin m → ℝ) :=
  (.fst ℝ P T ∘L .fst ℝ _ _).prod (.snd ℝ _ _)

/-- The parameters are not larger without those of the forms. -/
private theorem base_mem_ball {x : (P × T) × (Fin m → ℝ)} (hx : x ∈ ball 0 ρ) :
    base P T m x ∈ ball 0 ρ := by
  rw [mem_ball_zero_iff] at hx ⊢
  exact max_lt ((norm_fst_le x.1).trans_lt ((norm_fst_le x).trans_lt hx))
    ((norm_snd_le x).trans_lt hx)

variable (j J F) in
/-- The antilinear part of the forms `F`. -/
private def antiForm (x : (P × T) × (Fin m → ℝ)) (p : S) (z : Fin n → ℂ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) :=
  (1 / 2 : ℝ) • (F x.1.2 p + J (base P T m x) (p, z) ∘L F x.1.2 p ∘L j (base P T m x) p)

/-- At the parameter zero there are no forms. -/
private theorem antiForm_zero (hF : F 0 = 0) (e : P) (y : Fin m → ℝ) (p : S) (z : Fin n → ℂ)
    (v : EuclideanSpace ℝ (Fin 2)) : antiForm j J F ((e, 0), y) p z v = 0 := by
  simp [antiForm, hF]

variable [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S]
  {b : P × (Fin m → ℝ) → TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) → (Fin n → ℂ)}

/-- The antilinear part of the forms is antilinear. -/
private theorem antiForm_surface (h : IsCurveFamily ρ j J b) {x : (P × T) × (Fin m → ℝ)}
    (hx : x ∈ ball 0 ρ) (p : S) {z : Fin n → ℂ} (hz : z ∈ ball 0 ρ) (v : EuclideanSpace ℝ (Fin 2)) :
    antiForm j J F x p z (j (base P T m x) p v) =
      -J (base P T m x) (p, z) (antiForm j J F x p z v) := by
  have h1 := h.surface_surface _ (base_mem_ball hx) p v
  have h2 := h.structure_structure _ (base_mem_ball hx) p z hz
  simp only [antiForm, smul_apply, add_apply, ContinuousLinearMap.comp_apply, h1, map_smul, map_add,
    map_neg, h2, ← smul_neg, neg_add, neg_neg]
  rw [add_comm]

/-- The equations with forms on the right side. -/
private theorem isCurveFamily_sub (h : IsCurveFamily ρ j J b)
    (hF : ContMDiff (𝓘(ℝ, T).prod (𝓡∂ 2).tangent) 𝓘(ℝ, Fin n → ℂ) ∞
      fun x : T × TangentBundle (𝓡∂ 2) S => F x.1 x.2.1 x.2.2) (hF0 : F 0 = 0) :
    IsCurveFamily ρ (fun x => j (base P T m x)) (fun x => J (base P T m x))
      fun x w => b (base P T m x) w - antiForm j J F x w.1.1 w.2 w.1.2 where
  pos := h.pos
  contMDiffOn_surface := h.contMDiffOn_surface.comp
    (((base P T m).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      fun x hx => ⟨base_mem_ball hx.1, hx.2⟩
  contMDiffOn_structure := h.contMDiffOn_structure.comp
    (((base P T m).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      fun x hx => ⟨base_mem_ball hx.1, hx.2⟩
  contMDiffOn_inhomogeneous := by
    let K := 𝓘(ℝ, (P × T) × (Fin m → ℝ)).prod ((𝓡∂ 2).tangent.prod 𝓘(ℝ, Fin n → ℂ))
    let R : Set (((P × T) × (Fin m → ℝ)) × TangentBundle (𝓡∂ 2) S × (Fin n → ℂ)) :=
      ball 0 ρ ×ˢ univ ×ˢ ball 0 ρ
    have e1 : ContMDiffOn K 𝓘(ℝ, P × (Fin m → ℝ)) ∞ (fun x => base P T m x.1) R :=
      ((base P T m).contMDiff.comp contMDiff_fst).contMDiffOn
    have e2 : ContMDiffOn K 𝓘(ℝ, T) ∞ (fun x => x.1.1.2) R :=
      (contDiff_fst.snd.contMDiff.comp contMDiff_fst).contMDiffOn
    have e3 : ContMDiffOn K (𝓡∂ 2).tangent ∞ (fun x => x.2.1) R :=
      (contMDiff_fst.comp contMDiff_snd).contMDiffOn
    have e4 : ContMDiffOn K 𝓘(ℝ, Fin n → ℂ) ∞ (fun x => x.2.2) R :=
      (contMDiff_snd.comp contMDiff_snd).contMDiffOn
    have h1 := h.contMDiffOn_inhomogeneous.comp (e1.prodMk (e3.prodMk e4))
      fun x hx => ⟨base_mem_ball hx.1, hx.2⟩
    have h2 := h.contMDiffOn_surface.comp (e1.prodMk e3) fun x hx => ⟨base_mem_ball hx.1, hx.2.1⟩
    have h3 := h.contMDiffOn_structure.comp
      (e1.prodMk ((contMDiff_tangentProj.comp_contMDiffOn e3).prodMk e4))
        fun x hx => ⟨base_mem_ball hx.1, mem_univ _, hx.2.2⟩
    exact h1.sub ((contDiff_const_smul (1 / 2 : ℝ)).contMDiff.comp_contMDiffOn
      ((hF.comp_contMDiffOn (e2.prodMk e3)).add (h3.clm_apply
        (hF.comp_contMDiffOn (e2.prodMk h2)))))
  surface_surface q hq := h.surface_surface _ (base_mem_ball hq)
  structure_structure q hq := h.structure_structure _ (base_mem_ball hq)
  inhomogeneous_surface q hq p z hz := by
    obtain ⟨h1, h2⟩ := h.inhomogeneous_surface _ (base_mem_ball hq) p z hz
    refine ⟨⟨fun v v' => ?_, fun c v => ?_⟩, fun v => ?_⟩
    · exact (congrArg₂ (· - ·) (h1.map_add v v') (map_add _ v v')).trans (add_sub_add_comm _ _ _ _)
    · exact (congrArg₂ (· - ·) (h1.map_smul c v) (map_smul _ c v)).trans (smul_sub _ _ _).symm
    · refine (congrArg₂ (· - ·) (h2 v) (antiForm_surface h hq p hz v)).trans ?_
      rw [map_sub, neg_sub, sub_neg_eq_add, neg_add_eq_sub]
  zero p := ⟨(h.zero p).1, (h.zero p).2.1, fun v =>
    (congrArg₂ (· - ·) ((h.zero p).2.2 v) (antiForm_zero hF0 0 0 p 0 v)).trans (sub_zero 0)⟩

/-- The forms do not change the linearised equation. -/
private theorem linearTerm_sub (h : IsCurveFamily ρ j J b)
    (hF : ContMDiff (𝓘(ℝ, T).prod (𝓡∂ 2).tangent) 𝓘(ℝ, Fin n → ℂ) ∞
      fun x : T × TangentBundle (𝓡∂ 2) S => F x.1 x.2.1 x.2.2) (hF0 : F 0 = 0) (y : Fin m → ℝ)
    (z : S → Fin n → ℂ) (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
    linearTerm (fun x w => b (base P T m x) w - antiForm j J F x w.1.1 w.2 w.1.2) (0, y) z p v =
      linearTerm b (0, y) z p v := by
  let ι : (P × (Fin m → ℝ)) × (Fin n → ℂ) →L[ℝ] ((P × T) × (Fin m → ℝ)) × (Fin n → ℂ) :=
    (((ContinuousLinearMap.inl ℝ P T).prodMap (.id ℝ _)).prodMap (.id ℝ _))
  have h1 := (differentiableAt_inhomogeneous (isCurveFamily_sub h hF hF0) ⟨p, v⟩).hasFDerivAt
  rw [← map_zero ι] at h1
  have h2 := (h1.comp 0 ι.hasFDerivAt).congr_of_eventuallyEq
    (f₁ := fun x : (P × (Fin m → ℝ)) × (Fin n → ℂ) => b x.1 (⟨p, v⟩, x.2))
    (.of_forall fun x => ?_)
  · have h3 := congrArg (fun L : _ →L[ℝ] (Fin n → ℂ) => L ((0, y), z p)) h2.fderiv
    exact congrArg (dbar z p v + ·) h3.symm
  · exact ((congrArg (b x.1 (⟨p, v⟩, x.2) - ·) (antiForm_zero hF0 _ _ _ _ _)).trans
      (sub_zero _)).symm

/-- A form that is added to the equation is a variation of each solution. -/
private theorem exists_hasVariation (h : IsCurveFamily ρ j J b) {r : ℝ}
    {y : (P × T) × (Fin d → ℝ) → Fin m → ℝ} {z : (P × T) × (Fin d → ℝ) → S → Fin n → ℂ}
    (hy : ContDiffOn ℝ ∞ y (ball 0 r))
    (hz : ContMDiffOn (𝓘(ℝ, (P × T) × (Fin d → ℝ)).prod (𝓡∂ 2)) 𝓘(ℝ, Fin n → ℂ) ∞
      (fun x : ((P × T) × (Fin d → ℝ)) × S => z x.1 x.2) (ball 0 r ×ˢ univ))
    (hyz : ∀ x ∈ ball (0 : (P × T) × (Fin d → ℝ)) r, z x ∈ realFunctions S n ∧
      ∀ p v, familyTerm (j (x.1.1, y x)) (J (x.1.1, y x)) (fun w => b (x.1.1, y x) w -
        antiForm j J F (x.1, y x) w.1.1 w.2 w.1.2) (z x) p v = 0) {e : P} {c : Fin d → ℝ}
    (hx : ((e, (0 : T)), c) ∈ ball 0 r) (hyρ : (e, y ((e, 0), c)) ∈ ball 0 ρ)
    (hzρ : ∀ p, z ((e, 0), c) p ∈ ball 0 ρ) {t : T} {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ]
      (Fin n → ℂ)} (hF : ∀ (s : ℝ) p, F (s • t) p = s • f p) (hf : ∀ p v,
        f p (j (e, y ((e, 0), c)) p v) = -J (e, y ((e, 0), c)) (p, z ((e, 0), c) p) (f p v)) :
    ∃ η, ∃ ζ ∈ realFunctions S n,
      HasVariation j J b (e, y ((e, 0), c)) (z ((e, 0), c)) (0, η) ζ fun p => f p := by
  set x : (P × T) × (Fin d → ℝ) := ((e, 0), c)
  have hr := isOpen_ball.mem_nhds hx
  have hy' := (hy.contDiffAt hr).differentiableAt (by simp)
  have hz' (p : S) := hz.contMDiffAt (x := (x, p)) ((isOpen_ball.prod isOpen_univ).mem_nhds
    ⟨hx, mem_univ _⟩)
  let Y (x : (P × T) × (Fin d → ℝ)) : P × (Fin m → ℝ) := (x.1.1, y x)
  have hY : HasFDerivAt Y _ x := (ContinuousLinearMap.fst ℝ P T ∘L .fst ℝ _ _).hasFDerivAt.prodMk
    hy'.hasFDerivAt
  have h1 := hasVariation_fderiv h (y := Y) (x := x) (c := ((0, t), 0)) hY.differentiableAt hz' hyρ
    hzρ (f := fun p => f p) fun p v => ?_
  · rw [hY.fderiv] at h1
    exact ⟨_, _, fderiv_mem_realFunctions hz' (mem_of_superset hr fun x hx => (hyz x hx).1) _, h1⟩
  · let X (s : ℝ) : (P × T) × (Fin d → ℝ) := x + s • ((0, t), 0)
    have hX : Continuous X := by fun_prop
    have hX0 : X 0 = x := by simp [X]
    have hYX : ContinuousAt (fun s => Y (X s)) 0 := hY.continuousAt.comp_of_eq hX.continuousAt hX0
    have hzX : ContinuousAt (fun s => z (X s) p) 0 := ContinuousAt.comp_of_eq
      (g := fun q : ((P × T) × (Fin d → ℝ)) × S => z q.1 q.2) (hz' p).continuousAt
        (hX.continuousAt.prodMk continuousAt_const) (by rw [hX0])
    have hj : ContinuousAt (fun s => j (Y (X s)) p v) 0 := ContinuousAt.comp_of_eq
      (g := fun q => j q p v) (differentiableAt_surface h hyρ p v).continuousAt hYX (by rw [hX0])
    have hJ : ContinuousAt (fun s => J (Y (X s)) (p, z (X s) p)) 0 := by
      have h2 : ContinuousAt (fun x : (P × (Fin m → ℝ)) × S × (Fin n → ℂ) => J x.1 x.2)
          (Y x, p, z x p) := h.contMDiffOn_structure.continuousOn.continuousAt
        ((isOpen_ball.prod (isOpen_univ.prod isOpen_ball)).mem_nhds ⟨hyρ, mem_univ p, hzρ p⟩)
      exact ContinuousAt.comp_of_eq (f := fun s => (Y (X s), p, z (X s) p)) h2
        (hYX.prodMk (continuousAt_const.prodMk hzX)) (by rw [hX0])
    let a (s : ℝ) : Fin n → ℂ := (1 / 2 : ℝ) •
      (f p v + J (Y (X s)) (p, z (X s) p) (f p (j (Y (X s)) p v)))
    have ha : ContinuousAt a 0 := ((continuousAt_const (y := f p v)).add (hJ.clm_apply
      ((f p).continuous.continuousAt.comp hj))).const_smul (1 / 2 : ℝ)
    have ha0 : a 0 = f p v := by
      have h2 : J (Y x) (p, z x p) (f p (j (Y x) p v)) = f p v := by
        rw [hf, map_neg, h.structure_structure _ hyρ p _ (hzρ p), neg_neg]
      simp only [a, hX0, h2]
      rw [← two_smul ℝ, smul_smul]
      norm_num
    have h2 := hasDerivAt_smul_zero ha
    rw [ha0] at h2
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hX.continuousAt.eventually (hX0.symm ▸ hr)] with s hs
    have h3 : F (X s).1.2 p = s • f p := by
      rw [← hF]
      exact congrArg (F · p) (zero_add _)
    refine (sub_eq_zero.1 ((add_sub_assoc _ _ _).trans ((hyz _ hs).2 p v))).trans ?_
    simp only [antiForm, h3, a, smul_apply, add_apply, ContinuousLinearMap.comp_apply, map_smul,
      ← smul_add]
    exact smul_comm _ _ _

/-- **The linearised equations are onto** at all solutions near zero, if this is so at zero. -/
theorem exists_forall_hasVariation [CompactSpace S] [CompleteSpace P] (h : IsCurveFamily ρ j J b)
    (hs : ∀ f ∈ antilinearForms S n, ∃ (y : Fin m → ℝ), ∃ z ∈ realFunctions S n, ∀ p v,
      linearTerm b (0, y) z p v = f p v)
    (y₀ : Fin d → Fin m → ℝ) (z₀ : Fin d → S → Fin n → ℂ) (hz₀ : ∀ i, z₀ i ∈ realFunctions S n)
    (hker : ∀ (y : Fin m → ℝ), ∀ z ∈ realFunctions S n, (∀ p v, linearTerm b (0, y) z p v = 0) ↔
      ∃! c : Fin d → ℝ, y = ∑ i, c i • y₀ i ∧ z = ∑ i, c i • z₀ i) :
    ∃ ε > 0, ∀ e y, ∀ z ∈ realFunctions S n, ‖e‖ < ε → ‖y‖ < ε → (∀ p, ‖z p‖ < ε) →
      (∀ p v, familyTerm (j (e, y)) (J (e, y)) (b (e, y)) z p v = 0) →
        ∀ f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ),
          ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, Fin n → ℂ) ∞
            (fun v : TangentBundle (𝓡∂ 2) S => f v.1 v.2) →
          (∀ p v, f p (j (e, y) p v) = -J (e, y) (p, z p) (f p v)) →
            ∃ η, ∃ ζ ∈ realFunctions S n, HasVariation j J b (e, y) z (0, η) ζ fun p => f p := by
  by_contra! H
  choose e y z hz he hy hzn h0 f hf hfj hη using
    fun k : ℕ => H (1 / (k + 1)) Nat.one_div_pos_of_nat
  obtain ⟨w, F, hw, hF, hFw⟩ := exists_weights f hf
  have hF0 : F 0 = 0 := funext fun p => by
    have h1 := hFw 0 0 p
    rw [zero_smul, zero_mul] at h1
    exact h1.trans (zero_smul ℝ (f 0 p))
  have hlin := linearTerm_sub h hF hF0
  obtain ⟨r, -, y', z', hy', hz', -, -, -, hsol, ε, hε, hu⟩ := exists_solutions
    (isCurveFamily_sub h hF hF0) (by simpa only [hlin] using hs) y₀ z₀ hz₀
      (by simpa only [hlin] using hker)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min hε h.pos)
  obtain ⟨hkε, hkρ⟩ := lt_min_iff.1 hk
  obtain ⟨c, ⟨hc, hcy, hcz⟩, -⟩ := hu (e k, 0) (y k) (z k) (hz k) (by simpa using (he k).trans hkε)
    ((hy k).trans hkε) (fun p => (hzn k p).trans hkε) fun p v =>
      (add_sub_assoc _ _ _).symm.trans
        ((congrArg₂ (· - ·) (h0 k p v) (antiForm_zero hF0 _ _ _ _ _)).trans (sub_zero 0))
  obtain ⟨η, ζ, hζ, h1⟩ := exists_hasVariation (t := lp.single 2 k (1 : ℝ))
    (f := fun p => w k • f k p) h hy' hz' hsol hc
    (hcy ▸ mem_ball_zero_iff.2 (max_lt ((he k).trans hkρ) ((hy k).trans hkρ)))
    (fun p => hcz ▸ mem_ball_zero_iff.2 ((hzn k p).trans hkρ))
    (fun s p => (hFw k s p).trans (mul_smul _ _ _)) fun p v => by
      rw [hcy, hcz, smul_apply, hfj, smul_apply, map_smul, smul_neg]
  rw [hcy, hcz] at h1
  refine hη k ((w k)⁻¹ • η) ((w k)⁻¹ • ζ) ((realFunctions S n).smul_mem _ hζ) ?_
  have h2 : (w k)⁻¹ • (fun p => ⇑(w k • f k p)) = fun p => ⇑(f k p) :=
    funext₂ fun p v => inv_smul_smul₀ (hw k).ne' (f k p v)
  have h3 := h1.smul (w k)⁻¹
  rwa [h2, Prod.smul_mk, smul_zero] at h3

end BareCurves
