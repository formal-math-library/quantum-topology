/-
Motions inside a disc one after another, and descending arcs moved to general position.
-/
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.FinalArcs
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.GenericSlots
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.RadialExists
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.RestingMotion
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Resting motions to general position

Two motions inside a disc compose to one.  A link that is in general position off a disc, over
which it is descending arcs, moves inside the disc to one in general position that still descends
there: its radial picture with distinct slots.  A curve is changed inside a window to a smooth one
in an open set, if its points at the ends are joined in it.

## Main results

* `Canon.exists_contDiff_detour`;
* `Canon.Link.IsRestingMotion.exists_trans`;
* `Canon.Link.DescendingArcs.exists_genericMotion`.
-/

noncomputable section

open Set Filter Real Topology
open scoped ContDiff

namespace Canon

/-- **A smooth detour in an open set** between two parameters whose points are joined there. -/
theorem exists_contDiff_detour {p : ℝ → ℝ × ℝ} (hp : ContDiff ℝ ∞ p) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {a₀ a₁ b₁ b₂ : ℝ} (h₀ : a₀ < a₁) (h₁ : a₁ < b₁) (h₂ : b₁ < b₂)
    (ha : ∀ s ∈ Icc a₀ a₁, p s ∈ U) (hb : ∀ s ∈ Icc b₁ b₂, p s ∈ U)
    (hj : JoinedIn U (p a₁) (p b₁)) :
    ∃ g : ℝ → ℝ × ℝ, ContDiff ℝ ∞ g ∧ (∀ s, s ≤ a₀ ∨ b₂ ≤ s → g s = p s) ∧
      ∀ s ∈ Icc a₀ b₂, g s ∈ U := by
  set γ := hj.somePath with hγ
  set f : ℝ → ℝ × ℝ := fun s =>
    if s ≤ a₁ then p s else if s ≤ b₁ then γ.extend ((s - a₁) / (b₁ - a₁)) else p s with hf
  have hfc : Continuous f := by
    refine Continuous.if_le hp.continuous (Continuous.if_le (γ.continuous_extend.comp (by fun_prop))
      hp.continuous continuous_id continuous_const fun s hs => ?_) continuous_id continuous_const
      fun s hs => ?_
    · rw [hs, div_self (sub_ne_zero.2 h₁.ne'), Path.extend_one]
    · rw [hs, if_pos h₁.le, sub_self, zero_div, Path.extend_zero]
  have hfU : f '' Icc a₀ b₂ ⊆ U := by
    rintro _ ⟨s, hs, rfl⟩
    simp only [hf]
    split_ifs with e e'
    · exact ha s ⟨hs.1, e⟩
    · rw [Path.extend_apply _ ⟨div_nonneg (by linarith [not_le.1 e]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩]
      exact hj.somePath_mem _
    · exact hb s ⟨(not_le.1 e').le, hs.2⟩
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_Icc.image hfc).exists_thickening_subset_open hU hfU
  have hfp : ∀ s ∈ Iio a₁ ∪ Ioi b₁, f s = p s := fun s hs => by
    simp only [hf]
    rcases hs with hs | hs
    · rw [if_pos (le_of_lt hs)]
    · rw [if_neg (not_le.2 (h₁.trans hs)), if_neg (not_le.2 hs)]
  obtain ⟨g, hg, hgf, hgeq, -⟩ := hfc.exists_contDiff_approx_and_eqOn ⊤
    (ε := fun _ => δ) continuous_const (fun _ => hδ) (S := Iic a₀ ∪ Ici b₂)
    (U := Iio a₁ ∪ Ioi b₁) (isClosed_Iic.union isClosed_Ici)
    ((isOpen_Iio.union isOpen_Ioi).mem_nhdsSet.2
      (union_subset_union (Iic_subset_Iio.2 h₀) (Ici_subset_Ioi.2 h₂)))
    (hp.contDiffOn.congr hfp)
  exact ⟨g, hg, fun s hs => (hgeq hs).trans (hfp s (hs.imp (fun h => h.trans_lt h₀) h₂.trans_le)),
    fun s hs => hthick (Metric.mem_thickening_iff.2 ⟨f s, mem_image_of_mem f hs, hgf s⟩)⟩

namespace Link

variable {L : Link} {c : ℝ × ℝ} {r r₁ r₂ : ℝ} {m : ℕ}

/-- A motion inside a disc moves inside every larger one. -/
theorem IsRestingMotion.mono {F : CurveFamily} {e : Fin L.numComponents ≃ Fin F.numComponents}
    (h : L.IsRestingMotion c r₁ F e) (hr : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    L.IsRestingMotion c r₂ F e := by
  have hsub : openRoundDisc c r₁ ⊆ openRoundDisc c r₂ := fun x hx =>
    lt_of_lt_of_le (show _ < r₁ ^ 2 from hx) (pow_le_pow_left₀ hr hle 2)
  refine ⟨h.start, fun τ i s hs => h.outside τ i s fun hm => hs (hsub hm), fun τ i s hs => ?_⟩
  by_cases hm : L.shadow i s ∈ openRoundDisc c r₁
  · exact hsub (h.inside τ i s hm)
  · rwa [(h.outside τ i s hm).1]

/-- **Two motions inside a disc compose**, ending where the second ends. -/
theorem IsRestingMotion.exists_trans {F₁ : CurveFamily}
    {e₁ : Fin L.numComponents ≃ Fin F₁.numComponents} (h₁ : L.IsRestingMotion c r₂ F₁ e₁)
    {F₂ : CurveFamily}
    {e₂ : Fin (F₁.link (τ := 1) ⟨zero_le_one, le_rfl⟩).numComponents ≃ Fin F₂.numComponents}
    (h₂ : (F₁.link (τ := 1) ⟨zero_le_one, le_rfl⟩).IsRestingMotion c r₂ F₂ e₂) :
    ∃ (F : CurveFamily) (e : Fin L.numComponents ≃ Fin F.numComponents),
      L.IsRestingMotion c r₂ F e ∧
      F.link (τ := 1) ⟨zero_le_one, le_rfl⟩ = F₂.link (τ := 1) ⟨zero_le_one, le_rfl⟩ := by
  set σ : ℝ → ℝ := fun τ => smoothTransition (3 * τ) with hσdef
  set ρ : ℝ → ℝ := fun τ => smoothTransition (3 * τ - 2) with hρdef
  have hσ : ContDiff ℝ ∞ σ := smoothTransition.contDiff.comp (by fun_prop)
  have hρ : ContDiff ℝ ∞ ρ := smoothTransition.contDiff.comp (by fun_prop)
  have hσm : ∀ τ, σ τ ∈ Icc (0 : ℝ) 1 := fun τ =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hρm : ∀ τ, ρ τ ∈ Icc (0 : ℝ) 1 := fun τ =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  let ι : Fin F₂.numComponents → Fin F₁.numComponents := fun i => e₂.symm i
  have hmid : ∀ i s, F₂.plane i (0, s) = F₁.plane (ι i) (1, s) ∧
      F₂.height i (0, s) = F₁.height (ι i) (1, s) := fun i s => by
    have h := h₂.start (e₂.symm i) s
    rw [e₂.apply_symm_apply] at h
    exact ⟨h.1.trans (congrFun (CurveFamily.link_shadow _ _) s),
      h.2.trans (CurveFamily.link_height _ _ s)⟩
  set P : Fin F₂.numComponents → ℝ × ℝ → ℝ × ℝ := fun i z =>
    F₁.plane (ι i) (σ z.1, z.2) + (F₂.plane i (ρ z.1, z.2) - F₁.plane (ι i) (1, z.2))
    with hP
  set Z : Fin F₂.numComponents → ℝ × ℝ → ℝ := fun i z =>
    F₁.height (ι i) (σ z.1, z.2) +
      (F₂.height i (ρ z.1, z.2) - F₁.height (ι i) (1, z.2)) with hZ
  have early : ∀ τ, τ ≤ 2 / 3 → ∀ i,
      (fun s => P i (τ, s)) = (fun s => F₁.plane (ι i) (σ τ, s)) ∧
        (fun s => Z i (τ, s)) = fun s => F₁.height (ι i) (σ τ, s) := fun τ hτ i => by
    have h0 : ρ τ = 0 := smoothTransition.zero_of_nonpos (by linarith)
    constructor <;> funext s
    · simp [hP, h0, (hmid i s).1]
    · simp [hZ, h0, (hmid i s).2]
  have late : ∀ τ, 1 / 3 ≤ τ → ∀ i,
      (fun s => P i (τ, s)) = (fun s => F₂.plane i (ρ τ, s)) ∧
        (fun s => Z i (τ, s)) = fun s => F₂.height i (ρ τ, s) := fun τ hτ i => by
    have h1 : σ τ = 1 := smoothTransition.one_of_one_le (by linarith)
    constructor <;> funext s <;> simp [hP, hZ, h1]
  have hPs : ∀ i, ContDiff ℝ ∞ (P i) := fun i =>
    ((F₁.contDiff_plane _).comp ((hσ.comp contDiff_fst).prodMk contDiff_snd)).add
      (((F₂.contDiff_plane i).comp ((hρ.comp contDiff_fst).prodMk contDiff_snd)).sub
        ((F₁.contDiff_plane _).comp (contDiff_const.prodMk contDiff_snd)))
  have hZs : ∀ i, ContDiff ℝ ∞ (Z i) := fun i =>
    ((F₁.contDiff_height _).comp ((hσ.comp contDiff_fst).prodMk contDiff_snd)).add
      (((F₂.contDiff_height i).comp ((hρ.comp contDiff_fst).prodMk contDiff_snd)).sub
        ((F₁.contDiff_height _).comp (contDiff_const.prodMk contDiff_snd)))
  let F : CurveFamily :=
    { numComponents := F₂.numComponents
      plane := P
      height := Z
      contDiff_plane := hPs
      contDiff_height := hZs
      periodic_plane := fun i τ s => by simp [hP, F₁.periodic_plane, F₂.periodic_plane]
      periodic_height := fun i τ s => by simp [hZ, F₁.periodic_height, F₂.periodic_height]
      injective := fun τ _ i j s t hp hz => by
        rcases le_total τ (1 / 2) with hτ | hτ
        · have ei := early τ (by linarith) i
          have ej := early τ (by linarith) j
          obtain ⟨hij, hk⟩ := F₁.injective _ (hσm τ) _ _ s t
            ((congrFun ei.1 s).symm.trans (hp.trans (congrFun ej.1 t)))
            ((congrFun ei.2 s).symm.trans (hz.trans (congrFun ej.2 t)))
          exact ⟨e₂.symm.injective hij, hk⟩
        · have ei := late τ (by linarith) i
          have ej := late τ (by linarith) j
          exact F₂.injective _ (hρm τ) _ _ s t
            ((congrFun ei.1 s).symm.trans (hp.trans (congrFun ej.1 t)))
            ((congrFun ei.2 s).symm.trans (hz.trans (congrFun ej.2 t)))
      immersed := fun τ _ i t => by
        rw [← (hasDerivAt_param ((hPs i).differentiable (by simp) (τ, t))).deriv,
          ← (hasDerivAt_param ((hZs i).differentiable (by simp) (τ, t))).deriv]
        rcases le_total τ (1 / 2) with hτ | hτ
        · rw [(early τ (by linarith) i).1, (early τ (by linarith) i).2,
            (hasDerivAt_param ((F₁.contDiff_plane _).differentiable (by simp) (σ τ, t))).deriv,
            (hasDerivAt_param ((F₁.contDiff_height _).differentiable (by simp) (σ τ, t))).deriv]
          exact F₁.immersed _ (hσm τ) _ t
        · rw [(late τ (by linarith) i).1, (late τ (by linarith) i).2,
            (hasDerivAt_param ((F₂.contDiff_plane _).differentiable (by simp) (ρ τ, t))).deriv,
            (hasDerivAt_param ((F₂.contDiff_height _).differentiable (by simp) (ρ τ, t))).deriv]
          exact F₂.immersed _ (hρm τ) _ t }
  have hs₂ : ∀ i, ι (e₁.trans e₂ i) = e₁ i := fun i => e₂.symm_apply_apply (e₁ i)
  refine ⟨F, e₁.trans e₂, ⟨fun i s => ?_, fun τ i s hs => ?_, fun τ i s hs => ?_⟩, ?_⟩
  · have hp := congrFun (early 0 (by norm_num) (e₁.trans e₂ i)).1 s
    have hz := congrFun (early 0 (by norm_num) (e₁.trans e₂ i)).2 s
    simp only [hs₂, hσdef, mul_zero, smoothTransition.zero] at hp hz
    exact ⟨hp.trans (h₁.start i s).1, hz.trans (h₁.start i s).2⟩
  · obtain ⟨hp₁, hz₁⟩ := h₁.outside (σ τ) i s hs
    have hls : (F₁.link (τ := 1) ⟨zero_le_one, le_rfl⟩).shadow (e₁ i) s = L.shadow i s :=
      (congrFun (CurveFamily.link_shadow _ (e₁ i)) s).trans (h₁.outside 1 i s hs).1
    obtain ⟨hp₂, hz₂⟩ := h₂.outside (ρ τ) (e₁ i) s fun hm =>
      hs (Eq.subst (motive := fun x => x ∈ openRoundDisc c r₂) hls hm)
    have hp₂' : F₂.plane (e₁.trans e₂ i) (ρ τ, s) = F₁.plane (e₁ i) (1, s) :=
      hp₂.trans (congrFun (CurveFamily.link_shadow _ (e₁ i)) s)
    have hz₂' : F₂.height (e₁.trans e₂ i) (ρ τ, s) = F₁.height (e₁ i) (1, s) :=
      hz₂.trans (CurveFamily.link_height _ (e₁ i) s)
    constructor
    · show P (e₁.trans e₂ i) (τ, s) = _
      simp only [hP, hs₂]
      rw [hp₁, hp₂', sub_self, add_zero]
    · show Z (e₁.trans e₂ i) (τ, s) = _
      simp only [hZ, hs₂]
      rw [hz₁, hz₂', sub_self, add_zero]
  · show P (e₁.trans e₂ i) (τ, s) ∈ _
    rcases le_total τ (1 / 2) with hτ | hτ
    · rw [congrFun (early τ (by linarith) _).1 s, hs₂]
      exact h₁.inside _ i s hs
    · rw [congrFun (late τ (by linarith) _).1 s]
      exact h₂.inside _ (e₁ i) s
        ((congrFun (CurveFamily.link_shadow _ (e₁ i)) s).symm ▸ h₁.inside 1 i s hs)
  · have hcurve : (F.link (τ := 1) ⟨zero_le_one, le_rfl⟩).curve =
        (F₂.link (τ := 1) ⟨zero_le_one, le_rfl⟩).curve := funext fun i => funext fun s => by
      have hp := congrFun (late 1 (by norm_num) i).1 s
      have hz := congrFun (late 1 (by norm_num) i).2 s
      have h1 : ρ 1 = 1 := smoothTransition.one_of_one_le (by norm_num)
      simp only [h1] at hp hz
      ext l
      fin_cases l
      exacts [congrArg Prod.fst hp, congrArg Prod.snd hp, hz]
    unfold CurveFamily.link at hcurve ⊢
    congr 1

/-- **A link in general position off a disc over which it descends moves inside it to one in
general position that descends there.** -/
theorem DescendingArcs.exists_genericMotion (A : L.DescendingArcs c r m)
    (himm : ∀ i s, L.shadow i s ∉ roundDisc c r → deriv (L.shadow i) s ≠ 0)
    (hdouble : ∀ p q o : Fin L.numComponents × ℝ, p.2 ∈ Ico (0 : ℝ) 1 → q.2 ∈ Ico (0 : ℝ) 1 →
      o.2 ∈ Ico (0 : ℝ) 1 → L.shadow p.1 p.2 ∉ roundDisc c r →
      L.shadow p.1 p.2 = L.shadow q.1 q.2 → L.shadow p.1 p.2 = L.shadow o.1 o.2 →
      p = q ∨ p = o ∨ q = o)
    (htrans : ∀ p q : Fin L.numComponents × ℝ, p.2 ∈ Ico (0 : ℝ) 1 → q.2 ∈ Ico (0 : ℝ) 1 →
      p ≠ q → L.shadow p.1 p.2 ∉ roundDisc c r → L.shadow p.1 p.2 = L.shadow q.1 q.2 →
      planeCross (deriv (L.shadow p.1) p.2) (deriv (L.shadow q.1) q.2) ≠ 0) :
    ∃ (r₁ : ℝ) (F : CurveFamily) (e : Fin L.numComponents ≃ Fin F.numComponents),
      0 < r₁ ∧ r₁ < r ∧ L.IsRestingMotion c r₁ F e ∧
      (F.link (τ := 1) ⟨zero_le_one, le_rfl⟩).IsGeneric ∧
      Nonempty ((F.link (τ := 1) ⟨zero_le_one, le_rfl⟩).DescendingArcs c r m) := by
  -- a ray off the ends
  set θ : Fin m × Bool → ℝ := fun x => rayAngle c 0 (L.shadow (A.comp x.1) (A.endParam x))
    with hθdef
  have hθm : ∀ x, θ x ∈ Ioc (0 : ℝ) (2 * π) := fun x => by
    have h₁ := Complex.neg_pi_lt_arg (rayTurn c 0 (L.shadow (A.comp x.1) (A.endParam x)))
    have h₂ := Complex.arg_le_pi (rayTurn c 0 (L.shadow (A.comp x.1) (A.endParam x)))
    simp only [hθdef, rayAngle, mem_Ioc, zero_add]
    constructor <;> linarith
  obtain ⟨α, hα0, hα⟩ : ∃ α > 0, ∀ x, α < θ x := by
    obtain ⟨α, h0, h⟩ := (eventually_mem_nhdsWithin.and ((eventually_all.2 fun x =>
      Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds (hθm x).1)) :
        ∀ᶠ α in 𝓝[>] (0 : ℝ), ∀ x, α < θ x)).exists
    exact ⟨α, h0, h⟩
  have hθα : ∀ x, θ x ∈ Ioo α (α + 2 * π) := fun x => ⟨hα x, by linarith [(hθm x).2]⟩
  have hpoint : ∀ x, L.shadow (A.comp x.1) (A.endParam x) = circlePlanePoint c r (θ x) := fun x => by
    have hD : L.sqDist c (A.comp x.1) (A.endParam x) = r ^ 2 := by
      rcases A.endParam_mem x with h | h <;> rw [h]
      exacts [A.sqDist_lo _, A.sqDist_hi _]
    have h := circlePlanePoint_rayAngle c 0 (L.shadow (A.comp x.1) (A.endParam x))
    rw [show _ + _ = r ^ 2 from hD, sqrt_sq A.radius_pos.le] at h
    exact h.symm
  have hangle : ∀ x, IsOffRay c α (L.shadow (A.comp x.1) (A.endParam x)) ∧
      rayAngle c α (L.shadow (A.comp x.1) (A.endParam x)) = θ x := fun x => by
    rw [hpoint x]
    exact rayAngle_circlePlanePoint A.radius_pos (hθα x)
  have hθinj : Function.Injective θ := by
    intro x y hxy
    obtain ⟨hj, hs⟩ := A.rim_injective _ _ _ (A.endParam_mem x) _ (A.endParam_mem y)
      (by rw [hpoint x, hpoint y, hxy])
    obtain ⟨j, b⟩ := x
    obtain ⟨j', b'⟩ := y
    obtain rfl : j = j' := hj
    cases b <;> cases b' <;> simp only [endParam, Bool.false_eq_true, if_false, if_true] at hs <;>
      first
        | rfl
        | linarith [A.lo_lt j]
  -- distinct slots, the two of each arc next to each other
  set σ : Fin (m * 2) ≃ Fin m × Bool :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv)
  set δ := 2 * π / (2 * m + 2) with hδdef
  have hδ : 0 < δ := div_pos Real.two_pi_pos (by positivity)
  set φ₀ : Fin m × Bool → ℝ := fun x => α + δ * ((2 * (x.1 : ℕ) + x.2.toNat : ℕ) + 1) with hφ₀
  have hφ₀lt : ∀ x y, φ₀ x < φ₀ y ↔ 2 * (x.1 : ℕ) + x.2.toNat < 2 * (y.1 : ℕ) + y.2.toNat :=
    fun x y => by simp only [hφ₀, add_lt_add_iff_left, mul_lt_mul_iff_right₀ hδ,
      add_lt_add_iff_right, Nat.cast_lt]
  have hφ₀inj : Function.Injective φ₀ := by
    intro x y h
    have he : 2 * (x.1 : ℕ) + x.2.toNat = 2 * (y.1 : ℕ) + y.2.toNat := le_antisymm
      (not_lt.1 fun h' => ((hφ₀lt y x).2 h').ne h.symm) (not_lt.1 fun h' => ((hφ₀lt x y).2 h').ne h)
    obtain ⟨j, b⟩ := x
    obtain ⟨j', b'⟩ := y
    cases b <;> cases b' <;> simp only [Bool.toNat_false, Bool.toNat_true] at he
    exacts [by rw [Fin.ext (show (j : ℕ) = j' by omega)], absurd he (by omega),
      absurd he (by omega), by rw [Fin.ext (show (j : ℕ) = j' by omega)]]
  obtain ⟨φ', hnear, hord, hsimple⟩ := LegTable.exists_isSimple (φ := φ₀ ∘ σ) (ψ := θ ∘ σ)
    (hφ₀inj.comp σ.injective) (hθinj.comp σ.injective) hδ
  set φ : Fin m × Bool → ℝ := φ' ∘ σ.symm with hφdef
  have hT := hsimple (A.legTable σ θ φ).out (A.legTable σ θ φ).below
  have hφinj : Function.Injective φ := hT.inner_injective.comp σ.symm.injective
  have hφmem : ∀ x, φ x ∈ Ioo α (α + 2 * π) := fun x => by
    have h := abs_lt.1 (hnear (σ.symm x))
    simp only [Function.comp_apply, Equiv.apply_symm_apply, hφ₀] at h
    have hb : (2 * (x.1 : ℕ) + x.2.toNat : ℕ) + 1 ≤ 2 * m := by
      obtain ⟨j, b⟩ := x
      have := j.isLt
      cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    have hb' : (((2 * (x.1 : ℕ) + x.2.toNat : ℕ) : ℝ) + 1) ≤ 2 * m := by exact_mod_cast hb
    have hδm : δ * (2 * m + 2) = 2 * π := div_mul_cancel₀ _ (by positivity)
    have h0 : (0 : ℝ) ≤ ((2 * (x.1 : ℕ) + x.2.toNat : ℕ) : ℝ) := Nat.cast_nonneg _
    simp only [hφdef, Function.comp_apply]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hb' hδ.le, mul_nonneg hδ.le h0]
  have hφlt : ∀ x y, φ₀ x < φ₀ y → φ x < φ y := fun x y h => by
    simpa [hφdef] using hord (σ.symm x) (σ.symm y) (by simpa using h)
  have hlink : IsUnlinked φ := by
    intro j j' hne
    have hle : ∀ x y, φ x ≤ φ y ↔ 2 * (x.1 : ℕ) + x.2.toNat ≤ 2 * (y.1 : ℕ) + y.2.toNat :=
      fun x y => by
        constructor <;> intro h
        · by_contra h'
          exact (hφlt y x ((hφ₀lt y x).2 (not_le.1 h'))).not_ge h
        · rcases h.eq_or_lt with h' | h'
          · rw [hφ₀inj (show φ₀ x = φ₀ y by simp only [hφ₀, h'])]
          · exact (hφlt x y ((hφ₀lt x y).2 h')).le
    have := Fin.val_ne_of_ne hne
    simp only [mem_uIcc, hle, Bool.toNat_false, Bool.toNat_true]
    omega
  obtain ⟨a, b, R, Θ, t, r₁, ρ₀, ρ₁, F, e, hF, -, hshape, hradial⟩ :=
    A.exists_radialMotion (fun x => (hangle x).1) hθα
      (fun x y h => by rwa [(hangle x).2, (hangle y).2]) hφmem hφinj hlink
  refine ⟨r₁, F, e, hF.pos, hF.lt, hF.isRestingMotion, ?_, ⟨hF.finalArcs⟩⟩
  have hout : ∀ {i : Fin L.numComponents} {s : ℝ}, hF.finalLink.shadow (e i) s ∉ roundDisc c r →
      L.shadow i s ∉ roundDisc c r ∧ hF.finalLink.shadow (e i) s = L.shadow i s ∧
        deriv (hF.finalLink.shadow (e i)) s = deriv (L.shadow i) s := fun {i s} hs => by
    have hold : L.shadow i s ∉ roundDisc c r := fun hm => hs ((hF.notMem_iff
      (hF.openRoundDisc_subset.trans (fun _ hP => le_of_lt (α := ℝ) hP))).2 hm)
    exact ⟨hold, (hF.final_eq fun hm => hold (le_of_lt (α := ℝ)
      (hF.openRoundDisc_subset hm))).1,
      hF.deriv_final_eq fun hm => hold (le_trans hm (pow_le_pow_left₀ hF.pos.le hF.lt.le 2))⟩
  have hsplit : ∀ p : Fin F.numComponents × ℝ,
      ∃ z : Fin L.numComponents × ℝ, (e z.1, z.2) = p := fun p =>
    ⟨(e.symm p.1, p.2), Prod.ext (e.apply_symm_apply p.1) rfl⟩
  refine isGeneric_of_radial (A := hF.finalArcs) (σ := σ) hshape
    (fun j s hs => (hF.shadow_finalLink _ _).trans (hradial j s hs))
    (show (hF.finalArcs.legTable σ θ φ).IsSimple from ?_)
    (fun i s hs => ?_) (fun p q o hp hq ho hs h₁ h₂ => ?_) (fun p q hp hq hne hs h₁ => ?_)
  · simpa only [legTable, hφdef, Function.comp_def, Equiv.symm_apply_apply] using
      hsimple (hF.finalArcs.legTable σ θ φ).out (hF.finalArcs.legTable σ θ φ).below
  · obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨hold, -, hd⟩ := hout hs
    rw [hd]
    exact himm i s hold
  · obtain ⟨p, rfl⟩ := hsplit p
    obtain ⟨q, rfl⟩ := hsplit q
    obtain ⟨o, rfl⟩ := hsplit o
    obtain ⟨hold, ep, -⟩ := hout hs
    obtain ⟨-, eq', -⟩ := hout (i := q.1) (s := q.2) (by rw [← h₁]; exact hs)
    obtain ⟨-, eo, -⟩ := hout (i := o.1) (s := o.2) (by rw [← h₂]; exact hs)
    rw [ep, eq'] at h₁
    rw [ep, eo] at h₂
    exact (hdouble p q o hp hq ho hold h₁ h₂).imp
      (congrArg fun z : Fin L.numComponents × ℝ => (e z.1, z.2))
      (Or.imp (congrArg fun z : Fin L.numComponents × ℝ => (e z.1, z.2))
        (congrArg fun z : Fin L.numComponents × ℝ => (e z.1, z.2)))
  · obtain ⟨p, rfl⟩ := hsplit p
    obtain ⟨q, rfl⟩ := hsplit q
    obtain ⟨hold, ep, dp⟩ := hout hs
    obtain ⟨-, eq', dq⟩ := hout (i := q.1) (s := q.2) (by rw [← h₁]; exact hs)
    rw [ep, eq'] at h₁
    rw [dp, dq]
    exact htrans p q hp hq (fun h => hne (by rw [h])) hold h₁

end Link

end Canon

end
