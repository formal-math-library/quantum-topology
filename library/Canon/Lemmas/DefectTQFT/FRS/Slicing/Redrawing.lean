/-
Planar drawings pushed by compactly supported displacements of the open square.
-/
import Canon.Lemmas.Analysis.LineGerm.Bijective
import Canon.Lemmas.RibbonGraph.PlanarDrawing

/-!
# Pushing planar drawings

A displacement `g` of the plane with support in the open square pushes a planar drawing to the
drawing whose points are `p + g p`. If the maps `p ↦ p + u • g p` are diffeomorphisms and `g` moves
every square vertically and affinely in the height, the pushed drawings at all stages are good, so
the value of the drawing does not change.

## Main definitions

* `RibbonGraphB.PlanarCurves.push`: the pushed drawing.
* `RibbonGraphB.PlanarCurves.IsPush`: the conditions on the displacement.

## Main results

* `RibbonGraphB.PlanarCurves.IsPush.isGood`: pushed drawings are good.
* `RibbonGraphB.PlanarCurves.IsPush.presentedVal_eq`: they have the same value.
* `RibbonGraphB.vertical_push`, `RibbonGraphB.horizontal_push`: displacements along lines.
-/

universe v u

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB

namespace PlanarCurves

variable {G : RibbonGraphB}

/-- The drawing pushed by a displacement. -/
def push (P : PlanarCurves G) (g : ℝ × ℝ → ℝ × ℝ) : PlanarCurves G where
  curve r s := P.curve r s + g (P.curve r s)
  across := P.across
  low c := P.low c + (g (P.square c (0, 0))).2
  high c := P.high c + ((g (P.square c (0, 1))).2 - (g (P.square c (0, 0))).2)

/-- The displacement has support in the open square, gives diffeomorphisms at all stages and
moves every square vertically, affinely in the height. -/
structure IsPush (P : PlanarCurves G) (g : ℝ × ℝ → ℝ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ g
  tsupport_subset : tsupport g ⊆ openSquare
  bijective : ∀ u ∈ Icc (0 : ℝ) 1, Function.Bijective fun p => p + u • g p
  regular : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p, Function.Injective (fderiv ℝ (fun p => p + u • g p) p)
  square : ∀ c, ∀ q ∈ unitSquare, g (P.square c q) =
    (0, (g (P.square c (0, 0))).2 +
      ((g (P.square c (0, 1))).2 - (g (P.square c (0, 0))).2) * q.2)
  high_pos : ∀ c, 0 < P.high c + ((g (P.square c (0, 1))).2 - (g (P.square c (0, 0))).2)

variable {P : PlanarCurves G} {g : ℝ × ℝ → ℝ × ℝ}

/-- A displacement fixes what is outside the open square. -/
theorem IsPush.eq_zero (hg : P.IsPush g) {p : ℝ × ℝ} (hp : p ∉ openSquare) : g p = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hp (hg.tsupport_subset h)

/-- A displacement that vanishes on all squares. -/
theorem IsPush.of_eq_zero (hd : ContDiff ℝ ∞ g) (ht : tsupport g ⊆ openSquare)
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, (Function.Bijective fun p => p + u • g p) ∧
      ∀ p, Function.Injective (fderiv ℝ (fun p => p + u • g p) p))
    (hsq : ∀ c, ∀ q ∈ unitSquare, g (P.square c q) = 0) (hh : ∀ c, 0 < P.high c) :
    P.IsPush g where
  contDiff := hd
  tsupport_subset := ht
  bijective u hu := (hb u hu).1
  regular u hu := (hb u hu).2
  square c q hq := by
    rw [hsq c q hq, hsq c (0, 0) (by simp [unitSquare]), hsq c (0, 1) (by simp [unitSquare])]
    exact Prod.ext rfl (by simp)
  high_pos c := by
    rw [hsq c (0, 0) (by simp [unitSquare]), hsq c (0, 1) (by simp [unitSquare])]
    simpa using hh c

/-- The pushed squares. -/
theorem IsPush.square_push (hg : P.IsPush g) (u : ℝ) (c : Fin G.coupons) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    (P.push (u • g)).square c q = P.square c q + u • g (P.square c q) := by
  rw [hg.square c q hq]
  simp only [PlanarCurves.square, push, Pi.smul_apply, Prod.smul_mk, smul_eq_mul, Prod.smul_snd,
    Prod.mk_add_mk, mul_zero, add_zero]
  refine Prod.ext rfl ?_
  ring

/-- A convex combination of positive numbers is positive. -/
theorem pos_add_mul {a b u : ℝ} (ha : 0 < a) (hab : 0 < a + b) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < a + u * b := by
  rcases hu.1.lt_or_eq with h | h
  · nlinarith [hu.2]
  · subst h
    simpa

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {col : G.Colouring C} {A B : Boundary C}

/-- The heights of a pushed square are positive. -/
theorem IsPush.push_high_pos (hg : P.IsPush g) (hP : P.IsGood col A B) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (c : Fin G.coupons) : 0 < (P.push (u • g)).high c := by
  simp only [push, Pi.smul_apply, Prod.smul_snd, smul_eq_mul, ← mul_sub]
  exact pos_add_mul (hP.high_pos c) (hg.high_pos c) hu

/-- The velocity of a pushed curve. -/
theorem IsPush.hasDerivAt_curve (hg : P.IsPush g) (hP : P.IsGood col A B) (u : ℝ)
    (r : Fin G.ribbons) (s : ℝ) :
    HasDerivAt ((P.push (u • g)).curve r)
      (deriv (P.curve r) s + u • fderiv ℝ g (P.curve r s) (deriv (P.curve r) s)) s := by
  have hc := ((hP.contDiff r).differentiable (by simp) s).hasDerivAt
  exact hc.add ((((hg.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hc)).const_smul u)

/-- **The pushed drawing is good.** -/
theorem IsPush.isGood (hg : P.IsPush g) (hP : P.IsGood col A B) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : (P.push (u • g)).IsGood col A B := by
  have hψ := (hg.bijective u hu).1
  have hfix : ∀ p, p ∉ openSquare → p + u • g p = p := fun p hp => by
    rw [hg.eq_zero hp]
    simp
  have hin : ∀ p ∈ openSquare, p + u • g p ∈ openSquare := fun p hp => by
    by_contra h
    refine h ?_
    rw [show p + u • g p = p from hψ (hfix _ h)]
    exact hp
  have hedge : ∀ (y : ℝ) (top : Bool), ((y, level top) : ℝ × ℝ) ∉ openSquare := fun y top h => by
    cases top <;> simp [level, openSquare] at h
  refine
    { annular := hP.annular
      contDiff := fun r => ?_
      regular := fun r s hs h0 => ?_
      injective := fun r r' s hs s' hs' h => hP.injective r r' s hs s' hs' (hψ h)
      contDiff_across := hP.contDiff_across
      across_increases := hP.across_increases
      high_pos := hg.push_high_pos hP hu
      square_mem := fun c q hq => ?_
      square_injective := fun c c' q hq q' hq' h => ?_
      avoids := fun r c s hs q hq h => ?_
      attached := fun c top => ?_
      mem := fun r s hs hf => hin _ (hP.mem r s hs hf)
      free := fun b hb => ?_
      covered := fun top a ha => ?_ }
  · exact (hP.contDiff r).add ((hg.contDiff.comp (hP.contDiff r)).const_smul u)
  · rw [(hg.hasDerivAt_curve hP u r s).deriv] at h0
    have hd : fderiv ℝ (fun p => p + u • g p) (P.curve r s) =
        ContinuousLinearMap.id ℝ (ℝ × ℝ) + u • fderiv ℝ g (P.curve r s) :=
      ((hasFDerivAt_id _).add
        (((hg.contDiff.differentiable (by simp) _).hasFDerivAt).const_smul u)).fderiv
    refine hP.regular r s hs (hg.regular u hu (P.curve r s) ?_)
    rw [hd, map_zero]
    exact h0
  · rw [hg.square_push u c hq]
    exact hin _ (hP.square_mem c q hq)
  · rw [hg.square_push u c hq, hg.square_push u c' hq'] at h
    exact hP.square_injective c c' q hq q' hq' (hψ h)
  · rw [hg.square_push u c hq] at h
    exact hP.avoids r c s hs q hq (hψ h)
  · obtain ⟨xs, h1, h2, h3⟩ := hP.attached c top
    refine ⟨xs, h1, h2, ?_⟩
    have h4 := List.forall₂_iff_get.1 h3
    refine List.forall₂_iff_get.2 ⟨h4.1, fun i hi hi' => ?_⟩
    obtain ⟨hpt, hout⟩ := h4.2 i hi hi'
    set b := (G.legs c top).get ⟨i, hi⟩
    set x := xs.get ⟨i, hi'⟩
    have hq : (x, level top) ∈ unitSquare := by
      refine ⟨Ioo_subset_Icc_self (h2 x (List.get_mem _ _)), ?_⟩
      cases top <;> simp [level]
    refine ⟨?_, ?_⟩
    · show P.curve b.1 (level b.2) + u • g (P.curve b.1 (level b.2)) = _
      rw [hpt, hg.square_push u c hq]
    rw [(hg.hasDerivAt_curve hP u b.1 (level b.2)).deriv, hpt]
    set d := deriv (P.curve b.1) (level b.2)
    set Δ := (g (P.square c (0, 1))).2 - (g (P.square c (0, 0))).2
    -- the differential of the displacement along the square
    set g₁ := fderiv ℝ (P.across c) (x, level top) (1, 0)
    set g₂ := fderiv ℝ (P.across c) (x, level top) (0, 1)
    have hg₁ : g₁ ≠ 0 := (hP.across_increases c _ hq).ne'
    have hh := (hP.high_pos c).ne'
    set w : ℝ × ℝ := ((d.1 - d.2 / P.high c * g₂) / g₁, d.2 / P.high c) with hw
    have hsq : HasFDerivAt (P.square c) ((fderiv ℝ (P.across c) (x, level top)).prod
        (P.high c • ContinuousLinearMap.snd ℝ ℝ ℝ)) (x, level top) :=
      ((hP.contDiff_across c).differentiable (by simp) _).hasFDerivAt.prodMk
        ((hasFDerivAt_snd.const_mul (P.high c)).const_add (P.low c))
    have hdw : ((fderiv ℝ (P.across c) (x, level top)).prod
        (P.high c • ContinuousLinearMap.snd ℝ ℝ ℝ)) w = d := by
      refine Prod.ext ?_ ?_
      · have e : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        rw [ContinuousLinearMap.prod_apply, e, map_add, map_smul, map_smul, smul_eq_mul,
          smul_eq_mul]
        show w.1 * g₁ + w.2 * g₂ = d.1
        simp only [hw]
        field_simp
        ring
      · simp only [ContinuousLinearMap.prod_apply, hw]
        simp only [FunLike.coe_smul, ContinuousLinearMap.coe_snd', Pi.smul_apply, smul_eq_mul]
        field_simp
    have hlin : HasFDerivWithinAt (fun q => g (P.square c q))
        ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (Δ • ContinuousLinearMap.snd ℝ ℝ ℝ)) unitSquare
          (x, level top) :=
      ((hasFDerivAt_const (0 : ℝ) _).prodMk
        ((hasFDerivAt_snd.const_mul Δ).const_add _)).hasFDerivWithinAt.congr
          (fun q hq => hg.square c q hq) (hg.square c _ hq)
    have hu' : UniqueDiffWithinAt ℝ unitSquare (x, level top) :=
      ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) _ hq
    have hgd := hu'.eq
      ((hg.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasFDerivWithinAt _
        hsq.hasFDerivWithinAt) hlin
    have e2 : (fderiv ℝ g (P.square c (x, level top)) d).2 = Δ * (d.2 / P.high c) := by
      conv_lhs => rw [← hdw]
      rw [← ContinuousLinearMap.comp_apply, hgd]
      simp [hw]
    have e3 : (d + u • fderiv ℝ g (P.square c (x, level top)) d).2 =
        d.2 * ((P.high c + u * Δ) / P.high c) := by
      rw [Prod.snd_add, Prod.smul_snd, smul_eq_mul, e2]
      field_simp
    rw [e3]
    have hpos : 0 < (P.high c + u * Δ) / P.high c :=
      div_pos (pos_add_mul (hP.high_pos c) (hg.high_pos c) hu) (hP.high_pos c)
    have := mul_pos hout hpos
    linarith [show outward top * (-outward b.2 * d.2) * ((P.high c + u * Δ) / P.high c) =
      outward top * (-outward b.2 * (d.2 * ((P.high c + u * Δ) / P.high c))) by ring]
  · obtain ⟨top, a, ha, hcol, hdir, hpt, hev⟩ := hP.free b hb
    have hfx := hfix _ (hedge a.1.2 top)
    refine ⟨top, a, ha, hcol, hdir, ?_, ?_⟩
    · show P.curve b.1 (level b.2) + u • g (P.curve b.1 (level b.2)) = _
      rw [hpt, hfx]
    · have hzero : ∀ᶠ s in 𝓝[Icc 0 1] (level b.2), g (P.curve b.1 s) = 0 := by
        have hn : (tsupport g)ᶜ ∈ 𝓝 (P.curve b.1 (level b.2)) :=
          (isClosed_tsupport g).isOpen_compl.mem_nhds
            (hpt ▸ fun h => hedge a.1.2 top (hg.tsupport_subset h))
        filter_upwards [mem_nhdsWithin_of_mem_nhds
          ((hP.contDiff b.1).continuous.continuousAt hn)] with s hs
          using image_eq_zero_of_notMem_tsupport hs
      filter_upwards [hev, hzero] with s hs hs'
      show (P.curve b.1 s + u • g (P.curve b.1 s)).1 = _
      rw [hs', smul_zero, add_zero, hs]
  · obtain ⟨b, hb, hpt⟩ := hP.covered top a ha
    refine ⟨b, hb, ?_⟩
    show P.curve b.1 (level b.2) + u • g (P.curve b.1 (level b.2)) = _
    rw [hpt, hfix _ (hedge a.1.2 top)]

/-- The push by the whole displacement. -/
theorem IsPush.isGood_push (hg : P.IsPush g) (hP : P.IsGood col A B) :
    (P.push g).IsGood col A B := by
  simpa using hg.isGood hP (right_mem_Icc.2 zero_le_one)

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Pushing keeps the value.** -/
theorem IsPush.presentedVal_eq (hg : P.IsPush g) (hP : P.IsGood col A B)
    (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (hB : B.IsCentred) {D D' : Diagram A B}
    (hD : D.shape = P.shape col) (hD' : D'.shape = (P.push g).shape col) :
    D.presentedVal hθ hA hB = D'.presentedVal hθ hA hB := by
  refine presentedVal_eq_of_family hθ (fun u => P.push (u • g)) (fun r => ?_)
    (fun c => ?_) (fun c => ?_) (fun c => ?_) (fun u hu => hg.isGood hP hu) hA hB ?_ ?_
  · exact ((hP.contDiff r).comp contDiff_snd).add
      (contDiff_fst.smul (hg.contDiff.comp ((hP.contDiff r).comp contDiff_snd)))
  · exact (hP.contDiff_across c).comp contDiff_snd
  · simp only [push, Pi.smul_apply, Prod.smul_snd, smul_eq_mul]
    fun_prop
  · simp only [push, Pi.smul_apply, Prod.smul_snd, smul_eq_mul]
    fun_prop
  · rw [hD]
    simp [push, shape, PlanarCurves.square]
  · rw [hD']
    simp [push, shape, PlanarCurves.square]

end PlanarCurves

/-- A displacement along vertical lines that stretches none of them below zero. -/
theorem vertical_push {γ : ℝ × ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ) (hc : HasCompactSupport γ)
    (hd : ∀ p, 0 < 1 + fderiv ℝ γ p (0, 1)) :
    ∀ u ∈ Icc (0 : ℝ) 1, (Function.Bijective fun p : ℝ × ℝ => p + u • ((0 : ℝ), γ p)) ∧
      ∀ p, Function.Injective (fderiv ℝ (fun p : ℝ × ℝ => p + u • ((0 : ℝ), γ p)) p) := by
  intro u hu
  have e : (fun p : ℝ × ℝ => p + u • ((0 : ℝ), γ p)) = fun p => (p.1, p.2 + u * γ p) := by
    funext p
    ext <;> simp
  have hv : ∀ p : ℝ × ℝ, HasDerivAt (fun t => t + u * γ (p.1, t))
      (1 + u * fderiv ℝ γ p (0, 1)) p.2 := fun p =>
    (hasDerivAt_id _).add (((hγ.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).const_mul u)
  have hpos : ∀ p, 0 < 1 + u * fderiv ℝ γ p (0, 1) := fun p =>
    PlanarCurves.pos_add_mul one_pos (hd p) hu
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuous hγ.continuous
  rw [e]
  refine ⟨LineGerm.bijective_vertical fun y => LineGerm.bijective_of_deriv_pos
    (fun t => (hv (y, t)).differentiableAt) (fun t => (hv (y, t)).deriv ▸ hpos (y, t))
    (C := K) fun t => ?_, fun p => LineGerm.injective_fderiv_vertical
      (differentiable_snd.add ((hγ.differentiable (by simp)).const_mul u)) (hv p) (hpos p).ne'⟩
  simp only [add_sub_cancel_left, abs_mul, abs_of_nonneg hu.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans (hK (y, t))

/-- A displacement along horizontal lines that stretches none of them below zero. -/
theorem horizontal_push {γ : ℝ × ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ) (hc : HasCompactSupport γ)
    (hd : ∀ p, 0 < 1 + fderiv ℝ γ p (1, 0)) :
    ∀ u ∈ Icc (0 : ℝ) 1, (Function.Bijective fun p : ℝ × ℝ => p + u • (γ p, (0 : ℝ))) ∧
      ∀ p, Function.Injective (fderiv ℝ (fun p : ℝ × ℝ => p + u • (γ p, (0 : ℝ))) p) := by
  intro u hu
  have e : (fun p : ℝ × ℝ => p + u • (γ p, (0 : ℝ))) = fun p => (p.1 + u * γ p, p.2) := by
    funext p
    ext <;> simp
  have hv : ∀ p : ℝ × ℝ, HasDerivAt (fun y => y + u * γ (y, p.2))
      (1 + u * fderiv ℝ γ p (1, 0)) p.1 := fun p =>
    (hasDerivAt_id _).add (((hγ.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).const_mul u)
  have hpos : ∀ p, 0 < 1 + u * fderiv ℝ γ p (1, 0) := fun p =>
    PlanarCurves.pos_add_mul one_pos (hd p) hu
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuous hγ.continuous
  rw [e]
  refine ⟨LineGerm.bijective_horizontal fun t => LineGerm.bijective_of_deriv_pos
    (fun y => (hv (y, t)).differentiableAt) (fun y => (hv (y, t)).deriv ▸ hpos (y, t))
    (C := K) fun y => ?_, fun p => LineGerm.injective_fderiv_horizontal
      (differentiable_fst.add ((hγ.differentiable (by simp)).const_mul u)) (hv p) (hpos p).ne'⟩
  simp only [add_sub_cancel_left, abs_mul, abs_of_nonneg hu.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans (hK (y, t))

end RibbonGraphB

end
