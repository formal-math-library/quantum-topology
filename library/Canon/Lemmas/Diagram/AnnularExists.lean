/-
Every annular link has a code of a diagram on the annulus.
-/
import Canon.Lemmas.Diagram.AnnularRay
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Finset.Sort

/-!
# Existence of annular diagrams

An annular link is sheared by a small amount to a link with regular vertical projection, through
annular links.  The projection avoids the origin, and a ray from the origin whose slope is
neither a critical value of the slope along a curve nor the slope of a crossing meets it
transversally, in finitely many points.  The sides from which this ray reaches the curves form
the list of an annular code.

## Main results

* `Knot.Link.IsAnnular.exists_annularIsotopic_regular`,
  `Knot.Link.IsAnnular.exists_annularIsotopic_regular_near`: general position by an annular
  isotopy, by an arbitrarily small shear.
* `Diagram.PlaneDiagram.exists_transversal_slope`: a transversal ray.
* `Diagram.AnnularPD.exists_presents`: an annular code of a plane diagram avoiding the origin.
* `Diagram.AnnularPD.exists_isDiagramOf`: every annular link has an annular code.
-/

open Set MeasureTheory

open scoped Manifold ContDiff

noncomputable section

namespace Knot.Link

open RegularProjection

variable {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- The interior of the thickened annulus is open. -/
theorem isOpen_thickenedAnnulus : IsOpen Knot.thickenedAnnulus := by
  have h : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 0 ^ 2 + p 1 ^ 2 := by fun_prop
  exact ((isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const)).inter
    ((isOpen_lt continuous_const (coord 2).continuous).inter
      (isOpen_lt (coord 2).continuous continuous_const))

/-- **General position by a small shear.**  Arbitrarily short horizontal vectors shear an
annular link, through annular links, to one with regular vertical projection. -/
theorem IsAnnular.exists_annularIsotopic_regular_near (hL : L.IsAnnular) {ε : ℝ} (hε : 0 < ε) :
    ∃ (w : EuclideanSpace ℝ (Fin 3))
      (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
      ‖w‖ < ε ∧ (∀ i t, K i t = shear w 1 (L i t)) ∧ L.AnnularIsotopic K ∧ K.IsAnnular ∧
      (∀ i t, Diagram.vertProj (deriv (K i) t) ≠ 0) ∧
      (∀ i j s t, Diagram.vertProj (K i s) = Diagram.vertProj (K j t) →
        ¬ Diagram.SameParam i j s t →
        LinearIndependent ℝ
          ![Diagram.vertProj (deriv (K i) s), Diagram.vertProj (deriv (K j) t)]) ∧
      ∀ i j k s t u, Diagram.vertProj (K i s) = Diagram.vertProj (K j t) →
        Diagram.vertProj (K j t) = Diagram.vertProj (K k u) →
        Diagram.SameParam i j s t ∨ Diagram.SameParam j k t u ∨ Diagram.SameParam i k s u := by
  -- a neighbourhood of the link inside the thickened annulus
  have hcpt : IsCompact (⋃ i, L i '' Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_iUnion fun i => isCompact_Icc.image (L.contDiff i).continuous
  obtain ⟨δ₀, hδ₀, hsub⟩ := hcpt.exists_thickening_subset_open isOpen_thickenedAnnulus (by
    rintro p hp
    obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 hp
    exact hL i t)
  set δ := min δ₀ ε with hδdef
  have hδ : 0 < δ := lt_min hδ₀ hε
  have hnear : ∀ i t p, dist p (L i t) < δ → p ∈ Knot.thickenedAnnulus := by
    intro i t p hp
    refine hsub (Metric.mem_thickening_iff.2
      ⟨_, mem_iUnion.2 ⟨i, ?_⟩, hp.trans_le (min_le_left _ _)⟩)
    obtain ⟨t', ht', he⟩ := (L.periodic i).exists_mem_Ico₀ Real.two_pi_pos t
    exact ⟨t', Ico_subset_Icc_self ht', he.symm⟩
  have hγ : ∀ i, ContDiff ℝ 2 (L i) := fun i => (L.contDiff i).of_le (WithTop.coe_le_coe.2 le_top)
  have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 3) | |v 0| + |v 1| < δ * |v 2|} :=
    isOpen_lt ((coord 0).continuous.abs.add (coord 1).continuous.abs)
      (continuous_const.mul (coord 2).continuous.abs)
  have hne : {v : EuclideanSpace ℝ (Fin 3) | |v 0| + |v 1| < δ * |v 2|}.Nonempty :=
    ⟨EuclideanSpace.single 2 1, by simp [hδ]⟩
  obtain ⟨v, hvs, hv1, hv2, hv3⟩ :=
    (dense_regular_directions hγ).inter_open_nonempty _ hopen hne
  have hvs' : |v 0| + |v 1| < δ * |v 2| := hvs
  have hv : v 2 ≠ 0 := fun h => by
    rw [h, abs_zero, mul_zero] at hvs'
    linarith [abs_nonneg (v 0), abs_nonneg (v 1)]
  obtain ⟨K, -, hKapp, h1, h2, h3⟩ := exists_isotopic_shear_regular L hv hv1 hv2 hv3
  set w : EuclideanSpace ℝ (Fin 3) := !₂[v 0 / v 2, v 1 / v 2, 0] with hw
  have hw2 : w 2 = 0 := by simp [hw]
  have hwnorm : ‖w‖ < δ := by
    have hsum : ‖w‖ ≤ |v 0 / v 2| + |v 1 / v 2| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [hw, Real.norm_eq_abs]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_zero, sq_abs,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [sq_abs (v 0 / v 2), sq_abs (v 1 / v 2), abs_nonneg (v 0 / v 2),
        abs_nonneg (v 1 / v 2)]
    refine hsum.trans_lt ?_
    rw [abs_div, abs_div, ← add_div, div_lt_iff₀ (abs_pos.2 hv)]
    exact hvs'
  -- the shears stay in the thickened annulus
  have hstay : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, shear w u (L i t) ∈ Knot.thickenedAnnulus := by
    intro u hu i t
    refine hnear i t _ ?_
    rw [dist_eq_norm, shear_apply, sub_sub_cancel_left, norm_neg, norm_smul, norm_smul]
    have hz := (hL i t).2
    calc ‖u‖ * (‖(L i t) 2‖ * ‖w‖) ≤ 1 * (1 * ‖w‖) := by
          refine mul_le_mul ?_ (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (by positivity)
            zero_le_one
          · rw [Real.norm_eq_abs, abs_of_nonneg hu.1]
            exact hu.2
          · rw [Real.norm_eq_abs, abs_of_pos hz.1]
            exact hz.2.le
      _ < δ := by simpa using hwnorm
  have hφ : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hjoint : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      shear w (Real.smoothTransition p.1) (L i p.2) := by
    intro i
    have h : (fun p : ℝ × ℝ => shear w (Real.smoothTransition p.1) (L i p.2)) =
        fun p : ℝ × ℝ => L i p.2 - Real.smoothTransition p.1 • (coord 2 (L i p.2) • w) := by
      funext p
      rw [shear_apply]
      rfl
    rw [h]
    have hLs : ContDiff ℝ ∞ fun p : ℝ × ℝ => L i p.2 := (L.contDiff i).comp contDiff_snd
    exact hLs.sub ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
      (((coord 2).contDiff.comp hLs).smul contDiff_const))
  let F : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n := fun u =>
    ofContDiff (fun i t => shear w (Real.smoothTransition u) (L i t))
      (fun i => (shear w _).contDiff.comp (L.contDiff i))
      (fun i t => congrArg (shear w _) (L.periodic i t))
      (fun i t h0 => by
        rw [deriv_shear_comp w _ ((L.contDiff i).differentiable (by simp) t)] at h0
        exact L.deriv_ne_zero i t (shear_injective hw2 _ (h0.trans (map_zero _).symm)))
      (fun i j s t h => L.injective (shear_injective hw2 _ h))
  have hF1 : F 1 = K := by
    ext i t
    simp [F, Real.smoothTransition.one, hKapp]
  refine ⟨w, K, hwnorm.trans_le (min_le_right _ _), hKapp,
    ⟨Equiv.refl _, F, fun i => contMDiff_prod_iff_contDiff.2 (hjoint i), ?_, hF1,
    fun u i t => hstay _ (hφ u) i t⟩, fun i t => ?_, h1, h2, h3⟩
  · ext i t
    simp [F, Real.smoothTransition.zero, shear_apply, Link.reindex]
  · rw [hKapp]
    exact hstay 1 ⟨zero_le_one, le_rfl⟩ i t

/-- **General position by an annular isotopy.**  An annular link is annularly isotopic to one
with regular vertical projection. -/
theorem IsAnnular.exists_annularIsotopic_regular (hL : L.IsAnnular) :
    ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      L.AnnularIsotopic K ∧ K.IsAnnular ∧
      (∀ i t, Diagram.vertProj (deriv (K i) t) ≠ 0) ∧
      (∀ i j s t, Diagram.vertProj (K i s) = Diagram.vertProj (K j t) →
        ¬ Diagram.SameParam i j s t →
        LinearIndependent ℝ
          ![Diagram.vertProj (deriv (K i) s), Diagram.vertProj (deriv (K j) t)]) ∧
      ∀ i j k s t u, Diagram.vertProj (K i s) = Diagram.vertProj (K j t) →
        Diagram.vertProj (K j t) = Diagram.vertProj (K k u) →
        Diagram.SameParam i j s t ∨ Diagram.SameParam j k t u ∨ Diagram.SameParam i k s u := by
  obtain ⟨-, K, -, -, h⟩ := hL.exists_annularIsotopic_regular_near zero_lt_one
  exact ⟨K, h⟩

end Knot.Link

namespace Diagram

namespace PlaneDiagram

variable {k : ℕ} (P : PlaneDiagram k)

/-- The derivative of the slope of a curve seen from the origin. -/
theorem hasDerivAt_slope (i : Fin k) {t : ℝ} (ht : P i t 0 ≠ 0) :
    HasDerivAt (fun s => P i s 1 / P i s 0) (-planeDet (deriv (P i) t) (P i t) / (P i t 0) ^ 2)
      t := by
  have h := ((P.contDiff i).differentiable (by simp) t).hasDerivAt
  have h0 : HasDerivAt (fun s => P i s 0) (deriv (P i) t 0) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t h
  have h1 : HasDerivAt (fun s => P i s 1) (deriv (P i) t 1) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t h
  have hq := h1.div h0 ht
  refine hq.congr_deriv ?_
  unfold planeDet
  ring

/-- **A transversal ray.**  There is an angle whose open ray contains no crossing and meets the
curves only transversally. -/
theorem exists_transversal_slope : ∃ m : ℝ,
    (∀ i t, P i t 0 ≠ 0 → P i t 1 / P i t 0 = m → planeDet (deriv (P i) t) (P i t) ≠ 0) ∧
      ∀ x ∈ P.crossings, x 1 / x 0 ≠ m := by
  set bad : Fin k → Set ℝ := fun i => (fun t => P i t 1 / P i t 0) ''
    {t | P i t 0 ≠ 0 ∧ planeDet (deriv (P i) t) (P i t) = 0} with hbad
  have hnull : ∀ i, volume (bad i) = 0 := fun i => by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun t => ContinuousLinearMap.toSpanSingleton ℝ
        (-planeDet (deriv (P i) t) (P i t) / (P i t 0) ^ 2))
      (fun t ht => (P.hasDerivAt_slope i ht.1).hasFDerivAt.hasFDerivWithinAt) fun t ht => ?_
    rw [ContinuousLinearMap.det_toSpanSingleton, ht.2, neg_zero, zero_div]
  have hnull' : volume ((⋃ i, bad i) ∪ (fun x => x 1 / x 0) '' P.crossings) = 0 :=
    measure_union_null (measure_iUnion_null hnull)
      ((P.finite_crossings.image _).measure_zero volume)
  obtain ⟨m, hm⟩ : ∃ m, m ∉ (⋃ i, bad i) ∪ (fun x => x 1 / x 0) '' P.crossings := by
    by_contra h
    push Not at h
    rw [eq_univ_of_forall h] at hnull'
    simp at hnull'
  refine ⟨m, fun i t ht he h0 => hm (.inl (mem_iUnion.2 ⟨i, t, ⟨ht, h0⟩, he⟩)),
    fun x hx he => hm (.inr ⟨x, hx, he⟩)⟩

/-- A ray of transversal slope meets a curve in finitely many parameters of a period. -/
theorem finite_slope_eq (hX : ∀ i t, P i t ≠ 0) {m : ℝ}
    (hm : ∀ i t, P i t 0 ≠ 0 → P i t 1 / P i t 0 = m → planeDet (deriv (P i) t) (P i t) ≠ 0)
    (i : Fin k) : {t | t ∈ Icc (0 : ℝ) (2 * Real.pi) ∧ P i t 1 = m * P i t 0}.Finite := by
  set S := {t | t ∈ Icc (0 : ℝ) (2 * Real.pi) ∧ P i t 1 = m * P i t 0} with hS
  have hc : ∀ j : Fin 2, Continuous fun t => P i t j := fun j =>
    (EuclideanSpace.proj j).continuous.comp (P.contDiff i).continuous
  have hcomp : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.inter (isClosed_eq (hc 1) (continuous_const.mul (hc 0)))) fun t ht => ht.1
  refine hcomp.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun t ht => ?_)
  have ht0 : P i t 0 ≠ 0 := fun h => hX i t (by
    ext j
    fin_cases j
    · exact h
    · simpa [h] using ht.2)
  have hslope : P i t 1 / P i t 0 = m := by
    rw [ht.2]
    field_simp
  have hd := hm i t ht0 hslope
  have hev := (P.hasDerivAt_slope i ht0).eventually_ne
    (c := m) (div_ne_zero (neg_ne_zero.2 hd) (pow_ne_zero 2 ht0))
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨U, hU, hUo, htU⟩ := mem_nhds_iff.1
    (hev.and ((hc 0).continuousAt.eventually_ne ht0))
  refine ⟨U, hUo, ?_⟩
  ext s
  constructor
  · rintro ⟨hsU, hsS⟩
    by_contra hne
    obtain ⟨h1, h2⟩ := hU hsU
    refine h1 hne ?_
    rw [hsS.2]
    field_simp
  · rintro rfl
    exact ⟨htU, ht⟩

end PlaneDiagram

namespace PD

variable {k : ℕ} {D : PD} {o : D.Orientation} {P : PlaneDiagram k} {comp : D.Dart → Fin k}
  {par : D.Dart → ℝ}

/-- **Every point of a curve with a crossing lies on an arc of the code.** -/
theorem IsMarking.exists_arc (h : D.IsMarking o P comp par) {i : Fin k} {t : ℝ}
    (ht : P i t ∉ P.crossings) (hi : ∃ t', P i t' ∈ P.crossings) :
    ∃ d, o.out d = true ∧ comp d = i ∧ ∃ θ > 0, SameParam i (comp d) t (par d + θ) ∧
      ∀ τ ∈ Ioc 0 θ, P (comp d) (par d + τ) ∉ P.crossings := by
  classical
  obtain ⟨t', ht'⟩ := hi
  have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  -- the last parameter up to `t` at which a dart sits
  set last : D.Dart → ℝ := fun e => par e + ⌊(t - par e) / (2 * Real.pi)⌋ * (2 * Real.pi)
    with hlast
  obtain ⟨e₀, he₀⟩ := h.exists_comp_eq ht'
  obtain ⟨e, he, hmax⟩ := (Finset.univ.filter fun e => comp e = i).exists_max_image last
    ⟨e₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, he₀⟩⟩
  rw [Finset.mem_filter] at he
  obtain ⟨d, hd, hdc, hdp⟩ : ∃ d, o.out d = true ∧ comp d = comp e ∧ par d = par e := by
    by_cases ho : o.out e = true
    · exact ⟨e, ho, rfl, rfl⟩
    · exact ⟨D.opp e, by rw [o.out_opp]; simpa using ho, (h.1 e).1, (h.1 e).2⟩
  have hle : ∀ e', last e' ≤ t := fun e' => by
    have := mul_le_mul_of_nonneg_right (Int.floor_le ((t - par e') / (2 * Real.pi))) hπ.le
    rw [div_mul_cancel₀ _ hπ.ne'] at this
    simp only [hlast]
    linarith
  have hshift : ∀ (x : ℝ) (n : ℤ), P i (x + n * (2 * Real.pi)) = P i x := fun x n =>
    (P.periodic i).int_mul n x
  have hlt : last e < t := (hle e).lt_of_ne fun he' => ht (by
    rw [← he', hlast]
    simp only
    rw [hshift, ← he.2]
    exact h.mem_crossings e)
  refine ⟨d, hd, hdc.trans he.2, t - last e, sub_pos.2 hlt, ⟨(hdc.trans he.2).symm,
    ⌊(t - par e) / (2 * Real.pi)⌋, by rw [hdp, hlast]; ring⟩, fun τ hτ hcr => ?_⟩
  rw [hdc, he.2, hdp] at hcr
  obtain ⟨c, -, hc⟩ := h.2.2.2.2.1.surjOn hcr
  obtain ⟨f, hf, hfp⟩ : ∃ f, comp f = i ∧ SameParam i (comp f) (par e + τ) (par f) := by
    rcases P.sameParam_or_sameParam (h.2.1 c).1 hc.symm (h.2.1 c).2 with h1 | h1
    · exact ⟨(c, 0), h1.1.symm, h1⟩
    · exact ⟨(c, 1), h1.1.symm, h1⟩
  obtain ⟨-, n, hn⟩ := hfp
  have hbound := hmax f (Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩)
  have hu : last e + τ ≤ t := by linarith [hτ.2]
  have hfloor : n + ⌊(t - par e) / (2 * Real.pi)⌋ ≤ ⌊(t - par f) / (2 * Real.pi)⌋ := by
    rw [Int.le_floor, le_div_iff₀ hπ]
    simp only [hlast] at hu
    push_cast
    linarith
  have hcast : (n : ℝ) + ⌊(t - par e) / (2 * Real.pi)⌋ ≤ ⌊(t - par f) / (2 * Real.pi)⌋ := by
    exact_mod_cast hfloor
  simp only [hlast] at hbound
  nlinarith [hτ.1, mul_le_mul_of_nonneg_right hcast hπ.le]

end PD

namespace AnnularPD

variable {k : ℕ}

/-- A finite set is listed by strictly increasing values of a function, up to equal values. -/
theorem exists_enum_strictMono {α : Type*} (H : Finset α) (f : α → ℝ) :
    ∃ (n : ℕ) (hit : Fin n → α), StrictMono (fun j => f (hit j)) ∧ (∀ j, hit j ∈ H) ∧
      ∀ x ∈ H, ∃ j, f (hit j) = f x := by
  classical
  choose pick hpickH hpickN using fun r : {r // r ∈ H.image f} => Finset.mem_image.1 r.2
  let e := (H.image f).orderIsoOfFin rfl
  refine ⟨_, fun j => pick (e j), fun a b hab => ?_, fun j => hpickH _, fun x hx =>
    ⟨e.symm ⟨f x, Finset.mem_image_of_mem f hx⟩, ?_⟩⟩
  · simp only [hpickN]
    exact e.strictMono hab
  · rw [hpickN, OrderIso.apply_symm_apply]

/-- Being a meeting depends on the plane code alone. -/
theorem IsMeeting.of_toPD {D : PD} {γ γ' : List D.Side} {h : D.IsPuncturePath γ}
    {h' : D.IsPuncturePath γ'} {o : D.Orientation} {P : PlaneDiagram k} {comp : D.Dart → Fin k}
    {par : D.Dart → ℝ} {loop : Fin D.loops → Fin k} {i : Fin k} {t : ℝ} {σ : D.Side}
    (hσ : IsMeeting ⟨D, γ, h⟩ o P comp par loop i t σ) :
    IsMeeting ⟨D, γ', h'⟩ o P comp par loop i t σ := by
  cases σ <;> exact hσ

/-- **An annular code of a plane diagram that avoids the origin.** -/
theorem exists_presents (P : PlaneDiagram k) (hX : ∀ i t, P i t ≠ 0) :
    ∃ (A : AnnularPD) (o : A.toPD.Orientation), A.Presents o P := by
  classical
  obtain ⟨D, o, comp, par, hmark⟩ := PD.exists_marking P
  -- the curves without crossings are numbered by the loops
  obtain ⟨eloop⟩ : Nonempty (Fin D.loops ≃ {i : Fin k // ∀ t, P i t ∉ P.crossings}) := by
    rw [hmark.2.2.2.2.2.2]
    exact ⟨(Finite.equivFin _).symm⟩
  set loop : Fin D.loops → Fin k := fun l => (eloop l).1 with hloop
  have hfree : ∀ l t, P (loop l) t ∉ P.crossings := fun l => (eloop l).2
  obtain ⟨m, hm1, hm2⟩ := P.exists_transversal_slope
  set α := Real.arctan m with hα
  have hcos : 0 < Real.cos α := Real.cos_arctan_pos m
  have hsin : Real.sin α = m * Real.cos α := by
    rw [hα, Real.sin_arctan, Real.cos_arctan]
    ring
  have hrayIff : ∀ x : EuclideanSpace ℝ (Fin 2),
      (∃ r > 0, x = rayPoint α r) ↔ 0 < x 0 ∧ x 1 = m * x 0 := by
    intro x
    constructor
    · rintro ⟨r, hr, rfl⟩
      simp [rayPoint, hsin, mul_pos hr hcos]
      ring
    · rintro ⟨h0, h1⟩
      refine ⟨x 0 / Real.cos α, div_pos h0 hcos, ?_⟩
      ext j
      fin_cases j
      · simp [rayPoint, div_mul_cancel₀ _ hcos.ne']
      · simp only [rayPoint, hsin]
        simp
        field_simp
        rw [h1]
        ring
  have hslope : ∀ i t, (∃ r > 0, P i t = rayPoint α r) →
      P i t 0 ≠ 0 ∧ P i t 1 / P i t 0 = m := by
    intro i t h
    obtain ⟨h0, h1⟩ := (hrayIff _).1 h
    exact ⟨h0.ne', by rw [h1]; field_simp⟩
  have hnc : ∀ i t, (∃ r > 0, P i t = rayPoint α r) → P i t ∉ P.crossings := fun i t h hc =>
    hm2 _ hc (hslope i t h).2
  -- the meetings
  set H : Finset (Fin k × ℝ) := Finset.univ.biUnion fun i =>
    (((P.finite_slope_eq hX hm1 i).toFinset).filter fun t =>
      t < 2 * Real.pi ∧ 0 < P i t 0).image fun t => (i, t) with hH
  have hmemH : ∀ x : Fin k × ℝ, x ∈ H ↔
      x.2 ∈ Ico (0 : ℝ) (2 * Real.pi) ∧ ∃ r > 0, P x.1 x.2 = rayPoint α r := by
    rintro ⟨i, t⟩
    simp only [hH, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_filter, Finite.mem_toFinset, Prod.mk.injEq, hrayIff]
    constructor
    · rintro ⟨j, s, ⟨⟨⟨h1, -⟩, h2⟩, h3, h4⟩, rfl, rfl⟩
      exact ⟨⟨h1, h3⟩, h4, h2⟩
    · rintro ⟨⟨h1, h3⟩, h4, h2⟩
      exact ⟨i, t, ⟨⟨⟨h1, h3.le⟩, h2⟩, h3, h4⟩, rfl, rfl⟩
  obtain ⟨n, hit, hitMono, hitH, hitAll⟩ :=
    exists_enum_strictMono H fun x => ‖P x.1 x.2‖
  have hitRay : ∀ j, ∃ r > 0, P (hit j).1 (hit j).2 = rayPoint α r := fun j =>
    ((hmemH _).1 (hitH j)).2
  have hdet : ∀ j, planeDet (deriv (P (hit j).1) (hit j).2) (P (hit j).1 (hit j).2) ≠ 0 := fun j =>
    hm1 _ _ (hslope _ _ (hitRay j)).1 (hslope _ _ (hitRay j)).2
  -- the sides from which the ray arrives
  have hside : ∀ j, ∃ σ : D.Side, AnnularPD.IsMeeting ⟨D, [], fun i => i.elim0⟩ o P comp par loop
      (hit j).1 (hit j).2 σ := by
    intro j
    set i := (hit j).1 with hi
    set t := (hit j).2 with ht
    by_cases hfr : ∀ s, P i s ∉ P.crossings
    · refine ⟨.inr (eloop.symm ⟨i, hfr⟩, decide ¬(0 < planeDet (deriv (P i) t) (P i t))), ?_, ?_⟩
      · simp [hloop]
      · simp
    · push Not at hfr
      obtain ⟨d, hd, hdi, θ, hθ, hs, hfree'⟩ :=
        PD.IsMarking.exists_arc hmark (hnc i t (hitRay j)) hfr
      refine ⟨.inl (if 0 < planeDet (deriv (P i) t) (P i t) then d else D.edge d), ?_⟩
      have he : (if 0 < planeDet (deriv (P i) t) (P i t) then
          (if 0 < planeDet (deriv (P i) t) (P i t) then d else D.edge d)
          else D.edge (if 0 < planeDet (deriv (P i) t) (P i t) then d else D.edge d)) = d := by
        split_ifs
        · rfl
        · exact D.edge_edge d
      simp only [AnnularPD.IsMeeting, he]
      exact ⟨hd, hdi, θ, hθ, hs, hfree'⟩
  choose σ hσ using hside
  set γ : List D.Side := List.ofFn σ with hγ
  have hlen : γ.length = n := List.length_ofFn
  set hitComp : Fin γ.length → Fin k := fun j => (hit (Fin.cast hlen j)).1
  set hitPar : Fin γ.length → ℝ := fun j => (hit (Fin.cast hlen j)).2
  have hmono : StrictMono fun j => ‖P (hitComp j) (hitPar j)‖ := fun a b hab => hitMono hab
  have hray : ∀ j, ∃ r > 0, P (hitComp j) (hitPar j) = rayPoint α r := fun j => hitRay _
  have hall : ∀ i t, (∃ r > 0, P i t = rayPoint α r) →
      ∃ j, SameParam i (hitComp j) t (hitPar j) := by
    intro i t hit'
    -- move the parameter into one period
    set t₀ := t - ⌊t / (2 * Real.pi)⌋ * (2 * Real.pi) with ht₀
    have hPt : P i t₀ = P i t := (P.periodic i).sub_int_mul_eq _
    have h01 : t₀ ∈ Ico (0 : ℝ) (2 * Real.pi) := by
      have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (t / (2 * Real.pi)))
        Real.two_pi_pos.le
      have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / (2 * Real.pi)))
        Real.two_pi_pos
      rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at h1 h2
      constructor <;> simp only [ht₀] <;> linarith
    have hH' : (i, t₀) ∈ H := (hmemH (i, t₀)).2 ⟨h01, by rw [hPt]; exact hit'⟩
    obtain ⟨j, hj⟩ := hitAll (i, t₀) hH'
    refine ⟨Fin.cast hlen.symm j, ?_⟩
    obtain ⟨r, hr0, he⟩ := hitRay j
    obtain ⟨r', hr0', he'⟩ := hit'
    have hnorm : ‖P (hit j).1 (hit j).2‖ = ‖P i t₀‖ := hj
    rw [hPt, he, he', norm_rayPoint α hr0.le, norm_rayPoint α hr0'.le] at hnorm
    by_contra hne
    exact hnc i t ⟨r', hr0', he'⟩ (P.mem_crossings (j := (hit j).1) (t := (hit j).2)
      (by rw [he, he', hnorm]) hne)
  have htrans : ∀ j, planeDet (deriv (P (hitComp j)) (hitPar j))
      (P (hitComp j) (hitPar j)) ≠ 0 := fun j => hdet _
  have hmeet : ∀ j, AnnularPD.IsMeeting ⟨D, [], fun i => i.elim0⟩ o P comp par loop
      (hitComp j) (hitPar j) (γ.get j) := by
    intro j
    have hget : γ.get j = σ (Fin.cast hlen j) := by
      simp [hγ]
      rfl
    rw [hget]
    exact hσ _
  have hinj : Function.Injective loop := fun a b h => eloop.injective (Subtype.ext h)
  refine ⟨⟨D, γ, PD.IsMarking.isPuncturePath hmark hinj hfree γ α hitComp hitPar hmono hray hall
    htrans hmeet⟩, o, hX, comp, par, loop, hmark, ⟨hinj, hfree⟩, α, hitComp, hitPar, hmono, hray,
    hall,
    htrans, fun j => IsMeeting.of_toPD (hmeet j)⟩

/-- **Every annular link has a code of a diagram on the annulus.** -/
theorem exists_isDiagramOf (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    (hL : L.IsAnnular) : ∃ (A : AnnularPD) (o : A.toPD.Orientation), A.IsDiagramOf o L := by
  obtain ⟨K, hiso, hKA, h1, h2, h3⟩ := hL.exists_annularIsotopic_regular
  have hX : ∀ i t, PlaneDiagram.ofLink K h1 h2 h3 i t ≠ 0 := by
    intro i t h0
    have hr := (hKA i t).1.1
    have e : vertProj (K i t) = 0 := h0
    have e0 : K i t 0 = 0 := by
      simpa [vertProj] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) e
    have e1 : K i t 1 = 0 := by
      simpa [vertProj] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) e
    rw [e0, e1] at hr
    norm_num at hr
  obtain ⟨A, o, hA⟩ := exists_presents (PlaneDiagram.ofLink K h1 h2 h3) hX
  exact ⟨A, o, K, _, hiso, PlaneDiagram.isProjectionOf_ofLink K h1 h2 h3, hA⟩

end AnnularPD

end Diagram
