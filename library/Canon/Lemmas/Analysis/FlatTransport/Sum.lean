/-
The transport of the sum of two flat forms whose values commute with each other.
-/
import Canon.Lemmas.Analysis.FlatTransport.Path

/-!
# The transport of a sum of commuting forms

If the values of two flat forms commute with each other, their sum is flat and its transport along
a path is the product of their transports.

## Main results

* `FlatTransport.IsFlat.add`: the sum is flat.
* `FlatTransport.transport_add`: its transport is the product.
-/

open Set MeasureTheory PowerSeries

noncomputable section

namespace FlatTransport

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedRing B] [NormedAlgebra ℂ B]
  {ω₁ ω₂ : E → E →L[ℂ] B} {X U : Set E}

/-- The sum of two flat forms whose values commute with each other is flat. -/
theorem IsFlat.add (h₁ : IsFlat ω₁ X) (h₂ : IsFlat ω₂ X) (hX : IsOpen X)
    (hc : ∀ x ∈ X, ∀ y ∈ X, ∀ u v, Commute (ω₁ x u) (ω₂ y v)) :
    IsFlat (fun x => ω₁ x + ω₂ x) X where
  differentiableOn := h₁.differentiableOn.add h₂.differentiableOn
  closed x hx u v := by
    have hd₁ := (h₁.differentiableOn x hx).differentiableAt (hX.mem_nhds hx)
    have hd₂ := (h₂.differentiableOn x hx).differentiableAt (hX.mem_nhds hx)
    rw [fderiv_fun_add hd₁ hd₂]
    show fderiv ℝ ω₁ x u v + fderiv ℝ ω₂ x u v = fderiv ℝ ω₁ x v u + fderiv ℝ ω₂ x v u
    rw [h₁.closed x hx, h₂.closed x hx]
  comm x hx u v := by
    show (ω₁ x u + ω₂ x u) * (ω₁ x v + ω₂ x v) = (ω₁ x v + ω₂ x v) * (ω₁ x u + ω₂ x u)
    simp only [add_mul, mul_add, h₁.comm x hx u v, h₂.comm x hx u v,
      (hc x hx x hx u v).eq, (hc x hx x hx v u).eq]
    abel

omit [NormedAlgebra ℂ B] in
/-- Power series whose coefficients commute with each other commute. -/
lemma commute_of_coeff {F G : PowerSeries B}
    (h : ∀ i j, Commute (PowerSeries.coeff i F) (PowerSeries.coeff j G)) : Commute F G := by
  refine PowerSeries.ext fun k => ?_
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  exact Finset.sum_equiv (Equiv.prodComm ℕ ℕ) (fun p => by simp [add_comm])
    fun p _ => (h p.1 p.2).eq

/-- What commutes with the series of every side commutes with the product. -/
lemma commute_polyProd {ω : E → E →L[ℂ] B} {z : ℕ → E} {G : PowerSeries B} {m : ℕ}
    (h : ∀ i < m, Commute G (seg ω (z i) (z (i + 1)))) : Commute G (polyProd ω z m) := by
  induction m with
  | zero => exact Commute.one_right G
  | succ m ih => exact (ih fun i hi => h i (Nat.lt_succ_of_lt hi)).mul_right (h m m.lt_succ_self)

variable [CompleteSpace B]

/-- An element that commutes with the values of a form commutes with its iterated integrals. -/
lemma commute_coef {ω : E → E →L[ℂ] B} {c : ℝ → E} {a b : ℝ} (hω : ContinuousOn ω X)
    (h : IsCurve c a b) (hcX : MapsTo c (Icc a b) X) {z : B}
    (hz : ∀ x ∈ X, ∀ u, Commute z (ω x u)) (k : ℕ) :
    ∀ t ∈ Icc a b, Commute z (coef ω c a k t) := by
  induction k with
  | zero => exact fun t _ => by simp
  | succ k ih =>
    intro t ht
    have hint := (h.mono le_rfl ht.1 ht.2).intervalIntegrable_mul hω
      (hcX.mono_left (Icc_subset_Icc le_rfl ht.2))
      ((continuousOn_coef hω h hcX k).mono (Icc_subset_Icc le_rfl ht.2))
    have hr := ((ContinuousLinearMap.mul ℂ B).flip z).intervalIntegral_comp_comm hint
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at hr
    rw [commute_iff_eq, coef_succ, ← integral_const_mul' hint, ← hr]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    exact ((ih s ⟨hs.1, hs.2.trans ht.2⟩).mul_right (hz _ (hcX ⟨hs.1, hs.2.trans ht.2⟩) _)).eq

/-- In a convex set the series of the segments from a point form a potential. -/
theorem IsFlat.isPotential_seg {ω : E → E →L[ℂ] B} (h : IsFlat ω X) (hUo : IsOpen U)
    (hUc : Convex ℝ U) (hUX : U ⊆ X) {p : E} (hp : p ∈ U) :
    IsPotential ω (fun x => seg ω p x) U := by
  obtain ⟨F, hF, hFp⟩ := h.exists_isPotential hUo hUc hUX p
  have heq : ∀ x ∈ U, F x = seg ω p x := fun x hx => by
    simpa [hFp] using hF.eq_mul_seg (h.continuousOn.mono hUX) hUc hp hx
  have hev : ∀ k, ∀ x ∈ U, (fun y => PowerSeries.coeff k (seg ω p y)) =ᶠ[nhds x]
      fun y => PowerSeries.coeff k (F y) := fun k x hx => by
    filter_upwards [hUo.mem_nhds hx] with y hy
    rw [heq y hy]
  intro x hx
  exact ⟨(hF x hx).1.congr_of_eventuallyEq (hev 0 x hx), fun k => by
    simpa only [heq x hx] using ((hF x hx).2 k).congr_of_eventuallyEq (hev (k + 1) x hx)⟩

/-- Along a segment in a convex set the series of a sum of commuting flat forms is the product. -/
theorem seg_add (h₁ : IsFlat ω₁ X) (h₂ : IsFlat ω₂ X)
    (hc : ∀ x ∈ X, ∀ y ∈ X, ∀ u v, Commute (ω₁ x u) (ω₂ y v)) (hUo : IsOpen U)
    (hUc : Convex ℝ U) (hUX : U ⊆ X) {p q : E} (hp : p ∈ U) (hq : q ∈ U) :
    seg (fun x => ω₁ x + ω₂ x) p q = seg ω₁ p q * seg ω₂ p q := by
  set F := fun x => seg ω₁ p x
  set G := fun x => seg ω₂ p x
  have hF := h₁.isPotential_seg hUo hUc hUX hp
  have hG := h₂.isPotential_seg hUo hUc hUX hp
  have hcom : ∀ x ∈ U, ∀ u j, Commute (ω₁ x u) (PowerSeries.coeff j (G x)) := fun x hx u j => by
    simp only [G, seg, coeff_series]
    exact commute_coef (X := U) (h₂.continuousOn.mono hUX) (isCurve_lineMap p x)
      (fun t ht => hUc.lineMap_mem hp hx ht) (fun y hy v => hc x (hUX hx) y (hUX hy) u v) j 1
      (right_mem_Icc.2 zero_le_one)
  have hP : IsPotential (fun x => ω₁ x + ω₂ x) (fun x => F x * G x) U := by
    intro x hx
    refine ⟨?_, fun k => ?_⟩
    · simpa [F, G, seg, PowerSeries.coeff_mul] using hasFDerivAt_const (1 : B) x
    · have hterm : ∀ p' ∈ Finset.antidiagonal (k + 1),
          DifferentiableAt ℂ (fun y => PowerSeries.coeff p'.1 (F y) * PowerSeries.coeff p'.2 (G y))
            x := fun p' _ => by
        refine DifferentiableAt.mul ?_ ?_
        · cases p'.1 with
          | zero => exact (hF x hx).1.differentiableAt
          | succ i => exact ((hF x hx).2 i).differentiableAt
        · cases p'.2 with
          | zero => exact (hG x hx).1.differentiableAt
          | succ i => exact ((hG x hx).2 i).differentiableAt
      have hd : DifferentiableAt ℂ (fun y => PowerSeries.coeff (k + 1) (F y * G y)) x := by
        simp only [PowerSeries.coeff_mul]
        exact DifferentiableAt.fun_sum hterm
      refine hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
      have e : fderiv ℂ (fun y => PowerSeries.coeff (k + 1) (F y * G y)) x =
          ∑ p' ∈ Finset.antidiagonal (k + 1), fderiv ℂ (fun y =>
            PowerSeries.coeff p'.1 (F y) * PowerSeries.coeff p'.2 (G y)) x := by
        simp only [PowerSeries.coeff_mul]
        exact fderiv_fun_sum hterm
      rw [e, FunLike.coe_sum, Finset.sum_apply]
      show _ = PowerSeries.coeff k (F x * G x) * (ω₁ x u + ω₂ x u)
      have hFd : ∀ i, fderiv ℂ (fun y => PowerSeries.coeff (i + 1) (F y)) x u =
          PowerSeries.coeff i (F x) * ω₁ x u := fun i => by
        rw [((hF x hx).2 i).fderiv]; rfl
      have hGd : ∀ i, fderiv ℂ (fun y => PowerSeries.coeff (i + 1) (G y)) x u =
          PowerSeries.coeff i (G x) * ω₂ x u := fun i => by
        rw [((hG x hx).2 i).fderiv]; rfl
      have hF0 : fderiv ℂ (fun y => PowerSeries.coeff 0 (F y)) x = 0 := (hF x hx).1.fderiv
      have hG0 : fderiv ℂ (fun y => PowerSeries.coeff 0 (G y)) x = 0 := (hG x hx).1.fderiv
      have hmul : ∀ p' ∈ Finset.antidiagonal (k + 1), fderiv ℂ (fun y =>
          PowerSeries.coeff p'.1 (F y) * PowerSeries.coeff p'.2 (G y)) x u =
          PowerSeries.coeff p'.1 (F x) * fderiv ℂ (fun y => PowerSeries.coeff p'.2 (G y)) x u +
            fderiv ℂ (fun y => PowerSeries.coeff p'.1 (F y)) x u *
              PowerSeries.coeff p'.2 (G x) := fun p' _ => by
        rw [fderiv_fun_mul' (by
          cases p'.1 with
          | zero => exact (hF x hx).1.differentiableAt
          | succ i => exact ((hF x hx).2 i).differentiableAt) (by
          cases p'.2 with
          | zero => exact (hG x hx).1.differentiableAt
          | succ i => exact ((hG x hx).2 i).differentiableAt)]
        rfl
      rw [Finset.sum_congr rfl hmul, Finset.sum_add_distrib]
      rw [Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ]
      simp only [hFd, hGd, hF0, hG0, zero_apply, mul_zero, zero_mul, zero_add,
        PowerSeries.coeff_mul, Finset.sum_mul, mul_add, mul_assoc,
        (hcom x hx u _).eq]
      abel
  have h := hP.eq_mul_seg ((h₁.continuousOn.mono hUX).add (h₂.continuousOn.mono hUX)) hUc hp hq
  simpa [F, G] using h.symm

/-- The transport of a sum of commuting flat forms is the product of the transports. -/
theorem transport_add (h₁ : IsFlat ω₁ X) (h₂ : IsFlat ω₂ X) (hX : IsOpen X)
    (hc : ∀ x ∈ X, ∀ y ∈ X, ∀ u v, Commute (ω₁ x u) (ω₂ y v)) {f : ℝ → E}
    (hf : ContinuousOn f (Icc 0 1)) (hfX : MapsTo f (Icc 0 1) X) :
    transport (fun x => ω₁ x + ω₂ x) X f = transport ω₁ X f * transport ω₂ X f := by
  obtain ⟨N, hN⟩ := exists_isFine hX hf hfX
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN.1
  rw [transport_eq_polyProd (h₁.add h₂ hX hc) hN, transport_eq_polyProd h₁ hN,
    transport_eq_polyProd h₂ hN]
  have hmem : ∀ i < N, ∃ U : Set E, IsOpen U ∧ Convex ℝ U ∧ U ⊆ X ∧
      sample f N i ∈ U ∧ sample f N (i + 1) ∈ U := fun i hi => by
    obtain ⟨U, ho, hcv, hX', hU⟩ := hN.2 i hi
    have hle : (i : ℝ) / N ≤ ((i + 1 : ℕ) : ℝ) / N := by gcongr; simp
    exact ⟨U, ho, hcv, hX', hU (left_mem_Icc.2 hle), hU (right_mem_Icc.2 hle)⟩
  have hsegs : ∀ i < N, ∀ j < N, Commute (seg ω₁ (sample f N i) (sample f N (i + 1)))
      (seg ω₂ (sample f N j) (sample f N (j + 1))) := by
    intro i hi j hj
    obtain ⟨U, _, hU, hUX, hp, hq⟩ := hmem i hi
    obtain ⟨V, _, hV, hVX, hp', hq'⟩ := hmem j hj
    refine commute_of_coeff fun a b => ?_
    simp only [seg, coeff_series]
    refine (commute_coef (X := U) (h₁.continuousOn.mono hUX) (isCurve_lineMap _ _)
      (fun t ht => hU.lineMap_mem hp hq ht) (fun x hx u => ?_) a 1
      (right_mem_Icc.2 zero_le_one)).symm
    exact (commute_coef (X := V) (h₂.continuousOn.mono hVX) (isCurve_lineMap _ _)
      (fun t ht => hV.lineMap_mem hp' hq' ht) (fun y hy v => hc x (hUX hx) y (hVX hy) u v) b 1
      (right_mem_Icc.2 zero_le_one)).symm
  suffices ∀ i ≤ N, polyProd (fun x => ω₁ x + ω₂ x) (sample f N) i =
      polyProd ω₁ (sample f N) i * polyProd ω₂ (sample f N) i from this N le_rfl
  intro i
  induction i with
  | zero => intro; simp [polyProd]
  | succ i ih =>
    intro hi
    obtain ⟨U, ho, hcv, hX', hp, hq⟩ := hmem i hi
    have hcomm : Commute (seg ω₁ (sample f N i) (sample f N (i + 1)))
        (polyProd ω₂ (sample f N) i) := commute_polyProd fun j hj =>
      hsegs i hi j (hj.trans (Nat.lt_of_succ_le hi))
    rw [polyProd, polyProd, polyProd, ih (Nat.le_of_succ_le hi),
      seg_add h₁ h₂ hc ho hcv hX' hp hq, hcomm.symm.mul_mul_mul_comm]

end FlatTransport

end
