/-
Irreducible representations of a closed surface group in `SL₂(ℂ)` are Zariski dense.
-/
import Canon.Lemmas.CharacterVariety.Reducibility
import Canon.Lemmas.CharacterVariety.SurfaceGroup.GenericVanishing
import Canon.Lemmas.CharacterVariety.SurfaceGroup.TraceWords
import Canon.Lemmas.CharacterVariety.UnitaryChartReach
import Canon.Lemmas.Goldman.Symplectic.SurfaceGroupIso
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Irreducible representations of a closed surface group are dense

For the fundamental group of a closed oriented surface of genus `g ≥ 2`, a regular function on the
representations in `SL₂(ℂ)` which vanishes at all irreducible ones is zero.

The representations with a handle that does not commute are dense already.  Such a representation
is a value of the chart of that handle.  Along a holomorphic family of parameters the matrices of
another handle move to two matrices whose commutator has trace `3`, and the chart follows: near the
start it gives representations, and as the trace of a commutator is a holomorphic function of the
parameter, all but the first of them have a commutator whose trace is not `2` and are irreducible.

## Main results

* `ComparisonTheorems.GoldmanBracket.exists_isHolomorphicFamily`: tuples of matrices of `SL₂(ℂ)` are
  joined by holomorphic families.
* `ComparisonTheorems.GoldmanBracket.exists_eval_eq_of_mem_coordinateRing`: regular functions on the
  representations of a presented group are polynomials in the entries of the generators.
* `ComparisonTheorems.GoldmanBracket.eq_zero_of_forall_irreducible`: density.
* `ComparisonTheorems.GoldmanBracket.eq_zero_of_forall_irreducible_fundamentalGroup`: density for the
  fundamental group of a surface.
-/

open Matrix Filter Topology
open scoped MatrixGroups

noncomputable section

namespace ComparisonTheorems.GoldmanBracket

open CharacterVariety

/-- The matrix of a lower unipotent element of `SL₂(ℂ)`. -/
theorem coe_transpose_sl2Upper (q : ℂ) : (sl2Upper q).transpose.1 = !![1, 0; q, 1] := by
  rw [Matrix.SpecialLinearGroup.coe_transpose, coe_sl2Upper]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Every matrix of `SL₂(ℂ)` is a product of upper and lower unipotent matrices in turn. -/
theorem exists_eq_sl2Upper_mul_transpose (M : SL(2, ℂ)) :
    ∃ p q r s : ℂ, M = sl2Upper p * (sl2Upper q).transpose * sl2Upper r *
      (sl2Upper s).transpose := by
  have key : ∀ N : SL(2, ℂ), N.1 1 0 ≠ 0 →
      ∃ p q r : ℂ, N = sl2Upper p * (sl2Upper q).transpose * sl2Upper r := by
    intro N hc
    have hN := sl2_det_eq N
    refine ⟨(N.1 0 0 - 1) / N.1 1 0, N.1 1 0, (N.1 1 1 - 1) / N.1 1 0, Subtype.ext ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      coe_transpose_sl2Upper, coe_sl2Upper, coe_sl2Upper, mul_fin_two, mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · field_simp
      ring
    · field_simp
      linear_combination -hN
    · field_simp
      ring
  have hl : (sl2Upper (1 : ℂ)).transpose * (sl2Upper (-1)).transpose = 1 := by
    refine Subtype.ext ?_
    rw [Matrix.SpecialLinearGroup.coe_mul, coe_transpose_sl2Upper, coe_transpose_sl2Upper,
      mul_fin_two, Matrix.SpecialLinearGroup.coe_one, one_fin_two]
    simp
  by_cases hc : M.1 1 0 = 0
  · have hM := sl2_det_eq M
    obtain ⟨p, q, r, h⟩ := key (M * (sl2Upper 1).transpose) fun h => by
      rw [Matrix.SpecialLinearGroup.coe_mul, coe_transpose_sl2Upper, mul_apply, Fin.sum_univ_two,
        hc] at h
      simp at h
      rw [h, hc] at hM
      simp at hM
    exact ⟨p, q, r, -1, by rw [← h, mul_assoc, hl, mul_one]⟩
  · obtain ⟨p, q, r, h⟩ := key M hc
    refine ⟨p, q, r, 0, ?_⟩
    rw [← h, sl2Upper_zero]
    refine Subtype.ext ?_
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_transpose,
      Matrix.SpecialLinearGroup.coe_one, transpose_one, mul_one]

/-- The product of two holomorphic families is holomorphic. -/
theorem isHolomorphicFamily_mul {ι : Type*} {g h : ℂ → ι → SL(2, ℂ)}
    (hg : IsHolomorphicFamily g) (hh : IsHolomorphicFamily h) :
    IsHolomorphicFamily fun z i => g z i * h z i := by
  intro i a b
  simp only [Matrix.SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two]
  exact ((hg i a 0).mul (hh i 0 b)).add ((hg i a 1).mul (hh i 1 b))

/-- Two tuples of matrices of `SL₂(ℂ)` are joined by a holomorphic family. -/
theorem exists_isHolomorphicFamily {ι : Type*} (X Y : ι → SL(2, ℂ)) :
    ∃ g : ℂ → ι → SL(2, ℂ), IsHolomorphicFamily g ∧ g 0 = X ∧ g 1 = Y := by
  choose p q r s h using fun i => exists_eq_sl2Upper_mul_transpose ((X i)⁻¹ * Y i)
  have hu : ∀ p : ι → ℂ, IsHolomorphicFamily fun z i => sl2Upper (z * p i) := by
    intro p i a b
    simp only [coe_sl2Upper]
    fin_cases a <;> fin_cases b <;> simp
  have hl : ∀ p : ι → ℂ, IsHolomorphicFamily fun z i => (sl2Upper (z * p i)).transpose :=
    fun p i a b => hu p i b a
  have h0 : (1 : SL(2, ℂ)).transpose = 1 :=
    Subtype.ext (by rw [Matrix.SpecialLinearGroup.coe_transpose, Matrix.SpecialLinearGroup.coe_one,
      transpose_one])
  refine ⟨fun z i => X i * (sl2Upper (z * p i) * (sl2Upper (z * q i)).transpose *
    sl2Upper (z * r i) * (sl2Upper (z * s i)).transpose),
    (isHolomorphicFamily_mul (isHolomorphicFamily_mul (isHolomorphicFamily_mul (hu p) (hl q))
      (hu r)) (hl s)).const_mul X, ?_, ?_⟩
  · funext i
    simp only [zero_mul, sl2Upper_zero, h0, mul_one]
  · funext i
    simp only [one_mul, ← h i, mul_inv_cancel_left]

/-- The matrix of a list at identity matrices is the identity. -/
theorem listMatrix_one {α : Type*} {X : α → Matrix (Fin 2) (Fin 2) ℂ} {L : List (α × Bool)}
    (h : ∀ p ∈ L, X p.1 = 1) : listMatrix X L = 1 := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [listMatrix_cons, h p List.mem_cons_self, ih fun q hq => h q (List.mem_cons_of_mem p hq),
      adjugate_one, ite_self, mul_one]

/-- A regular function on the representations of a presented group is a polynomial in the entries
of the matrices of the generators. -/
theorem exists_eval_eq_of_mem_coordinateRing {α : Type*} [DecidableEq α] (rels : Set (FreeGroup α))
    {f : (PresentedGroup rels →* SL(2, ℂ)) → ℂ}
    (hf : f ∈ coordinateRing (PresentedGroup rels)) :
    ∃ p : MvPolynomial (α × Fin 2 × Fin 2) ℂ, ∀ ρ, f ρ =
      MvPolynomial.eval (fun q => (ρ (PresentedGroup.of q.1)).1 q.2.1 q.2.2) p := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨⟨γ, a, b⟩, rfl⟩ := hf
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective rels γ
    refine ⟨relatorMatrix ℂ w a b, fun ρ => ?_⟩
    have h := map_eval_relatorMatrix
      (fun q : α × Fin 2 × Fin 2 => (ρ (PresentedGroup.of q.1)).1 q.2.1 q.2.2) w
    show (ρ (PresentedGroup.mk rels w)).1 a b = _
    rw [coe_apply_mk_eq_listMatrix]
    exact (congrFun (congrFun h a) b).symm
  | algebraMap c => exact ⟨MvPolynomial.C c, fun ρ => (MvPolynomial.eval_C c).symm⟩
  | add f₁ f₂ _ _ h₁ h₂ =>
    obtain ⟨p, hp⟩ := h₁
    obtain ⟨q, hq⟩ := h₂
    exact ⟨p + q, fun ρ => by rw [Pi.add_apply, hp, hq, map_add]⟩
  | mul f₁ f₂ _ _ h₁ h₂ =>
    obtain ⟨p, hp⟩ := h₁
    obtain ⟨q, hq⟩ := h₂
    exact ⟨p * q, fun ρ => by rw [Pi.mul_apply, hp, hq, map_mul]⟩

/-- A continuous square root near a square that is not zero. -/
theorem exists_continuousAt_sq_eq {δ : ℂ → ℂ} {z₀ : ℂ} (hδ : ContinuousAt δ z₀) {s : ℂ}
    (hs : s ≠ 0) (h0 : δ z₀ = s ^ 2) :
    ∃ σ : ℂ → ℂ, ContinuousAt σ z₀ ∧ σ z₀ = s ∧ ∀ z, σ z ^ 2 = δ z := by
  have h1 : δ z₀ / s ^ 2 = 1 := by rw [h0, div_self (pow_ne_zero 2 hs)]
  refine ⟨fun z => s * (δ z / s ^ 2) ^ (((2 : ℕ) : ℂ)⁻¹), ?_, ?_, fun z => ?_⟩
  · refine continuousAt_const.mul ((hδ.div_const _).cpow continuousAt_const ?_)
    rw [h1]
    exact Complex.one_mem_slitPlane
  · show s * (δ z₀ / s ^ 2) ^ _ = s
    rw [h1, Complex.one_cpow, mul_one]
  · rw [mul_pow, Complex.cpow_nat_inv_pow _ two_ne_zero, mul_div_cancel₀ _ (pow_ne_zero 2 hs)]

open Surface (surfaceRelator)

/-- **Moving a handle that does not commute.**  Let `g ≥ 2`, and let a continuous function of the
matrices of the generators vanish at all solutions of the surface relation in `SL₂(ℂ)` with a
handle whose commutator has a trace other than `2`.  Then it vanishes at every solution with a
handle that does not commute. -/
theorem apply_eq_zero_of_not_commute {g : ℕ} (hg : 2 ≤ g)
    {F : (Fin g ⊕ Fin g → Matrix (Fin 2) (Fin 2) ℂ) → ℂ} (hF : Continuous F)
    (h : ∀ X : Fin g ⊕ Fin g → SL(2, ℂ),
      listMatrix (fun a => (X a).1) (surfaceRelator g).toWord = 1 →
      (∃ i : Fin g, ((X (Sum.inl i)).1 * (X (Sum.inr i)).1 * (X (Sum.inl i)).1.adjugate *
        (X (Sum.inr i)).1.adjugate).trace ≠ 2) → F (fun a => (X a).1) = 0)
    (X : Fin g ⊕ Fin g → SL(2, ℂ))
    (hX : listMatrix (fun a => (X a).1) (surfaceRelator g).toWord = 1) {i : Fin g}
    (hi : (X (Sum.inl i)).1 * (X (Sum.inr i)).1 ≠ (X (Sum.inr i)).1 * (X (Sum.inl i)).1) :
    F (fun a => (X a).1) = 0 := by
  classical
  have hab : (Sum.inl i : Fin g ⊕ Fin g) ≠ Sum.inr i := Sum.inl_ne_inr
  obtain ⟨R₁, R₂, hR₁, hR₂, hsplit⟩ := exists_listMatrix_surfaceRelator_split i
  obtain ⟨P, s, t, hs, ht, hchart⟩ := exists_handleChart_eq X
    ((hsplit fun a => (X a).1).symm.trans hX) hi
  -- a second handle with a commutator of trace `3`, joined to the given solution
  have : Nontrivial (Fin g) := Fin.nontrivial_iff_two_le.2 hg
  obtain ⟨j, hji⟩ := exists_ne i
  let Y : Fin g ⊕ Fin g → SL(2, ℂ) := Function.update
    (Function.update 1 (Sum.inl j) (sl2Upper 1)) (Sum.inr j) (sl2Upper 1).transpose
  obtain ⟨G, hG, hG0, hG1⟩ := exists_isHolomorphicFamily X Y
  have hGm : ∀ a, IsHolomorphicMatrix fun z => (G z a).1 := fun a => hG a
  let D : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z =>
    (listMatrix (fun a => (G z a).1) R₂ * listMatrix (fun a => (G z a).1) R₁).adjugate
  have hD : IsHolomorphicMatrix D := ((IsHolomorphicMatrix.listMatrix hGm R₂).mul
    (IsHolomorphicMatrix.listMatrix hGm R₁)).adjugate
  have hD1 : (D 1).trace ≠ 2 := by
    have hYi : (Y (Sum.inl i)).1 = 1 ∧ (Y (Sum.inr i)).1 = 1 := by
      constructor <;> simp [Y, hji.symm]
    have hYj : (Y (Sum.inl j)).1 = !![1, 1; 0, 1] ∧ (Y (Sum.inr j)).1 = !![1, 0; 1, 1] := by
      refine ⟨?_, ?_⟩
      · simp [Y, coe_sl2Upper]
      · rw [← coe_transpose_sl2Upper]
        simp [Y]
    obtain ⟨S₁, S₂, hS₁, hS₂, hsplit'⟩ := exists_listMatrix_surfaceRelator_split j
    have hY1 : ∀ L : List ((Fin g ⊕ Fin g) × Bool),
        (∀ p ∈ L, p.1 ≠ Sum.inl j ∧ p.1 ≠ Sum.inr j) → listMatrix (fun a => (Y a).1) L = 1 :=
      fun L hL => listMatrix_one fun p hp => by simp [Y, hL p hp]
    have h1 := (hsplit' fun a => (Y a).1).symm.trans (hsplit fun a => (Y a).1)
    rw [hY1 S₁ hS₁, hY1 S₂ hS₂, hYi.1, hYi.2, hYj.1, hYj.2] at h1
    have h2 := congrArg Matrix.trace h1
    simp only [adjugate_one, mul_one, one_mul] at h2
    show (listMatrix (fun a => (G 1 a).1) R₂ *
      listMatrix (fun a => (G 1 a).1) R₁).adjugate.trace ≠ 2
    rw [trace_adjugate_fin_two, trace_mul_comm, hG1, ← h2, adjugate_fin_two_of, adjugate_fin_two_of,
      mul_fin_two, mul_fin_two, mul_fin_two, trace_fin_two_of]
    norm_num
  -- the chart of the handle along the family
  let Ψ : ℂ → Fin g ⊕ Fin g → Matrix (Fin 2) (Fin 2) ℂ := fun z =>
    handleChart (Sum.inl i) (Sum.inr i) R₁ R₂ (fun a => (G z a).1) fun k => (P k).1
  have hΨ : ∀ a, IsHolomorphicMatrix fun z => Ψ z a :=
    isHolomorphicMatrix_handleChart _ _ R₁ R₂ hGm fun k a b => differentiable_const _
  have hΨ0 : Ψ 0 = Function.update (Function.update (fun a => (X a).1) (Sum.inl i)
      (s • (X (Sum.inl i)).1)) (Sum.inr i) (t • (X (Sum.inr i)).1) := by
    rw [← hchart]
    show handleChart _ _ R₁ R₂ (fun a => (G 0 a).1) _ = _
    rw [hG0]
  have hcont : ∀ a, ContinuousAt (fun z => Ψ z a) 0 := fun a =>
    continuousAt_pi.2 fun k => continuousAt_pi.2 fun l => (hΨ a k l).continuous.continuousAt
  obtain ⟨σ, hσ, hσ0, hσ2⟩ := exists_continuousAt_sq_eq (hΨ (Sum.inl i)).det.continuous.continuousAt
    hs (z₀ := 0) (by
      rw [hΨ0, Function.update_of_ne hab, Function.update_self, det_smul_fin_two, (X _).2, mul_one])
  obtain ⟨τ, hτ, hτ0, hτ2⟩ := exists_continuousAt_sq_eq (hΨ (Sum.inr i)).det.continuous.continuousAt
    ht (z₀ := 0) (by rw [hΨ0, Function.update_self, det_smul_fin_two, (X _).2, mul_one])
  let Z : ℂ → Fin g ⊕ Fin g → Matrix (Fin 2) (Fin 2) ℂ := fun z =>
    Function.update (Function.update (fun a => (G z a).1) (Sum.inl i)
      ((σ z)⁻¹ • Ψ z (Sum.inl i))) (Sum.inr i) ((τ z)⁻¹ • Ψ z (Sum.inr i))
  have hZ : ContinuousAt Z 0 := by
    have hG' : ContinuousAt (fun z a => (G z a).1) 0 := continuousAt_pi.2 fun a =>
      continuousAt_pi.2 fun k => continuousAt_pi.2 fun l => (hG a k l).continuous.continuousAt
    exact (hG'.update _ ((hσ.inv₀ (hσ0 ▸ hs)).smul (hcont _))).update _
      ((hτ.inv₀ (hτ0 ▸ ht)).smul (hcont _))
  have hZ0 : Z 0 = fun a => (X a).1 := by
    show Function.update (Function.update (fun a => (G 0 a).1) (Sum.inl i)
      ((σ 0)⁻¹ • Ψ 0 (Sum.inl i))) (Sum.inr i) ((τ 0)⁻¹ • Ψ 0 (Sum.inr i)) = _
    rw [hG0, hσ0, hτ0, hΨ0, Function.update_self, Function.update_of_ne hab, Function.update_self,
      smul_smul, smul_smul, inv_mul_cancel₀ hs, inv_mul_cancel₀ ht, one_smul, one_smul,
      Function.update_eq_self (Sum.inl i) fun a => (X a).1,
      Function.update_eq_self (Sum.inr i) fun a => (X a).1]
  -- near the given solution the commutator of the handle has not the trace `2`
  have hev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (D z).trace ≠ 2 := by
    have hφ : Differentiable ℂ fun z => (D z).trace - 2 := hD.trace.sub_const 2
    rcases (hφ.analyticAt 0).eventually_eq_zero_or_eventually_ne_zero with h0 | h0
    · refine absurd ?_ hD1
      have h1 := AnalyticOnNhd.eq_of_eventuallyEq
        (Complex.analyticOnNhd_univ_iff_differentiable.2 hφ) analyticOnNhd_const h0
      exact sub_eq_zero.1 (congrFun h1 1)
    · exact h0.mono fun z hz h2 => hz (sub_eq_zero.2 h2)
  have hFZ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), F (Z z) = 0 := by
    filter_upwards [hev, (hσ.eventually_ne (hσ0 ▸ hs)).filter_mono nhdsWithin_le_nhds,
      (hτ.eventually_ne (hτ0 ▸ ht)).filter_mono nhdsWithin_le_nhds] with z hz hσz hτz
    have hZa : Z z (Sum.inl i) = (σ z)⁻¹ • Ψ z (Sum.inl i) := by
      simp only [Z, Function.update_of_ne hab, Function.update_self]
    have hZb : Z z (Sum.inr i) = (τ z)⁻¹ • Ψ z (Sum.inr i) := Function.update_self _ _ _
    have hZc : ∀ a, a ≠ Sum.inl i → a ≠ Sum.inr i → Z z a = (G z a).1 := fun a ha hb => by
      simp only [Z, Function.update_of_ne ha, Function.update_of_ne hb]
    have hdet : ∀ a, (Z z a).det = 1 := by
      intro a
      by_cases hb : a = Sum.inr i
      · rw [hb, hZb, det_smul_fin_two, ← hτ2, ← mul_pow, inv_mul_cancel₀ hτz, one_pow]
      by_cases ha : a = Sum.inl i
      · rw [ha, hZa, det_smul_fin_two, ← hσ2, ← mul_pow, inv_mul_cancel₀ hσz, one_pow]
      · rw [hZc a ha hb]
        exact (G z a).2
    have hGdet : ∀ L : List ((Fin g ⊕ Fin g) × Bool), (listMatrix (fun a => (G z a).1) L).det = 1 :=
      det_listMatrix fun a => (G z a).2
    have hDdet : (D z).det = 1 := by
      simp only [D, det_adjugate, det_mul, hGdet, mul_one, one_pow]
    have hcomm : Z z (Sum.inl i) * Z z (Sum.inr i) * (Z z (Sum.inl i)).adjugate *
        (Z z (Sum.inr i)).adjugate = D z := by
      have h1 := handleFst_mul_mul_adjugate_mul_adjugate hDdet
        (trace_mul_handleSnd (D z) (P 0).1 (P 1).1) (P 2).1
      have hA : Ψ z (Sum.inl i) =
          handleFst (D z) (handleSnd (D z) (P 0).1 (P 1).1) (P 2).1 := by
        simp only [Ψ, handleChart, Function.update_of_ne hab, Function.update_self, D]
      have hB : Ψ z (Sum.inr i) = handleSnd (D z) (P 0).1 (P 1).1 := by
        simp only [Ψ, handleChart, Function.update_self, D]
      rw [← hA, ← hB, ← hσ2, ← hτ2] at h1
      rw [hZa, hZb, adjugate_smul_fin_two, adjugate_smul_fin_two, smul_mul_smul_comm,
        smul_mul_smul_comm, smul_mul_smul_comm, h1, smul_smul]
      have h2 : (σ z)⁻¹ * (τ z)⁻¹ * (σ z)⁻¹ * (τ z)⁻¹ * (σ z ^ 2 * τ z ^ 2) = 1 := by
        field_simp
      rw [h2, one_smul]
    refine h (fun a => ⟨Z z a, hdet a⟩) ?_ ⟨i, ?_⟩
    · have e₁ : listMatrix (Z z) R₁ = listMatrix (fun a => (G z a).1) R₁ :=
        listMatrix_congr fun q hq => hZc _ (hR₁ q hq).1 (hR₁ q hq).2
      have e₂ : listMatrix (Z z) R₂ = listMatrix (fun a => (G z a).1) R₂ :=
        listMatrix_congr fun q hq => hZc _ (hR₂ q hq).1 (hR₂ q hq).2
      exact (hsplit (Z z)).trans (by
        rw [hcomm, e₁, e₂]
        exact mul_adjugate_mul_mul_eq_one (hGdet R₁) (hGdet R₂))
    · show (Z z (Sum.inl i) * Z z (Sum.inr i) * (Z z (Sum.inl i)).adjugate *
        (Z z (Sum.inr i)).adjugate).trace ≠ 2
      rw [hcomm]
      exact hz
  refine tendsto_nhds_unique (f := fun z => F (Z z)) (l := 𝓝[≠] (0 : ℂ)) ?_
    (tendsto_const_nhds.congr' (hFZ.mono fun z hz => hz.symm))
  rw [← hZ0]
  exact (hF.continuousAt.comp hZ).tendsto.mono_left nhdsWithin_le_nhds

/-- **Irreducible representations of a closed surface group are Zariski dense.**  For a group
isomorphic to the surface group of genus `g ≥ 2`, a regular function on its representations in
`SL₂(ℂ)` which vanishes at the representations without a common eigenvector is zero. -/
theorem eq_zero_of_forall_irreducible {Γ : Type*} [Group Γ] {g : ℕ} (hg : 2 ≤ g)
    (e : Γ ≃* PresentedGroup {surfaceRelator g}) {f : (Γ →* SL(2, ℂ)) → ℂ}
    (hf : f ∈ coordinateRing Γ)
    (h : ∀ ρ : Γ →* SL(2, ℂ),
      (¬∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ γ, ∃ μ : ℂ, (ρ γ).1 *ᵥ v = μ • v) → f ρ = 0) : f = 0 := by
  obtain ⟨p, hp⟩ := exists_eval_eq_of_mem_coordinateRing _
    (comp_mem_coordinateRing e.toMonoidHom hf)
  -- representations of the presented group
  have hrep : ∀ X : Fin g ⊕ Fin g → SL(2, ℂ),
      listMatrix (fun a => (X a).1) (surfaceRelator g).toWord = 1 →
      ∃ ρ : PresentedGroup {surfaceRelator g} →* SL(2, ℂ),
        ∀ a, ρ (PresentedGroup.of a) = X a := fun X hX => by
    have h1 : ∀ r ∈ ({surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))),
        FreeGroup.lift X r = 1 := fun r hr => by
      rw [listMatrix_eq_lift, FreeGroup.mk_toWord] at hX
      rw [Set.mem_singleton_iff.1 hr]
      exact Subtype.ext hX
    exact ⟨PresentedGroup.toGroup h1, fun a => PresentedGroup.toGroup.of h1⟩
  -- the function vanishes where a handle has a commutator whose trace is not `2`
  have hvan : ∀ X : Fin g ⊕ Fin g → SL(2, ℂ),
      listMatrix (fun a => (X a).1) (surfaceRelator g).toWord = 1 →
      (∃ i : Fin g, ((X (Sum.inl i)).1 * (X (Sum.inr i)).1 * (X (Sum.inl i)).1.adjugate *
        (X (Sum.inr i)).1.adjugate).trace ≠ 2) →
      MvPolynomial.eval (fun q => (X q.1).1 q.2.1 q.2.2) p = 0 := by
    rintro X hX ⟨i, hi⟩
    obtain ⟨ρ, hρ⟩ := hrep X hX
    have h1 := hp ρ
    simp only [hρ] at h1
    rw [← h1]
    refine h _ fun hv => hi ?_
    have h2 := (forall_trace_commutator_eq_two_iff (ρ.comp e.toMonoidHom)).2 hv
      (e.symm (PresentedGroup.of (Sum.inl i))) (e.symm (PresentedGroup.of (Sum.inr i)))
    simpa [hρ, Matrix.SpecialLinearGroup.coe_inv] using h2
  have hcont : Continuous fun Z : Fin g ⊕ Fin g → Matrix (Fin 2) (Fin 2) ℂ =>
      MvPolynomial.eval (fun q => Z q.1 q.2.1 q.2.2) p :=
    (MvPolynomial.continuous_eval p).comp (continuous_pi fun q =>
      (continuous_apply q.2.2).comp ((continuous_apply q.2.1).comp (continuous_apply q.1)))
  funext ρ
  set σ := ρ.comp e.symm.toMonoidHom with hσ
  have hρ : σ.comp e.toMonoidHom = ρ := by
    ext γ
    simp [hσ]
  have h1 := hp σ
  rw [hρ] at h1
  rw [h1]
  refine eval_eq_zero_of_forall_not_commute g hg p (fun x hx ⟨i, hi⟩ => ?_) _
    ((forall_eval_surfaceEquations_iff _).2 ⟨fun a => (σ (PresentedGroup.of a)).2, ?_⟩)
  · obtain ⟨hdet, hrel⟩ := (forall_eval_surfaceEquations_iff x).1 hx
    exact apply_eq_zero_of_not_commute hg hcont hvan (fun a => ⟨pointMatrix x a, hdet a⟩) hrel hi
  · have h2 := coe_apply_mk_eq_listMatrix _ σ (surfaceRelator g)
    rw [PresentedGroup.one_of_mem (Set.mem_singleton _), map_one] at h2
    exact h2.symm

/-- Irreducible representations of the fundamental group of a closed oriented surface of genus
`g ≥ 2` are Zariski dense. -/
theorem eq_zero_of_forall_irreducible_fundamentalGroup {S : Type} [TopologicalSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x : S)
    {f : (FundamentalGroup S x →* SL(2, ℂ)) → ℂ}
    (hf : f ∈ coordinateRing (FundamentalGroup S x))
    (h : ∀ ρ : FundamentalGroup S x →* SL(2, ℂ),
      (¬∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ γ, ∃ μ : ℂ, (ρ γ).1 *ᵥ v = μ • v) → f ρ = 0) : f = 0 := by
  obtain ⟨e⟩ : Nonempty ((FundamentalGroup S x)ᵐᵒᵖ ≃* PresentedGroup {surfaceRelator g}) := by
    rw [Goldman.surfaceRelator_eq_relator]
    exact Goldman.nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  exact eq_zero_of_forall_irreducible hg ((MulEquiv.inv' _).trans e) hf h

end ComparisonTheorems.GoldmanBracket
