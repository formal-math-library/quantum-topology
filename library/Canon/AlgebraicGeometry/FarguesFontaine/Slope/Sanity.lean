import Canon.AlgebraicGeometry.FarguesFontaine.Slope
import Canon.NT.Witnesses.NumberTheory.PAdicHodge.Kisin.Robba
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.ExteriorPower.Basis

set_option backward.isDefEq.respectTransparency.types false

universe u v

open Module CategoryTheory FarguesFontaine PowerSeries.openUnitDiscAlgebra
open NT.Witnesses.NumberTheory.PAdicHodge.Kisin.Robba
open scoped Isocrystal

noncomputable section

namespace FarguesFontaineSlopeSanity

/-- `Fin n` has exactly one `n`-element subset. -/
instance uniquePowersetCardFin (n : ℕ) : Unique (Set.powersetCard (Fin n) n) where
  default := Set.powersetCard.ofCard (s := Finset.univ) (by simp)
  uniq s := Subtype.ext
    (Finset.eq_univ_of_card _ ((Set.powersetCard.card_eq s).trans (Fintype.card_fin n).symm))

/-- `finRotate n i = i + 1`, except `r - 1 ↦ 0`, for every `n`. -/
theorem coe_finRotate_eq (n : ℕ) (i : Fin n) :
    (finRotate n i : ℕ) = if (i : ℕ) + 1 = n then 0 else (i : ℕ) + 1 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    simp only [Fin.ext_iff, Fin.val_last]
    split_ifs <;> omega

/-- A nonzero submodule of `R^1` is everything. -/
theorem eq_top_of_ne_bot_fin_one {R : Type*} [Field R] (F : Submodule R (Fin 1 → R))
    (h : F ≠ ⊥) : F = ⊤ := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff F).1 h
  have h0 : x 0 ≠ 0 := fun h0 => hx0 (funext fun i => by rw [Subsingleton.elim i 0, h0]; rfl)
  refine eq_top_iff.2 fun y _ => ?_
  have hy : y = (y 0 / x 0) • x := funext fun i => by
    rw [Subsingleton.elim i 0, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h0]
  rw [hy]
  exact F.smul_mem _ hx

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
  {R : Type*} [Field R] [Algebra K(p, k) R] (σR : R ≃+* R)

/-- `p^d ≠ 0` in `R`. -/
theorem algebraMap_p_zpow_ne_zero (d : ℤ) : algebraMap K(p, k) R ((p : K(p, k)) ^ d) ≠ 0 :=
  (map_ne_zero _).2 (zpow_ne_zero _ (WittVector.FractionRing.p_nonzero p k))

/-- A `φ`-module with a basis in which `Φ` is diagonal, `Φ(x)_i = c_i σ_R(x_i)`, has degree `d`
when `∏ c_i = p^{-d}`: the `⋀ⁿ`-coordinate of `Φv_1 ∧ ⋯ ∧ Φv_n` is `(∏ c_i) σ_R(det v)`. -/
theorem isOfDegree_of_basis {N : Type*} [AddCommGroup N] [Module R N] {n : ℕ}
    (b : Basis (Fin n) R N) (Φ : N →+ N) (c : Fin n → R)
    (hΦ : ∀ x i, b.repr (Φ x) i = c i * σR (b.repr x i)) (d : ℤ)
    (hd : ∏ i, c i = algebraMap K(p, k) R ((p : K(p, k)) ^ (-d))) :
    IsOfDegree p k σR Φ d := by
  have key : ∀ τ : Fin n → Fin n, Function.Injective τ → ∀ A : Fin n → Fin n → R,
      Matrix.det (Matrix.of fun i j => c (τ j) * σR (A i j)) =
        (∏ i, c i) * σR (Matrix.det (Matrix.of A)) := by
    intro τ hτ A
    have h1 := Matrix.det_mul_row (fun j => c (τ j)) (Matrix.of fun i j => σR (A i j))
    simp only [Matrix.of_apply] at h1
    rw [h1, RingEquiv.map_det, show ∏ i, c (τ i) = ∏ i, c i from
      Equiv.prod_comp (Equiv.ofBijective τ hτ.bijective_of_finite) c]
    rfl
  unfold IsOfDegree
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  refine ⟨(b.exteriorPower n).equivFun.trans (LinearEquiv.funUnique _ R R), fun v => ?_⟩
  simp only [LinearEquiv.trans_apply, LinearEquiv.funUnique_apply, Function.eval,
    Basis.equivFun_apply]
  rw [← Basis.coord_apply, ← Basis.coord_apply, exteriorPower.basis_coord,
    exteriorPower.ιMultiDual_apply_ιMulti, exteriorPower.ιMultiDual_apply_ιMulti]
  simp only [Basis.coord_apply, Function.comp_apply, hΦ]
  rw [← hd]
  exact key _ (RelEmbedding.injective _) _

/-- Over `(R, id)`, a Frobenius `Φ = id` has degree `0` only: `e(v_1 ∧ ⋯ ∧ v_n) = p^{-d} e(…)` with
some value nonzero (`⋀ⁿ` is spanned by the `ι v`) forces `p^{-d} = 1`, so `d = 0` (`char 0`). -/
theorem eq_zero_of_isOfDegree_refl {N : Type*} [AddCommGroup N] [Module R N] (Φ : N →+ N)
    (hΦ : ∀ x, Φ x = x) {d : ℤ} (h : IsOfDegree p k (RingEquiv.refl R) Φ d) : d = 0 := by
  obtain ⟨e, he⟩ := h
  have hv : ∀ v, e (exteriorPower.ιMulti R _ v) =
      algebraMap K(p, k) R ((p : K(p, k)) ^ (-d)) * e (exteriorPower.ιMulti R _ v) := fun v => by
    have := he v
    rwa [show (⇑Φ ∘ v) = v from funext fun i => hΦ (v i), RingEquiv.refl_apply] at this
  obtain ⟨v, hv0⟩ : ∃ v, e (exteriorPower.ιMulti R _ v) ≠ 0 := by
    by_contra! h0
    have h1 : e.toLinearMap = 0 :=
      LinearMap.ext_on_range (exteriorPower.ιMulti_span R _ N) fun v => by simpa using h0 v
    have h2 := LinearMap.congr_fun h1 (e.symm 1)
    simp at h2
  have hc : algebraMap K(p, k) R ((p : K(p, k)) ^ (-d)) = 1 :=
    (mul_eq_right₀ hv0).1 (hv v).symm
  have h3 : (p : K(p, k)) ^ (-d) = 1 :=
    (algebraMap K(p, k) R).injective (by rw [hc, map_one])
  have h5 : ∀ n : ℕ, (p : K(p, k)) ^ n = 1 → n = 0 := fun n hn => by
    have hW : (p : WittVector p k) ^ n = 1 :=
      IsFractionRing.injective (WittVector p k) K(p, k) (by simpa using hn)
    have h6 := congrArg WittVector.constantCoeff hW
    rw [map_pow, map_natCast, CharP.cast_eq_zero, map_one] at h6
    by_contra hn0
    exact zero_ne_one ((zero_pow hn0).symm.trans h6)
  rcases Int.natAbs_eq d with hd | hd
  · rw [hd, zpow_neg, zpow_natCast, inv_eq_one] at h3
    have := h5 _ h3
    omega
  · rw [hd, neg_neg, zpow_natCast] at h3
    have := h5 _ h3
    omega

section Robba

variable {K₀ : Type u} [NormedField K₀] [IsUltrametricDist K₀] {R : RobbaRing K₀}
  {σ : K₀ →+* K₀} {hσ : ∀ a, ‖σ a‖ = ‖a‖} {p : ℕ} [Fact p.Prime]

/-- The subquotient `⊤ ⧸ (⊥ ∩ ⊤)` of `M ∈ Mod^φ_{/R}`, with the induced Frobenius, is pure of
slope `s` iff `M` is: `M ⧸ ⊥ ≃ M` intertwines the Frobenii, and a basis of one is carried to a
basis of the other with the same matrix `p^{-c} φ^d`. -/
theorem isPureOfSlope_subquotient_iff {φ : R.Frobenius σ hσ p} (M : φ.PhiModule)
    (A B : Submodule R.carrier M.carrier) (hB : ∀ x ∈ B, M.phi x ∈ B)
    (hAB : A.comap B.subtype ≤ (A.comap B.subtype).comap (M.phi.restrict hB))
    (hA0 : A = ⊥) (hB1 : B = ⊤) (s : ℚ) :
    R.IsPureOfSlope p ((A.comap B.subtype).mapQ (A.comap B.subtype) (M.phi.restrict hB)
      hAB).toAddMonoidHom s ↔ R.IsPureOfSlope p M.phi.toAddMonoidHom s := by
  have transfer : ∀ {N N' : Type u} [AddCommGroup N] [Module R.carrier N] [AddCommGroup N']
      [Module R.carrier N'] (e : N ≃ₗ[R.carrier] N') (ψ : N →+ N) (ψ' : N' →+ N'),
      (∀ x, e (ψ x) = ψ' (e x)) → R.IsPureOfSlope p ψ s → R.IsPureOfSlope p ψ' s := by
    intro N N' _ _ _ _ e ψ ψ' he ⟨hnt, n, b, hint, v, hv⟩
    have hit : ∀ x, (⇑ψ')^[s.den] (e x) = e ((⇑ψ)^[s.den] x) := fun x =>
      ((Function.Semiconj.iterate_right (f := e) (ga := ψ) (gb := ψ')
        (fun x => he x) s.den) x).symm
    have hM : R.twistMatrix p ψ' s (b.map e) = R.twistMatrix p ψ s b := by
      ext i j
      simp only [RobbaRing.twistMatrix, Matrix.of_apply, Basis.map_apply, hit, Basis.map_repr,
        LinearEquiv.trans_apply, ← map_smul, LinearEquiv.symm_apply_apply]
    exact ⟨e.symm.toEquiv.nontrivial, n, b.map e, hM ▸ hint, v, hM ▸ hv⟩
  subst hA0 hB1
  let e : (↥(⊤ : Submodule R.carrier M.carrier) ⧸ (⊥ : Submodule R.carrier M.carrier).comap
      (⊤ : Submodule R.carrier M.carrier).subtype) ≃ₗ[R.carrier] M.carrier :=
    (Submodule.quotEquivOfEqBot _ (by simp)).trans Submodule.topEquiv
  have he : ∀ x, e ((((⊥ : Submodule R.carrier M.carrier).comap
      (⊤ : Submodule R.carrier M.carrier).subtype).mapQ _ (M.phi.restrict hB) hAB) x) =
      M.phi (e x) := by
    intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl
  have transfer_iff : ∀ {N N' : Type u} [AddCommGroup N] [Module R.carrier N] [AddCommGroup N']
      [Module R.carrier N'] (e : N ≃ₗ[R.carrier] N') (ψ : N →+ N) (ψ' : N' →+ N'),
      (∀ x, e (ψ x) = ψ' (e x)) → (R.IsPureOfSlope p ψ s ↔ R.IsPureOfSlope p ψ' s) :=
    fun e ψ ψ' he => ⟨transfer e ψ ψ' he, transfer e.symm ψ' ψ fun x =>
      e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])⟩
  exact transfer_iff e _ _ he

end Robba

variable (p k) in
/-- `O(d_0) ⊕ ⋯ ⊕ O(d_{n-1})` on `R^n`: `Φ(x)_i = p^{-d_i} σ_R(x_i)`. -/
def sumO {n : ℕ} (d : Fin n → ℤ) : PhiModule σR (Fin n → R) where
  finite := inferInstance
  projective := inferInstance
  frob :=
    { toFun := fun x i => algebraMap K(p, k) R ((p : K(p, k)) ^ (-d i)) * σR (x i)
      invFun := fun y i => σR.symm ((algebraMap K(p, k) R ((p : K(p, k)) ^ (-d i)))⁻¹ * y i)
      left_inv := fun x => funext fun i => by
        simp only [RingEquiv.symm_apply_apply,
          inv_mul_cancel_left₀ (algebraMap_p_zpow_ne_zero (p := p) (k := k) (R := R) (-d i))]
      right_inv := fun y => funext fun i => by
        simp only [RingEquiv.apply_symm_apply,
          mul_inv_cancel_left₀ (algebraMap_p_zpow_ne_zero (p := p) (k := k) (R := R) (-d i))]
      map_add' := fun x y => funext fun i => by simp only [Pi.add_apply, map_add, mul_add] }
  frob_smul a x := funext fun i => by
    show _ * σR (a * x i) = σR a * (_ * σR (x i))
    rw [map_mul]
    ring

/-- `sumO`'s Frobenius on coordinates. -/
theorem sumO_frob_apply {n : ℕ} (d : Fin n → ℤ) (x : Fin n → R) (i : Fin n) :
    (sumO p k σR d).frob x i = algebraMap K(p, k) R ((p : K(p, k)) ^ (-d i)) * σR (x i) := rfl

variable (R) in
/-- The line `R e_0 ⊆ R^2`. -/
abbrev lineZero : Submodule R (Fin 2 → R) :=
  LinearMap.range (LinearMap.single R (fun _ : Fin 2 => R) 0)

/-- `R e_0` is `Φ`-stable in `O(d_0) ⊕ O(d_1)`. -/
theorem lineZero_frob_mem (d : Fin 2 → ℤ) :
    ∀ x ∈ lineZero R, (sumO p k σR d).frob x ∈ lineZero R := by
  rintro _ ⟨r, rfl⟩
  refine ⟨algebraMap K(p, k) R ((p : K(p, k)) ^ (-d 0)) * σR r, funext fun i => ?_⟩
  fin_cases i <;> simp [sumO_frob_apply]

/-- `R e_0 ≠ 0`. -/
theorem lineZero_ne_bot : lineZero R ≠ ⊥ :=
  (Submodule.ne_bot_iff _).2 ⟨Pi.single 0 1, ⟨1, by simp⟩, by simp⟩

/-- `R e_0 ≠ R^2`. -/
theorem lineZero_ne_top : lineZero R ≠ ⊤ := fun h => by
  have hmem : (Pi.single 1 (1 : R) : Fin 2 → R) ∈ lineZero R := by
    rw [h]
    exact Submodule.mem_top
  obtain ⟨r, hr⟩ := hmem
  have := congrFun hr 1
  simp at this

/-- The line `R e_0 ⊆ O(d_0) ⊕ O(d_1)` is `O(d_0)`: slope `d_0`. -/
theorem lineZero_isOfSlope (d : Fin 2 → ℤ) :
    IsOfSlope p k σR (M := lineZero R) (AddMonoidHom.restrict (M' := (lineZero R).toAddSubmonoid)
      (N' := (lineZero R).toAddSubmonoid) (f := (sumO p k σR d).frob.toAddMonoidHom)
      (lineZero_frob_mem σR d)) (d 0 : ℚ) := by
  let e : R ≃ₗ[R] lineZero R := LinearEquiv.ofInjective (LinearMap.single R (fun _ : Fin 2 => R) 0)
    (fun a b hab => by simpa using congrFun hab 0)
  let b : Basis (Fin 1) R (lineZero R) := (Basis.singleton (Fin 1) R).map e
  have hb : ∀ r i, b.repr (e r) i = r := fun r i => by
    show (Basis.singleton (Fin 1) R).repr (e.symm (e r)) i = r
    rw [e.symm_apply_apply, Basis.singleton_repr]
  refine ⟨d 0, isOfDegree_of_basis σR b _ (fun _ => algebraMap K(p, k) R ((p : K(p, k)) ^ (-d 0)))
    (fun y i => ?_) _ (by simp), by simp [Module.finrank_eq_card_basis b],
    by simp [Module.finrank_eq_card_basis b]⟩
  obtain ⟨r, rfl⟩ := e.surjective y
  rw [hb r i]
  convert hb (algebraMap K(p, k) R ((p : K(p, k)) ^ (-d 0)) * σR r) i using 3
  refine Subtype.ext (funext fun j => ?_)
  show (sumO p k σR d).frob (e r : Fin 2 → R) j =
    (e (algebraMap K(p, k) R ((p : K(p, k)) ^ (-d 0)) * σR r) : Fin 2 → R) j
  fin_cases j <;> simp [e, sumO_frob_apply]

/-- `O(a) ⊕ O(b)` has slope `(a + b)/2`. -/
theorem sumO_two_isOfSlope (a b : ℤ) :
    IsOfSlope p k σR (sumO p k σR ![a, b]).frob.toAddMonoidHom ((a + b : ℤ) / 2 : ℚ) := by
  refine ⟨a + b, isOfDegree_of_basis σR (Pi.basisFun R (Fin 2)) _
    (fun i => algebraMap K(p, k) R ((p : K(p, k)) ^ (-(![a, b] : Fin 2 → ℤ) i)))
    (fun x i => ?_) _ ?_, by simp, by simp⟩
  · simp only [Pi.basisFun_repr, AddEquiv.coe_toAddMonoidHom, sumO_frob_apply]
  · rw [Fin.prod_univ_two, ← map_mul, ← zpow_add₀ (WittVector.FractionRing.p_nonzero p k)]
    congr 2
    show -a + -b = -(a + b)
    ring

/-- The unit object `(K, σ)` of `𝔐_{K,σ}`. -/
abbrev unitObject (K : Type u) [Field K] (p f : ℕ) [Fact p.Prime] [CharP K p] :
    FontainePhiModuleCat.{u, u} K p f where
  carrier := K
  frob :=
    { toFun := iterateFrobenius K p f
      map_add' := map_add _
      map_smul' := fun a x => by simp only [smul_eq_mul, map_mul] }
  frob_injective := (iterateFrobenius K p f).injective

/-- `R(1) = (R, 2 φ_R)` in `Mod^φ_{/R}`, `R` the Robba ring of `ℚ_2`: `R` free of rank one with
`φ_M(x) = 2 φ_R(x)`, generating since `2` is a unit of `R`. -/
def robbaTwist : frob₂.PhiModule where
  carrier := robba₂.carrier
  phi := (2 : robba₂.carrier) • frob₂.toRingHom.toSemilinearMap
  span_range_phi := by
    rw [eq_top_iff]
    intro m _
    have h2 : (2 : robba₂.carrier) ∈ Submodule.span robba₂.carrier
        (Set.range ((2 : robba₂.carrier) • frob₂.toRingHom.toSemilinearMap)) :=
      Submodule.subset_span ⟨1, by simp⟩
    have hu : algebraMap ℚ_[2] robba₂.carrier 2⁻¹ * 2 = 1 := by
      rw [← map_ofNat (algebraMap ℚ_[2] robba₂.carrier) 2, ← map_mul,
        inv_mul_cancel₀ two_ne_zero, map_one]
    have := Submodule.smul_mem _ (m * algebraMap ℚ_[2] robba₂.carrier 2⁻¹) h2
    rwa [smul_eq_mul, mul_assoc, hu, mul_one] at this

/-- `R(1)`'s Frobenius is `x ↦ p φ_R(x)` (`p = 2`), the form of the `Kisin.Robba` sanity lemmas. -/
theorem robbaTwist_phi_eq : (robbaTwist.phi.toAddMonoidHom : robba₂.carrier →+ robba₂.carrier) =
    (DistribSMul.toAddMonoidHom robba₂.carrier (algebraMap ℚ_[2] robba₂.carrier (2 : ℕ))).comp
      frob₂.toRingHom.toAddMonoidHom := AddMonoidHom.ext fun x => by
  show 2 * frob₂.toRingHom x = algebraMap ℚ_[2] robba₂.carrier ((2 : ℕ) : ℚ_[2]) • _
  rw [Nat.cast_ofNat, map_ofNat, smul_eq_mul]
  rfl

/-- `R(1)` is pure of slope `1`. -/
theorem robbaTwist_isPureOfSlope_one : frob₂.IsPureOfSlope robbaTwist 1 := by
  show robba₂.IsPureOfSlope 2 robbaTwist.phi.toAddMonoidHom 1
  rw [robbaTwist_phi_eq]
  exact RobbaRing.isPureOfSlope_one_p_smul robba₂ frob₂ (by norm_num)

/-- `R(1)` is not pure of slope `0` (`‖2‖ < 1`). -/
theorem robbaTwist_not_isPureOfSlope_zero : ¬ frob₂.IsPureOfSlope robbaTwist 0 := by
  show ¬ robba₂.IsPureOfSlope 2 robbaTwist.phi.toAddMonoidHom 0
  rw [robbaTwist_phi_eq]
  exact RobbaRing.not_isPureOfSlope_zero_p_smul robba₂ frob₂ Padic.norm_p_lt_one

section Robba

variable {K₀ : Type u} [NormedField K₀] [IsUltrametricDist K₀] {R : RobbaRing K₀}
  {σ : K₀ →+* K₀} {hσ : ∀ a, ‖σ a‖ = ‖a‖} {p : ℕ} [Fact p.Prime] {φ : R.Frobenius σ hσ p}

/-- The one-step filtration `0 ⊊ M` of an `M ∈ Mod^φ_{/R}` pure of slope `s`. -/
def slopeFiltrationOfPure (M : φ.PhiModule) (s : ℚ) (h : φ.IsPureOfSlope M s) :
    φ.SlopeFiltration M where
  length := 1
  step := ![⊥, ⊤]
  strictMono := Fin.strictMono_iff_lt_succ.2 fun i => by
    have := h.1
    rw [Subsingleton.elim i 0]
    show (⊥ : Submodule R.carrier M.carrier) < ⊤
    exact bot_lt_top
  step_zero := rfl
  step_last := rfl
  phi_mem i x hx := by fin_cases i <;> simp_all
  projective i := by
    fin_cases i
    · exact Module.Projective.of_equiv (Submodule.quotEquivOfEqBot ⊥ rfl).symm
    · show Module.Projective R.carrier (M.carrier ⧸ (⊤ : Submodule R.carrier M.carrier))
      exact Module.Projective.of_free
  slope := ![s]
  slope_strictMono i j hij := absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl j)
  isPure_step i := by
    rw [Subsingleton.elim i 0]
    exact (isPureOfSlope_subquotient_iff M _ _ _ _ rfl rfl s).2 h

end Robba

/-- `O(1) ⊕ O(0)` has slope `1/2` (degree `1`, rank `2`). -/
theorem isOfSlope_sumO_one_zero :
    IsOfSlope p k σR (sumO p k σR ![1, 0]).frob.toAddMonoidHom (1 / 2) := by
  convert sumO_two_isOfSlope (p := p) (k := k) σR 1 0 using 1
  norm_num

/-- Degenerate: the zero bundle has no slope. -/
theorem not_isOfSlope_zero (Φ : (Fin 0 → R) →+ (Fin 0 → R)) (μ : ℚ) :
    ¬ IsOfSlope p k σR Φ μ := fun ⟨_, _, h, _⟩ => h (by simp)

/-- `O(a)` is stable: it has no proper nonzero subbundle. -/
theorem isStable_sumO_one (a : ℤ) : (sumO p k σR ![a]).IsStable p k :=
  fun F _ hbot htop _ _ _ _ _ => absurd (eq_top_of_ne_bot_fin_one F hbot) htop

/-- `O(a)` is semistable. -/
theorem isSemistable_sumO_one (a : ℤ) : (sumO p k σR ![a]).IsSemistable p k :=
  fun F hF hbot htop hP μF μE h1 h2 => (isStable_sumO_one σR a F hF hbot htop hP μF μE h1 h2).le

/-- Degenerate: the zero bundle is (vacuously) semistable. -/
theorem isSemistable_zero : (sumO p k σR (n := 0) ![]).IsSemistable p k :=
  fun _ _ hbot _ _ _ _ _ _ =>
    absurd (eq_bot_iff.2 fun x _ => (Submodule.mem_bot R).2 (Subsingleton.elim x 0)) hbot

/-- Non-vacuous instance: over `(R, id)`, `O(0) ⊕ O(0)` (`Φ = id`) is semistable. Every
`Φ`-stable line and `E` itself can only have degree `0` (`p^{-d} = 1` forces `d = 0`), so every
slope is `0`. -/
theorem isSemistable_sumO_zero_zero :
    (sumO p k (RingEquiv.refl R) ![0, 0]).IsSemistable p k := by
  have hid : ∀ x, (sumO p k (RingEquiv.refl R) ![0, 0]).frob x = x := fun x => funext fun i => by
    fin_cases i <;> simp [sumO_frob_apply]
  rintro F hF - - - μF μE ⟨dF, hdF, -, rfl⟩ ⟨dE, hdE, -, rfl⟩
  rw [eq_zero_of_isOfDegree_refl _ (fun x => Subtype.ext (hid x)) hdF,
    eq_zero_of_isOfDegree_refl _ hid hdE]
  simp

/-- Non-instance: `O(1) ⊕ O(0)` is not semistable (`μ(O(1)) = 1 > 1/2`). -/
theorem not_isSemistable_sumO_one_zero : ¬ (sumO p k σR ![1, 0]).IsSemistable p k := by
  intro h
  have := h (lineZero R) (lineZero_frob_mem σR _) lineZero_ne_bot lineZero_ne_top inferInstance
    1 (1 / 2) (by convert lineZero_isOfSlope (p := p) (k := k) σR ![1, 0] using 1; simp)
    (isOfSlope_sumO_one_zero σR)
  norm_num at this

/-- Non-instance: `O(0) ⊕ O(0)` is not stable (`μ(R e_0) = 0 = μ(E)`). -/
theorem not_isStable_sumO_zero_zero : ¬ (sumO p k σR ![0, 0]).IsStable p k := by
  intro h
  have := h (lineZero R) (lineZero_frob_mem σR _) lineZero_ne_bot lineZero_ne_top inferInstance
    0 0 (by convert lineZero_isOfSlope (p := p) (k := k) σR ![0, 0] using 1; simp)
    (by convert sumO_two_isOfSlope (p := p) (k := k) σR 0 0 using 1; simp)
  exact lt_irrefl _ this

/-- Characterisation: `M ∈ Mod^φ_{/R}` has a slope filtration of length one with slope `s` iff `M`
is pure of slope `s` (Kedlaya's purity of `M_1/M_0 = M`). -/
theorem exists_slopeFiltration_length_one_iff {K₀ : Type u} [NormedField K₀]
    [IsUltrametricDist K₀] {R : RobbaRing K₀} {σ : K₀ →+* K₀} {hσ : ∀ a, ‖σ a‖ = ‖a‖} {p : ℕ}
    [Fact p.Prime] {φ : R.Frobenius σ hσ p} (M : φ.PhiModule) (s : ℚ) :
    (∃ F : φ.SlopeFiltration M, F.length = 1 ∧ ∀ i, F.slope i = s) ↔ φ.IsPureOfSlope M s := by
  constructor
  · rintro ⟨F, hl, hs⟩
    let i : Fin F.length := ⟨0, by omega⟩
    have h := F.isPure_step i
    rw [hs i] at h
    refine (isPureOfSlope_subquotient_iff M _ _ _ _ ?_ ?_ s).1 h
    · rw [show i.castSucc = 0 from Fin.ext rfl]
      exact F.step_zero
    · rw [show i.succ = Fin.last F.length from Fin.ext (by simp [i]; omega)]
      exact F.step_last
  · intro h
    exact ⟨slopeFiltrationOfPure M s h, rfl, fun i => Matrix.cons_val_fin_one s ![] i⟩

/-- Degenerate: a slope filtration of the zero module is empty (`r = 0`). -/
theorem slopeFiltration_length_eq_zero {K₀ : Type u} [NormedField K₀] [IsUltrametricDist K₀]
    {R : RobbaRing K₀} {σ : K₀ →+* K₀} {hσ : ∀ a, ‖σ a‖ = ‖a‖} {p : ℕ} [Fact p.Prime]
    {φ : R.Frobenius σ hσ p} {M : φ.PhiModule} [Subsingleton M.carrier]
    (F : φ.SlopeFiltration M) : F.length = 0 := by
  by_contra h
  have hlt := F.strictMono (show (0 : Fin (F.length + 1)) < Fin.last F.length from
    Fin.lt_def.2 (by simp; omega))
  rw [F.step_zero, F.step_last] at hlt
  exact hlt.ne (eq_top_iff.2 fun x _ => by rw [Subsingleton.elim x 0]; exact zero_mem _)

/-- Inhabitant: the slope filtration `0 ⊊ R(1)` of `R(1) = (R, 2 φ_R)` over the Robba ring of
`ℚ_2`, of slope `1` for Kedlaya's purity. -/
def robbaTwistSlopeFiltration : frob₂.SlopeFiltration robbaTwist :=
  slopeFiltrationOfPure robbaTwist 1 robbaTwist_isPureOfSlope_one

/-- Non-instance: `R(1)` has no length-one slope filtration of slope `0` (it is pure of slope `1`,
not `0`). -/
theorem not_exists_slopeFiltration_robbaTwist_zero :
    ¬ ∃ F : frob₂.SlopeFiltration robbaTwist, F.length = 1 ∧ ∀ i, F.slope i = 0 :=
  fun h => robbaTwist_not_isPureOfSlope_zero ((exists_slopeFiltration_length_one_iff _ _).1 h)

/-- Inhabitant: the unit object `(𝔽_4, x ↦ x^2)` of `𝔐_{𝔽_4,σ}` (`q = 2`). -/
def unitObjectGF4 : FontainePhiModuleCat.{0, 0} (GaloisField 2 2) 2 1 :=
  unitObject (GaloisField 2 2) 2 1

/-- Non-degeneracy of the inhabitant: on `𝔽_4`, `φ(x) = x^2` is not the identity (only `0` and `1`
satisfy `x^2 = x`, and `#𝔽_4 = 4`). -/
theorem exists_frob_unitObjectGF4_ne : ∃ x, unitObjectGF4.frob x ≠ x := by
  by_contra! h
  have hsub : (Set.univ : Set (GaloisField 2 2)) ⊆ {0, 1} := fun x _ => by
    have hx : x * (x - 1) = 0 := by
      have := h x
      change x ^ 2 ^ 1 = x at this
      linear_combination this
    rcases mul_eq_zero.1 hx with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.1 h1)
  have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_univ, GaloisField.card 2 2 two_ne_zero] at hcard
  have := (Set.ncard_insert_le (0 : GaloisField 2 2) {1}).trans_eq (by rw [Set.ncard_singleton])
  omega

/-- Characterisation: for `K = 𝔽_4` and `q = 4 = #K`, `σ(x) = x^q` is the identity of `K`, so every
object of `𝔐_{𝔽_4,σ}` has a `K`-linear `φ` (`σ` is `x ↦ x^q`, not `x ↦ x^p`). -/
theorem frob_smul_gf4_two (X : FontainePhiModuleCat.{0, v} (GaloisField 2 2) 2 2)
    (a : GaloisField 2 2) (x : X.carrier) : X.frob (a • x) = a • X.frob x := by
  rw [LinearMap.map_smulₛₗ, iterateFrobenius_def]
  have := Fintype.ofFinite (GaloisField 2 2)
  have h := FiniteField.pow_card a
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 two_ne_zero] at h
  rw [h]

/-- Non-instance: `φ = 0` forces `D = 0` (`φ` is injective). -/
theorem subsingleton_of_frob_eq_zero {K : Type u} [Field K] {p f : ℕ} [Fact p.Prime] [CharP K p]
    (X : FontainePhiModuleCat.{u, v} K p f) (h : ∀ x, X.frob x = 0) : Subsingleton X.carrier :=
  ⟨fun x y => X.frob_injective (by rw [h, h])⟩

/-- `End(K, σ) = K^{σ = 1}`: `a ↦ a · -` is an endomorphism of `(K, σ)` iff `a^q = a`. -/
theorem unitObject_hom_iff {K : Type u} [Field K] {p f : ℕ} [Fact p.Prime] [CharP K p] (a : K) :
    (∃ g : unitObject K p f ⟶ unitObject K p f, g.1 (1 : K) = a) ↔ a ^ p ^ f = a := by
  constructor
  · rintro ⟨g, rfl⟩
    have h := g.2 1
    change g.1 ((1 : K) ^ p ^ f) = (g.1 1 : K) ^ p ^ f at h
    rw [one_pow] at h
    exact h.symm
  · intro h
    refine ⟨(⟨a • LinearMap.id, fun x => ?_⟩ : {g : K →ₗ[K] K //
      ∀ x, g ((unitObject K p f).frob x) = (unitObject K p f).frob (g x)}), ?_⟩
    · show a * x ^ p ^ f = (a * x) ^ p ^ f
      rw [mul_pow, h]
    · show a * 1 = a
      exact mul_one a

variable {L : Type*} [CommRing L] (σ : L ≃+* L) (π : Lˣ)

/-- The bottom-left entry, `φ(e_0) = π^s e_{r-1}`. -/
theorem simpleIsocrystal_frob_single_zero (s : ℚ) :
    (simpleIsocrystal σ π s).frob (Pi.single ⟨0, s.den_pos⟩ 1) =
      Pi.single ⟨s.den - 1, Nat.sub_lt s.den_pos one_pos⟩ ((π ^ s.num : Lˣ) : L) := by
  funext i
  simp only [simpleIsocrystal, simpleIsocrystalFrobenius_apply, Pi.single_apply, Fin.ext_iff,
    coe_finRotate_eq]
  split_ifs <;> first | omega | simp_all

/-- The `1`'s directly above the diagonal, `φ(e_{j+1}) = e_j`. -/
theorem simpleIsocrystalFrobenius_single_succ (s : ℚ) (j : ℕ) (hj : j + 1 < s.den) :
    simpleIsocrystalFrobenius σ π s (Pi.single ⟨j + 1, hj⟩ 1) = Pi.single ⟨j, by omega⟩ 1 := by
  funext i
  simp only [simpleIsocrystalFrobenius_apply, Pi.single_apply, Fin.ext_iff, coe_finRotate_eq]
  split_ifs <;> first | omega | simp_all

/-- Degenerate: `V_0 = (L, σ)`. -/
theorem simpleIsocrystal_zero_frob (x : Fin (0 : ℚ).den → L) (i : Fin (0 : ℚ).den) :
    (simpleIsocrystal σ π 0).frob x i = σ (x i) := by
  have h1 : (0 : ℚ).den = 1 := rfl
  have hi := i.isLt
  have hr : finRotate _ i = i := Fin.ext (by rw [coe_finRotate_eq]; split_ifs <;> omega)
  simp only [simpleIsocrystal, simpleIsocrystalFrobenius_apply, hr]
  rw [if_pos (by omega), show (0 : ℚ).num = 0 from rfl, zpow_zero, Units.val_one, one_mul]

end FarguesFontaineSlopeSanity
