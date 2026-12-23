import Canon.AlgebraicGeometry.FarguesFontaine.VectorBundle
import Canon.Lemmas.ComplementaryLemmas.GBundle.Gauge
import Canon.Lemmas.ComplementaryLemmas.GBundle.TwistedExample
import Mathlib.RingTheory.PicardGroup

noncomputable section

open CategoryTheory TensorProduct
open scoped Isocrystal

namespace FarguesFontaine

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]

set_option hygiene false in
local notation "L₀" => WittVector.FractionRing.frobeniusFixedField p k

/-- `p ≠ 1` in `K(p, k)` (the constant coefficient of `p ∈ W(k)` is `0`). -/
theorem natCast_prime_ne_one : (p : K(p, k)) ≠ 1 := by
  intro h
  have h' : (p : WittVector p k) = 1 := IsFractionRing.injective (WittVector p k) K(p, k)
    (by rw [map_natCast, map_one]; exact h)
  have := congrArg WittVector.constantCoeff h'
  rw [map_natCast, map_one, CharP.cast_eq_zero] at this
  exact zero_ne_one this

/-- The zero bundle has degree `0`. -/
theorem isOfDegree_zero_of_subsingleton {R : Type*} [CommRing R] [Nontrivial R]
    [Algebra K(p, k) R] (σR : R ≃+* R) {M : Type*} [AddCommGroup M] [Module R M] [Subsingleton M]
    (Φ : M →+ M) :
    IsOfDegree p k σR Φ 0 := by
  unfold IsOfDegree
  rw [Module.finrank_zero_of_subsingleton]
  exact ⟨exteriorPower.zeroEquiv R M, fun v => by
    simp only [exteriorPower.zeroEquiv_ιMulti, neg_zero, zpow_zero, map_one, mul_one]⟩

/-- Non-instance: with `σ_R = id`, the line `(L, p⁻¹ ·)` (degree `1`) does not have degree `0`. -/
theorem not_isOfDegree_zero_mulLeft_inv :
    ¬ IsOfDegree p k (RingEquiv.refl K(p, k)) (AddMonoidHom.mulLeft ((p : K(p, k))⁻¹)) 0 := by
  rintro ⟨e, h⟩
  generalize hn : Module.finrank K(p, k) K(p, k) = n at e h
  obtain rfl : n = 1 := hn.symm.trans (Module.finrank_self _)
  have key : ∀ c : K(p, k), exteriorPower.ιMulti K(p, k) 1 (fun _ => c) =
      c • exteriorPower.ιMulti K(p, k) 1 (fun _ => (1 : K(p, k))) := fun c => by
    rw [← exteriorPower.oneEquiv_symm_apply, ← exteriorPower.oneEquiv_symm_apply, ← map_smul,
      smul_eq_mul, mul_one]
  have hy : e (exteriorPower.ιMulti K(p, k) 1 fun _ => (1 : K(p, k))) ≠ 0 := by
    rw [← exteriorPower.oneEquiv_symm_apply, ne_eq, LinearEquiv.map_eq_zero_iff,
      LinearEquiv.map_eq_zero_iff]
    exact one_ne_zero
  have hΦ : (⇑(AddMonoidHom.mulLeft ((p : K(p, k))⁻¹)) ∘ fun _ : Fin 1 => (1 : K(p, k))) =
      fun _ => (p : K(p, k))⁻¹ := by
    ext; simp
  have h1 := h (fun _ => 1)
  rw [hΦ, key ((p : K(p, k))⁻¹), map_smul, smul_eq_mul, neg_zero, zpow_zero, map_one, one_mul,
    RingEquiv.refl_apply] at h1
  exact natCast_prime_ne_one (inv_eq_one.1 (mul_right_cancel₀ hy (h1.trans (one_mul _).symm)))

section HarderNarasimhan

variable {R : Type*} [CommRing R] [Algebra K(p, k) R] {σR : R ≃+* R} {M : Type*} [AddCommGroup M]
  [Module R M] [Subsingleton M]

/-- The zero bundle has no HN filtration of positive length (the steps strictly increase). -/
theorem HarderNarasimhanFiltration.length_eq_zero_of_subsingleton {E : PhiModule σR M}
    (F : HarderNarasimhanFiltration (p := p) (k := k) σR E) : F.length = 0 := by
  by_contra h
  have h0 : (0 : Fin (F.length + 1)) < Fin.last F.length := by
    rw [Fin.lt_def]
    simpa using Nat.pos_of_ne_zero h
  have hlt := F.strictMono h0
  rw [F.step_zero, F.step_last] at hlt
  have hbt : (⊥ : Submodule R M) = ⊤ :=
    eq_top_iff.2 fun x _ => (Submodule.mem_bot R).2 (Subsingleton.elim x 0)
  rw [hbt] at hlt
  exact lt_irrefl _ hlt

/-- The zero bundle has the trivial HN filtration `0 = E₀ = E` (length `0`). -/
theorem HarderNarasimhanFiltration.nonempty_of_subsingleton [Nontrivial R] (E : PhiModule σR M) :
    Nonempty (HarderNarasimhanFiltration (p := p) (k := k) σR E) :=
  haveI := E.projective
  ⟨{ length := 0
     step := fun _ => ⊥
     strictMono := fun i j h => absurd h (by have := i.2; have := j.2; rw [Fin.lt_def]; omega)
     step_zero := rfl
     step_last := eq_top_iff.2 fun x _ => (Submodule.mem_bot R).2 (Subsingleton.elim x 0)
     frob_mem := fun _ x hx => by
       rw [(Submodule.mem_bot R).1 hx, map_zero]; exact zero_mem _
     projective := fun _ => Module.Projective.of_equiv (Submodule.quotEquivOfEqBot ⊥ rfl).symm
     degree := fun _ => 0
     isOfDegree := fun _ => isOfDegree_zero_of_subsingleton σR _
     slope := Fin.elim0
     slope_strictAnti := fun i => i.elim0
     degree_succ := fun i => i.elim0
     semistable := fun i => i.elim0 }⟩

end HarderNarasimhan

/-- The HN filtration of a nonzero bundle has positive length. -/
theorem HarderNarasimhanFiltration.length_pos {R : Type} [CommRing R] [Algebra K(p, k) R]
    {σR : R ≃+* R} {M : Type} [AddCommGroup M] [Module R M] [Nontrivial M] {E : PhiModule σR M}
    (F : HarderNarasimhanFiltration (p := p) (k := k) σR E) : 0 < F.length := by
  refine Nat.pos_of_ne_zero fun h => bot_ne_top (α := Submodule R M) ?_
  rw [← F.step_zero, ← F.step_last]
  exact congrArg F.step (Fin.ext (by rw [Fin.val_last, h]; rfl))

/-- `p^m u = 1` with `u ∈ W(k)ˣ` forces `m = 0`. -/
theorem zpow_mul_wittUnit_eq_one {m : ℤ} (u : (WittVector p k)ˣ)
    (h : (p : K(p, k)) ^ m * algebraMap (WittVector p k) K(p, k) u = 1) : m = 0 := by
  have hp0 := WittVector.FractionRing.p_nonzero p k
  have hpW : (p : K(p, k)) = algebraMap (WittVector p k) K(p, k) p := (map_natCast _ p).symm
  have hinj := IsFractionRing.injective (WittVector p k) K(p, k)
  have hnu : ¬IsUnit (p : WittVector p k) := (WittVector.irreducible p (k := k)).not_isUnit
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [zpow_natCast, hpW, ← map_pow, ← map_mul, ← map_one (algebraMap (WittVector p k) _)] at h
    have h' := hinj h
    rcases n with _ | n
    · rfl
    · exact absurd ((isUnit_pow_iff (Nat.succ_ne_zero n)).1 (IsUnit.of_mul_eq_one _ h')) hnu
  · rw [zpow_neg, zpow_natCast, inv_mul_eq_one₀ (pow_ne_zero _ hp0), hpW, ← map_pow] at h
    have h' := hinj h
    rcases n with _ | n
    · rfl
    · exact absurd ((isUnit_pow_iff (Nat.succ_ne_zero n)).1 (h' ▸ u.isUnit)) hnu

/-- `x ∈ K(p, k)` has `p`-adic valuation `m`: `x = p^m u` with `u ∈ W(k)ˣ`. -/
def HasPAdicValuation (x : K(p, k)) (m : ℤ) : Prop :=
  ∃ u : (WittVector p k)ˣ, x = (p : K(p, k)) ^ m * algebraMap (WittVector p k) K(p, k) u

/-- The valuation is unique. -/
theorem HasPAdicValuation.unique {x : K(p, k)} {m m' : ℤ} (h : HasPAdicValuation x m)
    (h' : HasPAdicValuation x m') : m = m' := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨a', ha'⟩ := h'
  have hp := WittVector.FractionRing.p_nonzero p k
  have hA : algebraMap (WittVector p k) K(p, k) a' *
      algebraMap (WittVector p k) K(p, k) ((a'⁻¹ : (WittVector p k)ˣ) : WittVector p k) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  refine sub_eq_zero.1 (zpow_mul_wittUnit_eq_one (a * a'⁻¹) ?_)
  rw [Units.val_mul, map_mul, zpow_sub₀ hp, div_mul_eq_mul_div,
    div_eq_one_iff_eq (zpow_ne_zero _ hp), ← mul_assoc, ← ha, ha', mul_assoc, hA, mul_one]

/-- Valuations add. -/
theorem HasPAdicValuation.mul {x y : K(p, k)} {m n : ℤ} (hx : HasPAdicValuation x m)
    (hy : HasPAdicValuation y n) : HasPAdicValuation (x * y) (m + n) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  refine ⟨u * v, ?_⟩
  rw [zpow_add₀ (WittVector.FractionRing.p_nonzero p k), Units.val_mul, map_mul]
  ring

/-- `p^j` has valuation `j`. -/
theorem hasPAdicValuation_zpow (j : ℤ) : HasPAdicValuation ((p : K(p, k)) ^ j) j :=
  ⟨1, by rw [Units.val_one, map_one, mul_one]⟩

section Perfect

variable [PerfectRing k p]

/-- At the point `(L, σ)`, `E(V) = L ⊗_L V ≅ V` has Frobenius `Φ_V`. -/
theorem ofIsocrystal_point_frob (V : Type*) [AddCommGroup V] [WittVector.Isocrystal p k V]
    [FiniteDimensional K(p, k) V] (x : K(p, k) ⊗[K(p, k)] V) :
    TensorProduct.lid K(p, k) V
        ((ofIsocrystal (WittVector.FractionRing.frobenius p k) (fun _ => rfl) V).frob x) =
      @DFunLike.coe (V ≃ᶠˡ[p, k] V) V (fun _ => V)
        (@EquivLike.toFunLike _ _ _ (DFinsupp.instEquivLikeLinearEquiv _ _ _))
        Φ(p, k) (TensorProduct.lid K(p, k) V x) := by
  induction x using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero]
    exact (LinearEquiv.map_zero _).symm
  | tmul r v =>
    change TensorProduct.lid K(p, k) V (WittVector.FractionRing.frobenius p k r ⊗ₜ
      @DFunLike.coe (V ≃ᶠˡ[p, k] V) V (fun _ => V)
        (@EquivLike.toFunLike _ _ _ (DFinsupp.instEquivLikeLinearEquiv _ _ _)) Φ(p, k) v) = _
    rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul]
    exact (LinearEquiv.map_smulₛₗ (Φ(p, k) : V ≃ᶠˡ[p, k] V) r v).symm
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    exact (LinearEquiv.map_add (Φ(p, k) : V ≃ᶠˡ[p, k] V) _ _).symm

/-- `E` on morphisms: `1 ⊗ f` intertwines the Frobenii of `E(V)` and `E(W)`. -/
theorem ofIsocrystal_baseChange_frob {R : Type*} [CommRing R] [Algebra K(p, k) R] (σR : R ≃+* R)
    (hσ : ∀ a, σR (algebraMap K(p, k) R a) = algebraMap K(p, k) R (φ(p, k) a))
    (V W : Type*) [AddCommGroup V] [WittVector.Isocrystal p k V] [FiniteDimensional K(p, k) V]
    [AddCommGroup W] [WittVector.Isocrystal p k W] [FiniteDimensional K(p, k) W]
    (f : V →ᶠⁱ[p, k] W) (x : R ⊗[K(p, k)] V) :
    (ofIsocrystal σR hσ W).frob (f.toLinearMap.baseChange R x) =
      f.toLinearMap.baseChange R ((ofIsocrystal σR hσ V).frob x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul r v =>
    rw [LinearMap.baseChange_tmul]
    change σR r ⊗ₜ @DFunLike.coe (W ≃ᶠˡ[p, k] W) W (fun _ => W)
        (@EquivLike.toFunLike _ _ _ (DFinsupp.instEquivLikeLinearEquiv _ _ _))
      Φ(p, k) (f.toLinearMap v) = f.toLinearMap.baseChange R (σR r ⊗ₜ
        @DFunLike.coe (V ≃ᶠˡ[p, k] V) V (fun _ => V)
        (@EquivLike.toFunLike _ _ _ (DFinsupp.instEquivLikeLinearEquiv _ _ _)) Φ(p, k) v)
    rw [f.frob_equivariant, LinearMap.baseChange_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

section LineBundle

variable {R : Type*} [CommRing R] [Algebra K(p, k) R] (σR : R ≃+* R)
  (hσ : ∀ a, σR (algebraMap K(p, k) R a) = algebraMap K(p, k) R (φ(p, k) a))

/-- Under `R ⊗_L L ≅ R`, the Frobenius of `O(d)` is `p^{-d} σ_R`. -/
theorem lineBundle_frob_rid (d : ℤ)
    (x : R ⊗[K(p, k)] WittVector.StandardOneDimIsocrystal p k (-d)) :
    TensorProduct.rid K(p, k) R ((lineBundle σR hσ d).frob x) =
      algebraMap K(p, k) R ((p : K(p, k)) ^ (-d)) * σR (TensorProduct.rid K(p, k) R x) := by
  induction x using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero]
    erw [LinearEquiv.map_zero, map_zero, mul_zero]
  | tmul r s =>
    change ((p : K(p, k)) ^ (-d) * φ(p, k) s) • σR r =
      algebraMap K(p, k) R ((p : K(p, k)) ^ (-d)) * σR ((@id K(p, k) s) • r)
    simp only [Algebra.smul_def, map_mul, hσ]
    exact mul_assoc (G := R) _ _ _
  | add x y hx hy =>
    simp only [map_add]
    erw [LinearEquiv.map_add, LinearEquiv.map_add, hx, hy, map_add, mul_add]

/-- Global sections of `O(d)`: `x` is Frobenius-fixed iff `f = x ∈ R` has `p^{-d} σ_R(f) = f`,
i.e. `σ_R(f) = pᵈ f` (`B^{φ = pᵈ}`). -/
theorem lineBundle_frob_fixed_iff (d : ℤ)
    (x : R ⊗[K(p, k)] WittVector.StandardOneDimIsocrystal p k (-d)) :
    (lineBundle σR hσ d).frob x = x ↔ algebraMap K(p, k) R ((p : K(p, k)) ^ (-d)) *
      σR (TensorProduct.rid K(p, k) R x) = TensorProduct.rid K(p, k) R x := by
  constructor
  · intro h
    rw [← lineBundle_frob_rid σR hσ d x, h]
  · intro h
    apply (TensorProduct.rid K(p, k) R).injective
    rw [lineBundle_frob_rid σR hσ d x, h]

end LineBundle

/-- At the point `(L, σ)`, `O(d)` has degree `d`. -/
theorem lineBundle_isOfDegree (d : ℤ) :
    IsOfDegree p k (WittVector.FractionRing.frobenius p k)
      (lineBundle (p := p) (k := k) (WittVector.FractionRing.frobenius p k) (fun _ => rfl)
        d).frob.toAddMonoidHom d := by
  have hrank : Module.finrank K(p, k)
      (K(p, k) ⊗[K(p, k)] WittVector.StandardOneDimIsocrystal p k (-d)) = 1 :=
    Module.finrank_baseChange.trans (Module.finrank_self K(p, k))
  unfold IsOfDegree
  rw [hrank]
  refine ⟨(exteriorPower.oneEquiv _ _).trans (TensorProduct.rid K(p, k) K(p, k)), fun v => ?_⟩
  erw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, exteriorPower.oneEquiv_ιMulti,
    exteriorPower.oneEquiv_ιMulti]
  exact lineBundle_frob_rid (p := p) (k := k) (WittVector.FractionRing.frobenius p k) (fun _ => rfl)
    d (v 0)

omit [PerfectRing k p] in
/-- The degree transports along an `R`-linear equivalence intertwining the Frobenii. -/
theorem IsOfDegree.of_linearEquiv {R : Type*} [CommRing R] [Algebra K(p, k) R] {σR : R ≃+* R}
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N)
    {Φ : M →+ M} {Ψ : N →+ N} (he : ∀ x, e (Φ x) = Ψ (e x)) {d : ℤ}
    (h : IsOfDegree p k σR Ψ d) : IsOfDegree p k σR Φ d := by
  obtain ⟨f, hf⟩ := h
  unfold IsOfDegree
  generalize hn : Module.finrank R N = n at f hf
  rw [e.finrank_eq, hn]
  let E : ⋀[R]^n M ≃ₗ[R] ⋀[R]^n N := LinearEquiv.ofLinearMap (exteriorPower.map n e.toLinearMap)
    (exteriorPower.map n e.symm.toLinearMap)
    (by rw [← exteriorPower.map_comp, e.comp_symm, exteriorPower.map_id])
    (by rw [← exteriorPower.map_comp, e.symm_comp, exteriorPower.map_id])
  refine ⟨E.trans f, fun v => ?_⟩
  have hv : e.toLinearMap ∘ (Φ ∘ v) = Ψ ∘ (e.toLinearMap ∘ v) := funext fun i => he (v i)
  simp only [E, LinearEquiv.trans_apply, LinearEquiv.coe_ofLinearMap,
    exteriorPower.map_apply_ιMulti, hv]
  exact hf _

/-- Every nonzero `x ∈ K(p, k)` has a valuation. -/
theorem exists_hasPAdicValuation {x : K(p, k)} (hx : x ≠ 0) : ∃ m, HasPAdicValuation x m := by
  have hp := WittVector.FractionRing.p_nonzero p k
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := WittVector p k) x
  have ha : a ≠ 0 := by rintro rfl; rw [map_zero, zero_div] at hx; exact hx rfl
  obtain ⟨ma, ua, rfl⟩ := WittVector.exists_eq_pow_p_mul' a ha
  obtain ⟨mb, ub, rfl⟩ := WittVector.exists_eq_pow_p_mul' b (nonZeroDivisors.ne_zero hb)
  refine ⟨ma - mb, ua * ub⁻¹, ?_⟩
  have hub := (ub.isUnit.map (algebraMap (WittVector p k) K(p, k))).ne_zero
  have hinv : algebraMap (WittVector p k) K(p, k) ((ub⁻¹ : (WittVector p k)ˣ) : WittVector p k) =
      (algebraMap (WittVector p k) K(p, k) ub)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
  rw [map_mul, map_mul, map_pow, map_pow, map_natCast, Units.val_mul, map_mul, hinv,
    zpow_sub₀ hp, zpow_natCast, zpow_natCast]
  field_simp

/-- `σ` preserves valuations. -/
theorem HasPAdicValuation.frobenius {x : K(p, k)} {m : ℤ} (h : HasPAdicValuation x m) :
    HasPAdicValuation (φ(p, k) x) m := by
  obtain ⟨u, rfl⟩ := h
  refine ⟨Units.map (WittVector.frobeniusEquiv p k : WittVector p k →* WittVector p k) u, ?_⟩
  rw [map_mul, map_zpow₀, map_natCast]
  congr 1
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (WittVector.frobeniusEquiv p k) u

/-- `σ(u) = p^m u` with `u ≠ 0` forces `m = 0` (`σ` preserves the valuation). -/
theorem eq_zero_of_frobenius_eq_zpow_mul {u : K(p, k)} (hu : u ≠ 0) {m : ℤ}
    (h : WittVector.FractionRing.frobenius p k u = (p : K(p, k)) ^ m * u) : m = 0 := by
  obtain ⟨a, ha⟩ := exists_hasPAdicValuation hu
  have h1 : HasPAdicValuation ((p : K(p, k)) ^ m * u) a := by
    rw [← h]
    exact ha.frobenius
  have := h1.unique ((hasPAdicValuation_zpow m).mul ha)
  omega

/-- At the point `(L, σ)` a `φ`-module has at most one degree. -/
theorem isOfDegree_point_unique {M : Type*} [AddCommGroup M] [Module K(p, k) M] {Φ : M →+ M}
    {d d' : ℤ} (h : IsOfDegree p k (WittVector.FractionRing.frobenius p k) Φ d)
    (h' : IsOfDegree p k (WittVector.FractionRing.frobenius p k) Φ d') : d = d' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  have hp := WittVector.FractionRing.p_nonzero p k
  obtain ⟨v, hv⟩ : ∃ v, e (exteriorPower.ιMulti K(p, k) _ v) ≠ 0 := by
    by_contra hcon
    have h0 : e.toLinearMap = 0 :=
      LinearMap.ext_on_range (exteriorPower.ιMulti_span K(p, k) _ M) fun v =>
        not_not.1 fun h => hcon ⟨v, h⟩
    have h1 := congrArg (fun f => f (e.symm 1)) h0
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.zero_apply] at h1
    exact one_ne_zero h1
  have hc : e' (e.symm 1) ≠ 0 := by
    rw [ne_eq, LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff]
    exact one_ne_zero
  have hlin : ∀ y, e' y = e y * e' (e.symm 1) := fun y => by
    conv_lhs => rw [← e.symm_apply_apply y]
    rw [show e.symm (e y) = e y • e.symm 1 by rw [← map_smul, smul_eq_mul, mul_one], map_smul,
      smul_eq_mul]
  have hs : WittVector.FractionRing.frobenius p k (e (exteriorPower.ιMulti K(p, k) _ v)) ≠ 0 :=
    (map_ne_zero _).2 hv
  have h2 := he' v
  rw [hlin (exteriorPower.ιMulti K(p, k) _ (Φ ∘ v)), hlin (exteriorPower.ιMulti K(p, k) _ v), he v,
    map_mul] at h2
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h2
  have key : WittVector.FractionRing.frobenius p k (e' (e.symm 1)) =
      (p : K(p, k)) ^ (-d - -d') * e' (e.symm 1) := by
    rw [zpow_sub₀ hp, div_mul_eq_mul_div, eq_div_iff (zpow_ne_zero _ hp)]
    refine mul_left_cancel₀ hs ?_
    linear_combination (-1 : K(p, k)) * h2
  have := eq_zero_of_frobenius_eq_zpow_mul hc key
  omega

/-- At the point `(L, σ)`, `σ_R = σ` extends `σ` (the hypothesis `hσ` of `E(V)`). -/
theorem frobenius_algebraMap_self (a : K(p, k)) :
    WittVector.FractionRing.frobenius p k (algebraMap K(p, k) K(p, k) a) =
      algebraMap K(p, k) K(p, k) (φ(p, k) a) :=
  rfl

section LineBundlePoint

variable (d : ℤ)

set_option hygiene false in
local notation "O_pt" => lineBundle (p := p) (k := k) (WittVector.FractionRing.frobenius p k)
  frobenius_algebraMap_self d

set_option hygiene false in
local notation "M_pt" => K(p, k) ⊗[K(p, k)] WittVector.StandardOneDimIsocrystal p k (-d)

omit [PerfectRing k p] in
/-- At the point, `O(d) = L ⊗_L L` has rank `1`. -/
theorem lineBundle_point_finrank : Module.finrank K(p, k) M_pt = 1 :=
  Module.finrank_baseChange.trans (Module.finrank_self K(p, k))

omit [PerfectRing k p] in
/-- At the point, a submodule of `O(d)` is `0` or `O(d)`. -/
theorem lineBundle_point_submodule_eq_bot_or_eq_top (S : Submodule K(p, k) M_pt) :
    S = ⊥ ∨ S = ⊤ := by
  have hrank := lineBundle_point_finrank (p := p) (k := k) d
  have : FiniteDimensional K(p, k) M_pt :=
    Module.finite_of_finrank_pos (by rw [hrank]; exact Nat.one_pos)
  have hle := S.finrank_le
  rw [hrank] at hle
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle with h | h
  · exact Or.inl (Submodule.finrank_eq_zero.1 h)
  · exact Or.inr (Submodule.eq_top_of_finrank_eq (h.trans hrank.symm))

omit [PerfectRing k p] in
/-- The step `0 ⊊ O(d)` at the point: `deg O(d) − deg 0 = d · (rk O(d) − rk 0)`. -/
theorem lineBundle_point_degree_step {S T : Submodule K(p, k) M_pt} (hS : S = ⊤) (hT : T = ⊥)
    {a b : ℤ} (ha : a = d) (hb : b = 0) :
    ((a - b : ℤ) : ℚ) =
      (d : ℚ) * ((Module.finrank K(p, k) S - Module.finrank K(p, k) T : ℤ) : ℚ) := by
  subst hS hT ha hb
  rw [finrank_top, finrank_bot, lineBundle_point_finrank]
  push_cast
  ring

omit [PerfectRing k p] in
/-- `rk O(d) − rk 0 = 1` at the point. -/
theorem lineBundle_point_finrank_sub {S T : Submodule K(p, k) M_pt} (hS : S = ⊤) (hT : T = ⊥) :
    ((Module.finrank K(p, k) S - Module.finrank K(p, k) T : ℤ) : ℚ) = 1 := by
  subst hS hT
  rw [finrank_top, finrank_bot, lineBundle_point_finrank]
  push_cast
  ring

omit [CharP k p] [PerfectRing k p] in
/-- The zero subbundle of `0 ⊊ O(d)` satisfies the semistability inequality. -/
theorem lineBundle_point_le_of_eq_bot {S T : Submodule K(p, k) M_pt} (hS : S = ⊥) (hT : T = ⊥)
    {a b : ℤ} (ha : a = 0) (hb : b = 0) :
    ((a - b : ℤ) : ℚ) ≤
      (d : ℚ) * ((Module.finrank K(p, k) S - Module.finrank K(p, k) T : ℤ) : ℚ) := by
  subst hS hT ha hb
  rw [sub_self, sub_self, Int.cast_zero, mul_zero]

/-- A subbundle equal to `0` has degree `0`. -/
theorem isOfDegree_of_eq_bot {M : Type*} [AddCommGroup M] [Module K(p, k) M] {Φ : M →+ M}
    {S : Submodule K(p, k) M} (hS : S = ⊥) (h : ∀ x ∈ S, Φ x ∈ S) :
    IsOfDegree p k (WittVector.FractionRing.frobenius p k) (M := S)
      (AddMonoidHom.restrict (M' := S.toAddSubmonoid) (N' := S.toAddSubmonoid) (f := Φ) h) 0 := by
  subst hS
  exact isOfDegree_zero_of_subsingleton _ _

/-- A subbundle equal to `0` has only degree `0`. -/
theorem eq_zero_of_isOfDegree_of_eq_bot {M : Type*} [AddCommGroup M] [Module K(p, k) M]
    {Φ : M →+ M} {S : Submodule K(p, k) M} (hS : S = ⊥) (h : ∀ x ∈ S, Φ x ∈ S) {d' : ℤ}
    (hd : IsOfDegree p k (WittVector.FractionRing.frobenius p k) (M := S)
      (AddMonoidHom.restrict (M' := S.toAddSubmonoid) (N' := S.toAddSubmonoid) (f := Φ) h) d') :
    d' = 0 :=
  isOfDegree_point_unique hd (isOfDegree_of_eq_bot hS h)

/-- At the point, `O(d)` as its own top subbundle (`Φ|_{O(d)}`) has degree `d`. -/
theorem lineBundle_point_isOfDegree_top
    (h : ∀ x ∈ (⊤ : Submodule K(p, k) M_pt), (O_pt).frob x ∈ (⊤ : Submodule K(p, k) M_pt)) :
    IsOfDegree p k (WittVector.FractionRing.frobenius p k) (M := (⊤ : Submodule K(p, k) M_pt))
      (AddMonoidHom.restrict (M' := (⊤ : Submodule K(p, k) M_pt).toAddSubmonoid)
        (N' := (⊤ : Submodule K(p, k) M_pt).toAddSubmonoid) (f := (O_pt).frob.toAddMonoidHom)
        h) d :=
  IsOfDegree.of_linearEquiv Submodule.topEquiv (fun _ => rfl) (lineBundle_isOfDegree d)

/-- A subbundle of `O(d)` equal to `O(d)` has degree `d`. -/
theorem lineBundle_point_isOfDegree_of_eq_top {S : Submodule K(p, k) M_pt} (hS : S = ⊤)
    (h : ∀ x ∈ S, (O_pt).frob x ∈ S) :
    IsOfDegree p k (WittVector.FractionRing.frobenius p k) (M := S)
      (AddMonoidHom.restrict (M' := S.toAddSubmonoid) (N' := S.toAddSubmonoid)
        (f := (O_pt).frob.toAddMonoidHom) h) d := by
  subst hS
  exact lineBundle_point_isOfDegree_top d h

/-- A subbundle of `O(d)` equal to `O(d)` has only degree `d`. -/
theorem lineBundle_point_eq_of_isOfDegree_of_eq_top {S : Submodule K(p, k) M_pt} (hS : S = ⊤)
    (h : ∀ x ∈ S, (O_pt).frob x ∈ S) {d' : ℤ}
    (hd : IsOfDegree p k (WittVector.FractionRing.frobenius p k) (M := S)
      (AddMonoidHom.restrict (M' := S.toAddSubmonoid) (N' := S.toAddSubmonoid)
        (f := (O_pt).frob.toAddMonoidHom) h) d') : d' = d :=
  isOfDegree_point_unique hd (lineBundle_point_isOfDegree_of_eq_top d hS h)

/-- At the point `(L, σ)`, `O(d)` is semistable of slope `d`: it has the HN filtration
`0 ⊊ O(d)` of length `1` with slope `d`. -/
theorem lineBundle_point_exists_hn :
    ∃ F : HarderNarasimhanFiltration (p := p) (k := k) (WittVector.FractionRing.frobenius p k)
      (O_pt), F.length = 1 ∧ ∀ i, F.slope i = d := by
  have : Nontrivial M_pt :=
    Module.nontrivial_of_finrank_pos (by rw [lineBundle_point_finrank]; exact Nat.one_pos)
  refine ⟨{ length := 1
            step := ![⊥, ⊤]
            strictMono := Fin.strictMono_iff_lt_succ.2 fun i => by
              fin_cases i
              exact bot_lt_top
            step_zero := rfl
            step_last := rfl
            frob_mem := fun i x hx => by
              fin_cases i
              · rw [(Submodule.mem_bot _).1 hx, map_zero]
                exact zero_mem _
              · exact Submodule.mem_top
            projective := fun _ => inferInstance
            degree := ![0, d]
            isOfDegree := fun i => by
              fin_cases i
              · exact isOfDegree_of_eq_bot rfl _
              · exact lineBundle_point_isOfDegree_of_eq_top d rfl _
            slope := fun _ => d
            slope_strictAnti := fun i j hij => absurd hij (Subsingleton.elim i j ▸ lt_irrefl i)
            degree_succ := fun i => by
              fin_cases i
              exact lineBundle_point_degree_step d rfl rfl rfl rfl
            semistable := fun i F hF _ _ _ d' hd' => by
              fin_cases i
              rcases lineBundle_point_submodule_eq_bot_or_eq_top d F with hb | ht
              · exact lineBundle_point_le_of_eq_bot d hb rfl
                  (eq_zero_of_isOfDegree_of_eq_bot hb hF hd') rfl
              · exact le_of_eq (lineBundle_point_degree_step d ht rfl
                  (lineBundle_point_eq_of_isOfDegree_of_eq_top d ht hF hd') rfl) },
    rfl, fun _ => rfl⟩

/-- Non-instance: at the point `(L, σ)`, no HN filtration of `O(d)` has a slope `≠ d`
(each step `E_i ⊊ E_{i+1}` is `0 ⊊ O(d)`, with degrees `0` and `d`). -/
theorem lineBundle_point_hn_slope
    (F : HarderNarasimhanFiltration (p := p) (k := k) (WittVector.FractionRing.frobenius p k)
      (O_pt)) (i : Fin F.length) : F.slope i = d := by
  have hlt := F.strictMono (Fin.castSucc_lt_succ (i := i))
  have hcs : F.step i.castSucc = ⊥ :=
    (lineBundle_point_submodule_eq_bot_or_eq_top d _).resolve_right fun h => by
      rw [h] at hlt; exact not_top_lt hlt
  have hs : F.step i.succ = ⊤ :=
    (lineBundle_point_submodule_eq_bot_or_eq_top d _).resolve_left fun h => by
      rw [h] at hlt; exact not_lt_bot hlt
  have h := F.degree_succ i
  rw [lineBundle_point_finrank_sub d hs hcs, mul_one,
    lineBundle_point_eq_of_isOfDegree_of_eq_top d hs _ (F.isOfDegree i.succ),
    eq_zero_of_isOfDegree_of_eq_bot hcs _ (F.isOfDegree i.castSucc), sub_zero] at h
  exact h.symm

end LineBundlePoint

section GBundle

open ComplementaryLemmas Published2.GroupFunctor MonoidalCategory

/-- A finite-dimensional representation given by its actions on the modules `R ⊗ V`. -/
def finRepOf {F : Type} [Field F] {G : CommAlgCat.{0} F ⥤ GrpCat.{0}} {V : Type} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (ρ : AlgebraicGroup.Representation G V) : FinRep G where
  obj := ⟨V, representationOfEnd (fun R => (Units.coeHom _).comp (ρ.act R)) fun f g v => by
    have h := ρ.natural f g (1 ⊗ₜ v)
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] at h
    exact h⟩
  property := ⟨(inferInstance : Module.Finite F V), (inferInstance : Module.Projective F V)⟩

variable {G : CommAlgCat.{0} L₀ ⥤ GrpCat.{0}}

/-- At the point (`R = L`, `ι = id`), `E_b` is the isocrystal with `G`-structure `N_b`. -/
theorem GBundle.ofElement_point_frob (b : G.obj (CommAlgCat.of L₀ K(p, k))) {V : Type}
    [AddCommGroup V] [Module L₀ V] [FiniteDimensional L₀ V] (ρ : AlgebraicGroup.Representation G V)
    (x : K(p, k) ⊗[L₀] V) :
    ((GBundle.ofElement (WittVector.FractionRing.frobeniusAlgEquiv p k) (AlgHom.id L₀ K(p, k))
      (fun _ => rfl) b).obj (finRepOf ρ)).phi.frob x =
      @DFunLike.coe (K(p, k) ⊗[L₀] V ≃ᶠˡ[p, k] K(p, k) ⊗[L₀] V)
        (K(p, k) ⊗[L₀] V) (fun _ => K(p, k) ⊗[L₀] V)
        (@EquivLike.toFunLike _ _ _ (DFinsupp.instEquivLikeLinearEquiv _ _ _))
        (WittVector.GIsocrystal.frobeniusOfElement b ρ) x := by
  change (ρ.act (CommAlgCat.of L₀ K(p, k)) ((G.map (CommAlgCat.ofHom (AlgHom.id L₀ K(p, k)))).hom
    b)).1 _ = _
  rw [CommAlgCat.ofHom_id, CategoryTheory.Functor.map_id]
  rfl

variable {R : Type} [CommRing R] [Algebra L₀ R] {σR : R ≃ₐ[L₀] R} {ι : K(p, k) →ₐ[L₀] R}
  {hι : ∀ a, σR (ι a) = ι (φ(p, k) a)}

/-- A `G`-bundle takes the unit representation to the trivial line bundle `(R, σ_R)`. -/
theorem GBundle.nonempty_iso_obj_unit (B : GBundle p k G R σR) :
    Nonempty (𝟙_ (PhiBundle σR) ≅ B.obj (𝟙_ (FinRep G))) :=
  ⟨Functor.Monoidal.εIso B.toFunctor⟩

/-- `E_1` is the trivial `G`-bundle: `Φ(r ⊗ v) = σ_R(r) ⊗ v`. -/
theorem GBundle.ofElement_one_tmul (V : FinRep G) (r : R) (v : V.obj) :
    ((GBundle.ofElement σR ι hι (1 : G.obj (CommAlgCat.of L₀ K(p, k)))).obj V).phi.frob
      (r ⊗ₜ[L₀] v) = σR r ⊗ₜ[L₀] v := by
  change V.obj.act (CommAlgCat.of L₀ R) ((G.map (CommAlgCat.ofHom ι)).hom 1) (σR r ⊗ₜ v) = _
  rw [map_one, map_one, Module.End.one_apply]

variable (G) in
/-- The automorphism `σ` of `G(L)`. -/
abbrev sigma : G.obj (CommAlgCat.of L₀ K(p, k)) →* G.obj (CommAlgCat.of L₀ K(p, k)) :=
  pointAut G (WittVector.FractionRing.frobeniusAlgEquiv p k)

include hι in
/-- The embedding `G(L) → G(R)` commutes with the Frobenius automorphisms. -/
theorem pointAut_embedding (g : G.obj (CommAlgCat.of L₀ K(p, k))) :
    pointAut G σR ((G.map (CommAlgCat.ofHom ι)).hom g) =
      (G.map (CommAlgCat.ofHom ι)).hom (sigma G g) := by
  have h : CommAlgCat.ofHom ι ≫ CommAlgCat.ofHom σR.toAlgHom = CommAlgCat.ofHom
      (WittVector.FractionRing.frobeniusAlgEquiv p k).toAlgHom ≫ CommAlgCat.ofHom ι := by
    ext a
    exact hι a
  rw [← GrpCat.comp_apply, ← GrpCat.comp_apply, ← Functor.map_comp, ← Functor.map_comp, h]

/-- A point `g` of `G(L)` with `g b = b' σ(g)` is a morphism of `G`-bundles from `E_b` to `E_b'`. -/
def GBundle.ofElementHom {b b' g : G.obj (CommAlgCat.of L₀ K(p, k))} (h : g * b = b' * sigma G g) :
    GBundle.ofElement σR ι hι b ⟶ GBundle.ofElement σR ι hι b' :=
  have h' : (G.map (CommAlgCat.ofHom ι)).hom g * (G.map (CommAlgCat.ofHom ι)).hom b =
      (G.map (CommAlgCat.ofHom ι)).hom b' * pointAut G σR ((G.map (CommAlgCat.ofHom ι)).hom g) := by
    rw [pointAut_embedding (hι := hι), ← map_mul, h, map_mul]
  { toNatTrans := pointBundleHom h'
    isMonoidal := inferInstanceAs (pointBundleHom h').IsMonoidal }

/-- `E_b` depends only on the class of `b` under `σ`-conjugation: a point `g` of `G(L)` with
`g b = b' σ(g)` is an isomorphism of the `G`-bundles `E_b` and `E_b'`. -/
def GBundle.ofElementIso {b b' g : G.obj (CommAlgCat.of L₀ K(p, k))} (h : g * b = b' * sigma G g) :
    GBundle.ofElement σR ι hι b ≅ GBundle.ofElement σR ι hι b' where
  hom := ofElementHom h
  inv := ofElementHom (g := g⁻¹) (by
    rw [map_inv, eq_mul_inv_iff_mul_eq, mul_assoc, ← h, inv_mul_cancel_left])
  hom_inv_id := ComplementaryLemmas.GBundle.hom_ext (NatTrans.ext (funext fun V => PhiBundle.hom_ext
    (act_mul_eq_one V.obj (c := (G.map (CommAlgCat.ofHom ι)).hom g⁻¹)
      (d := (G.map (CommAlgCat.ofHom ι)).hom g) (by rw [← map_mul, inv_mul_cancel, map_one]))))
  inv_hom_id := ComplementaryLemmas.GBundle.hom_ext (NatTrans.ext (funext fun V => PhiBundle.hom_ext
    (act_mul_eq_one V.obj (c := (G.map (CommAlgCat.ofHom ι)).hom g)
      (d := (G.map (CommAlgCat.ofHom ι)).hom g⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one]))))

/-- The `G`-bundles of `b` and of `g b σ(g)⁻¹` are isomorphic. -/
theorem GBundle.ofElement_conj (b g : G.obj (CommAlgCat.of L₀ K(p, k))) :
    Nonempty (GBundle.ofElement σR ι hι b ≅
      GBundle.ofElement σR ι hι (g * b * (sigma G g)⁻¹)) :=
  ⟨ofElementIso (inv_mul_cancel_right _ _).symm⟩

end GBundle

section MultiplicativeGroup

open ComplementaryLemmas Published2.GroupFunctor MonoidalCategory

/-- A `𝔾_m`-bundle is a line bundle: its value at a character is an invertible module. -/
theorem GBundle.invertible_obj_character {R : Type} [CommRing R] [Algebra L₀ R] {σR : R ≃ₐ[L₀] R}
    (B : GBundle p k (unitsFunctor L₀) R σR) (n : ℤ) :
    Module.Invertible R (B.obj (characterLine L₀ n)).carrier :=
  .left <| Iso.toLinearEquiv <| (PhiBundle.forget σR).mapIso <|
    Functor.Monoidal.μIso B.toFunctor (characterLine L₀ n) (characterLine L₀ (-n)) ≪≫
      B.mapIso (characterLineTensor n (-n) ≪≫ eqToIso (congrArg _ (add_neg_cancel n)) ≪≫
        characterLineZero.symm) ≪≫ (Functor.Monoidal.εIso B.toFunctor).symm

variable (p k) in
/-- `p` as a unit of `L = K(p, k)`, the element `b = p ∈ 𝔾_m(L)`. -/
def primeUnit : (unitsFunctor L₀).obj (CommAlgCat.of L₀ K(p, k)) :=
  (Units.mk0 (p : K(p, k)) (WittVector.FractionRing.p_nonzero p k) : (K(p, k))ˣ)

section LineBundle

variable {R : Type} [CommRing R] [Algebra K(p, k) R] (σR : R ≃ₐ[L₀] R)
  (hσ : ∀ a, σR (algebraMap K(p, k) R a) = algebraMap K(p, k) R (φ(p, k) a))

/-- Under `R ⊗ L₀ ≅ R` the Frobenius of `E_b`, `b = p^n`, on the standard representation is
`p^n σ_R`. -/
theorem GBundle.ofElement_character_frob_rid (n : ℤ) (x : R ⊗[L₀] L₀) :
    AlgebraTensorModule.rid L₀ R R (((GBundle.ofElement σR (IsScalarTower.toAlgHom L₀ K(p, k) R) hσ
      (primeUnit p k ^ n)).obj (characterLine L₀ 1)).phi.frob x) =
      algebraMap K(p, k) R ((p : K(p, k)) ^ n) * σR (AlgebraTensorModule.rid L₀ R R x) := by
  have h1 : ∀ x : R ⊗[L₀] L₀, AlgebraTensorModule.rid L₀ R R (frobeniusTensor σR L₀ x) =
      σR (AlgebraTensorModule.rid L₀ R R x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r a =>
      rw [frobeniusTensor_tmul, AlgebraTensorModule.rid_tmul, AlgebraTensorModule.rid_tmul,
        map_smul]
  have h2 : ((((unitsFunctor L₀).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom L₀ K(p, k) R))).hom
      (primeUnit p k ^ n) ^ (1 : ℤ) : Rˣ) : R) = algebraMap K(p, k) R ((p : K(p, k)) ^ n) := by
    rw [zpow_one]
    change algebraMap K(p, k) R (((Units.mk0 (p : K(p, k)) _ ^ n : (K(p, k))ˣ)) : K(p, k)) = _
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]
  rw [← h1, ← smul_eq_mul, ← map_smul, ← h2]
  rfl

/-- For `G = 𝔾_m` and `b = p^{-d}` the `G`-bundle `E_b` takes the standard representation to the
line bundle `O(d)`. -/
theorem GBundle.ofElement_character_equiv_lineBundle (d : ℤ) :
    ∃ e : ((GBundle.ofElement σR (IsScalarTower.toAlgHom L₀ K(p, k) R) hσ
        (primeUnit p k ^ (-d))).obj (characterLine L₀ 1)).carrier ≃ₗ[R]
          R ⊗[K(p, k)] WittVector.StandardOneDimIsocrystal p k (-d),
      ∀ x, e (((GBundle.ofElement σR (IsScalarTower.toAlgHom L₀ K(p, k) R) hσ
        (primeUnit p k ^ (-d))).obj (characterLine L₀ 1)).phi.frob x) =
          (lineBundle σR.toRingEquiv hσ d).frob (e x) := by
  let e₁ : R ⊗[L₀] L₀ ≃ₗ[R] R := AlgebraTensorModule.rid L₀ R R
  let e₂ : R ⊗[K(p, k)] WittVector.StandardOneDimIsocrystal p k (-d) ≃ₗ[R] R :=
    AlgebraTensorModule.rid K(p, k) R R
  refine ⟨e₁ ≪≫ₗ e₂.symm, fun x => e₂.injective ?_⟩
  have h := lineBundle_frob_rid σR.toRingEquiv hσ d (e₂.symm (e₁ x))
  refine ((e₂.apply_symm_apply _).trans
    (GBundle.ofElement_character_frob_rid σR hσ (-d) x)).trans (Eq.trans ?_ h.symm)
  exact congrArg (fun t => algebraMap K(p, k) R ((p : K(p, k)) ^ (-d)) * σR t)
    (e₂.apply_symm_apply (e₁ x)).symm

end LineBundle

variable (p k) in
/-- The `𝔾_m`-bundle `E_b`, `b = p^n`, at the point `(L, σ)`. -/
abbrev primePowerBundle (n : ℤ) : GBundle p k (unitsFunctor L₀) K(p, k)
    (WittVector.FractionRing.frobeniusAlgEquiv p k) :=
  GBundle.ofElement _ (IsScalarTower.toAlgHom L₀ K(p, k) K(p, k)) (fun _ => rfl) (primeUnit p k ^ n)

/-- At the point, the `𝔾_m`-bundles `E_{p^m}` and `E_{p^n}` are isomorphic only if `m = n`. -/
theorem eq_of_primePowerBundle_iso {m n : ℤ}
    (h : Nonempty (primePowerBundle p k m ≅ primePowerBundle p k n)) : m = n := by
  obtain ⟨α⟩ := h
  let e : K(p, k) ⊗[L₀] L₀ ≃ₗ[K(p, k)] K(p, k) := AlgebraTensorModule.rid L₀ K(p, k) K(p, k)
  let f : K(p, k) ⊗[L₀] L₀ →ₗ[K(p, k)] K(p, k) ⊗[L₀] L₀ :=
    ComplementaryLemmas.GBundle.Hom.app α.hom (characterLine L₀ 1)
  let g : K(p, k) ⊗[L₀] L₀ →ₗ[K(p, k)] K(p, k) ⊗[L₀] L₀ :=
    ComplementaryLemmas.GBundle.Hom.app α.inv (characterLine L₀ 1)
  have hgf : ∀ x, g (f x) = x := fun x => LinearMap.congr_fun (congrArg
    (fun β => ComplementaryLemmas.GBundle.Hom.app β (characterLine L₀ 1)) α.hom_inv_id) x
  have hf : ∀ x, e (f x) = e x * e (f (e.symm 1)) := fun x => by
    rw [← smul_eq_mul, ← map_smul, ← map_smul, ← map_smul, smul_eq_mul, mul_one,
      LinearEquiv.symm_apply_apply]
  have hu : e (f (e.symm 1)) ≠ 0 := fun h => by
    have h1 := hgf (e.symm 1)
    rw [(LinearEquiv.map_eq_zero_iff e).1 h, map_zero] at h1
    exact one_ne_zero ((LinearEquiv.map_eq_zero_iff e.symm).1 h1.symm)
  have hφ : ∀ (l : ℤ) (x : K(p, k) ⊗[L₀] L₀),
      e (((primePowerBundle p k l).obj (characterLine L₀ 1)).phi.frob x) =
        (p : K(p, k)) ^ l * WittVector.FractionRing.frobenius p k (e x) := fun l x =>
    GBundle.ofElement_character_frob_rid (WittVector.FractionRing.frobeniusAlgEquiv p k)
      (fun _ => rfl) l x
  have key := ((hf _).symm.trans (congrArg e ((α.hom.toNatTrans.app (characterLine L₀ 1)).2
    (e.symm 1)))).trans (hφ n _)
  rw [hφ, LinearEquiv.apply_symm_apply, map_one, mul_one] at key
  have hp : (p : K(p, k)) ≠ 0 := WittVector.FractionRing.p_nonzero p k
  refine sub_eq_zero.1 (eq_zero_of_frobenius_eq_zpow_mul hu (m := m - n) ?_)
  rw [zpow_sub₀ hp, div_mul_eq_mul_div, key, mul_div_cancel_left₀ _ (zpow_ne_zero n hp)]
  rfl

/-- A Galois cover `S` of `R` with group `Γ` and a homomorphism `c : Γ → G(L₀)` give a `G`-bundle:
its value at a representation `V` is the module of invariants of `S ⊗ V` under `Γ`. -/
def GBundle.ofGaloisCover {G : CommAlgCat.{0} L₀ ⥤ GrpCat.{0}} {Γ : Type} [Group Γ] [Fintype Γ]
    [NeZero (Fintype.card Γ : L₀)] (c : Γ →* G.obj (CommAlgCat.of L₀ L₀)) {R S : Type} [CommRing R]
    [CommRing S] [Algebra L₀ R] [Algebra L₀ S] [Algebra R S] [IsScalarTower L₀ R S]
    [MulSemiringAction Γ S] [SMulCommClass Γ R S] (hS : GaloisTwist.IsGaloisCover Γ R S)
    (σR : R ≃ₐ[L₀] R) (σS : S ≃ₐ[L₀] S) (hσ : ∀ (γ : Γ) s, σS (γ • s) = γ • σS s)
    (hR : ∀ r, σS (algebraMap R S r) = algebraMap R S (σR r)) : GBundle p k G R σR where
  toFunctor := GaloisTwist.twistFunctor c hS σR σS hσ hR
  exact := GaloisTwist.twistFunctor_exact c hS σR σS hσ hR

variable (p k) in
/-- The `𝔾_m`-bundle on the quotient of the conic `y² = p (x² - 1)` by its involution that the
double cover by the conic gives. -/
def conicBundle : GBundle p k (unitsFunctor L₀) (Conic.Even (p : K(p, k)))
    (Conic.evenFrobenius _ (GaloisTwist.frobenius_prime p k)) :=
  .ofGaloisCover (GaloisTwist.signUnit _)
    (Conic.isGaloisCover (WittVector.FractionRing.p_nonzero p k)) _
    (Conic.frobenius _ (GaloisTwist.frobenius_prime p k)) (fun _ _ => Conic.frobenius_smul _ _ _ _)
    (fun _ => rfl)

/-- The vector bundles that a `G`-bundle attaches to representations need not be free modules. -/
theorem exists_obj_not_free : ∃ (R : Type) (_ : CommRing R) (_ : Algebra L₀ R)
    (σR : R ≃ₐ[L₀] R) (B : GBundle p k (unitsFunctor L₀) R σR) (V : FinRep (unitsFunctor L₀)),
    ¬ Module.Free R (B.obj V).carrier :=
  ⟨_, _, _, _, conicBundle p k, characterLine L₀ 1, GaloisTwist.not_free_conicFunctor p k⟩

end MultiplicativeGroup

end Perfect

end FarguesFontaine
