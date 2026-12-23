import Canon.AlgebraicTopology.Chromatic.RavenelWilson
import Mathlib.NumberTheory.Padics.RingHoms

-- The tests marked `private` are kept out of the symbol-frequency table that Lean builds when
-- it writes the `.olean` (a walk over the statement of every public theorem, without sharing):
-- on their statements that walk lasts minutes.

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory IsLocalRing CommCocommBialgCat
open scoped TensorProduct

section Plumbing

/-- The unit of a commutative bialgebra lies in every Hopf kernel `H[N]`. -/
theorem Bialgebra.one_mem_torsionKernel (κ : Type w) (H : Type w) [Field κ] [CommRing H]
    [Bialgebra κ H] (N : ℕ) : (1 : H) ∈ Bialgebra.torsionKernel κ H N := by
  rw [Bialgebra.torsionKernel, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero,
    LinearMap.comp_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    _root_.TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply, map_one]
  rfl

/-- A one-dimensional algebra over a field is spanned by `1`. -/
theorem exists_smul_one_eq_of_finrank_eq_one {κ H : Type w} [Field κ] [Ring H] [Algebra κ H]
    (h : Module.finrank κ H = 1) (x : H) : ∃ c : κ, c • (1 : H) = x := by
  have h1 : (1 : H) ≠ 0 := fun h1 => by
    have : Subsingleton H := subsingleton_of_zero_eq_one h1.symm
    rw [Module.finrank_zero_of_subsingleton] at h
    exact zero_ne_one h
  exact (finrank_eq_one_iff_of_nonzero' (1 : H) h1).1 h x

namespace Padic

/-- `p⁻¹ ∉ ℤ_p`. -/
theorem zpow_neg_one_notMem_subring (p : ℕ) [Fact p.Prime] :
    (p : ℚ_[p]) ^ (-((1 : ℕ) : ℤ)) ∉ PadicInt.subring p := by
  rw [PadicInt.mem_subring_iff, Padic.norm_p_zpow, Nat.cast_one, neg_neg, zpow_one, not_le]
  exact_mod_cast (Fact.out : p.Prime).one_lt

/-- A multiple `n p⁻ᵗ` of `p⁻ᵗ` is zero in `ℚ_p/ℤ_p` exactly if `pᵗ` divides `n`. -/
theorem zsmul_mk_zpow_eq_zero_iff (p : ℕ) [Fact p.Prime] (t : ℕ) (n : ℤ) :
    n • (QuotientAddGroup.mk ((p : ℚ_[p]) ^ (-(t : ℤ))) :
      ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) = 0 ↔ (p ^ t : ℤ) ∣ n := by
  have hp : (0 : ℝ) < (p : ℝ) ^ t := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) t
  rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff]
  show n • (p : ℚ_[p]) ^ (-(t : ℤ)) ∈ PadicInt.subring p ↔ _
  rw [PadicInt.mem_subring_iff, zsmul_eq_mul, norm_mul, Padic.norm_p_zpow, neg_neg, zpow_natCast,
    ← le_div_iff₀ hp, one_div, ← zpow_natCast, ← zpow_neg]
  exact Padic.norm_int_le_pow_iff_dvd n t

/-- Every element of `ℚ_p/ℤ_p` is an integer multiple of some `p⁻ᵗ` (for `x ∈ ℚ_p` with
`pᵗ x ∈ ℤ_p`, take `a ≡ pᵗ x mod pᵗ`). -/
theorem quotient_exists_eq_zsmul (p : ℕ) [Fact p.Prime]
    (q : ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) : ∃ (t : ℕ) (a : ℤ),
      q = a • (QuotientAddGroup.mk ((p : ℚ_[p]) ^ (-(t : ℤ))) :
        ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) := by
  induction q using QuotientAddGroup.induction_on with
  | H x =>
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt ‖x‖ hp
  have hy : ‖(p : ℚ_[p]) ^ t * x‖ ≤ 1 := by
    rw [norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast,
      inv_mul_le_iff₀ (pow_pos (by positivity) t), mul_one]
    exact ht.le
  set y : ℤ_[p] := ⟨(p : ℚ_[p]) ^ t * x, hy⟩
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec t y)
  refine ⟨t, (PadicInt.appr y t : ℤ), ?_⟩
  rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq, zsmul_eq_mul]
  have hz' : ((z : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ t = (p : ℚ_[p]) ^ t * x -
      (PadicInt.appr y t : ℚ_[p]) := by
    simpa only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, PadicInt.coe_sub] using
      congrArg (fun w : ℤ_[p] => (w : ℚ_[p])) hz
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h : -x + ((PadicInt.appr y t : ℤ) : ℚ_[p]) * (p : ℚ_[p]) ^ (-(t : ℤ)) = -(z : ℚ_[p]) := by
    rw [zpow_neg, zpow_natCast, Int.cast_natCast]
    field_simp
    linear_combination hz'
  rw [h]
  exact (PadicInt.subring p).neg_mem z.2

end Padic

/-- Two additive maps out of `N ⊗[ℤ] Q` that are `R`-equivariant for the `R`-action through `N`
agree once they agree on `y ⊗ g t` for `y` in an `R`-spanning set and `g t` generating `Q` over
`ℤ` (every `q` is some `a • g t`). -/
theorem TensorProduct.addMonoidHom_ext_of_span {R N Q A : Type*} [CommRing R] [AddCommGroup N]
    [Module R N] [AddCommGroup Q] [AddCommGroup A] (act : R → A → A) {s : Set N}
    (hs : Submodule.span R s = ⊤) (g : ℕ → Q) (hg : ∀ q, ∃ (t : ℕ) (a : ℤ), q = a • g t)
    (θ₁ θ₂ : N ⊗[ℤ] Q →+ A) (h₁ : ∀ (c : R) z, θ₁ (c • z) = act c (θ₁ z))
    (h₂ : ∀ (c : R) z, θ₂ (c • z) = act c (θ₂ z))
    (h : ∀ t y, y ∈ s → θ₁ (y ⊗ₜ g t) = θ₂ (y ⊗ₜ g t)) : θ₁ = θ₂ := by
  have key : ∀ (t : ℕ) (z : N), θ₁ (z ⊗ₜ g t) = θ₂ (z ⊗ₜ g t) := by
    intro t z
    have hz : z ∈ Submodule.span R s := hs ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem x hx => exact h t x hx
    | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]
    | add x y _ _ hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
    | smul c x _ hx => rw [← TensorProduct.smul_tmul', h₁, h₂, hx]
  refine AddMonoidHom.ext fun w => ?_
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul z q =>
    obtain ⟨t, a, rfl⟩ := hg q
    rw [← TensorProduct.smul_tmul, key]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The Hopf kernel of `[1] = id` consists of the scalars (`Δx = x ⊗ 1 ⇒ x = ε(x)·1`). -/
theorem Bialgebra.torsionKernel_one_eq_algebraMap {κ : Type w} [Field κ] {H : Type w} [CommRing H]
    [Bialgebra κ H] (x : H) (hx : x ∈ Bialgebra.torsionKernel κ H 1) :
    x = algebraMap κ H (Coalgebra.counit x) := by
  rw [Bialgebra.torsionKernel, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, pow_one] at hx
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_id,
    TensorProduct.map_id, LinearMap.id_apply, LinearMap.flip_apply, TensorProduct.mk_apply] at hx
  have h := congrArg (fun z => TensorProduct.lid κ H (LinearMap.rTensor H Coalgebra.counit z)) hx
  simp only [Coalgebra.rTensor_counit_comul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
    one_smul] at h
  rw [Algebra.algebraMap_eq_smul_one]
  exact h

end Plumbing

section Algebra

variable {p : ℕ} [Fact p.Prime] {κ : Type w} [Field κ] [CharP κ p] [PerfectRing κ p]
  {H : Type w} [CommRing H] [Bialgebra κ H]

namespace HopfAlgebra.DieudonneModule

/-- `M` (the Tate module of `DM(H)`): the level-`0` term of every element vanishes
(`DM(H[p⁰]) = 0`). -/
theorem tateModule_apply_zero (x : ℕ → HopfAlgebra.DieudonneModule p κ H)
    (hx : x ∈ HopfAlgebra.DieudonneModule.tateModule H) : x 0 = 0 := by
  have h : ∀ t, (p : WittVector p κ) ^ t • x t = 0 ∧ (p : WittVector p κ) • x (t + 1) = x t := hx
  simpa only [pow_zero, one_smul] using (h 0).1

/-- `M`: the tower maps are multiplication by `p`, so `x_t = pˢ x_{t+s}`. -/
theorem tateModule_apply_eq_pow_smul (x : ℕ → HopfAlgebra.DieudonneModule p κ H)
    (hx : x ∈ HopfAlgebra.DieudonneModule.tateModule H) (t s : ℕ) :
    x t = (p : WittVector p κ) ^ s • x (t + s) := by
  have h : ∀ t, (p : WittVector p κ) ^ t • x t = 0 ∧ (p : WittVector p κ) • x (t + 1) = x t := hx
  induction s with
  | zero => rw [pow_zero, one_smul, add_zero]
  | succ s ih => rw [ih, ← (h (t + s)).2, smul_smul, ← pow_succ]; rfl

/-- `M` is the limit of the tower: a compatible system `(y_t)` in `DM(H)` (`pᵗ y_t = 0` and
`p y_{t+1} = y_t`) is an element of `M` with components `y_t` (the existence half of the universal
property; false for a carrier that is `⊥`). -/
theorem tateModule_exists_of_compatible (y : ℕ → HopfAlgebra.DieudonneModule p κ H)
    (h0 : ∀ t, (p : WittVector p κ) ^ t • y t = 0)
    (h1 : ∀ t, (p : WittVector p κ) • y (t + 1) = y t) :
    ∃ x : HopfAlgebra.DieudonneModule.tateModule (p := p) (κ := κ) H, ∀ t, x.1 t = y t :=
  ⟨⟨y, fun t => ⟨h0 t, h1 t⟩⟩, fun _ => rfl⟩

/-- `F` on `M` commutes with `p` (`F(p x) = p F(x)`, as `φ(p) = p`): it is compatible with the
`W(κ)`-structure along the tower. -/
theorem tateFrobenius_natCast_smul
    (x : HopfAlgebra.DieudonneModule.tateModule (p := p) (κ := κ) H) :
    tateFrobenius H ((p : WittVector p κ) • x) = (p : WittVector p κ) • tateFrobenius H x :=
  Subtype.ext <| funext fun t => by
    show HopfAlgebra.DieudonneModule.frobenius p κ H ((p : WittVector p κ) • x.1 t) =
      (p : WittVector p κ) • HopfAlgebra.DieudonneModule.frobenius p κ H (x.1 t)
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, Nat.cast_smul_eq_nsmul]

/-- `V` on `M` commutes with `p` (`V(p x) = p V(x)`, as `φ⁻¹(p) = p`): it is compatible with the
`W(κ)`-structure along the tower. -/
theorem tateVerschiebung_natCast_smul
    (x : HopfAlgebra.DieudonneModule.tateModule (p := p) (κ := κ) H) :
    tateVerschiebung H ((p : WittVector p κ) • x) = (p : WittVector p κ) • tateVerschiebung H x :=
  Subtype.ext <| funext fun t => by
    show HopfAlgebra.DieudonneModule.verschiebung p κ H ((p : WittVector p κ) • x.1 t) =
      (p : WittVector p κ) • HopfAlgebra.DieudonneModule.verschiebung p κ H (x.1 t)
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, Nat.cast_smul_eq_nsmul]

/-- `F` on `M` is the Frobenius `F(x) = xᵖ` of `DM(H)` at each level (not the Verschiebung). -/
theorem tateFrobenius_apply (x : HopfAlgebra.DieudonneModule.tateModule (p := p) (κ := κ) H)
    (t : ℕ) : (tateFrobenius H x).1 t = HopfAlgebra.DieudonneModule.frobenius p κ H (x.1 t) :=
  rfl

/-- `V` on `M` is the Verschiebung of `DM(H)` at each level (not the Frobenius). -/
theorem tateVerschiebung_apply (x : HopfAlgebra.DieudonneModule.tateModule (p := p) (κ := κ) H)
    (t : ℕ) :
    (tateVerschiebung H x).1 t = HopfAlgebra.DieudonneModule.verschiebung p κ H (x.1 t) :=
  rfl

variable {H' : Type w} [CommRing H'] [Bialgebra κ H']

/-- Naturality of `F` on `M` along a bialgebra map `f : H → H'`: at each level,
`DM(f)(F x_t) = F(DM(f) x_t)` (not true of an arbitrary additive endomorphism of `M`). -/
theorem tateFrobenius_map (f : H →ₐc[κ] H')
    (x : HopfAlgebra.DieudonneModule.tateModule (p := p) (κ := κ) H) (t : ℕ) :
    HopfAlgebra.DieudonneModule.map p κ H f ((tateFrobenius H x).1 t) =
      HopfAlgebra.DieudonneModule.frobenius p κ H'
        (HopfAlgebra.DieudonneModule.map p κ H f (x.1 t)) := by
  show HopfAlgebra.DieudonneModule.map p κ H f
    (HopfAlgebra.DieudonneModule.frobenius p κ H (x.1 t)) = _
  induction x.1 t using AddCommGroup.DirectLimit.induction_on with
  | ih n y =>
    simp only [HopfAlgebra.DieudonneModule.frobenius, HopfAlgebra.DieudonneModule.map,
      HopfAlgebra.DieudonneModule.ofLevels, HopfAlgebra.DieudonneModule.lift,
      HopfAlgebra.DieudonneModule.of, AddCommGroup.DirectLimit.lift_of, AddMonoidHom.comp_apply]
    rfl

/-- Naturality of `V` on `M` along a bialgebra map `f : H → H'`: at each level,
`DM(f)(V x_t) = V(DM(f) x_t)` (not true of an arbitrary additive endomorphism of `M`). -/
theorem tateVerschiebung_map (f : H →ₐc[κ] H')
    (x : HopfAlgebra.DieudonneModule.tateModule (p := p) (κ := κ) H) (t : ℕ) :
    HopfAlgebra.DieudonneModule.map p κ H f ((tateVerschiebung H x).1 t) =
      HopfAlgebra.DieudonneModule.verschiebung p κ H'
        (HopfAlgebra.DieudonneModule.map p κ H f (x.1 t)) := by
  show HopfAlgebra.DieudonneModule.map p κ H f
    (HopfAlgebra.DieudonneModule.verschiebung p κ H (x.1 t)) = _
  induction x.1 t using AddCommGroup.DirectLimit.induction_on with
  | ih n y =>
    simp only [HopfAlgebra.DieudonneModule.verschiebung, HopfAlgebra.DieudonneModule.map,
      HopfAlgebra.DieudonneModule.ofLevels, HopfAlgebra.DieudonneModule.lift,
      HopfAlgebra.DieudonneModule.of, AddCommGroup.DirectLimit.lift_of, AddMonoidHom.comp_apply]
    rfl

end HopfAlgebra.DieudonneModule

end Algebra

section Extended

variable {p : ℕ} [Fact p.Prime] {κ : Type w} [Field κ] [CharP κ p] [PerfectRing κ p]
  (𝓓 : DieudonneRing.ExtendedDieudonne p κ)

/-- `DM_+` on a connected Hopf algebra: `F V = p` on `DM(H)`, read through `DM_+(H) = DM(H)`. -/
theorem DieudonneRing.ExtendedDieudonne.frobenius_verschiebung (H : PNilpotentHopfCat κ p)
    (hH : Bialgebra.IsConnected κ H.obj.obj.obj) (x : 𝓓.functor.obj H) :
    HopfAlgebra.DieudonneModule.frobenius p κ _
      (HopfAlgebra.DieudonneModule.verschiebung p κ _ (𝓓.connectedEquiv H hH x)) =
      p • 𝓓.connectedEquiv H hH x := by
  rw [← 𝓓.connectedEquiv_V, ← 𝓓.connectedEquiv_F, smul_smul, DieudonneRing.F_mul_V,
    Nat.cast_smul_eq_nsmul, map_nsmul]

end Extended

section Connected

variable {p : ℕ} [Fact p.Prime] {κ : Type w} [Field κ] [CharP κ p] [PerfectRing κ p]
  (𝓓 : DieudonneRing.ExtendedDieudonne p κ) (H : PNilpotentHopfCat κ p)
  (hH : Bialgebra.IsConnected κ H.obj.obj.obj)

include 𝓓 hH

namespace HopfAlgebra.DieudonneModule

/-- `F` on `M` is `φ`-semilinear for a connected `H`: `F(c x) = φ(c) F(x)`, read through
`DM_+(H) = DM(H)` and `F λ = φ(λ) F` in `D_κ` (false for the identity, for `V`, and for a
`W(κ)`-linear endomorphism of `M` wherever `φ ≠ id`). -/
theorem tateFrobenius_smul_of_connected (c : WittVector p κ)
    (x : HopfAlgebra.DieudonneModule.tateModule (p := p) (κ := κ) H.obj.obj.obj) :
    tateFrobenius _ (c • x) = WittVector.frobenius c • tateFrobenius _ x :=
  Subtype.ext <| funext fun t => by
    show HopfAlgebra.DieudonneModule.frobenius p κ _ (c • x.1 t) =
      WittVector.frobenius c • HopfAlgebra.DieudonneModule.frobenius p κ _ (x.1 t)
    obtain ⟨y, hy⟩ := (𝓓.connectedEquiv H hH).surjective (x.1 t)
    rw [← hy, ← 𝓓.connectedEquiv_ι, ← 𝓓.connectedEquiv_F, ← 𝓓.connectedEquiv_F, smul_smul,
      DieudonneRing.F_mul_ι, mul_smul, 𝓓.connectedEquiv_ι]

/-- `V` on `M` is `φ⁻¹`-semilinear for a connected `H`: `V(c x) = φ⁻¹(c) V(x)`, read through
`DM_+(H) = DM(H)` and `V λ = φ⁻¹(λ) V` in `D_κ` (false for the identity, for `F`, and for a
`W(κ)`-linear endomorphism of `M` wherever `φ ≠ id`). -/
theorem tateVerschiebung_smul_of_connected (c : WittVector p κ)
    (x : HopfAlgebra.DieudonneModule.tateModule (p := p) (κ := κ) H.obj.obj.obj) :
    tateVerschiebung _ (c • x) = (WittVector.frobeniusEquiv p κ).symm c • tateVerschiebung _ x :=
  Subtype.ext <| funext fun t => by
    show HopfAlgebra.DieudonneModule.verschiebung p κ _ (c • x.1 t) =
      (WittVector.frobeniusEquiv p κ).symm c •
        HopfAlgebra.DieudonneModule.verschiebung p κ _ (x.1 t)
    obtain ⟨y, hy⟩ := (𝓓.connectedEquiv H hH).surjective (x.1 t)
    rw [← hy, ← 𝓓.connectedEquiv_ι, ← 𝓓.connectedEquiv_V, ← 𝓓.connectedEquiv_V, smul_smul,
      DieudonneRing.V_mul_ι, mul_smul, 𝓓.connectedEquiv_ι]

/-- `F V = p` on `M` for a connected `H`, read through `DM_+(H) = DM(H)` and `F V = p` in `D_κ`
(false for `F = V = id`, for `F = V = 0`, and for `V` replaced by `F` wherever `F² ≠ p`). -/
theorem tateFrobenius_tateVerschiebung_of_connected
    (x : HopfAlgebra.DieudonneModule.tateModule (p := p) (κ := κ) H.obj.obj.obj) :
    tateFrobenius _ (tateVerschiebung _ x) = (p : WittVector p κ) • x :=
  Subtype.ext <| funext fun t => by
    show HopfAlgebra.DieudonneModule.frobenius p κ _
      (HopfAlgebra.DieudonneModule.verschiebung p κ _ (x.1 t)) = (p : WittVector p κ) • x.1 t
    obtain ⟨y, hy⟩ := (𝓓.connectedEquiv H hH).surjective (x.1 t)
    rw [← hy, ← 𝓓.connectedEquiv_V, ← 𝓓.connectedEquiv_F, smul_smul, DieudonneRing.F_mul_V,
      ← map_natCast DieudonneRing.ι, 𝓓.connectedEquiv_ι]

end HopfAlgebra.DieudonneModule

end Connected

namespace DieudonneRing

variable {p : ℕ} [Fact p.Prime] {κ : Type w} [Field κ] [CharP κ p] [PerfectRing κ p] {M : Type*}
  [AddCommGroup M] [Module (WittVector p κ) M] [Module (DieudonneRing p κ) M]

/-- `d = 0`: on `⋀⁰ M = W(κ)` the Verschiebung is `φ⁻¹`. -/
theorem ExteriorVerschiebung.zeroEquiv_apply_smul_ιMulti (𝓥 : ExteriorVerschiebung p κ M 0)
    (c : WittVector p κ) (y : Fin 0 → M) :
    exteriorPower.zeroEquiv (WittVector p κ) M
      (𝓥.toAddMonoidHom (c • exteriorPower.ιMulti _ 0 y)) =
        (WittVector.frobeniusEquiv p κ).symm c := by
  rw [𝓥.map_smul, 𝓥.map_ιMulti, LinearEquiv.map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul,
    mul_one]

/-- The source's sign, `n = m = 2`: if `V²x = px` then `V(x ∧ Vx) = (-1)^{m-1} p (x ∧ Vx)`. -/
theorem ExteriorVerschiebung.apply_ιMulti_x_Vx (𝓥 : ExteriorVerschiebung p κ M 2) (x : M)
    (hx : V p κ • V p κ • x = (p : WittVector p κ) • x) :
    𝓥.toAddMonoidHom (exteriorPower.ιMulti _ 2 ![x, V p κ • x]) =
      -((p : WittVector p κ) • exteriorPower.ιMulti _ 2 ![x, V p κ • x]) := by
  have h1 : (fun i => V p κ • ![x, V p κ • x] i) =
      Function.update ![V p κ • x, x] 1 ((p : WittVector p κ) • ![V p κ • x, x] 1) := by
    funext i
    fin_cases i
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq, zero_ne_one,
        not_false_eq_true, Function.update_of_ne]
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hx, Function.update_self]
  have h2 : ![V p κ • x, x] = ![x, V p κ • x] ∘ Equiv.swap 0 1 := by
    funext i
    fin_cases i
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero, Function.comp_apply, Equiv.swap_apply_left, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Function.comp_apply, Equiv.swap_apply_right, Matrix.cons_val_zero]
  rw [𝓥.map_ιMulti, h1, AlternatingMap.map_update_smul, Function.update_eq_self, h2,
    AlternatingMap.map_swap _ _ (by decide : (0 : Fin 2) ≠ 1), smul_neg]

/-- `d = 0`: on `⋀⁰ M = W(κ)` the Frobenius is `pφ` (`p^{1-d}` at `d = 0`). -/
theorem ExteriorDieudonne.zeroEquiv_frobenius_smul_ιMulti (N : ExteriorDieudonne p κ M 0)
    (c : WittVector p κ) (y : Fin 0 → M) :
    exteriorPower.zeroEquiv (WittVector p κ) M (N.frobenius (c • exteriorPower.ιMulti _ 0 y)) =
      WittVector.frobenius c * p := by
  have h := N.pow_smul_frobenius_ιMulti y
  simp only [Nat.zero_sub, pow_zero, one_smul, Nat.sub_zero, pow_one] at h
  rw [N.frobenius_smul, h, LinearEquiv.map_smul, LinearEquiv.map_smul,
    exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, smul_eq_mul, mul_one]

/-- In the `D_κ`-module `⋀ᵈ M`, `F` acts by `frobenius`. -/
theorem ExteriorDieudonne.F_smul {d : ℕ} (N : ExteriorDieudonne p κ M d)
    (z : ⋀[WittVector p κ]^d M) : letI := N.module; F p κ • z = N.frobenius z := by
  exact DFunLike.congr_fun (lift_F_apply (A := AddMonoid.End (⋀[WittVector p κ]^d M))
    (Module.toAddMonoidEnd (WittVector p κ) _) N.frobenius N.toAddMonoidHom _ _ _ _) z

/-- In the `D_κ`-module `⋀ᵈ M`, `V` acts by the exterior Verschiebung. -/
theorem ExteriorDieudonne.V_smul {d : ℕ} (N : ExteriorDieudonne p κ M d)
    (z : ⋀[WittVector p κ]^d M) : letI := N.module; V p κ • z = N.toAddMonoidHom z := by
  exact DFunLike.congr_fun (lift_V_apply (A := AddMonoid.End (⋀[WittVector p κ]^d M))
    (Module.toAddMonoidEnd (WittVector p κ) _) N.frobenius N.toAddMonoidHom _ _ _ _) z

/-- In the `D_κ`-module `⋀ᵈ M`, `ι c` acts by the `W(κ)`-module structure of `⋀ᵈ M`: `.module` is
`Module.compHom` of that structure along `DieudonneRing.lift`. -/
theorem ExteriorDieudonne.ι_smul {d : ℕ} (N : ExteriorDieudonne p κ M d) (c : WittVector p κ)
    (z : ⋀[WittVector p κ]^d M) : letI := N.module; ι c • z = c • z := by
  exact DFunLike.congr_fun (lift_ι_apply (A := AddMonoid.End (⋀[WittVector p κ]^d M))
    (Module.toAddMonoidEnd (WittVector p κ) _) N.frobenius N.toAddMonoidHom _ _ _ _ c) z

end DieudonneRing

namespace DieudonneRing

section HeightOne

variable (p : ℕ) [Fact p.Prime] (κ : Type w) [Field κ] [CharP κ p] [PerfectRing κ p]

/-- The height-one Dieudonné module: `W(κ)` with `F = φ`, `V = pφ⁻¹` (a type synonym). -/
def HeightOneDM : Type w := WittVector p κ

/-- The additive group of the height-one Dieudonné module: that of `W(κ)`. -/
instance : AddCommGroup (HeightOneDM p κ) := inferInstanceAs (AddCommGroup (WittVector p κ))

/-- The `W(κ)`-module structure of the height-one Dieudonné module: `W(κ)` acting on itself. -/
instance : Module (WittVector p κ) (HeightOneDM p κ) :=
  inferInstanceAs (Module (WittVector p κ) (WittVector p κ))

/-- The action of `D_κ` on `W(κ)` with `λ` by multiplication, `F = φ` and `V = pφ⁻¹`. -/
def heightOneDMAction : DieudonneRing p κ →+* Module.End ℤ (WittVector p κ) :=
  let φ : WittVector p κ ≃+* WittVector p κ := WittVector.frobeniusEquiv p κ
  let Φ (ψ : WittVector p κ ≃+* WittVector p κ) : Module.End ℤ (WittVector p κ) :=
    ψ.toAddEquiv.toIntLinearEquiv.toLinearMap
  have hφ (c : WittVector p κ) : WittVector.frobenius c = φ c := rfl
  lift (Algebra.lmul ℤ (WittVector p κ)).toRingHom (Φ φ)
    ((p : Module.End ℤ (WittVector p κ)) * Φ φ.symm)
    (LinearMap.ext fun x : WittVector p κ => by
      show φ (p • φ.symm x) = p • x
      rw [map_nsmul, RingEquiv.apply_symm_apply])
    (LinearMap.ext fun x : WittVector p κ => by
      show p • φ.symm (φ x) = p • x
      rw [RingEquiv.symm_apply_apply])
    (fun c => LinearMap.ext fun x : WittVector p κ => by
      show φ (c * x) = WittVector.frobenius c * φ x
      rw [map_mul, hφ])
    (fun c => LinearMap.ext fun x : WittVector p κ => by
      show c * (p • φ.symm x) = p • φ.symm (WittVector.frobenius c * x)
      rw [hφ, map_mul, RingEquiv.symm_apply_apply, mul_smul_comm])

/-- The left `D_κ`-module structure of the height-one Dieudonné module, through
`heightOneDMAction` (`λ` by multiplication, `F = φ`, `V = pφ⁻¹`). -/
instance : Module (DieudonneRing p κ) (HeightOneDM p κ) :=
  Module.compHom (WittVector p κ) (heightOneDMAction p κ)

variable {p κ}

/-- A Witt vector as an element of the height-one Dieudonné module. -/
def heightOneDMOf (c : WittVector p κ) : HeightOneDM p κ := c

/-- In the height-one Dieudonné module, `ι c` acts by the `W(κ)`-module structure (multiplication
by `c`). -/
theorem heightOneDM_ι_smul (c : WittVector p κ) (y : HeightOneDM p κ) : ι c • y = c • y := by
  show heightOneDMAction p κ (ι c) y = c • y
  rw [heightOneDMAction, lift_ι_apply]
  rfl

/-- In the height-one Dieudonné module, `V` acts by `pφ⁻¹`. -/
theorem heightOneDM_V_smul (y : HeightOneDM p κ) :
    V p κ • y = p • (WittVector.frobeniusEquiv p κ).symm (y : WittVector p κ) := by
  show heightOneDMAction p κ (V p κ) y = _
  rw [heightOneDMAction, lift_V_apply]
  rfl

/-- In the height-one Dieudonné module, `F` acts by the Witt-vector Frobenius `φ`. -/
theorem heightOneDM_F_smul (y : HeightOneDM p κ) :
    F p κ • y = WittVector.frobenius (y : WittVector p κ) := by
  show heightOneDMAction p κ (F p κ) y = _
  rw [heightOneDMAction, lift_F_apply]
  rfl

variable {M : Type*} [AddCommGroup M] [Module (WittVector p κ) M] [Module (DieudonneRing p κ) M]

/-- The Verschiebung of `⋀¹ M ≅ M`: `V` transported along `oneEquiv`. -/
def extVerschOne (hc : ∀ (c : WittVector p κ) (y : M), ι c • y = c • y) :
    ExteriorVerschiebung p κ M 1 where
  compat := hc
  toAddMonoidHom := AddMonoidHom.mk' (fun z => (exteriorPower.oneEquiv _ M).symm
      (V p κ • exteriorPower.oneEquiv _ M z)) fun a b => by
    rw [map_add, smul_add, map_add]
  map_smul c z := by
    simp only [AddMonoidHom.mk'_apply, LinearEquiv.map_smul]
    rw [← hc, ← mul_smul, V_mul_ι, mul_smul, hc, LinearEquiv.map_smul]
  map_ιMulti y := by
    simp only [AddMonoidHom.mk'_apply, exteriorPower.oneEquiv_ιMulti,
      exteriorPower.oneEquiv_symm_apply]
    congr 1
    funext i
    rw [Subsingleton.elim i 0]

/-- The `D_κ`-module structure on `⋀¹ M ≅ M`: `F`, `V` transported along `oneEquiv`. -/
def extDieudonneOne (hc : ∀ (c : WittVector p κ) (y : M), ι c • y = c • y) :
    ExteriorDieudonne p κ M 1 where
  toExteriorVerschiebung := extVerschOne hc
  frobenius := AddMonoidHom.mk' (fun z => (exteriorPower.oneEquiv _ M).symm
      (F p κ • exteriorPower.oneEquiv _ M z)) fun a b => by
    rw [map_add, smul_add, map_add]
  frobenius_smul c z := by
    simp only [AddMonoidHom.mk'_apply, LinearEquiv.map_smul]
    rw [← hc, ← mul_smul, F_mul_ι, mul_smul, hc, LinearEquiv.map_smul]
  pow_smul_frobenius_ιMulti y := by
    simp only [Nat.sub_self, pow_zero, one_smul, AddMonoidHom.mk'_apply,
      exteriorPower.oneEquiv_ιMulti, exteriorPower.oneEquiv_symm_apply]
    congr 1
    funext i
    rw [Subsingleton.elim i 0]
  frobenius_toAddMonoidHom z := by
    show (exteriorPower.oneEquiv _ M).symm (F p κ • exteriorPower.oneEquiv _ M
      ((exteriorPower.oneEquiv _ M).symm (V p κ • exteriorPower.oneEquiv _ M z))) = _
    rw [LinearEquiv.apply_symm_apply, ← mul_smul, F_mul_V, Nat.cast_smul_eq_nsmul, map_nsmul,
      LinearEquiv.symm_apply_apply, Nat.cast_smul_eq_nsmul]
  toAddMonoidHom_frobenius z := by
    show (exteriorPower.oneEquiv _ M).symm (V p κ • exteriorPower.oneEquiv _ M
      ((exteriorPower.oneEquiv _ M).symm (F p κ • exteriorPower.oneEquiv _ M z))) = _
    rw [LinearEquiv.apply_symm_apply, ← mul_smul, V_mul_F, Nat.cast_smul_eq_nsmul, map_nsmul,
      LinearEquiv.symm_apply_apply, Nat.cast_smul_eq_nsmul]

end HeightOne

/-- The Verschiebung `V = pφ⁻¹` on `⋀¹ M`, `M` the height-one Dieudonné module over `𝔽₂` (the
source's `M` at `n = 1`, `Fx = x`, `Vx = 2x`), `d = 1`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, p. 55-56, prose. -/
def heightOneExtVersch :
    ExteriorVerschiebung 2 (ZMod 2) (HeightOneDM 2 (ZMod 2)) 1 :=
  extVerschOne heightOneDM_ι_smul

/-- The `D_κ`-module `⋀¹ M` (`F = φ`, `V = pφ⁻¹`), `M` the height-one Dieudonné module over `𝔽₂`
(the source's `M` at `n = 1`), `d = 1`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, p. 81-82, prose. -/
def heightOneExtDieudonne : ExteriorDieudonne 2 (ZMod 2) (HeightOneDM 2 (ZMod 2)) 1 :=
  extDieudonneOne heightOneDM_ι_smul

/-- Non-degeneracy: `V` on `⋀¹ M` is not zero (it sends the generator `x` to `2x`, and
`W(𝔽₂) = ℤ₂` has no `2`-torsion). -/
theorem heightOneExtVersch_ιMulti_one :
    exteriorPower.oneEquiv _ _ (heightOneExtVersch.toAddMonoidHom
      (exteriorPower.ιMulti _ 1 fun _ => heightOneDMOf (1 : WittVector 2 (ZMod 2)))) =
      heightOneDMOf (2 : WittVector 2 (ZMod 2)) := by
  rw [heightOneExtVersch.map_ιMulti, exteriorPower.oneEquiv_ιMulti, heightOneDM_V_smul]
  show (2 : ℕ) • (WittVector.frobeniusEquiv 2 (ZMod 2)).symm 1 = (2 : WittVector 2 (ZMod 2))
  rw [map_one, nsmul_eq_mul, Nat.cast_ofNat, mul_one]

/-- The `D_κ`-module `⋀¹ M` of the height-one model: `V` sends the generator `x` to `2x` (neither
`0` nor `x`). -/
theorem heightOneExtDieudonne_module_V_smul :
    exteriorPower.oneEquiv (WittVector 2 (ZMod 2)) (HeightOneDM 2 (ZMod 2))
      (letI := heightOneExtDieudonne.module;
      V 2 (ZMod 2) • exteriorPower.ιMulti _ 1 fun _ => heightOneDMOf (1 : WittVector 2 (ZMod 2))) =
      heightOneDMOf (2 : WittVector 2 (ZMod 2)) :=
  (congrArg (exteriorPower.oneEquiv _ _) (ExteriorDieudonne.V_smul heightOneExtDieudonne _)).trans
    heightOneExtVersch_ιMulti_one

end DieudonneRing
