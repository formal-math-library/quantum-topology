import Canon.AlgebraicGeometry.AbelianVariety.ComplexTorus.Sanity
import Canon.AlgebraicGeometry.AbelianVariety.ExponentialMap.Sanity
import Canon.AlgebraicGeometry.Shimura.Siegel.HodgeStructure
import Canon.Lemmas.StatementNotions.CompactSupport.SchemePoints
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct AlgebraicGeometry TopologicalSpace Opposite
open LinearMap (BilinForm GeneralLinearGroup)
open LinearMap.BilinForm

local notation "𝔸f" => IsDedekindDomain.FiniteAdeleRing ℤ ℚ

namespace SiegelHodgeStructureSanity

/-- The standard symplectic form `ψ₀(u, v) = Im(ū v)` on `ℂ = ℝ²`. -/
def ψ₀ : BilinForm ℝ ℂ :=
  LinearMap.mk₂ ℝ (fun u v => u.re * v.im - u.im * v.re) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)

/-- Multiplication by `c` on `ℂ` as a real endomorphism. -/
def mulC (c : ℂ) : Module.End ℝ ℂ := LinearMap.mulLeft ℝ c

theorem mulC_sq {c : ℂ} (hc : c * c = -1) : mulC c * mulC c = -1 :=
  LinearMap.ext fun u => by simp [mulC, ← mul_assoc, hc]

theorem mulC_compat {c : ℂ} (hc : c * c = -1) (hr : c.re = 0) (u v : ℂ) :
    ψ₀ (mulC c u) (mulC c v) = ψ₀ u v := by
  have him : c.im * c.im = 1 := by
    have := congrArg Complex.re hc
    simp [Complex.mul_re, hr] at this
    linarith
  simp [ψ₀, mulC, Complex.mul_re, Complex.mul_im, hr]
  linear_combination (u.re * v.im - u.im * v.re) * him

section Helpers

variable {R V : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ] [IsScalarTower R ℝ ℂ]
  [AddCommGroup V] [Module R V]

/-- If every nonzero component has `p + q = n`, every vector has weight `n`. -/
theorem mem_weight_of_type (h : HodgeStructure R V) (n : ℤ)
    (hT : ∀ pq ∈ h.type, pq.1 + pq.2 = n) (x : ℂ ⊗[R] V) :
    x ∈ ⨆ pq : ℤ × ℤ, ⨆ (_ : pq.1 + pq.2 = n), h.component pq := by
  have htop := h.isInternal.submodule_iSup_eq_top
  have hle : (⨆ pq, h.component pq) ≤ ⨆ pq : ℤ × ℤ, ⨆ (_ : pq.1 + pq.2 = n), h.component pq := by
    refine iSup_le fun pq => ?_
    by_cases hpq : h.component pq = ⊥
    · simp [hpq]
    · exact le_iSup₂_of_le pq (hT pq hpq) le_rfl
  exact hle (htop ▸ Submodule.mem_top)

/-- The zero form polarizes nothing with a nonzero real vector of the right weight. -/
theorem not_isPolarization_zero (h : HodgeStructure R V) (n : ℤ)
    (x : ℂ ⊗[R] V) (hx : x ∈ ⨆ pq : ℤ × ℤ, ⨆ (_ : pq.1 + pq.2 = n), h.component pq)
    (hc : TensorProduct.complexConj R V x = x) (h0 : x ≠ 0) : ¬ h.IsPolarization n 0 := by
  intro hp
  have := (hp.2.2 x hx hc h0).2
  simp at this

/-- `1 ⊗ v` is real. -/
theorem complexConj_one_tmul (v : V) :
    TensorProduct.complexConj R V ((1 : ℂ) ⊗ₜ v) = (1 : ℂ) ⊗ₜ v := by
  simp [TensorProduct.complexConj]

/-- Complex conjugation is an involution. -/
theorem complexConj_complexConj (x : ℂ ⊗[R] V) :
    TensorProduct.complexConj R V (TensorProduct.complexConj R V x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => simp [TensorProduct.complexConj]
  | add x y hx hy => simp only [map_add, hx, hy]

end Helpers

/-- `1 ⊗ v ≠ 0` in `ℂ ⊗_R M` for `v ≠ 0`, `M` flat and `R → ℂ` injective. -/
theorem one_tmul_ne_zero {R M : Type*} [CommRing R] [Algebra R ℂ] [AddCommGroup M] [Module R M]
    [Module.Flat R M] (hR : Function.Injective (algebraMap R ℂ)) {v : M} (hv : v ≠ 0) :
    (1 : ℂ) ⊗ₜ[R] v ≠ 0 := by
  intro h
  have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := M)
    (Algebra.linearMap R ℂ) hR
  apply hv
  have h1 : (LinearMap.rTensor M (Algebra.linearMap R ℂ)) ((1 : R) ⊗ₜ v) = 0 := by simpa using h
  have h2 := hinj (h1.trans (map_zero _).symm)
  simpa using congrArg (TensorProduct.lid R M) h2

/-- `⊤ ⊆ ℝ²` is not totally isotropic for the standard symplectic form (`ψ₀(1, i) = 1`).
Catalogue: nt-def-totally-isotropic-subspace. -/
theorem not_isTotallyIsotropic_top : ¬ ψ₀.IsTotallyIsotropic ⊤ := by
  intro h
  have h1 := (LinearMap.BilinForm.mem_orthogonal_iff.1 (h (Submodule.mem_top (x := Complex.I))))
    1 Submodule.mem_top
  simp [ψ₀] at h1

/-- The real line `ℝ · 1 ⊆ ℝ²` is totally isotropic for the standard symplectic form.
Catalogue: nt-def-totally-isotropic-subspace. -/
theorem isTotallyIsotropic_realLine : ψ₀.IsTotallyIsotropic (Submodule.span ℝ {(1 : ℂ)}) := by
  intro x hx
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro n hn
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hn
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
  simp [ψ₀]

/-- (Degenerate) The zero submodule is totally isotropic for every bilinear form.
Catalogue: nt-def-totally-isotropic-subspace. -/
theorem isTotallyIsotropic_bot {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (ψ : BilinForm R M) : ψ.IsTotallyIsotropic ⊥ := by
  intro w hw
  rw [(Submodule.mem_bot R).1 hw]
  exact zero_mem _

/-- The Weil operator `h(i)` of every `h ∈ X(ψ)⁺` makes `ψ(u, h(i)u)` positive definite.
Catalogue: nt-con-shimura-datum-of-a-symplectic-space-siegel-shimura-datum. -/
theorem siegelDomainPlus_pos {M : Type*} [AddCommGroup M] [Module ℝ M] (ψ : BilinForm ℝ M)
    (h : ℂˣ →* similitudeGroup ψ) (hh : h ∈ siegelDomainPlus ψ) (u : M) (hu : u ≠ 0) :
    0 < ψ u (((h (Units.mk0 Complex.I Complex.I_ne_zero) : similitudeGroup ψ).1.1 :
      Module.End ℝ M) u) := by
  obtain ⟨J, hJ, hψ, hJX, rfl⟩ := hh
  simpa [siegelHodgeHom] using hJX.2.2 u hu

/-- The trivial homomorphism `ℂˣ → GSp(ψ₀)(ℝ)` is not in `X(ψ₀)` (`h(i)² = -1`).
Catalogue: nt-con-shimura-datum-of-a-symplectic-space-siegel-shimura-datum. -/
theorem one_not_mem_siegelDomain : (1 : ℂˣ →* similitudeGroup ψ₀) ∉ siegelDomain ψ₀ := by
  rintro ⟨J, hJ, hψ, -, h⟩
  have h1 := congrArg (fun h : ℂˣ →* similitudeGroup ψ₀ =>
    (((h (Units.mk0 Complex.I Complex.I_ne_zero) : similitudeGroup ψ₀).1.1 :
      Module.End ℝ ℂ))) h
  simp [siegelHodgeHom] at h1
  have h2 := congrArg (fun f : Module.End ℝ ℂ => f 1) hJ
  simp [← h1] at h2
  norm_num at h2

/-- (Test, `dim V = 2`, the `H⁻` half of `H^±`) `h_{-i}`, the `h_J` of `J = -i` on `ℝ² = ℂ`,
lies in `X(ψ₀)` but not in `X(ψ₀)⁺`: `ψ₀(u, -iu) = -|u|² < 0`.
Catalogue: nt-con-shimura-datum-of-a-symplectic-space-siegel-shimura-datum. -/
theorem exists_mem_siegelDomain_not_mem_plus :
    ∃ h ∈ siegelDomain ψ₀, h ∉ siegelDomainPlus ψ₀ := by
  have hc : -Complex.I * -Complex.I = -1 := by rw [neg_mul_neg, Complex.I_mul_I]
  have hr : (-Complex.I).re = 0 := by simp
  have hneg : ∀ u : ℂ, u ≠ 0 → ψ₀ u (mulC (-Complex.I) u) < 0 := by
    intro u hu
    have hpos : 0 < u.re * u.re + u.im * u.im := by
      have := Complex.normSq_pos.2 hu
      rwa [Complex.normSq_apply] at this
    simp [ψ₀, mulC, Complex.mul_re, Complex.mul_im]
    nlinarith
  refine ⟨siegelHodgeHom ψ₀ (mulC_sq hc) (mulC_compat hc hr),
    ⟨_, _, _, Or.inr ⟨mulC_sq hc, mulC_compat hc hr, hneg⟩, rfl⟩, fun hmem => ?_⟩
  have h1 : 0 < ψ₀ 1 (mulC (-Complex.I) 1) := by
    simpa [siegelHodgeHom] using siegelDomainPlus_pos ψ₀ _ hmem 1 one_ne_zero
  exact (hneg 1 one_ne_zero).not_gt h1

/-- (Test, `dim V = 2`, the `H⁺` half of `H^±`) `h_i`, the `h_J` of `J = i` on `ℝ² = ℂ`, lies in
`X(ψ₀)⁺`: `ψ₀(u, iu) = |u|² > 0`.
Catalogue: nt-con-shimura-datum-of-a-symplectic-space-siegel-shimura-datum. -/
theorem siegelHodgeHom_I_mem_siegelDomainPlus :
    siegelHodgeHom ψ₀ (mulC_sq Complex.I_mul_I) (mulC_compat Complex.I_mul_I Complex.I_re) ∈
      siegelDomainPlus ψ₀ := by
  refine ⟨_, _, _, ⟨mulC_sq Complex.I_mul_I, mulC_compat Complex.I_mul_I Complex.I_re,
    fun u hu => ?_⟩, rfl⟩
  have hpos : 0 < u.re * u.re + u.im * u.im := by
    have := Complex.normSq_pos.2 hu
    rwa [Complex.normSq_apply] at this
  simpa [ψ₀, mulC, Complex.mul_re, Complex.mul_im] using hpos

/-- (Degenerate) For `M = 0`, `X(ψ)` is one point: `J = 0` is the only endomorphism, and it lies
in `X⁺ = X⁻ = {0}`.
Catalogue: nt-con-shimura-datum-of-a-symplectic-space-siegel-shimura-datum. -/
theorem exists_siegelDomain_eq_singleton (ψ : BilinForm ℝ (Fin 0 → ℝ)) :
    ∃ h, siegelDomain ψ = {h} := by
  have hJ : (0 : Module.End ℝ (Fin 0 → ℝ)) * 0 = -1 := Subsingleton.elim _ _
  have hψ : ∀ u v, ψ ((0 : Module.End ℝ (Fin 0 → ℝ)) u)
      ((0 : Module.End ℝ (Fin 0 → ℝ)) v) = ψ u v := fun u v => by
    rw [Subsingleton.elim ((0 : Module.End ℝ (Fin 0 → ℝ)) u) u,
      Subsingleton.elim ((0 : Module.End ℝ (Fin 0 → ℝ)) v) v]
  refine ⟨siegelHodgeHom ψ hJ hψ, Set.eq_singleton_iff_unique_mem.2
    ⟨⟨0, hJ, hψ, Or.inl ⟨hJ, hψ, fun u hu => (hu (Subsingleton.elim _ _)).elim⟩, rfl⟩, ?_⟩⟩
  rintro h ⟨J, hJ', hψ', -, rfl⟩
  obtain rfl : J = 0 := Subsingleton.elim _ _
  rfl

section Moduli

/-- `(e ≫ f)_A = f_A ∘ e_A`. -/
theorem baseChange_trans_apply {R A M N P : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (e : M ≃ₗ[R] N) (f : N ≃ₗ[R] P) (x : A ⊗[R] M) :
    LinearEquiv.baseChange R A M P (e ≪≫ₗ f) x =
      LinearEquiv.baseChange R A N P f (LinearEquiv.baseChange R A M N e x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => simp [LinearEquiv.baseChange]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `id_A = id`. -/
theorem baseChange_refl_apply {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] (x : A ⊗[R] M) :
    LinearEquiv.baseChange R A M M (LinearEquiv.refl R M) x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => simp [LinearEquiv.baseChange]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `(e⁻¹)_A ∘ e_A = id`. -/
theorem baseChange_symm_apply_apply {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N)
    (x : A ⊗[R] M) :
    LinearEquiv.baseChange R A N M e.symm (LinearEquiv.baseChange R A M N e x) = x := by
  rw [← baseChange_trans_apply, LinearEquiv.self_trans_symm, baseChange_refl_apply]

/-- `(-s)_A = -s_A`. -/
theorem baseChange_neg_apply {A V : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup V]
    [Module ℚ V] (s : BilinForm ℚ V) (x y : A ⊗[ℚ] V) :
    (-s).baseChange A x y = -(s.baseChange A x y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', neg_add]
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy', neg_add]
    | tmul b w => simp [LinearMap.BilinForm.baseChange_tmul]

variable {V : Type} [AddCommGroup V] [Module ℚ V] {ψ : BilinForm ℚ V}
  {K : Subgroup (similitudeGroup (ψ.baseChange 𝔸f))}

/-- (Structural) The level structure of a triple is a nonempty `K`-orbit: a property of every
triple, not a degenerate case.
Catalogue: nt-def-the-moduli-set-h-k-of-polarized-rational-hodge-structures-wi. -/
theorem level_nonempty (T : SiegelModularVariety.HodgeTriple ψ K) : T.level.Nonempty := by
  obtain ⟨η, -, hl⟩ := T.level_eq
  refine ⟨η, ?_⟩
  rw [hl]
  exact ⟨1, K.one_mem, by ext x; rfl⟩

/-- The level `ηK` is closed under `η' ↦ η' ∘ k` for `k ∈ K`: it is a `K`-orbit, not one `η`.
Catalogue: nt-def-the-moduli-set-h-k-of-polarized-rational-hodge-structures-wi. -/
theorem level_stable (T : SiegelModularVariety.HodgeTriple ψ K) {η'} (hη : η' ∈ T.level)
    {k} (hk : k ∈ K) : k.1.1.toLinearEquiv ≪≫ₗ η' ∈ T.level := by
  obtain ⟨η, -, hl⟩ := T.level_eq
  rw [hl] at hη ⊢
  obtain ⟨k', hk', rfl⟩ := hη
  exact ⟨k' * k, K.mul_mem hk' hk, by ext x; rfl⟩

/-- Isomorphism of triples is reflexive.
Catalogue: nt-def-the-moduli-set-h-k-of-polarized-rational-hodge-structures-wi. -/
theorem iso_refl (T : SiegelModularVariety.HodgeTriple ψ K) : T.Iso T := by
  unfold SiegelModularVariety.HodgeTriple.Iso
  refine ⟨LinearEquiv.refl ℚ _, fun pq x => ?_, ⟨1, fun x y => by simp⟩, fun η hη => ?_⟩
  · simp [LinearEquiv.baseChange]
  · convert hη using 1
    ext x
    simp [LinearEquiv.baseChange]

/-- Isomorphism of triples is transitive.
Catalogue: nt-def-the-moduli-set-h-k-of-polarized-rational-hodge-structures-wi. -/
theorem iso_trans {T T' T'' : SiegelModularVariety.HodgeTriple ψ K} (h : T.Iso T')
    (h' : T'.Iso T'') : T.Iso T'' := by
  obtain ⟨b, hb, ⟨c, hc⟩, hl⟩ := h
  obtain ⟨b', hb', ⟨c', hc'⟩, hl'⟩ := h'
  refine ⟨b ≪≫ₗ b', fun pq x => ?_, ⟨c' * c, fun x y => ?_⟩, fun η hη => ?_⟩
  · rw [baseChange_trans_apply, hb, hb']
  · simp only [LinearEquiv.trans_apply]
    rw [hc', hc, Units.val_mul, mul_assoc]
  · convert hl' _ (hl η hη) using 1
    ext x
    simp only [LinearEquiv.trans_apply]
    rw [baseChange_trans_apply]

/-- Isomorphism of triples is symmetric.
Catalogue: nt-def-the-moduli-set-h-k-of-polarized-rational-hodge-structures-wi. -/
theorem iso_symm {T T' : SiegelModularVariety.HodgeTriple ψ K} (h : T.Iso T') : T'.Iso T := by
  obtain ⟨b, hb, ⟨c, hc⟩, hl⟩ := h
  refine ⟨b.symm, fun pq x => ?_, ⟨c⁻¹, fun x y => ?_⟩, fun η hη => ?_⟩
  · have := hb pq (LinearEquiv.baseChange ℚ ℂ _ _ b.symm x)
    rw [← baseChange_trans_apply, LinearEquiv.symm_trans_self, baseChange_refl_apply] at this
    exact this.symm
  · have := hc (b.symm x) (b.symm y)
    simp only [LinearEquiv.apply_symm_apply] at this
    rw [this, Units.inv_mul_cancel_left]
  · obtain ⟨η0, h0⟩ := level_nonempty T
    obtain ⟨η1, -, hl1⟩ := T'.level_eq
    have h0' := hl η0 h0
    rw [hl1] at hη h0'
    obtain ⟨k1, hk1, rfl⟩ := hη
    obtain ⟨k2, hk2, he⟩ := h0'
    convert level_stable T h0 (K.mul_mem (K.inv_mem hk2) hk1) using 1
    ext x
    have hy := LinearEquiv.congr_fun he ((k2⁻¹ * k1).1.1.toLinearEquiv x)
    simp only [LinearEquiv.trans_apply] at hy ⊢
    have hk : k2.1.1.toLinearEquiv ((k2⁻¹ * k1).1.1.toLinearEquiv x) =
        k1.1.1.toLinearEquiv x := by
      have e : k2 * (k2⁻¹ * k1) = k1 := mul_inv_cancel_left k2 k1
      calc k2.1.1.toLinearEquiv ((k2⁻¹ * k1).1.1.toLinearEquiv x)
          = (k2 * (k2⁻¹ * k1)).1.1.toLinearEquiv x := rfl
        _ = k1.1.1.toLinearEquiv x := by rw [e]
    rw [hk] at hy
    rw [← hy]
    exact baseChange_symm_apply_apply b _

/-- `𝔸_f ≠ 0`: its component at `2` is the field `ℚ₂`. -/
theorem nontrivial_finiteAdeleRing : Nontrivial 𝔸f :=
  let v : IsDedekindDomain.HeightOneSpectrum ℤ :=
    ⟨Ideal.span {2}, (Ideal.span_singleton_prime two_ne_zero).2 Int.prime_two, by
      simp only [ne_eq, Submodule.span_eq_bot, Set.mem_singleton_iff, forall_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true]⟩
  ⟨⟨0, 1, fun h => zero_ne_one (α := v.adicCompletion ℚ) (congrArg (fun a : 𝔸f => a v) h)⟩⟩

/-- (Degenerate) For `ψ = 0` on `V = ℚ` there is no triple, for any `K`: `η` carries `ψ = 0` to
`c · s`, so `s = 0`, and `0` polarizes no nonzero Hodge structure of weight `-1` (`W ≠ 0`, as
`V(𝔸_f) ≅ W(𝔸_f)`). So `H_K = ∅` for this degenerate `ψ`.
Catalogue: nt-def-the-moduli-set-h-k-of-polarized-rational-hodge-structures-wi. -/
theorem isEmpty_hodgeTriple_zero
    (K : Subgroup (similitudeGroup ((0 : BilinForm ℚ ℚ).baseChange 𝔸f))) :
    IsEmpty (SiegelModularVariety.HodgeTriple (0 : BilinForm ℚ ℚ) K) := by
  have := nontrivial_finiteAdeleRing
  have : FaithfulSMul ℚ 𝔸f :=
    (faithfulSMul_iff_algebraMap_injective ℚ 𝔸f).2 (algebraMap ℚ 𝔸f).injective
  refine ⟨fun T => ?_⟩
  obtain ⟨η, ⟨c, hc⟩, -⟩ := T.level_eq
  have hs𝔸 : T.s.baseChange 𝔸f = 0 := LinearMap.ext₂ fun a b => by
    have := hc (η.symm a) (η.symm b)
    simpa using this
  have hs : T.s = 0 := (LinearMap.BilinForm.baseChange_eq_zero_iff _).1 hs𝔸
  have hpol : T.W.hodge.IsPolarization (-1) 0 := by
    rcases T.isPolarization with h | h
    · rwa [hs] at h
    · rwa [hs, neg_zero] at h
  obtain ⟨v, hv⟩ : ∃ v : T.W, v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : Subsingleton T.W := ⟨fun a b => by rw [hcon a, hcon b]⟩
    have h1 : (1 : 𝔸f) ⊗ₜ[ℚ] (1 : ℚ) = 0 :=
      η.injective ((Subsingleton.elim _ _).trans (map_zero η).symm)
    have h2 := congrArg (TensorProduct.rid ℚ 𝔸f) h1
    simp only [TensorProduct.rid_tmul, one_smul, map_zero] at h2
    exact one_ne_zero h2
  have hT : ∀ pq ∈ T.W.hodge.type, pq.1 + pq.2 = -1 := by
    intro pq hpq
    rcases T.type_subset hpq with h | h
    · rw [h]; rfl
    · rw [Set.mem_singleton_iff.1 h]; rfl
  exact not_isPolarization_zero T.W.hodge (-1) _ (mem_weight_of_type _ _ hT _)
    (complexConj_one_tmul v) (one_tmul_ne_zero (algebraMap ℚ ℂ).injective hv) hpol

/-- The triple `((W, h), -s, ηK)` (`±s` is still a polarization; `η` now sends `ψ` to
`-c s`). -/
def negTriple (T : SiegelModularVariety.HodgeTriple ψ K) :
    SiegelModularVariety.HodgeTriple ψ K where
  W := T.W
  type_subset := T.type_subset
  s := -T.s
  isPolarization := T.isPolarization.symm.imp id fun h => by rwa [neg_neg]
  level := T.level
  level_eq := by
    obtain ⟨η, ⟨c, hc⟩, hl⟩ := T.level_eq
    exact ⟨η, ⟨-c, fun x y => by rw [baseChange_neg_apply, hc, Units.val_neg, neg_mul]⟩, hl⟩

/-- A triple is isomorphic to the same triple with `s` replaced by `-s`, via `b = id` and
`c = -1 ∈ ℚ^×`: isomorphisms preserve `s` only up to a rational scalar.
Catalogue: nt-def-the-moduli-set-h-k-of-polarized-rational-hodge-structures-wi. -/
theorem iso_neg (T : SiegelModularVariety.HodgeTriple ψ K) : T.Iso (negTriple T) := by
  refine ⟨LinearEquiv.refl ℚ T.W, fun pq x => ?_, ⟨-1, fun x y => ?_⟩, fun η hη => ?_⟩
  · change x ∈ _ ↔ LinearEquiv.baseChange ℚ ℂ T.W T.W (LinearEquiv.refl ℚ T.W) x ∈ _
    rw [baseChange_refl_apply]
    exact Iff.rfl
  · change (-T.s) x y = ((-1 : ℚˣ) : ℚ) * T.s x y
    simp
  · have e : η.trans (LinearEquiv.baseChange ℚ 𝔸f T.W T.W (LinearEquiv.refl ℚ T.W)) = η :=
      LinearEquiv.ext fun x => baseChange_refl_apply (η x)
    change η.trans (LinearEquiv.baseChange ℚ 𝔸f T.W T.W (LinearEquiv.refl ℚ T.W)) ∈ T.level
    rw [e]
    exact hη

end Moduli

section Uniformization

open MonObj

variable {A : Over (Spec (.of ℂ))} [GrpObj A] [IsCommMonObj A] [IsAbelianVariety A]

/-- The one-point group scheme `Spec ℂ` is an abelian variety (of dimension zero).
Catalogue: nt-con-exponential-uniformization-of-an-abelian-variety. -/
instance isAbelianVariety_point : IsAbelianVariety (𝟙_ (Over (Spec (.of ℂ)))) := by
  have : GeometricallyReduced (𝟙 (Spec (.of ℂ))) := ⟨fun K _ y Z fst snd h ↦ by
    have := h.isIso_snd_of_isIso
    exact isReduced_of_isOpenImmersion snd⟩
  have : IsPrevariety (𝟙 (Spec (.of ℂ))) := by constructor
  have : IsAlgebraicVariety (𝟙 (Spec (.of ℂ))) := by constructor
  have hG : IsGroupVariety (𝟙_ (Over (Spec (.of ℂ)))) := { toIsAlgebraicVariety := this }
  have hP : IsProper (𝟙 (Spec (.of ℂ))) := inferInstance
  have hC : ConnectedSpace (Spec (.of ℂ)) := inferInstance
  exact { hG, hP with connectedSpace := hC }

/-- (Degenerate) The exponential uniformization of the zero-dimensional abelian variety
`Spec ℂ`: `Tgt₀ = ℂ⁰`, `exp = 0` onto the one point, `Λ = 0` a full lattice in `ℂ⁰`.
Catalogue: nt-con-exponential-uniformization-of-an-abelian-variety. -/
def exponentialUniformizationPoint : ExponentialUniformization (𝟙_ (Over (Spec (.of ℂ)))) where
  Lie := Fin 0 → ℂ
  tangent :=
    have h (t : Additive (tangentSpace (𝟙_ (Over (Spec (.of ℂ)))))) : t = 0 :=
      congrArg Additive.ofMul (Subtype.ext (CartesianMonoidalCategory.toUnit_unique _ _))
    { toFun _ := 0
      invFun _ := 0
      left_inv _ := Subsingleton.elim _ _
      right_inv t := (h t).symm
      map_add' _ _ := (add_zero _).symm }
  tangent_smul _ _ := Subtype.ext (CartesianMonoidalCategory.toUnit_unique _ _)
  exp := 0
  isExponentialMap _ f h := ⟨0, fun _ => (ComplementaryLemmas.ExponentialMap.snd_pointValue_one h f).symm,
    hasFDerivAt_of_subsingleton _ _⟩
  exp_surjective _ := ⟨0, Subsingleton.elim _ _⟩
  isFull := ⟨⟨0, Fin.elim0, linearIndependent_empty_type, Subsingleton.elim _ _⟩,
    Subsingleton.elim _ _⟩

/-- `(Tgt₀A)/Λ → A(ℂ)` is a bijection.
Catalogue: nt-con-exponential-uniformization-of-an-abelian-variety. -/
theorem torusHom_bijective (E : ExponentialUniformization A) : Function.Bijective E.torusHom := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro q
    refine QuotientAddGroup.induction_on q fun v hq => ?_
    rw [QuotientAddGroup.eq_zero_iff]
    exact hq
  · intro y
    obtain ⟨v, rfl⟩ := E.exp_surjective y
    exact ⟨(QuotientAddGroup.mk v : E.torus.Carrier), rfl⟩

/-- The complex points of a separated scheme form a Hausdorff space.
Catalogue: nt-con-exponential-uniformization-of-an-abelian-variety. -/
theorem t2Space_analyticPoints (X : Over (Spec (.of ℂ))) [IsSeparated X.hom] :
    T2Space (AnalyticPoints X) := by
  let j (P : AnalyticPoints X) : analyticPoints X :=
    ⟨Over.Hom.left P, (Over.w P).trans (Spec.map_id _).symm⟩
  have hj : Continuous j := by
    refine continuous_generateFrom_iff.2 ?_
    rintro _ ⟨U, f, W, hW, rfl⟩
    exact isOpen_generateFrom_of_mem ⟨U, f, W, hW, rfl⟩
  exact @T2Space.of_injective_continuous _ _ _ _ StatementNotions.SchemePoints.t2Space_analyticPoints
    j (fun P Q h => Over.OverMorphism.ext (congrArg Subtype.val h)) hj

/-- **`(Tgt₀A)/Λ ≅ A(ℂ)`**: the map induced by `exp` is a homeomorphism for the analytic topology.
Catalogue: nt-con-exponential-uniformization-of-an-abelian-variety. -/
theorem isHomeomorph_torusHom (E : ExponentialUniformization A) :
    IsHomeomorph fun x : E.torus => (show AnalyticPoints A from (E.torusHom x).toMul) := by
  have := ComplexTorus.Sanity.compactSpace E.torus
  have := t2Space_analyticPoints A
  exact isHomeomorph_iff_continuous_bijective.2
    ⟨(ExponentialMapSanity.continuous E.isExponentialMap).quotient_lift _, torusHom_bijective E⟩

/-- The map `(Tgt₀A)/Λ → A(ℂ)` is holomorphic: regular functions on `A` are differentiable along
`exp`.
Catalogue: nt-con-exponential-uniformization-of-an-abelian-variety. -/
theorem differentiableAt_exp (E : ExponentialUniformization A) {v : E.Lie} {U : A.left.Opens}
    (h : ⊤ ≤ (E.exp v).toMul.left ⁻¹ᵁ U) (f : Γ(A.left, U)) :
    DifferentiableAt ℂ (fun w => pointValue (E.exp w).toMul.left f) v :=
  ExponentialMapSanity.differentiableAt E.isExponentialMap h f

/-- A linear map identifies the tangent spaces of two exponential uniformizations of `A` and carries
the exponential map of one to that of the other.
Catalogue: nt-con-exponential-uniformization-of-an-abelian-variety. -/
theorem exists_linearEquiv (E E' : ExponentialUniformization A) :
    ∃ α : E.Lie ≃ₗ[ℂ] E'.Lie, ∀ v, E'.exp (α v) = E.exp v := by
  let β := E.tangent.trans E'.tangent.symm
  have hβ (v : E.Lie) : E'.tangent (β v) = E.tangent v := E'.tangent.apply_symm_apply _
  let α : E.Lie ≃ₗ[ℂ] E'.Lie :=
    { β with
      map_smul' := fun c v => E'.tangent.injective <| Additive.toMul.injective <| by
        change (E'.tangent (β (c • v))).toMul = (E'.tangent (c • β v)).toMul
        rw [hβ, E.tangent_smul, E'.tangent_smul, hβ] }
  have h := ComplementaryLemmas.ExponentialMap.comp_linear E'.isExponentialMap
    (α : E.Lie →ₗ[ℂ] E'.Lie).toContinuousLinearMap
  have h' : (fun v => (E'.tangent (α v)).toMul) = fun v => (E.tangent v).toMul :=
    funext fun v => congrArg Additive.toMul (hβ v)
  exact ⟨α, DFunLike.congr_fun
    (ExponentialMapSanity.eq_of_isExponentialMap (h' ▸ h) E.isExponentialMap)⟩

/-- **The torus `(Tgt₀A)/Λ` is determined by `A`**: two exponential uniformizations have isomorphic
tori, compatibly with their maps to `A(ℂ)`.
Catalogue: nt-con-exponential-uniformization-of-an-abelian-variety. -/
theorem exists_torus_iso (E E' : ExponentialUniformization A) :
    ∃ i : E.torus ≅ E'.torus, ∀ x, E'.torusHom (ComplexTorus.Hom.toFun i.hom x) = E.torusHom x := by
  have map (E E' : ExponentialUniformization A) :
      ∃ f : E.torus ⟶ E'.torus, ∀ x, E'.torusHom (ComplexTorus.Hom.toFun f x) = E.torusHom x := by
    obtain ⟨α, hα⟩ := exists_linearEquiv E E'
    let β : E.torus.V →ₗ[ℂ] E'.torus.V := α.toLinearMap
    have h (v : E.torus.V) (hv : v ∈ E.torus.L) : β v ∈ E'.torus.L := (hα v).trans hv
    refine ⟨⟨QuotientAddGroup.map E.torus.L.toAddSubgroup E'.torus.L.toAddSubgroup
      β.toAddMonoidHom h, β, h, fun _ => rfl⟩, fun x => ?_⟩
    induction x using QuotientAddGroup.induction_on with
    | H v => exact hα v
  obtain ⟨f, hf⟩ := map E E'
  obtain ⟨g, hg⟩ := map E' E
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
  · refine ComplexTorus.Hom.ext (funext fun x => (torusHom_bijective E).1 ?_)
    exact (hg _).trans (hf x)
  · refine ComplexTorus.Hom.ext (funext fun x => (torusHom_bijective E').1 ?_)
    exact (hf _).trans (hg x)

/-- `rank Λ = 2 dim Tgt₀A`.
Catalogue: nt-con-exponential-uniformization-of-an-abelian-variety. -/
theorem finrank_lattice (E : ExponentialUniformization A) :
    Module.finrank ℤ E.torus.L = 2 * Module.finrank ℂ E.Lie := by
  obtain ⟨⟨r, e, hli, hspan⟩, hfull⟩ := E.torus.isFull
  have hliZ : LinearIndependent ℤ e := hli.restrict_scalars' ℤ
  have h1 : Module.finrank ℤ E.torus.L = r := by
    rw [← hspan, finrank_span_eq_card hliZ, Fintype.card_fin]
  have h2 : Module.finrank ℝ E.torus.V = r := by
    have : Submodule.span ℝ (Set.range e) = ⊤ := by
      rw [← hfull, ← hspan, Submodule.span_span_of_tower]
    have b := Module.Basis.mk hli (this ▸ le_rfl : (⊤ : Submodule ℝ E.Lie) ≤ _)
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  exact (h1.trans h2.symm).trans (finrank_real_of_complex _)

/-- (Degenerate) Every exponential uniformization of the point `Spec ℂ` has `Tgt₀ = 0`: `A(ℂ)` is
one point, so `Λ = ker exp` is all of `Tgt₀`, and a `ℤ`-span of `ℝ`-independent vectors is a real
space only when it is `0` (this uses `isFull`; without it any `Lie` with `exp = 0` would do).
Catalogue: nt-con-exponential-uniformization-of-an-abelian-variety. -/
theorem subsingleton_lie_point (E : ExponentialUniformization (𝟙_ (Over (Spec (.of ℂ))))) :
    Subsingleton E.Lie := by
  obtain ⟨⟨r, e, hli, hspan⟩, hfull⟩ := E.isFull
  have htop : Submodule.span ℝ (Set.range e) = ⊤ := by
    rw [← hfull, ← hspan, Submodule.span_span_of_tower]
  let b := Module.Basis.mk hli (htop ▸ le_rfl : (⊤ : Submodule ℝ E.Lie) ≤ _)
  have hb : ∀ v : E.Lie, ∀ i, b.repr v i ∈ Set.range (algebraMap ℤ ℝ) := by
    intro v
    rw [← b.mem_span_iff_repr_mem ℤ, Module.Basis.coe_mk, hspan]
    exact AddMonoidHom.mem_ker.mpr (Subsingleton.elim _ _)
  refine ⟨fun v w => b.repr.injective (Finsupp.ext fun i => ?_)⟩
  by_contra hne
  set t := b.repr (v - w) i with ht
  have ht0 : t ≠ 0 := by
    rw [ht, map_sub, Finsupp.sub_apply, sub_ne_zero]
    exact hne
  obtain ⟨n, hn⟩ := hb ((2 * t)⁻¹ • (v - w)) i
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← ht, algebraMap_int_eq, eq_intCast] at hn
  have hn' : (n : ℝ) = 1 / 2 := by rw [hn]; field_simp
  have h1 : (0 : ℝ) < n := by rw [hn']; norm_num
  have h2 : (n : ℝ) < 1 := by rw [hn']; norm_num
  have h1' : 0 < n := by exact_mod_cast h1
  have h2' : n < 1 := by exact_mod_cast h2
  omega

end Uniformization

section TorusH1

/-- `H₁(V/Λ, ℤ)` has weight `-1`.
Catalogue: nt-con-integral-hodge-structure-on-h-1-of-a-complex-torus. -/
theorem hodgeStructureH1_isOfWeight (X : ComplexTorus.{0}) :
    X.hodgeStructureH1.IsOfWeight (-1) := by
  rw [HodgeStructure.IsOfWeight, eq_top_iff]
  intro v _
  simp only [HodgeStructure.weightComponent, Submodule.mem_comap, Submodule.restrictScalars_mem]
  have hle : (⨆ pq, X.hodgeStructureH1.component pq) ≤
      ⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = -1), X.hodgeStructureH1.component pq := by
    refine iSup_le fun pq => ?_
    by_cases h : pq.1 + pq.2 = -1
    · exact le_iSup₂_of_le pq h le_rfl
    · have h1 : pq ≠ (-1, 0) := by rintro rfl; simp at h
      have h2 : pq ≠ (0, -1) := by rintro rfl; simp at h
      simp only [ComplexTorus.hodgeStructureH1, h1, h2, if_false, bot_le]
  exact hle (X.hodgeStructureH1.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top)

/-- (Convention) `e : ℂ ⊗ Λ → V`, `z ⊗ λ ↦ zλ`, is injective on `V^{-1,0}`: `h(z)` acts by `z` on
`V^{-1,0} ≅ V` (Milne's dictionary), and `V^{0,-1} = ker e`, not `V^{-1,0}`.
Catalogue: nt-con-integral-hodge-structure-on-h-1-of-a-complex-torus. -/
theorem eq_zero_of_mem_component_of_liftBaseChange_eq_zero (X : ComplexTorus)
    {x : ℂ ⊗[ℤ] X.L} (hx : x ∈ X.hodgeStructureH1.component (-1, 0))
    (he : X.L.subtype.liftBaseChange ℂ x = 0) : x = 0 := by
  have h01 : x ∈ X.hodgeStructureH1.component (0, -1) := by
    simpa [ComplexTorus.hodgeStructureH1] using he
  have hd := X.hodgeStructureH1.isInternal.submodule_iSupIndep.pairwiseDisjoint
    (show ((-1, 0) : ℤ × ℤ) ≠ (0, -1) by decide)
  exact (Submodule.disjoint_def.1 hd) x hx h01

/-- The Hodge structure on `H₁` has type `⊆ {(-1,0),(0,-1)}`.
Catalogue: nt-con-integral-hodge-structure-on-h-1-of-a-complex-torus. -/
theorem hodgeStructureH1_type_subset (X : ComplexTorus) :
    X.hodgeStructureH1.type ⊆ {(-1, 0), (0, -1)} := by
  intro pq hpq
  simp only [HodgeStructure.type, Set.mem_ofPred_eq, ComplexTorus.hodgeStructureH1] at hpq
  by_contra hc
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
  simp [hc.1, hc.2] at hpq

/-- (Test, degenerate half) For `V = 0` (`M` a point, `Λ = 0`) the Hodge structure is trivial.
Catalogue: nt-con-integral-hodge-structure-on-h-1-of-a-complex-torus. -/
theorem hodgeStructureH1_type_of_subsingleton (X : ComplexTorus) [Subsingleton X.V] :
    X.hodgeStructureH1.type = ∅ := by
  have : Subsingleton X.L := inferInstance
  have : Subsingleton (ℂ ⊗[ℤ] X.L) := inferInstance
  ext pq
  simp [HodgeStructure.type, Submodule.eq_bot_of_subsingleton]

/-- For a nonzero torus (e.g. an elliptic curve `ℂ/Λ`) the type is exactly
`{(-1,0),(0,-1)}`.
Catalogue: nt-con-integral-hodge-structure-on-h-1-of-a-complex-torus. -/
theorem hodgeStructureH1_type_of_nontrivial (X : ComplexTorus) [Nontrivial X.V] :
    X.hodgeStructureH1.type = {(-1, 0), (0, -1)} := by
  obtain ⟨⟨r, e, hli, hspan⟩, hfull⟩ := X.isFull
  have : Module.Free ℤ X.L := by
    rw [← hspan]
    exact Module.Free.of_basis (Module.Basis.span (hli.restrict_scalars' ℤ))
  obtain ⟨v, hvL, hv0⟩ : ∃ v ∈ X.L, v ≠ 0 := by
    by_contra hc
    push Not at hc
    have : (⊤ : Submodule ℝ X.V) = ⊥ := by
      rw [← hfull, Submodule.span_eq_bot]
      exact hc
    exact top_ne_bot this
  have hx : (1 : ℂ) ⊗ₜ[ℤ] (⟨v, hvL⟩ : X.L) ≠ 0 :=
    one_tmul_ne_zero (algebraMap ℤ ℂ).injective_int (fun h => hv0 (congrArg Subtype.val h))
  set h := X.hodgeStructureH1
  have hother : ∀ pq, pq ≠ ((-1, 0) : ℤ × ℤ) → pq ≠ (0, -1) → h.component pq = ⊥ := by
    intro pq h1 h2
    by_contra hne
    rcases hodgeStructureH1_type_subset X hne with h' | h'
    · exact h1 h'
    · exact h2 h'
  have hswap : ∀ p q : ℤ, h.component (p, q) = ⊥ → h.component (q, p) = ⊥ := by
    intro p q hpq
    rw [Submodule.eq_bot_iff]
    intro y hy
    have := h.conj_mem q p y hy
    rw [hpq, Submodule.mem_bot] at this
    rw [← complexConj_complexConj y, this, map_zero]
  have hboth : h.component (-1, 0) = ⊥ → False := by
    intro h10
    have h01 := hswap _ _ h10
    have hall : ∀ pq, h.component pq = ⊥ := by
      intro pq
      by_cases a : pq = (-1, 0)
      · rw [a]; exact h10
      by_cases b : pq = (0, -1)
      · rw [b]; exact h01
      exact hother pq a b
    have htop := h.isInternal.submodule_iSup_eq_top
    have hbot : (⊤ : Submodule ℂ (ℂ ⊗[ℤ] X.L)) = ⊥ := htop.symm.trans (iSup_eq_bot.2 hall)
    exact hx ((Submodule.mem_bot ℂ).1 (hbot ▸ Submodule.mem_top))
  apply Set.Subset.antisymm (hodgeStructureH1_type_subset X)
  intro pq hpq
  rcases hpq with rfl | hpq
  · exact hboth
  · rw [Set.mem_singleton_iff.1 hpq]
    exact fun h01 => hboth (hswap _ _ h01)

end TorusH1

section VHS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℂ E H} [I.Boundaryless] {S : TopCat.{0}} [ChartedSpace H S]
  [IsManifold I ⊤ S] {F : VariationOfIntegralHodgeStructure I S}

/-- `ψ_s` itself, not `±ψ_s`, is positive: `0 < Re ψ_s(x, Cx)` for every nonzero real `x` of
weight `n(s)`.
Catalogue: nt-def-polarization-of-a-variation-of-hodge-structures. -/
theorem polarization_pos (P : F.Polarization) (s : S) (x : ℂ ⊗[ℤ] F.sheaf.presheaf.stalk s)
    (hx : x ∈ ⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = F.weight s), (F.hodge s).component pq)
    (hc : TensorProduct.complexConj ℤ _ x = x) (h0 : x ≠ 0) :
    0 < ((P.form s).baseChange ℂ x (((F.hodge s).hodgeAction
      (Units.mk0 Complex.I Complex.I_ne_zero) : Module.End ℂ _) x)).re :=
  ((P.isPolarization s).2.2 x hx hc h0).2

/-- The stalk pairing is nonzero at every nonzero stalk.
Catalogue: nt-def-polarization-of-a-variation-of-hodge-structures. -/
theorem form_ne_zero (P : F.Polarization) (s : S) [Nontrivial (F.sheaf.presheaf.stalk s)] :
    P.form s ≠ 0 := by
  intro h0
  obtain ⟨v, hv⟩ := exists_ne (0 : F.sheaf.presheaf.stalk s)
  have : Module.Free ℤ (F.sheaf.presheaf.stalk s) := F.free_stalk s
  have hw := F.isOfWeight s
  unfold HodgeStructure.IsOfWeight HodgeStructure.weightComponent at hw
  have hx : (1 : ℂ) ⊗ₜ v ∈ ⨆ pq : ℤ × ℤ, ⨆ (_ : pq.1 + pq.2 = F.weight s),
      (F.hodge s).component pq := by
    have := hw ▸ (Submodule.mem_top : v ∈ (⊤ : Submodule ℤ _))
    exact this
  have hp := P.isPolarization s
  rw [h0] at hp
  exact not_isPolarization_zero _ _ _ hx (complexConj_one_tmul v)
    (one_tmul_ne_zero (algebraMap ℤ ℂ).injective_int hv) hp

/-- (Degenerate) Over an empty base every variation has a polarization.
Catalogue: nt-def-polarization-of-a-variation-of-hodge-structures. -/
theorem nonempty_polarization_of_isEmpty [IsEmpty S] : Nonempty F.Polarization :=
  ⟨⟨fun s => isEmptyElim s, fun _ _ _ => IsLocallyConstant.of_constant _ fun a _ =>
    (IsEmpty.false (a.1 : S)).elim, fun s => isEmptyElim s⟩⟩

/-- A polarization is determined by its stalk pairings.
Catalogue: nt-def-polarization-of-a-variation-of-hodge-structures. -/
theorem polarization_ext (P Q : F.Polarization) (h : P.form = Q.form) : P = Q := by
  cases P; cases Q; cases h; rfl

end VHS

section GaussianModel

open HodgeStructure

variable {R : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ] [IsScalarTower R ℝ ℂ]
  {V : Type*} [AddCommGroup V] [Module R V]

/-- `h_ℂ(z₁, z₂)` acts on `V^{p,q}` by `z₁^{-p} z₂^{-q}`. -/
theorem hodgeActionC_apply_of_mem (h : HodgeStructure R V) (z : ℂˣ × ℂˣ) {p q : ℤ}
    {x : ℂ ⊗[R] V} (hx : x ∈ h.component (p, q)) :
    (h.hodgeActionC z : Module.End ℂ (ℂ ⊗[R] V)) x =
      ((z.1 : ℂ) ^ (-p) * (z.2 : ℂ) ^ (-q)) • x := by
  set e := LinearEquiv.ofBijective (DirectSum.coeLinearMap h.component) h.isInternal
  have he : e.symm x = DirectSum.lof ℂ (ℤ × ℤ) (fun i => h.component i) (p, q) ⟨x, hx⟩ := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (DirectSum.coeLinearMap_of (A := h.component) (p, q) ⟨x, hx⟩).symm
  have hd : DFinsupp.mapRange.linearEquiv (fun pq : ℤ × ℤ => LinearEquiv.smulOfUnit
      (M := h.component pq) (z.1 ^ (-pq.1) * z.2 ^ (-pq.2))) (e.symm x) =
      DirectSum.lof ℂ (ℤ × ℤ) (fun i => h.component i) (p, q)
        ((z.1 ^ (-p) * z.2 ^ (-q) : ℂˣ) • ⟨x, hx⟩) := by
    rw [he]
    exact DFinsupp.mapRange_single (hf := fun _ => map_zero _)
  change e (DFinsupp.mapRange.linearEquiv _ (e.symm x)) = _
  rw [hd]
  refine (DirectSum.coeLinearMap_of (A := h.component) (p, q) _).trans ?_
  simp [Units.smul_def]

/-- `h(z)` acts on `V^{p,q}` by `z^{-p} z̄^{-q}`. -/
theorem hodgeAction_apply_of_mem (h : HodgeStructure R V) (z : ℂˣ) {p q : ℤ}
    {x : ℂ ⊗[R] V} (hx : x ∈ h.component (p, q)) :
    (h.hodgeAction z : Module.End ℂ (ℂ ⊗[R] V)) x =
      ((z : ℂ) ^ (-p) * (starRingEnd ℂ z) ^ (-q)) • x := by
  rw [show h.hodgeAction z = h.hodgeActionC (z, Units.map (starRingEnd ℂ : ℂ →* ℂ) z) from rfl,
    hodgeActionC_apply_of_mem h _ hx]
  rfl

/-- `ℂ ⊗_ℚ ℚ² ≅ ℂ²`. -/
abbrev eC : ℂ ⊗[ℚ] (Fin 2 → ℚ) ≃ₗ[ℂ] (Fin 2 → ℂ) := TensorProduct.piScalarRight ℚ ℂ ℂ (Fin 2)

/-- `eC (z ⊗ v) = (v₀ z, v₁ z)`. -/
theorem eC_tmul (z : ℂ) (v : Fin 2 → ℚ) : eC (z ⊗ₜ v) = fun i => (v i : ℂ) * z := by
  rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  funext i; rw [Rat.smul_def]

/-- Under `eC`, conjugation on `ℂ ⊗_ℚ ℚ²` is coordinatewise complex conjugation. -/
theorem eC_complexConj (x : ℂ ⊗[ℚ] (Fin 2 → ℚ)) (i : Fin 2) :
    eC (TensorProduct.complexConj ℚ (Fin 2 → ℚ) x) i = starRingEnd ℂ (eC x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z v =>
    simp only [TensorProduct.complexConj, TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply,
      AlgEquiv.restrictScalars_apply, Complex.conjAe_coe, LinearMap.id_apply, eC_tmul,
      map_mul, map_ratCast]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

/-- `eC (1 ⊗ v) = v`. -/
theorem eC_one_tmul (v : Fin 2 → ℚ) : eC ((1 : ℂ) ⊗ₜ v) = fun i => (v i : ℂ) := by
  rw [eC_tmul]; simp

/-- Two lines `ℂ(1, τ)`, `ℂ(1, σ)` with `τ ≠ σ` are complementary in `ℂ²`. -/
theorem isCompl_lines_of_ne {τ σ : ℂ} (hd : τ - σ ≠ 0) :
    IsCompl (ℂ ∙ ![(1 : ℂ), τ]) (ℂ ∙ ![1, σ]) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x h1 h2
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 h2
    have h0 := congrFun hb 0
    have h1' := congrFun hb 1
    simp at h0 h1'
    subst h0
    have : b * (τ - σ) = 0 := by rw [mul_sub, h1', sub_self]
    rcases mul_eq_zero.1 this with ha | ha
    · rw [ha, zero_smul]
    · exact absurd ha hd
  · rw [codisjoint_iff, eq_top_iff]
    intro y _
    rw [Submodule.mem_sup]
    refine ⟨((y 1 - y 0 * σ) / (τ - σ)) • ![1, τ],
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      ((y 0 * τ - y 1) / (τ - σ)) • ![1, σ],
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
    funext i
    fin_cases i
    · simp; field_simp; ring
    · simp; field_simp; ring

/-- The line `ℂ(1, i)`. -/
def holLine : Submodule ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ)) := (ℂ ∙ ![1, Complex.I]).comap eC.toLinearMap

/-- The line `ℂ(1, -i)`. -/
def antiLine : Submodule ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ)) := (ℂ ∙ ![1, -Complex.I]).comap eC.toLinearMap

/-- `ℂ(1, i)` and `ℂ(1, -i)` are complementary in `ℂ ⊗_ℚ ℚ²`. -/
theorem isCompl_holLine_antiLine : IsCompl holLine antiLine :=
  (OrderIso.isCompl_iff (Submodule.orderIsoMapComap eC).symm).1
    (isCompl_lines_of_ne (by rw [sub_neg_eq_add, ← two_mul]; simp))

/-- Membership in `ℂ(1, i)`. -/
theorem mem_holLine_iff (x : ℂ ⊗[ℚ] (Fin 2 → ℚ)) :
    x ∈ holLine ↔ ∃ c : ℂ, c • ![1, Complex.I] = eC x := by
  change eC x ∈ ℂ ∙ _ ↔ _; exact Submodule.mem_span_singleton

/-- Membership in `ℂ(1, -i)`. -/
theorem mem_antiLine_iff (x : ℂ ⊗[ℚ] (Fin 2 → ℚ)) :
    x ∈ antiLine ↔ ∃ c : ℂ, c • ![1, -Complex.I] = eC x := by
  change eC x ∈ ℂ ∙ _ ↔ _; exact Submodule.mem_span_singleton

/-- `ℂ(1, i) ≠ 0`. -/
theorem holLine_ne_bot : holLine ≠ ⊥ := by
  intro h
  have hm : eC.symm ![1, Complex.I] ∈ holLine :=
    (mem_holLine_iff _).2 ⟨1, by rw [LinearEquiv.apply_symm_apply, one_smul]⟩
  rw [h, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hm
  simpa using congrFun hm 0

/-- `ℂ(1, -i) ≠ 0`. -/
theorem antiLine_ne_bot : antiLine ≠ ⊥ := by
  intro h
  have hm : eC.symm ![1, -Complex.I] ∈ antiLine :=
    (mem_antiLine_iff _).2 ⟨1, by rw [LinearEquiv.apply_symm_apply, one_smul]⟩
  rw [h, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hm
  simpa using congrFun hm 0

/-- Conjugation carries `ℂ(1, i)` into `ℂ(1, -i)`. -/
theorem conj_mem_antiLine {x} (hx : x ∈ holLine) :
    TensorProduct.complexConj ℚ (Fin 2 → ℚ) x ∈ antiLine := by
  obtain ⟨c, hc⟩ := (mem_holLine_iff x).1 hx
  refine (mem_antiLine_iff _).2 ⟨starRingEnd ℂ c, funext fun i => ?_⟩
  rw [eC_complexConj, ← hc]
  fin_cases i <;> simp

/-- Conjugation carries `ℂ(1, -i)` into `ℂ(1, i)`. -/
theorem conj_mem_holLine {x} (hx : x ∈ antiLine) :
    TensorProduct.complexConj ℚ (Fin 2 → ℚ) x ∈ holLine := by
  obtain ⟨c, hc⟩ := (mem_antiLine_iff x).1 hx
  refine (mem_holLine_iff _).2 ⟨starRingEnd ℂ c, funext fun i => ?_⟩
  rw [eC_complexConj, ← hc]
  fin_cases i <;> simp

/-- The components of `H₁`: `V^{-1,0} = ℂ(1, -i)`, `V^{0,-1} = ℂ(1, i)`, zero elsewhere. -/
def h1Component (pq : ℤ × ℤ) : Submodule ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ)) :=
  if pq = (-1, 0) then antiLine else if pq = (0, -1) then holLine else ⊥

/-- The components other than `(-1,0)` and `(0,-1)` vanish. -/
theorem h1Component_eq_bot {pq : ℤ × ℤ} (h1 : pq ≠ (-1, 0)) (h2 : pq ≠ (0, -1)) :
    h1Component pq = ⊥ := by
  rw [h1Component, if_neg h1, if_neg h2]

/-- `V^{-1,0} = ℂ(1, -i)`. -/
theorem h1Component_neg_one_zero : h1Component (-1, 0) = antiLine := by simp [h1Component]

/-- `V^{0,-1} = ℂ(1, i)`. -/
theorem h1Component_zero_neg_one : h1Component (0, -1) = holLine := by simp [h1Component]

/-- `ℂ ⊗_ℚ ℚ² = ℂ(1, -i) ⊕ ℂ(1, i)`. -/
theorem isInternal_h1Component : DirectSum.IsInternal h1Component := by
  rw [← DirectSum.isInternal_ne_bot_iff]
  have hi : h1Component (-1, 0) ≠ ⊥ := by rw [h1Component_neg_one_zero]; exact antiLine_ne_bot
  have hj : h1Component (0, -1) ≠ ⊥ := by rw [h1Component_zero_neg_one]; exact holLine_ne_bot
  refine (DirectSum.isInternal_submodule_iff_isCompl _ (i := ⟨(-1, 0), hi⟩) (j := ⟨(0, -1), hj⟩)
    (by simp) ?_).2 ?_
  · ext ⟨k, hk⟩
    simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.mk.injEq,
      true_iff]
    by_contra hne
    push Not at hne
    exact hk (h1Component_eq_bot hne.1 hne.2)
  · rw [h1Component_neg_one_zero, h1Component_zero_neg_one]
    exact isCompl_holLine_antiLine.symm

/-- The Hodge structure of `H₁(ℂ/ℤ[i], ℚ) = ℚ²`: `V^{-1,0} = ℂ(1, -i)`, `V^{0,-1} = ℂ(1, i)`. -/
def h1Hodge : HodgeStructure ℚ (Fin 2 → ℚ) where
  component := h1Component
  isInternal := isInternal_h1Component
  conj_mem p q x hx := by
    by_cases h1 : (p, q) = ((-1 : ℤ), (0 : ℤ))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      rw [h1Component_neg_one_zero] at hx
      rw [h1Component_zero_neg_one]
      exact conj_mem_holLine hx
    by_cases h2 : (p, q) = ((0 : ℤ), (-1 : ℤ))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      rw [h1Component_zero_neg_one] at hx
      rw [h1Component_neg_one_zero]
      exact conj_mem_antiLine hx
    rw [h1Component_eq_bot h1 h2, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact zero_mem _

/-- Every vector lies in the weight-`(-1)` part. -/
theorem top_le_h1WeightNegOne :
    (⊤ : Submodule ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ))) ≤
      ⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = -1), h1Hodge.component pq := by
  rw [← isCompl_holLine_antiLine.sup_eq_top]
  refine sup_le ?_ ?_
  · exact le_iSup₂_of_le (f := fun (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = -1) => h1Hodge.component pq)
      (0, -1) (by norm_num) h1Component_zero_neg_one.ge
  · exact le_iSup₂_of_le (f := fun (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = -1) => h1Hodge.component pq)
      (-1, 0) (by norm_num) h1Component_neg_one_zero.ge

/-- The weight gradation: `ℚ²` in weight `-1`, zero elsewhere. -/
theorem weightComponent_h1Hodge (n : ℤ) :
    h1Hodge.weightComponent n = if n = -1 then ⊤ else ⊥ := by
  split_ifs with hn
  · subst hn
    refine eq_top_iff.2 fun v _ => ?_
    simp only [HodgeStructure.weightComponent, Submodule.mem_comap,
      Submodule.restrictScalars_mem, TensorProduct.mk_apply]
    exact top_le_h1WeightNegOne Submodule.mem_top
  · refine eq_bot_iff.2 fun v hv => ?_
    have hbot : (⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = n), h1Hodge.component pq) = ⊥ := by
      refine eq_bot_iff.2 (iSup₂_le fun pq hpq => ?_)
      have h1 : pq ≠ (-1, 0) := by rintro rfl; exact hn (by simpa using hpq.symm)
      have h2 : pq ≠ (0, -1) := by rintro rfl; exact hn (by simpa using hpq.symm)
      exact (h1Component_eq_bot h1 h2).le
    simp only [HodgeStructure.weightComponent, Submodule.mem_comap,
      Submodule.restrictScalars_mem, hbot, Submodule.mem_bot, TensorProduct.mk_apply] at hv
    rw [Submodule.mem_bot]
    funext i
    have := congrFun (eC_one_tmul v) i
    rw [hv, map_zero, Pi.zero_apply] at this
    rw [Pi.zero_apply]; exact_mod_cast this.symm

/-- The weight gradation of `h1Hodge` is defined over `ℚ`. -/
theorem isInternal_weightComponent_h1Hodge :
    DirectSum.IsInternal h1Hodge.weightComponent := by
  rw [show h1Hodge.weightComponent = fun j => if j = -1 then ⊤ else ⊥ from
      funext weightComponent_h1Hodge,
    DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun i => ?_, eq_top_iff.2 (le_iSup_of_le (-1) (by simp))⟩
  by_cases hi : i = -1
  · exact disjoint_bot_right.mono_right (iSup₂_le fun j hj => by simp [hi ▸ hj])
  · simp [hi]

/-- The Weil operator `C = h(i)` of `h1Hodge` is the rotation `(a, b) ↦ (-b, a)`: it is `i` on
`V^{-1,0} = ℂ(1, -i)` and `-i` on `V^{0,-1} = ℂ(1, i)`. -/
theorem eC_hodgeAction_I_h1Hodge (x : ℂ ⊗[ℚ] (Fin 2 → ℚ)) :
    eC ((h1Hodge.hodgeAction (Units.mk0 Complex.I Complex.I_ne_zero) :
      Module.End ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ))) x) = ![-(eC x 1), eC x 0] := by
  have hx : x ∈ holLine ⊔ antiLine := by
    rw [isCompl_holLine_antiLine.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  have hy' : y ∈ h1Hodge.component (0, -1) := by rwa [← h1Component_zero_neg_one] at hy
  have hz' : z ∈ h1Hodge.component (-1, 0) := by rwa [← h1Component_neg_one_zero] at hz
  obtain ⟨c, hc⟩ := (mem_holLine_iff y).1 hy
  obtain ⟨d, hd⟩ := (mem_antiLine_iff z).1 hz
  rw [map_add, hodgeAction_apply_of_mem _ _ hy', hodgeAction_apply_of_mem _ _ hz']
  simp only [map_add, map_smul, ← hc, ← hd, Units.val_mk0, Complex.conj_I]
  funext i
  fin_cases i
  · simp; ring_nf
  · simp; ring_nf; simp [Complex.I_sq]

/-- The symplectic form `s(x, y) = x₀ y₁ - x₁ y₀` on `ℚ²`. -/
def sympForm : BilinForm ℚ (Fin 2 → ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => x 0 * y 1 - x 1 * y 0) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)

/-- The complexified symplectic form in coordinates. -/
theorem sympForm_baseChange (x y : ℂ ⊗[ℚ] (Fin 2 → ℚ)) :
    sympForm.baseChange ℂ x y = eC x 0 * eC y 1 - eC x 1 * eC y 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', Pi.add_apply]; ring
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy', Pi.add_apply]; ring
    | tmul b w =>
      rw [LinearMap.BilinForm.baseChange_tmul, eC_tmul, eC_tmul]
      simp [sympForm, Rat.smul_def]; ring

/-- Elements of the components of `h1Hodge`. -/
theorem mem_h1Component {pq : ℤ × ℤ} {x : ℂ ⊗[ℚ] (Fin 2 → ℚ)}
    (hx : x ∈ h1Hodge.component pq) :
    (pq = (0, -1) ∧ ∃ c : ℂ, c • ![1, Complex.I] = eC x) ∨
      (pq = (-1, 0) ∧ ∃ c : ℂ, c • ![1, -Complex.I] = eC x) ∨ x = 0 := by
  by_cases h1 : pq = (0, -1)
  · subst h1
    exact Or.inl ⟨rfl, (mem_holLine_iff x).1 (by rwa [← h1Component_zero_neg_one])⟩
  by_cases h2 : pq = (-1, 0)
  · subst h2
    exact Or.inr (Or.inl ⟨rfl, (mem_antiLine_iff x).1 (by rwa [← h1Component_neg_one_zero])⟩)
  change x ∈ h1Component pq at hx
  rw [h1Component_eq_bot h2 h1, Submodule.mem_bot] at hx
  exact Or.inr (Or.inr hx)

/-- `s(x, y) = x₀ y₁ - x₁ y₀` polarizes `H₁(ℂ/ℤ[i], ℚ)` in weight `-1`: `s(x, Cx) = x₀² + x₁²`. -/
theorem isPolarization_h1Hodge : h1Hodge.IsPolarization (-1) sympForm := by
  dsimp only [HodgeStructure.IsPolarization]
  refine ⟨?_, ?_, ?_⟩
  · intro p q p' q' x y _ _ hx hy hne
    rw [sympForm_baseChange]
    rcases mem_h1Component hx with ⟨h1, c, hc⟩ | ⟨h1, c, hc⟩ | rfl
    · rcases mem_h1Component hy with ⟨h2, d, hd⟩ | ⟨h2, d, hd⟩ | rfl
      · rw [← hc, ← hd]; simp; ring
      · simp only [Prod.mk.injEq] at h1 h2; omega
      · simp
    · rcases mem_h1Component hy with ⟨h2, d, hd⟩ | ⟨h2, d, hd⟩ | rfl
      · simp only [Prod.mk.injEq] at h1 h2; omega
      · rw [← hc, ← hd]; simp; ring
      · simp
    · simp
  · intro x _ y _
    rw [sympForm_baseChange, sympForm_baseChange, eC_hodgeAction_I_h1Hodge,
      eC_hodgeAction_I_h1Hodge]
    simp; ring
  · intro x _ hconj hx0
    rw [sympForm_baseChange, eC_hodgeAction_I_h1Hodge]
    have hr : ∀ i, starRingEnd ℂ (eC x i) = eC x i := fun i => by
      rw [← eC_complexConj, hconj]
    obtain ⟨a, ha⟩ : ∃ a : ℝ, (a : ℂ) = eC x 0 := ⟨_, Complex.conj_eq_iff_re.1 (hr 0)⟩
    obtain ⟨b, hb⟩ : ∃ b : ℝ, (b : ℂ) = eC x 1 := ⟨_, Complex.conj_eq_iff_re.1 (hr 1)⟩
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h
      push Not at h
      apply hx0
      apply eC.injective
      funext i
      fin_cases i
      · simp [← ha, h.1]
      · simp [← hb, h.2]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ← ha, ← hb]
    refine ⟨by simp [Complex.mul_im], ?_⟩
    have : ((a : ℂ) * a - b * -b).re = a * a + b * b := by simp [Complex.mul_re]
    rw [this]
    rcases hab with h | h
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg b]
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg a]

/-- `H₁(ℂ/ℤ[i], ℚ)` has type `{(-1, 0), (0, -1)}`. -/
theorem h1Hodge_type_subset : h1Hodge.type ⊆ {(-1, 0), (0, -1)} := by
  intro pq hpq
  by_contra h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
  exact hpq (h1Component_eq_bot h.1 h.2)

/-- `H₁(ℂ/ℤ[i], ℚ)`, the rational Hodge structure `ℚ²` of type `{(-1,0), (0,-1)}`. -/
abbrev h1Rational : RationalHodgeStructure.{0} :=
  { carrier := Fin 2 → ℚ, hodge := h1Hodge,
    isInternal_weight := isInternal_weightComponent_h1Hodge }

/-- `Ẑ = ∏_p ℤ_p ⊂ 𝔸_f`, the finite adèles integral at every prime. -/
def zHat : Subring 𝔸f :=
  ⨅ v : IsDedekindDomain.HeightOneSpectrum ℤ, ((v.adicCompletionIntegers ℚ).toSubring.comap
    (RestrictedProduct.evalRingHom (fun v : IsDedekindDomain.HeightOneSpectrum ℤ =>
      v.adicCompletion ℚ) v) : Subring 𝔸f)

/-- The lattice `Ẑ ⊗ ℤ² = Ẑ² ⊂ 𝔸_f ⊗_ℚ ℚ² = 𝔸_f²`, both coordinates in `Ẑ`. -/
def zHatLattice : Set (𝔸f ⊗[ℚ] (Fin 2 → ℚ)) :=
  {x | ∀ i, TensorProduct.piScalarRight ℚ 𝔸f 𝔸f (Fin 2) x i ∈ zHat}

open Pointwise in
/-- `K = GSp(ψ)(Ẑ)` for `(V, ψ) = (ℚ², s)`: the similitudes `g` of `ψ_{𝔸_f}` with `g(Ẑ²) = Ẑ²`
and multiplier in `Ẑ^×`, the compact open subgroup `∏_p GSp₂(ℤ_p)` of `GSp(ψ)(𝔸_f)`. -/
def levelZHat : Subgroup (similitudeGroup (sympForm.baseChange 𝔸f)) :=
  (MulAction.stabilizer (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] (Fin 2 → ℚ))) zHatLattice).comap
      ((MonoidHom.fst _ _).comp (similitudeGroup _).subtype) ⊓
    zHat.toSubmonoid.units.comap (multiplier _)

/-- MODEL. A point of `H_K` (Milne, *Introduction to Shimura varieties*, p. 70) for
`(V, ψ) = (ℚ², s)` at the compact open level `K = GSp(ψ)(Ẑ)`: `H₁(E, ℚ)` of `E = ℂ/ℤ[i]`
(type `{(-1,0),(0,-1)}`, `V^{-1,0} = ℂ(1, -i)`), polarized by `s`, with the level `η K`,
`η = id : V(𝔸_f) → H₁(E, 𝔸_f)`.
Catalogue: nt-def-the-moduli-set-h-k-of-polarized-rational-hodge-structures-wi. -/
def gaussianHodgeTripleZHat : SiegelModularVariety.HodgeTriple sympForm levelZHat where
  W := h1Rational
  type_subset := h1Hodge_type_subset
  s := sympForm
  isPolarization := Or.inl isPolarization_h1Hodge
  level := {η' | ∃ k ∈ levelZHat,
    η' = (k : similitudeGroup _).1.1.toLinearEquiv.trans
      (LinearEquiv.refl 𝔸f (𝔸f ⊗[ℚ] (Fin 2 → ℚ)))}
  level_eq := ⟨LinearEquiv.refl 𝔸f _, ⟨1, fun x y => by simp⟩, rfl⟩

end GaussianModel

section GaussianVHS

open Limits
open scoped Manifold

variable {W : Type*} [AddCommGroup W] [Module ℤ W] (φ : W ≃ₗ[ℤ] (Fin 2 → ℤ))

/-- `ℂ ⊗_ℤ W ≅ ℂ²` induced by `φ : W ≅ ℤ²`. -/
def coordC : ℂ ⊗[ℤ] W ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  (φ.baseChange ℤ ℂ W _).trans (TensorProduct.piScalarRight ℤ ℂ ℂ (Fin 2))

/-- `coordC (z ⊗ w) = (φ(w)₀ z, φ(w)₁ z)`. -/
theorem coordC_tmul (z : ℂ) (w : W) : coordC φ (z ⊗ₜ w) = fun i => (φ w i : ℂ) * z := by
  simp [coordC, LinearEquiv.baseChange, TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul, zsmul_eq_mul]

/-- `coordC` commutes with complex conjugation. -/
theorem coordC_complexConj (x : ℂ ⊗[ℤ] W) (i : Fin 2) :
    coordC φ (TensorProduct.complexConj ℤ W x) i = starRingEnd ℂ (coordC φ x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z w => simp [TensorProduct.complexConj, coordC_tmul]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

/-- The lines of `H₁(ℂ/ℤ[i])` in `ℂ²`: `V^{-1,0} = ℂ(1, -i)`, `V^{0,-1} = ℂ(1, i)`. -/
def lineC (pq : ℤ × ℤ) : Submodule ℂ (Fin 2 → ℂ) :=
  if pq = (-1, 0) then ℂ ∙ ![1, -Complex.I] else if pq = (0, -1) then ℂ ∙ ![1, Complex.I] else ⊥

theorem lineC_eq_bot {pq : ℤ × ℤ} (h1 : pq ≠ (-1, 0)) (h2 : pq ≠ (0, -1)) : lineC pq = ⊥ := by
  rw [lineC, if_neg h1, if_neg h2]

theorem lineC_neg_one_zero : lineC (-1, 0) = ℂ ∙ ![1, -Complex.I] := by simp [lineC]

theorem lineC_zero_neg_one : lineC (0, -1) = ℂ ∙ ![1, Complex.I] := by simp [lineC]

/-- `ℂ² = ℂ(1, -i) ⊕ ℂ(1, i)`. -/
theorem isInternal_lineC : DirectSum.IsInternal lineC := by
  have hc : IsCompl (ℂ ∙ ![(1 : ℂ), -Complex.I]) (ℂ ∙ ![1, Complex.I]) :=
    isCompl_lines_of_ne (by rw [sub_eq_add_neg, ← neg_add, ← two_mul]; simp)
  have hne : ∀ τ : ℂ, (ℂ ∙ ![(1 : ℂ), τ]) ≠ ⊥ := fun τ h => by
    have := (Submodule.span_singleton_eq_bot.1 h)
    simpa using congrFun this 0
  rw [← DirectSum.isInternal_ne_bot_iff]
  have hi : lineC (-1, 0) ≠ ⊥ := by rw [lineC_neg_one_zero]; exact hne _
  have hj : lineC (0, -1) ≠ ⊥ := by rw [lineC_zero_neg_one]; exact hne _
  refine (DirectSum.isInternal_submodule_iff_isCompl _ (i := ⟨(-1, 0), hi⟩) (j := ⟨(0, -1), hj⟩)
    (by simp) ?_).2 ?_
  · ext ⟨k, hk⟩
    simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.mk.injEq,
      true_iff]
    by_contra hne'
    push Not at hne'
    exact hk (lineC_eq_bot hne'.1 hne'.2)
  · rw [lineC_neg_one_zero, lineC_zero_neg_one]
    exact hc

/-- The Hodge structure of `H₁(ℂ/ℤ[i], ℤ)` on `W ≅ ℤ²`: `V^{p,q} = coordC⁻¹(lineC (p,q))`.
-/
def gaussHodge : HodgeStructure ℤ W where
  component pq := (lineC pq).comap (coordC φ).toLinearMap
  isInternal := by
    have h := isInternal_lineC
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h ⊢
    let e := (Submodule.orderIsoMapComap (coordC φ)).symm
    refine ⟨(iSupIndep_map_orderIso_iff e).2 h.1, ?_⟩
    have := e.map_iSup lineC
    rw [h.2, OrderIso.map_top] at this
    exact this.symm
  conj_mem p q x hx := by
    have hconj : ∀ (c τ : ℂ), c • ![1, τ] = coordC φ x →
        starRingEnd ℂ c • ![1, starRingEnd ℂ τ] = coordC φ (TensorProduct.complexConj ℤ W x) := by
      intro c τ hc
      funext i
      rw [coordC_complexConj, ← hc]
      fin_cases i <;> simp
    change coordC φ x ∈ lineC (p, q) at hx
    change coordC φ (TensorProduct.complexConj ℤ W x) ∈ lineC (q, p)
    by_cases h1 : (p, q) = ((-1 : ℤ), (0 : ℤ))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      rw [lineC_neg_one_zero, Submodule.mem_span_singleton] at hx
      obtain ⟨c, hc⟩ := hx
      rw [lineC_zero_neg_one, Submodule.mem_span_singleton]
      exact ⟨starRingEnd ℂ c, by rw [← hconj c _ hc, map_neg, Complex.conj_I, neg_neg]⟩
    by_cases h2 : (p, q) = ((0 : ℤ), (-1 : ℤ))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      rw [lineC_zero_neg_one, Submodule.mem_span_singleton] at hx
      obtain ⟨c, hc⟩ := hx
      rw [lineC_neg_one_zero, Submodule.mem_span_singleton]
      exact ⟨starRingEnd ℂ c, by rw [← hconj c _ hc, Complex.conj_I]⟩
    rw [lineC_eq_bot h1 h2, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hx
    rw [hx, map_zero, map_zero]
    exact zero_mem _

/-- Membership in the components of `gaussHodge`. -/
theorem mem_gaussHodge_component {pq : ℤ × ℤ} {x : ℂ ⊗[ℤ] W} :
    x ∈ (gaussHodge φ).component pq ↔ coordC φ x ∈ lineC pq := Iff.rfl

/-- `gaussHodge` has weight `-1`. -/
theorem isOfWeight_gaussHodge : (gaussHodge φ).IsOfWeight (-1) := by
  rw [HodgeStructure.IsOfWeight, eq_top_iff]
  intro v _
  simp only [HodgeStructure.weightComponent, Submodule.mem_comap, Submodule.restrictScalars_mem]
  have hle : (⨆ pq, (gaussHodge φ).component pq) ≤
      ⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = -1), (gaussHodge φ).component pq := by
    refine iSup_le fun pq => ?_
    by_cases h : pq.1 + pq.2 = -1
    · exact le_iSup₂_of_le pq h le_rfl
    · have h1 : pq ≠ (-1, 0) := by rintro rfl; simp at h
      have h2 : pq ≠ (0, -1) := by rintro rfl; simp at h
      intro x hx
      rw [mem_gaussHodge_component, lineC_eq_bot h1 h2, Submodule.mem_bot,
        LinearEquiv.map_eq_zero_iff] at hx
      rw [hx]
      exact zero_mem _
  exact hle ((gaussHodge φ).isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top)

/-- `s(x, y) = x₀ y₁ - x₁ y₀` on `ℤ²`. -/
def sympFormZ : BilinForm ℤ (Fin 2 → ℤ) :=
  LinearMap.mk₂ ℤ (fun x y => x 0 * y 1 - x 1 * y 0) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)

/-- The form `s ∘ (φ × φ)` on `W`. -/
def gaussForm : BilinForm ℤ W := sympFormZ.compl₁₂ φ.toLinearMap φ.toLinearMap

/-- The complexified form in the coordinates `coordC`. -/
theorem gaussForm_baseChange (x y : ℂ ⊗[ℤ] W) :
    (gaussForm φ).baseChange ℂ x y =
      coordC φ x 0 * coordC φ y 1 - coordC φ x 1 * coordC φ y 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', Pi.add_apply]; ring
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy', Pi.add_apply]; ring
    | tmul b w =>
      rw [LinearMap.BilinForm.baseChange_tmul, coordC_tmul, coordC_tmul]
      simp [gaussForm, sympFormZ, zsmul_eq_mul]; ring

/-- The Weil operator `C = h(i)` of `gaussHodge` is `(a, b) ↦ (-b, a)` in `coordC`. -/
theorem coordC_hodgeAction_I (x : ℂ ⊗[ℤ] W) :
    coordC φ (((gaussHodge φ).hodgeAction (Units.mk0 Complex.I Complex.I_ne_zero) :
      Module.End ℂ (ℂ ⊗[ℤ] W)) x) = ![-(coordC φ x 1), coordC φ x 0] := by
  have hx : coordC φ x ∈ (ℂ ∙ ![1, Complex.I]) ⊔ (ℂ ∙ ![1, -Complex.I]) := by
    rw [(isCompl_lines_of_ne (τ := Complex.I) (σ := -Complex.I)
      (by rw [sub_neg_eq_add, ← two_mul]; simp)).sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hz
  have hy' : (coordC φ).symm (c • ![1, Complex.I]) ∈ (gaussHodge φ).component (0, -1) := by
    rw [mem_gaussHodge_component, LinearEquiv.apply_symm_apply, lineC_zero_neg_one]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hz' : (coordC φ).symm (d • ![1, -Complex.I]) ∈ (gaussHodge φ).component (-1, 0) := by
    rw [mem_gaussHodge_component, LinearEquiv.apply_symm_apply, lineC_neg_one_zero]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hxe : x = (coordC φ).symm (c • ![1, Complex.I]) +
      (coordC φ).symm (d • ![1, -Complex.I]) := by
    apply (coordC φ).injective
    rw [map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hyz]
  rw [hxe, map_add, hodgeAction_apply_of_mem _ _ hy', hodgeAction_apply_of_mem _ _ hz']
  simp only [map_add, map_smul, LinearEquiv.apply_symm_apply, Units.val_mk0, Complex.conj_I]
  funext i
  fin_cases i
  · simp; ring_nf
  · simp; ring_nf; simp [Complex.I_sq]

/-- Elements of the components of `gaussHodge`. -/
theorem mem_gaussHodge_component' {pq : ℤ × ℤ} {x : ℂ ⊗[ℤ] W}
    (hx : x ∈ (gaussHodge φ).component pq) :
    (pq = (0, -1) ∧ ∃ c : ℂ, c • ![1, Complex.I] = coordC φ x) ∨
      (pq = (-1, 0) ∧ ∃ c : ℂ, c • ![1, -Complex.I] = coordC φ x) ∨ x = 0 := by
  rw [mem_gaussHodge_component] at hx
  by_cases h1 : pq = (0, -1)
  · subst h1
    rw [lineC_zero_neg_one] at hx
    exact Or.inl ⟨rfl, Submodule.mem_span_singleton.1 hx⟩
  by_cases h2 : pq = (-1, 0)
  · subst h2
    rw [lineC_neg_one_zero] at hx
    exact Or.inr (Or.inl ⟨rfl, Submodule.mem_span_singleton.1 hx⟩)
  rw [lineC_eq_bot h2 h1, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hx
  exact Or.inr (Or.inr hx)

/-- `s ∘ (φ × φ)` polarizes `gaussHodge φ` in weight `-1`: `s(x, Cx) = x₀² + x₁²`. -/
theorem isPolarization_gaussHodge : (gaussHodge φ).IsPolarization (-1) (gaussForm φ) := by
  dsimp only [HodgeStructure.IsPolarization]
  refine ⟨?_, ?_, ?_⟩
  · intro p q p' q' x y _ _ hx hy hne
    rw [gaussForm_baseChange]
    rcases mem_gaussHodge_component' φ hx with ⟨h1, c, hc⟩ | ⟨h1, c, hc⟩ | rfl
    · rcases mem_gaussHodge_component' φ hy with ⟨h2, d, hd⟩ | ⟨h2, d, hd⟩ | rfl
      · rw [← hc, ← hd]; simp; ring
      · simp only [Prod.mk.injEq] at h1 h2; omega
      · simp
    · rcases mem_gaussHodge_component' φ hy with ⟨h2, d, hd⟩ | ⟨h2, d, hd⟩ | rfl
      · simp only [Prod.mk.injEq] at h1 h2; omega
      · rw [← hc, ← hd]; simp; ring
      · simp
    · simp
  · intro x _ y _
    rw [gaussForm_baseChange, gaussForm_baseChange, coordC_hodgeAction_I, coordC_hodgeAction_I]
    simp; ring
  · intro x _ hconj hx0
    rw [gaussForm_baseChange, coordC_hodgeAction_I]
    have hr : ∀ i, starRingEnd ℂ (coordC φ x i) = coordC φ x i := fun i => by
      rw [← coordC_complexConj, hconj]
    obtain ⟨a, ha⟩ : ∃ a : ℝ, (a : ℂ) = coordC φ x 0 := ⟨_, Complex.conj_eq_iff_re.1 (hr 0)⟩
    obtain ⟨b, hb⟩ : ∃ b : ℝ, (b : ℂ) = coordC φ x 1 := ⟨_, Complex.conj_eq_iff_re.1 (hr 1)⟩
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h
      push Not at h
      apply hx0
      apply (coordC φ).injective
      funext i
      fin_cases i
      · simp [← ha, h.1]
      · simp [← hb, h.2]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ← ha, ← hb]
    refine ⟨by simp [Complex.mul_im], ?_⟩
    have : ((a : ℂ) * a - b * -b).re = a * a + b * b := by simp [Complex.mul_re]
    rw [this]
    rcases hab with h | h
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg b]
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg a]

/-- `F^p` of `gaussHodge` in the coordinates `coordC`. -/
theorem filtration_gaussHodge (p : ℤ) :
    (gaussHodge φ).filtration p =
      (⨆ (pq : ℤ × ℤ) (_ : p ≤ pq.1), lineC pq).comap (coordC φ).toLinearMap := by
  change (⨆ (pq : ℤ × ℤ) (_ : p ≤ pq.1), (lineC pq).comap (coordC φ).toLinearMap) = _
  simp only [Submodule.comap_equiv_eq_map_symm, Submodule.map_iSup]

/-- `coordC` is natural in linear maps compatible with the coordinates. -/
theorem coordC_baseChange {M N : Type*} [AddCommGroup M] [Module ℤ M] [AddCommGroup N]
    [Module ℤ N] (f : M →ₗ[ℤ] N) (φM : M ≃ₗ[ℤ] (Fin 2 → ℤ)) (φN : N ≃ₗ[ℤ] (Fin 2 → ℤ))
    (h : ∀ x, φN (f x) = φM x) (y : ℂ ⊗[ℤ] M) :
    coordC φN (f.baseChange ℂ y) = coordC φM y := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul z x => rw [LinearMap.baseChange_tmul, coordC_tmul, coordC_tmul, h]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A basis of `F ⊆ ℂ²` pulled back by `coordC` spans `coordC⁻¹(F)`. -/
theorem span_coordC_symm {F : Submodule ℂ (Fin 2 → ℂ)} {ι : Type*} (b : Module.Basis ι ℂ F) :
    Submodule.span ℂ (Set.range fun j => (coordC φ).symm (b j : Fin 2 → ℂ)) =
      F.comap (coordC φ).toLinearMap := by
  have hr : Set.range (fun j => (coordC φ).symm (b j : Fin 2 → ℂ)) =
      (coordC φ).symm.toLinearMap '' (F.subtype '' Set.range b) := by
    ext; simp
  rw [hr, Submodule.span_image, Submodule.span_image, b.span_eq, Submodule.map_top,
    Submodule.range_subtype, Submodule.comap_equiv_eq_map_symm]

/-- The complex plane `ℂ`, as a topological space. -/
abbrev planeC : TopCat.{0} := TopCat.of ℂ

/-- `ℂ`, charted by itself. -/
instance chartedSpacePlaneC : ChartedSpace ℂ planeC := inferInstanceAs (ChartedSpace ℂ ℂ)

/-- `ℂ` is a complex manifold. -/
instance isManifoldPlaneC : IsManifold 𝓘(ℂ, ℂ) ⊤ planeC :=
  inferInstanceAs (IsManifold 𝓘(ℂ, ℂ) ⊤ ℂ)

/-- `ℤ²` as a `ℤ`-module. -/
abbrev intZ2 : ModuleCat.{0} ℤ := ModuleCat.of ℤ (Fin 2 → ℤ)

/-- The constant presheaf `ℤ²` on `ℂ`. -/
abbrev constPresheaf2 : planeC.Presheaf (ModuleCat.{0} ℤ) := (Functor.const _).obj intZ2

/-- The sheafification of the constant presheaf `ℤ²`, as a presheaf. -/
abbrev sheafZ2 : planeC.Presheaf (ModuleCat.{0} ℤ) :=
  sheafify (Opens.grothendieckTopology planeC) constPresheaf2

/-- The constant sheaf `ℤ²_ℂ`. -/
abbrev constZ2 : planeC.Sheaf (ModuleCat.{0} ℤ) :=
  (constantSheaf (Opens.grothendieckTopology planeC) (ModuleCat.{0} ℤ)).obj intZ2

attribute [local instance] IsFiltered.isConnected in
/-- The stalk of `ℤ²_ℂ` is `ℤ²`. -/
def stalkIso2 (s : planeC) : sheafZ2.stalk s ≅ intZ2 :=
  haveI := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso s (ModuleCat.{0} ℤ)
    constPresheaf2
  (asIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℤ) s).map
    (toSheafify (Opens.grothendieckTopology planeC) constPresheaf2))).symm ≪≫
      colimit.isoColimitCocone ⟨constCocone _ intZ2, isColimitConstCocone _ intZ2⟩

/-- The germ at `t` of the constant section `m` is `m`, as morphisms. -/
theorem toSheafify_germ_stalkIso2 (W : Opens planeC) (t : planeC) (ht : t ∈ W) :
    (toSheafify (Opens.grothendieckTopology planeC) constPresheaf2).app (op W) ≫
      sheafZ2.germ W t ht ≫ (stalkIso2 t).hom = 𝟙 intZ2 := by
  rw [← Category.assoc, ← TopCat.Presheaf.stalkFunctor_map_germ]
  unfold stalkIso2
  erw [Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc, IsIso.hom_inv_id_assoc]
  exact colimit.isoColimitCocone_ι_hom _ _

/-- The germ at `t` of the constant section `m` is `m`. -/
theorem stalkIso2_germ_toSheafify (W : Opens planeC) (t : planeC) (ht : t ∈ W)
    (m : Fin 2 → ℤ) : (stalkIso2 t).hom (sheafZ2.germ W t ht
      ((toSheafify (Opens.grothendieckTopology planeC) constPresheaf2).app (op W) m)) = m := by
  have := ConcreteCategory.congr_hom (toSheafify_germ_stalkIso2 W t ht) m
  simp only [ConcreteCategory.comp_apply] at this
  exact this

/-- `t ↦ φ_t(x_t) ∈ ℤ²` is locally constant on `U` for a section `x` over `U`. -/
theorem isLocallyConstant_stalkIso2_germ (U : Opens planeC) (x : ToType (sheafZ2.obj (op U))) :
    IsLocallyConstant fun t : U => (stalkIso2 t).hom (sheafZ2.germ U t t.2 x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro t₀
  have hg : sheafZ2.germ U t₀ t₀.2 x = sheafZ2.germ ⊤ t₀ (by simp)
      ((toSheafify (Opens.grothendieckTopology planeC) constPresheaf2).app (op ⊤)
        ((stalkIso2 t₀).hom (sheafZ2.germ U t₀ t₀.2 x))) := by
    apply (ConcreteCategory.bijective_of_isIso (stalkIso2 t₀.1).hom).1
    rw [stalkIso2_germ_toSheafify]
  obtain ⟨W, hW, iU, iT, e⟩ := sheafZ2.germ_eq t₀.1 t₀.2 (by simp) _ _ hg
  filter_upwards [(W.isOpen.preimage continuous_subtype_val).mem_nhds hW] with t ht
  change (stalkIso2 t).hom (sheafZ2.germ U t t.2 x) = _
  rw [← sheafZ2.germ_res_apply iU t ht x, e, sheafZ2.germ_res_apply, stalkIso2_germ_toSheafify]

/-- The restriction of `ℤ²_ℂ` to an open is constant. -/
theorem isConstant_sheafRestrict_constZ2 (U : Opens planeC) :
    (U.sheafRestrict.obj constZ2).IsConstant (Opens.grothendieckTopology U) := by
  have hU : Topology.IsOpenEmbedding
      (TopCat.Hom.hom (TopCat.ofHom (X := TopCat.of U) ⟨_, continuous_subtype_val⟩)) :=
    U.isOpenEmbedding
  have := hU.functor_isContinuous
  have : hU.isOpenMap.functor.IsCocontinuous (Opens.grothendieckTopology U)
      (Opens.grothendieckTopology planeC) := by
    rw [hU.isOpenMap.adjunction.isCocontinuous_iff_coverPreserving]
    exact coverPreserving_opens_map (X := TopCat.of U) (Y := planeC)
      (TopCat.ofHom ⟨_, continuous_subtype_val⟩)
  exact Sheaf.isConstant_of_iso _
    ((hU.isOpenMap.functor.pushforwardContinuousSheafificationCompatibility (ModuleCat.{0} ℤ)
      (Opens.grothendieckTopology U) (Opens.grothendieckTopology planeC)).app
        ((Functor.const _).obj intZ2)).symm

/-- On `U` with bijective germs, `χ_s = φ_s ∘ germ_s : F(U) ≅ ℤ²`. -/
def sectionCoord (U : Opens planeC) {s : planeC} (hs : s ∈ U)
    (hb : Function.Bijective (constZ2.presheaf.germ U s hs).hom) :
    ToType (constZ2.presheaf.obj (op U)) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  (LinearEquiv.ofBijective _ hb).trans (stalkIso2 s).toLinearEquiv

/-- `χ_s` is locally constant in `s`. -/
theorem eventually_sectionCoord_eq (U : Opens planeC)
    (hU : ∀ s (hs : s ∈ U), Function.Bijective (constZ2.presheaf.germ U s hs).hom)
    {s₀ : planeC} (hs₀ : s₀ ∈ U) :
    ∀ᶠ s in nhds s₀, ∃ hs : s ∈ U,
      sectionCoord U hs (hU s hs) = sectionCoord U hs₀ (hU s₀ hs₀) := by
  have key : ∀ x, ∀ᶠ s in nhds s₀, ∃ hs : s ∈ U,
      (stalkIso2 s).hom (sheafZ2.germ U s hs x) = (stalkIso2 s₀).hom (sheafZ2.germ U s₀ hs₀ x) := by
    intro x
    have hf := isLocallyConstant_stalkIso2_germ U x
    have ho := U.isOpen.isOpenMap_subtype_val _ (hf.isOpen_fiber
      ((stalkIso2 s₀).hom (sheafZ2.germ U s₀ hs₀ x)))
    filter_upwards [ho.mem_nhds ⟨⟨s₀, hs₀⟩, rfl, rfl⟩] with s ⟨t, ht, hts⟩
    subst hts
    exact ⟨t.2, ht⟩
  let χ₀ := sectionCoord U hs₀ (hU s₀ hs₀)
  filter_upwards [Filter.eventually_all.2 fun i : Fin 2 => key (χ₀.symm (Pi.single i 1)),
    U.isOpen.mem_nhds hs₀] with s hall hs
  refine ⟨hs, ?_⟩
  have hid : (sectionCoord U hs (hU s hs)).toLinearMap ∘ₗ χ₀.symm.toLinearMap = LinearMap.id := by
    refine (Pi.basisFun ℤ (Fin 2)).ext fun i => ?_
    obtain ⟨_, h⟩ := hall i
    rw [LinearMap.comp_apply, Pi.basisFun_apply, LinearMap.id_apply]
    exact h.trans (χ₀.apply_symm_apply _)
  refine LinearEquiv.ext fun x => ?_
  have := LinearMap.congr_fun hid (χ₀ x)
  simpa using this

/-- The constant variation `H₁(ℂ/ℤ[i], ℤ) = ℤ²` on `ℂ`: the constant sheaf `ℤ²_ℂ`, every
stalk of weight `-1` and type `{(-1,0),(0,-1)}` with `V^{-1,0} = ℂ(1, -i)`, constant frames. -/
def gaussVar : VariationOfIntegralHodgeStructure 𝓘(ℂ, ℂ) planeC where
  sheaf := constZ2
  isLocallyConstant _ := ⟨⊤, trivial, isConstant_sheafRestrict_constZ2 ⊤⟩
  free_stalk s := Module.Free.of_equiv (stalkIso2 s).toLinearEquiv.symm
  finite_stalk s := Module.Finite.equiv (stalkIso2 s).toLinearEquiv.symm
  hodge s := gaussHodge (stalkIso2 s).toLinearEquiv
  weight _ := -1
  isLocallyConstant_weight := IsLocallyConstant.const _
  isOfWeight s := isOfWeight_gaussHodge _
  isVariation := by
    intro U hU p
    let Fp : Submodule ℂ (Fin 2 → ℂ) := ⨆ (pq : ℤ × ℤ) (_ : p ≤ pq.1), lineC pq
    let b := Module.finBasis ℂ Fp
    refine ⟨Module.finrank ℂ Fp, fun s₀ hs₀ =>
      ⟨fun j _ => (coordC (sectionCoord U hs₀ (hU s₀ hs₀))).symm (b j), ?_⟩⟩
    filter_upwards [eventually_sectionCoord_eq U hU hs₀] with s ⟨hs, hχ⟩
    have hg : ∀ y, (constZ2.presheaf.germ U s hs).hom.baseChange ℂ y =
        (coordC (stalkIso2 s).toLinearEquiv).symm (coordC (sectionCoord U hs (hU s hs)) y) :=
      fun y => (coordC _).eq_symm_apply.2
        (coordC_baseChange (constZ2.presheaf.germ U s hs).hom _ _ (fun _ => rfl) y)
    rw [hχ] at hg
    refine ⟨hs, ?_, ?_, fun φ j => ⟨mdifferentiableAt_const, fun _ => mfderiv_const⟩⟩
    · simp only [hg, LinearEquiv.apply_symm_apply]
      exact (b.linearIndependent.map' Fp.subtype (Submodule.ker_subtype _)).map' _
        (LinearEquiv.ker _)
    · simp only [hg, LinearEquiv.apply_symm_apply]
      exact (span_coordC_symm _ b).trans (filtration_gaussHodge _ p).symm

/-- MODEL. A polarization of a non-trivial variation (Milne, *Introduction to Shimura varieties*,
p. 122): the constant variation `H₁(ℂ/ℤ[i], ℤ) = ℤ²` on `ℂ`, of weight `-1` and type
`{(-1,0),(0,-1)}` (`V^{-1,0} = ℂ(1, -i)`, Weil operator `C(a, b) = (-b, a) ≠ id`), polarized by
`ψ_s(x, y) = x₀ y₁ - x₁ y₀` in the stalk coordinates (`ψ(x, Cx) = x₀² + x₁² > 0`).
Catalogue: nt-def-polarization-of-a-variation-of-hodge-structures. -/
def gaussPolarization : gaussVar.Polarization where
  form s := gaussForm (stalkIso2 s).toLinearEquiv
  isLocallyConstant U x y :=
    (isLocallyConstant_stalkIso2_germ U x).comp₂ (isLocallyConstant_stalkIso2_germ U y)
      fun a b => sympFormZ a b
  isPolarization _ := isPolarization_gaussHodge _

end GaussianVHS

end SiegelHodgeStructureSanity
