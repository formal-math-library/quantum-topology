import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Derivations of completions and localisations

A derivation `C → M` extends to the completions of `C` and `M` for an ideal of `C`, and to every
localisation of `C`. Maps of rings extend to completions. A module with a connection over `R` pulls
back to a module with a connection over an `R`-algebra with a derivation that extends that of `R`.
-/

open TensorProduct

namespace ComplementaryLemmas

section Derivation

variable {k C M : Type*} [CommRing k] [CommRing C] [Algebra k C] [AddCommGroup M] [Module C M]
  [Module k M]

/-- A derivation `D : C → M` maps `Iⁿ⁺¹` into `Iⁿ M`. -/
theorem derivation_mem_pow_smul_top (D : Derivation k C M) (I : Ideal C) (n : ℕ) {x : C}
    (hx : x ∈ I ^ (n + 1)) : D x ∈ (I ^ n • ⊤ : Submodule C M) := by
  induction n generalizing x with
  | zero => simp only [pow_zero, Ideal.one_eq_top, Submodule.top_smul, Submodule.mem_top]
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun x hx y hy => ?_) fun x y hx hy => ?_
    · rw [D.leibniz]
      refine add_mem (Submodule.smul_mem_smul hx trivial) ?_
      rw [pow_succ', Submodule.mul_smul]
      exact Submodule.smul_mem_smul hy (ih hx)
    · rw [map_add]
      exact add_mem hx hy

variable [IsScalarTower k C M]

/-- A derivation `D : C → M` modulo powers of an ideal: the map `C / Iⁿ⁺¹ → M / Iⁿ M`. -/
noncomputable def adicDerivationLevel (I : Ideal C) (D : Derivation k C M) (n : ℕ) :
    C ⧸ (I ^ (n + 1) • ⊤ : Ideal C) →ₗ[k] M ⧸ (I ^ n • ⊤ : Submodule C M) :=
  Submodule.mapQ ((I ^ (n + 1) • ⊤ : Ideal C).restrictScalars k)
    ((I ^ n • ⊤ : Submodule C M).restrictScalars k) D.toLinearMap fun y hy =>
      derivation_mem_pow_smul_top D I n (by
        simpa only [smul_eq_mul, Ideal.mul_top, Submodule.restrictScalars_mem] using hy)

/-- The extension of a derivation `D : C → M` to the `I`-adic completions of `C` and `M`. -/
noncomputable def adicDerivation (I : Ideal C) (D : Derivation k C M) :
    Derivation k (AdicCompletion I C) (AdicCompletion I M) :=
  Derivation.mk'
    { toFun := fun x => ⟨fun n => adicDerivationLevel I D n (x.val (n + 1)), fun {m n} hmn => by
        obtain ⟨f, hf⟩ := x
        dsimp only
        rw [← hf (Nat.succ_le_succ hmn)]
        induction f (n + 1) using Submodule.Quotient.induction_on with
        | H y => rfl⟩
      map_add' := fun x y => AdicCompletion.ext fun n => map_add _ _ _
      map_smul' := fun c x => AdicCompletion.ext fun n => map_smul _ c _ }
    fun x y => by
      obtain ⟨f, hf⟩ := x
      obtain ⟨g, hg⟩ := y
      refine AdicCompletion.ext fun n => ?_
      change adicDerivationLevel I D n (f (n + 1) * g (n + 1)) =
        f n • adicDerivationLevel I D n (g (n + 1)) + g n • adicDerivationLevel I D n (f (n + 1))
      rw [← hf (Nat.le_succ n), ← hg (Nat.le_succ n)]
      induction f (n + 1) using Submodule.Quotient.induction_on with
      | H x =>
      induction g (n + 1) using Submodule.Quotient.induction_on with
      | H y => exact congrArg Submodule.Quotient.mk (D.leibniz x y)

/-- The actions of `k` and of `Ĉ` on `M̂` are compatible. -/
theorem isScalarTower_adicCompletion (I : Ideal C) :
    IsScalarTower k (AdicCompletion I C) (AdicCompletion I M) where
  smul_assoc c x y := by
    obtain ⟨f, hf⟩ := x
    obtain ⟨g, hg⟩ := y
    refine AdicCompletion.ext fun n => ?_
    change (c • f n) • g n = c • f n • g n
    induction f n using Submodule.Quotient.induction_on with
    | H x =>
    induction g n using Submodule.Quotient.induction_on with
    | H y => exact congrArg Submodule.Quotient.mk (smul_assoc c x y)

theorem adicDerivation_of (I : Ideal C) (D : Derivation k C M) (x : C) :
    adicDerivation I D (AdicCompletion.of I C x) = AdicCompletion.of I M (D x) :=
  AdicCompletion.ext fun _ => rfl

/-- The extension of a derivation `D : C → M` to a formally étale `C`-algebra `T` (here always a
localisation of `C`), with values in `T ⊗_C M`. -/
noncomputable def etaleDerivation (T : Type*) [CommRing T] [Algebra C T] [Algebra k T]
    [IsScalarTower k C T] [Algebra.FormallyEtale C T] (D : Derivation k C M) :
    Derivation k T (T ⊗[C] M) :=
  ((D.liftKaehlerDifferential.baseChange T).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k C T).symm.toLinearMap).compDer
      (KaehlerDifferential.D k T)

theorem etaleDerivation_algebraMap (T : Type*) [CommRing T] [Algebra C T] [Algebra k T]
    [IsScalarTower k C T] [Algebra.FormallyEtale C T] (D : Derivation k C M) (x : C) :
    etaleDerivation T D (algebraMap C T x) = 1 ⊗ₜ D x := by
  simp [etaleDerivation, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

/-- The elements of a localisation `C[1/s]` that a derivation `D` of `C` with `D s = 0` kills: they
are the fractions `x / sⁿ` with `D x = 0`. -/
theorem etaleDerivation_away_eq_zero_iff (D : Derivation k C M) {s : C} (hs : D s = 0)
    (T : Type*) [CommRing T] [Algebra C T] [Algebra k T] [IsScalarTower k C T]
    [Algebra.FormallyEtale C T] [IsLocalization.Away s T] (z : T) :
    etaleDerivation T D z = 0 ↔
      ∃ (n : ℕ) (x : C), D x = 0 ∧ z * algebraMap C T (s ^ n) = algebraMap C T x := by
  have hpow (n : ℕ) : D (s ^ n) = 0 := by
    rw [Derivation.leibniz_pow, hs, smul_zero, smul_zero]
  have hT (n : ℕ) : etaleDerivation T D (algebraMap C T (s ^ n)) = 0 := by
    rw [etaleDerivation_algebraMap, hpow, tmul_zero]
  constructor
  · intro h
    obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj s z
    rw [← map_pow] at hx
    have h1 : (1 : T) ⊗ₜ[C] D x = 0 := by
      rw [← etaleDerivation_algebraMap, ← hx, Derivation.leibniz, hT, h, smul_zero, smul_zero,
        add_zero]
    have : IsLocalizedModule (Submonoid.powers s) (TensorProduct.mk C T M 1) :=
      (isLocalizedModule_iff_isBaseChange _ T _).mpr (TensorProduct.isBaseChange C M T)
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers s)
      (TensorProduct.mk C T M 1)).mp h1
    refine ⟨n + m, s ^ m * x, ?_, ?_⟩
    · rw [Derivation.leibniz, hpow, smul_zero, add_zero]
      exact hm
    · rw [pow_add, map_mul, ← mul_assoc, hx, map_mul, mul_comm]
  · rintro ⟨n, x, hx, hz⟩
    have h1 := congrArg (etaleDerivation T D) hz
    rw [Derivation.leibniz, hT, smul_zero, zero_add, etaleDerivation_algebraMap, hx,
      tmul_zero] at h1
    have hu : IsUnit (algebraMap C T (s ^ n)) :=
      IsLocalization.map_units T (⟨_, n, rfl⟩ : Submonoid.powers s)
    exact hu.smul_eq_zero.mp h1

end Derivation

/-- Two maps with the Leibniz rule from a localisation `T` of `C` to a `T`-module are equal if they
agree on `C`. -/
theorem eq_of_leibniz_of_isLocalization {C T N : Type*} [CommRing C] [CommRing T] [Algebra C T]
    (S : Submonoid C) [IsLocalization S T] [AddCommGroup N] [Module T N] {f g : T → N}
    (hf : ∀ x y, f (x * y) = x • f y + y • f x) (hg : ∀ x y, g (x * y) = x • g y + y • g x)
    (h : ∀ x, f (algebraMap C T x) = g (algebraMap C T x)) (t : T) : f t = g t := by
  obtain ⟨⟨x, s⟩, hx⟩ := IsLocalization.surj S t
  have h' : f (t * algebraMap C T s) = g (t * algebraMap C T s) := by rw [hx, h]
  rw [hf, hg, h, add_right_inj] at h'
  exact (IsLocalization.map_units T s).smul_left_cancel.mp h'

section Completion

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The ring map `R̂ → Ŝ` of adic completions induced by `f : R → S` with `f(I) ⊆ J`. -/
noncomputable def adicMap (I : Ideal R) (J : Ideal S) (f : R →+* S) (hf : I ≤ J.comap f) :
    AdicCompletion I R →+* AdicCompletion J S :=
  have hpow (k : ℕ) := (Ideal.pow_right_mono hf k).trans (Ideal.le_comap_pow f k)
  AdicCompletion.liftRingHom J
    (fun n => (Ideal.quotientMap (J ^ n) f (hpow n)).comp (AdicCompletion.evalₐ I n).toRingHom)
    fun {m n} hmn => by
      ext x
      obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective _ _ x
      change Ideal.Quotient.factorPow _ hmn (Ideal.quotientMap _ _ (hpow n)
          (AdicCompletion.evalₐ _ n (AdicCompletion.mk _ _ c))) =
        Ideal.quotientMap _ _ (hpow m) (AdicCompletion.evalₐ _ m (AdicCompletion.mk _ _ c))
      rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk,
        Ideal.quotientMap_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.eq, ← map_sub, ← neg_sub]
      refine neg_mem (hpow m ?_)
      simpa only [smul_eq_mul, Ideal.mul_top] using SModEq.sub_mem.mp (c.2 hmn)

theorem adicMap_of (I : Ideal R) (J : Ideal S) (f : R →+* S) (hf : I ≤ J.comap f) (x : R) :
    adicMap I J f hf (AdicCompletion.of I R x) = AdicCompletion.of J S (f x) :=
  AdicCompletion.ext fun _ => rfl

/-- The extension `R̂ → S` of `f : R → S` with `f(I) ⊆ J` to the `I`-adic completion of `R`, for a
`J`-adically complete ring `S`. -/
noncomputable def adicExtend (I : Ideal R) (J : Ideal S) [IsAdicComplete J S] (f : R →+* S)
    (hf : I ≤ J.comap f) : AdicCompletion I R →+* S :=
  (AdicCompletion.ofAlgEquiv J).symm.toRingEquiv.toRingHom.comp (adicMap I J f hf)

theorem adicExtend_of (I : Ideal R) (J : Ideal S) [IsAdicComplete J S] (f : R →+* S)
    (hf : I ≤ J.comap f) (x : R) : adicExtend I J f hf (AdicCompletion.of I R x) = f x := by
  rw [adicExtend, RingHom.comp_apply, adicMap_of]
  exact AdicCompletion.ofAlgEquiv_symm_of _ _

/-- The extension `R̂ → S` of `f : R → S` to the `p`-adic completion of `R`, for a `p`-adically
complete ring `S`. -/
noncomputable def adicLift (p : ℕ) [IsAdicComplete (Ideal.span {(p : S)}) S] (f : R →+* S) :
    AdicCompletion (Ideal.span {(p : R)}) R →+* S :=
  adicExtend (Ideal.span {(p : R)}) (Ideal.span {(p : S)}) f
    ((Ideal.span_singleton_le_iff_mem _).mpr (by
      rw [Ideal.mem_comap, map_natCast]; exact Ideal.mem_span_singleton_self _))

theorem adicLift_of (p : ℕ) [IsAdicComplete (Ideal.span {(p : S)}) S] (f : R →+* S) (x : R) :
    adicLift p f (AdicCompletion.of (Ideal.span {(p : R)}) R x) = f x :=
  adicExtend_of _ _ f _ x

end Completion

section Pullback

variable {k R B Ω N E : Type*} [CommRing k] [CommRing R] [CommRing B] [Algebra k B] [Algebra R B]
  [AddCommGroup Ω] [Module R Ω] [AddCommGroup N] [Module B N] [Module k N] [Module R N]
  [IsScalarTower R B N] [AddCommGroup E] [Module R E]

/-- The connection `b ⊗ e ↦ D b ⊗ e + b ∇_E e` on `B ⊗_R E`, for a connection `∇_E` over
`d : R → Ω` and a derivation `D : B → N` that restricts to `d` along `j : Ω → N`. -/
noncomputable def pullbackConnection (D : Derivation k B N) (d : R → Ω) (j : Ω →ₗ[R] N)
    (hj : ∀ r, D (algebraMap R B r) = j (d r)) (nablaE : E →+ Ω ⊗[R] E)
    (hE : ∀ (r : R) (e : E), nablaE (r • e) = r • nablaE e + d r ⊗ₜ e) :
    B ⊗[R] E →+ N ⊗[R] E :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun b => AddMonoidHom.mk' (fun e => D b ⊗ₜ e +
        LinearMap.rTensor E ((LinearMap.lsmul B N b).restrictScalars R ∘ₗ j) (nablaE e))
      fun e e' => by rw [tmul_add, map_add, map_add]; abel) fun b b' => by
        have h : (LinearMap.lsmul B N (b + b')).restrictScalars R ∘ₗ j =
            (LinearMap.lsmul B N b).restrictScalars R ∘ₗ j +
              (LinearMap.lsmul B N b').restrictScalars R ∘ₗ j :=
          LinearMap.ext fun ω => add_smul _ _ _
        ext e
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
        rw [h, LinearMap.rTensor_add, LinearMap.add_apply, map_add, add_tmul]
        abel) fun r b e => by
    have h : (LinearMap.lsmul B N (r • b)).restrictScalars R ∘ₗ j =
        r • ((LinearMap.lsmul B N b).restrictScalars R ∘ₗ j) :=
      LinearMap.ext fun ω => smul_assoc r b (j ω)
    have h' : D (r • b) = r • D b + b • j (d r) := by
      rw [Algebra.smul_def, D.leibniz, hj, algebraMap_smul]
    simp only [AddMonoidHom.mk'_apply]
    rw [h, h', hE, map_add, LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul,
      LinearMap.rTensor_tmul, add_tmul, smul_tmul]
    change _ + _ + _ = _ + (_ + (b • j (d r)) ⊗ₜ[R] e)
    abel

end Pullback

end ComplementaryLemmas
