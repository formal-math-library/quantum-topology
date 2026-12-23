import Canon.AlgebraicGeometry.Group.PDivisible.Classification
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

set_option backward.isDefEq.respectTransparency.types false

open scoped Isocrystal TensorProduct

noncomputable section

namespace WittVector.ClassificationSanity

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]

local notation "𝕎" => WittVector p
local notation "σ" => (WittVector.frobenius : WittVector p k →+* WittVector p k)

/-- The Dieudonné module of `μ_{p^∞}`: `W(k)` with `φ_M = p⁻¹ σ`, of slope `-1`. Here `φ_M` is only
an isomorphism of `M[1/p]`: it does not preserve the lattice `M`. -/
theorem exists_dieudonneModule_slope_neg_one :
    ∃ D : DieudonneModule p k (𝕎 k),
      D.frobenius (1 ⊗ₜ 1) = (p : K(p, k))⁻¹ • ((1 : K(p, k)) ⊗ₜ[𝕎 k] (1 : 𝕎 k)) := by
  let e := TensorProduct.AlgebraTensorModule.rid (𝕎 k) K(p, k) K(p, k)
  let φ : K(p, k) ≃ᶠˡ[p, k] K(p, k) :=
    (FractionRing.frobenius p k).toSemilinearEquiv.trans
      (LinearEquiv.smulOfNeZero K(p, k) K(p, k) (p : K(p, k))⁻¹
        (inv_ne_zero (WittVector.FractionRing.p_nonzero p k)))
  refine ⟨⟨inferInstance, inferInstance, (e.trans φ).trans e.symm⟩, ?_⟩
  apply e.injective
  simp [e, φ]

/-- The underlying `W(k)`-module of a Dieudonné module has no `p`-torsion. -/
theorem DieudonneModule.eq_zero_of_p_smul_eq_zero {M : Type*} [AddCommGroup M]
    [Module (𝕎 k) M] (D : DieudonneModule p k M) {m : M} (hm : (p : 𝕎 k) • m = 0) : m = 0 := by
  have := D.free
  exact (smul_eq_zero_iff_right (WittVector.p_nonzero (p := p) (R := k))).mp hm

/-- `x ↦ p σ(x)` on `W(k)`, the Frobenius of the Honda system of `μ_{p^∞}`. -/
def pFrob : 𝕎 k →ₛₗ[σ] 𝕎 k where
  toFun x := (p : 𝕎 k) * σ x
  map_add' x y := by rw [map_add, mul_add]
  map_smul' c x := by simp only [smul_eq_mul, map_mul]; ring

/-- `μ_{p^∞}`: `M = W(k)`, `F = pσ`, `L = M` is a Honda system, and it is connected. -/
theorem exists_hondaSystem_pFrob_top_isConnected :
    ∃ H : HondaSystem p k (𝕎 k), H.frobenius = pFrob p k ∧ H.hodge = ⊤ ∧ H.IsConnected := by
  have hs : ∀ m : 𝕎 k, σ ((frobeniusEquiv p k).symm m) = m :=
    fun m => (frobeniusEquiv p k).apply_symm_apply m
  have key : ∀ (n : ℕ) (m : 𝕎 k), (⇑(pFrob p k))^[n] m = (p : 𝕎 k) ^ n * (⇑σ)^[n] m := by
    intro n
    induction n with
    | zero => intro m; simp
    | succ n ih =>
      intro m
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      show (p : 𝕎 k) * σ ((p : 𝕎 k) ^ n * (⇑σ)^[n] m) = _
      rw [map_mul, map_pow, map_natCast]
      ring
  refine ⟨
    { free := inferInstance
      finite := inferInstance
      hodge := ⊤
      frobenius := pFrob p k
      exists_frobenius_eq_p_smul := fun m => ⟨(frobeniusEquiv p k).symm m, ?_⟩
      exists_frobenius_eq_sub := fun m => ⟨m, Submodule.mem_top, 0, by rw [map_zero, sub_self]⟩
      mem_p_smul_of_mem_range := fun l _ ⟨x, hx⟩ => ⟨σ x, Submodule.mem_top, hx.symm⟩ },
    rfl, rfl, fun n => ⟨n, fun m => ⟨(⇑σ)^[n] m, key n m⟩⟩⟩
  show (p : 𝕎 k) * σ ((frobeniusEquiv p k).symm m) = (p : 𝕎 k) * m
  rw [hs]

/-- `ℚ_p/ℤ_p`: `M = W(k)`, `F = σ`, `L = 0` is a Honda system, and it is not connected. -/
theorem exists_hondaSystem_frobenius_bot_not_isConnected :
    ∃ H : HondaSystem p k (𝕎 k), H.frobenius = RingHom.toSemilinearMap σ ∧ H.hodge = ⊥ ∧
      ¬ H.IsConnected := by
  have hs : ∀ m : 𝕎 k, σ ((frobeniusEquiv p k).symm m) = m :=
    fun m => (frobeniusEquiv p k).apply_symm_apply m
  refine ⟨
    { free := inferInstance
      finite := inferInstance
      hodge := ⊥
      frobenius := RingHom.toSemilinearMap σ
      exists_frobenius_eq_p_smul := fun m => ⟨(frobeniusEquiv p k).symm ((p : 𝕎 k) • m), hs _⟩
      exists_frobenius_eq_sub := fun m => ⟨0, zero_mem _, (frobeniusEquiv p k).symm m,
        by rw [sub_zero]; exact hs m⟩
      mem_p_smul_of_mem_range := fun l hl _ =>
        ⟨0, zero_mem _, by rw [(Submodule.mem_bot _).mp hl, smul_zero]⟩ }, rfl, rfl, ?_⟩
  intro hc
  obtain ⟨N, hN⟩ := hc 1
  obtain ⟨m', hm'⟩ := hN 1
  change (⇑σ)^[N] 1 = (p : 𝕎 k) ^ 1 • m' at hm'
  rw [Function.iterate_fixed (map_one σ) N, pow_one, smul_eq_mul] at hm'
  have h := congrArg (WittVector.constantCoeff : 𝕎 k →+* k) hm'
  simp only [map_one, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul] at h
  exact one_ne_zero h

omit [PerfectRing k p] in
/-- Not a Honda system: `M = W(k)`, `F = pσ`, `L = 0`, since `L/pL = 0` while `M/F(M) = k`. -/
theorem not_exists_hondaSystem_pFrob_bot :
    ¬ ∃ H : HondaSystem p k (𝕎 k), H.frobenius = pFrob p k ∧ H.hodge = ⊥ := by
  rintro ⟨H, hF, hL⟩
  obtain ⟨l, hl, x, hx⟩ := H.exists_frobenius_eq_sub 1
  rw [hL, Submodule.mem_bot] at hl
  rw [hF, hl, sub_zero] at hx
  have h := congrArg (WittVector.constantCoeff : 𝕎 k →+* k) hx
  change WittVector.constantCoeff ((p : 𝕎 k) * σ x) = _ at h
  simp only [map_one, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul] at h
  exact zero_ne_one h

omit [PerfectRing k p] in
/-- Not a Honda system: `M = W(k)`, `F = σ`, `L = M`, since `L/pL = k → M/F(M) = 0` is not
injective (`1 ∈ L ∩ F(M)` but `1 ∉ pL`). -/
theorem not_exists_hondaSystem_frobenius_top :
    ¬ ∃ H : HondaSystem p k (𝕎 k), H.frobenius = RingHom.toSemilinearMap σ ∧ H.hodge = ⊤ := by
  rintro ⟨H, hF, hL⟩
  obtain ⟨l', -, hl'⟩ := H.mem_p_smul_of_mem_range 1 (by rw [hL]; exact Submodule.mem_top)
    ⟨1, by rw [hF]; exact map_one σ⟩
  have h := congrArg (WittVector.constantCoeff : 𝕎 k →+* k) hl'
  rw [smul_eq_mul] at h
  simp only [map_one, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul] at h
  exact one_ne_zero h

omit [CharP k p] [PerfectRing k p] in
/-- The identity of `M` is a morphism of Honda systems `H → H`. -/
theorem HondaSystem.exists_hom_id {M : Type*} [AddCommGroup M] [Module (𝕎 k) M]
    (H : HondaSystem p k M) : ∃ f : H.Hom H, f.toLinearMap = LinearMap.id :=
  ⟨⟨LinearMap.id, fun _ => rfl, fun _ hl => hl⟩, rfl⟩

/-- `(x, y) ↦ (p σ(x), σ(y))` on `W(k)²`, the Frobenius of an extension of `ℚ_p/ℤ_p` by
`μ_{p^∞}`. -/
def pFrobProd : 𝕎 k × 𝕎 k →ₛₗ[σ] 𝕎 k × 𝕎 k where
  toFun x := ((p : 𝕎 k) * σ x.1, σ x.2)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add, Prod.mk_add_mk]
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul, Prod.smul_mk]
    rw [mul_left_comm]

/-- The Honda system `M = W(k)²`, `F = (pσ, σ)`, `L = W(k) (1, c)`: `L` lifts the line
`k × 0 = M/F(M)` in the direction `(1, c)`. -/
def hondaSystemProd (c : 𝕎 k) : HondaSystem p k (𝕎 k × 𝕎 k) where
  free := inferInstance
  finite := inferInstance
  hodge := (𝕎 k) ∙ ((1 : 𝕎 k), c)
  frobenius := pFrobProd p k
  exists_frobenius_eq_p_smul m :=
    ⟨((frobeniusEquiv p k).symm m.1, (frobeniusEquiv p k).symm ((p : 𝕎 k) * m.2)), by
      have hs : ∀ m : 𝕎 k, σ ((frobeniusEquiv p k).symm m) = m :=
        fun m => (frobeniusEquiv p k).apply_symm_apply m
      show ((p : 𝕎 k) * σ _, σ _) = _
      rw [hs, hs, Prod.smul_def, smul_eq_mul, smul_eq_mul]⟩
  exists_frobenius_eq_sub m :=
    ⟨m.1 • ((1 : 𝕎 k), c), Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      (0, (frobeniusEquiv p k).symm (m.2 - m.1 * c)), by
      have hs : ∀ m : 𝕎 k, σ ((frobeniusEquiv p k).symm m) = m :=
        fun m => (frobeniusEquiv p k).apply_symm_apply m
      show ((p : 𝕎 k) * σ 0, σ _) = _
      rw [hs, map_zero, mul_zero, Prod.smul_mk, smul_eq_mul, smul_eq_mul, mul_one,
        Prod.mk_sub_mk, sub_self]⟩
  mem_p_smul_of_mem_range l hl := by
    rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hl
    have h1 : (p : 𝕎 k) * σ x.1 = a * 1 := congrArg Prod.fst hx
    rw [mul_one] at h1
    refine ⟨σ x.1 • ((1 : 𝕎 k), c),
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
    rw [← h1, smul_smul]

/-- Not a morphism: the identity of `W(k)²` commutes with `F = (pσ, σ)` but does not send
`L = W(k) (1, 0)` into `L' = W(k) (1, 1)`. -/
theorem not_exists_hom_hondaSystemProd_id :
    ¬ ∃ f : (hondaSystemProd p k 0).Hom (hondaSystemProd p k 1), f.toLinearMap = LinearMap.id := by
  rintro ⟨f, hf⟩
  have h := f.map_mem_hodge ((1 : 𝕎 k), 0) (Submodule.mem_span_singleton_self _)
  rw [hf, LinearMap.id_apply] at h
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
  have h1 : a * 1 = 1 := congrArg Prod.fst ha
  have h0 : a * 1 = 0 := congrArg Prod.snd ha
  exact one_ne_zero (h1.symm.trans h0)

/-- The identity of `M` is a morphism of finite Honda systems `H → H`. -/
theorem FiniteHondaSystem.exists_hom_id {M : Type*} [AddCommGroup M] [Module (𝕎 k) M]
    (H : FiniteHondaSystem p k M) : ∃ f : H.Hom H, f.toLinearMap = LinearMap.id :=
  ⟨⟨LinearMap.id, fun _ => rfl, fun _ => rfl, fun _ hl => hl⟩, rfl⟩

/-- For two finite Honda systems on the same `D_k`-module `M` (same `F` and `V`), the identity of
`M` is a morphism `(M, L) → (M, L')` exactly when `L ⊆ L'`. -/
theorem FiniteHondaSystem.exists_hom_id_iff {M : Type*} [AddCommGroup M] [Module (𝕎 k) M]
    (H H' : FiniteHondaSystem p k M) (hF : H.frobenius = H'.frobenius)
    (hV : H.verschiebung = H'.verschiebung) :
    (∃ f : H.Hom H', f.toLinearMap = LinearMap.id) ↔ H.hodge ≤ H'.hodge := by
  constructor
  · rintro ⟨f, hf⟩ l hl
    have h := f.map_mem_hodge l hl
    rwa [hf, LinearMap.id_apply] at h
  · intro hle
    exact ⟨⟨LinearMap.id, fun m => by rw [hF]; rfl, fun m => by rw [hV]; rfl,
      fun _ hl => hle hl⟩, rfl⟩

/-- `μ_{pⁿ}`: the module `M = W(k)/pⁿ` with `F = pσ`, `V = σ⁻¹` and `L = M` is a finite Honda
system. For `n ≥ 2` the module `L` is not killed by `p`: the isomorphism onto `M/F(M)`
starts from `L/pL`, not from `L`. -/
theorem exists_finiteHondaSystem_mu (n : ℕ) :
    ∃ H : FiniteHondaSystem p k (𝕎 k ⧸ Ideal.span {(p : 𝕎 k) ^ n}), H.hodge = ⊤ ∧
      (∀ x : 𝕎 k, H.frobenius (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (p * σ x)) ∧
      ∀ x : 𝕎 k, H.verschiebung (Ideal.Quotient.mk _ x) =
        Ideal.Quotient.mk _ ((frobeniusEquiv p k).symm x) := by
  have hσ (x : 𝕎 k) : σ ((frobeniusEquiv p k).symm x) = x := (frobeniusEquiv p k).apply_symm_apply x
  have hσ' (x : 𝕎 k) : (frobeniusEquiv p k).symm (σ x) = x :=
    (frobeniusEquiv p k).symm_apply_apply x
  set I : Ideal (𝕎 k) := Ideal.span {(p : 𝕎 k) ^ n} with hI
  have hF : ∀ x ∈ I, σ x ∈ I := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    exact Ideal.mem_span_singleton'.2 ⟨σ y, by rw [map_mul, map_pow, map_natCast]⟩
  have hV : ∀ x ∈ I, (frobeniusEquiv p k).symm x ∈ I := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    exact Ideal.mem_span_singleton'.2
      ⟨(frobeniusEquiv p k).symm y, by rw [map_mul, map_pow, map_natCast]⟩
  let s : 𝕎 k ⧸ I →+* 𝕎 k ⧸ I := Ideal.quotientMap I σ hF
  let s' : 𝕎 k ⧸ I →+* 𝕎 k ⧸ I := Ideal.quotientMap I (frobeniusEquiv p k).symm.toRingHom hV
  have hs (x : 𝕎 k ⧸ I) : s (s' x) = x := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk I) (hσ x)
  have hs' (x : 𝕎 k ⧸ I) : s' (s x) = x := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk I) (hσ' x)
  refine ⟨
    { isFiniteLength := isFiniteLength_quotient_span_singleton _
        (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (WittVector.p_nonzero p k)))
      frobenius :=
        { toFun x := (p : 𝕎 k) • s x
          map_add' x y := by rw [map_add, smul_add]
          map_smul' c x := by
            rw [smul_comm]
            congr 1
            obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
            exact congrArg (Ideal.Quotient.mk I) (map_mul σ c x) }
      verschiebung :=
        { toFun := s'
          map_add' := map_add s'
          map_smul' c x := by
            obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
            exact congrArg (Ideal.Quotient.mk I) (map_mul (frobeniusEquiv p k).symm c x) }
      frobenius_verschiebung m := congrArg ((p : 𝕎 k) • ·) (hs m)
      verschiebung_frobenius m := by
        change s' ((p : 𝕎 k) • s m) = _
        rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul, hs']
      hodge := ⊤
      eq_zero_of_verschiebung_eq_zero l _ hl := by
        have h := congrArg s (show s' l = 0 from hl)
        rwa [hs, map_zero] at h
      exists_frobenius_eq_sub m := ⟨m, trivial, 0, by rw [map_zero, sub_self]⟩
      mem_p_smul_of_mem_range l _ := fun ⟨x, hx⟩ => ⟨s x, trivial, hx.symm⟩ },
    rfl, fun x => rfl, fun x => rfl⟩

/-- The residue field `k`, to be made a `W(k)`-module through `W(k) → k`. -/
def Residue (k : Type*) : Type _ := k

instance : AddCommGroup (Residue k) := inferInstanceAs (AddCommGroup k)

instance : Module (𝕎 k) (Residue k) :=
  Module.compHom k (WittVector.constantCoeff : 𝕎 k →+* k)

/-- Not a finite Honda system: `M = k`, `V = 0`, `L = M`, since `V|_L` is not injective. -/
theorem not_exists_finiteHondaSystem_verschiebung_zero_top :
    ¬ ∃ H : FiniteHondaSystem p k (Residue k), H.verschiebung = 0 ∧ H.hodge = ⊤ := by
  rintro ⟨H, hV, hL⟩
  have h := H.eq_zero_of_verschiebung_eq_zero (show Residue k from (1 : k))
    (by rw [hL]; exact Submodule.mem_top) (by rw [hV]; rfl)
  exact one_ne_zero (α := k) h

/-- Not a finite Honda system: `M = k`, `F = 0`, `L = 0`, since `L + F(M) = 0 ≠ M`. -/
theorem not_exists_finiteHondaSystem_frobenius_zero_bot :
    ¬ ∃ H : FiniteHondaSystem p k (Residue k), H.frobenius = 0 ∧ H.hodge = ⊥ := by
  rintro ⟨H, hF, hL⟩
  obtain ⟨l, hl, x, hx⟩ := H.exists_frobenius_eq_sub (show Residue k from (1 : k))
  rw [hL, Submodule.mem_bot] at hl
  rw [hF, hl, sub_zero] at hx
  exact zero_ne_one (α := k) hx

/-- A finite Honda system with `F = 0` is connected (connectedness is nilpotence of `F`, not of
`V`). -/
theorem FiniteHondaSystem.isConnected_of_frobenius_eq_zero {M : Type*} [AddCommGroup M]
    [Module (𝕎 k) M] (H : FiniteHondaSystem p k M) (h : H.frobenius = 0) : H.IsConnected :=
  ⟨1, fun m => by rw [Function.iterate_one, h, LinearMap.zero_apply]⟩

end WittVector.ClassificationSanity

namespace Module.End.ClassificationSanity

/-- `ℤ × ℤ` acting on itself through the swap `(a, b) ↦ (b, a)`. -/
def swapAction : ℤ × ℤ →+* Module.End (ℤ × ℤ) (ℤ × ℤ) :=
  (Algebra.lmul (ℤ × ℤ) (ℤ × ℤ)).toRingHom.comp (RingEquiv.prodComm (R := ℤ) (S := ℤ)).toRingHom

/-- For the swap action, the isotypic component at the swap embedding is everything. -/
theorem isotypicComponent_swapAction_swap :
    isotypicComponent swapAction (RingEquiv.prodComm (R := ℤ) (S := ℤ)).toRingHom = ⊤ := by
  refine eq_top_iff.2 fun m _ => (Submodule.mem_iInf _).2 fun a => ?_
  rw [mem_eigenspace_iff]
  rfl

/-- For the swap action, the isotypic component at the identity embedding is zero: the
components at distinct embeddings are distinct. -/
theorem isotypicComponent_swapAction_id :
    isotypicComponent swapAction (RingHom.id (ℤ × ℤ)) = ⊥ := by
  refine eq_bot_iff.2 fun m hm => ?_
  have h := (Submodule.mem_iInf _).1 hm (1, 0)
  rw [mem_eigenspace_iff] at h
  change ((0, 1) : ℤ × ℤ) * m = ((1, 0) : ℤ × ℤ) * m at h
  obtain ⟨m₁, m₂⟩ := m
  simp only [Prod.mk_mul_mk, zero_mul, one_mul, Prod.mk.injEq] at h
  rw [Submodule.mem_bot]
  exact Prod.ext h.1.symm h.2

end Module.End.ClassificationSanity

namespace NewtonPolygon.ClassificationSanity

/-- The ordinary Newton polygon in `NP_{2,1}`, slopes `0, 1`. -/
def ordinary : NewtonPolygon 2 1 where
  slope := ![0, 1]
  monotone_slope i j hij := by fin_cases i <;> fin_cases j <;> simp_all
  slope_mem_Icc i := by fin_cases i <;> simp
  sum_slope := by simp [Fin.sum_univ_two]
  exists_int_of_break i _ _ _ := by
    fin_cases i
    · exact ⟨0, by simp [Finset.sum_filter]⟩
    · exact ⟨1, by simp [Finset.sum_filter, Fin.sum_univ_two]⟩

/-- Slopes `1/3, 2/3` do not form a Newton polygon from `(0,0)` to `(2,1)`: the break point
`(1, 1/3)` is not integral. -/
theorem not_exists_slope_third : ¬ ∃ P : NewtonPolygon 2 1, P.slope = ![1 / 3, 2 / 3] := by
  rintro ⟨P, hP⟩
  obtain ⟨n, hn⟩ := P.exists_int_of_break 0 1 rfl (by rw [hP]; norm_num)
  rw [hP, Finset.sum_filter, Fin.sum_univ_two] at hn
  simp at hn
  have h3 : (n : ℚ) * 3 = 1 := by linarith
  have h3' : n * 3 = 1 := by exact_mod_cast h3
  omega

/-- In dimension `d = 0`, `NP_{h,0}` is a single polygon, the flat one: every Newton polygon from
`(0,0)` to `(h,0)` is the straight line. -/
theorem eq_straight_of_dim_zero {h : ℕ} (P : NewtonPolygon h 0) :
    P = NewtonPolygon.straight h 0 (Nat.zero_le h) := by
  ext i
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ P.slope j := fun j _ => (P.slope_mem_Icc j).1
  have hs : ∑ j, P.slope j = 0 := by simpa using P.sum_slope
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hs i (Finset.mem_univ i)
  simp [NewtonPolygon.straight, hi]

end NewtonPolygon.ClassificationSanity

