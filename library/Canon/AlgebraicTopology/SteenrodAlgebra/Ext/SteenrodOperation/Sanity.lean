import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.SteenrodOperation
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Tactic.LinearCombination

universe v w

open TensorProduct LaurentPolynomial Bialgebra

namespace Bialgebra.SteenrodOperationSanity

section general

variable {Γ : Type*} [Ring Γ] [Bialgebra (ZMod 2) Γ] {𝒜 : ℕ → Submodule (ZMod 2) Γ}
  {C : ℕ → Type v} [∀ n, AddCommGroup (C n)] [∀ n, Module Γ (C n)]
  [∀ n, Module (ZMod 2) (C n)] [∀ n, IsScalarTower (ZMod 2) Γ (C n)]

/-- A resolution is a chain complex: `∂ ∘ ∂ = 0`. -/
theorem resolution_d_comp_d {L : Type*} [AddCommGroup L] [Module (ZMod 2) L]
    {ℒ : ℕ → Submodule (ZMod 2) L} {ρ : Γ →ₐ[ZMod 2] Module.End (ZMod 2) L}
    (P : Resolution 𝒜 C L ℒ ρ) (n : ℕ) :
    P.d n ∘ₗ P.d (n + 1) = 0 := by
  refine LinearMap.ext fun x => ?_
  have : P.d (n + 1) x ∈ LinearMap.ker (P.d n) := by rw [P.exact]; exact ⟨x, rfl⟩
  simpa using this

/-- A resolution of a nonzero module has a nonzero `C_0` (the zero complex resolves nothing). -/
theorem resolution_nontrivial {L : Type*} [AddCommGroup L] [Module (ZMod 2) L] [Nontrivial L]
    {ℒ : ℕ → Submodule (ZMod 2) L} {ρ : Γ →ₐ[ZMod 2] Module.End (ZMod 2) L}
    (P : Resolution 𝒜 C L ℒ ρ) : Nontrivial (C 0) := by
  obtain ⟨l, hl⟩ := exists_ne (0 : L)
  obtain ⟨a, rfl⟩ := P.aug_surjective l
  exact ⟨a, 0, fun h => hl (by rw [h, map_zero])⟩

/-- `Sq^j x = 0` for `j > s`: there is no `e_{s-j}` with `s - j < 0`. -/
theorem sq_eq_zero_of_lt {K : ℕ → Type v} [∀ n, AddCommGroup (K n)] [∀ n, Module Γ (K n)]
    [∀ n, Module (ZMod 2) (K n)] [∀ n, IsScalarTower (ZMod 2) Γ (K n)]
    {L M : Type w} [AddCommGroup L] [Module (ZMod 2) L] [AddCommGroup M] [Module (ZMod 2) M]
    {ℒ : ℕ → Submodule (ZMod 2) L} {ℳ : ℕ → Submodule (ZMod 2) M}
    {ρL : Γ →ₐ[ZMod 2] Module.End (ZMod 2) L} {ρM : Γ →ₐ[ZMod 2] Module.End (ZMod 2) M}
    {P : Resolution 𝒜 C L ℒ ρL} {Q : Resolution 𝒜 K M ℳ ρM} {ψ : L →ₗ[ZMod 2] M ⊗[ZMod 2] M}
    (S : SquaringDiagonal P Q ψ) {s j : ℕ} (x : K s →ₗ[ZMod 2] ZMod 2) (h : s < j) :
    S.sq j x = 0 := by
  simp [SquaringDiagonal.sq, S.support (s - j) (s + j) s s (by omega)]

/-- `Sq^j` doubles the internal degree: if the cochain `x : K_s → 𝔽₂` vanishes off internal
degree `t`, then `Sq^j x : C_{s+j} → 𝔽₂` vanishes off internal degree `2t`. -/
theorem sq_internalDegree {K : ℕ → Type v} [∀ n, AddCommGroup (K n)] [∀ n, Module Γ (K n)]
    [∀ n, Module (ZMod 2) (K n)] [∀ n, IsScalarTower (ZMod 2) Γ (K n)]
    {L M : Type w} [AddCommGroup L] [Module (ZMod 2) L] [AddCommGroup M] [Module (ZMod 2) M]
    {ℒ : ℕ → Submodule (ZMod 2) L} {ℳ : ℕ → Submodule (ZMod 2) M}
    {ρL : Γ →ₐ[ZMod 2] Module.End (ZMod 2) L} {ρM : Γ →ₐ[ZMod 2] Module.End (ZMod 2) M}
    {P : Resolution 𝒜 C L ℒ ρL} {Q : Resolution 𝒜 K M ℳ ρM} {ψ : L →ₗ[ZMod 2] M ⊗[ZMod 2] M}
    (S : SquaringDiagonal P Q ψ) (j : ℕ) {s t : ℕ} (x : K s →ₗ[ZMod 2] ZMod 2)
    (hx : ∀ t', t' ≠ t → ∀ b ∈ Q.gr s t', x b = 0) (t' : ℕ) (ht : t' ≠ 2 * t)
    (a : C (s + j)) (ha : a ∈ P.gr (s + j) t') : S.sq j x a = 0 := by
  have key : (⨆ u ∈ Finset.antidiagonal t', Submodule.map₂ (TensorProduct.mk (ZMod 2) (K s) (K s))
      (Q.gr s u.1) (Q.gr s u.2)) ≤
      LinearMap.ker (LinearMap.mul' (ZMod 2) (ZMod 2) ∘ₗ _root_.TensorProduct.map x x) := by
    refine iSup₂_le fun u hu => Submodule.map₂_le.mpr fun m hm n hn => ?_
    rw [Finset.mem_antidiagonal] at hu
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, TensorProduct.mk_apply,
      _root_.TensorProduct.map_tmul, LinearMap.mul'_apply]
    by_cases h1 : u.1 = t
    · rw [hx u.2 (by omega) n hn, mul_zero]
    · rw [hx u.1 h1 m hm, zero_mul]
  exact LinearMap.mem_ker.mp (key (S.D_mem_gr (s - j) (s + j) s s t' a ha))

/-- For `Γ`-linear `x, y` and `w ∈ Γ ⊗ Γ` acting on `M ⊗ N` factorwise,
`⟨x ⊗ y, w · v⟩ = (ε ⊗ ε)(w) ⟨x ⊗ y, v⟩`. -/
theorem mul_map_endTensorEnd {M N : Type*} [AddCommGroup M] [Module Γ M] [Module (ZMod 2) M]
    [IsScalarTower (ZMod 2) Γ M] [AddCommGroup N] [Module Γ N] [Module (ZMod 2) N]
    [IsScalarTower (ZMod 2) Γ N] {x : M →ₗ[ZMod 2] ZMod 2} {y : N →ₗ[ZMod 2] ZMod 2}
    (hx : x ∈ equivariantCochains Γ M) (hy : y ∈ equivariantCochains Γ N)
    (w : Γ ⊗[ZMod 2] Γ) (v : M ⊗[ZMod 2] N) :
    LinearMap.mul' (ZMod 2) (ZMod 2) (_root_.TensorProduct.map x y
      (Module.endTensorEndAlgHom (R := ZMod 2) (S := ZMod 2) (A := ZMod 2)
        (Algebra.TensorProduct.map (Algebra.lsmul (ZMod 2) (ZMod 2) M)
          (Algebra.lsmul (ZMod 2) (ZMod 2) N) w) v)) =
      LinearMap.mul' (ZMod 2) (ZMod 2)
          (_root_.TensorProduct.map Coalgebra.counit Coalgebra.counit w) *
        LinearMap.mul' (ZMod 2) (ZMod 2) (_root_.TensorProduct.map x y v) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add w₁ w₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, add_mul]
  | tmul g h =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v₁ v₂ h₁ h₂ => simp only [map_add, h₁, h₂, mul_add]
    | tmul m n =>
      simp only [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
        TensorProduct.AlgebraTensorModule.map_tmul, _root_.TensorProduct.map_tmul,
        LinearMap.mul'_apply, Algebra.lsmul_coe]
      rw [hx g m, hy h n]; ring

/-- `(ε ⊗ ε)(Δγ) = ε(γ)`, the counit law. -/
theorem mul_map_counit_comul (γ : Γ) :
    LinearMap.mul' (ZMod 2) (ZMod 2) (_root_.TensorProduct.map Coalgebra.counit
      Coalgebra.counit (Coalgebra.comul (R := ZMod 2) γ)) = Coalgebra.counit (R := ZMod 2) γ := by
  rw [← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul,
    LinearMap.lTensor_tmul, LinearMap.mul'_apply, one_mul]

/-- `Sq^j` sends `Γ`-linear cochains to `Γ`-linear cochains: if `x ∈ Hom_Γ(K_s, 𝔽₂)` then
`Sq^j x ∈ Hom_Γ(C_{s+j}, 𝔽₂)`, so the operation restricts to the complex computing `Ext`. -/
theorem sq_mem_equivariantCochains {K : ℕ → Type v} [∀ n, AddCommGroup (K n)]
    [∀ n, Module Γ (K n)] [∀ n, Module (ZMod 2) (K n)] [∀ n, IsScalarTower (ZMod 2) Γ (K n)]
    {L M : Type w} [AddCommGroup L] [Module (ZMod 2) L] [AddCommGroup M] [Module (ZMod 2) M]
    {ℒ : ℕ → Submodule (ZMod 2) L} {ℳ : ℕ → Submodule (ZMod 2) M}
    {ρL : Γ →ₐ[ZMod 2] Module.End (ZMod 2) L} {ρM : Γ →ₐ[ZMod 2] Module.End (ZMod 2) M}
    {P : Resolution 𝒜 C L ℒ ρL} {Q : Resolution 𝒜 K M ℳ ρM} {ψ : L →ₗ[ZMod 2] M ⊗[ZMod 2] M}
    (S : SquaringDiagonal P Q ψ) (j : ℕ) {s : ℕ} {x : K s →ₗ[ZMod 2] ZMod 2}
    (hx : x ∈ equivariantCochains Γ (K s)) :
    S.sq j x ∈ equivariantCochains Γ (C (s + j)) := by
  intro γ a
  simp only [SquaringDiagonal.sq, LinearMap.comp_apply]
  rw [S.equivariant, diagonalAction, AlgHom.comp_apply, AlgHom.comp_apply, comulAlgHom_apply,
    mul_map_endTensorEnd hx hx, mul_map_counit_comul]

variable [Coalgebra.IsCocomm (ZMod 2) Γ]

/-- `Sq^0(1) = 1`: `Sq^0` fixes the unit class `1 ∈ Ext^0_Γ(𝔽₂, 𝔽₂)`, the augmentation. -/
theorem extSquaring_sq_zero_aug (S : ExtSquaring 𝒜 C) : S.diagonal.sq 0 S.aug = S.aug := by
  refine LinearMap.ext fun a => ?_
  have h := LinearMap.congr_fun S.diagonal.covers a
  simp only [LinearMap.comp_apply] at h
  change LinearMap.mul' _ _ (_root_.TensorProduct.map S.aug S.aug (S.diagonal.D 0 0 0 0 a)) =
    S.aug a
  rw [h, CommSemiring.comul_apply, LinearMap.mul'_apply, one_mul]

/-- The first entry of the total square `Sq*(x)` is `Sq^s x` (which is `x²`), in degree `2s`. -/
theorem totalSq_zero (S : ExtSquaring 𝒜 C) {s : ℕ} (x : C s →ₗ[ZMod 2] ZMod 2) :
    S.totalSq x 0 = ⟨s + s, S.diagonal.sq s x⟩ := by
  simp only [ExtSquaring.totalSq, Fin.val_zero, Nat.sub_zero]

/-- `Sq*(1) = (1)`: the total square of the unit class `1 ∈ Ext^0_Γ(𝔽₂, 𝔽₂)` (the augmentation)
has the single entry `Sq^0(1) = 1`, in degree `0`. -/
theorem totalSq_aug (S : ExtSquaring 𝒜 C) :
    S.totalSq (s := 0) S.aug = fun _ => ⟨0, S.aug⟩ := by
  funext k
  rw [Fin.fin_one_eq_zero k]
  change (⟨0, S.diagonal.sq 0 S.aug⟩ : Σ n, C n →ₗ[ZMod 2] ZMod 2) = ⟨0, S.aug⟩
  rw [extSquaring_sq_zero_aug]

end general

/-- The group algebra `𝔽₂[ℤ]`. -/
abbrev G := LaurentPolynomial (ZMod 2)

/-- The ranks `1, 1, 0, 0, …` of the resolution. -/
def rk : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | _ + 2 => 0

/-- `C_n = Γ^{rk n}`. -/
abbrev exC (n : ℕ) : Type := Fin (rk n) →₀ G

/-- The grading with everything in internal degree `0`. -/
abbrev trivGr (X : Type*) [AddCommGroup X] [Module (ZMod 2) X] : ℕ → Submodule (ZMod 2) X :=
  fun t => if t = 0 then ⊤ else ⊥

theorem isInternal_trivGr (X : Type*) [AddCommGroup X] [Module (ZMod 2) X] :
    DirectSum.IsInternal (trivGr X) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨iSupIndep_def.mpr fun i => ?_, eq_top_iff.mpr (le_iSup_of_le 0 (by simp))⟩
  by_cases hi : i = 0
  · refine disjoint_bot_right.mono_right (iSup₂_le fun j hj => ?_)
    simp [trivGr, hi ▸ hj]
  · simp [trivGr, hi]

theorem eq_zero_of_mem_trivGr {X : Type*} [AddCommGroup X] [Module (ZMod 2) X] {t : ℕ} {a : X}
    (ha : a ∈ trivGr X t) (ht : t ≠ 0) : a = 0 := by
  simpa [trivGr, ht] using ha

theorem map_mem_trivGr {X Y : Type*} [AddCommGroup X] [Module (ZMod 2) X] [AddCommGroup Y]
    [Module (ZMod 2) Y] (f : X → Y) (hf : f 0 = 0) {t : ℕ} {a : X} (ha : a ∈ trivGr X t) :
    f a ∈ trivGr Y t := by
  by_cases ht : t = 0
  · simp [trivGr, ht]
  · rw [eq_zero_of_mem_trivGr ha ht, hf]; exact zero_mem _

theorem map_mem_trivGr_tensor {X Y Z : Type*} [AddCommGroup X] [Module (ZMod 2) X]
    [AddCommGroup Y] [Module (ZMod 2) Y] [AddCommGroup Z] [Module (ZMod 2) Z]
    (f : X → Y ⊗[ZMod 2] Z) (hf : f 0 = 0) {t : ℕ} {a : X} (ha : a ∈ trivGr X t) :
    f a ∈ ⨆ u ∈ Finset.antidiagonal t,
      Submodule.map₂ (TensorProduct.mk (ZMod 2) Y Z) (trivGr Y u.1) (trivGr Z u.2) := by
  by_cases ht : t = 0
  · subst ht
    refine Submodule.mem_iSup_of_mem (0, 0) (Submodule.mem_iSup_of_mem (by simp) ?_)
    have htop : (⊤ : Submodule (ZMod 2) (Y ⊗[ZMod 2] Z)) ≤
        Submodule.map₂ (TensorProduct.mk (ZMod 2) Y Z) (trivGr Y 0) (trivGr Z 0) := by
      rw [← _root_.TensorProduct.span_tmul_eq_top, Submodule.span_le]
      rintro _ ⟨m, n, rfl⟩
      exact Submodule.apply_mem_map₂ _ (by simp [trivGr]) (by simp [trivGr])
    exact htop Submodule.mem_top
  · rw [eq_zero_of_mem_trivGr ha ht, hf]; exact zero_mem _

/-- The generator index of `C_0`. -/
def i0 : Fin (rk 0) := ⟨0, Nat.one_pos⟩

/-- The generator index of `C_1`. -/
def i1 : Fin (rk 1) := ⟨0, Nat.one_pos⟩

theorem fin_rk0 (j : Fin (rk 0)) : j = i0 :=
  Fin.ext (by have := j.2; simp only [rk] at this; show (j : ℕ) = 0; omega)

theorem fin_rk1 (j : Fin (rk 1)) : j = i1 :=
  Fin.ext (by have := j.2; simp only [rk] at this; show (j : ℕ) = 0; omega)

theorem exC_eq_zero (n : ℕ) (a : exC (n + 2)) : a = 0 :=
  Finsupp.ext fun j => absurd j.2 (by simp [rk])

instance : Nontrivial (ZMod 2) := ⟨⟨0, 1, by decide⟩⟩

theorem two_smul_zero {X : Type*} [AddCommGroup X] [Module (ZMod 2) X] (x : X) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]

theorem neg_eq_self' {X : Type*} [AddCommGroup X] [Module (ZMod 2) X] (x : X) : -x = x :=
  neg_eq_iff_add_eq_zero.mpr (two_smul_zero x)

/-- The boundary `∂e₁ = (T - 1) e₀`. -/
noncomputable def exd : (n : ℕ) → exC (n + 1) →ₗ[G] exC n
  | 0 => Finsupp.linearCombination G fun _ => Finsupp.single i0 (T 1 - 1)
  | _ + 1 => 0

/-- The augmentation `C_0 = Γ → 𝔽₂`, the counit. -/
noncomputable def exAug : exC 0 →ₗ[ZMod 2] ZMod 2 :=
  Coalgebra.counit ∘ₗ (Finsupp.lapply (R := G) i0).restrictScalars (ZMod 2)

/-- The cocycle `h : C_1 → 𝔽₂` dual to `e₁`, the generator of `Ext^1 = H^1(ℤ; 𝔽₂)`. -/
noncomputable def exH : exC 1 →ₗ[ZMod 2] ZMod 2 :=
  Coalgebra.counit ∘ₗ (Finsupp.lapply (R := G) i1).restrictScalars (ZMod 2)

/-- The trivial action of `Γ` on `𝔽₂`, through the counit. -/
noncomputable abbrev triv : G →ₐ[ZMod 2] Module.End (ZMod 2) (ZMod 2) :=
  (Algebra.ofId (ZMod 2) (Module.End (ZMod 2) (ZMod 2))).comp (counitAlgHom (ZMod 2) G)

/-- The diagonal action of the grouplike `T^m` is `T^m ⊗ T^m`. -/
theorem diagonalAction_T {M N : Type*} [AddCommGroup M] [Module G M] [Module (ZMod 2) M]
    [IsScalarTower (ZMod 2) G M] [AddCommGroup N] [Module G N] [Module (ZMod 2) N]
    [IsScalarTower (ZMod 2) G N] (m : ℤ) (x : M) (y : N) :
    diagonalAction (Γ := G) (Algebra.lsmul (ZMod 2) (ZMod 2) M)
      (Algebra.lsmul (ZMod 2) (ZMod 2) N) (T m : G) (x ⊗ₜ y) =
        ((T m : G) • x) ⊗ₜ ((T m : G) • y) := by
  simp [diagonalAction, Module.endTensorEndAlgHom_apply]

/-- The augmentation-ideal element `T - 1` acts as `T ⊗ T - 1`, not as `(T - 1) ⊗ (T - 1)` and
not as the primitive `(T - 1) ⊗ 1 + 1 ⊗ (T - 1)`. -/
theorem diagonalAction_T_sub_one {M N : Type*} [AddCommGroup M] [Module G M] [Module (ZMod 2) M]
    [IsScalarTower (ZMod 2) G M] [AddCommGroup N] [Module G N] [Module (ZMod 2) N]
    [IsScalarTower (ZMod 2) G N] (x : M) (y : N) :
    diagonalAction (Γ := G) (Algebra.lsmul (ZMod 2) (ZMod 2) M)
      (Algebra.lsmul (ZMod 2) (ZMod 2) N) (T 1 - 1 : G) (x ⊗ₜ y) =
        ((T 1 : G) • x) ⊗ₜ ((T 1 : G) • y) - x ⊗ₜ y := by
  rw [map_sub, map_one, LinearMap.sub_apply, diagonalAction_T, Module.End.one_apply]

/-- `a ↦ (a_j) · v` for the diagonal action. -/
noncomputable def gen {n p q : ℕ} (j : Fin (rk n)) (v : exC p ⊗[ZMod 2] exC q) :
    exC n →ₗ[ZMod 2] exC p ⊗[ZMod 2] exC q :=
  (LinearMap.applyₗ v ∘ₗ (diagonalAction (Γ := G) (Algebra.lsmul (ZMod 2) (ZMod 2) (exC p))
    (Algebra.lsmul (ZMod 2) (ZMod 2) (exC q))).toLinearMap) ∘ₗ
      (Finsupp.lapply (R := G) j).restrictScalars (ZMod 2)

theorem gen_apply {n p q : ℕ} (j : Fin (rk n)) (v : exC p ⊗[ZMod 2] exC q) (a : exC n) :
    gen j v a = diagonalAction (Γ := G) (Algebra.lsmul (ZMod 2) (ZMod 2) (exC p))
      (Algebra.lsmul (ZMod 2) (ZMod 2) (exC q)) (a j) v := rfl

/-- `s k = T^k e₀`. -/
noncomputable def sk (k : ℤ) : exC 0 := Finsupp.single i0 (T k)

/-- `t k = T^k e₁`. -/
noncomputable def tk (k : ℤ) : exC 1 := Finsupp.single i1 (T k)

theorem T_smul_single {r : ℕ} (j : Fin r) (m k : ℤ) :
    (T m : G) • (Finsupp.single j (T k) : Fin r →₀ G) = Finsupp.single j (T (m + k)) := by
  rw [Finsupp.smul_single, smul_eq_mul, ← T_add]

theorem gen_sk {p q : ℕ} (v : exC p ⊗[ZMod 2] exC q) (m : ℤ) :
    gen i0 v (sk m) = diagonalAction (Γ := G) (Algebra.lsmul (ZMod 2) (ZMod 2) (exC p))
      (Algebra.lsmul (ZMod 2) (ZMod 2) (exC q)) (T m) v := by
  simp [gen_apply, sk]

theorem gen_tk {p q : ℕ} (v : exC p ⊗[ZMod 2] exC q) (m : ℤ) :
    gen i1 v (tk m) = diagonalAction (Γ := G) (Algebra.lsmul (ZMod 2) (ZMod 2) (exC p))
      (Algebra.lsmul (ZMod 2) (ZMod 2) (exC q)) (T m) v := by
  simp [gen_apply, tk]

theorem exd_tk (m : ℤ) : exd 0 (tk m) = sk (m + 1) - sk m := by
  simp only [exd, tk, sk, Finsupp.linearCombination_single]
  rw [Finsupp.smul_single, smul_eq_mul, mul_sub, mul_one, ← T_add, Finsupp.single_sub]

/-- The diagonal `D₀(e₀) = e₀ ⊗ e₀`, `D₀(e₁) = e₁ ⊗ e₀ + Te₀ ⊗ e₁`, `D₁(e₁) = e₁ ⊗ e₁`. -/
noncomputable def exD : (i n p q : ℕ) → exC n →ₗ[ZMod 2] exC p ⊗[ZMod 2] exC q
  | 0, 0, 0, 0 => gen i0 (sk 0 ⊗ₜ sk 0)
  | 0, 1, 1, 0 => gen i1 (tk 0 ⊗ₜ sk 0)
  | 0, 1, 0, 1 => gen i1 (sk 1 ⊗ₜ tk 0)
  | 1, 1, 1, 1 => gen i1 (tk 0 ⊗ₜ tk 0)
  | _, _, _, _ => 0

theorem exD_eq_zero (i n p q : ℕ) (h : ¬(i = 0 ∧ n = 0 ∧ p = 0 ∧ q = 0 ∨
    i = 0 ∧ n = 1 ∧ p = 1 ∧ q = 0 ∨ i = 0 ∧ n = 1 ∧ p = 0 ∧ q = 1 ∨
    i = 1 ∧ n = 1 ∧ p = 1 ∧ q = 1)) : exD i n p q = 0 := by
  rcases i with _ | _ | i <;> rcases n with _ | _ | n <;> rcases p with _ | _ | p <;>
    rcases q with _ | _ | q <;> first | (exfalso; omega) | rfl

theorem exD_cases (i n p q : ℕ) :
    exD i n p q = 0 ∨ ∃ (j : Fin (rk n)) (v : exC p ⊗[ZMod 2] exC q), exD i n p q = gen j v := by
  rcases i with _ | _ | i <;> rcases n with _ | _ | n <;> rcases p with _ | _ | p <;>
    rcases q with _ | _ | q <;> first | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩

/-- Two `𝔽₂`-linear maps out of `C_n` agree if they agree on every `T^m e_j`. -/
theorem ext_T {n : ℕ} {X : Type*} [AddCommMonoid X] [Module (ZMod 2) X]
    {f g : exC n →ₗ[ZMod 2] X}
    (h : ∀ (j : Fin (rk n)) (m : ℤ), f (Finsupp.single j (T m)) = g (Finsupp.single j (T m))) :
    f = g := by
  refine Finsupp.lhom_ext' fun j => LinearMap.ext fun γ => ?_
  induction γ using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply] at *
    rw [Finsupp.single_add, map_add, map_add, hp, hq]
  | C_mul_T m c =>
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    rw [← smul_eq_C_mul, ← Finsupp.smul_single, map_smul, map_smul, h]

theorem ext_zero {n : ℕ} {X : Type*} [AddCommMonoid X] [Module (ZMod 2) X]
    (f g : exC (n + 2) →ₗ[ZMod 2] X) : f = g :=
  LinearMap.ext fun a => by rw [exC_eq_zero n a, map_zero, map_zero]

theorem exD_support (i n p q : ℕ) (h : p + q ≠ n + i) : exD i n p q = 0 :=
  exD_eq_zero i n p q (by omega)

theorem exD_equivariant (i n p q : ℕ) (γ : G) (a : exC n) :
    exD i n p q (γ • a) = diagonalAction (Γ := G) (Algebra.lsmul (ZMod 2) (ZMod 2) (exC p))
      (Algebra.lsmul (ZMod 2) (ZMod 2) (exC q)) γ (exD i n p q a) := by
  rcases exD_cases i n p q with h | ⟨j, v, h⟩ <;> rw [h]
  · simp
  · simp only [gen_apply, Finsupp.smul_apply, smul_eq_mul, map_mul, Module.End.mul_apply]

theorem exD_covers :
    _root_.TensorProduct.map exAug exAug ∘ₗ exD 0 0 0 0 = Coalgebra.comul ∘ₗ exAug := by
  refine ext_T fun j m => ?_
  rw [fin_rk0 j]
  change _root_.TensorProduct.map exAug exAug (gen i0 (sk 0 ⊗ₜ sk 0) (sk m)) = _
  rw [gen_sk, diagonalAction_T]
  simp [sk, exAug]

theorem exD_chain (n p q : ℕ) :
    ((exd p).restrictScalars (ZMod 2)).rTensor (exC q) ∘ₗ exD 0 (n + 1) (p + 1) q +
      ((exd q).restrictScalars (ZMod 2)).lTensor (exC p) ∘ₗ exD 0 (n + 1) p (q + 1) =
    exD 0 n p q ∘ₗ (exd n).restrictScalars (ZMod 2) := by
  rcases n with _ | n
  swap; · exact ext_zero (n := n) _ _
  rcases p with _ | p <;> rcases q with _ | q
  · refine ext_T fun j m => ?_
    rw [fin_rk1 j]
    change ((exd 0).restrictScalars (ZMod 2)).rTensor (exC 0) (gen i1 (tk 0 ⊗ₜ sk 0) (tk m)) +
      ((exd 0).restrictScalars (ZMod 2)).lTensor (exC 0) (gen i1 (sk 1 ⊗ₜ tk 0) (tk m)) =
      gen i0 (sk 0 ⊗ₜ sk 0) (exd 0 (tk m))
    rw [exd_tk, map_sub, gen_sk, gen_sk, gen_tk, gen_tk]
    simp only [diagonalAction_T, sk, tk, T_smul_single, add_zero, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, LinearMap.restrictScalars_apply]
    rw [← tk, exd_tk]
    simp only [sk, sub_tmul, tmul_sub]
    abel
  all_goals simp (disch := omega) only [exD_support, LinearMap.comp_zero, LinearMap.zero_comp,
    add_zero]

theorem exD_homotopy_zero (i p q : ℕ) :
    ((exd p).restrictScalars (ZMod 2)).rTensor (exC q) ∘ₗ exD (i + 1) 0 (p + 1) q +
      ((exd q).restrictScalars (ZMod 2)).lTensor (exC p) ∘ₗ exD (i + 1) 0 p (q + 1) =
    exD i 0 p q +
      (_root_.TensorProduct.comm (ZMod 2) (exC q) (exC p)).toLinearMap ∘ₗ exD i 0 q p := by
  rw [exD_eq_zero (i + 1) 0 (p + 1) q (by omega), exD_eq_zero (i + 1) 0 p (q + 1) (by omega)]
  simp only [LinearMap.comp_zero, add_zero]
  rcases i with _ | i
  · rcases p with _ | p <;> rcases q with _ | q
    · refine ext_T fun j m => ?_
      rw [fin_rk0 j]
      change 0 = gen i0 (sk 0 ⊗ₜ sk 0) (sk m) + _root_.TensorProduct.comm (ZMod 2) (exC 0) (exC 0)
          (gen i0 (sk 0 ⊗ₜ sk 0) (sk m))
      rw [gen_sk, diagonalAction_T, _root_.TensorProduct.comm_tmul]
      exact (two_smul_zero (X := exC 0 ⊗[ZMod 2] exC 0) _).symm
    all_goals simp (disch := omega) only [exD_eq_zero, LinearMap.comp_zero, add_zero]
  · simp (disch := omega) only [exD_eq_zero, LinearMap.comp_zero, add_zero]

theorem exD_homotopy_succ (i n p q : ℕ) :
    ((exd p).restrictScalars (ZMod 2)).rTensor (exC q) ∘ₗ exD (i + 1) (n + 1) (p + 1) q +
      ((exd q).restrictScalars (ZMod 2)).lTensor (exC p) ∘ₗ exD (i + 1) (n + 1) p (q + 1) +
      exD (i + 1) n p q ∘ₗ (exd n).restrictScalars (ZMod 2) =
    exD i (n + 1) p q +
      (_root_.TensorProduct.comm (ZMod 2) (exC q) (exC p)).toLinearMap ∘ₗ exD i (n + 1) q p := by
  rcases n with _ | n
  swap; · exact ext_zero (n := n) _ _
  rw [exD_eq_zero (i + 1) 0 p q (by omega)]
  rcases i with _ | _ | i
  · rcases p with _ | _ | p <;> rcases q with _ | _ | q
    all_goals first
      | (simp (disch := omega) only [exD_eq_zero, LinearMap.comp_zero, LinearMap.zero_comp,
          add_zero, zero_add]; done)
      | skip
    ·
      refine ext_T fun j m => ?_
      rw [fin_rk1 j]
      change ((exd 0).restrictScalars (ZMod 2)).rTensor (exC 1) (gen i1 (tk 0 ⊗ₜ tk 0) (tk m)) +
        ((exd 1).restrictScalars (ZMod 2)).lTensor (exC 0) (exD 1 1 0 2 (tk m)) +
        (0 : exC 0 →ₗ[ZMod 2] exC 0 ⊗[ZMod 2] exC 1) (exd 0 (tk m)) =
        gen i1 (sk 1 ⊗ₜ tk 0) (tk m) + _root_.TensorProduct.comm (ZMod 2) (exC 1) (exC 0)
          (gen i1 (tk 0 ⊗ₜ sk 0) (tk m))
      rw [exD_eq_zero 1 1 0 2 (by omega), gen_tk, gen_tk, gen_tk]
      simp only [diagonalAction_T, sk, tk, T_smul_single, add_zero, LinearMap.rTensor_tmul,
        LinearMap.restrictScalars_apply, _root_.TensorProduct.comm_tmul, LinearMap.zero_apply,
        map_zero]
      rw [← tk, exd_tk]
      simp only [sk, sub_eq_add_neg, neg_eq_self', add_tmul]
      try abel
    ·
      refine ext_T fun j m => ?_
      rw [fin_rk1 j]
      change ((exd 1).restrictScalars (ZMod 2)).rTensor (exC 0) (exD 1 1 2 0 (tk m)) +
        ((exd 0).restrictScalars (ZMod 2)).lTensor (exC 1) (gen i1 (tk 0 ⊗ₜ tk 0) (tk m)) +
        (0 : exC 0 →ₗ[ZMod 2] exC 1 ⊗[ZMod 2] exC 0) (exd 0 (tk m)) =
        gen i1 (tk 0 ⊗ₜ sk 0) (tk m) + _root_.TensorProduct.comm (ZMod 2) (exC 0) (exC 1)
          (gen i1 (sk 1 ⊗ₜ tk 0) (tk m))
      rw [exD_eq_zero 1 1 2 0 (by omega), gen_tk, gen_tk, gen_tk]
      simp only [diagonalAction_T, sk, tk, T_smul_single, add_zero, LinearMap.lTensor_tmul,
        LinearMap.restrictScalars_apply, _root_.TensorProduct.comm_tmul, LinearMap.zero_apply,
        map_zero, zero_add]
      rw [← tk, exd_tk]
      simp only [sk, sub_eq_add_neg, neg_eq_self', tmul_add]
      try abel
  · rcases p with _ | _ | p <;> rcases q with _ | _ | q
    all_goals first
      | (simp (disch := omega) only [exD_eq_zero, LinearMap.comp_zero, LinearMap.zero_comp,
          add_zero, zero_add]; done)
      | skip
    ·
      simp (disch := omega) only [exD_eq_zero, LinearMap.comp_zero, LinearMap.zero_comp,
        add_zero]
      refine ext_T fun j m => ?_
      rw [fin_rk1 j]
      change 0 = gen i1 (tk 0 ⊗ₜ tk 0) (tk m) + _root_.TensorProduct.comm (ZMod 2) (exC 1) (exC 1)
        (gen i1 (tk 0 ⊗ₜ tk 0) (tk m))
      rw [gen_tk, diagonalAction_T, _root_.TensorProduct.comm_tmul]
      exact (two_smul_zero (X := exC 1 ⊗[ZMod 2] exC 1) _).symm
  · simp (disch := omega) only [exD_eq_zero, LinearMap.comp_zero, LinearMap.zero_comp, add_zero]

/-- The augmentation ideal of `𝔽₂[ℤ]` is generated by `T - 1`. -/
theorem T_sub_one_dvd (m : ℤ) : ∃ g : G, T m - 1 = g * (T 1 - 1) := by
  induction m using Int.induction_on with
  | zero => exact ⟨0, by simp [T_zero]⟩
  | succ k ih =>
    obtain ⟨g, h⟩ := ih
    exact ⟨T 1 * g + 1, by rw [T_add]; linear_combination (T 1 : G) * h⟩
  | pred k ih =>
    obtain ⟨g, h⟩ := ih
    have hT : (T (-1) * T 1 : G) = 1 := by rw [← T_add]; simp [T_zero]
    exact ⟨T (-1) * g - T (-1), by rw [T_sub]; linear_combination (T (-1) : G) * h + hT⟩

theorem aug_ideal (f : G) :
    ∃ g : G, f = g * (T 1 - 1) + C (Coalgebra.counit (R := ZMod 2) f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨g₁, h₁⟩ := hp
    obtain ⟨g₂, h₂⟩ := hq
    exact ⟨g₁ + g₂, by rw [map_add, map_add]; linear_combination h₁ + h₂⟩
  | C_mul_T m c =>
    obtain ⟨g, h⟩ := T_sub_one_dvd m
    refine ⟨C c * g, ?_⟩
    simp only [counit_C_mul_T, CommSemiring.counit_apply]
    linear_combination (C c : G) * h

instance : NoZeroDivisors (ZMod 2) := ⟨fun {a b} h => by revert a b h; decide⟩

theorem T_sub_one_ne_zero : (T 1 - 1 : G) ≠ 0 := fun h =>
  Polynomial.X_sub_C_ne_zero (1 : ZMod 2) (Polynomial.toLaurent_injective (by
    rw [map_sub, Polynomial.toLaurent_X, Polynomial.toLaurent_C, map_one, h, map_zero]))

theorem exC0_eq (a : exC 0) : a = Finsupp.single i0 (a i0) :=
  Finsupp.ext fun j => by rw [fin_rk0 j, Finsupp.single_eq_same]

theorem exC1_eq (a : exC 1) : a = Finsupp.single i1 (a i1) :=
  Finsupp.ext fun j => by rw [fin_rk1 j, Finsupp.single_eq_same]

theorem exd0_apply (a : exC 1) : exd 0 a = Finsupp.single i0 (a i1 * (T 1 - 1)) := by
  conv_lhs => rw [exC1_eq a]
  simp only [exd, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul]

theorem ex_aug_smul (γ : G) (a : exC 0) : exAug (γ • a) = triv γ (exAug a) := by
  simp [exAug, Module.algebraMap_end_apply]

theorem ex_aug_surjective : Function.Surjective exAug := fun c =>
  ⟨Finsupp.single i0 (C c), by simp [exAug]⟩

theorem ex_ker_aug :
    LinearMap.ker exAug = (LinearMap.range (exd 0)).restrictScalars (ZMod 2) := by
  ext a
  simp only [LinearMap.mem_ker, Submodule.restrictScalars_mem, LinearMap.mem_range]
  constructor
  · intro ha
    obtain ⟨g, hg⟩ := aug_ideal (a i0)
    have h0 : Coalgebra.counit (R := ZMod 2) (a i0) = 0 := by simpa [exAug] using ha
    refine ⟨Finsupp.single i1 g, ?_⟩
    rw [exd0_apply, Finsupp.single_eq_same, exC0_eq a, hg, h0, map_zero, add_zero]
  · rintro ⟨b, rfl⟩
    simp [exAug, exd0_apply]

theorem ex_exact (n : ℕ) : LinearMap.ker (exd n) = LinearMap.range (exd (n + 1)) := by
  rcases n with _ | n
  · change LinearMap.ker (exd 0) = LinearMap.range (0 : exC 2 →ₗ[G] exC 1)
    rw [LinearMap.range_zero, LinearMap.ker_eq_bot']
    intro a ha
    rw [exd0_apply, Finsupp.single_eq_zero, mul_eq_zero] at ha
    rw [exC1_eq a, ha.resolve_right T_sub_one_ne_zero, Finsupp.single_zero]
  · ext x
    rw [exC_eq_zero n x]
    simp only [Submodule.zero_mem]

theorem ex_smul_mem_gr (n i t : ℕ) (γ : G) (a : exC n) (hγ : γ ∈ trivGr G i)
    (ha : a ∈ trivGr (exC n) t) : γ • a ∈ trivGr (exC n) (i + t) := by
  by_cases hi : i = 0
  · subst hi; rw [zero_add]; exact map_mem_trivGr (γ • ·) (smul_zero γ) ha
  · rw [eq_zero_of_mem_trivGr hγ hi, zero_smul]; exact zero_mem _

/-- The resolution `0 → Γ e₁ → Γ e₀ → 𝔽₂`. -/
noncomputable def exResolution : Resolution (trivGr G) exC (ZMod 2) (trivGr (ZMod 2)) triv where
  d := exd
  aug := exAug
  aug_smul := ex_aug_smul
  aug_surjective := ex_aug_surjective
  ker_aug := ex_ker_aug
  exact := ex_exact
  gr n := trivGr (exC n)
  isInternal_gr n := isInternal_trivGr (exC n)
  smul_mem_gr := ex_smul_mem_gr
  d_mem_gr n _ _ ha := map_mem_trivGr (exd n) (map_zero _) ha
  aug_mem _ _ ha := map_mem_trivGr exAug (map_zero _) ha

/-- The resolution `0 → 𝔽₂[ℤ] → 𝔽₂[ℤ] → 𝔽₂` of the trivial module is a `Resolution`. -/
theorem exResolution_nonempty :
    Nonempty (Resolution (trivGr G) exC (ZMod 2) (trivGr (ZMod 2)) triv) :=
  ⟨{ d := exd, aug := exAug, aug_smul := ex_aug_smul, aug_surjective := ex_aug_surjective,
     ker_aug := ex_ker_aug, exact := ex_exact, gr := fun n => trivGr (exC n),
     isInternal_gr := fun n => isInternal_trivGr (exC n), smul_mem_gr := ex_smul_mem_gr,
     d_mem_gr := fun n _ _ ha => map_mem_trivGr (exd n) (map_zero _) ha,
     aug_mem := fun _ _ ha => map_mem_trivGr exAug (map_zero _) ha }⟩

theorem ex_comul_smul (γ : G) : Coalgebra.comul ∘ₗ triv γ =
    diagonalAction triv triv γ ∘ₗ (Coalgebra.comul : ZMod 2 →ₗ[ZMod 2] _) := by
  refine LinearMap.ext_ring ?_
  induction γ using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply] at *
                     rw [hp, hq]
  | C_mul_T m c =>
    simp [diagonalAction, CommSemiring.comul_apply, Module.endTensorEndAlgHom_apply,
      ← smul_eq_C_mul]
    try rw [← TensorProduct.tmul_smul, smul_eq_mul, mul_one]

theorem ex_counit_smul (γ : G) : Coalgebra.counit ∘ₗ triv γ =
    Coalgebra.counit (R := ZMod 2) γ • (Coalgebra.counit : ZMod 2 →ₗ[ZMod 2] ZMod 2) := by
  refine LinearMap.ext_ring ?_
  simp [CommSemiring.counit_apply, Module.algebraMap_end_apply]

/-- The `Σ₂`-equivariant diagonal on the example. -/
noncomputable def exDiagonal : SquaringDiagonal exResolution exResolution Coalgebra.comul where
  D := exD
  support := exD_support
  equivariant := exD_equivariant
  covers := exD_covers
  chain := exD_chain
  homotopy_zero := exD_homotopy_zero
  homotopy_succ := exD_homotopy_succ
  D_mem_gr i n p q _ _ ha := map_mem_trivGr_tensor (exD i n p q) (map_zero _) ha

theorem ex_comul_mem (t : ℕ) (l : ZMod 2) (hl : l ∈ trivGr (ZMod 2) t) :
    Coalgebra.comul (R := ZMod 2) l ∈ ⨆ u ∈ Finset.antidiagonal t,
      Submodule.map₂ (TensorProduct.mk (ZMod 2) (ZMod 2) (ZMod 2)) (trivGr (ZMod 2) u.1)
        (trivGr (ZMod 2) u.2) :=
  map_mem_trivGr_tensor _ (map_zero _) hl

theorem ex_counit_mem (t : ℕ) (l : ZMod 2) (hl : l ∈ trivGr (ZMod 2) t) (ht : t ≠ 0) :
    Coalgebra.counit (R := ZMod 2) l = 0 := by
  rw [eq_zero_of_mem_trivGr hl ht, map_zero]

/-- The example as Steenrod-operation data on `Ext_{𝔽₂[ℤ]}(𝔽₂, 𝔽₂)`. -/
noncomputable def exSquaring : ExtSquaring (trivGr G) exC where
  toResolution := exResolution
  free _ := inferInstance
  comul_smul := ex_comul_smul
  counit_smul := ex_counit_smul
  isInternal_grading := isInternal_trivGr (ZMod 2)
  comul_mem := ex_comul_mem
  counit_mem := ex_counit_mem
  diagonal := exDiagonal

/-- `D₀(e₁) = e₁ ⊗ e₀ + Te₀ ⊗ e₁`, `D₁(e₁) = e₁ ⊗ e₁` is a `Σ₂`-equivariant diagonal on the
resolution of `𝔽₂` over `𝔽₂[ℤ]`. -/
theorem exDiagonal_nonempty :
    Nonempty (SquaringDiagonal exResolution exResolution Coalgebra.comul) :=
  ⟨{ D := exD, support := exD_support, equivariant := exD_equivariant, covers := exD_covers,
     chain := exD_chain, homotopy_zero := exD_homotopy_zero,
     homotopy_succ := exD_homotopy_succ,
     D_mem_gr := fun i n p q _ _ ha => map_mem_trivGr_tensor (exD i n p q) (map_zero _) ha }⟩

/-- The example is Steenrod-operation data on `Ext_{𝔽₂[ℤ]}(𝔽₂, 𝔽₂)`. -/
theorem exSquaring_nonempty : Nonempty (ExtSquaring (trivGr G) exC) :=
  ⟨{ toResolution := exResolution, free := fun _ => inferInstance, comul_smul := ex_comul_smul,
     counit_smul := ex_counit_smul, isInternal_grading := isInternal_trivGr (ZMod 2),
     comul_mem := ex_comul_mem, counit_mem := ex_counit_mem, diagonal := exDiagonal }⟩

/-- The example as a `SquaringResolution`: `Γ = 𝔽₂[ℤ]`, the coalgebra `L = 𝔽₂` with `Γ` acting
through the counit, everything in internal degree `0`, the free resolution
`0 → Γ e₁ → Γ e₀ → 𝔽₂` (`∂e₁ = (T - 1)e₀`) and the diagonal `D₀(e₀) = e₀ ⊗ e₀`,
`D₀(e₁) = e₁ ⊗ e₀ + Te₀ ⊗ e₁`, `D₁(e₁) = e₁ ⊗ e₁`. -/
noncomputable def exSquaringResolution :
    SquaringResolution (trivGr G) exC (ZMod 2) (trivGr (ZMod 2)) triv where
  toResolution := exResolution
  free _ := inferInstance
  comul_smul := ex_comul_smul
  counit_smul := ex_counit_smul
  isInternal_grading := isInternal_trivGr (ZMod 2)
  comul_mem := ex_comul_mem
  counit_mem := ex_counit_mem
  diagonal := exDiagonal

/-- `Sq^0 h = h` for the generator `h ∈ Ext^1_{𝔽₂[ℤ]}(𝔽₂, 𝔽₂) = H^1(ℤ; 𝔽₂)`: `Sq^0` is the
identity on group cohomology. -/
theorem ex_sq_zero_h : exSquaring.diagonal.sq 0 exH = exH := by
  refine ext_T (n := 1) fun j m => ?_
  rw [fin_rk1 j]
  change LinearMap.mul' _ _ (_root_.TensorProduct.map exH exH (gen i1 (tk 0 ⊗ₜ tk 0) (tk m))) =
    exH (tk m)
  rw [gen_tk, diagonalAction_T]
  simp [exH, tk]

/-- The total square of `h` is `(Sq^1 h, Sq^0 h) = (h², h)`; its entry `1` is `h` in degree 1. -/
theorem ex_totalSq_h : exSquaring.totalSq exH 1 = ⟨1, exH⟩ := by
  change (⟨1, exSquaring.diagonal.sq 0 exH⟩ : Σ n, exC n →ₗ[ZMod 2] ZMod 2) = ⟨1, exH⟩
  rw [ex_sq_zero_h]

/-- The generator `h : C_1 → 𝔽₂` is a `Γ`-linear cocycle that is not the coboundary `b ∘ ∂` of
any `Γ`-linear cochain `b : C_0 → 𝔽₂`: `Ext^1_{𝔽₂[ℤ]}(𝔽₂, 𝔽₂) ≠ 0` over `equivariantCochains`
(over all `𝔽₂`-linear cochains `h` would be a coboundary). -/
theorem ex_h_not_coboundary : exH ∈ equivariantCochains G (exC 1) ∧
    ¬ ∃ b ∈ equivariantCochains G (exC 0),
      exH = b ∘ₗ (exSquaring.d 0).restrictScalars (ZMod 2) := by
  refine ⟨fun γ a => ?_, ?_⟩
  · simp [exH, Bialgebra.counit_mul]
  · rintro ⟨b, hb, h⟩
    have h1 := LinearMap.congr_fun h (tk 0)
    change exH (tk 0) = b (exd 0 (tk 0)) at h1
    have h2 : b (sk 1) = b (sk 0) := by
      rw [show sk 1 = (T 1 : G) • sk 0 by rw [sk, sk, T_smul_single, add_zero], hb, counit_T,
        one_mul]
    rw [exd_tk, zero_add, map_sub, h2, sub_self] at h1
    simp [exH, tk] at h1

/-- The `SquaringResolution` example computes `Sq^0 h = h` on the generator of `Ext^1`. -/
theorem exSquaringResolution_sq_zero_h : exSquaringResolution.diagonal.sq 0 exH = exH :=
  ex_sq_zero_h

end Bialgebra.SteenrodOperationSanity
