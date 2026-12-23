import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.ChartPairing
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Etale.Kaehler

/-!
# The de Rham complex of a curve on two charts

Let `B₀` and `B₁` be the functions on two charts of a curve over a field `K` and `B` those on the
overlap.  With a residue on the differentials of `B`, the middle cohomology of
`B₀ × B₁ → B × (Ω[B₀⁄K] × Ω[B₁⁄K]) → Ω[B⁄K]` has twice the dimension of `B` modulo the functions
of the charts, and this dimension does not change under extension of the field.

## Main definitions

* `DeRhamPairing.functionDiff`, `DeRhamPairing.formDiff`: the differences of functions and of forms.
* `DeRhamPairing.chartDifferential`: the differentials of functions on the charts.

## Main results

* `DeRhamPairing.IsResidue.nonempty_inf_equiv_dual`: duality of forms and functions.
* `DeRhamPairing.IsResidue.finrank_chartCohomology`.
* `DeRhamPairing.finrank_functionDiff_of_isPushout`.
-/

noncomputable section

open Module KaehlerDifferential TensorProduct

/-- The dimension of a quotient does not change under extension of the field. -/
theorem IsBaseChange.finrank_quotient {k K M N : Type*} [Field k] [Field K] [Algebra k K]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [Module K N] [IsScalarTower k K N]
    {φ : M →ₗ[k] N} (hφ : IsBaseChange K φ) (L : Submodule k M) :
    finrank K (N ⧸ Submodule.span K (φ '' L)) = finrank k (M ⧸ L) := by
  have h : (LinearMap.range (AlgebraTensorModule.lTensor K K L.subtype)).map hφ.equiv.toLinearMap =
      Submodule.span K (φ '' L) := by
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul r m =>
        exact (hφ.equiv_tmul r m.1).symm ▸ Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨m.1, m.2, rfl⟩)
      | add x y hx hy =>
        rw [map_add, map_add]
        exact add_mem hx hy
    · rintro _ ⟨m, hm, rfl⟩
      exact ⟨_, ⟨1 ⊗ₜ ⟨m, hm⟩, rfl⟩, (hφ.equiv_tmul 1 m).trans (one_smul _ _)⟩
  exact ((AlgebraTensorModule.tensorQuotientEquiv K k K L).trans
    (Submodule.Quotient.equiv _ _ hφ.equiv h)).symm.finrank_eq.trans finrank_baseChange

/-- The dimension of the cokernel of two maps does not change under extension of the field. -/
theorem IsBaseChange.finrank_quotient_sup {k K M₀ M₁ M N₀ N₁ N : Type*} [Field k] [Field K]
    [Algebra k K] [AddCommGroup M₀] [Module k M₀] [AddCommGroup M₁] [Module k M₁] [AddCommGroup M]
    [Module k M] [AddCommGroup N₀] [Module k N₀] [Module K N₀] [IsScalarTower k K N₀]
    [AddCommGroup N₁] [Module k N₁] [Module K N₁] [IsScalarTower k K N₁] [AddCommGroup N]
    [Module k N] [Module K N] [IsScalarTower k K N] {φ₀ : M₀ →ₗ[k] N₀} {φ₁ : M₁ →ₗ[k] N₁}
    {φ : M →ₗ[k] N} (h₀ : IsBaseChange K φ₀) (h₁ : IsBaseChange K φ₁) (h : IsBaseChange K φ)
    {i₀ : M₀ →ₗ[k] M} {i₁ : M₁ →ₗ[k] M} {j₀ : N₀ →ₗ[K] N} {j₁ : N₁ →ₗ[K] N}
    (hj₀ : ∀ m, j₀ (φ₀ m) = φ (i₀ m)) (hj₁ : ∀ m, j₁ (φ₁ m) = φ (i₁ m)) :
    finrank K (N ⧸ (LinearMap.range j₀ ⊔ LinearMap.range j₁)) =
      finrank k (M ⧸ (LinearMap.range i₀ ⊔ LinearMap.range i₁)) := by
  rw [← h.finrank_quotient]
  refine congrArg (fun L : Submodule K N => finrank K (N ⧸ L)) (le_antisymm (sup_le ?_ ?_)
    (Submodule.span_le.2 ?_))
  · rintro _ ⟨n, rfl⟩
    refine h₀.inductionOn n _ ?_ (fun m => ?_) (fun r n hn => ?_) fun n n' hn hn' => ?_
    · exact (map_zero j₀).symm ▸ zero_mem _
    · exact Submodule.subset_span ⟨i₀ m, Submodule.mem_sup_left ⟨m, rfl⟩, (hj₀ m).symm⟩
    · exact (map_smul j₀ r n).symm ▸ Submodule.smul_mem _ _ hn
    · exact (map_add j₀ n n').symm ▸ add_mem hn hn'
  · rintro _ ⟨n, rfl⟩
    refine h₁.inductionOn n _ ?_ (fun m => ?_) (fun r n hn => ?_) fun n n' hn hn' => ?_
    · exact (map_zero j₁).symm ▸ zero_mem _
    · exact Submodule.subset_span ⟨i₁ m, Submodule.mem_sup_right ⟨m, rfl⟩, (hj₁ m).symm⟩
    · exact (map_smul j₁ r n).symm ▸ Submodule.smul_mem _ _ hn
    · exact (map_add j₁ n n').symm ▸ add_mem hn hn'
  · rintro _ ⟨m, hm, rfl⟩
    obtain ⟨_, ⟨m₀, rfl⟩, _, ⟨m₁, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hm
    rw [map_add, ← hj₀, ← hj₁]
    exact add_mem (Submodule.mem_sup_left ⟨_, rfl⟩) (Submodule.mem_sup_right ⟨_, rfl⟩)

namespace DeRhamPairing

section Middle

variable {K E₀ E M₀ M : Type*} [Field K] [AddCommGroup E₀] [Module K E₀] [AddCommGroup E]
  [Module K E] [AddCommGroup M₀] [Module K M₀] [AddCommGroup M] [Module K M] {δ : E₀ →ₗ[K] E}
  {d₀ : E₀ →ₗ[K] M₀} {d : E →ₗ[K] M} {ε : M₀ →ₗ[K] M}

/-- The middle cohomology of a square of maps when the vertical ones vanish on the cohomology of
the rows and the kernel of the lower row is dual to the cokernel of the upper one. -/
theorem finrank_middle (hc : ∀ x, d (δ x) = ε (d₀ x)) (h₀ : ∀ x, δ x = 0 → d₀ x = 0)
    (h₁ : ∀ e, ∃ m, ε m = d e) (f : LinearMap.ker ε ≃ₗ[K] Dual K (E ⧸ LinearMap.range δ)) :
    finrank K (LinearMap.ker (d.coprod (-ε)) ⧸ (LinearMap.range (δ.prod d₀)).comap
        (LinearMap.ker (d.coprod (-ε))).subtype) =
      2 * finrank K (E ⧸ LinearMap.range δ) := by
  let Z := LinearMap.ker (d.coprod (-ε))
  let B := (LinearMap.range (δ.prod d₀)).comap Z.subtype
  have hZ : ∀ z : E × M₀, z ∈ Z ↔ d z.1 = ε z.2 := fun z => by
    rw [LinearMap.mem_ker, LinearMap.coprod_apply, LinearMap.neg_apply, add_neg_eq_zero]
  let p : (Z ⧸ B) →ₗ[K] E ⧸ LinearMap.range δ :=
    B.mapQ (LinearMap.range δ) (LinearMap.fst K E M₀ ∘ₗ Z.subtype) fun z ⟨x, hx⟩ =>
      ⟨x, congrArg Prod.fst hx⟩
  let j : LinearMap.ker ε →ₗ[K] Z ⧸ B := B.mkQ ∘ₗ
    ((LinearMap.inr K E M₀ ∘ₗ (LinearMap.ker ε).subtype).codRestrict Z fun m =>
      (hZ _).2 ((map_zero d).trans m.2.symm))
  have hj : Function.Injective j := by
    refine (injective_iff_map_eq_zero j).2 fun m hm => Subtype.ext ?_
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero B).1 hm
    exact (congrArg Prod.snd hx).symm.trans (h₀ x (congrArg Prod.fst hx))
  have hp : Function.Surjective p := fun e => by
    obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective _ e
    obtain ⟨m, hm⟩ := h₁ e
    exact ⟨Submodule.Quotient.mk ⟨(e, m), (hZ _).2 hm.symm⟩, rfl⟩
  by_cases hfin : Module.Finite K (E ⧸ LinearMap.range δ)
  swap
  · rw [finrank_of_infinite_dimensional hfin, finrank_of_infinite_dimensional]
    exact fun _ => hfin (Module.Finite.of_surjective p hp)
  have hjp : LinearMap.range j = LinearMap.ker p := by
    refine le_antisymm ?_ fun q hq => ?_
    · rintro _ ⟨m, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).2 (zero_mem _)
    · obtain ⟨⟨⟨e, m⟩, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨x, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).1 hq
      refine ⟨⟨m - d₀ x, ?_⟩, (Submodule.Quotient.eq _).2 ⟨-x, ?_⟩⟩
      · rw [LinearMap.mem_ker, map_sub, ← hc, sub_eq_zero]
        exact ((hZ _).1 hz).symm
      · refine Prod.ext ?_ ?_ <;> simp
  have hex : Function.Exact j p := LinearMap.exact_iff.2 hjp.symm
  have := Module.Finite.equiv f.symm
  have := Module.Finite.of_exact hex hp
  rw [← LinearMap.finrank_range_add_finrank_ker p, LinearMap.range_eq_top.2 hp, finrank_top, ← hjp,
    LinearMap.finrank_range_of_inj hj, f.finrank_eq, Subspace.dual_finrank_eq, two_mul]

end Middle

section Duality

variable {K A W : Type*} [Field K] [CommRing A] [Algebra K A] [AddCommGroup W] [Module A W]
  [Module K W] [IsScalarTower K A W] {A₀ A₁ : Subalgebra K A} {W₀ W₁ : Submodule K W} {t : Aˣ}
  {d : Derivation K A W} {ρ : W →ₗ[K] K}

/-- **Duality on two charts.**  The common forms of the charts are dual to the functions on the
overlap modulo those of the charts. -/
theorem IsResidue.nonempty_inf_equiv_dual (hρ : IsResidue A₀ A₁ W₀ W₁ t d ρ)
    (h₀ : ∀ a : A, ∃ N : ℕ, ∀ i : ℤ, (N : ℤ) ≤ i → ((t ^ i : Aˣ) : A) * a ∈ A₀)
    (h₁ : ∀ a : A, ∃ N : ℕ, ∀ i : ℤ, (N : ℤ) ≤ i → ((t ^ (-i) : Aˣ) : A) * a ∈ A₁) :
    Nonempty ((W₀ ⊓ W₁ : Submodule K W) ≃ₗ[K]
      Dual K (A ⧸ (A₀.toSubmodule ⊔ A₁.toSubmodule))) := by
  let N := A₀.toSubmodule ⊔ A₁.toSubmodule
  let L : (W₀ ⊓ W₁ : Submodule K W) →ₗ[K] Dual K A :=
    LinearMap.mk₂ K (fun w a => ρ (a • w.1)) (fun w w' a => by simp) (fun r w a => by
      rw [Submodule.coe_smul, smul_comm, map_smul]) (fun w a b => by rw [add_smul, map_add])
      fun r w a => by rw [smul_assoc, map_smul]
  have hL : ∀ w, N ≤ LinearMap.ker (L w) := fun w => sup_le
    (fun a ha => (hρ.perp₀ w.1).2 w.2.1 a ha) fun a ha => (hρ.perp₁ w.1).2 w.2.2 a ha
  let F : (W₀ ⊓ W₁ : Submodule K W) →ₗ[K] Dual K (A ⧸ N) :=
    { toFun := fun w => N.liftQ (L w) (hL w)
      map_add' := fun w w' => Submodule.linearMap_qext _ (LinearMap.ext fun a =>
        LinearMap.congr_fun (map_add L w w') a)
      map_smul' := fun r w => Submodule.linearMap_qext _ (LinearMap.ext fun a =>
        LinearMap.congr_fun (map_smul L r w) a) }
  refine ⟨LinearEquiv.ofBijective F ⟨?_, fun μ => ?_⟩⟩
  · refine (injective_iff_map_eq_zero F).2 fun w hw => Subtype.ext (hρ.nondegenerate _ fun a => ?_)
    exact LinearMap.congr_fun hw (Submodule.Quotient.mk a)
  · let ν : A →ₗ[K] K := μ ∘ₗ N.mkQ
    have hν : ∀ a ∈ N, ν a = 0 := fun a ha =>
      (congrArg μ ((Submodule.Quotient.mk_eq_zero N).2 ha)).trans (map_zero μ)
    obtain ⟨w, hw⟩ := hρ.exists_rep ν fun a => by
      obtain ⟨n, hn⟩ := h₀ a
      obtain ⟨n', hn'⟩ := h₁ a
      refine ⟨max n n', fun i hi => ?_⟩
      rcases le_total 0 i with h | h
      · rw [abs_of_nonneg h] at hi
        exact hν _ (Submodule.mem_sup_left (hn i (le_trans (by simp) hi)))
      · rw [abs_of_nonpos h] at hi
        have := hν _ (Submodule.mem_sup_right (hn' (-i) (le_trans (by simp) hi)))
        rwa [neg_neg] at this
    refine ⟨⟨w, (hρ.perp₀ w).1 fun a ha => ?_, (hρ.perp₁ w).1 fun a ha => ?_⟩,
      Submodule.linearMap_qext _ (LinearMap.ext fun a => (hw a).symm)⟩
    · exact (hw a).symm.trans (hν a (Submodule.mem_sup_left ha))
    · exact (hw a).symm.trans (hν a (Submodule.mem_sup_right ha))

/-- **A form without residue is a sum of forms of the charts**, if only the constants are functions
on both. -/
theorem IsResidue.mem_sup (hρ : IsResidue A₀ A₁ W₀ W₁ t d ρ)
    (h₀ : ∀ a : A, ∃ N : ℕ, ∀ i : ℤ, (N : ℤ) ≤ i → ((t ^ i : Aˣ) : A) * a ∈ A₀)
    (h₁ : ∀ a : A, ∃ N : ℕ, ∀ i : ℤ, (N : ℤ) ≤ i → ((t ^ (-i) : Aˣ) : A) * a ∈ A₁)
    (hW : ∀ w : W, ∃ N : ℕ, ∀ i : ℤ, (N : ℤ) ≤ i → ((t ^ (-i) : Aˣ) : A) • w ∈ W₁)
    (hc : ∀ a ∈ A₀, a ∈ A₁ → ∃ r, algebraMap K A r = a) {w : W} (hw : ρ w = 0) :
    w ∈ W₀ ⊔ W₁ := by
  let g : A →ₗ[K] K := ρ ∘ₗ (LinearMap.toSpanSingleton A W w).restrictScalars K
  -- the functional that is zero on `A₀` and the residue on `A₁`
  obtain ⟨f, hf₀, hf₁⟩ : ∃ f : A →ₗ[K] K, (∀ a ∈ A₀, f a = 0) ∧ ∀ a ∈ A₁, f a = g a := by
    let p := A₀.toSubmodule.mkQ ∘ₗ A₁.toSubmodule.subtype
    have hp : g ∘ₗ A₁.toSubmodule.subtype ∈ (LinearMap.ker p).dualAnnihilator := by
      refine (Submodule.mem_dualAnnihilator _).2 fun a ha => ?_
      obtain ⟨r, hr⟩ := hc a ((Submodule.Quotient.mk_eq_zero _).1 ha) a.2
      change ρ (a.1 • w) = 0
      rw [← hr, algebraMap_smul, map_smul, hw, smul_zero]
    obtain ⟨f, hf⟩ := (LinearMap.range_dualMap_eq_dualAnnihilator_ker p).ge hp
    exact ⟨f ∘ₗ A₀.toSubmodule.mkQ, fun a ha =>
      (congrArg f ((Submodule.Quotient.mk_eq_zero _).2 ha)).trans (map_zero f),
      fun a ha => LinearMap.congr_fun hf ⟨a, ha⟩⟩
  obtain ⟨w₀, hw₀⟩ := hρ.exists_rep f fun a => by
    obtain ⟨n, hn⟩ := h₀ a
    obtain ⟨n', hn'⟩ := h₁ a
    obtain ⟨m, hm⟩ := hW (a • w)
    refine ⟨max n (max n' m), fun i hi => ?_⟩
    rcases le_total 0 i with h | h
    · rw [abs_of_nonneg h] at hi
      exact hf₀ _ (hn i (le_trans (by simp) hi))
    · rw [abs_of_nonpos h] at hi
      have h' := hn' (-i) (le_trans (by simp) hi)
      rw [neg_neg] at h'
      rw [hf₁ _ h']
      have := (hρ.perp₁ _).2 (hm (-i) (le_trans (by simp) hi)) 1 (one_mem _)
      rwa [neg_neg, one_smul, smul_smul] at this
  refine (sub_add_cancel w w₀) ▸ add_mem (Submodule.mem_sup_right ((hρ.perp₁ _).1 fun a ha => ?_))
    (Submodule.mem_sup_left ((hρ.perp₀ _).1 fun a ha => ?_))
  · rw [smul_sub, map_sub, ← hw₀, hf₁ a ha]
    exact sub_self _
  · rw [← hw₀, hf₀ a ha]

end Duality

section Charts

variable {K B₀ B₁ B : Type*} [CommRing K] [CommRing B₀] [CommRing B₁] [CommRing B] [Algebra K B₀]
  [Algebra K B₁] [Algebra K B] [Algebra B₀ B] [Algebra B₁ B] [IsScalarTower K B₀ B]
  [IsScalarTower K B₁ B]

variable (K B₀ B₁ B) in
/-- The difference of functions on two charts. -/
def functionDiff : B₀ × B₁ →ₗ[K] B :=
  (IsScalarTower.toAlgHom K B₀ B).toLinearMap.coprod (-(IsScalarTower.toAlgHom K B₁ B).toLinearMap)

variable (K B₀ B₁ B) in
/-- The difference of forms on two charts. -/
def formDiff : Ω[B₀⁄K] × Ω[B₁⁄K] →ₗ[K] Ω[B⁄K] :=
  ((KaehlerDifferential.map K K B₀ B).restrictScalars K).coprod
    (-(KaehlerDifferential.map K K B₁ B).restrictScalars K)

variable (K B₀ B₁) in
/-- The differentials of functions on two charts. -/
def chartDifferential : B₀ × B₁ →ₗ[K] Ω[B₀⁄K] × Ω[B₁⁄K] :=
  (D K B₀).toLinearMap.prodMap (D K B₁).toLinearMap

variable {t : Bˣ}

/-- High powers of the coordinate carry functions on the overlap to the chart. -/
theorem exists_forall_zpow_mul_mem {t₀ : B₀} [IsLocalization.Away t₀ B]
    (ht₀ : (t : B) = algebraMap B₀ B t₀) (b : B) : ∃ N : ℕ, ∀ i : ℤ, (N : ℤ) ≤ i →
      ((t ^ i : Bˣ) : B) * b ∈ (IsScalarTower.toAlgHom K B₀ B).range := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj t₀ b
  refine ⟨n, fun i hi => ?_⟩
  obtain ⟨j, rfl⟩ := Int.le.dest hi
  refine ⟨t₀ ^ j * a, ?_⟩
  rw [← Nat.cast_add, zpow_natCast, Units.val_pow_eq_pow_val, ht₀]
  refine ((algebraMap B₀ B).map_mul _ _).trans ?_
  rw [← ha, map_pow, pow_add]
  ring

/-- High powers of the coordinate carry forms on the overlap to the chart. -/
theorem exists_forall_zpow_smul_mem {t₀ : B₀} [IsLocalization.Away t₀ B]
    (ht₀ : (t : B) = algebraMap B₀ B t₀) (w : Ω[B⁄K]) : ∃ N : ℕ, ∀ i : ℤ, (N : ℤ) ≤ i →
      ((t ^ i : Bˣ) : B) • w ∈
        LinearMap.range ((KaehlerDifferential.map K K B₀ B).restrictScalars K) := by
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ := IsLocalizedModule.surj (.powers t₀)
    (KaehlerDifferential.map K K B₀ B) w
  refine ⟨n, fun i hi => ?_⟩
  obtain ⟨j, rfl⟩ := Int.le.dest hi
  refine ⟨t₀ ^ j • a, ?_⟩
  rw [← Nat.cast_add, zpow_natCast, Units.val_pow_eq_pow_val, ht₀]
  refine ((KaehlerDifferential.map K K B₀ B).map_smul _ _).trans ?_
  rw [← ha, Submonoid.smul_def, smul_smul, ← algebraMap_smul B, ← map_pow]
  congr 2
  ring

end Charts

variable {K B₀ B₁ B : Type*} [Field K] [CommRing B₀] [CommRing B₁] [CommRing B] [Algebra K B₀]
  [Algebra K B₁] [Algebra K B] [Algebra B₀ B] [Algebra B₁ B] [IsScalarTower K B₀ B]
  [IsScalarTower K B₁ B] {t : Bˣ} {ρ : Ω[B⁄K] →ₗ[K] K}

/-- **The first de Rham cohomology of a curve on two charts** has twice the dimension of the
functions on the overlap modulo those of the charts. -/
theorem IsResidue.finrank_chartCohomology (hρ : IsResidue (IsScalarTower.toAlgHom K B₀ B).range
      (IsScalarTower.toAlgHom K B₁ B).range
      (LinearMap.range ((KaehlerDifferential.map K K B₀ B).restrictScalars K))
      (LinearMap.range ((KaehlerDifferential.map K K B₁ B).restrictScalars K)) t (D K B) ρ)
    (hi₀ : Function.Injective (KaehlerDifferential.map K K B₀ B))
    (hi₁ : Function.Injective (KaehlerDifferential.map K K B₁ B))
    {t₀ : B₀} {t₁ : B₁} [IsLocalization.Away t₀ B] [IsLocalization.Away t₁ B]
    (ht₀ : (t : B) = algebraMap B₀ B t₀) (ht₁ : ((t⁻¹ : Bˣ) : B) = algebraMap B₁ B t₁)
    (hc : ∀ b₀ b₁, algebraMap B₀ B b₀ = algebraMap B₁ B b₁ →
      ∃ r, algebraMap K B₀ r = b₀ ∧ algebraMap K B₁ r = b₁) :
    finrank K (LinearMap.ker ((D K B).toLinearMap.coprod (-formDiff K B₀ B₁ B)) ⧸
      (LinearMap.range ((functionDiff K B₀ B₁ B).prod (chartDifferential K B₀ B₁))).comap
        (LinearMap.ker ((D K B).toLinearMap.coprod (-formDiff K B₀ B₁ B))).subtype) =
      2 * finrank K (B ⧸ LinearMap.range (functionDiff K B₀ B₁ B)) := by
  have hr : LinearMap.range (functionDiff K B₀ B₁ B) =
      (IsScalarTower.toAlgHom K B₀ B).range.toSubmodule ⊔
        (IsScalarTower.toAlgHom K B₁ B).range.toSubmodule := by
    rw [functionDiff, LinearMap.range_coprod, LinearMap.range_neg]
    rfl
  have h₀ := exists_forall_zpow_mul_mem (K := K) ht₀
  have h₁ : ∀ b : B, ∃ N : ℕ, ∀ i : ℤ, (N : ℤ) ≤ i →
      ((t ^ (-i) : Bˣ) : B) * b ∈ (IsScalarTower.toAlgHom K B₁ B).range := by
    simpa only [zpow_neg, inv_zpow] using exists_forall_zpow_mul_mem (K := K) ht₁
  have hW : ∀ w : Ω[B⁄K], ∃ N : ℕ, ∀ i : ℤ, (N : ℤ) ≤ i → ((t ^ (-i) : Bˣ) : B) • w ∈
      LinearMap.range ((KaehlerDifferential.map K K B₁ B).restrictScalars K) := by
    simpa only [zpow_neg, inv_zpow] using exists_forall_zpow_smul_mem (K := K) ht₁
  obtain ⟨e⟩ := hρ.nonempty_inf_equiv_dual h₀ h₁
  let κ : LinearMap.ker (formDiff K B₀ B₁ B) →ₗ[K]
      (LinearMap.range ((KaehlerDifferential.map K K B₀ B).restrictScalars K) ⊓
        LinearMap.range ((KaehlerDifferential.map K K B₁ B).restrictScalars K) :
          Submodule K Ω[B⁄K]) :=
    ((KaehlerDifferential.map K K B₀ B).restrictScalars K ∘ₗ LinearMap.fst K _ _ ∘ₗ
      (LinearMap.ker (formDiff K B₀ B₁ B)).subtype).codRestrict _ fun w =>
        ⟨⟨_, rfl⟩, ⟨w.1.2, (sub_eq_zero.1 ((sub_eq_add_neg _ _).trans w.2)).symm⟩⟩
  have hκ : Function.Bijective κ := by
    refine ⟨(injective_iff_map_eq_zero κ).2 fun w hw => ?_, fun ⟨y, ⟨w₀, hw₀⟩, ⟨w₁, hw₁⟩⟩ =>
      ⟨⟨(w₀, w₁), ?_⟩, Subtype.ext hw₀⟩⟩
    · have h := congrArg Subtype.val hw
      refine Subtype.ext (Prod.ext (hi₀ (h.trans (map_zero _).symm)) (hi₁ ?_))
      exact ((sub_eq_zero.1 ((sub_eq_add_neg _ _).trans w.2)).symm.trans h).trans (map_zero _).symm
    · exact (sub_eq_add_neg _ _).symm.trans (sub_eq_zero.2 (hw₀.trans hw₁.symm))
  have e' := (LinearEquiv.ofBijective κ hκ).trans e
  rw [← hr] at e'
  refine finrank_middle (fun x => ?_) (fun x hx => ?_) (fun b => ?_) e'
  · exact (map_add (D K B) _ _).trans (congrArg₂ (· + ·) (map_D K K B₀ B _).symm
      ((map_neg (D K B) _).trans (congrArg Neg.neg (map_D K K B₁ B _).symm)))
  · obtain ⟨r, h, h'⟩ := hc x.1 x.2 (sub_eq_zero.1 ((sub_eq_add_neg _ _).trans hx))
    exact Prod.ext ((congrArg (D K B₀) h.symm).trans ((D K B₀).map_algebraMap r))
      ((congrArg (D K B₁) h'.symm).trans ((D K B₁).map_algebraMap r))
  · obtain ⟨_, ⟨w₀, rfl⟩, _, ⟨w₁, rfl⟩, h⟩ := Submodule.mem_sup.1
      (hρ.mem_sup h₀ h₁ hW (by
        rintro _ ⟨b₀, rfl⟩ ⟨b₁, h⟩
        obtain ⟨r, hr, -⟩ := hc b₀ b₁ h.symm
        exact ⟨r, (IsScalarTower.algebraMap_apply K B₀ B r).trans (congrArg _ hr)⟩) (hρ.exact b))
    refine ⟨(w₀, -w₁), Eq.trans ?_ h⟩
    exact congrArg (_ + ·) ((congrArg Neg.neg (map_neg (KaehlerDifferential.map K K B₁ B) w₁)).trans
      (neg_neg _))

/-- The cokernel of the difference of functions does not change under extension of the field. -/
theorem finrank_functionDiff_of_isPushout {k K A₀ A₁ A B₀ B₁ B : Type*} [Field k] [Field K]
    [Algebra k K] [CommRing A₀] [CommRing A₁] [CommRing A] [Algebra k A₀] [Algebra k A₁]
    [Algebra k A] [CommRing B₀] [CommRing B₁] [CommRing B] [Algebra K B₀]
    [Algebra K B₁] [Algebra K B] [Algebra B₀ B] [Algebra B₁ B] [IsScalarTower K B₀ B]
    [IsScalarTower K B₁ B] [Algebra k B₀] [Algebra k B₁] [Algebra k B] [IsScalarTower k K B₀]
    [IsScalarTower k K B₁] [IsScalarTower k K B] [Algebra A₀ B₀] [Algebra A₁ B₁] [Algebra A B]
    [IsScalarTower k A₀ B₀] [IsScalarTower k A₁ B₁] [IsScalarTower k A B]
    [Algebra.IsPushout k K A₀ B₀] [Algebra.IsPushout k K A₁ B₁] [Algebra.IsPushout k K A B]
    {i₀ : A₀ →ₐ[k] A} {i₁ : A₁ →ₐ[k] A}
    (h₀ : ∀ a, algebraMap B₀ B (algebraMap A₀ B₀ a) = algebraMap A B (i₀ a))
    (h₁ : ∀ a, algebraMap B₁ B (algebraMap A₁ B₁ a) = algebraMap A B (i₁ a)) :
    finrank K (B ⧸ LinearMap.range (functionDiff K B₀ B₁ B)) =
      finrank k (A ⧸ (LinearMap.range i₀.toLinearMap ⊔ LinearMap.range i₁.toLinearMap)) := by
  rw [functionDiff, LinearMap.range_coprod, LinearMap.range_neg]
  have e₀ : IsBaseChange K (IsScalarTower.toAlgHom k A₀ B₀).toLinearMap := Algebra.IsPushout.out
  have e₁ : IsBaseChange K (IsScalarTower.toAlgHom k A₁ B₁).toLinearMap := Algebra.IsPushout.out
  have e : IsBaseChange K (IsScalarTower.toAlgHom k A B).toLinearMap := Algebra.IsPushout.out
  exact e₀.finrank_quotient_sup e₁ e h₀ h₁

end DeRhamPairing

end
