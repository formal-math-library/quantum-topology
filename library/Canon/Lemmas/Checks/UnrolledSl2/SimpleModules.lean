/-
The complete list of the simple weight modules of the unrolled quantum group of `sl(2)`.
-/
import Canon.Lemmas.Hopf.FDRepSemisimple
import Canon.Lemmas.QuantumGroup.UnrolledSemisimple

/-!
# The simple weight modules of `U_q^H sl(2)` at `q = exp (π i / r)`

For `r ≥ 2` a weight module is simple, that is non-zero and without stable subspaces other than
zero and the whole space, exactly when it is isomorphic to one of

* the modules `S_i ⊗ ℂ^H_(k r)` with `0 ≤ i < r` and `k` an integer;
* the modules `V_α` with `α` not an integer or a multiple of `r`.

This is the list of the literature, and it tests all the notions in it at once: a category of
weight modules with too many or too few objects, or a family with wrong weights, would not satisfy
the equivalence.

## Main results

* `Checks.UnrolledSl2.exists_highestWeight_iso`: a simple weight module is a highest weight module.
* `Checks.UnrolledSl2.simple_iff`: the list is complete and consists of simple modules.
-/

open CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.UnrolledSl2

namespace Checks.UnrolledSl2

variable {r : ℕ}

/-- A non-zero weight module contains a non-zero weight vector killed by `E`. -/
theorem exists_highest_weight_vector (V : WeightModuleB r) [Nontrivial V.obj.V] :
    ∃ (x : V.obj.V) (lam : ℂ), x ≠ 0 ∧ V.obj.ρ E x = 0 ∧ V.obj.ρ H x = lam • x := by
  obtain ⟨n, b, wt, hb⟩ := WeightModuleB.exists_basis_ker_E V
  cases n with
  | zero =>
    exfalso
    have hsub : Subsingleton (LinearMap.ker (V.obj.ρ E)) := b.repr.toEquiv.subsingleton
    have hinj : Function.Injective (V.obj.ρ E) :=
      LinearMap.ker_eq_bot.mp (Submodule.eq_bot_of_subsingleton)
    have hpow : Function.Injective (V.obj.ρ E ^ r) := by
      rw [Module.End.coe_pow]
      exact hinj.iterate r
    obtain ⟨x, hx⟩ := exists_ne (0 : V.obj.V)
    refine hx (hpow ?_)
    rw [V.E_pow]
    rfl
  | succ n =>
    refine ⟨b 0, wt 0, fun h => b.ne_zero 0 (Subtype.ext h), (b 0).2, hb 0⟩

/-- In a simple weight module the vectors `x, F x, …, F ^ (n - 1) x`, where `x` is a weight vector
killed by `E` and `n` is the least exponent with `F ^ n x = 0`, form a basis, in which the algebra
acts as on the highest weight module of dimension `n`. -/
theorem exists_iso_of_highest_weight_vector (V : WeightModuleB r)
    (hV : ∀ W : Submodule ℂ V.obj.V, V.obj.IsStable W → W = ⊥ ∨ W = ⊤) {x : V.obj.V} {lam : ℂ}
    (hx : x ≠ 0) (hE : V.obj.ρ E x = 0) (hH : V.obj.ρ H x = lam • x) {n : ℕ}
    (hnx : (V.obj.ρ F ^ n) x = 0) (hmin : ∀ m < n, (V.obj.ρ F ^ m) x ≠ 0) :
    ∃ h : hwCoeff r lam n = 0, Nonempty (V.obj ≅ highestWeightRep r n lam h) := by
  have hn0 : 0 < n := by
    rw [Nat.pos_iff_ne_zero]
    rintro rfl
    exact hx hnx
  have hc : hwCoeff r lam n = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 := WeightModuleB.E_F_pow_succ_apply m hH
    rw [hnx, map_zero, hE, map_zero, zero_add] at h1
    have h2 := (smul_eq_zero.mp h1.symm).resolve_right (hmin m (by omega))
    rw [hwCoeff, ← h2]
    push_cast
    ring_nf
  refine ⟨hc, ?_⟩
  let φ : highestWeightRep r n lam hc ⟶ V.obj :=
    ⟨highestWeightMap V n x, isRepHom_highestWeightMap hc V hE hH hnx⟩
  have hinj : Function.Injective φ.1 := by
    have hli : LinearIndependent ℂ fun i : Fin n => (V.obj.ρ F ^ (i : ℕ)) x := by
      refine Module.End.eigenvectors_linearIndependent' (V.obj.ρ H)
        (fun i : Fin n => lam - 2 * ((i : ℕ) : ℂ)) (fun i j hij => ?_) _ fun i =>
          ⟨Module.End.mem_eigenspace_iff.mpr (WeightModuleB.H_apply_F_pow hH i), hmin i i.2⟩
      have h3 : lam - 2 * ((i : ℕ) : ℂ) = lam - 2 * ((j : ℕ) : ℂ) := hij
      have h2 : ((i : ℕ) : ℂ) = ((j : ℕ) : ℂ) := by linear_combination (-1 / 2 : ℂ) * h3
      exact Fin.ext (by exact_mod_cast h2)
    intro v w hvw
    refine linearIndependent_iff_injective_fintypeLinearCombination.mp hli ?_
    have key : ∀ u : Fin n → ℂ, φ.1 u =
        Fintype.linearCombination ℂ (fun i : Fin n => (V.obj.ρ F ^ (i : ℕ)) x) u := by
      intro u
      rw [Fintype.linearCombination_apply]
      exact Module.Basis.constr_apply_fintype _ _ _ _
    rw [← key, ← key]
    exact hvw
  have hsurj : Function.Surjective φ.1 := by
    refine LinearMap.range_eq_top.mp ((hV _ (Hopf.FDRep.isStable_range φ)).resolve_left ?_)
    intro h0
    refine hx ?_
    have h1 : φ.1 (Pi.single ⟨0, hn0⟩ 1) ∈ LinearMap.range φ.1 := ⟨_, rfl⟩
    rw [h0, Submodule.mem_bot] at h1
    exact (highestWeightMap_single V n x ⟨0, hn0⟩).symm.trans h1
  have := Hopf.FDRep.isIso_of_bijective φ ⟨hinj, hsurj⟩
  exact ⟨(asIso φ).symm⟩

/-- A simple weight module is isomorphic to a highest weight module of dimension `n ≤ r` in which
no coefficient of `E` vanishes. -/
theorem exists_highestWeight_iso (V : WeightModuleB r) [Nontrivial V.obj.V]
    (hV : ∀ W : Submodule ℂ V.obj.V, V.obj.IsStable W → W = ⊥ ∨ W = ⊤) :
    ∃ (n : ℕ) (lam : ℂ) (h : hwCoeff r lam n = 0), 0 < n ∧ n ≤ r ∧
      (∀ j, 0 < j → j < n → hwCoeff r lam j ≠ 0) ∧
        Nonempty (V.obj ≅ highestWeightRep r n lam h) := by
  classical
  obtain ⟨x, lam, hx, hE, hH⟩ := exists_highest_weight_vector V
  have hex : ∃ m, (V.obj.ρ F ^ m) x = 0 := ⟨r, by rw [V.F_pow]; rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = Nat.find hex := ⟨_, rfl⟩
  have hnx : (V.obj.ρ F ^ n) x = 0 := by rw [hn]; exact Nat.find_spec hex
  have hmin : ∀ m < n, (V.obj.ρ F ^ m) x ≠ 0 := fun m hm => Nat.find_min hex (hn ▸ hm)
  obtain ⟨h, ⟨e⟩⟩ := exists_iso_of_highest_weight_vector V hV hx hE hH hnx hmin
  refine ⟨n, lam, h, ?_, ?_, fun j hj hjn hcj => ?_, ⟨e⟩⟩
  · rw [Nat.pos_iff_ne_zero]
    rintro rfl
    exact hx hnx
  · rw [hn]
    exact Nat.find_min' hex (by rw [V.F_pow]; rfl)
  · -- a vanishing coefficient gives a second highest weight vector, and a smaller dimension
    have hEj : V.obj.ρ E ((V.obj.ρ F ^ j) x) = 0 := by
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      rw [WeightModuleB.E_F_pow_succ_apply m hH, hE, map_zero, zero_add]
      have h1 : CGP.qBrace r (m + 1) * CGP.qBrace r (lam - m) / CGP.qBrace r 1 ^ 2 = 0 := by
        rw [← hcj, hwCoeff]
        push_cast
        ring_nf
      rw [h1, zero_smul]
    have hFj : ∀ m, (V.obj.ρ F ^ m) ((V.obj.ρ F ^ j) x) = (V.obj.ρ F ^ (m + j)) x := fun m => by
      rw [pow_add, Module.End.mul_apply]
    obtain ⟨h', ⟨e'⟩⟩ := exists_iso_of_highest_weight_vector V hV (hmin j hjn) hEj
      (WeightModuleB.H_apply_F_pow hH j) (n := n - j)
      (by rw [hFj, Nat.sub_add_cancel hjn.le, hnx]) fun m hm => by
        rw [hFj]
        exact hmin _ (by omega)
    have hd := finrank_eq_of_fdRep_iso (e.symm ≪≫ e')
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hd
    omega

/-- A highest weight module in which no coefficient of `E` vanishes is a simple object of the
category of finite-dimensional representations. -/
theorem simple_highestWeightRep {n : ℕ} {lam : ℂ} (hn : 0 < n) (h : hwCoeff r lam n = 0)
    (hc : ∀ j, 0 < j → j < n → hwCoeff r lam j ≠ 0) : Simple (highestWeightRep r n lam h) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine (Hopf.FDRep.simple_iff _).mpr ⟨inferInstanceAs (Nontrivial (Fin n → ℂ)), fun W hW => ?_⟩
  exact or_iff_not_imp_left.mpr (highestWeightRep_eq_top_of_stable h hc W (hW E) (hW F))

/-- **The complete list of the simple weight modules** of the unrolled quantum group at
`q = exp (π i / r)`, `r ≥ 2`.  A weight module is simple exactly when it is isomorphic to a module
`S_i ⊗ ℂ^H_(k r)` with `0 ≤ i < r` and `k` an integer, or to a module `V_α` with `α` not an
integer or a multiple of `r`. -/
theorem simple_iff [NeZero r] (hr : 2 ≤ r) (V : WeightModuleB r) :
    (Nontrivial V.obj.V ∧ ∀ W : Submodule ℂ V.obj.V, V.obj.IsStable W → W = ⊥ ∨ W = ⊤) ↔
      (∃ (i : Fin r) (k : ℤ), Nonempty (V ≅ standardModule r i ⊗ oneDimModule r k)) ∨
        ∃ α : ℂ, ((∀ a : ℤ, α ≠ a) ∨ ∃ a : ℤ, α = a * r) ∧ Nonempty (V ≅ typicalModule r α) := by
  have hr0 : r ≠ 0 := by omega
  constructor
  · rintro ⟨hV, hV'⟩
    obtain ⟨n, lam, h, hn, hnr, hc, ⟨e⟩⟩ := exists_highestWeight_iso V hV'
    rcases hnr.lt_or_eq with hlt | rfl
    · left
      have h1 : CGP.qBrace r (lam + 1 - n) = 0 := by
        have h2 : CGP.qBrace r 1 ^ 2 ≠ 0 := pow_ne_zero 2 (CGP.QBrace.one_ne_zero hr)
        rw [hwCoeff, div_eq_zero_iff, or_iff_left h2] at h
        exact (mul_eq_zero.mp h).resolve_left (CGP.QBrace.natCast_ne_zero hn hlt)
      obtain ⟨m, hm⟩ := (CGP.QBrace.eq_zero_iff hr0 _).mp h1
      refine ⟨⟨n - 1, by omega⟩, m, ?_⟩
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hlam : lam = ((n : ℕ) : ℂ) + m * r := by
        push_cast at hm
        linear_combination hm
      obtain ⟨e'⟩ := nonempty_tensor_oneDim_iso hr0 (hwCoeff_natCast_succ r n) m rfl
        (hwCoeff_intCast_mul_one hr0 m) hlam h
      exact ⟨ObjectProperty.isoMk _ (e ≪≫ e'.symm)⟩
    · right
      refine ⟨lam - n + 1, ?_, ?_⟩
      · by_contra hα
        push Not at hα
        obtain ⟨⟨a, ha⟩, ha'⟩ := hα
        have hmod := Int.emod_nonneg a (show (n : ℤ) ≠ 0 by omega)
        have hmod' := Int.emod_lt_of_pos a (show (0 : ℤ) < n by omega)
        have hne : a % n ≠ 0 := fun h0 => by
          obtain ⟨b, hb⟩ := Int.dvd_of_emod_eq_zero h0
          exact ha' b (by rw [ha, hb]; push_cast; ring)
        refine hc (a % n).toNat (by omega) (by omega) ?_
        have hlam : lam = (a : ℂ) + n - 1 := by rw [← ha]; ring
        rw [hlam]
        refine hwCoeff_typical_eq_zero hr0 ?_
        rw [Int.toNat_of_nonneg hmod]
        exact Int.dvd_self_sub_emod
      · exact ⟨ObjectProperty.isoMk _ (e ≪≫ eqToIso (highestWeightRep_congr (by ring) _ _))⟩
  · have key : ∀ {M : Hopf.FDRep ℂ (UnrolledSl2 ℂ (rootQ r))}, Simple M → Nonempty (V.obj ≅ M) →
        (Nontrivial V.obj.V ∧ ∀ W : Submodule ℂ V.obj.V, V.obj.IsStable W → W = ⊥ ∨ W = ⊤) := by
      rintro M hM ⟨e⟩
      exact (Hopf.FDRep.simple_iff _).mp (Simple.of_iso e)
    rintro (⟨i, k, ⟨e⟩⟩ | ⟨α, hα, ⟨e⟩⟩)
    · have hlam : (i : ℂ) + k * r + 1 - ((i : ℕ) + 1 : ℕ) = k * r := by push_cast; ring
      have hh : hwCoeff r ((i : ℂ) + k * r) (i + 1) = 0 := by
        rw [hwCoeff, hlam, CGP.qBrace_intCast_mul_cast_self hr0, mul_zero, zero_div]
      refine key (simple_highestWeightRep (Nat.succ_pos i) hh fun j hj hji => ?_) ?_
      · rw [hwCoeff_add_intCast_mul hr0]
        exact mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
          (hwCoeff_standard_ne_zero hj (Nat.lt_succ_iff.mp hji) i.2)
      · obtain ⟨e'⟩ := nonempty_tensor_oneDim_iso hr0 (hwCoeff_natCast_succ r i) k rfl
          (hwCoeff_intCast_mul_one hr0 k) rfl hh
        exact ⟨(ObjectProperty.ι _).mapIso e ≪≫ e'⟩
    · exact key (simple_highestWeightRep (by omega) _ fun j hj hjr =>
        hwCoeff_typical_ne_zero hα hj hjr) ⟨(ObjectProperty.ι _).mapIso e⟩

end Checks.UnrolledSl2
