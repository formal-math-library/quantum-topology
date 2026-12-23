/-
Variables and complete filtrations.
-/
import Canon.Lemmas.ClassicalLanglands.Koszul.Complete.Homogeneous
import Mathlib.Algebra.Algebra.Rat

/-!
# Variables and complete filtrations

For a complete filtration of a module over a polynomial ring a variable with a derivation is
injective, and the quotient by the multiples of a variable is complete. If the variables of degree
at most zero vanish on the module, the filtration is finite below.

## Main results

* `Koszul.IsComplete.injective`
* `Koszul.IsComplete.quotient`
* `Koszul.IsComplete.exists_forall_eq_zero`
* `Koszul.exists_quotient_end`: endomorphisms pass to quotients.
-/

open MvPolynomial

namespace Koszul

variable {n : ℕ} {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M]
  [Module (MvPolynomial (Fin n) A) M] {β : Fin n → ℤ} {K : ℤ → AddSubgroup M}

/-- Endomorphisms pass to the quotients by stable submodules. -/
theorem exists_quotient_end [Module A M] [IsScalarTower A (MvPolynomial (Fin n) A) M]
    (P : Submodule (MvPolynomial (Fin n) A) M) (f : Module.End A M) :
    ∃ f' : Module.End A (M ⧸ P), (∀ x ∈ P, f x ∈ P) → ∀ x, f' (P.mkQ x) = P.mkQ (f x) := by
  by_cases hf : ∀ x ∈ P, f x ∈ P
  · exact ⟨(Submodule.Quotient.restrictScalarsEquiv A P).conj
      ((P.restrictScalars A).mapQ (P.restrictScalars A) f hf), fun _ x => rfl⟩
  · exact ⟨0, fun h => absurd h hf⟩

/-- **A variable with a derivation is injective.** -/
theorem IsComplete.injective [IsNoetherianRing A] [Algebra ℚ A] (hK : IsComplete A β K) {j : Fin n}
    {D : M →+ M} (hD : ∀ x, D ((X j : MvPolynomial (Fin n) A) • x) =
      (X j : MvPolynomial (Fin n) A) • D x + x) :
    Function.Injective fun x : M => (X j : MvPolynomial (Fin n) A) • x := by
  let f (k : ℕ) : M →+ M := DistribSMul.toAddMonoidHom M ((X j : MvPolynomial (Fin n) A) ^ k)
  have hf (k : ℕ) (x : M) : f k x = (X j : MvPolynomial (Fin n) A) ^ k • x := rfl
  have hf1 (k : ℕ) (x : M) : f (k + 1) x = (X j : MvPolynomial (Fin n) A) • f k x := by
    rw [hf, hf, pow_succ', mul_smul]
  have hfK (k : ℕ) {m : ℤ} {x : M} (hx : x ∈ K m) : f k x ∈ K (m + k * β j) := by
    have h := hK.toIsGood.smul_mem ((isWeightedHomogeneous_X A β j).pow k) hx
    rwa [nsmul_eq_mul] at h
  have hfp (k : ℕ) (p : MvPolynomial (Fin n) A) {x : M} (hx : f k x = 0) : f k (p • x) = 0 := by
    rw [hf, smul_comm, ← hf, hx, smul_zero]
  obtain ⟨c, hc⟩ := hK.exists_forall_exists_sub_mem (N := fun k m => (f k).ker ⊓ K m)
    (fun m => monotone_nat_of_le_succ fun k x hx =>
      ⟨(by rw [hf1, hx.1, smul_zero] : f (k + 1) x = 0), hx.2⟩)
    (fun k m a x hx => ⟨hfp k _ hx.1, hK.C_smul_mem a hx.2⟩)
    (fun k m i x hx => ⟨hfp k _ hx.1, hK.X_smul_mem i hx.2⟩) fun k m => inf_le_right
  have h1 (x : M) (hx : f (c + 1) x = 0) : f c x = 0 := by
    obtain ⟨m, hm⟩ := hK.exists_mem x
    have h2 (r : ℕ) : ∃ y, f c y = 0 ∧ x - y ∈ K (m - r) := by
      induction r with
      | zero => exact ⟨0, map_zero _, by simpa using hm⟩
      | succ r ih =>
        obtain ⟨y, hy, hxy⟩ := ih
        obtain ⟨z, hz, h⟩ := hc (c + 1) _ (x - y)
          ⟨(by rw [map_sub, hx, hf1, hy, smul_zero, sub_zero] : f (c + 1) (x - y) = 0), hxy⟩
        exact ⟨y + z, by rw [map_add, hy, hz.1, add_zero], by
          rwa [← sub_sub, Nat.cast_succ, ← sub_sub]⟩
    refine hK.eq_zero fun m' => ?_
    obtain ⟨y, hy, h⟩ := h2 (m + c * β j - m').toNat
    have h3 := hfK c h
    rw [map_sub, hy, sub_zero] at h3
    exact hK.monotone (by omega) h3
  have hDf (k : ℕ) (x : M) : D (f (k + 1) x) = f (k + 1) (D x) + (k + 1) • f k x := by
    induction k with
    | zero => simp [hf, hD]
    | succ k ih =>
      rw [hf1, hD, ih, smul_add, ← hf1, smul_comm, ← hf1, add_assoc, ← succ_nsmul]
  have h2 (k : ℕ) (h : ∀ x, f (k + 1) x = 0 → f k x = 0) (x : M) (hx : f 1 x = 0) : x = 0 := by
    induction k with
    | zero => simpa [hf] using h x hx
    | succ k ih =>
      refine ih fun x hx => ?_
      have h3 := hDf k x
      rw [hx, map_zero] at h3
      have h4 : f (k + 1) (D x) = 0 := h _ (by
        have h5 := congrArg (fun y => (X j : MvPolynomial (Fin n) A) • y) h3
        simp only [smul_zero, smul_add] at h5
        rw [← hf1, smul_comm, ← hf1, hx, smul_zero, add_zero] at h5
        exact h5.symm)
      rw [h4, zero_add] at h3
      have hu := (Nat.cast_ne_zero.2 k.succ_ne_zero : ((k + 1 : ℕ) : ℚ) ≠ 0).isUnit.map
        (algebraMap ℚ (MvPolynomial (Fin n) A))
      rw [map_natCast] at hu
      exact hu.smul_eq_zero.1 ((Nat.cast_smul_eq_nsmul _ _ _).trans h3.symm)
  refine (injective_iff_map_eq_zero (DistribSMul.toAddMonoidHom M
    (X j : MvPolynomial (Fin n) A))).2 fun x hx => h2 c h1 x ?_
  rw [hf, pow_one]
  exact hx

/-- **The quotient by the multiples of a variable** is complete. -/
theorem IsComplete.quotient [IsNoetherianRing A] (hK : IsComplete A β K) (j : Fin n) :
    IsComplete A β fun m => (K m).map
      (LinearMap.range (LinearMap.lsmul (MvPolynomial (Fin n) A) M (X j))).mkQ.toAddMonoidHom := by
  let f : M →ₗ[MvPolynomial (Fin n) A] M := LinearMap.lsmul (MvPolynomial (Fin n) A) M (X j)
  have hf (x : M) : f x = (X j : MvPolynomial (Fin n) A) • x := rfl
  obtain ⟨c, hc⟩ := hK.exists_forall_exists_sub_mem
    (N := fun c m => (K (m + c)).map f.toAddMonoidHom ⊓ K m)
    (fun m c c' h x hx => ⟨AddSubgroup.map_mono (hK.monotone (by simpa using h)) hx.1, hx.2⟩)
    (fun c m a => by
      rintro _ ⟨⟨x, hx, rfl⟩, h⟩
      exact ⟨⟨_, hK.C_smul_mem a hx, map_smul f _ _⟩, hK.C_smul_mem a h⟩)
    (fun c m i => by
      rintro _ ⟨⟨x, hx, rfl⟩, h⟩
      refine ⟨⟨_, ?_, map_smul f _ _⟩, hK.X_smul_mem i h⟩
      rw [add_right_comm]
      exact hK.X_smul_mem i hx) fun k m => inf_le_right
  have key {y : M} (hy : ∀ m, ∃ w, y - f w ∈ K m) : ∃ z, f z = y := by
    obtain ⟨m, hm⟩ := hK.exists_mem y
    have step (r : ℕ) (s : M) (hs : y - f s ∈ K (m - r)) :
        ∃ u, y - f u ∈ K (m - (r + 1 : ℕ)) ∧ u - s ∈ K (m + c - r) := by
      obtain ⟨w, hw⟩ := hy (m - (r + 1 : ℕ))
      obtain ⟨m', hm'⟩ := hK.exists_mem (w - s)
      have h1 : f (w - s) ∈ K (m - r) := by
        have h2 := sub_mem hs (hK.monotone (by omega) hw)
        rwa [sub_sub_sub_cancel_left, ← map_sub] at h2
      obtain ⟨_, ⟨⟨u, hu, rfl⟩, -⟩, h⟩ := hc (m' - (m - r)).toNat _ _
        ⟨⟨w - s, hK.monotone (by omega) hm', rfl⟩, h1⟩
      refine ⟨s + u, ?_, by rwa [add_sub_cancel_left, add_sub_right_comm]⟩
      have h2 : y - f w + (f (w - s) - f u) ∈ K (m - (r + 1 : ℕ)) :=
        add_mem hw (hK.monotone (by omega) h)
      rwa [map_sub, sub_sub, sub_add_sub_cancel, ← map_add] at h2
    let S (r : ℕ) : {s // y - f s ∈ K (m - r)} := Nat.rec ⟨0, by simpa using hm⟩
      (fun r s => ⟨(step r s s.2).choose, (step r s s.2).choose_spec.1⟩) r
    have hS (r : ℕ) : (S (r + 1)).1 - (S r).1 ∈ K (m + c - r) := (step r _ (S r).2).choose_spec.2
    obtain ⟨z, hz⟩ := hK.exists_sum hS
    refine ⟨z, (sub_eq_zero.1 (hK.eq_zero fun m' => ?_)).symm⟩
    let r := (m - m').toNat + (m + c + β j - m').toNat
    have h1 := hz r
    rw [Finset.sum_range_sub fun r => (S r).1, show (S 0).1 = 0 from rfl, sub_zero] at h1
    have h2 := sub_mem (hK.monotone (by omega) (S r).2 : _ ∈ K m')
      (hK.monotone (by omega) (hK.X_smul_mem j h1))
    rwa [← hf, map_sub, sub_sub_sub_cancel_right] at h2
  refine ⟨⟨fun m m' h => AddSubgroup.map_mono (hK.monotone h), fun x => ?_, fun a => ?_,
    fun i => ?_, ?_⟩, fun {x} hx => ?_, fun {m x} hx => ?_⟩
  · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
    exact (hK.exists_mem y).imp fun m hm => ⟨y, hm, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, hK.C_smul_mem a hy, map_smul (Submodule.mkQ _) _ _⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, hK.X_smul_mem i hy, map_smul (Submodule.mkQ _) _ _⟩
  · obtain ⟨r, e, d, he, hd⟩ := hK.exists_generators
    refine ⟨r, fun l => Submodule.mkQ _ (e l), d, fun l => ⟨e l, he l, rfl⟩, fun m => ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨P, hP, h⟩ := hd m x hx
    refine ⟨P, hP, _, h, (map_sub (Submodule.mkQ _) _ _).trans ?_⟩
    simp only [map_sum, map_smul]
    rfl
  · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
    refine (Submodule.Quotient.mk_eq_zero _).2 (key fun m => ?_)
    obtain ⟨z, hz, h⟩ := hx m
    obtain ⟨w, hw⟩ := (Submodule.Quotient.eq _).1 h.symm
    refine ⟨w, ?_⟩
    rw [show f w = y - z from hw, sub_sub_cancel]
    exact hz
  · choose y hy hyx using hx
    obtain ⟨z, hz⟩ := hK.exists_sum hy
    refine ⟨Submodule.mkQ _ z, fun r => ⟨_, hz r, (map_sub (Submodule.mkQ _) _ _).trans ?_⟩⟩
    simp only [← hyx, map_sum]
    rfl

/-- The filtration is finite below if the variables of degree at most zero vanish on the module. -/
theorem IsComplete.exists_forall_eq_zero (hK : IsComplete A β K)
    (hX : ∀ j, β j ≤ 0 → ∀ x : M, (X j : MvPolynomial (Fin n) A) • x = 0) :
    ∃ m, ∀ x ∈ K m, x = 0 := by
  obtain ⟨r, e, d, he, hd⟩ := hK.exists_generators
  obtain ⟨m₀, hm₀⟩ := (Set.finite_range d).bddBelow
  have h0 (l : Fin r) : m₀ ≤ d l := hm₀ ⟨l, rfl⟩
  have h1 (a : ℤ) (ha : a < 0) (p : MvPolynomial (Fin n) A) (hp : IsWeightedHomogeneous β p a)
      (x : M) : p • x = 0 := by
    refine hp.induction_on (motive := fun p _ => p • x = 0) (zero_smul _ x)
      (fun p q _ _ hp hq => by rw [add_smul, hp, hq, add_zero]) fun s r hs => ?_
    obtain ⟨i, hi, h2⟩ : ∃ i ∈ s.support, β i < 0 := by
      by_contra! h
      refine ha.not_ge (hs ▸ ?_)
      rw [Finsupp.weight_apply]
      exact Finset.sum_nonneg fun i hi => nsmul_nonneg (h i hi) _
    have h3 : monomial s r =
        monomial (s - Finsupp.single i 1) r * (X i : MvPolynomial (Fin n) A) := by
      rw [X, monomial_mul, mul_one, tsub_add_cancel_of_le (Finsupp.single_le_iff.2
        (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)))]
    rw [h3, mul_smul, hX i h2.le, smul_zero]
  have h2 (m : ℤ) (hm : m < m₀) (x : M) (hx : x ∈ K m) : x ∈ K (m - 1) := by
    obtain ⟨P, hP, h⟩ := hd m x hx
    rwa [Finset.sum_eq_zero fun l _ => h1 _ (by linarith [h0 l]) _ (hP l) _, sub_zero] at h
  refine ⟨m₀ - 1, fun x hx => hK.eq_zero fun m => ?_⟩
  have h3 (k : ℕ) : x ∈ K (m₀ - 1 - k) := by
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      have := h2 _ (by omega) x ih
      rwa [sub_sub, ← Nat.cast_succ] at this
  exact hK.monotone (by omega : m₀ - 1 - (m₀ - 1 - m).toNat ≤ m) (h3 _)

end Koszul
