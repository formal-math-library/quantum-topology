import Canon.Lemmas.BMW.MarkovModel.Basic
import Canon.Lemmas.BMW.MarkovModel.Trace
import Canon.Lemmas.Algebra.AlgTowerLimit
import Mathlib.RingTheory.Congruence.Basic
import Mathlib.RingTheory.Finiteness.Subalgebra

/-!
# The model of the quotients by the radicals of the Markov trace

For a Markov trace on the tower `D_n(r, q)` the quotients of the `D_n` by the radicals of the trace
embed in one another; their union is a `BMW.MarkovModel`, and for `r`, `q` of modulus one a
`BMW.StarMarkovModel`.

## Main results

* `BWMAlgebra.finite`: the algebras are finite modules.
* `BWMAlgebra.IsMarkovTrace.nullCon`: the congruence of the radical of the trace.
* `BWMAlgebra.IsMarkovTrace.exists_markovModel`: the model, with the maps from the `D_n`.
* `BWMAlgebra.IsMarkovTrace.exists_starMarkovModel`: the model with its adjoint.
-/

open ComplexConjugate

namespace BWMAlgebra

/-- The Birman–Wenzl–Murakami algebras are finitely generated modules. -/
theorem finite {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R) (n : ℕ) :
    Module.Finite R (BWMAlgebra R lam δ z n) := by
  induction n with
  | zero =>
    exact Module.Finite.of_surjective (Algebra.linearMap R (BWMAlgebra R lam δ z 0))
      (algebraMap_surjective_of_le_one lam δ z (Nat.zero_le 1))
  | succ m ih =>
    rcases m with _ | k
    · exact Module.Finite.of_surjective (Algebra.linearMap R (BWMAlgebra R lam δ z (0 + 1)))
        (algebraMap_surjective_of_le_one lam δ z le_rfl)
    · let F := LinearMap.range (incl lam δ z (Nat.le_succ (k + 1))).toLinearMap
      have hF : F.FG := by
        have h := (Module.Finite.fg_top (R := R) (M := BWMAlgebra R lam δ z (k + 1))).map
          (incl lam δ z (Nat.le_succ (k + 1))).toLinearMap
        rwa [Submodule.map_top] at h
      refine ⟨?_⟩
      have htop : F * Submodule.span R {1, gLast lam δ z k, eLast lam δ z k} * F = ⊤ := by
        refine eq_top_iff.2 fun x _ => ?_
        have hone : (1 : BWMAlgebra R lam δ z (k + 2)) ∈
            ({1, gLast lam δ z k, eLast lam δ z k} : Set _) := Or.inl rfl
        have hm : ∀ u v c, (c = 1 ∨ c = gLast lam δ z k ∨ c = eLast lam δ z k) →
            incl lam δ z (Nat.le_succ (k + 1)) u * c * incl lam δ z (Nat.le_succ (k + 1)) v ∈
              F * Submodule.span R {1, gLast lam δ z k, eLast lam δ z k} * F := fun u v c hc =>
          Submodule.mul_mem_mul
            (Submodule.mul_mem_mul ⟨u, rfl⟩ (Submodule.subset_span hc)) ⟨v, rfl⟩
        induction x using induction_last with
        | hone u v =>
          rw [← mul_one (incl lam δ z _ u)]
          exact hm u v 1 (Or.inl rfl)
        | hg u v => exact hm u v _ (Or.inr (Or.inl rfl))
        | he u v => exact hm u v _ (Or.inr (Or.inr rfl))
        | hadd x y hx hy => exact add_mem (hx trivial) (hy trivial)
        | hsmul c x hx => exact Submodule.smul_mem _ c (hx trivial)
      rw [← htop]
      exact (hF.mul (Submodule.fg_span (Set.toFinite _))).mul hF

/-- An algebra map carries the relations to the images. -/
theorem Relations.map {R : Type*} [CommRing R] {lam : Rˣ} {δ z : R} {n : ℕ} {A B : Type*}
    [Ring A] [Algebra R A] [Ring B] [Algebra R B] {G : Fin (n - 1) → Aˣ} {E : Fin (n - 1) → A}
    (h : Relations lam δ z G E) (f : A →ₐ[R] B) :
    Relations lam δ z (fun i => Units.map (f : A →* B) (G i)) (fun i => f (E i)) where
  e_mul_e i := by simpa using congrArg f (h.e_mul_e i)
  braid i j hij := by simpa using congrArg f (h.braid i j hij)
  g_comm i j hij := by simpa using congrArg f (h.g_comm i j hij)
  g_e_comm i j hij := by simpa using congrArg f (h.g_e_comm i j hij)
  e_comm i j hij := by simpa using congrArg f (h.e_comm i j hij)
  e_e_e i j hij := by simpa using congrArg f (h.e_e_e i j hij)
  g_g_e i j hij := by simpa using congrArg f (h.g_g_e i j hij)
  e_g_g i j hij := by simpa using congrArg f (h.e_g_g i j hij)
  skein i := by simpa using congrArg f (h.skein i)
  g_mul_e i := by simpa using congrArg f (h.g_mul_e i)
  e_mul_g i := by simpa using congrArg f (h.e_mul_g i)
  e_g_e i j hij := by simpa using congrArg f (h.e_g_e i j hij)

variable {r q : ℂˣ}

variable {tr : ∀ n : ℕ, BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - (q : ℂ)) n →ₗ[ℂ] ℂ}
  (h : IsMarkovTrace r q tr)

namespace IsMarkovTrace

include h

/-- The congruence of the radical of the trace. -/
noncomputable def nullCon (n : ℕ) :
    RingCon (BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n) where
  r a b := ∀ y, tr n (y * a) = tr n (y * b)
  iseqv := ⟨fun _ _ => rfl, fun hab y => (hab y).symm, fun hab hbc y => (hab y).trans (hbc y)⟩
  mul' := by
    intro a b c e hab hce y
    calc tr n (y * (a * c)) = tr n (c * y * a) := by
          rw [← mul_assoc, h.map_mul_comm, ← mul_assoc]
      _ = tr n (c * y * b) := hab _
      _ = tr n (y * b * c) := by rw [mul_assoc, ← h.map_mul_comm]
      _ = tr n (y * b * e) := hce _
      _ = tr n (y * (b * e)) := by rw [mul_assoc]
  add' := fun hab hce y => by rw [mul_add, mul_add, map_add, map_add, hab y, hce y]

/-- The trace does not change along the tower. -/
theorem map_incl_succ (n : ℕ) (a : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n) :
    tr (n + 1) (incl r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (Nat.le_succ n) a) = tr n a := by
  rcases n with _ | n
  · obtain ⟨c, rfl⟩ := algebraMap_surjective_of_le_one r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q)
      (Nat.zero_le 1) a
    rw [AlgHom.commutes, h.map_algebraMap, h.map_algebraMap]
  · exact h.map_incl n a

/-- Elements congruent on a level are congruent on the next. -/
theorem nullCon_incl {n : ℕ} {a b : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n}
    (hab : h.nullCon n a b) :
    h.nullCon (n + 1) (incl r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (Nat.le_succ n) a)
        (incl r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (Nat.le_succ n) b) := by
  rcases n with _ | n
  · intro y
    obtain ⟨c, rfl⟩ := algebraMap_surjective_of_le_one r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q)
        (Nat.zero_le 1) a
    obtain ⟨c', rfl⟩ := algebraMap_surjective_of_le_one r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q)
        (Nat.zero_le 1) b
    have h' := hab 1
    rw [one_mul, one_mul, h.map_algebraMap, h.map_algebraMap] at h'
    rw [h']
  · intro y
    induction y using induction_last with
    | hone u v =>
      rw [mul_assoc, ← map_mul, ← map_mul, h.map_incl, mul_assoc
          (incl r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) _ u), ← map_mul, ← map_mul,
        h.map_incl, ← mul_assoc, ← mul_assoc]
      exact hab _
    | hg u v =>
      rw [mul_assoc, ← map_mul, mul_assoc (incl r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) _ u * _),
          ← map_mul,
        h.map_mul_mul n _ _ _ (Or.inl rfl), h.map_mul_mul n _ _ _ (Or.inl rfl),
        ← mul_assoc, ← mul_assoc, hab]
    | he u v =>
      rw [mul_assoc, ← map_mul, mul_assoc (incl r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) _ u * _),
          ← map_mul,
        h.map_mul_mul n _ _ _ (Or.inr (Or.inl rfl)), h.map_mul_mul n _ _ _ (Or.inr (Or.inl rfl)),
        ← mul_assoc, ← mul_assoc, hab]
    | hadd x y hx hy => rw [add_mul, add_mul, map_add, map_add, hx, hy]
    | hsmul c x hx => rw [smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, hx]

end IsMarkovTrace

include h in
/-- **The model.** The union of the quotients of the `D_n(r, q)` by the radicals of the Markov
trace is a model, and the maps `π n` from the `D_n` are compatible with the tower, send
generators to generators and carry the trace. -/
theorem IsMarkovTrace.exists_markovModel :
    ∃ (B : Type) (_ : Ring B) (_ : Algebra ℂ B)
      (M : BMW.MarkovModel r q B) (π : ∀ n, BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n
          →ₐ[ℂ] B),
      (∀ n x, π (n + 1) (incl r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (Nat.le_succ n) x) = π n x) ∧
      (∀ n (i : Fin (n - 1)), π n (g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i : BWMAlgebra ℂ r
          (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n) = M.G i) ∧
      (∀ n (i : Fin (n - 1)), π n (e r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i) = M.E i) ∧
      (∀ n x, M.tr (π n x) = tr n x) ∧
      (∀ n a, π n a = 0 ↔ ∀ y, tr n (y * a) = 0) ∧
      (∀ n, (π n).range = M.level n) ∧
      (∀ b : B, ∃ n x, π n x = b) := by
  let Q : ℕ → Type := fun n => (h.nullCon n).Quotient
  let hQring : ∀ n, Ring (Q n) := fun n => inferInstanceAs (Ring (h.nullCon n).Quotient)
  let hQalg : ∀ n, Algebra ℂ (Q n) :=
    fun n => inferInstanceAs (Algebra ℂ (h.nullCon n).Quotient)
  let mk : ∀ n, BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →ₐ[ℂ] Q n := fun n =>
      (h.nullCon n).mkₐ ℂ
  have hmk : ∀ n, Function.Surjective (mk n) := fun n =>
    RingCon.mk'_surjective (h.nullCon n)
  have hmkeq : ∀ {n} {a b : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n}, mk n a = mk n
      b ↔ ∀ y, tr n (y * a) = tr n (y * b) :=
    fun {n a b} => (h.nullCon n).eq
  let f₀ : ∀ n, Q n → Q (n + 1) := fun n =>
    Quotient.map' (incl r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (Nat.le_succ n)) fun _ _ hab =>
        h.nullCon_incl hab
  have hf₀ : ∀ n a, f₀ n (mk n a) = mk (n + 1)
      (incl r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (Nat.le_succ n) a) := fun _ _ => rfl
  let f : ∀ n, Q n →ₐ[ℂ] Q (n + 1) := fun n =>
    { toFun := f₀ n
      map_one' := by rw [← _root_.map_one (mk n), hf₀, _root_.map_one, _root_.map_one]
      map_mul' := fun w w' => by
        obtain ⟨a, rfl⟩ := hmk n w
        obtain ⟨b, rfl⟩ := hmk n w'
        rw [← map_mul, hf₀, hf₀, hf₀, map_mul, map_mul]
      map_zero' := by rw [← map_zero (mk n), hf₀, map_zero, map_zero]
      map_add' := fun w w' => by
        obtain ⟨a, rfl⟩ := hmk n w
        obtain ⟨b, rfl⟩ := hmk n w'
        rw [← map_add, hf₀, hf₀, hf₀, map_add, map_add]
      commutes' := fun c => by
        rw [← AlgHom.commutes (mk n), hf₀, AlgHom.commutes, AlgHom.commutes] }
  let t : ∀ n, Q n →ₗ[ℂ] ℂ := fun n =>
    { toFun := Quotient.lift (tr n) fun a b (hab : h.nullCon n a b) => by simpa using hab 1
      map_add' := fun w w' => by
        obtain ⟨a, rfl⟩ := hmk n w
        obtain ⟨b, rfl⟩ := hmk n w'
        exact map_add (tr n) a b
      map_smul' := fun c w => by
        obtain ⟨a, rfl⟩ := hmk n w
        rw [← map_smul]
        exact map_smul (tr n) c a }
  have hfinj : ∀ n, Function.Injective (f n) := by
    intro n w w' hww
    obtain ⟨a, rfl⟩ := hmk n w
    obtain ⟨b, rfl⟩ := hmk n w'
    rw [hmkeq]
    intro y
    have h' := (hmkeq.1 hww) (incl r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (Nat.le_succ n) y)
    rwa [← map_mul, ← map_mul, h.map_incl_succ, h.map_incl_succ] at h'
  obtain ⟨B, _, _, φ, T, hφinj, hφf, hT, hφall⟩ := AlgTower.exists_limit f hfinj t
    fun n w => by
      obtain ⟨a, rfl⟩ := hmk n w
      exact h.map_incl_succ n a
  let π : ∀ n, BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →ₐ[ℂ] B := fun n =>
      (φ n).comp (mk n)
  have hπf : ∀ n x, π (n + 1) (incl r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (Nat.le_succ n) x) =
      π n x := fun n x =>
    hφf n (mk n x)
  have hπle : ∀ {m n} (hmn : m ≤ n) x, π n (incl r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) hmn x) =
      π m x := by
    intro m n hmn x
    induction n, hmn using Nat.le_induction with
    | base =>
      congr 1
      exact AlgHom.congr_fun (φ₂ := AlgHom.id ℂ _)
        (algHom_ext (fun i => incl_g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) _ i) fun i => incl_e r
            (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) _ i) x
    | succ n hmn ih => rw [← incl_incl r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) hmn (Nat.le_succ n),
        hπf, ih]
  let G : ℕ → Bˣ := fun i =>
    Units.map (π (i + 2) : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (i + 2) →* B)
        (g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (Fin.last i : Fin (i + 2 - 1)))
  let E : ℕ → B := fun i => π (i + 2)
      (e r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (Fin.last i : Fin (i + 2 - 1)))
  have hπg : ∀ n (i : Fin (n - 1)), π n
      (g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i : BWMAlgebra ℂ r (loopValue (r : ℂ) q)
      ((q : ℂ)⁻¹ - q) n) = G i := by
    intro n i
    have hi : i.val + 2 ≤ n := by have := i.isLt; omega
    show π n _ = π (i.val + 2) _
    rw [← hπle hi, incl_g]
    rfl
  have hπe : ∀ n (i : Fin (n - 1)), π n (e r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i) = E i := by
    intro n i
    have hi : i.val + 2 ≤ n := by have := i.isLt; omega
    show π n _ = π (i.val + 2) _
    rw [← hπle hi, incl_e]
    rfl
  have hGE : ∀ n, (fun i : Fin (n - 1) => G i) =
      fun i => Units.map (π n : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →* B)
          (g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i) := fun n =>
    funext fun i => Units.ext (hπg n i).symm
  have hEE : ∀ n, (fun i : Fin (n - 1) => E i) = fun i => π n
      (e r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i) := fun n =>
    funext fun i => (hπe n i).symm
  have hrange : ∀ n, (π n).range = BMW.levelOf G E n := by
    intro n
    refine le_antisymm ?_ (Algebra.adjoin_le ?_)
    · rintro _ ⟨x, rfl⟩
      change π n x ∈ BMW.levelOf G E n
      have hinv : ∀ i : ℕ, i + 1 < n → ((G i)⁻¹ : Bˣ).val ∈ BMW.levelOf G E n := by
        intro i hi
        have hs : (G i : B) - ((G i)⁻¹ : Bˣ) = ((q : ℂ)⁻¹ - q) • (E i - 1) := by
          have hR := (relations r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (n := n)).map (π n)
          rw [← hGE n, ← hEE n] at hR
          exact hR.skein ⟨i, by omega⟩
        rw [show ((G i)⁻¹ : Bˣ).val = (G i : B) - ((q : ℂ)⁻¹ - q) • (E i - 1) by
          rw [← hs, sub_sub_cancel]]
        refine sub_mem (Algebra.subset_adjoin (Or.inl ⟨i, hi, rfl⟩))
          (Subalgebra.smul_mem (BMW.levelOf G E n) (x := E i - 1) ?_ ((q : ℂ)⁻¹ - q))
        exact sub_mem (Algebra.subset_adjoin (Or.inr ⟨i, hi, rfl⟩)) (one_mem _)
      induction x using BWMAlgebra.induction with
      | halg c => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c
      | hg i =>
        rw [hπg]
        exact Algebra.subset_adjoin (Or.inl ⟨i, by have := i.isLt; simp; omega, rfl⟩)
      | hginv i =>
        have hu : π n (((g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i)⁻¹ :
            (BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n)ˣ) : BWMAlgebra ℂ r
            (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n) = ((G i)⁻¹ : Bˣ).val := by
          rw [show G i = Units.map (π n : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →*
              B) (g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i) from congrFun (hGE n) i,
            ← map_inv]
          rfl
        rw [hu]
        exact hinv i (by have := i.isLt; omega)
      | he i =>
        rw [hπe]
        exact Algebra.subset_adjoin (Or.inr ⟨i, by have := i.isLt; simp; omega, rfl⟩)
      | hadd x y hx hy => rw [map_add]; exact add_mem hx hy
      | hmul x y hx hy => rw [map_mul]; exact mul_mem hx hy
    · rintro _ (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨_, hπg n ⟨i, by simp at hi; omega⟩⟩
      · exact ⟨_, hπe n ⟨i, by simp at hi; omega⟩⟩
  have hall : ∀ b : B, ∃ n x, π n x = b := fun b => by
    obtain ⟨n, w, rfl⟩ := hφall b
    obtain ⟨x, rfl⟩ := hmk n w
    exact ⟨n, x, rfl⟩
  have hπzero : ∀ n a, π n a = 0 ↔ ∀ y, tr n (y * a) = 0 := by
    intro n a
    have h0 : π n a = 0 ↔ mk n a = mk n 0 := by
      rw [map_zero, ← (hφinj n).eq_iff, map_zero]
      rfl
    rw [h0, hmkeq]
    simp only [mul_zero, map_zero]
  have hτ : ∀ n x, T (π n x) = tr n x := fun n x => hT n (mk n x)
  refine ⟨B, inferInstance, inferInstance,
    { G := G
      E := E
      relations := fun n => by
        rw [hGE n, hEE n]
        exact (relations r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q)).map (π n)
      tr := T
      tr_one := by rw [← _root_.map_one (π 0), hτ, h.map_one]
      tr_mul_comm := ?_
      tr_mul_G := ?_
      tr_mul_E := ?_
      nondegenerate := ?_
      finite := ?_ }, π, hπf, hπg, hπe, hτ, hπzero, hrange, hall⟩
  · intro a b
    obtain ⟨m, x, rfl⟩ := hall a
    obtain ⟨n, y, rfl⟩ := hall b
    rw [← hπle (le_max_left m n), ← hπle (le_max_right m n), ← map_mul, ← map_mul, hτ, hτ,
      h.map_mul_comm]
  · intro n a ha
    rw [← hrange] at ha
    obtain ⟨x, rfl⟩ := ha
    change T (π (n + 1) x * _) = _ * T (π (n + 1) x)
    rw [← hπf (n + 1) x]
    show T (π (n + 2) _ * π (n + 2) _) = _
    rw [← map_mul, hτ, hτ, h.map_incl_mul_g, h.map_incl, mul_comm]
  · intro n a ha
    rw [← hrange] at ha
    obtain ⟨x, rfl⟩ := ha
    change T (π (n + 1) x * _) = _ * T (π (n + 1) x)
    rw [← hπf (n + 1) x]
    show T (π (n + 2) _ * π (n + 2) _) = _
    rw [← map_mul, hτ, hτ, h.map_incl_mul_e, h.map_incl, one_div, mul_comm]
  · intro n a ha hb
    rw [← hrange] at ha
    obtain ⟨x, rfl⟩ := ha
    refine (hπzero n x).2 fun y => ?_
    rw [← hτ, map_mul]
    exact hb _ (hrange n ▸ ⟨y, rfl⟩)
  · intro n
    have := finite r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n
    rw [← hrange]
    exact Module.Finite.of_surjective (π n).rangeRestrict.toLinearMap
      (π n).rangeRestrict_surjective

variable (hr : conj (r : ℂ) = (r : ℂ)⁻¹) (hqc : conj (q : ℂ) = (q : ℂ)⁻¹)
  (hq : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0) (hd : loopValue (r : ℂ) q ≠ 0)

include h hd in
/-- The adjoint respects the congruence. -/
theorem IsMarkovTrace.nullCon_adjointMap {n : ℕ}
    {a b : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n} (hab : h.nullCon n a b) :
    h.nullCon n (adjointMap hr hqc hq n a) (adjointMap hr hqc hq n b) := by
  intro y
  have key : ∀ c : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n, tr n
      (y * adjointMap hr hqc hq n c) =
      conj (tr n (adjointMap hr hqc hq n y * c)) := by
    intro c
    rw [← h.map_adjointMap hr hqc hq hd, adjointMap_mul, adjointMap_adjointMap, h.map_mul_comm]
  rw [key, key, hab]

include h hr hqc hq hd in
/-- **The model with its adjoint.** For parameters of modulus one the union of the quotients is a
`*`-model, and the maps from the `D_n` send adjoints to adjoints. -/
theorem IsMarkovTrace.exists_starMarkovModel :
    ∃ (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
      (M : BMW.StarMarkovModel r q B) (π : ∀ n, BWMAlgebra ℂ r (loopValue (r : ℂ) q)
          ((q : ℂ)⁻¹ - q) n →ₐ[ℂ] B),
      (∀ n x, π (n + 1) (incl r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (Nat.le_succ n) x) = π n x) ∧
      (∀ n (i : Fin (n - 1)), π n (g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i : BWMAlgebra ℂ r
          (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n) = M.G i) ∧
      (∀ n (i : Fin (n - 1)), π n (e r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i) = M.E i) ∧
      (∀ n x, M.tr (π n x) = tr n x) ∧
      (∀ n x, π n (adjointMap hr hqc hq n x) = star (π n x)) ∧
      (∀ n a, π n a = 0 ↔ ∀ y, tr n (y * a) = 0) ∧
      (∀ n, (π n).range = M.level n) ∧
      (∀ b : B, ∃ n x, π n x = b) := by
  obtain ⟨B, _, _, M, π, hπf, hπg, hπe, hτ, hπzero, hrange, hall⟩ := h.exists_markovModel
  have hπle : ∀ {m n} (hmn : m ≤ n) x, π n (incl r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) hmn x) =
      π m x := by
    intro m n hmn x
    induction n, hmn using Nat.le_induction with
    | base =>
      congr 1
      exact AlgHom.congr_fun (φ₂ := AlgHom.id ℂ _)
        (algHom_ext (fun i => incl_g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) _ i) fun i => incl_e r
            (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) _ i) x
    | succ n hmn ih => rw [← incl_incl r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) hmn (Nat.le_succ n),
        hπf, ih]
  choose N X hX using hall
  have hadj : ∀ n a a', π n a = π n a' →
      π n (adjointMap hr hqc hq n a) = π n (adjointMap hr hqc hq n a') := by
    intro n a a' e
    have hab : h.nullCon n a a' := fun y => by rw [← hτ, map_mul, e, ← map_mul, hτ]
    have hab' := h.nullCon_adjointMap hr hqc hq hd hab
    rw [← sub_eq_zero, ← map_sub, hπzero]
    intro y
    rw [mul_sub, map_sub, sub_eq_zero]
    exact hab' y
  obtain ⟨st, hst⟩ : ∃ st : B → B, ∀ n x, π n (adjointMap hr hqc hq n x) = st (π n x) := by
    refine ⟨fun b => π (N b) (adjointMap hr hqc hq (N b) (X b)), fun n x => ?_⟩
    have e := hadj (max n (N (π n x)))
      (incl r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (le_max_left _ _) x)
      (incl r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (le_max_right _ _) (X (π n x)))
      (by rw [hπle, hπle, hX])
    rwa [adjointMap_incl, adjointMap_incl, hπle, hπle] at e
  have hall : ∀ b : B, ∃ n x, π n x = b := fun b => ⟨N b, X b, hX b⟩
  have hpair : ∀ b c : B, ∃ n x y, π n x = b ∧ π n y = c := fun b c =>
    ⟨max (N b) (N c), incl r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (le_max_left _ _) (X b),
      incl r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (le_max_right _ _) (X c),
      by rw [hπle, hX], by rw [hπle, hX]⟩
  let hB : StarRing B :=
    { star := st
      star_involutive := fun b => by
        obtain ⟨n, x, rfl⟩ := hall b
        show st (st (π n x)) = π n x
        rw [← hst, ← hst, adjointMap_adjointMap]
      star_mul := fun b c => by
        obtain ⟨n, x, y, rfl, rfl⟩ := hpair b c
        show st (π n x * π n y) = st (π n y) * st (π n x)
        rw [← map_mul, ← hst, adjointMap_mul, map_mul, hst, hst]
      star_add := fun b c => by
        obtain ⟨n, x, y, rfl, rfl⟩ := hpair b c
        show st (π n x + π n y) = st (π n x) + st (π n y)
        rw [← map_add, ← hst, adjointMap_add, map_add, hst, hst] }
  have hBsm : StarModule ℂ B := ⟨fun c b => by
    obtain ⟨n, x, rfl⟩ := hall b
    show st (c • π n x) = _ • st (π n x)
    rw [← map_smul, ← hst, adjointMap_smul, map_smul, hst]
    rfl⟩
  refine ⟨B, inferInstance, hB, inferInstance, hBsm,
    { toMarkovModel := M
      star_G := fun i => ?_
      star_E := fun i => ?_
      tr_star := fun a => ?_ }, π, hπf, hπg, hπe, hτ, hst, hπzero, hrange, hall⟩
  · show st (M.G i) = _
    have hg := hπg (i + 2) (Fin.last i : Fin (i + 2 - 1))
    simp only [Fin.val_last] at hg
    rw [← hg, ← hst, adjointMap_g]
    have hu : M.G i = Units.map (π (i + 2) : BWMAlgebra ℂ r (loopValue (r : ℂ) q)
        ((q : ℂ)⁻¹ - q) (i + 2) →* B)
        (g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (Fin.last i : Fin (i + 2 - 1))) :=
      Units.ext hg.symm
    rw [hu, ← map_inv]
    rfl
  · show st (M.E i) = _
    have he := hπe (i + 2) (Fin.last i : Fin (i + 2 - 1))
    simp only [Fin.val_last] at he
    rw [← he, ← hst, adjointMap_e]
  · obtain ⟨n, x, rfl⟩ := hall a
    show M.tr (st (π n x)) = _
    rw [← hst, hτ, hτ, h.map_adjointMap hr hqc hq hd]
    rfl

end BWMAlgebra
