import Canon.Lemmas.KashiwaraVergne.Friedrichs
import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.NoncommRing

/-!
# A Lie polynomial in two letters with vanishing Hochschild differential

A primitive polynomial `G(x, y)`, homogeneous of degree at least three, with
`G(x + y, z) + G(x, y) = G(x, y + z) + G(y, z)` vanishes. The proof differentiates the equation
in its first and in its last variable: by Euler's identity `G` is then a multiple of
`(ad (x + y))^(n - 1) y`, and the multiple is `0`.

## Main results

* `Associator.eq_zero_of_cocycle`: the vanishing.
-/

open TrivSqZeroExt

namespace Associator

variable {K : Type*} [Field K]

section Ring

variable {S : Type*} [Ring S]

/-- The iterated commutator `(ad a)^m x`. -/
def adIter (a : S) : ℕ → S → S
  | 0, x => x
  | m + 1, x => a * adIter a m x - adIter a m x * a

/-- `(ad a)^(m + 1) x = (ad a)^m [a, x]`. -/
theorem adIter_succ' (a : S) (m : ℕ) (x : S) :
    adIter a (m + 1) x = adIter a m (a * x - x * a) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [adIter, ih]; rfl

/-- A positive power of `ad a` kills `a`. -/
theorem adIter_self (a : S) (m : ℕ) : adIter a (m + 1) a = 0 := by
  induction m with
  | zero => simp [adIter]
  | succ m ih => rw [adIter, ih]; simp

/-- A positive power of `ad a` is odd. -/
theorem adIter_neg (a : S) (m : ℕ) (x : S) : adIter a m (-x) = -adIter a m x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [adIter, ih, adIter]; noncomm_ring

/-- Powers of `ad a` are additive. -/
theorem adIter_add (a : S) (m : ℕ) (x y : S) :
    adIter a m (x + y) = adIter a m x + adIter a m y := by
  induction m with
  | zero => rfl
  | succ m ih => rw [adIter, ih, adIter, adIter]; noncomm_ring

/-- A ring map commutes with powers of `ad`. -/
theorem map_adIter {T : Type*} [Ring T] {F : Type*} [FunLike F S T] [RingHomClass F S T] (f : F)
    (a : S) (m : ℕ) (x : S) : f (adIter a m x) = adIter (f a) m (f x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [adIter, adIter, map_sub, map_mul, map_mul, ih]

/-- The value of a power of `ad` in the dual numbers on an element divisible by `ε`. -/
theorem adIter_inr (a b c : S) (m : ℕ) :
    adIter (inl a + inr b : DualNumber S) m (inr c) = inr (adIter a m c) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [adIter, ih]; ext <;> simp [adIter, sub_eq_add_neg]

/-- The value of a positive power of `ad (a + ε b)` on `a`. -/
theorem adIter_inl (a b : S) (m : ℕ) :
    adIter (inl a + inr b : DualNumber S) (m + 1) (inl a) =
      inr (-adIter a (m + 1) b) := by
  have h : (inl a + inr b : DualNumber S) * inl a - inl a * (inl a + inr b) =
      inr (b * a - a * b) := by
    ext <;> simp [sub_eq_add_neg]
  rw [adIter_succ', h, adIter_inr, adIter_succ', ← adIter_neg, neg_sub]

end Ring

variable {S : Type*} [Ring S] [Algebra K S]

/-- The operator `m ∘ (S ⊗ 1) ∘ Δ` kills polynomials without constant term. -/
theorem freeCounit_of_mem_gradedPart {X : Type*} {d : ℕ} {p : FreeAlgebra K X}
    (hp : p ∈ FreeAlgebra.gradedPart K X (d + 1)) : KV.freeCounit K X p = 0 := by
  induction d generalizing p with
  | zero =>
    rw [FreeAlgebra.gradedPart, pow_one] at hp
    induction hp using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      simpa [KV.freeCounit_one] using KV.freeCounit_mul_ι (K := K) (1 : FreeAlgebra K X) i
    | zero => simp
    | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
    | smul r u _ hu => rw [map_smul, hu, smul_zero]
  | succ d ih =>
    rw [FreeAlgebra.gradedPart, pow_succ] at hp
    induction hp using Submodule.mul_induction_on' with
    | mem_mul_mem q hq y hy =>
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        rw [KV.freeCounit_mul_ι, ih (p := q) hq, zero_mul, mul_zero, sub_self]
      | zero => simp
      | add u v _ _ hu hv => rw [mul_add, map_add, hu, hv, add_zero]
      | smul r u _ hu => rw [mul_smul_comm, map_smul, hu, smul_zero]
    | add u _ v _ hu hv => rw [map_add, hu, hv, add_zero]

/-- Let every letter go to `a` or to `ε b` in the dual numbers. A value of the Dynkin operator
in degree `d + 1` then goes to an element whose two parts are multiples of `(ad a)^d a` and of
`(ad a)^d b`. -/
theorem lift_freeDynkin_mem_span {X : Type*} (a b : S) (f : X → DualNumber S)
    (hf : ∀ i, f i = inl a ∨ f i = inr b) {d : ℕ} {p : FreeAlgebra K X}
    (hp : p ∈ FreeAlgebra.gradedPart K X (d + 1)) :
    (FreeAlgebra.lift K f (KV.freeDynkin K X p)).fst ∈ Submodule.span K {adIter a d a} ∧
    (FreeAlgebra.lift K f (KV.freeDynkin K X p)).snd ∈ Submodule.span K {adIter a d b} := by
  induction d generalizing p with
  | zero =>
    rw [FreeAlgebra.gradedPart, pow_one] at hp
    induction hp using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      have h : KV.freeDynkin K X (FreeAlgebra.ι K i) = FreeAlgebra.ι K i := by
        have h := KV.freeDynkin_mul_ι (K := K) (1 : FreeAlgebra K X) i
        simpa [KV.freeDynkin_one, KV.freeCounit_one] using h
      rw [h, FreeAlgebra.lift_ι_apply]
      rcases hf i with hi | hi <;> rw [hi] <;> simp [adIter, Submodule.mem_span_singleton_self]
    | zero => simp
    | add u v _ _ hu hv =>
      simp only [map_add, fst_add, snd_add]
      exact ⟨add_mem hu.1 hv.1, add_mem hu.2 hv.2⟩
    | smul r u _ hu =>
      simp only [map_smul, fst_smul, snd_smul]
      exact ⟨Submodule.smul_mem _ r hu.1, Submodule.smul_mem _ r hu.2⟩
  | succ d ih =>
    rw [FreeAlgebra.gradedPart, pow_succ] at hp
    induction hp using Submodule.mul_induction_on' with
    | mem_mul_mem q hq y hy =>
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        obtain ⟨h1, h2⟩ := ih (p := q) hq
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h1
        obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 h2
        rw [KV.freeDynkin_mul_ι, freeCounit_of_mem_gradedPart (d := d) hq, zero_mul, add_zero,
          map_sub, map_mul, map_mul, FreeAlgebra.lift_ι_apply]
        set D := FreeAlgebra.lift K f (KV.freeDynkin K X q)
        rcases hf i with hi | hi <;> rw [hi]
        · refine ⟨Submodule.mem_span_singleton.2 ⟨-r, ?_⟩,
            Submodule.mem_span_singleton.2 ⟨-s, ?_⟩⟩ <;>
            simp [adIter, ← hr, ← hs, neg_smul, sub_eq_add_neg, add_comm]
        · constructor
          · simp
          · cases d with
            | zero =>
              refine Submodule.mem_span_singleton.2 ⟨r, ?_⟩
              simp only [adIter] at hr ⊢
              simp [← hr, sub_eq_add_neg]
            | succ d =>
              have h0 : D.fst = 0 := by rw [← hr, adIter_self, smul_zero]
              simp [h0]
      | zero => simp
      | add u v _ _ hu hv =>
        simp only [mul_add, map_add, fst_add, snd_add]
        exact ⟨add_mem hu.1 hv.1, add_mem hu.2 hv.2⟩
      | smul r u _ hu =>
        simp only [mul_smul_comm, map_smul, fst_smul, snd_smul]
        exact ⟨Submodule.smul_mem _ r hu.1, Submodule.smul_mem _ r hu.2⟩
    | add u _ v _ hu hv =>
      simp only [map_add, fst_add, snd_add]
      exact ⟨add_mem hu.1 hv.1, add_mem hu.2 hv.2⟩

/-- The part linear in `ε` of a primitive polynomial of degree `d + 1`, when every letter goes
to `a` or to `ε b`, is a multiple of `(ad a)^d b`. -/
theorem exists_snd_lift_eq [CharZero K] {X : Type*} (a b : S) (f : X → DualNumber S)
    (hf : ∀ i, f i = inl a ∨ f i = inr b) {d : ℕ} {p : FreeAlgebra K X}
    (hp : p ∈ FreeAlgebra.gradedPart K X (d + 1))
    (hprim : freeComul K X p = p ⊗ₜ[K] 1 + 1 ⊗ₜ[K] p) :
    ∃ c : K, (FreeAlgebra.lift K f p).snd = c • adIter a d b := by
  have h : KV.freeDynkin K X p = ((d + 1 : ℕ) : K) • p := by
    simp only [KV.freeDynkin, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hprim, map_add,
      TensorProduct.map_tmul, LinearMap.mul'_apply, KV.freeEuler_one, KV.freeAntipode_one,
      mul_zero, zero_add, one_mul, KV.freeEuler_of_mem_gradedPart hp]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (lift_freeDynkin_mem_span a b f hf hp).2
  rw [h, map_smul, snd_smul] at hc
  refine ⟨((d + 1 : ℕ) : K)⁻¹ * c, ?_⟩
  rw [mul_smul, hc, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 d.succ_ne_zero), one_smul]

/-- Euler's identity: the derivatives of a polynomial of degree `n` in two letters along the
letters add up to `n` times the polynomial. -/
theorem snd_lift_add_snd_lift {n : ℕ} {p : FreeAlgebra K (Fin 2)}
    (hp : p ∈ FreeAlgebra.gradedPart K (Fin 2) n) (a b : S) :
    ((FreeAlgebra.lift K ![(inl a + inr a : DualNumber S), inl b]) p).snd +
        ((FreeAlgebra.lift K ![(inl a : DualNumber S), inl b + inr b]) p).snd =
      (n : K) • FreeAlgebra.lift K ![a, b] p := by
  have hfst : ∀ (f : Fin 2 → DualNumber S), (∀ i, (f i).fst = ![a, b] i) →
      ∀ q, (FreeAlgebra.lift K f q).fst = FreeAlgebra.lift K ![a, b] q := by
    intro f hf q
    have h : (fstHom K S S).comp (FreeAlgebra.lift K f) = FreeAlgebra.lift K ![a, b] :=
      FreeAlgebra.hom_ext (funext fun i => by simp [hf])
    exact DFunLike.congr_fun h q
  rw [FreeAlgebra.gradedPart] at hp
  induction hp using Submodule.pow_induction_on_left' with
  | algebraMap r => simp [TrivSqZeroExt.algebraMap_eq_inl']
  | add x y i hx hy ihx ihy =>
    simp only [map_add, snd_add, smul_add]
    rw [← ihx, ← ihy]
    abel
  | mem_mul m hm i x hx ih =>
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨j, rfl⟩ := hm
      simp only [map_mul, snd_mul, FreeAlgebra.lift_ι_apply]
      rw [hfst _ (fun t => by fin_cases t <;> simp), hfst _ (fun t => by fin_cases t <;> simp)]
      rw [Nat.cast_succ, add_smul, one_smul]
      fin_cases j <;>
      · simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
          Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr, add_zero,
          zero_add, zero_mul]
        rw [← mul_smul_comm, ← ih, mul_add]
        abel
    | zero => simp
    | add u v _ _ hu hv =>
      simp only [add_mul, map_add, snd_add, smul_add]
      rw [← hu, ← hv]
      abel
    | smul r u _ hu =>
      simp only [smul_mul_assoc, map_smul, snd_smul]
      rw [← smul_add, hu, smul_comm]

/-- A primitive polynomial `G(x, y)`, homogeneous of degree `n ≥ 3`, that satisfies
`G(x + y, z) + G(x, y) = G(x, y + z) + G(y, z)` in three free letters is `0`. -/
theorem eq_zero_of_cocycle [CharZero K] {n : ℕ} (hn : 3 ≤ n) {G : FreeAlgebra K (Fin 2)}
    (hG : G ∈ FreeAlgebra.gradedPart K (Fin 2) n)
    (hprim : freeComul K (Fin 2) G = G ⊗ₜ[K] 1 + 1 ⊗ₜ[K] G)
    (h : FreeAlgebra.lift K
          ![FreeAlgebra.ι K (0 : Fin 3) + FreeAlgebra.ι K 1, FreeAlgebra.ι K 2] G +
        FreeAlgebra.lift K ![FreeAlgebra.ι K (0 : Fin 3), FreeAlgebra.ι K 1] G =
      FreeAlgebra.lift K
          ![FreeAlgebra.ι K (0 : Fin 3), FreeAlgebra.ι K 1 + FreeAlgebra.ι K 2] G +
        FreeAlgebra.lift K ![FreeAlgebra.ι K (1 : Fin 3), FreeAlgebra.ι K 2] G) : G = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 + 1 := ⟨n - 3, by omega⟩
  let F := FreeAlgebra K (Fin 2)
  let x : F := FreeAlgebra.ι K 0
  let y : F := FreeAlgebra.ι K 1
  let ev (u v : DualNumber F) : FreeAlgebra K (Fin 2) →ₐ[K] DualNumber F :=
    FreeAlgebra.lift K ![u, v]
  -- the equation after a substitution for its three variables
  have key : ∀ u v w : DualNumber F,
      (ev (u + v) w G).snd + (ev u v G).snd = (ev u (v + w) G).snd + (ev v w G).snd := by
    intro u v w
    have hcomp : ∀ p q : FreeAlgebra K (Fin 3),
        FreeAlgebra.lift K ![u, v, w] (FreeAlgebra.lift K ![p, q] G) =
          ev (FreeAlgebra.lift K ![u, v, w] p) (FreeAlgebra.lift K ![u, v, w] q) G := fun p q => by
      have hh : (FreeAlgebra.lift K ![u, v, w]).comp (FreeAlgebra.lift K ![p, q]) =
          ev (FreeAlgebra.lift K ![u, v, w] p) (FreeAlgebra.lift K ![u, v, w] q) :=
        FreeAlgebra.hom_ext (funext fun i => by fin_cases i <;> simp [ev])
      exact DFunLike.congr_fun hh G
    have h' := congrArg (fun p => (FreeAlgebra.lift K ![u, v, w] p).snd) h
    simpa [hcomp] using h'
  have hlin : ∀ (a b : F) (f : Fin 2 → DualNumber F), (∀ i, f i = inl a ∨ f i = inr b) →
      ∃ c : K, (FreeAlgebra.lift K f G).snd = c • adIter a (m + 2) b :=
    fun a b f hf => exists_snd_lift_eq a b f hf hG hprim
  have hzero : ∀ (a : F) (f : Fin 2 → DualNumber F), (∀ i, f i = inl a ∨ f i = inr a) →
      (FreeAlgebra.lift K f G).snd = 0 := fun a f hf => by
    obtain ⟨c, hc⟩ := hlin a a f hf
    rw [hc, adIter_self, smul_zero]
  have hconst : ∀ u v : F, (ev (inl u) (inl v) G).snd = 0 := by
    intro u v
    have hh : (inlAlgHom K F F).comp (FreeAlgebra.lift K ![u, v]) = ev (inl u) (inl v) :=
      FreeAlgebra.hom_ext (funext fun i => by fin_cases i <;> simp [ev])
    rw [← DFunLike.congr_fun hh G]
    exact snd_inl _ _
  -- differentiate in the last and in the first variable
  have hy : (ev (inl x) (inl y + inr y) G).snd = (ev (inl (x + y)) (inr y) G).snd := by
    have h' := key (inl x) (inl y) (inr y)
    rw [← inl_add, hconst, add_zero,
      hzero y ![inl y, inr y] (fun i => by fin_cases i <;> simp), add_zero] at h'
    exact h'.symm
  have hx : (ev (inl x + inr x) (inl y) G).snd = (ev (inr x) (inl (x + y)) G).snd := by
    have h' := key (inr x) (inl x) (inl y)
    rw [add_comm (inr x) (inl x), ← inl_add, hconst, add_zero,
      hzero x ![inr x, inl x] (fun i => by fin_cases i <;> simp), add_zero] at h'
    exact h'
  have hid : FreeAlgebra.lift K ![x, y] G = G := by
    have hh : FreeAlgebra.lift K ![x, y] = AlgHom.id K F :=
      FreeAlgebra.hom_ext (funext fun i => by fin_cases i <;> simp [x, y, F])
    exact DFunLike.congr_fun hh G
  have heul := snd_lift_add_snd_lift hG x y
  rw [hid, hx, hy] at heul
  obtain ⟨c, hc⟩ := hlin (x + y) y ![inl (x + y), inr y] (fun i => by fin_cases i <;> simp)
  obtain ⟨c', hc'⟩ := hlin (x + y) x ![inr x, inl (x + y)] (fun i => by fin_cases i <;> simp)
  have hswap : adIter (x + y) (m + 2) x = -adIter (x + y) (m + 2) y := by
    rw [eq_neg_iff_add_eq_zero, ← adIter_add, adIter_self]
  rw [hc, hc', hswap, smul_neg] at heul
  set A := adIter (x + y) (m + 2) y with hA
  have hn0 : ((m + 2 + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  obtain ⟨r, hr⟩ : ∃ r : K, G = r • A := by
    refine ⟨((m + 2 + 1 : ℕ) : K)⁻¹ * (c - c'), ?_⟩
    rw [mul_smul, sub_smul, sub_eq_neg_add, heul, smul_smul, inv_mul_cancel₀ hn0, one_smul]
  -- substitute back
  have hevA : ∀ u v : DualNumber F, ev u v A = adIter (u + v) (m + 2) v := fun u v => by
    rw [hA, map_adIter]
    simp [ev, x, y]
  have hL : (ev (inl (x + y)) (inr y) G).snd = r • A := by
    rw [hr, map_smul, hevA, adIter_inr, snd_smul, snd_inr]
  have hL' : (ev (inr x) (inl (x + y)) G).snd = r • A := by
    rw [hr, map_smul, hevA, add_comm (inr x) (inl (x + y)), adIter_inl, snd_smul, snd_inr, hswap,
      neg_neg]
  have heul' := snd_lift_add_snd_lift hG x y
  rw [hid, hx, hy, hL, hL', ← hr, ← two_smul K G, eq_comm] at heul'
  by_contra hne
  have h2 : ((m + 2 + 1 : ℕ) : K) = ((2 : ℕ) : K) := by
    have := smul_left_injective K hne heul'
    simpa using this
  have := Nat.cast_injective h2
  omega

end Associator
