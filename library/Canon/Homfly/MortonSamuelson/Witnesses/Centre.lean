/-
The centre of the specialised elliptic Hall algebra.
-/
import Canon.Lemmas.EllipticHall.Straightening
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Tactic.Module

/-!
# The centre of the specialised elliptic Hall algebra

The rule `w_x ↦ w_x ⊗ 1 + 1 ⊗ X^x` is a homomorphism `Δ` to the tensor product with the quantum
torus, whose elements are written here as functions `h` of finite support from the lattice to the
algebra, `h p` being the coefficient of `X^p`.

If `f` is central, then `Δ f` commutes with every `w_y ⊗ 1 + 1 ⊗ X^y`, and for large `y` this
says that the coefficient of `Δ f` at `p ≠ 0` vanishes.  On the other hand the sum of the
`w_p (Δ f) p` is `k f` up to products of less than `k` factors, if `f` is a combination of products of
at most `k`.  So in characteristic zero a central element is a scalar.

## Main results

* `FurtherNotions.HallCentre.exists_algHom_of_bracket`: a family with the bracket of the `w_x` gives a
  representation of the algebra.
* `FurtherNotions.HallCentre.center_eq_bot`: the centre consists of the scalars.
-/

noncomputable section

namespace FurtherNotions.HallCentre

open EllipticHall EllipticHall.DiagonalAlgebra

variable {K : Type*} [Field K] (s : Kˣ)

/-- A family with the bracket of all pairs gives a representation of the algebra. -/
theorem exists_algHom_of_bracket {B : Type*} [Ring B] [Algebra K B]
    (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) (P : ℤ × ℤ → B)
    (hP : ∀ x y, P x * P y - P y * P x = qDiff s (det x y) • P (x + y)) :
    ∃ ψ : DiagonalAlgebra s →ₐ[K] B, ∀ x : Index, ψ (wVec s x) = P x := by
  have hc : ∀ {x : ℤ × ℤ}, x ≠ 0 → qDiff s (-(deg x : ℤ)) ≠ 0 := fun hx =>
    qDiff_ne_zero s hs (by have := deg_pos hx; omega)
  let F : FreeAlgebra K Index →ₐ[K] B :=
    FreeAlgebra.lift K fun x => (qDiff s (-(deg (x : ℤ × ℤ) : ℤ)))⁻¹ • P x
  have hF : ∀ x : Index, F (gen x) = (qDiff s (-(deg (x : ℤ × ℤ) : ℤ)))⁻¹ • P x :=
    fun x => FreeAlgebra.lift_ι_apply _ _
  let ψ : DiagonalAlgebra s →ₐ[K] B := RingQuot.liftAlgHom K ⟨F, fun {a b} hab => by
    induction hab using IsHallRelation.elim with
    | collinear x y h =>
      simp only [map_mul, hF, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      rw [smul_comm, sub_eq_zero.1 ((hP x y).trans (by rw [h, qDiff_zero, zero_smul]))]
    | triangle x y z hx h hz =>
      simp only [map_sub, map_mul, map_smul, diagonalTerm, hF, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_smul]
      rw [mul_comm (qDiff s (-(deg (x : ℤ × ℤ) : ℤ)))⁻¹, ← smul_sub, ← neg_sub (P x * P y), hP,
        smul_neg, ← neg_smul, smul_smul, hz]
      congr 1
      have h3 := hc (hz ▸ z.2 : (x : ℤ × ℤ) + y ≠ 0)
      have h1 := hc x.2
      have h2 := hc y.2
      field_simp
      linear_combination -triangle_coeff s hx h⟩
  refine ⟨ψ, fun x => ?_⟩
  rw [wVec, dif_neg x.2, map_smul, show ψ (u s ⟨x, x.2⟩) = F (gen x) from
    RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _, hF, smul_smul, mul_inv_cancel₀ (hc x.2), one_smul]

/-! ### Products of few generators -/

/-- The combinations of products of less than `n` generators. -/
def short (n : ℕ) : Submodule K (DiagonalAlgebra s) :=
  Submodule.span K {e | ∃ l : List Index, l.length < n ∧ e = (l.map fun x : Index => wVec s x).prod}

/-- The bound may grow. -/
theorem short_mono {m n : ℕ} (h : m ≤ n) : short s m ≤ short s n :=
  Submodule.span_mono fun _ ⟨l, hl, e⟩ => ⟨l, hl.trans_le h, e⟩

/-- One more generator raises the bound by one. -/
theorem wVec_mul_mem {n : ℕ} (x : ℤ × ℤ) {a : DiagonalAlgebra s} (ha : a ∈ short s n) :
    wVec s x * a ∈ short s (n + 1) := by
  by_cases hx : x = 0
  · simp [wVec, hx]
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l, hl, rfl⟩ := ha
    exact Submodule.subset_span ⟨⟨x, hx⟩ :: l, by simpa using hl, by simp⟩
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha

/-- Every element is a combination of products of bounded length. -/
theorem exists_mem_short (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) (f : DiagonalAlgebra s) :
    ∃ n, f ∈ short s n := by
  let π : FreeAlgebra K Index →ₐ[K] DiagonalAlgebra s :=
    RingQuot.mkAlgHom K (IsHallRelation (diagonalTerm s))
  obtain ⟨a, rfl⟩ : ∃ a, π a = f := RingQuot.mkAlgHom_surjective K _ f
  induction a using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact ⟨1, Submodule.smul_mem _ c (Submodule.subset_span ⟨[], by simp, by simp⟩)⟩
  | grade1 x =>
    have hc : qDiff s (-(deg (x : ℤ × ℤ) : ℤ)) ≠ 0 :=
      qDiff_ne_zero s hs (by have := deg_pos x.2; omega)
    have e : π (FreeAlgebra.ι K x) = (qDiff s (-(deg (x : ℤ × ℤ) : ℤ)))⁻¹ • wVec s x := by
      rw [wVec, dif_neg x.2, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rfl
    rw [e]
    exact ⟨2, Submodule.smul_mem _ _ (Submodule.subset_span ⟨[x], by simp, by simp⟩)⟩
  | mul a b ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    rw [map_mul]
    have h := Submodule.mul_mem_mul hm hn
    rw [short, short, Submodule.span_mul_span] at h
    refine ⟨m + n, Submodule.span_le.2 ?_ h⟩
    rintro _ ⟨_, ⟨l, hl, rfl⟩, _, ⟨l', hl', rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨l ++ l', by simp; omega, by simp⟩
  | add a b ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    rw [map_add]
    exact ⟨max m n, add_mem (short_mono s (le_max_left m n) hm)
      (short_mono s (le_max_right m n) hn)⟩

/-! ### The tensor product with the quantum torus -/

/-- Multiplication from the left by `w_x ⊗ 1 + 1 ⊗ X^x`. -/
def leftMul (x : ℤ × ℤ) : Module.End K (ℤ × ℤ →₀ DiagonalAlgebra s) :=
  Finsupp.lsum K fun p => (Finsupp.lsingle p).comp (LinearMap.mulLeft K (wVec s x)) +
    ((s ^ det x p : Kˣ) : K) • Finsupp.lsingle (x + p)

/-- Multiplication from the right by `w_y ⊗ 1 + 1 ⊗ X^y`. -/
def rightMul (y : ℤ × ℤ) : Module.End K (ℤ × ℤ →₀ DiagonalAlgebra s) :=
  Finsupp.lsum K fun p => (Finsupp.lsingle p).comp (LinearMap.mulRight K (wVec s y)) +
    ((s ^ det p y : Kˣ) : K) • Finsupp.lsingle (y + p)

/-- The sum of the products of `w_p` with the coefficient at `p`. -/
def collect : (ℤ × ℤ →₀ DiagonalAlgebra s) →ₗ[K] DiagonalAlgebra s :=
  Finsupp.lsum K fun p => LinearMap.mulLeft K (wVec s p)

/-- The left multiplication of `a ⊗ X^p`. -/
theorem leftMul_single (x p : ℤ × ℤ) (a : DiagonalAlgebra s) :
    leftMul s x (Finsupp.single p a) = Finsupp.single p (wVec s x * a) +
      ((s ^ det x p : Kˣ) : K) • Finsupp.single (x + p) a := by
  simp [leftMul]

/-- The right multiplication of `a ⊗ X^p`. -/
theorem rightMul_single (y p : ℤ × ℤ) (a : DiagonalAlgebra s) :
    rightMul s y (Finsupp.single p a) = Finsupp.single p (a * wVec s y) +
      ((s ^ det p y : Kˣ) : K) • Finsupp.single (y + p) a := by
  simp [rightMul]

/-- The value of `collect` on `a ⊗ X^p`. -/
theorem collect_single (p : ℤ × ℤ) (a : DiagonalAlgebra s) :
    collect s (Finsupp.single p a) = wVec s p * a := by
  simp [collect]

/-- The coefficients of a left multiple. -/
theorem leftMul_apply (x q : ℤ × ℤ) (h : ℤ × ℤ →₀ DiagonalAlgebra s) :
    leftMul s x h q = wVec s x * h q + ((s ^ det x q : Kˣ) : K) • h (q - x) := by
  induction h using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Finsupp.add_apply, hf, hg]; rw [mul_add]; module
  | single p a =>
    rw [leftMul_single, Finsupp.add_apply, Finsupp.smul_apply]
    congr 1
    · simp only [Finsupp.single_apply]
      split_ifs <;> simp
    · by_cases h : x + p = q
      · subst h
        simp [det_add_right, show det x x = 0 by simp [det, mul_comm]]
      · rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne
          (fun e => h (by rw [← e, add_sub_cancel])), smul_zero, smul_zero]

/-- The coefficients of a right multiple. -/
theorem rightMul_apply (y q : ℤ × ℤ) (h : ℤ × ℤ →₀ DiagonalAlgebra s) :
    rightMul s y h q = h q * wVec s y + ((s ^ det q y : Kˣ) : K) • h (q - y) := by
  induction h using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Finsupp.add_apply, hf, hg]; rw [add_mul]; module
  | single p a =>
    rw [rightMul_single, Finsupp.add_apply, Finsupp.smul_apply]
    congr 1
    · simp only [Finsupp.single_apply]
      split_ifs <;> simp
    · by_cases h : y + p = q
      · subst h
        simp [det_add_left, show det y y = 0 by simp [det, mul_comm]]
      · rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne
          (fun e => h (by rw [← e, add_sub_cancel])), smul_zero, smul_zero]

/-- The left multiplications have the bracket of the generators. -/
theorem leftMul_bracket (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) (x y : ℤ × ℤ) :
    leftMul s x * leftMul s y - leftMul s y * leftMul s x =
      qDiff s (det x y) • leftMul s (x + y) := by
  refine Finsupp.lhom_ext fun p a => ?_
  have h : wVec s x * (wVec s y * a) =
      wVec s y * (wVec s x * a) + qDiff s (det x y) • (wVec s (x + y) * a) := by
    rw [← smul_mul_assoc, ← show _ = _ from w_mul_w_sub s hs x y]
    noncomm_ring
  have hd : det y x = -det x y := by simp only [det]; ring
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, leftMul_single,
    map_add, map_smul, det_add_right, det_add_left, h, hd, zpow_add, Units.val_mul,
    Finsupp.single_add, ← Finsupp.smul_single, add_left_comm y x, add_assoc x y, qDiff]
  module

/-- Left and right multiplications commute. -/
theorem leftMul_mul_rightMul (x y : ℤ × ℤ) :
    leftMul s x * rightMul s y = rightMul s y * leftMul s x := by
  refine Finsupp.lhom_ext fun p a => ?_
  simp only [Module.End.mul_apply, leftMul_single, rightMul_single, map_add, map_smul,
    det_add_right, det_add_left, zpow_add, Units.val_mul, mul_assoc, add_left_comm y x]
  module

/-- A linear map sends functions with short values to a submodule if it does so for one place. -/
theorem map_mem_of_apply_mem {M : Type*} [AddCommGroup M] [Module K M] {n : ℕ}
    (T : (ℤ × ℤ →₀ DiagonalAlgebra s) →ₗ[K] M) (N : Submodule K M)
    (hT : ∀ p, ∀ a ∈ short s n, T (Finsupp.single p a) ∈ N)
    {h : ℤ × ℤ →₀ DiagonalAlgebra s} (hh : ∀ p, h p ∈ short s n) : T h ∈ N := by
  rw [← Finsupp.sum_single h, map_finsuppSum]
  exact Submodule.sum_mem _ fun p _ => hT p _ (hh p)

/-- A left multiplication raises the length of the coefficients by one. -/
theorem leftMul_apply_mem {n : ℕ} (x q : ℤ × ℤ) {h : ℤ × ℤ →₀ DiagonalAlgebra s}
    (hh : ∀ p, h p ∈ short s n) : leftMul s x h q ∈ short s (n + 1) := by
  rw [leftMul_apply]
  exact add_mem (wVec_mul_mem s x (hh q))
    (Submodule.smul_mem _ _ (short_mono s n.le_succ (hh _)))

/-- Up to shorter products `collect` commutes with left multiplications. -/
theorem collect_leftMul_mem (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) {n : ℕ} (x : ℤ × ℤ)
    {h : ℤ × ℤ →₀ DiagonalAlgebra s} (hh : ∀ p, h p ∈ short s n) :
    collect s (leftMul s x h) - wVec s x * collect s h ∈ short s (n + 1) := by
  refine map_mem_of_apply_mem s ((collect s).comp (leftMul s x) -
    (LinearMap.mulLeft K (wVec s x)).comp (collect s)) _ (fun p a ha => ?_) hh
  have e : wVec s p * (wVec s x * a) - wVec s x * (wVec s p * a) =
      qDiff s (det p x) • (wVec s (p + x) * a) := by
    rw [← smul_mul_assoc, ← show _ = _ from w_mul_w_sub s hs p x]
    noncomm_ring
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, leftMul_single, map_add, map_smul,
    collect_single, LinearMap.mulLeft_apply]
  rw [add_sub_right_comm, e]
  exact add_mem (Submodule.smul_mem _ _ (wVec_mul_mem s _ ha))
    (Submodule.smul_mem _ _ (wVec_mul_mem s _ ha))

/-! ### Central elements -/

variable {s} {ρ : DiagonalAlgebra s →ₐ[K] Module.End K (ℤ × ℤ →₀ DiagonalAlgebra s)}
  (hρ : ∀ x : Index, ρ (wVec s x) = leftMul s x)

include hρ in
/-- The image of a product `m` of `k` generators is `m ⊗ 1` and a remainder with shorter
coefficients, on which `collect` has the value `k m` up to shorter products. -/
theorem exists_remainder (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) (l : List Index) :
    ∃ h : ℤ × ℤ →₀ DiagonalAlgebra s,
      ρ (l.map fun x : Index => wVec s x).prod (Finsupp.single 0 1) =
        Finsupp.single 0 (l.map fun x : Index => wVec s x).prod + h ∧
      (∀ p, h p ∈ short s l.length) ∧
      collect s h - (l.length : K) • (l.map fun x : Index => wVec s x).prod ∈
        short s l.length := by
  induction l with
  | nil => exact ⟨0, by simp, by simp, by simp⟩
  | cons x l ih =>
    obtain ⟨h, he, hh, hc⟩ := ih
    set m := (l.map fun x : Index => wVec s x).prod with hm
    have hml : m ∈ short s (l.length + 1) := Submodule.subset_span ⟨l, by simp, rfl⟩
    refine ⟨Finsupp.single (x : ℤ × ℤ) m + leftMul s x h, ?_, fun p => ?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, ← hm, map_mul, hρ, Module.End.mul_apply, he, map_add,
        leftMul_single]
      simp [det, add_assoc]
    · rw [Finsupp.add_apply, List.length_cons]
      refine add_mem ?_ (leftMul_apply_mem s x p hh)
      rw [Finsupp.single_apply]
      split_ifs
      exacts [hml, zero_mem _]
    · rw [List.map_cons, List.prod_cons, ← hm, map_add, collect_single, List.length_cons]
      convert add_mem (collect_leftMul_mem s hs x hh) (wVec_mul_mem s x hc) using 1
      rw [mul_sub, mul_smul_comm]
      push_cast
      module

include hρ in
/-- On the image of a combination `f` of products of at most `k` generators `collect` has the value
`k f` up to shorter products. -/
theorem collect_sub_smul_mem (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) {k : ℕ} {f : DiagonalAlgebra s}
    (hf : f ∈ short s (k + 1)) :
    collect s (ρ f (Finsupp.single 0 1)) - (k : K) • f ∈ short s k := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨l, hl, rfl⟩ := hf
    obtain ⟨h, he, -, hc⟩ := exists_remainder hρ hs l
    rw [he, map_add, collect_single, wVec, dif_pos rfl, zero_mul, zero_add]
    obtain hk | hk := (Nat.lt_succ_iff.1 hl).eq_or_lt
    · rwa [hk] at hc
    · convert add_mem (short_mono s hk.le hc) (Submodule.smul_mem (short s k)
        ((l.length : K) - k) (Submodule.subset_span ⟨l, hk, rfl⟩)) using 1
      module
  | zero => simp
  | add f g _ _ hf hg =>
    convert add_mem hf hg using 1
    simp only [map_add, LinearMap.add_apply]
    module
  | smul c f _ hf =>
    convert Submodule.smul_mem _ c hf using 1
    simp only [map_smul, LinearMap.smul_apply]
    module

include hρ in
/-- The image of every element commutes with the right multiplications. -/
theorem commute_rightMul (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) (f : DiagonalAlgebra s) (y : ℤ × ℤ) :
    Commute (ρ f) (rightMul s y) := by
  obtain ⟨n, hf⟩ := exists_mem_short s hs f
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨l, -, rfl⟩ := hf
    rw [map_list_prod, List.map_map]
    refine Commute.list_prod_left _ _ fun T hT => ?_
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hT
    rw [Function.comp_apply, hρ]
    exact leftMul_mul_rightMul s x y
  | zero => rw [map_zero]; exact Commute.zero_left _
  | add f g _ _ hf hg => rw [map_add]; exact hf.add_left hg
  | smul c f _ hf => rw [map_smul]; exact hf.smul_left c

/-- A non-zero vector has a translate outside any finite set by a vector on another line. -/
theorem exists_translate (S : Finset (ℤ × ℤ)) {a : ℤ × ℤ} (ha : a ≠ 0) :
    ∃ y, det y a ≠ 0 ∧ y + a ∉ S := by
  have hb : det (-a.2, a.1) a ≠ 0 := fun h => ha <| by
    have h' : a.1 * a.1 + a.2 * a.2 = 0 := by simp only [det] at h; linarith
    obtain ⟨h1, h2⟩ :=
      (add_eq_zero_iff_of_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).1 h'
    exact Prod.ext (mul_self_eq_zero.1 h1) (mul_self_eq_zero.1 h2)
  have hinj : Function.Injective fun n : ℕ => ((n : ℤ) + 1) • ((-a.2, a.1) : ℤ × ℤ) + a := by
    intro m n h
    have h1 := congrArg (fun y => det y a) (add_right_cancel h)
    simp only [det_smul_left] at h1
    exact_mod_cast add_right_cancel (mul_right_cancel₀ hb h1)
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (S.preimage _ hinj.injOn)
  refine ⟨_, ?_, fun h => hn (Finset.mem_preimage.2 h)⟩
  rw [det_smul_left]
  exact mul_ne_zero (by omega) hb

include hρ in
/-- The image of a central element has no coefficient away from the origin. -/
theorem apply_eq_zero_of_central (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) {f : DiagonalAlgebra s}
    (hf : ∀ g, g * f = f * g) {a : ℤ × ℤ} (ha : a ≠ 0) : ρ f (Finsupp.single 0 1) a = 0 := by
  set h := ρ f (Finsupp.single 0 1) with hh
  obtain ⟨y, hy, hS⟩ := exists_translate h.support ha
  have key : leftMul s y h = rightMul s y h := by
    have h1 := hρ ⟨y, fun e => hy (by simp [e, det])⟩
    have h2 : leftMul s y (Finsupp.single 0 1) = rightMul s y (Finsupp.single 0 1) := by
      rw [leftMul_single, rightMul_single]
      simp [det]
    rw [hh, ← Module.End.mul_apply, ← Module.End.mul_apply, ← h1, ← map_mul, hf, map_mul,
      ← (commute_rightMul hρ hs f y).eq, Module.End.mul_apply, Module.End.mul_apply, h1, h2]
  have h3 := DFunLike.congr_fun key (y + a)
  rw [leftMul_apply, rightMul_apply, Finsupp.notMem_support_iff.1 hS, mul_zero, zero_mul, zero_add,
    zero_add, add_sub_cancel_left, ← sub_eq_zero, ← sub_smul] at h3
  refine (smul_eq_zero.1 h3).resolve_left ?_
  have e : det (y + a) y = -det y (y + a) := by simp only [det]; ring
  have e' : det y (y + a) = det y a := by simp only [det, Prod.fst_add, Prod.snd_add]; ring
  rw [e, e']
  exact qDiff_ne_zero s hs hy

/-- **In characteristic zero, for `s` of infinite order, the centre consists of the scalars.** -/
theorem center_eq_bot [CharZero K] (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) :
    Subalgebra.center K (DiagonalAlgebra s) = ⊥ := by
  obtain ⟨ρ, hρ⟩ := exists_algHom_of_bracket s hs (leftMul s) (leftMul_bracket s hs)
  refine bot_unique fun f hf => ?_
  have h0 : collect s (ρ f (Finsupp.single 0 1)) = 0 := by
    rw [← Finsupp.sum_single (ρ f (Finsupp.single 0 1)), map_finsuppSum]
    refine Finset.sum_eq_zero fun p _ => (collect_single s p _).trans ?_
    by_cases hp : p = 0
    · rw [wVec, dif_pos hp, zero_mul]
    · rw [apply_eq_zero_of_central hρ hs (Subalgebra.mem_center_iff.1 hf) hp, mul_zero]
  obtain ⟨n, hn⟩ := exists_mem_short s hs f
  have h1 : f ∈ short s 1 := by
    induction n with
    | zero => exact short_mono s zero_le_one hn
    | succ k ih =>
      obtain rfl | hk := k.eq_zero_or_pos
      · exact hn
      · have h2 := collect_sub_smul_mem hρ hs hn
        rw [h0, zero_sub, neg_mem_iff] at h2
        exact ih ((Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hk.ne')).1 h2)
  have h2 : short s 1 ≤ Subalgebra.toSubmodule ⊥ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, hl, rfl⟩
    rw [List.length_eq_zero_iff.1 (Nat.lt_one_iff.1 hl)]
    exact one_mem (⊥ : Subalgebra K (DiagonalAlgebra s))
  exact h2 h1

end FurtherNotions.HallCentre

end
