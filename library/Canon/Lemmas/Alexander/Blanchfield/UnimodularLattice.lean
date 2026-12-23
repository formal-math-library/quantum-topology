/-
Unimodular lattices stable under an endomorphism adjoint to its complement.
-/
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Algebra.Module.PID

/-!
# Trotter's unimodular lattice

Let `b` be a skew rational form on an abelian group `A` and `w` an endomorphism whose adjoint is
`1 - w`, with `ν = w (1 - w)` bijective.  Let `L₀` be a finitely generated subgroup stable under
`w`, absorbing every element after a power of `ν`, on which every integer functional is a
pairing and which separates `A`; suppose that pairings become integral after high powers of
`ν`.  Then there is such a subgroup on which `b` is integral and unimodular.  The dual lattice
`D` of an integral one `L` has `D / L` killed by a power of `ν`, and its `w`-primary part is
isotropic, as the adjoint of `w` is `1 - w`; so adding it gives the lattice.
-/

namespace Alexander.Blanchfield

variable {A : Type*} [AddCommGroup A]

/-- An element carried into a stable subgroup stays there under the polynomials in the
endomorphism. -/
theorem aeval_mem {L : Submodule ℤ A} {w : Module.End ℤ A} (hL : ∀ x ∈ L, w x ∈ L)
    (p : Polynomial ℤ) : ∀ x ∈ L, Polynomial.aeval w p x ∈ L := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro x hx
    rw [map_add, LinearMap.add_apply]
    exact L.add_mem (hp x hx) (hq x hx)
  | monomial n a =>
    intro x hx
    have hn : ∀ y ∈ L, (w ^ n) y ∈ L := by
      induction n with
      | zero => simp
      | succ n ih =>
        intro y hy
        rw [pow_succ, Module.End.mul_apply]
        exact ih _ (hL _ hy)
    rw [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
    exact L.smul_mem _ (hn x hx)

variable (b : A →ₗ[ℤ] A →ₗ[ℤ] ℚ) (w : Module.End ℤ A)

/-- Moving a polynomial in `w` to the other side of the form. -/
theorem form_aeval (hadj : ∀ x y, b (w x) y = b x (y - w y)) (p : Polynomial ℤ) (x y : A) :
    b (Polynomial.aeval w p x) y = b x (Polynomial.aeval (1 - w) p y) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Module.End.mul_apply,
      Module.End.mul_apply, Module.algebraMap_end_apply, Module.algebraMap_end_apply,
      map_smul, LinearMap.smul_apply, map_smul]
    congr 1
    induction n generalizing x y with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, hadj, ih, pow_succ, Module.End.mul_apply]
      rfl

/-- A finitely generated integral lattice that is stable, absorbing, separating and representing
extends to a unimodular one. -/
theorem exists_unimodular_of_integral (hskew : ∀ x y, b y x = -b x y)
    (hadj : ∀ x y, b (w x) y = b x (y - w y))
    {c : ℤ} (hc : c ≠ 0) {q : Polynomial ℤ}
    (hq : ∀ x : A, c • x = w (Polynomial.aeval w q x))
    {L : Submodule ℤ A} (hfg : L.FG) (hL : ∀ x ∈ L, w x ∈ L)
    (hgen : ∀ a : A, ∃ N : ℕ, ((w * (1 - w)) ^ N) a ∈ L)
    (hsep : ∀ y : A, (∀ x ∈ L, b x y = 0) → y = 0)
    (hint : ∀ x ∈ L, ∀ y ∈ L, ∃ n : ℤ, b x y = n)
    (hrep : ∀ φ : L →ₗ[ℤ] ℤ, ∃ y : A, ∀ x : L, b x y = φ x) :
    ∃ L' : Submodule ℤ A, L'.FG ∧ (∀ x ∈ L', w x ∈ L') ∧ L ≤ L' ∧
      (∀ x ∈ L', ∀ y ∈ L', ∃ n : ℤ, b x y = n) ∧
      ∀ φ : L' →ₗ[ℤ] ℤ, ∃ y ∈ L', ∀ x : L', b x y = φ x := by
  classical
  -- the subgroup of elements with integral pairings
  let D : Submodule ℤ A :=
    { carrier := {y | ∀ x ∈ L, ∃ n : ℤ, b x y = n}
      zero_mem' := fun x _ => ⟨0, by simp⟩
      add_mem' := fun {y z} hy hz x hx => by
        obtain ⟨m, hm⟩ := hy x hx
        obtain ⟨n, hn⟩ := hz x hx
        exact ⟨m + n, by rw [map_add, hm, hn, Int.cast_add]⟩
      smul_mem' := fun k y hy x hx => by
        obtain ⟨m, hm⟩ := hy x hx
        exact ⟨k * m, by rw [map_zsmul, hm, zsmul_eq_mul, Int.cast_mul]⟩ }
  have hLD : L ≤ D := fun y hy x hx => hint x hx y hy
  have hwD : ∀ y ∈ D, w y ∈ D := by
    intro y hy x hx
    obtain ⟨n, hn⟩ := hy (x - w x) (L.sub_mem hx (hL x hx))
    refine ⟨n, ?_⟩
    rw [← hn, map_sub, LinearMap.sub_apply, hadj, map_sub, sub_sub_cancel]
  have htf : ∀ (n : ℤ) (x : A), n ≠ 0 → n • x = 0 → x = 0 := by
    intro n x hn hx
    refine hsep x fun y _ => ?_
    have := congrArg (b y) hx
    rw [map_zsmul, map_zero, zsmul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast hn)
  have : Module.Finite ℤ L := Module.Finite.iff_fg.2 hfg
  have : Module.IsTorsionFree ℤ A :=
    Module.isTorsionFree_int_iff_isAddTorsionFree.2 ⟨fun n hn x y hxy => by
      have h' : (n : ℤ) • (x - y) = 0 := by
        rw [natCast_zsmul, nsmul_sub, sub_eq_zero]
        exact hxy
      exact sub_eq_zero.1 (htf _ _ (by exact_mod_cast hn) h')⟩
  have : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
  let bas := Module.Free.chooseBasis ℤ L
  choose yy hyy using fun i => hrep (bas.coord i)
  have hyDual : ∀ i, yy i ∈ D := fun i x hx => ⟨bas.coord i ⟨x, hx⟩, hyy i ⟨x, hx⟩⟩
  -- the dual elements generate
  have hD : ∀ y ∈ D, ∃ a : Module.Free.ChooseBasisIndex ℤ L → ℤ, y = ∑ i, a i • yy i := by
    intro y hy
    choose a ha using fun i => hy (bas i : A) (bas i).2
    refine ⟨a, sub_eq_zero.1 (hsep _ fun x hx => ?_)⟩
    have key : ∀ z : L, b z (y - ∑ i, a i • yy i) = 0 := by
      intro z
      have hz : (z : A) = ∑ i, bas.repr z i • (bas i : A) := by
        conv_lhs => rw [← bas.sum_repr z]
        rw [Submodule.coe_sum]
        rfl
      rw [map_sub, map_sum, sub_eq_zero]
      conv_lhs => rw [hz, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, LinearMap.smul_apply, ha, map_zsmul, hyy, Module.Basis.coord_apply,
        zsmul_eq_mul, zsmul_eq_mul, mul_comm]
    exact key ⟨x, hx⟩
  have hDfg : D.FG := by
    refine ⟨Finset.univ.image yy, le_antisymm (Submodule.span_le.2 ?_) fun y hy => ?_⟩
    · intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      exact hyDual i
    · obtain ⟨a, rfl⟩ := hD y hy
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ <|
        Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩))
  -- a power of `ν` carries the dual into the lattice
  choose N hN using fun i => hgen (yy i)
  let M : ℕ := Finset.univ.sup N
  have hνL : ∀ x ∈ L, (w * (1 - w)) x ∈ L := fun x hx => hL _ (L.sub_mem hx (hL x hx))
  have hνpow : ∀ (k : ℕ), ∀ x ∈ L, ((w * (1 - w)) ^ k) x ∈ L := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro x hx
      rw [pow_succ, Module.End.mul_apply]
      exact ih _ (hνL x hx)
  have hM : ∀ y ∈ D, ((w * (1 - w)) ^ M) y ∈ L := by
    intro y hy
    obtain ⟨a, rfl⟩ := hD y hy
    rw [map_sum]
    refine L.sum_mem fun i _ => ?_
    rw [map_zsmul]
    refine L.smul_mem _ ?_
    obtain ⟨k, hk⟩ : ∃ k, M = k + N i :=
      ⟨M - N i, (Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ i))).symm⟩
    rw [hk, pow_add, Module.End.mul_apply]
    exact hνpow k _ (hN i)
  have hcomm : Commute w (1 - w) := (Commute.one_right w).sub_right (Commute.refl w)
  -- the lattice
  let L' : Submodule ℤ A := D ⊓ L.comap (w ^ M)
  have hL'w : ∀ x ∈ L', w x ∈ L' := by
    intro x hx
    refine ⟨hwD x hx.1, ?_⟩
    show (w ^ M) (w x) ∈ L
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]
    exact hL _ hx.2
  have hLL' : L ≤ L' := fun x hx => ⟨hLD hx, by
    have := aeval_mem hL (Polynomial.X ^ M) x hx
    rwa [map_pow, Polynomial.aeval_X] at this⟩
  have hDw : ∀ p : Polynomial ℤ, ∀ x ∈ D, Polynomial.aeval w p x ∈ D := fun p => aeval_mem hwD p
  have hDL : ∀ x ∈ D, ∀ y ∈ L, ∃ n : ℤ, b x y = n := fun x hx y hy => by
    obtain ⟨n, hn⟩ := hx y hy
    exact ⟨-n, by rw [hskew y x, hn, Int.cast_neg]⟩
  obtain ⟨p₁, p₂, hp⟩ : IsCoprime ((Polynomial.X : Polynomial ℤ) ^ M)
      ((1 - Polynomial.X) ^ M) :=
    (IsCoprime.pow (show IsCoprime (Polynomial.X : Polynomial ℤ) (1 - Polynomial.X) from
      ⟨1, 1, by ring⟩))
  have hint' : ∀ x ∈ L', ∀ y ∈ L', ∃ n : ℤ, b x y = n := by
    intro x hx y hy
    have e : x = Polynomial.aeval w (p₁ * Polynomial.X ^ M) x +
        Polynomial.aeval w ((1 - Polynomial.X) ^ M * p₂) x := by
      rw [← LinearMap.add_apply, ← map_add, mul_comm ((1 - Polynomial.X) ^ M), hp, map_one]
      rfl
    have h1 : Polynomial.aeval w (p₁ * Polynomial.X ^ M) x ∈ L := by
      rw [map_mul, Module.End.mul_apply, map_pow, Polynomial.aeval_X]
      exact aeval_mem hL p₁ _ hx.2
    obtain ⟨n₁, hn₁⟩ := hy.1 _ h1
    obtain ⟨n₂, hn₂⟩ := hDL _ (hDw p₂ x hx.1) _ hy.2
    refine ⟨n₁ + n₂, ?_⟩
    rw [e, map_add, LinearMap.add_apply, hn₁, Int.cast_add, ← hn₂, map_mul, Module.End.mul_apply,
      form_aeval b w hadj ((1 - Polynomial.X) ^ M)]
    simp
  refine ⟨L', ?_, hL'w, hLL', hint', fun φ => ?_⟩
  · exact hDfg.of_le inf_le_left
  obtain ⟨y, hy⟩ := hrep (φ ∘ₗ Submodule.inclusion hLL')
  have hyD : y ∈ D := fun x hx => ⟨_, hy ⟨x, hx⟩⟩
  -- a nonzero multiple of every element of the lattice lies in `L`
  have hmul : ∀ x ∈ L', c ^ M • x ∈ L := by
    intro x hx
    have e : ∀ (k : ℕ) (x : A), c ^ k • x = Polynomial.aeval w (q ^ k) ((w ^ k) x) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro x
        have hcw : ∀ (r : Polynomial ℤ) z,
            w (Polynomial.aeval w r z) = Polynomial.aeval w r (w z) := fun r z =>
          LinearMap.congr_fun
            (by simpa using congrArg (Polynomial.aeval w) (mul_comm Polynomial.X r)) z
        rw [pow_succ', mul_smul, hq, ih, ← Module.End.mul_apply (Polynomial.aeval w q), ← map_mul,
          ← pow_succ', hcw, pow_succ' w, Module.End.mul_apply]
    rw [e]
    exact aeval_mem hL _ _ hx.2
  have hval : ∀ x : L', b x y = φ x := by
    intro x
    have h1 := hy ⟨c ^ M • (x : A), hmul x x.2⟩
    rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, LinearMap.comp_apply,
      show Submodule.inclusion hLL' ⟨c ^ M • (x : A), hmul x x.2⟩ = c ^ M • x from rfl,
      map_zsmul, zsmul_eq_mul, Int.cast_mul] at h1
    exact mul_left_cancel₀ (by exact_mod_cast pow_ne_zero M hc) h1
  -- the representing element lies in the lattice
  refine ⟨y, ⟨hyD, ?_⟩, hval⟩
  show (w ^ M) y ∈ L
  have hz : ∀ x ∈ D, ∃ n : ℤ, b x ((w ^ M) y) = n := by
    intro x hx
    have e : Polynomial.aeval w ((1 - Polynomial.X : Polynomial ℤ) ^ M) x ∈ L' := by
      refine ⟨hDw _ x hx, ?_⟩
      show (w ^ M) (Polynomial.aeval w ((1 - Polynomial.X : Polynomial ℤ) ^ M) x) ∈ L
      rw [map_pow, map_sub, map_one, Polynomial.aeval_X, ← Module.End.mul_apply,
        ← hcomm.mul_pow]
      exact hM x hx
    refine ⟨φ ⟨_, e⟩, ?_⟩
    rw [← hval ⟨_, e⟩, form_aeval b w hadj]
    simp
  choose n hn using fun i => hz (yy i) (hyDual i)
  have key : (w ^ M) y = ∑ i, (-n i) • (bas i : A) := by
    refine sub_eq_zero.1 (hsep _ fun x hx => ?_)
    rw [hskew, neg_eq_zero]
    obtain ⟨a, ha⟩ := hD x (hLD hx)
    have h0 : ∀ j, b ((w ^ M) y - ∑ i, (-n i) • (bas i : A)) (yy j) = 0 := by
      intro j
      rw [map_sub, LinearMap.sub_apply, hskew (yy j), hn, map_sum, LinearMap.sum_apply]
      simp [hyy, Finsupp.single_apply]
    rw [ha, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_zsmul, h0, smul_zero]
  rw [key]
  exact L.sum_mem fun i _ => L.smul_mem _ (bas i).2

/-- A stable absorbing lattice with eventually integral pairings, on which every integer
functional is a pairing, gives a stable absorbing unimodular one. -/
theorem exists_unimodular (hskew : ∀ x y, b y x = -b x y)
    (hadj : ∀ x y, b (w x) y = b x (y - w y))
    (hν : Function.Bijective fun x : A => (w * (1 - w)) x)
    {c : ℤ} (hc : c ≠ 0) {q : Polynomial ℤ}
    (hq : ∀ x : A, c • x = w (Polynomial.aeval w q x))
    {L₀ : Submodule ℤ A} (hfg : L₀.FG) (hL : ∀ x ∈ L₀, w x ∈ L₀)
    (hgen : ∀ a : A, ∃ N : ℕ, ((w * (1 - w)) ^ N) a ∈ L₀)
    (hsep : ∀ y : A, (∀ x ∈ L₀, b x y = 0) → y = 0)
    (hev : ∀ x y : A, ∃ N : ℕ, ∀ M, N ≤ M → ∃ n : ℤ, b (((w * (1 - w)) ^ M) x) y = n)
    (hrep : ∀ φ : L₀ →ₗ[ℤ] ℤ, ∃ y : A, ∀ x : L₀, b x y = φ x) :
    ∃ L : Submodule ℤ A, L.FG ∧ (∀ x ∈ L, w x ∈ L) ∧
      (∀ a : A, ∃ N : ℕ, ((w * (1 - w)) ^ N) a ∈ L) ∧
      (∀ y : A, (∀ x ∈ L, b x y = 0) → y = 0) ∧
      (∀ x ∈ L, ∀ y ∈ L, ∃ n : ℤ, b x y = n) ∧
      ∀ φ : L →ₗ[ℤ] ℤ, ∃ y ∈ L, ∀ x : L, b x y = φ x := by
  classical
  obtain ⟨s, hs⟩ := hfg
  choose N hN using hev
  let K : ℕ := (s ×ˢ s).sup fun p => N p.1 p.2
  have hνν : ∀ (k : ℕ) (x y : A),
      b (((w * (1 - w)) ^ k) x) y = b x (((w * (1 - w)) ^ k) y) := by
    have h1 : ∀ x y, b ((w * (1 - w)) x) y = b x ((w * (1 - w)) y) := fun x y => by
      simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub,
        LinearMap.sub_apply, hadj]
      ring
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro x y
      rw [pow_succ', Module.End.mul_apply, h1, ih, ← Module.End.mul_apply, ← pow_succ, pow_succ']
  let L₁ : Submodule ℤ A := L₀.map ((w * (1 - w)) ^ K)
  have hbij : Function.Bijective ⇑((w * (1 - w)) ^ K) := by
    rw [Module.End.coe_pow]
    exact hν.iterate K
  have hw1 : ∀ x ∈ L₁, w x ∈ L₁ := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨w x, hL x hx, ?_⟩
    have hc : Commute ((w * (1 - w)) ^ K) w :=
      (((Commute.refl w).mul_left ((Commute.one_left w).sub_left (Commute.refl w)))).pow_left K
    exact LinearMap.congr_fun hc x
  have hgen1 : ∀ a : A, ∃ n : ℕ, ((w * (1 - w)) ^ n) a ∈ L₁ := fun a => by
    obtain ⟨n, hn⟩ := hgen a
    exact ⟨K + n, by rw [pow_add, Module.End.mul_apply]; exact ⟨_, hn, rfl⟩⟩
  have hsep1 : ∀ y : A, (∀ x ∈ L₁, b x y = 0) → y = 0 := by
    intro y hy
    refine hbij.1 ((hsep _ fun x hx => ?_).trans (map_zero _).symm)
    rw [← hνν]
    exact hy _ ⟨x, hx, rfl⟩
  have hint1 : ∀ x ∈ L₁, ∀ y ∈ L₁, ∃ n : ℤ, b x y = n := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← hνν, ← Module.End.mul_apply, ← pow_add]
    rw [← hs] at hx hy
    induction hx using Submodule.span_induction generalizing y with
    | mem g hg =>
      induction hy using Submodule.span_induction with
      | mem g' hg' =>
        have hle : N g g' ≤ K :=
          Finset.le_sup (f := fun p => N p.1 p.2) (b := (g, g'))
            (Finset.mem_product.2 ⟨Finset.mem_coe.1 hg, Finset.mem_coe.1 hg'⟩)
        exact hN g g' (K + K) (by omega)
      | zero => exact ⟨0, by simp⟩
      | add u v _ _ hu hv =>
        obtain ⟨m, hm⟩ := hu
        obtain ⟨n, hn⟩ := hv
        exact ⟨m + n, by rw [map_add, hm, hn, Int.cast_add]⟩
      | smul k u _ hu =>
        obtain ⟨m, hm⟩ := hu
        exact ⟨k * m, by rw [map_zsmul, hm, zsmul_eq_mul, Int.cast_mul]⟩
    | zero => exact ⟨0, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨m, hm⟩ := hu y hy
      obtain ⟨n, hn⟩ := hv y hy
      exact ⟨m + n, by rw [map_add, map_add, LinearMap.add_apply, hm, hn, Int.cast_add]⟩
    | smul k u _ hu =>
      obtain ⟨m, hm⟩ := hu y hy
      exact ⟨k * m, by rw [map_zsmul, map_zsmul, LinearMap.smul_apply, hm, zsmul_eq_mul,
        Int.cast_mul]⟩
  have hrep1 : ∀ φ : L₁ →ₗ[ℤ] ℤ, ∃ y : A, ∀ x : L₁, b x y = φ x := by
    intro φ
    let g : L₀ →ₗ[ℤ] L₁ := (((w * (1 - w)) ^ K).domRestrict L₀).codRestrict L₁
      fun x => ⟨x, x.2, rfl⟩
    obtain ⟨y, hy⟩ := hrep (φ ∘ₗ g)
    obtain ⟨y', rfl⟩ := hbij.2 y
    refine ⟨y', ?_⟩
    rintro ⟨_, x, hx, rfl⟩
    rw [hνν]
    exact hy ⟨x, hx⟩
  obtain ⟨L, h1, h2, h3, h4, h5⟩ := exists_unimodular_of_integral b w hskew hadj hc hq
    ((Submodule.FG.map _ ⟨s, hs⟩)) hw1 hgen1 hsep1 hint1 hrep1
  exact ⟨L, h1, h2, fun a => (hgen1 a).imp fun n hn => h3 hn,
    fun y hy => hsep1 y fun x hx => hy x (h3 hx), h4, h5⟩

end Alexander.Blanchfield
