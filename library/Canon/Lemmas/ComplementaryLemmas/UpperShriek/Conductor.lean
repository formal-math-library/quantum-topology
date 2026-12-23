import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.ZariskisMainTheorem

/-!
# Conductors of quasi-finite algebras

For an algebra `B` over `A` that is quasi-finite and of finite type, Zariski's main theorem gives a
finite subalgebra `A'` of `B` and an ideal `J` of `A'` such that `Spec B` is the open part of
`Spec A'` away from the zeros of `J`. We call such a `J`, viewed as an `A`-submodule of `B`, a
conductor (`IsConductor`). Any two conductors have powers inside each other
(`IsConductor.exists_pow_le`), so the submodules that contain a conductor form one linear topology
on `B`, which is used to construct the exceptional inverse image.
-/

namespace ComplementaryLemmas.UpperShriek

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]

variable (A B) in
/-- A conductor of the `A`-algebra `B`: a finitely generated `A`-submodule `J`, closed under
multiplication, that generates the unit ideal of `B` and such that every element of `B` multiplies
some power of `J` into `J`. -/
structure IsConductor (J : Submodule A B) : Prop where
  fg : J.FG
  mul_le : J * J ≤ J
  span_eq_top : Ideal.span (J : Set B) = ⊤
  exists_mul_mem (b : B) : ∃ n : ℕ, ∀ x ∈ J ^ (n + 1), b * x ∈ J

/-- The powers of a multiplicatively closed submodule decrease. -/
theorem pow_le_pow {J : Submodule A B} (hJ : J * J ≤ J) {m n : ℕ} (h : n ≤ m) :
    J ^ (m + 1) ≤ J ^ (n + 1) := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    refine le_trans ?_ ih
    calc J ^ (m + 1 + 1) = J ^ m * (J * J) := by ring
      _ ≤ J ^ m * J := mul_le_mul' le_rfl hJ
      _ = J ^ (m + 1) := (pow_succ _ _).symm

/-- Every power of a multiplicatively closed submodule lies in it. -/
theorem pow_le_self {J : Submodule A B} (hJ : J * J ≤ J) (n : ℕ) : J ^ (n + 1) ≤ J :=
  (pow_le_pow hJ n.zero_le).trans_eq (by rw [zero_add, pow_one])

namespace IsConductor

variable {J J₁ J₂ : Submodule A B}

/-- A finitely generated submodule multiplies some power of a conductor into the conductor. -/
theorem exists_mul_pow_le (hJ : IsConductor A B J) {K : Submodule A B} (hK : K.FG) :
    ∃ n : ℕ, K * J ^ (n + 1) ≤ J := by
  induction K, hK using Submodule.fg_induction with
  | singleton b =>
    obtain ⟨n, hn⟩ := hJ.exists_mul_mem b
    refine ⟨n, Submodule.mul_le.2 fun x hx y hy => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [smul_mul_assoc]
    exact J.smul_mem a (hn y hy)
  | sup K₁ K₂ _ _ h₁ h₂ =>
    obtain ⟨n₁, h₁⟩ := h₁
    obtain ⟨n₂, h₂⟩ := h₂
    refine ⟨max n₁ n₂, ?_⟩
    rw [Submodule.sup_mul]
    exact sup_le
      ((mul_le_mul' le_rfl (pow_le_pow hJ.mul_le (le_max_left _ _))).trans h₁)
      ((mul_le_mul' le_rfl (pow_le_pow hJ.mul_le (le_max_right _ _))).trans h₂)

/-- The powers of a conductor generate the unit ideal. -/
theorem span_pow_eq_top (hJ : IsConductor A B J) (n : ℕ) :
    Ideal.span ((J ^ n : Submodule A B) : Set B) = ⊤ := by
  induction n with
  | zero =>
    rw [pow_zero, Ideal.eq_top_iff_one]
    exact Ideal.subset_span (Submodule.one_le.1 le_rfl)
  | succ n ih =>
    rw [Ideal.eq_top_iff_one]
    have h : (1 : B) ∈ Ideal.span ((J ^ n : Submodule A B) : Set B) * Ideal.span (J : Set B) := by
      rw [ih, hJ.span_eq_top, Ideal.top_mul]; exact Submodule.mem_top
    rw [Ideal.span_mul_span'] at h
    refine Ideal.span_mono ?_ h
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [pow_succ]
    exact Submodule.mul_mem_mul hx hy

/-- Two conductors: some power of the one lies in the other. -/
theorem exists_pow_le (h₁ : IsConductor A B J₁) (h₂ : IsConductor A B J₂) :
    ∃ n : ℕ, J₂ ^ (n + 1) ≤ J₁ := by
  obtain ⟨n, hn⟩ := h₁.exists_mul_pow_le h₂.fg
  have h1 : (1 : B) ∈ Ideal.span ((J₁ ^ (n + 1) : Submodule A B) : Set B) := by
    rw [h₁.span_pow_eq_top]; exact Submodule.mem_top
  obtain ⟨c, t, ht, -, h1⟩ := Submodule.mem_span_iff_exists_finset_subset.1 h1
  obtain ⟨m, hm⟩ := h₂.exists_mul_pow_le (K := Submodule.span A (c '' (t : Set B)))
    (Submodule.fg_span (t.finite_toSet.image c))
  refine ⟨m, fun x hx => ?_⟩
  have hx' : x = ∑ a ∈ t, (c a * x) * a := by
    conv_lhs => rw [← mul_one x, ← h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [smul_eq_mul]; ring
  rw [hx']
  refine Submodule.sum_mem _ fun a ha => hn (Submodule.mul_mem_mul (hm (Submodule.mul_mem_mul
    (Submodule.subset_span ⟨a, ha, rfl⟩) hx)) (ht ha))

/-- A multiplicatively closed, finitely generated submodule between a power of a conductor and the
conductor is a conductor. -/
theorem of_pow_le (hJ : IsConductor A B J) {K : Submodule A B} (hK : K.FG) (hKK : K * K ≤ K)
    {n : ℕ} (h : J ^ (n + 1) ≤ K) (h' : K ≤ J) : IsConductor A B K where
  fg := hK
  mul_le := hKK
  span_eq_top := by
    rw [eq_top_iff, ← hJ.span_pow_eq_top (n + 1)]
    exact Ideal.span_mono h
  exists_mul_mem b := by
    obtain ⟨m, hm⟩ := hJ.exists_mul_mem b
    refine ⟨m + n + 1, fun x hx => h ?_⟩
    have hx' : x ∈ J ^ (m + 1) * J ^ (n + 1) := by
      rw [← pow_add]
      have := pow_le_pow_left' h' (m + n + 1 + 1) hx
      rwa [show m + 1 + (n + 1) = m + n + 1 + 1 by ring]
    have key : ∀ y ∈ J ^ (m + 1) * J ^ (n + 1), b * y ∈ J * J ^ (n + 1) := fun y hy => by
      induction hy using Submodule.mul_induction_on' with
      | mem_mul_mem u hu v hv => rw [← mul_assoc]; exact Submodule.mul_mem_mul (hm u hu) hv
      | add u _ v _ hu hv => rw [mul_add]; exact add_mem hu hv
    have := key x hx'
    rw [← pow_succ'] at this
    exact pow_le_pow hJ.mul_le n.le_succ this

/-- The powers of a conductor are conductors. -/
theorem pow (hJ : IsConductor A B J) (n : ℕ) : IsConductor A B (J ^ (n + 1)) :=
  hJ.of_pow_le (hJ.fg.pow _) (by
    rw [← pow_add, show n + 1 + (n + 1) = (2 * n + 1) + 1 by ring]
    exact pow_le_pow hJ.mul_le (by lia)) le_rfl (pow_le_self hJ.mul_le n)

/-- Two conductors contain a common one. -/
theorem exists_le_inf (h₁ : IsConductor A B J₁) (h₂ : IsConductor A B J₂) :
    ∃ J, IsConductor A B J ∧ J ≤ J₁ ∧ J ≤ J₂ := by
  obtain ⟨n, hn⟩ := h₁.exists_pow_le h₂
  exact ⟨_, h₂.pow n, hn, pow_le_self h₂.mul_le n⟩

end IsConductor

/-- A finite algebra is a conductor of itself. -/
theorem isConductor_top [Module.Finite A B] : IsConductor A B ⊤ where
  fg := Module.Finite.fg_top
  mul_le := le_top
  span_eq_top := by rw [Submodule.top_coe, Ideal.span_univ]
  exists_mul_mem _ := ⟨0, fun _ _ => Submodule.mem_top⟩

/-- A finite algebra has no other conductor than itself. -/
theorem IsConductor.eq_top [Module.Finite A B] {J : Submodule A B} (hJ : IsConductor A B J) :
    J = ⊤ := by
  obtain ⟨n, hn⟩ := hJ.exists_pow_le isConductor_top
  rw [eq_top_iff]
  refine le_trans ?_ hn
  clear hn
  induction n with
  | zero => rw [zero_add, pow_one]
  | succ n ih =>
    intro x hx
    rw [pow_succ, ← mul_one x]
    exact Submodule.mul_mem_mul (ih hx) Submodule.mem_top

end ComplementaryLemmas.UpperShriek
