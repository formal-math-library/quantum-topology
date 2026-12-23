import Canon.Lemmas.SatakeCategory.TrivialConnectionExtension
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Nakayama

/-!
# Connections on the plane without the origin

A module over the polynomials in two variables has a connection and is finitely generated where one
of the variables is invertible. Then its fibre at the origin has at least the dimension of the other
fibres: the rank lies between them.
-/

noncomputable section

open scoped nonZeroDivisors

universe u

namespace MvPolynomial

section Fibre

variable {σ k : Type*} {N : Type u} [Field k] [AddCommGroup N] [Module (MvPolynomial σ k) N]

private theorem ker_eval_zero : RingHom.ker (eval (0 : σ → k)) = idealOfVars σ k := by
  ext p
  have h := mem_pow_idealOfVars_iff' 1 p
  simp only [pow_one, Nat.lt_one_iff, Finsupp.degree_eq_zero_iff, forall_eq] at h
  rw [h, RingHom.mem_ker, eval_zero, constantCoeff_eq]

/-- Representatives of a basis of a fibre generate the module modulo the ideal of the point. -/
private theorem exists_basis [Module k N] [IsScalarTower k (MvPolynomial σ k) N]
    (I : Ideal (MvPolynomial σ k)) :
    ∃ (ι : Type u) (b : Module.Basis ι k (N ⧸ I • (⊤ : Submodule (MvPolynomial σ k) N)))
      (e : ι → N), (∀ j, Submodule.mkQ _ (e j) = b j) ∧
        I • ⊤ ⊔ Submodule.span (MvPolynomial σ k) (Set.range e) = ⊤ := by
  let b := Module.Basis.ofVectorSpace k (N ⧸ I • (⊤ : Submodule (MvPolynomial σ k) N))
  choose e he using fun j => Submodule.mkQ_surjective _ (b j)
  refine ⟨_, b, e, he, ?_⟩
  rw [← Submodule.map_mkQ_eq_top, Submodule.map_span, ← Set.range_comp, Function.comp_def,
    funext he]
  exact eq_top_iff.2 fun x _ => Submodule.span_le_restrictScalars k _ _ (b.mem_span x)

variable {v : σ → k}

private theorem exists_smul_mem {P : Submodule (MvPolynomial σ k) N}
    (hP : ∀ n, ∃ g : MvPolynomial σ k, eval v g ≠ 0 ∧ g • n ∈ P) {I : Ideal (MvPolynomial σ k)}
    {n : N} (hn : n ∈ I • (⊤ : Submodule (MvPolynomial σ k) N)) :
    ∃ g : MvPolynomial σ k, eval v g ≠ 0 ∧ g • n ∈ I • P := by
  induction hn using Submodule.smul_induction_on' with
  | smul r hr n _ =>
    obtain ⟨g, hg, hn⟩ := hP n
    refine ⟨g, hg, ?_⟩
    rw [smul_comm]
    exact Submodule.smul_mem_smul hr hn
  | add x _ y _ hx hy =>
    obtain ⟨g, hg, hx⟩ := hx
    obtain ⟨h, hh, hy⟩ := hy
    refine ⟨g * h, by simp [hg, hh], ?_⟩
    rw [smul_add, mul_smul, smul_comm, mul_smul]
    exact add_mem (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hy)

variable [CharZero k]

/-- An ideal that vanishes at a point and has all derivatives near the point is zero. -/
private theorem eq_zero_of_mul_mem {I : Ideal (MvPolynomial σ k)} (hI : ∀ f ∈ I, eval v f = 0)
    (h : ∀ i, ∀ f ∈ I, ∃ g, eval v g ≠ 0 ∧ g * pderiv i f ∈ I) {f g : MvPolynomial σ k}
    (hg : eval v g ≠ 0) (hf : g * f ∈ I) : f = 0 := by
  induction hn : f.totalDegree using Nat.strong_induction_on generalizing f g with
  | _ n ih =>
    by_cases h0 : f.totalDegree = 0
    · have h1 := hI _ hf
      rw [totalDegree_eq_zero_iff_eq_C.1 h0, map_mul, eval_C] at h1
      rw [totalDegree_eq_zero_iff_eq_C.1 h0, (mul_eq_zero.1 h1).resolve_left hg, C_0]
    · obtain ⟨i, hi, hi'⟩ := SatakeCategory.exists_pderiv_ne_zero h0
      obtain ⟨q, hq, hq'⟩ := h i _ hf
      refine absurd (ih _ (hn ▸ hi') (g := q * g ^ 2) (by simp [hq, hg]) ?_ rfl) hi
      have h1 := I.sub_mem (I.mul_mem_left g hq') (I.mul_mem_left (q * pderiv i g) hf)
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
      convert h1 using 1
      ring

/-- Where the module is finitely generated, the fibre has at most the dimension of the rank. -/
private theorem le_rank [Module k N] [IsScalarTower k (MvPolynomial σ k) N] {δ : σ → N →+ N}
    (hδ : ∀ i (r : MvPolynomial σ k) m, δ i (r • m) = pderiv i r • m + r • δ i m) {s : Finset N}
    (hs : ∀ n : N, ∃ g : MvPolynomial σ k, eval v g ≠ 0 ∧
      g • n ∈ Submodule.span (MvPolynomial σ k) (s : Set N)) :
    Module.rank k (N ⧸ RingHom.ker (eval v) • (⊤ : Submodule (MvPolynomial σ k) N)) ≤
      Module.rank (MvPolynomial σ k) N := by
  obtain ⟨ι, b, e, he, h0⟩ := exists_basis (N := N) (RingHom.ker (eval v))
  let Q := Submodule.span (MvPolynomial σ k) (Set.range e)
  have h1 (n : N) : ∃ g : MvPolynomial σ k, eval v g ≠ 0 ∧ g • n ∈ Q := by
    let P := Submodule.span (MvPolynomial σ k) (s : Set N)
    have h2 : P ≤ Q ⊔ RingHom.ker (eval v) • P := fun p hp => by
      obtain ⟨a, ha, q, hq, rfl⟩ := Submodule.mem_sup.1 (h0.ge (Submodule.mem_top (x := p)))
      obtain ⟨g, hg, hga⟩ := exists_smul_mem hs ha
      have h3 := Submodule.add_mem_sup (Submodule.smul_mem Q g hq) hga
      have h4 : (g - C (eval v g)) • (a + q) ∈ RingHom.ker (eval v) • P :=
        Submodule.smul_mem_smul (by simp [RingHom.mem_ker]) hp
      have h5 := Submodule.smul_mem _ (C (eval v g)⁻¹) (sub_mem h3 (Submodule.mem_sup_right h4))
      rwa [add_comm (g • q), ← smul_add, ← sub_smul, sub_sub_cancel, smul_smul, ← C_mul,
        inv_mul_cancel₀ hg, C_1, one_smul] at h5
    obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      ⟨s, rfl⟩ le_rfl h2
    obtain ⟨g, hg, hgn⟩ := hs n
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hr
    refine ⟨r * g, by simp [hr, hg], ?_⟩
    rw [mul_smul]
    exact hr' (Submodule.smul_mem_pointwise_smul _ r _ hgn)
  let L := LinearMap.ker (Finsupp.linearCombination (MvPolynomial σ k) e)
  let I : Ideal (MvPolynomial σ k) := ⨆ j, L.map (Finsupp.lapply j)
  have hI {l} (hl : l ∈ L) (j : ι) : l j ∈ I :=
    le_iSup (fun j => L.map (Finsupp.lapply j)) j ⟨l, hl, rfl⟩
  have h2 : I ≤ RingHom.ker (eval v) := by
    have h3 (c : MvPolynomial σ k)
        (x : N ⧸ RingHom.ker (eval v) • (⊤ : Submodule (MvPolynomial σ k) N)) :
        c • x = eval v c • x := by
      obtain ⟨n, rfl⟩ := Submodule.mkQ_surjective _ x
      rw [← algebraMap_smul (MvPolynomial σ k) (eval v c), ← sub_eq_zero, ← sub_smul, ← map_smul]
      exact (Submodule.Quotient.mk_eq_zero _).2
        (Submodule.smul_mem_smul (by simp [RingHom.mem_ker]) Submodule.mem_top)
    refine iSup_le fun j => Submodule.map_le_iff_le_comap.2 fun l hl => ?_
    refine DFunLike.congr_fun (linearIndependent_iff.1 b.linearIndependent
      (l.mapRange (eval v) (map_zero _)) ?_) j
    have h4 := congrArg (RingHom.ker (eval v) • ⊤ : Submodule (MvPolynomial σ k) N).mkQ
      (LinearMap.mem_ker.1 hl)
    rw [Finsupp.linearCombination_apply, map_finsuppSum, map_zero] at h4
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
    simpa [he, h3] using h4
  have h3 (i) (f) (hf : f ∈ I) : ∃ g, eval v g ≠ 0 ∧ g * pderiv i f ∈ I := by
    induction hf using Submodule.iSup_induction' with
    | mem j f hf =>
      obtain ⟨l, hl, rfl⟩ := hf
      obtain ⟨g, hg, hg'⟩ := exists_smul_mem h1 (n := l.sum fun j c => c • δ i (e j))
        (sum_mem fun j _ => Submodule.smul_mem_smul (hI hl j) Submodule.mem_top)
      obtain ⟨c, hc, hc'⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum I e _).1 hg'
      have h4 : (l.sum fun j c => pderiv i c • e j) + l.sum (fun j c => c • δ i (e j)) = 0 := by
        have h5 := congrArg (δ i) (LinearMap.mem_ker.1 hl)
        rw [Finsupp.linearCombination_apply, map_finsuppSum, map_zero] at h5
        simpa [hδ] using h5
      have h5 : g • l.mapRange (pderiv i) (map_zero _) + c ∈ L := by
        rw [LinearMap.mem_ker, map_add, map_smul, Finsupp.linearCombination_apply,
          Finsupp.sum_mapRange_index (by simp), Finsupp.linearCombination_apply, hc', ← smul_add,
          h4, smul_zero]
      exact ⟨g, hg, by simpa using I.sub_mem (hI h5 j) (hc j)⟩
    | zero => exact ⟨1, by simp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨g, hg, hx⟩ := hx
      obtain ⟨h, hh, hy⟩ := hy
      refine ⟨g * h, by simp [hg, hh], ?_⟩
      rw [map_add, mul_add, mul_right_comm, mul_assoc g h]
      exact I.add_mem (I.mul_mem_right _ hx) (I.mul_mem_left _ hy)
  have h4 : LinearIndependent (MvPolynomial σ k) e := linearIndependent_iff.2 fun l hl =>
    Finsupp.ext fun j => eq_zero_of_mul_mem h2 h3 (g := 1) (by simp) (by simpa using hI hl j)
  exact b.mk_eq_rank''.symm.trans_le h4.cardinal_le_rank

end Fibre

variable {k N : Type*} [Field k] [AddCommGroup N] [Module k N] [Module (MvPolynomial (Fin 2) k) N]
  [IsScalarTower k (MvPolynomial (Fin 2) k) N]

omit [Module k N] [IsScalarTower k (MvPolynomial (Fin 2) k) N] in
/-- A common denominator makes a functional with values in the fractions one with values in the
polynomials. -/
private theorem exists_eq_smul {K : Type*} [Field K] [Algebra (MvPolynomial (Fin 2) k) K]
    [IsFractionRing (MvPolynomial (Fin 2) k) K]
    (hN : ∀ i, ∃ s : Finset N, ∀ m : N, ∃ l : ℕ,
      (X i : MvPolynomial (Fin 2) k) ^ l • m ∈ Submodule.span (MvPolynomial (Fin 2) k) (s : Set N))
    (φ : N →ₗ[MvPolynomial (Fin 2) k] K) :
    ∃ D : MvPolynomial (Fin 2) k, D ≠ 0 ∧
      ∃ μ : N →ₗ[MvPolynomial (Fin 2) k] MvPolynomial (Fin 2) k,
        ∀ m, algebraMap _ K (μ m) = D • φ m := by
  classical
  choose s hs using hN
  obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples (MvPolynomial (Fin 2) k)⁰ (s 0 ∪ s 1) φ
  have hi := IsFractionRing.injective (MvPolynomial (Fin 2) k) K
  suffices h : ∀ m, (D.1 • φ) m ∈ LinearMap.range (Algebra.linearMap _ K) from
    ⟨D, nonZeroDivisors.coe_ne_zero D, .codRestrictOfInjective _ _ hi h,
      LinearMap.codRestrictOfInjective_comp_apply _ _ hi h⟩
  intro m
  have h1 (i : Fin 2) : Submodule.span (MvPolynomial (Fin 2) k) (s i : Set N) ≤
      (LinearMap.range (Algebra.linearMap (MvPolynomial (Fin 2) k) K)).comap (D.1 • φ) :=
    Submodule.span_le.2 fun m hm => hD m (by fin_cases i <;> simp_all)
  obtain ⟨l, hl⟩ := hs 0 m
  obtain ⟨n, hn⟩ := hs 1 m
  obtain ⟨p, hp⟩ := h1 0 hl
  obtain ⟨q, hq⟩ := h1 1 hn
  rw [map_smul, Algebra.smul_def, Algebra.linearMap_apply] at hp hq
  have h2 : X 1 ^ n * p = X 0 ^ l * q := by
    refine hi ?_
    rw [map_mul, map_mul, hp, hq]
    ring
  obtain ⟨c, rfl⟩ := X_prime.pow_dvd_of_dvd_mul_left l
    (fun h => by simpa using X_prime.dvd_of_dvd_pow h) ⟨q, h2⟩
  rw [map_mul] at hp
  exact ⟨c, mul_left_cancel₀ (by simp) hp⟩

/-- The rank is at most the dimension of the fibre at the origin. -/
private theorem rank_le (hN : ∀ i, ∃ s : Finset N, ∀ m : N, ∃ l : ℕ, (X i ^ l :
      MvPolynomial (Fin 2) k) • m ∈ Submodule.span (MvPolynomial (Fin 2) k) (s : Set N)) :
    Module.rank (MvPolynomial (Fin 2) k) N ≤
      Module.rank k (N ⧸ idealOfVars (Fin 2) k • (⊤ : Submodule (MvPolynomial (Fin 2) k) N)) := by
  obtain ⟨ι, b, e, -, h0⟩ := exists_basis (N := N) (idealOfVars (Fin 2) k)
  let F := Submodule.span (MvPolynomial (Fin 2) k) (Set.range e)
  have h1 : Module.rank (MvPolynomial (Fin 2) k) (N ⧸ F) = 0 := by
    refine Module.rank_eq_zero_iff_isTorsion.2 fun {x} => ?_
    by_contra! h
    let K := FractionRing (MvPolynomial (Fin 2) k)
    let g := LocalizedModule.mkLinearMap (MvPolynomial (Fin 2) k)⁰ (N ⧸ F)
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K (LocalizedModule (MvPolynomial (Fin 2) k)⁰ (N ⧸ F)),
        φ (g x) ≠ 0 := by
      by_contra! h2
      obtain ⟨a, ha⟩ := (IsLocalizedModule.eq_zero_iff (MvPolynomial (Fin 2) k)⁰ g).1
        ((Module.forall_dual_apply_eq_zero_iff K _).1 h2)
      exact h a ha
    obtain ⟨D, hD, μ, hμ⟩ : ∃ D : MvPolynomial (Fin 2) k, D ≠ 0 ∧
        ∃ μ : N →ₗ[MvPolynomial (Fin 2) k] MvPolynomial (Fin 2) k,
          ∀ m, algebraMap _ K (μ m) = D • φ (g (F.mkQ m)) :=
      exists_eq_smul hN (φ.restrictScalars (MvPolynomial (Fin 2) k) ∘ₗ g ∘ₗ F.mkQ)
    have h3 : F.map μ = ⊥ := LinearMap.le_ker_iff_map.1 fun m hm => by
      refine IsFractionRing.injective _ K ((hμ m).trans ?_)
      rw [F.mkQ_apply, (Submodule.Quotient.mk_eq_zero F).2 hm, map_zero, map_zero, smul_zero,
        map_zero]
    have h4 : LinearMap.range μ ≤ idealOfVars (Fin 2) k • LinearMap.range μ := by
      rw [LinearMap.range_eq_map, ← Submodule.map_smul'']
      conv_lhs => rw [← h0, Submodule.map_sup, h3, sup_bot_eq]
    obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul _ _
      (IsNoetherian.noetherian _) h4
    obtain ⟨n, rfl⟩ := F.mkQ_surjective x
    rcases mul_eq_zero.1 (hr' _ ⟨n, rfl⟩) with rfl | h5
    · rw [← ker_eval_zero, RingHom.mem_ker] at hr
      simp at hr
    · exact smul_ne_zero hD hφ ((hμ n).symm.trans (by rw [h5, map_zero]))
  have h2 := rank_quotient_add_rank_of_isDomain F
  rw [h1, zero_add] at h2
  rw [← h2, ← b.mk_eq_rank'']
  exact (rank_span_le _).trans Cardinal.mk_range_le

/-- **Semicontinuity at the origin** of the dimension of the fibres. -/
theorem rank_quotient_le [CharZero k] {δ : Fin 2 → N →+ N}
    (hδ : ∀ i (r : MvPolynomial (Fin 2) k) m, δ i (r • m) = pderiv i r • m + r • δ i m)
    (hN : ∀ i, ∃ s : Finset N, ∀ m : N, ∃ l : ℕ,
      (X i : MvPolynomial (Fin 2) k) ^ l • m ∈ Submodule.span (MvPolynomial (Fin 2) k) (s : Set N))
    (v : Fin 2 → k) :
    Module.rank k (N ⧸ RingHom.ker (eval v) • (⊤ : Submodule (MvPolynomial (Fin 2) k) N)) ≤
      Module.rank k (N ⧸ idealOfVars (Fin 2) k • (⊤ : Submodule (MvPolynomial (Fin 2) k) N)) := by
  by_cases h : v = 0
  · rw [h, ker_eval_zero]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    obtain ⟨s, hs⟩ := hN i
    refine (le_rank hδ (s := s) fun n => ?_).trans (rank_le hN)
    obtain ⟨l, hl⟩ := hs n
    exact ⟨X i ^ l, by simpa using fun h => absurd h hi, hl⟩

end MvPolynomial

end
