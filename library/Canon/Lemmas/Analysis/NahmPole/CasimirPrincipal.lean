/-
A least centraliser of the raising element forces regularity and integral speeds.
-/
import Canon.Lemmas.Analysis.NahmPole.CasimirRegular
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The raising element of a principal `su(2)`

A pair `(p, q)` stands for the vector `p + i q` of the complexification.  Then `c 0 + i c 1` is
`raisePair` and `-i c 2` is the symmetric `speedMap`, which the first increases by one.  Powers of
`raisePair` send the zeros of `speedMap` injectively, up to their filtration by the kernels, into
the kernel of `raisePair`; so that kernel has at least twice the dimension of `ker (c 2)`, and
when it has no more, all top speeds are natural numbers and all speeds integers.  For the bracket
of a Lie algebra this turns a principal nilpotent `t 0 + i t 1` into a regular `t 2` with integral
speeds.

## Main results

* `NahmPole.finrank_ker_le`: twice `dim ker (c 2)` is at most `dim ker raisePair`.
* `NahmPole.exists_int_speed`: with equality the speeds are integers.
* `NahmPole.two_mul_le_casimir_of_principal`: the Casimir of a principal triple is at least two.
-/

open scoped RealInnerProductSpace
open Module (End finrank)

noncomputable section

namespace NahmPole

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {c : Fin 3 → V →ₗ[ℝ] V}

/-- The operator `c 0 + i c 1` on pairs. -/
def raisePair (c : Fin 3 → V →ₗ[ℝ] V) : End ℝ (V × V) :=
  (c 0 ∘ₗ LinearMap.fst ℝ V V - c 1 ∘ₗ LinearMap.snd ℝ V V).prod
    (c 0 ∘ₗ LinearMap.snd ℝ V V + c 1 ∘ₗ LinearMap.fst ℝ V V)

/-- The operator `-i c 2` on pairs. -/
def speedMap (c : Fin 3 → V →ₗ[ℝ] V) : End ℝ (V × V) :=
  (-(c 2 ∘ₗ LinearMap.snd ℝ V V)).prod (c 2 ∘ₗ LinearMap.fst ℝ V V)

/-- The eigenspaces of `-i c 2` are the pairs rotated by `c 2`. -/
theorem mem_eigenspace_speedMap {m : ℝ} {z : V × V} :
    z ∈ (speedMap c).eigenspace m ↔ IsWeightPair c m z.1 z.2 := by
  simp only [Module.End.mem_eigenspace_iff, speedMap, IsWeightPair, LinearMap.prod_apply,
    Prod.ext_iff, Function.prod_apply, LinearMap.neg_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, Prod.smul_fst, Prod.smul_snd]
  refine ⟨fun ⟨h1, h2⟩ => ⟨h2, ?_⟩, fun ⟨h1, h2⟩ => ⟨?_, h1⟩⟩
  · rw [← h1, neg_neg]
  · rw [h2, neg_neg]

/-- The raising operator increases the speed by one. -/
theorem raisePair_mem (hb : IsTriple c) {m : ℝ} {z : V × V} (hz : z ∈ (speedMap c).eigenspace m) :
    raisePair c z ∈ (speedMap c).eigenspace (m + 1) :=
  mem_eigenspace_speedMap.2 ((mem_eigenspace_speedMap.1 hz).raise hb)

/-- So does each of its powers. -/
theorem raisePair_pow_mem (hb : IsTriple c) {m : ℝ} {z : V × V}
    (hz : z ∈ (speedMap c).eigenspace m) (n : ℕ) :
    (raisePair c ^ n) z ∈ (speedMap c).eigenspace (m + n) := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    have := raisePair_mem hb ih
    simpa [add_assoc] using this

variable [FiniteDimensional ℝ V]

/-- The raising operator is nilpotent on each eigenspace of the speed. -/
theorem exists_raisePair_pow_eq_zero (hb : IsTriple c) (m : ℝ) :
    ∃ N : ℕ, ∀ z ∈ (speedMap c).eigenspace m, (raisePair c ^ N) z = 0 := by
  obtain ⟨B, hB⟩ := (Module.End.finite_hasEigenvalue (speedMap c)).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt (B - m)
  refine ⟨N, fun z hz => ?_⟩
  by_contra h
  have := hB (Module.End.hasEigenvalue_of_hasEigenvector ⟨raisePair_pow_mem hb hz N, h⟩)
  linarith

/-- The zeros of the speed inject, up to the filtration by kernels, into the top vectors with
natural speed. -/
theorem finrank_zero_speed_le (hb : IsTriple c) :
    finrank ℝ ((speedMap c).eigenspace 0) ≤
      finrank ℝ ↥(LinearMap.ker (raisePair c) ⊓ ⨆ n : ℕ, (speedMap c).eigenspace n) := by
  set R := raisePair c
  set P : ℕ → Submodule ℝ (V × V) := fun n => (speedMap c).eigenspace n
  have hind : iSupIndep P :=
    (Module.End.eigenspaces_iSupIndep (speedMap c)).comp (f := fun n : ℕ => (n : ℝ))
      Nat.cast_injective
  set F := LinearMap.ker R
  set S : ℕ → Submodule ℝ (V × V) := fun n => ⨆ i ∈ Finset.range n, P i
  set K : ℕ → Submodule ℝ (V × V) := fun n => P 0 ⊓ LinearMap.ker (R ^ n)
  have key : ∀ n, finrank ℝ (K n) ≤ finrank ℝ ↥(F ⊓ S n) := by
    intro n
    induction n with
    | zero =>
      have hK0 : K 0 = ⊥ := by
        rw [eq_bot_iff]
        intro z hz
        simpa using hz.2
      rw [hK0, finrank_bot]
      exact Nat.zero_le _
    | succ n ih =>
      set g := (R ^ n).domRestrict (K (n + 1))
      have hr : LinearMap.range g ≤ F ⊓ P n := by
        rintro _ ⟨⟨z, hz⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · show R ((R ^ n) z) = 0
          rw [← Module.End.mul_apply, ← pow_succ']
          exact hz.2
        · show (R ^ n) z ∈ (speedMap c).eigenspace (n : ℝ)
          simpa using raisePair_pow_mem hb (m := 0) (by simpa [P] using hz.1) n
      have hk : (LinearMap.ker g).map (K (n + 1)).subtype ≤ K n := by
        rintro _ ⟨⟨z, hz⟩, hgz, rfl⟩
        exact ⟨hz.1, hgz⟩
      have h1 : finrank ℝ (LinearMap.ker g) ≤ finrank ℝ (K n) := by
        rw [← Submodule.finrank_map_subtype_eq]
        exact Submodule.finrank_mono hk
      have h2 := Submodule.finrank_mono hr
      have h3 := g.finrank_range_add_finrank_ker
      have hd : (F ⊓ S n) ⊓ (F ⊓ P n) = ⊥ := by
        refine eq_bot_iff.2 (le_trans (inf_le_inf inf_le_right inf_le_right) ?_)
        exact ((hind.disjoint_biSup (y := (Finset.range n : Set ℕ)) (by simp)).symm).le_bot
      have h4 := Submodule.finrank_sup_add_finrank_inf_eq (F ⊓ S n) (F ⊓ P n)
      rw [hd, finrank_bot, add_zero] at h4
      have h5 : finrank ℝ ↥((F ⊓ S n) ⊔ (F ⊓ P n)) ≤ finrank ℝ ↥(F ⊓ S (n + 1)) := by
        refine Submodule.finrank_mono (sup_le (inf_le_inf_left _ ?_) (inf_le_inf_left _ ?_))
        · exact iSup₂_le fun i hi => le_biSup P (Finset.mem_range.2 (by
            have := Finset.mem_range.1 hi; omega))
        · exact le_biSup P (Finset.self_mem_range_succ n)
      omega
  obtain ⟨N, hN⟩ := exists_raisePair_pow_eq_zero hb 0
  have hP : (speedMap c).eigenspace 0 ≤ K N := fun z hz =>
    ⟨by simpa [P] using hz, hN z hz⟩
  exact ((Submodule.finrank_mono hP).trans (key N)).trans
    (Submodule.finrank_mono (inf_le_inf_left _ (iSup₂_le fun i _ => le_iSup P i)))

omit [FiniteDimensional ℝ V] in
/-- The zeros of the speed are the pairs of zeros of `c 2`. -/
theorem eigenspace_speedMap_zero :
    (speedMap c).eigenspace 0 = (LinearMap.ker (c 2)).prod (LinearMap.ker (c 2)) := by
  ext z
  rw [mem_eigenspace_speedMap]
  simp [IsWeightPair]

/-- The dimension of the zeros of the speed. -/
theorem finrank_zero_speed :
    finrank ℝ ((speedMap c).eigenspace 0) = 2 * finrank ℝ (LinearMap.ker (c 2)) := by
  set K := LinearMap.ker (c 2)
  have hi : Function.Injective (K.subtype.prodMap K.subtype) :=
    K.injective_subtype.prodMap K.injective_subtype
  rw [eigenspace_speedMap_zero, two_mul, ← Module.finrank_prod (R := ℝ) (M := K) (M' := K),
    ← LinearMap.finrank_range_of_inj hi, LinearMap.range_prodMap, Submodule.range_subtype]

/-- The kernel of the raising operator has at least twice the dimension of `ker (c 2)`. -/
theorem finrank_ker_le (hb : IsTriple c) :
    2 * finrank ℝ (LinearMap.ker (c 2)) ≤ finrank ℝ (LinearMap.ker (raisePair c)) := by
  have h := (finrank_zero_speed_le hb).trans (Submodule.finrank_mono inf_le_left)
  rwa [finrank_zero_speed] at h

/-- If the kernel of the raising operator is no larger, the speeds are integers. -/
theorem exists_int_speed (hb : IsTriple c)
    (heq : finrank ℝ (LinearMap.ker (raisePair c)) ≤ 2 * finrank ℝ (LinearMap.ker (c 2)))
    {m : ℝ} {p q : V} (hp : p ≠ 0) (h : IsWeightPair c m p q) : ∃ n : ℤ, m = n := by
  classical
  set Q := ⨆ n : ℕ, (speedMap c).eigenspace n
  have hF : LinearMap.ker (raisePair c) ≤ Q := by
    have h' := finrank_zero_speed_le hb
    rw [finrank_zero_speed] at h'
    have he : LinearMap.ker (raisePair c) ⊓ Q = LinearMap.ker (raisePair c) :=
      Submodule.eq_of_le_of_finrank_le inf_le_left (by
        show _ ≤ finrank ℝ ↥(LinearMap.ker (raisePair c) ⊓ ⨆ n : ℕ, (speedMap c).eigenspace n)
        omega)
    exact inf_eq_left.1 he
  have hz : ((p, q) : V × V) ∈ (speedMap c).eigenspace m := mem_eigenspace_speedMap.2 h
  have hex : ∃ n, (raisePair c ^ n) (p, q) = 0 :=
    (exists_raisePair_pow_eq_zero hb m).imp fun N hN => hN _ hz
  -- the last nonzero image is a top vector
  set N := Nat.find hex
  obtain ⟨k, hk⟩ : ∃ k, N = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
    have := Nat.find_spec hex
    rw [show Nat.find hex = 0 from h0] at this
    simp [hp] at this
  set w := (raisePair c ^ k) (p, q)
  have hw0 : w ≠ 0 := Nat.find_min hex (show k < N by omega)
  have hwF : w ∈ LinearMap.ker (raisePair c) := by
    show raisePair c w = 0
    rw [← Module.End.mul_apply, ← pow_succ', ← hk]
    exact Nat.find_spec hex
  by_contra hne
  push Not at hne
  have hd : Disjoint ((speedMap c).eigenspace (m + k))
      (⨆ r ∈ Set.range (fun n : ℕ => (n : ℝ)), (speedMap c).eigenspace r) :=
    (Module.End.eigenspaces_iSupIndep (speedMap c)).disjoint_biSup (by
      rintro ⟨n, hn⟩
      exact hne ((n : ℤ) - k) (by push_cast; simp only at hn; linarith))
  refine hw0 (Submodule.disjoint_def.1 hd w (raisePair_pow_mem hb hz k) ?_)
  rw [iSup_range]
  exact hF hwF

/-- **The Casimir of a principal triple is at least two**: it suffices that the kernel of
`ad (t 0) + i ad (t 1)` is no larger than the complexified centraliser of any element. -/
theorem two_mul_le_casimir_of_principal {β : V →ₗ[ℝ] V →ₗ[ℝ] V}
    (hskew : ∀ x p q, ⟪β x p, q⟫ = -⟪p, β x q⟫)
    (hjac : ∀ x y z, β x (β y z) = β (β x y) z + β y (β x z))
    (hcentre : ∀ z, (∀ y, β z y = 0) → z = 0) {t : Fin 3 → V}
    (hb : IsTriple fun a => β (t a))
    (hprinc : ∀ y, finrank ℝ (LinearMap.ker (raisePair fun a => β (t a))) ≤
      2 * finrank ℝ (LinearMap.ker (β y))) (p : V) :
    2 * ⟪p, p⟫ ≤ ⟪p, casimir (fun a => β (t a)) p⟫ := by
  refine two_mul_le_casimir_of_regular hskew hjac hcentre hb (fun y => ?_) (fun x r hx hx0 => ?_) p
  · exact le_of_mul_le_mul_left
      ((finrank_ker_le (c := fun a => β (t a)) hb).trans (hprinc y)) two_pos
  · have hr : r * ‖x‖ ^ 2 = -‖β (t 2) x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_smul_left, ← hx, hskew,
        real_inner_self_eq_norm_sq]
    by_cases hz : β (t 2) x = 0
    · refine ⟨0, ?_⟩
      rw [hz, norm_zero] at hr
      simpa [hx0] using hr
    have hneg : r < 0 := by
      have : 0 < ‖β (t 2) x‖ ^ 2 := by positivity
      nlinarith [sq_nonneg ‖x‖]
    set m := √(-r) with hm
    have hm0 : m ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    have hm2 : m ^ 2 = -r := Real.sq_sqrt (by linarith)
    obtain ⟨n, hn⟩ := exists_int_speed hb (hprinc (t 2)) hx0
      (show IsWeightPair (fun a => β (t a)) m x (m⁻¹ • β (t 2) x) from
        ⟨(smul_inv_smul₀ hm0 _).symm, by
          show β (t 2) (m⁻¹ • β (t 2) x) = _
          rw [map_smul, hx, smul_smul, ← neg_smul]
          congr 1
          field_simp
          linarith⟩)
    exact ⟨n, by rw [← hn, hm2, neg_neg]⟩

end NahmPole
