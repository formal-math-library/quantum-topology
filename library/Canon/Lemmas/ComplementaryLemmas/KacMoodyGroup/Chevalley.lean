import Canon.LinearAlgebra.RootSystem.GeneralizedCartan
import Mathlib.Algebra.Lie.EngelSubalgebra

/-!
# Chevalley generators

Elements `e_i`, `f_i`, `h_i` of a Lie algebra with the relations of the Chevalley generators of a
generalised Cartan matrix, except the Serre relations. The element `ad(f_i)^(1 - a_ij) f_j` commutes
with all `e_m`.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas.KacMoodyGroup

section Triple

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {e f h : Module.End R V} {v : V}
  {c : ℤ}

/-- The weights of the vectors `f^n v`, for `v` of weight `c` under `h`, `[h, f] = -df`. -/
lemma weight_pow {d : ℤ} (hf : ⁅h, f⁆ = -(d • f)) (hv : h v = c • v) (n : ℕ) :
    h ((f ^ n) v) = (c - d * n) • (f ^ n) v := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    have h1 : h * f = f * h - d • f := by
      rw [Ring.lie_def, sub_eq_iff_eq_add'] at hf
      rw [hf, sub_eq_add_neg]
    rw [pow_succ', Module.End.mul_apply, ← Module.End.mul_apply, h1, LinearMap.sub_apply,
      Module.End.mul_apply, ih, LinearMap.smul_apply, map_zsmul, ← sub_smul]
    congr 1
    push_cast
    ring

/-- The formula `e f^(n+1) v = (n+1)(c-n) f^n v` for a highest weight vector `v` of weight `c`. -/
lemma triple_raise (hef : ⁅e, f⁆ = h) (hf : ⁅h, f⁆ = -((2 : ℤ) • f)) (hv : h v = c • v)
    (he : e v = 0) (n : ℕ) : e ((f ^ (n + 1)) v) = ((n + 1) * (c - n)) • (f ^ n) v := by
  have h1 : e * f = f * e + h := by
    rw [← hef, Ring.lie_def, add_sub_cancel]
  induction n with
  | zero =>
    rw [zero_add, pow_one, ← Module.End.mul_apply, h1, LinearMap.add_apply, Module.End.mul_apply,
      he, map_zero, zero_add, hv, pow_zero, Module.End.one_apply]
    congr 1
    push_cast
    ring
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ← Module.End.mul_apply, h1, LinearMap.add_apply,
      Module.End.mul_apply, ih, map_zsmul, weight_pow hf hv, ← Module.End.mul_apply,
      ← pow_succ', ← add_smul]
    congr 1
    push_cast
    ring

end Triple

/-- An element of which `g` is an eigenvector is killed by the square of `ad g`. -/
lemma mem_engel_of_lie_eq_smul {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {x g : L}
    {c : R} (h : ⁅x, g⁆ = c • g) : x ∈ LieSubalgebra.engel R g := by
  refine (LieSubalgebra.mem_engel_iff R _ _).2 ⟨2, ?_⟩
  rw [pow_two, Module.End.mul_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply, ← lie_skew g x, h,
    lie_neg, lie_smul, lie_self, smul_zero, neg_zero]

/-- The relations of Chevalley generators `e_i`, `f_i`, `h_i` of a matrix, without the Serre
relations. -/
structure ChevalleyRelations {I : Type*} [DecidableEq I] {L : Type*} [LieRing L] (A : Matrix I I ℤ)
    (e f h : I → L) : Prop where
  lie_h_h (i j : I) : ⁅h i, h j⁆ = 0
  lie_h_e (i j : I) : ⁅h i, e j⁆ = A i j • e j
  lie_h_f (i j : I) : ⁅h i, f j⁆ = -(A i j • f j)
  lie_e_f (i j : I) : ⁅e i, f j⁆ = if i = j then h i else 0

namespace ChevalleyRelations

variable {I : Type*} [DecidableEq I] {L : Type*} [LieRing L] {A : Matrix I I ℤ} {e f h : I → L}

/-- The relations are kept when the `e_i` and `f_i` are exchanged and the `h_i` change sign. -/
lemma swap (H : ChevalleyRelations A e f h) : ChevalleyRelations A f e (-h) where
  lie_h_h i j := by rw [Pi.neg_apply, Pi.neg_apply, neg_lie, lie_neg, neg_neg, H.lie_h_h]
  lie_h_e i j := by rw [Pi.neg_apply, neg_lie, H.lie_h_f, neg_neg]
  lie_h_f i j := by rw [Pi.neg_apply, neg_lie, H.lie_h_e]
  lie_e_f i j := by
    rw [← lie_skew, H.lie_e_f]
    by_cases hij : i = j
    · rw [if_pos hij, if_pos hij.symm, hij, Pi.neg_apply]
    · rw [if_neg hij, if_neg (Ne.symm hij), neg_zero]

variable (R : Type*) [CommRing R] [LieAlgebra R L]

/-- The element `ad(f_i)^(1 - a_ij) f_j` commutes with every `e_m`. -/
theorem lie_e_serre (H : ChevalleyRelations A e f h) (hA : A.IsGeneralizedCartan) {i j : I}
    (hij : i ≠ j) (m : I) : ⁅e m, ((LieAlgebra.ad R L (f i)) ^ (1 - A i j).toNat) (f j)⁆ = 0 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = -A i j :=
    ⟨_, Int.toNat_of_nonneg (neg_nonneg.2 (hA.nonpos i j hij))⟩
  have hn1 : (1 - A i j).toNat = n + 1 := by omega
  rw [hn1]
  by_cases hm : m = i
  · subst hm
    have h1 := triple_raise (e := LieAlgebra.ad R L (e m)) (f := LieAlgebra.ad R L (f m))
      (h := LieAlgebra.ad R L (h m)) (v := f j) (c := n) ?_ ?_ ?_ ?_ n
    · rw [sub_self, mul_zero, zero_smul] at h1
      exact h1
    · rw [← LieHom.map_lie, H.lie_e_f, if_pos rfl]
    · rw [← LieHom.map_lie, H.lie_h_f, hA.diag, map_neg, map_zsmul]
    · rw [LieAlgebra.ad_apply, H.lie_h_f, ← neg_smul, hn]
    · rw [LieAlgebra.ad_apply, H.lie_e_f, if_neg hij]
  · have h1 : Commute (LieAlgebra.ad R L (e m)) (LieAlgebra.ad R L (f i)) := by
      rw [commute_iff_lie_eq, ← LieHom.map_lie, H.lie_e_f, if_neg hm, map_zero]
    change LieAlgebra.ad R L (e m) _ = 0
    rw [← Module.End.mul_apply, (h1.pow_right _).eq, Module.End.mul_apply, LieAlgebra.ad_apply,
      H.lie_e_f]
    split_ifs with hmj
    · subst hmj
      rw [pow_succ, Module.End.mul_apply, LieAlgebra.ad_apply, ← lie_skew, H.lie_h_f, neg_neg]
      cases n with
      | zero =>
        rw [(hA.eq_zero_iff m i).2 (by omega), zero_smul, map_zero]
      | succ n =>
        rw [map_zsmul, pow_succ, Module.End.mul_apply, LieAlgebra.ad_apply, lie_self, map_zero,
          smul_zero]
    · rw [map_zero]

/-- The generators are killed by powers of `ad f_i`, if the Serre relations hold. -/
lemma mem_engel (H : ChevalleyRelations A e f h)
    (hf : ∀ i j, i ≠ j → ((LieAlgebra.ad R L (f i)) ^ (1 - A i j).toNat) (f j) = 0) (i j : I) :
    h j ∈ LieSubalgebra.engel R (f i) ∧ e j ∈ LieSubalgebra.engel R (f i) ∧
      f j ∈ LieSubalgebra.engel R (f i) := by
  have h1 : h j ∈ LieSubalgebra.engel R (f i) := mem_engel_of_lie_eq_smul (c := (-A j i : ℤ))
    (by rw [H.lie_h_f, ← neg_smul, Int.cast_smul_eq_zsmul])
  refine ⟨h1, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := (LieSubalgebra.mem_engel_iff R _ _).1 h1
    refine (LieSubalgebra.mem_engel_iff R _ _).2 ⟨n + 1, ?_⟩
    rw [pow_succ, Module.End.mul_apply, LieAlgebra.ad_apply, ← lie_skew, H.lie_e_f]
    split_ifs with hij
    · rw [map_neg, hn, neg_zero]
    · rw [neg_zero, map_zero]
  · by_cases hij : i = j
    · exact hij ▸ LieSubalgebra.self_mem_engel R (f i)
    · exact (LieSubalgebra.mem_engel_iff R _ _).2 ⟨_, hf i j hij⟩

end ChevalleyRelations

end ComplementaryLemmas.KacMoodyGroup
