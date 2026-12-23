/-
Automorphisms of a graded Lie algebra that commute with a connection.
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Automorphisms that commute with a connection

An element `ρ` of a Lie algebra `L` over a field of characteristic zero gives a grading `deg k ρ` by
the integral eigenvalues of its adjoint action, and a filtration `fil k ρ` by the degree.

`sub_mem_fil`: let `T` be a derivation that lowers the degree by one, with leading part `ad p`.  An
automorphism that commutes with `T` and is the identity on the graded Lie algebra agrees with the
identity up to every degree, if `p` acts injectively on the positive degrees and only zero commutes,
among the elements of degree at least zero, with a given family in degree `-1`.
-/

namespace ComplementaryLemmas.PrincipalFiltration

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]

variable (k) in
/-- The part of degree `m` of a Lie algebra, for the grading given by an element `ρ`. -/
def deg (ρ : L) (m : ℤ) : Submodule k L :=
  Module.End.eigenspace (LieAlgebra.ad k L ρ) (m : k)

variable (k) in
/-- The part of degree at least `m`. -/
def fil (ρ : L) (m : ℤ) : Submodule k L := ⨆ n : Set.Ici m, deg k ρ n

variable {ρ x y : L} {m n : ℤ}

/-- The elements of degree `m`. -/
theorem mem_deg : x ∈ deg k ρ m ↔ ⁅ρ, x⁆ = (m : k) • x := Module.End.mem_eigenspace_iff

/-- A degree lies in the filtration. -/
theorem deg_le_fil (h : m ≤ n) : deg k ρ n ≤ fil k ρ m :=
  le_iSup (fun n : Set.Ici m => deg k ρ n) ⟨n, h⟩

/-- Induction on the elements of a part of the filtration. -/
theorem fil_induction (P : L → Prop) (hx : x ∈ fil k ρ m)
    (mem : ∀ n, m ≤ n → ∀ x ∈ deg k ρ n, P x) (zero : P 0) (add : ∀ x y, P x → P y → P (x + y)) :
    P x :=
  Submodule.iSup_induction (motive := P) _ hx (fun n x hx => mem n n.2 x hx) zero add

/-- The filtration is decreasing. -/
theorem fil_anti (h : m ≤ n) : fil k ρ n ≤ fil k ρ m :=
  iSup_le fun l => deg_le_fil (h.trans l.2)

/-- The degree is additive for brackets. -/
theorem lie_mem_deg (hx : x ∈ deg k ρ m) (hy : y ∈ deg k ρ n) : ⁅x, y⁆ ∈ deg k ρ (m + n) := by
  rw [mem_deg] at *
  rw [leibniz_lie, hx, hy, smul_lie, lie_smul, Int.cast_add, add_smul]

/-- The filtration is multiplicative for brackets. -/
theorem lie_mem_fil (hx : x ∈ fil k ρ m) (hy : y ∈ fil k ρ n) : ⁅x, y⁆ ∈ fil k ρ (m + n) := by
  refine fil_induction (fun x => ⁅x, y⁆ ∈ fil k ρ (m + n)) hx (fun m' hm x hx => ?_) ?_
    fun x x' hx hx' => ?_
  · refine fil_induction (fun y => ⁅x, y⁆ ∈ fil k ρ (m + n)) hy (fun n' hn y hy => ?_) ?_
      fun y y' hy hy' => ?_
    · exact deg_le_fil (add_le_add hm hn) (lie_mem_deg hx hy)
    · rw [lie_zero]
      exact zero_mem _
    · rw [lie_add]
      exact add_mem hy hy'
  · rw [zero_lie]
    exact zero_mem _
  · rw [add_lie]
    exact add_mem hx hx'

/-- On the leading part `ρ` acts by the degree. -/
theorem lie_sub_smul_mem (hx : x ∈ fil k ρ m) : ⁅ρ, x⁆ - (m : k) • x ∈ fil k ρ (m + 1) := by
  refine fil_induction (fun x => ⁅ρ, x⁆ - (m : k) • x ∈ fil k ρ (m + 1)) hx (fun n hn x hx => ?_) ?_
    fun x x' hx hx' => ?_
  · rw [mem_deg.1 hx]
    obtain rfl | hn := hn.eq_or_lt
    · rw [sub_self]
      exact zero_mem _
    · rw [← sub_smul]
      exact Submodule.smul_mem _ _ (deg_le_fil hn hx)
  · rw [lie_zero, smul_zero, sub_zero]
    exact zero_mem _
  · rw [lie_add, smul_add, add_sub_add_comm]
    exact add_mem hx hx'

/-- The leading part of an element. -/
theorem exists_leading (hx : x ∈ fil k ρ m) : ∃ y ∈ deg k ρ m, x - y ∈ fil k ρ (m + 1) := by
  refine fil_induction (fun x => ∃ y ∈ deg k ρ m, x - y ∈ fil k ρ (m + 1)) hx
    (fun n hn x hx => ?_) ?_ fun x x' ⟨y, hy, h⟩ ⟨y', hy', h'⟩ => ?_
  · obtain rfl | hn := hn.eq_or_lt
    · exact ⟨x, hx, by rw [sub_self]; exact zero_mem _⟩
    · exact ⟨0, zero_mem _, by rw [sub_zero]; exact deg_le_fil hn hx⟩
  · exact ⟨0, zero_mem _, by rw [sub_zero]; exact zero_mem _⟩
  · exact ⟨y + y', add_mem hy hy', by rw [add_sub_add_comm]; exact add_mem h h'⟩

variable [CharZero k]

/-- An element of degree `m` does not lie in higher degrees. -/
theorem eq_zero_of_mem (hx : x ∈ deg k ρ m) (hx' : x ∈ fil k ρ (m + 1)) : x = 0 := by
  have h := (LieAlgebra.ad k L ρ).eigenspaces_iSupIndep (m : k)
  refine (Submodule.disjoint_def.1 h) x hx ?_
  refine (iSup_le fun n => ?_ : fil k ρ (m + 1) ≤ _) hx'
  exact le_iSup₂_of_le (n : k) (by
    rw [ne_eq, Int.cast_inj]
    exact (Int.lt_of_add_one_le n.2).ne') le_rfl

/-- **An automorphism that commutes with a connection is the identity up to every degree**, if it is
the identity on the graded Lie algebra. -/
theorem sub_mem_fil {ι : Type*} {f : ι → L} (hf : ∀ i, f i ∈ deg k ρ (-1)) {p : L}
    (hp : p ∈ deg k ρ (-1))
    (hK : ∀ n, 0 ≤ n → ∀ x ∈ deg k ρ n, (∀ i, ⁅x, f i⁆ = 0) → x = 0)
    (hL : ∀ n, 0 < n → ∀ x ∈ deg k ρ n, ⁅p, x⁆ = 0 → x = 0)
    {g T : L →ₗ[k] L} (hg : ∀ x y, g ⁅x, y⁆ = ⁅g x, g y⁆)
    (hT : ∀ x y, T ⁅x, y⁆ = ⁅T x, y⁆ + ⁅x, T y⁆)
    (hTp : ∀ m, ∀ x ∈ fil k ρ m, T x - ⁅p, x⁆ ∈ fil k ρ m) (hgT : ∀ x, g (T x) = T (g x))
    (h1 : ∀ m, ∀ x ∈ fil k ρ m, g x - x ∈ fil k ρ (m + 1)) (r : ℕ) :
    ∀ m, ∀ x ∈ fil k ρ m, g x - x ∈ fil k ρ (m + (r + 1)) := by
  have hρ : ρ ∈ deg k ρ 0 := by rw [mem_deg, lie_self, Int.cast_zero, zero_smul]
  have hTm (m x) (hx : x ∈ fil k ρ m) : T x ∈ fil k ρ (m - 1) := by
    have h2 := add_mem (fil_anti (sub_one_lt m).le (hTp m x hx))
      (fil_anti (by omega) (lie_mem_fil (deg_le_fil le_rfl hp) hx))
    rwa [sub_add_cancel] at h2
  induction r with
  | zero => simpa using h1
  | succ r ih =>
    obtain ⟨s, hs⟩ : ∃ s : ℤ, s = r + 1 := ⟨_, rfl⟩
    rw [← hs] at ih
    have hs0 : 0 < s := by omega
    set ξ := g ρ - ρ with hξ
    have hξs : ξ ∈ fil k ρ s := by simpa using ih 0 ρ (deg_le_fil le_rfl hρ)
    have hD (m y) (hy : y ∈ fil k ρ m) : (s : k) • (g y - y) + ⁅ξ, y⁆ ∈ fil k ρ (m + s + 1) := by
      refine fil_induction (fun y => (s : k) • (g y - y) + ⁅ξ, y⁆ ∈ fil k ρ (m + s + 1)) hy
        (fun n hn y hy => ?_) ?_ fun y y' h h' => ?_
      · have h2 := hg ρ y
        rw [mem_deg.1 hy, map_smul] at h2
        have h3 : (s : k) • (g y - y) + ⁅ξ, y⁆ =
            -(⁅ρ, g y - y⁆ - ((n + s : ℤ) : k) • (g y - y)) - ⁅ξ, g y - y⁆ := by
          simp only [hξ, lie_sub, sub_lie, mem_deg.1 hy, ← h2, Int.cast_add, add_smul, smul_sub]
          abel
        have h4 := ih n y (deg_le_fil le_rfl hy)
        rw [h3]
        exact sub_mem (neg_mem (fil_anti (by omega) (lie_sub_smul_mem h4)))
          (fil_anti (by omega) (lie_mem_fil hξs h4))
      · rw [map_zero, sub_zero, smul_zero, lie_zero, add_zero]
        exact zero_mem _
      · rw [map_add, lie_add, add_sub_add_comm, smul_add, add_add_add_comm]
        exact add_mem h h'
    have hE (m y) (hy : y ∈ fil k ρ m) : ⁅T ξ, y⁆ ∈ fil k ρ (m + s) := by
      have h2 : ⁅T ξ, y⁆ = T ((s : k) • (g y - y) + ⁅ξ, y⁆) -
          ((s : k) • (g (T y) - T y) + ⁅ξ, T y⁆) := by
        rw [map_add, hT, map_smul, map_sub T (g y) y, hgT]
        abel
      rw [h2]
      exact sub_mem (fil_anti (by omega) (hTm _ _ (hD m y hy)))
        (fil_anti (by omega) (hD _ _ (hTm m y hy)))
    have hη : T ξ ∈ fil k ρ s := by
      obtain ⟨η, h2, h3⟩ := exists_leading (hTm _ _ hξs)
      rw [sub_add_cancel] at h3
      have h4 : η = 0 := hK _ (by omega) η h2 fun i => by
        refine eq_zero_of_mem (lie_mem_deg h2 (hf i)) ?_
        have h5 := sub_mem (hE (-1) (f i) (deg_le_fil le_rfl (hf i)))
          (fil_anti (by omega) (lie_mem_fil h3 (deg_le_fil le_rfl (hf i))))
        rw [← sub_lie, sub_sub_cancel] at h5
        exact fil_anti (by omega) h5
      rwa [h4, sub_zero] at h3
    have hξ' : ξ ∈ fil k ρ (s + 1) := by
      obtain ⟨ξ', h2, h3⟩ := exists_leading hξs
      have h4 : ξ' = 0 := hL _ hs0 ξ' h2 (by
        refine eq_zero_of_mem (lie_mem_deg hp h2) ?_
        have h5 := sub_mem (sub_mem hη (hTp _ _ hξs))
          (fil_anti (by omega) (lie_mem_fil (deg_le_fil le_rfl hp) h3))
        rw [sub_sub_cancel, ← lie_sub, sub_sub_cancel] at h5
        exact fil_anti (by omega) h5)
      rwa [h4, sub_zero] at h3
    intro m x hx
    have h2 := sub_mem (hD m x hx) (fil_anti (by omega) (lie_mem_fil hξ' hx))
    rw [add_sub_cancel_right] at h2
    have h3 : (s : k) ≠ 0 := Int.cast_ne_zero.2 hs0.ne'
    exact fil_anti (by push_cast; omega) ((Submodule.smul_mem_iff _ h3).1 h2)

end ComplementaryLemmas.PrincipalFiltration
