/-
Pure braids that may be removed from every list of bands.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.BraidMaps
import Canon.Other.Proofs.Lemmas.FiniteType.BandCalculus.TreeSubgroup

/-!
# Removable braids

The pure braids which on every list of bands replace the identity form normal subgroups of the
braid groups, closed under straight strands.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.removable`: the subgroups.
* `FiniteTypeFoundations.LinkedRings.ascend`: the braid which moves braids one place to the right.
-/

open CategoryTheory MonoidalCategory
open Canon (BraidGroup)
open Canon.BraidGroup (toPerm σ natGen inclusion shift)

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}

/-- Replacement beside an object on the right. -/
theorem SlotEq.whiskerRight {X Y : C} {x y : X ⟶ Y} (h : SlotEq Ψ x y) (W : C) :
    SlotEq Ψ (x ▷ W) (y ▷ W) := by
  have key : ∀ u : X ⟶ Y, u ▷ W = (𝟙 (X ⊗ W) ⊗≫ 𝟙 ((𝟙_ C ⊗ X) ⊗ W)) ≫
      (𝟙_ C ◁ u) ▷ W ≫ (𝟙 ((𝟙_ C ⊗ Y) ⊗ W) ⊗≫ 𝟙 (Y ⊗ W)) := fun u => by monoidal
  rw [key, key]
  exact h.frame _ _ _ _

variable [BraidedCategory C]

variable (Ψ) in
/-- The pure braids which replace the identity on every list of bands. -/
def removable (n : ℕ) : Subgroup (BraidGroup n) where
  carrier := {x | toPerm x = 1 ∧ ∀ L : List C, L.length = n → SlotEq Ψ (pureMap x L) (𝟙 _)}
  one_mem' := ⟨map_one _, fun L hL => .of_eq (pureMap_one hL)⟩
  mul_mem' := fun {x y} hx hy => ⟨by rw [map_mul, hx.1, hy.1, mul_one], fun L hL =>
    (SlotEq.of_eq (pureMap_mul hx.1 hy.1 hL)).trans
      (((hy.2 L hL).comp (hx.2 L hL)).trans (.of_eq (Category.comp_id _)))⟩
  inv_mem' := fun {x} hx => ⟨by rw [map_inv, hx.1, inv_one], fun L hL => by
    have h := ((hx.2 L hL).comp_right (pureMap x⁻¹ L)).symm
    rwa [(pureMap_comp_inv hx.1 hL).1, Category.id_comp] at h⟩

theorem mem_removable {n : ℕ} {x : BraidGroup n} : x ∈ removable Ψ n ↔
    toPerm x = 1 ∧ ∀ L : List C, L.length = n → SlotEq Ψ (pureMap x L) (𝟙 _) :=
  Iff.rfl

instance removable_normal (n : ℕ) : (removable Ψ n).Normal := by
  refine ⟨fun x hx u => ⟨(MonoidHom.normal_ker _).conj_mem _ hx.1 u, fun L hL => ?_⟩⟩
  obtain ⟨M, f, hM, hf⟩ := exists_crosses u⁻¹ hL
  obtain ⟨g, hg, hfg, -⟩ := hf.exists_inv hM
  rw [inv_inv] at hg
  have h := (hf.mul (crosses_pureMap hx.1 hM)).mul hg
  rw [← mul_assoc] at h
  rw [h.pureMap_eq]
  exact (((hx.2 M hM).comp_left f).comp_right g).trans (.of_eq (by simpa using hfg))

/-- Straight strands after keep a braid removable. -/
theorem inclusion_mem_removable : ∀ {m N : ℕ} (h : m ≤ N) {x : BraidGroup m},
    x ∈ removable Ψ m → inclusion h x ∈ removable Ψ N := by
  intro m N h
  induction h with
  | refl => intro x hx; rwa [Canon.BraidGroup.inclusion_le_refl]
  | @step N h ih =>
    intro x hx
    rw [← Canon.BraidGroup.inclusion_inclusion h N.le_succ]
    obtain ⟨hp, he⟩ := ih hx
    refine ⟨Canon.BraidGroup.toPerm_inclusion _ _ hp, fun L' hL' => ?_⟩
    obtain ⟨L, t, rfl⟩ := (List.eq_nil_or_concat' L').resolve_left (by rintro rfl; simp at hL')
    have hL : L.length = N := by simpa using hL'
    rw [((crosses_pureMap hp hL).append_last t).pureMap_eq]
    exact ((((he L hL).whiskerRight t).comp_right _).comp_left _).trans
      (.of_eq (by simp))

/-! ### Moving braids to the right -/

/-- The braid which carries a braid one place to the right, `σ 0 σ 1 ⋯`. -/
def ascend : ∀ N, BraidGroup (N + 1)
  | 0 => 1
  | N + 1 => inclusion (N + 1).le_succ (ascend N) * natGen (N + 2) N

theorem ascend_mul_natGen : ∀ (N i : ℕ), i + 1 < N →
    ascend N * natGen (N + 1) i = natGen (N + 1) (i + 1) * ascend N
  | 0, _, h => absurd h (by omega)
  | N + 1, i, h => by
    rcases Nat.lt_or_ge (i + 1) N with h' | h'
    · rw [ascend, mul_assoc,
        ← (Canon.BraidGroup.commute_natGen (n := N + 2) (Or.inl (show i + 2 ≤ N by omega))).eq,
        ← mul_assoc, ← Canon.BraidGroup.inclusion_natGen (N + 1).le_succ
          (show i < N + 1 - 1 by omega), ← map_mul, ascend_mul_natGen N i h', map_mul,
        Canon.BraidGroup.inclusion_natGen (N + 1).le_succ (show i + 1 < N + 1 - 1 by omega),
        mul_assoc]
    · obtain rfl : N = i + 1 := by omega
      have hc : Commute (inclusion (show i + 1 ≤ i + 3 by omega) (ascend i))
          (natGen (i + 3) (i + 1)) :=
        Canon.BraidGroup.commute_inclusion _
          (fun a ha => Canon.BraidGroup.commute_natGen (Or.inl (by omega))) _
      have hb := Canon.BraidGroup.natGen_braid (n := i + 3) (i := i) (by omega)
      rw [ascend, ascend, map_mul,
        Canon.BraidGroup.inclusion_natGen (i + 2).le_succ (show i < i + 2 - 1 by omega),
        Canon.BraidGroup.inclusion_inclusion]
      simp only [mul_assoc] at hb ⊢
      rw [hb, ← mul_assoc, hc.eq, mul_assoc]

/-- Conjugation by `ascend` moves a shifted braid one place further. -/
theorem shift_succ_eq_conj {k m N : ℕ} (h : k + m ≤ N) (h' : k + 1 + m ≤ N + 1)
    (x : BraidGroup m) : shift (k + 1) h' x =
      ascend N * inclusion N.le_succ (shift k h x) * (ascend N)⁻¹ := by
  suffices e : shift (k + 1) h' = (MulAut.conj (ascend N)).toMonoidHom.comp
      ((inclusion N.le_succ).comp (shift k h)) from DFunLike.congr_fun e x
  refine Canon.BraidGroup.hom_ext fun i => ?_
  have hi := i.isLt
  rw [← Canon.BraidGroup.natGen_of_lt hi, Canon.BraidGroup.shift_natGen _ hi,
    MonoidHom.comp_apply, MonoidHom.comp_apply, Canon.BraidGroup.shift_natGen _ hi,
    Canon.BraidGroup.inclusion_natGen N.le_succ (show k + i < N - 1 by omega)]
  show _ = ascend N * _ * _
  rw [ascend_mul_natGen N (k + i) (by omega), mul_inv_cancel_right,
    show k + i + 1 = k + 1 + i by omega]

/-- Straight strands before keep a braid removable. -/
theorem shift_mem_removable : ∀ {k m N : ℕ} (h : k + m ≤ N) {x : BraidGroup m},
    x ∈ removable Ψ m → shift k h x ∈ removable Ψ N
  | 0, m, N, h, x, hx => by
    rw [show shift 0 h x = inclusion (show m ≤ N by omega) x from
      DFunLike.congr_fun (Canon.BraidGroup.hom_ext fun i => by simp) x]
    exact inclusion_mem_removable _ hx
  | k + 1, m, 0, h, x, hx => absurd h (by omega)
  | k + 1, m, N + 1, h, x, hx => by
    rw [shift_succ_eq_conj (show k + m ≤ N by omega) h]
    exact (removable_normal _).conj_mem _
      (inclusion_mem_removable _ (shift_mem_removable _ hx)) _

end FiniteTypeFoundations.LinkedRings

end
