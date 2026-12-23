import Canon.Braid.PlaneConfiguration
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Erasing and adjoining the last strand of a pure braid

## Main definitions

* `Braid.ConfigPureBraidGroup.eraseStrand m`: forgetting the last point.
* `Braid.ConfigPureBraidGroup.adjoinStrand m`: adding a point to the right of all the others.
* `Braid.ConfigPureBraidGroup.fibreHom m`: the last point moving in the punctured plane.
* `Braid.ConfigPureBraidGroup.strandSubgroup n k`: the braids in which one strand moves among
  those to its left.
* `Group.IsIteratedFreeSemidirect n G`: iterated semidirect products of free groups.
-/

open Function MulOpposite

noncomputable section

namespace Braid

namespace ConfigPureBraidGroup

/-- Forgetting the last point of a configuration. -/
def eraseLast (m : ℕ) :
    C(TopCat.configurationSpace (Fin (m + 1)) ℂ, TopCat.configurationSpace (Fin m) ℂ) :=
  ⟨fun w => ⟨w.1 ∘ Fin.castSucc, w.2.comp (Fin.castSucc_injective m)⟩,
    UnorderedConfigurationSpace.continuous_tuple fun i =>
      UnorderedConfigurationSpace.continuous_entry (Fin.castSucc i)⟩

/-- A point to the right of `m` points: `m + 1`, pushed to the right by as much as their real
parts exceed `m`. -/
def rightPoint {m : ℕ} (z : Fin m → ℂ) : ℂ :=
  ((m + 1 + ∑ i, max ((z i).re - m) 0 : ℝ) : ℂ)

theorem re_lt_rightPoint {m : ℕ} (z : Fin m → ℂ) (i : Fin m) :
    (z i).re < (rightPoint z).re := by
  rw [rightPoint, Complex.ofReal_re]
  have h := Finset.single_le_sum (f := fun i => max ((z i).re - m) 0)
    (fun i _ => le_max_right _ _) (Finset.mem_univ i)
  linarith [le_max_left ((z i).re - m) 0]

theorem snoc_injective {m : ℕ} {z : Fin m → ℂ} (hz : Injective z) {w : ℂ} (hw : ∀ i, z i ≠ w) :
    Injective (Fin.snoc z w : Fin (m + 1) → ℂ) := fun a b h => by
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => rfl
    | cast b => exact absurd (by simpa using h.symm) (hw b)
  | cast a =>
    induction b using Fin.lastCases with
    | last => exact absurd (by simpa using h) (hw a)
    | cast b => exact congrArg Fin.castSucc (hz (by simpa using h))

/-- Adjoining a point to the right of all the others. -/
def adjoinRight (m : ℕ) :
    C(TopCat.configurationSpace (Fin m) ℂ, TopCat.configurationSpace (Fin (m + 1)) ℂ) :=
  ⟨fun w => ⟨Fin.snoc w.1 (rightPoint w.1), snoc_injective w.2 fun i h =>
      (re_lt_rightPoint w.1 i).ne (congrArg Complex.re h)⟩,
    UnorderedConfigurationSpace.continuous_tuple fun i => by
      induction i using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, rightPoint]
        exact Complex.continuous_ofReal.comp (continuous_const.add (continuous_finsetSum _
          fun i _ => ((Complex.continuous_re.comp
            (UnorderedConfigurationSpace.continuous_entry i)).sub continuous_const).max
              continuous_const))
      | cast i =>
        simp only [Fin.snoc_castSucc]
        exact UnorderedConfigurationSpace.continuous_entry i⟩

theorem adjoinRight_orderedBase (m : ℕ) : adjoinRight m (orderedBase m) = orderedBase (m + 1) := by
  refine Subtype.ext (funext fun i => ?_)
  induction i using Fin.lastCases with
  | last =>
    have : ∀ i : Fin m, max ((slot i).re - m) 0 = 0 := fun i => max_eq_right (by
      have h : ((i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast i.2
      simp only [slot, Complex.add_re, Complex.natCast_re, Complex.one_re]
      linarith)
    show (Fin.snoc _ _ : Fin (m + 1) → ℂ) _ = _
    have h0 : rightPoint (fun k : Fin m => slot k) = slot m := by
      rw [rightPoint, Finset.sum_eq_zero fun i _ => this i]
      simp [slot]
    simpa [orderedBase] using h0
  | cast i =>
    show (Fin.snoc _ _ : Fin (m + 1) → ℂ) _ = _
    simp [orderedBase]

/-- Erasing the last strand of a pure braid: the homomorphism `P_{m+1} → P_m` induced by
forgetting the last point.

See more: cdm-vassiliev-book p.361
See more: standard textbooks -/
def eraseStrand (m : ℕ) : ConfigPureBraidGroup (m + 1) →* ConfigPureBraidGroup m :=
  MonoidHom.op (FundamentalGroup.mapOfEq (eraseLast m)
    (show eraseLast m (orderedBase (m + 1)) = orderedBase m from rfl))

/-- Adjoining a straight strand on the right: the homomorphism `P_m → P_{m+1}` induced by the
map of configurations that adds a point whose real part exceeds all the others. For a loop that
stays to the left of the point `m + 1` the new strand can be taken constant at `m + 1`.

See more: cdm-vassiliev-book p.361
See more: standard textbooks
Convention: the new strand is the last one; it is pushed to the right where the others would meet it, so that the map is defined on every loop. -/
def adjoinStrand (m : ℕ) : ConfigPureBraidGroup m →* ConfigPureBraidGroup (m + 1) :=
  MonoidHom.op (FundamentalGroup.mapOfEq (adjoinRight m) (adjoinRight_orderedBase m))

/-- The complement of the points `1, …, m` in the plane: where the last strand of a braid whose
other strands are vertical may move.

See more: cdm-vassiliev-book p.361
Convention: the removed points are the natural numbers `1, …, m` on the real line. -/
def puncturesCompl (m : ℕ) : Set ℂ := {w | ∀ k : Fin m, ((k : ℕ) : ℂ) + 1 ≠ w}

/-- The plane without the points `1, …, m`: the fibre of forgetting the last point over
`(1, …, m)`.

See more: cdm-vassiliev-book p.361
Convention: the removed points are the natural numbers `1, …, m` on the real line. -/
abbrev PuncturedPlane (m : ℕ) : Type := puncturesCompl m

theorem PuncturedPlane.slot_ne {m : ℕ} (w : PuncturedPlane m) (k : Fin m) : slot k ≠ w.1 :=
  w.2 k

/-- The base point `m + 1` of the punctured plane.

See more: cdm-vassiliev-book p.361
Convention: the base point is the natural number `m + 1`, the place of the last strand. -/
def fibreBase (m : ℕ) : PuncturedPlane m :=
  ⟨(m : ℂ) + 1, fun k h => k.2.ne (slot_injective h)⟩

/-- The fibre inclusion `w ↦ (1, …, m, w)`. -/
def fibreIncl (m : ℕ) : C(PuncturedPlane m, TopCat.configurationSpace (Fin (m + 1)) ℂ) :=
  ⟨fun w => ⟨Fin.snoc (fun k : Fin m => slot k) w.1,
      snoc_injective (slot_injective.comp Fin.val_injective) (PuncturedPlane.slot_ne w)⟩,
    UnorderedConfigurationSpace.continuous_tuple fun i => by
      induction i using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact continuous_subtype_val
      | cast i => simp only [Fin.snoc_castSucc]; exact continuous_const⟩

theorem fibreIncl_fibreBase (m : ℕ) : fibreIncl m (fibreBase m) = orderedBase (m + 1) := by
  refine Subtype.ext (funext fun i => ?_)
  induction i using Fin.lastCases with
  | last =>
    show (Fin.snoc (fun k : Fin m => slot k) (slot m) : Fin (m + 1) → ℂ) _ = _
    simp [orderedBase]
  | cast i =>
    show (Fin.snoc (fun k : Fin m => slot k) (slot m) : Fin (m + 1) → ℂ) _ = _
    simp [orderedBase]

/-- The homomorphism `π₁(ℂ ∖ {1, …, m}, m + 1) → P_{m+1}` induced by `w ↦ (1, …, m, w)`: the
first `m` strands are straight and the last one follows the loop.

See more: cdm-vassiliev-book p.361
Convention: loops are multiplied by concatenation, the left factor first. -/
def fibreHom (m : ℕ) :
    (FundamentalGroup (PuncturedPlane m) (fibreBase m))ᵐᵒᵖ →* ConfigPureBraidGroup (m + 1) :=
  MonoidHom.op (FundamentalGroup.mapOfEq (fibreIncl m) (fibreIncl_fibreBase m))

/-- For `k : Fin n`, the pure braids on `n` strands that can be made straight except for the
strand `k + 1`, which moves among the strands to its left: the image in `P_n` of the kernel of
`P_{k+1} → P_k` under adjoining strands.

See more: cdm-vassiliev-book p.362
Convention: `k` counts from `0`, so this is the subgroup `F_k` of the source, trivial for `k = 0`. -/
def strandSubgroup : ∀ n : ℕ, Fin n → Subgroup (ConfigPureBraidGroup n)
  | 0, k => k.elim0
  | n + 1, k => Fin.lastCases (fibreHom n).range
      (fun i => (strandSubgroup n i).map (adjoinStrand n)) k

end ConfigPureBraidGroup

end Braid

/-- `Group.IsIteratedFreeSemidirect n G`: the group `G` is an iterated semidirect product
`F_{n-1} ⋊ (F_{n-2} ⋊ (⋯ ⋊ F_1))` of free groups of ranks `n - 1, …, 1`, for some actions; for
`n ≤ 1` it is trivial.

See more: cdm-vassiliev-book p.362
Convention: the empty product, for `n = 0` and `n = 1`, is the trivial group. -/
def Group.IsIteratedFreeSemidirect : ℕ → ∀ (G : Type) [Group G], Prop
  | 0, G, _ => Subsingleton G
  | 1, G, _ => Subsingleton G
  | n + 2, G, _ => ∃ (H : Type) (_ : Group H) (φ : H →* MulAut (FreeGroup (Fin (n + 1)))),
      Group.IsIteratedFreeSemidirect (n + 1) H ∧
        Nonempty (G ≃* FreeGroup (Fin (n + 1)) ⋊[φ] H)
