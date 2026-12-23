/-
A cocycle with values in the permutations of five letters on the complement of the six cores of
the flat Y-clasper.
-/
import Canon.Lemmas.Clasper.CoreArrangement
import Canon.Lemmas.FundamentalGroup.CocyclePatch
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Fintype

/-!
# A representation of the group of the six cores

The six cores of the flat Y-clasper are read as a diagram in the plane, the wall of a core being
the set of the points straight below it.  A wall carries the element of the permutations of five
letters by which a path that crosses it is multiplied: at the node the arc of the core of slot
`k` inside the circle of the slot before it carries another element than the arc outside it.
The elements are those of a representation onto the alternating group of five letters which
kills the parallels of the six cores after one twist at each leaf, as for the Poincaré homology
sphere.

The cocycle is patched (`VanKampen.exists_isCocycleOn_iUnion`) from the regions which meet no
wall, one wall, or two crossing walls.

## Main definitions and results

* `Clasper.arcLetter`, `Clasper.underLetter`: the elements carried by the walls.
* `Clasper.Patch`, `Clasper.patchSet`, `Clasper.patchValue`: the regions and their functions.
* `Clasper.iUnion_patchSet`: the regions cover exactly the complement of the six cores.
* `Clasper.exists_isCocycleOn_coreComplement`: the cocycle.
-/

open Set Filter Topology

noncomputable section

namespace Clasper

/-! ### The letters -/

/-- The element carried by the leaf of slot `k` and by the arc of the core of the node at slot
`k` outside the circle of the slot before it. -/
def arcLetter : Fin 3 → Equiv.Perm (Fin 5) :=
  ![⟨![1, 2, 3, 4, 0], ![4, 0, 1, 2, 3], by decide, by decide⟩,
    ⟨![1, 3, 0, 4, 2], ![2, 0, 4, 1, 3], by decide, by decide⟩,
    ⟨![3, 2, 0, 4, 1], ![2, 4, 1, 0, 3], by decide, by decide⟩]

/-- The element carried by the arc of the core of the node at slot `k` inside the circle of the
slot before it. -/
def underLetter (k : Fin 3) : Equiv.Perm (Fin 5) :=
  (arcLetter (k - 1))⁻¹ * arcLetter k * arcLetter (k - 1)

/-- The relation at a crossing where the arc over is the outer one. -/
theorem arcLetter_crossing (k : Fin 3) :
    arcLetter (k + 1) * arcLetter k = arcLetter k * underLetter (k + 1) := by
  rw [underLetter, add_sub_cancel_right]
  group

/-- The relation at a crossing where the arc over is the inner one. -/
theorem underLetter_crossing (k : Fin 3) :
    arcLetter (k + 1) * underLetter k = underLetter k * underLetter (k + 1) := by
  revert k
  decide

/-- The product along the parallel of a core at the node is trivial. -/
theorem letter_parallel (k : Fin 3) :
    (arcLetter k)⁻¹ * underLetter (k - 1) * (arcLetter (k - 1))⁻¹ = 1 := by
  revert k
  decide

/-- The element of an outer arc is not trivial. -/
theorem arcLetter_ne_one (k : Fin 3) : arcLetter k ≠ 1 := by
  revert k
  decide

/-! ### The walls and the regions -/

/-- A point is on the wall of a core if it is straight below it or on it. -/
def OnWall (x : Fin 3 × Bool) (p : ℝ × ℂ) : Prop :=
  (wallLevel x p).re = 0 ∧ (wallLevel x p).im ≤ 0

/-- A point is not straight above a core and not on it. -/
def IsUnder (x : Fin 3 × Bool) (p : ℝ × ℂ) : Prop :=
  (wallLevel x p).re ≠ 0 ∨ (wallLevel x p).im < 0

/-- A point on no wall and not straight above a core is off the cylinder of the core. -/
theorem re_ne_zero_of_isUnder {x : Fin 3 × Bool} {p : ℝ × ℂ} (h : IsUnder x p)
    (h' : ¬ OnWall x p) : (wallLevel x p).re ≠ 0 :=
  h.elim id fun him hre => h' ⟨hre, him.le⟩

open Classical in
/-- The side of the cylinder of a core on which a point lies: `true` inside. -/
def side (x : Fin 3 × Bool) (p : ℝ × ℂ) : Bool := decide ((wallLevel x p).re < 0)

/-- Inside the cylinder the side is `true`. -/
theorem side_of_neg {x : Fin 3 × Bool} {p : ℝ × ℂ} (h : (wallLevel x p).re < 0) :
    side x p = true := decide_eq_true h

/-- Outside the open cylinder the side is `false`. -/
theorem side_of_nonneg {x : Fin 3 × Bool} {p : ℝ × ℂ} (h : 0 ≤ (wallLevel x p).re) :
    side x p = false := decide_eq_false (not_lt.2 h)

/-- Off the cylinder the side is locally constant. -/
theorem eventually_side_eq {x : Fin 3 × Bool} {p : ℝ × ℂ} (h : (wallLevel x p).re ≠ 0) :
    ∀ᶠ q in 𝓝 p, side x q = side x p := by
  have hc : Continuous fun q => (wallLevel x q).re :=
    Complex.continuous_re.comp (continuous_wallLevel x)
  rcases h.lt_or_gt with h | h
  · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with q hq
    rw [side_of_neg hq, side_of_neg h]
  · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with q hq
    rw [side_of_nonneg (le_of_lt hq), side_of_nonneg h.le]

/-- The regions: off the walls, about one wall, about a crossing of two cores at the node (the
first over the second), about the crossing of the cores at the two ends of an edge. -/
inductive Patch : Type
  | free
  | wall (x : Fin 3 × Bool)
  | crossing (k : Fin 3)
  | clasp (k : Fin 3)
  deriving DecidableEq, Fintype

/-- The walls which a region may meet. -/
def Patch.support : Patch → Finset (Fin 3 × Bool)
  | .free => ∅
  | .wall x => {x}
  | .crossing k => {(k, false), (k + 1, false)}
  | .clasp k => {(k, false), (k, true)}

/-- The condition on the circle before a slot which makes the letter constant on a region. -/
def Patch.Guard : Patch → ℝ × ℂ → Prop
  | .free, _ => True
  | .wall (k, false), p => (wallLevel (k - 1, false) p).re ≠ 0
  | .wall (_, true), _ => True
  | .crossing k, p => (wallLevel (k - 1, false) p).re ≠ 0
  | .clasp k, p => 0 < (wallLevel (k - 1, false) p).re

/-- The set of a region: under the cores of its walls, off the other walls, with the guard. -/
def patchSet (i : Patch) : Set (ℝ × ℂ) :=
  {p | (∀ x ∈ i.support, IsUnder x p) ∧ (∀ x ∉ i.support, ¬ OnWall x p) ∧ i.Guard p}

/-- The letter of the core at the node of slot `k` at a point. -/
def nodeLetter (k : Fin 3) (p : ℝ × ℂ) : Equiv.Perm (Fin 5) :=
  bif side (k - 1, false) p then underLetter k else arcLetter k

/-- The function of a region. -/
def patchValue : Patch → ℝ × ℂ → Equiv.Perm (Fin 5)
  | .free, _ => 1
  | .wall (k, false), p => bif side (k, false) p then nodeLetter k p else 1
  | .wall (k, true), p => bif side (k, true) p then arcLetter k else 1
  | .crossing k, p => (bif side (k + 1, false) p then arcLetter (k + 1) else 1) *
      bif side (k, false) p then nodeLetter k p else 1
  | .clasp k, p => (bif side (k, true) p then arcLetter k else 1) *
      bif side (k, false) p then arcLetter k else 1

/-- The set of a region is open. -/
theorem isOpen_patchSet (i : Patch) : IsOpen (patchSet i) := by
  have hre : ∀ x, Continuous fun p => (wallLevel x p).re := fun x =>
    Complex.continuous_re.comp (continuous_wallLevel x)
  have him : ∀ x, Continuous fun p => (wallLevel x p).im := fun x =>
    Complex.continuous_im.comp (continuous_wallLevel x)
  have hW : ∀ x, IsClosed {p | OnWall x p} := fun x =>
    (isClosed_eq (hre x) continuous_const).inter (isClosed_le (him x) continuous_const)
  have hU : ∀ x, IsOpen {p | IsUnder x p} := fun x =>
    (isOpen_ne_fun (hre x) continuous_const).union (isOpen_lt (him x) continuous_const)
  have hG : IsOpen {p | i.Guard p} := by
    match i with
    | .free => exact isOpen_univ
    | .wall (k, false) => exact isOpen_ne_fun (hre _) continuous_const
    | .wall (_, true) => exact isOpen_univ
    | .crossing k => exact isOpen_ne_fun (hre _) continuous_const
    | .clasp k => exact isOpen_lt continuous_const (hre _)
  have h : patchSet i = ((⋂ x ∈ i.support, {p | IsUnder x p}) ∩
      ⋂ x ∈ i.supportᶜ, {p | OnWall x p}ᶜ) ∩ {p | i.Guard p} := by
    ext p
    simp only [patchSet, mem_inter_iff, mem_iInter, Finset.mem_compl, mem_compl_iff, mem_ofPred_eq,
      and_assoc]
  rw [h]
  exact ((isOpen_biInter_finset fun x _ => hU x).inter
    (isOpen_biInter_finset fun x _ => (hW x).isOpen_compl)).inter hG

/-- On a wall, in the set of a region, the wall belongs to the region. -/
theorem mem_support_of_onWall {i : Patch} {p : ℝ × ℂ} (hi : p ∈ patchSet i) {x : Fin 3 × Bool}
    (hx : OnWall x p) : x ∈ i.support :=
  by_contra fun h => hi.2.1 x h hx

/-- Where a region meets none of its walls its function is locally constant. -/
theorem eventually_patchValue_eq {i : Patch} {p : ℝ × ℂ} (hi : p ∈ patchSet i)
    (hoff : ∀ x ∈ i.support, ¬ OnWall x p) :
    ∀ᶠ q in 𝓝 p, patchValue i q = patchValue i p := by
  have hs : ∀ x ∈ i.support, ∀ᶠ q in 𝓝 p, side x q = side x p := fun x hx =>
    eventually_side_eq (re_ne_zero_of_isUnder (hi.1 x hx) (hoff x hx))
  match i with
  | .free => exact Eventually.of_forall fun _ => rfl
  | .wall (k, false) =>
    filter_upwards [hs (k, false) (by simp [Patch.support]), eventually_side_eq hi.2.2] with q h1 h2
    simp only [patchValue, nodeLetter, h1, h2]
  | .wall (k, true) =>
    filter_upwards [hs (k, true) (by simp [Patch.support])] with q h1
    simp only [patchValue, h1]
  | .crossing k =>
    filter_upwards [hs (k, false) (by simp [Patch.support]),
      hs (k + 1, false) (by simp [Patch.support]), eventually_side_eq hi.2.2] with q h1 h2 h3
    simp only [patchValue, nodeLetter, h1, h2, h3]
  | .clasp k =>
    filter_upwards [hs (k, false) (by simp [Patch.support]),
      hs (k, true) (by simp [Patch.support])] with q h1 h2
    simp only [patchValue, h1, h2]

/-- Two regions whose walls contain two given walls are the same. -/
theorem Patch.eq_of_pair {i j : Patch} {x y : Fin 3 × Bool} (h : x ≠ y) (hxi : x ∈ i.support)
    (hyi : y ∈ i.support) (hxj : x ∈ j.support) (hyj : y ∈ j.support) : i = j := by
  revert i j x y
  decide

/-- On a wall, where a region meets no other wall, its function is the function of the wall up to
a locally constant factor on the left. -/
theorem eventually_quotient_wall {i : Patch} {p : ℝ × ℂ} (hi : p ∈ patchSet i)
    {x : Fin 3 × Bool} (hx : x ∈ i.support) (hon : OnWall x p)
    (hoff : ∀ y ∈ i.support, y ≠ x → ¬ OnWall y p) :
    ∀ᶠ q in 𝓝 p,
      patchValue i q * (patchValue (.wall x) q)⁻¹ = patchValue i p *
          (patchValue (.wall x) p)⁻¹ := by
  match i with
  | .free => simp [Patch.support] at hx
  | .wall y =>
    simp only [Patch.support, Finset.mem_singleton] at hx
    subst hx
    exact Eventually.of_forall fun q => by simp
  | .crossing k =>
    simp only [Patch.support, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · have h1 := eventually_side_eq (re_ne_zero_of_isUnder
        (hi.1 (k + 1, false) (by simp [Patch.support]))
        (hoff (k + 1, false) (by simp [Patch.support]) (by simp)))
      filter_upwards [h1] with q h1
      simp only [patchValue, mul_inv_cancel_right, h1]
    · have h1 := eventually_side_eq (re_ne_zero_of_isUnder
        (hi.1 (k, false) (by simp [Patch.support]))
        (hoff (k, false) (by simp [Patch.support]) (by simp)))
      filter_upwards [h1, eventually_side_eq hi.2.2] with q h1 h2
      simp only [patchValue, nodeLetter, add_sub_cancel_right, h1, h2]
      cases side (k + 1, false) q <;> cases side (k + 1, false) p <;> cases side (k, false) p <;>
        cases side (k - 1, false) p <;> simp <;>
        first
          | rw [arcLetter_crossing, mul_inv_cancel_right]
          | rw [underLetter_crossing, mul_inv_cancel_right]
  | .clasp k =>
    simp only [Patch.support, Finset.mem_insert, Finset.mem_singleton] at hx
    have hg : ∀ᶠ q in 𝓝 p, side (k - 1, false) q = false := by
      filter_upwards [eventually_side_eq hi.2.2.ne'] with q hq
      rw [hq, side_of_nonneg hi.2.2.le]
    rcases hx with rfl | rfl
    · have h1 := eventually_side_eq (re_ne_zero_of_isUnder
        (hi.1 (k, true) (by simp [Patch.support]))
        (hoff (k, true) (by simp [Patch.support]) (by simp)))
      filter_upwards [h1, hg] with q h1 h2
      simp only [patchValue, nodeLetter, h1, h2, side_of_nonneg hi.2.2.le, cond_false,
        mul_inv_cancel_right]
    · have h1 := eventually_side_eq (re_ne_zero_of_isUnder
        (hi.1 (k, false) (by simp [Patch.support]))
        (hoff (k, false) (by simp [Patch.support]) (by simp)))
      filter_upwards [h1] with q h1
      simp only [patchValue, h1]
      cases side (k, true) q <;> cases side (k, true) p <;> cases side (k, false) p <;> simp

/-- The quotient of the functions of two regions is locally constant on their overlap. -/
theorem eventually_quotient_patchValue (i j : Patch) (p : ℝ × ℂ)
    (hp : p ∈ patchSet i ∩ patchSet j) :
    ∀ᶠ q in 𝓝 p,
      patchValue j q * (patchValue i q)⁻¹ = patchValue j p * (patchValue i p)⁻¹ := by
  obtain ⟨hi, hj⟩ := hp
  rcases eq_or_ne i j with rfl | hij
  · exact Eventually.of_forall fun q => by simp
  by_cases hone : ∃ x, OnWall x p
  · obtain ⟨x, hx⟩ := hone
    have huniq : ∀ y, OnWall y p → y = x := fun y hy =>
      by_contra fun hne => hij (Patch.eq_of_pair hne (mem_support_of_onWall hi hy)
        (mem_support_of_onWall hi hx) (mem_support_of_onWall hj hy)
        (mem_support_of_onWall hj hx))
    filter_upwards [eventually_quotient_wall hi (mem_support_of_onWall hi hx) hx
        fun y _ hne hy => hne (huniq y hy),
      eventually_quotient_wall hj (mem_support_of_onWall hj hx) hx
        fun y _ hne hy => hne (huniq y hy)] with q h1 h2
    have e : ∀ a b c : Equiv.Perm (Fin 5), a * b⁻¹ = a * c⁻¹ * (b * c⁻¹)⁻¹ := fun a b c => by
      group
    rw [e (patchValue j q) _ (patchValue (.wall x) q), h1, h2,
      ← e]
  · rw [not_exists] at hone
    filter_upwards [eventually_patchValue_eq hi fun x _ => hone x,
      eventually_patchValue_eq hj fun x _ => hone x] with q h1 h2
    rw [h1, h2]

private theorem slot_cases : ∀ k j : Fin 3, k - 1 ≠ k ∧ k + 2 = k - 1 ∧ k - 1 + 1 = k ∧
    (j ≠ k → j ≠ k + 1 → j = k - 1) ∧ (j ≠ k → j = k + 1 ∨ k = j + 1) := by
  decide

/-- **The regions cover exactly the complement of the six cores.** -/
theorem iUnion_patchSet : (⋃ i, patchSet i) = {p | ∀ x, wallLevel x p ≠ 0} := by
  ext p
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi⟩ x h0
    have hx : x ∈ i.support :=
      mem_support_of_onWall hi ⟨by simp [h0], by simp [h0]⟩
    rcases hi.1 x hx with h | h <;> simp [h0] at h
  · intro hp
    have hunder : ∀ x, IsUnder x p ∨ ((wallLevel x p).re = 0 ∧ 0 < (wallLevel x p).im) := by
      intro x
      rcases eq_or_ne (wallLevel x p).re 0 with hre | hre
      · rcases lt_trichotomy (wallLevel x p).im 0 with him | him | him
        · exact Or.inl (Or.inr him)
        · exact absurd (Complex.ext hre him) (hp x)
        · exact Or.inr ⟨hre, him⟩
      · exact Or.inl (Or.inl hre)
    have hon : ∀ x, OnWall x p → IsUnder x p := fun x hx =>
      (hunder x).elim id fun h => absurd h.2 (not_lt.2 hx.2)
    by_cases hleaf : ∃ k, OnWall (k, true) p
    · obtain ⟨k, hk⟩ := hleaf
      have hkre : (wallLevel (k, true) p).re ≤ 0 := hk.1.le
      have hother : ∀ y : Fin 3 × Bool, y.1 ≠ k → ¬ OnWall y p := by
        rintro ⟨j, b⟩ hne hy
        cases b
        · exact absurd hy.1 (re_wallLevel_node_pos hne hkre).ne'
        · exact absurd hy.1 (re_wallLevel_leaf_pos hne hkre).ne'
      have hprev : 0 < (wallLevel (k - 1, false) p).re :=
        re_wallLevel_node_pos (slot_cases k k).1 hkre
      by_cases hn : OnWall (k, false) p
      · refine ⟨.clasp k, fun x hx => hon x ?_, fun y hy => ?_, hprev⟩
        · simp only [Patch.support, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hn
          · exact hk
        · refine hother y fun h => hy ?_
          obtain ⟨j, b⟩ := y
          subst h
          cases b <;> simp [Patch.support]
      · refine ⟨.wall (k, true), fun x hx => hon x ?_, fun y hy => ?_, trivial⟩
        · simp only [Patch.support, Finset.mem_singleton] at hx
          exact hx ▸ hk
        · by_cases hyk : y.1 = k
          · obtain ⟨j, b⟩ := y
            subst hyk
            cases b
            · exact hn
            · simp [Patch.support] at hy
          · exact hother y hyk
    rw [not_exists] at hleaf
    by_cases hpair : ∃ k, OnWall (k, false) p ∧ OnWall (k + 1, false) p
    · obtain ⟨k, hk, hk1⟩ := hpair
      have hthird := re_wallLevel_false_ne_zero hk.1 hk1.1
      have e2 : k + 2 = k - 1 := (slot_cases k k).2.1
      rw [e2] at hthird
      refine ⟨.crossing k, fun x hx => hon x ?_, fun y hy => ?_, hthird⟩
      · simp only [Patch.support, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hk
        · exact hk1
      · obtain ⟨j, b⟩ := y
        cases b
        · have hj : j = k - 1 := by
            simp [Patch.support] at hy
            exact (slot_cases k j).2.2.2.1 hy.1 hy.2
          subst hj
          exact fun h => hthird h.1
        · exact hleaf j
    rw [not_exists] at hpair
    by_cases hone : ∃ k, OnWall (k, false) p
    · obtain ⟨k, hk⟩ := hone
      refine ⟨.wall (k, false), fun x hx => hon x ?_, fun y hy => ?_, fun hprev => ?_⟩
      · simp only [Patch.support, Finset.mem_singleton] at hx
        exact hx ▸ hk
      · obtain ⟨j, b⟩ := y
        cases b
        · intro hj
          have : j = k + 1 ∨ k = j + 1 := by
            simp [Patch.support] at hy
            exact (slot_cases k j).2.2.2.2 hy
          rcases this with rfl | rfl
          · exact hpair k ⟨hk, hj⟩
          · exact hpair j ⟨hj, hk⟩
        · exact hleaf j
      · have e : k - 1 + 1 = k := (slot_cases k k).2.2.1
        have hlt := im_wallLevel_lt_of_re_eq_zero hprev (e.symm ▸ hk.1)
        rw [e] at hlt
        exact hpair (k - 1) ⟨⟨hprev, hlt.le.trans hk.2⟩, e.symm ▸ hk⟩
    rw [not_exists] at hone
    refine ⟨.free, fun x hx => by simp [Patch.support] at hx, fun y _ => ?_, trivial⟩
    obtain ⟨j, b⟩ := y
    cases b
    · exact hone j
    · exact hleaf j

/-- **The cocycle** on the complement of the six cores: on a path inside a region it is the
increment of the function of the region. -/
theorem exists_isCocycleOn_coreComplement :
    ∃ Ψ : ∀ a b : ℝ × ℂ, Path a b → Equiv.Perm (Fin 5),
      VanKampen.IsCocycleOn {p | ∀ x, wallLevel x p ≠ 0} Ψ ∧
        ∀ i {a b : ℝ × ℂ} (γ : Path a b), (∀ t, γ t ∈ patchSet i) →
          Ψ _ _ γ = (patchValue i a)⁻¹ * patchValue i b := by
  obtain ⟨Ψ, h1, h2⟩ := VanKampen.exists_isCocycleOn_iUnion isOpen_patchSet patchValue
    eventually_quotient_patchValue
  rw [iUnion_patchSet] at h1
  exact ⟨Ψ, h1, h2⟩

end Clasper
