import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Branch
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Tropical

/-!
# The shears of the class and of the tie of a branch

The class of a branch has the shear `-2` at the second child and `2` at the first, and zero at
every other edge; on a band it is `-2` at the edge left of the entering one. The tie of a branch
is the second child minus the first; its shear is one at both children and minus two at the edge
above, up to the shears of the classes of the children.

## Main definitions

* `Stable.tie`: the tie of a branch.

## Main results

* `Stable.shear_single`: the shear of one edge.
* `Stable.shear_vec`: the shear of the class of a branch.
* `Stable.shear_tie_node`: the shear of the tie.
-/

namespace ConjectureProofs.FGDuality.Stable

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Cut

variable {E : Type*} [DecidableEq E]

/-- The tie of a branch: the second child minus the first, on a band the left edge minus the
right one. -/
def tie : Branch E → E → ℤ
  | .loop _ => 0
  | .band a b _ => Pi.single b.1 1 - Pi.single a.1 1
  | .node p₁ p₂ _ _ => Pi.single p₂.1 1 - Pi.single p₁.1 1

variable [Fintype E] {Γ : TrivalentRibbonGraph E}

/-- The shear at an edge is the sum over its ends of the next value minus the one after it. -/
theorem shear_eq_sum (a : E → ℤ) (e : E) :
    shear Γ a e = ∑ d : E × Bool, if d.1 = e then a (Γ.rot d).1 - a (Γ.rot (Γ.rot d)).1 else 0 := by
  rw [Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem e (Finset.mem_univ e) (fun f _ hf => by simp [hf])]
  rw [Fintype.sum_bool, shear]
  simp only [if_pos]
  ring

/-- **The shear of one edge.** -/
theorem shear_single (y : E × Bool) :
    shear Γ (Pi.single y.1 1) =
      Pi.single (Γ.rot (Γ.rot y)).1 1 + Pi.single (Γ.rot (Γ.rot (otherEnd y))).1 1 -
        (Pi.single (Γ.rot y).1 1 + Pi.single (Γ.rot (otherEnd y)).1 1) := by
  funext e
  set F : E × Bool → ℤ := fun b => if b.1 = y.1 then
    (Pi.single (Γ.rot (Γ.rot b)).1 1 : E → ℤ) e - (Pi.single (Γ.rot b).1 1 : E → ℤ) e else 0
    with hF
  have h1 : shear Γ (Pi.single y.1 1) e = ∑ b : E × Bool, F b := by
    rw [shear_eq_sum, hF]
    simp only [Pi.single_apply]
    have r1 : ∀ d, (if d.1 = e then ((if (Γ.rot d).1 = y.1 then (1 : ℤ) else 0) -
        if (Γ.rot (Γ.rot d)).1 = y.1 then 1 else 0) else 0) =
        (if d.1 = e ∧ (Γ.rot d).1 = y.1 then (1 : ℤ) else 0) -
          if d.1 = e ∧ (Γ.rot (Γ.rot d)).1 = y.1 then 1 else 0 := fun d => by
      by_cases hd : d.1 = e <;> simp [hd]
    have r2 : ∀ b, (if b.1 = y.1 then ((if e = (Γ.rot (Γ.rot b)).1 then (1 : ℤ) else 0) -
        if e = (Γ.rot b).1 then 1 else 0) else 0) =
        (if b.1 = y.1 ∧ e = (Γ.rot (Γ.rot b)).1 then (1 : ℤ) else 0) -
          if b.1 = y.1 ∧ e = (Γ.rot b).1 then 1 else 0 := fun b => by
      by_cases hb : b.1 = y.1 <;> simp [hb]
    simp only [r1, r2, Finset.sum_sub_distrib]
    congr 1
    · rw [← Equiv.sum_comp Γ.rot
        (fun b => if b.1 = y.1 ∧ e = (Γ.rot (Γ.rot b)).1 then (1:ℤ) else 0)]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Γ.rot_rot_rot]
      exact if_congr ⟨fun ⟨a, b⟩ => ⟨b, a.symm⟩, fun ⟨a, b⟩ => ⟨b.symm, a⟩⟩ rfl rfl
    · rw [← Equiv.sum_comp (Γ.rot.trans Γ.rot)
        (fun b => if b.1 = y.1 ∧ e = (Γ.rot b).1 then (1:ℤ) else 0)]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [Equiv.trans_apply, Γ.rot_rot_rot]
      exact if_congr ⟨fun ⟨a, b⟩ => ⟨b, a.symm⟩, fun ⟨a, b⟩ => ⟨b.symm, a⟩⟩ rfl rfl
  rw [h1, Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem y.1 (Finset.mem_univ _) (fun f _ hf => by simp [hF, hf]),
    Fintype.sum_bool, hF]
  obtain ⟨f, b⟩ := y
  cases b <;> simp [otherEnd] <;> ring

variable {d : E × Bool}

omit [Fintype E] in
/-- The end of the edge above a branch at the branch. -/
theorem headEnd_eq_tie {t : Branch E} (ht : t.Hangs Γ d) :
    (Pi.single (Γ.rot (Γ.rot (otherEnd d))).1 1 - Pi.single (Γ.rot (otherEnd d)).1 1 : E → ℤ) =
      tie t := by
  cases t with
  | loop l =>
    obtain ⟨e1, e2, -⟩ := ht
    rw [e1, e2, tie]
    exact sub_self _
  | band a b h =>
    obtain ⟨e1, e2, -, -, -⟩ := ht
    rw [e1, e2, tie]
  | node p₁ p₂ t₁ t₂ =>
    obtain ⟨⟨e1, e2, -⟩, -, -⟩ := ht
    rw [e1, e2, tie]

/-- The shears of the two children of a node. -/
theorem shear_children {p₁ p₂ : E × Bool} {t₁ t₂ : Branch E}
    (ht : (Branch.node p₁ p₂ t₁ t₂).Hangs Γ d) :
    shear Γ (Pi.single p₁.1 1) = Pi.single d.1 1 - Pi.single p₂.1 1 + tie t₁ ∧
      shear Γ (Pi.single p₂.1 1) = Pi.single p₁.1 1 - Pi.single d.1 1 + tie t₂ := by
  obtain ⟨⟨e1, e2, e3⟩, g1, g2⟩ := ht
  refine ⟨?_, ?_⟩
  · rw [shear_single, ← headEnd_eq_tie g1, e2, e3, show (otherEnd d).1 = d.1 from rfl]
    abel
  · rw [shear_single, ← headEnd_eq_tie g2, e3, e1, show (otherEnd d).1 = d.1 from rfl]
    abel

/-- The shears of the two edges of a band. -/
theorem shear_band {a b h : E × Bool} (ht : (Branch.band a b h).Hangs Γ d) :
    shear Γ (Pi.single a.1 1) = (Pi.single d.1 1 + Pi.single h.1 1) - 2 • Pi.single b.1 1 ∧
      shear Γ (Pi.single b.1 1) = 2 • Pi.single a.1 1 - (Pi.single d.1 1 + Pi.single h.1 1) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := ht
  have e6 : Γ.rot h = otherEnd a := by rw [← e5, ← e4, Γ.rot_rot_rot]
  have r1 : Γ.rot (Γ.rot (otherEnd b)) = otherEnd a := by rw [e5, e6]
  have ha : (otherEnd a).1 = a.1 := rfl
  have hb : (otherEnd b).1 = b.1 := rfl
  have hd : (otherEnd d).1 = d.1 := rfl
  refine ⟨?_, ?_⟩
  · rw [shear_single, e4, e5, e2, e3, hb, hd, two_nsmul]
  · rw [shear_single, r1, e5, e3, e1, ha, hd, two_nsmul]

/-- **The shear of the class of a branch.** -/
theorem shear_vec {t : Branch E} (ht : t.Hangs Γ d) : shear Γ t.vec = (-2 : ℤ) • tie t := by
  induction t generalizing d with
  | loop l =>
    obtain ⟨e1, e2, e3⟩ := ht
    have r : Γ.rot (Γ.rot (otherEnd l)) = l := by rw [e3, e1]
    rw [Branch.vec, shear_single, r, e2, e3, tie,
      show (otherEnd l).1 = l.1 from rfl, smul_zero]
    abel
  | band a b h =>
    obtain ⟨s1, s2⟩ := shear_band ht
    rw [Branch.vec, shear_add, s1, s2, tie]
    module
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ =>
    obtain ⟨s1, s2⟩ := shear_children ht
    obtain ⟨-, g1, g2⟩ := ht
    rw [Branch.vec, shear_add, shear_add, ih₁ g1, ih₂ g2, two_nsmul, shear_add, shear_add, s1, s2,
      tie]
    module

/-- **The shear of the tie of a node.** -/
theorem shear_tie_node {p₁ p₂ : E × Bool} {t₁ t₂ : Branch E}
    (ht : (Branch.node p₁ p₂ t₁ t₂).Hangs Γ d) :
    shear Γ (tie (Branch.node p₁ p₂ t₁ t₂)) = Pi.single p₁.1 1 + Pi.single p₂.1 1 -
      2 • Pi.single d.1 1 + (tie t₂ - tie t₁) := by
  obtain ⟨s1, s2⟩ := shear_children ht
  rw [tie, shear_sub, s1, s2]
  abel

end ConjectureProofs.FGDuality.Stable
