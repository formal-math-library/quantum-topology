import Canon.Bridge.Proofs.Knot.BridgePlat.Rational
import Mathlib.GroupTheory.Perm.Basic

/-!
# The type of a plat of four strands

The braids of four strands act on pairs of integers, the two outer generators by one shear and
the middle one by the other.  The image of the pair of the minima gives the type of the knot of a
plat: its first entry is, up to sign, the first parameter, and its second the other parameter.

## Main definitions

* `Canon.BridgePlat.platAction`: the action of braids of four strands on pairs.
* `Canon.BridgePlat.platBase`: the pair of two minima.

## Main results

* `Canon.BridgePlat.exists_isTwoBridgeOfType_of_isPlatOf`: the type of a plat.
-/

noncomputable section

namespace Canon.BridgePlat

open UnorientedVirtualTangleDiagram SlicedTangle BraidGroup

/-- The shear of a crossing on the left pair of positions. -/
def sideShear : Equiv.Perm (ℤ × ℤ) where
  toFun v := (v.1 + v.2, v.2)
  invFun v := (v.1 - v.2, v.2)
  left_inv v := by simp
  right_inv v := by simp

/-- The shear of a crossing on the middle pair of positions. -/
def middleShear : Equiv.Perm (ℤ × ℤ) where
  toFun v := (v.1, v.2 - v.1)
  invFun v := (v.1, v.2 + v.1)
  left_inv v := by simp
  right_inv v := by simp

/-- The action of braids of four strands on pairs of integers. -/
def platAction : BraidGroup 4 →* Equiv.Perm (ℤ × ℤ) :=
  BraidGroup.lift ![sideShear, middleShear, sideShear]
    (fun i j h => by fin_cases i <;> fin_cases j <;> first | rfl | simp at h)
    (fun i j h => by
      fin_cases i <;> fin_cases j <;> first
        | (simp at h; done)
        | (refine Equiv.ext fun v => Prod.ext ?_ ?_ <;>
            simp [sideShear, middleShear, Equiv.Perm.mul_apply]))

/-- The pair of two minima, nested or side by side. -/
def platBase (nested : Bool) : ℤ × ℤ := if nested then (0, 1) else (1, 0)

/-- The action of a generator. -/
@[simp]
theorem platAction_σ (i : Fin (4 - 1)) :
    platAction (σ i) = ![sideShear, middleShear, sideShear] i :=
  lift_σ _ _ _ i

/-- A crossing on the left pair. -/
@[simp] theorem sideShear_apply (v : ℤ × ℤ) : sideShear v = (v.1 + v.2, v.2) := rfl

/-- A crossing on the middle pair. -/
@[simp] theorem middleShear_apply (v : ℤ × ℤ) : middleShear v = (v.1, v.2 - v.1) := rfl

/-- An opposite crossing on the left pair. -/
@[simp] theorem sideShear_symm_apply (v : ℤ × ℤ) :
    sideShear.symm v = (v.1 - v.2, v.2) := rfl

/-- An opposite crossing on the middle pair. -/
@[simp] theorem middleShear_symm_apply (v : ℤ × ℤ) :
    middleShear.symm v = (v.1, v.2 + v.1) := rfl

/-- A power of the shear of the left pair. -/
@[simp]
theorem sideShear_zpow_apply (k : ℤ) (v : ℤ × ℤ) : (sideShear ^ k) v = (v.1 + k * v.2, v.2) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ih]; simp; ring
  | pred k ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]; simp [Equiv.Perm.inv_def]; ring

/-- A power of the shear of the middle pair. -/
@[simp]
theorem middleShear_zpow_apply (k : ℤ) (v : ℤ × ℤ) :
    (middleShear ^ k) v = (v.1, v.2 - k * v.1) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ih]; simp; ring
  | pred k ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]; simp [Equiv.Perm.inv_def]; ring

/-- The kinks of two minima side by side act trivially. -/
theorem kinkGroup_le_ker_platAction : kinkGroup ≤ platAction.ker := by
  rw [kinkGroup, Subgroup.closure_le]
  rintro x (rfl | rfl) <;> simp [MonoidHom.mem_ker, pairKink, pairSlide]

/-- A word on three positions is the plat word of a rational tangle on nested innermost arcs, whose
value is the image of the pair of these arcs. -/
theorem exists_rationalPlatWord_of_word : ∀ w : BraidWord 4, (∀ x ∈ w, x.1 ≠ 2) →
    ∃ l : List ℤ, rationalPlatWord true l = w.reverse ∧ rationalPlatBase true l = true ∧
      continuedFractionPair l = (platAction (ofWord w) (platBase true)).swap
  | [], _ => ⟨[], rfl, rfl, by simp [continuedFractionPair, platBase, ofWord]⟩
  | (i, o) :: w, hw => by
    obtain ⟨l, hl, hb, hp⟩ := exists_rationalPlatWord_of_word w fun x hx => hw x (by simp [hx])
    have hi : i = 0 ∨ i = 1 := by
      have h2 : i ≠ 2 := hw (i, o) (List.mem_cons_self ..)
      clear hw
      revert h2 i
      decide
    set a : ℤ := if i = 0 then (if o then 1 else -1) else (if o then -1 else 1) with ha
    refine ⟨(if i = 0 then [0, a] else [a, 0]) ++ l, ?_, ?_, ?_⟩
    · rcases hi with rfl | rfl <;> cases o <;>
        simp [ha, rationalPlatWord, bandLetters, hl]
    · rcases hi with rfl | rfl <;> simp [rationalPlatBase, hb]
    · rcases hi with rfl | rfl <;> cases o <;>
        simp [ha, continuedFractionPair, hp, ofWord, Prod.swap] <;> ring

/-- A plat on nested minima of a word on three positions with a crossing on the left pair at the
top is drawn by a denominator closure. -/
theorem represents_of_isPlatOf {K : Knot} {w : BraidWord 4} {o : Bool} {l : List ℤ}
    (hK : IsPlatOf K (ofWord ((0, o) :: w : BraidWord 4)) true)
    (hl : rationalPlatWord true l = ((0, o) :: w : BraidWord 4).reverse)
    (hb : rationalPlatBase true l = true) :
    (denominatorClosure (rationalTangle l)).Represents K.1 := by
  obtain ⟨a, b, a', b', hp, hword⟩ := hK.exists_word rfl
  set d : SlicedTangle Unit (NoCoupon Unit) [] [] := ⟨_, SlicedTangle.isPath_platWord hp⟩
  obtain ⟨L, hL⟩ := LinkDiagram.IsPlanar.exists_represents (SlicedTangle.isPlanar_linkDiagram d)
  obtain ⟨v, hv, hvd⟩ := d.exists_hasValue_linkDiagram
  obtain ⟨D', v', hD', hv', hvw⟩ := hword
  have hrep : d.linkDiagram.Represents K.1 := hL.of_isIsotopic
    (hL.isIsotopic_of_plainIsotopic hD' hv hv' (hvd.trans hvw.symm))
  have hrep' : d.linkDiagram.toUnorientedDiagram.Represents K.1 :=
    UnorientedDiagram.Represents.of_linkDiagram hrep
      ⟨rfl, Equiv.refl _, fun _ => false, fun x => by simp⟩
  obtain ⟨⟨e, r, hedge⟩, hfree⟩ := SlicedTangle.exists_slotEquiv_platWord hp hl hb
  have hd0 : d.linkDiagram.numFreeCircles = 0 :=
    hfree (by simp) (Or.inr ⟨(0, o), by simp, rfl⟩)
  have hT0 : (denominatorClosure (rationalTangle l)).numFreeCircles = 0 :=
    numFreeCircles_denominatorClosure_eq_zero hb (L := w.reverse) (o := o) (by simpa using hl)
  exact hrep'.of_isIso
    (show (denominatorClosure (rationalTangle l)).IsIso d.linkDiagram.toUnorientedDiagram from
      ⟨hT0.trans hd0.symm, e, r, hedge⟩).symm

/-- **The type of a plat of four strands.**  A knot with a plat of the braid `β` is two-bridge of
the type given by the image of the pair of the minima, the second parameter up to sign. -/
theorem exists_isTwoBridgeOfType_of_isPlatOf {K : Knot} {β : BraidGroup 4} {h : Bool}
    (hK : IsPlatOf K β h) {d n : ℤ} (hv : platAction β (platBase h) = (d, n)) :
    ∃ m : ℤ, (m = n ∨ m = -n) ∧ K.1.IsTwoBridgeOfType d.natAbs m := by
  obtain ⟨δ, hδ, hvδ⟩ : ∃ δ, IsPlatOf K δ false ∧ platAction δ (platBase false) = (d, n) := by
    cases h
    · exact ⟨β, hK, hv⟩
    · refine ⟨β * (σ 0)⁻¹ * (σ 1)⁻¹, (platBottomEquiv_swap_nested true K (β * (σ 0)⁻¹)).1
        (by simpa using hK), ?_⟩
      rw [← hv]
      simp [platBase, map_mul, map_inv, Equiv.Perm.mul_apply]
  obtain ⟨w, hw, k, hk, rfl⟩ := exists_eq_ofWord_mul δ
  have hk' : platAction k = 1 := kinkGroup_le_ker_platAction hk
  have hw' : IsPlatOf K (ofWord w) false := (kinkGroup_le_sideStabiliser hk K (ofWord w)).1 hδ
  rw [map_mul, hk', mul_one] at hvδ
  -- on nested minima, with a crossing of the left pair on top
  set W : BraidWord 4 := (0, true) :: ((0, false) :: (w ++ [(1, true), (0, true)])) with hW
  have hWb : ofWord W = ofWord w * σ 1 * σ 0 := by simp [hW, ofWord, mul_assoc]
  have hplat : IsPlatOf K (ofWord W) true := by
    rw [hWb]
    refine (platBottomEquiv_swap_nested true K (ofWord w * σ 1)).2 ?_
    simpa using hw'
  have h2 : ∀ x ∈ W, x.1 ≠ 2 := by
    intro x hx
    simp only [hW, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | hx | rfl | rfl
    exacts [by decide, by decide, hw x hx, by decide, by decide]
  obtain ⟨l, hl, hb, hp⟩ := exists_rationalPlatWord_of_word W h2
  have hrep := represents_of_isPlatOf hplat hl hb
  have hval : continuedFractionPair l = (n, d) := by
    have hbase : platBase false = ((1, 0) : ℤ × ℤ) := rfl
    rw [hbase] at hvδ
    rw [hp, hWb]
    simp [platBase, map_mul, Equiv.Perm.mul_apply, hvδ]
  rcases le_total 0 d with hd | hd
  · exact ⟨n, .inl rfl, l, hrep, .inl ⟨by rw [hval]; simp [abs_of_nonneg hd],
      .inl (by rw [hval]; simp)⟩⟩
  · exact ⟨-n, .inr rfl, l, hrep, .inr ⟨by rw [hval]; simp [abs_of_nonpos hd],
      .inl (by rw [hval]; simp)⟩⟩

end Canon.BridgePlat

end
