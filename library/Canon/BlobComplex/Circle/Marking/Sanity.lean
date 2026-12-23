import Canon.BlobComplex.Circle.Marking
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Tests for markings of the circle

* Any finite set of points and any objects on the components of its complement are one marking.
* A marking without points is one object.
* With one point the objects before and after it agree, the rest of the circle being connected.
* With two points there are two objects, in the order of the orientation: at `0` and `1/2`, one
  object on the half after `0` and another on the half before it, and the two marks carry
  morphisms between them.
-/

noncomputable section

namespace BlobComplex.Circle.MarkingSanity

open CategoryTheory Set UnitAddCircle

universe u

variable {C : Type u}

/-- Two marks, at `0` and at `1/2`. -/
def twoPoints : Finset UnitAddCircle := {0, ((1 / 2 : ℝ) : UnitAddCircle)}

theorem offset_ne {x : ((↑twoPoints : Set UnitAddCircle)ᶜ : Set UnitAddCircle)} :
    offset 0 x.1 ≠ 0 ∧ offset 0 x.1 ≠ 1 / 2 := by
  have hx := x.2
  simp only [twoPoints, mem_compl_iff, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
    mem_singleton_iff, not_or] at hx
  refine ⟨fun h => hx.1 ?_, fun h => hx.2 ?_⟩
  · rw [← add_offset 0 x.1, h]; simp
  · rw [← add_offset 0 x.1, h, zero_add]

/-- The object `a` on the half after `0`, the object `b` on the other. -/
def halves (a b : C) : Marking C where
  points := twoPoints
  label := ⟨fun x => if offset 0 x.1 < 1 / 2 then a else b, by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    have h₀ := offset_ne.1.lt_of_le' (offset_nonneg 0 x.1)
    have h₁ := offset_lt_one 0 x.1
    have hopen : IsOpen ((fun t : ℝ => (t : UnitAddCircle)) ''
        (if offset 0 x.1 < 1 / 2 then Ioo 0 (1 / 2) else Ioo (1 / 2) 1)) :=
      QuotientAddGroup.isOpenMap_coe _ (by split_ifs <;> exact isOpen_Ioo)
    filter_upwards [continuous_subtype_val.continuousAt (hopen.mem_nhds
      ⟨offset 0 x.1, by
        split_ifs with h
        · exact ⟨h₀, h⟩
        · exact ⟨(not_lt.1 h).lt_of_ne' offset_ne.2, h₁⟩,
        by simpa using add_offset 0 x.1⟩)] with y hy
    obtain ⟨t, ht, hty⟩ := hy
    split_ifs at ht with h <;>
      rw [offset_eq (t := t) (by linarith [ht.1]) (by linarith [ht.2]) (by rw [zero_add]; exact hty)]
    · rw [if_pos ht.2, if_pos h]
    · rw [if_neg ht.1.le.not_gt, if_neg h]⟩

theorem halves_after_zero (a b : C) : (halves a b).after 0 = a := by
  have hf : (halves a b).Free 0 (Ioo 0 (1 / 2)) := fun t ht hp => by
    have h : offset 0 (0 + (t : UnitAddCircle)) = t := offset_add ht.1.le (by linarith [ht.2])
    rcases Finset.mem_insert.1 hp with e | e
    · rw [e, offset_self] at h; linarith [ht.1]
    · rw [Finset.mem_singleton.1 e, offset_eq (t := 1 / 2) (by norm_num) (by norm_num) (zero_add _)] at h
      linarith [ht.2]
  rw [Marking.after_eq _ hf (t := 1 / 4) ⟨by norm_num, by norm_num⟩]
  show (if offset 0 (0 + ((1 / 4 : ℝ) : UnitAddCircle)) < 1 / 2 then a else b) = a
  rw [offset_add (by norm_num) (by norm_num), if_pos (by norm_num)]

theorem halves_before_zero (a b : C) : (halves a b).before 0 = b := by
  have hf : (halves a b).Free 0 (Ioo (-(1 / 2)) 0) := fun t ht hp => by
    have h : offset 0 (0 + (t : UnitAddCircle)) = t + 1 :=
      offset_eq (by linarith [ht.1]) (by linarith [ht.2]) (by rw [coe_add_one])
    rcases Finset.mem_insert.1 hp with e | e
    · rw [e, offset_self] at h; linarith [ht.1]
    · rw [Finset.mem_singleton.1 e, offset_eq (t := 1 / 2) (by norm_num) (by norm_num) (zero_add _)] at h
      linarith [ht.1]
  rw [Marking.before_eq _ hf (t := -(1 / 4)) ⟨by norm_num, by norm_num⟩]
  show (if offset 0 (0 + ((-(1 / 4) : ℝ) : UnitAddCircle)) < 1 / 2 then a else b) = b
  rw [offset_eq (t := 3 / 4) (by norm_num) (by norm_num)
    (by rw [← coe_add_one (-(1 / 4) : ℝ)]; norm_num), if_neg (by norm_num)]

/-- The objects on the two sides of a mark can differ. -/
theorem exists_before_ne_after {a b : C} (h : a ≠ b) :
    ∃ M : Marking C, M.before 0 ≠ M.after 0 :=
  ⟨halves a b, by rw [halves_after_zero, halves_before_zero]; exact h.symm⟩

/-- Without marks the object is the same everywhere. -/
theorem at'_eq_of_points_eq_empty (M : Marking C) (h : M.points = ∅) (x y : UnitAddCircle) :
    M.after x = M.after y ∧ M.before x = M.after y := by
  have hp : ∀ z, z ∉ M.points := fun z => by simp [h]
  have key : M.at' x (hp x) = M.at' y (hp y) := by
    have hf : M.Free y (Set.univ : Set ℝ) := fun t _ => hp _
    exact ((M.at'_congr (add_offset y x) (hf _ trivial)).symm.trans
      (M.at'_eq_of_free isPreconnected_univ hf (t := 0) trivial trivial)).trans
        (M.at'_congr (by simp) _)
  rw [M.after_of_notMem (hp x), M.after_of_notMem (hp y), M.before_of_notMem (hp x)]
  exact ⟨key, key⟩

/-- Every object is the marking without marks of exactly one object. -/
theorem existsUnique_marking_empty (a : C) :
    ∃! M : Marking C, M.points = ∅ ∧ ∀ x, M.after x = a := by
  refine ⟨⟨∅, LocallyConstant.const _ a⟩, ⟨rfl, fun x => rfl⟩, ?_⟩
  rintro ⟨P, l⟩ ⟨hP, ha⟩
  dsimp only at hP
  subst hP
  congr
  ext x
  have := ha x.1
  rw [Marking.after_of_notMem _ (by simp)] at this
  exact this

/-- Every finite set of points, with any choice of an object on each component of its complement,
is exactly one marking. -/
theorem existsUnique_marking (P : Finset UnitAddCircle)
    (l : ConnectedComponents ((↑P : Set UnitAddCircle)ᶜ : Set UnitAddCircle) → C) :
    ∃! M : Marking C, ∃ h : M.points = P, ∀ (x : UnitAddCircle) (hx : x ∉ M.points),
      M.at' x hx = l (ConnectedComponents.mk ⟨x, by simpa [h] using hx⟩) := by
  have : LocallyConnectedSpace UnitAddCircle :=
    (QuotientAddGroup.isQuotientMap_mk
      (N := AddSubgroup.zmultiples (1 : ℝ))).isCoinducing.locallyConnectedSpace
  have : LocallyConnectedSpace ((↑P : Set UnitAddCircle)ᶜ : Set UnitAddCircle) :=
    P.finite_toSet.isClosed.isOpen_compl.locallyConnectedSpace
  refine ⟨⟨P, ⟨fun x => l (ConnectedComponents.mk x),
    .of_constant_on_connected_components fun x y hy => ?_⟩⟩, ⟨rfl, fun x hx => rfl⟩, ?_⟩
  · rw [ConnectedComponents.coe_eq_coe'.2 hy]
  · rintro ⟨Q, m⟩ ⟨h, hm⟩
    dsimp only at h
    subst h
    congr
    ext x
    exact hm x.1 (by simpa only [mem_compl_iff, Finset.mem_coe] using x.2)

/-- Next to a single mark there is one object. -/
theorem before_eq_after_singleton (M : Marking C) (p : UnitAddCircle) (h : M.points = {p}) :
    M.before p = M.after p := by
  have hf : M.Free p (Ioo 0 1) := fun t ht hp => by
    have hh : offset p (p + (t : UnitAddCircle)) = t := offset_add ht.1.le ht.2
    rw [h, Finset.mem_singleton] at hp
    rw [hp, offset_self] at hh
    linarith [ht.1]
  have := M.after_eq_before (a := 0) (b := 1) zero_lt_one hf
  rw [show ((1 : ℝ) : UnitAddCircle) = 0 from AddCircle.coe_period 1] at this
  simpa using this.symm

/-- Example. The two halves carry a labelled marking with a morphism from `b` to `a` at `0` and
one from `a` to `b` at `1/2`. -/
theorem exists_labels_halves {C : Type u} [Category C] {a b : C} (f : b ⟶ a) (g : a ⟶ b) :
    Nonempty (halves a b).Labels := by
  have hf : ∀ i : ℝ, i = 0 ∨ i = 1 / 2 → (halves a b).Free 0 (Ioo i (i + 1 / 2)) :=
    fun i hi t ht hp => by
      have h : offset 0 (0 + (t : UnitAddCircle)) = t :=
        offset_add (by rcases hi with rfl | rfl <;> linarith [ht.1])
          (by rcases hi with rfl | rfl <;> linarith [ht.2])
      rcases Finset.mem_insert.1 hp with e | e
      · rw [e, offset_self] at h; rcases hi with rfl | rfl <;> linarith [ht.1]
      · rw [Finset.mem_singleton.1 e,
          offset_eq (t := 1 / 2) (by norm_num) (by norm_num) (zero_add _)] at h
        rcases hi with rfl | rfl <;> linarith [ht.1, ht.2]
  have h₁ : (halves a b).before ((1 / 2 : ℝ) : UnitAddCircle) = a := by
    have := (halves a b).after_eq_before (by norm_num) (hf 0 (.inl rfl))
    simpa [halves_after_zero] using this.symm
  have h₂ : (halves a b).after ((1 / 2 : ℝ) : UnitAddCircle) = b := by
    have := (halves a b).after_eq_before (by norm_num) (hf (1 / 2) (.inr rfl))
    rw [zero_add, zero_add, show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num,
      show ((1 : ℝ) : UnitAddCircle) = 0 from AddCircle.coe_period 1, halves_before_zero] at this
    exact this
  have key : ∀ p : ↥(halves a b).points,
      Nonempty ((halves a b).before p.1 ⟶ (halves a b).after p.1) := by
    rintro ⟨p, hp⟩
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact ⟨eqToHom (halves_before_zero a b) ≫ f ≫ eqToHom (halves_after_zero a b).symm⟩
    · obtain rfl := Finset.mem_singleton.1 hp
      exact ⟨eqToHom h₁ ≫ g ≫ eqToHom h₂.symm⟩
  exact ⟨fun p => (key p).some⟩

end BlobComplex.Circle.MarkingSanity

end
