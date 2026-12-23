/-
The strands of a cylinder over a sphere on its equator.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.BentRows
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.BentStrands
import Canon.Lemmas.FurtherNotions.RTDefect.CommutingStrands

/-!
# Strands between places of the equator

The cylinder over a decorated sphere adds a strand along every piece of wall between two punctures
to a state.  When the lower row of the sphere is bent up, all punctures are in one row on the
equator.  Then the strand runs from one place of this row to another one.

## Main results

* `DefectTQFT.RTDefect.MappingCylinder.equatorEquiv_alongWall`: the strand along a piece of wall on
  the equator.
-/

open CategoryTheory MonoidalCategory TensorCat FurtherNotions.RTDefect FurtherTheory.RTDefect

noncomputable section

universe v u

namespace DefectTQFT.RTDefect.MappingCylinder

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} (d : SphereDrawing P E)
  [LeftRigidCategory (regionProduct E d.regions).carrier]

/-- The end of a strand from the left at the place of a puncture. -/
abbrev endJoint (behind : Bool) (s : ℤˣ) (q : Puncture d.marks)
    {A : (regionProduct E d.regions).carrier}
    (a : A ⊗ (d.strand q.1 q.2).obj ⟶ (d.strand q.1 q.2).obj) :
    A ⊗ (orderedTensor fun i => endObj StrandLabel.obj (ends d i)) ⟶
      orderedTensor fun i => endObj StrandLabel.obj (ends d i) :=
  passAlong behind (fun i => endObj StrandLabel.obj (ends d i)) (place q) (endAct d behind s q a)

omit [LeftRigidCategory (regionProduct E d.regions).carrier] in
theorem place_lower (i : Fin (d.marks false).length) :
    (place (marks := d.marks) ⟨false, i⟩).val + i.val + 1 = (d.marks false).length := by
  simp [place]
  omega

theorem endJoint_lower (behind : Bool) (s : ℤˣ) (i : Fin (d.marks false).length)
    {A : (regionProduct E d.regions).carrier}
    (a : A ⊗ (d.strand false i).obj ⟶ (d.strand false i).obj) :
    endJoint d behind s ⟨false, i⟩ a =
      (if behind then if s = -1 then (regionProduct E d.regions).twist.hom.app A else 𝟙 A
        else if s = 1 then (regionProduct E d.regions).twist.inv.app A else 𝟙 A : A ⟶ A) ▷ _ ≫
        lowerJoint StrandLabel.obj behind rfl (d.strand false) (fun i => (true, d.strand true i)) i
          (p := place ⟨false, i⟩) (place_lower d i) a := by
  refine Eq.trans (congrArg (passAlong behind _ _) ?_) (passAlong_restrict behind _ _ _ _)
  exact (congrArg (conjAct _) (dualAct_eq_mateAct (Y := HasLeftDual.leftDual (d.strand false i).obj)
    (regionProduct E d.regions).isTwist behind s a)).trans (conjAct_restrict _ _ _)

theorem rowTurn_eq_ite {B : Type*} [Category* B] (θ : 𝟭 B ≅ 𝟭 B) {behind σ : Bool} {i j m n : ℕ}
    (h : (if i = j then m < n else i < j ↔ behind = false) ↔ σ = true) (A : B) :
    rowTurn θ behind i j m n A = if σ then θ.hom.app A else 𝟙 A :=
  if_congr h rfl rfl

variable {d} {q q' : Puncture d.marks} {m n : ℕ} {w : WallAmong P d.regions} {s s' : ℤˣ}
  {a : (w.mon E).X ⊗ (d.strand q.1 q.2).obj ⟶ (d.strand q.1 q.2).obj}
  {a' : (w.mon E).X ⊗ (d.strand q'.1 q'.2).obj ⟶ (d.strand q'.1 q'.2).obj}

/-- The strand along a piece of wall is a strand between two places of the row of all ends. -/
theorem bendEquiv_alongWall (hq : q = q' → m ≠ n) (hs : s = if q.1 then -1 else 1)
    (hs' : s' = if q'.1 then 1 else -1) (ha : (d.strand q.1 q.2).actions[m]? = some ⟨w, s, a⟩)
    (ha' : (d.strand q'.1 q'.2).actions[n]? = some ⟨w, s', a'⟩) (back : ℕ)
    (t : 𝟙_ _ ⟶ (w.mon E).X ⊗ (w.mon E).X)
    (f : (orderedTensor fun i => (d.strand false i).obj) ⟶
      orderedTensor fun i => (d.strand true i).obj) :
    bendEquiv StrandLabel.obj rfl (d.strand false) (fun i => (true, d.strand true i))
      (alongWall (X := fun b i => (d.strand b i).obj) (regionProduct E d.regions).twist t back m n
        q.1 q'.1 q.2 q'.2 a a' f) =
      bendEquiv StrandLabel.obj rfl (d.strand false) (fun i => (true, d.strand true i)) f ≫
        joinEnds t (rowTurn (regionProduct E d.regions).twist (m < back) (place q) (place q')
          (if q.1 then m else n) (if q.1 then n else m) _ ▷ _ ≫ endJoint d (m < back) s q a)
          (endJoint d (m < back) s' q' a') := by
  subst hs hs'
  have hθ := (regionProduct E d.regions).isTwist
  have hinv (A : (regionProduct E d.regions).carrier) :
    (regionProduct E d.regions).twist.hom.app A ≫ (regionProduct E d.regions).twist.inv.app A =
      𝟙 A := Iso.hom_inv_id_app _ _
  have hp (i) : (place (marks := d.marks) ⟨true, i⟩).val = (d.marks false).length + i.val := rfl
  obtain ⟨_ | _, i⟩ := q <;> obtain ⟨_ | _, j⟩ := q' <;> simp only [alongWall] <;>
    generalize decide (m < back) = b
  · have hi := place_lower d i
    have hj := place_lower d j
    obtain ⟨σ, h₁, h₂, h₃⟩ : ∃ σ : Bool,
        ((if i.val = j.val then m < n else i.val < j.val ↔ b = false) ↔ (!σ) = true) ∧
        ((if (place (marks := d.marks) ⟨false, i⟩).val = (place (marks := d.marks) ⟨false, j⟩).val
          then n < m else (place (marks := d.marks) ⟨false, i⟩).val <
            (place (marks := d.marks) ⟨false, j⟩).val ↔ b = false) ↔ σ = true) ∧
        Passes σ (lowerJoint StrandLabel.obj b rfl (d.strand false)
          (fun i => (true, d.strand true i)) j hj a') (lowerJoint StrandLabel.obj b rfl
            (d.strand false) (fun i => (true, d.strand true i)) i hi a) := by
      obtain hij | hij | hij := lt_trichotomy i.val j.val
      · refine ⟨b, by simp [hij, hij.ne], ?_, passes_of_lt b _ (Fin.lt_def.2 (by omega)) _ _⟩
        have : ¬ (place (marks := d.marks) ⟨false, i⟩).val <
          (place (marks := d.marks) ⟨false, j⟩).val := by omega
        rw [if_neg (by omega)]
        simp [this]
      · obtain rfl := Fin.ext hij
        have h := pairwise_actions (d.strand false i)
        obtain ⟨hm, ha⟩ := List.getElem?_eq_some_iff.1 ha
        obtain ⟨hn, ha'⟩ := List.getElem?_eq_some_iff.1 ha'
        rw [List.pairwise_iff_getElem] at h
        obtain hmn | hmn := (hq rfl).lt_or_gt
        · have h := h m n hm hn hmn
          rw [ha, ha'] at h
          refine ⟨false, by simp [hmn], by simp [hmn.not_gt], passes_iff.2 ?_⟩
          exact braidCommute_passAlong (by cases b <;> simp) _ _ (braidCommute_conjAct
            (braidCommute_mateAct (Y := HasLeftDual.leftDual (d.strand false i).obj) hθ b h) _)
        · have h := h n m hn hm hmn
          rw [ha, ha'] at h
          refine ⟨true, by simp [hmn.not_gt], by simp [hmn], passes_iff.2 ?_⟩
          exact braidCommute_passAlong (by cases b <;> simp) _ _ (braidCommute_conjAct
            (braidCommute_mateAct (Y := HasLeftDual.leftDual (d.strand false i).obj) hθ b h) _)
      · refine ⟨!b, by simp [hij.ne', hij.not_gt], ?_,
          (passes_of_lt b _ (Fin.lt_def.2 (by omega)) _ _).symm⟩
        have : (place (marks := d.marks) ⟨false, i⟩).val <
          (place (marks := d.marks) ⟨false, j⟩).val := by omega
        rw [if_neg (by omega)]
        simp [this]
    have h := bendEquiv_lower_lower StrandLabel.obj b rfl (d.strand false)
      (fun i => (true, d.strand true i)) f t hθ i j hi hj a a' h₃
    rw [endJoint_lower, endJoint_lower, rowTurn_eq_ite (σ := !σ) _ h₁]
    simp only [Bool.false_eq_true, if_false]
    rw [rowTurn_eq_ite (σ := σ) _ h₂]
    cases σ <;> cases b <;> simp at h ⊢ <;> exact h
  · have hi := place_lower d i
    have hij : (place (marks := d.marks) ⟨false, i⟩).val <
      (place (marks := d.marks) ⟨true, j⟩).val := by have := hp j; omega
    rw [endJoint_lower, rowTurn_eq_ite (σ := !b) _ (by simp [hij, hij.ne])]
    refine (bendEquiv_lower_upper StrandLabel.obj b rfl (d.strand false)
      (fun i => (true, d.strand true i)) f t i j hi (hp j) a a').trans ?_
    cases b
    · simp [← comp_whiskerRight_assoc, hinv]
      rfl
    · simp
      rfl
  · have hj := place_lower d j
    have hij : (place (marks := d.marks) ⟨false, j⟩).val <
      (place (marks := d.marks) ⟨true, i⟩).val := by have := hp i; omega
    rw [endJoint_lower, rowTurn_eq_ite (σ := b) _ (by simp [hij.ne', hij.not_gt])]
    refine (bendEquiv_upper_lower StrandLabel.obj b rfl (d.strand false)
      (fun i => (true, d.strand true i)) f t hθ i j (hp i) hj a a').trans ?_
    cases b <;> simp <;> rfl
  · refine (bendEquiv_upper_upper StrandLabel.obj b rfl (d.strand false)
      (fun i => (true, d.strand true i)) f t _ i j (hp i) (hp j) a a').trans ?_
    simp [rowTurn, hp]
    rfl

/-- The strand along a piece of wall on the equator. -/
theorem equatorEquiv_alongWall (hq : q = q' → m ≠ n) (hs : s = if q.1 then -1 else 1)
    (hs' : s' = if q'.1 then 1 else -1) (ha : (d.strand q.1 q.2).actions[m]? = some ⟨w, s, a⟩)
    (ha' : (d.strand q'.1 q'.2).actions[n]? = some ⟨w, s', a'⟩) (back : ℕ)
    (t : 𝟙_ _ ⟶ (w.mon E).X ⊗ (w.mon E).X)
    (f : (orderedTensor fun i => (d.strand false i).obj) ⟶
      orderedTensor fun i => (d.strand true i).obj) :
    equatorEquiv d (alongWall (X := fun b i => (d.strand b i).obj)
      (regionProduct E d.regions).twist t back m n q.1 q'.1 q.2 q'.2 a a' f) =
      equatorEquiv d f ≫ eqToHom (orderedTensor_eq_chargeObj _).symm ≫
        joinEnds t (passAlong (m < back) (fun i => endObj StrandLabel.obj (ends d i)) (place q)
          (rowTurn (regionProduct E d.regions).twist (m < back) (place q) (place q')
            (if q.1 then m else n) (if q.1 then n else m) _ ▷ _ ≫ endAct d (m < back) s q a))
          (endJoint d (m < back) s' q' a') ≫ eqToHom (orderedTensor_eq_chargeObj _) := by
  have key {X Y Y' : (regionProduct E d.regions).carrier} (g : X ⟶ Y) (h : Y ⟶ Y) (e : Y = Y') :
      (g ≫ h) ≫ eqToHom e = (g ≫ eqToHom e) ≫ eqToHom e.symm ≫ h ≫ eqToHom e := by
    simp
  rw [passAlong_restrict]
  exact (congrArg (· ≫ eqToHom (orderedTensor_eq_chargeObj _))
    (bendEquiv_alongWall hq hs hs' ha ha' back t f)).trans (key _ _ _)

end DefectTQFT.RTDefect.MappingCylinder

end
