/-
Reducible faces of planar codes: a discharging count over the faces.
-/
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Diagram.Pieces

/-!
# Reducible faces of a planar code

A planar code with at least one crossing has a curl, a face with two sides, or a face with three
sides that has a top corner with respect to a depth function on its faces.  These are the faces
at which a first or second Reidemeister move removes crossings, or at which a third Reidemeister
move lowers the total depth; so the shadow of every planar code can be reduced to the code
without crossings by such moves, without ever adding a crossing.

A depth function (`Diagram.PD.IsDepth`) is constant along the faces and changes by one across
every arc, like the distance of a face from a base face.  Around every crossing the depths are
`(k, k + 1, k + 2, k + 1)` or `(k, k + 1, k, k + 1)`.  Every corner of a face is given a cost
(`Diagram.PD.cornerCost`) such that each crossing carries the cost `4` in all
(`Diagram.PD.sum_cornerCost`), whereas every face that is neither a minimum of the depth nor
reducible costs at least `4` (`Diagram.PD.four_le_faceCost`).  A planar code has more faces than
crossings, `n + 2 p` faces for `n` crossings in `p` pieces, and at most `p` of them are minima;
hence some face is reducible (`Diagram.PD.exists_reducible_face`).

## Main results

* `Diagram.PD.IsPlanar.exists_curl_or_bigon_or_triangle`: the reducible faces of a planar code
  with a depth function.
-/

open Equiv


namespace Diagram.PD

variable {D : PD}

/-- The corner of a face at the dart `x` is an ascending corner for the marking `u` of the darts:
the arc that arrives at the corner and the arc that leaves it are both marked as leading upwards
around the crossing. -/
def isSup (u : D.Dart → Bool) (x : D.Dart) : Bool := u (x.1, x.2 - 1) && u x

/-- The corner at the dart `x` is a descending corner for the marking `u`. -/
def isSdown (u : D.Dart → Bool) (x : D.Dart) : Bool := !u (x.1, x.2 - 1) && !u x

/-- The corner at the dart `x` is a top corner for the marking `u`: it is higher than its two
neighbours at the crossing, and the opposite corner is lower than these. -/
def isTop (u : D.Dart → Bool) (x : D.Dart) : Bool := u (x.1, x.2 - 1) && !u x && !u (x.1, x.2 + 1)

/-- The corner at the dart `x` is a saddle corner for the marking `u`: it is higher than its two
neighbours at the crossing, and so is the opposite corner. -/
def isSaddle (u : D.Dart → Bool) (x : D.Dart) : Bool :=
  u (x.1, x.2 - 1) && !u x && u (x.1, x.2 + 1)

/-- The cost of the corner at the dart `x` for the marking `u`: an ascending corner costs `4`, or
`3` if the next corner of its face is descending; a saddle corner costs `2`; a top corner followed
by a top corner costs `1`. -/
def cornerCost (u : D.Dart → Bool) (x : D.Dart) : ℤ :=
  (if isSup u x then 4 else 0) - (if isSup u x && isSdown u (D.rot (D.edge x)) then 1 else 0) +
    (if isSaddle u x then 2 else 0) + (if isTop u x && isTop u (D.rot (D.edge x)) then 1 else 0)

/-- Around a crossing at which exactly two darts are marked, the ascending and the saddle corners
carry the total weight `4`. -/
theorem sum_weight_four : ∀ f : ZMod 4 → Bool, (Finset.univ.filter fun i => f i = true).card = 2 →
    ∑ i : ZMod 4, ((if (f (i - 1) && f i) = true then (4 : ℤ) else 0) +
      (if (f (i - 1) && !f i && f (i + 1)) = true then 2 else 0)) = 4 := by
  decide

/-- Around a crossing at which exactly two darts are marked, a corner is ascending exactly when
the next corner is a top corner. -/
theorem sup_eq_top_succ : ∀ f : ZMod 4 → Bool, (Finset.univ.filter fun i => f i = true).card = 2 →
    ∀ i : ZMod 4, (f (i - 1) && f i) = (f (i + 1 - 1) && !f (i + 1) && !f (i + 1 + 1)) := by
  decide

/-- Around a crossing at which exactly two darts are marked, a corner is a top corner exactly when
the next corner is descending. -/
theorem top_eq_sdown_succ : ∀ f : ZMod 4 → Bool,
    (Finset.univ.filter fun i => f i = true).card = 2 →
    ∀ i : ZMod 4, (f (i - 1) && !f i && !f (i + 1)) = (!f (i + 1 - 1) && !f (i + 1)) := by
  decide


variable (u : D.Dart → Bool)

/-- For a marking with exactly two marked darts at every crossing, a corner is ascending exactly
when the next corner around its crossing is a top corner. -/
theorem isSup_eq_isTop_rot
    (hU1 : ∀ c, (Finset.univ.filter fun i : ZMod 4 => u (c, i) = true).card = 2) (x : D.Dart) :
    isSup u x = isTop u (D.rot x) := by
  obtain ⟨c, i⟩ := x
  exact sup_eq_top_succ (fun j => u (c, j)) (hU1 c) i

/-- For a marking with exactly two marked darts at every crossing, a corner is a top corner
exactly when the next corner around its crossing is descending. -/
theorem isTop_eq_isSdown_rot
    (hU1 : ∀ c, (Finset.univ.filter fun i : ZMod 4 => u (c, i) = true).card = 2) (x : D.Dart) :
    isTop u x = isSdown u (D.rot x) := by
  obtain ⟨c, i⟩ := x
  exact top_eq_sdown_succ (fun j => u (c, j)) (hU1 c) i

/-- For a marking with exactly two marked darts at every crossing, the total cost of all corners
is four times the number of crossings. -/
theorem sum_cornerCost
    (hU1 : ∀ c, (Finset.univ.filter fun i : ZMod 4 => u (c, i) = true).card = 2) :
    ∑ x : D.Dart, cornerCost u x = 4 * D.numCrossings := by
  have h1 : ∑ x : D.Dart, (if isTop u x && isTop u (D.rot (D.edge x)) then (1 : ℤ) else 0) =
      ∑ x : D.Dart, (if isSup u x && isSdown u (D.rot (D.edge x)) then (1 : ℤ) else 0) := by
    rw [← Equiv.sum_comp D.edgePerm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [edgePerm_apply, D.edge_edge, isSup_eq_isTop_rot u hU1 x,
      isTop_eq_isSdown_rot u hU1 (D.edge x), Bool.and_comm]
  have h2 : ∑ x : D.Dart, ((if isSup u x then (4 : ℤ) else 0) + (if isSaddle u x then 2 else 0)) =
      4 * D.numCrossings := by
    rw [Fintype.sum_prod_type]
    have h : ∀ c : D.Crossing, ∑ i : ZMod 4, ((if isSup u (c, i) then (4 : ℤ) else 0) +
        (if isSaddle u (c, i) then 2 else 0)) = 4 :=
      fun c => sum_weight_four (fun j => u (c, j)) (hU1 c)
    rw [Finset.sum_congr rfl fun c _ => h c, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp [mul_comm]
  have h3 : ∀ x : D.Dart, cornerCost u x =
      ((if isSup u x then (4 : ℤ) else 0) + (if isSaddle u x then 2 else 0)) -
        (if isSup u x && isSdown u (D.rot (D.edge x)) then (1 : ℤ) else 0) +
        (if isTop u x && isTop u (D.rot (D.edge x)) then (1 : ℤ) else 0) := by
    intro x
    unfold cornerCost
    ring
  rw [Finset.sum_congr rfl fun x _ => h3 x, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2]
  ring

/-- The corner that follows the corner at the dart `x` on the boundary of its face. -/
def faceNext (D : PD) (x : D.Dart) : D.Dart := D.rot (D.edge x)

/-- The face permutation is the map `faceNext`. -/
theorem faceNext_eq (x : D.Dart) : (D.rotPerm * D.edgePerm) x = D.faceNext x := rfl

/-- Bounds for the cost of a corner in terms of the types of the corner and of the next one. -/
theorem cost_bounds : ∀ p q r s t : Bool,
    (0 ≤ (if p then (4 : ℤ) else 0) - (if p && q then 1 else 0) + (if r then 2 else 0) +
      (if s && t then 1 else 0)) ∧
    (p = true → 3 ≤ (if p then (4 : ℤ) else 0) - (if p && q then 1 else 0) +
      (if r then 2 else 0) + (if s && t then 1 else 0)) ∧
    (p = true → q = false → 4 ≤ (if p then (4 : ℤ) else 0) - (if p && q then 1 else 0) +
      (if r then 2 else 0) + (if s && t then 1 else 0)) ∧
    (r = true → 2 ≤ (if p then (4 : ℤ) else 0) - (if p && q then 1 else 0) +
      (if r then 2 else 0) + (if s && t then 1 else 0)) ∧
    (s = true → t = true → 1 ≤ (if p then (4 : ℤ) else 0) - (if p && q then 1 else 0) +
      (if r then 2 else 0) + (if s && t then 1 else 0)) := by
  decide

/-- The cost of a corner is not negative. -/
theorem cornerCost_nonneg (x : D.Dart) : 0 ≤ cornerCost u x :=
  (cost_bounds _ _ _ _ _).1

/-- An ascending corner costs at least `3`. -/
theorem three_le_cornerCost {x : D.Dart} (h : isSup u x = true) : 3 ≤ cornerCost u x :=
  (cost_bounds _ _ _ _ _).2.1 h

/-- An ascending corner that is not followed by a descending corner costs `4`. -/
theorem four_le_cornerCost {x : D.Dart} (h : isSup u x = true)
    (h' : isSdown u (D.faceNext x) = false) : 4 ≤ cornerCost u x :=
  (cost_bounds _ _ _ _ _).2.2.1 h h'

/-- A saddle corner costs at least `2`. -/
theorem two_le_cornerCost {x : D.Dart} (h : isSaddle u x = true) : 2 ≤ cornerCost u x :=
  (cost_bounds _ _ _ _ _).2.2.2.1 h

/-- A top corner followed by a top corner costs at least `1`. -/
theorem one_le_cornerCost {x : D.Dart} (h : isTop u x = true)
    (h' : isTop u (D.faceNext x) = true) : 1 ≤ cornerCost u x :=
  (cost_bounds _ _ _ _ _).2.2.2.2 h h'

/-- The total cost of the corners of the face through the dart `x₀`. -/
def faceCost (u : D.Dart → Bool) (x₀ : D.Dart) : ℤ :=
  ∑ a ∈ Finset.univ.filter (fun a => (D.rotPerm * D.edgePerm).SameCycle x₀ a), cornerCost u a

/-- The cost of a face is at least the total cost of any list of different corners of it. -/
theorem sum_le_faceCost (x₀ : D.Dart) (l : List D.Dart) (hl : l.Nodup)
    (hmem : ∀ a ∈ l, (D.rotPerm * D.edgePerm).SameCycle x₀ a) :
    (l.map (cornerCost u)).sum ≤ faceCost u x₀ := by
  rw [← List.sum_toFinset _ hl]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) (fun a _ _ => cornerCost_nonneg u a)
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, hmem a (List.mem_toFinset.1 ha)⟩

/-- For a marking that changes along every arc, the dart before the next corner of a face carries
the opposite mark. -/
theorem u_pred_faceNext (hU2 : ∀ d, u (D.edge d) = !u d) (y : D.Dart) :
    u ((D.faceNext y).1, (D.faceNext y).2 - 1) = !u y := by
  have h : ((D.faceNext y).1, (D.faceNext y).2 - 1) = D.edge y := by
    unfold faceNext rot
    simp
  rw [h, hU2]

/-- **A face that is not reducible costs at least `4`.**  Let `u` be a marking that changes along
every arc, and suppose that no face has one or two sides and no face with three sides has a top
corner.  Then the corners of a face on which some dart is not marked have total cost at least
`4`. -/
theorem four_le_faceCost (hU2 : ∀ d, u (D.edge d) = !u d)
    (hN1 : ∀ x, D.faceNext x ≠ x) (hN2 : ∀ x, D.faceNext (D.faceNext x) ≠ x)
    (hN3 : ∀ x, D.faceNext (D.faceNext (D.faceNext x)) = x → isTop u x = false)
    (x₀ y₀ : D.Dart) (hy₀ : (D.rotPerm * D.edgePerm).SameCycle x₀ y₀) (hu : u y₀ = false) :
    4 ≤ faceCost u x₀ := by
  have hstep : ∀ x, (D.rotPerm * D.edgePerm).SameCycle x₀ x →
      (D.rotPerm * D.edgePerm).SameCycle x₀ (D.faceNext x) :=
    fun x hx => Perm.sameCycle_apply_right.2 hx
  have tSup : ∀ y, isSup u (D.faceNext y) = (!u y && u (D.faceNext y)) := by
    intro y
    unfold isSup
    rw [u_pred_faceNext u hU2]
  have tSdown : ∀ y, isSdown u (D.faceNext y) = (u y && !u (D.faceNext y)) := by
    intro y
    unfold isSdown
    rw [u_pred_faceNext u hU2, Bool.not_not]
  have tTop : ∀ y, isTop u (D.faceNext y) =
      (!u y && !u (D.faceNext y) && !u (D.rot (D.faceNext y))) := by
    intro y
    unfold isTop
    rw [u_pred_faceNext u hU2]
    rfl
  have tSad : ∀ y, isSaddle u (D.faceNext y) =
      (!u y && !u (D.faceNext y) && u (D.rot (D.faceNext y))) := by
    intro y
    unfold isSaddle
    rw [u_pred_faceNext u hU2]
    rfl
  by_cases hS : ∃ x, (D.rotPerm * D.edgePerm).SameCycle x₀ x ∧ isSup u x = true
  · obtain ⟨x₁, hx₁, hs₁⟩ := hS
    have hc₁ := three_le_cornerCost u hs₁
    cases hd : isSdown u (D.faceNext x₁)
    · have h4 := four_le_cornerCost u hs₁ hd
      have h := sum_le_faceCost u x₀ [x₁] (List.nodup_singleton _) (by simpa using hx₁)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
      omega
    · obtain ⟨x₂, hx₂⟩ : ∃ x₂, x₂ = D.faceNext x₁ := ⟨_, rfl⟩
      obtain ⟨x₃, hx₃⟩ : ∃ x₃, x₃ = D.faceNext x₂ := ⟨_, rfl⟩
      rw [← hx₂] at hd
      have hm₂ : (D.rotPerm * D.edgePerm).SameCycle x₀ x₂ := hx₂ ▸ hstep x₁ hx₁
      have hm₃ : (D.rotPerm * D.edgePerm).SameCycle x₀ x₃ := hx₃ ▸ hstep x₂ hm₂
      have h13 : x₁ ≠ x₃ := by
        rw [hx₃, hx₂]
        exact (hN2 x₁).symm
      have hu₂ : u x₂ = false := by
        rw [hx₂, tSdown] at hd
        rw [hx₂]
        cases h : u (D.faceNext x₁)
        · rfl
        · rw [h] at hd
          simp at hd
      cases h3 : u x₃
      · cases h3r : u (D.rot x₃)
        · have hT3 : isTop u x₃ = true := by
            rw [hx₃, tTop, hu₂, ← hx₃, h3, h3r]
            rfl
          obtain ⟨x₄, hx₄⟩ : ∃ x₄, x₄ = D.faceNext x₃ := ⟨_, rfl⟩
          have hm₄ : (D.rotPerm * D.edgePerm).SameCycle x₀ x₄ := hx₄ ▸ hstep x₃ hm₃
          have h41 : x₄ ≠ x₁ := by
            intro h
            have h' : D.faceNext (D.faceNext (D.faceNext x₃)) = x₃ := by
              rw [← hx₄, h, ← hx₂, ← hx₃]
            rw [hN3 x₃ h'] at hT3
            exact Bool.false_ne_true hT3
          cases h4 : u x₄
          · cases h4r : u (D.rot x₄)
            · have hT4 : isTop u x₄ = true := by
                rw [hx₄, tTop, h3, ← hx₄, h4, h4r]
                rfl
              have hc₃ := one_le_cornerCost u hT3 (hx₄ ▸ hT4)
              have h := sum_le_faceCost u x₀ [x₁, x₃] (by simp [h13]) (by
                intro a ha
                simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                rcases ha with rfl | rfl
                · exact hx₁
                · exact hm₃)
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
              omega
            · have hS4 : isSaddle u x₄ = true := by
                rw [hx₄, tSad, h3, ← hx₄, h4, h4r]
                rfl
              have hc₄ := two_le_cornerCost u hS4
              have h := sum_le_faceCost u x₀ [x₁, x₄] (by simp [h41.symm]) (by
                intro a ha
                simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                rcases ha with rfl | rfl
                · exact hx₁
                · exact hm₄)
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
              omega
          · have hS4 : isSup u x₄ = true := by
              rw [hx₄, tSup, h3, ← hx₄, h4]
              rfl
            have hc₄ := three_le_cornerCost u hS4
            have h := sum_le_faceCost u x₀ [x₁, x₄] (by simp [h41.symm]) (by
              intro a ha
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with rfl | rfl
              · exact hx₁
              · exact hm₄)
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
            omega
        · have hS3 : isSaddle u x₃ = true := by
            rw [hx₃, tSad, hu₂, ← hx₃, h3, h3r]
            rfl
          have hc₃ := two_le_cornerCost u hS3
          have h := sum_le_faceCost u x₀ [x₁, x₃] (by simp [h13]) (by
            intro a ha
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl
            · exact hx₁
            · exact hm₃)
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
          omega
      · have hS3 : isSup u x₃ = true := by
          rw [hx₃, tSup, hu₂, ← hx₃, h3]
          rfl
        have hc₃ := three_le_cornerCost u hS3
        have h := sum_le_faceCost u x₀ [x₁, x₃] (by simp [h13]) (by
          intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact hx₁
          · exact hm₃)
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
        omega
  · have hS' : ∀ x, (D.rotPerm * D.edgePerm).SameCycle x₀ x → isSup u x = false := by
      intro x hx
      cases h : isSup u x
      · rfl
      · exact absurd ⟨x, hx, h⟩ hS
    have hpow : ∀ k : ℕ, u (((D.rotPerm * D.edgePerm) ^ k) y₀) = false := by
      intro k
      induction k with
      | zero => simpa using hu
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply, faceNext_eq]
        have hm : (D.rotPerm * D.edgePerm).SameCycle x₀ (((D.rotPerm * D.edgePerm) ^ k) y₀) :=
          hy₀.trans (Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _))
        have h := hS' _ (hstep _ hm)
        rw [tSup, ih] at h
        simpa using h
    have hfalse : ∀ x, (D.rotPerm * D.edgePerm).SameCycle x₀ x → u x = false := by
      intro x hx
      obtain ⟨k, hk⟩ := (hy₀.symm.trans hx).exists_nat_pow_eq
      rw [← hk]
      exact hpow k
    have hTH : ∀ x, (D.rotPerm * D.edgePerm).SameCycle x₀ x →
        isTop u (D.faceNext x) = true ∨ isSaddle u (D.faceNext x) = true := by
      intro x hx
      rw [tTop, tSad, hfalse x hx, hfalse _ (hstep x hx)]
      cases u (D.rot (D.faceNext x)) <;> simp
    by_cases hH : ∃ x, (D.rotPerm * D.edgePerm).SameCycle x₀ x ∧ isSaddle u x = true
    · obtain ⟨y, hy, hsad⟩ := hH
      have hc := two_le_cornerCost u hsad
      obtain ⟨y₁, hy₁⟩ : ∃ y₁, y₁ = D.faceNext y := ⟨_, rfl⟩
      obtain ⟨y₂, hy₂⟩ : ∃ y₂, y₂ = D.faceNext y₁ := ⟨_, rfl⟩
      have hm₁ : (D.rotPerm * D.edgePerm).SameCycle x₀ y₁ := hy₁ ▸ hstep y hy
      have hm₂ : (D.rotPerm * D.edgePerm).SameCycle x₀ y₂ := hy₂ ▸ hstep y₁ hm₁
      have h01 : y ≠ y₁ := hy₁ ▸ (hN1 y).symm
      have h12 : y₁ ≠ y₂ := hy₂ ▸ (hN1 y₁).symm
      have h02 : y ≠ y₂ := by
        rw [hy₂, hy₁]
        exact (hN2 y).symm
      rcases hTH y hy with hT1 | hS1
      · rcases hTH y₁ hm₁ with hT2 | hS2
        · rw [← hy₁] at hT1
          rw [← hy₂] at hT2
          have hc₁ := one_le_cornerCost u hT1 (hy₂ ▸ hT2)
          by_cases h3 : D.faceNext y₂ = y
          · have h' : D.faceNext (D.faceNext (D.faceNext y₁)) = y₁ := by
              rw [← hy₂, h3, ← hy₁]
            rw [hN3 y₁ h'] at hT1
            exact absurd hT1 Bool.false_ne_true
          · obtain ⟨y₃, hy₃⟩ : ∃ y₃, y₃ = D.faceNext y₂ := ⟨_, rfl⟩
            have hm₃ : (D.rotPerm * D.edgePerm).SameCycle x₀ y₃ := hy₃ ▸ hstep y₂ hm₂
            rcases hTH y₂ hm₂ with hT3 | hS3
            · have hc₂ := one_le_cornerCost u hT2 hT3
              have h := sum_le_faceCost u x₀ [y, y₁, y₂] (by simp [h01, h02, h12]) (by
                intro a ha
                simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                rcases ha with rfl | rfl | rfl
                · exact hy
                · exact hm₁
                · exact hm₂)
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
              omega
            · rw [← hy₃] at hS3
              have hc₃ := two_le_cornerCost u hS3
              have h03 : y ≠ y₃ := by
                rw [hy₃]
                exact fun h => h3 h.symm
              have h := sum_le_faceCost u x₀ [y, y₃] (by simp [h03]) (by
                intro a ha
                simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                rcases ha with rfl | rfl
                · exact hy
                · exact hm₃)
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
              omega
        · rw [← hy₂] at hS2
          have hc₂ := two_le_cornerCost u hS2
          have h := sum_le_faceCost u x₀ [y, y₂] (by simp [h02]) (by
            intro a ha
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl
            · exact hy
            · exact hm₂)
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
          omega
      · rw [← hy₁] at hS1
        have hc₁ := two_le_cornerCost u hS1
        have h := sum_le_faceCost u x₀ [y, y₁] (by simp [h01]) (by
          intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact hy
          · exact hm₁)
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
        omega
    · have hT : ∀ x, (D.rotPerm * D.edgePerm).SameCycle x₀ x →
          isTop u (D.faceNext x) = true := by
        intro x hx
        rcases hTH x hx with h | h
        · exact h
        · exact absurd ⟨_, hstep x hx, h⟩ hH
      obtain ⟨z₁, hz₁⟩ : ∃ z₁, z₁ = D.faceNext y₀ := ⟨_, rfl⟩
      obtain ⟨z₂, hz₂⟩ : ∃ z₂, z₂ = D.faceNext z₁ := ⟨_, rfl⟩
      obtain ⟨z₃, hz₃⟩ : ∃ z₃, z₃ = D.faceNext z₂ := ⟨_, rfl⟩
      obtain ⟨z₄, hz₄⟩ : ∃ z₄, z₄ = D.faceNext z₃ := ⟨_, rfl⟩
      have hm₁ : (D.rotPerm * D.edgePerm).SameCycle x₀ z₁ := hz₁ ▸ hstep y₀ hy₀
      have hm₂ : (D.rotPerm * D.edgePerm).SameCycle x₀ z₂ := hz₂ ▸ hstep z₁ hm₁
      have hm₃ : (D.rotPerm * D.edgePerm).SameCycle x₀ z₃ := hz₃ ▸ hstep z₂ hm₂
      have hm₄ : (D.rotPerm * D.edgePerm).SameCycle x₀ z₄ := hz₄ ▸ hstep z₃ hm₃
      have hT1 : isTop u z₁ = true := hz₁ ▸ hT y₀ hy₀
      have hT2 : isTop u z₂ = true := hz₂ ▸ hT z₁ hm₁
      have hT3 : isTop u z₃ = true := hz₃ ▸ hT z₂ hm₂
      have hT4 : isTop u z₄ = true := hz₄ ▸ hT z₃ hm₃
      have hT5 : isTop u (D.faceNext z₄) = true := hT z₄ hm₄
      have hc₁ := one_le_cornerCost u hT1 (hz₂ ▸ hT2)
      have hc₂ := one_le_cornerCost u hT2 (hz₃ ▸ hT3)
      have hc₃ := one_le_cornerCost u hT3 (hz₄ ▸ hT4)
      have hc₄ := one_le_cornerCost u hT4 hT5
      have h12 : z₁ ≠ z₂ := hz₂ ▸ (hN1 z₁).symm
      have h23 : z₂ ≠ z₃ := hz₃ ▸ (hN1 z₂).symm
      have h34 : z₃ ≠ z₄ := hz₄ ▸ (hN1 z₃).symm
      have h13 : z₁ ≠ z₃ := by
        rw [hz₃, hz₂]
        exact (hN2 z₁).symm
      have h24 : z₂ ≠ z₄ := by
        rw [hz₄, hz₃]
        exact (hN2 z₂).symm
      have h14 : z₁ ≠ z₄ := by
        intro h
        have h' : D.faceNext (D.faceNext (D.faceNext z₁)) = z₁ := by
          rw [← hz₂, ← hz₃, ← hz₄, ← h]
        rw [hN3 z₁ h'] at hT1
        exact absurd hT1 Bool.false_ne_true
      have h := sum_le_faceCost u x₀ [z₁, z₂, z₃, z₄]
        (by simp [h12, h13, h14, h23, h24, h34]) (by
          intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl
          · exact hm₁
          · exact hm₂
          · exact hm₃
          · exact hm₄)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
      omega

/-- **A planar code has a reducible face.**  Let `u` be a marking of the darts of a planar code
with at least one crossing that changes along every arc and marks exactly two darts at every
crossing, and suppose that the faces all of whose darts are marked are at most as many as the
pieces of the code.  Then some face has one side, or two sides, or three sides and a top
corner. -/
theorem exists_reducible_face (hD : D.IsPlanar) (hn : 0 < D.numCrossings)
    (hU2 : ∀ d, u (D.edge d) = !u d)
    (hU1 : ∀ c, (Finset.univ.filter fun i : ZMod 4 => u (c, i) = true).card = 2)
    (hA : Nat.card {q : Quotient (Perm.SameCycle.setoid (D.rotPerm * D.edgePerm)) //
      ∀ x, Quotient.mk _ x = q → u x = true} ≤ D.numPieces) :
    (∃ x, D.faceNext x = x) ∨ (∃ x, D.faceNext (D.faceNext x) = x) ∨
      ∃ x, D.faceNext (D.faceNext (D.faceNext x)) = x ∧ isTop u x = true := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hN1, hN2, hN3⟩ := hcon
  have hN3' : ∀ x, D.faceNext (D.faceNext (D.faceNext x)) = x → isTop u x = false := by
    intro x hx
    cases h : isTop u x
    · rfl
    · exact absurd h (hN3 x hx)
  classical
  have : Fintype (Quotient (Perm.SameCycle.setoid (D.rotPerm * D.edgePerm))) := Fintype.ofFinite _
  have hsum := sum_cornerCost u hU1
  have hfib : ∑ q : Quotient (Perm.SameCycle.setoid (D.rotPerm * D.edgePerm)),
      ∑ x ∈ Finset.univ.filter (fun x : D.Dart => Quotient.mk _ x = q), cornerCost u x =
      ∑ x : D.Dart, cornerCost u x := Finset.sum_fiberwise _ _ _
  have hq : ∀ q : Quotient (Perm.SameCycle.setoid (D.rotPerm * D.edgePerm)),
      (if (∀ x, Quotient.mk _ x = q → u x = true) then (0 : ℤ) else 4) ≤
        ∑ x ∈ Finset.univ.filter (fun x : D.Dart => Quotient.mk _ x = q), cornerCost u x := by
    intro q
    induction q using Quotient.inductionOn with
    | h x₀ =>
      split_ifs with hP
      · exact Finset.sum_nonneg fun a _ => cornerCost_nonneg u a
      · push Not at hP
        obtain ⟨y, hy, huy⟩ := hP
        have hy' : (D.rotPerm * D.edgePerm).SameCycle x₀ y := (Quotient.exact hy).symm
        have h4 := four_le_faceCost u hU2 hN1 hN2 hN3' x₀ y hy' (by simpa using huy)
        have he : Finset.univ.filter (fun x : D.Dart =>
            (Quotient.mk (Perm.SameCycle.setoid (D.rotPerm * D.edgePerm)) x) = Quotient.mk _ x₀) =
            Finset.univ.filter (fun a => (D.rotPerm * D.edgePerm).SameCycle x₀ a) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h
            exact (Quotient.exact h).symm
          · intro h
            exact Quotient.sound h.symm
        rw [he]
        exact h4
  have hcount : ∑ q : Quotient (Perm.SameCycle.setoid (D.rotPerm * D.edgePerm)),
      (if (∀ x, Quotient.mk _ x = q → u x = true) then (0 : ℤ) else 4) =
      4 * ((Finset.univ.filter fun q : Quotient (Perm.SameCycle.setoid (D.rotPerm * D.edgePerm)) =>
        ¬ ∀ x, Quotient.mk _ x = q → u x = true).card : ℤ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hQ : Fintype.card (Quotient (Perm.SameCycle.setoid (D.rotPerm * D.edgePerm))) =
      D.numCrossings + 2 * D.numPieces := by
    have h := numCycles_eq_card_quotient (D.rotPerm * D.edgePerm)
    rw [Nat.card_eq_fintype_card] at h
    rw [← h]
    exact hD
  have hA' : (Finset.univ.filter fun q : Quotient (Perm.SameCycle.setoid
      (D.rotPerm * D.edgePerm)) => ∀ x, Quotient.mk _ x = q → u x = true).card ≤ D.numPieces := by
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at hA
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Quotient (Perm.SameCycle.setoid (D.rotPerm * D.edgePerm)))))
    (fun q => ∀ x, Quotient.mk _ x = q → u x = true)
  rw [Finset.card_univ, hQ] at hsplit
  have hp : 0 < D.numPieces := D.numPieces_pos_iff.2 hn
  have hle : (4 : ℤ) * ((Finset.univ.filter fun q : Quotient (Perm.SameCycle.setoid
      (D.rotPerm * D.edgePerm)) => ¬ ∀ x, Quotient.mk _ x = q → u x = true).card : ℤ) ≤
      4 * D.numCrossings := by
    rw [← hsum, ← hfib, ← hcount]
    exact Finset.sum_le_sum fun q _ => hq q
  omega

/-- A depth function of a code: a function `l` on the darts that is constant along every face,
changes by exactly one across every arc, vanishes on at most one face of every piece, and has on
every face where it does not vanish an arc across which it decreases. -/
def IsDepth (D : PD) (l : D.Dart → ℕ) : Prop :=
  (∀ d, l (D.rot (D.edge d)) = l d) ∧
    (∀ d, l (D.edge d) = l d + 1 ∨ l d = l (D.edge d) + 1) ∧
    (∀ d, l d ≠ 0 → ∃ x, (D.rotPerm * D.edgePerm).SameCycle d x ∧ l x = l (D.edge x) + 1) ∧
    ∀ d d', l d = 0 → l d' = 0 → Relation.ReflTransGen D.Adj d.1 d'.1 →
      (D.rotPerm * D.edgePerm).SameCycle d d'

/-- The marking of the darts by a depth function `l`: a dart is marked when the face across its
arc is deeper than its own face. -/
def upMark (D : PD) (l : D.Dart → ℕ) (d : D.Dart) : Bool := decide (l (D.edge d) = l d + 1)

/-- A function on `ZMod 4` with values in `Bool` whose signed sum vanishes is true at exactly two
points. -/
theorem card_filter_eq_two_of_sum : ∀ f : ZMod 4 → Bool,
    ∑ i : ZMod 4, (if f i = true then (1 : ℤ) else -1) = 0 →
      (Finset.univ.filter fun i => f i = true).card = 2 := by
  decide

/-- A function on `ZMod 4` that changes by exactly one at every step goes up at exactly two
steps. -/
theorem card_filter_up_eq_two (v : ZMod 4 → ℕ)
    (h : ∀ i, v (i + 1) = v i + 1 ∨ v i = v (i + 1) + 1) :
    (Finset.univ.filter fun i : ZMod 4 => decide (v (i + 1) = v i + 1) = true).card = 2 := by
  refine card_filter_eq_two_of_sum (fun i => decide (v (i + 1) = v i + 1)) ?_
  have h1 : ∀ i : ZMod 4, (if decide (v (i + 1) = v i + 1) = true then (1 : ℤ) else -1) =
      (v (i + 1) : ℤ) - v i := by
    intro i
    rcases h i with hi | hi
    · rw [if_pos (by simpa using hi), hi]
      push_cast
      ring
    · rw [if_neg (by simp only [decide_eq_true_eq]; omega)]
      rw [hi]
      push_cast
      ring
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib]
  have h2 : ∑ i : ZMod 4, (v (i + 1) : ℤ) = ∑ i : ZMod 4, (v i : ℤ) :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod 4)) fun i => (v i : ℤ)
  rw [h2, sub_self]

/-- The marking of a depth function changes along every arc. -/
theorem IsDepth.upMark_edge {l : D.Dart → ℕ} (hl : D.IsDepth l) (d : D.Dart) :
    D.upMark l (D.edge d) = !D.upMark l d := by
  unfold upMark
  rw [D.edge_edge]
  rcases hl.2.1 d with h | h
  · rw [decide_eq_true h, Bool.not_true, decide_eq_false_iff_not]
    omega
  · rw [decide_eq_true h, decide_eq_false (by omega)]
    rfl

/-- A depth function takes the same value at a dart after a quarter turn as across its arc. -/
theorem IsDepth.apply_rot {l : D.Dart → ℕ} (hl : D.IsDepth l) (d : D.Dart) :
    l (D.rot d) = l (D.edge d) := by
  have h := hl.1 (D.edge d)
  rwa [D.edge_edge] at h

/-- The marking of a depth function marks exactly two darts at every crossing. -/
theorem IsDepth.card_upMark {l : D.Dart → ℕ} (hl : D.IsDepth l) (c : D.Crossing) :
    (Finset.univ.filter fun i : ZMod 4 => D.upMark l (c, i) = true).card = 2 := by
  have h := card_filter_up_eq_two (fun i => l (c, i)) (fun i => by
    have h1 := hl.2.1 (c, i)
    rw [← hl.apply_rot] at h1
    exact h1)
  have e : ∀ i : ZMod 4, D.upMark l (c, i) = decide (l (c, i + 1) = l (c, i) + 1) := by
    intro i
    unfold upMark
    rw [← hl.apply_rot]
    rfl
  simpa only [e] using h

/-- Darts on one face lie at crossings joined by a chain of arcs. -/
theorem reflTransGen_adj_of_sameCycle {x y : D.Dart}
    (h : (D.rotPerm * D.edgePerm).SameCycle x y) : Relation.ReflTransGen D.Adj x.1 y.1 := by
  have key : ∀ k : ℕ, Relation.ReflTransGen D.Adj x.1 (((D.rotPerm * D.edgePerm) ^ k) x).1 := by
    intro k
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.tail ⟨_, rfl⟩
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  exact key k

/-- The faces on which all darts are marked by a depth function are at most as many as the
pieces of the code. -/
theorem IsDepth.card_marked_faces_le {l : D.Dart → ℕ} (hl : D.IsDepth l) :
    Nat.card {q : Quotient (Perm.SameCycle.setoid (D.rotPerm * D.edgePerm)) //
      ∀ x, Quotient.mk _ x = q → D.upMark l x = true} ≤ D.numPieces := by
  rw [numPieces_eq_card]
  have hzero : ∀ x : D.Dart, (∀ y, Quotient.mk (Perm.SameCycle.setoid (D.rotPerm * D.edgePerm)) y =
      Quotient.mk _ x → D.upMark l y = true) → l x = 0 := by
    intro x hx
    by_contra h0
    obtain ⟨y, hy, hly⟩ := hl.2.2.1 x h0
    have h1 := hx y (Quotient.sound hy.symm)
    unfold upMark at h1
    rw [decide_eq_true_eq] at h1
    omega
  refine Nat.card_le_card_of_injective
    (fun q => Quotient.liftOn q.1 (fun x => Quotient.mk D.pieceSetoid x.1)
      (fun x y hxy => Quotient.sound (reflTransGen_adj_of_sameCycle hxy))) ?_
  rintro ⟨q, hq⟩ ⟨q', hq'⟩ h
  induction q using Quotient.inductionOn with
  | h x =>
    induction q' using Quotient.inductionOn with
    | h x' =>
      apply Subtype.ext
      have hp : Relation.ReflTransGen D.Adj x.1 x'.1 := Quotient.exact h
      exact Quotient.sound (hl.2.2.2 x x' (hzero x hq) (hzero x' hq') hp)

/-- In a planar code, a face on which two consecutive corners lie at the same crossing gives a
curl: an arc from a dart to the next dart at the same crossing. -/
theorem IsPlanar.exists_curl_of_faceNext_fst_eq (hD : D.IsPlanar) (x : D.Dart)
    (h : (D.faceNext x).1 = x.1) : ∃ d, D.edge d = D.rot d := by
  obtain ⟨χ, h1, h2⟩ := hD.exists_checkerboard
  have hk : ∀ i k : ZMod 4, k = i ∨ k = i + 1 ∨ k = i + 2 ∨ k = i - 1 := by decide
  obtain ⟨c, i⟩ := x
  obtain ⟨e, hE⟩ : ∃ e, D.edge (c, i) = e := ⟨_, rfl⟩
  obtain ⟨c', k⟩ := e
  have hc : c' = c := by
    have h' : (D.faceNext (c, i)).1 = c' := by
      unfold faceNext rot
      rw [hE]
    rw [← h', h]
  subst hc
  rcases hk i k with rfl | rfl | rfl | rfl
  · exact absurd hE (D.edge_ne _)
  · exact ⟨(c', i), hE⟩
  · have h3 := h2 (c', i)
    rw [hE] at h3
    have h4 := D.checkerboard_opp h1 h2 (c', i)
    have h5 : χ (c', i + 2) = χ (c', i) := h4
    rw [h5] at h3
    cases hχ : χ (c', i) <;> rw [hχ] at h3 <;> exact absurd h3 (by decide)
  · refine ⟨(c', i - 1), ?_⟩
    have h3 : D.edge (c', i - 1) = (c', i) := by rw [← hE, D.edge_edge]
    rw [h3]
    unfold rot
    simp

/-- **Reducible faces of a planar code.**  Let `l` be a depth function of a planar code with at
least one crossing.  Then the code has a curl (an arc from a dart to the next dart at the same
crossing), or a face with two sides at two different crossings, or a face with three sides at
three different crossings one of whose corners is a top corner: the face is deeper by one than
the two faces next to it at this crossing and deeper by two than the opposite face. -/
theorem IsPlanar.exists_curl_or_bigon_or_triangle (hD : D.IsPlanar) (hn : 0 < D.numCrossings)
    {l : D.Dart → ℕ} (hl : D.IsDepth l) :
    (∃ d, D.edge d = D.rot d) ∨
      (∃ a b : D.Dart, a.1 ≠ b.1 ∧ D.edge (D.rot a) = b ∧ D.edge (D.rot b) = a) ∨
      ∃ a b c : D.Dart, a.1 ≠ b.1 ∧ b.1 ≠ c.1 ∧ a.1 ≠ c.1 ∧
        D.edge (D.rot a) = b ∧ D.edge (D.rot b) = c ∧ D.edge (D.rot c) = a ∧
        l (D.rot a) = l a + 1 ∧ l (D.rot a) = l (D.rot (D.rot a)) + 1 ∧
        l (D.rot a) = l (D.rot (D.rot (D.rot a))) + 2 := by
  rcases exists_reducible_face (D.upMark l) hD hn hl.upMark_edge hl.card_upMark
    hl.card_marked_faces_le with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x₁, hx, hT⟩
  · exact Or.inl ⟨D.edge x, by rw [D.edge_edge]; exact hx.symm⟩
  · by_cases hc : (D.faceNext x).1 = x.1
    · exact Or.inl (hD.exists_curl_of_faceNext_fst_eq x hc)
    · refine Or.inr (Or.inl ⟨D.edge (D.faceNext x), D.edge x, ?_, ?_, ?_⟩)
      · have h0 : (D.rot (D.edge (D.faceNext x))).1 = x.1 := congrArg Prod.fst hx
        have h1 : (D.edge (D.faceNext x)).1 = x.1 := h0
        have h2 : (D.edge x).1 = (D.faceNext x).1 := rfl
        rw [h1, h2]
        exact fun h => hc h.symm
      · have h1 : D.rot (D.edge (D.faceNext x)) = x := hx
        rw [h1]
      · rfl
  · obtain ⟨x₂, hx₂⟩ : ∃ x₂, x₂ = D.faceNext x₁ := ⟨_, rfl⟩
    obtain ⟨x₃, hx₃⟩ : ∃ x₃, x₃ = D.faceNext x₂ := ⟨_, rfl⟩
    rw [← hx₂, ← hx₃] at hx
    by_cases hc₁ : x₂.1 = x₁.1
    · exact Or.inl (hD.exists_curl_of_faceNext_fst_eq x₁ (hx₂ ▸ hc₁))
    by_cases hc₂ : x₃.1 = x₂.1
    · exact Or.inl (hD.exists_curl_of_faceNext_fst_eq x₂ (hx₃ ▸ hc₂))
    by_cases hc₃ : x₁.1 = x₃.1
    · exact Or.inl (hD.exists_curl_of_faceNext_fst_eq x₃ (by rw [hx]; exact hc₃))
    have ra : D.rot (D.edge x₃) = x₁ := hx
    have rb : D.rot (D.edge x₁) = x₂ := hx₂.symm
    have rc : D.rot (D.edge x₂) = x₃ := hx₃.symm
    have ea' : (D.rot (D.edge x₃)).1 = x₁.1 := congrArg Prod.fst ra
    have eb' : (D.rot (D.edge x₁)).1 = x₂.1 := congrArg Prod.fst rb
    have ec' : (D.rot (D.edge x₂)).1 = x₃.1 := congrArg Prod.fst rc
    have ea : (D.edge x₃).1 = x₁.1 := ea'
    have eb : (D.edge x₁).1 = x₂.1 := eb'
    have ec : (D.edge x₂).1 = x₃.1 := ec'
    have hpred : (x₁.1, x₁.2 - 1) = D.edge x₃ := by
      rw [← ra]
      unfold rot
      simp
    have hsucc : (x₁.1, x₁.2 + 1) = D.rot x₁ := rfl
    unfold isTop at hT
    rw [hpred, hsucc] at hT
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hT
    obtain ⟨⟨hu₁, hu₂⟩, hu₃⟩ := hT
    unfold upMark at hu₁ hu₂ hu₃
    rw [decide_eq_true_eq] at hu₁
    rw [decide_eq_false_iff_not] at hu₂ hu₃
    have f1 := hl.apply_rot (D.edge x₃)
    have f2 := hl.apply_rot x₁
    have f3 := hl.apply_rot (D.rot x₁)
    have s2 := hl.2.1 x₁
    have s3 := hl.2.1 (D.rot x₁)
    rw [ra] at f1
    refine Or.inr (Or.inr ⟨D.edge x₃, D.edge x₁, D.edge x₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · rw [ea, eb]
      exact fun h => hc₁ h.symm
    · rw [eb, ec]
      exact fun h => hc₂ h.symm
    · rw [ea, ec]
      exact hc₃
    · rw [ra]
    · rw [rb]
    · rw [rc]
    · rw [ra]
      omega
    · rw [ra]
      omega
    · rw [ra]
      omega

end Diagram.PD
