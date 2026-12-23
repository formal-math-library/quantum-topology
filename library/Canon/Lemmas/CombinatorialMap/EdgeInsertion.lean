import Canon.CombinatorialMap.Move
import Canon.Lemmas.CombinatorialMap.VertexInsertion

/-!
# A new edge across a face of a combinatorial map

Two corners of one face at two different vertices can be joined by a new edge across the face,
so the inverse of the move M2 applies to them. Putting the new edge along a regular edge `a` gives
a second edge beside it; erasing `a` then gives back the map, with the new edge in the place of
`a`.

## Main results

* `CombinatorialMapB.exists_isEdgeErasure_inl`: the map with the new edge.
* `CombinatorialMapB.exists_isEdgeErasure_parallel`: the second edge beside a regular edge.
-/

universe u

namespace CombinatorialMapB

open Equiv

/-- A set that a permutation of a finite type maps into itself contains the cycle of each of its
points. -/
theorem mem_of_sameCycle_of_mapsTo {X : Type*} [Finite X] {π : Perm X} {S : Set X}
    (hS : Set.MapsTo π S S) {a b : X} (ha : a ∈ S) (h : π.SameCycle a b) : b ∈ S := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  rw [← Perm.iterate_eq_pow]
  exact hS.iterate n ha

section

variable {D V E F : Type u} [Finite D] [DecidableEq D]

/-- The rotation of the map with a new edge from the corner before `x` to the corner before `y`:
the new dart `Sum.inr false` comes next after `x` at its vertex and `Sum.inr true` next after
`y`. -/
def chordRot (M : CombinatorialMapB D V E F) (x y : D) : Perm (D ⊕ Bool) :=
  Perm.sumCongr M.rot 1 * swap (Sum.inl x) (Sum.inr false) * swap (Sum.inl y) (Sum.inr true)

variable (M : CombinatorialMapB D V E F) {x y : D}

/-- The rotation with a chord sends the first corner to the first new dart. -/
theorem chordRot_inl_left (h : x ≠ y) : chordRot M x y (Sum.inl x) = Sum.inr false := by
  simp [chordRot, swap_apply_def, h]

/-- The rotation with a chord sends the second corner to the second new dart. -/
theorem chordRot_inl_right : chordRot M x y (Sum.inl y) = Sum.inr true := by
  simp [chordRot, swap_apply_def]

/-- The first new dart goes on to the old successor of the first corner. -/
theorem chordRot_inr_false : chordRot M x y (Sum.inr false) = Sum.inl (M.rot x) := by
  simp [chordRot, swap_apply_def]

/-- The second new dart goes on to the old successor of the second corner. -/
theorem chordRot_inr_true (h : x ≠ y) : chordRot M x y (Sum.inr true) = Sum.inl (M.rot y) := by
  simp [chordRot, swap_apply_def, h.symm]

/-- Away from the two corners the rotation with a chord is the old rotation. -/
theorem chordRot_inl_of_ne {a : D} (h1 : a ≠ x) (h2 : a ≠ y) :
    chordRot M x y (Sum.inl a) = Sum.inl (M.rot a) := by
  simp [chordRot, swap_apply_def, h1, h2]

/-- The vertices of the darts, with the two new darts at the vertices of `x` and `y`, are kept
by the new rotation. -/
theorem sumElim_vert_chordRot (h : x ≠ y) (z : D ⊕ Bool) :
    Sum.elim M.vert (fun i => M.vert (bif i then y else x)) (chordRot M x y z) =
      Sum.elim M.vert (fun i => M.vert (bif i then y else x)) z := by
  have hrot : ∀ a, M.vert (M.rot a) = M.vert a := fun a => by
    rw [M.vert_eq_iff]
    exact (Perm.sameCycle_apply_left).2 (Perm.SameCycle.refl _ _)
  rcases z with a | (_ | _)
  · by_cases h1 : a = x
    · rw [h1, chordRot_inl_left M h]; rfl
    · by_cases h2 : a = y
      · rw [h2, chordRot_inl_right M]; rfl
      · rw [chordRot_inl_of_ne M h1 h2]; exact hrot a
  · rw [chordRot_inr_false M]; exact hrot x
  · rw [chordRot_inr_true M h]; exact hrot y

/-- The map with a new edge from the corner before `x` to the corner before `y`. Its cells are
the cycles of its permutations. -/
def chordMap (x y : D) : CombinatorialMapB (D ⊕ Bool)
    (Quotient (Perm.SameCycle.setoid (chordRot M x y)))
    (Quotient (Perm.SameCycle.setoid (Perm.sumCongr M.flip boolNot)))
    (Quotient (Perm.SameCycle.setoid ((chordRot M x y)⁻¹ * Perm.sumCongr M.flip boolNot))) where
  rot := chordRot M x y
  flip := Perm.sumCongr M.flip boolNot
  vert := Quotient.mk _
  edge := Quotient.mk _
  face := Quotient.mk _
  flip_flip := by rintro (a | (_ | _)) <;> simp [M.flip_flip]
  flip_ne := by rintro (a | (_ | _)) <;> simp [M.flip_ne]
  vert_surjective := Quotient.mk_surjective
  edge_surjective := Quotient.mk_surjective
  face_surjective := Quotient.mk_surjective
  vert_eq_iff := fun _ _ => Quotient.eq
  edge_eq_iff := fun a b => Quotient.eq.trans
    (sameCycle_iff_eq_or_eq_apply (by rintro (a | (_ | _)) <;> simp [M.flip_flip]) a b)
  face_eq_iff := fun _ _ => Quotient.eq

/-- A step of the boundary walk of the new map, read from the step of the given map. -/
theorem chordMap_faceStep_inl (h : x ≠ y) (a : D) :
    ((chordMap M x y).rot⁻¹ * (chordMap M x y).flip) (Sum.inl a) =
      if (M.rot⁻¹ * M.flip) a = x then Sum.inr false
      else if (M.rot⁻¹ * M.flip) a = y then Sum.inr true
      else Sum.inl ((M.rot⁻¹ * M.flip) a) := by
  have ha : M.flip a = M.rot ((M.rot⁻¹ * M.flip) a) := by simp
  rw [Perm.mul_apply, Perm.inv_eq_iff_eq]
  change Sum.inl (M.flip a) = chordRot M x y _
  split_ifs with h1 h2
  · rw [chordRot_inr_false, ← h1, ← ha]
  · rw [chordRot_inr_true M h, ← h2, ← ha]
  · rw [chordRot_inl_of_ne M h1 h2, ← ha]

/-- The face step from the first new dart goes to the second corner. -/
theorem chordMap_faceStep_inr_false :
    ((chordMap M x y).rot⁻¹ * (chordMap M x y).flip) (Sum.inr false) = Sum.inl y := by
  rw [Perm.mul_apply, Perm.inv_eq_iff_eq]
  exact (chordRot_inl_right M).symm

/-- The face step from the second new dart goes to the first corner. -/
theorem chordMap_faceStep_inr_true (h : x ≠ y) :
    ((chordMap M x y).rot⁻¹ * (chordMap M x y).flip) (Sum.inr true) = Sum.inl x := by
  rw [Perm.mul_apply, Perm.inv_eq_iff_eq]
  exact (chordRot_inl_left M h).symm

/-- The ends of the new edge are at the vertices of `x` and `y`. -/
theorem vert_eq_of_chordMap_vert_eq (h : x ≠ y) {z z' : D ⊕ Bool}
    (hz : (chordMap M x y).vert z = (chordMap M x y).vert z') :
    Sum.elim M.vert (fun i => M.vert (bif i then y else x)) z =
      Sum.elim M.vert (fun i => M.vert (bif i then y else x)) z' :=
  (mem_of_sameCycle_of_mapsTo (S := {w | Sum.elim M.vert (fun i => M.vert (bif i then y else x)) w =
    Sum.elim M.vert (fun i => M.vert (bif i then y else x)) z})
    (fun w hw => (sumElim_vert_chordRot M h w).trans hw) rfl
    (((chordMap M x y).vert_eq_iff z z').1 hz)).symm

/-- Two corners of one face at different vertices: the given map is the new map with the new edge
erased. -/
theorem chordMap_isEdgeErasure (hf : M.face x = M.face y) (hv : M.vert x ≠ M.vert y) :
    (chordMap M x y).IsEdgeErasure M Sum.inl (Sum.inr false) := by
  have hxy : x ≠ y := fun h => hv (by rw [h])
  have hflip : (chordMap M x y).flip (Sum.inr false) = Sum.inr true := rfl
  refine ⟨fun h => hv ?_, fun h => ?_, Sum.inl_injective, ?_, fun _ => rfl, fun a => ?_⟩
  · rw [hflip] at h
    exact vert_eq_of_chordMap_vert_eq M hxy h
  · rw [hflip, face_eq_iff] at h
    -- the walk from `y` up to the first `x`
    obtain ⟨n, hn⟩ := ((M.face_eq_iff y x).1 hf.symm).exists_nat_pow_eq
    classical
    have hex : ∃ i, ((M.rot⁻¹ * M.flip) ^ i) y = x := ⟨n, hn⟩
    set p := Nat.find hex with hp
    have hx : ((M.rot⁻¹ * M.flip) ^ p) y = x := Nat.find_spec hex
    have hmin : ∀ i < p, ((M.rot⁻¹ * M.flip) ^ i) y ≠ x := fun i hi => Nat.find_min hex hi
    let S : Set (D ⊕ Bool) := insert (Sum.inr false)
      {z | ∃ i < p, z = Sum.inl (((M.rot⁻¹ * M.flip) ^ i) y)}
    have hS : Set.MapsTo ((chordMap M x y).rot⁻¹ * (chordMap M x y).flip) S S := by
      rintro z (rfl | ⟨i, hi, rfl⟩)
      · refine Or.inr ⟨0, Nat.pos_of_ne_zero fun h0 => hxy ?_, ?_⟩
        · rw [h0, pow_zero] at hx
          exact hx.symm
        · rw [chordMap_faceStep_inr_false, pow_zero, Perm.one_apply]
      · have hs : (M.rot⁻¹ * M.flip) (((M.rot⁻¹ * M.flip) ^ i) y) =
            ((M.rot⁻¹ * M.flip) ^ (i + 1)) y := by
          rw [pow_succ']; rfl
        rw [chordMap_faceStep_inl M hxy, hs]
        by_cases h1 : ((M.rot⁻¹ * M.flip) ^ (i + 1)) y = x
        · rw [if_pos h1]
          exact Or.inl rfl
        · have h2 : ((M.rot⁻¹ * M.flip) ^ (i + 1)) y ≠ y := fun h2 => by
            refine hmin (p - (i + 1)) (by omega) ?_
            have h3 := hx
            rw [show p = p - (i + 1) + (i + 1) by omega, pow_add, Perm.mul_apply, h2] at h3
            exact h3
          have h4 : i + 1 < p := by
            rcases Nat.lt_or_ge (i + 1) p with h4 | h4
            · exact h4
            · exact absurd (by rwa [show p = i + 1 by omega] at hx) h1
          rw [if_neg h1, if_neg h2]
          exact Or.inr ⟨i + 1, h4, rfl⟩
    rcases mem_of_sameCycle_of_mapsTo hS (Or.inl rfl) h with h' | ⟨i, -, h'⟩
    · exact Bool.noConfusion (Sum.inr_injective h')
    · exact Sum.inr_ne_inl h'
  · rw [hflip]
    ext (a | (_ | _)) <;> simp
  · have hx' : (chordMap M x y).rot (Sum.inr false) = Sum.inl (M.rot x) := chordRot_inr_false M
    have hy' : (chordMap M x y).rot (Sum.inr true) = Sum.inl (M.rot y) := chordRot_inr_true M hxy
    by_cases h1 : a = x
    · refine ⟨1, ?_, fun m hm => ?_⟩
      · subst h1
        change _ = chordRot M a y (chordRot M a y (Sum.inl a))
        rw [chordRot_inl_left M hxy, chordRot_inr_false]
      · obtain rfl : m = 0 := by omega
        left
        subst h1
        exact chordRot_inl_left M hxy
    · by_cases h2 : a = y
      · refine ⟨1, ?_, fun m hm => ?_⟩
        · subst h2
          change _ = chordRot M x a (chordRot M x a (Sum.inl a))
          rw [chordRot_inl_right, chordRot_inr_true M hxy]
        · obtain rfl : m = 0 := by omega
          right
          subst h2
          exact chordRot_inl_right M
      · exact ⟨0, (chordRot_inl_of_ne M h1 h2).symm, fun m hm => absurd hm (Nat.not_lt_zero m)⟩

end

variable {D V E F : Type u} [Finite D]

/-- Two corners of one face at different vertices can be joined by a new edge across the face:
there is a map with two more darts from which `M` is obtained by erasing the edge of the new dart
`Sum.inr false`. -/
theorem exists_isEdgeErasure_inl (M : CombinatorialMapB D V E F) {x y : D}
    (hf : M.face x = M.face y) (hv : M.vert x ≠ M.vert y) :
    ∃ (V₂ E₂ F₂ : Type u) (M₂ : CombinatorialMapB (D ⊕ Bool) V₂ E₂ F₂),
      M₂.IsEdgeErasure M Sum.inl (Sum.inr false) ∧
        M₂.flip (Sum.inr false) = Sum.inr true ∧
        (M₂.rot⁻¹ * M₂.flip) (Sum.inr false) = Sum.inl y ∧
        (M₂.rot⁻¹ * M₂.flip) (Sum.inr true) = Sum.inl x := by
  classical
  exact ⟨_, _, _, chordMap M x y, chordMap_isEdgeErasure M hf hv, rfl,
    chordMap_faceStep_inr_false M, chordMap_faceStep_inr_true M fun h => hv (by rw [h])⟩

/-- A second edge beside a regular edge: there is a map with two more darts from which `M` is
obtained by erasing the new edge, and also by erasing the edge of `a`, the new dart
`Sum.inr false` then taking the place of `a`. -/
theorem exists_isEdgeErasure_parallel (M : CombinatorialMapB D V E F) {a : D}
    (hv : M.vert a ≠ M.vert (M.flip a)) :
    ∃ (V₂ E₂ F₂ : Type u) (M₂ : CombinatorialMapB (D ⊕ Bool) V₂ E₂ F₂) (ι : D → D ⊕ Bool),
      M₂.IsEdgeErasure M Sum.inl (Sum.inr false) ∧ M₂.IsEdgeErasure M ι (Sum.inl a) ∧
        M₂.flip (Sum.inr false) = Sum.inr true ∧ ι a = Sum.inr false ∧
        ι (M.flip a) = Sum.inr true ∧ ∀ b, b ≠ a → b ≠ M.flip a → ι b = Sum.inl b := by
  classical
  set y := (M.rot⁻¹ * M.flip) a with hy
  have hry : M.rot y = M.flip a := by simp [hy]
  have hvy : M.vert y = M.vert (M.flip a) := by
    rw [M.vert_eq_iff, ← hry]
    exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  have hvxy : M.vert a ≠ M.vert y := hvy ▸ hv
  have hay : a ≠ y := fun h => hvxy (by rw [← h])
  have hne : M.flip a ≠ a := M.flip_ne a
  have hf : M.face a = M.face y := by
    rw [M.face_eq_iff]
    exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  let ι : D → D ⊕ Bool := fun b =>
    if b = a then Sum.inr false else if b = M.flip a then Sum.inr true else Sum.inl b
  have hιa : ι a = Sum.inr false := if_pos rfl
  have hιa' : ι (M.flip a) = Sum.inr true := by simp [ι, hne]
  have hι : ∀ b, b ≠ a → b ≠ M.flip a → ι b = Sum.inl b := fun b h1 h2 => by simp [ι, h1, h2]
  refine ⟨_, _, _, chordMap M a y, ι, chordMap_isEdgeErasure M hf hvxy, ?_, rfl, hιa, hιa', hι⟩
  refine ⟨fun h => hv ?_, fun h => ?_, ?_, ?_, fun b => ?_, fun b => ?_⟩
  · exact vert_eq_of_chordMap_vert_eq M hay h
  · rw [face_eq_iff] at h
    have hS : Set.MapsTo ((chordMap M a y).rot⁻¹ * (chordMap M a y).flip)
        ({Sum.inl a, Sum.inr true} : Set (D ⊕ Bool)) {Sum.inl a, Sum.inr true} := by
      rintro z (rfl | rfl)
      · right
        rw [chordMap_faceStep_inl M hay, ← hy, if_neg hay.symm, if_pos rfl]
        rfl
      · left
        exact chordMap_faceStep_inr_true M hay
    rcases mem_of_sameCycle_of_mapsTo hS (Or.inl rfl) h with h' | h'
    · exact hne (Sum.inl_injective h')
    · exact Sum.inl_ne_inr h'
  · intro b c hbc
    by_cases h1 : b = a <;> by_cases h2 : b = M.flip a <;> by_cases h3 : c = a <;>
      by_cases h4 : c = M.flip a <;> simp_all [ι]
  · ext z
    change (∃ b, ι b = z) ↔ ¬ (z = Sum.inl a ∨ z = Sum.inl (M.flip a))
    constructor
    · rintro ⟨b, rfl⟩
      by_cases h1 : b = a <;> by_cases h2 : b = M.flip a <;> simp_all [ι]
    · intro hz
      rcases z with b | (_ | _)
      · exact ⟨b, hι b (fun h => hz (Or.inl (by rw [h]))) fun h => hz (Or.inr (by rw [h]))⟩
      · exact ⟨a, hιa⟩
      · exact ⟨M.flip a, hιa'⟩
  · by_cases h1 : b = a
    · rw [h1, hιa, hιa']
      rfl
    · by_cases h2 : b = M.flip a
      · rw [h2, M.flip_flip, hιa', hιa]
        rfl
      · rw [hι b h1 h2, hι _ (fun h => h2 (by rw [← h, M.flip_flip]))
          (fun h => h1 (M.flip.injective h))]
        rfl
  · -- the next dart around a vertex, the darts `a` and `flip a` passed over
    have hra' : ∀ c, M.rot c = M.flip a ↔ c = y := fun c =>
      ⟨fun h => M.rot.injective (h.trans hry.symm), fun h => h ▸ hry⟩
    have hvr : ∀ c, M.vert (M.rot c) = M.vert c := fun c => by
      rw [M.vert_eq_iff]
      exact Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl _ _)
    by_cases h1 : b = a
    · subst h1
      by_cases h2 : M.rot b = b
      · refine ⟨1, ?_, fun m hm => ?_⟩
        · rw [h2, hιa]
          change _ = chordRot M b y (chordRot M b y (Sum.inr false))
          rw [chordRot_inr_false, h2, chordRot_inl_left M hay]
        · obtain rfl : m = 0 := by omega
          left
          rw [hιa]
          change chordRot M b y (Sum.inr false) = _
          rw [chordRot_inr_false, h2]
      · refine ⟨0, ?_, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
        rw [hι _ h2 fun h => hv (by rw [← h, hvr]), hιa]
        exact (chordRot_inr_false M).symm
    · by_cases h2 : b = M.flip a
      · subst h2
        refine ⟨1, ?_, fun m hm => ?_⟩
        · change _ = chordRot M a y (chordRot M a y (ι (M.flip a)))
          rw [hιa', chordRot_inr_true M hay, hry]
          by_cases h3 : M.flip a = y
          · conv_rhs => rw [h3]
            rw [chordRot_inl_right, h3, hry, hιa']
          · rw [chordRot_inl_of_ne M hne h3, hι]
            · exact fun h => hv (by rw [← h, hvr, h])
            · exact fun h => h3 ((hra' _).1 h)
        · obtain rfl : m = 0 := by omega
          right
          change chordRot M a y (ι (M.flip a)) = Sum.inl (M.flip a)
          rw [hιa', chordRot_inr_true M hay, hry]
      · rw [hι b h1 h2]
        by_cases h3 : b = y
        · subst h3
          refine ⟨0, ?_, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
          rw [hry, hιa']
          exact (chordRot_inl_right M).symm
        · have h4 : chordRot M a y (Sum.inl b) = Sum.inl (M.rot b) := chordRot_inl_of_ne M h1 h3
          by_cases h5 : M.rot b = a
          · refine ⟨1, ?_, fun m hm => ?_⟩
            · rw [h5, hιa]
              change _ = chordRot M a y (chordRot M a y (Sum.inl b))
              rw [h4, h5, chordRot_inl_left M hay]
            · obtain rfl : m = 0 := by omega
              left
              exact h4.trans (by rw [h5])
          · refine ⟨0, ?_, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
            rw [hι _ h5 fun h => h3 ((hra' b).1 h)]
            exact h4.symm

end CombinatorialMapB
