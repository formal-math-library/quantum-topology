import Canon.CombinatorialMap.SquareTorus
import Canon.CombinatorialMap.Chain
import Canon.Lemmas.ToricCode.CodeSpace

/-!
# Stars, face boundaries and genus of the square lattice on the torus

Lemmas on `CombinatorialMapB.squareTorus`, in the coordinates of the toric code
(`Canon/ToricCode.lean`).

## Main results

* `CombinatorialMapB.squareTorus_star`, `CombinatorialMapB.squareTorus_dual_star`: its stars and
  the boundaries of its faces, which are the stars of the dual map, are the bit patterns
  `ToricCode.starVec` and `ToricCode.faceVec` of the toric code.
* `CombinatorialMapB.squareTorus_hasGenus`: it has genus `1`.
-/

namespace CombinatorialMapB

variable (L : ℕ) [NeZero L]

/-- The vertex of a dart of the square lattice is its base point. -/
theorem squareTorus_vert (d : ZMod L × ZMod L × Fin 4) :
    (squareTorus L).vert d = (d.1, d.2.1) := rfl

/-- The edge of a dart of the square lattice, in the coordinates of the toric code. -/
theorem squareTorus_edge (d : ZMod L × ZMod L × Fin 4) :
    (squareTorus L).edge d = squareTorusEdge L d := rfl

/-- The face of a dart of the square lattice is the square on its left. -/
theorem squareTorus_face (d : ZMod L × ZMod L × Fin 4) :
    (squareTorus L).face d = squareTorusFace L d := rfl

/-- The stars of the vertices of the square lattice on the torus are the bit patterns of the
vertex operators of the toric code. -/
theorem squareTorus_star (s : ZMod L × ZMod L) :
    (squareTorus L).star s = ToricCode.starVec L s := by
  funext e
  have hset : (Finset.univ.filter fun d : ZMod L × ZMod L × Fin 4 =>
      (squareTorus L).vert d = s ∧ (squareTorus L).edge d = e) =
      (Finset.univ.filter fun k : Fin 4 => squareTorusEdge L (s.1, s.2, k) = e).image
        fun k => (s.1, s.2, k) := by
    ext ⟨x, y, k⟩
    rw [Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, squareTorus_vert, squareTorus_edge]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨k, h, rfl⟩
    · rintro ⟨j, hj, h⟩
      obtain ⟨rfl, rfl, rfl⟩ := Prod.ext_iff.1 h |>.imp id Prod.ext_iff.1
      exact ⟨rfl, hj⟩
  have hinj : Function.Injective fun k : Fin 4 => ((s.1, s.2, k) : ZMod L × ZMod L × Fin 4) :=
    fun a b h => (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).2
  rw [star, hset, Finset.card_image_of_injective _ hinj, Finset.card_filter, Nat.cast_sum,
    Fin.sum_univ_four]
  rw [show squareTorusEdge L (s.1, s.2, 0) = (s.1, s.2, 0) from rfl,
    show squareTorusEdge L (s.1, s.2, 1) = (s.1, s.2, 1) from rfl,
    show squareTorusEdge L (s.1, s.2, 2) = (s.1 - 1, s.2, 0) from rfl,
    show squareTorusEdge L (s.1, s.2, 3) = (s.1, s.2 - 1, 1) from rfl]
  simp only [ToricCode.starVec, Pi.add_apply, Pi.single_apply, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, eq_comm (a := e)]
  ring

/-- The boundaries of the faces of the square lattice on the torus, the stars of the dual map,
are the bit patterns of the face operators of the toric code. -/
theorem squareTorus_dual_star (p : ZMod L × ZMod L) :
    (squareTorus L).dual.star p = ToricCode.faceVec L p := by
  funext e
  have hset : (Finset.univ.filter fun d : ZMod L × ZMod L × Fin 4 =>
      (squareTorus L).face d = p ∧ (squareTorus L).edge d = e) =
      (Finset.univ.filter fun j : Fin 4 => squareTorusEdge L (squareTorusCorner L p j) = e).image
        (squareTorusCorner L p) := by
    ext d
    rw [Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, squareTorus_face, squareTorus_edge]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨d.2.2, by rw [squareTorusCorner_face]; exact h, squareTorusCorner_face L d⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨squareTorusFace_corner L p j, hj⟩
  have hinj : Function.Injective (squareTorusCorner L p) := fun a b h => by
    rw [← squareTorusCorner_snd_snd L p a, h, squareTorusCorner_snd_snd]
  change ((Finset.univ.filter fun d : ZMod L × ZMod L × Fin 4 =>
    (squareTorus L).face d = p ∧ (squareTorus L).edge d = e).card : ZMod 2) = _
  rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_filter, Nat.cast_sum,
    Fin.sum_univ_four]
  rw [show squareTorusEdge L (squareTorusCorner L p 0) = (p.1, p.2, 0) by
      simp [squareTorusCorner, squareTorusFace, squareTorusEdge],
    show squareTorusEdge L (squareTorusCorner L p 1) = (p.1 + 1, p.2, 1) by
      simp [squareTorusCorner, squareTorusFace, squareTorusEdge],
    show squareTorusEdge L (squareTorusCorner L p 2) = (p.1, p.2 + 1, 0) by
      simp [squareTorusCorner, squareTorusFace, squareTorusEdge],
    show squareTorusEdge L (squareTorusCorner L p 3) = (p.1, p.2, 1) by
      simp [squareTorusCorner, squareTorusFace, squareTorusEdge]]
  simp only [ToricCode.faceVec, Pi.add_apply, Pi.single_apply, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, eq_comm (a := e)]
  ring

omit [NeZero L] in
/-- Powers of the rotation of the square lattice add to the direction of a dart. -/
theorem squareTorusRot_pow_apply (n : ℕ) (x y : ZMod L) (k : Fin 4) :
    (squareTorusRot L ^ n) (x, y, k) = (x, y, k + n • 1) := by
  rw [← Equiv.Perm.iterate_eq_pow, squareTorusRot_iterate]

omit [NeZero L] in
/-- Going along the edge to the east and turning back by a half turn, `n` times, moves the
eastward dart `n` vertices to the east. -/
theorem squareTorus_east_pow_apply (n : ℕ) (x y : ZMod L) :
    ((squareTorusRot L ^ 2 * squareTorusFlip L) ^ n) (x, y, 0) = (x + n, y, 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.mul_apply]
    change (squareTorusRot L ^ 2) (x + n + 1, y, 2) = _
    rw [squareTorusRot_pow_apply, Nat.cast_succ, add_assoc]
    rfl

omit [NeZero L] in
/-- Going along the edge to the north and turning back by a half turn, `n` times, moves the
northward dart `n` vertices to the north. -/
theorem squareTorus_north_pow_apply (n : ℕ) (x y : ZMod L) :
    ((squareTorusRot L ^ 2 * squareTorusFlip L) ^ n) (x, y, 1) = (x, y + n, 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.mul_apply]
    change (squareTorusRot L ^ 2) (x, y + n + 1, 3) = _
    rw [squareTorusRot_pow_apply, Nat.cast_succ, add_assoc]
    rfl

/-- The rotation and the flip of the square lattice on the torus carry every dart to every other
dart. -/
theorem squareTorus_connected (d d' : ZMod L × ZMod L × Fin 4) :
    ∃ s ∈ Subgroup.closure {(squareTorus L).rot, (squareTorus L).flip}, s d = d' := by
  obtain ⟨x, y, k⟩ := d
  obtain ⟨x', y', k'⟩ := d'
  obtain ⟨a, -, ha⟩ := exists_lt_four_add_nsmul k 0
  obtain ⟨c, -, hc⟩ := exists_lt_four_add_nsmul 1 k'
  have hr : squareTorusRot L ∈ Subgroup.closure {squareTorusRot L, squareTorusFlip L} :=
    Subgroup.subset_closure (by simp)
  have hf : squareTorusFlip L ∈ Subgroup.closure {squareTorusRot L, squareTorusFlip L} :=
    Subgroup.subset_closure (by simp)
  have hs := mul_mem (pow_mem hr 2) hf
  refine ⟨squareTorusRot L ^ c * ((squareTorusRot L ^ 2 * squareTorusFlip L) ^ (y' - y).val *
    (squareTorusRot L * ((squareTorusRot L ^ 2 * squareTorusFlip L) ^ (x' - x).val *
      squareTorusRot L ^ a))),
    mul_mem (pow_mem hr c) (mul_mem (pow_mem hs _) (mul_mem hr (mul_mem (pow_mem hs _)
      (pow_mem hr a)))), ?_⟩
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    squareTorusRot_pow_apply L a x y k, ha, squareTorus_east_pow_apply L _ x y,
    ZMod.natCast_zmod_val, add_sub_cancel]
  change (squareTorusRot L ^ c) (((squareTorusRot L ^ 2 * squareTorusFlip L) ^ (y' - y).val)
    (x', y, 1)) = _
  rw [squareTorus_north_pow_apply L _ x' y, ZMod.natCast_zmod_val, add_sub_cancel,
    squareTorusRot_pow_apply L c x' y' 1, hc]

/-- The square lattice on the torus is a cell decomposition of a surface of genus `1`. -/
theorem squareTorus_hasGenus : (squareTorus L).HasGenus 1 := by
  refine ⟨⟨(0, 0, 0)⟩, squareTorus_connected L, ?_⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, Fintype.card_fin]
  push_cast
  ring

end CombinatorialMapB
