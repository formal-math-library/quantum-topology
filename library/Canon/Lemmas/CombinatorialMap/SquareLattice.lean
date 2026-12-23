import Canon.BordismPresentation.StringNet.Decomposition
import Canon.CombinatorialMap.SquareTorus
import Canon.Lemmas.BordismPresentation.StringNet.Cells.SquareTorus
import Canon.Lemmas.StringNet.Walk

/-!
# The square lattice drawn on the torus

The combinatorial map `CombinatorialMapB.squareTorus L` is that of the square lattice of width
`1 / L` on the torus `ℝ² / ℤ²`.

## Main results

* `CombinatorialMapB.exists_cellDecomposition_squareTorus`
-/

open Set BordismPresentation.StringNet
open scoped Manifold

noncomputable section

namespace CombinatorialMapB

variable {L : ℕ} [NeZero L]

/-- The point of the plane with the least natural coordinates over a lattice point. -/
private def spot (v : ZMod L × ZMod L) : ℂ := ⟨v.1.val, v.2.val⟩

/-- Two points of the plane lie over one point of the torus of width `L` if their coordinates are
congruent modulo `L`. -/
private theorem proj_div_eq_iff {z w : ℂ} : Torus.proj (z / L) = Torus.proj (w / L) ↔
    (∃ m : ℤ, z.re - w.re = L * m) ∧ ∃ m : ℤ, z.im - w.im = L * m := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have key (a b : ℝ) (m : ℤ) : a / L - b / L = m ↔ a - b = L * m := by
    rw [← sub_div, div_eq_iff hL, mul_comm]
  rw [Torus.proj_eq_iff]
  simp only [Complex.div_natCast_re, Complex.div_natCast_im, key]

/-- Natural representatives are congruent to sums. -/
private theorem exists_val_sub {a b : ZMod L} {n : ℤ} :
    a = b + n ↔ ∃ m : ℤ, (a.val : ℝ) - b.val - n = L * m := by
  have h : a = b + n ↔ ((L : ℤ) ∣ (a.val : ℤ) - b.val - n) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_sub, sub_eq_zero]
  rw [h]
  refine exists_congr fun m => ?_
  exact_mod_cast Iff.rfl

/-- The walk along a face of the square lattice. -/
private theorem walk_squareTorus (v : ZMod L × ZMod L) :
    StringNet.walk (squareTorus L) (v.1, v.2, 0) =
      [(v.1, v.2, 0), (v.1 + 1, v.2, 1), (v.1 + 1, v.2 + 1, 2), (v.1, v.2 + 1, 3)] := by
  have hc (j : Fin 4) : (⇑((squareTorus L).rot⁻¹ * (squareTorus L).flip))
      (squareTorusCorner L v j) = squareTorusCorner L v (j + 1) :=
    squareTorusRot_symm_flip_corner L v j
  have h0 : (v.1, v.2, 0) = squareTorusCorner L v 0 := by simp [squareTorusCorner, squareTorusFace]
  rw [h0, StringNet.walk_eq_iterate (squareTorus L) (n := 4) (by simp)]
  · simp only [List.iterate, hc]
    simp [squareTorusCorner, squareTorusFace]
  · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, hc]
    rfl
  · intro m hm hm' h
    have := congrArg (fun d => d.2.2) h
    interval_cases m <;>
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, hc,
        squareTorusCorner_snd_snd, id] at this <;> exact absurd this (by decide)

/-- The point of the torus over a lattice point and a vector in the plane. -/
private def spotAdd (x y : ZMod L) (z : ℂ) : Torus.T := Torus.proj ((spot (x, y) + z) / L)

/-- A lattice vector may be moved from the vector to the lattice point. -/
private theorem spotAdd_add (x y : ZMod L) (m n : ℤ) (z : ℂ) :
    spotAdd (x + (m : ZMod L)) (y + (n : ZMod L)) z = spotAdd x y (⟨m, n⟩ + z) := by
  obtain ⟨m', hm⟩ := exists_val_sub.1 (rfl : x + (m : ZMod L) = x + m)
  obtain ⟨n', hn⟩ := exists_val_sub.1 (rfl : y + (n : ZMod L) = y + n)
  refine proj_div_eq_iff.2 ⟨⟨m', ?_⟩, n', ?_⟩ <;>
    simp only [spot, Complex.add_re, Complex.add_im] <;> linarith

/-- Two points of the torus agree if the vectors differ by the lattice vector between the lattice
points. -/
private theorem spotAdd_eq_iff {x y x' y' : ZMod L} {z z' : ℂ} :
    spotAdd x y z = spotAdd x' y' z' ↔ (∃ m : ℤ, z'.re - z.re = m ∧ x = x' + m) ∧
      ∃ m : ℤ, z'.im - z.im = m ∧ y = y' + m := by
  have key (a b : ZMod L) (r s : ℝ) : (∃ m : ℤ, a.val + r - (b.val + s) = L * m) ↔
      ∃ m : ℤ, s - r = m ∧ a = b + m := by
    constructor
    · rintro ⟨m, h⟩
      refine ⟨a.val - b.val - L * m, by push_cast; linarith, by simp⟩
    · rintro ⟨n, h, h'⟩
      obtain ⟨m, hm⟩ := exists_val_sub.1 h'
      exact ⟨m, by linarith⟩
  exact proj_div_eq_iff.trans (and_congr (key _ _ _ _) (key _ _ _ _))

/-- The sides of the square lattice, drawn on the torus. -/
private def along (d : ZMod L × ZMod L × Fin 4) (t : ℝ) : Torus.T :=
  spotAdd d.1 d.2.1 (t • Torus.dir d.2.2)

/-- The two darts of an edge run along it in opposite directions. -/
private theorem along_flip (d : ZMod L × ZMod L × Fin 4) (t : ℝ) :
    along ((squareTorus L).flip d) t = along d (1 - t) := by
  obtain ⟨x, y, k⟩ := d
  have h (m n : ℤ) (k' : Fin 4) (hd : squareTorusFlipFun L (x, y, k) = (x + m, y + n, k'))
      (hk : (⟨m, n⟩ : ℂ) + t • Torus.dir k' = (1 - t) • Torus.dir k) :
      along (squareTorusFlipFun L (x, y, k)) t = along (x, y, k) (1 - t) :=
    (congrArg (along · t) hd).trans ((spotAdd_add x y m n _).trans (congrArg _ hk))
  fin_cases k
  · exact h 1 0 2 (by simp [squareTorusFlipFun]) (by apply Complex.ext <;> simp [Torus.dir]; ring)
  · exact h 0 1 3 (by simp [squareTorusFlipFun]) (by apply Complex.ext <;> simp [Torus.dir]; ring)
  · exact h (-1) 0 0 (by simp [squareTorusFlipFun, sub_eq_add_neg])
      (by apply Complex.ext <;> simp [Torus.dir]; ring)
  · exact h 0 (-1) 1 (by simp [squareTorusFlipFun, sub_eq_add_neg])
      (by apply Complex.ext <;> simp [Torus.dir]; ring)

/-- Every point inside an edge lies on its dart to the east or to the north. -/
private theorem exists_along_eq (d : ZMod L × ZMod L × Fin 4) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ (x y : ZMod L) (i : Fin 2), (squareTorus L).edge d = (x, y, i) ∧ ∃ s ∈ Ioo (0 : ℝ) 1,
      along d t = spotAdd x y (if i = 0 then ⟨s, 0⟩ else ⟨0, s⟩) := by
  have key (d : ZMod L × ZMod L × Fin 4) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (hd : d.2.2 < 2) :
      ∃ (x y : ZMod L) (i : Fin 2), (squareTorus L).edge d = (x, y, i) ∧ ∃ s ∈ Ioo (0 : ℝ) 1,
        along d t = spotAdd x y (if i = 0 then ⟨s, 0⟩ else ⟨0, s⟩) := by
    obtain ⟨x, y, k⟩ := d
    fin_cases k
    · exact ⟨x, y, 0, rfl, t, ht, congrArg (spotAdd x y)
        (by apply Complex.ext <;> simp [Torus.dir])⟩
    · exact ⟨x, y, 1, rfl, t, ht, congrArg (spotAdd x y)
        (by apply Complex.ext <;> simp [Torus.dir])⟩
    · exact absurd (show (2 : Fin 4) < 2 from hd) (by decide)
    · exact absurd (show (3 : Fin 4) < 2 from hd) (by decide)
  by_cases hd : d.2.2 < 2
  · exact key d t ht hd
  · obtain ⟨x, y, i, h, s, hs, h'⟩ := key ((squareTorus L).flip d) (1 - t)
      ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by
        obtain ⟨x, y, k⟩ := d
        fin_cases k
        · exact absurd (by decide : (0 : Fin 4) < 2) hd
        · exact absurd (by decide : (1 : Fin 4) < 2) hd
        · exact (by decide : (0 : Fin 4) < 2)
        · exact (by decide : (1 : Fin 4) < 2))
    refine ⟨x, y, i, ((squareTorus L).edge_flip_eq d).symm.trans h, s, hs, ?_⟩
    rw [← h', along_flip, sub_sub_cancel]

/-- The point over an integral lattice point. -/
private theorem spotAdd_intCast (x y : ℤ) (z : ℂ) :
    spotAdd (x : ZMod L) y z = Torus.proj ((x + y * Complex.I + z) / L) := by
  have h := spotAdd_add (0 : ZMod L) 0 x y z
  rw [zero_add, zero_add] at h
  refine h.trans (congrArg (fun w => Torus.proj (w / L)) ?_)
  apply Complex.ext <;> simp [spot]

/-- Vectors of the open unit square determine the lattice points. -/
private theorem spotAdd_inj {x y x' y' : ZMod L} {z z' : ℂ} (h : spotAdd x y z = spotAdd x' y' z')
    (hr : |z'.re - z.re| < 1) (hi : |z'.im - z.im| < 1) : (x, y) = (x', y') ∧ z = z' := by
  obtain ⟨⟨m, hm, hx⟩, n, hn, hy⟩ := spotAdd_eq_iff.1 h
  rw [hm, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hr
  rw [hn, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hi
  subst hr hi
  rw [Int.cast_zero, sub_eq_zero] at hm hn
  rw [Int.cast_zero, add_zero] at hx hy
  exact ⟨Prod.ext hx hy, Complex.ext hm.symm hn.symm⟩

/-- The rim of the unit square on its four sides. -/
private theorem rim_quarter {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    rim (t / 4) = ⟨0, 0⟩ + (t : ℂ) ∧ rim ((1 + t) / 4) = ⟨1, 0⟩ + t * Complex.I ∧
      rim ((2 + t) / 4) = ⟨1, 1⟩ + -(t : ℂ) ∧ rim ((3 + t) / 4) = ⟨0, 1⟩ + -(t * Complex.I) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [rim] <;> split_ifs <;> apply Complex.ext <;> simp <;> linarith

variable (L) in
/-- **The square lattice on the torus.**  The combinatorial map `squareTorus L` is that of the
lattice of width `1 / L` drawn on the torus `ℝ² / ℤ²`: the vertex `(x, y)` is the point
`(x / L, y / L)`, its darts run to the east, north, west and south, and the face `(x, y)` is the
square of which it is the lower left corner. -/
theorem exists_cellDecomposition_squareTorus :
    ∃ (b : {b : ZMod L × ZMod L → ZMod L × ZMod L × Fin 4 // ∀ f, (squareTorus L).face (b f) = f})
      (Δ : CellDecomposition Torus.orientation (squareTorus L) b),
      (∀ x y : ℤ, Δ.point (x, y) = Torus.proj ((x + y * Complex.I) / L)) ∧
      (∀ (x y : ℤ) (k : Fin 4) (t : ℝ), Δ.arc (x, y, k) t =
        Torus.proj ((x + y * Complex.I + t * Complex.I ^ (k : ℕ)) / L)) ∧
      ∀ (x y : ℤ) (z : ℂ), Δ.cell (x, y) z = Torus.proj ((x + y * Complex.I + z) / L) := by
  refine ⟨⟨fun v => (v.1, v.2, 0), fun _ => rfl⟩,
    { point := fun v => spotAdd v.1 v.2 0
      arc := along
      cell := fun f z => spotAdd f.1 f.2 z
      point_injective := fun v w h => (spotAdd_inj h (by simp) (by simp)).1
      isPLPath := fun d => ?_
      arc_flip := fun d t _ => along_flip d t
      arc_zero := fun d => congrArg (spotAdd d.1 d.2.1) (zero_smul ℝ _)
      arc_injOn := fun d s hs t ht h => ?_
      arc_notMem := fun d t ht => ?_
      arc_disjoint := fun d d' hd t ht t' ht' h => ?_
      isPLMap_cell := fun f => ?_
      cell_injOn := fun f z hz w hw h => (spotAdd_inj h ?_ ?_).2
      cell_positive := fun f z hz => ?_
      cell_rim := fun f j t ht => ?_
      cell_notMem := fun f z hz => ?_
      cell_disjoint := fun f f' hf z hz z' hz' h => hf (spotAdd_inj h ?_ ?_).1
      cover := fun p => ?_ }, fun x y => ?_, fun x y k t => ?_, spotAdd_intCast⟩
  · refine Torus.isPLMap_proj (g := fun t => (spot (d.1, d.2.1) + t • Torus.dir d.2.2) / L)
      (by fun_prop) fun p => ?_
    exact PL.isAffineSelectionAt_of_eventually_eq_affine
      (((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (Torus.dir d.2.2 / L)).toAffineMap +
        AffineMap.const ℝ ℝ (spot (d.1, d.2.1) / L)) (Filter.Eventually.of_forall fun t => by
          simp [add_div, add_comm, mul_div_assoc])
  · obtain ⟨x, y, k⟩ := d
    have := (spotAdd_inj h ?_ ?_).2
    · fin_cases k <;> simpa [Torus.dir] using this
    all_goals
      obtain ⟨hs, hs'⟩ := hs
      obtain ⟨ht, ht'⟩ := ht
      rw [abs_lt]
      fin_cases k <;> simp [Torus.dir] <;> constructor <;> linarith
  · rintro ⟨v, hv⟩
    obtain ⟨x, y, i, -, s, hs, h⟩ := exists_along_eq d ht
    obtain ⟨⟨m, hm, -⟩, n, hn, -⟩ := spotAdd_eq_iff.1 (hv.trans h)
    fin_cases i
    · exact Torus.ne_int hs.1 hs.2 m (by simpa using hm)
    · exact Torus.ne_int hs.1 hs.2 n (by simpa using hn)
  · obtain ⟨x, y, i, he, s, hs, h₁⟩ := exists_along_eq d ht
    obtain ⟨x', y', i', he', s', hs', h₁'⟩ := exists_along_eq d' ht'
    have h₂ := h₁.symm.trans (h.trans h₁')
    refine hd (he.trans (Eq.trans ?_ he'.symm))
    have hlt : |s' - s| < 1 := abs_lt.2 ⟨by linarith [hs.2, hs'.1], by linarith [hs.1, hs'.2]⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : i' = 0 ∨ i' = 1) with rfl | rfl
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (spotAdd_inj h₂ hlt (by simp)).1
      rfl
    · obtain ⟨⟨m, hm, -⟩, -⟩ := spotAdd_eq_iff.1 h₂.symm
      exact absurd (by simpa using hm) (Torus.ne_int hs.1 hs.2 m)
    · obtain ⟨⟨m, hm, -⟩, -⟩ := spotAdd_eq_iff.1 h₂
      exact absurd (by simpa using hm) (Torus.ne_int hs'.1 hs'.2 m)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (spotAdd_inj h₂ (by simp) hlt).1
      rfl
  · refine Torus.isPLMap_proj (g := fun z => (spot (f.1, f.2) + z) / L) (by fun_prop) fun p => ?_
    exact PL.isAffineSelectionAt_of_eventually_eq_affine
      (((LinearMap.mulRight ℝ (1 / (L : ℂ)))).toAffineMap +
        AffineMap.const ℝ ℂ (spot (f.1, f.2) / L)) (Filter.Eventually.of_forall fun t => by
          simp [add_mul, add_comm, div_eq_mul_inv])
  · exact abs_lt.2 ⟨by linarith [hz.1.2, hw.1.1], by linarith [hz.1.1, hw.1.2]⟩
  · exact abs_lt.2 ⟨by linarith [hz.2.2, hw.2.1], by linarith [hz.2.1, hw.2.2]⟩
  · have hL : (0 : ℝ) < 1 / L := one_div_pos.2 (Nat.cast_pos.2 (NeZero.pos L))
    refine Torus.isPositiveAt_proj (g := fun z => (spot (f.1, f.2) + z) / L)
      (a := (((1 / (L : ℝ)) • LinearMap.id : ℂ →ₗ[ℝ] ℂ)).toAffineMap +
        AffineMap.const ℝ ℂ (spot (f.1, f.2) / L)) ?_ (by fun_prop) ∅ (by simp)
      (Filter.Eventually.of_forall fun z => ⟨_, .inl rfl, ?_⟩)
    · simpa using pow_pos (one_div_pos.1 hL) 2
    · simp [add_comm, div_eq_mul_inv]
      ring
  · obtain ⟨x, y⟩ := f
    obtain ⟨j, hj⟩ := j
    obtain ⟨t0, t1⟩ := ht
    have hw := walk_squareTorus (x, y)
    change j < (StringNet.walk (squareTorus L) (x, y, 0)).length at hj
    change spotAdd x y (rim ((j + t) / (StringNet.walk (squareTorus L) (x, y, 0)).length)) =
      along ((StringNet.walk (squareTorus L) (x, y, 0)).get ⟨j, hj⟩) t
    have key (m n : ℤ) (k : Fin 4) (hk : rim ((j + t) / (4 : ℕ)) = ⟨m, n⟩ + t • Torus.dir k) :
        spotAdd x y (rim ((j + t) / (4 : ℕ))) = along (x + (m : ZMod L), y + (n : ZMod L), k) t :=
      (congrArg (spotAdd x y) hk).trans (spotAdd_add x y m n _).symm
    rw [List.get_eq_getElem]
    simp only [hw, List.length_cons, List.length_nil] at hj ⊢
    interval_cases j
    · simpa using key 0 0 0 (by simpa [Torus.dir] using (rim_quarter t0 t1).1)
    · simpa using key 1 0 1 (by simpa [Torus.dir] using (rim_quarter t0 t1).2.1)
    · simpa using key 1 1 2 (by simpa [Torus.dir] using (rim_quarter t0 t1).2.2.1)
    · simpa using key 0 1 3 (by simpa [Torus.dir] using (rim_quarter t0 t1).2.2.2)
  · rintro (⟨v, hv⟩ | h)
    · obtain ⟨⟨m, hm, -⟩, -⟩ := spotAdd_eq_iff.1 hv
      exact absurd (by simpa using hm) (Torus.ne_int hz.1.1 hz.1.2 m)
    · obtain ⟨⟨x, y, k⟩, t, -, h⟩ := mem_iUnion.1 h
      obtain ⟨⟨m, hm, -⟩, n, hn, -⟩ := spotAdd_eq_iff.1 h
      fin_cases k
      · exact absurd (by simpa [Torus.dir] using hn) (Torus.ne_int hz.2.1 hz.2.2 n)
      · exact absurd (by simpa [Torus.dir] using hm) (Torus.ne_int hz.1.1 hz.1.2 m)
      · exact absurd (by simpa [Torus.dir] using hn) (Torus.ne_int hz.2.1 hz.2.2 n)
      · exact absurd (by simpa [Torus.dir] using hm) (Torus.ne_int hz.1.1 hz.1.2 m)
  · exact abs_lt.2 ⟨by linarith [hz.1.2, hz'.1.1], by linarith [hz.1.1, hz'.1.2]⟩
  · exact abs_lt.2 ⟨by linarith [hz.2.2, hz'.2.1], by linarith [hz.2.1, hz'.2.2]⟩
  · obtain ⟨z, rfl⟩ := Torus.surjective_proj p
    have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
    let w := z * L
    have hz : Torus.proj z = spotAdd (⌊w.re⌋ : ZMod L) ⌊w.im⌋ ⟨Int.fract w.re, Int.fract w.im⟩ := by
      rw [spotAdd_intCast, ← mul_div_cancel_right₀ z hL]
      congr 2
      apply Complex.ext <;> simp [w]
    rw [hz]
    rcases (Int.fract_nonneg w.re).eq_or_lt with hx | hx
    · refine .inl (.inr (mem_iUnion.2 ⟨(_, _, 1), Int.fract w.im,
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, congrArg (spotAdd _ _) ?_⟩))
      apply Complex.ext <;> simp [Torus.dir, ← hx]
    rcases (Int.fract_nonneg w.im).eq_or_lt with hy | hy
    · refine .inl (.inr (mem_iUnion.2 ⟨(_, _, 0), Int.fract w.re,
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, congrArg (spotAdd _ _) ?_⟩))
      apply Complex.ext <;> simp [Torus.dir, ← hy]
    exact .inr (mem_iUnion.2 ⟨(_, _), _, ⟨⟨hx, Int.fract_lt_one _⟩, hy, Int.fract_lt_one _⟩, rfl⟩)
  · refine (spotAdd_intCast x y 0).trans ?_
    rw [add_zero]
  · refine (spotAdd_intCast x y _).trans ?_
    refine congrArg (fun w => Torus.proj ((x + y * Complex.I + w) / L)) ?_
    fin_cases k <;> simp [Torus.dir, pow_succ]

end CombinatorialMapB
