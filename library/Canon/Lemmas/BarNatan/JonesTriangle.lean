/-
The Jones polynomial of a tangle diagram is invariant under the third Reidemeister move.
-/
import Canon.BarNatan.TangleJones
import Canon.BarNatan.OrientedTangle
import Canon.Lemmas.BarNatan.OverState
import Canon.Lemmas.BarNatan.ReidemeisterThreeCube

/-!
# The Jones polynomial and the third Reidemeister move

The two sides of the third Reidemeister move, `BarNatan.OrientedTangleDiagram.triangle` and
`BarNatan.OrientedTangleDiagram.triangle'`, have the same Jones polynomial in the skein module
of the crossingless tangles with six ends (`BarNatan.OrientedTangleDiagram.jones_triangle`),
for all heights and all directions of the three strands.

The weight of a crossing in a state is the product of a factor that depends on the sign of the
crossing alone (`BarNatan.jonesNorm`) and of a factor that depends on which strand is over
alone (`BarNatan.jonesRel`), when the state is read as a state of the diagram whose odd strands
are over (`BarNatan.OrientedTangleDiagram.jones_eq_overState`).  The two triangles have the same
signs, and their smoothings are known: five crossingless matchings of the six ends, one of them
with a loop in one state.  The sums over the eight states agree by the relation
`q * q⁻¹ = 1`, provided the heights of the three strands are those of a diagram.
-/

open LaurentPolynomial

namespace BarNatan

variable {k : ℕ}

namespace SkeinModule

/-- Two smoothings with the same arcs and equally many loops have the same class in the skein
module. -/
theorem mk_eq_mk_of_pair_eq {O O' : Smoothing k} (hp : O'.pair = O.pair)
    (hc : Fintype.card O'.Loop = Fintype.card O.Loop) : mk O' = mk O := by
  have h : (skeinRelations k).mkQ (Finsupp.single O' 1 - Finsupp.single O 1) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨O, O', hp, Or.inl ⟨hc, rfl⟩⟩)
  rw [map_sub, sub_eq_zero] at h
  exact h

/-- A loop is worth `q + q⁻¹` in the skein module: the class of a smoothing with the arcs of
`O` and one loop more is `q + q⁻¹` times the class of `O`. -/
theorem mk_eq_smul_mk_of_card_eq_succ {O O' : Smoothing k} (hp : O'.pair = O.pair)
    (hc : Fintype.card O'.Loop = Fintype.card O.Loop + 1) :
    mk O' = (T 1 + T (-1) : ℤ[T;T⁻¹]) • mk O := by
  have h : (Finsupp.single O (T 1 + T (-1)) : Smoothing k →₀ ℤ[T;T⁻¹]) =
      (T 1 + T (-1) : ℤ[T;T⁻¹]) • Finsupp.single O 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have h2 : (skeinRelations k).mkQ
      (Finsupp.single O' 1 - Finsupp.single O (T 1 + T (-1))) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨O, O', hp, Or.inr ⟨hc, rfl⟩⟩)
  rw [map_sub, sub_eq_zero, h, map_smul] at h2
  exact h2

end SkeinModule

/-- The factor of the weight of a crossing that depends on its sign alone: `q` at a positive
crossing and `-q⁻²` at a negative one. -/
noncomputable def jonesNorm (ε : ℤ) : ℤ[T;T⁻¹] := if ε = 1 then T 1 else -T (-2)

/-- The factor of the weight of a crossing that depends on the strand that is over alone, the
state `u` being that of the crossing whose odd strand is over with the same smoothing: `-q`
when `u` is the bit `o` that tells whether the odd strand is over, and `1` otherwise. -/
noncomputable def jonesRel (o u : Bool) : ℤ[T;T⁻¹] := if u = o then -T 1 else 1

/-- The weight of a crossing of sign `ε` whose odd strand is over iff `o`, in the state `t`. -/
theorem jonesWeight_eq_jonesNorm_mul (ε : ℤ) (o t : Bool) :
    jonesWeight ε t = jonesNorm ε * jonesRel o (t == o) := by
  unfold jonesWeight jonesNorm jonesRel
  have h2 : (T 2 : ℤ[T;T⁻¹]) = T 1 * T 1 := by
    rw [← T_add]
    rfl
  have h1 : (T (-1) : ℤ[T;T⁻¹]) = T (-2) * T 1 := by
    rw [← T_add]
    rfl
  by_cases hε : ε = 1
  · rw [if_pos hε, if_pos hε]
    cases o <;> cases t
    · rw [if_neg (by decide), if_neg (by decide), mul_one]
    · rw [if_pos rfl, if_pos (by decide), h2]
      ring
    · rw [if_neg (by decide), if_neg (by decide), mul_one]
    · rw [if_pos rfl, if_pos (by decide), h2]
      ring
  · rw [if_neg hε, if_neg hε]
    cases o <;> cases t
    · rw [if_neg (by decide), if_neg (by decide), mul_one]
    · rw [if_pos rfl, if_pos (by decide), h1]
      ring
    · rw [if_neg (by decide), if_neg (by decide), mul_one]
    · rw [if_pos rfl, if_pos (by decide), h1]
      ring

/-- A sum over the states of three crossings is the sum of its eight terms. -/
theorem sum_cube_three {M : Type*} [AddCommMonoid M] (f : (Fin 3 → Bool) → M) :
    ∑ u, f u = f ![false, false, false] + f ![false, false, true] + f ![false, true, false] +
      f ![false, true, true] + f ![true, false, false] + f ![true, false, true] +
      f ![true, true, false] + f ![true, true, true] := by
  rw [← (Equiv.mk (fun u : Fin 3 → Bool => (u 0, u 1, u 2)) (fun p => ![p.1, p.2.1, p.2.2])
    (fun u => by
      ext i
      fin_cases i <;> rfl) fun _ => rfl).symm.sum_comp]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  change f ![true, true, true] + f ![true, true, false] + (f ![true, false, true] +
    f ![true, false, false]) + (f ![false, true, true] + f ![false, true, false] +
    (f ![false, false, true] + f ![false, false, false])) = _
  abel

/-- The identity between the state sums of the two triangles of the third Reidemeister move.
The bits `x`, `y`, `z` tell which strand is over at the three crossings; they are those of
three strands at three heights, so `y` holds when `x` and `z` do and fails when they fail.  The
smoothings of the first triangle are `A` in three states, `A` with a loop in one state, and
`B`, `C`, `D`, `E`; those of the second triangle are the same with `A` and `D` exchanged. -/
theorem jones_triangle_aux {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M] (q q' : S)
    (hq : q * q' = 1) (A B C D E : M) (x y z : Bool)
    (hv : (x = true → z = true → y = true) ∧ (x = false → z = false → y = false))
    (g : Bool → Bool → S) (hg : ∀ o u, g o u = if u = o then -q else 1) :
    (g x false * g y false * g z false) • A + (g x false * g y false * g z true) • B +
      (g x false * g y true * g z false) • ((q + q') • A) +
      (g x false * g y true * g z true) • A + (g x true * g y false * g z false) • C +
      (g x true * g y false * g z true) • D + (g x true * g y true * g z false) • A +
      (g x true * g y true * g z true) • E =
    (g x false * g y false * g z false) • D + (g x false * g y false * g z true) • B +
      (g x false * g y true * g z false) • ((q + q') • D) +
      (g x false * g y true * g z true) • D + (g x true * g y false * g z false) • C +
      (g x true * g y false * g z true) • A + (g x true * g y true * g z false) • D +
      (g x true * g y true * g z true) • E := by
  simp only [hg]
  cases x <;> cases y <;> cases z
  · simp
    linear_combination (norm := module) hq • (q • (A - D))
  · simp
    linear_combination (norm := module) hq • ((-1 : S) • (A - D))
  · simp at hv
  · simp
    linear_combination (norm := module) hq • (q • (A - D))
  · simp
    linear_combination (norm := module) hq • ((-1 : S) • (A - D))
  · simp at hv
  · simp
    linear_combination (norm := module) hq • (q • (A - D))
  · simp
    linear_combination (norm := module) hq • ((-1 : S) • (A - D))

namespace OrientedTangleDiagram

/-- The Jones polynomial of an oriented tangle diagram as a sum over the states of the diagram
whose odd strands are over: the weights of the crossings split into the factors that depend on
the signs, which do not depend on the state, and the factors that depend on the strands that
are over. -/
theorem jones_eq_overState {s : List Bool} (D : OrientedTangleDiagram s) :
    D.jones = (∏ c, jonesNorm (D.sign c)) • ∑ u : D.State,
      (∏ c, jonesRel (D.oddOver c) (u c)) •
        SkeinModule.mk (D.arcs.smoothing fun c => crossingSmoothing true (u c)) := by
  unfold OrientedTangleDiagram.jones
  rw [Finset.smul_sum]
  have hinv : Function.Involutive D.overState := fun t => by
    funext c
    unfold TangleDiagram.overState
    cases t c <;> cases D.oddOver c <;> rfl
  rw [← Equiv.sum_comp hinv.toPerm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [smul_smul, ← Finset.prod_mul_distrib, Function.Involutive.coe_toPerm,
    D.toTangleDiagram.smoothing_eq_overState (D.overState t), hinv t]
  congr 1
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [jonesWeight_eq_jonesNorm_mul _ (D.oddOver c)]
  exact congrArg (fun x => jonesNorm (D.sign c) * jonesRel (D.oddOver c) x)
    (congrFun (hinv t) c)

/-- The sign of the crossing `c'` of the two triangles of the third Reidemeister move whose
strands lie at the heights `h` and are directed by `a`, `b`, `c`. -/
def triangleSign (h : Equiv.Perm (Fin 3)) (a b c : Bool) (c' : Fin 3) : ℤ :=
  if ((triangleStart a b c (Sum.inr ⟨c', 0⟩) == triangleStart a b c (Sum.inr ⟨c', 1⟩)) !=
    ![decide (h 0 < h 1), decide (h 0 < h 2), decide (h 1 < h 2)] c') then 1 else -1

/-- The Jones polynomial of the triangle before the third Reidemeister move, as a sum over the
states of the triangle whose odd strands are over. -/
theorem jones_triangle_eq (h : Equiv.Perm (Fin 3)) (a b c : Bool) :
    (triangle h a b c).jones = (∏ c', jonesNorm (triangleSign h a b c c')) •
      ∑ u : Fin 3 → Bool,
        (∏ c' : Fin 3, jonesRel (![decide (h 0 < h 1), decide (h 0 < h 2), decide (h 1 < h 2)] c')
          (u c')) • SkeinModule.mk (triArcs.smoothing (triO u)) :=
  jones_eq_overState _

/-- The Jones polynomial of the triangle after the third Reidemeister move, as a sum over the
states of the triangle whose odd strands are over. -/
theorem jones_triangle'_eq (h : Equiv.Perm (Fin 3)) (a b c : Bool) :
    (triangle' h a b c).jones = (∏ c', jonesNorm (triangleSign h a b c c')) •
      ∑ u : Fin 3 → Bool,
        (∏ c' : Fin 3, jonesRel (![decide (h 0 < h 1), decide (h 0 < h 2), decide (h 1 < h 2)] c')
          (u c')) • SkeinModule.mk (triArcs'.smoothing (triO u)) :=
  jones_eq_overState _

/-- **The Jones polynomial is invariant under the third Reidemeister move.**  The two triangles
of the third Reidemeister move, with their strands at any three heights and directed in any
way, have the same Jones polynomial in the skein module of the crossingless tangles with six
ends. -/
theorem jones_triangle (h : Equiv.Perm (Fin 3)) (a b c : Bool) :
    (triangle h a b c).jones = (triangle' h a b c).jones := by
  rw [jones_triangle_eq, jones_triangle'_eq]
  refine congrArg _ ?_
  have hL : ∀ u, SkeinModule.mk (triArcs.smoothing (triO u)) = SkeinModule.mk (triModelL u) :=
    fun u => SkeinModule.mk_eq_mk_of_pair_eq (funext (triModelL_isTriModel u).1)
      (triModelL_isTriModel u).2
  have hR : ∀ u, SkeinModule.mk (triArcs'.smoothing (triO u)) = SkeinModule.mk (triModelR u) :=
    fun u => SkeinModule.mk_eq_mk_of_pair_eq (funext (triModelR_isTriModel u).1)
      (triModelR_isTriModel u).2
  simp only [hL, hR]
  rw [sum_cube_three, sum_cube_three]
  have hloopL : SkeinModule.mk (tableSmoothing ![5, 2, 1, 4, 3, 0] 1) =
      (T 1 + T (-1) : ℤ[T;T⁻¹]) • SkeinModule.mk (tableSmoothing ![5, 2, 1, 4, 3, 0] 0) :=
    SkeinModule.mk_eq_smul_mk_of_card_eq_succ rfl rfl
  have hloopR : SkeinModule.mk (tableSmoothing ![1, 0, 3, 2, 5, 4] 1) =
      (T 1 + T (-1) : ℤ[T;T⁻¹]) • SkeinModule.mk (tableSmoothing ![1, 0, 3, 2, 5, 4] 0) :=
    SkeinModule.mk_eq_smul_mk_of_card_eq_succ rfl rfl
  have hv : (decide (h 0 < h 1) = true → decide (h 1 < h 2) = true →
        decide (h 0 < h 2) = true) ∧
      (decide (h 0 < h 1) = false → decide (h 1 < h 2) = false →
        decide (h 0 < h 2) = false) := by
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
    exact ⟨fun h1 h2 => h1.trans h2, fun h1 h2 => h2.trans h1⟩
  have hq : (T 1 * T (-1) : ℤ[T;T⁻¹]) = 1 := by
    rw [← T_add]
    rfl
  have key := jones_triangle_aux (T 1 : ℤ[T;T⁻¹]) (T (-1)) hq
    (SkeinModule.mk (tableSmoothing ![5, 2, 1, 4, 3, 0] 0))
    (SkeinModule.mk (tableSmoothing ![1, 0, 5, 4, 3, 2] 0))
    (SkeinModule.mk (tableSmoothing ![3, 2, 1, 0, 5, 4] 0))
    (SkeinModule.mk (tableSmoothing ![1, 0, 3, 2, 5, 4] 0))
    (SkeinModule.mk (tableSmoothing ![5, 4, 3, 2, 1, 0] 0))
    (decide (h 0 < h 1)) (decide (h 0 < h 2)) (decide (h 1 < h 2)) hv jonesRel (fun _ _ => rfl)
  rw [← hloopL, ← hloopR] at key
  simp only [Fin.prod_univ_three]
  exact key

end OrientedTangleDiagram

end BarNatan
