/-
The fold of three walls around a line.
-/
import Canon.Lemmas.DefectTQFT.Gray.ThreeWalls
import Canon.Lemmas.DefectTQFT.Gray.Realise.CircleChart
import Canon.Lemmas.DefectTQFT.Gray.Realise.PairChart

/-!
# Folding three walls around a line

## Main statements

* `DefectTQFT.ThreeWalls.exists_reading`: the line is folded to the walls against the orientation
  of its circle, each with the sign opposite to that of its point.
-/

noncomputable section

namespace DefectTQFT.ThreeWalls

open StratifiedComplex

/-- The vertices of the circle in the order of their numbers. -/
def order : CyclicOrder (circleSphere walls phases) where
  size := 9
  vertex i := i % 9
  three_le := by norm_num
  periodic i := Nat.add_mod_right i 9
  injOn i hi j hj h := by
    simp only [Set.mem_Iio] at hi hj
    dsimp only at h
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
  isSome_label s := (isSome_circleLabel walls phases s).trans <|
    exists_congr fun i => and_congr_right fun hi => by
      rw [show circleSize 3 = 9 from rfl] at hi ⊢
      rw [Nat.mod_eq_of_lt hi]
  orient_edge i := by
    have h := orient_circleSphere_edge walls phases (i := i % 9) (Nat.mod_lt _ (by norm_num))
    rwa [show circleSize 3 = 9 from rfl, Nat.mod_add_mod] at h

/-- The sign of the point of each wall. -/
theorem orient_point (j : Fin 3) :
    (circleSphere walls phases).orient {3 * (j : ℕ)} = (walls j).2 := by
  have h : 3 * (j : ℕ) / 3 < 3 ∧ 3 * (j : ℕ) % 3 = 0 := by omega
  rw [isTop_circleSphere_wall walls phases (by simp [circleSize]; omega) h]
  congr 2
  exact Fin.ext (by simp)

theorem isColoured_order : order.IsColoured src tgt := fun i => by
  have o0 : (circleSphere walls phases).orient {0} = 1 := orient_point 0
  have o1 : (circleSphere walls phases).orient {3} = -1 := orient_point 1
  have o2 : (circleSphere walls phases).orient {6} = 1 := orient_point 2
  have e1 : (i + 1) % 9 = (i % 9 + 1) % 9 := (Nat.mod_add_mod i 9 1).symm
  have e2 : (i + 2) % 9 = (i % 9 + 2) % 9 := (Nat.mod_add_mod i 9 2).symm
  have hi := Nat.mod_lt i (by norm_num : 9 > 0)
  simp only [order, e1, e2]
  generalize i % 9 = k at hi
  interval_cases k
  all_goals norm_num only
  all_goals first
    | exact .inl ⟨_, rfl, rfl, rfl⟩
    | exact .inr ⟨(0 : Fin 3), rfl, by rw [o0]; rfl, by rw [o0]; rfl⟩
    | exact .inr ⟨(1 : Fin 3), rfl, by rw [o1]; rfl, by rw [o1]; rfl⟩
    | exact .inr ⟨(2 : Fin 3), rfl, by rw [o2]; rfl, by rw [o2]; rfl⟩

/-- The word of the circle. -/
theorem word_order : order.word = letters := by
  have hw : ∀ j : Fin 3, order.wall (3 * (j : ℕ)) = some ((walls j).1, -(walls j).2) := fun j => by
    rw [← orient_point j]
    fin_cases j <;> rfl
  have h0 : order.wall 0 = some ((0 : Fin 3), (-1 : ℤˣ)) := hw 0
  have h1 : order.wall 3 = some ((1 : Fin 3), (1 : ℤˣ)) := (hw 1).trans rfl
  have h2 : order.wall 6 = some ((2 : Fin 3), (-1 : ℤˣ)) := hw 2
  have hn : ∀ k ∈ [1, 2, 4, 5, 7, 8], order.wall k = none := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro k (rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hn
  obtain ⟨n1, n2, n4, n5, n7, n8⟩ := hn
  show ((List.range 9).filterMap order.wall).reverse = _
  simp [letters, List.range_succ, h0, h1, h2, n1, n2, n4, n5, n7, n8]

/-- The sides of the letters follow one another. -/
theorem chain_letters : (Cycle.ofList letters).Chain fun a b =>
    DefectData₃.signedEnd src tgt b = DefectData₃.signedEnd tgt src a := by
  rw [letters, Cycle.chain_coe_cons]
  simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
    and_true]
  exact ⟨rfl, rfl, rfl⟩

/-- The data are read with the sources and targets of the walls and fold the line to the
word. -/
theorem exists_reading : ∃ A : AdjacencyReading data,
    A.source = src ∧ A.target = tgt ∧ A.fold () = .inr (Cycle.ofList letters) := by
  obtain ⟨a, -, -, hc⟩ := order.exists_chart isColoured_order
  refine ⟨{
    source := src
    target := tgt
    fold := fun _ => .inr (Cycle.ofList letters)
    fold_chain := fun _ c h => by
      obtain rfl := (Sum.inr.inj h).symm
      exact ⟨fun hn => List.cons_ne_nil _ _ ((Cycle.coe_eq_nil _).1 hn), chain_letters⟩
    surface_sphere := fun y => ⟨twoPointSphere (src y) (tgt y), rfl,
      (isSignedPair_twoPointSphere _ _).nonempty_chart⟩
    line_sphere := fun _ => ⟨circleSphere walls phases, rfl, a, letters,
      (if_neg (List.cons_ne_nil _ _)).symm, ?_⟩ }, rfl, rfl, rfl⟩
  rw [← word_order]
  exact hc

end DefectTQFT.ThreeWalls

end
