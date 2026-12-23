import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Relations.Threads
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.UnitTerms
import Canon.Lemmas.Kontsevich.Combinatorial.GroupLike
import Canon.Lemmas.Kontsevich.Combinatorial.LevelSteps
import Canon.Lemmas.StrandChord.ClosuresDegreeOne
import Canon.Lemmas.StrandChord.Completed
import Canon.Lemmas.FiniteTypeFoundations.QTangle.LowDegree

/-!
# The term of degree two of the composite value

For an associator, in degree two the value of a diagram read on threads is the sum of the terms
of degree two of its levels and of the products of the half chords of a higher and a lower
crossing.  Only these products know the signs of the crossings.

## Main results

* `GradedCompletion.component_two_list_prod`: the term of degree two of a product.
* `FiniteTypeFoundations.QTangleDecomposition.IsThreading.component_two_compositeValue_sub`.
* `FiniteTypeFoundations.QTangleDecomposition.component_two_withNu_sub`.
-/

noncomputable section

/-- The sum of the products `a * b` for `a` before `b` in a list. -/
def List.pairsSum {A : Type*} [NonUnitalNonAssocSemiring A] : List A → A
  | [] => 0
  | a :: l => a * l.sum + l.pairsSum

namespace GradedCompletion

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℕ → Submodule R A}
  [SetLike.GradedMonoid 𝒜]

/-- The term of degree two of a product of two series that begin with `1`. -/
theorem component_two_mul_eq_add {x y : GradedCompletion 𝒜} (hx : component 𝒜 0 x = 1)
    (hy : component 𝒜 0 y = 1) :
    component 𝒜 2 (x * y) =
      component 𝒜 2 x + component 𝒜 2 y + component 𝒜 1 x * component 𝒜 1 y := by
  rw [component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 from rfl, hx, hy, one_mul, mul_one]
  abel

/-- The term of degree two of a product of series that begin with `1` is the sum of their terms
of degree two and of the products of those of degree one. -/
theorem component_two_list_prod {l : List (GradedCompletion 𝒜)}
    (h : ∀ x ∈ l, component 𝒜 0 x = 1) :
    component 𝒜 2 l.prod =
      (l.map (component 𝒜 2)).sum + (l.map (component 𝒜 1)).pairsSum := by
  induction l with
  | nil => simp [List.pairsSum]
  | cons x l ih =>
    have hl : ∀ y ∈ l, component 𝒜 0 y = 1 := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.prod_cons, component_two_mul_eq_add (h x List.mem_cons_self)
      (component_zero_list_prod hl), component_one_list_prod hl, ih hl]
    simp only [List.map_cons, List.sum_cons, List.pairsSum]
    abel

end GradedCompletion

namespace FiniteTypeFoundations

open Kontsevich StrandChord
open StrandChord.CompletedChordAlgebra (pull glue rMatrix)

variable {ι : Type} [DecidableEq ι] [Fintype ι] (t : ℕ × ℕ → ι)
  (Φ : CompletedChordAlgebra ℚ (Fin 3))

/-- The value of a level at the height `j` on the threads through its upper cut. -/
def readLevel (j : ℕ) (s : Level.Shape) : CompletedChordAlgebra ℚ ι :=
  pull ℚ (fun a => (List.finRange s.width).find? fun i : Fin s.width => t (j, (i : ℕ)) == a)
    (s.value Φ)

/-- Half the signed chord between the threads of a crossing at the height `j`, and `0` for the
other levels. -/
def crossingChord (j : ℕ) : Level.Shape → ChordAlgebra ℚ ι
  | .crossing pos _ i => (if pos then (2⁻¹ : ℚ) else -2⁻¹) •
      ChordAlgebra.of ℚ ι (Diagram.chord (t (j, i)) (t (j, i + 1)))
  | _ => 0

/-- The half chords of the crossings of a stack of shapes, and `0` for the other levels. -/
def crossingChords (l : List Level.Shape) : List (ChordAlgebra ℚ ι) :=
  l.zipIdx.map fun x => crossingChord t x.2 x.1

/-- A shape with a positive crossing in place of a crossing. -/
def positiveShape : Level.Shape → Level.Shape
  | .inl (_, m) => .inl (true, m)
  | s => s

variable {t Φ}

/-- The value of a level on threads begins with `1`. -/
theorem component_zero_readLevel
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 Φ = 1) (j : ℕ)
    (s : Level.Shape) :
    GradedCompletion.component (ChordAlgebra.degreePart ℚ ι) 0 (readLevel t Φ j s) = 1 :=
  CompletedChordAlgebra.component_zero_pull_eq_one ℚ _
    (ParenthesizedDiagram.component_zero_value h0 s)

omit [Fintype ι] in
/-- The threads through a cut are found by their places. -/
theorem find?_eq_some_iff {j n : ℕ}
    (hinj : ∀ i i' : Fin n, t (j, (i : ℕ)) = t (j, (i' : ℕ)) → i = i') (a : ι) (i : Fin n) :
    (List.finRange n).find? (fun i : Fin n => t (j, (i : ℕ)) == a) = some i ↔
      t (j, (i : ℕ)) = a := by
  refine ⟨fun h => by simpa using List.find?_some h, fun h => ?_⟩
  obtain ⟨i', hi'⟩ := Option.isSome_iff_exists.mp ((List.find?_isSome
    (xs := List.finRange n) (p := fun i : Fin n => t (j, (i : ℕ)) == a)).mpr
      ⟨i, List.mem_finRange _, by simpa using h⟩)
  have h1 : t (j, (i' : ℕ)) = a := by simpa using List.find?_some hi'
  rw [hi', hinj i' i (h1.trans h.symm)]

/-- A crossing on threads: the element `R` of its two threads or its inverse. -/
theorem readLevel_crossing {pos : Bool} {w : FreeMagma Unit} {i : ℕ} {hi : i < w.length} (j : ℕ)
    (hinj : ∀ a b : Fin (Level.Shape.crossing pos w i (hi := hi)).width,
      t (j, (a : ℕ)) = t (j, (b : ℕ)) → a = b) :
    readLevel t Φ j (.crossing pos w i (hi := hi)) =
      (if pos then rMatrix ℚ (t (j, i)) (t (j, i + 1))
        else (rMatrix ℚ (t (j, i)) (t (j, i + 1)))⁻¹).val := by
  have hw : i + 1 < (Level.Shape.crossing pos w i (hi := hi)).width := by
    have := (Level.Shape.width_crossing pos w i hi).1
    show i + 1 < NonAssocWord.length _
    omega
  refine pull_value_crossing Φ hw _ ?_ ?_ <;>
  · ext c
    rw [Finset.mem_filter, find?_eq_some_iff hinj, Finset.mem_singleton]
    simp [eq_comm]

/-- The term of degree one of a level on threads. -/
theorem component_one_readLevel
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 Φ = 1)
    (h1 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 1 Φ = 0) (j : ℕ)
    (s : Level.Shape)
    (hinj : ∀ a b : Fin s.width, t (j, (a : ℕ)) = t (j, (b : ℕ)) → a = b) :
    GradedCompletion.component (ChordAlgebra.degreePart ℚ ι) 1 (readLevel t Φ j s) =
      crossingChord t j s := by
  have hzero : ∀ s : Level.Shape, (∀ pos w i hi, s ≠ .crossing pos w i (hi := hi)) →
      GradedCompletion.component (ChordAlgebra.degreePart ℚ ι) 1 (readLevel t Φ j s) = 0 := by
    intro s hs
    rw [readLevel, CompletedChordAlgebra.component_pull,
      ParenthesizedDiagram.component_one_value_eq_zero h0 h1 s hs, map_zero]
  cases s with
  | @crossing pos w i hi =>
    rw [readLevel_crossing j hinj]
    cases pos
    · rw [if_neg Bool.false_ne_true, ← Ring.inverse_unit,
        GradedCompletion.component_one_ringInverse
          (CompletedChordAlgebra.component_zero_rMatrix ℚ _ _),
        CompletedChordAlgebra.component_one_rMatrix]
      simp [crossingChord]
    · rw [if_pos rfl, CompletedChordAlgebra.component_one_rMatrix]
      simp [crossingChord]
  | @cap w i hi => exact hzero _ fun _ _ _ _ h => Sum.inr_ne_inl h
  | @cup w i hi => exact hzero _ fun _ _ _ _ h => Sum.inr_ne_inl h
  | @move rev w i A B C hi => exact hzero _ fun _ _ _ _ h => Sum.inr_ne_inl h

/-- The term of degree two of a level on threads does not know the sign of a crossing. -/
theorem component_two_readLevel (j : ℕ) (s : Level.Shape)
    (hinj : ∀ a b : Fin s.width, t (j, (a : ℕ)) = t (j, (b : ℕ)) → a = b) :
    GradedCompletion.component (ChordAlgebra.degreePart ℚ ι) 2 (readLevel t Φ j s) =
      GradedCompletion.component (ChordAlgebra.degreePart ℚ ι) 2
        (readLevel t Φ j (positiveShape s)) := by
  cases s with
  | @crossing pos w i hi =>
    show _ = GradedCompletion.component _ 2 (readLevel t Φ j (.crossing true w i (hi := hi)))
    rw [readLevel_crossing (pos := true) j hinj, readLevel_crossing j hinj, if_pos rfl]
    cases pos
    · rw [if_neg Bool.false_ne_true]
      obtain ⟨u, hu⟩ : ∃ u, u = rMatrix ℚ (t (j, i)) (t (j, i + 1)) := ⟨_, rfl⟩
      have hc0 := CompletedChordAlgebra.component_zero_rMatrix ℚ (t (j, i)) (t (j, i + 1))
      have hc1 := CompletedChordAlgebra.component_one_rMatrix ℚ (t (j, i)) (t (j, i + 1))
      have hc2 := CompletedChordAlgebra.component_two_rMatrix ℚ (t (j, i)) (t (j, i + 1))
      rw [← hu] at hc0 hc1 hc2 ⊢
      have hi0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ ι) 0 u⁻¹.val = 1 := by
        rw [← Ring.inverse_unit]
        exact GradedCompletion.component_zero_ringInverse hc0
      have hi1 : GradedCompletion.component (ChordAlgebra.degreePart ℚ ι) 1 u⁻¹.val =
          -GradedCompletion.component (ChordAlgebra.degreePart ℚ ι) 1 u.val := by
        rw [← Ring.inverse_unit]
        exact GradedCompletion.component_one_ringInverse hc0
      have h := GradedCompletion.component_two_mul_eq_add hc0 hi0
      rw [Units.mul_inv, GradedCompletion.component_one, if_neg (by decide), hi1, hc1, hc2,
        mul_neg, smul_mul_smul_comm] at h
      rw [hc2]
      simp only [Algebra.algebraMap_self, RingHom.id_apply] at h ⊢
      linear_combination (norm := module) -h
    · rw [if_pos rfl]
  | @cap w i hi => rfl
  | @cup w i hi => rfl
  | @move rev w i A B C hi => rfl

namespace QTangleDecomposition

variable {X : Type} [DecidableEq X]

/-- **The signs of crossings in degree two**: two diagrams with the same threads which differ
only in these signs differ in degree two by the products of the half chords of their crossings. -/
theorem IsThreading.component_two_compositeValue_sub {D D' : QTangleDecomposition X} {P : ι → X × ℕ}
    {r : ι → Bool} (h : D.IsThreading t P r) (h' : D'.IsThreading t P r)
    (hP : Function.Injective P)
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 Φ = 1)
    (h1 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 1 Φ = 0)
    (hs : (D.levels.map (·.shape)).map positiveShape =
      (D'.levels.map (·.shape)).map positiveShape) :
    GradedCompletion.component (ChordAlgebra.degreePart ℚ X) 2 (D.compositeValue Φ) -
        GradedCompletion.component (ChordAlgebra.degreePart ℚ X) 2 (D'.compositeValue Φ) =
      ChordAlgebra.glue ℚ P r ((crossingChords t (D.levels.map (·.shape))).pairsSum -
        (crossingChords t (D'.levels.map (·.shape))).pairsSum) := by
  have key : ∀ E : QTangleDecomposition X, E.IsThreading t P r →
      GradedCompletion.component (ChordAlgebra.degreePart ℚ X) 2 (E.compositeValue Φ) =
        ChordAlgebra.glue ℚ P r
          ((((E.levels.map (·.shape)).map positiveShape).mapIdx fun j s =>
              GradedCompletion.component (ChordAlgebra.degreePart ℚ ι) 2
                (readLevel t Φ j s)).sum +
            (crossingChords t (E.levels.map (·.shape))).pairsSum) := by
    intro E hE
    have hlist : (List.ofFn fun j => pull ℚ (E.threadPlace t j) (E.levels[j].shape.value Φ)) =
        (E.levels.map (·.shape)).mapIdx (readLevel t Φ) := by
      refine List.ext_getElem (by simp) fun i hi hi' => ?_
      simp only [List.getElem_ofFn, List.getElem_mapIdx, List.getElem_map]
      rfl
    have hinj : ∀ (j : ℕ) (hj : j < E.levels.length) (a b : Fin E.levels[j].shape.width),
        t (j, (a : ℕ)) = t (j, (b : ℕ)) → a = b := fun j hj a b hab =>
      Fin.ext (hE.inj _ (E.mem_points_above ⟨j, hj⟩ a) _ (E.mem_points_above ⟨j, hj⟩ b) hab rfl)
    rw [hE.compositeValue_eq hP Φ, CompletedChordAlgebra.component_glue, hlist,
      GradedCompletion.component_two_list_prod fun x hx => by
        obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hx
        exact component_zero_readLevel h0 _ _]
    congr 2
    · refine congrArg List.sum (List.ext_getElem (by simp) fun i hi hi' => ?_)
      simp only [List.getElem_mapIdx, List.getElem_map]
      exact component_two_readLevel _ _ (hinj i (by simpa using hi))
    · refine congrArg List.pairsSum (List.ext_getElem (by simp [crossingChords]) fun i hi hi' => ?_)
      simp only [crossingChords, List.getElem_mapIdx, List.getElem_map, List.getElem_zipIdx,
        zero_add]
      exact component_one_readLevel h0 h1 _ _ (hinj i (by simpa using hi))
  rw [key D h, key D' h', hs, ← map_sub, add_sub_add_left_eq_sub]

/-- Powers of `ν` on the components do not change a difference in degree two. -/
theorem component_two_withNu_sub [Fintype X] (D D' : QTangleDecomposition X)
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 Φ = 1)
    (h1 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 1 Φ = 0) (n : X → ℕ) :
    GradedCompletion.component (ChordAlgebra.degreePart ℚ X) 2 (D.withNu Φ n) -
        GradedCompletion.component (ChordAlgebra.degreePart ℚ X) 2 (D'.withNu Φ n) =
      GradedCompletion.component (ChordAlgebra.degreePart ℚ X) 2 (D.compositeValue Φ) -
        GradedCompletion.component (ChordAlgebra.degreePart ℚ X) 2 (D'.compositeValue Φ) := by
  set N := (Finset.univ.toList.map fun x => onComponent x (nu Φ ^ n x)).prod
  have hN0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ X) 0 N = 1 := by
    have h := LMOExamples.component_zero_withNu D Φ h0 n
    rwa [withNu, GradedCompletion.component_zero_mul, D.component_zero_compositeValue Φ h0,
      mul_one] at h
  have hN1 : GradedCompletion.component (ChordAlgebra.degreePart ℚ X) 1 N = 0 := by
    have h := D.component_one_withNu Φ h0 h1 n
    rwa [withNu, GradedCompletion.component_one_mul_eq_add hN0
      (D.component_zero_compositeValue Φ h0), add_eq_right] at h
  rw [withNu, withNu,
    GradedCompletion.component_two_mul_eq_add hN0 (D.component_zero_compositeValue Φ h0),
    GradedCompletion.component_two_mul_eq_add hN0 (D'.component_zero_compositeValue Φ h0), hN1,
    zero_mul, zero_mul, add_zero, add_zero, add_sub_add_left_eq_sub]

end QTangleDecomposition

end FiniteTypeFoundations

end
