/-
Tests of the cube of modules of a link diagram.
-/
import Canon.Khovanov.CubeOfModules
import Canon.Khovanov.EdgeMap.Sanity
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Homfly.Examples
import Canon.Lemmas.Khovanov.EdgeMap
import Canon.Diagram.Witnesses.Standard

/-!
# Tests of the cube of modules of a link diagram

The module of a vertex has the dimension `2ᵏ` for `k` circles.  The maps of the edges are
computed on the two diagrams of the unknot with one crossing: the edge of the positive kink
merges two circles and its map is the multiplication `m`, the edge of the negative kink splits a
circle and its map is the comultiplication `Δ`; a circle that does not pass through the crossing
keeps its label.  In the cube of the left-handed trefoil the vertex `000` has three circles, the
edges from the heights `0` and `1` merge, and the edges to the vertex `111` split.  The maps are
the blocks of the edge map `KhovanovB.edgeMap` of the Khovanov differential, there is no map
where the cube has no edge, and the square faces of the cube commute.

A labelling is written as the list of the circles that carry the label `x`, each given by a dart
on it; all other circles carry the label `1`.
-/

namespace KhovanovB

namespace CubeOfModulesSanity

open Diagram LinkPoly.HomflyExample

/-- The labelling of the circles of the state `s` of `D` in which the circles through the darts
of `xs` and the components without crossings of `ls` carry the label `x`, and all other circles
the label `1`. -/
def lab (D : PD) (s : D.State) (xs : List D.Dart) (ls : List (Fin D.loops)) : D.Circle s → Bool :=
  fun C => xs.any (fun d => C == D.dartCircle s d) || ls.any (fun l => C == D.loopCircle s l)

/-- The vertex of the cube of the left-handed trefoil with the given resolutions of its three
crossings. -/
def tst (a b c : Bool) : Example.trefoilLeft.State := ![a, b, c]

/-! ### The modules of the vertices -/

/-- Value (`A ⊗ ⋯ ⊗ A`). The module of a vertex whose resolution has `k` circles has the
dimension `2ᵏ`. -/
theorem finrank_vertex (D : PD) (J : D.State) :
    Module.finrank ℚ ((D.Circle J → Bool) → ℚ) = 2 ^ D.numCircles J := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_bool, D.card_circle J]

/-! ### The matrix of an edge -/

/-- Link. The coefficient of the labelling `ℓ'` in the image of the labelling `ℓ` is the entry,
at the enhanced states `(J, ℓ)` and `(J', ℓ')`, of the matrix of the edges that change `c`. -/
theorem cubeOfModules_single (D : PD) (J : D.State) (c : D.Crossing) (ℓ : D.Circle J → Bool)
    (ℓ' : D.Circle (Function.update J c true) → Bool) :
    cubeOfModules D J c (Pi.single ℓ 1) ℓ' =
      (edgeIncidence mulCoeff comulCoeff D c ⟨J, ℓ⟩ ⟨Function.update J c true, ℓ'⟩ : ℚ) := by
  change ∑ ℓ₀, (Pi.single ℓ 1 : (D.Circle J → Bool) → ℚ) ℓ₀ *
    (edgeIncidence mulCoeff comulCoeff D c ⟨J, ℓ₀⟩ ⟨Function.update J c true, ℓ'⟩ : ℚ) = _
  rw [Finset.sum_eq_single ℓ]
  · rw [Pi.single_eq_same, one_mul]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ ℓ) h

/-- Link. The maps of the cube of modules are the blocks of the edge map `KhovanovB.edgeMap` of
the Khovanov differential: the image under the edge map at `c` of the basis vector of the
enhanced state `(J, ℓ)` has, at the enhanced states over `J'`, the coefficients of the image of
`ℓ` under `d_{J→J'}`, and vanishes at the enhanced states over the other vertices. -/
theorem edgeMap_single_eq_cubeOfModules (D : PD) (J : D.State) (c : D.Crossing)
    (ℓ : D.Circle J → Bool) :
    (∀ ℓ' : D.Circle (Function.update J c true) → Bool,
        edgeMap ℚ D c (Pi.single ⟨J, ℓ⟩ 1) ⟨Function.update J c true, ℓ'⟩ =
          cubeOfModules D J c (Pi.single ℓ 1) ℓ') ∧
      ∀ y : EnhancedState D, y.state ≠ Function.update J c true →
        edgeMap ℚ D c (Pi.single ⟨J, ℓ⟩ 1) y = 0 := by
  refine ⟨fun ℓ' => ?_, fun y hy => ?_⟩
  · rw [EdgeMapSanity.edgeMap_single, cubeOfModules_single]
  · by_contra h
    obtain ⟨x, hx, -, hxy⟩ := EdgeMapSanity.exists_of_edgeMap_ne_zero ℚ D c _ y h
    have hxJ : x = ⟨J, ℓ⟩ := by
      by_contra hne
      exact hx (Pi.single_eq_of_ne hne 1)
    rw [hxJ] at hxy
    exact hy hxy

/-- Property. There is no map where the cube has no edge: the value at a vertex in which `c`
has the 1-resolution is zero. -/
theorem cubeOfModules_eq_zero (D : PD) (J : D.State) (c : D.Crossing) (h : J c = true) :
    cubeOfModules D J c = 0 := by
  have hM : (Matrix.of fun (ℓ : D.Circle J → Bool)
      (ℓ' : D.Circle (Function.update J c true) → Bool) =>
      ((edgeIncidence mulCoeff comulCoeff D c ⟨J, ℓ⟩ ⟨Function.update J c true, ℓ'⟩ : ℤ) : ℚ)) =
      0 := by
    ext ℓ ℓ'
    simp [edgeIncidence, h]
  unfold cubeOfModules
  rw [hM]
  ext f ℓ'
  simp

/-- Property (the identity on the untouched factors). If the labelling `ℓ'` occurs in the image
of the labelling `ℓ`, then `c` has the 0-resolution in `J`, and `ℓ'` has the labels of `ℓ` on
the circles that do not pass through `c`: on the components without crossings, and at the darts
whose circle in `D(J)` is neither of the circles of the darts `(c, 0)` and `(c, 2)`, through
which the two arcs of the resolution at `c` pass. -/
theorem label_eq_of_cubeOfModules_single_ne_zero (D : PD) (J : D.State) (c : D.Crossing)
    (ℓ : D.Circle J → Bool) (ℓ' : D.Circle (Function.update J c true) → Bool)
    (h : cubeOfModules D J c (Pi.single ℓ 1) ℓ' ≠ 0) :
    J c = false ∧
      (∀ l : Fin D.loops, ℓ' (D.loopCircle _ l) = ℓ (D.loopCircle J l)) ∧
      ∀ d : D.Dart, D.dartCircle J d ≠ D.dartCircle J (c, 0) →
        D.dartCircle J d ≠ D.dartCircle J (c, 2) →
        ℓ' (D.dartCircle _ d) = ℓ (D.dartCircle J d) := by
  rw [cubeOfModules_single] at h
  have h1 : edgeIncidence mulCoeff comulCoeff D c ⟨J, ℓ⟩ ⟨Function.update J c true, ℓ'⟩ ≠ 0 :=
    fun h0 => h (by rw [h0, Int.cast_zero])
  unfold edgeIncidence at h1
  split_ifs at h1 with h2 h3 h4
  · exact ⟨h2.1, h2.2.2.2, h2.2.2.1⟩
  · exact ⟨h2.1, h2.2.2.2, h2.2.2.1⟩
  · exact absurd rfl h1
  · exact absurd rfl h1

/-- The image of a labelling, from its row in the matrix of the edges that change `c`. -/
theorem cubeOfModules_single_eq (D : PD) (J : D.State) (c : D.Crossing) (ℓ : D.Circle J → Bool)
    (g : (D.Circle (Function.update J c true) → Bool) → ℤ)
    (h : ∀ ℓ', edgeIncidence mulCoeff comulCoeff D c ⟨J, ℓ⟩ ⟨Function.update J c true, ℓ'⟩ =
      g ℓ') :
    cubeOfModules D J c (Pi.single ℓ 1) = fun ℓ' => (g ℓ' : ℚ) :=
  funext fun ℓ' => by rw [cubeOfModules_single, h]

/-! ### The multiplication and the comultiplication -/

/-- Value (a merge). The 0-resolution of the positive kink has two circles, through the darts
`0` and `2` of the crossing, and its 1-resolution has one: the map of the edge is the
multiplication, `1 ⊗ 1 ↦ 1`, `x ⊗ 1 ↦ x`, `1 ⊗ x ↦ x` and `x ⊗ x ↦ 0`. -/
theorem cubeOfModules_kinkPos :
    cubeOfModules kinkPos (fun _ => false) (0 : Fin 1) (Pi.single (lab kinkPos _ [] []) 1) =
        Pi.single (lab kinkPos _ [] []) 1 ∧
      cubeOfModules kinkPos (fun _ => false) (0 : Fin 1)
          (Pi.single (lab kinkPos _ [((0 : Fin 1), (0 : ZMod 4))] []) 1) =
        Pi.single (lab kinkPos _ [((0 : Fin 1), (0 : ZMod 4))] []) 1 ∧
      cubeOfModules kinkPos (fun _ => false) (0 : Fin 1)
          (Pi.single (lab kinkPos _ [((0 : Fin 1), (2 : ZMod 4))] []) 1) =
        Pi.single (lab kinkPos _ [((0 : Fin 1), (0 : ZMod 4))] []) 1 ∧
      cubeOfModules kinkPos (fun _ => false) (0 : Fin 1)
          (Pi.single (lab kinkPos _ [((0 : Fin 1), (0 : ZMod 4)), ((0 : Fin 1), (2 : ZMod 4))] [])
            1) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (cubeOfModules_single_eq _ _ _ _
      (fun ℓ' => if ℓ' = lab kinkPos _ [] [] then 1 else 0) (by decide +kernel)).trans ?_
    funext ℓ'
    simp [Pi.single_apply]
  · refine (cubeOfModules_single_eq _ _ _ _
      (fun ℓ' => if ℓ' = lab kinkPos _ [((0 : Fin 1), (0 : ZMod 4))] [] then 1 else 0)
      (by decide +kernel)).trans ?_
    funext ℓ'
    simp [Pi.single_apply]
  · refine (cubeOfModules_single_eq _ _ _ _
      (fun ℓ' => if ℓ' = lab kinkPos _ [((0 : Fin 1), (0 : ZMod 4))] [] then 1 else 0)
      (by decide +kernel)).trans ?_
    funext ℓ'
    simp [Pi.single_apply]
  · refine (cubeOfModules_single_eq _ _ _ _ (fun _ => 0) (by decide +kernel)).trans ?_
    funext ℓ'
    simp

/-- Value (`1 · 1 = 1`). Along the edge of the positive kink the labelling `1 ⊗ 1` of the two
circles of the 0-resolution goes to the labelling `1` of the circle of the 1-resolution. -/
theorem cubeOfModules_kinkPos_one :
    cubeOfModules kinkPos (fun _ => false) (0 : Fin 1) (Pi.single (lab kinkPos _ [] []) 1) =
      Pi.single (lab kinkPos _ [] []) 1 :=
  cubeOfModules_kinkPos.1

/-- Value (`x · x = 0`). Along the edge of the positive kink the labelling `x ⊗ x` of the two
circles of the 0-resolution goes to zero. -/
theorem cubeOfModules_kinkPos_x_x :
    cubeOfModules kinkPos (fun _ => false) (0 : Fin 1)
      (Pi.single (lab kinkPos _ [((0 : Fin 1), (0 : ZMod 4)), ((0 : Fin 1), (2 : ZMod 4))] [])
        1) = 0 :=
  cubeOfModules_kinkPos.2.2.2

/-- Value (a split). The 0-resolution of the negative kink has one circle and its 1-resolution
has two, through the darts `0` and `2` of the crossing: the map of the edge is the
comultiplication, `1 ↦ x ⊗ 1 + 1 ⊗ x` and `x ↦ x ⊗ x`. -/
theorem cubeOfModules_kinkNeg :
    cubeOfModules kinkNeg (fun _ => false) (0 : Fin 1) (Pi.single (lab kinkNeg _ [] []) 1) =
        Pi.single (lab kinkNeg _ [((0 : Fin 1), (0 : ZMod 4))] []) 1 +
          Pi.single (lab kinkNeg _ [((0 : Fin 1), (2 : ZMod 4))] []) 1 ∧
      cubeOfModules kinkNeg (fun _ => false) (0 : Fin 1)
          (Pi.single (lab kinkNeg _ [((0 : Fin 1), (0 : ZMod 4))] []) 1) =
        Pi.single (lab kinkNeg _ [((0 : Fin 1), (0 : ZMod 4)), ((0 : Fin 1), (2 : ZMod 4))] [])
          1 := by
  refine ⟨?_, ?_⟩
  · refine (cubeOfModules_single_eq _ _ _ _
      (fun ℓ' => (if ℓ' = lab kinkNeg _ [((0 : Fin 1), (0 : ZMod 4))] [] then 1 else 0) +
        if ℓ' = lab kinkNeg _ [((0 : Fin 1), (2 : ZMod 4))] [] then 1 else 0)
      (by decide +kernel)).trans ?_
    funext ℓ'
    simp [Pi.single_apply]
  · refine (cubeOfModules_single_eq _ _ _ _
      (fun ℓ' => if ℓ' = lab kinkNeg _ [((0 : Fin 1), (0 : ZMod 4)), ((0 : Fin 1), (2 : ZMod 4))]
        [] then 1 else 0) (by decide +kernel)).trans ?_
    funext ℓ'
    simp [Pi.single_apply]

/-- Value (an untouched component). In the positive kink with a disjoint round circle the label
of the round circle is kept along the edge: `1 ⊗ 1 ⊗ x ↦ 1 ⊗ x` and `1 ⊗ x ⊗ 1 ↦ x ⊗ 1`, the
last factor being that of the round circle. -/
theorem cubeOfModules_kinkLoop :
    cubeOfModules BasicSanity.kinkLoop (fun _ => false) (0 : Fin 1)
        (Pi.single (lab BasicSanity.kinkLoop _ [] [(0 : Fin 1)]) 1) =
        Pi.single (lab BasicSanity.kinkLoop _ [] [(0 : Fin 1)]) 1 ∧
      cubeOfModules BasicSanity.kinkLoop (fun _ => false) (0 : Fin 1)
        (Pi.single (lab BasicSanity.kinkLoop _ [((0 : Fin 1), (2 : ZMod 4))] []) 1) =
        Pi.single (lab BasicSanity.kinkLoop _ [((0 : Fin 1), (0 : ZMod 4))] []) 1 := by
  refine ⟨?_, ?_⟩
  · refine (cubeOfModules_single_eq _ _ _ _
      (fun ℓ' => if ℓ' = lab BasicSanity.kinkLoop _ [] [(0 : Fin 1)] then 1 else 0)
      (by decide +kernel)).trans ?_
    funext ℓ'
    simp [Pi.single_apply]
  · refine (cubeOfModules_single_eq _ _ _ _
      (fun ℓ' => if ℓ' = lab BasicSanity.kinkLoop _ [((0 : Fin 1), (0 : ZMod 4))] [] then 1
        else 0) (by decide +kernel)).trans ?_
    funext ℓ'
    simp [Pi.single_apply]

/-- The diagram of the unknot with one positive crossing, together with a disjoint round
circle. -/
def kinkRound : PD := { kinkPos with loops := 1 }

/-- Value (the round circle keeps its label). In the positive kink with a disjoint round circle
the labelling `1 ⊗ 1 ⊗ x`, with `x` on the round circle, goes to the labelling `1 ⊗ x` alone:
the labelling `1 ⊗ 1`, in which the round circle has lost its label, does not occur. -/
theorem cubeOfModules_kinkRound :
    cubeOfModules kinkRound (fun _ => false) (0 : Fin 1)
        (Pi.single (lab kinkRound _ [] [(0 : Fin 1)]) 1) =
      Pi.single (lab kinkRound _ [] [(0 : Fin 1)]) 1 := by
  refine (cubeOfModules_single_eq _ _ _ _
    (fun ℓ' => if ℓ' = lab kinkRound _ [] [(0 : Fin 1)] then 1 else 0)
    (by decide +kernel)).trans ?_
  funext ℓ'
  simp [Pi.single_apply]

/-- Link. The tables used for `m` and `Δ`, in the basis `1`, `x` (`false`, `true`): `m` sends
`1 ⊗ 1` to `1`, `1 ⊗ x` and `x ⊗ 1` to `x` and `x ⊗ x` to `0`; `Δ` sends `1` to
`1 ⊗ x + x ⊗ 1` and `x` to `x ⊗ x`. -/
theorem mulCoeff_comulCoeff_values :
    (∀ a b c, mulCoeff a b c = if c = (a || b) ∧ (a && b) = false then 1 else 0) ∧
      (∀ a b c, comulCoeff a b c = if (b || c) = true ∧ (b && c) = a then 1 else 0) :=
  BasicSanity.mulCoeff_comulCoeff_values

/-- Property (the order of the two factors). `m` is commutative and `Δ` is cocommutative, so the
map of an edge does not depend on which of the two circles through the crossing comes first. -/
theorem mulCoeff_comulCoeff_comm :
    (∀ a b c, mulCoeff a b c = mulCoeff b a c) ∧ (∀ a b c, comulCoeff a b c = comulCoeff a c b) :=
  ⟨BasicSanity.mulCoeff_comulCoeff_comm.1, BasicSanity.mulCoeff_comulCoeff_comm.2.1⟩

/-! ### The left-handed trefoil -/

/-- Value (the cube of the left-handed trefoil). The resolution at the vertex `000` has three
circles, at the vertices of height `1` two, at those of height `2` one, and at the vertex `111`
two: the modules have the dimensions `8`, `4`, `2` and `4`, the edges from the heights `0` and
`1` merge two circles, and the edges to the vertex `111` split one. -/
theorem numCircles_trefoilLeft :
    Example.trefoilLeft.numCircles (tst false false false) = 3 ∧
      Example.trefoilLeft.numCircles (tst true false false) = 2 ∧
      Example.trefoilLeft.numCircles (tst false true false) = 2 ∧
      Example.trefoilLeft.numCircles (tst false false true) = 2 ∧
      Example.trefoilLeft.numCircles (tst true true false) = 1 ∧
      Example.trefoilLeft.numCircles (tst true false true) = 1 ∧
      Example.trefoilLeft.numCircles (tst false true true) = 1 ∧
      Example.trefoilLeft.numCircles (tst true true true) = 2 := by
  decide

/-- Value (the cube of the left-handed trefoil). The edge from the vertex `000` that changes the
first crossing merges the circles through its darts `0` and `2` and keeps the third circle,
which passes through the dart `0` of the second crossing: `1 ⊗ 1 ⊗ 1 ↦ 1 ⊗ 1`, the label `x` of
the third circle is kept, `x ⊗ 1 ⊗ 1 ↦ x ⊗ 1` and `x ⊗ x ⊗ 1 ↦ 0`. -/
theorem cubeOfModules_trefoilLeft_merge :
    cubeOfModules Example.trefoilLeft (tst false false false) (0 : Fin 3)
        (Pi.single (lab Example.trefoilLeft _ [] []) 1) =
        Pi.single (lab Example.trefoilLeft _ [] []) 1 ∧
      cubeOfModules Example.trefoilLeft (tst false false false) (0 : Fin 3)
        (Pi.single (lab Example.trefoilLeft _ [((1 : Fin 3), (0 : ZMod 4))] []) 1) =
        Pi.single (lab Example.trefoilLeft _ [((1 : Fin 3), (0 : ZMod 4))] []) 1 ∧
      cubeOfModules Example.trefoilLeft (tst false false false) (0 : Fin 3)
        (Pi.single (lab Example.trefoilLeft _ [((0 : Fin 3), (0 : ZMod 4))] []) 1) =
        Pi.single (lab Example.trefoilLeft _ [((0 : Fin 3), (0 : ZMod 4))] []) 1 ∧
      cubeOfModules Example.trefoilLeft (tst false false false) (0 : Fin 3)
        (Pi.single (lab Example.trefoilLeft _
          [((0 : Fin 3), (0 : ZMod 4)), ((0 : Fin 3), (2 : ZMod 4))] []) 1) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (cubeOfModules_single_eq _ _ _ _
      (fun ℓ' => if ℓ' = lab Example.trefoilLeft _ [] [] then 1 else 0)
      (by decide +kernel)).trans ?_
    funext ℓ'
    simp [Pi.single_apply]
  · refine (cubeOfModules_single_eq _ _ _ _
      (fun ℓ' => if ℓ' = lab Example.trefoilLeft _ [((1 : Fin 3), (0 : ZMod 4))] [] then 1
        else 0) (by decide +kernel)).trans ?_
    funext ℓ'
    simp [Pi.single_apply]
  · refine (cubeOfModules_single_eq _ _ _ _
      (fun ℓ' => if ℓ' = lab Example.trefoilLeft _ [((0 : Fin 3), (0 : ZMod 4))] [] then 1
        else 0) (by decide +kernel)).trans ?_
    funext ℓ'
    simp [Pi.single_apply]
  · refine (cubeOfModules_single_eq _ _ _ _ (fun _ => 0) (by decide +kernel)).trans ?_
    funext ℓ'
    simp

/-- Value (the cube of the left-handed trefoil). The edge from the vertex `110` to the vertex
`111` splits the one circle into the circles through the darts `0` and `2` of the third
crossing: `1 ↦ x ⊗ 1 + 1 ⊗ x` and `x ↦ x ⊗ x`. -/
theorem cubeOfModules_trefoilLeft_split :
    cubeOfModules Example.trefoilLeft (tst true true false) (2 : Fin 3)
        (Pi.single (lab Example.trefoilLeft _ [] []) 1) =
        Pi.single (lab Example.trefoilLeft _ [((2 : Fin 3), (0 : ZMod 4))] []) 1 +
          Pi.single (lab Example.trefoilLeft _ [((2 : Fin 3), (2 : ZMod 4))] []) 1 ∧
      cubeOfModules Example.trefoilLeft (tst true true false) (2 : Fin 3)
        (Pi.single (lab Example.trefoilLeft _ [((2 : Fin 3), (0 : ZMod 4))] []) 1) =
        Pi.single (lab Example.trefoilLeft _
          [((2 : Fin 3), (0 : ZMod 4)), ((2 : Fin 3), (2 : ZMod 4))] []) 1 := by
  refine ⟨?_, ?_⟩
  · refine (cubeOfModules_single_eq _ _ _ _
      (fun ℓ' => (if ℓ' = lab Example.trefoilLeft _ [((2 : Fin 3), (0 : ZMod 4))] [] then 1
        else 0) + if ℓ' = lab Example.trefoilLeft _ [((2 : Fin 3), (2 : ZMod 4))] [] then 1
        else 0) (by decide +kernel)).trans ?_
    funext ℓ'
    simp [Pi.single_apply]
  · refine (cubeOfModules_single_eq _ _ _ _
      (fun ℓ' => if ℓ' = lab Example.trefoilLeft _
        [((2 : Fin 3), (0 : ZMod 4)), ((2 : Fin 3), (2 : ZMod 4))] [] then 1 else 0)
      (by decide +kernel)).trans ?_
    funext ℓ'
    simp [Pi.single_apply]

/-! ### The square faces -/

/-- Link. Over a vertex `J` in which `c` has the 0-resolution, the edge map
`KhovanovB.edgeMap` at `c` of a chain is given, at the enhanced states over `J'`, by the map
`d_{J→J'}` of the part of the chain over `J`. -/
theorem edgeMap_eq_cubeOfModules (D : PD) (J : D.State) (c : D.Crossing) (hJ : J c = false)
    (f : EnhancedState D → ℚ) (ℓ' : D.Circle (Function.update J c true) → Bool) :
    edgeMap ℚ D c f ⟨Function.update J c true, ℓ'⟩ =
      cubeOfModules D J c (fun ℓ => f ⟨J, ℓ⟩) ℓ' := by
  classical
  rw [edgeMap_apply, ← (EnhancedState.equivSigma D).symm.sum_comp, Fintype.sum_sigma,
    Finset.sum_eq_single J]
  · rfl
  · intro s _ hs
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    have h0 : edgeIncidence mulCoeff comulCoeff D c ((EnhancedState.equivSigma D).symm ⟨s, ℓ⟩)
        ⟨Function.update J c true, ℓ'⟩ = 0 := by
      by_contra h
      obtain ⟨h1, h2⟩ := edgeIncidence_ne_zero h
      apply hs
      funext k
      by_cases hk : k = c
      · rw [hk, hJ]
        exact h1
      · have h3 : Function.update J c true k = Function.update s c true k := congrFun h2 k
        rw [Function.update_of_ne hk, Function.update_of_ne hk] at h3
        exact h3.symm
    rw [h0, Int.cast_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ J) h

/-- Property (the square faces commute). For a diagram, a vertex `J` of its cube and two crossings
`a ≠ b` with the 0-resolution in `J`, the two ways around the square from `J` to the vertex with
the 1-resolution at both agree: the image of a labelling under the maps of the edges changing
`a` and then `b` has the same coefficients as its image under the maps of the edges changing `b`
and then `a`, at each labelling of the far vertex. -/
theorem cubeOfModules_comm (D : PD) (J : D.State) (a b : D.Crossing)
    (hab : a ≠ b) (ha : J a = false) (hb : J b = false) (ℓ : D.Circle J → Bool)
    (ℓ₁ : D.Circle (Function.update (Function.update J a true) b true) → Bool)
    (ℓ₂ : D.Circle (Function.update (Function.update J b true) a true) → Bool)
    (h : (⟨_, ℓ₁⟩ : EnhancedState D) = ⟨_, ℓ₂⟩) :
    cubeOfModules D (Function.update J a true) b (cubeOfModules D J a (Pi.single ℓ 1)) ℓ₁ =
      cubeOfModules D (Function.update J b true) a (cubeOfModules D J b (Pi.single ℓ 1)) ℓ₂ := by
  have key := LinearMap.congr_fun (EdgeMapSanity.edgeMap_comp_comm_diagram ℚ D a b)
    (Pi.single ⟨J, ℓ⟩ 1)
  have h1 : ∀ c : D.Crossing, cubeOfModules D J c (Pi.single ℓ 1) = fun ℓ' =>
      edgeMap ℚ D c (Pi.single ⟨J, ℓ⟩ 1) ⟨Function.update J c true, ℓ'⟩ := fun c =>
    funext fun ℓ' => ((edgeMap_single_eq_cubeOfModules D J c ℓ).1 ℓ').symm
  rw [h1 a, h1 b,
    ← edgeMap_eq_cubeOfModules D (Function.update J a true) b
      (by rw [Function.update_of_ne hab.symm]; exact hb),
    ← edgeMap_eq_cubeOfModules D (Function.update J b true) a
      (by rw [Function.update_of_ne hab]; exact ha), h]
  exact congrFun key _

end CubeOfModulesSanity

end KhovanovB
