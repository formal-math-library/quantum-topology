/-
Tests for the component of the Khovanov differential at a crossing.
-/
import Canon.Khovanov.DifferentialComponent
import Canon.Khovanov.EdgeMap.Sanity
import Canon.Khovanov.Resolution
import Canon.Lemmas.Khovanov.DifferentialComponent
import Canon.Lemmas.Khovanov.DifferentialComponentAnticomm
import Canon.Lemmas.Khovanov.DifferentialComponentGauge
import Canon.Lemmas.Khovanov.ReidemeisterIIDiagram
import Canon.Lemmas.Khovanov.Resolution

/-!
# Tests for the component of the Khovanov differential at a crossing

The component at a crossing `c` is the map of the edges of the cube that change `c`, with the
signs of the edges, and the differential is the sum of its components.  On a chain of the part
with the 0-smoothing at `c` the differential is the component, which lies in the part with the
1-smoothing, plus a chain of the part with the 0-smoothing; the component kills the part with
the 1-smoothing, and it keeps the smoothings of the other crossings, so that between the parts
cut out by two crossings it is the component of the differential from the part `01` to the part
`11`.  On a diagram with one crossing the component is the differential, with the values of
the multiplication `m` on the diagram `kink` and of the comultiplication `Δ` on the diagram
`kinkNeg`; on the diagram `kinkLoop` it keeps the label of the round circle, which the crossing
does not touch.  On the Hopf link
diagram the component at the second crossing of `1` over the vertex `10` is the negative of the
image under the edge map, and
is the whole differential there, so it is not the edge map without its sign, while at the vertex
`00` each of the two components is a part of the differential only.  For a planar diagram the
components at two different crossings anticommute, and a component raises the height by one and
keeps the degree.
-/

namespace KhovanovB

namespace DifferentialComponentSanity

open Diagram Diagram.Example BasicSanity

/-! ### The edges that change the crossing -/

/-- Property (`(-1)^ξ d_ξ`). The component at `c` of the basis vector of an enhanced state is its
image under the map of the edges that change `c`, with the sign of the edge that starts at its
state. -/
theorem differentialComponent_single (R : Type) [CommRing R] (D : PD) (c : D.Crossing)
    (x : EnhancedState D) :
    differentialComponent R D c (Pi.single x 1) =
      (edgeSign x.state c : R) • edgeMap R D c (Pi.single x 1) := by
  rw [differentialComponent_eq_edgeMap]
  have h : (fun y : EnhancedState D => (edgeSign y.state c : R) * (Pi.single x 1 : _ → R) y) =
      (edgeSign x.state c : R) • Pi.single x 1 := by
    funext y
    by_cases hy : y = x
    · rw [hy]
      simp
    · simp [Pi.single_eq_of_ne hy]
  rw [h, map_smul]

/-- Property (`(-1)^ξ = (-1)^{∑_{i<j} ξ_i}`). The sign of the component at `c` on the basis
vector of an enhanced state is `-1` to the number of crossings before `c` that have the
1-smoothing in its state. -/
theorem differentialComponent_single_sign (R : Type) [CommRing R] (D : PD) (c : D.Crossing)
    (x : EnhancedState D) :
    differentialComponent R D c (Pi.single x 1) =
      (-1 : R) ^ (Finset.univ.filter fun k => k < c ∧ x.state k = true).card •
        edgeMap R D c (Pi.single x 1) := by
  rw [differentialComponent_single]
  congr 1
  unfold edgeSign
  push_cast
  rfl

/-- Property. The component at `c` of a chain is the image, under the map of the edges that
change `c`, of the chain multiplied by the signs of the edges. -/
theorem differentialComponent_eq_edgeMap_mul (R : Type) [CommRing R] (D : PD) (c : D.Crossing)
    (f : EnhancedState D → R) :
    differentialComponent R D c f = edgeMap R D c fun x => (edgeSign x.state c : R) * f x :=
  differentialComponent_eq_edgeMap R c f

/-- Property (`d = ∑ (-1)^ξ d_ξ`). The Khovanov differential is the sum of its components at the
crossings. -/
theorem differential_eq_sum (R : Type) [CommRing R] (D : PD) :
    differential R D = ∑ c, differentialComponent R D c :=
  differential_eq_sum_differentialComponent R D

/-- Property. A nonzero coefficient of the component of a chain sits at the head of an edge that
changes `c`: it comes from an enhanced state of the chain with the 0-smoothing at `c`, and the
state at the head differs from its state exactly by the 1-smoothing at `c`, so the smoothings of
the other crossings are kept. -/
theorem exists_of_differentialComponent_ne_zero (R : Type) [CommRing R] (D : PD)
    (c : D.Crossing) (f : EnhancedState D → R) (y : EnhancedState D)
    (h : differentialComponent R D c f y ≠ 0) :
    ∃ x, f x ≠ 0 ∧ x.state c = false ∧ y.state = Function.update x.state c true := by
  rw [differentialComponent_eq_edgeMap] at h
  obtain ⟨x, hx, h0, h1⟩ := EdgeMapSanity.exists_of_edgeMap_ne_zero R D c _ y h
  exact ⟨x, fun hf => hx (by rw [hf, mul_zero]), h0, h1⟩

/-! ### The two parts -/

/-- Property. The component at `c` kills the chains over the states with the 1-smoothing at
`c`. -/
theorem differentialComponent_resolveIncl_true (R : Type) [CommRing R] (D : PD) (c : D.Crossing)
    (z : EnhancedState (D.resolve c true) → R) :
    differentialComponent R D c (resolveIncl R D c true z) = 0 :=
  differentialComponent_eq_zero R ((mem_range_resolveIncl R).1 ⟨z, rfl⟩)

/-- Property (the component from the part `0` to the part `1`). The differential of a chain of
the part with the 0-smoothing at `c` is its component at `c`, which lies in the part with the
1-smoothing at `c`, plus a chain of the part with the 0-smoothing at `c`. -/
theorem differential_resolveIncl_false (R : Type) [CommRing R] (D : PD) (c : D.Crossing)
    (z : EnhancedState (D.resolve c false) → R) :
    differentialComponent R D c (resolveIncl R D c false z) ∈
        LinearMap.range (resolveIncl R D c true) ∧
      differential R D (resolveIncl R D c false z) -
          differentialComponent R D c (resolveIncl R D c false z) ∈
        LinearMap.range (resolveIncl R D c false) := by
  have hz := (mem_range_resolveIncl R).1 (⟨z, rfl⟩ :
    resolveIncl R D c false z ∈ LinearMap.range (resolveIncl R D c false))
  refine ⟨(mem_range_resolveIncl R).2 fun S hS => ?_,
    (mem_range_resolveIncl R).2 fun S hS => ?_⟩
  · by_contra h
    exact hS (differentialComponent_apply_of_false R c _ (Bool.eq_false_iff.2 h))
  · by_contra h
    have h1 : S.state c = true := by simpa using h
    exact hS (by rw [Pi.sub_apply, differentialComponent_apply_of_true R hz h1, sub_self])

/-- Property (the component is determined). If the differential of a chain `f` of the part with
the 0-smoothing at `c` is `g + w` with `g` in the part with the 1-smoothing and `w` in the part
with the 0-smoothing, then the component of `f` at `c` is `g`. -/
theorem differentialComponent_resolveIncl_false_eq (R : Type) [CommRing R] (D : PD)
    (c : D.Crossing) (z w : EnhancedState (D.resolve c false) → R)
    (g : EnhancedState (D.resolve c true) → R)
    (h : differential R D (resolveIncl R D c false z) =
      resolveIncl R D c true g + resolveIncl R D c false w) :
    differentialComponent R D c (resolveIncl R D c false z) = resolveIncl R D c true g :=
  differentialComponent_eq_of_differential_eq R ((mem_range_resolveIncl R).1 ⟨z, rfl⟩)
    ((mem_range_resolveIncl R).1 ⟨g, rfl⟩) ((mem_range_resolveIncl R).1 ⟨w, rfl⟩) h

/-- Property (the component `d_{01→11}` between the parts cut out by two crossings). Let `c` be
a crossing and `k` a second crossing, a crossing of the diagram smoothed at `c`.  On a chain of
the part with the 1-smoothing at `c` and the 0-smoothing at `k`, the part `01`, the component at
`k` lies in the part `11`, with the 1-smoothing at both, and the rest of the differential stays
in the part `01`: the component at `k` is there the component of the differential from the part
`01` to the part `11`. -/
theorem differentialComponent_resolveIncl_comp (R : Type) [CommRing R] (D : PD) (c : D.Crossing)
    (k : (D.resolve c true).Crossing)
    (z : EnhancedState ((D.resolve c true).resolve k false) → R) :
    differentialComponent R D (PD.skip c k)
        (resolveIncl R D c true (resolveIncl R (D.resolve c true) k false z)) ∈
        LinearMap.range (resolveIncl R D c true ∘ₗ resolveIncl R (D.resolve c true) k true) ∧
      differential R D (resolveIncl R D c true (resolveIncl R (D.resolve c true) k false z)) -
          differentialComponent R D (PD.skip c k)
            (resolveIncl R D c true (resolveIncl R (D.resolve c true) k false z)) ∈
        LinearMap.range
          (resolveIncl R D c true ∘ₗ resolveIncl R (D.resolve c true) k false) := by
  have hz := mem_range_resolveIncl_comp.1 (⟨z, rfl⟩ :
    resolveIncl R D c true (resolveIncl R (D.resolve c true) k false z) ∈ LinearMap.range
      (resolveIncl R D c true ∘ₗ resolveIncl R (D.resolve c true) k false))
  refine ⟨mem_range_resolveIncl_comp.2 fun S hS => ?_,
    mem_range_resolveIncl_comp.2 fun S hS => ?_⟩
  · obtain ⟨x, hx, -, h1⟩ := exists_of_differentialComponent_ne_zero R D _ _ S hS
    rw [h1, Function.update_of_ne (PD.skip_ne c k).symm, Function.update_self]
    exact ⟨(hz x hx).1, rfl⟩
  · have h0 : S.state (PD.skip c k) = false := by
      by_contra h
      have h1 : S.state (PD.skip c k) = true := by simpa using h
      exact hS (by rw [Pi.sub_apply,
        differentialComponent_apply_of_true R (fun x hx => (hz x hx).2) h1, sub_self])
    refine ⟨?_, h0⟩
    by_contra h
    have h1 : S.state c = false := by simpa using h
    refine hS ?_
    rw [Pi.sub_apply, differentialComponent_apply_of_false R _ _ h0, sub_zero,
      differential_resolveIncl_true_apply R _ h1]

/-! ### Values -/

/-- Value. On a diagram with one crossing the component at the crossing is the differential. -/
theorem differentialComponent_kink (R : Type) [CommRing R] :
    differentialComponent R kink (0 : Fin 1) = differential R kink := by
  rw [differential_eq_sum_differentialComponent]
  exact (Fin.sum_univ_one fun c : Fin 1 => differentialComponent R kink c).symm

/-- Value. On the diagram `kink` the component sends `1 ⊗ 1` over the 0-smoothing to `1` over the
1-smoothing, and `1` over the 1-smoothing to zero. -/
theorem differentialComponent_kink_one_one :
    differentialComponent ℤ kink (0 : Fin 1) (Pi.single (mk kink (kst false) [] []) 1) =
        Pi.single (mk kink (kst true) [] []) 1 ∧
      differentialComponent ℤ kink (0 : Fin 1) (Pi.single (mk kink (kst true) [] []) 1) = 0 := by
  refine ⟨?_, ?_⟩
  · refine (differentialComponent_single ℤ kink (0 : Fin 1) _).trans ?_
    have h : edgeSign (mk kink (kst false) [] []).state (0 : Fin 1) = 1 := by decide
    rw [EdgeMapSanity.edgeMap_kink_one_one, h]
    simp
  · refine (differentialComponent_single ℤ kink (0 : Fin 1) _).trans ?_
    rw [EdgeMapSanity.edgeMap_kink_head, smul_zero]

/-- Value (the multiplication `m`). On the diagram `kink` the component merges the two circles:
it sends `x ⊗ 1` and `1 ⊗ x` to `x`, and `x ⊗ x` to `0`. -/
theorem differentialComponent_kink_mul :
    differentialComponent ℤ kink (0 : Fin 1) (Pi.single (mk kink (kst false) [kd 0] []) 1) =
        Pi.single (mk kink (kst true) [kd 0] []) 1 ∧
      differentialComponent ℤ kink (0 : Fin 1) (Pi.single (mk kink (kst false) [kd 2] []) 1) =
        Pi.single (mk kink (kst true) [kd 0] []) 1 ∧
      differentialComponent ℤ kink (0 : Fin 1)
        (Pi.single (mk kink (kst false) [kd 0, kd 2] []) 1) = 0 := by
  have hs : ∀ s : kink.State, edgeSign s (0 : Fin 1) = 1 := by decide
  obtain ⟨h1, h2, h3⟩ := EdgeMapSanity.edgeMap_kink
  refine ⟨?_, ?_, ?_⟩
  · refine (differentialComponent_single ℤ kink (0 : Fin 1) _).trans ?_
    rw [h1, hs]
    simp
  · refine (differentialComponent_single ℤ kink (0 : Fin 1) _).trans ?_
    rw [h2, hs]
    simp
  · refine (differentialComponent_single ℤ kink (0 : Fin 1) _).trans ?_
    rw [h3, smul_zero]

/-- Value (the comultiplication `Δ`). On the diagram `kinkNeg` the component splits the circle:
it sends `1` to `1 ⊗ x + x ⊗ 1` and `x` to `x ⊗ x`. -/
theorem differentialComponent_kinkNeg :
    differentialComponent ℤ kinkNeg (0 : Fin 1) (Pi.single (mk kinkNeg (nst false) [] []) 1) =
        Pi.single (mk kinkNeg (nst true) [nd 2] []) 1 +
          Pi.single (mk kinkNeg (nst true) [nd 0] []) 1 ∧
      differentialComponent ℤ kinkNeg (0 : Fin 1)
          (Pi.single (mk kinkNeg (nst false) [nd 0] []) 1) =
        Pi.single (mk kinkNeg (nst true) [nd 0, nd 2] []) 1 := by
  have hs : ∀ s : kinkNeg.State, edgeSign s (0 : Fin 1) = 1 := by decide
  obtain ⟨h1, h2⟩ := EdgeMapSanity.edgeMap_kinkNeg
  refine ⟨?_, ?_⟩
  · refine (differentialComponent_single ℤ kinkNeg (0 : Fin 1) _).trans ?_
    rw [h1, hs]
    simp
  · refine (differentialComponent_single ℤ kinkNeg (0 : Fin 1) _).trans ?_
    rw [h2, hs]
    simp

/-- Value (a circle that the crossing does not touch). On the diagram `kinkLoop`, the diagram
`kink` beside a round circle, the component merges the two circles through the crossing and keeps
the label of the round circle: it sends `1 ⊗ 1` beside `x` to `1` beside `x`, and `1 ⊗ 1` beside
`1` to `1` beside `1`, so the coefficient vanishes where the label of the round circle changes. -/
theorem differentialComponent_kinkLoop :
    differentialComponent ℤ kinkLoop (0 : Fin 1)
          (Pi.single (mk kinkLoop (lst false) [] [lloop]) 1) =
        Pi.single (mk kinkLoop (lst true) [] [lloop]) 1 ∧
      differentialComponent ℤ kinkLoop (0 : Fin 1)
          (Pi.single (mk kinkLoop (lst false) [] []) 1) =
        Pi.single (mk kinkLoop (lst true) [] []) 1 := by
  have hs : ∀ s : kinkLoop.State, edgeSign s (0 : Fin 1) = 1 := by decide
  refine ⟨?_, ?_⟩
  · refine (differentialComponent_single ℤ kinkLoop (0 : Fin 1) _).trans ?_
    rw [EdgeMapSanity.edgeMap_single_eq_sum ℤ kinkLoop (0 : Fin 1) _
      [(mk kinkLoop (lst true) [] [lloop], 1)] (by unfold IsEdgeImage; decide +kernel), hs]
    simp
  · refine (differentialComponent_single ℤ kinkLoop (0 : Fin 1) _).trans ?_
    rw [EdgeMapSanity.edgeMap_single_eq_sum ℤ kinkLoop (0 : Fin 1) _
      [(mk kinkLoop (lst true) [] [], 1)] (by unfold IsEdgeImage; decide +kernel), hs]
    simp

/-- Value (three crossings; a circle that takes no part). On Bar-Natan's trefoil the edge `1⋆1`
has the sign `-1`, the first crossing having the 1-smoothing: the component at the second
crossing splits the circle `2` into the circles `2` and `3` and keeps the label of the circle
`1`, which passes through crossings and takes no part, `v₋¹v₊² ↦ -v₋¹(v₋³v₊² + v₋²v₊³)`.  The
edge `01⋆` has the sign `-1` as well, the second crossing having the 1-smoothing, although no
crossing after the third has it: the component at the third crossing sends `v₋¹` to
`-v₋¹v₋³`. -/
theorem differentialComponent_trefoil :
    differentialComponent ℤ trefoil (1 : Fin 3)
          (Pi.single (gen (st true false true) [arc1]) 1) =
        -(Pi.single (gen (st true true true) [arc1, arc3]) 1 +
          Pi.single (gen (st true true true) [arc1, arc2]) 1) ∧
      differentialComponent ℤ trefoil (2 : Fin 3)
          (Pi.single (gen (st false true false) [arc1]) 1) =
        -Pi.single (gen (st false true true) [arc1, arc3]) 1 := by
  have h1 : edgeSign (gen (st true false true) [arc1]).state (1 : Fin 3) = -1 := by decide
  have h2 : edgeSign (gen (st false true false) [arc1]).state (2 : Fin 3) = -1 := by decide
  refine ⟨?_, ?_⟩
  · refine (differentialComponent_single ℤ trefoil (1 : Fin 3) _).trans ?_
    rw [h1, EdgeMapSanity.edgeMap_trefoil_1x1.2.1, Int.cast_neg, Int.cast_one,
      neg_one_smul]
  · refine (differentialComponent_single ℤ trefoil (2 : Fin 3) _).trans ?_
    rw [h2, EdgeMapSanity.edgeMap_trefoil_01x.1, Int.cast_neg, Int.cast_one,
      neg_one_smul]

/-- Value (the sign). The edge `1⋆` of the cube of the Hopf link diagram has the sign `-1`: the
component at the second crossing of `1` over the vertex `10` is the negative of its image under
the edge map, which splits the circle.  It is the whole differential there, since the first
crossing has the 1-smoothing already, and the component at the first crossing vanishes. -/
theorem differentialComponent_hopf :
    differentialComponent ℤ hopf (1 : Fin 2) (Pi.single (mk hopf (hst true false) [] []) 1) =
        -(Pi.single (mk hopf (hst true true) [hd 1 0] []) 1 +
          Pi.single (mk hopf (hst true true) [hd 1 2] []) 1) ∧
      differentialComponent ℤ hopf (1 : Fin 2) (Pi.single (mk hopf (hst true false) [] []) 1) =
        differential ℤ hopf (Pi.single (mk hopf (hst true false) [] []) 1) ∧
      differentialComponent ℤ hopf (0 : Fin 2) (Pi.single (mk hopf (hst true false) [] []) 1) =
        0 := by
  have h1 : differentialComponent ℤ hopf (1 : Fin 2)
      (Pi.single (mk hopf (hst true false) [] []) 1) =
      -edgeMap ℤ hopf (1 : Fin 2) (Pi.single (mk hopf (hst true false) [] []) 1) := by
    refine (differentialComponent_single ℤ hopf (1 : Fin 2) _).trans ?_
    have h2 : edgeSign (mk hopf (hst true false) [] []).state (1 : Fin 2) = -1 :=
      edgeSign_hopf.2.2.1
    rw [h2]
    simp
  refine ⟨by rw [h1, EdgeMapSanity.edgeMap_hopf], by rw [h1, EdgeMapSanity.differential_hopf.1],
    ?_⟩
  refine differentialComponent_eq_zero ℤ fun x hx => ?_
  by_cases h : x = mk hopf (hst true false) [] []
  · rw [h]
    rfl
  · rw [Pi.single_eq_of_ne h] at hx
    exact absurd rfl hx

/-- Non-example (the signs). The component is not the map of the edges without their signs: on
the Hopf link diagram the component at the second crossing of `1` over the vertex `10` is not
its image under the edge map. -/
theorem differentialComponent_hopf_ne_edgeMap :
    differentialComponent ℤ hopf (1 : Fin 2) (Pi.single (mk hopf (hst true false) [] []) 1) ≠
      edgeMap ℤ hopf (1 : Fin 2) (Pi.single (mk hopf (hst true false) [] []) 1) := by
  rw [differentialComponent_hopf.2.1]
  exact EdgeMapSanity.differential_hopf.2

/-- Non-example. The component at one crossing is not the differential: on the Hopf link diagram
the differential of `1 ⊗ 1` over the vertex `00` is the sum of its components at the two
crossings, which lie over the vertices `10` and `01`, and neither of them is zero. -/
theorem differentialComponent_hopf_ne :
    differentialComponent ℤ hopf (0 : Fin 2) (Pi.single (mk hopf (hst false false) [] []) 1) =
        Pi.single (mk hopf (hst true false) [] []) 1 ∧
      differentialComponent ℤ hopf (1 : Fin 2) (Pi.single (mk hopf (hst false false) [] []) 1) =
        Pi.single (mk hopf (hst false true) [] []) 1 ∧
      differentialComponent ℤ hopf (0 : Fin 2) (Pi.single (mk hopf (hst false false) [] []) 1) ≠
        differential ℤ hopf (Pi.single (mk hopf (hst false false) [] []) 1) := by
  have hs : edgeSign (mk hopf (hst false false) [] []).state (0 : Fin 2) = 1 ∧
      edgeSign (mk hopf (hst false false) [] []).state (1 : Fin 2) = 1 := by decide
  have h0 : differentialComponent ℤ hopf (0 : Fin 2)
      (Pi.single (mk hopf (hst false false) [] []) 1) =
      Pi.single (mk hopf (hst true false) [] []) 1 := by
    refine (differentialComponent_single ℤ hopf (0 : Fin 2) _).trans ?_
    rw [hs.1, EdgeMapSanity.edgeMap_single_eq_sum ℤ hopf (0 : Fin 2) _
      [(mk hopf (hst true false) [] [], 1)] (by unfold IsEdgeImage; decide +kernel)]
    simp
  have h1 : differentialComponent ℤ hopf (1 : Fin 2)
      (Pi.single (mk hopf (hst false false) [] []) 1) =
      Pi.single (mk hopf (hst false true) [] []) 1 := by
    refine (differentialComponent_single ℤ hopf (1 : Fin 2) _).trans ?_
    rw [hs.2, EdgeMapSanity.edgeMap_single_eq_sum ℤ hopf (1 : Fin 2) _
      [(mk hopf (hst false true) [] [], 1)] (by unfold IsEdgeImage; decide +kernel)]
    simp
  have h2 : differential ℤ hopf (Pi.single (mk hopf (hst false false) [] []) 1) =
      differentialComponent ℤ hopf (0 : Fin 2) (Pi.single (mk hopf (hst false false) [] []) 1) +
        differentialComponent ℤ hopf (1 : Fin 2)
          (Pi.single (mk hopf (hst false false) [] []) 1) := by
    rw [EdgeMapSanity.differential_single]
    show ∑ c : Fin 2, _ = _
    rw [Fin.sum_univ_two]
    exact congrArg₂ (· + ·) (differentialComponent_single ℤ hopf (0 : Fin 2) _).symm
      (differentialComponent_single ℤ hopf (1 : Fin 2) _).symm
  refine ⟨h0, h1, fun h => ?_⟩
  rw [h2, h0, h1] at h
  have h5 := congrFun h (mk hopf (hst false true) [] [])
  have h6 : mk hopf (hst false true) [] [] ≠ mk hopf (hst true false) [] [] := by decide
  simp [Pi.single_eq_of_ne h6] at h5

/-! ### The square faces of the cube -/

/-- Property (the square faces of the cube anticommute). For a planar diagram the components of
the differential at two different crossings anticommute. -/
theorem differentialComponent_comp_anticomm (R : Type) [CommRing R] (D : PD) (h : D.IsPlanar)
    (c c' : D.Crossing) (hne : c ≠ c') :
    differentialComponent R D c ∘ₗ differentialComponent R D c' +
      differentialComponent R D c' ∘ₗ differentialComponent R D c = 0 :=
  KhovanovB.differentialComponent_comp_anticomm R h hne

/-- Property (the square faces of the cube anticommute). Every diagram is planar, so the components
of the differential of a diagram at two different crossings anticommute. -/
theorem differentialComponent_comp_anticomm_diagram (R : Type) [CommRing R] (D : PD)
    (c c' : D.Crossing) (hne : c ≠ c') :
    differentialComponent R D c ∘ₗ differentialComponent R D c' +
      differentialComponent R D c' ∘ₗ differentialComponent R D c = 0 :=
  DifferentialComponentSanity.differentialComponent_comp_anticomm R D D.isPlanar c c' hne

/-- Property. The component at a crossing has square zero: its image lies over the states with
the 1-smoothing at the crossing, which it kills. -/
theorem differentialComponent_comp_self (R : Type) [CommRing R] (D : PD) (c : D.Crossing) :
    differentialComponent R D c ∘ₗ differentialComponent R D c = 0 :=
  KhovanovB.differentialComponent_comp_self R c

/-- Property (`d ∘ d = 0`). The sum of the components at the crossings of a diagram, the Khovanov
differential, has square zero: the signs are such that the square faces of the cube
anticommute. -/
theorem sum_differentialComponent_comp_sum (R : Type) [CommRing R] (D : PD) :
    (∑ c, differentialComponent R D c) ∘ₗ ∑ c, differentialComponent R D c = 0 := by
  rw [← differential_eq_sum_differentialComponent]
  exact differential_comp_differential R D.isPlanar

/-! ### The bigrading -/

/-- Property (the component is of degree `0`). For a planar diagram the component at a crossing
sends the chains of height `i` and degree `j` to chains of height `i + 1` and the same degree
`j`. -/
theorem differentialComponent_mem_bracketPiece (R : Type) [CommRing R] (D : PD)
    (h : D.IsPlanar) (c : D.Crossing) (i j : ℤ) (f : EnhancedState D → R)
    (hf : f ∈ bracketPiece R D i j) :
    differentialComponent R D c f ∈ bracketPiece R D (i + 1) j := by
  rw [differentialComponent_eq_edgeMap]
  refine EdgeMapSanity.edgeMap_mem_bracketPiece R D h c i j _ fun x hx => ?_
  exact hf x fun h0 => hx (by rw [h0, mul_zero])

/-- Property (the component is of degree `0`). Every diagram is planar, so the component at a
crossing of a diagram sends the chains of height `i` and degree `j` to chains of height `i + 1`
and the same degree `j`. -/
theorem differentialComponent_mem_bracketPiece_diagram (R : Type) [CommRing R] (D : PD)
    (c : D.Crossing) (i j : ℤ) (f : EnhancedState D → R)
    (hf : f ∈ bracketPiece R D i j) :
    differentialComponent R D c f ∈ bracketPiece R D (i + 1) j :=
  DifferentialComponentSanity.differentialComponent_mem_bracketPiece R D D.isPlanar c i j f hf

/-! ### The signs of the edges are a harmless choice -/

/-- Property (the signs are a harmless choice). Let `ε` put a sign `1` or `-1` on every edge of
the cube of `D`, the edge that starts at the state `s` and changes the crossing `c`, such that
the two ways around every square face of the cube have opposite products of signs.  Then there
is a sign `η s` for every state `s` such that multiplying the chains over every state by the
sign of the state carries the component built with the signs `ε`, which is the map of the edges
that change `c` applied to the chain multiplied by `ε`, to the component of the differential:
the component at `c` of `η f` is `η` times the component with the signs `ε` of `f`.  The
multiplication by `η` is its own inverse and maps the chains over every state to themselves. -/
theorem exists_stateSign_differentialComponent_of_anticomm_signs (R : Type) [CommRing R]
    (D : PD) (ε : D.State → D.Crossing → ℤ) (h1 : ∀ s c, ε s c = 1 ∨ ε s c = -1)
    (hε : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      ε s c * ε (Function.update s c true) c' = -(ε s c' * ε (Function.update s c' true) c)) :
    ∃ η : D.State → ℤ, (∀ s, η s = 1 ∨ η s = -1) ∧
      ∀ (c : D.Crossing) (f : EnhancedState D → R) (y : EnhancedState D),
        differentialComponent R D c (fun x => (η x.state : R) * f x) y =
          (η y.state : R) * edgeMap R D c (fun x => (ε x.state c : R) * f x) y :=
  exists_sign_differentialComponent R D ε h1 hε

/-- Property (other signs give an isomorphic complex). With signs `ε` on the edges of the cube
as before, there is a linear automorphism `T` of the chains that keeps the chains of every
height and degree and carries the complex built with the signs `ε` to the Khovanov complex: the
component at `c` of `T f` is the image under `T` of the component with the signs `ε` of `f`, for
every crossing `c`, and the Khovanov differential of `T f` is the image under `T` of the
differential with the signs `ε` of `f`, the sum of these components over the crossings. -/
theorem exists_linearEquiv_differentialComponent_of_anticomm_signs (R : Type) [CommRing R]
    (D : PD) (ε : D.State → D.Crossing → ℤ) (h1 : ∀ s c, ε s c = 1 ∨ ε s c = -1)
    (hε : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      ε s c * ε (Function.update s c true) c' = -(ε s c' * ε (Function.update s c' true) c)) :
    ∃ T : (EnhancedState D → R) ≃ₗ[R] (EnhancedState D → R),
      (∀ (i j : ℤ) (f : EnhancedState D → R),
        f ∈ bracketPiece R D i j → T f ∈ bracketPiece R D i j) ∧
      (∀ (c : D.Crossing) (f : EnhancedState D → R),
        differentialComponent R D c (T f) =
          T (edgeMap R D c fun x => (ε x.state c : R) * f x)) ∧
      ∀ f : EnhancedState D → R,
        differential R D (T f) = T (∑ c, edgeMap R D c fun x => (ε x.state c : R) * f x) :=
  exists_linearEquiv_differentialComponent R D ε h1 hε

/-- Value (the signs counted after the crossing). The other usual signs, `-1` to the number of
1-smoothings after the crossing that changes instead of before it, also have opposite products
around the square faces, so the complex built with them is isomorphic to the Khovanov complex:
a linear automorphism `T` of the chains that keeps the chains of every height and degree carries
the maps of the edges with these signs to the components of the differential, and their sum to
the Khovanov differential. -/
theorem exists_linearEquiv_differentialComponent_of_signs_after (R : Type) [CommRing R]
    (D : PD) :
    ∃ T : (EnhancedState D → R) ≃ₗ[R] (EnhancedState D → R),
      (∀ (i j : ℤ) (f : EnhancedState D → R),
        f ∈ bracketPiece R D i j → T f ∈ bracketPiece R D i j) ∧
      (∀ (c : D.Crossing) (f : EnhancedState D → R),
        differentialComponent R D c (T f) =
          T (edgeMap R D c fun x =>
            (-1 : R) ^ (Finset.univ.filter fun k => c < k ∧ x.state k = true).card * f x)) ∧
      ∀ f : EnhancedState D → R,
        differential R D (T f) =
          T (∑ c, edgeMap R D c fun x =>
            (-1 : R) ^ (Finset.univ.filter fun k => c < k ∧ x.state k = true).card * f x) := by
  obtain ⟨T, h1, h2, h3⟩ := exists_linearEquiv_differentialComponent R D
    (fun s c => (-1 : ℤ) ^ (Finset.univ.filter fun k => c < k ∧ s k = true).card)
    (fun s c => neg_one_pow_eq_or ℤ _)
    (fun s c c' hne hc hc' => neg_one_pow_card_after_antisymm s hne hc hc')
  refine ⟨T, h1, fun c f => ?_, fun f => ?_⟩
  · have h := h2 c f
    push_cast at h
    exact h
  · have h := h3 f
    push_cast at h
    exact h

end DifferentialComponentSanity

end KhovanovB
