/-
The cusps at the corners of the lifted faces of an ideal triangulation.
-/
import Canon.Lemmas.FareySet.EndCountKernel
import Canon.Lemmas.FareySet.FlipSquare
import Canon.Lemmas.Hyperbolic.LiftedFaceVertices
import Canon.Lemmas.MarkedSurface.ArcCurve.Lift

/-!
# The cusps of the lifted faces

Let the ideal triangulation `T` on a Farey set be the lift of an ideal triangulation of the surface.
A lift of a face to the universal cover runs into three cusps, the vertices of a lifted triangle of
`T`, and every lifted triangle arises.  Two lifts that meet along an edge make a lifted square.

## Main results

* `FareySet.IdealTriangulation.exists_isLiftedFace_of_isFaceLift`: the cusps of a lift of a face.
* `FareySet.IdealTriangulation.eq_of_tendsto_corner`: two cusps determine the lift.
* `FareySet.IdealTriangulation.isLiftedSquare_of_adjacent`: two lifts that meet along an edge.
* `FareySet.IdealTriangulation.exists_adjacent_isFaceLift`: the lifts on the two sides of an edge.
-/

open Filter Topology Set Surface Teichmuller

namespace FareySet.IdealTriangulation

universe u

variable {S : Type u} [TopologicalSpace S] {G C : Type*} [Group G] [CircularOrder C] [MulAction G C]
  {X : Type*} [TopologicalSpace X] [MulAction G X] [SimplyConnectedSpace X] {p : C(X, S)}
  {cusp : C → Filter X} {ι : Type*} {T : IdealTriangulation G p cusp ι} {n : ℕ}
  {mu : Surface.IdealTriangulation S (Fin n) ι} {π : C × C × C → Fin n × Fin 3}

/-- A translated lift of a face is a lift of the face. -/
theorem isFaceLift_smul (T : IdealTriangulation G p cusp ι) {φ : Fin n} {J : idealTriangle → X}
    (hJ : IsFaceLift mu p φ J) (g : G) : IsFaceLift mu p φ fun y => g • J y :=
  have := T.isQuotientCoveringMap.toContinuousConstSMul
  ⟨hJ.1.const_smul g, fun y => (T.isQuotientCoveringMap.map_smul g).trans (hJ.2 y)⟩

/-- Every corner is the corner of a lift of a face. -/
theorem exists_isFaceLift_of_isCorner (hL : HasFaceLifts p cusp T.label mu π) {a b c : C}
    (h : IsCorner T.label a b c) : ∃ J : idealTriangle → X, IsFaceLift mu p (π (a, b, c)).1 J ∧
      Tendsto J (vertexFilter (π (a, b, c)).2) (cusp a) ∧
      Tendsto J (vertexFilter ((π (a, b, c)).2 + 1)) (cusp b) ∧
      Tendsto J (vertexFilter ((π (a, b, c)).2 + 2)) (cusp c) := by
  obtain ⟨J, h1, h2, h3⟩ := hL a b c h
  exact ⟨J, ⟨h1, h2⟩, h3⟩

variable (hπ : IsCornerMap G T.label mu.side π) (hL : HasFaceLifts p cusp T.label mu π)
include hπ hL

/-- **The cusps of a lift of a face** are the vertices of a lifted triangle. -/
theorem exists_isLiftedFace_of_isFaceLift {φ : Fin n} {J : idealTriangle → X}
    (hJ : IsFaceLift mu p φ J) :
    ∃ v, T.IsLiftedFace π φ v ∧ ∀ i, Tendsto J (vertexFilter i) (cusp (v i)) := by
  have := T.isFareyAction
  have : ConnectedSpace idealTriangle := isConnected_iff_connectedSpace.1 isConnected_idealTriangle
  obtain ⟨a, b, c, hc, h0⟩ := hπ.surj (φ, 0)
  obtain ⟨L, hLc, hLp, l⟩ := hL a b c hc
  rw [h0] at hLp l
  obtain ⟨g, hg⟩ := T.exists_smul_eq_lift hLc hJ.1 fun z => (hLp z).trans (hJ.2 z).symm
  have h1 : IsCorner T.label (g • a) (g • b) (g • c) := isCorner_smul T.label_smul g hc
  obtain ⟨v, hv, e0, e1, e2⟩ := exists_isLiftedFace_of_isCorner hπ h1
    (((hπ.eq_iff _ _ _ _ _ _ hc h1).2 ⟨g, rfl⟩).symm.trans h0)
  refine ⟨v, hv, fun i => ?_⟩
  rw [← funext hg]
  fin_cases i
  exacts [e0 ▸ T.tendsto_smul_cusp g l.1, e1 ▸ T.tendsto_smul_cusp g l.2.1,
    e2 ▸ T.tendsto_smul_cusp g l.2.2]

/-- The lift of a face is determined by the cusps at two of its corners. -/
theorem eq_of_tendsto_corner {a b : C} {φ φ' : Fin n} {k k' : Fin 3} {J J' : idealTriangle → X}
    (hJ : IsFaceLift mu p φ J) (hJ' : IsFaceLift mu p φ' J')
    (h0 : Tendsto J (vertexFilter k) (cusp a)) (h1 : Tendsto J (vertexFilter (k + 1)) (cusp b))
    (h0' : Tendsto J' (vertexFilter k') (cusp a))
    (h1' : Tendsto J' (vertexFilter (k' + 1)) (cusp b)) : k = k' ∧ J = J' := by
  obtain ⟨v, hc, hv⟩ := exists_isLiftedFace_of_isFaceLift hπ hL hJ
  obtain ⟨v', hc', hv'⟩ := exists_isLiftedFace_of_isFaceLift hπ hL hJ'
  obtain ⟨c1, p1⟩ := hc k
  obtain ⟨c2, p2⟩ := hc' k'
  rw [T.eq_of_tendsto_vertexFilter (hv k) h0, T.eq_of_tendsto_vertexFilter (hv _) h1] at c1 p1
  rw [T.eq_of_tendsto_vertexFilter (hv' k') h0', T.eq_of_tendsto_vertexFilter (hv' _) h1'] at c2 p2
  rw [c1.unique T.not_crosses c2, p2, Prod.mk.injEq] at p1
  obtain ⟨rfl, rfl⟩ := p1
  exact ⟨rfl, T.lift_eq_of_tendsto_cusp hJ.1 hJ'.1 (fun y => (hJ.2 y).trans (hJ'.2 y).symm)
    c1.ne_fst_snd h0 h0' h1 h1'⟩

omit hπ hL in
/-- Two lifts of faces that meet along an edge have the cusps at its ends in common. -/
theorem cusps_of_adjacent (T : IdealTriangulation G p cusp ι) {φ φ' : Fin n} {k k' : Fin 3}
    (hne : (φ, k) ≠ (φ', k')) (hs : mu.side φ k = mu.side φ' k') {J J' : idealTriangle → X}
    (hag : ∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (y' : Fin 3 → ℝ) (k' + 2) = 0 →
      mu.faceMap φ y = mu.faceMap φ' y' → J y = J' y') {v v' : Fin 3 → C}
    (hv : ∀ i, Tendsto J (vertexFilter i) (cusp (v i)))
    (hv' : ∀ i, Tendsto J' (vertexFilter i) (cusp (v' i))) :
    v' k' = v (k + 1) ∧ v' (k' + 1) = v k := by
  have := neBot_comap_zero
  have := neBot_comap_one
  have h : (fun t => J (sideArc k t)) = fun t => J' (sideArc k' (flipParam t)) := funext fun t =>
    hag _ _ (sideAt_add_two k _) (sideAt_add_two k' _) (faceMap_sidePoint_eq mu hne hs t)
  have hflip : ∀ a : ℝ, Tendsto flipParam (comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 a))
      (comap Subtype.val (𝓝 (1 - a))) := fun a =>
    tendsto_comap_iff.2 (tendsto_const_nhds.sub tendsto_comap)
  have h0 := hflip 0
  have h1 := hflip 1
  rw [sub_zero] at h0
  rw [sub_self] at h1
  have e0 := (hv k).comp (tendsto_sideArc_zero k)
  have e1 := (hv (k + 1)).comp (tendsto_sideArc_one k)
  have e0' := ((hv' (k' + 1)).comp (tendsto_sideArc_one k')).comp h0
  have e1' := ((hv' k').comp (tendsto_sideArc_zero k')).comp h1
  exact ⟨T.eq_of_tendsto_cusp e1' (e1.congr (congrFun h)),
    T.eq_of_tendsto_cusp e0' (e0.congr (congrFun h))⟩

omit hπ hL in
/-- **Two triangles with a common side** make a lifted square. -/
theorem isLiftedSquare_of_adjacent {v v' : Fin 3 → C} {k k' : Fin 3}
    (hv : IsCorner T.label (v k) (v (k + 1)) (v (k + 2)))
    (hv' : IsCorner T.label (v' k') (v' (k' + 1)) (v' (k' + 2))) (h0 : v' k' = v (k + 1))
    (h1 : v' (k' + 1) = v k) :
    T.IsLiftedSquare (v (k + 2)) (v k) (v' (k' + 2)) (v (k + 1)) := by
  rw [h0, h1] at hv'
  obtain ⟨a0, a1, a2, a3⟩ := hv
  obtain ⟨b0, b1, b2, b3⟩ := hv'
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw (v k)
  have := hbot (v (k + 1))
  have := hbot (v (k + 2))
  have := hbot (v' (k' + 2))
  refine ⟨?_, ?_, a3, b2, b3, a2, a1⟩ <;> simp only [hL] at * <;> grind

omit hπ hL in
/-- The two triangles of a lifted square. -/
theorem isCorner_of_isLiftedSquare {v₁ v₂ v₃ v₄ : C} (h : T.IsLiftedSquare v₁ v₂ v₃ v₄) :
    IsCorner T.label v₂ v₄ v₁ ∧ IsCorner T.label v₄ v₂ v₃ := by
  obtain ⟨a1, a2⟩ : sbtw v₂ v₄ v₁ ∧ sbtw v₄ v₂ v₃ := by
    obtain ⟨k1, k2, -, -, -, -, k7⟩ := h
    have := k7.ne
    obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v₁
    have := hbot v₂
    have := hbot v₃
    have := hbot v₄
    constructor <;> simp only [hL] at * <;> grind
  obtain ⟨-, -, e12, e23, e34, e41, e24⟩ := h
  exact ⟨⟨a1, e24, e41, e12⟩, a2, T.isEdge_comm.1 e24, e23, e34⟩

/-- **The lifts on the two sides of an edge.**  Two triangles with a common side are the cusps of
lifts `J` and `J'` of two faces that agree along the edge. -/
theorem exists_adjacent_isFaceLift {a b c d : C} (hA : IsCorner T.label a b c)
    (hB : IsCorner T.label b a d) : ∃ (φ φ' : Fin n) (k k' : Fin 3) (J J' : idealTriangle → X),
      (φ, k) ≠ (φ', k') ∧ T.label s(a, b) = some (mu.side φ k) ∧ mu.side φ k = mu.side φ' k' ∧
        IsFaceLift mu p φ J ∧ IsFaceLift mu p φ' J' ∧
        (∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (y' : Fin 3 → ℝ) (k' + 2) = 0 →
          mu.faceMap φ y = mu.faceMap φ' y' → J y = J' y') ∧
        (∀ i, Tendsto J (vertexFilter (k + i)) (cusp (![a, b, c] i))) ∧
        ∀ i, Tendsto J' (vertexFilter (k' + i)) (cusp (![b, a, d] i)) := by
  have := T.isFareyAction
  obtain ⟨J, hJ, h0, h1, h2⟩ := exists_isFaceLift_of_isCorner hL hA
  have eA := hπ.label_eq _ _ _ hA
  have eB := hπ.label_eq _ _ _ hB
  have hne : π (a, b, c) ≠ π (b, a, d) := fun e => by
    obtain ⟨g, hg⟩ := (hπ.eq_iff _ _ _ _ _ _ hA hB).1 e
    exact hA.ne_fst_snd (eq_of_smul_eq_of_smul_eq (congrArg Prod.fst hg)
      (congrArg (fun t : C × C × C => t.2.1) hg))
  have hs : mu.side (π (a, b, c)).1 (π (a, b, c)).2 = mu.side (π (b, a, d)).1 (π (b, a, d)).2 := by
    rw [Sym2.eq_swap] at eB
    exact Option.some_injective _ (eA.symm.trans eB)
  obtain ⟨J', hJ', hag⟩ :=
    Hyperbolic.exists_adjacent_lift mu T.isQuotientCoveringMap.isCoveringMap hne hs hJ
  obtain ⟨v, -, hv⟩ := exists_isLiftedFace_of_isFaceLift hπ hL hJ
  obtain ⟨v', hc', hv'⟩ := exists_isLiftedFace_of_isFaceLift hπ hL hJ'
  obtain ⟨c0, c1⟩ := cusps_of_adjacent T hne hs hag hv hv'
  have hB' := (hc' (π (b, a, d)).2).1
  have e0 := T.eq_of_tendsto_vertexFilter (hv _) h0
  have e1 := T.eq_of_tendsto_vertexFilter (hv _) h1
  have e2 := T.eq_of_tendsto_vertexFilter (hv _) h2
  rw [c0, c1, e0, e1] at hB'
  have e : ∀ i, v ((π (a, b, c)).2 + i) = ![a, b, c] i := fun i => by
    fin_cases i
    exacts [(congrArg v (add_zero _)).trans e0, e1, e2]
  have e' : ∀ i, v' ((π (b, a, d)).2 + i) = ![b, a, d] i := fun i => by
    fin_cases i
    exacts [(congrArg v' (add_zero _)).trans (c0.trans e1), c1.trans e0,
      (hB.unique T.not_crosses hB').symm]
  exact ⟨_, _, _, _, J, J', hne, eA, hs, hJ, hJ', hag, fun i => e i ▸ hv _, fun i => e' i ▸ hv' _⟩

end FareySet.IdealTriangulation
