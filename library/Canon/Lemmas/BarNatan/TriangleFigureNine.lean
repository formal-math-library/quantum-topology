/-
All entries of the chain maps of the third Reidemeister move for the heights `0`, `1`, `2`.
-/
import Canon.BarNatan.ReidemeisterEntry
import Canon.Lemmas.BarNatan.ReidemeisterThreeMonkey
import Canon.Lemmas.BarNatan.TriangleEntryValues

/-!
# All entries of the third Reidemeister move for one order of the heights

For three strands at the heights `0`, `1`, `2` the chain maps `BarNatan.triangleEntry` and
`BarNatan.triangleEntryInv` are evaluated at all pairs of smoothings.  They are the maps of
Figure 9 of Bar-Natan's paper: five identifications of equal pictures, of which the one at `111`
has the sign `-1`, arrows between a smoothing with a circle or next to it and the retained
smoothings, each one cobordism made of disks up to sign, the monkey saddle among them, and zero
everywhere else.

## Main results

* `BarNatan.triangleEntry_one_apply`, `BarNatan.triangleEntryInv_one_apply`: every entry is
  `triangleFigureSign s t` times the cobordism made of disks.
* `BarNatan.triangleEntry_sideConditions`: for all orders of the heights, the side conditions
  `h h = 0`, `h F = 0`, `G h = 0` of the retracts of Lemma 4.5.
-/

open CategoryTheory

namespace BarNatan

open TangleDiagram TriangleEntryValues

/-- The signs of the arrows of the third move for three strands at the heights `0`, `1`, `2`,
from the smoothings of one triangle to those of the other; `0` stands for no arrow. -/
def triangleFigureSign (s t : Fin 3 → Bool) : ℤ :=
  if s = ![true, true, true] ∧ t = ![true, true, true] then -1
  else if s = ![false, true, false] ∧
      (t = ![true, false, false] ∨ t = ![false, false, true] ∨ t = ![false, true, false]) then -1
  else if (s = ![true, false, false] ∧ (t = ![true, false, false] ∨ t = ![false, true, false])) ∨
      (s = ![false, false, true] ∧ t = ![false, false, true]) ∨
      (s = ![false, true, true] ∧ t = ![true, false, true]) ∨
      (s = ![true, false, true] ∧ t = ![false, true, true]) ∨
      (s = ![true, true, false] ∧ t = ![true, false, true]) then 1
  else 0

namespace TriangleFigureNine

/-- The sum over the eight states of three crossings. -/
theorem sum_states {M : Type*} [AddCommMonoid M] (f : (Fin 3 → Bool) → M) :
    ∑ s, f s = f ![false, false, false] + f ![false, false, true] + f ![false, true, false] +
      f ![false, true, true] + f ![true, false, false] + f ![true, false, true] +
      f ![true, true, false] + f ![true, true, true] := by
  have h : (Finset.univ : Finset (Fin 3 → Bool)) =
      {![false, false, false], ![false, false, true], ![false, true, false],
        ![false, true, true], ![true, false, false], ![true, false, true],
        ![true, true, false], ![true, true, true]} := by decide
  rw [h]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [add_assoc]

set_option maxRecDepth 100000 in
/-- The signs of the edges of the cube of three crossings that the entries of the move cross. -/
theorem cubeSigns :
    cubeSign (inferInstance : LinearOrder (Fin 3)) ![false, false, false] ![false, false, true] =
        1 ∧
      cubeSign (inferInstance : LinearOrder (Fin 3)) ![false, true, false] ![false, true, true] =
        -1 := by
  decide +kernel

variable {X Y : (Fin 3 → Bool) → Smoothing 6}

/-- The differential out of the state below the circle, followed by a matrix. -/
theorem cubeDiff_comp_apply_bot (e : ∀ s s', Cob3l.of (X s) ⟶ Cob3l.of (X s'))
    (M : cubeSum X ⟶ cubeSum Y) (t : Fin 3 → Bool) :
    (cubeDiff e inferInstance ≫ M) ![false, false, false] t =
      e ![false, false, false] ![false, false, true] ≫ M ![false, false, true] t +
        e ![false, false, false] ![false, true, false] ≫ M ![false, true, false] t +
        e ![false, false, false] ![true, false, false] ≫ M ![true, false, false] t := by
  rw [Mat_.comp_apply, sum_states]
  simp only [cubeDiff]
  rw [cubeEdge_eq_zero e _ (by decide : ¬ IsCubeEdge ![false, false, false] ![false, false, false]),
    cubeEdge_eq_zero e _ (by decide : ¬ IsCubeEdge ![false, false, false] ![false, true, true]),
    cubeEdge_eq_zero e _ (by decide : ¬ IsCubeEdge ![false, false, false] ![true, false, true]),
    cubeEdge_eq_zero e _ (by decide : ¬ IsCubeEdge ![false, false, false] ![true, true, false]),
    cubeEdge_eq_zero e _ (by decide : ¬ IsCubeEdge ![false, false, false] ![true, true, true]),
    cubeEdge_eq e _ (by decide : IsCubeEdge ![false, false, false] ![false, false, true]),
    cubeEdge_eq e _ (by decide : IsCubeEdge ![false, false, false] ![false, true, false]),
    cubeEdge_eq e _ (by decide : IsCubeEdge ![false, false, false] ![true, false, false]),
    cubeSigns.1, triModel_cubeSigns.1, triModel_cubeSigns.2.1]
  simp only [Limits.zero_comp, one_zsmul, add_zero, zero_add]

/-- The differential out of the state with the circle, followed by a matrix. -/
theorem cubeDiff_comp_apply_circle (e : ∀ s s', Cob3l.of (X s) ⟶ Cob3l.of (X s'))
    (M : cubeSum X ⟶ cubeSum Y) (t : Fin 3 → Bool) :
    (cubeDiff e inferInstance ≫ M) ![false, true, false] t =
      -(e ![false, true, false] ![false, true, true] ≫ M ![false, true, true] t) +
        e ![false, true, false] ![true, true, false] ≫ M ![true, true, false] t := by
  rw [Mat_.comp_apply, sum_states]
  simp only [cubeDiff]
  rw [cubeEdge_eq_zero e _ (by decide : ¬ IsCubeEdge ![false, true, false] ![false, false, false]),
    cubeEdge_eq_zero e _ (by decide : ¬ IsCubeEdge ![false, true, false] ![false, false, true]),
    cubeEdge_eq_zero e _ (by decide : ¬ IsCubeEdge ![false, true, false] ![false, true, false]),
    cubeEdge_eq_zero e _ (by decide : ¬ IsCubeEdge ![false, true, false] ![true, false, false]),
    cubeEdge_eq_zero e _ (by decide : ¬ IsCubeEdge ![false, true, false] ![true, false, true]),
    cubeEdge_eq_zero e _ (by decide : ¬ IsCubeEdge ![false, true, false] ![true, true, true]),
    cubeEdge_eq e _ (by decide : IsCubeEdge ![false, true, false] ![false, true, true]),
    cubeEdge_eq e _ (by decide : IsCubeEdge ![false, true, false] ![true, true, false]),
    cubeSigns.2, triModel_cubeSigns.2.2.2]
  simp only [Limits.zero_comp, one_zsmul, neg_one_zsmul, Preadditive.neg_comp, add_zero, zero_add]

/-- A matrix followed by the differential into the state with the circle. -/
theorem comp_cubeDiff_apply_circle (e : ∀ s s', Cob3l.of (Y s) ⟶ Cob3l.of (Y s'))
    (J : cubeSum X ⟶ cubeSum Y) (s : Fin 3 → Bool) :
    (J ≫ cubeDiff e inferInstance) s ![false, true, false] =
      J s ![false, false, false] ≫ e ![false, false, false] ![false, true, false] := by
  rw [Mat_.comp_apply, sum_states]
  simp only [cubeDiff]
  rw [cubeEdge_eq_zero e _ (by decide : ¬ IsCubeEdge ![false, false, true] ![false, true, false]),
    cubeEdge_eq_zero e _ (by decide : ¬ IsCubeEdge ![false, true, false] ![false, true, false]),
    cubeEdge_eq_zero e _ (by decide : ¬ IsCubeEdge ![false, true, true] ![false, true, false]),
    cubeEdge_eq_zero e _ (by decide : ¬ IsCubeEdge ![true, false, false] ![false, true, false]),
    cubeEdge_eq_zero e _ (by decide : ¬ IsCubeEdge ![true, false, true] ![false, true, false]),
    cubeEdge_eq_zero e _ (by decide : ¬ IsCubeEdge ![true, true, false] ![false, true, false]),
    cubeEdge_eq_zero e _ (by decide : ¬ IsCubeEdge ![true, true, true] ![false, true, false]),
    cubeEdge_eq e _ (by decide : IsCubeEdge ![false, false, false] ![false, true, false]),
    triModel_cubeSigns.1]
  simp only [Limits.comp_zero, one_zsmul, add_zero]

/-- A matrix followed by the differential into the state above the circle. -/
theorem comp_cubeDiff_apply_top (e : ∀ s s', Cob3l.of (Y s) ⟶ Cob3l.of (Y s'))
    (J : cubeSum X ⟶ cubeSum Y) (s : Fin 3 → Bool) :
    (J ≫ cubeDiff e inferInstance) s ![true, true, false] =
      J s ![false, true, false] ≫ e ![false, true, false] ![true, true, false] -
        J s ![true, false, false] ≫ e ![true, false, false] ![true, true, false] := by
  rw [Mat_.comp_apply, sum_states]
  simp only [cubeDiff]
  rw [cubeEdge_eq_zero e _ (by decide : ¬ IsCubeEdge ![false, false, false] ![true, true, false]),
    cubeEdge_eq_zero e _ (by decide : ¬ IsCubeEdge ![false, false, true] ![true, true, false]),
    cubeEdge_eq_zero e _ (by decide : ¬ IsCubeEdge ![false, true, true] ![true, true, false]),
    cubeEdge_eq_zero e _ (by decide : ¬ IsCubeEdge ![true, false, true] ![true, true, false]),
    cubeEdge_eq_zero e _ (by decide : ¬ IsCubeEdge ![true, true, false] ![true, true, false]),
    cubeEdge_eq_zero e _ (by decide : ¬ IsCubeEdge ![true, true, true] ![true, true, false]),
    cubeEdge_eq e _ (by decide : IsCubeEdge ![false, true, false] ![true, true, false]),
    cubeEdge_eq e _ (by decide : IsCubeEdge ![true, false, false] ![true, true, false]),
    triModel_cubeSigns.2.2.1, triModel_cubeSigns.2.2.2]
  simp only [Limits.comp_zero, one_zsmul, neg_one_zsmul, Preadditive.comp_neg, add_zero, zero_add,
    ← sub_eq_add_neg]

/-- The values of an identification of the five retained states of two cubes with a circle at
`010` that exchanges the first two coordinates where the third is `1`, signed at `111`. -/
structure IsFigureIdent (J : cubeSum X ⟶ cubeSum Y) : Prop where
  /-- Every entry is zero or the disks with the sign of the figure. -/
  apply : ∀ s t, J s t =
    if ¬ IsContractedState ![true, true, true] s ∧ t = (if s 2 then ![s 1, s 0, s 2] else s) then
      (if s = ![true, true, true] then -1 else 1 : ℤ) •
        Cob3l.homMk (Cobordism.disks (X s) (Y t))
    else 0

/-- The five identities that make the composites along the arrows cobordisms made of disks. -/
structure IsFigureSide (e : ∀ s s', Cob3l.of (X s) ⟶ Cob3l.of (X s'))
    (e' : ∀ s s', Cob3l.of (Y s) ⟶ Cob3l.of (Y s')) : Prop where
  /-- From the circle to `100`. -/
  circle_left : Cob3l.homMk (Cobordism.disks (X ![false, true, false]) (X ![false, false, false])) ≫
      e ![false, false, false] ![true, false, false] ≫
        Cob3l.homMk (Cobordism.disks (X ![true, false, false]) (Y ![true, false, false])) =
    Cob3l.homMk (Cobordism.disks (X ![false, true, false]) (Y ![true, false, false]))
  /-- From the circle to `001`. -/
  circle_apex : Cob3l.homMk (Cobordism.disks (X ![false, true, false]) (X ![false, false, false])) ≫
      e ![false, false, false] ![false, false, true] ≫
        Cob3l.homMk (Cobordism.disks (X ![false, false, true]) (Y ![false, false, true])) =
    Cob3l.homMk (Cobordism.disks (X ![false, true, false]) (Y ![false, false, true]))
  /-- From the state above the circle to `101`. -/
  top_swap : Cob3l.homMk (Cobordism.disks (X ![true, true, false]) (X ![false, true, false])) ≫
      e ![false, true, false] ![false, true, true] ≫
        Cob3l.homMk (Cobordism.disks (X ![false, true, true]) (Y ![true, false, true])) =
    Cob3l.homMk (Cobordism.disks (X ![true, true, false]) (Y ![true, false, true]))
  /-- From `100` to the circle. -/
  left_circle : Cob3l.homMk (Cobordism.disks (X ![true, false, false]) (Y ![true, false, false])) ≫
      e' ![true, false, false] ![true, true, false] ≫
        Cob3l.homMk (Cobordism.disks (Y ![true, true, false]) (Y ![false, true, false])) =
    Cob3l.homMk (Cobordism.disks (X ![true, false, false]) (Y ![false, true, false]))
  /-- From circle to circle: the monkey saddle. -/
  circle_circle :
    Cob3l.homMk (Cobordism.disks (X ![false, true, false]) (X ![false, false, false])) ≫
      e ![false, false, false] ![true, false, false] ≫
      Cob3l.homMk (Cobordism.disks (X ![true, false, false]) (Y ![true, false, false])) ≫
      e' ![true, false, false] ![true, true, false] ≫
      Cob3l.homMk (Cobordism.disks (Y ![true, true, false]) (Y ![false, true, false])) =
    Cob3l.homMk (Cobordism.disks (X ![false, true, false]) (Y ![false, true, false]))

/-- **The entries of `(1 - h D) ι (1 - D' h')` with the identities of the figure**: each is the
sign of the figure times the cobordism made of disks. -/
theorem reducedHom_apply {e : ∀ s s', Cob3l.of (X s) ⟶ Cob3l.of (X s')}
    {e' : ∀ s s', Cob3l.of (Y s) ⟶ Cob3l.of (Y s')} (H : IsFigureSide e e')
    {J : cubeSum X ⟶ cubeSum Y} (hJ : IsFigureIdent J) (s t : Fin 3 → Bool) :
    reducedHom (cubeDiff e inferInstance)
        (circleHomotopy X inferInstance ![false, false, false] ![false, true, false]
          ![true, true, false])
        (cubeDiff e' inferInstance)
        (circleHomotopy Y inferInstance ![false, false, false] ![false, true, false]
          ![true, true, false])
        J s t =
      triangleFigureSign s t • Cob3l.homMk (Cobordism.disks (X s) (Y t)) := by
  have hcirc : ∀ x, J x ![false, true, false] = 0 := fun x => by
    rw [hJ.apply, if_neg]
    exact (by decide : ∀ x : Fin 3 → Bool, ¬ (¬ IsContractedState ![true, true, true] x ∧
      ![false, true, false] = if x 2 then ![x 1, x 0, x 2] else x)) x
  have hbot : ∀ x, J x ![false, false, false] = 0 := fun x => by
    rw [hJ.apply, if_neg]
    exact (by decide : ∀ x : Fin 3 → Bool, ¬ (¬ IsContractedState ![true, true, true] x ∧
      ![false, false, false] = if x 2 then ![x 1, x 0, x 2] else x)) x
  have hMc : ∀ x, (J ≫ (𝟙 _ - cubeDiff e' inferInstance ≫
      circleHomotopy Y inferInstance ![false, false, false] ![false, true, false]
        ![true, true, false])) x ![false, true, false] =
      J x ![true, false, false] ≫ e' ![true, false, false] ![true, true, false] ≫
        Cob3l.homMk (Cobordism.disks (Y ![true, true, false]) (Y ![false, true, false])) := by
    intro x
    rw [circleHomotopy_eq_capCupMat, comp_sub_capCupMat_apply _ _
      (by decide : (![false, false, false] : Fin 3 → Bool) ≠ ![false, true, false]),
      if_neg (by decide), if_pos rfl, comp_cubeDiff_apply_top, hcirc,
      triModel_cubeSigns.2.2.2]
    simp
  have hMn : ∀ x y, y ≠ ![false, true, false] → (J ≫ (𝟙 _ - cubeDiff e' inferInstance ≫
      circleHomotopy Y inferInstance ![false, false, false] ![false, true, false]
        ![true, true, false])) x y = J x y := by
    intro x y hy
    rw [circleHomotopy_eq_capCupMat, comp_sub_capCupMat_apply _ _
      (by decide : (![false, false, false] : Fin 3 → Bool) ≠ ![false, true, false]),
      if_neg hy, comp_cubeDiff_apply_circle, hbot]
    simp
  have hcc : Cob3l.homMk (Cobordism.disks (X ![false, true, false]) (X ![false, false, false])) ≫
      e ![false, false, false] ![true, false, false] ≫
        Cob3l.homMk (Cobordism.disks (X ![true, false, false]) (Y ![false, true, false])) =
      Cob3l.homMk (Cobordism.disks (X ![false, true, false]) (Y ![false, true, false])) := by
    rw [← H.left_circle, H.circle_circle]
  unfold reducedHom
  rw [circleHomotopy_eq_capCupMat X, sub_capCupMat_comp_apply _ _
    (by decide : (![false, true, false] : Fin 3 → Bool) ≠ ![true, true, false]),
    cubeDiff_comp_apply_bot, cubeDiff_comp_apply_circle]
  revert s t
  rw [forall_cube_three]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [forall_cube_three] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp +decide [hMc, hMn, hJ.apply, triangleFigureSign, triModel_cubeSigns.1,
      triModel_cubeSigns.2.2.2, H.circle_left, H.circle_apex, H.top_swap, H.left_circle, hcc]

/-- Disks, an edge and disks: the composite of three cobordisms between models. -/
theorem disks_edge_disks {T T' : TangleDiagram 6} {V : T.State → Smoothing 6}
    {V' : T'.State → Smoothing 6} (hV : T.IsModel V) (hV' : T'.IsModel V') (a b c : T.State)
    (d : T'.State) {a' b' c' : T.State} {d' : T'.State} (ha : T.overState a = a')
    (hb : T.overState b = b') (hc : T.overState c = c') (hd : T'.overState d = d')
    {C : Cobordism (V b') (V c')} (hC : hV.cob b' c' = C)
    (h1 : (Cobordism.disks (V a') (V b')).compSearch C = Cobordism.disks (V a') (V c'))
    (h2 : (Cobordism.disks (V a') (V c')).compSearch (Cobordism.disks (V c') (V' d')) =
      Cobordism.disks (V a') (V' d')) :
    Cob3l.homMk (Cobordism.disks (T.smoothing a) (T.smoothing b)) ≫ T.cubeEdgeMap b c ≫
        Cob3l.homMk (Cobordism.disks (T.smoothing c) (T'.smoothing d)) =
      Cob3l.homMk (Cobordism.disks (T.smoothing a) (T'.smoothing d)) := by
  subst ha hb hc hd
  rw [← Category.assoc, comp_eq_disks hV hV hV (hV.vertexIso_disks hV a b)
    (g := T.cubeEdgeMap b c) (C' := C) (by rw [hV.vertexIso_naturality, hC]) h1]
  exact comp_eq_disks hV hV hV' (hV.vertexIso_disks hV a c) (hV.vertexIso_disks hV' c d) h2

/-- The identification for the heights `0`, `1`, `2`. -/
theorem isFigureIdent_circleIdent (X Y : (Fin 3 → Bool) → Smoothing 6) :
    IsFigureIdent (circleIdent X Y (triangleEdge (triangle 1).oddOver false)
      (triangleCircle (triangle 1).oddOver) (triangleEdge (triangle 1).oddOver true)
      (triangleIdent (triangle 1).oddOver) (triangleSign (triangle 1).oddOver)) := by
  refine ⟨fun s t => ?_⟩
  unfold circleIdent
  obtain ⟨hc, hb, ht, hid, hsign⟩ := triangle_one_vertices
  rw [hid, hsign, hc, hb, ht]
  exact if_congr (Iff.and ((by decide : ∀ s : Fin 3 → Bool,
    ¬ (s = ![false, false, false] ∨ s = ![false, true, false] ∨ s = ![true, true, false]) ↔
      ¬ IsContractedState ![true, true, true] s) s) Iff.rfl) rfl rfl

/-- The identification read backwards for the heights `0`, `1`, `2`. -/
theorem isFigureIdent_circleIdentInv (X Y : (Fin 3 → Bool) → Smoothing 6) :
    IsFigureIdent (circleIdentInv X Y (triangleEdge (triangle 1).oddOver false)
      (triangleCircle (triangle 1).oddOver) (triangleEdge (triangle 1).oddOver true)
      (triangleIdent (triangle 1).oddOver) (triangleSign (triangle 1).oddOver)) := by
  refine ⟨fun s t => ?_⟩
  unfold circleIdentInv
  obtain ⟨hc, hb, ht, hid, hsign⟩ := triangle_one_vertices
  rw [hid, hsign, hc, hb, ht]
  have e : ∀ s t : Fin 3 → Bool,
      ((¬ (t = ![false, false, false] ∨ t = ![false, true, false] ∨ t = ![true, true, false]) ∧
          s = if t 2 then ![t 1, t 0, t 2] else t) ↔
        ¬ IsContractedState ![true, true, true] s ∧
          t = if s 2 then ![s 1, s 0, s 2] else s) ∧
      (¬ IsContractedState ![true, true, true] s ∧
          (t = if s 2 then ![s 1, s 0, s 2] else s) →
        (if t = ![true, true, true] then -1 else 1 : ℤ) =
          if s = ![true, true, true] then -1 else 1) := by decide
  by_cases h : ¬ IsContractedState ![true, true, true] s ∧
      t = if s 2 then ![s 1, s 0, s 2] else s
  · rw [if_pos h, if_pos ((e s t).1.2 h), (e s t).2 h]
  · rw [if_neg h, if_neg fun h' => h ((e s t).1.1 h')]

set_option maxRecDepth 100000 in
/-- The composites along two arrows of the figure, between the models of the two triangles. -/
theorem model_identities :
    ((Cobordism.disks (triModelL ![false, true, false])
        (triModelL ![false, false, false])).compSearch
          (Cobordism.ofPortLabel (triLabL ![false, false, false] ![false, false, true]).1
            (triLabL ![false, false, false] ![false, false, true]).2.1
            (triLabL ![false, false, false] ![false, false, true]).2.2) =
            Cobordism.disks (triModelL ![false, true, false])
              (triModelL ![false, false, true]) ∧
      (Cobordism.disks (triModelL ![false, true, false])
        (triModelL ![false, false, true])).compSearch
          (Cobordism.disks _ (triModelR ![false, false, true])) =
            Cobordism.disks (triModelL ![false, true, false])
              (triModelR ![false, false, true]) ∧
      (Cobordism.disks (triModelL ![true, true, false])
        (triModelL ![false, true, false])).compSearch
          (Cobordism.ofPortLabel (triLabL ![false, true, false] ![false, true, true]).1
            (triLabL ![false, true, false] ![false, true, true]).2.1
            (triLabL ![false, true, false] ![false, true, true]).2.2) =
            Cobordism.disks (triModelL ![true, true, false])
              (triModelL ![false, true, true]) ∧
      (Cobordism.disks (triModelL ![true, true, false])
        (triModelL ![false, true, true])).compSearch
          (Cobordism.disks _ (triModelR ![true, false, true])) =
            Cobordism.disks (triModelL ![true, true, false])
              (triModelR ![true, false, true])) ∧
    ((Cobordism.disks (triModelR ![false, true, false])
        (triModelR ![false, false, false])).compSearch
          (Cobordism.ofPortLabel (triLabR ![false, false, false] ![false, false, true]).1
            (triLabR ![false, false, false] ![false, false, true]).2.1
            (triLabR ![false, false, false] ![false, false, true]).2.2) =
            Cobordism.disks (triModelR ![false, true, false])
              (triModelR ![false, false, true]) ∧
      (Cobordism.disks (triModelR ![false, true, false])
        (triModelR ![false, false, true])).compSearch
          (Cobordism.disks _ (triModelL ![false, false, true])) =
            Cobordism.disks (triModelR ![false, true, false])
              (triModelL ![false, false, true]) ∧
      (Cobordism.disks (triModelR ![true, true, false])
        (triModelR ![false, true, false])).compSearch
          (Cobordism.ofPortLabel (triLabR ![false, true, false] ![false, true, true]).1
            (triLabR ![false, true, false] ![false, true, true]).2.1
            (triLabR ![false, true, false] ![false, true, true]).2.2) =
            Cobordism.disks (triModelR ![true, true, false])
              (triModelR ![false, true, true]) ∧
      (Cobordism.disks (triModelR ![true, true, false])
        (triModelR ![false, true, true])).compSearch
          (Cobordism.disks _ (triModelL ![true, false, true])) =
            Cobordism.disks (triModelR ![true, true, false])
              (triModelL ![true, false, true])) := by
  decide +kernel

/-- The five identities, for the triangle and the triangle after the move. -/
theorem isFigureSide_triangle :
    IsFigureSide (triangle 1).cubeEdgeMap (triangle' 1).cubeEdgeMap := by
  have hX := triangle_isModel 1
  have hY := triangle'_isModel 1
  obtain ⟨hc, hb, ht, -⟩ := triangle_one_vertices
  have hp : triangleOpposite (triangle 1).oddOver = ![true, false, false] := by
    rw [triangle_one_oddOver.1]; decide
  have hS := isSide_triangle 1
  have hS' := isSide_triangle' 1
  have h1 := hS.cap_saddle
  have h2 := hS.disks_ident
  have h3 := hS'.saddle_cup
  have h4 := hS.ident_disks
  rw [hc, hb, hp] at h1
  rw [hc, hp] at h2
  rw [hc, ht, hp] at h3
  rw [hc, hp] at h4
  refine ⟨?_, ?_, ?_, ?_, triangle_circle_path⟩
  · rw [reassoc_of% h1, h2]
  · exact disks_edge_disks hX hY _ _ _ _ (triangle_one_overState' _) (triangle_one_overState' _)
      (triangle_one_overState' _) (triangle'_one_overState' _) (triModelL_cob_eq _ _ (by decide))
      model_identities.1.1 model_identities.1.2.1
  · exact disks_edge_disks hX hY _ _ _ _ (triangle_one_overState' _) (triangle_one_overState' _)
      (triangle_one_overState' _) (triangle'_one_overState' _) (triModelL_cob_eq _ _ (by decide))
      model_identities.1.2.2.1 model_identities.1.2.2.2
  · rw [h3, h4]

/-- The five identities, for the two triangles exchanged. -/
theorem isFigureSide_triangle' :
    IsFigureSide (triangle' 1).cubeEdgeMap (triangle 1).cubeEdgeMap := by
  have hX := triangle_isModel 1
  have hY := triangle'_isModel 1
  obtain ⟨hc, hb, ht, -⟩ := triangle_one_vertices
  have hp : triangleOpposite (triangle 1).oddOver = ![true, false, false] := by
    rw [triangle_one_oddOver.1]; decide
  have hS := isSide_triangle 1
  have hS' := isSide_triangle' 1
  have h1 := hS'.cap_saddle
  have h2 := hS'.disks_ident
  have h3 := hS.saddle_cup
  have h4 := hS'.ident_disks
  rw [hc, hb, hp] at h1
  rw [hc, hp] at h2
  rw [hc, ht, hp] at h3
  rw [hc, hp] at h4
  refine ⟨?_, ?_, ?_, ?_, triangle'_circle_path⟩
  · rw [reassoc_of% h1, h2]
  · exact disks_edge_disks hY hX _ _ _ _ (triangle'_one_overState' _) (triangle'_one_overState' _)
      (triangle'_one_overState' _) (triangle_one_overState' _) (triModelR_cob_eq _ _ (by decide))
      model_identities.2.1 model_identities.2.2.1
  · exact disks_edge_disks hY hX _ _ _ _ (triangle'_one_overState' _) (triangle'_one_overState' _)
      (triangle'_one_overState' _) (triangle_one_overState' _) (triModelR_cob_eq _ _ (by decide))
      model_identities.2.2.2.1 model_identities.2.2.2.2
  · rw [h3, h4]

/-- A homotopy that squares to zero and kills the identification kills the reduced map. -/
theorem comp_reducedHom_eq_zero {C : Type*} [Category C] [Preadditive C] {A B : C} {D h : A ⟶ A}
    {D' h' : B ⟶ B} {J : A ⟶ B} (hh : h ≫ h = 0) (hJ : h ≫ J = 0) :
    h ≫ reducedHom D h D' h' J = 0 := by
  unfold reducedHom
  rw [← Category.assoc, Preadditive.comp_sub, Category.comp_id, reassoc_of% hh,
    Limits.zero_comp, sub_zero, reassoc_of% hJ, Limits.zero_comp]

/-- A homotopy that squares to zero and that the identification goes to zero with kills the
reduced map from the right. -/
theorem reducedHom_comp_eq_zero {C : Type*} [Category C] [Preadditive C] {A B : C} {D h : A ⟶ A}
    {D' h' : B ⟶ B} {J : A ⟶ B} (hh : h' ≫ h' = 0) (hJ : J ≫ h' = 0) :
    reducedHom D h D' h' J ≫ h' = 0 := by
  unfold reducedHom
  have e : (𝟙 B - D' ≫ h') ≫ h' = h' := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hh, Limits.comp_zero, sub_zero]
  rw [Category.assoc, Category.assoc, e, hJ, Limits.comp_zero]

end TriangleFigureNine

open TriangleFigureNine

/-- **All arrows of the third Reidemeister move** for three strands at the heights `0`, `1`, `2`
(Figure 9 of the source): every entry of the chain map is the cobordism made of disks with the
coefficient `triangleFigureSign`, so it has ten arrows and is zero elsewhere. -/
theorem triangleEntry_one_apply (s t : Fin 3 → Bool) :
    triangleEntry 1 s t = triangleFigureSign s t •
      Cob3l.homMk (Cobordism.disks ((triangle 1).smoothing s) ((triangle' 1).smoothing t)) := by
  have hJ := isFigureIdent_circleIdent (triangle 1).smoothing (triangle' 1).smoothing
  obtain ⟨hc, hb, ht, -⟩ := triangle_one_vertices
  rw [triangleEntry_eq]
  rw [hc, hb, ht] at hJ ⊢
  exact reducedHom_apply isFigureSide_triangle hJ s t

/-- **All arrows of the third Reidemeister move backwards** for three strands at the heights
`0`, `1`, `2`: the same ten arrows with the same signs. -/
theorem triangleEntryInv_one_apply (s t : Fin 3 → Bool) :
    triangleEntryInv 1 s t = triangleFigureSign s t •
      Cob3l.homMk (Cobordism.disks ((triangle' 1).smoothing s) ((triangle 1).smoothing t)) := by
  have hJ := isFigureIdent_circleIdentInv (triangle 1).smoothing (triangle' 1).smoothing
  obtain ⟨hc, hb, ht, -⟩ := triangle_one_vertices
  unfold triangleEntryInv
  rw [hc, hb, ht] at hJ ⊢
  exact reducedHom_apply isFigureSide_triangle' hJ s t

/-- **The side conditions of the retracts** that Lemma 4.5 of the source asks for, at every order
of the heights: the homotopies of the circles on the two sides square to zero, and the chain map
of the third move is killed by the one before it and by the other one after it. -/
theorem triangleEntry_sideConditions (h : Equiv.Perm (Fin 3)) :
    let o : Fin 3 → Bool := (triangle h).oddOver
    let k : cubeSum (triangle h).smoothing ⟶ cubeSum (triangle h).smoothing :=
      contraction o (triangle h).smoothing
    let k' : cubeSum (triangle' h).smoothing ⟶ cubeSum (triangle' h).smoothing :=
      contraction o (triangle' h).smoothing
    let F : cubeSum (triangle h).smoothing ⟶ cubeSum (triangle' h).smoothing := triangleEntry h
    k ≫ k = 0 ∧ k' ≫ k' = 0 ∧ k ≫ F = 0 ∧ F ≫ k' = 0 := by
  intro o k k' F
  have hX := isSide_triangle h
  have hY := isSide_triangle' h
  have hk := contraction_comp_contraction hX
  have hk' := contraction_comp_contraction hY
  have h1 := contraction_comp_identification (X := (triangle h).smoothing)
    (Y := (triangle' h).smoothing) (oddOver_cases h)
  have h2 := identification_comp_contraction (X := (triangle h).smoothing)
    (Y := (triangle' h).smoothing) (oddOver_cases h)
  have hF : F = _ := triangleEntry_eq h
  rw [hF]
  exact ⟨hk, hk', comp_reducedHom_eq_zero hk h1, reducedHom_comp_eq_zero hk' h2⟩

end BarNatan
