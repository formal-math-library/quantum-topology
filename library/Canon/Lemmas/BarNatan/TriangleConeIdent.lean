/-
The cones of the third Reidemeister move, in terms of the states of the triangles.
-/
import Canon.BarNatan.ReidemeisterEntry
import Canon.Lemmas.BarNatan.Curtains
import Canon.Lemmas.BarNatan.SmoothingShape

/-!
# The cones of the third Reidemeister move in states

The chain map `BarNatan.triangleEntry` is described by pictures: the circle of the layer with
the bigon, and the arcs of the smoothings that are left.  Here these pictures are read off the
models of the smoothings: the circle is in the state `triangleCircle`, the contracted states are
it and the two `triangleEdge`s, and the isotopic pairs are `a` and `triangleIdent a`.

## Main results

* `BarNatan.layerHomotopy_triangle`, `BarNatan.layerHomotopy_triangle'`: the homotopies are
  `circleHomotopy` at these three states.
* `BarNatan.coneIdent_triangle`: the identification is `circleIdent` along `triangleIdent`.
* `BarNatan.triangleEntry_eq`: the chain map written in states.
-/

open CategoryTheory

namespace BarNatan

open TangleDiagram

variable {X X' Y Y' : (Fin 3 → Bool) → Smoothing 6}

/-- The edges at the circles depend only on the arcs and the numbers of loops. -/
theorem isCircleEdge_congr
    (hX : ∀ s, (X s).pair = (X' s).pair ∧ Fintype.card (X s).Loop = Fintype.card (X' s).Loop)
    (c : Fin 3) (s t : Fin 3 → Bool) : IsCircleEdge X c s t ↔ IsCircleEdge X' c s t := by
  simp only [IsCircleEdge, fun s => (hX s).1, fun s => (hX s).2]

/-- The vertices of the cone depend only on the arcs and the numbers of loops. -/
theorem isConeVertex_congr
    (hX : ∀ s, (X s).pair = (X' s).pair ∧ Fintype.card (X s).Loop = Fintype.card (X' s).Loop)
    (c : Fin 3) (a : Fin 3 → Bool) : IsConeVertex X c a ↔ IsConeVertex X' c a := by
  simp only [IsConeVertex, isCircleEdge_congr hX]

/-- The sign of the figure depends only on the arcs and the numbers of loops. -/
theorem figureNineSign_congr
    (hX : ∀ s, (X s).pair = (X' s).pair ∧ Fintype.card (X s).Loop = Fintype.card (X' s).Loop)
    (c : Fin 3) (a : Fin 3 → Bool) : figureNineSign X c a = figureNineSign X' c a :=
  if_congr (forall_congr' fun b => imp_congr (isConeVertex_congr hX c b) Iff.rfl) rfl rfl

/-- The crossing that the cone is cut at is the apex crossing. -/
theorem triangleCut_eq (h : Equiv.Perm (Fin 3)) :
    triangleCut h = triangleApex (triangle h).oddOver := by
  revert h
  decide +kernel

/-- The models, with the odd strands over at the crossings `c` with `o c = true`, have the edges
at the circle, the vertices left in the cone and their isotopic pairs and signs as written in
states. -/
def ConeTable (o : Fin 3 → Bool) : Prop :=
  let X := (triCubeL o).X
  let Y := (triCubeR o).X
  let c := triangleApex o
  let b := triangleEdge o false
  let m := triangleCircle o
  let t := triangleEdge o true
  (∀ s u, IsCircleEdge X c u s ↔ (s = m ∧ u = b) ∨ (s = t ∧ u = m)) ∧
    (∀ s u, IsCircleEdge Y c u s ↔ (s = m ∧ u = b) ∨ (s = t ∧ u = m)) ∧
    ∀ a u, (IsConeVertex X c a ∧ IsConeVertex Y c u ∧ Fintype.card (X a).Loop = 0 ∧
        Fintype.card (Y u).Loop = 0 ∧ (Y u).pair = (X a).pair ↔
        ¬ (a = b ∨ a = m ∨ a = t) ∧ u = triangleIdent o a) ∧
      (¬ (a = b ∨ a = m ∨ a = t) → u = triangleIdent o a →
        coneSign c a * coneSign c u * figureNineSign X c a = triangleSign o a)

set_option synthInstance.maxSize 4096 in
instance (o : Fin 3 → Bool) : Decidable (ConeTable o) := by
  unfold ConeTable
  dsimp only
  infer_instance

set_option maxRecDepth 100000 in
/-- The table holds whenever one strand is over or under both others. -/
theorem coneTable : ∀ o : Fin 3 → Bool, o 0 = o 1 ∨ o 1 = o 2 → ConeTable o := by
  decide +kernel

/-- The over strands of three strands at three heights. -/
theorem triangle_oddOver_valid (h : Equiv.Perm (Fin 3)) :
    (triangle h).oddOver (0 : Fin 3) = (triangle h).oddOver (1 : Fin 3) ∨
      (triangle h).oddOver (1 : Fin 3) = (triangle h).oddOver (2 : Fin 3) := by
  revert h
  decide +kernel

/-- The homotopy of a layer, from the table of the edges at the circle. -/
theorem layerHomotopy_eq
    (hX : ∀ s, (X s).pair = (X' s).pair ∧ Fintype.card (X s).Loop = Fintype.card (X' s).Loop)
    (c : Fin 3) {b m t : Fin 3 → Bool}
    (hT : ∀ s u, IsCircleEdge X' c u s ↔ (s = m ∧ u = b) ∨ (s = t ∧ u = m)) :
    layerHomotopy X c = circleHomotopy X inferInstance b m t := by
  refine funext fun s => funext fun u => ?_
  have e := (isCircleEdge_congr hX c u s).trans (hT s u)
  unfold layerHomotopy circleHomotopy
  by_cases hk : (s = m ∧ u = b) ∨ (s = t ∧ u = m)
  · rw [if_pos (e.2 hk), if_pos hk]
  · rw [if_neg fun k => hk (e.1 k), if_neg hk]

/-- The identification of two cones, from the table of their vertices, isotopic pairs and
signs. -/
theorem coneIdent_eq
    (hX : ∀ s, (X s).pair = (X' s).pair ∧ Fintype.card (X s).Loop = Fintype.card (X' s).Loop)
    (hY : ∀ s, (Y s).pair = (Y' s).pair ∧ Fintype.card (Y s).Loop = Fintype.card (Y' s).Loop)
    (c : Fin 3) {b m t : Fin 3 → Bool} {τ : (Fin 3 → Bool) → Fin 3 → Bool}
    {ε : (Fin 3 → Bool) → ℤ}
    (hT : ∀ a u, (IsConeVertex X' c a ∧ IsConeVertex Y' c u ∧ Fintype.card (X' a).Loop = 0 ∧
        Fintype.card (Y' u).Loop = 0 ∧ (Y' u).pair = (X' a).pair ↔
        ¬ (a = b ∨ a = m ∨ a = t) ∧ u = τ a) ∧
      (¬ (a = b ∨ a = m ∨ a = t) → u = τ a →
        coneSign c a * coneSign c u * figureNineSign X' c a = ε a)) :
    coneIdent X Y c = circleIdent X Y b m t τ ε := by
  refine funext fun a => funext fun u => ?_
  obtain ⟨h1, h2⟩ := hT a u
  rw [← (hX a).1, ← (hY u).1, ← (hX a).2, ← (hY u).2, ← isConeVertex_congr hX,
    ← isConeVertex_congr hY] at h1
  unfold coneIdent circleIdent
  by_cases hk : ¬ (a = b ∨ a = m ∨ a = t) ∧ u = τ a
  · rw [dif_pos (h1.2 hk), if_pos hk, figureNineSign_congr hX, h2 hk.1 hk.2, curtains_eq_disks]
  · rw [dif_neg fun k => hk (h1.1 k), if_neg hk]

variable (h : Equiv.Perm (Fin 3))

/-- **The homotopy of the bigon's layer in states**, on the first triangle. -/
theorem layerHomotopy_triangle :
    layerHomotopy (triangle h).smoothing (triangleCut h) =
      circleHomotopy (triangle h).smoothing inferInstance
        (triangleEdge (triangle h).oddOver false) (triangleCircle (triangle h).oddOver)
        (triangleEdge (triangle h).oddOver true) := by
  rw [triangleCut_eq]
  exact layerHomotopy_eq (X' := (triCubeL (triangle h).oddOver).X)
    (triangle_isModel h).smoothing_shape _
    (coneTable _ (triangle_oddOver_valid h)).1

/-- **The homotopy of the bigon's layer in states**, on the second triangle. -/
theorem layerHomotopy_triangle' :
    layerHomotopy (triangle' h).smoothing (triangleCut h) =
      circleHomotopy (triangle' h).smoothing inferInstance
        (triangleEdge (triangle h).oddOver false) (triangleCircle (triangle h).oddOver)
        (triangleEdge (triangle h).oddOver true) := by
  rw [triangleCut_eq]
  exact layerHomotopy_eq (X' := (triCubeR (triangle h).oddOver).X)
    (triangle'_isModel h).smoothing_shape _
    (coneTable _ (triangle_oddOver_valid h)).2.1

/-- **The identification of the cones in states**: `a` goes to `triangleIdent a` with the sign
`triangleSign a`. -/
theorem coneIdent_triangle :
    coneIdent (triangle h).smoothing (triangle' h).smoothing (triangleCut h) =
      circleIdent (triangle h).smoothing (triangle' h).smoothing
        (triangleEdge (triangle h).oddOver false) (triangleCircle (triangle h).oddOver)
        (triangleEdge (triangle h).oddOver true) (triangleIdent (triangle h).oddOver)
        (triangleSign (triangle h).oddOver) := by
  rw [triangleCut_eq]
  exact coneIdent_eq (X' := (triCubeL (triangle h).oddOver).X)
    (Y' := (triCubeR (triangle h).oddOver).X) (triangle_isModel h).smoothing_shape
    (triangle'_isModel h).smoothing_shape _ (coneTable _ (triangle_oddOver_valid h)).2.2

/-- Into a smoothing of the cone the morphism of Figure 8 is `1 - h D`: inside a layer `h D` is
`h d₀`, and between the layers it is `h Ψ`. -/
theorem coneRetract_apply (X : (Fin 3 → Bool) → Smoothing 6) (c : Fin 3)
    (D : cubeSum X ⟶ cubeSum X) (a : Fin 3 → Bool) {b : Fin 3 → Bool}
    (hb : IsConeVertex X c b) :
    coneRetract X c D a b = (𝟙 (cubeSum X) - layerHomotopy X c ≫ D) a b := by
  unfold coneRetract
  rw [if_pos hb]
  have key : ∀ M : cubeSum X ⟶ cubeSum X, (∀ u, u c = a c → M u b = D u b) →
      (layerHomotopy X c ≫ M) a b = (layerHomotopy X c ≫ D) a b := fun M hM => by
    rw [Mat_.comp_apply, Mat_.comp_apply]
    refine Finset.sum_congr rfl fun (u : Fin 3 → Bool) _ => ?_
    by_cases he : IsCircleEdge X c u a
    · rw [hM u he.2.1]
    · rw [show layerHomotopy X c a u = 0 from if_neg he, Limits.zero_comp, Limits.zero_comp]
  unfold layerRetraction
  by_cases hab : a c = b c
  · rw [if_pos hab, Mat_.sub_apply', Mat_.sub_apply',
      key _ fun u hu => if_pos (hu.trans hab)]
  · rw [if_neg hab, Mat_.sub_apply', key _ fun u hu => if_neg fun k => hab (hu.symm.trans k),
      Mat_.id_apply_of_ne (cubeSum X) a b fun (e : a = b) => hab (congrFun e c), zero_sub]

/-- Out of a smoothing of the cone the morphism of Figure 8 is `1 - D h`. -/
theorem coneInclusion_apply (X : (Fin 3 → Bool) → Smoothing 6) (c : Fin 3)
    (D : cubeSum X ⟶ cubeSum X) {a : Fin 3 → Bool} (ha : IsConeVertex X c a)
    (b : Fin 3 → Bool) :
    coneInclusion X c D a b = (𝟙 (cubeSum X) - D ≫ layerHomotopy X c) a b := by
  unfold coneInclusion
  rw [if_pos ha]
  have key : ∀ M : cubeSum X ⟶ cubeSum X, (∀ u, u c = b c → M a u = D a u) →
      (M ≫ layerHomotopy X c) a b = (D ≫ layerHomotopy X c) a b := fun M hM => by
    rw [Mat_.comp_apply, Mat_.comp_apply]
    refine Finset.sum_congr rfl fun (u : Fin 3 → Bool) _ => ?_
    by_cases he : IsCircleEdge X c b u
    · rw [hM u he.2.1.symm]
    · rw [show layerHomotopy X c u b = 0 from if_neg he, Limits.comp_zero, Limits.comp_zero]
  unfold layerInclusion
  by_cases hab : a c = b c
  · rw [if_pos hab, Mat_.sub_apply', Mat_.sub_apply',
      key _ fun u hu => if_pos (hab.trans hu.symm)]
  · rw [if_neg hab, Mat_.sub_apply', key _ fun u hu => if_neg fun k => hab (k.trans hu),
      Mat_.id_apply_of_ne (cubeSum X) a b fun (e : a = b) => hab (congrFun e c), zero_sub]

/-- The morphism of Figure 8 into the smaller cone, followed by the identification of the
cones, is `(1 - h D) ι`: the identification vanishes outside the cone. -/
theorem coneRetract_comp_coneIdent (X Y : (Fin 3 → Bool) → Smoothing 6) (c : Fin 3)
    (D : cubeSum X ⟶ cubeSum X) :
    coneRetract X c D ≫ coneIdent X Y c =
      (𝟙 (cubeSum X) - layerHomotopy X c ≫ D) ≫ coneIdent X Y c := by
  refine funext fun a => funext fun v => ?_
  refine (Mat_.comp_apply _ _ a v).trans (Eq.trans ?_ (Mat_.comp_apply _ _ a v).symm)
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : IsConeVertex X c u
  · exact congrArg (· ≫ coneIdent X Y c u v) (coneRetract_apply X c D a hu)
  · rw [show coneIdent X Y c u v = 0 from dif_neg fun k => hu k.1]
    exact Limits.comp_zero.trans Limits.comp_zero.symm

/-- The identification of the cones followed by the morphism of Figure 8 out of the smaller
cone is `ι (1 - D h)`. -/
theorem coneIdent_comp_coneInclusion (X Y : (Fin 3 → Bool) → Smoothing 6) (c : Fin 3)
    (D : cubeSum Y ⟶ cubeSum Y) :
    coneIdent X Y c ≫ coneInclusion Y c D =
      coneIdent X Y c ≫ (𝟙 (cubeSum Y) - D ≫ layerHomotopy Y c) := by
  refine funext fun a => funext fun v => ?_
  refine (Mat_.comp_apply _ _ a v).trans (Eq.trans ?_ (Mat_.comp_apply _ _ a v).symm)
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : IsConeVertex Y c u
  · exact congrArg (coneIdent X Y c a u ≫ ·) (coneInclusion_apply Y c D hu v)
  · rw [show coneIdent X Y c a u = 0 from dif_neg fun k => hu k.2.1]
    exact Limits.zero_comp.trans Limits.zero_comp.symm

/-- The chain map of the third Reidemeister move is `(1 - h D) ι (1 - D' h')`. -/
theorem triangleEntry_eq_reducedHom :
    triangleEntry h = fun s t => reducedHom (cubeDiff (triangle h).cubeEdgeMap inferInstance)
      (layerHomotopy (triangle h).smoothing (triangleCut h))
      (cubeDiff (triangle' h).cubeEdgeMap inferInstance)
      (layerHomotopy (triangle' h).smoothing (triangleCut h))
      (coneIdent (triangle h).smoothing (triangle' h).smoothing (triangleCut h)) s t :=
  funext fun s => funext fun t => congrFun (congrFun
    ((congrArg (coneRetract _ _ _ ≫ ·) (coneIdent_comp_coneInclusion _ _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (coneRetract_comp_coneIdent _ _ _ _)).trans (Category.assoc _ _ _)))) s) t

/-- **The chain map of the third Reidemeister move in states**:
`(1 - h d) ι (1 - d' h')` for the homotopies at the three contracted states and the
identification along `triangleIdent` with the signs `triangleSign`. -/
theorem triangleEntry_eq :
    triangleEntry h = fun s t => reducedHom (cubeDiff (triangle h).cubeEdgeMap inferInstance)
      (circleHomotopy (triangle h).smoothing inferInstance
        (triangleEdge (triangle h).oddOver false) (triangleCircle (triangle h).oddOver)
        (triangleEdge (triangle h).oddOver true))
      (cubeDiff (triangle' h).cubeEdgeMap inferInstance)
      (circleHomotopy (triangle' h).smoothing inferInstance
        (triangleEdge (triangle h).oddOver false) (triangleCircle (triangle h).oddOver)
        (triangleEdge (triangle h).oddOver true))
      (circleIdent (triangle h).smoothing (triangle' h).smoothing
        (triangleEdge (triangle h).oddOver false) (triangleCircle (triangle h).oddOver)
        (triangleEdge (triangle h).oddOver true) (triangleIdent (triangle h).oddOver)
        (triangleSign (triangle h).oddOver)) s t := by
  rw [triangleEntry_eq_reducedHom]
  refine funext fun s => funext fun t => congrFun (congrFun ?_ s) t
  exact (congrArg (fun k => reducedHom (cubeDiff (triangle h).cubeEdgeMap inferInstance) k
      (cubeDiff (triangle' h).cubeEdgeMap inferInstance)
      (layerHomotopy (triangle' h).smoothing (triangleCut h))
      (coneIdent (triangle h).smoothing (triangle' h).smoothing (triangleCut h)))
      (layerHomotopy_triangle h)).trans
    (congrArg₂ (reducedHom _ _ _) (layerHomotopy_triangle' h) (coneIdent_triangle h))

end BarNatan
