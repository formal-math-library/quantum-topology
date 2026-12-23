import Canon.DefectTQFT.TrivialRT.PointStates
import Canon.Lemmas.FurtherTheory.DefectMap.Relabel

/-!
# The defect data of the trivial Reshetikhin–Turaev theory

The trivial Reshetikhin–Turaev defect theory is the one of the modular category of vector spaces.
Its Euler-completed defect data label regions by weights, surfaces by Δ-separable symmetric
Frobenius algebras with an insertion and lines by cyclic multimodules.  The completion by points
adds the states on spheres as labels of points.

## Main definitions

* `DefectTQFT.trivialRTData k`: the defect data with both completions.
-/

universe u

noncomputable section

namespace DefectTQFT

variable {k : Type u} [Field k] {P : Type (u + 1)}

open StratifiedComplex FurtherTheory

/-- The labels of the theory without points, as labels with points `P`. -/
def pointedLabel : ∀ i, trivialRTLabels k PEmpty.{u + 2} i → trivialRTLabels k P i
  | 0, x => x.elim
  | 1, x => x
  | 2, x => x
  | 3, x => x

/-- The class of a decorated sphere without points, as one for the labels with points `P`. -/
def pointedClass {c : ℕ} :
    Class (trivialRTLabels k PEmpty.{u + 2}) c → Class (trivialRTLabels k P) c :=
  Quot.map (StratifiedComplex.mapLabel pointedLabel) fun _ _ h => h.mapLabel pointedLabel

/-- Reversing the orientations commutes with the change of labels. -/
theorem pointedClass_reverse {c : ℕ} (K : Class (trivialRTLabels k PEmpty.{u + 2}) c) :
    pointedClass (P := P) K.reverse = (pointedClass K).reverse := by
  induction K using Quot.ind with
  | _ K => exact congrArg Class.mk (mapLabel_reverse _ K)

/-- A decorated sphere without points is one for the labels with points, if the spheres around lines
and surfaces are the same. -/
theorem _root_.Supplements.exists_isDefectSphere_pointedClass
    {f : ∀ i : Fin 3, trivialRTLabels k P i.castSucc → ℤˣ → Class (trivialRTLabels k P) (i + 1)}
    (h₁ : ∀ x ε, f 1 x ε = pointedClass ((eulerRTData k).adjacency 1 x ε))
    (h₂ : ∀ x ε, f 2 x ε = pointedClass ((eulerRTData k).adjacency 2 x ε)) {i : Fin 3}
    {K : Class (eulerRTData k).Label (i + 1)}
    (h : ∃ S, .mk S = K ∧ IsDefectSphere (eulerRTData k).adjacency (i := i) S) :
    ∃ S, .mk S = pointedClass K ∧ IsDefectSphere f (i := i) S := by
  obtain ⟨S, rfl, h⟩ := h
  refine ⟨_, rfl, h.mapLabel pointedLabel fun i x ε S hS => (congrArg pointedClass hS).trans ?_⟩
  match i, x with
  | 0, x => exact x.elim
  | 1, x => exact (h₁ x ε).symm
  | 2, x => exact (h₂ x ε).symm

variable (k)

/-- The labels of points: a label has a state for either sign of a point, and the sphere around a
negative point is the reversed one. -/
abbrev SignedPointDefect : Type (u + 1) :=
  {x : ℤˣ → PointDefect k // (x (-1)).sphere = (x 1).sphere.reverse}

/-- The defect data of the trivial Reshetikhin–Turaev defect theory over `k`, with Euler weights and
points labelled by invariant states. The labels of points that have no state at negative points are
those that the source adds to the data without points
(`DefectTQFT.exists_withPoints_trivialRTData`), and for fixed weights the labels and spheres are
those of the theory itself (`DefectTQFT.exists_defectMap_trivialRTData`).

Convention: both completions of p.12 are made, as the orbifold datum of p.69 needs: weights on regions and surfaces, and labels of points.  A label has a second state, for negative points, to which the source gives no value (`α` and `ᾱ`, p.14); those where it is zero are the source's labels `D₀•` (proved).  In full: `D^C` of crs-orbifolds-reshetikhin-turaev p.12 for `C = vect` with both completions of the remark there, which the orbifold datum of its p.69 needs: weights on regions and surfaces, and labels of points.  Without points and with weights one the labels and spheres are those of `D^C` (proved).  In other words it is `D•` for `D = eulerRTData k`.  Beside the state on the sphere around a positive point, as in `D₀•`, a label has one on the reversed sphere for negative points, to which the source gives no value (`α` and `ᾱ`, crs-orbifolds-reshetikhin-turaev p.14); the labels whose second state is zero form `D₀•` (proved).  The Euler completion is truncated, with weights on regions and surfaces and none on lines, and the only label `C` of a region is left out beside its weight.  For every choice of weights the labels with these weights are the plain data (proved).

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.26
See more: crs-orbifolds-reshetikhin-turaev p.12
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.37 -/
def trivialRTData : DefectData.{u + 1} 3 where
  Label
    | 0 => SignedPointDefect k
    | 1 => (eulerRTData k).Label 1
    | 2 => (eulerRTData k).Label 2
    | 3 => (eulerRTData k).Label 3
  adjacency
    | 0, x, ε => pointedClass (x.1 ε).sphere
    | 1, x, ε => pointedClass ((eulerRTData k).adjacency 1 x ε)
    | 2, x, ε => pointedClass ((eulerRTData k).adjacency 2 x ε)
  adjacency_neg i x := by
    have h {c : ℕ} {K K' : Class (eulerRTData k).Label c} (h : K = K'.reverse) :
        pointedClass (P := SignedPointDefect k) K = (pointedClass K').reverse :=
      h ▸ pointedClass_reverse K'
    match i, x with
    | 0, x => exact h x.2
    | 1, x => exact h ((eulerRTData k).adjacency_neg 1 x)
    | 2, x => exact h ((eulerRTData k).adjacency_neg 2 x)
  exists_isDefectSphere i x ε :=
    match i, x with
    | 0, x => Supplements.exists_isDefectSphere_pointedClass (fun _ _ => rfl) (fun _ _ => rfl)
        (x.1 ε).exists_isDefectSphere
    | 1, x => Supplements.exists_isDefectSphere_pointedClass (fun _ _ => rfl) (fun _ _ => rfl)
        ((eulerRTData k).exists_isDefectSphere 1 x ε)
    | 2, x => Supplements.exists_isDefectSphere_pointedClass (fun _ _ => rfl) (fun _ _ => rfl)
        ((eulerRTData k).exists_isDefectSphere 2 x ε)

/-- The spheres around surfaces and lines are those of the data without points. -/
theorem pointedClass_adjacency (i : Fin 3) (y : (eulerRTData k).Label i.castSucc) (ε : ℤˣ) :
    pointedClass ((eulerRTData k).adjacency i y ε) =
      (trivialRTData k).adjacency i (pointedLabel _ y) ε :=
  match i, y with
  | 0, y => y.elim
  | 1, _ => rfl
  | 2, _ => rfl

end DefectTQFT
