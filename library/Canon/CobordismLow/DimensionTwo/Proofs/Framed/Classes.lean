import Canon.CobordismLow.Structured.Proofs.Stage.Piece
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Framed functions on framed surfaces, as classes of bordisms

In a bordism of dimension two the last time is a function on the member, and a framing gives
coordinates of the tangent planes, with unit vectors `x` and `v`. A label is a covector in these
coordinates, with no condition. A class of labelled bordisms is cut out by a condition on the data
at the critical points of the last time: the Hessian and the cubic term in a chart adapted to the
frame, the differential of the first time and the label. With `a` the value of the Hessian on `v`
and `u` the vector whose coordinates are `a` and minus the mixed term, which is orthogonal to `v`
for the Hessian, a label orients the negative line of a saddle by its value on `v` when `a ≤ 0` and
on `u` when `0 < a`, frames a maximum by both values, and at a birth agrees with the cubic term
along the kernel.

## Main definitions

* `CobordismLow.DimensionTwo.Framed.labelType`: frames with labels; `forgetLabels`, `zeroLabels`.
* `CobordismLow.DimensionTwo.Framed.CriticalData`, `IsFrameChart`, `criticalData`.
* `CobordismLow.DimensionTwo.Framed.CriticalData.IsMinimum`, `IsSaddle`, `IsMaximum`,
  `IsBirthZeroOne`, `IsBirthOneTwo`: the allowed critical points.
* `CobordismLow.DimensionTwo.Framed.criticalSub Q`: the labelled bordisms all of whose critical
  points have data in `Q`; `framedSub`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord fieldBordMap value)
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

/-- Frames of the plane with a label: the values of a covector on the two vectors of the frame. -/
def labelType : FieldType 2 where
  Value := (Fin 2 → Ambient 2) × (ℝ × ℝ)
  IsAdmissible W v := (frameType 2 2).IsAdmissible W v.1
  map L v := ((frameType 2 2).map L v.1, v.2)
  map_id _ := rfl
  map_congr hv h := Prod.ext ((frameType 2 2).map_congr hv h) rfl
  isAdmissible_map hv hL := (frameType 2 2).isAdmissible_map hv hL
  continuous_map hL hv := ((frameType 2 2).continuous_map hL hv.fst).prodMk hv.snd

/-- Forgetting the labels. -/
def forgetLabels : fieldBord labelType ⟶ fieldBord (frameType 2 2) :=
  fieldBordMap (D := labelType) (E := frameType 2 2) ⟨Prod.fst, continuous_fst⟩ fun _ _ h ↦ h

/-- The labels zero. -/
def zeroLabels : fieldBord (frameType 2 2) ⟶ fieldBord labelType :=
  fieldBordMap (D := frameType 2 2) (E := labelType)
    ⟨fun v ↦ (v, 0), continuous_id.prodMk continuous_const⟩ fun _ _ h ↦ h

/-- Labelling by zero and forgetting gives back the bordism. -/
theorem zeroLabels_forgetLabels : zeroLabels ≫ forgetLabels = 𝟙 (fieldBord (frameType 2 2)) :=
  rfl

/-- What a condition at a critical point may see: the Hessian and the cubic term of the last time
and the differential of the first time, in the coordinates of the frame, and the label. -/
structure CriticalData where
  /-- The Hessian of the last time. -/
  hessian : ℝ × ℝ → ℝ × ℝ → ℝ
  /-- The third derivative of the last time along a vector. -/
  cubic : ℝ × ℝ → ℝ
  /-- The differential of the first time. -/
  slope : ℝ × ℝ → ℝ
  /-- The values of the label on the frame. -/
  label : ℝ × ℝ

namespace CriticalData

variable (J : CriticalData)

/-- The Hessian on the second vector of the frame. -/
def hessVV : ℝ := J.hessian (0, 1) (0, 1)

/-- The Hessian on the two vectors of the frame. -/
def hessXV : ℝ := J.hessian (1, 0) (0, 1)

/-- The Hessian on the first vector of the frame. -/
def hessXX : ℝ := J.hessian (1, 0) (1, 0)

/-- The determinant of the Hessian. -/
def det : ℝ := J.hessVV * J.hessXX - J.hessXV ^ 2

/-- The vector orthogonal to the second vector of the frame for the Hessian. -/
def normalVector : ℝ × ℝ := (J.hessVV, -J.hessXV)

/-- The value of the label on `normalVector`. -/
def normalLabel : ℝ := J.hessVV * J.label.1 - J.hessXV * J.label.2

/-- A nondegenerate minimum. -/
def IsMinimum : Prop := 0 < J.hessVV ∧ 0 < J.det

/-- A nondegenerate saddle with an oriented negative line. -/
def IsSaddle : Prop :=
  J.det < 0 ∧ ((J.hessVV ≤ 0 ∧ J.label.2 ≠ 0) ∨ (0 < J.hessVV ∧ J.normalLabel ≠ 0))

/-- A nondegenerate maximum, framed by both values of the label. -/
def IsMaximum : Prop := J.hessVV < 0 ∧ 0 < J.det ∧ J.label.2 ≠ 0 ∧ J.normalLabel ≠ 0

/-- A birth of indices zero and one, whose oriented kernel is the positive direction of the cubic
term. -/
def IsBirthZeroOne : Prop :=
  J.det = 0 ∧ ((0 < J.hessVV ∧ 0 < J.normalLabel * J.cubic J.normalVector) ∨
    (J.hessVV = 0 ∧ 0 < J.hessXX ∧ 0 < J.label.2 * J.cubic (0, 1)))

/-- A birth of indices one and two: the negative line is oriented, and the kernel is oriented by
the label as by the cubic term. -/
def IsBirthOneTwo : Prop :=
  J.det = 0 ∧ J.hessVV < 0 ∧ J.label.2 ≠ 0 ∧ 0 < J.normalLabel * J.cubic J.normalVector

/-- The critical points of a framed function. -/
def IsFramed : Prop :=
  J.IsMinimum ∨ J.IsSaddle ∨ J.IsMaximum ∨ J.IsBirthZeroOne ∨ J.IsBirthOneTwo

end CriticalData

/-- A chart of a member at a point, with differential the frame. -/
structure IsFrameChart (S : Set (Ambient 2)) (x : Ambient 2) (v : Fin 2 → Ambient 2)
    (c : ℝ × ℝ → Ambient 2) : Prop where
  /-- The centre. -/
  apply_zero : c 0 = x
  /-- The image lies in the member. -/
  eventually_mem : ∀ᶠ ξ in 𝓝 (0 : ℝ × ℝ), c ξ ∈ S
  /-- The first coordinates are smooth. -/
  contDiffAt_fst : ∀ j, ContDiffAt ℝ ∞ (fun ξ ↦ (c ξ).1 j) 0
  /-- The times are smooth. -/
  contDiffAt_snd : ContDiffAt ℝ ∞ (fun ξ ↦ (c ξ).2) 0
  /-- The differential of the first coordinates is the frame. -/
  fderiv_fst : ∀ j w, fderiv ℝ (fun ξ ↦ (c ξ).1 j) 0 w = w.1 * (v 0).1 j + w.2 * (v 1).1 j
  /-- The differential of the times is the frame. -/
  fderiv_snd : ∀ w, fderiv ℝ (fun ξ ↦ (c ξ).2) 0 w = w.1 • (v 0).2 + w.2 • (v 1).2

/-- The data of a chart and a label. -/
def criticalData (c : ℝ × ℝ → Ambient 2) (a : ℝ × ℝ) : CriticalData where
  hessian v w := fderiv ℝ (fun ξ ↦ fderiv ℝ (fun η ↦ (c η).2 1) ξ w) 0 v
  cubic v := iteratedDeriv 3 (fun r : ℝ ↦ (c (r • v)).2 1) 0
  slope v := fderiv ℝ (fun ξ ↦ (c ξ).2 0) 0 v
  label := a

variable {m m' : ℕ} {k k' : Fin 2 → ℕ} {a b : SimplexCategory}

/-- All critical points of the last time on the members of a family have data in `Q`. -/
def HasCriticalPointsIn (Q : CriticalData → Prop)
    (σ : StructuredFamily (fieldStructure labelType) m k a) : Prop :=
  ∀ p : σ.family.total, ∀ c, IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c →
    fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0 → Q (criticalData c (value σ p).2)

/-- Critical points of a piece are critical points of the family. -/
theorem HasCriticalPointsIn.piece {Q : CriticalData → Prop} {i : ℕ}
    {σ : StructuredFamily (fieldStructure labelType) m k a}
    {τ : StructuredFamily (fieldStructure labelType) m' k' b}
    {u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
    (h : HasCriticalPointsIn Q σ) (hτ : Stage.IsPiece i σ τ u) : HasCriticalPointsIn Q τ := by
  intro p c hc hcrit
  have he : value τ p = value σ ⟨(p.1.1, u p.1.2), hτ.mem_total p.1 p.2⟩ := hτ.value_eq p.1 p.2
  rw [he] at hc ⊢
  exact h _ c { hc with eventually_mem := hc.eventually_mem.mono fun _ hξ ↦ hτ.mem_total _ hξ }
    hcrit

/-- The labelled bordisms all of whose critical points have data in `Q`. -/
def criticalSub (Q : CriticalData → Prop) : Local.Sub (fieldBord labelType) :=
  Local.Sub.ofMem
    (fun {_ _} σ ↦ HasCriticalPointsIn Q (σ : StructuredFamily (fieldStructure labelType) _ _ _))
    (fun f σ h ↦ h.piece (Stage.isPiece_simplicial 0 f σ))
    fun f _ σ h ↦ h.piece (Stage.isPiece_map 0 f σ)

/-- More data allow more bordisms. -/
theorem criticalSub_mono {Q Q' : CriticalData → Prop} (h : ∀ J, Q J → Q' J) :
    criticalSub Q ≤ criticalSub Q' :=
  fun _ _ _ hσ p c hc hcrit ↦ h _ (hσ p c hc hcrit)

/-- The bordisms with a framed function as last time. -/
abbrev framedSub : Local.Sub (fieldBord labelType) := criticalSub CriticalData.IsFramed

end CobordismLow.DimensionTwo.Framed
