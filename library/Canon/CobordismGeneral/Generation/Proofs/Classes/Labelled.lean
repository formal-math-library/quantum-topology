import Canon.CobordismLow.Structured.Proofs.Stage.Piece
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Labelled bordisms and classes of critical data, in every dimension

A bordism with a frame has, near each point of a member, charts whose
differential at the centre is the frame.  A labelled bordism carries besides the frame a value in
a space of labels, with no condition.  At a critical point of the last time such a chart shows the
Hessian and the cubic term of the last time, the differential of all times and the label; a set of
these data cuts out the labelled bordisms all of whose critical points have data there.

## Main definitions

* `CobordismGeneral.labelType n L`: frames with labels in `L`; `forgetLabels`,
  `constLabel`.
* `CobordismGeneral.CriticalData`, `IsFrameChart`, `criticalData`.
* `CobordismGeneral.criticalSub Q`: the labelled bordisms with critical data in
  `Q`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Opens (fieldBord fieldBordMap value)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral

/-- Frames with labels in a space `L`, on which linear maps of the tangent spaces do nothing; the
labels of framed functions are the values of `n` covectors on the vectors of the frame. -/
def labelType (n : ℕ) (L : Type := Fin n → Fin n → ℝ) [TopologicalSpace L] : FieldType n where
  Value := (Fin n → Ambient n) × L
  IsAdmissible W v := (frameType n n).IsAdmissible W v.1
  map A v := ((frameType n n).map A v.1, v.2)
  map_id _ := rfl
  map_congr hv h := Prod.ext ((frameType n n).map_congr hv h) rfl
  isAdmissible_map hv hA := (frameType n n).isAdmissible_map hv hA
  continuous_map hA hv := ((frameType n n).continuous_map hA hv.fst).prodMk hv.snd

variable {n : ℕ} {L : Type} [TopologicalSpace L]

/-- Forgetting the labels. -/
def forgetLabels (n : ℕ) {L : Type} [TopologicalSpace L] :
    fieldBord (labelType n L) ⟶ fieldBord (frameType n n) :=
  fieldBordMap (D := labelType n L) (E := frameType n n) ⟨Prod.fst, continuous_fst⟩
    fun _ _ h ↦ h

/-- One label everywhere. -/
def constLabel (l : L) : fieldBord (frameType n n) ⟶ fieldBord (labelType n L) :=
  fieldBordMap (D := frameType n n) (E := labelType n L)
    ⟨fun v ↦ (v, l), continuous_id.prodMk continuous_const⟩ fun _ _ h ↦ h

/-- Labelling by a constant and forgetting gives back the bordism. -/
theorem constLabel_forgetLabels (l : L) :
    constLabel (n := n) l ≫ forgetLabels n = 𝟙 (fieldBord (frameType n n)) :=
  rfl

/-- What a condition at a critical point may see: the Hessian and the cubic term of the last time
and the differential of all the times, in the coordinates of the frame, and the label. -/
structure CriticalData (n : ℕ) (L : Type := Fin n → Fin n → ℝ) where
  /-- The Hessian of the last time. -/
  hessian : (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  /-- The third derivative of the last time along a vector. -/
  cubic : (Fin n → ℝ) → ℝ
  /-- The differential of the times. -/
  slope : (Fin n → ℝ) → Fin n → ℝ
  /-- The label. -/
  label : L

/-- A chart of a member at a point, with differential the frame. -/
structure IsFrameChart (S : Set (Ambient n)) (x : Ambient n)
    (v : Fin n → Ambient n) (c : (Fin n → ℝ) → Ambient n) : Prop where
  /-- The centre. -/
  apply_zero : c 0 = x
  /-- The image lies in the member. -/
  eventually_mem : ∀ᶠ ξ in 𝓝 (0 : Fin n → ℝ), c ξ ∈ S
  /-- The positions are smooth. -/
  contDiffAt_fst : ∀ j, ContDiffAt ℝ ∞ (fun ξ ↦ (c ξ).1 j) 0
  /-- The times are smooth. -/
  contDiffAt_snd : ContDiffAt ℝ ∞ (fun ξ ↦ (c ξ).2) 0
  /-- The differential of the positions is the frame. -/
  fderiv_fst : ∀ j w, fderiv ℝ (fun ξ ↦ (c ξ).1 j) 0 w = ∑ i, w i * (v i).1 j
  /-- The differential of the times is the frame. -/
  fderiv_snd : ∀ w, fderiv ℝ (fun ξ ↦ (c ξ).2) 0 w = ∑ i, w i • (v i).2

/-- The data of a chart and a label. -/
def criticalData (c : (Fin (n + 1) → ℝ) → Ambient (n + 1)) (a : L) : CriticalData (n + 1) L where
  hessian v w := fderiv ℝ (fun ξ ↦ fderiv ℝ (fun η ↦ (c η).2 (Fin.last n)) ξ w) 0 v
  cubic v := iteratedDeriv 3 (fun r : ℝ ↦ (c (r • v)).2 (Fin.last n)) 0
  slope v := fderiv ℝ (fun ξ ↦ (c ξ).2) 0 v
  label := a

variable {m m' : ℕ} {k k' : Fin (n + 1) → ℕ} {a b : SimplexCategory}

/-- All critical points of the last time on the members of a family have data in `Q`. -/
def HasCriticalPointsIn (Q : CriticalData (n + 1) L → Prop)
    (σ : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a) : Prop :=
  ∀ p : σ.family.total, ∀ c, IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c →
    fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 → Q (criticalData c (value σ p).2)

/-- More data allow more families. -/
theorem HasCriticalPointsIn.mono {Q Q' : CriticalData (n + 1) L → Prop} (h : ∀ J, Q J → Q' J)
    {σ : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a}
    (hσ : HasCriticalPointsIn Q σ) : HasCriticalPointsIn Q' σ :=
  fun p c hc hcrit ↦ h _ (hσ p c hc hcrit)

/-- Critical points of a piece are critical points of the family. -/
theorem HasCriticalPointsIn.piece {Q : CriticalData (n + 1) L → Prop} {i : ℕ}
    {σ : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a}
    {τ : StructuredFamily (fieldStructure (labelType (n + 1) L)) m' k' b}
    {u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
    (h : HasCriticalPointsIn Q σ) (hτ : Stage.IsPiece i σ τ u) : HasCriticalPointsIn Q τ := by
  intro p c hc hcrit
  have he : value τ p = value σ ⟨(p.1.1, u p.1.2), hτ.mem_total p.1 p.2⟩ := hτ.value_eq p.1 p.2
  rw [he] at hc ⊢
  exact h _ c { hc with eventually_mem := hc.eventually_mem.mono fun _ hξ ↦ hτ.mem_total _ hξ }
    hcrit

/-- The labelled bordisms all of whose critical points have data in `Q`. -/
def criticalSub (Q : CriticalData (n + 1) L → Prop) :
    Local.Sub (fieldBord (labelType (n + 1) L)) :=
  Local.Sub.ofMem
    (fun {_ _} σ ↦ HasCriticalPointsIn Q
      (σ : StructuredFamily (fieldStructure (labelType (n + 1) L)) _ _ _))
    (fun f σ h ↦ h.piece (Stage.isPiece_simplicial 0 f σ))
    fun f _ σ h ↦ h.piece (Stage.isPiece_map 0 f σ)

/-- More data allow more bordisms. -/
theorem criticalSub_mono {Q Q' : CriticalData (n + 1) L → Prop} (h : ∀ J, Q J → Q' J) :
    criticalSub Q ≤ criticalSub Q' :=
  fun _ _ _ hσ ↦ HasCriticalPointsIn.mono h hσ

end CobordismGeneral
