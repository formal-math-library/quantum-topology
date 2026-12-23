import Canon.CobordismProgram.Host.Proofs.LevelLabels

/-!
# Level models

A framing of a family together with a label is level when neither has last components and the
label is constant along the members.  The planar models by which the exchange is computed are
level as soon as their one framing is.

## Main definitions

* `CobordismProgram.IsLevelModel`: a level framing with a level label.
* `CobordismProgram.IsLevelPoint`: a level framing at a point.

## Main results

* `CobordismProgram.IsLevelModel.comap`: level models pulled back are level.
-/

open CobordismGeneral CobordismGeneral.Generation

noncomputable section

namespace CobordismProgram

variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] {k d : ℕ}

/-- A level framing with a level label. -/
class IsLevelModel (B : C(P, FramingSpace k (d + 1)))
    (tag : C(Coord (d + 1) × P, Fin (d + 1) → Coord (d + 1))) : Prop where
  /-- The framing is level. -/
  framing : IsLevelFraming B
  /-- So is the label. -/
  label : IsLevelLabel tag

/-- A level framing at a point. -/
class IsLevelPoint (B₀ : FramingSpace k (d + 1)) : Prop where
  /-- Its vectors have no last component. -/
  apply_last : ∀ i, B₀.1 i (Fin.last d) = 0

/-- A level model along a map of parameters is level. -/
theorem IsLevelModel.comap {B : C(P, FramingSpace k (d + 1))}
    {tag : C(Coord (d + 1) × P, Fin (d + 1) → Coord (d + 1))} (h : IsLevelModel B tag)
    (φ : C(Q, P)) : IsLevelModel (B.comp φ) (tag.comp ((ContinuousMap.id _).prodMap φ)) :=
  ⟨fun p ↦ h.framing (φ p), fun u p ↦ h.label u (φ p)⟩

/-- A level point with the label zero is a level model. -/
instance IsLevelPoint.isLevelModel_zero {B₀ : FramingSpace k (d + 1)} [h : IsLevelPoint B₀] :
    IsLevelModel (ContinuousMap.const P B₀) 0 :=
  ⟨fun _ ↦ h.apply_last, fun _ _ ↦ ⟨rfl, fun _ ↦ rfl⟩⟩

/-- A level point with the label of a saddle is a level model. -/
instance IsLevelPoint.isLevelModel_saddle {j c : ℕ} {B₀ : FramingSpace (c + 2) (j + 3)}
    [h : IsLevelPoint B₀] (w : C(P, Coord 2)) :
    IsLevelModel (ContinuousMap.const P B₀) (saddleLabel (ContinuousMap.const P B₀) w) :=
  ⟨fun _ ↦ h.apply_last, IsLevelFraming.isLevelLabel_saddleLabel (fun _ ↦ h.apply_last) w⟩

/-- A level model over a constant framing, read at one parameter. -/
instance IsLevelModel.atParam {B₀ : FramingSpace k (d + 1)}
    (tag : C(Coord (d + 1) × P, Fin (d + 1) → Coord (d + 1)))
    [h : IsLevelModel (ContinuousMap.const P B₀) tag] (p : P) :
    IsLevelModel (ContinuousMap.const Q B₀)
      ((tag.comp ⟨fun u ↦ (u, p), continuous_id.prodMk continuous_const⟩).comp
        ⟨Prod.fst, continuous_fst⟩) :=
  ⟨fun _ ↦ h.framing p, fun u _ ↦ h.label u p⟩

/-- A constant model at a point is one at every parameter. -/
instance IsLevelModel.const {B₀ : FramingSpace k (d + 1)}
    {tag₀ : C(Coord (d + 1), Fin (d + 1) → Coord (d + 1))}
    [h : IsLevelModel (ContinuousMap.const PUnit.{1} B₀) (tag₀.comp ⟨Prod.fst, continuous_fst⟩)] :
    IsLevelModel (ContinuousMap.const P B₀) (tag₀.comp ⟨Prod.fst, continuous_fst⟩) :=
  ⟨fun _ ↦ h.framing ⟨⟩, fun u _ ↦ h.label u ⟨⟩⟩

end CobordismProgram
