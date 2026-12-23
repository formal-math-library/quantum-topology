import Canon.CobordismGeneral.Generation.Proofs.Legs.LineMembership

/-!
# Bundles of constant data of births

Constant data of a birth with intervals, fold, labels and colour are line data.  They are of a star
when they give models and their jets along the axis are allowed with the condition along the axis,
with the slope of a birth at degenerate critical points of the fold.  Line data pull back along
maps of parameters, with their families.

## Main definitions

* `CobordismGeneral.Generation.LineData`, `IsLineData`: the data and the conditions.
* `CobordismGeneral.Generation.IsLineData.family`: the families.

## Main results

* `CobordismGeneral.Generation.IsBirthLine.smul_form`: larger forms keep models of constant data.
* `CobordismGeneral.Generation.IsLineData.comap`, `family_comap`: pullbacks.
-/

open CategoryTheory Set Matrix Function Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Sites (IsStraightFold spanFold)

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

variable {P P' : Type} [TopologicalSpace P] [TopologicalSpace P'] {j m : ℕ}
  {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)}

/-- The constant data of a birth of upper index `p + 1` with intervals, fold and colour. -/
structure LineData (P : Type) [TopologicalSpace P] {j : ℕ} (k : Fin (j + 2) → ℕ) (m : ℕ)
    (p : Fin (j + 2)) where
  /-- The framings. -/
  framing : C(P, FramingSpace ((p : ℕ) + 1) (j + 2))
  /-- The rows. -/
  rows : Rows P (j + 1)
  /-- The forms. -/
  form : Forms P (j + 1)
  /-- The labels. -/
  label : C(P, Fin (j + 2) → Coord (j + 2))
  /-- The intervals. -/
  grid : MovingGrid P k
  /-- The fold. -/
  profile : ℝ × P → ℝ
  /-- The time before the fold. -/
  left : C(P, ℝ)
  /-- The time after the fold. -/
  right : C(P, ℝ)
  /-- The colour. -/
  colour : Fin m

namespace LineData

variable (X : LineData P k m p)

/-- The jet of the data with a second derivative and a cubic coefficient along the axis. -/
def jet (s : P) (c d : ℝ) : CriticalJet (j + 1 + 1) :=
  birthJet ((2 : ℝ) • X.form s) (X.rows s) (X.label s) c d

/-- Line data along a map of parameters. -/
def comap (φ : C(P', P)) : LineData P' k m p where
  framing := X.framing.comp φ
  rows := X.rows.comp φ
  form := X.form.comp φ
  label := X.label.comp φ
  grid := X.grid.comap φ
  profile z := X.profile (z.1, φ z.2)
  left := X.left.comp φ
  right := X.right.comp φ
  colour := X.colour

end LineData

/-- The conditions on line data of a star. -/
structure IsLineData (X : LineData P k m p) : Prop where
  /-- The data give models. -/
  line : IsBirthLine X.framing X.rows X.form X.label X.grid X.profile X.left X.right
  /-- The jets along the axis are allowed with the condition along the axis. -/
  data : ∀ s, ∀ x ∈ Icc (X.grid.lo (Fin.last j).castSucc 0 s)
      (X.grid.hi (Fin.last j).castSucc (Fin.last _) s),
    ∀ c ∈ uIcc 0 (deriv (deriv fun x ↦ X.profile (x, s)) x),
      (ofJet (X.jet s c (iteratedDeriv 3 (fun x ↦ X.profile (x, s)) x))).IsAllowed ((p : ℕ) + 1) ∧
        (ofJet (X.jet s c (iteratedDeriv 3 (fun x ↦ X.profile (x, s)) x))).IsAxisSlope (p : ℕ)
  /-- At degenerate critical points of the fold they have the slope of a birth. -/
  birth : ∀ s, ∀ x ∈ spanFold (lastTwoGrid X.grid) X.profile s,
    deriv (fun x ↦ X.profile (x, s)) x = 0 → deriv (deriv fun x ↦ X.profile (x, s)) x = 0 →
      (ofJet (X.jet s 0 (iteratedDeriv 3 (fun x ↦ X.profile (x, s)) x))).IsBirthSlope (p : ℕ)

/-- Constant data along a map of parameters give models. -/
theorem IsBirthLine.comap {q : ℕ} {B : C(P, FramingSpace (q + 1) (j + 2))} {T : Rows P (j + 1)}
    {H : Forms P (j + 1)} {L : P → Fin (j + 2) → Coord (j + 2)} {D : MovingGrid P k}
    {μ : ℝ × P → ℝ} {l r : C(P, ℝ)} (h : IsBirthLine B T H L D μ l r) (φ : C(P', P)) :
    IsBirthLine (B.comp φ) (T.comp φ) (H.comp φ) (fun s ↦ L (φ s)) (D.comap φ)
      (fun z ↦ μ (z.1, φ z.2)) (l.comp φ) (r.comp φ) where
  fold := h.fold.comap φ
  shape s := h.shape (φ s)
  rows_untimed e he s := h.rows_untimed e he (φ s)
  origin s := h.origin (φ s)
  centre e he s := h.centre e he (φ s)
  untimed e he i s := h.untimed e he i (φ s)
  avoid e he he' i s := h.avoid e he he' i (φ s)
  row e he he' i s := h.row e he he' i (φ s)

/-- **Larger forms keep models**: where the form pairs to rows it is not positive. -/
theorem IsBirthLine.smul_form {q : ℕ} {B : C(P, FramingSpace (q + 1) (j + 2))}
    {T : Rows P (j + 1)} {H H' : Forms P (j + 1)} {L : P → Fin (j + 2) → Coord (j + 2)}
    {D : MovingGrid P k} {μ : ℝ × P → ℝ} {l r : C(P, ℝ)} (h : IsBirthLine B T H L D μ l r)
    {ρ : P → ℝ} (hρ : ∀ s, 1 ≤ ρ s) (hH : ∀ s, H' s = ρ s • H s) :
    IsBirthLine B T H' L D μ l r :=
  { h with
    shape := fun s ↦ (hH s).symm ▸ (h.shape s).smul_form (one_pos.trans_le (hρ s))
    row := fun e he he' i s x hx u hu hflat hi ↦ by
      have hpos : 0 < ρ s := one_pos.trans_le (hρ s)
      have hflat' : ∀ v, (∀ e', e ≤ e' → T s v e' = 0) → H s u v = 0 := fun v hv ↦ by
        have e₀ := hflat v hv
        rw [hH] at e₀
        exact (mul_eq_zero.1 e₀).resolve_left hpos.ne'
      have hle := h.row e he he' i s x hx u hu hflat' hi
      have hneg : H s u u ≤ 0 := by
        rcases eq_or_ne u 0 with e₀ | e₀
        · simp [e₀]
        · exact ((h.shape s).neg_of_dual (fun e he v ↦ h.rows_untimed e he s v) hu
            (fun v hv ↦ hflat' v fun e' _ ↦ by rw [hv, Pi.zero_apply]) e₀).le
      rw [hH]
      simp only [_root_.smul_apply, smul_eq_mul]
      nlinarith [hρ s] }

namespace IsLineData

variable {X : LineData P k m p} (h : IsLineData X)
include h

/-- Line data of a star pull back. -/
theorem comap (φ : C(P', P)) : IsLineData (X.comap φ) where
  line := h.line.comap φ
  data s := h.data (φ s)
  birth s := h.birth (φ s)

variable [T2Space P] [T2Space P'] {a : SimplexCategory}

/-- The families of line data. -/
abbrev family (g : C(Canon.TopologicalSimplex a.len, P)) :
    StructuredFamily (fieldStructure (labelType (j + 1 + 1))) m k a :=
  h.line.family X.label.continuous X.colour g

/-- The families of pulled back line data. -/
theorem family_comap (φ : C(P', P)) (g : C(Canon.TopologicalSimplex a.len, P')) :
    (h.comap φ).family g = h.family (φ.comp g) :=
  IsProfileModel.family_congr _ _ g _ _ (φ.comp g) rfl rfl (fun _ _ ↦ rfl) fun _ _ _ ↦ ⟨rfl, rfl⟩

/-- Equal line data give equal families. -/
theorem family_congr {X' : LineData P k m p} (h' : IsLineData X') (e : X' = X)
    (g : C(Canon.TopologicalSimplex a.len, P)) : h'.family g = h.family g := by
  subst e
  rfl

end IsLineData

end CobordismGeneral.Generation
