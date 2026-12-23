import Canon.CategoryTheory.Bicategory.AdjointSubcategory

open Set CategoryTheory Manifold
open scoped Manifold ContDiff

noncomputable section
universe u

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)
local notation "𝔽" n:max =>
  EuclideanSpace ℝ (Fin (n + 1 - Module.finrank ℝ (EuclideanSpace ℝ (Fin n))))

namespace ClosedFramedManifold

variable {n : ℕ}

/-- `V : Y → Y` is the framed cylinder `Y × [0, 1]`: a diffeomorphism `F : Y × [0, 1] → V` with
`F (y, 0)` the incoming and `F (y, 1)` the outgoing end point of `y` (the obvious boundary
identifications), carrying the product framing: at `F (y, t)` the framing of `V` sends
`a • ∂_t + dF (v, 0)` to the framing of `Y` at `(a, v)`, the `(1)`-coordinate moved to the last
(time) slot. Here `∂_t` is the one-sided derivative of `s ↦ F (y, s)` on `[0, 1]`
(`mfderivWithin`, whose value is `0` where the curve is not differentiable; the curve is smooth,
`F` being a diffeomorphism). The product framing is a reading: the print names the cylinder of
the unframed category.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
Catalogue: qt-def-framed-bordism-category. -/
def Cobordism.IsCylinder {Y : ClosedFramedManifold.{u} n} (V : Cobordism Y Y) : Prop :=
  ∃ F : Diffeomorph (𝓑 n) (𝓑 n) (Y.carrier × unitInterval) V.W ∞,
    (∀ y, F (y, 0) = V.inclIn y) ∧ (∀ y, F (y, 1) = V.inclOut y) ∧
    ∀ y (t : unitInterval) (a : 𝔽 n) v, (V.framing.toFraming.toTrivialization ⟨F (y, t),
        (0, (∑ i, WithLp.ofLp a i) • (show TangentSpace (𝓑 n) (F (y, t)) from
            mfderivWithin 𝓘(ℝ, ℝ) (𝓑 n) (fun s : ℝ => F (y, projIcc 0 1 zero_le_one s))
              (Icc 0 1) (t : ℝ) (1 : ℝ)) +
          mfderiv (𝓑 n) (𝓑 n) F (y, t) (v, (0 : EuclideanSpace ℝ (Fin 1))))⟩).2.2 =
      ((Y.framing.toFraming.toTrivialization ⟨y, (a, v)⟩).2.2,
        WithLp.toLp 2 fun _ => ∑ i, WithLp.ofLp (Y.framing.toFraming.toTrivialization
          ⟨y, (a, v)⟩).2.1 i)

end ClosedFramedManifold

open ClosedFramedManifold in
/-- The identities of `C` are the framed cylinders: for every closed framed `n`-manifold `Y`, the
identity `1_Y` of `C` is the class of a framed bordism `V : Y → Y` that is the cylinder
`Y × [0, 1]` with the obvious boundary identifications and the product framing
(`Cobordism.IsCylinder`).
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
Catalogue: qt-def-framed-bordism-category. -/
def UnstablyFramedBordismCategory.IdIsCylinder {n : ℕ}
    (C : UnstablyFramedBordismCategory.{u} n) : Prop :=
  ∀ Y : ClosedFramedManifold.{u} n, ∃ V : Cobordism Y Y, V.IsCylinder ∧ C.id Y = Quot.mk _ V

end
