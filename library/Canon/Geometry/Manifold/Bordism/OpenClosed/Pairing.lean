import Canon.Geometry.Manifold.Bordism.OpenClosed.Generators

noncomputable section

universe u

open OpenClosedObject OpenClosedGenerator

namespace OpenClosedCobordismCategory

variable (C : OpenClosedCobordismCategory.{u, 0} Unit)

/-- `f : () → (1, 1)` is the open copairing of `C`: the composite `Δ_A ∘ η_A` of the unit and the
comultiplication of the interval's symmetric Frobenius structure.
See more: Lauda–Pfeiffer, Open-closed strings, §3.5, p. 22, equation (3.46).
Catalogue: qt-con-open-copairing. -/
def IsOpenCopairing (f : Hom.{u} (ofSeq ([] : List (Fin 2)).get) (ofSeq [1, 1].get)) : Prop :=
  ∃ η d, unitOpen.IsRealisedBy η ∧ comulOpen.IsRealisedBy d ∧ C.comp η d = f

/-- `f : (0, 0) → ()` is the closed pairing of `C`: the composite `ε_C ∘ μ_C` of the multiplication
and the counit of the circle's commutative Frobenius structure.
See more: Lauda–Pfeiffer, Open-closed strings, §3.5, pp. 22-23, equation (3.49).
Catalogue: qt-con-closed-pairing. -/
def IsClosedPairing (f : Hom.{u} (ofSeq [0, 0].get) (ofSeq ([] : List (Fin 2)).get)) : Prop :=
  ∃ m e, mulClosed.IsRealisedBy m ∧ counitClosed.IsRealisedBy e ∧ C.comp m e = f

/-- `f : () → (0, 0)` is the closed copairing of `C`: the composite `Δ_C ∘ η_C` of the unit and the
comultiplication of the circle's commutative Frobenius structure.
See more: Lauda–Pfeiffer, Open-closed strings, §3.5, pp. 22-23, equation (3.49).
Catalogue: qt-con-closed-copairing. -/
def IsClosedCopairing (f : Hom.{u} (ofSeq ([] : List (Fin 2)).get) (ofSeq [0, 0].get)) : Prop :=
  ∃ η d, unitClosed.IsRealisedBy η ∧ comulClosed.IsRealisedBy d ∧ C.comp η d = f

/-- `f : (0) → (0)` is a closed window of `C`: the composite `ı* ∘ ı` of the zipper and the
cozipper, a cylinder on the circle with one window (the two coloured arcs of `ı` and `ı*` close
up into a circle of `∂₁`).
See more: Lauda–Pfeiffer, Open-closed strings, §3.5, pp. 24-25, within Proposition 3.14.
Catalogue: qt-def-closed-window. -/
def IsClosedWindow (f : Hom.{u} (ofSeq [0].get) (ofSeq [0].get)) : Prop :=
  ∃ z w, zipper.IsRealisedBy z ∧ cozipper.IsRealisedBy w ∧ C.comp z w = f

end OpenClosedCobordismCategory

namespace OpenClosedObject

/-- `2Cob^ext_{O→C}[n⃗, m⃗]` for `n⃗ = (1, …, 1)` of length `k` and `m⃗ = (0, …, 0)` of length `l`:
the morphisms of `2Cob^ext` from `k` intervals to `l` circles (purely open source, purely closed
target). For `k = 0` the source is the empty object, for `l = 0` the target is.
See more: Lauda–Pfeiffer, Open-closed strings, §3.6.1, p. 26, prose (unnumbered).
Catalogue: qt-not-2cob-ext-o-c-n-m-open-closed-cobordisms-with-purely-open-sou. -/
abbrev OpenToClosedHom (k l : ℕ) : Type (u + 1) :=
  Hom.{u} (ofSeq fun _ : Fin k => (1 : Fin 2)) (ofSeq fun _ : Fin l => (0 : Fin 2))

end OpenClosedObject
