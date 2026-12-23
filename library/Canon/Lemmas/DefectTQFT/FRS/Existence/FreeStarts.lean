/-
What the ribbons with a free start of a piece are redrawn as.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.Piece
import Canon.Lemmas.DefectTQFT.FRS.Existence.Redraw

/-!
# Ribbons with a free start

The two ribbons below a bulk field are lifted to columns over the coordinates of the field, and
the leg of a boundary field with negative germ gets a framing which makes a half twist.

## Main definitions

* `DefectTQFT.FRS.IsFieldChart p Φ O`: coordinates of a bulk field.
* `DefectTQFT.FRS.LocalPart.IsColumnLift`, `DefectTQFT.FRS.LocalPart.IsTwistFraming`: what one
  ribbon with a free start is redrawn as.
* `DefectTQFT.FRS.LocalPart.HasColumns`, `DefectTQFT.FRS.LocalPart.HasTwists`: they exist.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped ContDiff Manifold Topology Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- Coordinates of the field of the bulk insertion `p`, oriented, the germ along the second
axis. -/
structure IsFieldChart (p : X.Bulk) (Φ : ℝ × ℝ → X.carrier) (O : Set (ℝ × ℝ)) : Prop where
  isOpen : IsOpen O
  square : Icc (0 : ℝ) 4 ×ˢ Icc (0 : ℝ) 2 ⊆ O
  injOn : InjOn Φ O
  smooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Φ O
  mapsTo : MapsTo Φ O ((𝓡∂ 2).interior X.carrier)
  positive : ∀ q ∈ O, IsPositivePair X.orientation (Φ q)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ q (1, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ q (0, 1))
  origin : Φ (0, 0) = X.bulkPt p
  germ : ∃ a > (0 : ℝ), (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (0, 0) (0, 1) :
    EuclideanSpace ℝ (Fin 2)) = a • (X.bulkVec p : EuclideanSpace ℝ (Fin 2))

namespace LocalPart

variable {n : ℕ} {pt : Fin n → X.carrier} {vec : Fin n → EuclideanSpace ℝ (Fin 2)}
  {out : Fin n → Bool} {col : Fin n → C} (L : LocalPart X n pt vec out col)

/-- The curve `f` with the framing `ν` is a column over the coordinates `Φ` of the field of `p`,
on the side `above`, which ends as the ribbon `r₀` ends and starts in the directions of the
marks. -/
def IsColumnLift (D : Double X) (p : X.Bulk) (Φ : ℝ × ℝ → X.carrier) (O : Set (ℝ × ℝ))
    (above : Bool) (r₀ : L.Inner) (f : ℝ → X.carrier × ℝ)
    (ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f (Icc 0 1) ∧
    Network.IsSmoothFraming f ν ∧
    (∀ s ∈ Icc (0 : ℝ) 1, (f s).1 ∈ Φ '' O) ∧
    (∀ s ∈ Ico (0 : ℝ) 1, 0 < (if above then (1 : ℝ) else -1) * (f s).2) ∧
    InjOn f (Icc 0 1) ∧ f 1 = (L.core r₀ 1, 0) ∧
    (∃ t > (0 : ℝ), curveVelocity f 1 = t • curveVelocity (fun s => (L.core r₀ s, 0)) 1) ∧
    ν 1 = (0, 1) ∧ IsColumn D.height (X.bulkPt p) Φ above f ν ∧
    ∀ m ∈ D.surface.marks, D.incl m.pt = f 0 → ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ),
      (f s).1 = X.bulkPt p ∧ ∃ β > (0 : ℝ), (ν s).1 =
        β • (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D.incl z).1) m.pt m.vec :
          EuclideanSpace ℝ (Fin 2))

/-- The framing `ν` makes a half twist along the inner ribbon `r`, as it is needed at the leg of
a boundary field with negative germ. -/
def IsTwistFraming (r : L.Inner) (ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ) : Prop :=
  Network.IsSmoothFraming (fun s => (L.core r s, 0)) ν ∧
    IsHalfTwist X.orientation (fun s => (L.core r s, 0)) ν ∧ ν 1 = (0, 1) ∧
    ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ), (ν s).1 = 0

/-- The field of `p` is drawn in the coordinates `Φ`, and its two vertical ribbons can be lifted
to columns over their images. -/
def HasColumns (D : Double X) (p : X.Bulk) (Φ : ℝ × ℝ → X.carrier) (O : Set (ℝ × ℝ)) : Prop :=
  (∀ d, L.kind d = .bulkField p → ∀ q ∈ unitSquare, L.plaque d q = Φ (4 * q.1, 1 + q.2)) ∧
    ∀ above r₀, L.IsVertical p above r₀ → ∃ (f : ℝ → X.carrier × ℝ)
        (ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ), L.IsColumnLift D p Φ O above r₀ f ν

/-- The legs of boundary fields with negative germ can be given half twists. -/
def HasTwists : Prop :=
  ∀ b r, L.IsLeg b r → ¬ IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b) →
    ∃ ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ, L.IsTwistFraming r ν

end LocalPart

omit [RightRigidCategory C] in
theorem Piece.hasTwists {c : BoundaryCollar X.carrier} {G U : Set X.carrier} {B : Set X.Bulk}
    {q : X.carrier} {W : Net.Disc X.carrier} {n : ℕ} {θ : Fin n → ℝ → ℝ}
    (P : Piece c G U B q W θ) (h : ∀ b, X.bdryPt b ≠ q) : P.part.HasTwists := fun b _ hr _ => by
  obtain ⟨d, hd, -⟩ := hr
  exact absurd (P.boundaryField_at b d hd) (h b)

end DefectTQFT.FRS

end
