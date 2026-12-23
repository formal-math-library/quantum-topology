/-
The values of Morse functions under rules of surgery.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.Part
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.Rules
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.SlabPiece

/-!
# Values of Morse functions

A system of rules of surgery gives a Morse function with distinct critical values a value: that
of the diffeomorphism when there is no critical point, that of the piece when there is one, and
the composite of the values of the two parts when a level separates the critical values.  A Morse
function with any critical values has a value when all its small perturbations by bumps at the
critical points which separate the values have that value.

## Main definitions

* `BordismPresentation.Surgery.IsCut`: two parts above and below a level which compose to the
  bordism.
* `BordismPresentation.Surgery.Rules.HasValue`: the value of a function with distinct critical
  values.
* `BordismPresentation.Surgery.IsBumpSystem`: bumps at the critical points.
* `BordismPresentation.Surgery.Rules.NearValue`: the value of the small perturbations.
-/

open scoped Manifold ContDiff Topology
open Set Filter CategoryTheory BordismB

noncomputable section

namespace BordismPresentation.Surgery

universe v u

variable {L M K : ClosedOrientedManifold 2}

/-- The bordisms `W₁` and `W₂` are the parts of `W` below and above the level `c` of `f`, with
the ends of `W`, meet along one surface and compose to the class of `W`. -/
structure IsCut (W : BordismB L M) (f : W.carrier → ℝ) (a c b : ℝ) (W₁ : BordismB L K)
    (W₂ : BordismB K M) (j₁ : W₁.carrier → W.carrier) (j₂ : W₂.carrier → W.carrier) : Prop where
  /-- The lower part. -/
  isPart_left : IsPart W f a c W₁ j₁
  /-- The upper part. -/
  isPart_right : IsPart W f c b W₂ j₂
  /-- The incoming end. -/
  apply_inEnd : ∀ x, j₁ (W₁.inEnd x) = W.inEnd x
  /-- The outgoing end. -/
  apply_outEnd : ∀ y, j₂ (W₂.outEnd y) = W.outEnd y
  /-- The common surface. -/
  seam : ∀ z, j₁ (W₁.outEnd z) = j₂ (W₂.inEnd z)
  /-- The classes compose. -/
  mk_comp_mk : (Hom.mk W₁).comp (Hom.mk W₂) = Hom.mk W

/-- Bumps at the critical points `c i` of `f`: each is one near its point, zero near the others
and near the two ends. -/
structure IsBumpSystem {n : ℕ} (W : BordismB L M) (f : W.carrier → ℝ) (c : Fin n → W.carrier)
    (φ : Fin n → W.carrier → ℝ) : Prop where
  /-- The points are distinct. -/
  injective : Function.Injective c
  /-- They are the critical points. -/
  range_eq : range c = {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x}
  /-- The bumps are smooth. -/
  contMDiff : ∀ i, ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞ (φ i)
  /-- A bump is one near its point. -/
  eventuallyEq_one : ∀ i, φ i =ᶠ[𝓝 (c i)] fun _ => 1
  /-- A bump is zero near the other points. -/
  eventuallyEq_zero : ∀ i j, i ≠ j → φ i =ᶠ[𝓝 (c j)] fun _ => 0
  /-- The bumps vanish near the ends. -/
  collar : ∃ ε : ℝ, 0 < ε ∧ ∀ i,
    (∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε → φ i (W.inCollar p) = 0) ∧
    ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε → φ i (W.outCollar p) = 0

namespace Rules

variable {D : Type u} [Category.{v} D] (R : Rules D)

/-- The value of a Morse function with distinct critical values: composites along levels which
separate them of the values of diffeomorphisms and pieces. -/
inductive HasValue : ∀ {L M : ClosedOrientedManifold 2} (W : BordismB L M),
    (W.carrier → ℝ) → ℝ → ℝ → (R.obj L ⟶ R.obj M) → Prop
  /-- Without critical points the value is that of the diffeomorphism. -/
  | regular {L M : ClosedOrientedManifold 2} {W : BordismB L M} {f : W.carrier → ℝ} {a b : ℝ}
      (h : IsMorseFunctionOn W f a b)
      (hC : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x} = ∅)
      (hx : Generation.diffeoClasses 2 (Hom.mk W : L ⟶ M)) :
      HasValue W f a b (R.map _ hx)
  /-- With one critical point it is that of the piece. -/
  | single {L M : ClosedOrientedManifold 2} {W : BordismB L M} {f : W.carrier → ℝ} {a b : ℝ}
      (h : IsMorseFunctionOn W f a b) {p : W.carrier}
      (hC : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x} = {p})
      {P : Piece (Hom.mk W : L ⟶ M)} (hP : IsSlabPiece W f p P) : HasValue W f a b (R.el P)
  /-- A level with critical points on both sides composes. -/
  | cut {L K M : ClosedOrientedManifold 2} {W : BordismB L M} {f : W.carrier → ℝ} {a c b : ℝ}
      (h : IsMorseFunctionOn W f a b) {W₁ : BordismB L K} {W₂ : BordismB K M}
      {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}
      (hcut : IsCut W f a c b W₁ W₂ j₁ j₂)
      (hne₁ : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (f ∘ j₁) x}.Nonempty)
      (hne₂ : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (f ∘ j₂) x}.Nonempty)
      {v₁ : R.obj L ⟶ R.obj K} {v₂ : R.obj K ⟶ R.obj M}
      (h₁ : HasValue W₁ (f ∘ j₁) a c v₁) (h₂ : HasValue W₂ (f ∘ j₂) c b v₂) :
      HasValue W f a b (v₁ ≫ v₂)

/-- The value of the small perturbations by bumps at the critical points which separate the
critical values. -/
def NearValue (W : BordismB L M) (f : W.carrier → ℝ) (a b : ℝ) (v : R.obj L ⟶ R.obj M) : Prop :=
  ∀ {n : ℕ} {c : Fin n → W.carrier} {φ : Fin n → W.carrier → ℝ}, IsBumpSystem W f c φ →
    ∀ᶠ lam in 𝓝 (0 : Fin n → ℝ), Function.Injective (fun i => f (c i) + lam i) →
      R.HasValue W (fun x => f x + ∑ i, lam i * φ i x) a b v

end Rules

end BordismPresentation.Surgery
