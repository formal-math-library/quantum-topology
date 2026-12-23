/-
Moduli of open-closed Riemann surfaces with D-branes, after Segal and Costello.
-/
import Canon.Geometry.Manifold.RiemannSurface.OpenClosed
import Canon.Geometry.Manifold.RiemannSurface.OpenClosed.Unital
import Canon.AlgebraicTopology.TQFT.Segal.Axioms
import Canon.AlgebraicTopology.TQFT.OpenClosed.BulkBoundary
import Canon.Algebra.Vertex.Conformal.Basic
import Canon.Algebra.Vertex.Virasoro.Basic

/-!
# Riemann surfaces with parametrised boundaries

Open-closed Riemann surfaces with D-branes, whose open boundaries may be parametrised in any way, up
to isomorphism.

## Main definitions

* `SewableSurface`: the surfaces; `SewableSurface.Moduli`: their isomorphism classes.
* `SewableSurface.IsDisjointUnion`: disjoint unions.
* `CappedDBraneSurface.IsStandardAnnulus`: the round annuli.
-/

open Set Topology Filter Real
open scoped ContDiff Manifold TensorProduct

noncomputable section

namespace OpenClosedBoundary

/-- The boundaries of an object: its closed boundaries, then its open ones. -/
abbrev Index {Λ : Type*} (α : OpenClosedBoundary Λ) : Type := Fin α.numClosed ⊕ Fin α.numOpen

/-- The sector of a boundary: `none` for a closed one, and the brane at the start and the brane
at the end for an open one. -/
def sector {Λ : Type*} (α : OpenClosedBoundary Λ) : α.Index → Option (Λ × Λ) :=
  Sum.elim (fun _ => none) fun o => some (α.src o, α.tgt o)

/-- The object with one closed boundary. -/
abbrev circle {Λ : Type*} : OpenClosedBoundary Λ := ⟨1, 0, Fin.elim0, Fin.elim0⟩

end OpenClosedBoundary

/-- A surface with D-branes whose open boundaries may be parametrised in any way: a capped surface,
which runs through each open boundary at constant angular speed, with a change of parameter on each
of them. At time `t` the parametrisation `o` is where the capped surface is at time `time o t`.
Sewing along open boundaries needs this freedom: a boundary circle of the sewn surface is made up of
arcs of both surfaces, and no coordinate of its cap runs through all of them at constant speed. -/
structure SewableSurface {Λ : Type*} (α β : OpenClosedBoundary Λ) extends
    CappedDBraneSurface α β where
  /-- The change of parameter on an open boundary. -/
  time : Fin α.numOpen ⊕ Fin β.numOpen → ℝ → ℝ
  time_zero : ∀ o, time o 0 = 0
  time_one : ∀ o, time o 1 = 1
  contDiffOn_time : ∀ o, ContDiffOn ℝ ∞ (time o) (Icc 0 1)
  derivWithin_time_pos : ∀ o, ∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin (time o) (Icc 0 1) t

namespace SewableSurface

variable {Λ : Type*} {α β γ δ α' β' : OpenClosedBoundary Λ}

/-- A capped surface with its own parametrisations. -/
def ofCapped (S : CappedDBraneSurface α β) : SewableSurface α β where
  toCappedDBraneSurface := S
  time _ := id
  time_zero _ := rfl
  time_one _ := rfl
  contDiffOn_time _ := contDiffOn_id
  derivWithin_time_pos _ t ht := by
    rw [derivWithin_id t _ (uniqueDiffOn_Icc zero_lt_one t ht)]
    exact one_pos

/-- An incoming boundary as a curve on the parameter interval `[0, 1]`. -/
def inParam (S : SewableSurface α β) : α.Index → ℝ → S.surface.carrier
  | .inl c, t => S.surface.coords.boundaryParam (S.surface.closed (.inl c)) (Circle.exp (2 * π * t))
  | .inr o, t => S.surface.arcParam (.inl o) (S.time (.inl o) t)

/-- An outgoing boundary as a curve on `[0, 1]`; a closed one is run the opposite way, so that
it can be sewn to an incoming one. -/
def outParam (S : SewableSurface α β) : β.Index → ℝ → S.surface.carrier
  | .inl c, t =>
    S.surface.coords.boundaryParam (S.surface.closed (.inr c)) (Circle.exp (-(2 * π * t)))
  | .inr o, t => S.surface.arcParam (.inr o) (S.time (.inr o) t)

/-- `S` and `T` are isomorphic: a homeomorphism, holomorphic inside, carries the parametrised
boundaries and the labels of `S` to those of `T`. -/
def IsIso (S T : SewableSurface α β) : Prop :=
  ∃ Φ : S.surface.carrier → T.surface.carrier,
    BijOn Φ S.surface.coords.surface T.surface.coords.surface ∧
    ContinuousOn Φ S.surface.coords.surface ∧
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Φ (interior S.surface.coords.surface) ∧
    (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T.inParam i t = Φ (S.inParam i t)) ∧
    (∀ k, ∀ t ∈ Icc (0 : ℝ) 1, T.outParam k t = Φ (S.outParam k t)) ∧
    S.PreservesLabels T.toCappedDBraneSurface Φ

/-- The surfaces up to isomorphism. -/
def Moduli (α β : OpenClosedBoundary Λ) : Type _ :=
  Quot (IsIso (α := α) (β := β))

/-- The class of a surface. -/
def Moduli.mk (S : SewableSurface α β) : Moduli α β :=
  Quot.mk _ S

/-- `R` is the disjoint union of `S` and `S'`, its boundaries being those of the two surfaces
enumerated by `eIn` and `eOut`. -/
def IsDisjointUnion (S : SewableSurface α β) (S' : SewableSurface α' β')
    (R : SewableSurface γ δ) (eIn : α.Index ⊕ α'.Index ≃ γ.Index)
    (eOut : β.Index ⊕ β'.Index ≃ δ.Index) : Prop :=
  ∃ (j₁ : S.surface.carrier → R.surface.carrier) (j₂ : S'.surface.carrier → R.surface.carrier),
    IsOpenEmbedding j₁ ∧ IsOpenEmbedding j₂ ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) j₁ ∧
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) j₂ ∧ IsCompl (range j₁) (range j₂) ∧
    j₁ '' S.surface.coords.surface ∪ j₂ '' S'.surface.coords.surface = R.surface.coords.surface ∧
    (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, R.inParam (eIn i) t =
      Sum.elim (fun i => j₁ ∘ S.inParam i) (fun i => j₂ ∘ S'.inParam i) i t) ∧
    (∀ k, ∀ t ∈ Icc (0 : ℝ) 1, R.outParam (eOut k) t =
      Sum.elim (fun k => j₁ ∘ S.outParam k) (fun k => j₂ ∘ S'.outParam k) k t) ∧
    (∀ x (hx : x ∈ S.surface.freeBoundary) (hy : j₁ x ∈ R.surface.freeBoundary),
      R.label ⟨_, hy⟩ = S.label ⟨x, hx⟩) ∧
    ∀ x (hx : x ∈ S'.surface.freeBoundary) (hy : j₂ x ∈ R.surface.freeBoundary),
      R.label ⟨_, hy⟩ = S'.label ⟨x, hx⟩

end SewableSurface

/-- The cylinder `A` is, by a map holomorphic inside, the round annulus between the radii `‖q‖`
and `1`, the incoming circle being parametrised by `q ζ⁻¹` and the outgoing one by `ζ`. -/
def CappedDBraneSurface.IsStandardAnnulus {Λ : Type*} (q : ℂ)
    (A : CappedDBraneSurface (OpenClosedBoundary.circle : OpenClosedBoundary Λ) .circle) : Prop :=
  ∃ f : A.surface.carrier → ℂ, InjOn f A.surface.coords.surface ∧
    ContinuousOn f A.surface.coords.surface ∧
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (interior A.surface.coords.surface) ∧
    f '' A.surface.coords.surface = {z | ‖q‖ ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ∧ ∀ ζ : Circle,
      f (A.surface.coords.boundaryParam (A.surface.closed (.inl 0)) ζ) = q * (ζ⁻¹ : Circle) ∧
      f (A.surface.coords.boundaryParam (A.surface.closed (.inr 0)) ζ) = (ζ : ℂ)
