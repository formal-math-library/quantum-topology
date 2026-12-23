/-
Solutions of perturbations: clean curves, curves with a node, and weights.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.FourChain
import Canon.Lemmas.BareCurves.Family
import Canon.Lemmas.BareCurves.Linear.Sign

/-!
# Solutions of perturbations

Along a generic path of perturbations all solutions are embedded and meet the threefold at their
boundary only, but for finitely many curves with a node: there two boundary points meet, or an
interior point passes the threefold.

## Main definitions

* `BareCurves.HasWeight`: the weight of a regular solution.
* `BareCurves.IsClean`: embedded curves that meet the threefold at their boundary only.
* `BareCurves.IsHyperbolic`, `BareCurves.IsElliptic`: the two kinds of nodes.
* `BareCurves.IsFlat`: structures that are standard near the threefold.
* `BareCurves.IsRealVolumeForm`: volume forms for which the threefold has Maslov class zero.
* `BareCurves.IsGood`: the solutions that have a term in the count.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X]

variable (E) in
/-- The bare map `u` is **clean**: a smooth embedding that meets `L` at its boundary only. -/
def IsClean {L : Set X} (u : BareMap L) : Prop :=
  ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun ∧ Function.Injective u.toFun ∧
    (∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) ∧
    ∀ p ∈ (𝓡∂ 2).interior u.carrier, u.toFun p ∉ L

variable (E) in
/-- The velocity at the time `t` of a moving point. -/
def velocity (c : ℝ → X) (t : ℝ) : E :=
  mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c t (1 : ℝ)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}

variable (E) in
/-- The curve `u` has one double point, on its boundary, and is injective elsewhere; while it moves
by `w`, the two parts of the boundary pass each other. -/
def IsHyperbolic (t₀ : ℝ) (u : BareMap (range i)) (w : ℝ → u.carrier → X) : Prop :=
  (∀ p ∈ (𝓡∂ 2).interior u.carrier, u.toFun p ∉ range i) ∧
  ∃ p ∈ (𝓡∂ 2).boundary u.carrier, ∃ q ∈ (𝓡∂ 2).boundary u.carrier, p ≠ q ∧
    (∀ x y, u.toFun x = u.toFun y ↔ x = y ∨ s(x, y) = s(p, q)) ∧
    LinearIndependent ℝ ![
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ))),
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q (EuclideanSpace.single 1 (1 : ℝ))),
      velocity E (fun t => w t p) t₀ - velocity E (fun t => w t q) t₀]

variable (E) in
/-- The curve `u` is injective and has one interior point on the threefold; while it moves by `w`,
this point passes the threefold. -/
def IsElliptic (t₀ : ℝ) (u : BareMap (range i)) (w : ℝ → u.carrier → X) : Prop :=
  Function.Injective u.toFun ∧
  ∃ p ∈ (𝓡∂ 2).interior u.carrier,
    (∀ q ∈ (𝓡∂ 2).interior u.carrier, u.toFun q ∈ range i ↔ q = p) ∧
    ∀ m, i m = u.toFun p → LinearIndependent ℝ ![
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 0 (1 : ℝ))),
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ))),
      (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m (EuclideanSpace.single 0 (1 : ℝ))),
      (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m (EuclideanSpace.single 1 (1 : ℝ))),
      (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m (EuclideanSpace.single 2 (1 : ℝ))),
      velocity E (fun t => w t p) t₀]

/-- Near the points of `K` and the time `t` the threefold is `ℝ³` in coordinates that are
holomorphic for `J₀` and move smoothly. -/
def IsFlat (J₀ : ℝ → EndoField E X) (i : M → X) (K : Set X) (t : ℝ) : Prop :=
  ∀ m, i m ∈ K → ∃ (U : Set (ℝ × X)) (φ : ℝ → X → Fin 3 → ℂ), IsOpen U ∧ (t, i m) ∈ U ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, Fin 3 → ℂ) ∞ (fun q : ℝ × X => φ q.1 q.2) U ∧
    (∀ s, InjOn (φ s) {x | (s, x) ∈ U}) ∧ ∀ q ∈ U,
      (q.2 ∈ range i ↔ ∀ j, (φ q.1 q.2 j).im = 0) ∧
      Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ q.1) q.2) ∧ ∀ v,
        (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ q.1) q.2 (J₀ q.1 q.2 v)) =
          Complex.I • (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ q.1) q.2 v)

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The threefold has **Maslov class zero**: `Ω` is a smooth complex volume form of `X` for the
almost complex structure `J`, without zeros, and real on the threefold. -/
structure IsRealVolumeForm (J : EndoField E X) (i : M → X)
    (Ω : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ) : Prop where
  contMDiff : ∀ a : Fin 3 → ∀ x : X, TangentSpace 𝓘(ℝ, E) x,
    (∀ k, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ fun x => (⟨x, a k x⟩ : TangentBundle 𝓘(ℝ, E) X)) →
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ fun x => Ω x fun k => a k x
  map_structure : ∀ x v, Ω x (Function.update v 0 (J x (v 0))) = Complex.I * Ω x v
  ne_zero : ∀ x, Ω x ≠ 0
  im_eq_zero : ∀ m, ∀ v : Fin 3 → EuclideanSpace ℝ (Fin 3),
    (Ω (i m) fun k => mfderiv (𝓡 3) 𝓘(ℝ, E) i m (v k)).im = 0

/-- The maps `w t` deform `u` through curves for the structures `J' t` near the time `t₀`. -/
def IsMotion (J' : ℝ → EndoField E X) (t₀ : ℝ) (u : BareMap (range i)) (w : ℝ → u.carrier → X) :
    Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : ℝ × u.carrier => w q.1 q.2) ∧
    w t₀ = u.toFun ∧ ∀ᶠ t in 𝓝 t₀, ∃ v : BareMap (range i), v.IsHolomorphic (fun _ => J' t) ∧
      ∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier, v.toFun ∘ e = w t

variable [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  (closes : C(Circle, OrientedFrameBundle o) → Prop)

section Weight

variable {T : Type} [TopologicalSpace T] {σ : T → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : T → EndoField E X}

/-- The solution `u` at the parameter `t` is regular and has **the weight** `w`: near it the
branches that it solves are frozen, and `w` is the sum of its signs for them, divided by the number
of all branches. -/
def HasWeight (Λ : Family σ J J₀ (range i)) (t : T) (u : BareMap (range i)) (w : ℚ) : Prop :=
  ∃ (J' : Fin Λ.number → T → EndoField E X) (ε : Fin Λ.number → ℤˣ), Λ.IsFrozenNear t u J' ∧
    (∃ k, u.IsHolomorphic (Λ.branch t u k)) ∧
    (∀ k, u.IsHolomorphic (Λ.branch t u k) → HasSignFor (J' k t) i closes u.toFun (ε k)) ∧
    w = (∑ᶠ (k) (_ : u.IsHolomorphic (Λ.branch t u k)), (ε k : ℤ) : ℤ) / Λ.number

/-- The solution `u` is clean, transverse to the chain `C`, and regular. -/
def IsGood [FiniteDimensional ℝ E] {J' : EndoField E X} {v : ∀ m : M, TangentSpace (𝓡 3) m}
    (C : FourChain J' i o v) (Λ : Family σ J J₀ (range i)) (t : T) (u : BareMap (range i)) : Prop :=
  IsClean E u ∧ C.IsTransverse u.toFun ∧ ∃ w, HasWeight closes Λ t u w

end Weight

end BareCurves
