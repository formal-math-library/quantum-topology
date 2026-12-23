/-
The phase of a charge on a reading of a surgery tube.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Algebra
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Gluing
import Canon.Bridge.Proofs.CGP.Torsion.PhaseDual.Meridian
import Canon.Other.Proofs.Lemmas.Knot.LinkingMatrixSymm

/-!
# The phase on a reading

A charge of the other part of the library on a reading of a surgery tube in space, related to the Chern
vector `c` of the conjugate structure by `k' = 2 - k` up to twice the image of the linking
matrix, gives the phase whose value is the discriminant function of `c`.

## Main results

* `Canon.surgeryQuadratic_reindex`: the quadratic function of a renumbered matrix.
* `Knot.Tube.SpaceReading.isSpincPhase`: the phase.
-/

open scoped Manifold ContDiff
open Matrix Metric Set

noncomputable section

namespace Canon

/-- The quadratic function of a charge does not depend on the numbering of the components. -/
theorem surgeryQuadratic_reindex {n m : ℕ} (f : Fin n ≃ Fin m) {B : Matrix (Fin n) (Fin n) ℤ}
    {B' : Matrix (Fin m) (Fin m) ℤ} (hB : ∀ i j, B' (f i) (f j) = B i j) (k : Fin m → ℤ)
    (a : Fin m → ℂ) :
    surgeryQuadratic B' (chernVectorOfCharge B' k) a =
      surgeryQuadratic B (chernVectorOfCharge B (k ∘ f)) (a ∘ f) := by
  have hs : ∀ i, chernVectorOfCharge B (k ∘ f) i = chernVectorOfCharge B' k (f i) := fun i => by
    show 1 - k (f i) + ∑ j, B i j = 1 - k (f i) + ∑ j, B' (f i) j
    rw [← f.sum_comp fun j => B' (f i) j]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => (hB i j).symm)
  have hd : ∑ i, ∑ j, a i / 2 * (B' i j : ℂ) * (a j / 2) =
      ∑ i, ∑ j, a (f i) / 2 * (B i j : ℂ) * (a (f j) / 2) := by
    rw [← f.sum_comp fun i => ∑ j, a i / 2 * (B' i j : ℂ) * (a j / 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← f.sum_comp fun j => a (f i) / 2 * (B' (f i) j : ℂ) * (a j / 2)]
    exact Finset.sum_congr rfl fun j _ => by rw [hB]
  have hl : ∑ i, a i / 2 * (chernVectorOfCharge B' k i : ℂ) =
      ∑ i, a (f i) / 2 * (chernVectorOfCharge B (k ∘ f) i : ℂ) := by
    rw [← f.sum_comp fun i => a i / 2 * (chernVectorOfCharge B' k i : ℂ)]
    exact Finset.sum_congr rfl fun i _ => by rw [hs]
  show -(_ + _) / 2 = -(_ + _) / 2
  rw [hd, hl]
  rfl

end Canon

namespace Knot.Tube.SpaceReading

open CGP.IsQuadraticLinkingValue

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Tube L}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M]

/-- **The phase of a charge on a reading.**  Its value is the discriminant function. -/
theorem isSpincPhase (S : T.SpaceReading) {o : Manifold.Orientation (𝓡 3) M}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o φ)
    {σ : Fin S.link.numComponents → ℝ × ℂ → M} {v : Canon.NonsingularVectorField 3 M}
    {k : Fin S.link.numComponents → ℤ}
    (hk : S.link.toLink.HasCharge o.toOther S.tube (φ ∘ S.toDiffeo.symm) σ v k)
    {cN : Canon.singularHomology 1 M →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {β : Fin n → ℂ}
    (ha : ∀ (j : Fin n) (μ : C(Circle, M)), (∀ z, μ z = φ (T j (0, (z : ℂ)))) →
      cN (Canon.loopHomologyClass μ) = ((2 * β j : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (hβ : ∀ i, ∃ l : ℤ, ∑ j, (framedLinkingMatrix T i j : ℂ) * (2 * β j) = 2 * l)
    {c d : Fin n → ℤ}
    (hc : ∀ i, 1 - c i + ∑ j, framedLinkingMatrix T j i =
      2 - k (S.index i) + 2 * (framedLinkingMatrix T *ᵥ d) i) :
    S.link.IsSpincPhase o.toOther S.tube (φ ∘ S.toDiffeo.symm) σ v k cN
      ((discriminantFunction (framedLinkingMatrix T) c β : ℂ) :
        ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
  refine ⟨S.hasTubeFramings, hk, fun i => 2 * β (S.index.symm i),
    S.isMeridianLift hφ (a := fun j => 2 * β j) ha, ?_⟩
  have hB : (framedLinkingMatrix T).IsSymm := Matrix.IsSymm.ext fun i j => by
    rw [← S.linkingMatrix_eq, ← S.linkingMatrix_eq]
    exact (Canon.SpatialFramedLink.isSymm_linkingMatrix S.link).apply _ _
  have key := coe_discriminantFunction_conj (a := fun j => 2 * β j) hB hβ
    (k := k ∘ S.index) (k' := fun i => 1 - c i + ∑ j, framedLinkingMatrix T j i) (c := c)
    (d := d) hc fun _ => rfl
  rw [Canon.surgeryQuadratic_reindex S.index S.linkingMatrix_eq k,
    show (fun i => 2 * β (S.index.symm i)) ∘ S.index = fun j => 2 * β j from
      funext fun j => by simp only [Function.comp_apply, Equiv.symm_apply_apply], ← key]
  refine congrArg _ (congrArg (discriminantFunction _ c) (funext fun i => ?_))
  ring

end Knot.Tube.SpaceReading
