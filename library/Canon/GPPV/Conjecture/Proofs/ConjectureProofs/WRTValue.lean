/-
The invariant of a rational homology sphere at the root `-exp (π i / 2k)`.
-/
import Canon.Bridge.Proofs.WRT.Manifold
import Canon.GPPV.Conjecture.Proofs.ConjectureProofs.LinkingFormFacts
import Canon.GPPV.Conjecture.Proofs.ConjectureProofs.Setup
import Canon.WRT.Invariant

/-!
# The invariant of a rational homology sphere at `-exp (π i / 2k)`

At this root the invariant of level `k` has exactly one value.  At level two the Kirby colour is
the empty colour and the value is `1`.

## Main results

* `ConjectureProofs.GPPV.existsUnique_value`
* `ConjectureProofs.GPPV.value_two_eq_one`, `ConjectureProofs.GPPV.value_two_im`
-/

noncomputable section

open Function Metric Polynomial
open scoped Manifold ContDiff Matrix

namespace ConjectureProofs.GPPV

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- The root `exp (π i / 2k)` as a unit. -/
def fourthRoot (k : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (Real.pi * Complex.I / (2 * k))) (Complex.exp_ne_zero _)

/-- The root `exp (π i / 2k)` is a primitive `4k`-th root of unity. -/
theorem isPrimitiveRoot_fourthRoot {k : ℕ} (hk : 1 ≤ k) :
    IsPrimitiveRoot ((fourthRoot k : ℂˣ) : ℂ) (4 * k) := by
  rw [fourthRoot, Units.val_mk0, show (Real.pi : ℂ) * Complex.I / (2 * k) =
    2 * Real.pi * Complex.I / (4 * k : ℕ) by push_cast; field_simp; ring]
  exact Complex.isPrimitiveRoot_exp _ (by omega)

/-- The variable `-exp (π i / 2k)` is the negative of that root and has the same order. -/
theorem root_facts {k : ℕ} (hk : 1 ≤ k) {u : ℂˣ}
    (hu : (u : ℂ) = -Complex.exp (Real.pi * Complex.I / (2 * k))) :
    u = -fourthRoot k ∧ IsPrimitiveRoot (u : ℂ) (4 * k) := by
  have h : u = -fourthRoot k := Units.ext (by rw [hu, Units.val_neg, fourthRoot, Units.val_mk0])
  refine ⟨h, ?_⟩
  rw [h, show 4 * k = 2 * (2 * k) by ring]
  exact Canon.LinkDiagram.isPrimitiveRoot_neg (isPrimitiveRoot_fourthRoot hk) hk

/-- **The invariant has exactly one value.** -/
theorem existsUnique_value (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M)
    (o : Manifold.Orientation (𝓡 3) M) {k : ℕ} (hk : 2 ≤ k) {u : ℂˣ}
    (hu : (u : ℂ) = -Complex.exp (Real.pi * Complex.I / (2 * k))) :
    ∃! τ, WRT.IsValue k u M o τ := by
  let B : BordismB.ClosedOrientedManifold 3 := { carrier := M, orientation := o }
  have : ConnectedSpace B.carrier := hM.2.2.2.2.1
  rw [(root_facts (by omega) hu).1]
  exact WRT.existsUnique_isValue (Or.inr ⟨hk, isPrimitiveRoot_fourthRoot (by omega)⟩) B

open Canon.Skein Canon.Skein.SpaceBracket in
/-- The colour one on every component has the bracket of the empty link. -/
theorem threadValue_one (A : ℂˣ) (K : Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    threadValue A K (fun _ => (1 : ℂ[X])) = 1 := by
  have h0 : (K.parallel fun _ => 0).numComponents = 0 := by
    obtain ⟨-, -, -, -, -, f, -⟩ := K.isParallelCopies_parallel fun _ => 0
    simpa using Fintype.card_congr f
  rw [threadValue_eq_sum_of_subset A K _ (s := fun _ => {0}) fun _ => by
    rw [← C_1]; exact support_C_subset 1, Fintype.piFinset_singleton, Finset.sum_singleton]
  simp [linkValue_of_numComponents_eq_zero A h0]

omit [T2Space M] [CompactSpace M] in
/-- At any root the value of level two is `1`. -/
theorem value_two_eq_one {o : Manifold.Orientation (𝓡 3) M} {u : ℂˣ} {τ : ℂ}
    (h : WRT.IsValue 2 u M o τ) : τ = 1 := by
  obtain ⟨n, L, -, hv⟩ := h
  rcases hv with ⟨h2, -⟩ | ⟨-, P, o', f, hP, rfl⟩
  · omega
  obtain ⟨F, e, D, -, -, hD, hsum, -, -⟩ := WRT.exists_colouredSum_and_inertia_eq hP
  have hstab : ∀ ε : ℤ, WRT.colouredStabilizer u (Finset.range 1) ε = 1 := fun ε => by
    simp [WRT.colouredStabilizer, WRT.twistedColor, WRT.twistFactor]
  have hone : WRT.colouredSum u (Finset.range 1) P o' f = 1 := by
    rw [hsum, hD.bracketEval_kirbyBracket_eq]
    have hΩ : (∑ i : Fin 1, Canon.bracketEval u (Canon.unknotColourValue i) •
        Chebyshev.S ℂ ((i : ℕ) : ℤ)) = 1 := by
      simp [Canon.unknotColourValue]
    rw [hΩ]
    exact threadValue_one u F.toFramedLink
  rw [WRT.diagramInvariant, if_neg (by norm_num)]
  rw [show (2 : ℕ) - 1 = 1 from rfl, hone, hstab, hstab, one_pow, one_pow, mul_one, div_one]

omit [T2Space M] [CompactSpace M] in
/-- **The value of level two is real.** -/
theorem value_two_im {o : Manifold.Orientation (𝓡 3) M} {u : ℂˣ} {τ : ℂ}
    (h : WRT.IsValue 2 u M o τ) : τ.im = 0 := by
  rw [value_two_eq_one h, Complex.one_im]

end ConjectureProofs.GPPV

end
