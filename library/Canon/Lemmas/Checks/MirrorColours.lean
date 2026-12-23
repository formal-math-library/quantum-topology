/-
A colour and its mirror colour give the same quantum representation.
-/
import Canon.Lemmas.QuantumRep.Colour
import Canon.Lemmas.QuantumRep.Homomorphism

/-!
# Mirror colours

At a parameter `A` with `A ^ (2 * p) = 1` the colours `k` and `p - 2 - k` have the same scalar, so
a marked point may carry the one or the other: the operator spaces agree, and the mapping classes
act on them in the same way.  For odd `p` exactly one of the two colours is even.

## Main results

* `Checks.MirrorColours.exists_linearEquiv`: the general statement.
* `Checks.MirrorColours.exists_linearEquiv_one`: marked points of colour `1` and of colour `p - 3`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Checks.MirrorColours

open QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {P : Set S} {A : ℂˣ} {c : ConnectedComponents (I.boundary S) → ℕ} {d d' : S → ℕ}

omit [FiniteDimensional ℝ E] in
/-- The relations of the operator space depend on the scalars of the colours alone. -/
theorem relations_eq (o₃ : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ))
    (h : ∀ x ∈ P, peripheralValue (A : ℂ) (d x) = peripheralValue (A : ℂ) (d' x)) :
    relations o₃ A c d = relations o₃ A c d' := by
  have key : markedPointRelators o₃ A d = markedPointRelators o₃ A d' := by
    ext x
    constructor
    · rintro ⟨L, L', e, he, h₁, h₂, h₃, h₄, h₅, hx⟩
      exact ⟨L, L', e, he, h₁, h₂, h₃, h₄, h₅, by rw [hx, h _ he]⟩
    · rintro ⟨L, L', e, he, h₁, h₂, h₃, h₄, h₅, hx⟩
      exact ⟨L, L', e, he, h₁, h₂, h₃, h₄, h₅, by rw [hx, h _ he]⟩
  rw [relations, relations, key]

/-- **A colour and its mirror colour give the same representation.**  Let `A ^ (2 * p) = 1`, and
let two colourings of the marked points agree at each point up to `k ↦ p - 2 - k`.  Then the
operator spaces are isomorphic by a map that keeps the classes of links, and it commutes with the
mapping classes that preserve the colours. -/
theorem exists_linearEquiv [T2Space S] (o : Manifold.Orientation I S) {p : ℕ}
    (hA : (A : ℂ) ^ (2 * p) = 1) (hd : ∀ x ∈ P, d x = d' x ∨ d x + d' x + 2 = p) :
    ∃ Θ : OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o P A c d',
      (∀ L, Θ (OperatorSpace.mk o P A c d L) = OperatorSpace.mk o P A c d' L) ∧
      ∀ (φ : Surface.Mod o P) (hφ : PreservesColours d φ) (hφ' : PreservesColours d' φ) x,
        Θ (rep o P A c d φ hφ x) = rep o P A c d' φ hφ' (Θ x) := by
  have h : ∀ x ∈ P, peripheralValue (A : ℂ) (d x) = peripheralValue (A : ℂ) (d' x) := by
    intro x hx
    obtain h | h := hd x hx
    · rw [h]
    · have e : d x = p - 2 - d' x := by omega
      rw [e, peripheralValue_mirror hA (by omega)]
  let Θ : OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o P A c d' :=
    Submodule.quotEquivOfEq _ _ (relations_eq _ h)
  have hΘ (L) : Θ (OperatorSpace.mk o P A c d L) = OperatorSpace.mk o P A c d' L := rfl
  refine ⟨Θ, hΘ, fun φ hφ hφ' x => ?_⟩
  have e : rep o P A c d φ hφ = (Θ.trans (rep o P A c d' φ hφ')).trans Θ.symm :=
    rep_eq_of_isInducedBy hφ fun f hf L L' hL => by
      rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hΘ, rep_mk_of_shadow hφ' f hf hL, ← hΘ,
        LinearEquiv.symm_apply_apply]
  rw [e, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.trans_apply]

/-- **Marked points of colour `1` and of colour `p - 3`.**  At a parameter with `A ^ (2 * p) = 1`,
`3 ≤ p`, they give isomorphic operator spaces with the same action of all mapping classes; for odd
`p` the colour `p - 3` is even. -/
theorem exists_linearEquiv_one [T2Space S] (o : Manifold.Orientation I S) {p : ℕ} (hp : 3 ≤ p)
    (hA : (A : ℂ) ^ (2 * p) = 1) :
    ∃ Θ : OperatorSpace o P A c (fun _ => 1) ≃ₗ[ℂ] OperatorSpace o P A c fun _ => p - 3,
      (∀ L, Θ (OperatorSpace.mk o P A c _ L) = OperatorSpace.mk o P A c _ L) ∧
      ∀ (φ : Surface.Mod o P) x, Θ (rep o P A c (fun _ => 1) φ (fun _ _ _ _ => rfl) x) =
        rep o P A c (fun _ => p - 3) φ (fun _ _ _ _ => rfl) (Θ x) := by
  obtain ⟨Θ, h₁, h₂⟩ := exists_linearEquiv (P := P) (c := c) (d := fun _ => 1)
    (d' := fun _ => p - 3) o hA fun _ _ => Or.inr (by omega)
  exact ⟨Θ, h₁, fun φ x => h₂ φ _ _ x⟩

end Checks.MirrorColours
