import Canon.Geometry.Manifold.RiemannSurface.OpenClosed

open Set Topology Filter CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace CappedOpenClosedSurface

variable {cIn cOut oIn oOut : ℕ} (S T : CappedOpenClosedSurface cIn cOut oIn oOut)

/-- The components that are discs or annuli with only free boundary (infinite automorphisms).
See more: Costello, TCFTs and Calabi–Yau categories, §3, unnumbered.
Catalogue: qt-con-stability-caveat-and-identity-morphism-fix-for-m. -/
def degenerateLocus : Set S.carrier :=
  {x | Surface.HasGenus (connectedComponent x) 0 ∧
    Nat.card {i // S.coords.point i ∈ connectedComponent x} ∈ ({1, 2} : Set ℕ) ∧
    ∀ i, S.coords.point i ∈ connectedComponent x → i ∉ range S.closed ∧ ∀ o, S.openHole o ≠ i}

/-- `Σ` is an annulus with closed boundaries `1 → 1` or a disc with open boundaries `1 → 1`.
See more: Costello, TCFTs and Calabi–Yau categories, §3, unnumbered.
Catalogue: qt-con-stability-caveat-and-identity-morphism-fix-for-m. -/
def _root_.OpenClosedRiemannSurface.IsIdentityShape : Prop :=
  Surface.HasGenus S.carrier 0 ∧ ((cIn, cOut, oIn, oOut) = (1, 1, 0, 0) ∧ S.holes = 2 ∨
    (cIn, cOut, oIn, oOut) = (0, 0, 1, 1) ∧ S.holes = 1)

end CappedOpenClosedSurface

/-- `f` has a smooth lift `F : ℝ → ℝ`, `f (e^{it}) = e^{iF(t)}`, with `F' > 0`: `f` preserves the
orientation of `S¹`.
See more: Costello, TCFTs and Calabi–Yau categories, §3, unnumbered.
Catalogue: qt-con-stability-caveat-and-identity-morphism-fix-for-m. -/
def Circle.HasPositiveLift (f : Circle → Circle) : Prop :=
  ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ t, 0 < deriv F t) ∧ ∀ t, f (Circle.exp t) = Circle.exp (F t)

/-- `Diff⁺(S¹)` (the thin annuli): the orientation-preserving smooth diffeomorphisms of the Lie
group `Circle` (Mathlib's `Diffeomorph`), those with a lift `F' > 0`. The same condition is asked
of `f⁻¹` (for a diffeomorphism it follows from the one on `f`), so that inverses stay in the set.
See more: Costello, TCFTs and Calabi–Yau categories, §3, unnumbered.
Catalogue: qt-con-stability-caveat-and-identity-morphism-fix-for-m. -/
abbrev CircleDiffeoPlus : Type :=
  {f : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle // Circle.HasPositiveLift f ∧ Circle.HasPositiveLift f.symm}

/-- `Diff⁺(S¹)` is a group under composition, `f * g = f ∘ g`.
See more: Costello, TCFTs and Calabi–Yau categories, §3, unnumbered.
Catalogue: qt-con-stability-caveat-and-identity-morphism-fix-for-m. -/
instance : Group CircleDiffeoPlus :=
  have comp : ∀ {f g : Circle → Circle}, Circle.HasPositiveLift f → Circle.HasPositiveLift g →
      Circle.HasPositiveLift (f ∘ g) := by
    rintro f g ⟨F, hF, hF', hFf⟩ ⟨G, hG, hG', hGg⟩
    refine ⟨F ∘ G, hF.comp hG, fun t => ?_, fun t => by simp only [Function.comp_apply, hGg, hFf]⟩
    have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by
      simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true]
    rw [deriv_comp t (hF.differentiable h0 (G t)) (hG.differentiable h0 t)]
    have := hF' (G t)
    have := hG' t
    positivity
  have one : Circle.HasPositiveLift id :=
    ⟨id, contDiff_id, fun t => by simp only [deriv_id', zero_lt_one], fun _ => rfl⟩
  { mul := fun f g => ⟨g.1.trans f.1, comp (g := g.1) f.2.1 g.2.1, comp (g := f.1.symm) g.2.2 f.2.2⟩
    one := ⟨Diffeomorph.refl _ _ _, one, one⟩
    inv := fun f => ⟨f.1.symm, f.2.2, f.2.1⟩
    mul_assoc := fun _ _ _ => Subtype.ext (Diffeomorph.ext fun _ => rfl)
    one_mul := fun _ => Subtype.ext (Diffeomorph.ext fun _ => rfl)
    mul_one := fun _ => Subtype.ext (Diffeomorph.ext fun _ => rfl)
    inv_mul_cancel := fun f => Subtype.ext (Diffeomorph.ext fun x => f.1.symm_apply_apply x) }

