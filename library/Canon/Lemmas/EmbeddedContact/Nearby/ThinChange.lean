/-
Contact forms and almost complex structures changed in thin tubes about closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Framed
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Structure

/-!
# Changes in thin tubes

Near finitely many closed orbits of a contact form with a compatible almost complex structure we
change both, in tubes of radius `δ`.  The short closed orbits stay the same, the linearised flow
along them stays in a given family of nondegenerate flows, and there are still holomorphic discs
across the orbits.

## Main definitions

* `EmbeddedContact.IsThinChange o α J L T Ψ B G r C δ α' X'`: these changes.
-/

open FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The contact form `α'` and the structure `X'` differ from `α` and `J` only in the tubes `Ψ i` of
radius `δ`, and not much there.  The linearised flow along the orbit `i`, of period `T i`, is one of
the flows `B i`, and the discs across it are near those of `G i`. -/
structure IsThinChange (o : Manifold.Orientation (𝓡 3) M)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) (L : ℝ) {ι : Type*} (T : ι → ℝ)
    (Ψ : ι → ℝ × ℂ → M) (B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ) (G : ι → ℝ × ℂ → ℝ × ℝ × ℂ) (r C δ : ℝ)
    (α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (X' : M → ℝ × Space →L[ℝ] ℝ × Space) :
    Prop extends IsTubeChange Ψ C C δ (complexStructure α J) X' where
  isContactForm : Manifold3.IsContactForm o α'
  isTamedStructure : IsTamedStructure α' X'
  isReebOrbit_iff (γ : ℝ → M) (T' : ℝ) : T' < L →
    (Manifold3.IsReebOrbit α' γ T' ↔ Manifold3.IsReebOrbit α γ T')
  form_eq (x : M) : (∀ i, x ∉ Ψ i '' {p | ‖p.2‖ < δ}) → α' x = α x
  abs_sub_le (i : ι) (p w w' : ℝ × ℂ) : ‖p.2‖ < δ →
    let D : ℝ × ℂ →L[ℝ] Space := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) p
    |α' (Ψ i p) (fun _ => D w) - α (Ψ i p) (fun _ => D w)| ≤ C * δ * ‖w‖ ∧
      |Manifold.extDeriv (𝓡 3) α' (Ψ i p) ![D w, D w'] -
        Manifold.extDeriv (𝓡 3) α (Ψ i p) ![D w, D w']| ≤ C * δ * (‖w‖ * ‖w'‖)
  exists_eq (i : ι) : ∃ τ : ℝ, ∀ t w,
    (fderiv ℝ (tubeStructure X' (Ψ i)) (t, 0) (0, w) (0, 1, 0)).2.2 = B i (τ, t) w
  exists_hasNormalDiscs (i : ι) : ∃ G', Flat.HasNormalDiscs (tubeStructure X' (Ψ i)) (T i) r C G' ∧
    ∀ p, ‖G' p - G i p‖ ≤ δ

end EmbeddedContact
