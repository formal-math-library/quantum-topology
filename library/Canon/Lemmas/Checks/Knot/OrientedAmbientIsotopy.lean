/-
Ambient isotopy of oriented links as a homotopy through homeomorphisms.
-/
import Canon.Knot.OrderedLinkAmbient
import Canon.Lemmas.Knot.LinkAmbientOrient

/-!
# Ambient isotopy of oriented links in Purcell's form

In Purcell's Definition 0.2 an ambient isotopy from `K₁` to `K₂` is a homotopy through
homeomorphisms `h t` of the ambient space with `h 0 (K₁) = K₁` and `h 1 (K₁) = K₂`; the first
homeomorphism need not be the identity.  `Knot.OrientedLinkAmbientIsotopic` starts at the identity.
For oriented links the two agree when `h 0` carries the link to itself with its orientation.

Hass, Lagarias and Pippenger identify a knot with its image, without an orientation.  For links
with numbered components the relation of the images is `Knot.OrderedLinkAmbientIsotopic` up to the
directions of the components.

## Main results

* `Checks.CarriesLink g γ γ'`: the map `g` carries the oriented link `γ` onto `γ'`.
* `Checks.orientedLinkAmbientIsotopic_iff_exists_homotopy`: the form of Definition 0.2.
* `Checks.exists_image_eq_iff_exists_flip`: ambient isotopy of the images of numbered components.
-/

open Knot

namespace Checks

variable {M : Type*} [TopologicalSpace M] {l : ℕ}

/-- The map `g` carries the oriented link `γ` onto the oriented link `γ'`: up to the order of the
components, it carries each circle of `γ` onto one of `γ'`, run in the same direction. -/
def CarriesLink (g : M → M) (γ γ' : Fin l → ℝ → M) : Prop :=
  ∃ (σ : Equiv.Perm (Fin l)) (θ : Fin l → ℝ ≃o ℝ),
    (∀ i t, θ i (t + 2 * Real.pi) = θ i t + 2 * Real.pi) ∧ ∀ i t, g (γ i t) = γ' (σ i) (θ i t)

/-- **Definition 0.2 for oriented links.** Two oriented links are ambient isotopic exactly if there
is a homotopy through homeomorphisms of the ambient space whose first stage carries the first link
onto itself and whose last stage carries it onto the second one. -/
theorem orientedLinkAmbientIsotopic_iff_exists_homotopy {γ γ' : Fin l → ℝ → M} :
    OrientedLinkAmbientIsotopic γ γ' ↔ ∃ h : C(M × unitInterval, M),
      (∀ t, IsHomeomorph fun x => h (x, t)) ∧ CarriesLink (fun x => h (x, 0)) γ γ ∧
        CarriesLink (fun x => h (x, 1)) γ γ' := by
  constructor
  · rintro ⟨g, σ, θ, hg, hθ, h⟩
    obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopic_iff.1 hg
    exact ⟨⟨fun p => F (p.2, p.1), by fun_prop⟩, hF, ⟨1, fun _ => OrderIso.refl ℝ, fun _ _ => rfl,
      fun i t => h0 (γ i t)⟩, σ, θ, hθ, fun i t => (h1 (γ i t)).trans (h i t)⟩
  · rintro ⟨h, hh, ⟨σ, θ, hθ, h0⟩, σ', θ', hθ', h1⟩
    let e : unitInterval → M ≃ₜ M := fun t => (hh t).homeomorph
    have he : (e 0).IsotopicB (e 1) := Homeomorph.isotopic_iff.2
      ⟨⟨fun p => h (p.2, p.1), by fun_prop⟩, fun _ => rfl, fun _ => rfl, hh⟩
    refine ⟨(e 0).symm.trans (e 1), σ.symm.trans σ',
      fun i => (θ (σ.symm i)).symm.trans (θ' (σ.symm i)), ?_, fun i t => ?_, fun i t => ?_⟩
    · have := (Homeomorph.IsotopicB.refl (e 0).symm).trans_homeomorph he
      rwa [Homeomorph.symm_trans_self] at this
    · exact (congrArg _ (Circle.orderIso_symm_add_two_pi (hθ (σ.symm i)) t)).trans (hθ' _ _)
    · have h2 : (e 0).symm (γ i t) = γ (σ.symm i) ((θ (σ.symm i)).symm t) := by
        rw [Homeomorph.symm_apply_eq]
        refine (Eq.trans (h0 _ _) ?_).symm
        rw [Equiv.apply_symm_apply, OrderIso.apply_symm_apply]
      exact (congrArg (e 1) h2).trans (h1 _ _)

/-- **Links identified with their images.** Let `γ` and `γ'` be families of closed curves without
double points in a Hausdorff space.  A homeomorphism isotopic to the identity carries the image of
each `γ i` onto that of `γ' i` exactly if `γ` is ambient isotopic, as an ordered oriented link, to
`γ'` with some of its components reversed. -/
theorem exists_image_eq_iff_exists_flip [T2Space M] {γ γ' : Fin l → ℝ → M}
    (hc : ∀ i, Continuous (γ i)) (hp : ∀ i, Function.Periodic (γ i) (2 * Real.pi))
    (hi : ∀ i s t, γ i s = γ i t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hc' : ∀ i, Continuous (γ' i)) (hp' : ∀ i, Function.Periodic (γ' i) (2 * Real.pi))
    (hi' : ∀ i s t, γ' i s = γ' i t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    (∃ g : M ≃ₜ M, (Homeomorph.refl M).IsotopicB g ∧
        ∀ i, g '' Set.range (γ i) = Set.range (γ' i)) ↔
      ∃ ε : Fin l → Bool,
        OrderedLinkAmbientIsotopic γ fun i t => γ' i (Link.flip (ε i) t) := by
  constructor
  · rintro ⟨g, hg, h⟩
    have key := fun i => Circle.exists_orderIso_flip_of_range_eq (g.continuous.comp (hc i)) (hc' i)
      ((hp i).comp g) (hp' i) (fun s t e => hi i s t (g.injective e)) (hi' i)
      ((Set.range_comp g (γ i)).trans (h i))
    choose ε θ hθ h using key
    exact ⟨ε, g, θ, hg, hθ, h⟩
  · rintro ⟨ε, g, θ, hg, -, h⟩
    refine ⟨g, hg, fun i => ?_⟩
    have hflip : Function.Surjective (Link.flip (ε i)) := fun t =>
      ⟨Link.flip (ε i) t, Link.flip_flip _ t⟩
    rw [← Set.range_comp, show g ∘ γ i = γ' i ∘ Link.flip (ε i) ∘ θ i from funext (h i),
      (hflip.comp (θ i).surjective).range_comp]

end Checks
