/-
The uniqueness of the pseudo-Anosov structure of a mapping class: proof.
-/
import Canon.Bridge.Proofs.Surface.FlatCover.SmallSphere
import Canon.Lemmas.FurtherTheorems.Covering.TotalSpace
import Canon.Lemmas.FurtherTheorems.PseudoAnosov.Cover
import Canon.Lemmas.FurtherTheorems.PseudoAnosov.Inverse
import Canon.FurtherTheorems.PseudoAnosov.Proofs.Cover
import Canon.FurtherTheorems.PseudoAnosov.Proofs.Descent
import Canon.FurtherTheorems.PseudoAnosov.Statements

/-!
# Uniqueness of the pseudo-Anosov structure: proof

The squares of the inverses of the two maps lift to one universal cover, where they act in the same
way on the deck group.  There the flat structures of the two pairs of foliations are stretched by the
same factor, and a homeomorphism which commutes with the deck group carries one to the other.  It
covers a homeomorphism of the surface isotopic to the identity.

* `FurtherTheorems.PseudoAnosov.eq_and_isIsotopicUpToScaling_proved`
-/

open Surface

namespace FurtherTheorems.PseudoAnosov

/-- **Uniqueness of the pseudo-Anosov structure.**

Route: departure from the survey, which quotes the theorem: the lifts `Φ`, `Ψ` of the squares of the
inverses of the two maps (`exists_lifts`) stretch the lifted flat structures (`exists_flatCover`);
the maps `Φ ^ n ∘ Ψ ^ (-n)` converge in the transverse measures, up to one factor
(`IsStretchPair.factor_eq`, `IsStretchPair.exists_approximates`), and give a homeomorphism of the
cover (`IsStretchPair.exists_homeomorph`), which descends (`isIsotopicUpToScaling_of_lift`) to a
homeomorphism isotopic to the identity by the theorem of Baer (`exists_cover`). -/
theorem eq_and_isIsotopicUpToScaling_proved {S Sbar : Type} [TopologicalSpace S]
    [TopologicalSpace Sbar] {ι : S → Sbar} {F F' : Surface.TransverseMeasuredFoliations ι}
    {f g : S ≃ₜ S} {c c' : ℝ} (hf : IsPseudoAnosovWith F f c) (hg : IsPseudoAnosovWith F' g c')
    (hfg : g.IsotopicB f) :
    c = c' ∧ IsIsotopicUpToScaling F F' := by
  obtain ⟨⟨γ, n, hS⟩, hc, hF⟩ := hf
  obtain ⟨-, hc', hF'⟩ := hg
  replace hF := isStretchedBy_symm (inv_ne_zero (zero_lt_one.trans hc).ne') hF
  replace hF' := isStretchedBy_symm (inv_ne_zero (zero_lt_one.trans hc').ne') hF'
  rw [inv_inv] at hF hF'
  replace hfg := isotopicB_symm hfg
  obtain ⟨_⟩ := nonempty_chartedSpace hS
  have hgn : ¬ (γ = 0 ∧ n ≤ 2) := by
    rintro ⟨rfl, hn⟩
    exact IsPuncturedSurface.not_isStretchedBy_of_sphere hn hS hc hF
  obtain ⟨X, _, G, _, _, _, p, hp, hiso⟩ := exists_cover hS hgn
  have : T2Space S := hS.isOfType.t2Space
  have := hS.isOfType.locallyPathConnectedSpace
  have := hp.toContinuousConstSMul
  have := Covering.t2Space hp.isCoveringMap
  have : LocallyPathConnectedSpace X := hp.isCoveringMap.locallyPathConnectedSpace
  obtain ⟨Φ, Ψ, θ, hΦ, hΨ, hΦθ, hΨθ⟩ := exists_lifts hp (hfg.trans_homeomorph hfg)
  obtain ⟨D, hD, P, h1, h2⟩ := exists_flatCover hp hS hgn hc' hF' hΦ hΦθ
  obtain ⟨D', hD', P', h1', h2'⟩ := exists_flatCover hp hS hgn hc hF hΨ hΨθ
  have hpair : IsStretchPair D D' Φ Ψ θ (c' ^ 2) (c ^ 2) :=
    ⟨P, P', one_lt_pow₀ hc' two_ne_zero, one_lt_pow₀ hc two_ne_zero, h1, h2, h1', h2'⟩
  obtain ⟨H, a, b, ha, hb, hH, haff, hpoint⟩ := hpair.exists_homeomorph
  obtain ⟨h, hh⟩ := FareySet.IdealTriangulation.exists_homeomorph_comp_eq hp H hH
  have hh' : ∀ x, p (H x) = h (p x) := fun x => (hh x).symm
  exact ⟨(sq_eq_sq₀ (by linarith) (by linarith)).1 hpair.factor_eq.symm,
    isIsotopicUpToScaling_of_lift hp.isCoveringMap hp.surjective hD hD' ha hb hh'
      (hiso H h hH hh') hpoint haff⟩

end FurtherTheorems.PseudoAnosov
