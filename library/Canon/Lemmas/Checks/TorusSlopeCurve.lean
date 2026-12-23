/-
Every essential directed curve on the torus is isotopic to the curve of one coprime pair.
-/
import Canon.Lemmas.Port.Compare.OrientedIsotopy
import Canon.Lemmas.Port.Knot.CompanionTorus.TorusCurve
import Canon.Skein.Torus

/-!
# The oriented curves on the torus

For Frohman, Gelca and LoFaro a pair of coprime integers stands for an isotopy class of essential
embedded circles with a direction in the torus.  The library gives one such circle for each pair,
`Skein.torusSlopeCurve`.  Here it is shown that every essential embedded circle is isotopic, with
its direction, to exactly one of them.

## Main results

* `degree_eq`: the pair of a curve consists of its two winding numbers.
* `existsUnique_orientedAmbientIsotopic`: every essential oriented curve has exactly one pair.
-/

open Set Topology

namespace Checks.TorusSlopeCurve

open Knot Skein

/-- The curve of a coprime pair as a continuous map. -/
noncomputable def slopeMap {p q : ℤ} (h : IsCoprime p q) : C(Circle, Circle × Circle) :=
  ⟨torusSlopeCurve p q h, (continuous_zpow p).prodMk (continuous_zpow q)⟩

/-- The pair of a curve consists of its two winding numbers. -/
theorem degree_eq {γ : C(Circle, Circle × Circle)} {p q : ℤ} {h : IsCoprime p q}
    (hγ : OrientedAmbientIsotopic γ (torusSlopeCurve p q h)) :
    Circle.degree (ContinuousMap.fst.comp γ) = p ∧
      Circle.degree (ContinuousMap.snd.comp γ) = q := by
  obtain ⟨g, θ, ⟨F⟩, hθ, he⟩ := hγ
  have h₁ : γ.Homotopic ((g : C(Circle × Circle, Circle × Circle)).comp γ) :=
    ContinuousMap.Homotopic.comp ⟨F.toHomotopy⟩ (.refl γ)
  have h₂ : ((g : C(Circle × Circle, Circle × Circle)).comp γ) = (slopeMap h).comp θ :=
    ContinuousMap.ext he
  have h₃ : γ.Homotopic (slopeMap h) := h₁.trans (h₂ ▸ (ContinuousMap.Homotopic.refl _).comp hθ)
  exact ⟨(Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl _).comp h₃)).trans
      (Circle.degree_zpow p),
    (Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl _).comp h₃)).trans
      (Circle.degree_zpow q)⟩

/-- An oriented simple closed curve on the torus that is not null-homotopic is isotopic, with its
direction, to the curve of exactly one coprime pair. -/
theorem existsUnique_orientedAmbientIsotopic {γ : C(Circle, Circle × Circle)}
    (hγ : Function.Injective γ) (hn : ¬ γ.Nullhomotopic) :
    ∃! v : {v : ℤ × ℤ // IsCoprime v.1 v.2},
      OrientedAmbientIsotopic γ (torusSlopeCurve v.1.1 v.1.2 v.2) := by
  refine existsUnique_of_exists_of_unique ?_ fun v w hv hw => Subtype.ext (Prod.ext
    ((degree_eq hv).1.symm.trans (degree_eq hw).1) ((degree_eq hv).2.symm.trans (degree_eq hw).2))
  obtain ⟨q, p, hqp, g, hg, hr⟩ := Port.exists_areAmbientIsotopic_torusCurve
    (C := range γ) ⟨γ, γ.continuous.isClosedEmbedding hγ |>.isEmbedding, rfl, hn⟩
  have h : IsCoprime p q := hqp.symm
  have hσ : IsEmbedding (slopeMap h) :=
    ((slopeMap h).continuous.isClosedEmbedding (torusSlopeCurve p q h).injective).isEmbedding
  have hgγ : IsEmbedding (g ∘ γ) :=
    g.isEmbedding.comp (γ.continuous.isClosedEmbedding hγ).isEmbedding
  have hrange : range (g ∘ γ) = range (slopeMap h) := (range_comp g γ).trans hr
  let φ : Circle ≃ₜ Circle := hgγ.toHomeomorph.trans
    ((Homeomorph.setCongr hrange).trans hσ.toHomeomorph.symm)
  have hφ (z : Circle) : g (γ z) = torusSlopeCurve p q h (φ z) :=
    (congrArg Subtype.val (hσ.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr hrange (hgγ.toHomeomorph z)))).symm
  rcases Circle.degree_homeomorph φ with h₁ | h₁
  · exact ⟨⟨(p, q), h⟩, g, φ, hg.isotopicB, Circle.homotopic_id_of_degree_eq_one h₁, hφ⟩
  · refine ⟨⟨(-p, -q), h.neg_neg⟩, g, φ.trans (Homeomorph.inv Circle), hg.isotopicB,
      Circle.homotopic_id_of_degree_eq_one ?_, fun z => (hφ z).trans ?_⟩
    · have hinv : Circle.degree ⟨fun z : Circle => z ^ (-1 : ℤ), continuous_zpow (-1)⟩ = -1 :=
        Circle.degree_zpow (-1)
      have hcomp : ((φ.trans (Homeomorph.inv Circle) : Circle ≃ₜ Circle) : C(Circle, Circle)) =
          (⟨fun z : Circle => z ^ (-1 : ℤ), continuous_zpow (-1)⟩ : C(Circle, Circle)).comp φ :=
        ContinuousMap.ext fun z => (zpow_neg_one (φ z)).symm
      rw [hcomp, Circle.degree_comp, hinv, h₁]
      rfl
    · have h₂ (n : ℤ) : φ z ^ n = (φ z)⁻¹ ^ (-n) := by rw [inv_zpow', neg_neg]
      exact Prod.ext (h₂ p) (h₂ q)

end Checks.TorusSlopeCurve
