/-
Lemmas only: the rectangles of the pairs of a thin slide of a based diagram count units.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.ThinSlidePairs
import Canon.Lemmas.FloerApplications.Based.Isotopy.RectangleClasses
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.Proofs.BigonUnit
import Canon.Lemmas.FloerApplications.Signs.Marked.UpdatedPair
import Canon.Lemmas.FloerApplications.Signs.Slide.RectanglePicture

/-!
# The units of the pairs of a thin slide on a based diagram

The rectangle of two crossings with the kept circle has index one and lies in the picture of the
strip, off the basepoints and off a witness, so the signed hat differential has a unit between its
two generators (Ozsváth and Szabó, Section 9.2).

## Main results

* `FarFloer.Based.hasThinSlidePairs`: the units on the pairs of thin slides.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis SymmetricProductSpace
open FloerAnalysis.Isotopy (IsCircleWitness)
open FarFloer.Based.Isotopy (withCircles)
open FarFloer.Signs (IsStraightRectangle exists_rectanglePicture points_mk_update_pair)
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Based

/-- **The pairs of a thin slide of a based diagram carry units.** -/
theorem hasThinSlidePairs : HasThinSlidePairs := by
  intro D K B a ha Tw hcore hx hwK hTK _ haA _
  obtain ⟨lev, N, hN, hinj, ν₀, hν₀, hpicture⟩ := exists_rectanglePicture B
    (withCircles ha hcore hx).isCurveFamily_lower ha.isSmoothEmbedding hx haA
  refine ⟨N, fun u v => lev u < lev v, hN, fun u hu v hv huv =>
    ⟨fun h => h.asymm, fun h => (not_lt.1 h).lt_of_ne fun e => huv (hinj hu hv e)⟩, ?_⟩
  intro Q Kw circ lo hi ch q _
  refine ⟨ν₀, hν₀, fun ν hν => ?_⟩
  filter_upwards [hpicture ν hν] with η ⟨_, φ, β, L, hφ, hwin, hL, hlow, hupp, hends, hlev⟩
  intro T T' H hc hac hwit A
  have : Finite (withCircles ha hc hac).Generator :=
    (withCircles ha hc hac).finite_generator
  have hev : ∀ y y' : ↥(univ : Set (withCircles ha hc hac).Generator),
      ∀ᶠ (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
        𝓝[{J | A.IsPath J}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
        HasOrbitSigns A J → ∀ o : Systems A,
          (∃ (r : Fin D.d → D.Surface) (j₀ j₁ : Fin D.d), j₀ ≠ j₁ ∧
            r j₀ ∈ circleSet a ∩ range (B.coreCurve B.kept) ∧
            r j₁ ∈ circleSet a ∩ range (B.coreCurve B.kept) ∧ lev (r j₀) < lev (r j₁) ∧
            y.1.1 = mk (update (T ∘ r) j₀ (T' (r j₀))) ∧
            y'.1.1 = mk (update (T ∘ r) j₁ (T' (r j₁)))) →
          IsUnit (hatSigned o J (Finsupp.single y 1) y') := by
    intro y y'
    by_cases h : ∃ (r : Fin D.d → D.Surface) (j₀ j₁ : Fin D.d), j₀ ≠ j₁ ∧
        r j₀ ∈ circleSet a ∩ range (B.coreCurve B.kept) ∧
        r j₁ ∈ circleSet a ∩ range (B.coreCurve B.kept) ∧ lev (r j₀) < lev (r j₁) ∧
        y.1.1 = mk (update (T ∘ r) j₀ (T' (r j₀))) ∧
        y'.1.1 = mk (update (T ∘ r) j₁ (T' (r j₁)))
    swap
    · exact Eventually.of_forall fun J _ _ h' => absurd h' h
    obtain ⟨r, j₀, j₁, hne, h₀, h₁, hlt, hy, hy'⟩ := h
    obtain ⟨hl₀, hT₀⟩ := hlev _ h₀
    obtain ⟨hl₁, hT₁⟩ := hlev _ h₁
    obtain ⟨hT₀, hT₀'⟩ := hT₀ _ _ _ _ T T' H
    obtain ⟨hT₁, hT₁'⟩ := hT₁ _ _ _ _ T T' H
    have hI₀ := hL _ hl₀
    have hI₁ := hL _ hl₁
    have hbox : Icc (lev (r j₀)) (lev (r j₁)) ×ℂ Icc (0 : ℝ) 1 ⊆
        Ioo (-β) β ×ℂ Ioo (-1 : ℝ) 2 := fun w hw =>
      ⟨⟨hI₀.1.trans_le hw.1.1, hw.1.2.trans_lt hI₁.2⟩, by linarith [hw.2.1], by linarith [hw.2.2]⟩
    have hIcc : ∀ x ∈ Icc (lev (r j₀)) (lev (r j₁)), x ∈ Ioo (-β) β := fun x hx =>
      ⟨hI₀.1.trans_le hx.1, hx.2.trans_lt hI₁.2⟩
    have P : IsStraightRectangle (withCircles ha hc hac).lower (withCircles ha hc hac).upper φ
        (Ioo (-β) β ×ℂ Ioo (-1 : ℝ) 2) L (lev (r j₀)) (lev (r j₁)) B.kept B.slid :=
      ⟨hφ, hbox, hl₀, hl₁, hlt, hlow, hupp, fun x hx => (hends x (hIcc x hx)).1,
        fun x hx => (hends x (hIcc x hx)).2, B.kept_ne⟩
    set R₀ := ((Finset.univ.erase j₀).erase j₁).val.map (T ∘ r) with hR₀
    have hpy : points y.1.1 = φ (lev (r j₁) : ℂ) ::ₘ φ ((lev (r j₀) : ℂ) + Complex.I) ::ₘ R₀ := by
      rw [hy, points_mk_update_pair _ hne, Multiset.cons_swap, comp_apply, hT₁, hT₀']
    have hpy' :
        points y'.1.1 = φ (lev (r j₀) : ℂ) ::ₘ φ ((lev (r j₁) : ℂ) + Complex.I) ::ₘ R₀ := by
      rw [hy', points_mk_update_pair _ hne.symm, Finset.erase_right_comm, Multiset.cons_swap,
        comp_apply, hT₀, hT₁']
    obtain ⟨⟨ψ, hψ, hμ⟩, hpoly⟩ := exists_rectangleClass_one P hpy hpy'
    have hoff : ∀ p ∈ K, p ∉ φ '' (Ioo (lev (r j₀)) (lev (r j₁)) ×ℂ Ioo (0 : ℝ) 1) := by
      rintro p hp ⟨w, hw, rfl⟩
      exact disjoint_left.1 B.disjoint_avoid
        (hwin (hbox ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩)) hp
    filter_upwards [eventually_isUnit_hatSigned A hwit hψ
      (fun m => indicator_of_notMem (hoff _ (hwK ⟨m, rfl⟩)) _)
      (fun p hp => indicator_of_notMem (hoff p (hTK hp)) _) hμ (hasNoFlatDomainsBelow_rectangle P)
      (Or.inr hpoly)] with J hJ hsign o _ using hJ hsign o
  filter_upwards [eventually_all.2 fun y => eventually_all.2 (hev y)] with J hJ hsign o r j₀ j₁ hr
    hne h₀ h₁ hlt y y' hy hy'
  exact hJ y y' hsign o ⟨r, j₀, j₁, hne, ⟨mem_iUnion.2 ⟨j₀, (hr j₀).1⟩, h₀⟩,
    ⟨mem_iUnion.2 ⟨j₁, (hr j₁).1⟩, h₁⟩, hlt, hy, hy'⟩

end FarFloer.Based

end
