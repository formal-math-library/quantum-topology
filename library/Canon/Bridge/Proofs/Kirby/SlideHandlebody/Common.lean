/-
A handle slide keeps the 2-handlebody.
-/
import Canon.Bridge.Proofs.Kirby.HandleSlideOriented
import Canon.Bridge.Proofs.Kirby.SlideHandlebody.SumHandlebody
import Canon.Bridge.Proofs.Surgery.Framing
import Canon.Kirby.TwoHandlebody.Proofs.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.NormalForm

/-!
# Framed links related by an isotopy or a handle slide have a common 2-handlebody

The second Kirby move does not change the 4-manifold: the handle of the component that slides is
pushed across the handle it slides over.

## Main results

* `Kirby.IsTwoHandlebody.exists_common_of_isotopicB`: isotopic framed links.
* `Kirby.IsHandleSlide.exists_common_isTwoHandlebody`: a handle slide.
-/

noncomputable section

open Set Function Metric Canon Canon.Skein.Slide
open scoped ContDiff Topology Manifold

namespace Kirby

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W} {m n : ℕ}

/-- The trace of a tube is a 2-handlebody of every framed link that is its link renumbered and
reversed, up to isotopy, with the linking numbers of the tube as framings. -/
theorem isTwoHandlebody_of_isotopicB [IsManifold (𝓡∂ 4) 1 W]
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Knot.Tube K}
    (h : ∃ φ g η, IsTwoHandlebodyData o T φ g η)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (e : Fin m ≃ Fin n) (ε : Fin m → Bool)
    (hiso : ((K.sublink e.toEmbedding).reorient ε).IsotopicB L.toLink)
    (hlk : ∀ k, L.framing k = (T.corePair (e k)).sphereLinkingNumber 0 1) :
    IsTwoHandlebody L W o := by
  obtain ⟨φ, g, η, hd⟩ := h
  obtain ⟨-, -, -, -, -, -, -, T', -, -, hT', -⟩ := exists_compact_twoHandlebodyData L
  exact ⟨inferInstance, T', hT',
    hd.exists_of_isotopicB T' e ε hiso fun k => (hT' k).trans (hlk k)⟩

end Kirby

namespace Kirby

variable {m n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- Isotopic framed links have a common compact 2-handlebody. -/
theorem IsTwoHandlebody.exists_common_of_isotopicB (h : L.IsotopicB L') :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
      (o : Manifold.Orientation (𝓡∂ 4) W),
      haveI : IsManifold (𝓡∂ 4) 1 W := IsManifold.of_le (n := ∞) (by simp)
      IsTwoHandlebody L W o ∧ IsTwoHandlebody L' W o := by
  obtain ⟨W, i₁, i₂, i₃, i₄, i₅, o, T, g, η, hT, φ, hd⟩ := exists_compact_twoHandlebodyData L
  obtain ⟨e, ε, hiso, hf⟩ := h
  have : IsManifold (𝓡∂ 4) 1 W := IsManifold.of_le (n := ∞) (by simp)
  exact ⟨W, i₁, i₂, i₃, i₄, i₅, o, ⟨i₅, T, hT, φ, g, η, hd⟩,
    isTwoHandlebody_of_isotopicB ⟨φ, g, η, hd⟩ L' e ε hiso fun k => by rw [hf, hT]⟩

/-- The link of period one with some components reversed, in the sphere. -/
theorem toSphere_ofPeriodOne_reverseComponents {k : ℕ} (A : Canon.SpatialFramedLink)
    (r : Fin A.numComponents → Bool) (a : Fin k ≃ Fin A.numComponents) :
    (Knot.Link.ofPeriodOne (A.reverseComponents r).toLink a).toSphere =
      (Knot.Link.ofPeriodOne A.toLink a).toSphere.reorient (r ∘ a) := by
  refine Knot.Link.ext fun l t => ?_
  show Knot.stereoInv ((A.reverseComponents r).curve (a l) ((2 * Real.pi)⁻¹ * t)) =
    Knot.stereoInv (A.curve (a l) ((2 * Real.pi)⁻¹ * Knot.Link.flip (r (a l)) t))
  rw [(A.reverseComponents_eq_comp r (a l)).1]
  cases r (a l) <;> simp [Knot.Link.flip]

/-- The sphere form of a link that is isotopic, after reversals, to a link in normal form. -/
theorem exists_reorient_isotopicB {k : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    {A N : Canon.SpatialFramedLink} {a : Fin k ≃ Fin A.numComponents}
    {eA : Fin A.numComponents ≃ Fin N.numComponents} {r : Fin A.numComponents → Bool}
    (x : Fin k → Bool)
    (hK : (K.reorient x).IsotopicB (Knot.Link.ofPeriodOne A.toLink a).toSphere)
    (hA : (A.reverseComponents r).IsIsotopicVia N eA) :
    ∃ ε : Fin k → Bool,
      ((Knot.Link.ofPeriodOne N.toLink (a.trans eA)).toSphere.reorient ε).IsotopicB K := by
  have h1 : ((K.reorient x).reorient (r ∘ a)).IsotopicB
      (Knot.Link.ofPeriodOne N.toLink (a.trans eA)).toSphere :=
    (toSphere_ofPeriodOne_reverseComponents A r a ▸ hK.reorient (r ∘ a)).trans
      (isotopicB_toSphere_of_isIsotopicVia (F := A.reverseComponents r) (fun l t => by
        show _ = (A.reverseComponents r).curve (a l) ((2 * Real.pi)⁻¹ * (2 * Real.pi * t))
        rw [inv_mul_cancel_left₀ (by positivity)]; rfl) hA)
  rw [Knot.Link.reorient_reorient] at h1
  refine ⟨fun i => xor (x i) ((r ∘ a) i), ?_⟩
  have h2 := h1.symm.reorient fun i => xor (x i) ((r ∘ a) i)
  rwa [Knot.Link.reorient_reorient_self] at h2

open SlideHandlebody in
/-- **A handle slide keeps the 2-handlebody.** -/
theorem IsHandleSlide.exists_common_isTwoHandlebody (h : IsHandleSlide L L') :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
      (o : Manifold.Orientation (𝓡∂ 4) W),
      haveI : IsManifold (𝓡∂ 4) 1 W := IsManifold.of_le (n := ∞) (by simp)
      IsTwoHandlebody L W o ∧ IsTwoHandlebody L' W o := by
  obtain ⟨e, i, j, he⟩ := h
  obtain ⟨δ, A, B, a, b, -, hLA, hfA, hLB, hfB, ε₀, φ₀, hband, -⟩ :=
    he.exists_isOrientedBandSlide
  obtain ⟨N, eA, D, c, d, M, f, r, r', hc, hd, ha, hva, hb, hvb, hM, hA, hB, -⟩ :=
    hband.exists_sumLink_via
  obtain ⟨W, i₁, i₂, i₃, i₄, i₅, o, K, K', T, T', hK, hK', hT, hT', hW, hW'⟩ :=
    exists_common_of_sumLink f hc hd ha hva hb hvb hM
  have : IsManifold (𝓡∂ 4) 1 W := IsManifold.of_le (n := ∞) (by simp)
  refine ⟨W, i₁, i₂, i₃, i₄, i₅, o, ?_, ?_⟩
  · obtain ⟨ε, hε⟩ := exists_reorient_isotopicB (Function.update (fun _ => false) i δ) hLA hA
    refine isTwoHandlebody_of_isotopicB hW L (a.trans eA) ε
      (((hK.sublink (a.trans eA).toEmbedding).reorient ε).trans ?_) fun k => ?_
    · exact hε
    · rw [hT, hfA]
      exact ((framingNumber_eq_of_isIsotopicVia hA (a k)).trans
        (A.framingNumber_reverseComponents r (a k))).symm
  · obtain ⟨ε, hε⟩ := exists_reorient_isotopicB (K := L'.toLink) (fun _ => false) hLB hB
    set g := b.trans (((a.symm.trans e).trans b).symm.trans (eA.trans f))
    refine isTwoHandlebody_of_isotopicB hW' L' (g.trans f.symm) ε
      (((hK'.sublink (g.trans f.symm).toEmbedding).reorient ε).trans ?_) fun k => ?_
    · have e : (Knot.Link.ofPeriodOne M.toLink f).toSphere.sublink (g.trans f.symm).toEmbedding =
          (Knot.Link.ofPeriodOne M.toLink g).toSphere := Knot.Link.ext fun l t => by
        show Knot.stereoInv (M.curve (f (f.symm (g l))) _) = Knot.stereoInv (M.curve (g l) _)
        rw [f.apply_symm_apply]
      rw [e]
      exact hε
    · rw [hT', hfB, show f ((g.trans f.symm) k) = g k from f.apply_symm_apply _]
      exact ((framingNumber_eq_of_isIsotopicVia hB (b k)).trans
        (B.framingNumber_reverseComponents r' (b k))).symm

end Kirby

end
