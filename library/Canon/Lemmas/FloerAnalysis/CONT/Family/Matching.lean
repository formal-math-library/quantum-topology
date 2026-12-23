/-
Classes of discs and hat complexes of a diagram and of its image under a diffeomorphism.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.ALG.HatEquivalence
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.CONT.DiagramPushforward
import Canon.Lemmas.FloerAnalysis.CONT.Family.DomainTransport
import Canon.Lemmas.FloerAnalysis.CONT.SymFamily.DiffeoMultiplicity
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.SymmetricProduct.Topology

/-!
# A diagram and its image under a diffeomorphism

An orientation preserving diffeomorphism of the surface, which need not be holomorphic, gives a
homeomorphism of the symmetric products, so a bijection of the generators and of the classes of
Whitney discs of a diagram and of its image.  It keeps multiplicities, and so by the index
formula also the Maslov indices; hence relative degrees and levels correspond, and paths with the
same differential give equivalent hat complexes.

## Main results

* `FloerAnalysis.PointedDiagram.pushGenerator`, `FloerAnalysis.PointedDiagram.pushClass`: the
  bijections.
* `FloerAnalysis.PointedDiagram.isClassMultiplicity_pushClass_iff`,
  `FloerAnalysis.PointedDiagram.isMaslovIndex_pushClass_iff`: multiplicities and indices are
  kept.
* `FloerAnalysis.PointedDiagram.vanishesOnPeriodic_map_iff`: filtering sets correspond.
* `FloerAnalysis.PointedDiagram.areEquivalent_pushforward`: the equivalence.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis.SymFamily

noncomputable section

namespace FloerAnalysis.PointedDiagram

variable (D : PointedDiagram) {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  [RiemannSurface T] [Nonempty T] (h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T)

omit [RiemannSurface T] [Nonempty T] in
/-- The torus of some circles goes into the torus of their images. -/
theorem mapsTo_push (c : Fin D.d → Circle → D.Surface) :
    MapsTo (symmetricHomeomorph h) (torus (range ∘ c)) (torus (range ∘ fun i => h ∘ c i)) :=
  mapsTo_symmetricMap h fun k => (range_comp h (c k)).symm.subset

omit [RiemannSurface T] [Nonempty T] in
/-- The torus of the images comes from the torus of the circles. -/
theorem mapsTo_push_symm (c : Fin D.d → Circle → D.Surface) :
    MapsTo (symmetricHomeomorph h).symm (torus (range ∘ fun i => h ∘ c i)) (torus (range ∘ c)) := by
  refine mapsTo_symmetricMap h.symm fun k => ?_
  rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
  exact ⟨s, (h.symm_apply_apply _).symm⟩

variable (hh : IsOrientationPreservingOn h univ)

/-- The bijection of the generators. -/
def pushGenerator : D.Generator ≃ (D.pushforward h hh).Generator :=
  (symmetricHomeomorph h).toEquiv.subtypeEquiv fun x =>
    ⟨fun hx => ⟨D.mapsTo_push h D.lower hx.1, D.mapsTo_push h D.upper hx.2⟩, fun hx =>
      ⟨(symmetricHomeomorph h).symm_apply_apply x ▸ D.mapsTo_push_symm h D.lower hx.1,
        (symmetricHomeomorph h).symm_apply_apply x ▸ D.mapsTo_push_symm h D.upper hx.2⟩⟩

/-- The bijection of the classes of discs: the class of the image disc. -/
def pushClass (x y : SymmetricProductSpace D.Surface D.d) :
    WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y ≃
      WhitneyClass (torus (range ∘ (D.pushforward h hh).lower))
        (torus (range ∘ (D.pushforward h hh).upper)) (symmetricHomeomorph (d := D.d) h x) (symmetricHomeomorph (d := D.d) h y) :=
  PlaneModel.whitneyClassEquiv (symmetricHomeomorph h) (D.mapsTo_push h D.lower)
    (D.mapsTo_push h D.upper) (D.mapsTo_push_symm h D.lower)
    (D.mapsTo_push_symm h D.upper) rfl rfl

omit [RiemannSurface T] [Nonempty T] in
/-- The union of the image circles is the image of the union. -/
theorem circleSet_comp {n : ℕ} (c : Fin n → Circle → D.Surface) :
    Manifold3.circleSet (fun i => h ∘ c i) = h '' Manifold3.circleSet c := by
  simp only [Manifold3.circleSet, image_iUnion, range_comp]

/-- A set of points filters the image diagram exactly when its preimage filters the diagram. -/
theorem vanishesOnPeriodic_map_iff (z : Finset D.Surface) :
    (D.pushforward h hh).VanishesOnPeriodic (z.map h.toEquiv.toEmbedding) ↔
      D.VanishesOnPeriodic z := by
  have hw : range (D.pushforward h hh).w = h '' range D.w := range_comp h D.w
  constructor
  · intro hv P hP
    have h1 := hv (P ∘ h.symm) ?_
    · simpa [Finset.sum_map] using h1
    · refine Manifold3.IsPeriodicDomain.comp
        (show Topology.IsEmbedding (⇑h.symm) from h.symm.toHomeomorph.isEmbedding) ?_
      have e1 : ∀ s, h.symm '' (h '' s) = s := fun s => by simp [image_image]
      rw [image_univ, (show Surjective (⇑h.symm) from h.symm.surjective).range_eq,
        D.circleSet_comp h, D.circleSet_comp h, hw, e1, e1, e1]
      exact hP
  · intro hv P hP
    rw [Finset.sum_map]
    refine hv (P ∘ h) (Manifold3.IsPeriodicDomain.comp
      (show Topology.IsEmbedding (⇑h) from h.toHomeomorph.isEmbedding) ?_)
    rw [image_univ, (show Surjective (⇑h) from h.surjective).range_eq, ← D.circleSet_comp h,
      ← D.circleSet_comp h, ← hw]
    exact hP

/-- Multiplicities are kept. -/
theorem isClassMultiplicity_pushClass_iff (x y : SymmetricProductSpace D.Surface D.d)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y)
    (p : D.Surface) (n : ℤ) :
    IsClassMultiplicity (range ∘ (D.pushforward h hh).lower) (range ∘ (D.pushforward h hh).upper)
        (h p) (D.pushClass h hh x y φ) n ↔
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) p φ n :=
  isClassMultiplicity_whitneyClassEquiv_iff h hh (D.mapsTo_push h D.lower)
    (D.mapsTo_push h D.upper) (D.mapsTo_push_symm h D.lower) (D.mapsTo_push_symm h D.upper)
    rfl rfl p φ n

/-- The index formula gives the image class the index of the class. -/
theorem maslovIndex_pushClass_eq (x y : D.Generator)
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1} {μ μ' : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hμ' : IsMaslovIndex (range ∘ (D.pushforward h hh).lower)
      (range ∘ (D.pushforward h hh).upper) (D.pushClass h hh x.1 y.1 φ) μ') :
    μ' = μ := by
  set E := D.pushforward h hh
  set g : D.Surface ≃ₜ T := h.toHomeomorph
  obtain ⟨f, hf⟩ := exists_isDomain (D.pushClass h hh x.1 y.1 φ)
  have hEl : range ∘ E.lower = fun k => g '' (range ∘ D.lower) k :=
    funext fun k => range_comp h (D.lower k)
  have hEu : range ∘ E.upper = fun k => g '' (range ∘ D.upper) k :=
    funext fun k => range_comp h (D.upper k)
  have hf' : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (f ∘ h) := fun p hp n =>
    (D.isClassMultiplicity_pushClass_iff h hh x.1 y.1 φ p n).symm.trans
      (hf (h p) (by rw [hEl, hEu, offCurves_image]; exact mem_image_of_mem g hp) n)
  have hc : ∀ c : Fin E.d → Circle → E.Surface, IsCurveFamily c → ∀ k,
      IsClosed ((range ∘ c) k) := fun c hc k => (isCompact_range (hc.continuous k)).isClosed
  have hreg := fun R (hR : R ∈ regions (range ∘ E.lower) (range ∘ E.upper)) s
    (hs : s ∈ R) => hf.eqOn_region (hc _ E.isCurveFamily_lower) (hc _ E.isCurveFamily_upper) hR hs
  have hcomp := fun p (hp : p ∈ offCurves (range ∘ E.lower) (range ∘ E.upper)) s
    (hs : s ∈ connectedComponentIn (offCurves (range ∘ E.lower) (range ∘ E.upper)) p) =>
    hf.eq_of_mem_connectedComponentIn (hc _ E.isCurveFamily_lower) (hc _ E.isCurveFamily_upper)
      hp hs
  have h1 : (μ' : ℚ) = eulerMeasure (range ∘ E.lower) (range ∘ E.upper) f +
      pointMeasure (range ∘ E.lower) (range ∘ E.upper) f (SymmetricProductSpace.map g x.1) +
      pointMeasure (range ∘ E.lower) (range ∘ E.upper) f (SymmetricProductSpace.map g y.1) :=
    E.maslovIndex_eq_measures (D.pushGenerator h hh x) (D.pushGenerator h hh y) hμ' hf
  have h2 := D.maslovIndex_eq_measures x y hμ hf'
  rw [hEl, hEu] at hreg hcomp h1
  have h3 : (μ' : ℚ) = eulerMeasure (range ∘ D.lower) (range ∘ D.upper) (f ∘ g) +
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) (f ∘ g) x.1 +
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) (f ∘ g) y.1 := by
    rw [← eulerMeasure_image hreg, ← pointMeasure_image hcomp x.1, ← pointMeasure_image hcomp y.1]
    exact h1
  exact_mod_cast h3.trans h2.symm

/-- **Maslov indices are kept.** -/
theorem isMaslovIndex_pushClass_iff (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ) :
    IsMaslovIndex (range ∘ (D.pushforward h hh).lower) (range ∘ (D.pushforward h hh).upper)
        (D.pushClass h hh x.1 y.1 φ) μ ↔
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ := by
  set E := D.pushforward h hh
  obtain ⟨μ₀, hμ₀, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses φ
  obtain ⟨μ₁, hμ₁, hu⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex E.isCurveFamily_lower
    E.isCurveFamily_upper E.crosses (D.pushClass h hh x.1 y.1 φ)
  refine ⟨fun hμ => ?_, fun hμ => ?_⟩
  · rwa [D.maslovIndex_pushClass_eq h hh x y hμ₀ hμ]
  · rwa [← D.maslovIndex_pushClass_eq h hh x y hμ hμ₁]

/-- The relative degrees agree. -/
theorem hasDegreeDifference_pushforward_iff (x y : D.Generator) (m : ℤ) :
    (D.pushforward h hh).HasDegreeDifference (D.pushGenerator h hh x) (D.pushGenerator h hh y) m ↔
      D.HasDegreeDifference x y m := by
  constructor
  · rintro ⟨φ', μ, nw, hμ', hn, hm'⟩
    obtain ⟨φ, rfl⟩ := (D.pushClass h hh x.1 y.1).surjective φ'
    exact ⟨φ, μ, nw, (D.isMaslovIndex_pushClass_iff h hh x y φ μ).1 hμ', fun i => (D.isClassMultiplicity_pushClass_iff h hh x.1 y.1 φ _ _).1 (hn i), hm'⟩
  · rintro ⟨φ, μ, nw, hμ', hn, hm'⟩
    exact ⟨D.pushClass h hh x.1 y.1 φ, μ, nw, (D.isMaslovIndex_pushClass_iff h hh x y φ μ).2 hμ',
      fun i => (D.isClassMultiplicity_pushClass_iff h hh x.1 y.1 φ _ _).2 (hn i), hm'⟩

/-- Levels correspond. -/
theorem isLevel_pushforward_iff (z : Finset D.Surface) {Γ : Type*} [AddCommGroupWithOne Γ]
    (L : (D.pushforward h hh).Generator → Γ) :
    (D.pushforward h hh).IsLevel (z.map h.toEquiv.toEmbedding) L ↔
      D.IsLevel z (L ∘ D.pushGenerator h hh) := by
  constructor
  · intro hL x y φ c n hc hn
    have key := hL (D.pushGenerator h hh x) (D.pushGenerator h hh y) (D.pushClass h hh x.1 y.1 φ) c
      (n ∘ h.symm) (fun i => (D.isClassMultiplicity_pushClass_iff h hh x.1 y.1 φ _ _).2 (hc i)) ?_
    · rw [Finset.sum_map] at key
      simpa using key
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hp
      have key : (n ∘ h.symm) (h q) = n q := congrArg n (h.symm_apply_apply q)
      exact key.symm ▸ (D.isClassMultiplicity_pushClass_iff h hh x.1 y.1 φ q _).2 (hn q hq)
  · intro hL x' y' φ' c n hc hn
    obtain ⟨x, rfl⟩ := (D.pushGenerator h hh).surjective x'
    obtain ⟨y, rfl⟩ := (D.pushGenerator h hh).surjective y'
    obtain ⟨φ, rfl⟩ := (D.pushClass h hh x.1 y.1).surjective φ'
    have key := hL x y φ c (n ∘ h) (fun i => (D.isClassMultiplicity_pushClass_iff h hh x.1 y.1 φ _ _).1 (hc i))
      fun p hp => (D.isClassMultiplicity_pushClass_iff h hh x.1 y.1 φ _ _).1 (hn _ (Finset.mem_map_of_mem _ hp))
    rw [Finset.sum_map]
    exact key

/-- **Equivalence with the image diagram.**  When the differential of
`J'` is that of `J` on the image generators, a complex equivalent to that of
`(D, J)` is equivalent to that of `J'` on the image diagram. -/
theorem areEquivalent_pushforward
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace T D.d)}
    (hd : ∀ v, (D.pushforward h hh).hatDifferential J'
        (Finsupp.domLCongr (R := ZMod 2) (D.pushGenerator h hh) v) =
      Finsupp.domLCongr (R := ZMod 2) (D.pushGenerator h hh) (D.hatDifferential J v))
    {D₀ : PointedDiagram}
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ) (SymmetricProductSpace D₀.Surface D₀.d)}
    {z₀ : Finset D₀.Surface} {z : Finset D.Surface} (hJ : AreHatEquivalent D₀ J₀ z₀ D J z) :
    AreHatEquivalent D₀ J₀ z₀ (D.pushforward h hh) J' (z.map h.toEquiv.toEmbedding) := by
  set e := D.pushGenerator h hh
  have hdeg := D.hasDegreeDifference_pushforward_iff h hh
  have hlev := fun L : (D.pushforward h hh).Generator → ℤ =>
    D.isLevel_pushforward_iff h hh z L
  refine ⟨Transport.areFilteredHomotopyEquivalent_of_equiv e hd hdeg (fun _ => rfl) hJ.1,
    fun hz₀ => ⟨(D.vanishesOnPeriodic_map_iff h hh z).2 (hJ.2.1 hz₀).1, (hJ.2.1 hz₀).2.1,
      fun B hB => ?_⟩, fun hz => ?_⟩
  · obtain ⟨L, hL, hBL⟩ := (hJ.2.1 hz₀).2.2 B hB
    refine ⟨L ∘ e.symm, (hlev _).2 ?_,
      Transport.areFilteredHomotopyEquivalent_of_equiv e hd hdeg (fun x => by simp) hBL⟩
    rwa [show (L ∘ e.symm) ∘ e = L from funext fun x => by simp]
  · obtain ⟨hz₀, ⟨L, hL⟩, hpart⟩ := hJ.2.2 ((D.vanishesOnPeriodic_map_iff h hh z).1 hz)
    refine ⟨hz₀, ⟨L ∘ e.symm, (hlev _).2 ?_⟩, fun L' hL' => ?_⟩
    · rwa [show (L ∘ e.symm) ∘ e = L from funext fun x => by simp]
    · obtain ⟨B, hB, hLB⟩ := hpart (L' ∘ e) ((hlev L').1 hL')
      exact ⟨B, hB, (Transport.areFilteredHomotopyEquivalent_of_equiv e hd hdeg (fun _ => rfl)
        hLB.symm).symm⟩

end FloerAnalysis.PointedDiagram
