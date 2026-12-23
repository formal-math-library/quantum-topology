/-
Relations of diagrams along isotopies, and diagrams with the same hat complex.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.ALG.HatEquivalence
import Canon.Lemmas.FloerAnalysis.BP.MoveChain
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.ISO.DualDiagram
import Canon.Lemmas.FloerAnalysis.ISO.WitnessedSegments

/-!
# Diagrams with the same hat complex

An isotopy is cut into short steps.  A relation of diagrams can be traced through the cutting
when it is an equivalence that holds under biholomorphisms and passes from the diagrams with the
families interchanged.  For the hat complex two facts are carried: the complexes are equivalent
for all data, and the further points filter both complexes or neither.

## Main results

* `FloerAnalysis.Isotopy.IsMoveRelation`: relations that can be traced through an isotopy.
* `FloerAnalysis.Isotopy.SameHat`: the relation, with `SameHat.symm` and `SameHat.trans`.
* `FloerAnalysis.Isotopy.sameHat_of_range_eq`: it holds when only the parametrisations differ.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Isotopy

open BP (MarkedDiagram AreEquivalentForAllData)

/-- What the proof takes from other theorems: independence of the data and of diffeomorphisms,
and that two generic sets of paths meet. -/
structure IsoInputs : Prop where
  /-- Invariance under diffeomorphisms, of which change of data is a case. -/
  diffeomorphism : ∀ (D D' : PointedDiagram)
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) (z : Finset D.Surface),
    D.IsPointedDiffeomorphism D' e → D.IsAdmissible →
    (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∧ p ∉ range (D.upper i)) →
    AreEquivalentForAllData ⟨D, z⟩ ⟨D', z.map e.toEquiv.toEmbedding⟩
  /-- Two generic sets of paths meet. -/
  meet : ∀ (D : PointedDiagram) (A : AnalyticData D) Q₁ Q₂,
    A.HoldsForGenericPath Q₁ → A.HoldsForGenericPath Q₂ → ∃ I, Q₁ I ∧ Q₂ I

/-- The hat complexes are equivalent for all data and generic paths, and the further points
filter both complexes or neither. -/
structure SameHat (P Q : MarkedDiagram) : Prop where
  /-- The equivalence. -/
  equiv : AreEquivalentForAllData P Q
  /-- Both are filtered or neither is. -/
  vanishes_iff : P.1.VanishesOnPeriodic P.2 ↔ Q.1.VanishesOnPeriodic Q.2

/-- The relation is symmetric. -/
theorem SameHat.symm {P Q : MarkedDiagram} (h : SameHat P Q) : SameHat Q P :=
  ⟨fun data data' => (h.equiv data' data).symm, h.vanishes_iff.symm⟩

/-- The relation is transitive. -/
theorem SameHat.trans (I : IsoInputs) {P Q R : MarkedDiagram} (h : SameHat P Q)
    (h' : SameHat Q R) : SameHat P R where
  equiv data data'' := by
    obtain ⟨data'⟩ := Diag.nonempty_analyticData Q.1
    exact (h.equiv data data').trans (h'.equiv data' data'') (I.meet Q.1 data')
  vanishes_iff := h.vanishes_iff.trans h'.vanishes_iff

/-- Diagrams on one surface with the same circles, as point sets, and the same basepoints have
the same hat complex. -/
theorem sameHat_of_range_eq (I : IsoInputs) {D : PointedDiagram}
    {a c a' c' : Fin D.d → Circle → D.Surface} {ha : IsDiagramFamily D a}
    {hc : IsDiagramFamily D c} {hx : HeegaardFloer.CurveFamily.Crosses a c}
    {ha' : IsDiagramFamily D a'} {hc' : IsDiagramFamily D c'}
    {hx' : HeegaardFloer.CurveFamily.Crosses a' c'} (hA : range (range ∘ a') = range (range ∘ a))
    (hC : range (range ∘ c') = range (range ∘ c)) {z : Finset D.Surface}
    (hadm : (withCircles ha hc hx).IsAdmissible)
    (hz : ∀ p ∈ z, ∀ i, p ∉ range (a i) ∧ p ∉ range (c i)) :
    SameHat ⟨withCircles ha hc hx, z⟩ ⟨withCircles ha' hc' hx', z⟩ := by
  have hrefl := BP.isPointedDiffeomorphism_refl (withCircles ha hc hx)
  have he : (withCircles ha hc hx).IsPointedDiffeomorphism (withCircles ha' hc' hx')
      (Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞ :
        (withCircles ha hc hx).Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ (withCircles ha' hc' hx').Surface) :=
    ⟨hrefl.1, hrefl.2.1.trans hA.symm, hrefl.2.2.1.trans hC.symm, hrefl.2.2.2⟩
  have hzmap : z.map (Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞).toEquiv.toEmbedding = z := by
    ext; simp
  refine ⟨?_, ?_⟩
  · have := I.diffeomorphism (withCircles ha hc hx) (withCircles ha' hc' hx') _ z he hadm hz
    rwa [hzmap] at this
  · have hu : ∀ {x y : Fin D.d → Circle → D.Surface}, range (range ∘ x) = range (range ∘ y) →
        Manifold3.circleSet x = Manifold3.circleSet y := fun {x y} h => by
      show (⋃ j, range (x j)) = ⋃ j, range (y j)
      simpa only [Set.sUnion_range, Function.comp_apply] using congrArg Set.sUnion h
    simp only [PointedDiagram.VanishesOnPeriodic, hu hA, hu hC]

/-- A relation of diagrams with further points that can be traced through isotopies: it is
symmetric and transitive, it holds between admissible diagrams matched by a biholomorphism, and it
passes from the diagrams with the families interchanged. -/
structure IsMoveRelation (R : MarkedDiagram → MarkedDiagram → Prop) : Prop where
  /-- Symmetry. -/
  symm : ∀ {P Q}, R P Q → R Q P
  /-- Transitivity. -/
  trans : ∀ {P Q S}, R P Q → R Q S → R P S
  /-- Biholomorphisms. -/
  biholomorphism : ∀ {D D' : PointedDiagram} (e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface),
    range (fun i => range (e ∘ D.lower i)) = range (range ∘ D'.lower) →
    range (fun i => range (e ∘ D.upper i)) = range (range ∘ D'.upper) →
    e '' range D.w = range D'.w → ∀ {z : Finset D.Surface} {z' : Finset D'.Surface},
    e '' (z : Set D.Surface) = (z' : Set D'.Surface) → D.IsAdmissible →
    (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∧ p ∉ range (D.upper i)) → R ⟨D, z⟩ ⟨D', z'⟩
  /-- The families interchanged. -/
  dual : ∀ {D D' : PointedDiagram} {z : Finset D.Surface} {z' : Finset D'.Surface},
    R ⟨Duality.dual D, z⟩ ⟨Duality.dual D', z'⟩ → R ⟨D, z⟩ ⟨D', z'⟩

/-- Diagrams on one surface with the same circles, as point sets, and the same basepoints are
related. -/
theorem IsMoveRelation.of_range_eq {R : MarkedDiagram → MarkedDiagram → Prop}
    (hR : IsMoveRelation R) {D : PointedDiagram} {a c a' c' : Fin D.d → Circle → D.Surface}
    {ha : IsDiagramFamily D a} {hc : IsDiagramFamily D c}
    {hx : HeegaardFloer.CurveFamily.Crosses a c} {ha' : IsDiagramFamily D a'}
    {hc' : IsDiagramFamily D c'} {hx' : HeegaardFloer.CurveFamily.Crosses a' c'}
    (hA : range (range ∘ a') = range (range ∘ a)) (hC : range (range ∘ c') = range (range ∘ c))
    {z : Finset D.Surface} (hadm : (withCircles ha hc hx).IsAdmissible)
    (hz : ∀ p ∈ z, ∀ i, p ∉ range (a i) ∧ p ∉ range (c i)) :
    R ⟨withCircles ha hc hx, z⟩ ⟨withCircles ha' hc' hx', z⟩ :=
  hR.biholomorphism (D := withCircles ha hc hx) (D' := withCircles ha' hc' hx')
    (Diffeomorph.refl 𝓘(ℂ) D.Surface ∞) hA.symm hC.symm (image_id _) (image_id _) hadm hz

end FloerAnalysis.Isotopy

end
