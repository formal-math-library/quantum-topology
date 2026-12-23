/-
The signs of continuation balance.
-/
import Canon.Lemmas.FloerApplications.Signs.Proofs.DiagramEnds
import Canon.Lemmas.FloerApplications.Signs.Proofs.DiagramMembers
import Canon.Lemmas.FloerAnalysis.Flavours.OrientedPairs
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.FamilyPoints

/-!
# The signs of continuation balance

The solutions of index one of a generic family of paths form a one-manifold, oriented by the
coordinates of positive sign, whose ends are the broken pairs.  Each half line runs in the
direction of the product of the two signs when the disc comes first and against it when it comes
second, so the signed pairs of the two kinds balance (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, p.52).

## Main results

* `FarFloer.Signs.finsum_diskSign_memberSign_eq_of_isEndSystem`: balance at given ends.
* `FarFloer.Signs.finsum_diskSign_memberSign_eq`: balance over a class of index one.
-/

open scoped Manifold ContDiff ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration
open FloerAnalysis.Continuation (IsPathJoining IsStraightJoining IsRegularMember)

noncomputable section

namespace FarFloer.Signs

/-- A disk is a translate of itself. -/
theorem isTranslate_self {X : Type*} [TopologicalSpace X] (u : C(closedBall (0 : ℂ) 1, X)) :
    IsTranslate u u :=
  ⟨0, by simp, fun z z' h => congrArg u (Subtype.ext (by simpa using h.symm))⟩

/-- The sign of an orbit is `1`, `-1` or `0`. -/
theorem diskSign_eq_one_or_neg_one_or_zero {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} (o : CoherentOrientation 𝒥 Tα Tβ)
    {x y : ↥(Tα ∩ Tβ)} (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (φ : WhitneyClass Tα Tβ (x : X) y) (O : Set C(closedBall (0 : ℂ) 1, X)) :
    o.diskSign J φ O = 1 ∨ o.diskSign J φ O = -1 ∨ o.diskSign J φ O = 0 := by
  unfold CoherentOrientation.diskSign
  split_ifs <;> simp

section PointedDiagram

variable {D : PointedDiagram} (hk : D.k = 1) (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {o : CoherentOrientation 𝒥 (TR.lowerTorus D) (TR.upperTorus D)}
  {F : Orientation.FramedTori (d := D.d) (TR.lowerTorus D) (TR.upperTorus D)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hp : 2 < p) (hp' : p ≠ ⊤) (hI : Orientation.complexPath D.d _ ∈ 𝒥) (hF : F.ExtendsLocally)
  (hS : IsStraightJoining (TR.lowerTorus D) (TR.upperTorus D) K 1)
  (hJ₀ : A.IsPath J₀) (hr₀ : D.IsMinusRegular p J₀) (hm₀ : J₀ ∈ 𝒥)
  (hs₀ : ∀ c ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => c) J₀ ∈ 𝒥)
  (hJ₁ : A.IsPath J₁) (hr₁ : D.IsMinusRegular p J₁) (hm₁ : J₁ ∈ 𝒥)
  (hs₁ : ∀ c ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => c) J₁ ∈ 𝒥)
  (hjoin : IsPathJoining K J₀ J₁ 1) (hK : ∀ t, A.IsPath (K t))
  (hreg : ∀ (a b : D.Generator) (φ : Cls D.lower D.upper a b),
    ∀ u ∈ familyPoints K a b φ, (∃ z z', u z ≠ u z') →
      IsRegularMember p K (TR.lowerTorus D) (TR.upperTorus D) a.1 b.1 u)

include hp hp' hI hF hS hJ₀ hm₀ hs₀ hJ₁ hm₁ hs₁ hjoin hK hreg in
/-- **The signed broken pairs over a class of index one balance** as soon as half lines spliced
from them are the ends of the solutions of the class and their discs are regular. -/
theorem finsum_diskSign_memberSign_eq_of_isEndSystem {x v : D.Generator}
    {χ : Cls D.lower D.upper x v}
    (hχ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 1)
    {E : Type*} [MetricSpace E] {e : SymmetricProductSpace D.Surface D.d → E}
    (he : Topology.IsEmbedding e)
    (hline : ∀ u : familyPoints K x v χ,
      ∃ Φ : OpenPartialHomeomorph (familyPoints K x v χ) ℝ, u ∈ Φ.source)
    {l : ({t : Σ y, Disc D.lower D.upper J₀ x y × Point (familyPoints K) y v //
        juxtapose t.2.1.1.1 t.2.2.1.1 = χ} ⊕
      {t : Σ y, Point (familyPoints K) x y × Disc D.lower D.upper J₁ y v //
        juxtapose t.2.1.1.1 t.2.2.1.1 = χ}) → ℝ → familyPoints K x v χ}
    (hfin : Finite ({t : Σ y, Disc D.lower D.upper J₀ x y × Point (familyPoints K) y v //
        juxtapose t.2.1.1.1 t.2.2.1.1 = χ} ⊕
      {t : Σ y, Point (familyPoints K) x y × Disc D.lower D.upper J₁ y v //
        juxtapose t.2.1.1.1 t.2.2.1.1 = χ}))
    (hl : GLUB.IsEndSystem l)
    (hl₀ : ∀ t, ∃ r ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 t.1.1.1 t.1.2.1.1.1,
      t.1.2.1.2.1 = {w | IsTranslate r w} ∧ ∃ T₀ : ℝ, ∀ ε > 0, ∀ᶠ s in atTop,
        GLUB.IsSplicedAt (GLUB.stripCurve e r) (GLUB.stripCurve e t.1.2.2.2.1) ε (-(T₀ + s)) 0
          (GLUB.stripCurve e (l (Sum.inl t) s).1))
    (hl₁ : ∀ t, ∃ r ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) t.1.1.1 v.1 t.1.2.2.1.1,
      t.1.2.2.2.1 = {w | IsTranslate r w} ∧ ∃ T₀ : ℝ, ∀ ε > 0, ∀ᶠ s in atTop,
        GLUB.IsSplicedAt (GLUB.stripCurve e t.1.2.1.2.1) (GLUB.stripCurve e r) ε 0 (T₀ + s)
          (GLUB.stripCurve e (l (Sum.inr t) s).1))
    (hd₀ : ∀ t : {t : Σ y, Disc D.lower D.upper J₀ x y × Point (familyPoints K) y v //
        juxtapose t.2.1.1.1 t.2.2.1.1 = χ},
      ∀ r ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 t.1.1.1 t.1.2.1.1.1,
        TR.IsRegularDisc p J₀ (TR.lowerTorus D) (TR.upperTorus D) x.1 t.1.1.1 r)
    (hd₁ : ∀ t : {t : Σ y, Point (familyPoints K) x y × Disc D.lower D.upper J₁ y v //
        juxtapose t.2.1.1.1 t.2.2.1.1 = χ},
      ∀ r ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        t.1.1.1 v.1 t.1.2.2.1.1,
        TR.IsRegularDisc p J₁ (TR.lowerTorus D) (TR.upperTorus D) t.1.1.1 v.1 r) :
    ∑ᶠ t : {t : Σ y, Disc D.lower D.upper J₀ x y × Point (familyPoints K) y v //
          juxtapose t.2.1.1.1 t.2.2.1.1 = χ},
        o.diskSign (x := x) (y := t.1.1) J₀ t.1.2.1.1.1 t.1.2.1.2.1 *
          memberSign (a := t.1.1) (b := v) o K t.1.2.2.1.1 t.1.2.2.2.1 =
      ∑ᶠ t : {t : Σ y, Point (familyPoints K) x y × Disc D.lower D.upper J₁ y v //
          juxtapose t.2.1.1.1 t.2.2.1.1 = χ},
        memberSign (a := x) (b := t.1.1) o K t.1.2.1.1.1 t.1.2.1.2.1 *
          o.diskSign (x := t.1.1) (y := v) J₁ t.1.2.2.1.1 t.1.2.2.2.1 := by
  have := secondCountableTopology_symmetricProduct D
  have : T2Space (SymmetricProductSpace D.Surface D.d) := he.t2Space
  have hC := isOrientingFamily_positiveCoordinates_diagram (o := o) hI hF hS hjoin hK hp hp' hreg hχ
  refine DiscLevels.finsum_pairs_eq_of_isEndSystem
    (fun a b t => o.diskSign (x := a) (y := b) J₀ t.1.1 t.2.1)
    (fun a b t => o.diskSign (x := a) (y := b) J₁ t.1.1 t.2.1)
    (fun a b t => memberSign (a := a) (b := b) o K t.1.1 t.2.1) hline hC hl (Equiv.refl _)
    (fun a b t => diskSign_eq_one_or_neg_one_or_zero o J₀ _ _)
    (fun a b t => diskSign_eq_one_or_neg_one_or_zero o J₁ _ _)
    (fun a b t => memberSign_point_eq_one_or hI hF hS hjoin hK hp hp' hreg t) fun i => ?_
  have hc : ContinuousOn (l i) (Ioi 0) := hl.continuousOn i
  have hi : InjOn (l i) (Ioi 0) := fun s hs t ht hst => (hl.inj i i s t hs ht hst).2
  rcases i with t | t
  · obtain ⟨r, hr, hO, T₀, hsp⟩ := hl₀ t
    have hd := (TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J₀, hJ₀⟩)).1 hr
    have hs := TR.hasSmoothDiscs A x t.1.1 ⟨J₀, hJ₀⟩ r hd.1
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hpos
    exact forall_isDirectedAt_diskSign_memberSign hI hF hS hjoin hK hp hp' he hC t.2 hc hi hm₀ hs₀
      t.1.2.1.1.2 t.1.2.2.1.2 hr t.1.2.1.2.2 (hO ▸ isTranslate_self r) hs.1 hs.2
      (hd₀ t r hr)
      t.1.2.2.2.2 (MinusContinuation.isRegularMember_of_mem hp hp' hjoin hK hreg t.1.2.2.2.2) hsp
      hpos
  · obtain ⟨r, hr, hO, T₀, hsp⟩ := hl₁ t
    have hd := (TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J₁, hJ₁⟩)).1 hr
    have hs := TR.hasSmoothDiscs A t.1.1 v ⟨J₁, hJ₁⟩ r hd.1
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hpos
    exact forall_isDirectedAt_memberSign_diskSign hI hF hS hjoin hK hp hp' he hC t.2 hc hi hm₁ hs₁
      t.1.2.1.1.2 t.1.2.2.1.2 t.1.2.1.2.2
      (MinusContinuation.isRegularMember_of_mem hp hp' hjoin hK hreg t.1.2.1.2.2) hr t.1.2.2.2.2
      (hO ▸ isTranslate_self r) hs.1 hs.2
      (hd₁ t r hr)
      hsp hpos

include hk hp hp' hI hF hS hJ₀ hr₀ hm₀ hs₀ hJ₁ hr₁ hm₁ hs₁ hjoin hK hreg in
/-- **The signed broken pairs over a class of index one balance.** -/
theorem finsum_diskSign_memberSign_eq {x v : D.Generator} {χ : Cls D.lower D.upper x v}
    (hχ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 1) :
    ∑ᶠ t : {t : Σ y, Disc D.lower D.upper J₀ x y × Point (familyPoints K) y v //
          juxtapose t.2.1.1.1 t.2.2.1.1 = χ},
        o.diskSign (x := x) (y := t.1.1) J₀ t.1.2.1.1.1 t.1.2.1.2.1 *
          memberSign (a := t.1.1) (b := v) o K t.1.2.2.1.1 t.1.2.2.2.1 =
      ∑ᶠ t : {t : Σ y, Point (familyPoints K) x y × Disc D.lower D.upper J₁ y v //
          juxtapose t.2.1.1.1 t.2.2.1.1 = χ},
        memberSign (a := x) (b := t.1.1) o K t.1.2.1.1.1 t.1.2.1.2.1 *
          o.diskSign (x := t.1.1) (y := v) J₁ t.1.2.2.1.1 t.1.2.2.2.1 := by
  obtain ⟨N, e, Tg⟩ := A.exists_isStripTarget
  obtain ⟨hline, l, hfin, hl, hl₀, hl₁⟩ := exists_isEndSystem_familyPoints hk A hp hp' hJ₀ hr₀
    hJ₁ hr₁ hjoin hK hreg Tg x v χ hχ
  exact finsum_diskSign_memberSign_eq_of_isEndSystem A hp hp' hI hF hS hJ₀ hm₀ hs₀ hJ₁ hm₁ hs₁
    hjoin hK hreg hχ Tg.isClosedEmbedding.isEmbedding hline hfin hl hl₀ hl₁
    (fun t r hr =>
      have hd := (TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J₀, hJ₀⟩)).1 hr
      A.isRegularDisc_of_isMinusRegular hJ₀ hr₀ hd.1 (GLUA.exists_ne_of_isMaslovIndex
        D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x.2 t.1.2.1.1.2 one_ne_zero hd.1.1
          hd.2))
    fun t r hr =>
      have hd := (TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J₁, hJ₁⟩)).1 hr
      A.isRegularDisc_of_isMinusRegular hJ₁ hr₁ hd.1 (GLUA.exists_ne_of_isMaslovIndex
        D.isCurveFamily_lower D.isCurveFamily_upper D.crosses t.1.1.2 t.1.2.2.1.2 one_ne_zero
          hd.1.1 hd.2)

end PointedDiagram

end FarFloer.Signs
