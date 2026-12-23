/-
Maps of curves near a pair are curves near a broken curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.BrokenApproximation
import Canon.Lemmas.BorderedFloer.Strips.Gluing.BrokenEuler
import Canon.Lemmas.BorderedFloer.Strips.Gluing.BrokenLength

/-!
# Late curves near a pair

Tautological maps of embedded curves of a class that get ever nearer two maps of index-one classes
moved far apart are those of curves whose translates approximate both, that have over the neck
values near every crossing of the generator between them, and whose sources have the Euler
characteristic of the glued source: what is needed for their sources to be the broken one.

## Main results

* `BorderedFloer.Strips.exists_late_of_isNearPair`: the curves and these properties.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter Metric HeegaardFloer FloerAnalysis AlgebraicTopology

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X₁ : Type} [TopologicalSpace X₁] [ChartedSpace (EuclideanHalfSpace 2) X₁]
  {X₂ : Type} [TopologicalSpace X₂] [ChartedSpace (EuclideanHalfSpace 2) X₂]
  {J : H.StructureFamily} {x y z : H.Generator} {n n₁ n₂ : H.Surface → ℤ}
  {ρs₁ ρs₂ : List (Finset (Fin (4 * k) × Fin (4 * k)))} {N : Set H.Surface} {V : H.Surface → ℂ}
  {Pm₁ Pp₁ E₁ : Set X₁} {u₁ : X₁ → H.Surface} {v₁ : X₁ → ℂ}
  {Pm₂ Pp₂ E₂ : Set X₂} {u₂ : X₂ → H.Surface} {v₂ : X₂ → ℂ}
  {w₁ w₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {G : Type*} [MetricSpace G] {e : SymmetricProductSpace H.Surface H.genus → G}

/-- **Late curves near a pair.** -/
theorem exists_late_of_isNearPair (hN : N ∈ 𝓝 H.puncture) (hV : IsAngularField H V)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (h₁ : H.IsEmbeddedCurve J x z ρs₁ Pm₁ Pp₁ E₁ u₁ v₁) (hw₁ : IsTautological H Pm₁ Pp₁ u₁ v₁ w₁)
    (hn₁ : H.IsDomain u₁ n₁)
    (h₂ : H.IsEmbeddedCurve J z y ρs₂ Pm₂ Pp₂ E₂ u₂ v₂) (hw₂ : IsTautological H Pm₂ Pp₂ u₂ v₂ w₂)
    (hn₂ : H.IsDomain u₂ n₂) (hsum : EqOn n (n₁ + n₂) (H.alphaSet ∪ H.betaSet)ᶜ)
    (he : Topology.IsEmbedding e) (w : ℕ → tautMaps H J x y n (ρs₁ ++ ρs₂))
    {c₁ c₂ ε : ℕ → ℝ} (hapart : Tendsto (fun j => c₂ j - c₁ j) atTop atTop)
    (hε : Tendsto ε atTop (𝓝 0))
    (hnear : let _ := he.comapMetricSpace
      ∀ j, Orbits.IsNearPair w₁ w₂ (c₁ j) (c₂ j) (ε j) (w j).1) :
    ∃ (Xn : ℕ → Type) (_ : ∀ j, TopologicalSpace (Xn j))
      (_ : ∀ j, ChartedSpace (EuclideanHalfSpace 2) (Xn j)) (Pmn Ppn En : ∀ j, Set (Xn j))
      (un : ∀ j, Xn j → H.Surface) (vn : ∀ j, Xn j → ℂ),
      (∀ j, H.IsEmbeddedCurve J x y (ρs₁ ++ ρs₂) (Pmn j) (Ppn j) (En j) (un j) (vn j) ∧
        IsTautological H (Pmn j) (Ppn j) (un j) (vn j) (w j).1) ∧
      IsEmbeddedApproximationOn H (closedBall 0 1 \ {-1}) J (fun _ => J) x z ρs₁ x y (ρs₁ ++ ρs₂)
        Pm₁ Pp₁ E₁ u₁ v₁ w₁ Pmn Ppn En un (fun j q => vn j q - c₁ j * Complex.I) ∧
      IsEmbeddedApproximationOn H (closedBall 0 1 \ {1}) J (fun _ => J) z y ρs₂ x y (ρs₁ ++ ρs₂)
        Pm₂ Pp₂ E₂ u₂ v₂ w₂ Pmn Ppn En un (fun j q => vn j q - c₂ j * Complex.I) ∧
      (∀ O : H.Surface → Set H.Surface, (∀ a ∈ z.1, O a ∈ 𝓝 a) → ∃ R : ℝ, ∀ᶠ j in atTop,
        ∀ c : ℂ, c.re ∈ Icc (0 : ℝ) 1 → c₁ j + R ≤ c.im → c.im ≤ c₂ j - R →
          ∀ a ∈ z.1, ∃ q, q ∉ Pmn j ∪ Ppn j ∧ vn j q = c ∧ un j q ∈ O a) ∧
      ∀ j, eulerCharacteristic (Xn j) =
        eulerCharacteristic X₁ + eulerCharacteristic X₂ - H.genus := by
  choose Xn tX cX Pmn Ppn En un vn hc hn hw using fun j => (w j).2
  let := he.comapMetricSpace
  set m : ℕ → ℝ := fun j => (c₁ j + c₂ j) / 2
  have hhalf : Tendsto (fun j => (c₂ j - c₁ j) / 2) atTop atTop :=
    hapart.atTop_div_const two_pos
  have hlow : ∀ δ > 0, ∀ᶠ j in atTop, ∀ (s : I) (t : ℝ), t ≤ m j →
      dist ((w j).1 (StripPath.stripPoint (t, s))) (w₁ (StripPath.stripPoint (t - c₁ j, s))) ≤ δ :=
    fun δ hδ => (hε.eventually (eventually_le_nhds hδ)).mono fun j hj s t ht =>
      ((hnear j s t).1 ht).trans hj
  have hhigh : ∀ δ > 0, ∀ᶠ j in atTop, ∀ (s : I) (t : ℝ), m j ≤ t →
      dist ((w j).1 (StripPath.stripPoint (t, s))) (w₂ (StripPath.stripPoint (t - c₂ j, s))) ≤ δ :=
    fun δ hδ => (hε.eventually (eventually_le_nhds hδ)).mono fun j hj s t ht =>
      ((hnear j s t).2 ht).trans hj
  obtain ⟨htop, hz⟩ := apply_topPoint_eq_bottomPoint (isSimpleCurve_of_isCurve h₁) hw₁
    (isSimpleCurve_of_isCurve h₂) hw₂
  refine ⟨Xn, tX, cX, Pmn, Ppn, En, un, vn, fun j => ⟨hc j, hw j⟩, ?_, ?_, ?_, fun j => ?_⟩
  · refine isEmbeddedApproximationOn_translate h₁ hw₁ hc hw tendsto_const_nhds c₁ sdiff_subset
      fun p hp => StripPath.tendsto_translate_of_near_below
        (hhalf.congr fun j => by simp only [m]; ring) hlow fun h => hp.2 ?_
    rw [h]
    simp [StripPath.topPoint]
  · refine isEmbeddedApproximationOn_translate h₂ hw₂ hc hw tendsto_const_nhds c₂ sdiff_subset
      fun p hp => StripPath.tendsto_translate_of_near_above
        (hhalf.congr fun j => by simp only [m]; ring) hhigh fun h => hp.2 ?_
    rw [h]
    simp [StripPath.bottomPoint]
  · exact exists_radius_crossings (fun j => isSimpleCurve_of_isCurve (hc j)) hw hz
      fun O hO => StripPath.exists_radius_between htop hlow hhigh hO
  · exact eulerCharacteristic_add hN hV hJ hJ h₁ h₂ (hc j) hn₁ hn₂ (hn j) hsum

end BorderedFloer.Strips
