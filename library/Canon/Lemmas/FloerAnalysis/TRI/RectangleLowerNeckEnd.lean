/-
Two regular rigid triangles of the second kind form an end of a space of rectangles at small
heights.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleAssociativity
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEndSets
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckEnd
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePerturbation
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnedPairs
import Canon.Lemmas.FloerAnalysis.TRI.TriangleBounds
import Canon.Lemmas.FloerAnalysis.TRI.TurnedNeckCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.TurnedNeckPieces

/-!
# The end of a pair of triangles at small heights

A family over rectangles that at small heights is the flipped model of two families over triangles
is, turned, a family with moved coordinates that at large heights has in joined chart families the
coefficients of the two triangles as its limit.  So two regular triangles of index zero of the
second kind form one end of the turned space at large heights, and the turn carries it to an end
of the space at small heights (Ozsváth and Szabó, §8.4.3).

## Main results

* `FloerAnalysis.IsGluedEnd.preimage`: ends are carried by homeomorphisms.
* `FloerAnalysis.MultiAnalyticData.exists_turnedNeckModel`: the turned family near the neck.
* `FloerAnalysis.MultiAnalyticData.isGluedEnd_lowerNeckEndSet`: the end.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter Topology HeegaardFloer

noncomputable section

namespace FloerAnalysis

universe u

/-- A homeomorphism carries an end to an end. -/
theorem IsGluedEnd.preimage {M M' : Type u} [TopologicalSpace M] [TopologicalSpace M']
    {N : ℝ → Set M} (h : IsGluedEnd N) (φ : M' ≃ₜ M) : IsGluedEnd fun ε => φ ⁻¹' N ε where
  isOpen ε := (h.isOpen ε).preimage φ.continuous
  mono hε hle := preimage_mono (h.mono hε hle)
  no_limit p := by
    obtain ⟨ε, hε, hev⟩ := h.no_limit (φ p)
    exact ⟨ε, hε, (φ.continuous.tendsto p).eventually hev⟩
  exists_length := by
    obtain ⟨L, ε₀, hε₀, hc, hlarge, hglue, ε₁, hε₁, hinj⟩ := h.exists_length
    refine ⟨L ∘ φ, ε₀, hε₀, hc.comp φ.continuous.continuousOn fun _ hu => hu, fun T => ?_,
      fun ε hε => ?_, ε₁, hε₁, fun a ha b hb e => φ.injective (hinj ha hb e)⟩
    · obtain ⟨ε, hε, hT⟩ := hlarge T
      exact ⟨ε, hε, fun a ha => hT _ ha⟩
    · obtain ⟨T, hT⟩ := hglue ε hε
      refine ⟨T, fun g hg => ?_⟩
      obtain ⟨b, hb, rfl⟩ := hT g hg
      exact ⟨φ.symm b, by simpa using hb, by simp⟩

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {Jij Jjl Jjo Jlo Jio : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : ℝ}

/-- **The turned family near a neck at small heights.**  Where the family is the flipped model of
two families, its turn at large heights has coefficients that tend to those of the pieces and are
smooth. -/
theorem exists_turnedNeckModel (hij : i ≠ j) (hjl : j ≠ l) (hjo : j ≠ o) (hlo : l ≠ o)
    {F₃ : TriangleFamilySpace (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jjl Jlo Jjo T}
    {F₄ : TriangleFamilySpace (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jij Jjo Jio T}
    {Jr : RectangleFields D.Surface D.d} {η : ℝ} (hη : 0 < η)
    (hJlow : ∀ h, 0 < h → h < η → ∀ ζ, (h, ζ) ∈ rectangleDomain →
      Jr (h, ζ) = flippedFamily h F₃.1 F₄.1 ζ)
    {x y z v w : SymmetricProductSpace D.Surface D.d}
    {U U₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ₁ Ψ₂ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V₁ V₂ : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W₁ W₂ : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    {P : Bool → Punctured.PuncturedPiece (CR.realSubspace D.d) isSpaced_zero p (Fin 0 → ℝ)}
    (h : IsNeckPieces (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) (torus (range ∘ D.curve i)) y z w v x F₃.1
      (rotateFamily (rotateFamily F₄.1)) U U₂ Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R P) :
    ∃ R₀ B, R + 1 ≤ R₀ ∧
      HasNeckCoefficients P Φ₁ Φ₂ (fun S ζ => turnedFamily Jr (2 * S, ζ)) R₀ B ∧
      ∀ᶠ S in atTop,
        HasSmoothGluedCoefficients S ρ Φ₁ Φ₂ fun ζ => turnedFamily Jr (2 * S, ζ) := by
  obtain ⟨R', hpar⟩ := Δ.exists_isPuncturedCoeff_planeParameter hjl hlo F₃ h.joined.fst
  obtain ⟨R₂, hab₂⟩ := Δ.exists_isPuncturedCoeff_rotateFamily_two (P := EuclideanSpace ℝ (Fin 0))
    (F := fun _ => F₄) hij hjo h.joined.snd isOpen_univ fun x₀ =>
      (contDiffOn_coefficients_family F₄.2.1 x₀).comp contDiff_snd.contDiffOn fun _ hq => hq.2
  have hmodel := eventually_flippedFamily_turn (le_max_right T 1)
    ((isPlumbable_secondPair F₃.2 F₄.2).mono (le_max_left T 1))
  have hsmall : ∀ᶠ S in atTop, 0 < 2 * S ∧ dualHeight (2 * S) < η := by
    filter_upwards [eventually_gt_atTop (dualHeight η), eventually_gt_atTop 0] with S hS hS0
    have h2 : 0 < 2 * S := by linarith
    refine ⟨h2, ?_⟩
    have e : Real.exp (-(π * (2 * S))) < Real.exp (-(π * dualHeight η)) :=
      Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos, dualHeight_pos hη])
    rw [exp_neg_dualHeight hη] at e
    have e' := exp_neg_dualHeight h2
    by_contra hle
    have : Real.exp (-(π * dualHeight (2 * S))) ≤ Real.exp (-(π * η)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (not_lt.1 hle) Real.pi_pos.le))
    linarith
  have hread : ∀ᶠ S in atTop, ∀ q ∈ strip, q ≠ 0 → q ≠ (0, 2 * S) →
      turnedFamily Jr (2 * S, trianglePoint q) =
        flippedFamily (dualHeight (2 * S)) F₃.1 F₄.1
          (rectangleTurn (2 * S) (trianglePoint q)) := by
    filter_upwards [hsmall] with S hS q hq h₀ h₁
    exact hJlow _ (dualHeight_pos hS.1) hS.2 _
      (rectangleTurn_mem_domain (trianglePoint_mem_rectangleDomain hS.1 hq h₀ h₁))
  have hup : ∀ᶠ S in atTop, ∀ q ∈ strip, q ≠ 0 → q ≠ (0, 2 * S) → max T 1 + 1 < q.2 →
      turnedFamily Jr (2 * S, trianglePoint q) =
        rotateFamily (rotateFamily F₄.1) (trianglePoint (q + (0, -(2 * S)))) := by
    filter_upwards [hmodel, hread] with S hS hS' q hq h₀ h₁ ht
    rw [hS' q hq h₀ h₁, (hS q hq h₀ h₁).1 ht]
    rfl
  have hlow : ∀ᶠ S in atTop, ∀ q ∈ strip, q ≠ 0 → q ≠ (0, 2 * S) →
      q.2 < 2 * S - (max T 1 + 1) →
      turnedFamily Jr (2 * S, trianglePoint q) =
          F₃.1 (turnedLowerPoint (2 * S) (trianglePoint q)) ∧
        turnedLowerPoint (2 * S) (trianglePoint q) ∈ puncturedTriangle := by
    filter_upwards [hmodel, hread] with S hS hS' q hq h₀ h₁ ht
    obtain ⟨e, hm⟩ := (hS q hq h₀ h₁).2 ht
    exact ⟨(hS' q hq h₀ h₁).trans e, hm⟩
  obtain ⟨B, hB⟩ := h.joined.hasNeckCoefficients_turned
    (K := fun S ζ => turnedFamily Jr (2 * S, ζ)) hpar hup hlow h.radius_eq
    (half_lt_self h.joined.fst.radius_pos)
    (le_max_right (R + 1) (max R' 0)) h.lead_fst h.zero_fst h.lead_snd h.zero_snd
    F₃.2.2.2.1 F₃.2.2.2.2.1 F₃.2.2.2.2.2
  exact ⟨max (R + 1) (max R' 0), B, le_max_left _ _, hB,
    h.joined.eventually_hasSmoothGluedCoefficients_turned hpar hup hlow hab₂⟩

variable (hij : i ≠ j) (hjl : j ≠ l) (hjo : j ≠ o) (hlo : l ≠ o) (hio : i ≠ o)

include Δ hij in
/-- The turned class of a pair of the second kind of the diagram. -/
theorem turnClass_spliceSecondPair_torus {x y z v w : SymmetricProductSpace D.Surface D.d}
    {k₃ : TriangleClass (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) y z w}
    {k₄ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve o)) x w v} :
    turnClass (spliceSecondPair k₃ k₄) = spliceFirstPair k₃ (rotateClass (rotateClass k₄)) := by
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseMaps_four j l o i
  exact turnClass_spliceSecondPair hNc hNo hNd k₃ k₄

include hij hjl hjo hlo hio in
/-- **A pair of regular rigid triangles of the second kind forms an end at small heights.**

Route: the turned pieces, the turned family near them, and the turn of the space. -/
theorem isGluedEnd_lowerNeckEndSet
    (hJij : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jij)
    (hJjl : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jjl)
    (hJjo : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jjo)
    (hJlo : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jlo)
    (hJio : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jio)
    {F₃ : TriangleFamilySpace (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jjl Jlo Jjo T}
    {F₄ : TriangleFamilySpace (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jij Jjo Jio T}
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hcoef₃ : HasTriangleCoefficients (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jjl Jlo Jjo T)
    (hcoef₄ : HasTriangleCoefficients (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jij Jjo Jio T)
    (hfred₃ : HasTriangleFredholm (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jjl Jlo Jjo T p)
    (hfred₄ : HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jij Jjo Jio T p)
    (hindex₃ : HasTriangleFredholmIndex (range ∘ D.curve j) (range ∘ D.curve l)
      (range ∘ D.curve o) Δ.marked Δ.nearDiagonal Δ.metric Jjl Jlo Jjo T p)
    (hindex₄ : HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve o) Δ.marked Δ.nearDiagonal Δ.metric Jij Jjo Jio T p)
    {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    {σ : ℝ → ℝ} {Jr : RectangleFields D.Surface D.d}
    (hJr : IsRectangleFamily Δ.nearDiagonal Δ.metric P σ Jr) {η : ℝ} (hη : 0 < η)
    (hJlow : ∀ h, 0 < h → h < η → ∀ ζ, (h, ζ) ∈ rectangleDomain →
      Jr (h, ζ) = flippedFamily h F₃.1 F₄.1 ζ)
    {x y z v w : SymmetricProductSpace D.Surface D.d}
    {k₃ : TriangleClass (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) y z w}
    {k₄ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve o)) x w v}
    (hμ₃ : IsTriangleIndex (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) k₃ 0)
    (hμ₄ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) k₄ 0)
    {k : RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x y z v}
    (hk : spliceSecondPair k₃ k₄ = k)
    {U U' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hU : U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₃.1 k₃)
    (hU' : U' ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₄.1 k₄)
    (hreg₃ : IsRegularTriangle p F₃.1 (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) y z w U)
    (hreg₄ : IsRegularTriangle p F₄.1 (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve o)) x w v U')
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W} (he : IsEmbedding e) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
    IsGluedEnd (lowerNeckEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) U
      (turnedUpperTriangle U')) := by
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, Q, h⟩ := Δ.exists_turnedNeckPieces hij hjl hjo hlo
    hio hJij hJjl hJjo hJlo hJio hp hp' hcoef₃ hcoef₄ hfred₃ hfred₄ hindex₃ hindex₄ hμ₃ hμ₄ hU hU'
    hreg₃ hreg₄
  obtain ⟨R₀, B, hR₀, hB, hsmooth⟩ := Δ.exists_turnedNeckModel hij hjl hjo hlo hη hJlow h
  have hclass := Δ.turnClass_spliceSecondPair_torus hij (k₃ := k₃) (k₄ := k₄)
  rw [hk] at hclass
  obtain ⟨hw₁, hk₁, -⟩ := id hU
  obtain ⟨hw', hk₂, -⟩ := id hU'
  subst hk₁ hk₂
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
  have hend := Δ.isGluedEnd_neckEndSet_of_pieces hjl hlo hio.symm hij.symm hp hp'
    (isNearlySymmetricPathFor_turnedPaths hP) hJr.moved.turned (TJ := 0)
    (K := fun S ζ => turnedFamily Jr (2 * S, ζ)) (fun _ _ _ _ => rfl) h hR₀ hB hsmooth
    hw₁ hw'.rotate.rotate hclass he
  exact hend.preimage (turnHomeomorph k)

end MultiAnalyticData

end FloerAnalysis
