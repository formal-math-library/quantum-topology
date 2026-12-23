/-
Two regular rigid triangles form an end of a space of rectangles at large heights.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEndSets
import Canon.Lemmas.FloerAnalysis.TRI.RectangleGlued
import Canon.Lemmas.FloerAnalysis.TRI.RectangleMovedEnds
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckMembers
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckPieces
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePerturbation
import Canon.Lemmas.FloerAnalysis.TRI.RectangleRegularity

/-!
# The end of a pair of triangles

For a family over rectangles that at large heights is plumbed from two families over triangles,
two regular triangles of index zero with a common vertex form one end of the space of rectangles
of the class of their splice: near them there is exactly one rectangle of each large height
(Ozsváth and Szabó, Theorem 8.16).

## Main results

* `FloerAnalysis.MultiAnalyticData.isGluedEnd_neckEndSet_of_pieces`: the end of two pieces.
* `FloerAnalysis.MultiAnalyticData.isGluedEnd_neckEndSet`: the end.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter Topology HeegaardFloer

noncomputable section

namespace FloerAnalysis

/-- At the origin of the strip a Whitney triangle takes its middle vertex. -/
theorem IsWhitneyTriangle.apply_stripPointIn_zero {X : Type*} [TopologicalSpace X]
    {Tα Tβ Tγ : Set X} {x y v : X} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u) (s : Icc (0 : ℝ) 1) (hs : (s : ℝ) = 0) :
    u (GLUB.stripPointIn s 0) = y := by
  have hmem : (-1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  rw [GLUB.apply_stripPointIn, hs]
  simpa [stripForm, stripMap_zero_eq] using
    (StripDisc.diskExtension_apply hmem).trans (hu.2.1 ⟨-1, hmem⟩ rfl)

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {Jij Jjl Jil Jlo Jio : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : ℝ}

/-- **Two nondegenerate pieces form an end at large heights** of a family with moved coordinates
whose coefficients there tend to theirs.

Route: the glued zeros as members of the space, and the reduction of ends with a modulus. -/
theorem isGluedEnd_neckEndSet_of_pieces (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    (hp : 2 < p) (hp' : p ≠ ⊤)
    {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    {ς : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
    (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P ς J)
    {K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {TJ : ℝ}
    (hJT : ∀ S > TJ, ∀ z, (2 * S, z) ∈ rectangleDomain → J (2 * S, z) = K S z)
    {x₁ y₁ w y₂ v : SymmetricProductSpace D.Surface D.d}
    {F₁ F₂ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {u₁ u₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ₁ Ψ₂ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V₁ V₂ : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W₁ W₂ : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    {Q : Bool → Punctured.PuncturedPiece (CR.realSubspace D.d) isSpaced_zero p (Fin 0 → ℝ)}
    (h : IsNeckPieces (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x₁ y₁ w y₂ v F₁ F₂ u₁ u₂
      Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R Q)
    {R₀ B : ℝ} (hR₀ : R + 1 ≤ R₀) (hB : HasNeckCoefficients Q Φ₁ Φ₂ K R₀ B)
    (hsmooth : ∀ᶠ S in atTop, HasSmoothGluedCoefficients S ρ Φ₁ Φ₂ (K S))
    (hw₁ : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x₁ y₁ w u₁)
    (hw₂ : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) w y₂ v u₂)
    {k : RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x₁ y₁ y₂ v}
    (hk : k = spliceFirstPair (Quot.mk _ ⟨u₁, hw₁⟩) (Quot.mk _ ⟨u₂, hw₂⟩))
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W} (he : IsEmbedding e) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
    IsGluedEnd (neckEndSet (fun a : ↥(rectangleModuli J k) => a.1.2) (fun a => a.1.1) u₁ u₂) := by
  have hsq : ∀ L > (0 : ℝ), ∀ z ∈ ball (0 : ℂ) 1,
      ∀ (q : SymmetricProductSpace D.Surface D.d) (ζ : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q),
      J (L, z) q (J (L, z) q ζ) = -ζ := by
    intro L hL z hz
    have hmem : (L, z) ∈ rectangleDomain := ⟨hL, ball_subset_closedBall hz,
      disjoint_left.1 (disjoint_ball_rectangleCorners L) hz⟩
    exact (hJ.nearlySymmetric (L, z) hmem).1.1 0 ⟨le_rfl, zero_le_one⟩
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseMaps_four i j l o
  obtain ⟨n, e', he'⟩ := Δ.exists_isStripTarget
  have hρ : ρ / 2 < ρ := half_lt_self h.joined.fst.radius_pos
  have hrect := h.joined.exists_rectangle_member_of_glued_zero hρ hJT hNc hNo hNd hp hp' hw₁ hw₂
    hk hsq (fun L hL u hu hsm heq => Δ.isHolomorphicRectangle_of_moved hij hlo hio hJ hL
      hu hsm heq) h.radius_eq hB hsmooth
  have hsec := h.joined.exists_section_of_rectangle_member (p := p) (r := ρ / 2) hρ hJT
    (he' j i hij.symm) hp' (k := k) fun a => Δ.rectangle_moved_bounds hij hjl hlo hio
      hJ a.2.1 a.2.2.1 hP a.2.2.2.1 (he' j i hij.symm).contMDiff
  have hL₂ := hasLimits_stripPointIn u₂
  rw [(hw₂.1 (vertexPoint 2) (by simp [vertexPoint])).trans
    (hw₁.2.2.1 (vertexPoint 0) (by simp [vertexPoint])).symm] at hL₂
  refine isGluedEnd_of_modulus_gluing continuous_subtype_val.snd continuous_subtype_val.fst
    (hasLimits_stripPointIn u₁) hL₂ (u₁.continuous.comp GLUB.continuous_stripPointIn)
    (u₂.continuous.comp GLUB.continuous_stripPointIn) ?_ ?_
  · exact h.joined.exists_spliced_rectangle hρ h.radius_eq h.sol_fst h.sol_snd
      hw₁.apply_stripPointIn_zero hw₂.apply_stripPointIn_zero
      apply_stripPointIn_zero_of_mem apply_stripPointIn_height_of_mem hp hp'
      (h.exists_zeros hp hp' hR₀ hB) hrect
  · exact h.joined.exists_forall_eq_of_spliced_rectangle hρ h.radius_eq h.sol_fst h.sol_snd
      apply_stripPointIn_zero_of_mem apply_stripPointIn_height_of_mem hp hp'
      (h.exists_zeros hp hp' hR₀ hB) (fun a a' => rectangleModuli_ext) hsec

/-- **A pair of regular rigid triangles forms an end at large heights.**

Route: the pieces of `exists_neckPieces`, the glued zeros as members of the space, and the
reduction of ends with a modulus. -/
theorem isGluedEnd_neckEndSet (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    (hJij : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jij)
    (hJjl : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jjl)
    (hJil : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jil)
    (hJlo : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jlo)
    (hJio : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jio)
    {F₁ : TriangleFamilySpace (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jij Jjl Jil T}
    {F₂ : TriangleFamilySpace (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jil Jlo Jio T}
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hcoef₁ : HasTriangleCoefficients (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jij Jjl Jil T)
    (hcoef₂ : HasTriangleCoefficients (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jil Jlo Jio T)
    (hfred₁ : HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jij Jjl Jil T p)
    (hfred₂ : HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jil Jlo Jio T p)
    (hindex₁ : HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jij Jjl Jil T p)
    (hindex₂ : HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve l)
      (range ∘ D.curve o) Δ.marked Δ.nearDiagonal Δ.metric Jil Jlo Jio T p)
    {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    {σ : ℝ → ℝ} {Jr : RectangleFields D.Surface D.d}
    (hJr : IsRectangleFamily Δ.nearDiagonal Δ.metric P σ Jr) {TJ : ℝ}
    (hJT : ∀ S > TJ, ∀ z, (2 * S, z) ∈ rectangleDomain →
      Jr (2 * S, z) = rectangleFamily S F₁.1 F₂.1 z)
    {x₁ y₁ w y₂ v : SymmetricProductSpace D.Surface D.d}
    {k₁ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x₁ y₁ w}
    {k₂ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) w y₂ v}
    (hμ₁ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k₁ 0)
    (hμ₂ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) k₂ 0)
    {k : RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x₁ y₁ y₂ v}
    (hk : spliceFirstPair k₁ k₂ = k)
    {u₁ u₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu₁ : u₁ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₁.1 k₁)
    (hu₂ : u₂ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₂.1 k₂)
    (hreg₁ : IsRegularTriangle p F₁.1 (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x₁ y₁ w u₁)
    (hreg₂ : IsRegularTriangle p F₂.1 (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) w y₂ v u₂)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W} (he : IsEmbedding e) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
    IsGluedEnd (neckEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) u₁ u₂) := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, Q, h, hplumb⟩ :=
    Δ.exists_neckPieces hij hjl hil hlo hio hJij hJjl hJil hJlo hJio hp hp' hcoef₁ hcoef₂ hfred₁
      hfred₂ hindex₁ hindex₂ hμ₁ hμ₂ hu₁ hu₂ hreg₁ hreg₂
  obtain ⟨hw₁, hk₁, -⟩ := id hu₁
  obtain ⟨hw₂, hk₂, -⟩ := id hu₂
  subst hk₁ hk₂
  obtain ⟨_, hab₁⟩ := hcoef₁.exists_const h.joined.fst F₁ 0
  obtain ⟨_, hab₂⟩ := hcoef₂.exists_const h.joined.snd F₂ 0
  exact Δ.isGluedEnd_neckEndSet_of_pieces hij hjl hlo hio hp hp' hP hJr.moved
    (K := fun S => rectangleFamily S F₁.1 F₂.1) hJT h le_rfl (h.hasNeckCoefficients hplumb)
    ((eventually_gt_atTop R).mono fun S hS =>
      h.joined.contDiffOn_glue_coefficients hplumb hab₁ hab₂ hS)
    hw₁ hw₂ hk.symm he

end MultiAnalyticData

end FloerAnalysis
