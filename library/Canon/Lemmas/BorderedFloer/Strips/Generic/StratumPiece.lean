/-
The piece of a model that empties a stratum of non-positive index.
-/
import Canon.Lemmas.BorderedFloer.Strips.Generic.Avoidance
import Canon.Lemmas.BorderedFloer.Strips.Generic.ModelPiece
import Canon.Lemmas.BorderedFloer.Strips.Generic.EquationFredholm

/-!
# The piece of a model on a stratum

In a model at a member of a stratum let the equation have, in the sections, a Fredholm derivative
whose index plus the number of parameters is not positive, let directions of perturbation complete
it and let the members of the stratum near it be small zeros.  Then a piece of those zeros, where
all of it is regular, has no member of the stratum near it.

## Main results

* `BorderedFloer.Strips.secondCountableTopology_parameters_sections`: second countability.
* `BorderedFloer.Strips.CurveModel.exists_stratumPiece`: the piece.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover Function
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace BorderedFloer.Strips

/-- Finitely many parameters and a set of families of sections are second countable. -/
theorem secondCountableTopology_parameters_sections {Q : Type} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {ι : Type} [Finite ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp' : p ≠ ⊤) (S : Set (ι → TR.StripSections 1 p)) : SecondCountableTopology (Q × S) := by
  have : Fact (p ≠ ⊤) := ⟨hp'⟩
  have : SecondCountableTopology (Lp ((Fin 1 → ℂ) × (Fin 1 → ℂ) × (Fin 1 → ℂ)) p
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) := inferInstance
  have : SecondCountableTopology (TR.StripSections 1 p) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : ProperSpace Q := FiniteDimensional.proper ℝ Q
  have : SecondCountableTopology (ι → TR.StripSections 1 p) := inferInstance
  have : SecondCountableTopology S := TopologicalSpace.Subtype.secondCountableTopology _
  infer_instance

/-- The piece that avoids a stratum, from the index at the centre. -/
private theorem exists_piece_avoiding_of_index {k : ℕ} {Z : PointedMatchedCircle k}
    {H : AnalyticBorderedDiagram Z} {V : Set H.Surface} [RegularSpace (H.structuresSplitOver V)]
    {Q S L : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S] [SecondCountableTopology (Q × S)]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] (t : StratumType H)
    (J₀ : H.structuresSplitOver V)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    {F : H.structuresSplitOver V → Q × S → L}
    {D : H.structuresSplitOver V → Q × S → Q × S →L[ℝ] L} {w₀ : Q × S} {U : Set (Q × S)}
    (hU : IsOpen U) (hF : ∀ K, ContDiffOn ℝ 1 (F K) U)
    (hd : ∀ K, ∀ η ∈ U, HasFDerivAt (F K) (D K η) η)
    (hD : ContinuousAt (fun a : H.structuresSplitOver V × (Q × S) => D a.1 a.2) (J₀, w₀))
    {T : S →L[ℝ] L} (hT : (D J₀ w₀).comp (ContinuousLinearMap.inr ℝ Q S) = T)
    (hFr : IsFredholm T) (hindex : T.toLinearMap.index + Module.finrank ℝ Q ≤ 0)
    {N : Set (H.structuresSplitOver V)} (hN : N ∈ 𝓝 J₀) {δ : ℝ} (hδ : 0 < δ)
    (hδU : closedBall w₀ δ ⊆ U)
    (hpiece : ∀ piece : H.structuresSplitOver V → Set (Q × S),
      (piece = fun K => {η | K ∈ N ∧ η ∈ closedBall w₀ δ ∧ F K η = 0}) →
      (∀ K, IsCompact (piece K)) ∧ TR.IsSeqCompactFamily piece ∧
        TR.IsRegularityOpen piece (fun K η => Surjective (D K η)) ∧
        ∀ K, ∀ η ∈ piece K, ∃ Ys : Finset (DirectionOf H V), ∃ N' ∈ 𝓝 η,
          ∀ {m : ℕ} (Y : Fin m → DirectionOf H V), (↑Ys ⊆ range Y) → ∀ η' ∈ piece K ∩ N',
            TR.IsNullSingularAt piece (fun K η => Surjective (D K η)) (directionFamily K Y) η')
    (Φ : Q × S → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))
    (hcover : ∀ r > (0 : ℝ), ∀ᶠ q : H.structuresSplitOver V ×
        C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus) in 𝓝 (J₀, w),
      q.2 ∈ stratumMaps H t (q.1 : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) →
        ∃ η ∈ closedBall w₀ r, F q.1 η = 0 ∧ Φ η = q.2) :
    ∃ (W' : Type) (_ : TopologicalSpace W') (_ : SecondCountableTopology W') (_ : RegularSpace W')
      (_ : T0Space W') (piece : H.structuresSplitOver V → Set W')
      (Reg : H.structuresSplitOver V → W' → Prop),
      TR.IsSeqCompactFamily piece ∧ TR.IsRegularityOpen piece Reg ∧
      (∀ K, ∀ η ∈ piece K, ∃ Ys : Finset (DirectionOf H V), ∃ N' ∈ 𝓝 η,
        ∀ {m : ℕ} (Y : Fin m → DirectionOf H V), (↑Ys ⊆ range Y) → ∀ η' ∈ piece K ∩ N',
          TR.IsNullSingularAt piece Reg (directionFamily K Y) η') ∧
      ∀ᶠ q : H.structuresSplitOver V ×
          C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus) in 𝓝 (J₀, w),
        (∀ η ∈ piece q.1, Reg q.1 η) →
          q.2 ∉ stratumMaps H t (q.1 : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) := by
  have : CompleteSpace Q := FiniteDimensional.complete ℝ Q
  subst hT
  exact exists_piece_avoiding t J₀ hU hF hd hN hδ hδU hpiece
    (eventually_bijective_of_surjective (D := fun a : H.structuresSplitOver V × (Q × S) =>
      D a.1 a.2) hD hFr hindex) Φ hcover

namespace CurveModel

open Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X]
  [BorderedRiemannSurface X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) (hv : IsStripMap v Pm Pp)
  (hL : M.cover.IsFrame (M.cover.frameChange M.centre))
  {L' : Fin M.cover.size → Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
  (hL' : M.cover.IsFrame L') {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ⊤)
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  (ℓ : Q →L[ℝ] M.data.Parameter)

/-- **The piece of a stratum.** -/
theorem exists_stratumPiece (hp : 2 < p) (t : StratumType H) (K₀ : H.structuresSplitOver V)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    {w₀ : Q × (M.cover.system hv hL).sections p}
    (hw₀ : w₀ ∈ M.structureDomain hv hL ℓ)
    {T : (M.cover.system hv hL).sections p →L[ℝ] (M.cover.system hv hL').values p}
    (hT : (M.structureDeriv hv hL hL' hp' ℓ K₀ w₀).comp
      (ContinuousLinearMap.inr ℝ Q ((M.cover.system hv hL).sections p)) = T)
    (hF : IsFredholm T)
    (hindex : T.toLinearMap.index + Module.finrank ℝ Q ≤ 0)
    {m₀ : ℕ} (Y₀ : Fin m₀ → DirectionOf H V)
    (hsurj : ∀ l, ∃ (c : Fin m₀ → ℝ) (ξ : Q × (M.cover.system hv hL).sections p),
      M.structureDeriv hv hL hL' hp' ℓ K₀ w₀ ξ +
        ∑ i, c i • M.structureDirection hv hL hL' hp' ℓ (Y₀ i) K₀ w₀ = l)
    (Φ : Q × (M.cover.system hv hL).sections p →
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))
    (hcover : ∀ r > (0 : ℝ), ∀ᶠ q : H.structuresSplitOver V ×
        C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus) in 𝓝 (K₀, w),
      q.2 ∈ stratumMaps H t (q.1 : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) →
        ∃ η ∈ closedBall w₀ r,
          M.structureEquation hv hL hL' hp' ℓ q.1 η = 0 ∧ Φ η = q.2) :
    ∃ (W' : Type) (_ : TopologicalSpace W') (_ : SecondCountableTopology W') (_ : RegularSpace W')
      (_ : T0Space W') (piece : H.structuresSplitOver V → Set W')
      (Reg : H.structuresSplitOver V → W' → Prop),
      TR.IsSeqCompactFamily piece ∧ TR.IsRegularityOpen piece Reg ∧
      (∀ K, ∀ η ∈ piece K, ∃ Ys : Finset (DirectionOf H V), ∃ N' ∈ 𝓝 η,
        ∀ {m : ℕ} (Y : Fin m → DirectionOf H V), (↑Ys ⊆ range Y) → ∀ η' ∈ piece K ∩ N',
          TR.IsNullSingularAt piece Reg (directionFamily K Y) η') ∧
      ∀ᶠ q : H.structuresSplitOver V ×
          C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus) in 𝓝 (K₀, w),
        (∀ η ∈ piece q.1, Reg q.1 η) →
          q.2 ∉ stratumMaps H t (q.1 : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) := by
  have : SecondCountableTopology (Q × (M.cover.system hv hL).sections p) :=
    secondCountableTopology_parameters_sections hp' _
  have := regularSpace_structuresSplitOver (H := H) (V := V)
  let iG : NormedAddCommGroup (TR.StripSections 1 p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections 1 p) := inferInstance
  have := (M.cover.system hv hL).completeSpace_sections hp hp'
  obtain ⟨hfin, hrange, -⟩ := ker_range_of_comp_inr hT hF
  obtain ⟨N, hN, δ, hδ, hδU, hpiece⟩ := M.exists_modelPiece (hp' := hp') (ℓ := ℓ) hp K₀ hw₀ hrange
    Y₀ hsurj
  obtain ⟨r₀, hr₀, -, -, hcont⟩ := exists_ball_sectionMap (hp := hp) (hp' := hp')
    (hG := M.cover.isProduct_glue hv hL') (ℓ := ℓ) isOpen_univ M.isOpen_params.2.2.1
    M.isContinuousStripFamily_structures hw₀
  have := (M.cover.system hv hL').completeSpace_values (p := p) hp'
  exact exists_piece_avoiding_of_index (S := (M.cover.system hv hL).sections p)
    (L := (M.cover.system hv hL').values p)
    (F := fun K => M.structureEquation hv hL hL' hp' ℓ K)
    (D := fun K η => M.structureDeriv hv hL hL' hp' ℓ K η)
    (U := M.structureDomain hv hL ℓ) t K₀ (M.isOpen_structureDomain (ℓ := ℓ) hp hp')
    (fun K => (M.contDiffOn_structureEquation hp K).of_le (by simp))
    (fun K η hη => M.hasFDerivAt_structureEquation hp K hη)
    (hcont K₀ (mem_univ _) w₀ (mem_ball_self hr₀)) hT hF hindex hN hδ hδU hpiece Φ hcover

end CurveModel

end BorderedFloer.Strips
