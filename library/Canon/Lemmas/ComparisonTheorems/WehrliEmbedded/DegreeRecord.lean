/-
The degree of the record of an embedded surface.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.EulerMeasureFinite
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.EulerMeasurePieces
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.GradedRestriction
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.SurfacePieces
import Canon.Lemmas.Surface.TypeEuler

/-!
# The degree of a record

The dotted cobordism that records an embedded surface with dots has as degree the Euler
characteristic of the surface minus half the number of boundary points and twice the number of dots.

## Main results

* `ComparisonTheorems.WehrliEmbedded.Records.deg_eq`,
  `ComparisonTheorems.WehrliEmbedded.Records.deg_eq_eulerMeasure`: the degree.
* `ComparisonTheorems.WehrliEmbedded.ForgetsEmbedding.keepsDegree`: a functor that forgets the embedding
  keeps the degree.
-/

open Set Function Topology CategoryTheory AlgebraicTopology BarNatan BarNatan.CylinderCobordism
open FurtherNotions KhovanovB.Wehrli

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

variable {k : ℕ} {X Y : Smoothing k} {p : Fin k → ℂ} {γ : X.Loop → Set ℂ} {γ' : Y.Loop → Set ℂ}
  {T T' : Set ℂ} {S D : Set (ℂ × ℝ)}

/-- The components of a surface share out the dots on it. -/
theorem sum_ncard_inter_pieces [Fintype (pieces S)] (hD : D.Finite) (hDS : D ⊆ S) :
    ∑ K : pieces S, (D ∩ K).ncard = D.ncard := by
  have hd : Pairwise (Disjoint on fun K : pieces S => D ∩ (K : Set (ℂ × ℝ))) := by
    rintro ⟨K, x, hx, rfl⟩ ⟨L, y, hy, rfl⟩ hKL
    refine disjoint_left.2 fun z hz hz' => hKL (Subtype.ext ?_)
    exact (connectedComponentIn_eq hz.2).trans (connectedComponentIn_eq hz'.2).symm
  have hU : D = ⋃ K : pieces S, D ∩ K := by
    ext z
    refine ⟨fun hz => mem_iUnion.2 ⟨⟨_, mem_image_of_mem _ (hDS hz)⟩, hz,
      mem_connectedComponentIn (hDS hz)⟩, fun hz => ?_⟩
    obtain ⟨K, hK⟩ := mem_iUnion.1 hz
    exact hK.1
  conv_rhs => rw [hU]
  rw [ncard_iUnion_of_finite (fun K => hD.inter_of_left _) hd, finsum_eq_sum_of_fintype]

/-- **The degree of a record** is the Euler characteristic of the surface minus half the number of
boundary points and twice the number of dots. -/
theorem Records.deg_eq {C : DottedCobordism X Y} (h : Records p γ γ' S D C) (hp : Injective p)
    (hX : RecordsCurve p T X γ) (hY : RecordsCurve p T' Y γ') (hS : IsCobordism (range p) T T' S)
    (hD : D.Finite) (hDS : D ⊆ S) :
    C.deg = eulerCharacteristic S - (k / 2 : ℕ) - 2 * D.ncard := by
  obtain ⟨P, hP⟩ := exists_areComponents hX hY hS hD
  have hneat := hS.2.2.2.2.1
  have hfin := finite_pieces_of_isNeatSurface hneat hS.2.2.1 hS.2.2.2.1
  have := hfin.1.fintype
  have := locallyConnectedSpace_of_isNeatSurface hneat hS.2.2.2.1
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_isNeatSurface hneat hS.2.2.1 hS.2.2.2.1
  rw [(hP.records_iff hX hY hS).1 h, P.deg_record_eq, eulerCharacteristic_eq_sum_pieces hN,
    ← sum_ncard_inter_pieces hD hDS, Nat.cast_sum]
  congr 2
  · refine Finset.sum_congr rfl fun K _ => ?_
    rw [(hP.isOfType hp hX hY hS K).eulerCharacteristic_eq_of_compact.2]
  · refine Finset.sum_congr rfl fun K _ => ?_
    have h1 := (hP.hasGenusAndDots K).2
    rw [← (hD.inter_of_left _).cast_ncard_eq] at h1
    exact_mod_cast h1.symm

/-- The degree of the record of a decorated cobordism, between curves without shifts. -/
theorem Records.deg_eq_eulerMeasure {S : DecoratedCobordism (range p) T T'}
    {C : DottedCobordism X Y} (h : Records p γ γ' S.surface S.dots C) (hp : Injective p)
    (hX : RecordsCurve p T X γ) (hY : RecordsCurve p T' Y γ') :
    (C.deg : ℚ) = S.eulerMeasure - 2 * S.dots.ncard := by
  have h1 : (range p).ncard = k := by
    rw [← image_univ, ncard_image_of_injective _ hp, ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have h2 : ((k / 2 : ℕ) : ℚ) = k / 2 := Nat.cast_div_charZero (even_iff_two_dvd.1 X.even)
  rw [h.deg_eq hp hX hY S.isCobordism S.finite_dots S.dots_subset_surface,
    DecoratedCobordism.eulerMeasure, h1]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, h2]

/-- **A functor that forgets the embedding keeps the degree.** -/
theorem ForgetsEmbedding.keepsDegree {F : EmbeddedCobEll (range p) ⥤ CobEll k}
    (hF : ForgetsEmbedding p F) (hp : Injective p) : KeepsDegree F := by
  obtain ⟨-, γ, hγ, h⟩ := hF
  intro O O' S
  obtain ⟨C, hC, e⟩ := h O O' S
  exact ⟨C, hC.deg_eq_eulerMeasure hp (hγ O) (hγ O'), e⟩

end ComparisonTheorems.WehrliEmbedded
