import Canon.ClassicalLanglands.BeilinsonDrinfeld
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Points
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.GraphChart
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Affine charts around the graphs of a point

An affine chart of a point `x` of `X^I` over `Spec R` is an open immersion of `Spec S` into
`X × Spec R` through which every graph of `x` factors.  In a graph chart the complement of the
graphs is the basic open of the equation of the divisor.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

namespace AlgebraicGeometry.BeilinsonDrinfeld

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  {A R S : Type u} [CommRing A] [Algebra k A] [CommRing R] [Algebra k R] [CommRing S]
  [Algebra k S] [Algebra R S] [IsScalarTower k R S]
  (w : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X) (a : A →ₐ[k] S)

variable (R) in
/-- The map `Spec S ⟶ X × Spec R` given by an algebra map from the functions of an affine piece
of `X` and the structure map. -/
def chartMap : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X ⊗ (Spec (.of R)).asOver (Spec (.of k)) :=
  lift (algHomEquivSpec a ≫ w) (algHomEquivSpec (IsScalarTower.toAlgHom k R S))

/-- An affine chart around the graphs of a point: the chart map is an open immersion and the
coordinates of the point come from sections of the chart. -/
structure IsPointChart {I : Type u} [Finite I]
    (x : (Spec (.of R)).asOver (Spec (.of k)) ⟶ power X I) (σ : I → S →ₐ[R] R) : Prop where
  /-- The chart is open. -/
  isOpenImmersion : IsOpenImmersion (chartMap R w a).left
  /-- The coordinates are the sections. -/
  coord_eq : ∀ i, coord x i = algHomEquivSpec (((σ i).restrictScalars k).comp a) ≫ w

namespace IsPointChart

variable {w a} {I : Type u} [Finite I] {x : (Spec (.of R)).asOver (Spec (.of k)) ⟶ power X I}
  {σ : I → S →ₐ[R] R}

/-- A graph factors through the chart by the section. -/
theorem graph_eq (h : IsPointChart w a x σ) (i : I) :
    graph (coord x i) = algHomEquivSpec ((σ i).restrictScalars k) ≫ chartMap R w a := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [graph, lift_fst, Category.assoc, chartMap, lift_fst, h.coord_eq, algHomEquivSpec_comp,
      Category.assoc]
  · rw [graph, lift_snd, Category.assoc, chartMap, lift_snd, ← algHomEquivSpec_comp,
      ← algHomEquivSpec_id]
    congr 1
    exact AlgHom.ext fun r => ((σ i).commutes r).symm

/-- A point of the chart lies on a graph exactly when it lies in the zeros of the kernel of the
section. -/
theorem mem_range_graph_iff (h : IsPointChart w a x σ) (i : I) (z : PrimeSpectrum S) :
    (chartMap R w a).left z ∈ Set.range (graph (coord x i)).left ↔
      RingHom.ker (σ i) ≤ z.asIdeal := by
  have := h.isOpenImmersion
  have hsurj : Function.Surjective (σ i).toRingHom := fun r => ⟨algebraMap R S r, (σ i).commutes r⟩
  have hrange := range_comap_of_surjective R (σ i).toRingHom hsurj
  have hz : z ∈ Set.range (PrimeSpectrum.comap (σ i).toRingHom) ↔
      RingHom.ker (σ i) ≤ z.asIdeal := by
    rw [hrange, PrimeSpectrum.mem_zeroLocus]
    rfl
  rw [← hz, h.graph_eq i]
  refine ⟨fun ⟨t, ht⟩ => ⟨t, (chartMap R w a).left.isOpenEmbedding.injective ht⟩, ?_⟩
  rintro ⟨t, rfl⟩
  exact ⟨t, rfl⟩

variable [IsSeparated X.hom] {y : S} {l : List (S →ₐ[R] R)}

open Polynomial in
/-- **In a graph chart the complement of the graphs is the basic open of the divisor.** -/
theorem mem_offGraphs_iff (h : IsPointChart w a x σ)
    (hy : BeilinsonDrinfeldGrassmannian.IsGraphChart y l) (hl : ∀ t, t ∈ l ↔ ∃ i, σ i = t)
    (z : PrimeSpectrum S) :
    (chartMap R w a).left z ∈ offGraphs x ↔
      aeval y (BeilinsonDrinfeldGrassmannian.graphPoly y l) ∉ z.asIdeal := by
  rw [mem_offGraphs, BeilinsonDrinfeldGrassmannian.graphPoly, map_list_prod, List.map_map]
  refine Iff.trans ⟨fun hg hmem => ?_, fun hf i hi => hf ?_⟩ Iff.rfl
  · obtain ⟨b, hb, hbz⟩ : ∃ b ∈ l, y - algebraMap R S (b y) ∈ z.asIdeal := by
      by_contra hne
      push Not at hne
      refine absurd hmem ?_
      clear hmem hg hy hl
      induction l with
      | nil => simpa using z.asIdeal.one_notMem
      | cons c l' ih =>
        simp only [List.map_cons, List.prod_cons]
        intro h1
        rcases z.isPrime.mem_or_mem h1 with h2 | h2
        · exact hne c (by simp) (by simpa using h2)
        · exact ih (fun b hb => hne b (List.mem_cons_of_mem _ hb)) h2
    obtain ⟨i, rfl⟩ := (hl b).1 hb
    exact hg i ((h.mem_range_graph_iff i z).2 ((hy.ker_le _ hb).trans
      ((Ideal.span_singleton_le_iff_mem _).2 hbz)))
  · have hb : σ i ∈ l := (hl _).2 ⟨i, rfl⟩
    have hyz : y - algebraMap R S (σ i y) ∈ z.asIdeal :=
      (h.mem_range_graph_iff i z).1 hi (by simp)
    refine z.asIdeal.mem_of_dvd (List.dvd_prod (List.mem_map.2 ⟨σ i, hb, rfl⟩)) ?_
    simpa using hyz

/-- The chart and the complement of the graphs cover `X × Spec R`. -/
theorem mem_range_or_mem_offGraphs (h : IsPointChart w a x σ)
    (p : (X ⊗ (Spec (.of R)).asOver (Spec (.of k))).left) :
    p ∈ Set.range (chartMap R w a).left ∨ p ∈ offGraphs x := by
  refine or_iff_not_imp_right.2 fun hp => ?_
  rw [mem_offGraphs] at hp
  push Not at hp
  obtain ⟨i, t, rfl⟩ := hp
  rw [h.graph_eq i]
  exact ⟨_, rfl⟩

variable {K : Type u} [CommRing K] [Algebra k K] [Algebra S K] [IsScalarTower k S K]

open Polynomial in
omit [Algebra k K] [IsScalarTower k S K] in
/-- In a graph chart the spectrum of the localisation at the divisor is the part of the chart
outside the graphs. -/
theorem range_algebraMap_eq_preimage (h : IsPointChart w a x σ)
    (hy : BeilinsonDrinfeldGrassmannian.IsGraphChart y l) (hl : ∀ t, t ∈ l ↔ ∃ i, σ i = t)
    [IsLocalization.Away (aeval y (BeilinsonDrinfeldGrassmannian.graphPoly y l)) K] :
    Set.range (PrimeSpectrum.comap (algebraMap S K)) =
      (chartMap R w a).left ⁻¹' (offGraphs x : Set _) := by
  rw [PrimeSpectrum.localization_away_comap_range K
    (aeval y (BeilinsonDrinfeldGrassmannian.graphPoly y l))]
  exact Set.ext fun z => (h.mem_offGraphs_iff hy hl z).symm

open Polynomial in
/-- The map from the localised chart to the complement of the graphs. -/
def offChartMap (h : IsPointChart w a x σ)
    (hy : BeilinsonDrinfeldGrassmannian.IsGraphChart y l) (hl : ∀ t, t ∈ l ↔ ∃ i, σ i = t)
    [IsLocalization.Away (aeval y (BeilinsonDrinfeldGrassmannian.graphPoly y l)) K] :
    (Spec (.of K)).asOver (Spec (.of k)) ⟶
      Over.mk ((offGraphs x).ι ≫ (X ⊗ (Spec (.of R)).asOver (Spec (.of k))).hom) :=
  Over.homMk
    (IsOpenImmersion.lift (offGraphs x).ι
      (algHomEquivSpec (IsScalarTower.toAlgHom k S K) ≫ chartMap R w a).left (by
        rintro _ ⟨q, rfl⟩
        rw [Scheme.Opens.range_ι]
        exact (Set.ext_iff.1 (h.range_algebraMap_eq_preimage (K := K) hy hl)
          (PrimeSpectrum.comap (algebraMap S K) q)).1 ⟨q, rfl⟩))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (IsOpenImmersion.lift_fac _ _ _)).trans
      (Over.w (algHomEquivSpec (IsScalarTower.toAlgHom k S K) ≫ chartMap R w a))))

open Polynomial in
/-- The restriction of the chart to the complement of the graphs. -/
theorem offChartMap_comp (h : IsPointChart w a x σ)
    (hy : BeilinsonDrinfeldGrassmannian.IsGraphChart y l) (hl : ∀ t, t ∈ l ↔ ∃ i, σ i = t)
    [IsLocalization.Away (aeval y (BeilinsonDrinfeldGrassmannian.graphPoly y l)) K] :
    h.offChartMap (K := K) hy hl ≫ openInclusion (offGraphs x) =
      algHomEquivSpec (IsScalarTower.toAlgHom k S K) ≫ chartMap R w a :=
  Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)

end IsPointChart

end AlgebraicGeometry.BeilinsonDrinfeld
