import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.Cotensor
import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.Embedding
import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.Smash

/-!
# Families of maps over compact spaces

## Main results

* `ComplementaryLemmas.continuous_comp_family`: composition with the members of a continuous family of maps
  over a locally compact space is continuous.
* `ComplementaryLemmas.ThomFamily.precomp`: families of maps from Thom spaces, as maps to cotensors.
-/

open CategoryTheory CoordinateFree OnePoint Topology TensorProduct

noncomputable section

namespace ComplementaryLemmas

/-- Composition with the members of a continuous family of maps over a locally compact space is
continuous. -/
theorem continuous_comp_family {Q X Y Z : Type*} [TopologicalSpace Q] [LocallyCompactSpace Q]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] (a : Q → C(X, Y))
    (ha : Continuous fun p : Q × X => a p.1 p.2) :
    Continuous fun p : C(Y, Z) × Q => p.1.comp (a p.2) := by
  refine ContinuousMap.continuous_compactOpen.2 fun K hK O hO => isOpen_iff_mem_nhds.2 ?_
  rintro ⟨f, q⟩ hq
  have h : ∀ᶠ r in 𝓝 q, ∀ x ∈ K, f (a r x) ∈ O :=
    hK.eventually_forall_of_forall_eventually (x₀ := q) (P := fun r x => f (a r x) ∈ O)
      fun x hx => (hO.preimage (f.continuous.comp ha)).mem_nhds (x := (q, x)) (hq hx)
  obtain ⟨P, hP, hPs, hPc⟩ := LocallyCompactSpace.local_compact_nhds q _ h
  have hK' : IsCompact ((fun p : Q × X => a p.1 p.2) '' (P ×ˢ K)) := (hPc.prod hK).image ha
  have hf : Set.MapsTo f ((fun p : Q × X => a p.1 p.2) '' (P ×ˢ K)) O := by
    rintro _ ⟨⟨r, x⟩, ⟨hr, hx⟩, rfl⟩
    exact hPs hr x hx
  refine Filter.mem_of_superset
    (prod_mem_nhds ((ContinuousMap.isOpen_setOfPred_mapsTo hK' hO).mem_nhds hf) hP) ?_
  rintro ⟨f', r⟩ ⟨hf', hr⟩ x hx
  exact hf' ⟨(r, x), ⟨hr, hx⟩, rfl⟩

variable {G : Type} [Group G] [TopologicalSpace G]
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The precomposites of a map from Thom spaces with the morphisms from `V` to `W`. -/
def ThomFamily.precomp {e : U} (he : e ≠ 0) {X : GLPrespectrum 𝒰}
    (k : ThomFamily (tensorCopy V e) X) :
    ThomFamily (tensorCopy W e) (X.cotensor (OrthogonalEmbeddingSpace V W)) :=
  have hc (Z : 𝒰.indexingSet) {K : Set (LinearIsometrySpace (W ⊗[ℝ] U) U)} (hK : IsCompact K) :
      Continuous fun x : OnePoint {q : ThomPoint (tensorCopy W e) Z.1 // q.isometry ∈ K} ×
          OrthogonalEmbeddingSpace V W => x.1.elim (X.base Z) fun q => x.2.elim (X.base Z) fun b =>
            k.map (q.1.comp ((embeddingPair b).tensor e)) := by
    have := Z.2.1
    obtain ⟨K', hK', h, hc⟩ := exists_isCompact_precomp (V := V) e he (Z := Z.1) hK
    refine ((k.continuous_map Z K' hK').comp
      (hc.prodMk (continuous_const (y := ())))).congr fun x => ?_
    obtain ⟨q, b⟩ := x
    induction q using OnePoint.rec with
    | infty => rfl
    | coe q => induction b using OnePoint.rec <;> rfl
  { map := fun {Z} q => (⟨fun b => b.elim (X.base Z) fun b =>
        k.map (q.comp ((embeddingPair b).tensor e)), by
      let s : OnePoint {q' : ThomPoint (tensorCopy W e) Z.1 //
          q'.isometry ∈ ({q.isometry} : Set (LinearIsometrySpace (W ⊗[ℝ] U) U))} :=
        OnePoint.some ⟨q, Set.mem_singleton _⟩
      exact (hc Z isCompact_singleton).comp ((continuous_const (y := s)).prodMk continuous_id)⟩ :
        C(OrthogonalEmbeddingSpace V W, X.space Z))
    map_comp := fun {Z Z'} r q => ContinuousMap.ext fun b => by
      induction b using OnePoint.rec with
      | infty => exact (X.isom_base r).symm
      | coe b =>
        exact (congrArg (fun p => k.map p) (ThomPoint.comp_assoc r q _)).trans (k.map_comp r _)
    continuous_map := fun Z K hK => ((ContinuousMap.curry ⟨_, hc Z hK⟩).continuous.comp
      continuous_fst).congr fun x => by
        obtain ⟨q, _⟩ := x
        induction q using OnePoint.rec <;> rfl }

end ComplementaryLemmas
