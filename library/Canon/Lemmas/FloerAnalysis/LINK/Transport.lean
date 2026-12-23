/-
Diagrams with numbered pairs that a biholomorphism matches have equivalent minus complexes.
-/
import Canon.Lemmas.FloerAnalysis.LINK.MoveChain
import Canon.Lemmas.FloerAnalysis.MINUS.Transport

/-!
# The minus complex of numbered diagrams under biholomorphisms

A biholomorphism of the surfaces that carries the circles and, number by number, the pairs of
basepoints of one diagram to those of another carries data to data, good paths to good paths and
the minus complex to an isomorphic one, with the same changes of the gradings along classes.

## Main results

* `FloerAnalysis.Link.LinkPointed.exists_transport`: the transported data and paths.
* `FloerAnalysis.Link.LinkPointed.areEquivalentForGoodPaths_of_biholomorphism`: the equivalence.
-/

open scoped Manifold ContDiff Topology ENNReal
open HeegaardFloer HeegaardFloer.ModuliTransport Set Filter
open FloerAnalysis.Transport

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

variable {k r : ℕ} {comp : Fin k → Fin r}

/-- **Transport.**  A biholomorphism that carries the circles and the numbered pairs of one
diagram to those of another carries data to data and each good path to a good path whose complex
has square zero when the first has and is equivalent to it up to shifts. -/
theorem exists_transport {P Q : LinkPointed k} {σ : P.D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.D.Surface}
    (hl : range (fun i => range (σ ∘ P.D.lower i)) = range (range ∘ Q.D.lower))
    (hu : range (fun i => range (σ ∘ P.D.upper i)) = range (range ∘ Q.D.upper))
    (hw : ∀ i, Q.w i = σ (P.w i)) (hz : ∀ i, Q.z i = σ (P.z i)) (A : AnalyticData P.D) :
    ∃ A' : AnalyticData Q.D, A'.marked = σ '' A.marked ∧
      ∀ J, IsGood P A J → ∃ J', IsGood Q A' J' ∧
        (P.differential J ∘ₗ P.differential J = 0 →
          Q.differential J' ∘ₗ Q.differential J' = 0) ∧
        (AreRelativelyEquivalent comp P J P J → AreRelativelyEquivalent comp P J Q J') := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨D', w', z', hinj', hrange'⟩ := Q
  obtain ⟨g', k', d', hd1', hd0', S', hS', lo', up', v', hls', hus', hld', hud', htr', hwi',
    hwn', hlc', huc'⟩ := D'
  have hσ : Function.Injective (⇑σ) := σ.injective
  have hdd : d' = P.D.d := by
    have hi : Function.Injective fun i => range (σ ∘ P.D.lower i) := fun i i' hii' =>
      injective_range_of_disjoint P.D.lower_disjoint
        (hσ.image_injective (by simpa only [range_comp] using hii'))
    obtain ⟨τ, -⟩ := exists_equiv_of_range_eq hi (injective_range_of_disjoint hld') hl
    exact Fin.equiv_iff_eq.1 ⟨τ⟩
  subst hdd
  obtain ⟨π, ha⟩ := exists_perm_of_range_eq hσ P.D.lower_disjoint hld' hl
  obtain ⟨ρ, hb⟩ := exists_perm_of_range_eq hσ P.D.upper_disjoint hud' hu
  obtain ⟨g, hg⟩ := exists_isImageMetric σ A.metric
  have hU : (⋃ k, range (lo' k) ∪ range (up' k)) =
      σ '' ⋃ k, range (P.D.lower k) ∪ range (P.D.upper k) := by
    simp only [iUnion_union_distrib, image_union]
    exact congrArg₂ (· ∪ ·) (circleSet_eq_image hl) (circleSet_eq_image hu)
  refine ⟨⟨⟨σ '' A.marked, symMap σ '' A.nearDiagonal, g,
    (exists_isNearlySymmetric_symMap ha hb rfl rfl hg A.exists_isNearlySymmetric).elim
      fun _ h => h.1,
    fun x hx => ?_⟩, ?_, fun i => ?_⟩, rfl, fun J hJ => ?_⟩
  · obtain ⟨y, rfl⟩ := σ.surjective x
    obtain ⟨q, hq, hqy⟩ := A.meetsEveryRegion y fun hy => hx (hU ▸ mem_image_of_mem σ hy)
    refine ⟨σ q, mem_image_of_mem σ hq, ?_⟩
    change σ q ∈ connectedComponentIn (⋃ k, range (lo' k) ∪ range (up' k))ᶜ (σ y)
    rw [hU, ← image_compl_eq (show Function.Bijective (⇑σ) from σ.toEquiv.bijective),
      ← BordismB.image_connectedComponentIn_of_isEmbedding
        (show Topology.IsEmbedding (⇑σ) from σ.toHomeomorph.isEmbedding) rfl]
    exact mem_image_of_mem σ hqy
  · rw [show closure (symMap σ '' A.nearDiagonal) = symMap σ '' closure A.nearDiagonal from
      ((symMap (d := P.D.d) σ).toHomeomorph.image_closure _).symm, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ (hxT | hxT)
    · exact Set.disjoint_left.1 A.disjoint_closure hx (Or.inl ((symMap_mem_torus_iff ha x).1 hxT))
    · exact Set.disjoint_left.1 A.disjoint_closure hx (Or.inr ((symMap_mem_torus_iff hb x).1 hxT))
  · obtain ⟨j, hj⟩ : v' i ∈ range w' := hrange' ▸ mem_range_self i
    obtain ⟨m, hm⟩ : P.w j ∈ range P.D.w := P.range_w ▸ mem_range_self j
    exact ⟨P.D.w m, A.w_mem m, (congrArg σ hm).trans ((hw j).symm.trans hj)⟩
  set Φ := realDiffeomorph (symMap (d := P.D.d) σ)
  have hJJ : Intertwines Φ J (pullbackPath Φ.symm J) := (intertwines_pullbackPath Φ.symm J).symm
  set e := generatorMap ha hb
  have hconj := minusDifferential_conj (w := P.w) (w' := w') ha hb hJJ hw
  refine ⟨pullbackPath Φ.symm J, ⟨isNearlySymmetricPathFor_symMap hg hJJ hJ.1, ?_⟩,
    fun hsq => ?_, fun hrefl => ?_⟩
  · intro x' y' φ' u' hu' hnc
    obtain ⟨x, rfl⟩ := e.surjective x'
    obtain ⟨y, rfl⟩ := e.surjective y'
    obtain ⟨φ, rfl⟩ := (classMap ha hb x.1 y.1).surjective φ'
    obtain ⟨u, hu, rfl⟩ := exists_mem_moduliSpace ha hb hJJ φ hu'
    refine TR.IsRegularDisc.comp_diffeomorph (hJ.2 x y φ u hu ?_) hJJ (symMap_mem_torus_iff ha)
      (symMap_mem_torus_iff hb)
    obtain ⟨q, hq⟩ := hnc
    exact ⟨q, fun hqe => hq (congrArg Φ hqe)⟩
  · refine LinearMap.ext fun c => ?_
    obtain ⟨v, rfl⟩ := (Finsupp.domLCongr (R := MvPolynomial (Fin k) (ZMod 2))
      (M := MvPolynomial (Fin k) (ZMod 2)) e).surjective c
    rw [LinearMap.comp_apply, hconj, hconj]
    simpa using congrArg (Finsupp.domLCongr (R := MvPolynomial (Fin k) (ZMod 2))
      (M := MvPolynomial (Fin k) (ZMod 2)) e) (LinearMap.congr_fun hsq v)
  · intro M L hP M' L' hQ
    have hmatch := matchesDisks_classMap ha hb hJJ
    have hn : ∀ (p₀ : P.D.Surface) (x y : P.D.Generator) φ n,
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ P.D.lower) (range ∘ P.D.upper) p₀
          φ n →
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ lo') (range ∘ up') (σ p₀)
          (classMap ha hb x.1 y.1 φ) n :=
      fun p₀ x y φ n h => (isClassMultiplicity_classMap_iff ha hb p₀ φ n).2 h
    have hQP : P.IsRelativeGrading comp (M' ∘ e) (L' ∘ e) :=
      ⟨fun x y φ μ nw hμ hnw => hQ.1 (e x) (e y) (classMap ha hb x.1 y.1 φ) μ nw
          (((hmatch x y φ).1 μ).2 hμ) fun i => hw i ▸ hn _ x y φ _ (hnw i),
        fun x y φ j nw nz hnw hnz => hQ.2 (e x) (e y) (classMap ha hb x.1 y.1 φ) j nw nz
          (fun i hi => hw i ▸ hn _ x y φ _ (hnw i hi))
          fun i hi => hz i ▸ hn _ x y φ _ (hnz i hi)⟩
    obtain ⟨s, t, h⟩ := hrefl M L hP _ _ hQP
    have : Finite ↥(torus (range ∘ lo') ∩ torus (range ∘ up')) :=
      have := P.D.finite_generator
      Finite.of_equiv _ e
    refine ⟨s, t, h.trans (FilteredHomotopyEquivalent.of_generatorEquiv h.2.1
      (isFilteredComplex_of_equiv (comp := comp) (M := fun y => M' y - s)
        (A := fun y => L' y - t) e h.2.1 hconj) e (fun _ => rfl) (fun _ => rfl) fun x => ?_)⟩
    rw [← Finsupp.domLCongr_single (R := MvPolynomial (Fin k) (ZMod 2)) e x 1]
    refine Eq.trans ?_ (hconj _).symm
    simp [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]
    rfl

/-- **Biholomorphisms keep the minus complex.**  If the minus complexes of all good paths of two
valid diagrams are equivalent up to shifts among themselves and a biholomorphism matches the
diagrams, then the complexes of the one are equivalent to those of the other. -/
theorem areEquivalentForGoodPaths_of_biholomorphism {P Q : LinkPointed k}
    (hreflP : AreEquivalentForGoodPaths comp IsGood P P)
    (hreflQ : AreEquivalentForGoodPaths comp IsGood Q Q)
    (e : P.D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.D.Surface)
    (hl : range (fun i => range (e ∘ P.D.lower i)) = range (range ∘ Q.D.lower))
    (hu : range (fun i => range (e ∘ P.D.upper i)) = range (range ∘ Q.D.upper))
    (hw : ∀ i, Q.w i = e (P.w i)) (hz : ∀ i, Q.z i = e (P.z i)) (hQ : Q.IsValid comp) :
    AreEquivalentForGoodPaths comp IsGood P Q := by
  intro A A' J J' hJ hJ'
  obtain ⟨B, -, hB⟩ := exists_transport (comp := comp) hl hu hw hz A
  obtain ⟨K, hK, -, hequiv⟩ := hB J hJ
  exact (hequiv (hreflP A A J J hJ hJ)).trans (hreflQ B A' K J' hK hJ') hQ.gradings

end FloerAnalysis.Link.LinkPointed
