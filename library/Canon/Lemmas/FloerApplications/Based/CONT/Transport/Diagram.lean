/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.ALG.HatEquivalence
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram

/-!
# Diagrams matched by a biholomorphism, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open scoped Manifold ContDiff Topology
open HeegaardFloer Set Filter

namespace FarFloer.Based.Transport

open FloerAnalysis
open FloerAnalysis.Transport

variable {D D' : BasedDiagram} {σ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface}
  (hl : range (fun i => range (σ ∘ D.lower i)) = range (range ∘ D'.lower))
  (hu : range (fun i => range (σ ∘ D.upper i)) = range (range ∘ D'.upper))
  (hw : σ '' range D.w = range D'.w)

include hl hu hw

/-- A periodic domain of the second diagram gives one of the first. -/
theorem isPeriodicDomain_comp {P : D'.Surface → ℤ}
    (hP : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D'.lower)
      (Manifold3.circleSet D'.upper) (range D'.w) P) :
    Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower) (Manifold3.circleSet D.upper)
      (range D.w) (P ∘ σ) := by
  refine Manifold3.IsPeriodicDomain.comp
    (show Topology.IsEmbedding (⇑σ) from σ.toHomeomorph.isEmbedding) ?_
  rw [image_univ, (show Function.Surjective (⇑σ) from σ.surjective).range_eq, ← circleSet_eq_image
    hl, ← circleSet_eq_image hu, hw]
  exact hP

/-- Admissibility is carried. -/
theorem isAdmissible_map (hD : D.IsAdmissible) : D'.IsAdmissible := by
  intro P hP h0 y hy
  have hmem : ∀ x, x ∈ univ \ (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper) ↔
      σ x ∈ univ \ (Manifold3.circleSet D'.lower ∪ Manifold3.circleSet D'.upper) := fun x => by
    simp [circleSet_eq_image hl, circleSet_eq_image hu]
  obtain ⟨x, rfl⟩ := σ.surjective y
  exact hD (P ∘ σ) (isPeriodicDomain_comp hl hu hw hP) (fun x hx => h0 _ ((hmem x).1 hx)) x
    ((hmem x).2 hy)

/-- A filtering set of points is carried to a filtering set. -/
theorem vanishesOnPeriodic_map {z : Finset D.Surface} (hz : D.VanishesOnPeriodic z) :
    D'.VanishesOnPeriodic (z.map σ.toEquiv.toEmbedding) := fun P hP => by
  rw [Finset.sum_map]
  exact hz _ (isPeriodicDomain_comp hl hu hw hP)

/-- **Transported data.**  Analytic data of a diagram give analytic data of a diagram matched with
it by a biholomorphism such that, when `P` holds for a generic path, a generic path of the new
data is the image of one with `P`; the two then have the same counts of discs at corresponding
points and equivalent complexes: any complex equivalent to that of the first is equivalent to that
of the second. -/
theorem exists_analyticData_map (A : AnalyticData D) :
    ∃ A' : AnalyticData D', A'.marked = σ '' A.marked ∧ ∀ P, A.HoldsForGenericPath P →
      A'.HoldsForGenericPath fun J' => ∃ J, P J ∧
        (∃ g : D.Generator ≃ D'.Generator,
          (∀ (h : D'.d = D.d) (x : D.Generator) (q : Fin D.d → D.Surface),
            x.1 = SymmetricProductSpace.mk q →
              (g x).1 = SymmetricProductSpace.mk fun i => σ (q (Fin.cast h i))) ∧
          ∀ x y (p : D.Surface) (n : ℤ),
          levelCount SymmetricProductSpace.mk (range ∘ D'.lower) (range ∘ D'.upper) (σ p) J'
              (g x).1 (g y).1 n =
            levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) p J
              x.1 y.1 n) ∧ ∀ (D₀ : BasedDiagram) J₀
        (z₀ : Finset D₀.Surface) (z : Finset D.Surface),
        AreHatEquivalent D₀ J₀ z₀ D J z →
          AreHatEquivalent D₀ J₀ z₀ D' J' (z.map σ.toEquiv.toEmbedding) := by
  obtain ⟨g', k', d', hd0', S', hS', lo', up', w', hls', hus', hld', hud', htr', hwi',
    hwn', hlc', huc'⟩ := D'
  have hdd : d' = D.d := by
    have hi : Function.Injective fun i => range (σ ∘ D.lower i) := fun i i' hii' =>
      injective_range_of_disjoint D.lower_disjoint ((show Function.Injective (⇑σ) from
        σ.injective).image_injective (by
        simpa only [range_comp] using hii'))
    obtain ⟨τ, -⟩ := exists_equiv_of_range_eq hi (injective_range_of_disjoint hld') hl
    exact Fin.equiv_iff_eq.1 ⟨τ⟩
  subst hdd
  obtain ⟨π, ha⟩ := exists_perm_of_range_eq (show Function.Injective (⇑σ) from σ.injective)
    D.lower_disjoint hld' hl
  obtain ⟨ρ, hb⟩ := exists_perm_of_range_eq (show Function.Injective (⇑σ) from σ.injective)
    D.upper_disjoint hud' hu
  obtain ⟨τ, hτ⟩ := exists_equiv_of_range_eq (f := σ ∘ D.w) (f' := w')
    (σ.injective.comp D.w_injective) hwi' (by rw [range_comp]; exact hw)
  obtain ⟨g, hg⟩ := exists_isImageMetric σ A.metric
  have hU : (⋃ k, range (lo' k) ∪ range (up' k)) =
      σ '' ⋃ k, range (D.lower k) ∪ range (D.upper k) := by
    simp only [iUnion_union_distrib, image_union]
    exact congrArg₂ (· ∪ ·) (circleSet_eq_image hl) (circleSet_eq_image hu)
  refine ⟨⟨⟨σ '' A.marked, symMap σ '' A.nearDiagonal, g,
    (exists_isNearlySymmetric_symMap ha hb rfl rfl hg A.exists_isNearlySymmetric).elim
      fun _ h => h.1,
    fun x hx => ?_⟩, ?_, fun m => ?_⟩, rfl, fun P hP => ?_⟩
  · obtain ⟨y, rfl⟩ := σ.surjective x
    obtain ⟨q, hq, hqy⟩ := A.meetsEveryRegion y fun hy => hx (hU ▸ mem_image_of_mem σ hy)
    refine ⟨σ q, mem_image_of_mem σ hq, ?_⟩
    change σ q ∈ connectedComponentIn (⋃ k, range (lo' k) ∪ range (up' k))ᶜ (σ y)
    rw [hU, ← image_compl_eq (show Function.Bijective (⇑σ) from σ.toEquiv.bijective),
      ← BordismB.image_connectedComponentIn_of_isEmbedding
        (show Topology.IsEmbedding (⇑σ) from σ.toHomeomorph.isEmbedding) rfl]
    exact mem_image_of_mem σ hqy
  · rw [show closure (symMap σ '' A.nearDiagonal) = symMap σ '' closure A.nearDiagonal from
      ((symMap (d := D.d) σ).toHomeomorph.image_closure _).symm, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ (hxT | hxT)
    · exact Set.disjoint_left.1 A.disjoint_closure hx
        (Or.inl ((symMap σ).symm_apply_apply x ▸ mapsTo_symMap_symm ha hxT))
    · exact Set.disjoint_left.1 A.disjoint_closure hx
        (Or.inr ((symMap σ).symm_apply_apply x ▸ mapsTo_symMap_symm hb hxT))
  · exact ⟨D.w (τ m), A.w_mem _, (hτ m).symm⟩
  refine holdsForGenericPath_symMap ha hb rfl rfl hg A.exists_isNearlySymmetric _
    (fun J J' hJJ hPJ => ⟨J, hPJ, ⟨generatorMap ha hb, fun _ x q hq => by
        rw [coe_generatorMap, hq, symMap_mk]; rfl, fun x y p n => ?_⟩,
      fun D₀ J₀ z₀ z h => ?_⟩) hP
  · rw [levelCount, levelCount]
    refine if_congr Iff.rfl rfl ?_
    have hmatch := matchesDisks_classMap ha hb hJJ
    exact ComplexTransport.diskCount_eq_of_matchesDisks hmatch x y fun φ =>
      and_congr (forall_congr' fun μ => imp_congr ((hmatch x y φ).1 μ) Iff.rfl)
        (forall_congr' fun k => iff_congr (isClassMultiplicity_classMap_iff ha hb p φ k) Iff.rfl)
  set e := generatorMap ha hb with he
  have hd : ∀ v, hatFloerDifferential SymmetricProductSpace.mk (range ∘ lo') (range ∘ up') w' w'
      J' (Finsupp.domLCongr (R := ZMod 2) e v) = Finsupp.domLCongr (R := ZMod 2) e
        (D.hatDifferential J v) :=
    hatFloerDifferential_conj ha hb hJJ (by rw [union_self, union_self]; exact hw)
  have hex : ∀ i, ∃ j, w' i = σ (D.w j) := fun i => ⟨τ i, hτ i⟩
  have hex' : ∀ j, ∃ i, w' i = σ (D.w j) := fun j =>
    ⟨τ.symm j, by rw [hτ, τ.apply_symm_apply]; rfl⟩
  refine ⟨areFilteredHomotopyEquivalent_of_equiv e hd (degree_iff ha hb τ hτ) (fun _ => rfl) h.1,
    fun hz₀ => ?_, fun hz => ?_⟩
  · obtain ⟨hv, hex₀, hpart⟩ := h.2.1 hz₀
    refine ⟨vanishesOnPeriodic_map hl hu hw hv, hex₀, fun B hB => ?_⟩
    obtain ⟨L, hL, hBL⟩ := hpart B hB
    refine ⟨L ∘ e.symm, fun x' y' => ?_, areFilteredHomotopyEquivalent_of_equiv e hd
      (degree_iff ha hb τ hτ) (fun x => by simp) hBL⟩
    obtain ⟨x, rfl⟩ := e.surjective x'
    obtain ⟨y, rfl⟩ := e.surjective y'
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    exact (level_iff ha hb z x y _ hex hex').2 (hL x y)
  · have hzD : D.VanishesOnPeriodic z := fun P hP => by
      have h1 := hz (P ∘ σ.symm) ?_
      · rw [Finset.sum_map] at h1
        simpa using h1
      · refine Manifold3.IsPeriodicDomain.comp
          (show Topology.IsEmbedding (⇑σ.symm) from σ.symm.toHomeomorph.isEmbedding) ?_
        have e1 : ∀ s, σ.symm '' (σ '' s) = s := fun s => by simp [image_image]
        rw [image_univ, (show Function.Surjective (⇑σ.symm) from σ.symm.surjective).range_eq,
          circleSet_eq_image hl, circleSet_eq_image hu,
          ← hw, e1, e1, e1]
        exact hP
    obtain ⟨hv, ⟨L, hL⟩, hpart⟩ := h.2.2 hzD
    refine ⟨hv, ⟨L ∘ e.symm, fun x' y' => ?_⟩, fun L' hL' => ?_⟩
    · obtain ⟨x, rfl⟩ := e.surjective x'
      obtain ⟨y, rfl⟩ := e.surjective y'
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      exact (level_iff ha hb z x y _ hex hex').2 (hL x y)
    · obtain ⟨B, hB, hLB⟩ := hpart (L' ∘ e) fun x y =>
        (level_iff ha hb z x y _ hex hex').1 (hL' (e x) (e y))
      exact ⟨B, hB, (areFilteredHomotopyEquivalent_of_equiv e hd (degree_iff ha hb τ hτ)
        (fun _ => rfl) hLB.symm).symm⟩

end FarFloer.Based.Transport
