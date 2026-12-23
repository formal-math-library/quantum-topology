/-
One marking orients the irreducible loci for all markings.
-/
import Canon.Lemmas.Casson.MarkingTransport
import Canon.Lemmas.Casson.SameChartMarkings
import Canon.Lemmas.Manifold3.Heegaard

/-!
# One marking orients the irreducible loci for all markings

Suppose that the Heegaard surface is covered by the planes of adapted charts, as it is for a
smooth splitting.  If one marking has standard generators of the group of the surface, the
orientations that follow it follow every marking, whatever its chart and its bases.  So Casson's
conventions can be met by the three orientations as soon as one such marking exists.

## Main results

* `Casson.exists_isMarking_transport`: every marking gives one with the chart of a given one and
  with the same images.
* `Casson.exists_orientations_of_marking`: orientations that follow every marking.
* `Casson.exists_isCassonOrientation_of_marking`: Casson's conventions can be met.
-/

noncomputable section

open SU2Rep
open Casson.IsCassonOrientation
open scoped Manifold ContDiff

namespace Casson

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {x₀ : M} {hx₀ : x₀ ∈ H₁ ∩ H₂} {g : ℕ}
  {ψ ψ' : EuclideanSpace ℝ (Fin 3) → M} {hψ : x₀ ∈ puncturedSurface H₁ H₂ ψ}
  {hψ' : x₀ ∈ puncturedSurface H₁ H₂ ψ'}
  {ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ))} {ℓ' : C(Circle, ↥(puncturedSurface H₁ H₂ ψ'))}
  {b : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩)}
  {b' : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ') ⟨x₀, hψ'⟩)}
  {x₁ x₁' : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩)}
  {x₂ x₂' : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)}

/-- Homomorphisms commute with products of commutators. -/
theorem map_commutatorWord {F G : Type*} [Group F] [Group G] (φ : F →* G) (c : Fin (2 * g) → F) :
    commutatorWord (fun s => φ (c s)) = φ (commutatorWord c) := by
  simp [commutatorWord, map_list_prod, List.map_ofFn, Function.comp_def]

/-- When the surface is connected and covered by the planes of adapted charts, every marking can
be moved to the chart of a given one, keeping the bases of the pieces and the images in the group
of the surface. -/
theorem exists_isMarking_transport (hconn : IsPreconnected (H₁ ∩ H₂))
    (hcov : ∀ x ∈ H₁ ∩ H₂, ∃ χ : EuclideanSpace ℝ (Fin 3) → M,
      IsDiscChart o H₁ H₂ χ ∧ x ∈ Set.range χ)
    (hm : IsMarking o H₁ H₂ x₀ hx₀ ψ hψ ℓ b x₁ x₂)
    (hm' : IsMarking o H₁ H₂ x₀ hx₀ ψ' hψ' ℓ' b' x₁' x₂') :
    ∃ b'' : FreeGroupBasis (Fin (2 * g))
        (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩),
      IsMarking o H₁ H₂ x₀ hx₀ ψ hψ ℓ b'' x₁' x₂' ∧
        ∀ i, FundamentalGroup.map (toSurfaceMap H₁ H₂ ψ) ⟨x₀, hψ⟩ (b'' i) =
          FundamentalGroup.map (toSurfaceMap H₁ H₂ ψ') ⟨x₀, hψ'⟩ (b' i) := by
  have hcov' : ∀ x : ↥(H₁ ∩ H₂), ∃ (χ : EuclideanSpace ℝ (Fin 3) → M)
      (hχ : IsDiscChart o H₁ H₂ χ) (z : ℂ), planeMap hχ z = x := fun x => by
    obtain ⟨χ, hχ, v, hv⟩ := hcov x x.2
    exact ⟨χ, hχ, ⟨v 0, v 1⟩, Subtype.ext
      ((congrArg χ (exists_planeMap_eq hχ (hv ▸ x.2)).symm).trans hv)⟩
  obtain ⟨Θ, hJ, hW⟩ := exists_mulEquiv_puncturedSurface hconn hcov' hm.1 hm'.1 hψ hψ'
    ℓ hm.2.1 ℓ' hm'.2.1
  refine ⟨b'.map Θ, ⟨hm.1, hm.2.1, ?_, ?_⟩, fun i => ?_⟩
  · rw [fromPath_symm_polygonLoop]
    refine hm.representsLoop_commutatorWord.iff_isConj.2 ?_
    have e : commutatorWord ⇑(b'.map Θ) = Θ (commutatorWord ⇑b') := by
      rw [show ⇑(b'.map Θ) = fun s => Θ.toMonoidHom (b' s) from funext fun _ => rfl]
      exact map_commutatorWord _ _
    rw [e]
    exact hW _ _ hm.representsLoop_commutatorWord hm'.representsLoop_commutatorWord
  · have key : ∀ {H : Set M} (hH : H₁ ∩ H₂ ⊆ H) (α : FundamentalGroup
        ↥(puncturedSurface H₁ H₂ ψ') ⟨x₀, hψ'⟩),
        FundamentalGroup.map (⟨Set.inclusion fun _ hy => hH hy.1,
            continuous_inclusion fun _ hy => hH hy.1⟩ : C(↥(puncturedSurface H₁ H₂ ψ), ↥H))
            ⟨x₀, hψ⟩ (Θ α) =
          FundamentalGroup.map (⟨Set.inclusion fun _ hy => hH hy.1,
            continuous_inclusion fun _ hy => hH hy.1⟩ : C(↥(puncturedSurface H₁ H₂ ψ'), ↥H))
            ⟨x₀, hψ'⟩ α := fun {H} hH α => by
      let i : C(↥(H₁ ∩ H₂), ↥H) := ⟨Set.inclusion hH, continuous_inclusion hH⟩
      exact (FundamentalGroup.map_comp_apply i (toSurfaceMap H₁ H₂ ψ) ⟨x₀, hψ⟩ (Θ α)).trans
        ((congrArg (FundamentalGroup.map i ⟨x₀, hx₀⟩) (hJ α)).trans
          (FundamentalGroup.map_comp_apply i (toSurfaceMap H₁ H₂ ψ') ⟨x₀, hψ'⟩ α).symm)
    have hpos := hm'.2.2.2
    unfold IsPositiveBasis at hpos ⊢
    convert hpos using 2
    ext q s
    simp only [homologyMatrix, Matrix.of_apply, FreeGroupBasis.map_apply]
    split_ifs
    · exact congrArg (fun γ => exponentSum x₁' γ _) (key Set.inter_subset_left _)
    · exact congrArg (fun γ => exponentSum x₂' γ _) (key Set.inter_subset_right _)
  · rw [FreeGroupBasis.map_apply]
    exact hJ _

/-- **One marking orients the loci for all markings.**  When a marking has standard generators of
the group of the surface, there are orientations of the three irreducible loci which follow every
marking: every chart and all bases. -/
theorem exists_orientations_of_marking (hconn : IsPreconnected (H₁ ∩ H₂))
    (hcov : ∀ x ∈ H₁ ∩ H₂, ∃ χ : EuclideanSpace ℝ (Fin 3) → M,
      IsDiscChart o H₁ H₂ χ ∧ x ∈ Set.range χ)
    (hm : IsMarking o H₁ H₂ x₀ hx₀ ψ hψ ℓ b x₁ x₂)
    (hab : IsStandardGenerators
      (fun i => FundamentalGroup.map
        (⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
          C(↥(puncturedSurface H₁ H₂ ψ), ↥(H₁ ∩ H₂))) ⟨x₀, hψ⟩ (evenTerms b i))
      (fun i => FundamentalGroup.map
        (⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
          C(↥(puncturedSurface H₁ H₂ ψ), ↥(H₁ ∩ H₂))) ⟨x₀, hψ⟩ (oddTerms b i)))
    [HasTraceCharts (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩) (3 * g - 3)]
    [HasTraceCharts (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩) (3 * g - 3)]
    [HasTraceCharts (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩) (6 * g - 6)] :
    ∃ (o₁ : Manifold.Orientation (𝓡 (3 * g - 3))
        (irreducibleLocus (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩)))
      (o₂ : Manifold.Orientation (𝓡 (3 * g - 3))
        (irreducibleLocus (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)))
      (oS : Manifold.Orientation (𝓡 (6 * g - 6))
        (irreducibleLocus (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩))),
      ∀ (χ : EuclideanSpace ℝ (Fin 3) → M) (hχ : x₀ ∈ puncturedSurface H₁ H₂ χ)
        (ℓc : C(Circle, ↥(puncturedSurface H₁ H₂ χ)))
        (c : FreeGroupBasis (Fin (2 * g))
          (FundamentalGroup ↥(puncturedSurface H₁ H₂ χ) ⟨x₀, hχ⟩))
        (y₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩))
        (y₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)),
        IsMarking o H₁ H₂ x₀ hx₀ χ hχ ℓc c y₁ y₂ →
          (IsPresentationOrientation y₁ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₁ ∧
              IsPresentationOrientation y₂ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₂ ∨
            IsPresentationOrientation y₁ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) (-o₁) ∧
              IsPresentationOrientation y₂ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) (-o₂)) ∧
            IsSymplecticOrientation
              (fun i => FundamentalGroup.map
        (⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
          C(↥(puncturedSurface H₁ H₂ χ), ↥(H₁ ∩ H₂))) ⟨x₀, hχ⟩ (evenTerms c i))
              (fun i => FundamentalGroup.map
        (⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
          C(↥(puncturedSurface H₁ H₂ χ), ↥(H₁ ∩ H₂))) ⟨x₀, hχ⟩ (oddTerms c i))
              oS := by
  obtain ⟨o₁, o₂, oS, hall⟩ := exists_orientations_of_chart hm hab
  refine ⟨o₁, o₂, oS, fun χ hχ ℓc c y₁ y₂ hc => ?_⟩
  obtain ⟨c', hc', hJ⟩ := exists_isMarking_transport hconn hcov hm hc
  obtain ⟨h₁, h₂⟩ := hall ℓ c' y₁ y₂ hc'
  have congr_oS : ∀ u u' v v' : Fin g → FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩, u = u' → v = v' →
      IsSymplecticOrientation u v oS → IsSymplecticOrientation u' v' oS := by
    rintro u u' v v' rfl rfl h
    exact h
  exact ⟨h₁, congr_oS _ _ _ _ (funext fun i => hJ _) (funext fun i => hJ _) h₂⟩

/-- **Casson's conventions can be met.**  For a Heegaard splitting of an integral homology sphere
whose surface is covered by the planes of adapted charts, one marking with standard generators
gives a triple of orientations that follows Casson's conventions. -/
theorem exists_isCassonOrientation_of_marking (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hH : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (hcov : ∀ x ∈ H₁ ∩ H₂, ∃ χ : EuclideanSpace ℝ (Fin 3) → M,
      IsDiscChart o H₁ H₂ χ ∧ x ∈ Set.range χ)
    (hm : IsMarking o H₁ H₂ x₀ hx₀ ψ hψ ℓ b x₁ x₂)
    (hab : IsStandardGenerators
      (fun i => FundamentalGroup.map
        (⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
          C(↥(puncturedSurface H₁ H₂ ψ), ↥(H₁ ∩ H₂))) ⟨x₀, hψ⟩ (evenTerms b i))
      (fun i => FundamentalGroup.map
        (⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
          C(↥(puncturedSurface H₁ H₂ ψ), ↥(H₁ ∩ H₂))) ⟨x₀, hψ⟩ (oddTerms b i)))
    [HasTraceCharts (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩) (3 * g - 3)]
    [HasTraceCharts (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩) (3 * g - 3)]
    [HasTraceCharts (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩) (6 * g - 6)] :
    ∃ o₁ o₂ oS, IsCassonOrientation g o H₁ H₂ x₀ hx₀ hH o₁ o₂ oS := by
  obtain ⟨o₁, o₂, oS, hall⟩ :=
    exists_orientations_of_marking hH.isConnected_inter.isPreconnected hcov hm hab
  exact ⟨o₁, o₂, oS, hM, ⟨ψ, hψ, ℓ, b, x₁, x₂, hm⟩, hall⟩

end Casson
