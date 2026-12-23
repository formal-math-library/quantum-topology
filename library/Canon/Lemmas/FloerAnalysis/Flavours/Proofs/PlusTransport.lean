/-
The counts of all multiplicities under a biholomorphism of surfaces.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.CountRelation

/-!
# Equivalent counts under a biholomorphism

A biholomorphism that carries the circles and basepoints of one diagram to those of another
carries regular data and paths to data and paths with the same counts of discs at corresponding
points, and keeps relative degrees, so, counts being independent of data and path, the diagrams
are plus equivalent.

## Main results

* `FloerAnalysis.FlavourLevels.hasDegreeDifference_iff_of_biholomorphism`: the degrees.
* `FloerAnalysis.FlavourLevels.holdsAtRegularPaths_of_biholomorphism`: any relation of counts.
* `FloerAnalysis.FlavourLevels.arePlusEquivalentOn_of_biholomorphism`: on sets of generators.
* `FloerAnalysis.FlavourLevels.arePlusEquivalent_of_biholomorphism`: the equivalence.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.FlavourLevels

variable {D D' : PointedDiagram} {σ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface}

/-- Diagrams with matched basepoints have equally many. -/
theorem k_eq_of_image_range_eq {f : D.Surface → D'.Surface} (hf : Function.Injective f)
    (hw : f '' range D.w = range D'.w) : D'.k = D.k := by
  have h := congrArg Set.ncard hw
  rw [ncard_image_of_injective _ hf, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    Nat.card_range_of_injective D.w_injective, Nat.card_range_of_injective D'.w_injective,
    Nat.card_fin, Nat.card_fin] at h
  exact h.symm

/-- **A biholomorphism keeps relative degrees.** -/
theorem hasDegreeDifference_iff_of_biholomorphism
    (hl : range (fun i => range (σ ∘ D.lower i)) = range (range ∘ D'.lower))
    (hu : range (fun i => range (σ ∘ D.upper i)) = range (range ∘ D'.upper))
    (hw : σ '' range D.w = range D'.w) (g : D.Generator ≃ D'.Generator)
    (hg : ∀ (h : D'.d = D.d) (x : D.Generator) (q : Fin D.d → D.Surface),
      x.1 = SymmetricProductSpace.mk q →
        (g x).1 = SymmetricProductSpace.mk fun i => σ (q (Fin.cast h i)))
    (x y : D.Generator) (m : ℤ) :
    D'.HasDegreeDifference (g x) (g y) m ↔ D.HasDegreeDifference x y m := by
  have hσ : Function.Injective (⇑σ) := σ.injective
  obtain ⟨g', k', d', hd1', hd0', S', hS', lo', up', w', hls', hus', hld', hud', htr', hwi',
    hwn', hlc', huc'⟩ := D'
  have hdd : d' = D.d := by
    have hi : Function.Injective fun i => range (σ ∘ D.lower i) := fun i i' hii' =>
      Transport.injective_range_of_disjoint D.lower_disjoint (hσ.image_injective (by
        simpa only [range_comp] using hii'))
    obtain ⟨τ, -⟩ := Transport.exists_equiv_of_range_eq hi
      (Transport.injective_range_of_disjoint hld') hl
    exact Fin.equiv_iff_eq.1 ⟨τ⟩
  subst hdd
  obtain ⟨π, ha⟩ := Transport.exists_perm_of_range_eq hσ D.lower_disjoint hld' hl
  obtain ⟨ρ, hb⟩ := Transport.exists_perm_of_range_eq hσ D.upper_disjoint hud' hu
  obtain ⟨τ, hτ⟩ := Transport.exists_equiv_of_range_eq (f := σ ∘ D.w) (f' := w')
    (σ.injective.comp D.w_injective) hwi' (by rw [range_comp]; exact hw)
  have hgx : ∀ z : D.Generator, g z = Transport.generatorMap ha hb z := fun z => by
    obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective z.1
    refine Subtype.ext ((hg rfl z q hq.symm).trans ?_)
    rw [Transport.coe_generatorMap, ← hq, Transport.symMap_mk]
    rfl
  rw [hgx, hgx]
  exact Transport.degree_iff ha hb τ hτ x y m

/-- **Biholomorphic diagrams are related on corresponding sets**, given independence of data and
path on each set and the relation between equal counts. -/
theorem holdsAtRegularPaths_of_biholomorphism {ρ : CountRelation} (hρ : IsCountRelation ρ)
    {S : Set D.Generator} {S' : Set D'.Generator}
    (heq : ∀ {A : AnalyticData D} {A' : AnalyticData D'} {J : PlusPath D} {J' : PlusPath D'},
      IsPlusRegular A J → IsPlusRegular A' J' → ∀ (g : S ≃ S') (m : Fin D.k) (m' : Fin D'.k),
        (∀ x y d, setDegree D' S' (g x) (g y) d ↔ setDegree D S x y d) →
        (∀ x y n, setCount D' m' J' S' (g x) (g y) n = setCount D m J S x y n) →
          ρ S S' (setDegree D S) (setDegree D' S') (setCount D m J S) (setCount D' m' J' S'))
    (hrefl : HoldsAtRegularPaths ρ D S D S) (hrefl' : HoldsAtRegularPaths ρ D' S' D' S')
    (hl : range (fun i => range (σ ∘ D.lower i)) = range (range ∘ D'.lower))
    (hu : range (fun i => range (σ ∘ D.upper i)) = range (range ∘ D'.upper))
    (hw : σ '' range D.w = range D'.w) (hk : D.k = 1)
    (hS : ∀ (h : D'.d = D.d) (x : D.Generator) (y : D'.Generator) (q : Fin D.d → D.Surface),
      x.1 = SymmetricProductSpace.mk q →
        y.1 = SymmetricProductSpace.mk (fun i => σ (q (Fin.cast h i))) → (x ∈ S ↔ y ∈ S')) :
    HoldsAtRegularPaths ρ D S D' S' := by
  intro A A' J J' hJ hJ' m m'
  have hk' : D'.k = 1 := (k_eq_of_image_range_eq σ.injective hw).trans hk
  have hd : D'.d = D.d := by
    have hi : Function.Injective fun i => range (σ ∘ D.lower i) := fun i i' hii' =>
      Transport.injective_range_of_disjoint D.lower_disjoint
        ((show Function.Injective (⇑σ) from σ.injective).image_injective (by
          simpa only [range_comp] using hii'))
    obtain ⟨τ, -⟩ := Transport.exists_equiv_of_range_eq hi
      (Transport.injective_range_of_disjoint D'.lower_disjoint) hl
    exact Fin.equiv_iff_eq.1 ⟨τ⟩
  obtain ⟨A'', -, hA''⟩ := Transport.exists_analyticData_map hl hu hw A
  obtain ⟨K', hK', K, hK, ⟨g, hgq, hg⟩, -⟩ := INV.exists_and A''.toNearlySymmetricData
    (holdsForGenericPath_isPlusRegular A'') (hA'' _ (holdsForGenericPath_isPlusRegular A))
  have hm : D'.w m' = σ (D.w m) := by
    obtain ⟨i, hi⟩ := hw.subset (mem_image_of_mem σ (mem_range_self m))
    have : Subsingleton (Fin D'.k) := by rw [hk']; infer_instance
    rw [Subsingleton.elim m' i, hi]
  have := D.finite_generator
  have := D'.finite_generator
  have hgS : ∀ x, x ∈ S ↔ g x ∈ S' := fun x => by
    obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective x.1
    exact hS hd x (g x) q hq.symm (hgq hd x q hq.symm)
  exact HoldsAtRegularPaths.of_paths hρ hK hK' hrefl hrefl'
    (heq hK hK' (g.subtypeEquiv hgS) m m'
      (fun x y => hasDegreeDifference_iff_of_biholomorphism hl hu hw g hgq x.1 y.1) fun x y n => by
      rw [setCount, setCount, DiscLevels.count, DiscLevels.count, hm]
      exact hg x.1 y.1 (D.w m) n) A A' J J' hJ hJ' m m'

/-- **Biholomorphic diagrams are plus equivalent on corresponding sets**, given independence of
data and path on each set. -/
theorem arePlusEquivalentOn_of_biholomorphism {S : Set D.Generator} {S' : Set D'.Generator}
    (hrefl : ArePlusEquivalentOn D S D S) (hrefl' : ArePlusEquivalentOn D' S' D' S')
    (hl : range (fun i => range (σ ∘ D.lower i)) = range (range ∘ D'.lower))
    (hu : range (fun i => range (σ ∘ D.upper i)) = range (range ∘ D'.upper))
    (hw : σ '' range D.w = range D'.w) (hk : D.k = 1)
    (hS : ∀ (h : D'.d = D.d) (x : D.Generator) (y : D'.Generator) (q : Fin D.d → D.Surface),
      x.1 = SymmetricProductSpace.mk q →
        y.1 = SymmetricProductSpace.mk (fun i => σ (q (Fin.cast h i))) → (x ∈ S ↔ y ∈ S')) :
    ArePlusEquivalentOn D S D' S' := by
  refine arePlusEquivalentOn_iff_holdsAtRegularPaths.2 fun N => ?_
  have := D.finite_generator
  have := D'.finite_generator
  exact holdsAtRegularPaths_of_biholomorphism (isCountRelation_areDegreeEquivalentUpTo N)
    (fun _ _ g _ _ hd h => .of_eq g hd fun x y n _ _ => h x y n)
    (arePlusEquivalentOn_iff_holdsAtRegularPaths.1 hrefl N)
    (arePlusEquivalentOn_iff_holdsAtRegularPaths.1 hrefl' N) hl hu hw hk hS

/-- **Biholomorphic diagrams are plus equivalent**, given independence of data and path. -/
theorem arePlusEquivalent_of_biholomorphism
    (hrefl : ∀ E : PointedDiagram, E.k = 1 → E.IsAdmissible → ArePlusEquivalent E E)
    (hl : range (fun i => range (σ ∘ D.lower i)) = range (range ∘ D'.lower))
    (hu : range (fun i => range (σ ∘ D.upper i)) = range (range ∘ D'.upper))
    (hw : σ '' range D.w = range D'.w) (hk : D.k = 1) (hD : D.IsAdmissible) :
    ArePlusEquivalent D D' :=
  arePlusEquivalentOn_of_biholomorphism (S := univ) (S' := univ) (hrefl D hk hD)
    (hrefl D' ((k_eq_of_image_range_eq σ.injective hw).trans hk)
      (Transport.isAdmissible_map hl hu hw hD)) hl hu hw hk
    fun _ _ _ _ _ _ => iff_of_true trivial trivial

end FloerAnalysis.FlavourLevels
