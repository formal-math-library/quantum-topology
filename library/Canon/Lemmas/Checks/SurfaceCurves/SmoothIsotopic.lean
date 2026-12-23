/-
Smooth isotopy of multicurves is isotopy of the multicurves as diagrams.
-/
import Canon.Lemmas.Surface.NormalCurve.CurveSystem
import Canon.Lemmas.Surface.NormalCurve.Reverse
import Canon.Lemmas.Surface.NormalCurveClass
import Canon.Lemmas.Surface.SmoothCurveTopology
import Canon.Lemmas.Surface.SmoothIsotopyHomotopy

/-!
# Two forms of isotopy for smooth multicurves

Thurston (Positive basis for surface skein algebras, Definition 2.4) takes simple diagrams up
to isotopy of the surface, or equivalently up to isotopy of the diagrams.  The definition
`Surface.SmoothIsotopic` is the first form: a smooth isotopy of the surface carries one subset
onto the other.  The second form is `Surface.IsotopicB`: the subset is moved onto the other
through embeddings, continuously and not ambiently.  This file proves the equivalence which
the page asserts.

## Main statements

* `Checks.smoothIsotopic_iff_isotopicB`: two smooth multicurves of an oriented surface are
  smoothly isotopic exactly when they are isotopic as subsets.
-/

open scoped Manifold ContDiff
open Set Topology Surface

namespace Checks

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]

/-- **Isotopy of the surface and isotopy of the diagrams agree on smooth multicurves.**  If one
smooth multicurve can be moved onto a second one through topological embeddings, then a smooth
isotopy of the surface carries the first onto the second; the converse holds for all subsets. -/
theorem smoothIsotopic_iff_isotopicB (o : Manifold.Orientation (𝓡∂ 2) S) {C D : Set S}
    (hC : IsSmoothMulticurve C) (hD : IsSmoothMulticurve D) :
    SmoothIsotopic C D ↔ IsotopicB C D := by
  refine ⟨SmoothIsotopic.isotopic, fun ⟨Φ, hΦc, hΦe, hΦ0, hΦ1⟩ => ?_⟩
  obtain ⟨n, γ, hγ, hCγ⟩ := hC.exists_isCurveSystem
  obtain ⟨n', γ', hγ', hDγ'⟩ := hD.exists_isCurveSystem
  have hU : ∀ i t, γ i t ∈ C := fun i t => hCγ ▸ mem_iUnion.2 ⟨i, mem_range_self t⟩
  -- the end map of the isotopy, as a map of the surface
  classical
  let φ : S → S := fun x => if h : x ∈ C then Φ (1, ⟨x, h⟩) else x
  have hφ : ∀ x : C, φ x = Φ (1, x) := fun x => dif_pos x.2
  have hφc : ContinuousOn φ C := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hΦc.comp (by fun_prop : Continuous fun x : C => ((1 : unitInterval), x))).congr
      fun x => (hφ x).symm
  have hφi : InjOn φ C := fun x hx y hy hxy => by
    have h1 : Φ (1, ⟨x, hx⟩) = Φ (1, ⟨y, hy⟩) := by
      rw [← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩]
      exact hxy
    exact congrArg Subtype.val ((hΦe 1).injective h1)
  have hφr : φ '' C = D := by
    rw [← hΦ1]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, (hφ ⟨x, hx⟩).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.2, hφ x⟩
  obtain ⟨σ, ε, hε, hH⟩ := hγ.exists_equiv_loopHomotopic_comp hγ' (hCγ ▸ hφc) (hCγ ▸ hφi)
    (hCγ ▸ hDγ' ▸ hφr)
  obtain ⟨hsys, hunion⟩ := hγ'.comp_equiv_mul σ hε
  -- the isotopy moves every curve to its image
  have hmove : ∀ i, LoopHomotopic (γ i) (φ ∘ γ i) := fun i => by
    refine ⟨fun p => Φ (projIcc 0 1 zero_le_one p.1, ⟨γ i p.2, hU i p.2⟩), ?_, fun t => ?_,
      fun t => ?_, fun u t => ?_⟩
    · exact hΦc.comp ((continuous_projIcc.comp continuous_fst).prodMk
        (((hγ.contMDiff i).continuous.comp continuous_snd).subtype_mk fun p => hU i p.2))
    · exact (congrArg (fun s => Φ (s, ⟨γ i t, hU i t⟩)) (projIcc_left _)).trans (hΦ0 _)
    · exact (congrArg (fun s => Φ (s, ⟨γ i t, hU i t⟩)) (projIcc_right _)).trans
        (hφ ⟨γ i t, hU i t⟩).symm
    · simp only [hγ.periodic i t]
  rw [hCγ, hDγ', ← hunion]
  exact (hγ.smoothIsotopic_of_homotopic o hsys (hCγ ▸ hC) fun i => (hmove i).trans (hH i)).2

end Checks
