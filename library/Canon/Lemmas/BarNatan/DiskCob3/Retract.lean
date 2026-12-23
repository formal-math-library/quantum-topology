/-
Cobordisms in the cylinder and their components are neighbourhood retracts.
-/
import Canon.Lemmas.BarNatan.DiscSystem.SurfaceType
import Canon.Lemmas.HomotopyFinite.NeighbourhoodExtension
import Canon.Lemmas.RealAlgebraic.NeighbourhoodRetract

/-!
# Cobordisms are neighbourhood retracts

## Main results

* `TopManifold.IsTopologicalManifold.isNbhdRetract`: compact topological submanifolds with boundary
  are neighbourhood retracts.
* `BarNatan.DiskCob3.IsCobordism.isNbhdRetract`: the unions of components of a cobordism in the
  cylinder are neighbourhood retracts.
-/

open Set Metric Topology
open RealAlgebraic (IsNbhdRetract)
open scoped Manifold

/-- A closed set that is a part of a neighbourhood retract `A`, and whose complement in `A` is
closed, is a neighbourhood retract. -/
theorem RealAlgebraic.IsNbhdRetract.of_isClosed_sdiff {E : Type*} [MetricSpace E] {A P : Set E}
    (hA : IsNbhdRetract A) (hP : P ⊆ A) (hAP : IsClosed (A \ P)) : IsNbhdRetract P := by
  obtain ⟨U, hU, hAU, r, hr, hrA, hrid⟩ := hA
  refine ⟨U ∩ r ⁻¹' (A \ P)ᶜ, hr.isOpen_inter_preimage hU hAP.isOpen_compl,
    fun x hx => ⟨hAU (hP hx), ?_⟩, r, hr.mono inter_subset_left,
    fun x hx => not_not.1 fun h => hx.2 ⟨hrA hx.1, h⟩, hrid.mono hP⟩
  rw [mem_preimage, hrid (hP hx)]
  exact fun h => h.2 hx

namespace TopManifold

/-- A compact subset of a metric space that is a topological manifold, maybe with boundary, is a
neighbourhood retract. -/
theorem IsTopologicalManifold.isNbhdRetract {E : Type*} [MetricSpace E] {n : ℕ} [NeZero n]
    {A : Set E} (h : IsTopologicalManifold n A) (hA : IsCompact A) : IsNbhdRetract A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact RealAlgebraic.isNbhdRetract_empty
  have : TietzeExtension (EuclideanHalfSpace n) :=
    TietzeExtension.of_retract (Z := EuclideanSpace ℝ (Fin n))
      ⟨𝓡∂ n, (𝓡∂ n).continuous⟩ ⟨(𝓡∂ n).symm, (𝓡∂ n).continuous_symm⟩
      (ContinuousMap.ext (𝓡∂ n).left_inv)
  have := isCompact_iff_compactSpace.1 hA
  choose φ hφ using h.exists_halfSpace_chart
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : A => (φ x).source)
    (fun x => (φ x).open_source) fun x _ => mem_iUnion.2 ⟨x, hφ x⟩
  classical
  let f : E → A := fun x => if hx : x ∈ A then ⟨x, hx⟩ else ⟨a, ha⟩
  have hf : ∀ x (hx : x ∈ A), f x = ⟨x, hx⟩ := fun x hx => dif_pos hx
  obtain ⟨U, g, hU, hAU, -, hg, -, hgf⟩ := HomotopyFinite.hasNeighbourhoodExtension_biUnion
    (E := E) t (fun x : A => (φ x).source) (fun x => (φ x).open_source)
    (fun x => HomotopyFinite.hasNeighbourhoodExtension_source (φ x)) univ isOpen_univ ht univ A f
    isOpen_univ hA.isClosed (by
      rw [inter_univ, continuousOn_iff_continuous_domRestrict]
      exact continuous_id.congr fun x => (hf x x.2).symm) (mapsTo_univ _ _)
  rw [inter_univ] at hAU hgf
  exact ⟨U, hU, hAU, fun x => g x, continuous_subtype_val.comp_continuousOn hg, fun x _ => (g x).2,
    fun x hx => congrArg Subtype.val ((hgf hx).trans (hf x hx))⟩

end TopManifold

namespace BarNatan.DiskCob3

open DiscSystem (incl isProperSubmanifold_incl preimageHomeomorph)

variable {B : Set ℂ} {S S' : DiskCob3 B} {C P : Set (ℂ × ℝ)}

/-- A union of components of a cobordism in the cylinder is a neighbourhood retract. -/
theorem IsCobordism.isNbhdRetract (hC : IsCobordism S S' C) (hB : B.Finite) (hP : P ⊆ C)
    (hCP : IsClosed (C \ P)) : IsNbhdRetract P := by
  refine RealAlgebraic.IsNbhdRetract.of_isClosed_sdiff ?_ hP hCP
  have h := isProperSubmanifold_incl hB hC
  have h1 : TopManifold.IsTopologicalManifold 2 ↥(incl ⁻¹' C) :=
    ⟨inferInstance, inferInstance, fun x => (h.2.2 x x.2).imp (·.exists_chart_subtype h.1 x.2)
      fun h' => ⟨inferInstance, h'.exists_chart_subtype h.1 x.2⟩⟩
  exact (h1.of_homeomorph (preimageHomeomorph hC.subset_solidCylinder)).isNbhdRetract
    hC.isCompact

end BarNatan.DiskCob3
