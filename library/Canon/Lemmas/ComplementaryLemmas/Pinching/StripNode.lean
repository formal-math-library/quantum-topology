import Canon.Geometry.Orbifold.ThreeDim.Node
import Canon.Lemmas.ComplementaryLemmas.Orbifold.Suborbifold
import Canon.Lemmas.ComplementaryLemmas.Pinching.Slab

/-!
# The strip across the slab is a node

The slab is the product of the square without its corners with an interval, and its sides are
mirrors. The strip that joins two opposite sides is a node of the second type: it is the quotient of
an annulus by a reflection, its boundary lies on the boundary of the slab, and no quotient of a disc
is bounded by one of its ends, because such a quotient does not meet two opposite mirrors.

## Main results

* `Pinching.Slab.isNode_strip`.
-/

open Set Metric ComplementaryLemmas.OrbifoldNode

noncomputable section

namespace ComplementaryLemmas.Pinching.Slab

/-- The boundary of the slab consists of the top and the bottom. -/
theorem mem_boundary {x : Slab} : x ∈ boundary orbifold ↔ x.2 ∈ ends :=
  OrbifoldProduct.exists_height_eq_zero_iff _ _ _ x

/-- The exchange of the two axes of the plane that bounds the half-space. -/
def exchange : EuclideanHalfSpace 3 ≃ₜ EuclideanHalfSpace 3 where
  toFun y := ⟨!₂[y.1 0, y.1 2, y.1 1], y.2⟩
  invFun y := ⟨!₂[y.1 0, y.1 2, y.1 1], y.2⟩
  left_inv y := Subtype.ext (by ext i; fin_cases i <;> rfl)
  right_inv y := Subtype.ext (by ext i; fin_cases i <;> rfl)
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

/-- **The strip is a node.** -/
theorem isNode_strip : IsNode orbifold strip := by
  refine Or.inr (Or.inl ⟨fun D c hc hlin x hx hD => ?_, annulusChart, fun x hx => ?_, rfl,
    fun x => ?_, fun y => ⟨nonempty_isotropy_annulusChart y,
      mem_boundary.trans (annulusMap_mem_ends y)⟩⟩)
  · obtain ⟨-, h1, h2, h3⟩ := hc
    let f : Icc (-1 : ℝ) 1 → Slab := fun s => (⟨!₂[(s : ℝ), 0], abs_le.2 s.2, by simp,
      Or.inr (by simp)⟩, x.2)
    have hf : Continuous f := by
      refine Continuous.prodMk (Continuous.subtype_mk ?_ _) continuous_const
      fun_prop
    have hx1 : x.1.1 1 = 0 := hx.1
    have hxf : x ∈ range f := ⟨⟨x.1.1 0, abs_le.1 x.1.2.1⟩,
      Prod.ext (Subtype.ext (Square.ext_plane rfl hx1.symm)) rfl⟩
    have hsub : range f ⊆ strip ∩ boundary orbifold := by
      rintro _ ⟨s, rfl⟩
      exact ⟨rfl, mem_boundary.2 ((mem_boundary (x := x)).1 hx.2)⟩
    have := isConnected_iff_connectedSpace.1 ((convex_Icc (-1 : ℝ) 1).isPathConnected
      ⟨0, by norm_num, by norm_num⟩).isConnected
    have h4 : range f ⊆ D :=
      ((isPreconnected_range hf).subset_connectedComponentIn hxf hsub).trans
        (hD.symm.subset.trans inter_subset_left)
    exact false_of_disc c h1 h2 (fun y => (h3 y).1) hlin
      (h4 ⟨⟨1, by norm_num, le_rfl⟩, rfl⟩) (h4 ⟨⟨-1, le_rfl, by norm_num⟩, rfl⟩) rfl rfl
  · obtain ⟨d, hd, ⟨y, hy⟩, hT⟩ := exists_isChart_strip hx
    let φ : TopologicalSpace.Opens.comap ⟨exchange, exchange.continuous⟩ d.source ≃ₜ d.source :=
      exchange.subtype fun _ => Iff.rfl
    exact ⟨_, Suborbifold.isChart_changeChart hd φ, ⟨φ.symm y,
      (congrArg d.proj (φ.apply_symm_apply y)).trans hy⟩, congrArg (φ ⁻¹' ·) hT⟩
  · obtain ⟨y, hy⟩ := surjective_annulusMap x
    exact ⟨⟨y, trivial⟩, hy⟩

end ComplementaryLemmas.Pinching.Slab
