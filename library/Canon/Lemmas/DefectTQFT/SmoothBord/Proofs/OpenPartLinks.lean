/-
The links of the vertices in the open parts of complexes of dimension three.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.CircleLinks
import Canon.Lemmas.DefectTQFT.SmoothBord.DoubleStar
import Canon.Lemmas.DefectTQFT.SmoothBord.OpenPartCover
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.SphereLinks
import Canon.Lemmas.DefectTQFT.SmoothBord.SmallParts

/-!
# The links of the vertices in an open part

Where a complex is an oriented three-manifold, the link of a vertex is a piecewise linear sphere
with its signs.  Nothing is asked of the complex elsewhere: the double of the star of the vertex is
a manifold.

## Main result

* `DefectTQFT.StratifiedComplex.IsOpenPart.exists_equivalent_underlying_link_of_eq`
-/

open Set Function Topology SignedModel OrientedStratified
open scoped Manifold

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {L : Fin 4 → Type u} {K : StratifiedComplex L 0} {Z : Type} [TopologicalSpace Z]
  {R : Stratification fullSpace 3 Z} {l : Z → Σ i, L i} {f : Z → K.Space} {z : Z} {v : ℕ}

/-- **The links of the vertices in an open part** of dimension three are piecewise linear spheres
with their signs. -/
theorem IsOpenPart.exists_equivalent_underlying_link_of_eq (hf : K.IsOpenPart R l f)
    (hz : (f z).1 = Pi.single v 1) : ∃ o : ℤˣ, Equivalent (K.link v).underlying
      (joinSphere 1 ⟨Fin.last 3, ⟨⟨⟩, rfl⟩⟩ o (empty (bulkLabels.{u} 3) (3 + 1))) := by
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (insert v K.vertexFinset)
  obtain ⟨hbv, hbK⟩ := not_or.1 (mt Finset.mem_insert.2 hb)
  rw [mem_vertexFinset] at hbK
  have hA := agreeAround_doubleStar (v := v) hbK
  obtain ⟨c, hc, hzc⟩ := R.toHalf.orientation.exists_mem_source z
  have hi := (mem_interiorPoints_iff keepsInterior_degreeGroupoid hc hzc).1
    (R.mem_interior_toHalf z)
  obtain ⟨Φ, hΦ, -⟩ := exists_halfSpaceChart R.toHalf.orientation z
  let U : Set Z := {y | 0 < (f y).1 v}
  have hU : IsOpen U := (isOpen_star v).preimage hf.isOpenEmbedding.continuous
  let g (y : U) : (K.doubleStar v b).Space := ⟨(f y).1, hA.mem_points y.2⟩
  have hg : IsOpenEmbedding g :=
    ((isOpen_star v).isOpenEmbedding_subtypeVal.comp hA.star.isOpenEmbedding).comp
      (.of_comp (fun y : U => (⟨f y, y.2⟩ : {w : K.Space | 0 < w.1 v}))
        (isOpen_star v).isOpenEmbedding_subtypeVal
        (hf.isOpenEmbedding.comp hU.isOpenEmbedding_subtypeVal))
  have hzU : z ∈ U := by simp [U, hz]
  have : Nonempty U := ⟨z, hzU⟩
  have hgz : (g ⟨z, hzU⟩).1 = Pi.single v 1 := hz
  let d := (hg.toOpenPartialHomeomorph g).symm ≫ₕ
    hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  have hd (y : U) : g y ∈ d.source ∧ d (g y) = y :=
    ⟨⟨(hg.toOpenPartialHomeomorph g).map_source trivial, trivial⟩,
      congrArg Subtype.val (hg.toOpenPartialHomeomorph_left_inv g)⟩
  obtain ⟨a⟩ := nonempty_space_link hf.isOpenEmbedding hzc hi hz
  rw [hA.link_eq]
  refine StratifiedComplex.exists_equivalent_underlying_link
    (exists_chart_doubleStar hbK hbv a hgz (e := d ≫ₕ Φ)
      ⟨(hd _).1, (congrArg (· ∈ Φ.source) (hd _).2).mpr hΦ⟩) hgz (e := d ≫ₕ c)
      ⟨(hd _).1, (congrArg (· ∈ c.source) (hd _).2).mpr hzc⟩ ?_ ?_
  · rwa [OpenPartialHomeomorph.coe_trans, comp_apply, (hd _).2]
  · refine ((isOpenPart_toHalf_iff.2 hf).isOriented hc).trans (fun x hx => ?_) (fun x hx => ?_)
      fun x hx hT => ?_
    all_goals obtain ⟨y, -, rfl⟩ := hx.1
    · exact congrArg (fun y => (f y).1) (hd y).2.symm
    · exact (hA.support_eq y.2).symm
    · have hv := (ne_zero_iff_mem_support (g y) v).1 y.2.ne'
      have hT' : K.IsTop ((K.doubleStar v b).support (g y).1) :=
        hT.imp fun i h => ⟨(hA.label_eq _ hv).trans h.1, h.2⟩
      exact ⟨hT', hA.orient_eq _ hv hT'⟩

end DefectTQFT.StratifiedComplex
