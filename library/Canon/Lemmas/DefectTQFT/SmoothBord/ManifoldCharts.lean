/-
Decorated bordisms are topological manifolds.
-/
import Canon.Lemmas.DefectTQFT.Bord.CollarExistence
import Canon.Lemmas.DefectTQFT.Bord.VertexSphere
import Canon.Lemmas.DefectTQFT.SmoothBord.BordismCharts
import Canon.Lemmas.OrientedStratified.SmoothStructure
import Canon.Lemmas.TopManifold.Basic.Basic

/-!
# Decorated bordisms as topological manifolds

The realisation of a complex that is modelled on defect data is a topological manifold, and that of
a bordism is a topological manifold whose boundary lies in the ends.

## Main results

* `DefectTQFT.DefectBordism.exists_chart`: charts off the ends.
* `DefectTQFT.DefectBordism.isTopologicalManifold`
-/

open Set Topology TopManifold SignedModel OrientedStratified
open FurtherNotions.DefectData (points_underlying)

universe u

namespace DefectTQFT

variable {n : ℕ} {D : DefectData.{u} n}

namespace StratifiedComplex

variable {c k : ℕ} {P : StratifiedComplex D.Label c} {v : ℕ}

/-- The underlying manifold of a complex modelled on defect data is modelled on those of plain
manifolds. -/
theorem IsModelledAt.underlying (h : IsModelledAt D.adjacency P v) (hc : c < n) :
    IsModelledAt (DefectData.closed.{u} n).adjacency P.underlying v := by
  obtain ⟨o, e⟩ := h.exists_equivalent_underlying_link
  obtain ⟨x, -, hx, -⟩ := h
  exact ⟨⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩, o, congrArg (Option.map _) hx, hc.le,
    .inl ⟨rfl, fun h => absurd h hc.ne', link_underlying P v ▸ e⟩⟩

/-- The open star of a modelled vertex is a manifold. -/
theorem IsModelledAt.exists_chart (h : IsModelledAt D.adjacency P v) (hk : k + c = n) {x : P.Space}
    (hx : 0 < x.1 v) :
    ∃ e : OpenPartialHomeomorph P.Space (EuclideanSpace ℝ (Fin k)), x ∈ e.source := by
  let f : P.Space ≃ₜ P.underlying.indexSet n :=
    (Homeomorph.setCongr (points_underlying P)).symm.trans ((Homeomorph.Set.univ _).symm.trans
      (Homeomorph.setCongr (eq_univ_of_forall fun y => by
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 y.2.2.2.1
        exact ⟨z, hz, congrArg Fin.val z.2.2⟩).symm))
  obtain ⟨e, he⟩ : ∃ e : OpenPartialHomeomorph (P.underlying.indexSet n)
      (SignedModel (fullSpace k)), f x ∈ e.source := by
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · obtain rfl : c = n := by omega
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 x.2.2.2.1
      have h1 := P.card_le hz
      have h2 := z.1.is_le
      have hxv : P.support x.1 ⊆ {v} := (Finset.eq_of_subset_of_card_le
        (Finset.singleton_subset_iff.2 ((ne_zero_iff_mem_support x v).1 hx.ne'))
          (by simp only [Finset.card_singleton]; omega)).symm.subset
      obtain ⟨e, he, -⟩ := exists_isOriented_of_eq (w := f x)
        (eq_single_of_support_subset_singleton x hxv)
      exact ⟨e, he⟩
    · obtain ⟨k', hk', e, he, -⟩ := StratifiedComplex.exists_isOriented (h.underlying (by omega))
        (w := f x) hx
      obtain rfl : k = k' := by omega
      exact ⟨e, he⟩
  exact ⟨f.transOpenPartialHomeomorph (e.trans (sheet k (e (f x)).1)), he, rfl⟩

end StratifiedComplex

namespace DefectBordism

open StratifiedComplex Prebordism

variable {M N : DefectObj D}

/-- A bordism is a manifold off the ends. -/
theorem exists_chart (W : DefectBordism M N) {x : W.complex.Space} (hx : x ∉ W.ends) :
    ∃ e : OpenPartialHomeomorph W.complex.Space (EuclideanSpace ℝ (Fin n)), x ∈ e.source := by
  obtain ⟨E, hM, hN⟩ := isoRelEnds_collared W
  let V := ((cylinder M).comp W).comp (cylinder N)
  change Iso V.complex W.complex at E
  have hx' : E.toHomeomorph.symm x ∉ V.ends := fun h => hx (by
    have h' := mem_ends_of_fixes hM hN h
    rwa [E.toHomeomorph.apply_symm_apply] at h')
  obtain ⟨v, hv, hxv⟩ := exists_notMem_endVertices W hx'
  rw [endVertices, Set.mem_union, not_or] at hv
  obtain ⟨e, he⟩ := (V.isModelled v (mem_vertices_of_mem (E.toHomeomorph.symm x).2.2.2.1
    ((ne_zero_iff_mem_support _ v).1 hxv.ne')) hv.1 hv.2).exists_chart rfl hxv
  exact ⟨E.toHomeomorph.symm.transOpenPartialHomeomorph e, he⟩

/-- **Bordisms are topological manifolds**, with boundary in the ends. -/
theorem isTopologicalManifold (W : DefectBordism M N) (h0 : 0 < n) :
    IsTopologicalManifold n W.complex.Space := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h0
  obtain ⟨ι⟩ := W.nonempty_collars
  have key {M : DefectObj D} {J : Set ℝ} {σ : J → ℝ} (hσ : IsEmbedding σ)
      (hJ : range σ = Ico 0 1) {f : M.complex.Space × J → W.complex.Space} (hf : IsOpenEmbedding f)
      (q) : ∃ e : OpenPartialHomeomorph W.complex.Space (EuclideanHalfSpace (k + 1)),
        f q ∈ e.source := by
    have hσI (t) : σ t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self (hJ ▸ mem_range_self t)
    have h1 : IsTopologicalManifold 1 J := isTopologicalManifold_unitInterval.of_isOpenEmbedding
      (f := Set.codRestrict σ _ hσI) ⟨hσ.codRestrict _ hσI, by
        have h : Subtype.val ⁻¹' Ico (0 : ℝ) 1 = (Subtype.val ⁻¹' Iio 1 : Set (Icc (0 : ℝ) 1)) :=
          ext fun t => ⟨And.right, fun h => ⟨t.2.1, h⟩⟩
        rw [range_codRestrict, hJ, h]
        exact isOpen_Iio.preimage continuous_subtype_val⟩
    have h2 := h1.prod (X := M.complex.Space) (m := k) fun x => by
      obtain ⟨v, hv⟩ := nonempty_of_mem_faces x.2.2.2.1
      exact (M.isModelled v (mem_vertices_of_mem x.2.2.2.1 hv)).exists_chart rfl
        (((ne_zero_iff_mem_support x v).2 hv).lt_of_le' (x.2.1 v))
    obtain ⟨e, he⟩ := (add_comm 1 k ▸ h2.of_homeomorph (.prodComm _ _)).exists_halfSpace_chart q
    have : Nonempty (M.complex.Space × J) := ⟨q⟩
    let ψ := hf.toOpenPartialHomeomorph f
    have hψ : ψ.symm (f q) = q := ψ.left_inv trivial
    exact ⟨ψ.symm.trans e, ⟨q, trivial, rfl⟩, show ψ.symm (f q) ∈ e.source from hψ.symm ▸ he⟩
  refine isTopologicalManifold_of_compactSpace fun x => ?_
  by_cases hx : x ∈ W.ends
  · rcases hx with ⟨s, hs, h⟩ | ⟨s, hs, h⟩
    · obtain ⟨y, hy⟩ := exists_eq_markPoint hs
        (W.injOn_in.mono fun _ hv => mem_vertices_of_mem hs hv) h
      obtain ⟨e, he⟩ := key .subtypeVal Subtype.range_coe ι.incoming.isOpenEmbedding
        (y, ⟨0, by simp⟩)
      exact ⟨e, by rwa [Subtype.ext ((ι.incoming.apply_zero _ rfl).trans hy.symm)] at he⟩
    · obtain ⟨y, hy⟩ := exists_eq_markPoint hs
        (W.injOn_out.mono fun _ hv => mem_vertices_of_mem hs hv) h
      obtain ⟨e, he⟩ := key ((Homeomorph.neg ℝ).isEmbedding.comp .subtypeVal) (by
        rw [range_comp, Subtype.range_coe]
        simp) ι.outgoing.isOpenEmbedding (y, ⟨0, by simp⟩)
      exact ⟨e, by rwa [Subtype.ext ((ι.outgoing.apply_zero _ rfl).trans hy.symm)] at he⟩
  · obtain ⟨e, he⟩ := W.exists_chart hx
    exact ⟨e.trans (EuclideanHalfSpace.expChart _), he, trivial⟩

end DefectBordism

end DefectTQFT
