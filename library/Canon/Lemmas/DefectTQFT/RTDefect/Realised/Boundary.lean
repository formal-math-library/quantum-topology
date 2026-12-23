/-
The boundary of the underlying manifold of a decorated bordism.
-/
import Canon.Lemmas.DefectTQFT.Bord.NearEnds
import Canon.Lemmas.DefectTQFT.SmoothBord.ManifoldCharts
import Canon.Lemmas.FieldTheoryResults.RTDefect.RealisedSpace

/-!
# The boundary of a bordism

The boundary of the underlying manifold of a decorated bordism consists of its ends.

## Main results

* `DefectTQFT.DefectBordism.boundary_eq_ends`.
* `DefectTQFT.DefectBordism.exists_homeomorph_boundary`: the ends parametrise it.
-/

open Set Topology TopManifold DefectTQFT.StratifiedComplex FieldTheoryResults.RTDefect

universe u

namespace DefectTQFT.DefectBordism

variable {n : ℕ} {D : DefectData.{u} n} {M N : DefectObj D}

/-- **The boundary of a bordism** consists of its ends. -/
theorem boundary_eq_ends [NeZero n] (W : DefectBordism M N) :
    boundary n W.complex.Space = W.ends := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 1 + m := ⟨n - 1, by have := NeZero.pos n; omega⟩
  obtain ⟨ι⟩ := W.nonempty_collars
  have key {M : DefectObj D} {J : Set ℝ} {σ : J → ℝ} (hσ : IsEmbedding σ)
      (hJ : range σ = Ico 0 1) {f : M.complex.Space × J → W.complex.Space} (hf : IsOpenEmbedding f)
      (x) (t) (ht : σ t = 0) : f (x, t) ∈ boundary (1 + m) W.complex.Space := by
    have hσI (t) : σ t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self (hJ ▸ mem_range_self t)
    have hτ : IsOpenEmbedding (codRestrict σ _ hσI) := ⟨hσ.codRestrict _ hσI, by
      have h : Subtype.val ⁻¹' Ico (0 : ℝ) 1 = (Subtype.val ⁻¹' Iio 1 : Set (Icc (0 : ℝ) 1)) :=
        ext fun t => ⟨And.right, fun h => ⟨t.2.1, h⟩⟩
      rw [range_codRestrict, hJ, h]
      exact isOpen_Iio.preimage continuous_subtype_val⟩
    have : Nonempty J := ⟨t⟩
    rw [mem_boundary_iff_of_isOpenEmbedding hf, mem_boundary_prod_iff' (k := 1),
      ← mem_boundary_iff_of_isOpenEmbedding hτ]
    · exact boundary_unitInterval.ge (.inl (Subtype.ext ht))
    · obtain ⟨v, hv⟩ := nonempty_of_mem_faces x.2.2.2.1
      exact (M.isModelled v (mem_vertices_of_mem x.2.2.2.1 hv)).exists_chart (add_comm m 1)
        (((ne_zero_iff_mem_support x v).2 hv).lt_of_le' (x.2.1 v))
    · exact ⟨(hτ.toOpenPartialHomeomorph _).trans (chartAt (EuclideanHalfSpace 1) _), trivial,
        mem_chart_source _ _⟩
  ext x
  refine ⟨fun hx => by_contra fun h => ?_, ?_⟩
  · obtain ⟨e, he⟩ := W.exists_chart h
    exact notMem_boundary_of_mem_source e he hx
  · rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
    · obtain ⟨y, hy⟩ := exists_eq_markPoint hs
        (W.injOn_in.mono fun _ hv => mem_vertices_of_mem hs hv) h
      have := key .subtypeVal Subtype.range_coe ι.incoming.isOpenEmbedding y ⟨0, by simp⟩ rfl
      rwa [Subtype.ext ((ι.incoming.apply_zero _ rfl).trans hy.symm)] at this
    · obtain ⟨y, hy⟩ := exists_eq_markPoint hs
        (W.injOn_out.mono fun _ hv => mem_vertices_of_mem hs hv) h
      have := key ((Homeomorph.neg ℝ).isEmbedding.comp .subtypeVal) (by
        rw [range_comp, Subtype.range_coe]
        simp) ι.outgoing.isOpenEmbedding y ⟨0, by simp⟩ neg_zero
      rwa [Subtype.ext ((ι.outgoing.apply_zero _ rfl).trans hy.symm)] at this

/-- The two objects of a bordism parametrise its boundary. -/
theorem exists_homeomorph_boundary [NeZero n] (W : DefectBordism M N) :
    ∃ b : M.complex.Space ⊕ N.complex.Space ≃ₜ boundary n W.complex.Space,
      (∀ x, (b (.inl x)).1.1 = markPoint W.inMap M.complex.vertexFinset x.1) ∧
      ∀ x, (b (.inr x)).1.1 = markPoint W.outMap N.complex.vertexFinset x.1 := by
  have hM := fun s hs => Prebordism.image_in_mem_faces W.hasEnds (s := s) hs
  have hN := fun s hs => Prebordism.image_out_mem_faces W.hasEnds (s := s) hs
  let f : M.complex.Space ⊕ N.complex.Space → W.complex.Space :=
    Sum.elim (markedPoint W.injOn_in hM) (markedPoint W.injOn_out hN)
  have hf : IsClosedEmbedding f := Continuous.isClosedEmbedding
    ((continuous_markedPoint W.injOn_in hM).sumElim (continuous_markedPoint W.injOn_out hN))
    ((injective_markedPoint W.injOn_in hM).sumElim (injective_markedPoint W.injOn_out hN)
      fun x y h => by
        obtain ⟨v, hv⟩ := nonempty_of_mem_faces x.2.2.2.1
        have h1 := support_eq_image W.injOn_in (x := markedPoint W.injOn_in hM x) (y := x) rfl
        have h2 := support_eq_image W.injOn_out (x := markedPoint W.injOn_out hN y) (y := y) rfl
        obtain ⟨u, hu, huv⟩ := Finset.mem_image.1
          ((h1.symm.trans ((congrArg (fun z : W.complex.Space => W.complex.support z.1) h).trans
            h2)).le (Finset.mem_image_of_mem _ hv))
        exact disjoint_left.1 W.disjoint_ends ⟨v, mem_vertices_of_mem x.2.2.2.1 hv, rfl⟩
          ⟨u, mem_vertices_of_mem y.2.2.2.1 hu, huv⟩)
  have hr : range f = boundary n W.complex.Space := by
    ext x
    rw [boundary_eq_ends, mem_ends_iff, Sum.elim_range]
    exact or_congr (exists_congr fun y => Subtype.ext_iff.trans eq_comm)
      (exists_congr fun y => Subtype.ext_iff.trans eq_comm)
  exact ⟨hf.isEmbedding.toHomeomorph.trans (.setCongr hr), fun _ => rfl, fun _ => rfl⟩

end DefectTQFT.DefectBordism
