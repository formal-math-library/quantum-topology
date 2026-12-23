/-
Isotopic annular tangles realize isotopic words.
-/
import Canon.Lemmas.AnnularIsotopy.AnnulusMotion
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.GraphReading
import Canon.FurtherNotions.AnnularIsotopy.GeometricTangle.Witnesses.Isotopy
import Canon.FurtherNotions.AnnularIsotopy.Realization.Witnesses.Reading

/-!
# Isotopic tangles realize isotopic words

An isotopy of the annulus moves a polygon inscribed in an annular tangle without ever letting its
edges meet outside of the vertices.  So the words read from the polygon at the beginning and at the
end are isotopic.

## Main results

* `ComparisonTheorems.AnnularIsotopy.GeometricTangle.IsIsotopic.isIsotopic`: words realized by isotopic
  tangles are isotopic.
-/

open Set Filter Topology AnnularTL HigherBord PlanarAlgebra PlanarAlgebraB

namespace ComparisonTheorems.AnnularIsotopy

variable {a b : ShadedObj}

/-- Words realized by isotopic tangles are isotopic. -/
theorem GeometricTangle.IsIsotopic.isIsotopic {T T' : GeometricTangle a b} (h : T.IsIsotopic T')
    {w w' : AnnularTLTangle a b} (hw : T.Realizes w) (hw' : T'.Realizes w') : w.IsIsotopic w' := by
  obtain ⟨H, hHA, h1⟩ := h
  obtain ⟨hH, hH0, hHb⟩ := hHA
  have hTA := Examples.curve_subset_annulus T
  have hTf := Examples.curve_inter_frontier T
  have : CompactSpace T.curve := isCompact_iff_compactSpace.1 T.isCompact
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the stages on the curve
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, Continuous fun p : T.curve => H t p := fun t ht =>
    continuousOn_iff_continuous_domRestrict.1
      ((Examples.contDiffOn_stage ⟨hH, hH0, hHb⟩ ht).continuousOn.mono hTA)
  have hi : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective fun p : T.curve => H t p := fun t ht p q e =>
    Subtype.ext ((hHb t ht).1.injOn (hTA p.2) (hTA q.2) e)
  have hr : ∀ t, range (fun p : T.curve => H t p) = H t '' T.curve := fun t => by
    rw [image_eq_range]
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p : T.curve,
      H t p ∈ frontier (annulus a.weight b.weight) ∨ (p : ℂ) ∈ annulusMarks a.weight b.weight →
        H t p = p ∧ (p : ℂ) ∈ annulusMarks a.weight b.weight := by
    rintro t ht p (hp | hp)
    · have h2 : H t (H t p) = H t p := (hHb t ht).2.2 hp
      have h3 := (hHb t ht).1.injOn ((hHb t ht).1.mapsTo (hTA p.2)) (hTA p.2) h2
      exact ⟨h3, hTf.subset ⟨p.2, h3 ▸ hp⟩⟩
    · exact ⟨(hHb t ht).2.2 (hTf.symm.subset hp).2, hp⟩
  have hr0 : H 0 '' T.curve = T.curve :=
    (image_congr fun z hz => hH0 (hTA hz)).trans (image_id _)
  obtain ⟨S, hS, hS'⟩ := hw.exists_finite_forall_isVertexPicture (hc 0 h01) (hi 0 h01)
    ((hr 0).trans hr0)
  obtain ⟨R, hR, hR'⟩ := hw'.exists_finite_forall_isVertexPicture (hc 1 h11) (hi 1 h11)
    ((hr 1).trans h1)
  obtain ⟨V, hV, hSV, hmV, hV2, hV1, hP, hpl, hseg⟩ := exists_movingPolygon_annulus T.isCompact hTA
    (fun p hp => (Examples.exists_equation T hp).imp fun g hg => ⟨hg.1, hg.2.1, hg.2.2.2⟩) hTf
    (fun p hp => (Examples.exists_equation T (hTf.symm.subset hp).1).imp fun g hg =>
      ⟨hg.1, hg.2.2.1 hp, hg.2.2.2⟩) hH hHb (hS.union hR) one_pos
  have hP' : ∀ x y, Adjacent V x y → IsPiece (fun _ => univ) V x y := fun x y hxy => by
    obtain ⟨γ, c, d, hcd, hγ, hx, hy, hγV, -⟩ := hP x y hxy
    exact ⟨x, γ, c, d, hcd, hγ, hx, hy, hγV, subset_univ _⟩
  have hmem : ∀ {x y}, Adjacent V x y → y ∈ V := fun hxy => by
    obtain ⟨-, α, -, hα⟩ := hxy
    exact (hα.symm.subset (Or.inr rfl)).2
  have hE : ∀ t ∈ Icc (0 : ℝ) 1, {x : V | H t x ∈ annulusMarks a.weight b.weight} =
      {x : V | (x : ℂ) ∈ annulusMarks a.weight b.weight} := fun t ht => by
    ext x
    refine ⟨fun hx => (hm t ht x (Or.inl (hTf.symm.subset hx).2)).2, fun hx => ?_⟩
    rw [mem_ofPred_eq, (hm t ht x (Or.inr hx)).1]
    exact hx
  have hV2' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v ∈ V, H t v ∉ annulusMarks a.weight b.weight →
      ∃ x y, x ≠ y ∧ ∀ z, Adjacent V v z ↔ z = x ∨ z = y := fun t ht v hv hvm =>
    hV2 v hv fun h => hvm ((hm t ht v (Or.inr h)).1.symm ▸ h)
  have : Finite V := hV
  have h0 := hS' V (subset_union_left.trans hSV) (hV2' 0 h01) hP'
  have h1 := hR' V (subset_union_right.trans hSV) (hV2' 1 h11) hP'
  rw [hE 0 h01] at h0
  rw [hE 1 h11] at h1
  refine isIsotopic_of_polygons (Adj := fun x y : V => Adjacent V (x : T.curve) y)
    (E := {x : V | (x : ℂ) ∈ annulusMarks a.weight b.weight}) (p := fun t x => H t x)
    ⟨fun x y h => h.symm, fun x y h e => h.1 (congrArg _ e), fun x hx => ?_, fun x hx => ?_⟩
    (fun x => ?_) (fun t ht => ⟨?_, ?_, fun x y hxy z hz => ?_, fun x y hxy z hz hzf => ?_,
      fun x y x' y' hxy hxy' z hz hz' => ?_⟩) (fun t ht x hx => ?_) h0 h1
  · obtain ⟨u, w, huw, hadj⟩ := hV2 x x.2 hx
    refine ⟨⟨u, hmem ((hadj u).2 (Or.inl rfl))⟩, ⟨w, hmem ((hadj w).2 (Or.inr rfl))⟩,
      fun e => huw (congrArg Subtype.val e), fun z => (hadj z).trans ?_⟩
    simp only [Subtype.ext_iff]
  · obtain ⟨u, hadj⟩ := hV1 x hx
    exact ⟨⟨u, hmem ((hadj u).2 rfl)⟩, fun z => (hadj z).trans (by simp only [Subtype.ext_iff])⟩
  · exact hH.continuousOn.comp (g := Function.uncurry H) (f := fun t => (t, (x : ℂ)))
      (by fun_prop) fun t ht => ⟨ht, hTA x.1.2⟩
  · exact (hi t ht).comp Subtype.val_injective
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      beta_reduce
      rwa [(hm t ht x (Or.inr hx)).1]
    · intro hz
      have hzT := (hTf.symm.subset hz).1
      exact ⟨⟨⟨z, hzT⟩, hmV ⟨z, hzT⟩ hz⟩, hz, (hm t ht ⟨z, hzT⟩ (Or.inr hz)).1⟩
  · exact (hseg t ht x y hxy z hz).1
  · rcases (hseg t ht x y hxy z hz).2 hzf with rfl | rfl
    · exact ⟨x, (hm t ht x (Or.inl hzf)).2, rfl⟩
    · exact ⟨y, (hm t ht y (Or.inl hzf)).2, rfl⟩
  · rcases hpl t ht x y x' y' hxy hxy' z hz hz' with h2 | ⟨v, hv, rfl⟩
    · refine Or.inl (Subtype.val_injective.image_injective ?_)
      rwa [image_pair, image_pair]
    · have h3 : v ∈ V := by
        rcases hv.1 with rfl | rfl
        · exact x.2
        · exact y.2
      refine Or.inr ⟨⟨v, h3⟩, ?_, rfl⟩
      simpa only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, Subtype.ext_iff] using hv
  · exact (hm t ht x (Or.inr hx)).1.trans (hm 0 h01 x (Or.inr hx)).1.symm

end ComparisonTheorems.AnnularIsotopy
