/-
A sphere with marked points is spanned by as many fillings as invariants of its row.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Span.Colours
import Canon.DefectTQFT.Proofs.RT.Surgery.Data
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.CutRelationOfModels
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SelfCut
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SumCut
import Canon.DGGPR.Proofs.NormalisedTrace
import Canon.DGGPR.Proofs.Spanning.Neck.Main
import Canon.DGGPR.Proofs.Spanning.Reduction

/-!
# Spanning of a marked sphere

## Main results

* `DefectTQFT.RT.exists_spansBeside_sphere`: as many fillings as invariants of the row span.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Function AlgebraicTopology
open DGGPR DGGPR.Spanning DGGPR.Universal TensorCat

noncomputable section

universe v

namespace DefectTQFT.RT

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

omit [Field k] [IsAlgClosed k] [Preadditive C] [MonoidalPreadditive C] [MonoidalCategory C]
  [BraidedCategory C] [RigidCategory C] [Category.{v} C] in
/-- The marked points of `S` are enumerated with the signed colours `l`. -/
def HasMarksList (S : DecoratedSurface C) (l : List (C × Bool)) : Prop :=
  ∃ m : List (MarkedPoint C S.surface), m.Nodup ∧ (∀ p, p ∈ m ↔ p ∈ S.marks) ∧
    m.map (fun p => (p.colour, p.positive)) = l

/-- **Spanning of a marked sphere**: as many fillings as invariants of its row. -/
theorem exists_spansBeside_sphere [TensorCat.IsFusion k C] [Fintype (TensorCat.SimpleClass C)]
    (d : SurgeryData k θ) {D : k} (hD : D ^ 2 = TensorCat.premodularDim k θ)
    {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty → k}
    (hZ : IsInvariantExtension θ d.hF d.Λ d.t D (TensorCat.gaussSum k θ (-1)) Z)
    (S : DecoratedSurface C) [hconn : ConnectedSpace S.surface.carrier] (hb : betti S = 0)
    (l : List (C × Bool)) (hl : HasMarksList S l) (hne : l ≠ []) :
    ∃ (n : ℕ) (g : Fin n → (𝟙_ (Cob (cobordismLaws C)) ⟶ ⟨S⟩)),
      SpansBeside (value hZ.congr) g ∧ n ≤ colourCount k l 0 := by
  obtain ⟨m, hm, hmem, hl⟩ := hl
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hne
  obtain ⟨p₀, hp₀, -⟩ := List.mem_map.1 (hl.symm ▸ ha)
  have hP : HasProjectivePoints S := fun x => ⟨p₀, (hmem p₀).1 hp₀,
    by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial, d.projective _⟩
  obtain ⟨S', row, ⟨iso⟩, hlt, hrow⟩ :=
    exists_surfaceIso_sum_rowSphere hP hb inferInstance
  have hone : complexity S = 1 := by
    have : Subsingleton (ConnectedComponents S.surface.carrier) := inferInstance
    have : Nonempty (ConnectedComponents S.surface.carrier) := inferInstance
    have h1 : Nat.card (ConnectedComponents S.surface.carrier) = 1 :=
      Nat.card_eq_one_iff_unique.2 ⟨‹_›, ‹_›⟩
    simp only [complexity, numComponents, hb, h1]
  have : IsEmpty S'.surface.carrier := by
    have := S'.surface.finite_connectedComponents
    have h0 : Nat.card (ConnectedComponents S'.surface.carrier) = 0 := by
      simp only [complexity, numComponents] at hlt hone
      omega
    have : IsEmpty (ConnectedComponents S'.surface.carrier) :=
      (Nat.card_eq_zero.1 h0).resolve_right (not_infinite_iff_finite.2 ‹_›)
    exact (ConnectedComponents.mk : _ → ConnectedComponents S'.surface.carrier).isEmpty
  have hperm : row.Perm l := by
    let f : Fin row.length → MarkedPoint C S.surface := fun j =>
      (rowPoint row j).inr.map iso.toDiffeomorph
    have hf : Injective f := (injective_map _).comp
      (injective_inr.comp fun a b hab => injective_rowPoint_pt row (congrArg MarkedPoint.pt hab))
    have hfm : ∀ p, p ∈ List.ofFn f ↔ p ∈ m := fun p => by
      rw [hmem, List.mem_ofFn', ← iso.image_marks]
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨_, Or.inr ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨q, -, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩
        exacts [(IsEmpty.false q.pt).elim, ⟨j, rfl⟩]
    have := ((List.perm_ext_iff_of_nodup (List.nodup_ofFn.2 hf) hm).2 hfm).map
      fun p => (p.colour, p.positive)
    rw [hl, List.map_ofFn] at this
    exact (List.Perm.of_eq (List.ofFn_get row).symm).trans this
  have hrow' : row ≠ [] := fun he => by simp [he] at hrow
  have hne : TensorCat.gaussSum k θ 1 * TensorCat.gaussSum k θ (-1) ≠ 0 := by
    rw [d.hd]; exact d.hd0
  have hD' : D ^ 2 = TensorCat.gaussSum k θ 1 * TensorCat.gaussSum k θ (-1) :=
    hD.trans d.hd.symm
  obtain ⟨n, x, y, hxy⟩ := exists_row_dualFamily d.hC d.h1 d.hu d.ht
    (normalised_ne_zero d.hu hne d.hN) row hrow
  have hrel : IsCutRelation Z
      (fun q : (rowObj row ⟶ 𝟙_ C) × (𝟙_ C ⟶ rowObj row) => capFigure row hrow' q.1)
      (fun q => cupFigure row hrow' q.2) (fun j => (y j, x j)) fun _ => D :=
    SphereSum.isCutRelation_of_models hZ.congr hZ.mul
    (fun X X' hX hX' hwt hXc M N _ _ f hf g hg TX T φ₁ φ₂ e hTX hT hcut =>
      SphereSum.eq_sum_of_selfFigureCuts d.hC d.h1 d.hθ d.hu d.hF d.hw d.hnd d.hm d.hε d.hθF
        d.hΛ d.hΛi d.hdp d.hdm hne hD' d.ht d.hN hZ row hrow hrow' x y hxy X X' hX hX' hwt hXc
        M N f hf g hg TX T φ₁ φ₂ e hTX hT hcut)
    (fun X X' hX hX' hXc ι e φ φ' hcut hι hcomp =>
      SphereSum.eq_sum_of_separatingCuts d.hC d.h1 d.hθ d.hu d.hF d.hm d.hε d.hθF d.hΛ d.hΛi
        d.hdp d.hdm hne hD' d.ht d.hN hZ row hrow hrow' x y hxy X X' hX hX' hXc ι e φ φ' hcut hι
        hcomp)
  obtain ⟨f, G, hfG⟩ := exists_rowSphere_decomposition (hcongr := hZ.congr) hrow'
    (isCutThroughUnit_rowSphere row hrow' hrow) x y hrel
  let e₀ : 𝟙_ (Cob (cobordismLaws C)) ≅ ⟨S'⟩ := Cob.isoMk (surfaceIsoOfIsEmpty S')
  have hspan := spansBeside_of_summand (S' := ⟨S'⟩)
    (Cob.isoMk (L := cobordismLaws C) (S := ⟨S'.sum (rowSphere row)⟩) (T := ⟨S⟩) iso) hfG
  refine ⟨n, fun a => e₀.hom ≫ (ρ_ _).inv ≫ (⟨S'⟩ : Cob (cobordismLaws C)) ◁ G a ≫
    (Cob.isoMk (L := cobordismLaws C) (S := ⟨S'.sum (rowSphere row)⟩) (T := ⟨S⟩) iso).hom, ?_,
    le_of_eq ?_⟩
  · exact (hspan.comp (κ := fun _ => Unit) fun _ => spansBeside_iso e₀).reindex
      (Equiv.sigmaUnique (Fin n) fun _ => Unit).symm
  · show n = colourCount k l 0
    rw [← colourCount_perm k 0 hperm]
    exact (Fintype.card_fin n).symm.trans (Module.finrank_eq_card_basis x).symm

end DefectTQFT.RT

end
