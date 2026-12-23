/-
Finitely many fillings, counted by colourings, span a connected surface with a unit mark.
-/
import Canon.Bridge.Proofs.Surface.OfType
import Canon.DefectTQFT.Proofs.RT.Handlebody.Span.Colours
import Canon.DefectTQFT.Proofs.RT.Handlebody.Span.SlideValues
import Canon.DefectTQFT.Proofs.RT.Handlebody.Span.Sphere
import Canon.DGGPR.Proofs
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Complexity
import Canon.DGGPR.Proofs.Spanning.FingerSpanning
import Canon.DGGPR.Proofs.Spanning.Neck.Main
import Canon.DGGPR.Proofs.Spanning.Surface.Sphere
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceDegree

/-!
# The number of spanning fillings

A connected surface of genus `h` with a mark of unit colour is spanned beside every surface by at
most as many fillings as there are colourings: each compression leaves a middle surface with two
centres of one simple colour, and a sphere with a row is spanned by the invariants of the row.  A
surface without marks gets two marks of unit colour by a finger.

## Main results

* `DefectTQFT.RT.exists_spansBeside_sphere`.
* `DefectTQFT.RT.exists_spansBeside_count`.
* `DefectTQFT.RT.exists_spansBeside_unit_count`.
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
/-- A space with one component is connected. -/
theorem connectedSpace_of_natCard_eq_one {X : Type} [TopologicalSpace X]
    (h : Nat.card (ConnectedComponents X) = 1) : ConnectedSpace X := by
  obtain ⟨hs, hn⟩ := Nat.card_eq_one_iff_unique.1 h
  exact connectedSpace_iff_connectedComponent.2
    ((hn.map (Function.surjInv ConnectedComponents.surjective_coe)).elim fun x =>
      ⟨x, eq_univ_of_forall fun y => ConnectedComponents.coe_eq_coe'.1 (Subsingleton.elim _ _)⟩)

/-- **Spanning by the colourings.** -/
theorem exists_spansBeside_count [TensorCat.IsFusion k C] [Fintype (TensorCat.SimpleClass C)]
    (d : SurgeryData k θ) {D : k} (hD : D ^ 2 = TensorCat.premodularDim k θ)
    {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty → k}
    (hZ : IsInvariantExtension θ d.hF d.Λ d.t D (TensorCat.gaussSum k θ (-1)) Z) :
    ∀ (h : ℕ) (S : DecoratedSurface C), ConnectedSpace S.surface.carrier → betti S = 2 * h →
      ∀ l : List (C × Bool), HasMarksList S l → (∃ a ∈ l, Nonempty (a.1 ≅ 𝟙_ C)) →
      ∃ (n : ℕ) (g : Fin n → (𝟙_ (Cob (cobordismLaws C)) ⟶ ⟨S⟩)),
        SpansBeside (value hZ.congr) g ∧ n ≤ colourCount k l h := by
  intro h
  induction h with
  | zero =>
    intro S hconn hb l hl ⟨a, ha, _⟩
    exact exists_spansBeside_sphere d hD hZ S (by simpa using hb) l hl (List.ne_nil_of_mem ha)
  | succ h ih =>
    intro S hconn hb l ⟨m, hm, hmem, hl⟩ ⟨a, ha, ⟨ea⟩⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hl.symm ▸ ha)
    obtain ⟨x, hx⟩ := exists_not_simplyConnectedSpace_of_betti_ne_zero (S := S) (by omega)
    obtain ⟨e, he, hep, hv, hoff, hsep⟩ := exists_compressionBand ((hmem p).1 hp)
      (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial) hx
    obtain ⟨B, hBe, hBp⟩ := BandSurgery.exists_of_band he ((hmem p).1 hp) hep hv hoff
    let γ : Canon.SimpleClosedCurve _ S.surface.toOther.carrier := he.parallel 0
    obtain ⟨c, hc⟩ := γ.exists_cutAndCap_band (S := S.surface.toOther) he fun _ => rfl
    have hsep' : ∀ y, IsPreconnected (connectedComponent y \ γ.range) := hsep
    obtain ⟨K⟩ := B.nonempty_levelCut (c := c) (hc.trans hBe.symm)
    have hc' := hc.trans hBe.symm
    obtain ⟨g₀, hg₀⟩ := exists_spansBeside_middle d hD hZ K hc' (hBp ▸ ea)
    have hconn' : ConnectedSpace (cutSurface c).carrier := by
      refine connectedSpace_of_natCard_eq_one ((natCard_connectedComponents_cut c hsep').trans ?_)
      exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩
    have hb' : ∀ G : C, betti (K.middle hc' G) = 2 * h := fun G => by
      have := finrank_cut_add_two c hsep'
      simp only [betti] at hb ⊢
      omega
    have hmarks : ∀ b : TensorCat.SimpleClass C,
        HasMarksList (K.middle hc' b.out) (l ++ [(b.out, true), (b.out, false)]) := fun b => by
      refine ⟨(m.pmap (fun p hp => BandSurgery.LevelCut.pushMark c p
        (B.mark_notMem_curve hc' hp)) fun p hp => (hmem p).1 hp) ++
          [BandSurgery.LevelCut.centreMark c b.out true,
            BandSurgery.LevelCut.centreMark c b.out false], ?_, fun q => ?_, ?_⟩
      · refine List.nodup_append'.2 ⟨?_, ?_, ?_⟩
        · exact List.Nodup.pmap (fun p hp q hq hpq => BandSurgery.LevelCut.injOn_pushMark hp hq
            (B.mark_notMem_curve hc' hp) (B.mark_notMem_curve hc' hq)
            (congrArg MarkedPoint.pt hpq)) hm
        · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
            List.nodup_nil, and_true]
          exact fun he => Bool.noConfusion (congrArg MarkedPoint.positive he)
        · intro q hq hq'
          obtain ⟨p, hp, rfl⟩ := List.mem_pmap.1 hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
          have hne := BandSurgery.LevelCut.toFun_ne_centre (c := c)
            (B.mark_notMem_curve hc' ((hmem p).1 hp))
          rcases hq' with hq' | hq'
          · exact hne true (congrArg MarkedPoint.pt hq')
          · exact hne false (congrArg MarkedPoint.pt hq')
      · simp only [List.mem_append, List.mem_pmap, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (⟨p, hp, rfl⟩ | rfl | rfl)
          exacts [Or.inl ⟨⟨p, (hmem p).1 hp⟩, rfl⟩, Or.inr ⟨true, rfl⟩, Or.inr ⟨false, rfl⟩]
        · rintro (⟨⟨p, hp⟩, rfl⟩ | ⟨_ | _, rfl⟩)
          exacts [Or.inl ⟨p, (hmem p).2 hp, rfl⟩, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)]
      · rw [List.map_append, ← hl, List.map_pmap]
        refine congrArg (· ++ _) ?_
        exact List.pmap_eq_map (p := fun q => q ∈ S.marks)
          (f := fun q => (q.colour, q.positive)) _
    choose n g hg hn using fun b : TensorCat.SimpleClass C =>
      ih (K.middle hc' b.out) hconn' (hb' _) _ (hmarks b)
        ⟨_, List.mem_append_left _ (hl ▸ List.mem_map_of_mem hp), ⟨ea⟩⟩
    have hspan := hg₀.comp (κ := fun b => Fin (n b)) hg
    refine ⟨_, _, hspan.reindex (Fintype.equivFin _).symm, ?_⟩
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, colourCount]
    exact Finset.sum_le_sum fun b _ => hn b

/-- **Spanning of a surface without marks**: two marks of unit colour, then the colourings. -/
theorem exists_spansBeside_unit_count [TensorCat.IsFusion k C]
    [Fintype (TensorCat.SimpleClass C)] (d : SurgeryData k θ) {D : k}
    (hD : D ^ 2 = TensorCat.premodularDim k θ)
    {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty → k}
    (hZ : IsInvariantExtension θ d.hF d.Λ d.t D (TensorCat.gaussSum k θ (-1)) Z)
    (S : DecoratedSurface C) (hS : S.marks = ∅) {h : ℕ}
    (hh : Surface.IsOfType S.surface.carrier h 0 0) :
    ∃ (n : ℕ) (g : Fin n → (𝟙_ (Cob (cobordismLaws C)) ⟶ ⟨S⟩)),
      SpansBeside (value hZ.congr) g ∧ n ≤ colourCount k [(𝟙_ C, true), (𝟙_ C, false)] h := by
  have htype := hh.isSurfaceOfType
  have hconn : ConnectedSpace S.surface.carrier := htype.connectedSpace
  have hb : betti S = 2 * h := by
    rw [betti, (otherRealCohomologyEquiv S.surface.carrier).finrank_eq,
      htype.finrank_realFirstCohomology.2]
    simp
  obtain ⟨x⟩ := (inferInstance : Nonempty S.surface.carrier)
  obtain ⟨σ, -, hσ⟩ := Finger.exists_site S (x := x) (by simp [hS]) (𝟙_ C)
  have hne : TensorCat.gaussSum k θ 1 * TensorCat.gaussSum k θ (-1) ≠ 0 := by
    rw [d.hd]; exact d.hd0
  have hcap := spansBeside_cap (L := cobordismLaws C) (τ := value hZ.congr)
    (exists_vector_eq_hasStrandAt θ hZ.congr
      (fun A _ => ⟨(ρ_ A).inv, (ρ_ A).hom, (ρ_ A).inv_hom_id⟩)
      (hZ.eq_of_eval_eq d.hC d.h1 d.hθ d.hu d.hm d.hε d.hΛi d.ht))
    (fun T σ W hW hs => Finger.exists_factor W hW σ hs) σ hσ
  have hl : HasMarksList σ.surface [(𝟙_ C, true), (𝟙_ C, false)] := by
    have h1 : ([σ.mark false, σ.mark true] : List (MarkedPoint C S.surface)).Nodup :=
      List.nodup_cons.2 ⟨fun he => Bool.noConfusion
        (congrArg MarkedPoint.positive (List.mem_singleton.1 he)), List.nodup_singleton _⟩
    have h2 : ∀ p : MarkedPoint C S.surface,
        p ∈ [σ.mark false, σ.mark true] ↔ (∃ b, p = σ.mark b) ∨ p ∈ S.marks := fun p => by
      simp [hS, or_comm, Bool.exists_bool]
    exact ⟨_, h1, fun p => (h2 p).trans (σ.mem_marks_surface).symm, by
      show [(σ.spot.colour, true), (σ.spot.colour, false)] = _
      rw [hσ]⟩
  obtain ⟨n, g, hg, hn⟩ := exists_spansBeside_count d hD hZ h σ.surface hconn hb _ hl
    ⟨_, List.mem_cons_self .., ⟨Iso.refl _⟩⟩
  exact ⟨n, _, (hcap.comp (κ := fun _ => Fin n) fun _ => hg).reindex
    (Equiv.uniqueSigma (α := Unit) fun _ => Fin n).symm, hn⟩

end DefectTQFT.RT

end
