/-
Labels of the points off the line of a band by the sides of their parts.
-/
import Canon.Bridge.Proofs.AnnulusLemma.LinePotential

/-!
# The side of a point off the line

A set of parts that has one side along every other lift of the band and along every lift of the
neighbourhood of the region labels all points over the boundary off the line, constantly on paths
there, and the translates of a point have the labels of the translates of one part.

## Main results

* `AnnulusLemma.IsLineSetting.exists_label`: the label.
-/

open Set Topology Geometry Filter
open Canon (manifoldBoundary Piece)
open scoped Manifold Classical

noncomputable section

namespace AnnulusLemma

variable {M T E : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E] [T2Space M]
  {p : T → M} {K : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E}
  {η : Circle × ℝ → M} {L : C(ℝ × ℝ, T)} {δ : Canon.deckTransformations p} {k : ℤ}
  {R Rp D : Set M} {y₀ : T} {γ : Path y₀ ((δ ^ k) • y₀)}
  (hS : IsLineSetting p K ρ coord η L δ k R Rp D γ)

include hS

/-- The points over the boundary off the line of the band. -/
theorem IsLineSetting.exists_label {Z : Set (Piece (p (L 0)) D)}
    (hband : ∀ (x x' : T) (hx : p x ∈ D) (hx' : p x' ∈ D), x ∉ range L →
      JoinedIn (p ⁻¹' range η) x x' →
        (hS.piece.universal.pieceAt (L 0) D x hx ∈ Z ↔
          hS.piece.universal.pieceAt (L 0) D x' hx' ∈ Z))
    (hregion : ∀ (x x' : T) (hx : p x ∈ D) (hx' : p x' ∈ D), JoinedIn (p ⁻¹' Rp) x x' →
        (hS.piece.universal.pieceAt (L 0) D x hx ∈ Z ↔
          hS.piece.universal.pieceAt (L 0) D x' hx' ∈ Z))
    (hmeet : ∀ x, p x ∈ Rp → ∃ x', p x' ∈ D ∧ JoinedIn (p ⁻¹' Rp) x x') :
    ∃ lab : T → Prop,
      (∀ (x : T) (hx : p x ∈ D), lab x ↔ hS.piece.universal.pieceAt (L 0) D x hx ∈ Z) ∧
      (∀ x x', JoinedIn {w | p w ∈ manifoldBoundary 3 M ∧ ∀ s, L (s, 0) ≠ w} x x' →
        (lab x ↔ lab x')) ∧
      ∀ x, p x ∈ manifoldBoundary 3 M → ∃ w, ∀ ε : Canon.deckTransformations p,
        (∀ s, L (s, 0) ≠ ε • x) → (lab (ε • x) ↔ hS.piece.universal.deckLoop (L 0) ε • w ∈ Z) := by
  have := TorusTheorem.locallyPathConnectedSpace_cover hS.piece
  have := hS.piece.universal.simplyConnectedSpace
  have cov := hS.piece.universal.isCoveringMap
  have hRD : ∀ {x}, p x ∈ manifoldBoundary 3 M → p x ∉ D → p x ∈ Rp ∨
      ∃ c : Circle × ℝ, c.2 = 0 ∧ η c = p x := fun {x} hx hD => by
    by_contra! h
    refine hD (hS.eq_diff.symm ▸ ⟨hx, ?_⟩)
    rintro (hR | ⟨c, hc, he⟩)
    exacts [h.1 (hS.region_subset hR), h.2 c hc he]
  have hcore : ∀ {x : T} {c : Circle × ℝ}, c.2 = 0 → η c = p x → x ∈ range L →
      ∃ s, L (s, 0) = x := fun {x c} hc he ⟨c', hc'⟩ => by
    have e : c = bandCover c' := hS.isEmbedding.injective (by rw [he, ← hc', hS.lift])
    subst e
    exact ⟨c'.1, by rw [← hc']; exact congrArg L (Prod.ext rfl (Eq.symm hc))⟩
  let lab : T → Prop := fun x =>
    if hx : p x ∈ D then hS.piece.universal.pieceAt (L 0) D x hx ∈ Z
    else if p x ∈ Rp then ∃ x', ∃ h : p x' ∈ D, JoinedIn (p ⁻¹' Rp) x x' ∧
      hS.piece.universal.pieceAt (L 0) D x' h ∈ Z
    else ∃ x', ∃ h : p x' ∈ D, JoinedIn (p ⁻¹' range η) x x' ∧
      hS.piece.universal.pieceAt (L 0) D x' h ∈ Z
  have hlabD : ∀ (x : T) (hx : p x ∈ D),
      lab x ↔ hS.piece.universal.pieceAt (L 0) D x hx ∈ Z := fun x hx => by
    simp only [lab, dif_pos hx]
  have hlabR : ∀ (x x' : T) (hx' : p x' ∈ D), JoinedIn (p ⁻¹' Rp) x x' →
      (lab x ↔ hS.piece.universal.pieceAt (L 0) D x' hx' ∈ Z) := fun x x' hx' hj => by
    by_cases hx : p x ∈ D
    · exact (hlabD x hx).trans (hregion x x' hx hx' hj)
    · simp only [lab, dif_neg hx, if_pos (show p x ∈ Rp from hj.source_mem)]
      exact ⟨fun ⟨x'', h'', hj', hz⟩ => (hregion x'' x' h'' hx' (hj'.symm.trans hj)).1 hz,
        fun hz => ⟨x', hx', hj, hz⟩⟩
  have hlabB : ∀ (x x' : T) (hx' : p x' ∈ D), JoinedIn (p ⁻¹' range η) x x' → x ∉ range L →
      (lab x ↔ hS.piece.universal.pieceAt (L 0) D x' hx' ∈ Z) := fun x x' hx' hj hL => by
    by_cases hx : p x ∈ D
    · exact (hlabD x hx).trans (hband x x' hx hx' hL hj)
    · have hxR : p x ∉ Rp := fun h => hS.disjoint.le_bot ⟨hj.source_mem, h⟩
      simp only [lab, dif_neg hx, if_neg hxR]
      refine ⟨?_, fun hz => ⟨x', hx', hj, hz⟩⟩
      rintro ⟨x'', h'', hj', hz⟩
      refine (hband x'' x' h'' hx' (fun ⟨c, hc⟩ => hL ?_) (hj'.symm.trans hj)).1 hz
      exact mem_range_bandLift hS.piece.universal hS.isEmbedding hS.lift (z := c)
        (hc.symm ▸ hj'.symm)
  -- every lift of the band has a point over the region
  have hbandD : ∀ x, p x ∈ range η → ∃ x', p x' ∈ D ∧ JoinedIn (p ⁻¹' range η) x x' := by
    rintro x ⟨c, hc⟩
    obtain ⟨s, hs⟩ := Circle.exp_surjective c.1
    obtain ⟨ε, hε⟩ := Canon.exists_deckTransformation_apply_eq cov
      (show p x = p (L (s, c.2)) by
        rw [← hc, hS.lift]; exact congrArg η (Prod.ext hs.symm rfl))
    refine ⟨ε • L (0, 1), ?_, hε ▸ joinedIn_smul ε (hS.joinedIn_bandLift _ _)⟩
    rw [show p (ε • L (0, 1)) = p (L (0, 1)) from ε.2 _]
    exact (hS.bandLift_mem_part (c := (0, 1)) (by norm_num)).1
  refine ⟨lab, hlabD, fun x x' hj => ?_, fun x hx => ?_⟩
  · obtain ⟨Γ, hΓ⟩ := hj
    have : LocallyPathConnectedSpace unitInterval :=
      Convex.locallyPathConnectedSpace ℝ (convex_Icc 0 1)
    have hnear : ∀ (A : Set M) (u₀ : unitInterval), p (Γ u₀) ∈ A →
        IsOpen (Subtype.val ⁻¹' A : Set (manifoldBoundary 3 M)) →
        ∀ᶠ u' in 𝓝 u₀, JoinedIn (p ⁻¹' A) (Γ u₀) (Γ u') := fun A u hu hA => by
      obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.1 hA
      have hmem : ∀ w, p (Γ w) ∈ U ↔ p (Γ w) ∈ A := fun w =>
        Set.ext_iff.1 hUeq ⟨p (Γ w), (hΓ w).1⟩
      filter_upwards [((((hU.preimage cov.continuous).preimage Γ.continuous)).pathComponentIn
        u).mem_nhds (mem_pathComponentIn_self ((hmem u).2 hu))] with u' hu'
      exact ⟨hu'.somePath.map Γ.continuous, fun w => (hmem _).1 (hu'.somePath_mem w)⟩
    have hDo : IsOpen (Subtype.val ⁻¹' D : Set (manifoldBoundary 3 M)) := by
      have hc : IsCompact (η '' {z | z.2 = 0}) := by
        have e : ({z | z.2 = 0} : Set (Circle × ℝ)) = univ ×ˢ {0} := by ext z; simp
        rw [e]
        exact (isCompact_univ.prod isCompact_singleton).image hS.isEmbedding.continuous
      have e : (Subtype.val ⁻¹' D : Set (manifoldBoundary 3 M)) =
          (Subtype.val ⁻¹' (R ∪ η '' {z | z.2 = 0}))ᶜ := by
        ext b; simp [hS.eq_diff]
      rw [e]
      exact ((hS.isCompact_region.union hc).isClosed.preimage continuous_subtype_val).isOpen_compl
    have hl : IsLocallyConstant fun u => lab (Γ u) :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun u => by
        by_cases hD : p (Γ u) ∈ D
        · filter_upwards [hnear D u hD hDo] with u' hu'
          refine propext ?_
          rw [hlabD _ hu'.target_mem, hlabD _ hD,
            (hS.piece.universal.pieceAt_eq_iff (L 0) hD hu'.target_mem).2 hu']
        by_cases hR : p (Γ u) ∈ Rp
        · have hRo : IsOpen (Subtype.val ⁻¹' Rp : Set (manifoldBoundary 3 M)) := hS.isOpen_nbhd
          obtain ⟨x'', hx'', hj''⟩ := hmeet _ hR
          filter_upwards [hnear Rp u hR hRo] with u' hu'
          exact propext ((hlabR _ _ hx'' (hu'.symm.trans hj'')).trans (hlabR _ _ hx'' hj'').symm)
        obtain ⟨c, hc, he⟩ := (hRD (hΓ u).1 hD).resolve_left hR
        have hL : Γ u ∉ range L := fun h => by
          obtain ⟨s, hs⟩ := hcore hc he h
          exact (hΓ u).2 s hs
        have hb : p (Γ u) ∈ range η := ⟨c, he⟩
        obtain ⟨x'', hx'', hj''⟩ := hbandD _ hb
        filter_upwards [hnear (range η) u hb hS.isOpen_band] with u' hu'
        refine propext ((hlabB _ _ hx'' (hu'.symm.trans hj'') fun ⟨c', hc'⟩ => hL ?_).trans
          (hlabB _ _ hx'' hj'' hL).symm)
        exact mem_range_bandLift hS.piece.universal hS.isEmbedding hS.lift (z := c')
          (hc'.symm ▸ hu'.symm)
    exact iff_of_eq (by simpa using hl.apply_eq_of_preconnectedSpace 0 1)
  · have hpε : ∀ (ε : Canon.deckTransformations p) (y : T), p (ε • y) = p y := fun ε y => ε.2 y
    have htr : ∀ (ε : Canon.deckTransformations p) (y : T) (hy : p y ∈ D),
        hS.piece.universal.pieceAt (L 0) D (ε • y) ((hpε ε y).symm ▸ hy) =
          hS.piece.universal.deckLoop (L 0) ε • hS.piece.universal.pieceAt (L 0) D y hy :=
      fun ε y hy => TorusTheorem.pieceAt_smul hS.piece.universal (L 0) ε hy
    by_cases hD : p x ∈ D
    · exact ⟨hS.piece.universal.pieceAt (L 0) D x hD, fun ε _ =>
        (hlabD _ ((hpε ε x).symm ▸ hD)).trans (iff_of_eq (by rw [htr]))⟩
    rcases hRD hx hD with hR | ⟨c, hc, he⟩
    · obtain ⟨x', hx', hj⟩ := hmeet x hR
      exact ⟨hS.piece.universal.pieceAt (L 0) D x' hx', fun ε _ =>
        (hlabR _ (ε • x') ((hpε ε x').symm ▸ hx') (joinedIn_smul ε hj)).trans
          (iff_of_eq (by rw [htr]))⟩
    · obtain ⟨x', hx', hj⟩ := hbandD x ⟨c, he⟩
      refine ⟨hS.piece.universal.pieceAt (L 0) D x' hx', fun ε hε => ((hlabB _ (ε • x') ((hpε ε x').symm ▸ hx') (joinedIn_smul ε hj)
        fun h => ?_).trans (iff_of_eq (by rw [htr])))⟩
      obtain ⟨s, hs⟩ := hcore hc (he.trans (hpε ε x).symm) h
      exact hε s hs

end AnnulusLemma
