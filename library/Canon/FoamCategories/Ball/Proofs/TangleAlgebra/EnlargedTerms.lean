/-
A piece in a disc is a piece in every larger disc.
-/
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.Completions
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.Sandwich
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.StandardLaws
import Canon.Lemmas.FloerLinks.TangleMaps.InnerDots
import Canon.Lemmas.FloerLinks.TangleMaps.Realisations

/-!
# Pieces in larger discs

A realised piece is put between product foams and realised with standard walls.  What the new
foam has over a larger disc is then told by the piece and the segments of the bottom web in that
disc, so it is one piece for all completions of two tangles there, with the map of the first.

## Main definitions

* `FloerLinks.TangleMaps.enlargedTerm`: the piece in the larger disc.

## Main results

* `FloerLinks.TangleMaps.exists_isRealizedBy_enlargedTerm`: it is realised with the same map,
  by a foam with the points of the sandwich.
-/

noncomputable section

open GlFoam GlFoam.Triangulation FoamCat Set FloerLinks.OneLine

namespace FloerLinks.TangleMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {Γ Γ' Δ Δ' : PlaneWeb} {U U' : Set (ℝ × ℝ)}

/-- The pieces with the standard walls over the segments in the larger set that leave the
smaller. -/
def enlargedPieces (U' U : Set (ℝ × ℝ)) (P : Set ((Fin 3 → (ℝ × ℝ) × ℝ) × ℕ)) (Γ : PlaneWeb) :
    Set ((Fin 3 → (ℝ × ℝ) × ℝ) × ℕ) :=
  P ∪ ⋃ s ∈ {s ∈ innerSegments U Γ | s.1 ∉ U' ∨ s.2.1 ∉ U'}, wallPieces P (1 / 12) (1 / 24) s

/-- The piece between product foams in the larger set, with standard walls. -/
def enlargedTerm (U' U : Set (ℝ × ℝ)) (Γ Γ' : PlaneWeb) (T : LocalTerm N) : LocalTerm N :=
  ((sandwichTerm U' Γ Γ' (innerTerm U' T)).coeff,
    enlargedPieces U' U (sandwichTerm U' Γ Γ' (innerTerm U' T)).pieces Γ,
    (sandwichTerm U' Γ Γ' (innerTerm U' T)).dots)

/-- The coefficient is kept. -/
theorem enlargedTerm_coeff (U' U : Set (ℝ × ℝ)) (Γ Γ' : PlaneWeb) (T : LocalTerm N) :
    (enlargedTerm U' U Γ Γ' T).coeff = T.coeff :=
  (sandwichTerm_coeff _).trans (innerTerm_coeff T)

/-- The segments in a smaller set are those of the larger with both ends there. -/
theorem innerSegments_shrink (hsub : U' ⊆ U) (Γ : PlaneWeb) :
    innerSegments U' Γ = {s ∈ innerSegments U Γ | s.1 ∈ U' ∧ s.2.1 ∈ U'} := by
  ext s
  constructor
  · rintro ⟨e, h₁, h₂, rfl⟩
    exact ⟨⟨e, hsub h₁, hsub h₂, rfl⟩, h₁, h₂⟩
  · rintro ⟨⟨e, -, -, rfl⟩, h₁, h₂⟩
    exact ⟨e, h₁, h₂, rfl⟩

/-- **A realised piece is realised in a larger set with the same map**, by the piece of any two
webs that are the same in the larger set; the foam is walls outside and has the points of the piece
between the two products. -/
theorem exists_isRealizedBy_enlargedTerm (hU : StrictConvex ℝ U) (hU' : StrictConvex ℝ U')
    (hU'c : IsClosed U') (hsub : U' ⊆ U) (hΓU : IsArcEnd U Γ) (hΓ : IsArcEnd U' Γ)
    (hΓ' : IsArcEnd U' Γ') (hcΓ : IsClearOutside U' Γ) (hcΓ' : IsClearOutside U' Γ')
    (hcΔ : IsClearOutside U' Δ) (hcΔ' : IsClearOutside U' Δ')
    (hin : innerSegments U Γ = innerSegments U Δ) (hin' : innerSegments U Γ' = innerSegments U Δ')
    (hout : outerSegments U' Γ = outerSegments U' Γ') {T : LocalTerm N}
    {W : FoamBetween Γ Γ'} (hT : T.IsRealizedBy U' W) :
    ∃ V : FoamBetween Γ Γ', (enlargedTerm U' U Δ Δ' T).IsRealizedBy U V ∧
      StateSpace.foamMap N ℤ V = StateSpace.foamMap N ℤ W ∧ IsWallsOutside U V ∧
      foamSupport V = foamSupport (sandwichFoam W) := by
  classical
  have hTi := isRealizedBy_innerTerm hU' hT
  set S := sandwichTerm U' Γ Γ' (innerTerm U' T) with hS
  have hSW : S.IsRealizedBy U' (sandwichFoam W) :=
    isRealizedBy_sandwich hU'.convex hcΓ hcΓ' hout hTi (hasInnerDots_innerTerm U' T)
  have hfr := wallFrame_sandwich hU' hU'c hΓ hΓ' hout hSW
  obtain ⟨V, hV, hall⟩ := hfr.exists_standardWalls
    (fun e he z hz _ => sandwich_middle W hout he hz) hSW
  suffices key : (enlargedTerm U' U Δ Δ' T).IsRealizedBy U V ∧ IsWallsOutside U V from
    ⟨V, key.1, by rw [← foamMap_eq_of_isRealizedBy hU' hU'c hSW hV, foamMap_sandwich], key.2,
      (RootValue.foamSupport_of_isRealizedBy hU' hV).trans
        (RootValue.foamSupport_of_isRealizedBy hU' hSW).symm⟩
  have hSD : sandwichTerm U' Δ Δ' (innerTerm U' T) = S :=
    (sandwichTerm_congr hcΓ hcΔ hcΓ' hcΔ'
      (by rw [innerSegments_shrink hsub, innerSegments_shrink hsub, hin])
      (by rw [innerSegments_shrink hsub, innerSegments_shrink hsub, hin']) _).symm
  simp only [enlargedTerm, hSD]
  have hSp : S.pieces = localPieces U' (sandwichFoam W) := hSW.1
  rw [← hSp] at hall
  -- a standard wall in the larger set is over a segment there
  have hinside : ∀ (e : {e : Fin Γ.numEdges // Γ.tail e ∉ U' ∨ Γ.head e ∉ U'}) v,
      v ∈ wallTriangles S.pieces (1 / 12) (1 / 24) (Γ.tail e.1) (Γ.head e.1) →
      (∀ i, (v i).1 ∈ segment ℝ (Γ.tail e.1) (Γ.head e.1)) ∧
        ((∀ i, (v i).1 ∈ U) ↔ Γ.tail e.1 ∈ U ∧ Γ.head e.1 ∈ U) := by
    intro e v hv
    obtain ⟨l, s, hs, rfl⟩ := mem_iUnion.1 hv
    rw [hSp] at hs
    let c : FanCell U' (sandwichFoam W) (1 / 12) (1 / 24) := ⟨(e, l), s, hs⟩
    have hv : wallTriangle (1 / 12) (1 / 24) (Γ.tail e.1) (Γ.head e.1) l s =
        cellVertex U' (sandwichFoam W) (1 / 12) (1 / 24) c := rfl
    have hseg : ∀ i, (cellVertex U' (sandwichFoam W) (1 / 12) (1 / 24) c i).1 ∈
        segment ℝ (Γ.tail e.1) (Γ.head e.1) := fun i =>
      (hfr.cell_mem_box c (subset_convexHull ℝ _ (mem_range_self i))).1
    rw [hv]
    refine ⟨hseg, fun hall => ?_, fun hb i => hU.convex.segment_subset hb.1 hb.2 (hseg i)⟩
    by_contra hout
    rw [not_and_or] at hout
    obtain ⟨g₁, g₂⟩ := Γ.segmentMiddle_ne e.1
    have q := eq_of_mem_outer hU hΓU hout (hseg 0) (hall 0) (hseg 2) (hall 2)
    rw [WallFrame.cell_centre] at q
    change (c.2.1.1).1 = Γ.segmentMiddle e.1 at q
    rcases (hfr.cell_rim_fst c).1 with r | r <;> change (c.2.1.1).1 = _ at r
    · exact g₁ (q.symm.trans r)
    · exact g₂ (q.symm.trans r)
  have hlocal : ∀ t, ((∀ i, (V.vertex t i).1 ∈ U) →
      (V.vertex t, V.thickness (V.toFoam.facet t)) ∈ enlargedPieces U' U S.pieces Δ) ∧
      ((∃ i, (V.vertex t i).1 ∉ U) → ∃ e, (Γ.tail e ∉ U ∨ Γ.head e ∉ U) ∧
        ∀ i, (V.vertex t i).1 ∈ segment ℝ (Γ.tail e) (Γ.head e)) := by
    intro t
    have hmem : (V.vertex t, V.thickness (V.toFoam.facet t)) ∈ localPieces univ V :=
      ⟨t, 0, fun _ => trivial, funext fun i => by rw [add_zero], rfl⟩
    rw [hall] at hmem
    rcases hmem with hp | hp
    · refine ⟨fun _ => .inl hp, fun ⟨i, hi⟩ => ?_⟩
      rw [hSp] at hp
      obtain ⟨u, r, hu, e, -⟩ := hp
      have e' : V.vertex t i = (sandwichFoam W).vertex u (i + r) := congrFun e i
      exact absurd (e' ▸ hsub (hu (i + r))) hi
    obtain ⟨e, he, e', v, hv, r, hr⟩ := mem_iUnion₂.1 hp
    obtain ⟨hseg, hiff⟩ := hinside ⟨e, he⟩ v hv
    have hr' : ∀ i, V.vertex t i = v (i + r) := congrFun hr
    refine ⟨fun hin₀ => .inr (mem_iUnion₂.2 ⟨(Γ.tail e, Γ.head e, Γ.thickness e), ⟨?_, he⟩,
      e', v, hv, r, hr⟩), fun ⟨i, hi⟩ => ⟨e, ?_, fun i => by rw [hr']; exact hseg _⟩⟩
    · rw [← hin]
      have := hiff.1 fun i => by rw [← sub_add_cancel i r, ← hr']; exact hin₀ _
      exact ⟨e, this.1, this.2, rfl⟩
    · rw [← not_and_or]
      exact fun hb => hi (by rw [hr']; exact hiff.2 hb _)
  obtain ⟨hVp, hVw, hVc, hVd, hdots⟩ := hV
  have hwalls : IsWallsOutside U V := by
    refine ⟨fun t ht => ?_, fun x hx => hVc ⟨⟨hx.1.1, fun h => hx.1.2 (hsub h)⟩, hx.2⟩⟩
    obtain ⟨e, he, hseg⟩ := (hlocal t).2 ht
    intro x hx
    have hx₁ : x.1 ∈ segment ℝ (Γ.tail e) (Γ.head e) :=
      convexHull_min (t := Prod.fst ⁻¹' _) (range_subset_iff.2 hseg)
        ((convex_segment _ _).linear_preimage (LinearMap.fst ℝ (ℝ × ℝ) ℝ)) hx
    have hx₂ : x.2 ∈ Icc (0 : ℝ) 1 :=
      convexHull_min (t := Prod.snd ⁻¹' _) (range_subset_iff.2 fun i => V.height_mem t i)
        ((convex_Icc _ _).linear_preimage (LinearMap.snd ℝ (ℝ × ℝ) ℝ)) hx
    exact ⟨⟨mem_iUnion₂.2 ⟨_, ⟨e, he, rfl⟩, hx₁⟩, hΓU.notMem_interior he hx₁⟩, hx₂⟩
  refine ⟨⟨?_, fun t ht => (hwalls.subset_walls t ht).trans (prod_mono (sdiff_subset_sdiff_left
      (iUnion₂_subset fun _ ⟨e, _, hs⟩ => hs ▸ subset_iUnion
        (fun e => segment ℝ (Γ.tail e) (Γ.head e)) e)) subset_rfl),
    hwalls.walls_subset, fun d hd => interior_mono hsub (hVd d hd), hdots⟩, hwalls⟩
  show enlargedPieces U' U S.pieces Δ = localPieces U V
  ext ⟨v, m⟩
  constructor
  · rintro (hp | hp)
    · rw [hVp] at hp
      obtain ⟨u, r, hu, e, e'⟩ := hp
      exact ⟨u, r, fun i => hsub (hu i), e, e'⟩
    · obtain ⟨s, ⟨hsin, hs⟩, e', w, hw, r, hr⟩ := mem_iUnion₂.1 hp
      rw [← hin] at hsin
      obtain ⟨e, h₁, h₂, rfl⟩ := hsin
      have hmem : (v, m) ∈ localPieces univ V := by
        rw [hall]
        exact .inr (mem_iUnion₂.2 ⟨e, hs, e', w, hw, r, hr⟩)
      obtain ⟨t, r', -, et, et'⟩ := hmem
      change v = (fun k => w (k + r)) at hr
      change v = (fun i => V.vertex t (i + r')) at et
      refine ⟨t, r', fun i => ?_, et, et'⟩
      have := congrFun (et.symm.trans hr) (i - r')
      simp only [sub_add_cancel] at this
      rw [this]
      exact (hinside ⟨e, hs⟩ w hw).2.2 ⟨h₁, h₂⟩ _
  · rintro ⟨t, r, ht, e, e'⟩
    change v = (fun i => V.vertex t (i + r)) at e
    change m = _ at e'
    subst e e'
    rcases (hlocal t).1 ht with hp | hp
    · rw [hSp] at hp
      obtain ⟨u, q, hu, eq, eq'⟩ := hp
      refine .inl ?_
      rw [hSp]
      exact ⟨u, r + q, hu, funext fun i => by
        rw [← add_assoc]; exact congrFun eq (i + r), eq'⟩
    · obtain ⟨s, hs, e', w, hw, q, hq⟩ := mem_iUnion₂.1 hp
      exact .inr (mem_iUnion₂.2 ⟨s, hs, e', w, hw, r + q, funext fun i => by
        rw [← add_assoc]; exact congrFun hq (i + r)⟩)

end FloerLinks.TangleMaps

end
