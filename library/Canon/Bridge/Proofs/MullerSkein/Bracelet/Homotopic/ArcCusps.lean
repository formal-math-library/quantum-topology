/-
Cusps at the ends of lifted arcs, as invariants of arc homotopy.
-/
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Homotopic.Letters
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.CornerTurns
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FanWalk
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.EdgeLinkValue.SlideCusps
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.ArcPartition

/-!
# The cusp pairs of an arc and of the slid arc

A lift of an arc between marked points to the covering that reads the word of crossed edges has a
cusp at each end.  A lift of a path between boundary edges has at each end the cusp that follows
its boundary side on its sheet.  For an arc and its slid arc these are the same pairs of cusps;
they do not change under homotopy, and for a path through the faces they give its word up to
inversion, hence its numbers of crossings.

## Main definitions

* `Canon.IdealTriangulation.arcCusps`: the cusp pairs of the lifts of an arc.
* `Canon.IdealTriangulation.endCusps`: the cusp pairs of a path between boundary edges.

## Main results

* `Canon.MarkedSurface.ShiftBoxes.endCusps_slideCurve`
* `Canon.IdealTriangulation.CrossesAlong.count_eq_of_mem_endCusps`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold unitInterval

namespace Canon

open Skein MarkedSurface

namespace IdealTriangulation

variable {S : MarkedSurface} {T : IdealTriangulation S}

/-- The first corner after a boundary side, on a sheet, determines the side and the sheet. -/
lemma eq_of_cuspMk_succ_eq {s s' : Fin T.numFaces × Fin 3}
    (hs : (T.edge (T.side s.1 s.2)).IsBoundary) (hs' : (T.edge (T.side s'.1 s'.2)).IsBoundary)
    {x y : FreeGroup (Fin T.numEdges)}
    (h : T.cuspMk T.freeSheets s'.1 (s'.2 + 1) y = T.cuspMk T.freeSheets s.1 (s.2 + 1) x) :
    s' = s ∧ y = x := by
  obtain ⟨H, ⟨u₁, u₂⟩, hw, rfl, hu, rfl⟩ := exists_cornerWalk_of_cuspMk_eq (d := true) hs
    (show T.cuspMk T.freeSheets s'.1 (s'.2 + 1) y =
      T.cuspMk T.freeSheets s.1 (cornerVertex true s) x from h)
  obtain rfl : u₂ = s'.2 := by simpa [cornerVertex] using hu
  obtain ⟨rfl, hus⟩ := hw.eq_nil_of_isBoundary hs'
  exact ⟨hus, by simp [sidesWord, ← FreeGroup.one_eq_mk]⟩

/-- The word of a path through the faces has one letter for each crossed side. -/
lemma CrossesTo.letterCount_sidesWord {c : Fin T.numFaces × Fin 3 → ℕ}
    {s t : Fin T.numFaces × Fin 3} {H : List (Fin T.numFaces × Fin 3)}
    (h : T.CrossesTo c s H t) (i : Fin T.numEdges) :
    FreeGroup.letterCount i (T.sidesWord H) = (H.map fun p => T.side p.1 p.2).count i := by
  have hred : FreeGroup.IsReduced (H.reverse.map T.exitLetter) := by
    rw [List.map_reverse, FreeGroup.IsReduced, List.isChain_reverse]
    exact h.isReduced.imp fun a b hab e => (hab e.symm).symm
  rw [sidesWord, FreeGroup.letterCount_mk hred, List.map_reverse, List.map_reverse,
    List.count_reverse, List.map_map]
  rfl

variable [TopologicalSpace (FreeGroup (Fin T.numEdges))]
  [DiscreteTopology (FreeGroup (Fin T.numEdges))]

variable (T) in
/-- The pairs of cusps at the ends of the lifts of an open arc between marked points. -/
def arcCusps (γ : ℝ → S.carrier) : Set (Sym2 (T.Cusp T.freeSheets)) :=
  {z | ∃ G c c', T.LiftJoins T.freeSheets γ G c c' ∧ z = s(c, c')}

variable (T) in
/-- The pairs of cusps that follow the boundary sides at the ends of the lifts of a path, each on
the sheet of the end. -/
def endCusps (γ : ℝ → S.carrier) : Set (Sym2 (T.Cusp T.freeSheets)) :=
  {z | ∃ (G : ℝ → T.CrossingSpace T.freeSheets) (s t : Fin T.numFaces × Fin 3),
    ContinuousOn G (Icc 0 1) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, (T.crossingProj T.freeSheets (G u)).1 = γ u) ∧
    (T.edge (T.side s.1 s.2)).IsBoundary ∧ (T.edge (T.side t.1 t.2)).IsBoundary ∧
    γ 0 ∈ (T.edge (T.side s.1 s.2)).inner ∧ γ 1 ∈ (T.edge (T.side t.1 t.2)).inner ∧
    z = s(T.cuspMk T.freeSheets s.1 (s.2 + 1) (T.sheet T.freeSheets (.inr (T.side s.1 s.2)) (G 0)),
      T.cuspMk T.freeSheets t.1 (t.2 + 1)
        (T.sheet T.freeSheets (.inr (T.side t.1 t.2)) (G 1)))}

variable {γ γ' : ℝ → S.carrier}

/-- Arc homotopic arcs have the same cusp pairs. -/
lemma arcCusps_eq_of_isArcHomotopic (h₀ : γ 0 ∈ S.marked) (h₁ : γ 1 ∈ S.marked)
    (h : IsArcHomotopic γ γ') : T.arcCusps γ = T.arcCusps γ' := by
  suffices key : ∀ {γ γ' : ℝ → S.carrier}, γ 0 ∈ S.marked → γ 1 ∈ S.marked →
      IsArcHomotopic γ γ' → T.arcCusps γ ⊆ T.arcCusps γ' by
    obtain ⟨e₀, e₁⟩ := h.apply_zero_one
    exact Subset.antisymm (key h₀ h₁ h) (key (e₀ ▸ h₀) (e₁ ▸ h₁) h.symm)
  rintro γ γ' h₀ h₁ ⟨H, hc, g₀, g₁, he, hm⟩ z ⟨G, c, c', hG, rfl⟩
  obtain ⟨d, d', G', hd, hd'⟩ := exists_lift_family (T := T) (w := T.freeSheets)
    (H := fun p => H ((p.1 : ℝ), p.2)) (hc.comp (by fun_prop) fun p hp => ⟨p.1.2, hp.2⟩)
    h₀ h₁ (fun r => (he r r.2).1) (fun r => (he r r.2).2) (fun r u hu => hm r r.2 u hu) hG.1
    (fun u hu => (hG.2.1 u hu).trans (g₀ u (Ioo_subset_Icc_self hu)).symm)
  obtain ⟨rfl, rfl⟩ := (hd.congr fun u hu => g₀ u (Ioo_subset_Icc_self hu)).unique hG
  exact ⟨G', _, _, hd'.congr fun u hu => g₁ u (Ioo_subset_Icc_self hu), rfl⟩

/-- A reparametrisation of the open arc keeps the cusp pairs. -/
lemma arcCusps_subset_of_eqOn_comp {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    (hgI : MapsTo g (Ioo 0 1) (Ioo 0 1)) (hends : g 0 = 0 ∧ g 1 = 1 ∨ g 0 = 1 ∧ g 1 = 0)
    (he : EqOn (γ ∘ g) γ' (Ioo 0 1)) : T.arcCusps γ ⊆ T.arcCusps γ' := by
  rintro z ⟨G, c, c', hG, rfl⟩
  rcases hends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
  · exact ⟨_, _, _, ((hG.reparam hg hgI).1 e₀ e₁).congr he, rfl⟩
  · exact ⟨_, _, _, ((hG.reparam hg hgI).2 e₀ e₁).congr he, Sym2.eq_swap⟩

/-- Paths that agree on the unit interval have the same cusp pairs. -/
lemma endCusps_congr (e : EqOn γ γ' (Icc 0 1)) : T.endCusps γ = T.endCusps γ' := by
  suffices key : ∀ {γ γ' : ℝ → S.carrier}, EqOn γ γ' (Icc 0 1) →
      T.endCusps γ ⊆ T.endCusps γ' from Subset.antisymm (key e) (key e.symm)
  rintro γ γ' e z ⟨G, s, t, hG, hp, hs, ht, h₀, h₁, rfl⟩
  exact ⟨G, s, t, hG, fun u hu => (hp u hu).trans (e hu), hs, ht,
    e (left_mem_Icc.2 zero_le_one) ▸ h₀, e (right_mem_Icc.2 zero_le_one) ▸ h₁, rfl⟩

/-- A path and the reversed path have the same cusp pairs. -/
lemma endCusps_reverse : T.endCusps (fun u => γ (1 - u)) = T.endCusps γ := by
  suffices key : ∀ γ : ℝ → S.carrier, T.endCusps γ ⊆ T.endCusps fun u => γ (1 - u) by
    refine Subset.antisymm ?_ (key γ)
    simpa [sub_sub_cancel] using key fun u => γ (1 - u)
  rintro γ z ⟨G, s, t, hG, hp, hs, ht, h₀, h₁, rfl⟩
  have hm : MapsTo (fun u : ℝ => 1 - u) (Icc 0 1) (Icc 0 1) :=
    fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
  exact ⟨fun u => G (1 - u), t, s, hG.comp (by fun_prop) hm, fun u hu => hp _ (hm hu), ht, hs,
    by simpa using h₁, by simpa using h₀, by simp⟩

/-- A homotopy with the ends in the boundary keeps the cusp pairs. -/
lemma endCusps_eq_of_family {H : ℝ × ℝ → S.carrier}
    (hH : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1))
    (hm : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, H x ∉ S.marked)
    (hb : ∀ l ∈ Icc (0 : ℝ) 1, H (l, 0) ∈ S.boundary ∧ H (l, 1) ∈ S.boundary) :
    T.endCusps (fun u => H (0, u)) = T.endCusps fun u => H (1, u) := by
  suffices key : ∀ {H : ℝ × ℝ → S.carrier}, ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) →
      (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, H x ∉ S.marked) →
      (∀ l ∈ Icc (0 : ℝ) 1, H (l, 0) ∈ S.boundary ∧ H (l, 1) ∈ S.boundary) →
      T.endCusps (fun u => H (0, u)) ⊆ T.endCusps fun u => H (1, u) by
    have hm' : MapsTo (fun x : ℝ × ℝ => (1 - x.1, x.2)) (Icc 0 1 ×ˢ Icc 0 1)
        (Icc 0 1 ×ˢ Icc 0 1) := fun x hx =>
      ⟨⟨by linarith [hx.1.2], by linarith [hx.1.1]⟩, hx.2⟩
    refine Subset.antisymm (key hH hm hb) ?_
    simpa using key (H := fun x => H (1 - x.1, x.2)) (hH.comp (by fun_prop) hm')
      (fun x hx => hm _ (hm' hx)) fun l hl => hb _ ⟨by linarith [hl.2], by linarith [hl.1]⟩
  rintro H hH hm hb z ⟨G, s, t, hG, hp, hs, ht, h₀, h₁, rfl⟩
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by simp
  obtain ⟨L, hLc, hL, hL₀⟩ := exists_lift_on_convex (T := T) (w := T.freeSheets)
    ((convex_Icc 0 1).prod (convex_Icc 0 1)) hH hm h00 (hp 0 (by simp))
  have hline : ∀ l ∈ Icc (0 : ℝ) 1, ContinuousOn (fun u => L (l, u)) (Icc 0 1) := fun l hl =>
    hLc.comp (Continuous.prodMk_right l).continuousOn fun u hu => ⟨hl, hu⟩
  have hGL : EqOn G (fun u => L (0, u)) (Icc 0 1) := by
    refine (T.isCoveringMap_crossingProj T.freeSheets).eqOn_of_comp_eqOn isPreconnected_Icc hG
      (hline 0 (by simp)) (fun u hu => Subtype.ext ?_) (show (0 : ℝ) ∈ _ by simp) hL₀.symm
    exact (hp u hu).trans (hL (0, u) ⟨by simp, hu⟩).symm
  have side : ∀ b : ℝ, b ∈ Icc (0 : ℝ) 1 → (∀ l ∈ Icc (0 : ℝ) 1, H (l, b) ∈ S.boundary) →
      ∀ {k : Fin T.numFaces × Fin 3}, (T.edge (T.side k.1 k.2)).IsBoundary →
      H (0, b) ∈ (T.edge (T.side k.1 k.2)).inner → H (1, b) ∈ (T.edge (T.side k.1 k.2)).inner ∧
        T.sheet T.freeSheets (.inr (T.side k.1 k.2)) (G b) =
          T.sheet T.freeSheets (.inr (T.side k.1 k.2)) (L (1, b)) := by
    intro b hbI hbd k hk hin
    have hproj : ∀ l ∈ Icc (0 : ℝ) 1, (T.crossingProj T.freeSheets (L (l, b))).1 = H (l, b) :=
      fun l hl => hL (l, b) ⟨hl, hbI⟩
    have h := T.sheet_eq_of_mem_boundary isPreconnected_Icc (L := fun l => L (l, b))
      (hLc.comp (Continuous.prodMk_left b).continuousOn fun l hl => ⟨hl, hbI⟩)
      (fun l hl => (hproj l hl).symm ▸ hbd l hl) (x := 0) (y := 1) (by simp) (by simp) hk
      ((hproj 0 (by simp)).symm ▸ hin)
    rw [hGL hbI]
    exact ⟨hproj 1 (by simp) ▸ h.1, h.2⟩
  obtain ⟨hs₁, hse⟩ := side 0 (by simp) (fun l hl => (hb l hl).1) hs h₀
  obtain ⟨ht₁, hte⟩ := side 1 (by simp) (fun l hl => (hb l hl).2) ht h₁
  exact ⟨fun u => L (1, u), s, t, hline 1 (by simp), fun u hu => hL (1, u) ⟨by simp, hu⟩, hs, ht,
    hs₁, ht₁, by rw [hse, hte]⟩

namespace CrossesAlong

variable {c c' : Fin T.numFaces × Fin 3 → ℕ} {s t s' t' : Fin T.numFaces × Fin 3}
  {H H' : List (Fin T.numFaces × Fin 3)}

/-- A path through the faces between boundary sides has the cusp pair of its word. -/
lemma mem_endCusps (h : T.CrossesAlong γ c 0 s H 1 t) (hγ : ContinuousOn γ (Icc 0 1))
    (hm : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∉ S.marked) (hs : (T.edge (T.side s.1 s.2)).IsBoundary)
    (ht : (T.edge (T.side t.1 t.2)).IsBoundary) :
    s(T.cuspMk T.freeSheets s.1 (s.2 + 1) 1,
      T.cuspMk T.freeSheets t.1 (t.2 + 1) (T.sidesWord H)) ∈ T.endCusps γ := by
  obtain ⟨h₀, h₁⟩ := h.ends_mem
  have hchart : (⟨γ 0, hm 0 (by simp)⟩ : S.punctured) ∈ T.chartSet (.inr (T.side s.1 s.2)) :=
    .inl h₀
  obtain ⟨L, hLc, hL, hL₀⟩ := exists_lift_on_convex (T := T) (w := T.freeSheets) (convex_Icc 0 1)
    hγ hm (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
    (congrArg Subtype.val (T.crossingProj_sheetPoint T.freeSheets hchart 1))
  refine ⟨L, s, t, hLc, hL, hs, ht, h₀, h₁, ?_⟩
  rw [h.sheet_eq T hLc hL, hL₀, T.sheet_sheetPoint T.freeSheets hchart,
    T.sideWeight_of_isBoundary hs, T.sideWeight_of_isBoundary ht, inv_one, one_mul, mul_one,
    mul_one]

/-- **Cusp pairs give the numbers of crossings**: two paths through the faces between boundary
sides with a common cusp pair cross every edge equally often. -/
theorem count_eq_of_mem_endCusps (h : T.CrossesAlong γ c 0 s H 1 t)
    (h' : T.CrossesAlong γ' c' 0 s' H' 1 t') (hs : (T.edge (T.side s.1 s.2)).IsBoundary)
    (ht : (T.edge (T.side t.1 t.2)).IsBoundary) (hs' : (T.edge (T.side s'.1 s'.2)).IsBoundary)
    (ht' : (T.edge (T.side t'.1 t'.2)).IsBoundary)
    (hz : s(T.cuspMk T.freeSheets s.1 (s.2 + 1) 1,
      T.cuspMk T.freeSheets t.1 (t.2 + 1) (T.sidesWord H)) ∈ T.endCusps γ')
    (i : Fin T.numEdges) :
    (T.side s.1 s.2 :: H.map (fun p => T.side p.1 p.2) ++ [T.side t.1 t.2]).count i =
      (T.side s'.1 s'.2 :: H'.map (fun p => T.side p.1 p.2) ++ [T.side t'.1 t'.2]).count i := by
  obtain ⟨G, a, b, hG, hp, ha, hb, ha₀, hb₁, hz⟩ := hz
  obtain ⟨h₀, h₁⟩ := h'.ends_mem
  obtain rfl := T.eq_of_isBoundarySide ha ha₀ h₀
  obtain rfl := T.eq_of_isBoundarySide hb hb₁ h₁
  rw [h'.sheet_eq T hG hp, T.sideWeight_of_isBoundary hs', T.sideWeight_of_isBoundary ht',
    inv_one, one_mul, one_mul] at hz
  have key := h.crossesTo.letterCount_sidesWord i
  have key' := h'.crossesTo.letterCount_sidesWord i
  rcases Sym2.eq_iff.1 hz with ⟨e, e'⟩ | ⟨e, e'⟩
  · obtain ⟨rfl, hx⟩ := eq_of_cuspMk_succ_eq hs' hs e
    obtain ⟨rfl, hw⟩ := eq_of_cuspMk_succ_eq ht' ht e'
    rw [← hx, mul_one] at hw
    rw [hw, key'] at key
    simp only [List.count_cons, List.count_append, key]
  · obtain ⟨rfl, hx⟩ := eq_of_cuspMk_succ_eq ht' hs e
    obtain ⟨rfl, hw⟩ := eq_of_cuspMk_succ_eq hs' ht e'
    rw [← hw] at hx
    rw [show T.sidesWord H = (T.sidesWord H')⁻¹ from eq_inv_of_mul_eq_one_right hx.symm,
      FreeGroup.letterCount_inv, key'] at key
    simp only [List.count_cons, List.count_append, List.count_nil, key]
    omega

end CrossesAlong

end IdealTriangulation

namespace MarkedSurface.ShiftBoxes

open IdealTriangulation Skein.Shift

variable {S : MarkedSurface} (B : ShiftBoxes S) {D : CurveDiagram S} {i : Fin D.numCurves}
  {T : IdealTriangulation S}
  [TopologicalSpace (FreeGroup (Fin T.numEdges))] [DiscreteTopology (FreeGroup (Fin T.numEdges))]

/-- The middle third of a slid arc with tails is the slid arc. -/
lemma tailedSlide_eqOn (hi : D.isArc i = true) :
    EqOn (B.tailedSlide D hi) (fun u => B.slideCurve D i (3 * u - 1)) (Icc (1 / 3) (2 / 3)) := by
  intro u hu
  simp only [tailedSlide]
  split_ifs with h h'
  · obtain rfl : u = 1 / 3 := le_antisymm h hu.1
    rw [show (3 : ℝ) * (1 / 3) - 1 = endParam false by norm_num [endParam],
      B.slideCurve_end D hi]
    norm_num [tailPath]
    rfl
  · rfl
  · obtain rfl : u = 2 / 3 := le_antisymm hu.2 (not_lt.1 h')
    rw [show (3 : ℝ) * (2 / 3) - 1 = endParam true by norm_num [endParam],
      B.slideCurve_end D hi]
    norm_num [tailPath]
    rfl

/-- The cusps of a lifted slid arc with tails follow the boundary sides on which the slid arc
ends, on the sheets there. -/
lemma exists_sides_of_liftJoins_tailedSlide (hi : D.isArc i = true)
    {Γ : ℝ → T.CrossingSpace T.freeSheets} {a a' : T.Cusp T.freeSheets}
    (hΓ : T.LiftJoins T.freeSheets (B.tailedSlide D hi) Γ a a') :
    ∃ s t : Fin T.numFaces × Fin 3,
      (T.edge (T.side s.1 s.2)).IsBoundary ∧ (T.edge (T.side t.1 t.2)).IsBoundary ∧
      B.slideCurve D i 0 ∈ (T.edge (T.side s.1 s.2)).inner ∧
      B.slideCurve D i 1 ∈ (T.edge (T.side t.1 t.2)).inner ∧
      a = T.cuspMk T.freeSheets s.1 (s.2 + 1)
        (T.sheet T.freeSheets (.inr (T.side s.1 s.2)) (Γ (1 / 3))) ∧
      a' = T.cuspMk T.freeSheets t.1 (t.2 + 1)
        (T.sheet T.freeSheets (.inr (T.side t.1 t.2)) (Γ (2 / 3))) := by
  -- the cusp of a tail
  have hside : ∀ (e : Bool) {a : T.Cusp T.freeSheets},
      (∀ᶠ r in 𝓝[>] (0 : ℝ), T.HasCusp T.freeSheets (Γ (bif e then 1 - r else r)) a) →
      ∃ s : Fin T.numFaces × Fin 3, (T.edge (T.side s.1 s.2)).IsBoundary ∧
        B.slideCurve D i (endParam e) ∈ (T.edge (T.side s.1 s.2)).inner ∧
        a = T.cuspMk T.freeSheets s.1 (s.2 + 1) (T.sheet T.freeSheets (.inr (T.side s.1 s.2))
          (Γ (bif e then 1 - 1 / 3 else 1 / 3))) := by
    intro e a ha
    set ρ : ℝ → ℝ := fun r => bif e then 1 - r else r
    set p : S.marked := ⟨_, D.isTransverse.end_mem_marked hi e⟩
    set A := B.endCoord p (endVelocity S (D.curve i) e)
    have hA : A ∈ Ioc (0 : ℝ) 2 :=
      ⟨(shiftAngle_mem _).1, (shiftAngle_mem _).2.le.trans (by norm_num)⟩
    have hend : B.slideCurve D i (endParam e) = B.tailPath p A := B.slideCurve_end D hi e
    obtain ⟨s, hs, hmap, htail⟩ := B.exists_side_tailPath p T
    refine ⟨s, hs, hend ▸ hmap hA, ?_⟩
    have hmem : ∀ r ∈ Ioc (0 : ℝ) (1 / 3), 3 * r * A ∈ Ioc (0 : ℝ) 2 := fun r hr =>
      ⟨mul_pos (by linarith [hr.1]) hA.1,
        (mul_le_of_le_one_left hA.1.le (by linarith [hr.2])).trans hA.2⟩
    have hηt : ∀ r ∈ Ioc (0 : ℝ) (1 / 3),
        B.tailedSlide D hi (ρ r) = B.tailPath p (3 * r * A) := by
      intro r hr
      cases e
      · exact if_pos hr.2
      · have h₁ : ¬(1 - r) ≤ (1 / 3 : ℝ) := by linarith [hr.2]
        have h₂ : ¬(1 - r) < (2 / 3 : ℝ) := by linarith [hr.2]
        simp only [tailedSlide, ρ, cond_true, if_neg h₁, if_neg h₂, sub_sub_cancel]
        rfl
    have hρ : MapsTo ρ (Ioc 0 (1 / 3)) (Ioo 0 1) := fun r hr => by
      cases e <;> simp [ρ] <;> constructor <;> linarith [hr.1, hr.2]
    have hproj : ∀ r ∈ Ioc (0 : ℝ) (1 / 3),
        (T.crossingProj T.freeSheets (Γ (ρ r))).1 = B.tailPath p (3 * r * A) := fun r hr =>
      (hΓ.2.1 _ (hρ hr)).trans (hηt r hr)
    have htail' : T.IsTail (fun r => B.tailPath p (3 * r * A)) (𝓝[>] 0) s (s.2 + 1) := by
      have hlim : Tendsto (fun r => 3 * r * A) (𝓝[>] 0) (𝓝[>] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono
          fun r (hr : 0 < r) => mul_pos (by linarith) hA.1⟩
        simpa using ((continuous_id.const_mul (3 : ℝ)).mul_const A).tendsto' 0 0
          (by simp) |>.mono_left nhdsWithin_le_nhds
      exact fun δ hδ => hlim.eventually (htail δ hδ)
    have hev := htail'.eventually_hasCusp (w := T.freeSheets) (G := fun r => Γ (ρ r))
      (a := T.sheet T.freeSheets (.inr (T.side s.1 s.2)) (Γ (ρ (1 / 3)))) (by
        filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by norm_num)] with r hr
        refine ⟨hproj r hr, ?_⟩
        have hρc : Continuous ρ := by cases e <;> simp [ρ] <;> fun_prop
        rw [show T.freeSheets s.1 s.2
            (T.sheet T.freeSheets (.inr (T.side s.1 s.2)) (Γ (ρ (1 / 3)))) =
          T.sheet T.freeSheets (.inr (T.side s.1 s.2)) (Γ (ρ (1 / 3))) by
            simp [freeSheets, T.sideWeight_of_isBoundary hs]]
        refine T.sheet_eq_of_isPreconnected T.freeSheets (c := Sum.inr (T.side s.1 s.2))
          isPreconnected_Ioc (g := fun r => Γ (ρ r))
          (hΓ.1.comp hρc.continuousOn hρ) (fun x hx => Or.inl ?_) hr
          (right_mem_Ioc.2 (by norm_num))
        rw [hproj x hx]
        exact hmap (hmem x hx))
    obtain ⟨r, hr, hr'⟩ := (ha.and hev).exists
    exact cusp_unique hr hr'
  obtain ⟨s, hs, hs₀, rfl⟩ := hside false hΓ.2.2.1
  obtain ⟨t, ht, ht₁, rfl⟩ := hside true (a := a') (by
    have hlim : Tendsto (fun r : ℝ => 1 - r) (𝓝[>] 0) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono
        fun r (hr : 0 < r) => mem_Iio.2 (by linarith)⟩
      exact (Continuous.tendsto' (by fun_prop) 0 1 (by simp)).mono_left nhdsWithin_le_nhds
    exact hlim.eventually hΓ.2.2.2)
  exact ⟨s, t, hs, ht, hs₀, ht₁, rfl, by norm_num⟩

/-- **The slid arc has the cusp pairs of the arc.** -/
theorem endCusps_slideCurve (hi : D.isArc i = true) :
    T.endCusps (B.slideCurve D i) = T.arcCusps (D.curve i) := by
  have hh := B.isArcHomotopic_tailedSlide hi
  obtain ⟨e₀, e₁⟩ := hh.apply_zero_one
  have hm₀ : D.curve i 0 ∈ S.marked := D.isTransverse.end_mem_marked hi false
  have hm₁ : D.curve i 1 ∈ S.marked := D.isTransverse.end_mem_marked hi true
  rw [arcCusps_eq_of_isArcHomotopic hm₀ hm₁ hh]
  obtain ⟨M, hMc, -, hM₁, -, hMm⟩ := hh
  have hηc : ContinuousOn (B.tailedSlide D hi) (Icc 0 1) :=
    (hMc.comp (Continuous.prodMk_right (1 : ℝ)).continuousOn
      fun u hu => ⟨by simp, hu⟩).congr fun u hu => (hM₁ u hu).symm
  have hηn : ∀ u ∈ Ioo (0 : ℝ) 1, B.tailedSlide D hi u ∉ S.marked := fun u hu =>
    hM₁ u (Ioo_subset_Icc_self hu) ▸ hMm 1 (by simp) u hu
  have hI : MapsTo (fun v : ℝ => (v + 1) / 3) (Icc 0 1) (Icc (1 / 3) (2 / 3)) :=
    fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hI' : Icc (1 / 3 : ℝ) (2 / 3) ⊆ Ioo 0 1 := Icc_subset_Ioo (by norm_num) (by norm_num)
  have hmid : ∀ v ∈ Icc (0 : ℝ) 1, B.tailedSlide D hi ((v + 1) / 3) = B.slideCurve D i v :=
    fun v hv => (B.tailedSlide_eqOn hi (hI hv)).trans
      (congrArg (B.slideCurve D i) (show 3 * ((v + 1) / 3) - 1 = v by ring))
  ext z
  constructor
  · rintro ⟨G, s, t, hG, hp, hs, ht, hs₀, ht₁, rfl⟩
    have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    obtain ⟨Γ, c, c', hΓ, hΓh⟩ := exists_liftJoins_of_continuousOn (T := T) (w := T.freeSheets)
      hηc (e₀ ▸ hm₀) (e₁ ▸ hm₁) hηn (e := G (1 / 2)) (s₀ := ((1 / 2 : ℝ) + 1) / 3) (by norm_num)
      ((hp _ hhalf).trans (hmid _ hhalf).symm)
    have hΓG : EqOn (fun v => Γ ((v + 1) / 3)) G (Icc 0 1) := by
      refine (T.isCoveringMap_crossingProj T.freeSheets).eqOn_of_comp_eqOn isPreconnected_Icc
        (hΓ.1.comp (by fun_prop) (hI.mono_right hI')) hG (fun v hv => Subtype.ext ?_) hhalf hΓh
      exact (hΓ.2.1 _ (hI' (hI hv))).trans ((hmid v hv).trans (hp v hv).symm)
    obtain ⟨s', t', hs', ht', hs'₀, ht'₁, rfl, rfl⟩ := B.exists_sides_of_liftJoins_tailedSlide hi hΓ
    obtain rfl := T.eq_of_isBoundarySide hs hs₀ hs'₀
    obtain rfl := T.eq_of_isBoundarySide ht ht₁ ht'₁
    refine ⟨Γ, _, _, hΓ, ?_⟩
    rw [← hΓG (show (0 : ℝ) ∈ _ by simp), ← hΓG (show (1 : ℝ) ∈ _ by simp)]
    norm_num
  · rintro ⟨Γ, c, c', hΓ, rfl⟩
    obtain ⟨s, t, hs, ht, hs₀, ht₁, rfl, rfl⟩ := B.exists_sides_of_liftJoins_tailedSlide hi hΓ
    exact ⟨fun v => Γ ((v + 1) / 3), s, t, hΓ.1.comp (by fun_prop) (hI.mono_right hI'),
      fun v hv => (hΓ.2.1 _ (hI' (hI hv))).trans (hmid v hv), hs, ht, hs₀, ht₁, by norm_num⟩

end MarkedSurface.ShiftBoxes

end Canon

end
