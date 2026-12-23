/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Delta.CollarTwiceSweep
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.SphereWeights
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.CollarAttach
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.GaugedPaths
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.PatternSigns
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.SeamPoints
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.SeamSigns
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.SweepReps

/-!
# Systems with one closed pattern of free faces have one rim sum

Two collars attached outside the free faces change the free faces into the pieces of the pieces,
a simplicial rim, and every functional of the old colourings is the sum over the collars of a
functional of the new ones.  So the equality of the sums for simplicial rims gives it for every
closed pattern of free faces.

## Main results

* `FieldTheoryResults.RimSystem.deg_shrink_eq`: the degrees of moved paths.
* `FieldTheoryResults.RimSystem.exists_functional_attach`: the functional of the new colourings.
* `FieldTheoryResults.RimSystem.systemSumWith_congr_freeFaces`: the equality of the sums.
-/

open CategoryTheory MonoidalCategory TensorCat Function Set Manifold Topology
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT HQFT.StateSum StateSum
open FieldTheoryResults.DeltaSurface
open FieldTheoryResults.Orbifold (faceMapping freeFaces endsMap range_endsMap injective_endsMap cellCentre)
open scoped Manifold ContDiff Classical

universe w w' v₁ u₁

noncomputable section

namespace FieldTheoryResults.RimSystem

section Degree

variable {W : Type} [TopologicalSpace W] {B : Set W} {G : Type w'} [Group G]
  {ρ ρ' : PathDegree W G} (T : TetraSystem W B) {k : Type*} [Field k] {J I₀ : Type*}
  [Nonempty J] [Nonempty I₀] (gp gn : TetWeights k J I₀) (col : G → Finset J)
  (st : J → J → J → Finset I₀) (d : J → k) (c : k)

/-- Degrees that agree on the edges give the labels the same degrees. -/
theorem colourDeg_eq_of_deg (hT : T.IsGlued)
    (h : ∀ t a b, ρ.deg (T.edge t a b) = ρ'.deg (T.edge t a b)) {x : W}
    (hx : x ∈ T.edgeCentres) : colourDeg ρ T x = colourDeg ρ' T x := by
  obtain ⟨t, a, b, hab, rfl⟩ := T.mem_edgeCentres.1 hx
  rw [colourDeg_edgeCentre ρ T hT hab, colourDeg_edgeCentre ρ' T hT hab, h]

/-- Degrees that agree on the edges give the same sums. -/
theorem systemSumWith_congr_degree (hT : T.IsGlued)
    (h : ∀ t a b, ρ.deg (T.edge t a b) = ρ'.deg (T.edge t a b))
    (Φ : (W → J) → (W → I₀) → k) :
    systemSumWith ρ T gp gn col st d c Φ = systemSumWith ρ' T gp gn col st d c Φ :=
  congrArg (_ * ·) (assignSum_congr_col
    (fun _ hx => congrArg col (colourDeg_eq_of_deg T hT h hx)) _ _)

/-- The degree of a moved path is that of the path between those of the ways of its ends. -/
theorem deg_shrink_eq {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space W]
    {c : EuclideanHalfSpace 1 × S → W} (hc : IsOpenEmbedding c) (δ : C(S, ℝ)) {x y : W}
    (p : Path x y) :
    ρ.deg (p.map (CollarShrink.shrink hc δ).continuous) =
      (ρ.deg (CollarShrink.trackPath hc δ x))⁻¹ * ρ.deg p *
        ρ.deg (CollarShrink.trackPath hc δ y) := by
  have key := ρ.deg_square
    ((CollarShrink.track hc δ).comp
      ⟨fun z : unitInterval × unitInterval => (z.2, p z.1), by fun_prop⟩) p
    (CollarShrink.trackPath hc δ y) (CollarShrink.trackPath hc δ x)
    (p.map (CollarShrink.shrink hc δ).continuous)
    (fun t => (CollarShrink.trackPath hc δ (p t)).source.symm)
    (fun t => congrArg (fun w => CollarShrink.track hc δ (t, w)) p.target.symm)
    (fun t => congrArg (fun w => CollarShrink.track hc δ (t, w)) p.source.symm)
    fun _ => rfl
  rw [mul_assoc, key, inv_mul_cancel_left]

end Degree

/-- A middle of a side of a triangle is the middle between its ends. -/
theorem exists_sideMiddlePoint_eq {p q : Fin 3} (hpq : p < q) :
    ∃ m : Fin 3, sideMiddlePoint m = edgeMiddle p q := by
  obtain ⟨m, rfl, rfl⟩ : ∃ m : Fin 3, m.succAbove 0 = p ∧ m.succAbove 1 = q := by
    revert p q
    decide
  exact ⟨m, (edgeMiddle_succAbove m).symm⟩

/-- The common points read in the second of two maps. -/
theorem filter_common_swap {A C W ι : Type*} [DecidableEq A] [DecidableEq C] [DecidableEq W]
    [Fintype ι] {s : A → W} {j : C → W} (hj : Injective j) {X : Finset A} {Y : Finset C}
    {g₁ : ι → A} {g₂ : ι → C} (he : ∀ a, s (g₁ a) = j (g₂ a))
    (hX : (X.filter fun x => s x ∈ Y.image j) = Finset.univ.image g₁) :
    (Y.filter fun y => j y ∈ X.image s) = Finset.univ.image g₂ := by
  ext y
  rw [Finset.mem_filter, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨hy, x, hx, e⟩
    have hxg : x ∈ Finset.univ.image g₁ :=
      hX ▸ Finset.mem_filter.2 ⟨hx, e ▸ Finset.mem_image_of_mem j hy⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hxg
    exact ⟨a, ha, hj ((he a).symm.trans e)⟩
  · rintro ⟨a, ha, rfl⟩
    have hxg : g₁ a ∈ X.filter fun x => s x ∈ Y.image j :=
      hX.symm ▸ Finset.mem_image_of_mem g₁ ha
    obtain ⟨hx, hy⟩ := Finset.mem_filter.1 hxg
    obtain ⟨y', hy', e⟩ := Finset.mem_image.1 hy
    exact ⟨hj (e.trans (he a)) ▸ hy', g₁ a, hx, he a⟩

variable {P Q : BordismB.ClosedOrientedManifold 2} (V : BordismB P Q) {n : ℕ}
  {tri : Fin n → C(stdSimplex ℝ (Fin 3), P.carrier ⊕ Q.carrier)}
  {positive : Fin n → Bool} {mate : Fin n × Fin 3 → Fin n × Fin 3}
  (h : IsClosedPattern tri positive mate)

/-- The bottom of the collars is where the old free faces move to. -/
theorem attachShrink_tri (i : Fin n) (q : stdSimplex ℝ (Fin 3)) :
    attachShrink V h (endsMap V (tri i q)) =
      attachCollar V h (lowerCollarMap h (bottomFace tri i q)) :=
  attachShrink_endsMap h (tri i q) (collarCell_bottom i q)

variable {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
  (hfree : freeFaces T = range fun i => endsMap V ∘ tri i)
  {U₀ : TetraSystem (doubleCollarSpace tri) (doubleCollarEnds tri)}
  (hseam : IsSeam T U₀ (attachShrink V h) (attachCollar V h))
  (hall : ∀ a, T.mate a = none →
    ∃ b, IsMatched T U₀ (attachShrink V h) (attachCollar V h) a b)

include hfree in
/-- A free face is an old triangle. -/
theorem exists_tri_of_free {a : Fin T.card × Fin 4} (ha : T.mate a = none) :
    ∃ i, faceMapping T a = endsMap V ∘ tri i := by
  obtain ⟨i, hi⟩ := (Set.ext_iff.1 hfree _).1 ⟨a, ha, rfl⟩
  exact ⟨i, hi.symm⟩

include hfree hseam hall

/-- The common middles of edges are those of the old triangles. -/
theorem edgeCentres_filter_attach :
    (T.edgeCentres.filter fun x => attachShrink V h x ∈ U₀.edgeCentres.image (attachCollar V h)) =
      Finset.univ.image fun a : Fin n × Fin 3 => endsMap V (tri a.1 (sideMiddlePoint a.2)) := by
  ext x
  rw [Finset.mem_filter, hseam.mem_edgeCentres_common hall, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, p, q, hpq, rfl⟩
    obtain ⟨i, hi⟩ := exists_tri_of_free V hfree ha
    obtain ⟨m, hm⟩ := exists_sideMiddlePoint_eq hpq
    exact ⟨(i, m), Finset.mem_univ _, by rw [hi, Function.comp_apply, ← hm]⟩
  · rintro ⟨⟨i, m⟩, -, rfl⟩
    obtain ⟨a, ha, ha'⟩ := (Set.ext_iff.1 hfree _).2 ⟨i, rfl⟩
    refine ⟨a, ha, m.succAbove 0, m.succAbove 1,
      Fin.strictMono_succAbove m Fin.zero_lt_one, ?_⟩
    rw [edgeMiddle_succAbove, ha']
    rfl

/-- The common middles of faces are those of the old triangles. -/
theorem faceCentres_filter_attach :
    (T.faceCentres.filter fun x => attachShrink V h x ∈ U₀.faceCentres.image (attachCollar V h)) =
      Finset.univ.image fun i => endsMap V (tri i stdSimplex.barycenter) := by
  ext x
  rw [Finset.mem_filter, hseam.mem_faceCentres_common hall, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, hi⟩ := exists_tri_of_free V hfree ha
    exact ⟨i, Finset.mem_univ _, (congrFun hi _).symm⟩
  · rintro ⟨i, -, rfl⟩
    obtain ⟨a, ha, ha'⟩ := (Set.ext_iff.1 hfree _).2 ⟨i, rfl⟩
    exact ⟨a, ha, congrFun ha' _⟩

/-- The common vertices are those of the old triangles. -/
theorem vertexPoints_inter_attach :
    T.vertexPoints.image (attachShrink V h) ∩ U₀.vertexPoints.image (attachCollar V h) =
      (Finset.univ.image fun a : Fin n × Fin 3 =>
        endsMap V (tri a.1 (stdSimplex.vertex a.2))).image (attachShrink V h) := by
  rw [← Finset.filter_mem_eq_inter, Finset.filter_image]
  refine congrArg (Finset.image _) ?_
  ext x
  rw [Finset.mem_filter, hseam.mem_vertexPoints_common hall, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, r, rfl⟩
    obtain ⟨i, hi⟩ := exists_tri_of_free V hfree ha
    exact ⟨(i, r), Finset.mem_univ _, (congrFun hi _).symm⟩
  · rintro ⟨⟨i, r⟩, -, rfl⟩
    obtain ⟨a, ha, ha'⟩ := (Set.ext_iff.1 hfree _).2 ⟨i, rfl⟩
    exact ⟨a, ha, r, congrFun ha' _⟩

omit hall in
/-- A middle of an edge of the old system at the ends is one of an old triangle. -/
theorem mem_image_of_edgeCentre_boundary {x : V.carrier} (hx : x ∈ T.edgeCentres)
    (hB : x ∈ (𝓡∂ (2 + 1)).boundary V.carrier) :
    x ∈ Finset.univ.image fun a : Fin n × Fin 3 => endsMap V (tri a.1 (sideMiddlePoint a.2)) := by
  obtain ⟨t, u, v, huv, rfl⟩ := T.mem_edgeCentres.1 hx
  obtain ⟨p, hp⟩ := (range_endsMap V).superset hB
  have hr : attachShrink V h (T.edgeCentre t u v) ∈ range (attachCollar V h) :=
    ⟨⟨(p, 0), le_refl _, topSum_nonneg h p⟩,
      (attachShrink_endsMap h p rfl).symm.trans (congrArg (attachShrink V h) hp)⟩
  obtain ⟨a, ha, S, hS, e⟩ := hseam.exists_matched_cellCentre (Finset.insert_nonempty u {v})
    (edgeMiddle_eq_cellCentre huv.ne) hr
  rw [Finset.card_pair huv.ne, Finset.card_eq_two] at hS
  obtain ⟨p', q', hne, rfl⟩ := hS
  obtain ⟨i, hi⟩ := exists_tri_of_free V hfree ha
  obtain ⟨m, hm⟩ : ∃ m : Fin 3, sideMiddlePoint m = cellCentre {p', q'} := by
    rcases hne.lt_or_gt with hlt | hlt
    · obtain ⟨m, hm⟩ := exists_sideMiddlePoint_eq hlt
      exact ⟨m, hm.trans (edgeMiddle_eq_cellCentre hne)⟩
    · obtain ⟨m, hm⟩ := exists_sideMiddlePoint_eq hlt
      exact ⟨m, by rw [hm, edgeMiddle_eq_cellCentre hne.symm, Finset.pair_comm]⟩
  refine Finset.mem_image.2 ⟨(i, m), Finset.mem_univ _, ?_⟩
  show endsMap V (tri i (sideMiddlePoint m)) = T.cell t (edgeMiddle u v)
  rw [hm, ← e, hi]
  rfl

omit hseam hall in
/-- A middle of a face of the old system at the ends is one of an old triangle. -/
theorem mem_image_of_faceCentre_boundary {x : V.carrier} (hx : x ∈ T.faceCentres)
    (hB : x ∈ (𝓡∂ (2 + 1)).boundary V.carrier) :
    x ∈ Finset.univ.image fun i => endsMap V (tri i stdSimplex.barycenter) := by
  obtain ⟨t, j, rfl⟩ := T.mem_faceCentres.1 hx
  obtain ⟨j', hj', hm⟩ := (T.mem_boundary t _ (card_faceMiddle_eq_zero j)).1 hB
  obtain rfl := (faceMiddle_eq_zero_iff j j').1 hj'
  obtain ⟨i, hi⟩ := exists_tri_of_free V hfree hm
  exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, (congrFun hi _).symm⟩

omit hfree hseam hall

variable {G : Type w'} [Group G] {k : Type*} [Field k] {J I₀ : Type*}
  [Nonempty J] [Nonempty I₀] {gp gn : TetWeights k J I₀} {col : G → Finset J}
  {st : J → J → J → Finset I₀} {d : J → k} {degs : Set G}

/-- **Every functional of the old colourings comes from one of the new.** -/
theorem exists_functional_attach
    (e₀ : Fin (subdivisionCollar h).card ⊕ Fin (subdivisionCollar h.pieces).card ≃ Fin U₀.card)
    (hlow : IsPart (subdivisionCollar h) U₀ (lowerCollarMap h) (e₀ ∘ Sum.inl))
    (hup : IsPart (subdivisionCollar h.pieces) U₀ (upperCollarMap h) (e₀ ∘ Sum.inr))
    (hU₀ : U₀.IsGlued) (ρ₀ : PathDegree (doubleCollarSpace tri) G)
    (hflip : IsFlipUndone gp gn col st d degs) (htri : HasTriangles col st degs)
    (hdeg : ∀ t a b, ρ₀.deg (U₀.edge t a b) ∈ degs)
    (hd : ∀ a, ∀ j ∈ col a, d j ≠ 0) (c : k) (hc : c ≠ 0)
    {Ψ : (V.carrier → J) → (V.carrier → I₀) → k}
    (hΨ : IsRimFunctional ((𝓡∂ (2 + 1)).boundary V.carrier) Ψ) :
    ∃ Φ : (V.carrier → J) → (V.carrier → I₀) → k,
      IsRimFunctional ((𝓡∂ (2 + 1)).boundary V.carrier) Φ ∧
      ∀ {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)},
        freeFaces T = range (fun i => endsMap V ∘ tri i) →
        IsSeam T U₀ (attachShrink V h) (attachCollar V h) →
        (∀ a, T.mate a = none →
          ∃ b, IsMatched T U₀ (attachShrink V h) (attachCollar V h) a b) →
        ∀ {U : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
          (e : Fin T.card ⊕ Fin U₀.card ≃ Fin U.card),
          IsPart T U (attachShrink V h) (e ∘ Sum.inl) →
          IsPart U₀ U (attachCollar V h) (e ∘ Sum.inr) → U.IsGlued →
          ∀ ρ : PathDegree V.carrier G,
          (∀ t a b, (ρ.comap (attachCollar V h)).deg (U₀.edge t a b) =
            ρ₀.deg (U₀.edge t a b)) →
          systemSumWith ρ U gp gn col st d c Φ =
            systemSumWith (ρ.comap (attachShrink V h)) T gp gn col st d c Ψ := by
  set s := attachShrink V h
  set j := attachCollar V h
  have hjinj : Injective j := injective_attachCollar h
  let bW : V.carrier → J := fun _ => Classical.arbitrary J
  let bW' : V.carrier → I₀ := fun _ => Classical.arbitrary I₀
  let EB : Finset V.carrier :=
    Finset.univ.image fun a : Fin n × Fin 3 => endsMap V (tri a.1 (sideMiddlePoint a.2))
  let FB : Finset V.carrier :=
    Finset.univ.image fun i => endsMap V (tri i stdSimplex.barycenter)
  let g₀ : Fin n × Fin 3 → doubleCollarSpace tri := fun a =>
    lowerCollarMap h (bottomFace tri a.1 (sideMiddlePoint a.2))
  let g₀' : Fin n → doubleCollarSpace tri := fun i =>
    lowerCollarMap h (bottomFace tri i stdSimplex.barycenter)
  let N : ℕ := ((Finset.univ.image fun a : Fin n × Fin 3 =>
    endsMap V (tri a.1 (stdSimplex.vertex a.2))).image s).card
  -- the old values read at the bottom of the collars
  let back : (doubleCollarSpace tri → J) → V.carrier → J := fun χ =>
    EB.piecewise (extend j χ bW ∘ s) bW
  let back' : (doubleCollarSpace tri → I₀) → V.carrier → I₀ := fun σ =>
    FB.piecewise (extend j σ bW' ∘ s) bW'
  let f : (doubleCollarSpace tri → J) → (doubleCollarSpace tri → I₀) → k := fun χ σ =>
    (c ^ N)⁻¹ * (∏ p ∈ EB, d (back χ p)) * Ψ (back χ) (back' σ)
  have hback : ∀ {χ χ' : doubleCollarSpace tri → J},
      EqOn χ χ' ↑(Finset.univ.image g₀) → back χ = back χ' := fun {χ χ'} he => funext fun w => by
    by_cases hw : w ∈ EB
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hw
      simp only [back, Finset.piecewise_eq_of_mem _ _ _ hw, Function.comp_apply]
      rw [attachShrink_tri V h, hjinj.extend_apply, hjinj.extend_apply]
      exact he (Finset.mem_image_of_mem g₀ (Finset.mem_univ a))
    · simp only [back, Finset.piecewise_eq_of_notMem _ _ _ hw]
  have hback' : ∀ {σ σ' : doubleCollarSpace tri → I₀},
      EqOn σ σ' ↑(Finset.univ.image g₀') → back' σ = back' σ' := fun {σ σ'} he =>
    funext fun w => by
      by_cases hw : w ∈ FB
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hw
        simp only [back', Finset.piecewise_eq_of_mem _ _ _ hw, Function.comp_apply]
        rw [attachShrink_tri V h, hjinj.extend_apply, hjinj.extend_apply]
        exact he (Finset.mem_image_of_mem g₀' (Finset.mem_univ a))
      · simp only [back', Finset.piecewise_eq_of_notMem _ _ _ hw]
  obtain ⟨Φ₀, hΦ₀, hsum⟩ := exists_systemSumWith_twiceCollar h e₀ hlow hup hU₀ ρ₀ hflip htri
    hdeg hd c hc (E := Finset.univ.image g₀) (F := Finset.univ.image g₀') (by convert rfl)
    (by convert rfl) f
    fun χ χ' σ σ' he hs => by simp only [f, hback he, hback' hs]
  let Φ₂ : (doubleCollarSpace tri → J) → (doubleCollarSpace tri → I₀) → k := fun χ σ =>
    Φ₀ (U₀.edgeCentres.piecewise χ fun _ => Classical.arbitrary J)
      (U₀.faceCentres.piecewise σ fun _ => Classical.arbitrary I₀)
  refine ⟨fun χ σ => Φ₂ (χ ∘ j) (σ ∘ j), fun χ χ' σ σ' he hs => ?_, ?_⟩
  · have htop : ∀ {x}, x ∈ (⋃ b, range (upperCollarMap h ∘ topFace (pieceTri tri) b)) →
        j x ∈ (𝓡∂ (2 + 1)).boundary V.carrier := fun {x} hx => by
      obtain ⟨b, q, rfl⟩ := mem_iUnion.1 hx
      rw [← range_endsMap, Function.comp_apply, attachCollar_topFace]
      exact mem_range_self _
    refine hΦ₀ (fun x hx => ?_) fun x hx => ?_
    · by_cases hm : x ∈ U₀.edgeCentres
      · rw [Finset.piecewise_eq_of_mem _ _ _ hm, Finset.piecewise_eq_of_mem _ _ _ hm]
        exact he (htop hx)
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hm, Finset.piecewise_eq_of_notMem _ _ _ hm]
    · by_cases hm : x ∈ U₀.faceCentres
      · rw [Finset.piecewise_eq_of_mem _ _ _ hm, Finset.piecewise_eq_of_mem _ _ _ hm]
        exact hs (htop hx)
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hm, Finset.piecewise_eq_of_notMem _ _ _ hm]
  intro T hfree hseam hall U e h₁ h₂ hU ρ hρ
  have hcE : (T.edgeCentres.filter fun x => s x ∈ U₀.edgeCentres.image j) = EB :=
    edgeCentres_filter_attach V h hfree hseam hall
  have hcF : (T.faceCentres.filter fun x => s x ∈ U₀.faceCentres.image j) = FB :=
    faceCentres_filter_attach V h hfree hseam hall
  have hcE₀ : (U₀.edgeCentres.filter fun y => j y ∈ T.edgeCentres.image s) =
      Finset.univ.image g₀ :=
    filter_common_swap hjinj (fun a => attachShrink_tri V h a.1 _) hcE
  have hcF₀ : (U₀.faceCentres.filter fun y => j y ∈ T.faceCentres.image s) =
      Finset.univ.image g₀' :=
    filter_common_swap hjinj (fun i => attachShrink_tri V h i _) hcF
  have key := systemSumWith_union_transfer gp gn col st d c e (fun _ => rfl) (fun _ => rfl)
    h₁ h₂ hU (ρ := ρ) (ρ₁ := ρ.comap s) (ρ₂ := ρ.comap j) (fun p => rfl) (fun p => rfl) hc hd
    (Φ₁ := fun _ _ => 1) (Φ₂ := Φ₂) (fun _ _ _ _ _ _ => rfl) fun χ χ' σ σ' he hs => ?_
  swap
  · refine congrArg₂ Φ₀ (funext fun x => ?_) (funext fun x => ?_)
    · by_cases hm : x ∈ U₀.edgeCentres
      · rw [Finset.piecewise_eq_of_mem _ _ _ hm, Finset.piecewise_eq_of_mem _ _ _ hm, he hm]
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hm, Finset.piecewise_eq_of_notMem _ _ _ hm]
    · by_cases hm : x ∈ U₀.faceCentres
      · rw [Finset.piecewise_eq_of_mem _ _ _ hm, Finset.piecewise_eq_of_mem _ _ _ hm, hs hm]
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hm, Finset.piecewise_eq_of_notMem _ _ _ hm]
  simp only [one_mul] at key
  refine key.trans ?_
  rw [systemSumWith, systemSumWith]
  refine congrArg _ (assignSum_congr fun χ hχ hχ₀ => congrArg _
    (assignSum_congr fun σ hσ hσ₀ => congrArg (· * _) ?_))
  -- the functional of the collars at admissible values
  set χ₀ := extend s χ bW ∘ j with hχ₀def
  set σ₀ := extend s σ bW' ∘ j with hσ₀def
  have hadm : ∀ y ∈ Finset.univ.image g₀, χ₀ y ∈ col (colourDeg ρ₀ U₀ y) := fun y hy => by
    obtain ⟨hy', hy''⟩ := Finset.mem_filter.1 (hcE₀.symm ▸ hy)
    obtain ⟨x, hx, ex⟩ := Finset.mem_image.1 hy''
    rw [← colourDeg_eq_of_deg U₀ hU₀ hρ hy',
      ← h₂.colourDeg_eq (ρ₁ := ρ.comap j) (fun p => rfl) hU hy', hχ₀def, Function.comp_apply, ← ex,
      h₁.injective.extend_apply, h₁.colourDeg_eq (ρ₁ := ρ.comap s) (fun p => rfl) hU hx]
    exact hχ x hx
  have hadm' : ∀ y ∈ Finset.univ.image g₀', σ₀ y ∈ stateSet U₀ st χ₀ y := fun y hy => by
    obtain ⟨hy', hy''⟩ := Finset.mem_filter.1 (hcF₀.symm ▸ hy)
    obtain ⟨x, hx, ex⟩ := Finset.mem_image.1 hy''
    rw [hχ₀def, ← h₂.stateSet_eq st (extend s χ bW) hy', hσ₀def, Function.comp_apply, ← ex,
      h₁.injective.extend_apply, h₁.stateSet_eq st (extend s χ bW) hx,
      extend_comp h₁.injective]
    exact hσ x hx
  have hcollar : systemSumWith (ρ.comap j) U₀ gp gn col st d c
      (fun χ' σ' => frozenAt (Finset.univ.image g₀) (Finset.univ.image g₀') χ₀ σ₀ χ' σ' *
        Φ₂ χ' σ') = f χ₀ σ₀ := by
    rw [systemSumWith_congr_degree U₀ gp gn col st d c hU₀ hρ, ← hsum χ₀ σ₀ hadm hadm',
      systemSumWith, systemSumWith]
    refine congrArg _ (assignSum_congr fun ψ _ hψ => congrArg _
      (assignSum_congr fun τ _ hτ => ?_))
    refine congrArg (fun z => frozenAt _ _ _ _ ψ τ * z * _)
      (congrArg₂ Φ₀ (funext fun x => ?_) (funext fun x => ?_))
    · by_cases hm : x ∈ U₀.edgeCentres
      · rw [Finset.piecewise_eq_of_mem _ _ _ hm]
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hm, hψ x hm]
    · by_cases hm : x ∈ U₀.faceCentres
      · rw [Finset.piecewise_eq_of_mem _ _ _ hm]
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hm, hτ x hm]
  have hval : ∀ p ∈ EB, back χ₀ p = χ p := fun p hp => by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hp
    simp only [back, Finset.piecewise_eq_of_mem _ _ _ hp, Function.comp_apply, hχ₀def]
    exact extend_extend_apply h₁.injective hjinj χ bW (attachShrink_tri V h a.1 _)
  have hval' : ∀ p ∈ FB, back' σ₀ p = σ p := fun p hp => by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hp
    simp only [back', Finset.piecewise_eq_of_mem _ _ _ hp, Function.comp_apply, hσ₀def]
    exact extend_extend_apply h₁.injective hjinj σ bW' (attachShrink_tri V h a _)
  have hne : ∏ p ∈ EB, d (χ p) ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp =>
    hd _ _ (hχ p (Finset.mem_filter.1 (hcE.symm ▸ hp)).1)
  have hΨ' : Ψ (back χ₀) (back' σ₀) = Ψ χ σ := by
    refine hΨ (fun w hw => ?_) fun w hw => ?_
    · by_cases hm : w ∈ EB
      · exact hval w hm
      · refine (Finset.piecewise_eq_of_notMem _ _ _ hm).trans (hχ₀ w fun hw' => hm ?_).symm
        exact mem_image_of_edgeCentre_boundary V h hfree hseam hw' hw
    · by_cases hm : w ∈ FB
      · exact hval' w hm
      · refine (Finset.piecewise_eq_of_notMem _ _ _ hm).trans (hσ₀ w fun hw' => hm ?_).symm
        exact mem_image_of_faceCentre_boundary V hfree hw' hw
  rw [transferFunctional, vertexPoints_inter_attach V h hfree hseam hall, hcE, hcE₀, hcF₀]
  refine (congrArg (_ * ·) hcollar).trans ?_
  simp only [f, Finset.prod_congr rfl fun p hp => congrArg d (hval p hp), hΨ']
  show c ^ N * (∏ p ∈ EB, d (χ p))⁻¹ * ((c ^ N)⁻¹ * (∏ p ∈ EB, d (χ p)) * Ψ χ σ) = Ψ χ σ
  rw [show c ^ N * (∏ p ∈ EB, d (χ p))⁻¹ * ((c ^ N)⁻¹ * (∏ p ∈ EB, d (χ p)) * Ψ χ σ) =
    (c ^ N * (c ^ N)⁻¹) * ((∏ p ∈ EB, d (χ p))⁻¹ * ∏ p ∈ EB, d (χ p)) * Ψ χ σ by ring,
    mul_inv_cancel₀ (pow_ne_zero _ hc), inv_mul_cancel₀ hne, one_mul, one_mul]

/-- A vertex of the collars that the old system reaches is a vertex of an old triangle. -/
theorem exists_vertex_of_attach_eq (hU₀ : U₀.IsGlued)
    (hfree₀ : freeFaces U₀ = range (fun i => lowerCollarMap h ∘ bottomFace tri i) ∪
      range fun b => upperCollarMap h ∘ topFace (pieceTri tri) b)
    (hfree : freeFaces T = range fun i => endsMap V ∘ tri i) {x : V.carrier}
    {z : doubleCollarSpace tri} (hz : z ∈ U₀.vertexPoints)
    (e : attachShrink V h x = attachCollar V h z) :
    ∃ a, T.mate a = none ∧ ∃ r, faceMapping T a (stdSimplex.vertex r) = x := by
  obtain ⟨t, r, rfl⟩ := U₀.mem_vertexPoints.1 hz
  obtain ⟨h0, rfl⟩ := eq_of_attachShrink_eq h e
  obtain ⟨i, q, hq⟩ := h.surjective (U₀.cell t (stdSimplex.vertex r)).1.1
  obtain ⟨a, ha, ha'⟩ := (Set.ext_iff.1 hfree _).2 ⟨i, rfl⟩
  obtain ⟨b, -, hb⟩ := (Set.ext_iff.1 hfree₀ _).2 (.inl ⟨i, rfl⟩)
  have hcell : U₀.cell b.1 (stdSimplex.map b.2.succAbove q) = U₀.cell t (stdSimplex.vertex r) :=
    (congrFun hb q).trans (Subtype.ext
      ((collarCell_bottom (tri := tri) i q).trans (Prod.ext hq h0.symm)))
  obtain ⟨K, hK, eK⟩ := (exists_cellCentre_of_eqvGen (hU₀ (b.1, _) (t, _) hcell)
    Nat.one_pos).2 ⟨{r}, Finset.card_singleton r, (Orbifold.cellCentre_singleton r).symm⟩
  obtain ⟨S, hS, rfl⟩ :=
    exists_of_map_succAbove_eq_cellCentre (Finset.card_pos.1 (hK ▸ Nat.one_pos)) eK
  obtain ⟨r', rfl⟩ := Finset.card_eq_one.1 (hS.trans hK)
  refine ⟨a, ha, r', ?_⟩
  rw [← Orbifold.cellCentre_singleton, ha']
  exact congrArg (endsMap V) hq

omit h

section Representatives

variable {Z : Type*} [TopologicalSpace Z] {z₀ : Z} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat Z z₀ ≃* G) {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ) [Nonempty R.Label]

/-- **Systems with one closed pattern of free faces have one rim sum**, also for degrees that
differ by a gauge that is one at the vertices of the free faces. -/
theorem systemSumWith_congr_freeFaces (hγ : γ.IsGFusion k)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (h : IsClosedPattern tri positive mate)
    {T₁ T₂ : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
    (hT₁ : T₁.IsGlued) (hor₁ : T₁.IsOriented V.orientation)
    (hT₂ : T₂.IsGlued) (hor₂ : T₂.IsOriented V.orientation)
    (hfree₁ : freeFaces T₁ = range fun i => endsMap V ∘ tri i)
    (hfree₂ : freeFaces T₂ = range fun i => endsMap V ∘ tri i)
    (g : C(V.carrier, Z)) (η : ∀ p, Path (g p) z₀) (l : V.carrier → G)
    (hl : ∀ a, T₁.mate a = none → ∀ i, l (faceMapping T₁ a (stdSimplex.vertex i)) = 1)
    {Ψ : (V.carrier → R.Label) → (V.carrier → ℕ) → k}
    (hΨ : IsRimFunctional ((𝓡∂ (2 + 1)).boundary V.carrier) Ψ) :
    systemSumWith (pathsDegree φ g η) T₁ R.gp R.gn R.labelsOfDegree
        (fun a b e => Finset.range (R.rank a b e)) R.weight
        (PivotalCategoryB.categoryDim k (R.S 1)) Ψ =
      systemSumWith ((pathsDegree φ g η).gauge l) T₂ R.gp R.gn R.labelsOfDegree
        (fun a b e => Finset.range (R.rank a b e)) R.weight
        (PivotalCategoryB.categoryDim k (R.S 1)) Ψ := by
  -- the pattern with the signs of the free faces
  have hex : ∀ i, ∃ a, T₁.mate a = none ∧ faceMapping T₁ a = endsMap V ∘ tri i := fun i =>
    (Set.ext_iff.1 hfree₁ _).2 ⟨i, rfl⟩
  choose slot hslot₀ hslot using hex
  have hends : Continuous (endsMap V) :=
    V.inEnd.continuous.sumElim V.outEnd.continuous
  have hslot_eq : ∀ {a i}, T₁.mate a = none → faceMapping T₁ a = endsMap V ∘ tri i →
      slot i = a := fun {a i} ha hi =>
    (eq_of_faceMapping_eq ha (congrFun (hi.trans (hslot i).symm) _)).symm
  have h' : IsClosedPattern tri (fun i => !T₁.outgoing (slot i)) mate :=
    isClosedPattern_freeSigns h T₁ (j := ⟨_, hends⟩) (injective_endsMap V) slot hslot₀
      (fun i => ContinuousMap.ext fun q => congrFun (hslot i) q) fun a ha => by
        obtain ⟨i, hi⟩ := exists_tri_of_free V hfree₁ ha
        exact ⟨i, hslot_eq ha hi⟩
  obtain ⟨U₀, e₀, hlow, hup, hU₀, hfree₀⟩ := exists_twiceCollar h'
  obtain ⟨hseam₁, hall₁, U₁, e₁, hp₁, hq₁, hU₁, horU₁, hFU₁⟩ :=
    exists_attach h' hT₁ hor₁ hfree₁ (fun a i ha hi => by rw [hslot_eq ha hi]) e₀ hlow hU₀ hfree₀
  obtain ⟨hseam₂, hall₂, U₂, e₂, hp₂, hq₂, hU₂, horU₂, hFU₂⟩ :=
    exists_attach h' hT₂ hor₂ hfree₂ (fun a i ha hi => by
      rw [Orbifold.outgoing_eq_of_faceMapping hor₁ hor₂ (hslot₀ i) ha
        ((hslot i).trans hi.symm)]) e₀ hlow hU₀ hfree₀
  set s := attachShrink V h'
  set j := attachCollar V h'
  have hsinj : Injective s := hp₁.injective
  set ρ := pathsDegree φ g η
  -- the degrees moved along the collars
  obtain ⟨η', -, hη'⟩ := exists_paths_gauge φ g η
    (extend s (fun x => (ρ.deg (CollarShrink.trackPath (isOpenEmbedding_elimCollar V)
      (collarDepth h') x))⁻¹) 1)
  have hmoved : ∀ {x y : V.carrier} (p : Path x y),
      (pathsDegree φ g η').deg (p.map s.continuous) = ρ.deg p := fun {x y} p => by
    rw [← hη', PathDegree.gauge_deg, hsinj.extend_apply, hsinj.extend_apply]
    show _ * ρ.deg (p.map (CollarShrink.shrink (isOpenEmbedding_elimCollar V)
      (collarDepth h')).continuous) * _ = _
    rw [deg_shrink_eq]
    group
  let m : V.carrier → G := extend s l 1
  have hm : ∀ z ∈ U₀.vertexPoints, m (j z) = 1 := fun z hz => by
    by_cases hr : ∃ x, s x = j z
    · obtain ⟨x, hx⟩ := hr
      obtain ⟨a, ha, r, rfl⟩ := exists_vertex_of_attach_eq V h' hU₀ hfree₀ hfree₁ hz hx
      exact (congrArg m hx).symm.trans ((hsinj.extend_apply _ _ _).trans (hl a ha r))
    · exact extend_apply' _ _ _ hr
  obtain ⟨Φ, hΦ, hsum⟩ := exists_functional_attach V h' e₀ hlow hup hU₀
    ((pathsDegree φ g η').comap j) (R.isFlipUndone hγ) (R.hasTriangles hγ)
    (fun _ _ _ => Set.mem_univ _) (fun _ j _ => FieldTheoryResults.SurgeryHQFT.weight_ne_zero R hγ j) _ hc
    hΨ
  refine (systemSumWith_congr_degree T₁ _ _ _ _ _ _ hT₁
    (fun t a b => (hmoved _).symm) Ψ).trans ((hsum hfree₁ hseam₁ hall₁ e₁ hp₁ hq₁ hU₁
      (pathsDegree φ g η') fun _ _ _ => rfl).symm.trans ?_)
  have hgauge : ∀ t a b, (((pathsDegree φ g η').gauge m).comap j).deg (U₀.edge t a b) =
      ((pathsDegree φ g η').comap j).deg (U₀.edge t a b) := fun t a b => by
    rw [PathDegree.comap_deg, PathDegree.gauge_deg, PathDegree.comap_deg,
      hm _ (U₀.mem_vertexPoints.2 ⟨t, a, rfl⟩), hm _ (U₀.mem_vertexPoints.2 ⟨t, b, rfl⟩)]
    group
  refine Eq.trans ?_ ((hsum hfree₂ hseam₂ hall₂ e₂ hp₂ hq₂ hU₂ _ hgauge).trans
    (systemSumWith_congr_degree T₂ _ _ _ _ _ _ hT₂ (fun t a b => ?_) Ψ))
  · refine systemSumWith_congr_rim_gauge φ R hγ hc hU₁ horU₁ hU₂ horU₂
      (hFU₁.trans hFU₂.symm) (hFU₁ ▸ isSimplicialRim_attach h') g η' m (fun a ha r => ?_) hΦ
    obtain ⟨t, ht⟩ := (Set.ext_iff.1 hFU₁ _).1 ⟨a, ha, rfl⟩
    obtain ⟨b, -, hb⟩ := (Set.ext_iff.1 hfree₀ _).2 (.inr ⟨pieceIndex (n * 6) t, rfl⟩)
    rw [← ht]
    show m (endsMap V (pieceTri (pieceTri tri) t (stdSimplex.vertex r))) = 1
    rw [← (pieceIndex (n * 6)).symm_apply_apply t, ← attachCollar_topFace (h := h')]
    refine hm _ (U₀.mem_vertexPoints.2 ⟨b.1, b.2.succAbove r, ?_⟩)
    rw [← stdSimplex.map_vertex]
    exact congrFun hb _
  · rw [PathDegree.comap_deg, PathDegree.gauge_deg, hmoved, PathDegree.gauge_deg]
    show (extend s l 1 (s _))⁻¹ * _ * extend s l 1 (s _) = _
    rw [hsinj.extend_apply, hsinj.extend_apply]

end Representatives

end FieldTheoryResults.RimSystem

end
