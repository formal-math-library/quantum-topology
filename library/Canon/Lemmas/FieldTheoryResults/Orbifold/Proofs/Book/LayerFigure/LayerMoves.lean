/-
The moves at the glued faces of a layer.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.FaceBend
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerCells
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerFaces
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.RimMove

/-!
# The moves at the glued faces of a layer

Near the centre of a glued face a move with small support can avoid the boundary, and the points
of the face are in no open tetrahedron.  So the bend at an inner edge, regular off the face, and
the turn at a rim, regular off the wall over the rims, are moves fixed on the boundary and regular
on the insides, as the bending of a system asks.  The segment across the face along which their
velocity is known is fixed before the supports.

## Main definitions

* `FieldTheoryResults.Orbifold.IsLayerLine`: what a move does to the segment across the face.

## Main results

* `FieldTheoryResults.Orbifold.exists_innerEdgeMove`: the move over an inner edge.
* `FieldTheoryResults.Orbifold.exists_rimEdgeMove`: the move over a rim.
* `FieldTheoryResults.Orbifold.doubleCollar_mate_cases`: the glued faces between the straight tetrahedra.
* `FieldTheoryResults.Orbifold.doubleCollar_edge_cases`: each is over a rim or over a shared edge.
* `FieldTheoryResults.Orbifold.exists_sharedEdgeMove`: the move over a shared edge, in straight coordinates.
* `FieldTheoryResults.Orbifold.exists_layerMove`: the move at every glued face between straight tetrahedra.
-/

open Set Filter Function Topology Metric DefectTQFT
open DefectTQFT.TetraSystem (faceDiffeo)
open scoped Manifold ContDiff unitInterval
open Canon.StandardSurface (plane)
open Canon.RegularFunction (incl)

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- A point of a face is in no open tetrahedron. -/
theorem sew_notMem_openTetrahedron {M : Type} [TopologicalSpace M] {D : Set M}
    (T : TetraSystem M D) (a b : Fin T.card × Fin 4) {z : ℝ × ℝ × ℝ}
    (hz : z ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12)) (hz0 : z.2.2 = 0) (t : Fin T.card) :
    T.sew a b z ∉ T.chart t '' DualModel.openTetrahedron := by
  rintro ⟨p, hp, he⟩
  rw [T.sew_of_le a b hz0.le] at he
  rcases T.eq_of_chart_eq_chart (DualModel.openTetrahedron_subset_openStar hp)
    (TetraSystem.faceDiffeo_mem_openStar a.2 (TetraSystem.reflect_mem_ball hz)
      (by simp [hz0])).1 he with ⟨-, e⟩ | ⟨i, -, -, hi, -⟩
  · have := hp a.2
    rw [e, TetraSystem.bary_faceDiffeo_self] at this
    simp [hz0] at this
  · exact absurd hi (hp i).ne'

section Pairs

variable {g : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h₀ : 1 + g ≤ g + 2}
  {K : ℝ × ℝ × ℝ → ℂ} (hδ : IsRegionPattern g δ) (hK : IsRegionChart h₀ δ K)

/-- A triangle of the double has no corners at both poles. -/
theorem doublePattern_corners_ne (c : (doublePattern hδ hK).CornersAt (doublePole g δ true))
    (c' : (doublePattern hδ hK).CornersAt (doublePole g δ false)) : c.1.1 ≠ c'.1.1 := fun e => by
  obtain ⟨x, b, hc, hx⟩ := doublePattern_cornersAt hδ hK c
  obtain ⟨x', b', hc', hx'⟩ := doublePattern_cornersAt hδ hK c'
  have e' : doubleIndex g (x, b) = doubleIndex g (x', b') :=
    (congrArg Prod.fst hc).symm.trans (e.trans (congrArg Prod.fst hc'))
  obtain rfl : x = x' := congrArg Prod.fst ((doubleIndex g).injective e')
  exact Bool.false_ne_true (hx'.symm.trans hx)

/-- A straight tetrahedron across an edge at its pole is over the glued edge. -/
theorem doublePattern_cornerAcross {pole : Bool}
    (a : (doublePattern hδ hK).CornersAt (doublePole g δ pole)) {p : Fin 3} (hp : p ≠ a.1.2) :
    ∃ x c x' c' p', a.1 = (doubleIndex g (x, c), poleIdx pole) ∧ regionAbove x = pole ∧
      regionAbove x' = pole ∧ doubleMate ((x, c), p) = ((x', c'), p') ∧
      ((doublePattern hδ hK).cornerAcross _ a p hp).1 = (doubleIndex g (x', c'), poleIdx pole) ∧
      (doublePattern hδ hK).opposite (a.1.1, p) a.1.2 = poleIdx pole ∧
      ((doublePattern hδ hK).mate (a.1.1, p)).2 = p' := by
  obtain ⟨x, c, ha, hx⟩ := doublePattern_cornersAt hδ hK a
  obtain ⟨x', c', ha', hx'⟩ :=
    doublePattern_cornersAt hδ hK ((doublePattern hδ hK).cornerAcross _ a p hp)
  have hi : a.1.1 = doubleIndex g (x, c) := congrArg Prod.fst ha
  have hmate : (doublePattern hδ hK).mate (a.1.1, p) =
      (doubleIndex g (doubleMate ((x, c), p)).1, (doubleMate ((x, c), p)).2) := by
    show (doubleIndex g (doubleMate ((doubleIndex g).symm a.1.1, p)).1, _) = _
    rw [hi, Equiv.symm_apply_apply]
  refine ⟨x, c, x', c', _, ha, hx, hx', Prod.ext ?_ rfl, ha', congrArg Prod.snd ha',
    congrArg Prod.snd hmate⟩
  exact (doubleIndex g).injective
    ((congrArg Prod.fst hmate).symm.trans (congrArg Prod.fst ha'))

/-- **Two straight tetrahedra meet over an edge at their pole**, glued in the double. -/
theorem doubleCollar_mate_cases {a b : Fin (doubleCollar hδ hK).card × Fin 4}
    (hab : (doubleCollar hδ hK).mate a = some b) (ha : ¬ IsCollarCore hδ hK a.1)
    (hb : ¬ IsCollarCore hδ hK b.1) :
    ∃ x c p x' c' p', p ≠ poleIdx (regionAbove x) ∧ regionAbove x' = regionAbove x ∧
      doubleMate ((x, c), p) = ((x', c'), p') ∧
      a.2 = liftPosition (poleIdx (regionAbove x)) p ∧
      b.2 = liftPosition (poleIdx (regionAbove x')) p' ∧
      (∀ y, (doubleCollar hδ hK).cell a.1 y = (doublePattern hδ hK).layerPoint (!regionAbove x)
        (doubleIndex g (x, c), poleIdx (regionAbove x)) y) ∧
      ∀ y, (doubleCollar hδ hK).cell b.1 y = (doublePattern hδ hK).layerPoint (!regionAbove x')
        (doubleIndex g (x', c'), poleIdx (regionAbove x')) y := by
  set P := doublePattern hδ hK
  obtain ⟨t, l⟩ := a
  obtain ⟨u, rfl⟩ := (P.layerIndex (doublePole g δ true)
    (T := P.innerLayer (doublePole g δ false))).surjective t
  have h : P.layerMate (doublePole g δ true) (P.innerTop (doublePole g δ false)) false
      (P.layerIndex (doublePole g δ true) (T := P.innerLayer (doublePole g δ false)) (u, l).1,
        (u, l).2) = some b := hab
  rw [P.layerMate_index] at h
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
  rcases P.layerMateSum_cases hd with ⟨t, l', d', hd', e, rfl⟩ | ⟨c, e, rfl⟩ | ⟨c, rfl, e⟩ |
    ⟨c, p, hp, e, rfl⟩
  · -- inside the inner layer
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ e
    obtain ⟨u, rfl⟩ := (P.layerIndex (doublePole g δ false) (T := P.flagCylinder)).surjective t
    have h' : P.layerMate (doublePole g δ false) P.flagTopFace true
        (P.layerIndex (doublePole g δ false) (T := P.flagCylinder) (u, l).1, (u, l).2) =
          some d' := hd'
    rw [P.layerMate_index] at h'
    obtain ⟨d, hd₂, rfl⟩ := Option.map_eq_some_iff.1 h'
    rcases P.layerMateSum_cases hd₂ with ⟨t, _, _, _, e, rfl⟩ | ⟨c, e, rfl⟩ | ⟨c, rfl, e⟩ |
      ⟨c, p, hp, e, rfl⟩
    · exact absurd ⟨_, rfl⟩ hb
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ e
      exact absurd ⟨_, rfl⟩ ha
    · exact absurd ⟨_, rfl⟩ hb
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ e
      obtain ⟨x, s, x', s', p', hc, hx, hx', hm, hc', hk, hp'⟩ :=
        doublePattern_cornerAcross hδ hK c hp
      refine ⟨x, s, p, x', s', p', ?_, hx'.trans hx.symm, hm, ?_, ?_, fun y => ?_, fun y => ?_⟩
      · rw [hx]; exact fun h => hp (h.trans (congrArg Prod.snd hc).symm)
      · rw [hx]; exact congrArg (liftPosition · p) (congrArg Prod.snd hc)
      · rw [hx', ← hk, ← hp']
      · rw [hx]
        exact (P.cell_straightCollar_inner _ _ c y).trans
          ((doublePattern_shrink_layerPoint hδ hK c y).trans
            (congrArg (fun q => P.layerPoint true q y) hc))
      · rw [hx']
        exact (P.cell_straightCollar_inner _ _ (P.cornerAcross _ c p hp) y).trans
          ((doublePattern_shrink_layerPoint hδ hK _ y).trans
            (congrArg (fun q => P.layerPoint true q y) hc'))
  · -- from under the outer layer: the core
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ e
    exact absurd ⟨(P.flagTopFace c.1.1).1, Eq.symm <| congrArg
      (fun f => P.layerIndex _ (T := P.innerLayer (doublePole g δ false)) (Sum.inl f.1))
      (P.layerTopFace_other fun c' e => doublePattern_corners_ne hδ hK c c' e.symm)⟩ ha
  · -- the old face of the outer layer: the core
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ e
    exact absurd ⟨(P.flagTopFace c.1.1).1, Eq.symm <| congrArg
      (fun f => P.layerIndex _ (T := P.innerLayer (doublePole g δ false)) (Sum.inl f.1))
      (P.layerTopFace_other fun c' e => doublePattern_corners_ne hδ hK c c' e.symm)⟩ hb
  · -- inside the outer layer
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ e
    obtain ⟨x, s, x', s', p', hc, hx, hx', hm, hc', hk, hp'⟩ :=
      doublePattern_cornerAcross hδ hK c hp
    refine ⟨x, s, p, x', s', p', ?_, hx'.trans hx.symm, hm, ?_, ?_, fun y => ?_, fun y => ?_⟩
    · rw [hx]; exact fun h => hp (h.trans (congrArg Prod.snd hc).symm)
    · rw [hx]; exact congrArg (liftPosition · p) (congrArg Prod.snd hc)
    · rw [hx', ← hk, ← hp']
    · rw [hx]
      exact (P.cell_straightCollar_outer _ _ c y).trans
        (congrArg (fun q => P.layerPoint false q y) hc)
    · rw [hx']
      exact (P.cell_straightCollar_outer _ _ (P.cornerAcross _ c p hp) y).trans
        (congrArg (fun q => P.layerPoint false q y) hc')

/-- **Two straight tetrahedra meet over a rim or over a shared edge**: over a rim a triangle
meets itself on the other sheet, over a shared edge its neighbour on the same sheet. -/
theorem doubleCollar_edge_cases {a b : Fin (doubleCollar hδ hK).card × Fin 4}
    (hab : (doubleCollar hδ hK).mate a = some b) (ha : ¬ IsCollarCore hδ hK a.1)
    (hb : ¬ IsCollarCore hδ hK b.1) :
    ∃ x c p, p ≠ poleIdx (regionAbove x) ∧ a.2 = liftPosition (poleIdx (regionAbove x)) p ∧
      (∀ y, (doubleCollar hδ hK).cell a.1 y = (doublePattern hδ hK).layerPoint (!regionAbove x)
        (doubleIndex g (x, c), poleIdx (regionAbove x)) y) ∧
      ((regionAcross x p = none ∧ b.2 = a.2 ∧
          ∀ y, (doubleCollar hδ hK).cell b.1 y = (doublePattern hδ hK).layerPoint (!regionAbove x)
            (doubleIndex g (x, !c), poleIdx (regionAbove x)) y) ∨
        ∃ x' p', regionAcross x p = some (x', p') ∧ regionAbove x' = regionAbove x ∧
          b.2 = liftPosition (poleIdx (regionAbove x')) p' ∧
          ∀ y, (doubleCollar hδ hK).cell b.1 y = (doublePattern hδ hK).layerPoint (!regionAbove x')
            (doubleIndex g (x', c), poleIdx (regionAbove x')) y) := by
  obtain ⟨x, c, p, x', c', p', hp, hx', hm, ha2, hb2, hca, hcb⟩ :=
    doubleCollar_mate_cases hδ hK hab ha hb
  refine ⟨x, c, p, hp, ha2, hca, ?_⟩
  rcases hx : regionAcross x p with _ | ⟨x₁, p₁⟩
  · rw [doubleMate_none hx, Prod.mk.injEq, Prod.mk.injEq] at hm
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hm
    exact .inl ⟨rfl, hb2.trans ha2.symm, hcb⟩
  · rw [doubleMate_some hx, Prod.mk.injEq, Prod.mk.injEq] at hm
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hm
    exact .inr ⟨_, _, rfl, hx', hb2, hcb⟩

end Pairs

section Inner

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type} [TopologicalSpace H]
  {J : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  {D : Set M} {T : TetraSystem M D}

/-- **The move over an inner edge.**  Where the two tetrahedra at a glued face are linear in one
chart, a move with support in a given neighbourhood, fixed on the boundary and regular on the open
tetrahedra, makes the sewn chart smooth at the centre, with the velocity of `exists_faceBend`
along the line of `w`. -/
theorem exists_innerEdgeMove (hD : IsClosed D) {a b : Fin T.card × Fin 4}
    (hab : T.mate a = some b) {c : ℝ × ℝ × ℝ → M}
    (hc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ c 0) (A B : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ)
    (m ℓ : ℝ × ℝ × ℝ →L[ℝ] ℝ) {w : ℝ × ℝ × ℝ} (hw : m w = 1)
    (hA : ∀ x, 0 < m x → 0 < ℓ (A x)) (hB : ∀ x, m x < 0 → ℓ (B x) < 0)
    (hAB : ∀ x, m x = 0 → A x = B x) (hm : ∀ x, m x = 0 → x.2.2 = 0)
    (hf : ∀ᶠ x in 𝓝 0, T.sew a b x = c (if 0 ≤ m x then A x else B x)) :
    ∃ r > 0, ∀ V ∈ 𝓝 (T.sew a b 0), ∀ ε > (0 : ℝ),
      ∃ (Θ : M ≃ₜ M) (C : Set M) (G : (ContinuousMap.id M).Homotopy (Θ : C(M, M)))
        (γ : ℝ → ℝ × ℝ × ℝ),
        IsCompact C ∧ C ⊆ V ∧ (∀ t y, y ∉ C ∨ y ∈ D → G (t, y) = y) ∧
        (∀ y, (y ∉ C ∨ ∃ t, y ∈ T.chart t '' DualModel.openTetrahedron) →
          IsLocalDiffeomorphAt J J ∞ Θ y) ∧
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ (Θ ∘ T.sew a b) 0 ∧
        Continuous γ ∧ (∀ s, |s| < r → Θ (T.sew a b (s • w)) = c (γ s)) ∧
        (∀ s, 0 ≤ s → γ s = s • A w) ∧
        ∀ s < (0 : ℝ), ∃ d ∈ Icc (-ε) 1, HasDerivAt γ (B w + d • (A w - B w)) s := by
  obtain ⟨r, hr, hbend⟩ := exists_faceBend hc A B m ℓ hw hA hB hAB hf
  refine ⟨r, hr, fun V hV ε hε => ?_⟩
  have hsew : T.sew a b 0 ∉ D := TetraSystem.sew_notMem hab (mem_ball_self (by norm_num))
  obtain ⟨Θ, C, G, γ, hC, hCU, hfix, hreg, hrest⟩ := hbend _
    (inter_mem hV (hD.isOpen_compl.mem_nhds hsew)) _
    (ball_mem_nhds (0 : ℝ × ℝ × ℝ) (show (0 : ℝ) < 1 / 12 by norm_num)) ε hε
  refine ⟨Θ, C, G, γ, hC, hCU.trans inter_subset_left,
    fun t y hy => hfix t y (hy.elim id fun hD h => (hCU h).2 hD), fun y hy => hreg y ?_, hrest⟩
  refine hy.imp id fun ⟨t, ht⟩ => ?_
  rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
  exact sew_notMem_openTetrahedron T a b hz (hm z hz0) t ht

end Inner

variable {g : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h : 1 + g ≤ g + 2}
  {K : ℝ × ℝ × ℝ → ℂ} (hδ : IsRegionPattern g δ) (hK : IsRegionChart h δ K) {N : ℕ}
  (hN : ∀ x q, δ x q = referenceTriangle g N x q)
  {T : TetraSystem (BordismB.cylinder (atomSurface g).surface).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier)}

/-- An open point of a tetrahedron under a corner of the double is off the wall over the rims. -/
theorem planeProfile_ne_zero_of_mem_chart {t : Fin T.card} {x : RegionIndex g} {after c : Bool}
    {k : Fin 3} (ht : ∀ y, T.cell t y =
      (doublePattern hδ hK).layerPoint after (doubleIndex g (x, c), k) y)
    {y : (BordismB.cylinder (atomSurface g).surface).carrier}
    (hy : y ∈ T.chart t '' DualModel.openTetrahedron) :
    planeProfile g (plane (g := g)
      (BordismB.cylinderDiffeomorph (atomSurface g).surface y).2) ≠ 0 := by
  obtain ⟨p, hp, rfl⟩ := hy
  rw [T.chart_of_mem (DualModel.openTetrahedron_subset_openStar hp).1, ht,
    ((doublePattern hδ hK).cylinderDiffeomorph_layerPoint after _ _).2, doublePattern_tri,
    plane_sheet (hδ.profile_nonneg _ _)]
  exact (hδ.pos x _ (collapse_pos fun i => hp i)).ne'

variable {x : RegionIndex g} {l : Fin 3} (hx : regionAcross x l = none)
  (hl : l ≠ poleIdx (regionAbove x))
  {a b : Fin T.card × Fin 4} {after c : Bool}
  (ha : a.2 = liftPosition (poleIdx (regionAbove x)) l) (hb : b.2 = a.2)
  (haT : ∀ y, T.cell a.1 y =
    (doublePattern hδ hK).layerPoint after (doubleIndex g (x, c), poleIdx (regionAbove x)) y)
  (hbT : ∀ y, T.cell b.1 y =
    (doublePattern hδ hK).layerPoint after (doubleIndex g (x, !c), poleIdx (regionAbove x)) y)
include hN hx hl ha hb haT hbT

/-- **The move over a rim.**  A move with support in a given neighbourhood, fixed on the boundary
and regular on the open tetrahedra of the layers, makes the sewn chart smooth at the centre; along
the line across the face the first coordinate at the rim then increases with positive speed, the
others at most `κ` times as fast, and the height over the plane increases with positive speed. -/
theorem exists_rimEdgeMove (hab : T.mate a = some b) {L : Set (Fin T.card)}
    (hL : ∀ t ∈ L, ∃ x' after' c' k, ∀ y, T.cell t y =
      (doublePattern hδ hK).layerPoint after' (doubleIndex g (x', c'), k) y) :
    ∃ (Δ : ℝ × ℝ → ℝ × ℝ) (ρ κ : ℝ), 0 < ρ ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (rimPlace (g := g) Δ) 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), planeProfile g (Δ (0, s)) = 0) ∧
      (∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 0, ∃ q : stdSimplex ℝ (Fin 3),
        Δ (z.1 ^ 2, z.2.1) = referenceTriangle g N x q ∧ q l = z.1 ^ 2 ∧
          ∀ i, i ≠ l → i ≠ poleIdx (regionAbove x) → q i = 1 / 3 + z.2.1) ∧
      ∀ V ∈ 𝓝 (T.sew a b 0),
        ∃ (Θ : (BordismB.cylinder (atomSurface g).surface).carrier ≃ₜ
            (BordismB.cylinder (atomSurface g).surface).carrier)
          (C : Set (BordismB.cylinder (atomSurface g).surface).carrier)
          (G : (ContinuousMap.id _).Homotopy
            (Θ : C((BordismB.cylinder (atomSurface g).surface).carrier,
              (BordismB.cylinder (atomSurface g).surface).carrier)))
          (γ : ℝ → ℝ × ℝ × ℝ),
          IsCompact C ∧ C ⊆ V ∧
          (∀ t y, y ∉ C ∨ y ∈ (𝓡∂ (2 + 1)).boundary
              (BordismB.cylinder (atomSurface g).surface).carrier → G (t, y) = y) ∧
          (∀ y, (y ∉ C ∨ ∃ t ∈ L, y ∈ T.chart t '' DualModel.openTetrahedron) →
            IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ Θ y) ∧
          IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (Θ ∘ T.sew a b) 0 ∧
          ∀ s ∈ Ioo (-ρ) ρ,
            Θ (T.sew a b (s • (0, 0, if c then -1 else 1))) = rimPlace Δ (γ s) ∧
              (|(γ s).2.2| < 1 / 6 ∧ ∃ q : stdSimplex ℝ (Fin 3),
                Δ ((γ s).1 ^ 2, (γ s).2.1) = referenceTriangle g N x q ∧ q l = (γ s).1 ^ 2 ∧
                  ∀ i, i ≠ l → i ≠ poleIdx (regionAbove x) → q i = 1 / 3 + (γ s).2.1) ∧
              ∃ d v, 0 < d ∧ HasDerivAt γ (d, v) s ∧ ‖v‖ ≤ κ * d ∧ ∃ h > 0, HasDerivAt (fun s =>
                incl (BordismB.cylinderDiffeomorph (atomSurface g).surface
                  (rimPlace Δ (γ s))).2 2) h s := by
  obtain ⟨Δ, ρ, C₀, hρ, hc, hzero, hstraight, hmove⟩ :=
    exists_rimMove hδ hK hN hx hl ha hb (.of_forall haT) (.of_forall hbT)
  refine ⟨Δ, ρ, C₀, hρ, hc, hzero, hstraight, fun V hV => ?_⟩
  have hcl : IsClosed ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier) :=
    ModelWithCorners.isClosed_boundary (n := ∞) (by simp)
  obtain ⟨Θ, C, G, γ, hC, hCU, hfix, hreg, hrest⟩ := hmove _ (inter_mem hV
    (hcl.isOpen_compl.mem_nhds (TetraSystem.sew_notMem hab (mem_ball_self (by norm_num)))))
  refine ⟨Θ, C, G, γ, hC, hCU.trans inter_subset_left,
    fun t y hy => hfix t y (hy.elim id fun hD h => (hCU h).2 hD), fun y hy => hreg y ?_, hrest⟩
  refine hy.imp id fun ⟨t, ht, hyt⟩ => ?_
  obtain ⟨x', after', c', k, hcell⟩ := hL t ht
  exact planeProfile_ne_zero_of_mem_chart hδ hK hcell hyt

omit hx hl ha hb haT hbT
variable {x x' : RegionIndex g} {l l' : Fin 3} {a b : Fin T.card × Fin 4} {after after' c c' : Bool}
  {k k' : Fin 3}

/-- **The move over a shared edge** of two tetrahedra under corners: in the straight coordinates
about the centre, with the velocity between those of the two straight pieces up to `ε`. -/
theorem exists_sharedEdgeMove (hab : T.mate a = some b) {x₁ : RegionIndex g} {l₁ : Fin 3}
    (hx : regionAcross x l = some (x₁, l₁)) (hl : l ≠ k) (ha : a.2 = liftPosition k l)
    (haT : ∀ y, T.cell a.1 y =
      (doublePattern hδ hK).layerPoint after (doubleIndex g (x, c), k) y)
    (hbT : ∀ y, T.cell b.1 y =
      (doublePattern hδ hK).layerPoint after' (doubleIndex g (x', c'), k') y) :
    ∃ (χ : ℝ × ℝ × ℝ → (BordismB.cylinder (atomSurface g).surface).carrier)
      (A B : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ) (r : ℝ), 0 < r ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ 0 ∧
      (∀ᶠ z in 𝓝 0, layerCoord g N (χ z) = layerCoord g N (T.sew a b 0) + z) ∧
      (∀ w, layerCoord g N (T.sew a b 0) + A w =
        ∑ i, DualModel.bary (faceDiffeo b.2 w) i • layerVertex x' after' k' i) ∧
      (∀ w, layerCoord g N (T.sew a b 0) + B w =
        ∑ i, DualModel.bary (faceDiffeo a.2 (w.1, w.2.1, -w.2.2)) i • layerVertex x after k i) ∧
      ∀ V ∈ 𝓝 (T.sew a b 0), ∀ ε > (0 : ℝ),
        ∃ (Θ : (BordismB.cylinder (atomSurface g).surface).carrier ≃ₜ
            (BordismB.cylinder (atomSurface g).surface).carrier)
          (C : Set (BordismB.cylinder (atomSurface g).surface).carrier)
          (G : (ContinuousMap.id _).Homotopy
            (Θ : C((BordismB.cylinder (atomSurface g).surface).carrier,
              (BordismB.cylinder (atomSurface g).surface).carrier)))
          (γ : ℝ → ℝ × ℝ × ℝ),
          IsCompact C ∧ C ⊆ V ∧
          (∀ t y, y ∉ C ∨ y ∈ (𝓡∂ (2 + 1)).boundary
              (BordismB.cylinder (atomSurface g).surface).carrier → G (t, y) = y) ∧
          (∀ y, (y ∉ C ∨ ∃ t, y ∈ T.chart t '' DualModel.openTetrahedron) →
            IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ Θ y) ∧
          IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (Θ ∘ T.sew a b) 0 ∧
          Continuous γ ∧ (∀ s, |s| < r → Θ (T.sew a b (s • (0, 0, 1))) = χ (γ s)) ∧
          (∀ s, 0 ≤ s → γ s = s • A (0, 0, 1)) ∧
          ∀ s < (0 : ℝ), ∃ d ∈ Icc (-ε) 1,
            HasDerivAt γ (B (0, 0, 1) + d • (A (0, 0, 1) - B (0, 0, 1))) s := by
  obtain ⟨χ, A, B, m, ℓ, hχ, hm, hw, hA, hB, hAB, hf, hcoord, hAv, hBv⟩ :=
    exists_layerReading hδ hK hN hab haT hbT (ha ▸ (liftPosition_spec after k l hl).1)
      (planeProfile_pos_of_shared hK hx hl ha)
  obtain ⟨r, hr, hmove⟩ := exists_innerEdgeMove (ModelWithCorners.isClosed_boundary (n := ∞)
    (by simp)) hab hχ A B m ℓ hw hA hB hAB (fun w h => (hm w).symm.trans h) hf
  exact ⟨χ, A, B, r, hr, hχ, hcoord, hAv, hBv, hmove⟩

omit hN

/-- **The segment after a move at a face between straight tetrahedra**, for `|s| < r`.  At a rim
its first coordinate in the chart of the rim, whose foot is straight in the square of that
coordinate, increases with positive speed, the others at most `κ` times as fast, and so does the
height over the plane.  At a shared edge it is straight on one side in a
translate of the straight coordinates and on the other has velocity between those of the two
pieces, up to `ε`; the whole segment is where the coordinates at the centre are straight. -/
def IsLayerLine (a b : Fin (doubleCollar hδ hK).card × Fin 4) (N : ℕ) (r ε : ℝ)
    (Θ : (BordismB.cylinder (atomSurface g).surface).carrier ≃ₜ
      (BordismB.cylinder (atomSurface g).surface).carrier) : Prop :=
  (∃ (x : RegionIndex g) (c : Bool) (l : Fin 3) (Δ : ℝ × ℝ → ℝ × ℝ) (κ : ℝ)
    (γ : ℝ → ℝ × ℝ × ℝ),
    regionAcross x l = none ∧ a.2 = liftPosition (poleIdx (regionAbove x)) l ∧ b.2 = a.2 ∧
    (∀ y, (doubleCollar hδ hK).cell a.1 y = (doublePattern hδ hK).layerPoint (!regionAbove x)
      (doubleIndex g (x, c), poleIdx (regionAbove x)) y) ∧
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (rimPlace (g := g) Δ) 0 ∧
    (∀ᶠ s in 𝓝 (0 : ℝ), planeProfile g (Δ (0, s)) = 0) ∧
    (∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 0, ∃ q : stdSimplex ℝ (Fin 3),
      Δ (z.1 ^ 2, z.2.1) = referenceTriangle g N x q ∧ q l = z.1 ^ 2 ∧
        ∀ i, i ≠ l → i ≠ poleIdx (regionAbove x) → q i = 1 / 3 + z.2.1) ∧
    ∀ s ∈ Ioo (-r) r,
      Θ ((doubleCollar hδ hK).sew a b (s • (0, 0, if c then -1 else 1))) = rimPlace Δ (γ s) ∧
        (|(γ s).2.2| < 1 / 6 ∧ ∃ q : stdSimplex ℝ (Fin 3),
          Δ ((γ s).1 ^ 2, (γ s).2.1) = referenceTriangle g N x q ∧ q l = (γ s).1 ^ 2 ∧
            ∀ i, i ≠ l → i ≠ poleIdx (regionAbove x) → q i = 1 / 3 + (γ s).2.1) ∧
        ∃ d v, 0 < d ∧ HasDerivAt γ (d, v) s ∧ ‖v‖ ≤ κ * d ∧ ∃ h > 0, HasDerivAt (fun s =>
          incl (BordismB.cylinderDiffeomorph (atomSurface g).surface
            (rimPlace Δ (γ s))).2 2) h s) ∨
  ∃ (x x' : RegionIndex g) (c : Bool) (l l' : Fin 3)
    (χ : ℝ × ℝ × ℝ → (BordismB.cylinder (atomSurface g).surface).carrier)
    (A B : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ) (γ : ℝ → ℝ × ℝ × ℝ),
    regionAcross x l = some (x', l') ∧ a.2 = liftPosition (poleIdx (regionAbove x)) l ∧
    b.2 = liftPosition (poleIdx (regionAbove x')) l' ∧
    (∀ y, (doubleCollar hδ hK).cell a.1 y = (doublePattern hδ hK).layerPoint (!regionAbove x)
      (doubleIndex g (x, c), poleIdx (regionAbove x)) y) ∧
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ 0 ∧
    (∀ᶠ z in 𝓝 0, layerCoord g N (χ z) =
      layerCoord g N ((doubleCollar hδ hK).sew a b 0) + z) ∧
    (∀ w, layerCoord g N ((doubleCollar hδ hK).sew a b 0) + A w =
      ∑ i, DualModel.bary (faceDiffeo b.2 w) i •
        layerVertex x' (!regionAbove x') (poleIdx (regionAbove x')) i) ∧
    (∀ w, layerCoord g N ((doubleCollar hδ hK).sew a b 0) + B w =
      ∑ i, DualModel.bary (faceDiffeo a.2 (w.1, w.2.1, -w.2.2)) i •
        layerVertex x (!regionAbove x) (poleIdx (regionAbove x)) i) ∧
    Continuous γ ∧ (∀ s, |s| < r → Θ ((doubleCollar hδ hK).sew a b (s • (0, 0, 1))) = χ (γ s)) ∧
    (∀ s, |s| < r → layerCoord g N (χ (γ s)) =
      layerCoord g N ((doubleCollar hδ hK).sew a b 0) + γ s) ∧
    (∀ s, 0 ≤ s → γ s = s • A (0, 0, 1)) ∧
    ∀ s < (0 : ℝ), ∃ d ∈ Icc (-ε) 1,
      HasDerivAt γ (B (0, 0, 1) + d • (A (0, 0, 1) - B (0, 0, 1))) s

include hN

/-- **The moves at the glued faces between straight tetrahedra of the double**: the input of
`exists_bentSystem` there, with the segment described before the support. -/
theorem exists_layerMove {a b : Fin (doubleCollar hδ hK).card × Fin 4}
    (hab : (doubleCollar hδ hK).mate a = some b) (ha : ¬ IsCollarCore hδ hK a.1)
    (hb : ¬ IsCollarCore hδ hK b.1) :
    ∃ r > 0, ∀ V ∈ 𝓝 ((doubleCollar hδ hK).sew a b 0), ∀ ε > (0 : ℝ),
      ∃ (Θ : (BordismB.cylinder (atomSurface g).surface).carrier ≃ₜ
          (BordismB.cylinder (atomSurface g).surface).carrier)
        (C : Set (BordismB.cylinder (atomSurface g).surface).carrier)
        (G : (ContinuousMap.id _).Homotopy
          (Θ : C((BordismB.cylinder (atomSurface g).surface).carrier,
            (BordismB.cylinder (atomSurface g).surface).carrier))),
        IsCompact C ∧ C ⊆ V ∧
        (∀ t y, y ∉ C ∨ y ∈ (𝓡∂ (2 + 1)).boundary
            (BordismB.cylinder (atomSurface g).surface).carrier → G (t, y) = y) ∧
        (∀ y, (y ∉ C ∨ ∃ t, ¬ IsCollarCore hδ hK t ∧
            y ∈ (doubleCollar hδ hK).chart t '' DualModel.openTetrahedron) →
          IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ Θ y) ∧
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
          (Θ ∘ (doubleCollar hδ hK).sew a b) 0 ∧
        IsLayerLine hδ hK a b N r ε Θ := by
  obtain ⟨x, c, l, hl, ha2, hca, ⟨hx, hb2, hcb⟩ | ⟨x', l', hx, -, hb2, hcb⟩⟩ :=
    doubleCollar_edge_cases hδ hK hab ha hb
  · obtain ⟨Δ, ρ, C₀, hρ, hc, hzero, hstraight, hmove⟩ :=
      exists_rimEdgeMove hδ hK hN hx hl ha2 hb2 hca hcb hab
        (L := {t | ¬ IsCollarCore hδ hK t}) fun t ht => by
          obtain ⟨x, c, h⟩ := doubleCollar_cases hδ hK t ht
          exact ⟨x, _, c, _, h⟩
    refine ⟨ρ, hρ, fun V hV ε _ => ?_⟩
    obtain ⟨Θ, C, G, γ, hC, hCV, hfix, hreg, hsew, hline⟩ := hmove V hV
    exact ⟨Θ, C, G, hC, hCV, hfix, hreg, hsew,
      .inl ⟨x, c, l, Δ, C₀, γ, hx, ha2, hb2, hca, hc, hzero, hstraight, hline⟩⟩
  · obtain ⟨χ, A, B, r, hr, hχ, hcoord, hA, hB, hmove⟩ :=
      exists_sharedEdgeMove hδ hK hN hab hx hl ha2 hca hcb
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hcoord
    set u := A (0, 0, 1)
    set v := B (0, 0, 1)
    set M := ‖u‖ + ‖v‖ + 1
    refine ⟨min r (η / (2 * M)), lt_min hr (by positivity), fun V hV ε hε => ?_⟩
    obtain ⟨Θ, C, G, γ, hC, hCV, hfix, hreg, hsew, hγc, hmoved, hγp, hγn⟩ :=
      hmove V hV (min ε 1) (lt_min hε one_pos)
    -- the velocity is bounded, so the segment stays in the domain of the coordinates
    have hbound : ∀ s : ℝ, ‖γ s‖ ≤ 2 * M * |s| := fun s => by
      rcases le_or_gt 0 s with h | h
      · rw [hγp s h, norm_smul, Real.norm_eq_abs, mul_comm]
        gcongr
        linarith [norm_nonneg u, norm_nonneg v]
      · have h0 : γ 0 = 0 := by simpa using hγp 0 le_rfl
        choose! d hd hder using hγn
        have := norm_image_sub_le_of_norm_deriv_right_le_segment hγc.continuousOn
          (fun t (ht : t ∈ Ico s 0) => (hder t ht.2).hasDerivWithinAt)
          (C := 2 * M) (fun t ht => ?_) 0 (right_mem_Icc.2 h.le)
        · simpa [h0, abs_of_neg h] using this
        · have h1 : |d t| ≤ 1 := abs_le.2 ⟨by linarith [(hd t ht.2).1, min_le_right ε 1],
            (hd t ht.2).2⟩
          calc ‖v + d t • (u - v)‖ ≤ ‖v‖ + |d t| * ‖u - v‖ :=
                (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
            _ ≤ ‖v‖ + 1 * (‖u‖ + ‖v‖) := by gcongr; exact norm_sub_le u v
            _ ≤ 2 * M := by linarith [norm_nonneg u, norm_nonneg v]
    exact ⟨Θ, C, G, hC, hCV, hfix,
      fun y hy => hreg y (hy.imp_right fun ⟨t, _, ht⟩ => ⟨t, ht⟩), hsew,
      .inr ⟨x, x', c, l, l', χ, A, B, γ, hx, ha2, hb2, hca, hχ, hcoord, hA, hB, hγc,
        fun s hs => hmoved s (hs.trans_le (min_le_left _ _)),
        fun s hs => hball <| by
          rw [dist_zero_right]
          refine (hbound s).trans_lt ?_
          rw [← lt_div_iff₀' (by positivity)]
          exact hs.trans_le (min_le_right _ _),
        hγp, fun s hs => by
          obtain ⟨d, hd, h⟩ := hγn s hs
          exact ⟨d, ⟨le_trans (neg_le_neg (min_le_left _ _)) hd.1, hd.2⟩, h⟩⟩⟩

end FieldTheoryResults.Orbifold
