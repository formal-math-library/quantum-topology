/-
The straight collar of the double made regular off the roofs without moving more than near the
centres of its faces.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.BelowRoof
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerEnds
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerFaces
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerMates

/-!
# The system of the layers

Given moves at the glued and at the free faces between the straight tetrahedra, one homeomorphism
of the cylinder agrees with the collar on the ends, makes the straight collar system of the double
regular and is, off the part under the roofs, a product of these moves: each straight tetrahedron
keeps its straight position off given neighbourhoods of the centres of its faces.

## Main results

* `FieldTheoryResults.Orbifold.exists_freshMove`: the move at the face of a straight tetrahedron at the top.
* `FieldTheoryResults.Orbifold.exists_layerSystem`: the regular system.
-/

open Set Filter Function Topology DefectTQFT
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {g N : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h₀ : 1 + g ≤ g + 2}
  {K : ℝ × ℝ × ℝ → ℂ} (hδ : IsRegionPattern g δ) (hK : IsRegionChart h₀ δ K)

/-- A free face of a straight tetrahedron is opposite its new vertex. -/
theorem exists_freshFace {a : Fin (doubleCollar hδ hK).card × Fin 4}
    (ha : ¬ IsCollarCore hδ hK a.1) (hm : (doubleCollar hδ hK).mate a = none) :
    ∃ x c, (∀ y, (doubleCollar hδ hK).cell a.1 y =
        (doublePattern hδ hK).layerPoint (!regionAbove x)
          (doubleIndex g (x, c), poleIdx (regionAbove x)) y) ∧
      a.2 = freshPosition (!regionAbove x) (poleIdx (regionAbove x)) := by
  obtain ⟨x, c, hcell, -, ⟨b, hold, -⟩, hside⟩ := doubleCollar_faces hδ hK a.1 ha
  refine ⟨x, c, hcell, ?_⟩
  by_contra h
  rcases eq_or_ne a.2 (oldPosition (!regionAbove x) (poleIdx (regionAbove x))) with e | e
  · exact Option.some_ne_none b (hold.symm.trans (e ▸ hm))
  · obtain ⟨b', hb', -⟩ := hside a.2 h e
    exact Option.some_ne_none b' (hb'.symm.trans hm)

/-- A face of a straight tetrahedron on the part under the roofs is opposite its old vertex. -/
theorem exists_oldFace {a b : Fin (doubleCollar hδ hK).card × Fin 4}
    (hab : (doubleCollar hδ hK).mate a = some b) (ha : IsCollarCore hδ hK a.1)
    (hb : ¬ IsCollarCore hδ hK b.1) :
    ∃ x c, (∀ y, (doubleCollar hδ hK).cell b.1 y =
        (doublePattern hδ hK).layerPoint (!regionAbove x)
          (doubleIndex g (x, c), poleIdx (regionAbove x)) y) ∧
      b.2 = oldPosition (!regionAbove x) (poleIdx (regionAbove x)) := by
  obtain ⟨x, c, hcell, hfresh, -, hside⟩ := doubleCollar_faces hδ hK b.1 hb
  have hba := (doubleCollar hδ hK).mate_symm a b hab
  refine ⟨x, c, hcell, ?_⟩
  by_contra h
  rcases eq_or_ne b.2 (freshPosition (!regionAbove x) (poleIdx (regionAbove x))) with e | e
  · exact Option.some_ne_none a (hba.symm.trans
      ((congrArg (doubleCollar hδ hK).mate
        (show b = (b.1, freshPosition (!regionAbove x) (poleIdx (regionAbove x))) from
          Prod.ext rfl e)).trans hfresh))
  · obtain ⟨a', ha', hn⟩ := hside b.2 e h
    exact hn ((Option.some.inj (hba.symm.trans ha')) ▸ ha)

/-- A map that is the collar of the upper end near the centre of a face is it on a small box. -/
theorem exists_delta_of_collar {S : BordismB.ClosedOrientedManifold 2}
    {T : TetraSystem (BordismB.cylinder S).carrier
      ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier)}
    {k : (BordismB.cylinder S).carrier → (BordismB.cylinder S).carrier} {a : Fin T.card × Fin 4}
    {γ : ℝ × ℝ → S.carrier}
    (h : (fun w => k (T.faceMap a w)) =ᶠ[𝓝[{w : ℝ × ℝ × ℝ | 0 ≤ w.2.2}] 0]
      collarChart (BordismB.cylinder S).outCollar γ) :
    ∃ δ > 0, ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
      k (T.chart a.1 (TetraSystem.inward a.2 u v s)) =
        (BordismB.cylinder S).outCollar (Manifold.halfLineMk s, γ (u, v)) := by
  obtain ⟨η, hη, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h
  refine ⟨η, hη, fun u v s hu hv h0 hs => ?_⟩
  have hw : ((u, v, s) : ℝ × ℝ × ℝ) ∈ Metric.ball 0 η := by
    simp [Prod.norm_def, abs_of_nonneg h0, hu, hv, hs]
  have e : k (T.faceMap a (u, v, s)) = collarChart (BordismB.cylinder S).outCollar γ (u, v, s) :=
    hsub ⟨hw, h0⟩
  rwa [TetraSystem.faceMap, TetraSystem.faceDiffeo_apply] at e

/-- **The move at the top of a straight tetrahedron.**  With support in a given neighbourhood of
the centre it makes the face the collar of the upper end; the line out of the boundary stays a
graph over the depth, its foot moving along the shear of the face. -/
theorem exists_freshMove {a : Fin (doubleCollar hδ hK).card × Fin 4}
    (ha : ¬ IsCollarCore hδ hK a.1) (hm : (doubleCollar hδ hK).mate a = none) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (x : RegionIndex g) (c : Bool),
      (∀ y, (doubleCollar hδ hK).cell a.1 y =
        (doublePattern hδ hK).layerPoint (!regionAbove x)
          (doubleIndex g (x, c), poleIdx (regionAbove x)) y) ∧
      a.2 = freshPosition (!regionAbove x) (poleIdx (regionAbove x)) ∧
      ∃ r > 0, ∀ V ∈ 𝓝 ((doubleCollar hδ hK).faceMap a 0),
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
          (∀ y, (y ∉ C ∨ ∃ t, y ∈ (doubleCollar hδ hK).chart t '' DualModel.openTetrahedron) →
            IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ Θ y) ∧
          (∀ᶠ w in 𝓝[{w : ℝ × ℝ × ℝ | 0 ≤ w.2.2}] 0, Θ ((doubleCollar hδ hK).faceMap a w) =
            collarChart (BordismB.cylinder (atomSurface g).surface).outCollar
              ((doublePattern hδ hK).centreGerm (doubleIndex g (x, c))) w) ∧
          ContinuousOn γ (Ico 0 r) ∧ γ 0 = 0 ∧
          (∀ t ∈ Ico 0 r, Θ ((doubleCollar hδ hK).faceMap a (0, 0, t)) =
            collarChart (BordismB.cylinder (atomSurface g).surface).outCollar
              ((doublePattern hδ hK).centreGerm (doubleIndex g (x, c))) (γ t)) ∧
          ∀ t ∈ Ioo 0 r, ∃ q ∈ Icc 0 (1 + ε), ∃ d > 0, HasDerivAt γ
            (q * ((if poleIdx (regionAbove x) = 0 then 1 / 4 else 0) - 1 / 12),
              q * ((if poleIdx (regionAbove x) = 1 then 1 / 4 else 0) - 1 / 12), d) t := by
  obtain ⟨x, c, hcell, ha2⟩ := exists_freshFace hδ hK ha hm
  refine ⟨x, c, hcell, ha2, exists_outEndMove (doubleCollar hδ hK)
    ((isSmooth_doublePattern hδ hK).isLocalDiffeomorphAt _) _ _ ?_ hε⟩
  filter_upwards [chart_freshFace (doublePattern hδ hK) hcell ha2] with w hw h0
  rw [hw h0, collarChart]
  refine congrArg (fun p => (BordismB.cylinder (atomSurface g).surface).outCollar
    (_, (doublePattern hδ hK).centreGerm _ p)) (Prod.ext ?_ ?_) <;> simp only <;> split_ifs <;> ring

variable (hN : ∀ x q, δ x q = referenceTriangle g N x q)
  {U : Fin (doubleCollar hδ hK).card × Fin 4 →
    Set (BordismB.cylinder (atomSurface g).surface).carrier}
  (hU : ∀ a, U a ∈ 𝓝 ((doubleCollar hδ hK).faceMap a 0))
  (Extra : Fin (doubleCollar hδ hK).card × Fin 4 →
    ((BordismB.cylinder (atomSurface g).surface).carrier ≃ₜ
      (BordismB.cylinder (atomSurface g).surface).carrier) → Prop)
  (hglued : ∀ a b, (doubleCollar hδ hK).mate a = some b → ¬ IsCollarCore hδ hK a.1 →
    ¬ IsCollarCore hδ hK b.1 → (doubleCollar hδ hK).outgoing a = true →
    ∀ V ∈ 𝓝 ((doubleCollar hδ hK).sew a b 0),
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
          IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ Θ y) ∧
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (Θ ∘ (doubleCollar hδ hK).sew a b) 0 ∧
        Extra a Θ)
  (hfree : ∀ a, (doubleCollar hδ hK).mate a = none → ¬ IsCollarCore hδ hK a.1 →
    ∀ V ∈ 𝓝 ((doubleCollar hδ hK).faceMap a 0),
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
          IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ Θ y) ∧
        (∃ γ : ℝ × ℝ → (atomSurface g).surface.carrier,
          IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ γ 0 ∧
          (fun w => Θ ((doubleCollar hδ hK).faceMap a w)) =ᶠ[𝓝[{w : ℝ × ℝ × ℝ | 0 ≤ w.2.2}] 0]
            collarChart (BordismB.cylinder (atomSurface g).surface).outCollar γ) ∧
        Extra a Θ)
include hN hU hglued hfree

/-- **The system of the layers.**  A homeomorphism that is the collar on the ends makes the
straight collar of the double regular; off the part under the roofs it is smooth on the straight tetrahedra and a product of
the moves
at the centres of the faces, each the given one where the others' neighbourhoods are avoided, and
the identity off all of them. -/
theorem exists_layerSystem (A : RegionCollar hδ hK) :
    ∃ (e k : (BordismB.cylinder (atomSurface g).surface).carrier ≃ₜ
        (BordismB.cylinder (atomSurface g).surface).carrier)
      (he : e '' (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier =
        (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier),
      ((doubleCollar hδ hK).map e he).IsRegular ∧
      ((doubleCollar hδ hK).map e he).IsOriented
        (BordismB.cylinder (atomSurface g).surface).orientation ∧
      (∀ y, e ((BordismB.cylinder (atomSurface g).surface).inEnd y) =
        A.map ((BordismB.cylinder (atomSurface g).surface).inEnd y)) ∧
      (∀ y, e ((BordismB.cylinder (atomSurface g).surface).outEnd y) =
        A.map ((BordismB.cylinder (atomSurface g).surface).outEnd y)) ∧
      (∀ z ∈ range ((doublePattern hδ hK).shrink (doublePole g δ true) ∘
          (doublePattern hδ hK).shrink (doublePole g δ false)),
        k z = z ∧ e z ∈ range ((doublePattern hδ hK).shrink (doublePole g δ true) ∘
          (doublePattern hδ hK).shrink (doublePole g δ false))) ∧
      (∀ z ∉ range ((doublePattern hδ hK).shrink (doublePole g δ true) ∘
          (doublePattern hδ hK).shrink (doublePole g δ false)),
        e z = k z ∧ e z ∉ range ((doublePattern hδ hK).shrink (doublePole g δ true) ∘
          (doublePattern hδ hK).shrink (doublePole g δ false))) ∧
      (∀ t, ¬ IsCollarCore hδ hK t → ∀ p ∈ DualModel.openTetrahedron,
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (k ∘ (doubleCollar hδ hK).chart t) p) ∧
      (∀ a, ¬ IsCollarCore hδ hK a.1 →
        (∀ b, (doubleCollar hδ hK).mate a = some b →
          ¬ IsCollarCore hδ hK b.1 ∧ (doubleCollar hδ hK).outgoing a = true) →
        ∃ Θ, Extra a Θ ∧ (∀ᶠ y in 𝓝 ((doubleCollar hδ hK).faceMap a 0), k y = Θ y) ∧
          ∀ y, (∀ a', ¬ IsCollarCore hδ hK a'.1 →
            (∀ b, (doubleCollar hδ hK).mate a' = some b →
              ¬ IsCollarCore hδ hK b.1 ∧ (doubleCollar hδ hK).outgoing a' = true) →
            a' ≠ a → y ∉ U a') → k y = Θ y) ∧
      ∀ y, (∀ a, ¬ IsCollarCore hδ hK a.1 →
        (∀ b, (doubleCollar hδ hK).mate a = some b →
          ¬ IsCollarCore hδ hK b.1 ∧ (doubleCollar hδ hK).outgoing a = true) →
        y ∉ U a) → k y = y := by
  have : ConnectedSpace (atomSurface g).surface.carrier :=
    inferInstanceAs (ConnectedSpace (SkeinStructure.GraphBasis.Model.surface g).carrier)
  set P := doublePattern hδ hK
  set R := range (P.shrink (doublePole g δ true) ∘ P.shrink (doublePole g δ false))
  have hs := isSmooth_doublePattern hδ hK
  have hR : IsClosed R := (isCompact_range ((P.shrink _).continuous.comp
    (P.shrink _).continuous)).isClosed
  obtain ⟨k, G, hGB, -, hkB, hkR, hkopen, hksew, hkfree, hkExtra, hkout⟩ :=
    exists_bentSystem (doubleCollar hδ hK) {t | IsCollarCore hδ hK t}
      (fun t ht p hp => by
        obtain ⟨x, c, hcell⟩ := doubleCollar_cases hδ hK t ht
        exact isLocalDiffeomorphAt_layerChart hδ hK hN hcell hp)
      hR (fun a ha hm => doubleCollar_faceMap_notMem hδ hK ha hm) hU
      (fun a f => ∃ γ : ℝ × ℝ → (atomSurface g).surface.carrier,
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ γ 0 ∧
        f =ᶠ[𝓝[{w : ℝ × ℝ × ℝ | 0 ≤ w.2.2}] 0]
          collarChart (BordismB.cylinder (atomSurface g).surface).outCollar γ)
      (fun a f f' e ⟨γ, hγ, h⟩ => ⟨γ, hγ, e.trans h⟩) Extra hglued hfree
  have hkB' : k '' (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier =
      (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier :=
    (image_congr hkB).trans (image_id' _)
  have hkσ : ∀ z ∈ R, k z = z := fun z hz => hkR.self_of_nhdsSet z hz
  obtain ⟨i, -⟩ := P.surjective (doublePole g δ true)
  have hor := (P.isOriented_straightCollar (doublePole g δ true) (doublePole g δ false) hs i
    ).map_of_homotopy k hkB' G fun t x hx => (hGB t x hx).symm ▸ hx
  obtain ⟨e, he, heout, hetop, hein, heor, hereg⟩ :=
    P.exists_regular_belowRoof (doublePole g δ true) (doublePole g δ false) hs k hkB' hkB
      (fun z => hkσ _ ⟨z, rfl⟩) hor
      hkopen hksew
      (fun a hm ha => by
        obtain ⟨γ, hγ, h⟩ := hkfree a hm ha
        obtain ⟨η, hη, hη'⟩ := exists_delta_of_collar h
        exact ⟨η, hη, γ, hγ, hη'⟩)
      (fun a b hab ha hb => by
        obtain ⟨x, c, hcell, hb2⟩ := exists_oldFace hδ hK hab ha hb
        obtain ⟨Γ, hΓ, hev⟩ := exists_oldGerm hδ hK hN hcell hb2
        have h0 : Γ 0 ∈ R := (hev.self_of_nhds.2.1) le_rfl
        refine ⟨Γ, hΓ, ?_⟩
        filter_upwards [hev, hΓ.contMDiffAt.continuousAt.eventually
          (eventually_nhdsSet_iff_forall.1 hkR _ h0)] with w hw hkw
        exact ⟨fun hs0 => (congrArg k (hw.1 hs0)).trans hkw, hw.2.1⟩)
      A.map A.motion A.motion_boundary A.motion_outEnd A.motionEnd A.map_inEnd A.smooth
  have hkout' : ∀ z ∉ R, k z ∉ R := fun z hz h =>
    hz (k.injective (hkσ _ h) ▸ h)
  refine ⟨e, k, he, hereg, heor, fun y => (hein y).trans (A.map_inEnd y).symm,
    fun y => (hetop y).trans (A.map_outEnd y).symm, fun z hz => ⟨hkσ z hz, ?_⟩,
    fun z hz => ⟨heout z hz, (heout z hz).symm ▸ hkout' z hz⟩,
    fun t ht p hp => hkopen t ht p hp, hkExtra, hkout⟩
  by_contra hn
  have hz' : k.symm (e z) ∉ R := fun h => hn (by
    have := hkσ _ h
    rw [k.apply_symm_apply] at this
    rwa [this])
  exact hz' ((e.injective ((heout _ hz').trans (k.apply_symm_apply _))).symm ▸ hz)

end FieldTheoryResults.Orbifold

end
