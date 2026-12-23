/-
The segments across the faces of the layers with the differentials of their moves.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Bends.FaceBend
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Bends.RimMove
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Bends.TopMove
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerLegs

/-!
# The segments with their differentials

A framing of a leg is carried by the moves along the segments across the faces.  These are the
segments of `IsLayerLine` and `IsTopLine` together with what the differential of the move does on
them to the vectors along the face.

## Main definitions

* `FurtherProofs.Orbifold.IsBentLine`: the segment at a glued face with its differential.
* `FurtherProofs.Orbifold.IsBentTopLine`: the segment at a face at the top with its differential.

## Main results

* `FurtherProofs.Orbifold.exists_bentLayerMove`: the moves at the glued faces.
* `FurtherProofs.Orbifold.exists_bentFreshMove`: the moves at the top.
-/

open Set Filter Function Topology Metric DefectTQFT
open DefectTQFT.TetraSystem (faceDiffeo)
open FieldTheoryResults.Orbifold
open scoped Manifold ContDiff unitInterval
open Canon.RegularFunction (incl)

noncomputable section

namespace FurtherProofs.Orbifold

variable {g : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h₀ : 1 + g ≤ g + 2}
  {K : ℝ × ℝ × ℝ → ℂ} (hδ : IsRegionPattern g δ) (hK : IsRegionChart h₀ δ K)

/-- **The segment after a move at a glued face, with the differential of the move.**  The segment
of `IsLayerLine`, at a rim through the centre of its chart in a narrower band of heights, straight
about each of its points, at most twice as fast across as along and with the height changing little
across against its change along; moreover the move sends a vector along the face at a rim to its
shifted weights and at a shared edge to its straight coordinates, which are straight near each point
of the segment. -/
def IsBentLine (a b : Fin (doubleCollar hδ hK).card × Fin 4) (N : ℕ) (r ε : ℝ)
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
    κ ≤ 2 ∧ γ 0 = 0 ∧ ∀ s ∈ Ioo (-r) r,
      Θ ((doubleCollar hδ hK).sew a b (s • (0, 0, if c then -1 else 1))) = rimPlace Δ (γ s) ∧
        (|(γ s).2.2| < 1 / 24 ∧ ∀ᶠ z in 𝓝 (γ s), ∃ q : stdSimplex ℝ (Fin 3),
          Δ (z.1 ^ 2, z.2.1) = referenceTriangle g N x q ∧ q l = z.1 ^ 2 ∧
            ∀ i, i ≠ l → i ≠ poleIdx (regionAbove x) → q i = 1 / 3 + z.2.1) ∧
        (∃ d v, 0 < d ∧ HasDerivAt γ (d, v) s ∧ ‖v‖ ≤ κ * d ∧ ∃ h > 0, HasDerivAt (fun s =>
          incl (BordismB.cylinderDiffeomorph (atomSurface g).surface
            (rimPlace Δ (γ s))).2 2) h s ∧
          ∃ h₂, HasDerivAt (fun u => incl (BordismB.cylinderDiffeomorph (atomSurface g).surface
            (rimPlace Δ (γ s + (0, u, 0)))).2 2) h₂ 0 ∧ 4 * (κ + 1) * |h₂| * d ≤ h) ∧
        IsRimTransversal a b x l (!regionAbove x) Δ Θ (s • (0, 0, if c then -1 else 1)) (γ s)) ∨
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
    (∀ s, |s| < r → ∀ᶠ z in 𝓝 (γ s), layerCoord g N (χ z) =
      layerCoord g N ((doubleCollar hδ hK).sew a b 0) + z) ∧
    (∀ s, 0 ≤ s → γ s = s • A (0, 0, 1)) ∧
    (∀ s < (0 : ℝ), ∃ d ∈ Icc (-ε) 1,
      HasDerivAt γ (B (0, 0, 1) + d • (A (0, 0, 1) - B (0, 0, 1))) s) ∧
    ∀ s, |s| < r → ∃ (Γ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ),
      Θ ∘ (doubleCollar hδ hK).sew a b =ᶠ[𝓝 (s • (0, 0, 1))] χ ∘ Γ ∧
        Γ (s • (0, 0, 1)) = γ s ∧ HasFDerivAt Γ L (s • (0, 0, 1)) ∧
        ∀ w : ℝ × ℝ × ℝ, w.2.2 = 0 → L w = A w

/-- **The segment at a face at the top, with the differential of the move.**  The segment of
`IsTopLine`; moreover the move changes the foot of a vector parallel to the face by a multiple of
the shear only. -/
def IsBentTopLine (a : Fin (doubleCollar hδ hK).card × Fin 4) (r ε : ℝ)
    (Θ : (BordismB.cylinder (atomSurface g).surface).carrier ≃ₜ
      (BordismB.cylinder (atomSurface g).surface).carrier) : Prop :=
  ∃ (x : RegionIndex g) (c : Bool) (γ : ℝ → ℝ × ℝ × ℝ),
    (∀ y, (doubleCollar hδ hK).cell a.1 y = (doublePattern hδ hK).layerPoint (!regionAbove x)
      (doubleIndex g (x, c), poleIdx (regionAbove x)) y) ∧
    a.2 = freshPosition (!regionAbove x) (poleIdx (regionAbove x)) ∧
    (∀ᶠ w in 𝓝[{w : ℝ × ℝ × ℝ | 0 ≤ w.2.2}] 0, Θ ((doubleCollar hδ hK).faceMap a w) =
      collarChart (BordismB.cylinder (atomSurface g).surface).outCollar
        ((doublePattern hδ hK).centreGerm (doubleIndex g (x, c))) w) ∧
    ContinuousOn γ (Ico 0 r) ∧ γ 0 = 0 ∧
    (∀ t ∈ Ico 0 r, Θ ((doubleCollar hδ hK).faceMap a (0, 0, t)) =
      collarChart (BordismB.cylinder (atomSurface g).surface).outCollar
        ((doublePattern hδ hK).centreGerm (doubleIndex g (x, c))) (γ t)) ∧
    (∀ t ∈ Ioo 0 r, ∃ q ∈ Icc 0 (1 + ε), ∃ d > 0, HasDerivAt γ
      (q * ((if poleIdx (regionAbove x) = 0 then 1 / 4 else 0) - 1 / 12),
        q * ((if poleIdx (regionAbove x) = 1 then 1 / 4 else 0) - 1 / 12), d) t) ∧
    ∀ t ∈ Ioo 0 r, ∃ (Γ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ),
      Θ ∘ (doubleCollar hδ hK).faceMap a =ᶠ[𝓝 (0, 0, t)]
          collarChart (BordismB.cylinder (atomSurface g).surface).outCollar
            ((doublePattern hδ hK).centreGerm (doubleIndex g (x, c))) ∘ Γ ∧
        Γ (0, 0, t) = γ t ∧ HasFDerivAt Γ L (0, 0, t) ∧ ∀ w : ℝ × ℝ × ℝ, w.2.2 = 0 →
          ∃ k, (L w).1 = w.1 + k * ((if poleIdx (regionAbove x) = 0 then 1 / 4 else 0) - 1 / 12) ∧
            (L w).2.1 =
              w.2.1 + k * ((if poleIdx (regionAbove x) = 1 then 1 / 4 else 0) - 1 / 12)

variable {N : ℕ} (hN : ∀ x q, δ x q = referenceTriangle g N x q)
include hN in
/-- **The moves at the glued faces between straight tetrahedra, with their differentials.** -/
theorem exists_bentLayerMove {a b : Fin (doubleCollar hδ hK).card × Fin 4}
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
        IsBentLine hδ hK a b N r ε Θ := by
  obtain ⟨x, c, l, hl, ha2, hca, ⟨hx, hb2, hcb⟩ | ⟨x', l', hx, -, hb2, hcb⟩⟩ :=
    doubleCollar_edge_cases hδ hK hab ha hb
  · obtain ⟨Δ, ρ, C₀, hρ, hC₀, hc, hzero, hstraight, hmove⟩ :=
      exists_shearRimMove hδ hK hN hx hl ha2 hb2 hca hcb hab
        (O := {t | ¬ IsCollarCore hδ hK t}) fun t ht => by
          obtain ⟨x, c, h⟩ := doubleCollar_cases hδ hK t ht
          exact ⟨x, _, c, _, h⟩
    refine ⟨ρ, hρ, fun V hV ε _ => ?_⟩
    obtain ⟨Θ, C, G, γ, hC, hCV, hfix, hreg, hsew, hγ0, hline⟩ := hmove V hV
    exact ⟨Θ, C, G, hC, hCV, hfix, hreg, hsew,
      .inl ⟨x, c, l, Δ, C₀, γ, hx, ha2, hb2, hca, hc, hzero, hstraight, hC₀, hγ0, hline⟩⟩
  · obtain ⟨χ, A, B, m, ℓ, hχ, hm, hw, hA', hB', hAB, hf, hcoord, hA, hB⟩ :=
      exists_layerReading hδ hK hN hab hca hcb (ha2 ▸ (liftPosition_spec _ _ l hl).1)
        (planeProfile_pos_of_shared hK hx hl ha2)
    obtain ⟨r, hr, hbend⟩ := exists_shearFaceBend hχ A B m ℓ hw hA' hB' hAB hf
    have hD : IsClosed
        ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier) :=
      ModelWithCorners.isClosed_boundary (n := ∞) (by simp)
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hcoord
    set u := A (0, 0, 1)
    set v := B (0, 0, 1)
    set M := ‖u‖ + ‖v‖ + 1
    refine ⟨min r (η / (2 * M)), lt_min hr (by positivity), fun V hV ε hε => ?_⟩
    have hsew₀ := TetraSystem.sew_notMem hab (mem_ball_self (by norm_num))
    obtain ⟨Θ, C, G, γ, hC, hCV, hfix, hreg, hsew, hγc, hmoved, hγp, hγn, htrans⟩ :=
      hbend _ (inter_mem hV (hD.isOpen_compl.mem_nhds hsew₀)) _
        (ball_mem_nhds (0 : ℝ × ℝ × ℝ) (show (0 : ℝ) < 1 / 12 by norm_num))
        (min ε 1) (lt_min hε one_pos)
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
    exact ⟨Θ, C, G, hC, hCV.trans inter_subset_left,
      fun t y hy => hfix t y (hy.elim id fun hD h => (hCV h).2 hD),
      fun y hy => hreg y (hy.imp_right fun ⟨t, _, ht⟩ => by
        rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
        exact sew_notMem_openTetrahedron _ a b hz ((hm z).symm.trans hz0) t ht), hsew,
      .inr ⟨x, x', c, l, l', χ, A, B, γ, hx, ha2, hb2, hca, hχ, hcoord, hA, hB, hγc,
        fun s hs => hmoved s (hs.trans_le (min_le_left _ _)),
        fun s hs => mem_of_superset (isOpen_ball.mem_nhds (show γ s ∈ ball 0 η by
          rw [mem_ball_zero_iff]
          refine (hbound s).trans_lt ?_
          rw [← lt_div_iff₀' (by positivity)]
          exact hs.trans_le (min_le_right _ _))) fun z hz => hball hz,
        hγp, fun s hs => by
          obtain ⟨d, hd, h⟩ := hγn s hs
          exact ⟨d, ⟨le_trans (neg_le_neg (min_le_left _ _)) hd.1, hd.2⟩, h⟩,
        fun s hs => by
          obtain ⟨Γ, L, h₁, h₂, h₃, h₄⟩ := htrans s (hs.trans_le (min_le_left _ _))
          exact ⟨Γ, L, h₁, h₂, h₃, fun w hw => h₄ w ((hm w).trans hw)⟩⟩⟩

/-- **The move at the top of a straight tetrahedron, with its differential.** -/
theorem exists_bentFreshMove {a : Fin (doubleCollar hδ hK).card × Fin 4}
    (ha : ¬ IsCollarCore hδ hK a.1) (hm : (doubleCollar hδ hK).mate a = none) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ r > 0, ∀ V ∈ 𝓝 ((doubleCollar hδ hK).faceMap a 0),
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
        IsBentTopLine hδ hK a r ε Θ := by
  obtain ⟨x, c, hcell, ha2⟩ := exists_freshFace hδ hK ha hm
  set V₀ := BordismB.cylinder (atomSurface g).surface
  obtain ⟨r, hr, hmove⟩ := exists_shearTopMove V₀.isOpenEmbedding_outCollar
    V₀.isLocalDiffeomorph_outCollar outCollar_mem_boundary_iff
    ((isSmooth_doublePattern hδ hK).isLocalDiffeomorphAt (doubleIndex g (x, c)))
    ((if poleIdx (regionAbove x) = 0 then 1 / 4 else 0) - 1 / 12)
    ((if poleIdx (regionAbove x) = 1 then 1 / 4 else 0) - 1 / 12)
    (f := (doubleCollar hδ hK).faceMap a) (by
      filter_upwards [chart_freshFace (doublePattern hδ hK) hcell ha2] with w hw h0
      rw [hw h0, collarChart]
      refine congrArg (fun p => V₀.outCollar
        (_, (doublePattern hδ hK).centreGerm _ p)) (Prod.ext ?_ ?_) <;> simp only <;>
          split_ifs <;> ring) hε
  refine ⟨r, hr, fun V hV => ?_⟩
  obtain ⟨Θ, C, G, γ, hC, hCV, hfix, hloc, hrest⟩ := hmove V hV
  refine ⟨Θ, C, G, hC, hCV, hfix, fun y hy => hloc y (hy.imp_right ?_),
    x, c, γ, hcell, ha2, hrest⟩
  rintro ⟨t, -, p, hp, rfl⟩ hB
  obtain ⟨j, hj, -⟩ :=
    ((doubleCollar hδ hK).chart_mem_iff (DualModel.openTetrahedron_subset_openStar hp)).1 hB
  exact (hp j).ne' hj

end FurtherProofs.Orbifold

end
