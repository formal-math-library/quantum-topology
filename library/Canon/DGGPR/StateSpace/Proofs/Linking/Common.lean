/-
Two morphisms with one composite with caps at one plane lift to morphisms over a second site.
-/
import Canon.DGGPR.StateSpace.Proofs.Linking.Moves

/-!
# Common lifts over a second site

Two morphisms to the surfaces under fingers at one plane with the same composite with the caps
lift through the caps at a second site to morphisms which, capped at the first plane, give one
morphism to the surface under a finger at the second site.

## Main results

* `FieldTheoryResults.DGGPR.exists_aligned`: representatives with aligned windows.
* `FieldTheoryResults.DGGPR.exists_common_lift`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function Manifold
open DGGPR DGGPR.Finger

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {C : Type u} [Category.{v} C] {R S : DecoratedSurface C}
  {W W' : BordismB R.surface S.surface}

/-- The part over a plane of straight legs capped at a disjoint plane. -/
theorem sep_planeBelow_capped (σ τ : Site S) (v : Site τ.surface)
    (hpv : ∀ a, v.plane a = σ.plane a) (hd : ∀ a a', σ.plane a ≠ τ.plane a')
    {Φ : BordismFigure C W.carrier}
    (hΦ : MatchesBelow W Φ 4 (straightRibbons W v.surface.marks 4)) :
    {z ∈ (capped (S := τ.surface) W v Φ).1 | z.1 ∈ planeBelow W τ 4} =
      straightRibbons W (range τ.mark) 4 := by
  have hne : ∀ {q : EuclideanHalfSpace 1 × S.surface.carrier}, q.2 ∈ range v.plane →
      W.outCollar q ∉ planeBelow W τ 4 := fun {q} ⟨a, ha⟩ ⟨q', ⟨_, a', ha'⟩, e⟩ => by
    obtain rfl := W.injective_outCollar e
    exact hd a a' ((hpv a).symm.trans (ha.trans ha'.symm))
  ext z
  constructor
  · rintro ⟨⟨hz, -⟩ | hz, hzP⟩
    · have hzU : z.1 ∈ collarBelow W 4 := image_mono (fun q hq => hq.1) hzP
      obtain ⟨m, hm, w, hw, hzw⟩ := mem_ribbonsOver_iff.1 (hΦ.1.subset ⟨hz, hzU⟩)
      rcases v.mem_marks_surface.1 hm with ⟨top, rfl⟩ | hm
      · exact absurd (fst_of_mem_coreFigure hzw ▸ hzP) (hne (mem_range_self _))
      rcases τ.mem_marks_surface.1 hm with ⟨top, rfl⟩ | hm
      · exact mem_ribbonsOver_iff.2 ⟨_, mem_range_self top, w, hw, hzw⟩
      · obtain ⟨q, ⟨-, a, ha⟩, e⟩ := hzP
        exact absurd (ha.trans (congrArg Prod.snd
          (W.injective_outCollar (e.trans (fst_of_mem_coreFigure hzw))))) (τ.plane_ne hm a)
    · obtain ⟨b, -, hzb, -⟩ := fst_of_mem_archBand hz
      exact absurd (hzb ▸ hzP) (hne (mem_range_self _))
  · intro hz
    obtain ⟨_, ⟨top, rfl⟩, w, hw, hzw⟩ := mem_ribbonsOver_iff.1 hz
    have hm : τ.mark top ∈ v.surface.marks :=
      v.mem_marks_surface.2 (Or.inr (τ.mem_marks_surface.2 (Or.inl ⟨top, rfl⟩)))
    have hzP : z.1 ∈ planeBelow W τ 4 := by
      refine ⟨(halfLineMk (-outward true * w), (τ.mark top).pt),
        ⟨?_, mem_range_self _⟩, (fst_of_mem_coreFigure hzw).symm⟩
      rw [halfLineCoord_mk_of_nonneg hw.1.le]
      exact hw.2
    refine ⟨Or.inl ⟨(hΦ.1.ge (mem_ribbonsOver_iff.2 ⟨_, hm, w, hw, hzw⟩)).1, ?_⟩, hzP⟩
    rintro ⟨q, ⟨-, top', hq⟩, e⟩
    exact hne (q := q) (hq ▸ mem_range_self _) (e ▸ hzP)

/-- A map which respects the collar over a plane carries its part to the same part. -/
theorem image_sep_planeBelow (τ : Site S)
    (G : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier)
    (hG : ∀ q, halfLineCoord q.1 < 4 → q.2 ∈ range τ.plane →
      G (W.outCollar q) = W'.outCollar q)
    {Φ : BordismFigure C W.carrier}
    (hΦ : {z ∈ Φ.1 | z.1 ∈ planeBelow W τ 4} = straightRibbons W (range τ.mark) 4) :
    {z ∈ (Φ.map G).1 | z.1 ∈ planeBelow W' τ 4} = straightRibbons W' (range τ.mark) 4 := by
  have key : ∀ top, ∀ v ∈ {v : ℝ | -outward true * v ∈ Ioo 0 4},
      (fun z => (⟨G z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) G z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) G z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : W'.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
        coreFigure (collarLine W.outCollar true) (τ.mark top) v =
        coreFigure (collarLine W'.outCollar true) (τ.mark top) v := fun top v hv => by
    refine image_coreFigure (f := id) (G.mdifferentiable (by simp) _)
      (mdifferentiableAt_collarLine W.isLocalDiffeomorph_outCollar hv.1 _)
      (mdifferentiableAt_collarLine W'.isLocalDiffeomorph_outCollar hv.1 _) (hasDerivAt_id v)
      one_pos (eventually_of_mem (((isOpen_Ioo.preimage (by fun_prop)).prod
        τ.isLocalDiffeomorph_plane.isOpen_range).mem_nhds
          (show (v, (τ.mark top).pt) ∈ ((fun v : ℝ => -outward true * v) ⁻¹' Ioo 0 4) ×ˢ
            range τ.plane from ⟨hv, mem_range_self _⟩)) fun q hq => ?_)
    exact hG _ (show halfLineCoord (halfLineMk (-outward true * q.1)) < 4 by
      rw [halfLineCoord_mk_of_nonneg hq.1.1.le]; exact hq.1.2) hq.2
  ext z
  constructor
  · rintro ⟨⟨z₀, hz₀, rfl⟩, hz⟩
    have hz0' : z₀.1 ∈ planeBelow W τ 4 := by
      obtain ⟨q, hq, e⟩ := hz
      rw [← hG q hq.1 hq.2] at e
      exact ⟨q, hq, G.injective e⟩
    obtain ⟨_, ⟨top, rfl⟩, v, hv, hzv⟩ := mem_ribbonsOver_iff.1 (hΦ.subset ⟨hz₀, hz0'⟩)
    exact mem_ribbonsOver_iff.2 ⟨_, mem_range_self top, v, hv,
      (key top v hv).subset ⟨z₀, hzv, rfl⟩⟩
  · intro hz
    obtain ⟨_, ⟨top, rfl⟩, v, hv, hzv⟩ := mem_ribbonsOver_iff.1 hz
    obtain ⟨z₀, hz₀, rfl⟩ := (key top v hv).ge hzv
    obtain ⟨hzΦ, hzP⟩ := hΦ.ge (mem_ribbonsOver_iff.2 ⟨_, mem_range_self top, v, hv, hz₀⟩)
    obtain ⟨q, hq, e⟩ := hzP
    refine ⟨⟨z₀, hzΦ, rfl⟩, q, hq, ?_⟩
    show W'.outCollar q = G z₀.1
    rw [← e, hG q hq.1 hq.2]

variable [MonoidalCategory C] [RightRigidCategory C] {L : CobordismLaws C}

/-- **Aligned representatives.**  Morphisms with one composite with caps at one plane are given
by graphs with capped figures which correspond under a map respecting the window of a second
site near the axis. -/
theorem exists_aligned (σ σ' τ : Site S) (hσ : ∀ a, σ'.plane a = σ.plane a)
    (hd : ∀ a a', σ.plane a ≠ τ.plane a') (a : (⟨R⟩ : Cob L) ⟶ ⟨σ.surface⟩)
    (b : (⟨R⟩ : Cob L) ⟶ ⟨σ'.surface⟩) (hab : a ≫ capHom σ = b ≫ capHom σ') :
    ∃ (n : ℤ) (W W' : BordismB R.surface S.surface)
      (G : CobordismGraph (S := R) (S' := σ.surface) W)
      (hG : (DecoratedCobordism.mk (S := R) (S' := σ.surface) W G n).IsAdmissible)
      (G' : CobordismGraph (S := R) (S' := σ'.surface) W')
      (hG' : (DecoratedCobordism.mk (S := R) (S' := σ'.surface) W' G' n).IsAdmissible)
      (X : CobordismGraph (S := R) (S' := S) W)
      (h : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier) (ε : ℝ),
      MatchesBelow W G.figure longTop (straightRibbons W σ.surface.marks longTop) ∧
      MatchesBelow W' G'.figure longTop (straightRibbons W' σ'.surface.marks longTop) ∧
      Cob.homMk (S := (⟨R⟩ : Cob L)) (T := ⟨σ.surface⟩) _ hG = a ∧
      Cob.homMk (S := (⟨R⟩ : Cob L)) (T := ⟨σ'.surface⟩) _ hG' = b ∧
      X.figure = capped (S := S) W σ G.figure ∧ CGP.IsBordismEquiv W W' h ∧
      X.figure.map h = capped (S := S) W' σ' G'.figure ∧ 0 < ε ∧
      (∀ q, halfLineCoord q.1 < ε → h (W.outCollar q) = W'.outCollar q) ∧
      ∀ p : E3, ‖planePart p‖ ≤ 2 → 0 ≤ p 2 → p 2 ≤ shortTop →
        h (τ.outWindow W p) = τ.outWindow W' p := by
  have h5 := five_le_shortTop
  have hsm := shortTop_lt_moveTop
  have hml := moveTop_lt_longTop
  have h4 : (4 : ℝ) ≤ longTop := by linarith
  obtain ⟨W, G, n, hG, hGs, ea⟩ := exists_homMk_straight (R := R) (S := σ.surface) a
  obtain ⟨W', G', n', hG', hG's, eb⟩ := exists_homMk_straight (R := R) (S := σ'.surface) b
  obtain ⟨X, hX, hXf, hXe⟩ := homMk_comp_capHom (L := L) σ W G n hG (hGs.straight_mono h4)
  obtain ⟨X', hX', hX'f, hX'e⟩ := homMk_comp_capHom (L := L) σ' W' G' n' hG' (hG's.straight_mono h4)
  obtain ⟨h, he, hfig, hn⟩ : (DecoratedCobordism.mk (S := R) (S' := S) W X n).IsDiffeomorphic
      ⟨W', X', n'⟩ := Quotient.exact (hXe.symm.trans ((congrArg (· ≫ capHom σ) ea).trans
        (hab.trans ((congrArg (· ≫ capHom σ') eb).symm.trans hX'e))))
  subst hn
  obtain ⟨ε, hε, hout⟩ := he.2.2
  have hd0 : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
  set d := min (ε / 2) 1
  have hdε : d < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  obtain ⟨T, K, hK, hKh, hTK, hT⟩ := exists_lowering hd0 (min_le_right _ _)
  obtain ⟨θ, hθe, hθ, hθ'⟩ := exists_windowExtend τ W T hK
    (fun p hp => (half_pos hd0).trans_le (hKh p hp).1) hTK
  obtain ⟨θ₂, hθ₂e, hθ₂, hθ₂'⟩ := exists_windowExtend τ W' T hK
    (fun p hp => (half_pos hd0).trans_le (hKh p hp).1) hTK
  have hKh' : ∀ p ∈ K, 0 ≤ p 2 ∧ p 2 ≤ moveTop := fun p hp =>
    ⟨((half_pos hd0).trans_le (hKh p hp).1).le, (hKh p hp).2⟩
  have hd' : ∀ c c', σ'.plane c ≠ τ.plane c' := fun c c' => (hσ c).symm ▸ hd c c'
  have h1 : X.figure.map θ = X.figure := map_eq_self_of_window σ τ hd
    (hXf ▸ matchesBelow_capped σ (by linarith) le_rfl hGs) hK hKh' hml hθ'
  have h2 : X'.figure.map θ₂ = X'.figure := map_eq_self_of_window σ' τ hd'
    (hX'f ▸ matchesBelow_capped σ' (by linarith) le_rfl hG's) hK hKh' hml hθ₂'
  refine ⟨n, W, W', G, hG, G', hG', X, θ.trans (h.trans θ₂.symm), d / 2, hGs, hG's, ea, eb, hXf,
    hθe.trans (he.trans hθ₂e.symm), ?_, half_pos hd0, fun q hq => ?_, fun p hp h0 hps => ?_⟩
  · rw [← hX'f]
    have h3 : X'.figure.map θ₂.symm = X'.figure := by
      conv_lhs => rw [← h2]
      rw [BordismFigure.map_map_eq _ _ _ (θ₂.mdifferentiable (by simp))
        (θ₂.symm.mdifferentiable (by simp)),
        show ⇑θ₂.symm ∘ ⇑θ₂ = id from funext θ₂.symm_apply_apply]
      exact BordismFigure.map_id_eq _
    have hfig' : X.figure.map h = X'.figure := hfig
    conv_rhs => rw [← h3, ← hfig', ← h1]
    rw [BordismFigure.map_map_eq _ _ _ (θ.mdifferentiable (by simp)) (h.mdifferentiable (by simp)),
      BordismFigure.map_map_eq _ _ _ ((h.mdifferentiable (by simp)).comp
        (θ.mdifferentiable (by simp))) (θ₂.symm.mdifferentiable (by simp))]
    rfl
  · have hfix : ∀ {V : BordismB R.surface S.surface}, V.outCollar q ∉ τ.outWindow V '' K := by
      rintro V ⟨p, hp, e⟩
      obtain rfl := V.injective_outCollar e
      rw [halfLineCoord_mk_of_nonneg (hKh' p hp).1] at hq
      exact hq.not_ge (hKh p hp).1
    show θ₂.symm (h (θ (W.outCollar q))) = _
    rw [hθ' _ hfix, hout q (show halfLineCoord q.1 < ε by linarith)]
    conv_lhs => rw [← hθ₂' _ hfix]
    exact θ₂.symm_apply_apply _
  · obtain ⟨-, hT0, hTd⟩ := hT p hp h0 hps
    show θ₂.symm (h (θ (τ.outWindow W p))) = _
    rw [hθ p h0, show h (τ.outWindow W (T p)) = τ.outWindow W' (T p) from hout _
      (show halfLineCoord (halfLineMk (T p 2)) < ε by
        rw [halfLineCoord_mk_of_nonneg hT0]; exact hTd.trans_lt hdε), ← hθ₂ p h0]
    exact θ₂.symm_apply_apply _

/-- **Common lifts over a second site.** -/
theorem exists_common_lift (σ σ' τ : Site S) (u : Site σ.surface) (u' : Site σ'.surface)
    (v v' : Site τ.surface) (hσ : ∀ a, σ'.plane a = σ.plane a)
    (hd : ∀ a a', σ.plane a ≠ τ.plane a') (hc : τ.spot.pt ∈ connectedComponent σ.spot.pt)
    (hcol : τ.spot.colour = σ.spot.colour)
    (hpu : ∀ a, u.plane a = τ.plane a) (hcu : u.spot.colour = τ.spot.colour)
    (hpu' : ∀ a, u'.plane a = τ.plane a) (hcu' : u'.spot.colour = τ.spot.colour)
    (hpv : ∀ a, v.plane a = σ.plane a) (hcv : v.spot.colour = σ.spot.colour)
    (hpv' : ∀ a, v'.plane a = σ'.plane a) (hcv' : v'.spot.colour = σ'.spot.colour)
    (h : u.surface.marks = v.surface.marks) (h' : u'.surface.marks = v'.surface.marks)
    (a : (⟨R⟩ : Cob L) ⟶ ⟨σ.surface⟩) (b : (⟨R⟩ : Cob L) ⟶ ⟨σ'.surface⟩)
    (hab : a ≫ capHom σ = b ≫ capHom σ') :
    ∃ (z : (⟨R⟩ : Cob L) ⟶ ⟨u.surface⟩) (z' : (⟨R⟩ : Cob L) ⟶ ⟨u'.surface⟩),
      z ≫ capHom u = a ∧ z' ≫ capHom u' = b ∧
      z ≫ Cob.ofIso (L := L) (S := ⟨u.surface⟩) (T := ⟨v.surface⟩)
          (marksIso (S := S) (hm := u.surface.finite_marks) (hi := u.surface.injOn_pt)
            (hm' := v.surface.finite_marks) (hi' := v.surface.injOn_pt) h) ≫ capHom v =
        z' ≫ Cob.ofIso (L := L) (S := ⟨u'.surface⟩) (T := ⟨v'.surface⟩)
          (marksIso (S := S) (hm := u'.surface.finite_marks) (hi := u'.surface.injOn_pt)
            (hm' := v'.surface.finite_marks) (hi' := v'.surface.injOn_pt) h') ≫ capHom v' := by
  have h5 := five_le_shortTop
  have hsm := shortTop_lt_moveTop
  have hml := moveTop_lt_longTop
  obtain ⟨n, W, W', G, hG, G', hG', X, g, ε, hGs, hG's, ea, eb, hXf, hge, hgX, hε, hglow, hgwin⟩ :=
    exists_aligned σ σ' τ hσ hd a b hab
  obtain ⟨F, k, B, D, ψ, K, D', ψ', K', hF, hm, hm', hψg, hplane⟩ := exists_commonMoves σ σ' τ hσ
    hd hcol hc X (hXf ▸ matchesBelow_capped σ (by linarith) le_rfl hGs)
    (matchesBelow_capped σ' (by linarith) le_rfl hG's) g hge hgX hε hglow hgwin
  rw [hXf] at hm hgX
  have hd' : ∀ c c', σ'.plane c ≠ τ.plane c' := fun c c' => (hσ c).symm ▸ hd c c'
  obtain ⟨Z, hZa, hZ, hY, hz⟩ := exists_capLift (L := L) σ τ u hd hpu hcu G n hG hGs D ψ hF hm
  obtain ⟨Z', hZ'a, hZ', hY', hz'⟩ :=
    exists_capLift (L := L) σ' τ u' hd' hpu' hcu' G' n hG' hG's D' ψ' hF hm'
  refine ⟨_, _, hz.trans ea, hz'.trans eb, ?_⟩
  set e : SurfaceIso u.surface v.surface := marksIso (S := S) (hm := u.surface.finite_marks)
    (hi := u.surface.injOn_pt) (hm' := v.surface.finite_marks) (hi' := v.surface.injOn_pt) h
  set e' : SurfaceIso u'.surface v'.surface := marksIso (S := S) (hm := u'.surface.finite_marks)
    (hi := u'.surface.injOn_pt) (hm' := v'.surface.finite_marks) (hi' := v'.surface.injOn_pt) h'
  have hZv : MatchesBelow W Z.figure 4 (straightRibbons W v.surface.marks 4) := by
    rw [← h]; exact hZ
  have hZ'v : MatchesBelow W' Z'.figure 4 (straightRibbons W' v'.surface.marks 4) := by
    rw [← h']; exact hZ'
  obtain ⟨X₁, hX₁, hX₁f, hX₁e⟩ := homMk_comp_capHom (L := L) (S := τ.surface) v W
    (Z.relabelOut e) n (hZa.relabelOut e) hZv
  obtain ⟨X₂, hX₂, hX₂f, hX₂e⟩ := homMk_comp_capHom (L := L) (S := τ.surface) v' W'
    (Z'.relabelOut e') n (hZ'a.relabelOut e') hZ'v
  refine ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ capHom v) (homMk_comp_ofIso e _ hZa)).trans hX₁e)).trans ?_
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ capHom v') (homMk_comp_ofIso e' _ hZ'a)).trans hX₂e)).symm
  -- the identification of the two capped lifts
  set J := (D.trans g).trans D'.symm
  have hJe : CGP.IsBordismEquiv W W' J :=
    (hm.isBordismEquiv.1.trans hge).trans hm'.isBordismEquiv.1.symm
  have hJ : ∀ q, halfLineCoord q.1 < shortTop → q.2 ∈ range τ.plane →
      J (W.outCollar q) = W'.outCollar q := hplane
  have hcap : capped (S := S) W τ X₁.figure =
      ((capped (S := S) W σ G.figure).map ψ).map D.symm := by
    refine (congrArg (capped (S := S) W τ)
      (hX₁f.trans (capped_congr (S := S) σ v hpv hcv _))).trans ?_
    refine (capped_comm (S := S) τ σ (fun c c' e₀ => hd c' c e₀.symm) _).trans ?_
    exact (congrArg (capped (S := S) W σ) (capped_congr (S := S) τ u hpu hcu _).symm).trans hY
  have hcap' : capped (S := S) W' τ X₂.figure =
      ((capped (S := S) W' σ' G'.figure).map ψ').map D'.symm := by
    refine (congrArg (capped (S := S) W' τ)
      (hX₂f.trans (capped_congr (S := S) σ' v' hpv' hcv' _))).trans ?_
    refine (capped_comm (S := S) τ σ' (fun c c' e₀ => hd' c' c e₀.symm) _).trans ?_
    exact (congrArg (capped (S := S) W' σ') (capped_congr (S := S) τ u' hpu' hcu' _).symm).trans hY'
  have hfig : X₁.figure.map J = X₂.figure := by
    refine eq_of_capped_eq_of_planeBelow (S := S) τ ?_ ?_
    · rw [hX₂f, image_sep_planeBelow τ J (fun q hq hq' => hJ q (by linarith) hq')
        (hX₁f.symm ▸ sep_planeBelow_capped σ τ v hpv hd hZv)]
      exact (sep_planeBelow_capped σ' τ v' hpv' hd' hZ'v).symm
    · rw [← map_capped τ J (subset_refl (range τ.plane)) fun q hq hq' => hJ q (by linarith) hq',
        hcap, hcap', ← hgX]
      rw [BordismFigure.map_map_eq _ _ _ (ψ.mdifferentiable (by simp))
          (D.symm.mdifferentiable (by simp)),
        BordismFigure.map_map_eq _ _ _ ((D.symm.mdifferentiable (by simp)).comp
          (ψ.mdifferentiable (by simp))) (J.mdifferentiable (by simp)),
        BordismFigure.map_map_eq _ _ _ (g.mdifferentiable (by simp))
          (ψ'.mdifferentiable (by simp)),
        BordismFigure.map_map_eq _ _ _ ((ψ'.mdifferentiable (by simp)).comp
          (g.mdifferentiable (by simp))) (D'.symm.mdifferentiable (by simp))]
      refine congrArg (fun f => BordismFigure.map f _) (funext fun x => ?_)
      show D'.symm (g (D (D.symm (ψ x)))) = D'.symm (ψ' (g x))
      rw [D.apply_symm_apply, hψg]
  exact Cob.homMk_congr hX₁ hX₂ ⟨J, hJe, hfig, rfl⟩

end FieldTheoryResults.DGGPR

end
