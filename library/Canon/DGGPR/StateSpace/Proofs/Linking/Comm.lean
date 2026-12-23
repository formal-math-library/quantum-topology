/-
The caps at two sites with disjoint planes commute.
-/
import Canon.DGGPR.StateSpace.Proofs.Linking.CapGluing
import Canon.DGGPR.StateSpace.Proofs.Linking.WindowExtend
import Canon.DGGPR.StateSpace.Proofs.Presentation.Caps
import Canon.Lemmas.DGGPR.PlainCobordism

/-!
# The two orders of capping

An arch is raised above height `4` by a move of its window, so a graph straight at both sites is
capped at one and then at the other on one bordism, and the figure of the result is the figure
capped at both.  So the two orders of capping give one morphism.

## Main results

* `FieldTheoryResults.DGGPR.exists_raise`: raising an arch.
* `FieldTheoryResults.DGGPR.exists_double_capped`: two caps on one bordism.
* `FieldTheoryResults.DGGPR.SitePair.capSecond_comp_cap`: the two orders.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Manifold DGGPR DGGPR.Finger

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R S : DecoratedSurface C}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- **Raising an arch**: capped straight legs are moved in their window to a figure straight below
`shortTop` over the other marked points, fixing the collar off the plane. -/
theorem exists_raise (σ : Site S) (W : BordismB R.surface S.surface) :
    ∃ g : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier, CGP.IsBordismEquiv W W g ∧
      (∀ q, q.2 ∉ range σ.plane → g (W.outCollar q) = W.outCollar q) ∧
      ∀ Φ, MatchesBelow W Φ longTop (straightRibbons W σ.surface.marks longTop) →
        MatchesBelow W ((capped W σ Φ).map g) shortTop (straightRibbons W S.marks shortTop) := by
  have h5 := five_le_shortTop
  have hsm := shortTop_lt_moveTop
  have hml := moveTop_lt_longTop
  obtain ⟨f, hf, hfd, hfix, hfc⟩ := exists_lineSqueeze (a := 1 / 4) (d := 1 / 2)
    (c := shortTop) (b := moveTop) (by norm_num) (by linarith) hsm
  obtain ⟨φ, rfl⟩ := exists_lineDiffeomorph hf hfd hfix
  have hm : StrictMono φ := strictMono_of_deriv_pos hfd
  have hψfix : ∀ t, t ≤ 1 / 4 ∨ moveTop ≤ t → φ.symm t = t := fun t ht => by
    conv_lhs => rw [← hfix t ht, φ.symm_apply_apply]
  have hψd : ∀ t, 0 < deriv φ.symm t := deriv_symm_pos hfd
  obtain ⟨r, hr⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (planePart.continuous.comp contDiff_arch.continuous).continuousOn
  set R₀ := max r 1
  obtain ⟨χ, hχs, hχ, hχ1, hχ0, -⟩ := Canon.exists_plateau (a' := -(R₀ + 1)) (a := -R₀)
    (b := R₀) (b' := R₀ + 1) (by linarith) (by linarith)
  set ρ : E3 → ℝ := fun q => χ (q 0) * χ (q 1) with hρ
  set K : Set E3 := {q | q 0 ∈ Icc (-(R₀ + 1)) (R₀ + 1) ∧ q 1 ∈ Icc (-(R₀ + 1)) (R₀ + 1) ∧
    q 2 ∈ Icc (1 / 4 : ℝ) moveTop}
  have hK : IsCompact K := by
    convert isCompact_box ![-(R₀ + 1), -(R₀ + 1), 1 / 4] ![R₀ + 1, R₀ + 1, moveTop] using 1
    ext p
    simp [K, Fin.forall_fin_succ]
  have hin : ∀ t, χ t ≠ 0 → t ∈ Icc (-(R₀ + 1)) (R₀ + 1) := fun t ht => by
    by_contra h
    refine ht (hχ0 t ?_)
    simp only [mem_Icc, not_and_or, not_le] at h
    rcases h with h | h
    exacts [Or.inl h.le, Or.inr h.le]
  obtain ⟨T, hT, hTfix, hTK⟩ := exists_blend (Diffeomorph.refl (𝓡 3) E3 ∞) 2 (ρ := ρ)
    (by fun_prop)
    (fun q => ⟨mul_nonneg (hχ _).1 (hχ _).1, mul_le_one₀ (hχ _).2 (hχ _).1 (hχ _).2⟩)
    (fun q s => by simp [hρ]) φ.symm.contMDiff.contDiff hψd hK fun q hq hfq =>
      ⟨hin _ (left_ne_zero_of_mul hq), hin _ (right_ne_zero_of_mul hq),
        (not_le.1 fun h => hfq (hψfix _ (Or.inl h))).le,
        (not_le.1 fun h => hfq (hψfix _ (Or.inr h))).le⟩
  rw [show (Diffeomorph.refl (𝓡 3) E3 ∞ : E3 → E3) '' K = K from image_id K] at hTK
  obtain ⟨g, hg, hgw, hgfix⟩ := exists_windowExtend σ W T hK
    (fun p hp => lt_of_lt_of_le (by norm_num) hp.2.2.1) hTK
  have hKc : IsClosed (σ.outWindow W '' K) :=
    (hK.image (σ.continuous_outWindow W)).isClosed
  have hev : ∀ w ∉ σ.outWindow W '' K, g =ᶠ[𝓝 w] id := fun w hw => by
    filter_upwards [hKc.isOpen_compl.mem_nhds hw] with x hx
    exact hgfix x hx
  have hoff : ∀ q, q.2 ∉ range σ.plane → W.outCollar q ∉ σ.outWindow W '' K := by
    rintro q hq ⟨p, -, e⟩
    exact hq ⟨_, congrArg Prod.snd (W.injective_outCollar e)⟩
  have hsub : collarBelow W shortTop ⊆ collarBelow W longTop := image_mono fun q hq =>
    lt_trans hq (hsm.trans hml)
  refine ⟨g, hg, fun q hq => hgfix _ (hoff q hq), fun Φ hΦ => ?_⟩
  have hA := matchesBelow_capped σ (by linarith) le_rfl hΦ
  -- the arch goes above `shortTop`
  have hhigh : ∀ b, arch b 2 < longTop → shortTop ≤ T (arch b) 2 := fun b hb => by
    have h23 := two_thirds_le_arch_height b
    by_cases hbm : moveTop ≤ arch b 2
    · rw [show T (arch b) = arch b from hTfix (arch b) (Or.inr (hψfix _ (Or.inr hbm)))]
      linarith
    have hb1 : b ∈ Icc (-1 : ℝ) 1 := by
      rw [arch_apply_two] at hb
      have h := strictMono_rise.lt_iff_lt.1 hb
      exact ⟨by nlinarith, by nlinarith⟩
    have hn : ‖planePart (arch b)‖ ≤ R₀ := (hr b hb1).trans (le_max_left _ _)
    have hc : ∀ i : Fin 2, |planePart (arch b) i| ≤ R₀ := fun i =>
      (Real.norm_eq_abs _).symm.trans_le ((PiLp.norm_apply_le _ i).trans hn)
    have h0 : χ (arch b 0) = 1 := hχ1 _ (abs_le.1 (by simpa using hc 0))
    have h1 : χ (arch b 1) = 1 := hχ1 _ (abs_le.1 (by simpa using hc 1))
    rw [show T (arch b) = _ from hT (arch b),
      show ρ (arch b) = 1 by rw [hρ]; simp only [h0, h1]; ring]
    simp
    refine hm.le_iff_le.1 ?_
    rw [φ.apply_symm_apply]
    linarith [hfc shortTop le_rfl]
  refine ⟨Set.ext fun z => ⟨?_, fun hz => ?_⟩, fun w hw => ?_⟩
  · rintro ⟨⟨z₀, hz₀, rfl⟩, hlow⟩
    have hlow' : g z₀.1 ∈ collarBelow W shortTop := hlow
    have hlong : z₀.1 ∈ collarBelow W longTop := by
      by_cases h : z₀.1 ∈ σ.outWindow W '' K
      · obtain ⟨p, hp, e⟩ := h
        exact e ▸ (σ.outWindow_mem_iff (le_trans (by norm_num) hp.2.2.1)).2
          (lt_of_le_of_lt hp.2.2.2 hml)
      · rw [hgfix _ h] at hlow'
        exact hsub hlow'
    rcases hA.1.subset ⟨hz₀, hlong⟩ with h | h
    · obtain ⟨m, hm', v, hv, hzv⟩ := mem_ribbonsOver_iff.1 h
      have hfx : g =ᶠ[𝓝 z₀.1] id := hev _ (fst_of_mem_coreFigure hzv ▸ hoff _ (by
        rintro ⟨a, ha⟩
        exact σ.plane_ne hm' a ha))
      refine (congrArg (· ∈ straightRibbons W S.marks shortTop)
        (BordismFigure.map_point_eq_self _ hfx)).mpr ?_
      rw [show g z₀.1 = z₀.1 from hfx.self_of_nhds] at hlow'
      exact (sep_straightRibbons (W := W) (P := S.marks) (by linarith)).subset ⟨h, hlow'⟩
    · obtain ⟨b, hb, hzb, -⟩ := fst_of_mem_archBand h
      rw [hzb, hgw _ (le_trans (by norm_num) (two_thirds_le_arch_height b))] at hlow'
      have hh := hhigh b hb
      exact absurd ((σ.outWindow_mem_iff (by linarith)).1 hlow') hh.not_gt
  · obtain ⟨hz1, hz2⟩ := (sep_straightRibbons (W := W) (P := S.marks)
      (show shortTop ≤ longTop by linarith)).ge hz
    obtain ⟨m, hm', v, hv, hzv⟩ := mem_ribbonsOver_iff.1 hz
    exact ⟨⟨z, (hA.1.ge (Or.inl hz1)).1, BordismFigure.map_point_eq_self _
      (hev _ (fst_of_mem_coreFigure hzv ▸
        hoff _ (by rintro ⟨a, ha⟩; exact σ.plane_ne hm' a ha)))⟩, hz2⟩
  · obtain ⟨w₀, hw₀, rfl⟩ := hw
    have hd : ∀ a, w₀.1 a ∉ collarBelow W longTop := fun a =>
      disjoint_left.1 (hA.2 w₀ hw₀) (mem_range_self a)
    rw [disjoint_left]
    rintro _ ⟨a, rfl⟩ h
    have h' : g (w₀.1 a) ∈ collarBelow W shortTop := h
    rw [hgfix (w₀.1 a) fun ⟨p, hp, e⟩ => hd a (e ▸
      (σ.outWindow_mem_iff (le_trans (by norm_num) hp.2.2.1)).2
        (lt_of_le_of_lt hp.2.2.2 hml))] at h'
    exact hd a (hsub h')

variable {L : CobordismLaws C}

/-- **Two caps on one bordism.**  A graph straight up to `longTop` over the surface under two
fingers with disjoint planes, followed by both caps, is a graph on the same bordism with the
figure capped twice. -/
theorem exists_double_capped (σ : Site S) (u : Site σ.surface)
    (hd : ∀ a a', σ.plane a ≠ u.plane a') (W : BordismB R.surface S.surface)
    (G : CobordismGraph (S := R) (S' := u.surface) W) (n : ℤ)
    (hMa : (DecoratedCobordism.mk (S := R) (S' := u.surface) W G n).IsAdmissible)
    (hM : MatchesBelow W G.figure longTop (straightRibbons W u.surface.marks longTop)) :
    ∃ (X : CobordismGraph (S := R) (S' := S) W)
      (hX : (DecoratedCobordism.mk (S := R) (S' := S) W X n).IsAdmissible),
      X.figure = capped (S := S) W σ (capped (S := σ.surface) W u G.figure) ∧
        Cob.homMk (S := (⟨R⟩ : Cob L)) (T := ⟨u.surface⟩) _ hMa ≫ capHom u ≫ capHom σ =
          Cob.homMk (S := (⟨R⟩ : Cob L)) (T := ⟨S⟩) _ hX := by
  have hl : (4 : ℝ) ≤ longTop := by
    linarith [five_le_shortTop, shortTop_lt_moveTop, moveTop_lt_longTop]
  obtain ⟨X₁, hX₁, hf₁, he₁⟩ := homMk_comp_capHom (L := L) (S := σ.surface) u W G n hMa
    (hM.straight_mono hl)
  obtain ⟨g, hg, hgfix, hraise⟩ := exists_raise (S := σ.surface) u W
  set M₁ : DecoratedCobordism R σ.surface := ⟨W, X₁, n⟩
  have hd₁ := DecoratedCobordism.isDiffeomorphic_map M₁ g hg
  have hM₂ : MatchesBelow W (X₁.map g hg).figure 4 (straightRibbons W σ.surface.marks 4) := by
    rw [X₁.figure_map g hg, hf₁]
    exact (hraise _ hM).straight_mono (le_trans (by norm_num) five_le_shortTop)
  obtain ⟨X₂, hX₂, hf₂, he₂⟩ := homMk_comp_capHom (L := L) σ W (X₁.map g hg) n
    (hX₁.of_isDiffeomorphic hd₁) hM₂
  have hd₂ := DecoratedCobordism.isDiffeomorphic_map
    (DecoratedCobordism.mk (S := R) (S' := S) W X₂ n) g.symm hg.symm
  refine ⟨X₂.map g.symm hg.symm, hX₂.of_isDiffeomorphic hd₂, ?_, ?_⟩
  · have hsymm : ((capped (S := σ.surface) W u G.figure).map g).map g.symm =
        capped (S := σ.surface) W u G.figure := by
      rw [BordismFigure.map_map_eq _ _ _ (g.mdifferentiable (by simp))
        (g.symm.mdifferentiable (by simp)),
        show ⇑g.symm ∘ ⇑g = id from funext g.symm_apply_apply]
      exact BordismFigure.map_id_eq _
    rw [X₂.figure_map g.symm hg.symm, hf₂, X₁.figure_map g hg, hf₁,
      map_capped σ g.symm (subset_refl (range σ.plane)) fun q _ hq => ?_, hsymm]
    obtain ⟨a, ha⟩ := hq
    conv_lhs => rw [← hgfix q fun ⟨a', e⟩ => hd a a' (ha.trans e.symm)]
    exact g.symm_apply_apply _
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ capHom σ)
      (he₁.trans (Cob.homMk_congr hX₁ (hX₁.of_isDiffeomorphic hd₁) hd₁))).trans ?_)
    exact he₂.trans (Cob.homMk_congr hX₂ (hX₂.of_isDiffeomorphic hd₂) hd₂)

/-- An isomorphism after a cobordism reads its outgoing end through the isomorphism. -/
theorem homMk_comp_ofIso {R S T : Cob L} (g : SurfaceIso S.surface T.surface)
    (M : DecoratedCobordism R.surface S.surface) (h : M.IsAdmissible) :
    Cob.homMk M h ≫ Cob.ofIso g = Cob.homMk (M.relabelOut g) (h.relabelOut g) := by
  set A := Cob.cylinder L (SurfaceIso.refl T.surface)
  have hA := Cob.isMappingCylinder_cylinder (L := L) (SurfaceIso.refl T.surface)
  have hg : (A.1.relabelIn g).IsMappingCylinder g.toDiffeomorph := by
    have e : g.toDiffeomorph.trans (SurfaceIso.refl T.surface).toDiffeomorph = g.toDiffeomorph :=
      Diffeomorph.ext fun _ => rfl
    exact e ▸ hA.relabelIn g
  set M' := M.relabelOut g
  set X := Cob.glue ⟨M', h.relabelOut g⟩ A
  have hM : M.IsGluing (A.1.relabelIn g) X.1 := by
    have e := (Cob.isGluing_glue ⟨M', h.relabelOut g⟩ A).relabel_middle g
    rwa [show M'.relabelOut g.symm = M from M.relabelOut_relabelOut_symm g] at e
  rw [Cob.ofIso_eq_homMk g (A.2.relabelIn g) hg, Cob.homMk_comp h (A.2.relabelIn g) X.2 hM]
  exact Cob.homMk_congr _ _
    (L.gluing_refl _ _ _ hA (Cob.isGluing_glue ⟨M', h.relabelOut g⟩ A))

/-- **Caps at disjoint planes in the two orders.**  The order does not matter for sites with the
same planes and colours over the two surfaces under one finger. -/
theorem ofIso_comp_capHom_comm (s t : Site S) (u : Site s.surface) (v : Site t.surface)
    (hpu : ∀ a, u.plane a = t.plane a) (hcu : u.spot.colour = t.spot.colour)
    (hpv : ∀ a, v.plane a = s.plane a) (hcv : v.spot.colour = s.spot.colour)
    (hd : ∀ a a', s.plane a ≠ t.plane a') (h : u.surface.marks = v.surface.marks) :
    capHom u ≫ capHom s =
      Cob.ofIso (L := L) (S := ⟨u.surface⟩) (T := ⟨v.surface⟩)
          (marksIso (S := S) (hm := u.surface.finite_marks) (hi := u.surface.injOn_pt)
            (hm' := v.surface.finite_marks) (hi' := v.surface.injOn_pt) h) ≫
        capHom v ≫ capHom t := by
  set e : SurfaceIso u.surface v.surface := marksIso (S := S) (hm := u.surface.finite_marks)
    (hi := u.surface.injOn_pt) (hm' := v.surface.finite_marks) (hi' := v.surface.injOn_pt) h
  obtain ⟨W, G, n, hMa, hM, he⟩ :
      ∃ (W : BordismB u.surface.surface S.surface)
        (G : CobordismGraph (S := u.surface) (S' := u.surface) W) (n : ℤ)
        (hMa : (DecoratedCobordism.mk (S := u.surface) (S' := u.surface) W G n).IsAdmissible),
        MatchesBelow W G.figure longTop (straightRibbons W u.surface.marks longTop) ∧
          Cob.homMk (S := (⟨u.surface⟩ : Cob L)) (T := ⟨u.surface⟩) _ hMa = 𝟙 _ :=
    exists_homMk_straight (R := u.surface) (S := u.surface) _
  obtain ⟨X, hX, hf, hz⟩ := exists_double_capped (L := L) s u
    (fun a a' => (hpu a').symm ▸ hd a a') W G n hMa hM
  set G' : CobordismGraph (S := u.surface) (S' := v.surface) W := G.relabelOut e
  have hM' : MatchesBelow W G'.figure longTop (straightRibbons W v.surface.marks longTop) := by
    rw [← h]
    exact hM
  obtain ⟨X', hX', hf', hz'⟩ := exists_double_capped (L := L) t v
    (fun a a' => (hpv a').symm ▸ (hd a' a).symm) W G' n (hMa.relabelOut e) hM'
  have hfig : X.figure = X'.figure :=
    hf.trans (((congrArg (capped (S := S) W s) (capped_congr (S := S) t u hpu hcu _)).trans
      ((capped_comm (S := S) s t hd _).trans
        (congrArg (capped (S := S) W t) (capped_congr (S := S) s v hpv hcv _).symm))).trans
          hf'.symm)
  have e₁ : capHom u ≫ capHom s = Cob.homMk _ hX :=
    ((Category.id_comp _).symm.trans (congrArg (· ≫ capHom u ≫ capHom s) he.symm)).trans hz
  have e₂ : Cob.homMk (S := (⟨u.surface⟩ : Cob L)) (T := ⟨u.surface⟩) _ hMa ≫ Cob.ofIso e =
      Cob.homMk (S := (⟨u.surface⟩ : Cob L)) (T := ⟨v.surface⟩) _ (hMa.relabelOut e) :=
    homMk_comp_ofIso _ _ _
  rw [he, Category.id_comp] at e₂
  refine e₁.trans ((?_ : _ = _).trans (congrArg (· ≫ capHom v ≫ capHom t) e₂.symm))
  exact (Cob.homMk_congr hX hX' ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl W,
    (BordismFigure.map_id_eq _).trans hfig, rfl⟩).trans hz'.symm

variable (P : SitePair S)

/-- **The two caps commute.** -/
theorem SitePair.capSecond_comp_cap (p : ColourPair C) :
    P.capSecond (L := L) p ≫ P.cap (firstMember p) =
      P.capFirst p ≫ P.cap (secondMember p) :=
  (ofIso_comp_capHom_comm _ _ _ _ (P.plane_upper false p.1.obj p.2.obj)
    ((P.colour_upper false p.1.obj p.2.obj).trans (P.colour_site true p.2.obj).symm)
    (P.plane_upper true p.2.obj p.1.obj)
    ((P.colour_upper true p.2.obj p.1.obj).trans (P.colour_site false p.1.obj).symm)
    (P.disjoint_plane p.1.obj p.2.obj) _).trans (Category.assoc _ _ _).symm

end FieldTheoryResults.DGGPR

end
