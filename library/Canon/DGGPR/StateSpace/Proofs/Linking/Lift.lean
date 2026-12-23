/-
A finger seen at a second site after a move is cut there.
-/
import Canon.DGGPR.StateSpace.Proofs.Linking.BallMove
import Canon.DGGPR.StateSpace.Proofs.Linking.PushedColumn

/-!
# A lift through the cap at a second site

A move of the collar and of the windows of two sites fixes fingers at the first site.  If a move
of the bordism off the first window shows the band of the arch in the part of the second window
which comes from below `shortTop`, the conjugate move gives the graph under the first finger a
finger at the second site, so it lifts through the cap there.

## Main definitions

* `FieldTheoryResults.DGGPR.IsArchSqueeze`, `FieldTheoryResults.DGGPR.IsLiftMove`: the data of a lift.

## Main results

* `FieldTheoryResults.DGGPR.exists_columnMove`: the move of the collar and the windows.
* `FieldTheoryResults.DGGPR.exists_capLift`: the lift.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function Manifold
open DGGPR DGGPR.Finger

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {C : Type u} [Category.{v} C] {R S : DecoratedSurface C}

/-- **The move of the collar and the windows of two sites.** -/
theorem exists_columnMove (σ τ : Site S) (hd : ∀ a a', σ.plane a ≠ τ.plane a')
    (W : BordismB R.surface S.surface) (φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hφd : ∀ t, 0 < deriv φ t)
    {a : ℝ} (ha : 0 < a) (hφfix : ∀ t ∉ Ioo a moveTop, φ t = t) (A A' : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3)
    {K K' : Set E3} (hK : IsCompact K) (hK' : IsCompact K')
    (hKh : ∀ p ∈ K, p 2 ∈ Icc a moveTop) (hKh' : ∀ p ∈ K', p 2 ∈ Icc a moveTop)
    (hAK : ∀ p ∉ K, A p = p) (hAK' : ∀ p ∉ K', A' p = p)
    (hA : ∀ b, (∃ b', A (vertical φ (arch b)) = arch b') ∧
      fderiv ℝ (⇑A ∘ vertical φ) (arch b) acrossDir = acrossDir) :
    ∃ D : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier, CGP.IsBordismEquiv W W D ∧
      (∀ Φ : BordismFigure C W.carrier, MatchesBelow W Φ longTop (cleanRibbons σ W longTop) →
        Φ.map D = Φ) ∧
      (∀ p : E3, 0 ≤ p 2 → 0 ≤ A' (vertical φ p) 2 ∧
        D (τ.outWindow W p) = τ.outWindow W (A' (vertical φ p))) ∧
      (∀ p : E3, 0 ≤ p 2 → 0 ≤ A (vertical φ p) 2 ∧
        D (σ.outWindow W p) = σ.outWindow W (A (vertical φ p))) ∧
      (∀ q, q.2 ∉ range σ.plane → q.2 ∉ range τ.plane →
        D (W.outCollar q) = W.outCollar (halfLineMap φ q.1, q.2)) ∧
      ∀ x ∉ collarBelow W longTop, D x = x := by
  have hml := moveTop_lt_longTop
  have hφm : StrictMono φ := strictMono_of_deriv_pos hφd
  have hφ0 : φ 0 = 0 := hφfix 0 fun h => h.1.not_gt ha
  obtain ⟨γ, hγe, hγ, hγ'⟩ := exists_collarEquiv W φ hφm ha
    (fun t ht => hφfix t fun h => h.1.not_ge ht) fun t ht => hφfix t fun h => h.2.not_ge ht
  obtain ⟨e, hee, he, he'⟩ := exists_windowExtend σ W A hK
    (fun p hp => ha.trans_le (hKh p hp).1) hAK
  obtain ⟨e₂, hee₂, he₂, he₂'⟩ := exists_windowExtend τ W A' hK'
    (fun p hp => ha.trans_le (hKh' p hp).1) hAK'
  have hv : ∀ p : E3, 0 ≤ p 2 → 0 ≤ vertical φ p 2 := fun p hp => by
    simpa [vertical_apply] using hφ0.symm.trans_le (hφm.monotone hp)
  have hnn : ∀ (B : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) (L : Set E3), (∀ p ∈ L, p 2 ∈ Icc a moveTop) →
      (∀ p ∉ L, B p = p) → ∀ p : E3, 0 ≤ p 2 → 0 ≤ B p 2 := fun B L hL hB p hp => by
    by_cases h : p ∈ L
    · exact ha.le.trans (hL _ (mem_of_eq_off B.injective hB h)).1
    · rwa [hB p h]
  have hγw : ∀ (ρ : Site S) (p : E3), 0 ≤ p 2 →
      γ (ρ.outWindow W p) = ρ.outWindow W (vertical φ p) := fun ρ p hp => by
    show γ (W.outCollar _) = _
    rw [hγ, halfLineMap_mk _ hp]
    show W.outCollar _ = W.outCollar (_, ρ.plane (planePart (vertical φ p)))
    rw [planePart_vertical]
    simp [vertical_apply]
  have hout : ∀ (ρ : Site S) {L : Set E3} {q : EuclideanHalfSpace 1 × S.surface.carrier},
      q.2 ∉ range ρ.plane → W.outCollar q ∉ ρ.outWindow W '' L := fun ρ L q hq ⟨p, _, ep⟩ =>
    hq ⟨_, congrArg Prod.snd (W.injective_outCollar ep)⟩
  obtain ⟨k, hks, hkd, hksurj, hk, -⟩ := exists_archReparam ((vertical φ).trans A) (L := longTop)
    (fun b => (hA b).1) fun p hp => by
      show A (vertical φ p) = p
      rw [show vertical φ p = p by
        ext i; fin_cases i <;>
          simp [vertical_apply, hφfix _ (fun h => (hml.trans_le hp).not_gt h.2 :
            p 2 ∉ Ioo a moveTop)]]
      exact hAK p fun h => (hml.trans_le hp).not_ge (hKh p h).2
  refine ⟨γ.trans (e.trans e₂), hγe.trans (hee.trans hee₂), fun Φ hΦ => ?_,
    fun p hp => ⟨hnn A' K' hKh' hAK' _ (hv p hp), ?_⟩,
    fun p hp => ⟨hnn A K hKh hAK _ (hv p hp), ?_⟩, fun q hq hq' => ?_, fun x hx => ?_⟩
  · have h1 : (Φ.map γ).map e = Φ := map_eq_self_of_move σ (M := moveTop) (by
      linarith [five_le_shortTop, shortTop_lt_moveTop]) hml hΦ γ e φ hφd hφ0
      (fun t ht => hφfix t fun h => h.2.not_ge ht) hγ hγ' A hK
      (fun p hp => ⟨ha.trans_le (hKh p hp).1, (hKh p hp).2⟩) hAK he he'
      (hks.differentiable (by simp)) hkd hksurj hk fun b => (hA b).2
    have h2 : Φ.map e₂ = Φ := map_eq_self_of_window σ τ hd hΦ hK'
      (fun p hp => ⟨ha.le.trans (hKh' p hp).1, (hKh' p hp).2⟩) hml he₂'
    conv_rhs => rw [← h2, ← h1]
    rw [BordismFigure.map_map_eq _ _ _ (γ.mdifferentiable (by simp)) (e.mdifferentiable (by simp)),
      BordismFigure.map_map_eq _ _ _ ((e.mdifferentiable (by simp)).comp
        (γ.mdifferentiable (by simp))) (e₂.mdifferentiable (by simp))]
    rfl
  · show e₂ (e (γ _)) = _
    rw [hγw τ p hp, he' (τ.outWindow W _) (hout σ ?_), he₂ _ (hv p hp)]
    rintro ⟨a', ha'⟩
    exact hd _ _ ha'
  · show e₂ (e (γ _)) = _
    rw [hγw σ p hp, he _ (hv p hp)]
    exact he₂' _ (hout τ fun ⟨a', ha'⟩ => hd _ _ ha'.symm)
  · show e₂ (e (γ _)) = _
    rw [hγ, he' (W.outCollar (halfLineMap φ q.1, q.2)) (hout σ hq)]
    exact he₂' _ (hout τ hq')
  · have hγx : γ x = x := by
      by_cases hr : x ∈ range W.outCollar
      · obtain ⟨⟨b, y⟩, rfl⟩ := hr
        rw [hγ]
        refine congrArg (fun z => W.outCollar (z, y)) ?_
        have hb : longTop ≤ halfLineCoord b := not_lt.1 fun h => hx ⟨_, h, rfl⟩
        conv_lhs => rw [← halfLineMk_coord b, halfLineMap_mk _ (halfLineCoord_nonneg b),
          hφfix _ fun h => (hml.trans_le hb).not_gt h.2]
        exact halfLineMk_coord b
      · exact hγ' x hr
    have hlow : ∀ (ρ : Site S) {L : Set E3}, (∀ p ∈ L, p 2 ∈ Icc a moveTop) →
        x ∉ ρ.outWindow W '' L := fun ρ L hL ⟨p, hp, ep⟩ => hx (ep ▸
      (ρ.outWindow_mem_iff (ha.le.trans (hL p hp).1)).2 ((hL p hp).2.trans_lt hml))
    show e₂ (e (γ x)) = x
    rw [hγx, he' _ (hlow σ hKh)]
    exact he₂' _ (hlow τ hKh')

variable {W : BordismB R.surface S.surface}

omit [Category.{v} C] in
/-- The collar over the plane of a site is its window. -/
theorem exists_outWindow_eq (τ : Site S) {q : EuclideanHalfSpace 1 × S.surface.carrier}
    (hq : q.2 ∈ range τ.plane) :
    ∃ p : E3, 0 ≤ p 2 ∧ p 2 = halfLineCoord q.1 ∧ W.outCollar q = τ.outWindow W p := by
  obtain ⟨a, ha⟩ := hq
  refine ⟨!₂[a 0, a 1, halfLineCoord q.1], ?_, by simp, ?_⟩
  · simpa using halfLineCoord_nonneg q.1
  refine congrArg W.outCollar (Prod.ext ?_ ?_)
  · show q.1 = halfLineMk ((!₂[a 0, a 1, halfLineCoord q.1] : E3) 2)
    simp
  · show q.2 = τ.plane (planePart !₂[a 0, a 1, halfLineCoord q.1])
    rw [← ha]
    congr 1
    ext i; fin_cases i <;> simp

/-- A map of space squeezing the arch into a box: it keeps the arch with the direction across it,
moving the parameter by `k`, and keeps what is below `shortTop` below `longTop`. -/
structure IsArchSqueeze (F : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) (k : ℝ → ℝ) (B : Set E3) : Prop where
  differentiable : Differentiable ℝ k
  deriv_pos : ∀ b, 0 < deriv k b
  surjective : Surjective k
  apply_arch : ∀ b, F (arch b) = arch (k b)
  fderiv_across : ∀ b, fderiv ℝ F (arch b) acrossDir = acrossDir
  arch_mem : ∀ b, arch b 2 ≤ shortTop → arch (k b) ∈ B
  apply_lt : ∀ p : E3, 0 ≤ p 2 → p 2 ≤ shortTop → F p 2 < longTop

/-- Moves which show a finger at a second site: `D` fixes the figure `Φ` and reads as `F` in the
window of `τ`, `ψ` fixes what is off `K` and shows in the box `B` the band of the arch, and what
`F` carries from below `shortTop` onto the moved figure is in the box. -/
structure IsLiftMove (τ : Site S) (Φ : BordismFigure C W.carrier)
    (D ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier) (K : Set W.carrier)
    (F : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) (B : Set E3) : Prop where
  isClosed : IsClosed K
  eq_off : ∀ x ∉ K, ψ x = x
  isBordismEquiv : CGP.IsBordismEquiv W W D ∧ CGP.IsBordismEquiv W W ψ
  disjoint_coupon : ∀ w ∈ Φ.2, Disjoint (range w.1) K
  map_eq : Φ.map D = Φ
  notMem : ∀ q, halfLineCoord q.1 < shortTop → q.2 ∉ range τ.plane → D (W.outCollar q) ∉ K
  eq_high : ∀ x ∉ collarBelow W longTop, D x = x
  window : ∀ p : E3, 0 ≤ p 2 → 0 ≤ F p 2 ∧ D (τ.outWindow W p) = τ.outWindow W (F p)
  band : ∀ z, z.1 ∈ τ.outWindow W '' B →
    (z ∈ (Φ.map ψ).1 ↔ z ∈ archBand (τ.outWindow W) τ.spot.colour {b | arch b ∈ B})
  cases : ∀ p : E3, 0 ≤ p 2 → p 2 ≤ shortTop →
    ∀ z ∈ (Φ.map ψ).1, z.1 = τ.outWindow W (F p) → F p ∈ B

/-- A diffeomorphism and its inverse on points with vectors. -/
theorem pointMap_symm_apply (D : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier)
    (z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :
    pointMap D.symm (pointMap D z) = z := by
  have e : BordismFigure.map D.symm (BordismFigure.map D (({z}, ∅) : BordismFigure C W.carrier)) =
      ({z}, ∅) := by
    rw [BordismFigure.map_map_eq _ _ _ (D.mdifferentiable (by simp))
      (D.symm.mdifferentiable (by simp)), show ⇑D.symm ∘ ⇑D = id from funext D.symm_apply_apply]
    exact BordismFigure.map_id_eq _
  exact (congrArg Prod.fst e).subset ⟨_, ⟨z, rfl, rfl⟩, rfl⟩

variable [MonoidalCategory C] [RightRigidCategory C]

/-- **The cut of an admissible finger is admissible.** -/
theorem isAdmissible_of_capped {σ : Site S} {Z : CobordismGraph (S := R) (S' := σ.surface) W}
    {X : CobordismGraph (S := R) (S' := S) W} {n : ℤ}
    (hX : (DecoratedCobordism.mk (S := R) (S' := S) W X n).IsAdmissible)
    (hZ : MatchesBelow W Z.figure 4 (straightRibbons W σ.surface.marks 4))
    (h : capped (S := S) W σ Z.figure = X.figure) :
    (DecoratedCobordism.mk (S := R) (S' := σ.surface) W Z n).IsAdmissible := by
  refine (DecoratedCobordism.isAdmissible_iff _).2 fun x hx => ?_
  obtain ⟨z, hz, hzc, hP⟩ := (DecoratedCobordism.isAdmissible_iff _).1 hX x hx
  have hz' : z ∈ (capped (S := S) W σ Z.figure).1 := h ▸ hz
  rcases hz' with hz' | hz'
  · exact ⟨z, hz'.1, hzc, hP⟩
  obtain ⟨b, -, hzb, hcol⟩ := fst_of_mem_archBand hz'
  obtain ⟨z', hz''⟩ := coreFigure_nonempty (collarLine W.outCollar true) (σ.mark true)
    (-(1 / 2 : ℝ))
  have hze : z'.1 = σ.outWindow W !₂[0, outward true, 1 / 2] := by
    rw [fst_of_mem_coreFigure hz'', Site.outWindow, Site.planePart_leg, collarLine]
    simp [Site.mark, outward]
  refine ⟨z', (hZ.1.ge (mem_ribbonsOver_iff.2 ⟨σ.mark true,
    σ.mem_marks_surface.2 (Or.inl ⟨true, rfl⟩), _, by norm_num [outward], hz''⟩)).1, ?_, ?_⟩
  · rw [connectedComponent_eq hzc, hze, hzb]
    exact outWindow_mem_connectedComponent σ σ mem_connectedComponent W _ _
  · obtain ⟨α, -, β, -, γ, rfl⟩ := hz''
    exact hcol ▸ hP

/-- **A finger at the second site.**  The conjugate of `ψ` by `D` carries a graph under the first
finger to one with a finger at the second site. -/
theorem matchesBelow_lift (σ τ : Site S) (u : Site σ.surface) (hd : ∀ a a', σ.plane a ≠ τ.plane a')
    (hpu : ∀ a, u.plane a = τ.plane a) (hcu : u.spot.colour = τ.spot.colour)
    (G : CobordismGraph (S := R) (S' := σ.surface) W)
    (hG : MatchesBelow W G.figure longTop (straightRibbons W σ.surface.marks longTop))
    (D ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier) {K : Set W.carrier}
    {F : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3} {k : ℝ → ℝ} {B : Set E3} (hF : IsArchSqueeze F k B)
    (hm : IsLiftMove τ (capped (S := S) W σ G.figure) D ψ K F B) :
    MatchesBelow W (G.figure.map (D.trans (ψ.trans D.symm))) shortTop
        (cleanRibbons u W shortTop) ∧
      capped (S := S) W σ (G.figure.map (D.trans (ψ.trans D.symm))) =
        ((capped (S := S) W σ G.figure).map ψ).map D.symm := by
  have h5 := five_le_shortTop
  have hsm := shortTop_lt_moveTop
  have hml := moveTop_lt_longTop
  obtain ⟨hks, hkd, hksurj, hk, hFa, hkB, hFh⟩ := hF
  obtain ⟨hK, hψK, -, hKG, hDσ, hDK, hDhigh, hDF, hband, hcases⟩ := hm
  set Θ := D.trans (ψ.trans D.symm)
  have hΘapp : ∀ x, Θ x = D.symm (ψ (D x)) := fun _ => rfl
  have hΘid : ∀ x, D x ∉ K → Θ =ᶠ[𝓝 x] id := fun x hx => by
    filter_upwards [(hK.isOpen_compl.preimage D.continuous).mem_nhds hx] with y hy
    rw [hΘapp, hψK _ hy]
    exact D.symm_apply_apply y
  have hΘoff : ∀ q, halfLineCoord q.1 < shortTop → q.2 ∉ range τ.plane →
      Θ =ᶠ[𝓝 (W.outCollar q)] id := fun q h1 h2 => hΘid _ (hDK q h1 h2)
  have hY : capped (S := S) W σ (G.figure.map Θ) =
      ((capped (S := S) W σ G.figure).map ψ).map D.symm := by
    rw [← map_capped σ Θ (subset_refl (range σ.plane)) fun q hq hq' => (hΘoff q (by linarith) (by
      obtain ⟨a, ha⟩ := hq'
      rintro ⟨a', ha'⟩
      exact hd a a' (ha.trans ha'.symm))).self_of_nhds]
    conv_rhs => rw [← hDσ]
    rw [BordismFigure.map_map_eq _ _ _ (D.mdifferentiable (by simp)) (ψ.mdifferentiable (by simp)),
      BordismFigure.map_map_eq _ _ _ ((ψ.mdifferentiable (by simp)).comp
        (D.mdifferentiable (by simp))) (D.symm.mdifferentiable (by simp))]
    rfl
  have hwin : u.outWindow (R := R) (S := σ.surface) W = τ.outWindow W := funext fun p =>
    congrArg (fun y => W.outCollar (halfLineMk (p 2), y)) (hpu (planePart p))
  set I : Set ℝ := {b | arch b 2 < shortTop}
  have hpos : ∀ b : ℝ, 0 < arch b 2 := fun b =>
    lt_of_lt_of_le (by norm_num) (two_thirds_le_arch_height b)
  have hD : pointMap D '' archBand (τ.outWindow W) τ.spot.colour I =
      archBand (τ.outWindow W) τ.spot.colour (k '' I) := by
    refine (image_archBand (Ψ' := τ.outWindow W ∘ F) _
      (fun b _ => (τ.isLocalDiffeomorphAt_outWindow W (hpos b)).1.mdifferentiableAt (by simp))
      (fun b _ => D.mdifferentiable (by simp) _) fun b _ => ?_).trans
      (archBand_comp _ F k _ hk hks (fun b _ => hkd b)
        (fun b _ => F.contDiff.differentiable (by simp) _) (fun b _ => hFa b) fun b _ =>
          (τ.isLocalDiffeomorphAt_outWindow W (hpos _)).1.mdifferentiableAt (by simp))
    filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.eventually
      (Ioi_mem_nhds (show (0 : ℝ) < arch b 2 from hpos b))] with p hp
    exact (hDF p hp.le).2
  have hstraight := (hG.straight_mono (hsm.trans hml).le).1
  refine ⟨?_, hY⟩
  suffices h : MatchesBelow W (G.figure.map Θ) shortTop
      (straightRibbons W σ.surface.marks shortTop ∪
        archBand (τ.outWindow W) τ.spot.colour I) by
    show MatchesBelow W (G.figure.map Θ) shortTop (straightRibbons W σ.surface.marks shortTop ∪
      archBand (u.outWindow W) u.spot.colour I)
    rw [hwin, hcu]
    exact h
  refine ⟨Set.ext fun z => ⟨?_, fun hz => ?_⟩, fun w hw => ?_⟩
  · rintro ⟨hzA, ⟨q, (hq : halfLineCoord q.1 < shortTop), e⟩⟩
    by_cases hy : q.2 ∈ range τ.plane
    · obtain ⟨p, hp0, hp2, hzp⟩ := exists_outWindow_eq (W := W) τ hy
      rw [e] at hzp
      have hzY : z ∈ (capped (S := S) W σ (G.figure.map Θ)).1 := Or.inl ⟨hzA, by
        rintro ⟨q', ⟨-, top, hq'⟩, e'⟩
        obtain rfl := W.injective_outCollar (e'.trans e.symm)
        obtain ⟨a, ha⟩ := hy
        exact hd _ a (hq'.symm.trans ha.symm)⟩
      rw [hY] at hzY
      obtain ⟨w, hw, rfl⟩ := hzY
      have hw1 : w.1 = τ.outWindow W (F p) := by
        rw [← (hDF p hp0).2, ← hzp]
        exact (D.apply_symm_apply _).symm
      have hps : p 2 ≤ shortTop := hp2.trans_le hq.le
      have hFB := hcases p hp0 hps w hw hw1
      obtain ⟨b, hb, r⟩ := (hband w ⟨_, hFB, hw1.symm⟩).1 hw
      obtain ⟨b₁, rfl⟩ := hksurj b
      have hwb : w.1 = τ.outWindow W (arch (k b₁)) := by
        obtain ⟨α, -, β, -, γ, rfl⟩ := r
        rfl
      have e₁ : F (arch b₁) = F p := (hk b₁).trans (τ.injOn_outWindow W (hpos _).le
        (hDF p hp0).1 (hwb.symm.trans hw1))
      have hb₁ : b₁ ∈ I := by
        show arch b₁ 2 < shortTop
        rw [F.injective e₁, hp2]
        exact hq
      obtain ⟨z', hz', hzw⟩ := hD.ge ⟨k b₁, mem_image_of_mem k hb₁, r⟩
      refine Or.inr ?_
      show pointMap D.symm w ∈ _
      rw [← hzw, pointMap_symm_apply]
      exact hz'
    · obtain ⟨z₀, hz₀, rfl⟩ := hzA
      have hfix := hΘoff q hq hy
      have hz0 : z₀.1 = W.outCollar q := Θ.injective (e.symm.trans hfix.self_of_nhds.symm)
      exact Or.inl ((congrArg (· ∈ straightRibbons W σ.surface.marks shortTop)
        (BordismFigure.map_point_eq_self _ (hz0 ▸ hfix))).mpr
          (hstraight.subset ⟨hz₀, q, hq, hz0.symm⟩))
  · rcases hz with hz | hz
    · obtain ⟨m, hm, t, ht, hzt⟩ := fst_of_mem_straightRibbons hz
      have hmτ : m.pt ∉ range τ.plane := by
        rintro ⟨a, ha⟩
        rcases σ.mem_marks_surface.1 hm with ⟨top, rfl⟩ | hm'
        · exact hd _ a ha.symm
        · exact τ.plane_ne hm' a ha
      have hfix := hΘoff (halfLineMk t, m.pt) (by
        rw [halfLineCoord_mk_of_nonneg ht.1.le]; exact ht.2) hmτ
      obtain ⟨hzG, hzU⟩ := hstraight.ge hz
      exact ⟨⟨z, hzG, BordismFigure.map_point_eq_self _ (hzt ▸ hfix)⟩, hzU⟩
    · obtain ⟨b, (hb : arch b 2 < shortTop), hzb, -⟩ := fst_of_mem_archBand hz
      refine ⟨?_, hzb ▸ (outWindow_arch_mem_iff τ).2 hb⟩
      have hw : pointMap D z ∈ archBand (τ.outWindow W) τ.spot.colour {b | arch b ∈ B} := by
        obtain ⟨b', ⟨b₁, hb₁, rfl⟩, r⟩ := hD.subset (mem_image_of_mem _ hz)
        exact ⟨_, hkB b₁ hb₁.le, r⟩
      have hwB : (pointMap D z).1 ∈ τ.outWindow W '' B := by
        obtain ⟨b', hb', hwb, -⟩ := fst_of_mem_archBand hw
        exact ⟨_, hb', hwb.symm⟩
      have hzY : z ∈ (((capped (S := S) W σ G.figure).map ψ).map D.symm).1 :=
        ⟨_, (hband _ hwB).2 hw, pointMap_symm_apply D z⟩
      rw [← hY] at hzY
      rcases hzY with hzY | hzY
      · exact hzY.1
      · obtain ⟨b', -, hzb', -⟩ := fst_of_mem_archBand hzY
        exact absurd (congrArg Prod.snd (W.injective_outCollar (hzb'.symm.trans hzb))) (hd _ _)
  · obtain ⟨w₀, hw₀, rfl⟩ := hw
    rw [disjoint_left]
    rintro _ ⟨c, rfl⟩ ⟨q, (hq : halfLineCoord q.1 < shortTop), e⟩
    have hout : w₀.1 c ∉ collarBelow W longTop := disjoint_left.1 (hG.2 _ hw₀) (mem_range_self c)
    have e' : Θ (w₀.1 c) = W.outCollar q := e.symm
    by_cases hy : q.2 ∈ range τ.plane
    · obtain ⟨p, hp0, hp2, hqp⟩ := exists_outWindow_eq (W := W) τ hy
      have hfix : D (W.outCollar q) = w₀.1 c := by
        rw [← e', hΘapp, D.apply_symm_apply, hDhigh _ hout,
          hψK _ (disjoint_left.1 (hKG _ hw₀) (mem_range_self c))]
      rw [hqp, (hDF p hp0).2] at hfix
      exact hout (hfix ▸ (τ.outWindow_mem_iff (hDF p hp0).1).2
        (hFh p hp0 (hp2.trans_le hq.le)))
    · exact hout (Θ.injective (e'.trans (hΘoff q hq hy).self_of_nhds.symm) ▸
        ⟨q, hq.trans (hsm.trans hml), rfl⟩)
variable {L : CobordismLaws C}

/-- **The lift through the cap at a second site.** -/
theorem exists_capLift (σ τ : Site S) (u : Site σ.surface) (hd : ∀ a a', σ.plane a ≠ τ.plane a')
    (hpu : ∀ a, u.plane a = τ.plane a) (hcu : u.spot.colour = τ.spot.colour)
    (G : CobordismGraph (S := R) (S' := σ.surface) W) (n : ℤ)
    (hGa : (DecoratedCobordism.mk (S := R) (S' := σ.surface) W G n).IsAdmissible)
    (hG : MatchesBelow W G.figure longTop (straightRibbons W σ.surface.marks longTop))
    (D ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier) {K : Set W.carrier}
    {F : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3} {k : ℝ → ℝ} {B : Set E3} (hF : IsArchSqueeze F k B)
    (hm : IsLiftMove τ (capped (S := S) W σ G.figure) D ψ K F B) :
    ∃ (Z : CobordismGraph (S := R) (S' := u.surface) W)
      (hZ : (DecoratedCobordism.mk (S := R) (S' := u.surface) W Z n).IsAdmissible),
      MatchesBelow W Z.figure 4 (straightRibbons W u.surface.marks 4) ∧
      capped (S := S) W σ (capped (S := σ.surface) W u Z.figure) =
        ((capped (S := S) W σ G.figure).map ψ).map D.symm ∧
      Cob.homMk (S := (⟨R⟩ : Cob L)) (T := ⟨u.surface⟩) _ hZ ≫ capHom u =
        Cob.homMk (S := (⟨R⟩ : Cob L)) (T := ⟨σ.surface⟩) _ hGa := by
  obtain ⟨hclean, hY⟩ := matchesBelow_lift σ τ u hd hpu hcu G hG D ψ hF hm
  set Θ := D.trans (ψ.trans D.symm)
  have hΘe : CGP.IsBordismEquiv W W Θ :=
    hm.isBordismEquiv.1.trans (hm.isBordismEquiv.2.trans hm.isBordismEquiv.1.symm)
  set M : DecoratedCobordism R σ.surface := ⟨W, G.map Θ hΘe, n⟩
  have hM : M.IsAdmissible :=
    hGa.of_isDiffeomorphic (DecoratedCobordism.isDiffeomorphic_map
      (DecoratedCobordism.mk (S := R) (S' := σ.surface) W G n) Θ hΘe)
  obtain ⟨T, hT, hpd⟩ := exists_isPushedDown_of_matchesBelow (σ := u) (G.map Θ hΘe)
    (by rw [G.figure_map Θ hΘe]; exact hclean)
  obtain ⟨Z, hZ, hcap⟩ := exists_straight_of_isPushedDown hpd
  have hcapΘ : capped (S := σ.surface) W u Z.figure = G.figure.map Θ :=
    hcap.trans (hT.trans (G.figure_map Θ hΘe))
  have hZa := isAdmissible_of_capped (σ := u) (X := G.map Θ hΘe) (n := n) hM hZ
    (hcapΘ.trans (G.figure_map Θ hΘe).symm)
  refine ⟨Z, hZa, hZ, by rw [hcapΘ]; exact hY, ?_⟩
  obtain ⟨X, hX, hXf, he⟩ := homMk_comp_capHom (L := L) (S := σ.surface) u W Z n hZa hZ
  refine he.trans ((Cob.homMk_congr hX hM ?_).trans
    (Cob.homMk_congr hGa hM (DecoratedCobordism.isDiffeomorphic_map
      (DecoratedCobordism.mk (S := R) (S' := σ.surface) W G n) Θ hΘe)).symm)
  exact ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl W,
    (BordismFigure.map_id_eq _).trans (hXf.trans (hcapΘ.trans (G.figure_map Θ hΘe).symm)), rfl⟩

end FieldTheoryResults.DGGPR

end
