/-
Moves of the collar and of a window on figures with a finger.
-/
import Canon.DGGPR.StateSpace.Proofs.Linking.ArchMaps
import Canon.DGGPR.StateSpace.Proofs.Linking.Comm

/-!
# Moves of figures with a finger

A change of height of the collar stretches straight ribbons and an arch into straight ribbons and
an arch, and a change of height followed by a move of a window which keeps the arch fixes a
figure with a finger.

## Main results

* `FieldTheoryResults.DGGPR.exists_stretch`: fingers are lengthened up to `longTop`.
* `FieldTheoryResults.DGGPR.image_archBand_move`: the band of an arch under such a move.
* `FieldTheoryResults.DGGPR.map_eq_self_of_move`: such a move fixes figures with a finger.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function Manifold
open DGGPR DGGPR.Finger

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {C : Type u} [Category.{v} C] {R S : DecoratedSurface C}
  {W : BordismB R.surface S.surface}

/-- The points, with their vectors, under a map. -/
abbrev pointMap (j : W.carrier → W.carrier)
    (z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :
    Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C :=
  ⟨j z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.1,
    mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.2.1, z.2.2.2⟩

/-- A pattern below a height under a map of the bordism which respects the heights. -/
theorem MatchesBelow.map_of_mem_iff {Φ : BordismFigure C W.carrier} {L L' : ℝ}
    {P : Set (Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)}
    (h : MatchesBelow W Φ L P) (j : W.carrier → W.carrier)
    (hj : ∀ x, j x ∈ collarBelow W L' ↔ x ∈ collarBelow W L) :
    MatchesBelow W (Φ.map j) L' (pointMap j '' P) := by
  refine ⟨?_, ?_⟩
  · rw [← h.1]
    ext z
    constructor
    · rintro ⟨⟨z₀, hz₀, rfl⟩, hz⟩
      exact ⟨z₀, ⟨hz₀, (hj _).1 hz⟩, rfl⟩
    · rintro ⟨z₀, ⟨hz₀, hz₀'⟩, rfl⟩
      exact ⟨⟨z₀, hz₀, rfl⟩, (hj _).2 hz₀'⟩
  · rintro _ ⟨w, hw, rfl⟩
    rw [disjoint_left]
    rintro _ ⟨a, rfl⟩ ha
    exact disjoint_left.1 (h.2 w hw) (mem_range_self a) ((hj _).1 ha)

omit [Category.{v} C] in
/-- A change of height of the collar read on the part below a height. -/
theorem apply_mem_collarBelow_iff {γ : W.carrier → W.carrier} {g : ℝ → ℝ} (hg : StrictMono g)
    (hg0 : g 0 = 0) (hγ : ∀ q, γ (W.outCollar q) = W.outCollar (halfLineMap g q.1, q.2))
    (hγ' : ∀ w ∉ range W.outCollar, γ w = w) (L : ℝ) (x : W.carrier) :
    γ x ∈ collarBelow W (g L) ↔ x ∈ collarBelow W L := by
  by_cases hx : x ∈ range W.outCollar
  · obtain ⟨⟨a, y⟩, rfl⟩ := hx
    rw [hγ, collarBelow, collarBelow, W.injective_outCollar.mem_set_image,
      W.injective_outCollar.mem_set_image, mem_ofPred_eq, mem_ofPred_eq,
      show halfLineMap g a = halfLineMk (g (halfLineCoord a)) by
        conv_lhs => rw [← halfLineMk_coord a, halfLineMap_mk _ (halfLineCoord_nonneg a)],
      halfLineCoord_mk_of_nonneg (hg0.symm.trans_le (hg.monotone (halfLineCoord_nonneg a)))]
    exact hg.lt_iff_lt
  · rw [hγ' x hx]
    exact iff_of_false (fun h => hx (image_subset_range _ _ h))
      fun h => hx (image_subset_range _ _ h)

omit [Category.{v} C] in
/-- Straight ribbons under a change of height of the collar. -/
theorem image_straightRibbons (P : Set (MarkedPoint C S.surface))
    (γ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier) {g : ℝ → ℝ} (hgs : ContDiff ℝ ∞ g)
    (hgd : ∀ t, 0 < deriv g t) (hg0 : g 0 = 0)
    (hγ : ∀ q, γ (W.outCollar q) = W.outCollar (halfLineMap g q.1, q.2)) {L : ℝ} (hL : 0 ≤ L) :
    pointMap γ '' straightRibbons W P L = straightRibbons W P (g L) := by
  have h := image_ribbonsOver_collarLine (F := S.surface) W.isLocalDiffeomorph_outCollar true P
    (j := γ) (g := g) (strictMono_of_deriv_pos hgd)
    (fun t => ⟨_, hgd t, (hgs.differentiable (by simp) t).hasDerivAt⟩) hL hg0.ge
    (fun u _ x => γ.mdifferentiable (by simp) _) fun u hu x => by
      rw [hγ, halfLineMap_mk _ hu.1.le]
  rw [hg0] at h
  exact h

variable (σ : Site S)

/-- **Lengthening fingers.**  A change of height of the collar above `5` carries figures with a
finger up to `shortTop` to figures with a finger up to `longTop`. -/
theorem exists_stretch (W : BordismB R.surface S.surface) :
    ∃ (γ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier) (a : ℝ),
      CGP.IsBordismEquiv W W γ ∧ 5 < a ∧
      (∀ q, halfLineCoord q.1 < a → γ (W.outCollar q) = W.outCollar q) ∧
      ∀ Φ : BordismFigure C W.carrier, MatchesBelow W Φ shortTop (cleanRibbons σ W shortTop) →
        MatchesBelow W (Φ.map γ) longTop (cleanRibbons σ W longTop) := by
  have hsm := shortTop_lt_moveTop
  have hml := moveTop_lt_longTop
  have h5 : 5 < shortTop := (five_le_rise le_rfl).trans_lt (strictMono_rise (by norm_num))
  obtain ⟨f, hf, hfd, hfix, hfc⟩ := exists_lineSqueeze (a := (5 + shortTop) / 2) (d := shortTop)
    (c := longTop) (b := longTop + 1) (by linarith) (by linarith) (lt_add_one _)
  obtain ⟨φ, rfl⟩ := exists_lineDiffeomorph hf hfd hfix
  have hm : StrictMono φ := strictMono_of_deriv_pos hfd
  have hgm : StrictMono φ.symm := fun x y h => hm.lt_iff_lt.1 (by simpa using h)
  have hgfix : ∀ t, t ≤ (5 + shortTop) / 2 ∨ longTop + 1 ≤ t → φ.symm t = t := fun t ht => by
    conv_lhs => rw [← hfix t ht, φ.symm_apply_apply]
  have hgd : ∀ t, 0 < deriv φ.symm t := deriv_symm_pos hfd
  obtain ⟨γ, hγe, hγ, hγ'⟩ := exists_collarEquiv W φ.symm hgm (a := (5 + shortTop) / 2)
    (by linarith) (fun t ht => hgfix t (Or.inl ht)) fun t ht => hgfix t (Or.inr ht)
  have hg0 : φ.symm 0 = 0 := hgfix 0 (Or.inl (by linarith))
  have hlow : ∀ q, halfLineCoord q.1 < (5 + shortTop) / 2 → γ (W.outCollar q) = W.outCollar q :=
    fun q hq => by
      rw [hγ]
      refine congrArg (fun a => W.outCollar (a, q.2)) ?_
      conv_lhs => rw [← halfLineMk_coord q.1, halfLineMap_mk _ (halfLineCoord_nonneg _),
        hgfix _ (Or.inl hq.le)]
      exact halfLineMk_coord q.1
  refine ⟨γ, (5 + shortTop) / 2, hγe, by linarith, hlow, fun Φ hΦ => ?_⟩
  set L' := φ longTop
  have hL5 : (5 + shortTop) / 2 < L' := by
    have h := hm (show (5 + shortTop) / 2 < longTop by linarith)
    rwa [hfix _ (Or.inl le_rfl)] at h
  have hLg : φ.symm L' = longTop := φ.symm_apply_apply _
  have h := (hΦ.clean_mono (hfc longTop le_rfl)).map_of_mem_iff (L' := longTop) γ fun x => by
    have h := apply_mem_collarBelow_iff hgm hg0 hγ hγ' L' x
    rwa [hLg] at h
  suffices e : pointMap γ '' cleanRibbons σ W L' = cleanRibbons σ W longTop by rwa [e] at h
  rw [cleanRibbons, image_union, image_straightRibbons S.marks γ φ.symm.contMDiff.contDiff hgd hg0
    hγ
    (by linarith), hLg]
  refine congrArg (straightRibbons W S.marks longTop ∪ ·) ?_
  -- the arch is its middle and two feet
  have hsplit : ∀ L : ℝ, 1 ≤ L → archBand (σ.outWindow W) σ.spot.colour {b | arch b 2 < L} =
      archBand (σ.outWindow W) σ.spot.colour {b | arch b 2 < 1} ∪
        archBand (σ.outWindow W) σ.spot.colour {b | arch b 2 ∈ Ioo (24 / 25) L} := fun L hL => by
    ext z
    constructor
    · rintro ⟨b, hb, r⟩
      rcases lt_or_ge (arch b 2) 1 with h | h
      exacts [Or.inl ⟨b, h, r⟩, Or.inr ⟨b, ⟨by linarith, hb⟩, r⟩]
    · rintro (⟨b, hb, r⟩ | ⟨b, hb, r⟩)
      exacts [⟨b, lt_of_lt_of_le hb hL, r⟩, ⟨b, hb.2, r⟩]
  rw [hsplit L' (by linarith), hsplit longTop (by linarith), image_union]
  refine congrArg₂ (· ∪ ·) ?_ ?_
  · refine image_archBand σ.spot.colour (fun b _ => ((σ.isLocalDiffeomorphAt_outWindow W
      (lt_of_lt_of_le (by norm_num) (two_thirds_le_arch_height b))).1).mdifferentiableAt (by simp))
      (fun b _ => γ.mdifferentiable (by simp) _) fun b hb => ?_
    filter_upwards [(isOpen_Iio.preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).mem_nhds
      (show arch b 2 < 1 from hb)] with p hp
    exact hlow _ (by
      rw [halfLineCoord_mk]
      exact max_lt (lt_trans (show p 2 < 1 from hp) (by linarith)) (by linarith))
  · rw [archBand_feet σ (J := Ioo (24 / 25) L') (Ioo_subset_Ico_self.trans (Ico_subset_Ico_right
        ((hfc longTop le_rfl).trans (by linarith)))),
      archBand_feet σ (J := Ioo (24 / 25) longTop) Ioo_subset_Ico_self]
    have hpos : ∀ v : ℝ, -outward true * v ∈ Ioo (24 / 25 : ℝ) L' → 0 < -v := fun v hv => by
      simp [outward] at hv
      linarith [hv.1]
    refine (image_ribbonsOver (Ψ' := collarLine W.outCollar true) (f := fun v => -φ.symm (-v))
      (fun p _ v _ => γ.mdifferentiable (by simp) _)
      (fun v hv x => mdifferentiableAt_collarLine W.isLocalDiffeomorph_outCollar
        (show 0 < -outward true * v by simpa [outward] using hpos v hv) x)
      (fun v hv x => mdifferentiableAt_collarLine W.isLocalDiffeomorph_outCollar
        (show 0 < -outward true * -φ.symm (-v) by
          simpa [outward] using hg0.symm.trans_lt (hgm (hpos v hv))) x)
      (fun v _ => ⟨deriv φ.symm (-v), hgd _,
        ((((φ.symm.contMDiff.contDiff.differentiable (by simp) (-v)).hasDerivAt).comp v
          (hasDerivAt_neg v)).neg).congr_deriv (by simp)⟩) (isOpen_Ioo.preimage (by fun_prop))
        fun v hv x => ?_).trans ?_
    · show γ (W.outCollar _) = W.outCollar _
      rw [hγ, halfLineMap_mk _ (by simpa [outward] using (hpos v hv).le)]
      simp [outward]
    · refine congrArg (ribbonsOver _ (range σ.mark)) (Set.ext fun v => ?_)
      have hov : ∀ v : ℝ, -outward true * v = -v := fun v => by simp [outward]
      have h24 : φ.symm (24 / 25) = 24 / 25 := hgfix _ (Or.inl (by linarith))
      constructor
      · rintro ⟨w, hw, rfl⟩
        simp only [mem_ofPred_eq, mem_preimage, hov, mem_Ioo, neg_neg] at hw ⊢
        exact ⟨h24 ▸ hgm hw.1, hLg ▸ hgm hw.2⟩
      · intro hv
        simp only [mem_ofPred_eq, hov, mem_Ioo] at hv
        refine ⟨-φ (-v), ?_, by simp⟩
        simp only [mem_preimage, hov, mem_Ioo, neg_neg]
        have h1 := hm hv.1
        rw [hfix _ (Or.inl (by linarith))] at h1
        exact ⟨h1, hm hv.2⟩

omit [Category.{v} C] in
/-- **A move of the arch along itself.**  When the move of space read in the window keeps the
arch with the direction across it and fixes what is high, the band below a high height is carried
to itself. -/
theorem image_archBand_move (j : W.carrier → W.carrier) (hj : MDifferentiable (𝓡∂ (2 + 1))
      (𝓡∂ (2 + 1)) j) (F : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) {k : ℝ → ℝ} (G : C) {L : ℝ}
    (hFj : ∀ p : E3, 0 < p 2 → j (σ.outWindow W p) = σ.outWindow W (F p))
    (hks : Differentiable ℝ k) (hkd : ∀ b, 0 < deriv k b) (hksurj : Surjective k)
    (hk : ∀ b, F (arch b) = arch (k b)) (hfix : ∀ p : E3, L ≤ p 2 → F p = p)
    (hF : ∀ b, fderiv ℝ F (arch b) acrossDir = acrossDir) :
    pointMap j '' archBand (σ.outWindow W) G {b | arch b 2 < L} =
      archBand (σ.outWindow W) G {b | arch b 2 < L} := by
  have hpos : ∀ b, 0 < arch b 2 := fun b =>
    lt_of_lt_of_le (by norm_num) (two_thirds_le_arch_height b)
  have hw : ∀ b, MDifferentiableAt (𝓡 3) (𝓡∂ (2 + 1)) (σ.outWindow W) (arch b) := fun b =>
    (σ.isLocalDiffeomorphAt_outWindow W (hpos b)).1.mdifferentiableAt (by simp)
  have hki : Function.Injective k := (strictMono_of_deriv_pos hkd).injective
  have hkfix : ∀ b, L ≤ arch b 2 → k b = b := fun b hb =>
    injective_arch ((hk b).symm.trans (hfix _ hb))
  refine (image_archBand (Ψ' := σ.outWindow W ∘ F) G (fun b _ => hw b)
    (fun b _ => hj _) fun b _ => ?_).trans ?_
  · filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.eventually
      (Ioi_mem_nhds (show (0 : ℝ) < arch b 2 from hpos b))] with p hp using hFj p hp
  · rw [archBand_comp (σ.outWindow W) F k G hk hks (fun b _ => hkd b)
      (fun b _ => F.contDiff.differentiable (by simp) _) (fun b _ => hF b) fun b _ => hw (k b)]
    refine congrArg (archBand _ G) (Set.ext fun b => ⟨?_, fun hb => ?_⟩)
    · rintro ⟨a, ha, rfl⟩
      refine (show arch (k a) 2 < L from ?_)
      by_contra! hL
      have := hki (hkfix _ hL)
      rw [this] at hL
      exact (show arch a 2 < L from ha).not_ge hL
    · obtain ⟨a, rfl⟩ := hksurj b
      refine ⟨a, (show arch a 2 < L from ?_), rfl⟩
      by_contra! hL
      rw [hkfix a hL] at hb
      exact (show arch a 2 < L from hb).not_ge hL

/-- **Moves which fix figures with a finger.**  A change of height of the collar followed by a
move of the window which keeps the arch fixes a figure with a finger up to `L`, when both fix
the heights from a height below `L` on. -/
theorem map_eq_self_of_move {Φ : BordismFigure C W.carrier} {L M : ℝ} (hL0 : 0 ≤ L) (hML : M < L)
    (hΦ : MatchesBelow W Φ L (cleanRibbons σ W L))
    (γ e : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier)
    (φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hφd : ∀ t, 0 < deriv φ t) (hφ0 : φ 0 = 0)
    (hφfix : ∀ t, M ≤ t → φ t = t)
    (hγ : ∀ q, γ (W.outCollar q) = W.outCollar (halfLineMap φ q.1, q.2))
    (hγ' : ∀ w ∉ range W.outCollar, γ w = w) (A : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) {K : Set E3}
    (hK : IsCompact K) (hKh : ∀ p ∈ K, 0 < p 2 ∧ p 2 ≤ M) (hAK : ∀ p ∉ K, A p = p)
    (he : ∀ p : E3, 0 ≤ p 2 → e (σ.outWindow W p) = σ.outWindow W (A p))
    (he' : ∀ w ∉ σ.outWindow W '' K, e w = w) {k : ℝ → ℝ} (hks : Differentiable ℝ k)
    (hkd : ∀ b, 0 < deriv k b) (hksurj : Surjective k)
    (hk : ∀ b, A (vertical φ (arch b)) = arch (k b))
    (hA : ∀ b, fderiv ℝ (⇑A ∘ vertical φ) (arch b) acrossDir = acrossDir) :
    (Φ.map γ).map e = Φ := by
  rw [BordismFigure.map_map_eq _ _ _ (γ.mdifferentiable (by simp)) (e.mdifferentiable (by simp))]
  have hm : StrictMono φ := strictMono_of_deriv_pos hφd
  have hφL : φ L = L := hφfix L hML.le
  set C₀ := W.outCollar '' {q | halfLineCoord q.1 ≤ M}
  have hC₀ : IsClosed C₀ := by
    have e : {q : EuclideanHalfSpace 1 × S.surface.carrier | halfLineCoord q.1 ≤ M} =
        {a | halfLineCoord a ≤ M} ×ˢ (univ : Set S.surface.carrier) := by
      ext q; simp
    refine (IsCompact.image ?_ W.isLocalDiffeomorph_outCollar.contMDiff.continuous).isClosed
    rw [e]
    refine IsCompact.prod ?_ isCompact_univ
    refine (isCompact_Icc (a := (0 : ℝ)) (b := M)).image continuous_halfLineMk |>.of_isClosed_subset
      (isClosed_le continuous_halfLineCoord continuous_const) fun a ha => ?_
    exact ⟨halfLineCoord a, ⟨halfLineCoord_nonneg a, ha⟩, halfLineMk_coord a⟩
  have hKc : IsClosed (σ.outWindow W '' K) :=
    (hK.image (σ.continuous_outWindow W)).isClosed
  have hKsub : σ.outWindow W '' K ⊆ C₀ := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, show halfLineCoord (halfLineMk (p 2)) ≤ M by
      rw [halfLineCoord_mk_of_nonneg (hKh p hp).1.le]; exact (hKh p hp).2, rfl⟩
  have hγid : ∀ w ∉ C₀, γ w = w := fun w hw => by
    by_cases hr : w ∈ range W.outCollar
    · obtain ⟨q, rfl⟩ := hr
      rw [hγ]
      refine congrArg (fun a => W.outCollar (a, q.2)) ?_
      conv_lhs => rw [← halfLineMk_coord q.1, halfLineMap_mk _ (halfLineCoord_nonneg _),
        hφfix _ (not_le.1 fun h => hw ⟨q, h, rfl⟩).le]
      exact halfLineMk_coord q.1
    · exact hγ' w hr
  have hout : ∀ w ∉ C₀, (⇑e ∘ ⇑γ) =ᶠ[𝓝 w] id := fun w hw => by
    filter_upwards [hC₀.isOpen_compl.mem_nhds hw] with x hx
    show e (γ x) = x
    rw [hγid x hx, he' x fun h => hx (hKsub h)]
  have hsub : C₀ ⊆ collarBelow W L := image_mono fun q (hq : halfLineCoord q.1 ≤ M) =>
    show halfLineCoord q.1 < L from hq.trans_lt hML
  have hiff : ∀ x, e (γ x) ∈ collarBelow W L ↔ x ∈ collarBelow W L := fun x => by
    rw [← apply_mem_collarBelow_iff hm hφ0 hγ hγ' L x, hφL]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hn
      rw [he' _ fun h' => hn (hsub (hKsub h'))] at h
      exact hn h
    · by_cases hn : γ x ∈ σ.outWindow W '' K
      · have hmem : e (γ x) ∈ σ.outWindow W '' K := by
          by_contra h'
          have e2 : e (γ x) = γ x := e.injective (he' _ h')
          rw [e2] at h'
          exact h' hn
        exact hsub (hKsub hmem)
      · rwa [he' _ hn]
  have hP : pointMap (⇑e ∘ ⇑γ) '' cleanRibbons σ W L = cleanRibbons σ W L := by
    rw [cleanRibbons, image_union]
    refine congrArg₂ (· ∪ ·) ?_ ?_
    · have h1 := image_straightRibbons (W := W) S.marks γ φ.contMDiff.contDiff hφd hφ0 hγ hL0
      rw [hφL] at h1
      have h2 : pointMap e '' straightRibbons W S.marks L = straightRibbons W S.marks L := by
        refine (image_congr fun z hz => ?_).trans (image_id _)
        obtain ⟨m, hm', t, -, hzt⟩ := fst_of_mem_straightRibbons hz
        refine BordismFigure.map_point_eq_self _ ?_
        have hn : z.1 ∉ σ.outWindow W '' K := by
          rintro ⟨p, -, ep⟩
          exact σ.plane_ne hm' _ (congrArg Prod.snd (W.injective_outCollar (ep.trans hzt)))
        filter_upwards [hKc.isOpen_compl.mem_nhds hn] with x hx using he' x hx
      conv_rhs => rw [← h2, ← h1, ← image_comp]
      refine image_congr fun z _ => ?_
      refine Sigma.ext rfl (heq_of_eq ?_)
      simp only [pointMap]
      rw [mfderiv_comp z.1 (e.mdifferentiable (by simp) _) (γ.mdifferentiable (by simp) _)]
      rfl
    · refine image_archBand_move σ _ ((e.mdifferentiable (by simp)).comp
        (γ.mdifferentiable (by simp))) ((vertical φ).trans A) σ.spot.colour (fun p hp => ?_) hks
        hkd hksurj hk (fun p hp => ?_) hA
      · show e (γ (W.outCollar _)) = σ.outWindow W (A (vertical φ p))
        rw [hγ, halfLineMap_mk _ hp.le]
        have h0 : 0 ≤ vertical φ p 2 := by
          simp only [vertical_apply]
          simpa using hφ0.symm.trans_le (hm.monotone hp.le)
        refine (congrArg e ?_).trans (he _ h0)
        show W.outCollar _ = W.outCollar (_, σ.plane (planePart (vertical φ p)))
        rw [planePart_vertical]
        simp [vertical_apply]
      · show A (vertical φ p) = p
        rw [show vertical φ p = p by
          ext i; fin_cases i <;> simp [vertical_apply, hφfix _ (hML.le.trans hp)]]
        exact hAK p fun h => by linarith [(hKh p h).2]
  have hmain := hΦ.map_of_mem_iff (L' := L) (⇑e ∘ ⇑γ) hiff
  rw [hP] at hmain
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · by_cases hz : z.1 ∈ collarBelow W L
    · exact ⟨fun h => (hΦ.1.ge (hmain.1.subset ⟨h, hz⟩)).1,
        fun h => (hmain.1.ge (hΦ.1.subset ⟨h, hz⟩)).1⟩
    constructor
    · rintro ⟨z₀, hz₀, rfl⟩
      have h0 : z₀.1 ∉ C₀ := fun h => hz ((hiff _).2 (hsub h))
      exact (congrArg (· ∈ Φ.1) (BordismFigure.map_point_eq_self _ (hout _ h0))).mpr hz₀
    · exact fun h => ⟨z, h, BordismFigure.map_point_eq_self _ (hout _ fun h' => hz (hsub h'))⟩
  · refine (image_congr fun w hw => ?_).trans (image_id _)
    refine Prod.ext (funext fun a => ?_) rfl
    exact (hout _ fun h => disjoint_left.1 (hΦ.2 w hw) (mem_range_self a) (hsub h)).self_of_nhds

end FieldTheoryResults.DGGPR

end
