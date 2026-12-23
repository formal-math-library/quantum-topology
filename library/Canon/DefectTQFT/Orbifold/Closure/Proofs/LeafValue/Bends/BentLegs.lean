/-
The straight legs of the layers with the differentials of their ends.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Bends.LayerLines
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Regular

/-!
# The straight legs with their differentials

With closed neighbourhoods of the centres the system of the layers is the move at a face near each
point of the segment there, so it has the differential of the move on it.  So the straight legs
carry their framings by these differentials.

## Main results

* `FurtherProofs.Orbifold.exists_bentLegs`: the system with its segments and their differentials.
* `FurtherProofs.Orbifold.exists_bentStraightLegs`: the same with straight legs.
-/

open Set Filter Function Topology DefectTQFT
open FieldTheoryResults.Orbifold
open scoped Manifold ContDiff unitInterval
open RibbonGraphB (unitSquare)

noncomputable section

namespace FurtherProofs.Orbifold

variable {g N : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h₀ : 1 + g ≤ g + 2}
  {K : ℝ × ℝ × ℝ → ℂ} (hδ : IsRegionPattern g δ) (hK : IsRegionChart h₀ δ K)

variable {hδ hK} in
/-- A bent segment is kept by a map equal to the move near each point of a shorter one. -/
theorem IsBentLine.of_eq {a b : Fin (doubleCollar hδ hK).card × Fin 4} {r r' ε : ℝ}
    {Θ k : (BordismB.cylinder (atomSurface g).surface).carrier ≃ₜ
      (BordismB.cylinder (atomSurface g).surface).carrier}
    (h : IsBentLine hδ hK a b N r ε Θ) (hr : r' ≤ r)
    (he : ∀ s : ℝ, |s| < r' → k ∘ (doubleCollar hδ hK).sew a b =ᶠ[𝓝 (0, 0, s)]
      Θ ∘ (doubleCollar hδ hK).sew a b) :
    IsBentLine hδ hK a b N r' ε k := by
  rcases h with ⟨x, c, l, Δ, κ, γ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hκ, hγ0, hline⟩ |
    ⟨x, x', c, l, l', χ, A, B, γ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hγ, hline, hcoord, hp, hn,
      htrans⟩
  · refine .inl ⟨x, c, l, Δ, κ, γ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hκ, hγ0, fun s hs => ?_⟩
    obtain ⟨h, hgood, hd, Γ, L, e₁, e₂, e₃⟩ := hline s ⟨by linarith [hs.1], hs.2.trans_le hr⟩
    have hev := he (s * if c then -1 else 1) (by cases c <;> simp [abs_lt.2 hs])
    rw [show ((0, 0, s * if c then -1 else 1) : ℝ × ℝ × ℝ) = s • (0, 0, if c then -1 else 1) by
      simp] at hev
    exact ⟨hev.self_of_nhds.trans h, hgood, hd, Γ, L, hev.trans e₁, e₂, e₃⟩
  · have hev : ∀ s : ℝ, |s| < r' → k ∘ (doubleCollar hδ hK).sew a b =ᶠ[𝓝 (s • (0, 0, 1))]
        Θ ∘ (doubleCollar hδ hK).sew a b := fun s hs => by simpa using he s hs
    refine .inr ⟨x, x', c, l, l', χ, A, B, γ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hγ,
      fun s hs => (hev s hs).self_of_nhds.trans (hline s (hs.trans_le hr)),
      fun s hs => hcoord s (hs.trans_le hr), hp, hn, fun s hs => ?_⟩
    obtain ⟨Γ, L, e₁, e₂, e₃⟩ := htrans s (hs.trans_le hr)
    exact ⟨Γ, L, (hev s hs).trans e₁, e₂, e₃⟩

variable {hδ hK} in
/-- A bent segment at the top is one for every shorter length. -/
theorem IsBentTopLine.mono {a : Fin (doubleCollar hδ hK).card × Fin 4} {r r' ε : ℝ}
    {Θ : (BordismB.cylinder (atomSurface g).surface).carrier ≃ₜ
      (BordismB.cylinder (atomSurface g).surface).carrier}
    (h : IsBentTopLine hδ hK a r ε Θ) (hr : r' ≤ r) : IsBentTopLine hδ hK a r' ε Θ := by
  obtain ⟨x, c, γ, hcell, ha2, hev, hc, h0, hγ, hd, htrans⟩ := h
  exact ⟨x, c, γ, hcell, ha2, hev, hc.mono (Ico_subset_Ico_right hr), h0,
    fun t ht => hγ t (Ico_subset_Ico_right hr ht), fun t ht => hd t (Ioo_subset_Ioo_right hr ht),
    fun t ht => htrans t (Ioo_subset_Ioo_right hr ht)⟩

variable {hδ hK} in
/-- A bent segment at the top is kept by a map equal to the move on it, near the centre and near
each of its inner points. -/
theorem IsBentTopLine.of_eq {a : Fin (doubleCollar hδ hK).card × Fin 4} {r ε : ℝ}
    {Θ k : (BordismB.cylinder (atomSurface g).surface).carrier ≃ₜ
      (BordismB.cylinder (atomSurface g).surface).carrier}
    (h : IsBentTopLine hδ hK a r ε Θ)
    (h₀ : ∀ᶠ w in 𝓝[{w : ℝ × ℝ × ℝ | 0 ≤ w.2.2}] 0,
      k ((doubleCollar hδ hK).faceMap a w) = Θ ((doubleCollar hδ hK).faceMap a w))
    (h₁ : ∀ t ∈ Ico 0 r, k ((doubleCollar hδ hK).faceMap a (0, 0, t)) =
      Θ ((doubleCollar hδ hK).faceMap a (0, 0, t)))
    (h₂ : ∀ t ∈ Ioo 0 r, k ∘ (doubleCollar hδ hK).faceMap a =ᶠ[𝓝 (0, 0, t)]
      Θ ∘ (doubleCollar hδ hK).faceMap a) :
    IsBentTopLine hδ hK a r ε k := by
  obtain ⟨x, c, γ, hcell, ha2, hev, hc, h0, hγ, hd, htrans⟩ := h
  refine ⟨x, c, γ, hcell, ha2, ?_, hc, h0, fun t ht => (h₁ t ht).trans (hγ t ht), hd,
    fun t ht => ?_⟩
  · filter_upwards [h₀, hev] with w hw hw'
    exact hw.trans hw'
  · obtain ⟨Γ, L, e₁, e₂, e₃⟩ := htrans t ht
    exact ⟨Γ, L, (h₂ t ht).trans e₁, e₂, e₃⟩

variable (hN : ∀ x q, δ x q = referenceTriangle g N x q)
include hN

/-- **The system of the layers with its segments and their differentials.**  The system of
`exists_layerLegs`; moreover on the segments it has the differentials of the moves. -/
theorem exists_bentLegs (A : RegionCollar hδ hK) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : Fin (doubleCollar hδ hK).card × Fin 4 → ℝ, (∀ a, 0 < r a) ∧
      ∀ U : Fin (doubleCollar hδ hK).card × Fin 4 →
          Set (BordismB.cylinder (atomSurface g).surface).carrier,
        (∀ a, U a ∈ 𝓝 ((doubleCollar hδ hK).faceMap a 0)) →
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
        (∀ y, (∀ a, ¬ IsCollarCore hδ hK a.1 →
            (∀ b, (doubleCollar hδ hK).mate a = some b →
              ¬ IsCollarCore hδ hK b.1 ∧ (doubleCollar hδ hK).outgoing a = true) →
            y ∉ U a) → k y = y) ∧
        (∀ a b, (doubleCollar hδ hK).mate a = some b → ¬ IsCollarCore hδ hK a.1 →
          ¬ IsCollarCore hδ hK b.1 → (doubleCollar hδ hK).outgoing a = true →
          IsBentLine hδ hK a b N (r a) ε k) ∧
        ∀ a, (doubleCollar hδ hK).mate a = none → ¬ IsCollarCore hδ hK a.1 →
          IsBentTopLine hδ hK a (r a) ε k := by
  classical
  obtain ⟨U₁, hU₁, hsep⟩ := exists_separatedCentres (doubleCollar hδ hK)
  -- closed ones, so that near a point of a segment the system is the move too
  choose U₀ hU₀ hU₀c hU₀U using fun a => exists_mem_nhds_isClosed_subset (hU₁ a)
  -- the lengths
  have hr : ∀ a, ∃ r > 0, r ≤ 1 / 24 ∧ (¬ IsCollarCore hδ hK a.1 →
      (∀ b, (doubleCollar hδ hK).mate a = some b → ¬ IsCollarCore hδ hK b.1 →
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
            IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞
              (Θ ∘ (doubleCollar hδ hK).sew a b) 0 ∧
            ∃ r' ≥ r, IsBentLine hδ hK a b N r' ε Θ) ∧
      ((doubleCollar hδ hK).mate a = none →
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
            IsBentTopLine hδ hK a r ε Θ)) := fun a => by
    by_cases ha : IsCollarCore hδ hK a.1
    · exact ⟨1 / 24, by norm_num, le_rfl, fun h => absurd ha h⟩
    rcases hm : (doubleCollar hδ hK).mate a with _ | b
    · obtain ⟨r, hr, hmove⟩ := exists_bentFreshMove hδ hK ha hm hε
      refine ⟨min r (1 / 24), lt_min hr (by norm_num), min_le_right _ _,
        fun _ => ⟨fun b hb => by simp at hb, fun _ V hV => ?_⟩⟩
      obtain ⟨Θ, C, G, h₁, h₂, h₃, h₄, h₅⟩ := hmove V hV
      exact ⟨Θ, C, G, h₁, h₂, h₃, h₄, h₅.mono (min_le_left _ _)⟩
    · by_cases hb : IsCollarCore hδ hK b.1
      · exact ⟨1 / 24, by norm_num, le_rfl, fun _ => ⟨fun b' hb' h => by
          obtain rfl := Option.some.inj hb'
          exact absurd hb h, fun h => by simp at h⟩⟩
      obtain ⟨r, hr, hmove⟩ := exists_bentLayerMove hδ hK hN hm ha hb
      refine ⟨min r (1 / 24), lt_min hr (by norm_num), min_le_right _ _,
        fun _ => ⟨fun b' hb' _ V hV => ?_, fun h => by simp at h⟩⟩
      obtain rfl := Option.some.inj hb'
      obtain ⟨Θ, C, G, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hmove V hV ε hε
      exact ⟨Θ, C, G, h₁, h₂, h₃, h₄, h₅, r, min_le_left _ _, h₆⟩
  choose r hrpos hr24 hrmove using hr
  refine ⟨r, hrpos, fun U hU => ?_⟩
  obtain ⟨e, k, he, hreg, hor, hin, hout, hR, hRc, hopen, hextra, hid⟩ :=
    exists_layerSystem hδ hK hN (U := fun a => U a ∩ U₀ a) (fun a => inter_mem (hU a) (hU₀ a))
      (fun a Θ => (∀ b, (doubleCollar hδ hK).mate a = some b →
          ∃ r' ≥ r a, IsBentLine hδ hK a b N r' ε Θ) ∧
        ((doubleCollar hδ hK).mate a = none → IsBentTopLine hδ hK a (r a) ε Θ))
      (fun a b hab ha hb _ V hV => by
        obtain ⟨Θ, C, G, h₁, h₂, h₃, h₄, h₅, h₆⟩ := (hrmove a ha).1 b hab hb V hV
        exact ⟨Θ, C, G, h₁, h₂, h₃, h₄, h₅, fun b' hb' => by
          obtain rfl := Option.some.inj (hab.symm.trans hb')
          exact h₆, fun h => by simp [hab] at h⟩)
      (fun a hm ha V hV => by
        obtain ⟨Θ, C, G, h₁, h₂, h₃, h₄, hline⟩ := (hrmove a ha).2 hm V hV
        obtain ⟨x, c, -, -, -, hev, -⟩ := id hline
        exact ⟨Θ, C, G, h₁, h₂, h₃, h₄,
          ⟨_, (isSmooth_doublePattern hδ hK).isLocalDiffeomorphAt _, hev⟩,
          fun b hb => by simp [hm] at hb, fun _ => hline⟩)
      A
  refine ⟨e, k, he, hreg, hor, hin, hout, hR, hRc, hopen,
    fun y hy => hid y fun a ha h hUa => hy a ha h hUa.1, fun a b hab ha hb hout' => ?_,
    fun a hm ha => ?_⟩
  · have hrel : ∀ b', (doubleCollar hδ hK).mate a = some b' →
        ¬ IsCollarCore hδ hK b'.1 ∧ (doubleCollar hδ hK).outgoing a = true := fun b' hb' => by
      obtain rfl := Option.some.inj (hab.symm.trans hb')
      exact ⟨hb, hout'⟩
    obtain ⟨Θ, ⟨hline, -⟩, -, heq⟩ := hextra a ha hrel
    obtain ⟨r', hr', hline⟩ := hline b hab
    refine hline.of_eq hr' fun s hs => ?_
    obtain ⟨hs₁, hs₂⟩ := abs_lt.1 (hs.trans_le (hr24 a))
    have hnot : ∀ a', a' ≠ a → a' ≠ b → (doubleCollar hδ hK).sew a b (0, 0, s) ∉ U₀ a' :=
        fun a' hne hne' hmem => by
      have hba := (doubleCollar hδ hK).mate_symm a b hab
      replace hmem := hU₀U a' hmem
      rcases le_or_gt s 0 with h | h
      · rw [(doubleCollar hδ hK).sew_of_le a b (w := (0, 0, s)) h] at hmem
        exact hsep a a' hne (fun e => hne' (Option.some.inj (hab.symm.trans e)).symm) (-s)
          ⟨by linarith, by linarith⟩ hmem
      · rw [(doubleCollar hδ hK).sew_of_lt a b (w := (0, 0, s)) h] at hmem
        exact hsep b a' hne' (fun e => hne (Option.some.inj (hba.symm.trans e)).symm) s
          ⟨h.le, by linarith⟩ hmem
    have hball : ((0, 0, s) : ℝ × ℝ × ℝ) ∈ Metric.ball 0 (1 / 12) := by
      simp [Prod.norm_def, abs_lt]
      constructor <;> linarith
    have hev : ∀ᶠ w in 𝓝 ((0, 0, s) : ℝ × ℝ × ℝ), ∀ a', a' ≠ a → a' ≠ b →
        (doubleCollar hδ hK).sew a b w ∉ U₀ a' := eventually_all.2 fun a' => by
      by_cases h : a' ≠ a ∧ a' ≠ b
      · exact ((((doubleCollar hδ hK).continuousOn_sew hab).continuousAt
          (Metric.isOpen_ball.mem_nhds hball)).eventually
            ((hU₀c a').isOpen_compl.mem_nhds (hnot a' h.1 h.2))).mono fun w hw _ _ => hw
      · exact .of_forall fun w h₁ h₂ => absurd ⟨h₁, h₂⟩ h
    filter_upwards [hev] with w hw
    refine heq _ fun a' ha' h' hne hmem => hw a' hne (fun e => ?_) hmem.2
    have := (h' a (e ▸ (doubleCollar hδ hK).mate_symm a b hab)).2
    have h₃ := (doubleCollar hδ hK).outgoing_mate hab
    rw [e] at this
    rw [this, hout'] at h₃
    exact absurd h₃ (by decide)
  · obtain ⟨Θ, ⟨-, hline⟩, hev, heq⟩ := hextra a ha fun b hb => by simp [hm] at hb
    refine (hline hm).of_eq ?_ (fun t ht => heq _ fun a' _ _ hne hmem =>
      hsep a a' hne (by simp [hm]) t ⟨ht.1, ht.2.le.trans (hr24 a)⟩ (hU₀U a' hmem.2))
      fun t ht => ?_
    · have hc : ContinuousWithinAt ((doubleCollar hδ hK).faceMap a)
          {w : ℝ × ℝ × ℝ | 0 ≤ w.2.2} 0 := by
        have h := (doubleCollar hδ hK).continuousOn_faceMap a 0
          ⟨Metric.mem_ball_self (by norm_num), le_refl (0 : ℝ)⟩
        rwa [inter_comm, continuousWithinAt_inter (Metric.ball_mem_nhds 0 (by norm_num))] at h
      exact hc.tendsto.eventually hev
    · have ht' : t < 1 / 12 := by linarith [ht.2.trans_le (hr24 a)]
      have hcont : ContinuousAt ((doubleCollar hδ hK).faceMap a) (0, 0, t) :=
        ((doubleCollar hδ hK).continuousOn_faceMap a).continuousAt (inter_mem
          (Metric.isOpen_ball.mem_nhds (by simp [Prod.norm_def, abs_of_pos ht.1]; linarith))
          (mem_of_superset ((isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
            ).mem_nhds (show (0 : ℝ) < ((0, 0, t) : ℝ × ℝ × ℝ).2.2 from ht.1))
            fun w (hw : (0 : ℝ) < w.2.2) => hw.le))
      have hnear : ∀ᶠ y in 𝓝 ((doubleCollar hδ hK).faceMap a (0, 0, t)), k y = Θ y := by
        have : ∀ᶠ y in 𝓝 ((doubleCollar hδ hK).faceMap a (0, 0, t)),
            ∀ a', a' ≠ a → y ∉ U₀ a' := eventually_all.2 fun a' => by
          by_cases hne : a' = a
          · exact .of_forall fun y h => absurd hne h
          · exact ((hU₀c a').isOpen_compl.eventually_mem fun h =>
              hsep a a' hne (by simp [hm]) t ⟨ht.1.le, ht.2.le.trans (hr24 a)⟩ (hU₀U a' h)).mono
                fun y hy _ => hy
        exact this.mono fun y hy => heq _ fun a' _ _ hne hmem => hy a' hne hmem.2
      exact hcont.eventually hnear


/-- **The straight legs with their differentials.**  The system of `exists_straightLegs`; moreover
near the legs beyond their short ends it is the identity, and on these ends it has the differentials
of the moves. -/
theorem exists_bentStraightLegs (A : RegionCollar hδ hK) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    {Z : Set (BordismB.cylinder (atomSurface g).surface).carrier} (hZ : IsClosed Z)
    (hZf : ∀ a, ¬ IsCollarCore hδ hK a.1 → (doubleCollar hδ hK).faceMap a 0 ∉ Z) :
    ∃ (e k : (BordismB.cylinder (atomSurface g).surface).carrier ≃ₜ
        (BordismB.cylinder (atomSurface g).surface).carrier)
      (he : e '' (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier =
        (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier) (r : ℝ),
      0 < r ∧ r < η ∧ r < 17 / 100 ∧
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
      (∀ z ∈ Z, k z = z) ∧
      (∀ t, ∀ q ∈ unitSquare, k ((doubleCollar hδ hK).plaque t q) =
        (doubleCollar hδ hK).plaque t q) ∧
      (∀ a, ∀ u ∈ Icc (0 : ℝ) (1 - 20 / 17 * r),
        ⇑k =ᶠ[𝓝 ((doubleCollar hδ hK).legPoint a u)] id) ∧
      (∀ a, (IsCollarCore hδ hK a.1 ∨ ∃ b, (doubleCollar hδ hK).mate a = some b ∧
          IsCollarCore hδ hK b.1) → ∀ u ∈ Icc (0 : ℝ) 1,
        ⇑k =ᶠ[𝓝 ((doubleCollar hδ hK).legPoint a u)] id) ∧
      (∀ a b, (doubleCollar hδ hK).mate a = some b → ¬ IsCollarCore hδ hK a.1 →
        ¬ IsCollarCore hδ hK b.1 → (doubleCollar hδ hK).outgoing a = true →
        IsBentLine hδ hK a b N r ε k) ∧
      ∀ a, (doubleCollar hδ hK).mate a = none → ¬ IsCollarCore hδ hK a.1 →
        IsBentTopLine hδ hK a r ε k := by
  classical
  obtain ⟨r₀, hr₀, hmove⟩ := exists_bentLegs hδ hK hN A hε
  set T := doubleCollar hδ hK with hT
  obtain ⟨r, h₁, h₂, h₃⟩ := (Eventually.and (Ioo_mem_nhdsGT hη) (Eventually.and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 17 / 100 by norm_num))
    (eventually_all.2 fun a => Ioo_mem_nhdsGT (hr₀ a)))).exists
  obtain ⟨hr, h₁'⟩ := h₁
  -- what the supports avoid
  let S : Fin T.card × Fin 4 → Fin T.card × Fin 4 → Set ℝ := fun a a' =>
    if a' = a ∨ T.mate a = some a' then Icc 0 (1 - 20 / 17 * r) else Icc 0 1
  have hS : ∀ a a', S a a' ⊆ Icc 0 1 := fun a a' => by
    simp only [S]
    split_ifs
    exacts [Icc_subset_Icc_right (by linarith), subset_rfl]
  let D : Fin T.card × Fin 4 → Set (BordismB.cylinder (atomSurface g).surface).carrier := fun a =>
    Z ∪ ((⋃ t, T.plaque t '' unitSquare) ∪ ⋃ a', T.legPoint a' '' S a a')
  have hD : ∀ a, IsClosed (D a) := fun a => hZ.union (.union
    (isClosed_iUnion_of_finite fun t => ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      ((T.continuousOn_chart t).comp (DualModel.contDiff_square.continuous.comp (continuous_fst
        |>.prodMk (continuous_snd.if_const _ (continuous_const.sub continuous_snd)))).continuousOn
          fun q hq => TetraSystem.openTetrahedron_mem_stdSimplex
            (DualModel.square_mem_openTetrahedron (T.plaque_coord_mem t hq)))).isClosed)
    (isClosed_iUnion_of_finite fun a' => (T.isCompact_legPoint_image a' (by
      simp only [S]; split_ifs <;> exact isCompact_Icc) (hS a a')).isClosed))
  have hcentre : ∀ a, T.legPoint a 1 = T.faceMap a 0 := fun a => by
    rw [TetraSystem.legPoint_eq_faceMap a (by norm_num)]
    simp [show ((0, 0, 0) : ℝ × ℝ × ℝ) = 0 from rfl]
  have hfaceD : ∀ a, ¬ IsCollarCore hδ hK a.1 → T.faceMap a 0 ∉ D a := fun a ha => by
    rintro (h | h | h)
    · exact hZf a ha h
    · obtain ⟨t, q, hq, e⟩ := mem_iUnion.1 h
      refine sew_notMem_openTetrahedron T a a (Metric.mem_ball_self (by norm_num)) rfl t
        ⟨_, DualModel.square_mem_openTetrahedron (T.plaque_coord_mem t hq), ?_⟩
      rw [T.sew_of_le a a (w := (0 : ℝ × ℝ × ℝ)) le_rfl]
      simpa [TetraSystem.plaque, show ((0, 0, 0) : ℝ × ℝ × ℝ) = 0 from rfl] using e
    · obtain ⟨a', u, hu, e⟩ := mem_iUnion.1 h
      rcases T.legPoint_eq (hS a a' hu) (right_mem_Icc.2 zero_le_one)
        (e.trans (hcentre a).symm) with ⟨rfl, rfl⟩ | ⟨hm, rfl, -⟩
      · simp only [S, true_or, if_true, mem_Icc] at hu
        linarith
      · simp only [S, T.mate_symm _ _ hm, or_true, if_true, mem_Icc] at hu
        linarith
  have hU : ∀ a, ∃ F ∈ 𝓝 (T.faceMap a 0),
      IsClosed F ∧ (¬ IsCollarCore hδ hK a.1 → ∀ y ∈ F, y ∉ D a) := fun a => by
    by_cases ha : IsCollarCore hδ hK a.1
    · exact ⟨univ, univ_mem, isClosed_univ, fun h => absurd ha h⟩
    · obtain ⟨F, hF, hFc, hFD⟩ :=
        exists_mem_nhds_isClosed_subset ((hD a).isOpen_compl.mem_nhds (hfaceD a ha))
      exact ⟨F, hF, hFc, fun _ y hy => hFD hy⟩
  choose U hU hUc hUD using hU
  obtain ⟨e, k, he, hreg, hor, hin, hout, hR, hRc, hsm, hkid, hline, htop⟩ := hmove U hU
  -- near what no support meets all stays
  have hfixed : ∀ p, (∀ a, ¬ IsCollarCore hδ hK a.1 → (∀ b, T.mate a = some b →
      ¬ IsCollarCore hδ hK b.1 ∧ T.outgoing a = true) → p ∈ D a) → ⇑k =ᶠ[𝓝 p] id := fun p hp => by
    have hev : ∀ᶠ y in 𝓝 p, ∀ a, ¬ IsCollarCore hδ hK a.1 → (∀ b, T.mate a = some b →
        ¬ IsCollarCore hδ hK b.1 ∧ T.outgoing a = true) → y ∉ U a := eventually_all.2 fun a => by
      by_cases h : p ∈ U a
      · exact .of_forall fun y ha hrep => absurd (hp a ha hrep) (hUD a ha p h)
      · exact ((hUc a).isOpen_compl.eventually_mem h).mono fun y hy _ _ => hy
    exact hev.mono fun y hy => hkid y hy
  refine ⟨e, k, he, r, hr, h₁', h₂.2, hreg, hor, hin, hout, hR, hRc, hsm,
    fun z hz => (hfixed z fun a _ _ => .inl hz).self_of_nhds,
    fun t q hq =>
      (hfixed _ fun a _ _ => .inr (.inl (mem_iUnion.2 ⟨t, q, hq, rfl⟩))).self_of_nhds,
    fun a u hu => hfixed _ fun a' _ _ => .inr (.inr (mem_iUnion.2 ⟨a, u, ?_, rfl⟩)),
    fun a ha u hu => ?_, fun a b hab ha hb ho => ?_, fun a hm ha => ?_⟩
  · simp only [S]
    split_ifs
    exacts [hu, ⟨hu.1, by linarith [hu.2]⟩]
  · refine hfixed _ fun a' ha' hrep => .inr (.inr (mem_iUnion.2 ⟨a, u, ?_, rfl⟩))
    have hne : ¬ (a = a' ∨ T.mate a' = some a) := by
      rintro (rfl | hm)
      · obtain hc | ⟨b, hb, hbc⟩ := ha
        exacts [ha' hc, (hrep b hb).1 hbc]
      · obtain hc | ⟨b, hb, hbc⟩ := ha
        · exact (hrep a hm).1 hc
        · obtain rfl : b = a' := Option.some.inj (hb.symm.trans (T.mate_symm _ _ hm))
          exact ha' hbc
    simp only [S, if_neg hne]
    exact hu
  · exact (hline a b hab ha hb ho).of_eq (h₃ a).2.le fun _ _ => .rfl
  · exact (htop a hm ha).mono (h₃ a).2.le

end FurtherProofs.Orbifold

end
