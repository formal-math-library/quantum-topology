/-
The system of the layers with the segments across the faces of its straight tetrahedra.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerSystem

/-!
# The segments across the faces of the layers

The moves at the faces of the straight tetrahedra have supports off the segments across the other
faces.  So the regular system of the layers keeps each straight tetrahedron straight off small
neighbourhoods of the centres, and on the segment across a face it is the move there.

## Main definitions

* `FieldTheoryResults.Orbifold.IsTopLine`: what the system does to the segment at a face at the top.

## Main results

* `FieldTheoryResults.Orbifold.exists_separatedCentres`: neighbourhoods of the centres off the other
  segments.
* `FieldTheoryResults.Orbifold.exists_layerLegs`: the system with its segments.
-/

open Set Filter Function Topology DefectTQFT
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- **Neighbourhoods of the centres of faces off the short segments at the other faces.** -/
theorem exists_separatedCentres {M : Type} [TopologicalSpace M] [T2Space M] {B : Set M}
    (T : TetraSystem M B) :
    ∃ U : Fin T.card × Fin 4 → Set M, (∀ a, U a ∈ 𝓝 (T.faceMap a 0)) ∧
      ∀ a a', a' ≠ a → T.mate a ≠ some a' → ∀ s ∈ Icc (0 : ℝ) (1 / 24),
        T.faceMap a (0, 0, s) ∉ U a' := by
  let S : Fin T.card × Fin 4 → Set M := fun a =>
    (fun s : ℝ => T.faceMap a (0, 0, s)) '' Icc 0 (1 / 24)
  have hball : ∀ s ∈ Icc (0 : ℝ) (1 / 24),
      ((0, 0, s) : ℝ × ℝ × ℝ) ∈ Metric.ball 0 (1 / 12) := fun s hs => by
    simp [Prod.norm_def, abs_of_nonneg hs.1]
    linarith [hs.2]
  have hS : ∀ a, IsClosed (S a) := fun a =>
    (isCompact_Icc.image_of_continuousOn ((T.continuousOn_faceMap a).comp (by fun_prop)
      fun s hs => ⟨hball s hs, hs.1⟩)).isClosed
  refine ⟨fun a' => (⋃ a ∈ {a | a' ≠ a ∧ T.mate a ≠ some a'}, S a)ᶜ, fun a' => ?_,
    fun a a' h h' s hs hU => hU (mem_biUnion (x := a) ⟨h, h'⟩ (mem_image_of_mem _ hs))⟩
  refine (((Set.toFinite _).isClosed_biUnion fun a _ => hS a).isOpen_compl).mem_nhds fun hmem => ?_
  obtain ⟨a, ⟨h, h'⟩, s, hs, e⟩ := mem_iUnion₂.1 hmem
  rcases T.eq_of_faceMap_eq (hball s hs) hs.1 (Metric.mem_ball_self (by norm_num)) le_rfl e with
    ⟨e₁, e₂⟩ | ⟨hm, -, -⟩
  · have hb := congrArg (fun p => DualModel.bary p a'.2) e₂
    rw [TetraSystem.bary_faceDiffeo_self] at hb
    exact h (Prod.ext e₁.symm (TetraSystem.eq_of_bary_faceDiffeo_eq_zero (hball s hs)
      (hb.trans (by simp))).1)
  · exact h' hm

variable {g N : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h₀ : 1 + g ≤ g + 2}
  {K : ℝ × ℝ × ℝ → ℂ} (hδ : IsRegionPattern g δ) (hK : IsRegionChart h₀ δ K)

variable {hδ hK} in
/-- A segment across a face is kept by a map equal to the move on a shorter one. -/
theorem IsLayerLine.of_eq {a b : Fin (doubleCollar hδ hK).card × Fin 4} {r r' ε : ℝ}
    {Θ k : (BordismB.cylinder (atomSurface g).surface).carrier ≃ₜ
      (BordismB.cylinder (atomSurface g).surface).carrier}
    (h : IsLayerLine hδ hK a b N r ε Θ) (hr : r' ≤ r)
    (he : ∀ s : ℝ, |s| < r' → k ((doubleCollar hδ hK).sew a b (0, 0, s)) =
      Θ ((doubleCollar hδ hK).sew a b (0, 0, s))) :
    IsLayerLine hδ hK a b N r' ε k := by
  rcases h with ⟨x, c, l, Δ, C, γ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hline⟩ |
    ⟨x, x', c, l, l', χ, A, B, γ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hγ, hline, hcoord, hrest⟩
  · refine .inl ⟨x, c, l, Δ, C, γ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, fun s hs => ?_⟩
    obtain ⟨h, hd⟩ := hline s ⟨by linarith [hs.1], hs.2.trans_le hr⟩
    refine ⟨Eq.trans ?_ h, hd⟩
    have hs' : |s * if c then -1 else 1| < r' := by
      cases c <;> simp [abs_lt.2 hs]
    simpa using he (s * if c then -1 else 1) hs'
  · refine .inr ⟨x, x', c, l, l', χ, A, B, γ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hγ,
      fun s hs => Eq.trans ?_ (hline s (hs.trans_le hr)),
      fun s hs => hcoord s (hs.trans_le hr), hrest⟩
    simpa using he s hs

/-- **The segment at a face at the top**: the system makes the face the collar of the upper end,
and on the segment its foot moves along the shear of the face, within `1 + ε` times it, with
increasing depth. -/
def IsTopLine (a : Fin (doubleCollar hδ hK).card × Fin 4) (r ε : ℝ)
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
    ∀ t ∈ Ioo 0 r, ∃ q ∈ Icc 0 (1 + ε), ∃ d > 0, HasDerivAt γ
      (q * ((if poleIdx (regionAbove x) = 0 then 1 / 4 else 0) - 1 / 12),
        q * ((if poleIdx (regionAbove x) = 1 then 1 / 4 else 0) - 1 / 12), d) t

variable (hN : ∀ x q, δ x q = referenceTriangle g N x q)
include hN

/-- **The system of the layers with its segments.**  The lengths of the segments are fixed before
the neighbourhoods of the centres.  The system agrees with the collar on the ends; off the part
under the roofs it is a homeomorphism that is the identity off the neighbourhoods and moves the
segments as the moves at the faces do. -/
theorem exists_layerLegs (A : RegionCollar hδ hK) {ε : ℝ} (hε : 0 < ε) :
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
          IsLayerLine hδ hK a b N (r a) ε k) ∧
        ∀ a, (doubleCollar hδ hK).mate a = none → ¬ IsCollarCore hδ hK a.1 →
          IsTopLine hδ hK a (r a) ε k := by
  classical
  obtain ⟨U₀, hU₀, hsep⟩ := exists_separatedCentres (doubleCollar hδ hK)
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
            ∃ r' ≥ r, IsLayerLine hδ hK a b N r' ε Θ) ∧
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
            IsTopLine hδ hK a r ε Θ)) := fun a => by
    by_cases ha : IsCollarCore hδ hK a.1
    · exact ⟨1 / 24, by norm_num, le_rfl, fun h => absurd ha h⟩
    rcases hm : (doubleCollar hδ hK).mate a with _ | b
    · obtain ⟨x, c, hcell, ha2, r, hr, hmove⟩ := exists_freshMove hδ hK ha hm hε
      refine ⟨min r (1 / 24), lt_min hr (by norm_num), min_le_right _ _,
        fun _ => ⟨fun b hb => by simp at hb, fun _ V hV => ?_⟩⟩
      obtain ⟨Θ, C, G, γ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := hmove V hV
      exact ⟨Θ, C, G, h₁, h₂, h₃, fun y hy => h₄ y (hy.imp_right fun ⟨t, _, ht⟩ => ⟨t, ht⟩),
        x, c, γ, hcell, ha2, h₅, h₆.mono (Ico_subset_Ico_right (min_le_left _ _)), h₇,
        fun t ht => h₈ t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩,
        fun t ht => h₉ t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩⟩
    · by_cases hb : IsCollarCore hδ hK b.1
      · exact ⟨1 / 24, by norm_num, le_rfl, fun _ => ⟨fun b' hb' h => by
          obtain rfl := Option.some.inj hb'
          exact absurd hb h, fun h => by simp at h⟩⟩
      obtain ⟨r, hr, hmove⟩ := exists_layerMove hδ hK hN hm ha hb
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
          ∃ r' ≥ r a, IsLayerLine hδ hK a b N r' ε Θ) ∧
        ((doubleCollar hδ hK).mate a = none → IsTopLine hδ hK a (r a) ε Θ))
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
    refine hline.of_eq hr' fun s hs => heq _ fun a' ha' h' hne hmem => ?_
    have hba := (doubleCollar hδ hK).mate_symm a b hab
    have hne' : a' ≠ b := fun e => by
      have := (h' a (e ▸ hba)).2
      have h₃ := (doubleCollar hδ hK).outgoing_mate hab
      rw [e] at this
      rw [this, hout'] at h₃
      exact absurd h₃ (by decide)
    obtain ⟨hs₁, hs₂⟩ := abs_lt.1 (hs.trans_le (hr24 a))
    rcases le_or_gt s 0 with h | h
    · rw [(doubleCollar hδ hK).sew_of_le a b (w := (0, 0, s)) h] at hmem
      exact hsep a a' hne (fun e => hne' (Option.some.inj (hab.symm.trans e)).symm) (-s)
        ⟨by linarith, by linarith⟩ hmem.2
    · rw [(doubleCollar hδ hK).sew_of_lt a b (w := (0, 0, s)) h] at hmem
      exact hsep b a' hne' (fun e => hne (Option.some.inj (hba.symm.trans e)).symm) s
        ⟨h.le, by linarith⟩ hmem.2
  · obtain ⟨Θ, ⟨-, hline⟩, hev, heq⟩ := hextra a ha fun b hb => by simp [hm] at hb
    obtain ⟨x, c, γ, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hline hm
    refine ⟨x, c, γ, h₁, h₂, ?_, h₄, h₅, fun t ht => (heq _ fun a' _ _ hne hmem => ?_).trans
      (h₆ t ht), h₇⟩
    · have hc : ContinuousWithinAt ((doubleCollar hδ hK).faceMap a)
          {w : ℝ × ℝ × ℝ | 0 ≤ w.2.2} 0 := by
        have h := (doubleCollar hδ hK).continuousOn_faceMap a 0
          ⟨Metric.mem_ball_self (by norm_num), le_refl (0 : ℝ)⟩
        rwa [inter_comm, continuousWithinAt_inter (Metric.ball_mem_nhds 0 (by norm_num))] at h
      filter_upwards [hc.tendsto.eventually hev, h₃] with w hw hw'
      exact hw.trans hw'
    · exact hsep a a' hne (by simp [hm]) t ⟨ht.1, ht.2.le.trans (hr24 a)⟩ hmem.2

end FieldTheoryResults.Orbifold

end
