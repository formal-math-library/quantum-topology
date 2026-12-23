/-
An adapted Morse function on the torus, with four critical points.
-/
import Canon.Lemmas.Bordism.MorseTwoLevels

/-!
# An adapted Morse function on the torus

The torus is glued from the disc, the reversed pair of pants, the pair of pants and the disc with
incoming boundary.  The adapted Morse functions of the four pieces glue to an adapted Morse
function of the torus with four critical points on four different levels: a minimum, two saddles
and a maximum.

## Main results

* `BordismB.IsGluing.exists_isMorseOn_isLocalMin_iff`: gluing two adapted Morse functions keeps
  the local minima and the local maxima among the critical points.
* `BordismB.exists_isMorseOn_torus`: the function of the torus.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace BordismB

variable {M N P : ClosedOrientedManifold 1}

/-- **Gluing adapted Morse functions, with the kind of the critical points.**  In a gluing `X`
of `W₁` and `W₂`, the function `F` glued from adapted Morse functions `F₁` of `W₁` and `F₂` of
`W₂` has a local minimum, or a local maximum, at the image of a critical point of `F₁` or of
`F₂` exactly when the piece has one there. -/
theorem IsGluing.exists_isMorseOn_isLocalMin_iff {W₁ : BordismB M N} {W₂ : BordismB N P}
    {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (h : IsGluing W₁ W₂ X j₁ j₂) {F₁ : W₁.carrier → ℝ} {F₂ : W₂.carrier → ℝ} {a c b : ℝ}
    (h₁ : IsMorseOn W₁ F₁ a c) (h₂ : IsMorseOn W₂ F₂ c b) :
    ∃ F : X.carrier → ℝ, IsMorseOn X F a b ∧ (∀ w, F (j₁ w) = F₁ w) ∧ (∀ w, F (j₂ w) = F₂ w) ∧
      criticalSet X F = j₁ '' criticalSet W₁ F₁ ∪ j₂ '' criticalSet W₂ F₂ ∧
      (∀ w ∈ criticalSet W₁ F₁, (IsLocalMin F (j₁ w) ↔ IsLocalMin F₁ w) ∧
        (IsLocalMax F (j₁ w) ↔ IsLocalMax F₁ w)) ∧
      ∀ w ∈ criticalSet W₂ F₂, (IsLocalMin F (j₂ w) ↔ IsLocalMin F₂ w) ∧
        (IsLocalMax F (j₂ w) ↔ IsLocalMax F₂ w) := by
  obtain ⟨F, hF, hF₁, hF₂, hcrit⟩ := h.exists_isMorseOn h₁ h₂
  have hc₁ : F ∘ j₁ = F₁ := funext hF₁
  have hc₂ : F ∘ j₂ = F₂ := funext hF₂
  refine ⟨F, hF, hF₁, hF₂, hcrit, fun w hw => ⟨?_, ?_⟩, fun w hw => ⟨?_, ?_⟩⟩
  · rw [← h.isLocalMin_left_iff h₁ hw F, hc₁]
  · rw [← h.isLocalMax_left_iff h₁ hw F, hc₁]
  · rw [← h.isLocalMin_right_iff h₂ hw F, hc₂]
  · rw [← h.isLocalMax_right_iff h₂ hw F, hc₂]

/-- **The torus.**  The closed surface glued from the disc, the reversed pair of pants, the pair
of pants and the disc with incoming boundary has an adapted Morse function with exactly four
critical points: a local minimum `p₀` on the level `1 / 8`, two saddles `p₁` and `p₂` on the
levels `3 / 8` and `5 / 8`, and a local maximum `p₃` on the level `7 / 8`. -/
theorem exists_isMorseOn_torus :
    ∃ (F : (glue (glue disc (glue copants pants)) cap).carrier → ℝ)
      (p₀ p₁ p₂ p₃ : (glue (glue disc (glue copants pants)) cap).carrier),
      IsMorseOn (glue (glue disc (glue copants pants)) cap) F 0 1 ∧
      criticalSet (glue (glue disc (glue copants pants)) cap) F = {p₀, p₁, p₂, p₃} ∧
      F p₀ = 1 / 8 ∧ F p₁ = 3 / 8 ∧ F p₂ = 5 / 8 ∧ F p₃ = 7 / 8 ∧
      IsLocalMin F p₀ ∧ ¬ IsLocalMin F p₁ ∧ ¬ IsLocalMax F p₁ ∧
      ¬ IsLocalMin F p₂ ∧ ¬ IsLocalMax F p₂ ∧ IsLocalMax F p₃ := by
  -- the four pieces
  obtain ⟨Fd, pd, hFd, hcd, hvd, hmind⟩ :=
    exists_isMorseOn_disc (a := 0) (c := 1 / 8) (t := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨Fc, pc, hFc, hcc, hvc, hminc, hmaxc⟩ :=
    exists_isMorseOn_copants (a := 1 / 4) (c := 3 / 8) (t := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Fp, pp, σ, hFp, hcp, hvp, hminp, hmaxp, -⟩ :=
    exists_isMorseOn_pants (a := 1 / 2) (c := 5 / 8) (t := 3 / 4) (by norm_num) (by norm_num)
  obtain ⟨Fe, pe, hFe, hce, hve, hmaxe⟩ :=
    exists_isMorseOn_cap (a := 3 / 4) (c := 7 / 8) (t := 1) (by norm_num) (by norm_num)
  have hpd : pd ∈ criticalSet disc Fd := by
    rw [hcd]
    exact mem_singleton _
  have hpc : pc ∈ criticalSet copants Fc := by
    rw [hcc]
    exact mem_singleton _
  have hpp : pp ∈ criticalSet pants Fp := by
    rw [hcp]
    exact mem_singleton _
  have hpe : pe ∈ criticalSet cap Fe := by
    rw [hce]
    exact mem_singleton _
  -- the handle
  obtain ⟨j₁, j₂, hgl₁⟩ : ∃ (j₁ : copants.carrier → (glue copants pants).carrier)
      (j₂ : pants.carrier → (glue copants pants).carrier),
      IsGluing copants pants (glue copants pants) j₁ j₂ := ⟨_, _, isGluing_glue copants pants⟩
  obtain ⟨F₁, hF₁, hF₁c, hF₁p, hcrit₁, hext₁c, hext₁p⟩ :=
    hgl₁.exists_isMorseOn_isLocalMin_iff hFc hFp
  have hq₁ : j₁ pc ∈ criticalSet (glue copants pants) F₁ := by
    rw [hcrit₁]
    exact Or.inl ⟨pc, hpc, rfl⟩
  have hq₂ : j₂ pp ∈ criticalSet (glue copants pants) F₁ := by
    rw [hcrit₁]
    exact Or.inr ⟨pp, hpp, rfl⟩
  -- the disc below the handle
  obtain ⟨k₁, k₂, hgl₂⟩ : ∃ (k₁ : disc.carrier → (glue disc (glue copants pants)).carrier)
      (k₂ : (glue copants pants).carrier → (glue disc (glue copants pants)).carrier),
      IsGluing disc (glue copants pants) (glue disc (glue copants pants)) k₁ k₂ :=
    ⟨_, _, isGluing_glue disc (glue copants pants)⟩
  obtain ⟨F₂, hF₂, hF₂d, hF₂h, hcrit₂, hext₂d, hext₂h⟩ :=
    hgl₂.exists_isMorseOn_isLocalMin_iff hFd hF₁
  have hr₀ : k₁ pd ∈ criticalSet (glue disc (glue copants pants)) F₂ := by
    rw [hcrit₂]
    exact Or.inl ⟨pd, hpd, rfl⟩
  have hr₁ : k₂ (j₁ pc) ∈ criticalSet (glue disc (glue copants pants)) F₂ := by
    rw [hcrit₂]
    exact Or.inr ⟨_, hq₁, rfl⟩
  have hr₂ : k₂ (j₂ pp) ∈ criticalSet (glue disc (glue copants pants)) F₂ := by
    rw [hcrit₂]
    exact Or.inr ⟨_, hq₂, rfl⟩
  -- the disc with incoming boundary on top
  obtain ⟨l₁, l₂, hgl₃⟩ : ∃ (l₁ : (glue disc (glue copants pants)).carrier →
        (glue (glue disc (glue copants pants)) cap).carrier)
      (l₂ : cap.carrier → (glue (glue disc (glue copants pants)) cap).carrier),
      IsGluing (glue disc (glue copants pants)) cap (glue (glue disc (glue copants pants)) cap)
        l₁ l₂ := ⟨_, _, isGluing_glue (glue disc (glue copants pants)) cap⟩
  obtain ⟨F, hF, hFl, hFr, hcrit, hextl, hextr⟩ :=
    hgl₃.exists_isMorseOn_isLocalMin_iff hF₂ hFe
  refine ⟨F, l₁ (k₁ pd), l₁ (k₂ (j₁ pc)), l₁ (k₂ (j₂ pp)), l₂ pe, hF, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [hcrit, hcrit₂, hcrit₁, hcd, hcc, hcp, hce]
    ext x
    simp only [image_singleton, image_union, mem_union, mem_singleton_iff, mem_insert_iff]
    tauto
  · rw [hFl, hF₂d]
    exact hvd
  · rw [hFl, hF₂h, hF₁c]
    exact hvc
  · rw [hFl, hF₂h, hF₁p]
    exact hvp
  · rw [hFr]
    exact hve
  · exact (hextl _ hr₀).1.2 ((hext₂d _ hpd).1.2 hmind)
  · exact fun hm => hminc ((hext₁c _ hpc).1.1 ((hext₂h _ hq₁).1.1 ((hextl _ hr₁).1.1 hm)))
  · exact fun hm => hmaxc ((hext₁c _ hpc).2.1 ((hext₂h _ hq₁).2.1 ((hextl _ hr₁).2.1 hm)))
  · exact fun hm => hminp ((hext₁p _ hpp).1.1 ((hext₂h _ hq₂).1.1 ((hextl _ hr₂).1.1 hm)))
  · exact fun hm => hmaxp ((hext₁p _ hpp).2.1 ((hext₂h _ hq₂).2.1 ((hextl _ hr₂).2.1 hm)))
  · exact (hextr _ hpe).2.2 hmaxe

end BordismB
