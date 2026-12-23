/-
The level links of an embedded Morse surface near its boundary circle.
-/
import Canon.Lemmas.Bordism.CollarCurves
import Canon.Lemmas.Bordism.CollarSlabChart
import Canon.Lemmas.Bordism.SlabChartTransition
import Canon.Lemmas.Knot.Concordance.HorizontalLevel
import Canon.Lemmas.Knot.Concordance.LevelTransfer

/-!
# The levels of an embedded Morse surface near its boundary circle

Let the two-dimensional bordism `W`, with the circle as its outgoing end, be embedded in
`ℝ³ × ℝ` by a map `Φ` and a normalised Morse function `f`.  Near the boundary circle the
out-collar is itself a slab chart, whose height is the second coordinate of the plane
(`BordismB.IsMorseOn.exists_isSlabChart_outCollar`); the level links of its slab map are the
collar curves, lifted to the horizontal lines, and these are isotopic to the boundary knot
(`BordismB.IsMorseEmbedding.exists_isotopic_outCollar`).  A level link of any other slab chart at
such a level is a level link of the collar chart, by the change of parameters between the two
charts, and level links of one slab map at one level are unique up to isotopy.

## Main results

* `BordismB.IsMorseEmbedding.exists_isotopic_horizontal`: the level links in a chart whose height
  is the second coordinate.
* `BordismB.IsMorseEmbedding.exists_forall_isotopic_of_isLevelLink`: the level links near the top
  are the boundary knot.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace BordismB

variable {M N : ClosedOrientedManifold 1}

open Knot in
/-- **Level links in a chart with horizontal levels.**  Let a bordism be embedded in `ℝ³ × ℝ`
by `Φ` and `f`, and let `ψ₁` be a slab chart of `f` whose height is the second coordinate of the
plane.  A level link at a height `t` of a slab map made from any slab chart of `f` has one
component, and it is isotopic to the knot `θ ↦ Φ (ψ₁ (θ, t))`. -/
theorem IsMorseEmbedding.exists_isotopic_horizontal {W : BordismB M N} {f : W.carrier → ℝ}
    {Φ : W.carrier → EuclideanSpace ℝ (Fin 3)} (h : W.IsMorseEmbedding f Φ) {a₀ b₀ : ℝ}
    {ψ₁ : ℝ × ℝ → W.carrier} (hcol : IsSlabChart W f a₀ b₀ Prod.snd ψ₁) {a b : ℝ}
    {g : ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → W.carrier} {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}
    (hc : IsSlabChart W f a b g ψ) {t : ℝ} (htab : t ∈ Ioo a b) (ht₂ : t ∈ Ioo a₀ b₀)
    (hF2 : ∀ p, (F p).2 = g p) (hF1 : ∀ p, g p = t → (F p).1 = Φ (ψ p)) {n : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {γ : Fin n → ℝ → ℝ × ℝ} (hL : IsLevelLink F t L γ) :
    ∃ (e : Fin 1 ≃ Fin n) (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      (∀ θ, K 0 θ = Φ (ψ₁ (θ, t))) ∧ (L.sublink e.toEmbedding).IsotopicB K := by
  -- the slab map of the given chart, and the level link on it
  obtain ⟨a₁, ha₁, ha₁t⟩ := exists_between htab.1
  obtain ⟨b₁, hb₁t, hb₁⟩ := exists_between htab.2
  obtain ⟨F₀, hF₀, hF₀2, hF₀1⟩ := hc.exists_isSlabMap h.contMDiff h.injective
    h.injective_mfderiv ha₁ hb₁
  have hL₀ : IsLevelLink F₀ t L γ := by
    refine hL.congr (fun p => by rw [hF₀2, hF2]) fun p hp => ?_
    rw [hF2] at hp
    rw [hF₀1 p (by rw [hp]; exact ⟨ha₁t, hb₁t⟩), hF1 p hp]
  -- the slab map of the horizontal chart
  obtain ⟨a₂, ha₂, ha₂t⟩ := exists_between ht₂.1
  obtain ⟨b₂, hb₂t, hb₂⟩ := exists_between ht₂.2
  obtain ⟨F₁, hF₁, hF₁2, hF₁1⟩ := hcol.exists_isSlabMap h.contMDiff h.injective
    h.injective_mfderiv ha₂ hb₂
  have htS : t ∈ Ioo a₂ b₂ := ⟨ha₂t, hb₂t⟩
  -- the level link is a level link of the horizontal slab map
  obtain ⟨γ', hL₁⟩ : ∃ γ' : Fin n → ℝ → ℝ × ℝ, IsLevelLink F₁ t L γ' := by
    refine hL₀.transfer hF₀ hF₁ htS (fun p hp => ?_) fun q hq => ?_
    · rw [hF₀2] at hp
      obtain ⟨τ, hτ, hτe, hτd⟩ := hc.exists_transition hcol (p := p) (by rw [hp]; exact htab)
        (by rw [hp]; exact ht₂)
      refine ⟨τ, hτ, ?_, hτd⟩
      have hgc : ContinuousAt g p := hc.isAnnulusHeight.contDiff.continuous.continuousAt
      have hnear : ∀ᶠ x in 𝓝 p, g x ∈ Ioo a₁ b₁ ∩ Ioo a₂ b₂ :=
        hgc.eventually ((isOpen_Ioo.inter isOpen_Ioo).mem_nhds
          (by rw [hp]; exact ⟨⟨ha₁t, hb₁t⟩, htS⟩))
      filter_upwards [hτe, hnear] with x hx hgx
      refine Prod.ext ?_ ?_
      · rw [hF₁1 _ (by rw [hx.2]; exact hgx.2), hF₀1 _ hgx.1, hx.1]
      · rw [hF₁2, hF₀2, hx.2]
    · rw [hF₁2] at hq
      have hfq : f (ψ₁ q) = t := (hcol.apply_eq q (by rw [hq]; exact ht₂)).trans hq
      obtain ⟨p, hp, hpq⟩ := hc.surj _ (by rw [hfq]; exact htab)
      have hgp : g p = t := by rw [← hc.apply_eq p hp, hpq, hfq]
      refine ⟨p, Prod.ext ?_ ?_⟩
      · rw [hF₀1 p (by rw [hgp]; exact ⟨ha₁t, hb₁t⟩), hF₁1 q (by rw [hq]; exact htS), hpq]
      · rw [hF₀2, hF₁2, hgp, hq]
  -- the horizontal level link
  obtain ⟨K, hK, hKL⟩ := hF₁.exists_isLevelLink_of_snd htS hF₁2
  obtain ⟨e, he, -⟩ := hL₁.exists_equiv_isotopic hF₁ htS hKL
  exact ⟨e, K, fun θ => by rw [hK θ, hF₁1 (θ, t) htS], he⟩

open Knot in
/-- **The level links near the top are the boundary knot.**  Let a bordism `W` whose outgoing
end is the circle be embedded in `ℝ³ × ℝ` by `Φ` and `f`, and let the knot `k` be
the boundary circle, run in the direction of the circle.  For every level `t < 1` close to `1`,
every level link at the height `t` of a slab map made from a slab chart of `f` has one component,
and it is isotopic to `k`. -/
theorem IsMorseEmbedding.exists_forall_isotopic_of_isLevelLink
    {W : BordismB M circle} {f : W.carrier → ℝ}
    {Φ : W.carrier → EuclideanSpace ℝ (Fin 3)} (h : W.IsMorseEmbedding f Φ) (k : Link 𝓘(ℝ,
        EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hk : ∀ θ : ℝ, Φ (W.outCollar (Manifold.halfLineMk 0, Circle.exp θ)) = k 0 θ) :
    ∃ δ > 0, ∀ t ∈ Ioo (1 - δ) 1, ∀ (a b : ℝ) (g : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → W.carrier)
      (F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ), IsSlabChart W f a b g ψ → t ∈ Ioo a b → (∀ p,
          (F p).2 = g p) →
      (∀ p, g p = t → (F p).1 = Φ (ψ p)) →
      ∀ (n : ℕ) (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (γ : Fin n →
          ℝ → ℝ × ℝ), IsLevelLink F t L γ →
      ∃ e : Fin 1 ≃ Fin n, (L.sublink e.toEmbedding).IsotopicB k := by
  obtain ⟨ε₁, hε₁, hcol⟩ := h.isMorseOn.exists_isSlabChart_outCollar
  obtain ⟨ε₂, hε₂, hiso⟩ := h.exists_isotopic_outCollar k hk
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro t ht a b g ψ F hc htab hF2 hF1 n L γ hL
  have ht1 : 1 - ε₁ < t := by linarith [ht.1, min_le_left ε₁ ε₂]
  have ht2 : 1 - ε₂ < t := by linarith [ht.1, min_le_right ε₁ ε₂]
  obtain ⟨e, K, hK, he⟩ := h.exists_isotopic_horizontal hcol hc htab ⟨ht1, ht.2⟩ hF2 hF1 hL
  exact ⟨e, he.trans (hiso (1 - t) ⟨by linarith [ht.2], by linarith⟩ K hK)⟩

end BordismB
