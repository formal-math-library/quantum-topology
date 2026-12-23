/-
Reidemeister moves over discs of any shape are moves over round discs between planar events.
-/
import Canon.FoamCategories.Ball.Proofs.EventValues
import Canon.FoamCategories.Ball.Proofs.RoundMoves.Band
import Canon.Lemmas.FloerLinks.EventValues.Proofs.MovedLevels
import Canon.Lemmas.FoamCategories.Lasagna.IdentityEvent
import Canon.Lemmas.FoamCategories.Lasagna.Placement
import Canon.Lemmas.FoamCategories.Reidemeister.MovePieces

/-!
# Rounding the disc of a move

A motion takes the disc of a move into a round one so that for some larger radii the round discs
hold no crossing and no vertex outside the disc and meet each segment in a connected piece.  Moved
so, the move is one over a round disc, and it is isotopic to the motion followed by the moved move
and by the motion backwards.  Between the two discs all rims of some interval of radii are crossed
transversally and at no crossing.

## Main results

* `FloerLinks.EventValues.hasRounding`: moves reduce to round moves.
-/

noncomputable section

open Set FoamCat
open scoped Manifold ContDiff

namespace FloerLinks.EventValues

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The slow step from `0` to `1` along which the disc is rounded. -/
private def step (t : ℝ) : ℝ := Real.smoothTransition (3 * t - 1)

private theorem step_of_le {t : ℝ} (ht : t ≤ 1 / 3) : step t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem step_of_ge {t : ℝ} (ht : 2 / 3 ≤ t) : step t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem contDiff_step : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The points of a link moved by a stage of a motion. -/
theorem mem_carrier_moved {n : ℕ} (L : Knot.Link 𝓘(ℝ, E3) E3 n)
    (G : E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3) (x : E3) :
    x ∈ (L.mapDiffeo G).carrier ↔ G.symm x ∈ L.carrier := by
  rw [Knot.Link.carrier_mapDiffeo]
  exact ⟨fun ⟨y, hy, e⟩ => by rwa [← e, Diffeomorph.symm_apply_apply],
    fun hy => ⟨_, hy, Diffeomorph.apply_symm_apply _ _⟩⟩

/-- A traced cobordism is isotopic to the tracks of a motion around its image under the last
stage. -/
theorem isotopicB_moved_stack {n₀ n₁ n : ℕ} {K₀ K₀' : Knot.Link 𝓘(ℝ, E3) E3 n₀}
    {K₁ K₁' : Knot.Link 𝓘(ℝ, E3) E3 n₁} (E : Knot.LinkCobordism K₀ K₁)
    {Φ : ℝ → Knot.Link 𝓘(ℝ, E3) E3 n} (hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2)
    (hΦE : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ E.carrier ↔ x ∈ (Φ t).carrier)
    {G : ℝ → E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3} (hG : ContDiff ℝ ∞ fun p : ℝ × E3 => G p.1 p.2)
    (hG' : ContDiff ℝ ∞ fun p : ℝ × E3 => (G p.1).symm p.2) (hG0 : ∀ x, G 0 x = x)
    {E₁ : Knot.LinkCobordism K₀ K₀'} {E₂ : Knot.LinkCobordism K₀' K₁'}
    {E₃ : Knot.LinkCobordism K₁' K₁}
    (hE₁ : ∀ t x, (x, t) ∈ E₁.carrier ↔ (G (step t)).symm x ∈ K₀.carrier)
    (hE₂' : ∀ x t, (x, t) ∈ E₂.carrier ↔ ((G 1).symm x, t) ∈ E.carrier)
    (hE₃ : ∀ t x, (x, t) ∈ E₃.carrier ↔ (G (step (1 - t))).symm x ∈ K₁.carrier) :
    E.IsotopicB ((E₁.stack E₂).stack E₃) := by
  obtain ⟨Ψ, hΨ, hΨE⟩ := exists_levels E hΦ hΦE
  let CX := Knot.LinkCobordism.cylinder K₀
  let CY := Knot.LinkCobordism.cylinder K₁
  have hS : ∀ t x, (x, t) ∈ ((CX.stack E).stack CY).carrier ↔ (x, 4 * t - 1) ∈ E.carrier := by
    intro t x
    have hX := mem_iff_of_nonpos E (t := 4 * t - 1) (x := x)
    have hY := mem_iff_of_one_le E (t := 4 * t - 1) (x := x)
    show (t ≤ 1 / 2 ∧ (2 * t ≤ 1 / 2 ∧ x ∈ K₀.carrier ∨ 1 / 2 ≤ 2 * t ∧
        (x, 2 * (2 * t) - 1) ∈ E.carrier) ∨ 1 / 2 ≤ t ∧ x ∈ K₁.carrier) ↔ _
    rw [show 2 * (2 * t) - 1 = 4 * t - 1 by ring]
    constructor
    · rintro (⟨-, ⟨h, hx⟩ | ⟨-, hx⟩⟩ | ⟨h, hx⟩)
      · exact (hX (by linarith)).2 hx
      · exact hx
      · exact (hY (by linarith)).2 hx
    · intro hx
      rcases le_or_gt t (1 / 4) with h | h
      · exact Or.inl ⟨by linarith, Or.inl ⟨by linarith, (hX (by linarith)).1 hx⟩⟩
      rcases le_or_gt t (1 / 2) with h' | h'
      · exact Or.inl ⟨h', Or.inr ⟨by linarith, hx⟩⟩
      · exact Or.inr ⟨h'.le, (hY (by linarith)).1 hx⟩
  set a : ℝ → ℝ := fun t => step (4 * t) * step (2 - 2 * t) with hadef
  have hS' : ∀ t x, (x, t) ∈ ((E₁.stack E₂).stack E₃).carrier ↔
      ((G (a t)).symm x, t) ∈ ((CX.stack E).stack CY).carrier := by
    intro t x
    rw [hS]
    set z := (G (a t)).symm x
    have hX := mem_iff_of_nonpos E (t := 4 * t - 1) (x := z)
    have hY := mem_iff_of_one_le E (t := 4 * t - 1) (x := z)
    have a₁ : t ≤ 1 / 4 → a t = step (4 * t) := fun h => by
      simp only [hadef]; rw [step_of_ge (show (2 / 3 : ℝ) ≤ 2 - 2 * t by linarith), mul_one]
    have a₂ : 1 / 4 ≤ t → t ≤ 1 / 2 → a t = 1 := fun h h' => by
      simp only [hadef]
      rw [step_of_ge (show (2 / 3 : ℝ) ≤ 4 * t by linarith),
        step_of_ge (show (2 / 3 : ℝ) ≤ 2 - 2 * t by linarith), mul_one]
    have a₃ : 1 / 2 ≤ t → a t = step (2 - 2 * t) := fun h => by
      simp only [hadef]; rw [step_of_ge (show (2 / 3 : ℝ) ≤ 4 * t by linarith), one_mul]
    show (t ≤ 1 / 2 ∧ (2 * t ≤ 1 / 2 ∧ (x, 2 * (2 * t)) ∈ E₁.carrier ∨
        1 / 2 ≤ 2 * t ∧ (x, 2 * (2 * t) - 1) ∈ E₂.carrier) ∨
        1 / 2 ≤ t ∧ (x, 2 * t - 1) ∈ E₃.carrier) ↔ _
    rw [show 2 * (2 * t) = 4 * t by ring, hE₁, hE₂', hE₃,
      show 1 - (2 * t - 1) = 2 - 2 * t by ring]
    constructor
    · rintro (⟨h', ⟨h, hx⟩ | ⟨h, hx⟩⟩ | ⟨h, hx⟩)
      · exact (hX (by linarith)).2 (by simpa only [z, a₁ (by linarith)] using hx)
      · simpa only [z, a₂ (by linarith) h'] using hx
      · exact (hY (by linarith)).2 (by simpa only [z, a₃ h] using hx)
    · intro hx
      rcases le_or_gt t (1 / 4) with h | h
      · refine Or.inl ⟨by linarith, Or.inl ⟨by linarith, ?_⟩⟩
        simpa only [z, a₁ h] using (hX (by linarith)).1 hx
      rcases le_or_gt t (1 / 2) with h' | h'
      · refine Or.inl ⟨h', Or.inr ⟨by linarith, ?_⟩⟩
        simpa only [z, a₂ h.le h'] using hx
      · refine Or.inr ⟨h'.le, ?_⟩
        simpa only [z, a₃ h'.le] using (hY (by linarith)).1 hx
  have hiso₁ : E.IsotopicB ((CX.stack E).stack CY) :=
    Knot.LinkCobordism.IsotopicB.comp (Knot.LinkCobordism.isotopic_cylinder_stack E)
      (Knot.LinkCobordism.isotopic_stack_cylinder (CX.stack E))
  refine hiso₁.comp (isotopicB_of_moved_levels _ _ (Ψ := fun t => Ψ (4 * t - 1))
    (fun i => (hΨ i).comp
      ((((contDiff_const (c := (4 : ℝ))).mul contDiff_fst).sub
        (contDiff_const (c := (1 : ℝ)))).prodMk contDiff_snd))
    (fun t x => (hS t x).trans (hΨE _ x)) hG hG' hG0 ((contDiff_step.comp (by fun_prop)).mul
      (contDiff_step.comp (by fun_prop))) (fun t ht => ?_) hS')
  show step (4 * t) * step (2 - 2 * t) = 0
  rcases ht with h | h
  · rw [step_of_le (show 4 * t ≤ 1 / 3 by linarith), zero_mul]
  · rw [step_of_le (show 2 - 2 * t ≤ 1 / 3 by linarith), mul_zero]

/-- The image of a move under a motion that takes its disc into a round one and keeps the rest
away is a round move. -/
theorem isRoundMove_moved {N : ℕ} {X Y : DrawnLink} {E : Knot.LinkCobordism X.link Y.link}
    {U : Set (ℝ × ℝ)} {F : GradedChainMap N X.diagram Y.diagram 0}
    {Φ : ℝ → Knot.Link 𝓘(ℝ, E3) E3 X.numComponents} {t₀ : ℝ} (hF : IsReidemeisterMap U F)
    (htr : IsTracedBy X Y E Φ) (heq : EqOn X.chart Y.chart (interior U)ᶜ)
    (hrest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ X.chart '' U →
      ((x, t) ∈ E.carrier ↔ x ∈ X.link.carrier))
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ t₀ → ∃ P : Diagram.PlaneDiagram X.numComponents,
      P.IsProjectionOf (Φ t))
    {c : ℝ × ℝ} {r₀ r₁ : ℝ} (hr₀ : 0 ≤ r₀) (hlt : r₀ < r₁)
    {Θ : ℝ → ℝ × ℝ → ℝ × ℝ} (hΘ : Manifold.IsSupportedFamily univ Θ)
    (hKR : ∀ x ∈ X.chart '' U, Θ 1 x ∈ Canon.roundDisc c r₀)
    (hcross : ∀ i p, Placement.IsCrossPoint X.diagram i p → p ∉ U →
      Θ 1 (X.chart p) ∉ Canon.roundDisc c r₁)
    (hvert : ∀ e, X.diagram.tail e ∉ U →
      Θ 1 (X.chart (X.diagram.tail e)) ∉ Canon.roundDisc c r₁)
    (hstub : ∀ e, ∀ q ∈ segment ℝ (X.diagram.tail e) (X.diagram.head e),
      Θ 1 (X.chart q) ∈ Canon.roundDisc c r₁ →
        (segment ℝ (X.diagram.tail e) (X.diagram.head e) ∩ U).Nonempty)
    (hleave : ∀ i, ∃ θ, Θ 1 (planeProj (X.link i θ)) ∉ Canon.roundDisc c r₁)
    (hconn : ∀ r ∈ Ioo r₀ r₁, ∀ e, IsPreconnected (segment ℝ (X.diagram.tail e)
      (X.diagram.head e) ∩ {q | Θ 1 (X.chart q) ∈ Canon.roundDisc c r}))
    {G : ℝ → E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3} {g : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hgΘ : ∀ t x, g t x = Θ t x) (hproj : ∀ t x, planeProj (G t x) = g t (planeProj x))
    (hz : ∀ t x, G t x 2 = x 2) {LX : Knot.Link 𝓘(ℝ, E3) E3 X.numComponents}
    {LY : Knot.Link 𝓘(ℝ, E3) E3 Y.numComponents} {cX cY : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    {hdX : Draws X.diagram LX cX} {hdY : Draws Y.diagram LY cY}
    (hLX : LX = X.link.mapDiffeo (G 1)) (hLY : LY = Y.link.mapDiffeo (G 1))
    (hcX : cX = X.chart.trans (g 1)) (hcY : cY = Y.chart.trans (g 1))
    {E' : Knot.LinkCobordism LX LY}
    (hrims : ∀ r ∈ Ioo r₀ r₁,
      LX.toPeriodOne.HasCleanRim c r ∧ LY.toPeriodOne.HasCleanRim c r)
    (hE₂' : ∀ x t, (x, t) ∈ E'.carrier ↔ ((G 1).symm x, t) ∈ E.carrier) :
    IsRoundMove ⟨X.diagram, X.uncoloured, X.apart, X.numComponents, LX, cX, hdX⟩
      ⟨Y.diagram, Y.uncoloured, Y.apart, Y.numComponents, LY, cY, hdY⟩ E' U F c r₀ r₁ := by
  subst hLX hLY hcX hcY
  set K : Set (ℝ × ℝ) := X.chart '' U
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have hgs : ContDiff ℝ ∞ (g 1) := (funext (hgΘ 1) : ⇑(g 1) = Θ 1) ▸ hΘ.contDiff 1
  have hgs' : ContDiff ℝ ∞ (g 1).symm := by
    have e : ⇑(g 1).symm = Θ' 1 := funext fun x => (g 1).injective (by
      rw [Homeomorph.apply_symm_apply, hgΘ, (hinv 1 x).2])
    rw [e]
    exact hΘ'.contDiff 1
  have hK' : X.chart.trans (g 1) '' U = g 1 '' K := image_comp (g 1) X.chart U
  refine ⟨hF, ⟨fun t => (Φ t).mapDiffeo (G 1), t₀, ⟨fun i => ?_, fun t ht x => ?_⟩,
    fun t ht hne => exists_projection_moved (hreg t ht hne) (G 1) hgs hgs' (hproj 1) (hz 1)⟩,
    fun x hx => congrArg (g 1) (heq hx), fun t ht x hx => ?_, hr₀, hlt, ?_,
    fun i p hp hpU => ?_, fun e he => ?_, fun e q hq hin => ?_, fun i => ?_, fun r hr e => ?_,
        hrims⟩
  · exact (G 1).contMDiff.contDiff.comp (htr.1 i)
  · rw [hE₂', htr.2 t ht, mem_carrier_moved]
  · rw [hK'] at hx
    rw [hE₂', mem_carrier_moved]
    refine hrest t ht _ fun h => hx ?_
    have e := hproj 1 ((G 1).symm x)
    rw [Diffeomorph.apply_symm_apply] at e
    exact ⟨_, h, e.symm⟩
  · rw [hK']
    rintro _ ⟨x, hx, rfl⟩
    rw [hgΘ]
    exact hKR x hx
  · show g 1 (X.chart p) ∉ _
    rw [hgΘ]
    exact hcross i p hp hpU
  · show g 1 (X.chart _) ∉ _
    rw [hgΘ]
    exact hvert e he
  · refine hstub e q hq ?_
    rw [← hgΘ]
    exact hin
  · obtain ⟨θ, hθ⟩ := hleave i
    refine ⟨θ, ?_⟩
    show planeProj (G 1 (X.link i θ)) ∉ _
    rw [hproj, hgΘ]
    exact hθ
  · have h' : {q | g 1 (X.chart q) ∈ Canon.roundDisc c r} =
        {q | Θ 1 (X.chart q) ∈ Canon.roundDisc c r} := by simp only [hgΘ]
    exact h'.symm ▸ hconn r hr e

/-- The track of stages of a motion is a planar event with the identity as its map. -/
theorem isPlanarEvent_moved (N : ℕ) (k : Type) [CommRing k] (X : DrawnLink) {O : Set (ℝ × ℝ)}
    {Θ : ℝ → ℝ × ℝ → ℝ × ℝ} (hΘ : Manifold.IsSupportedFamily O Θ)
    {G : ℝ → E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3} {g : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hG : ContDiff ℝ ∞ fun p : ℝ × E3 => G p.1 p.2)
    (hg : Continuous fun p : ℝ × (ℝ × ℝ) => g p.1 p.2) (hgΘ : ∀ t x, g t x = Θ t x)
    (hproj : ∀ t x, planeProj (G t x) = g t (planeProj x)) (hz : ∀ t x, G t x 2 = x 2)
    {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) {L₀ L₁ : Knot.Link 𝓘(ℝ, E3) E3 X.numComponents}
    {c₀ c₁ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {hd₀ : Draws X.diagram L₀ c₀} {hd₁ : Draws X.diagram L₁ c₁}
    (h₀ : ∀ x, g (b 0) (X.chart x) = c₀ x) (h₁ : ∀ x, g (b 1) (X.chart x) = c₁ x)
    (E : Knot.LinkCobordism L₀ L₁)
    (hE : ∀ t x, (x, t) ∈ E.carrier ↔ x ∈ (X.link.mapDiffeo (G (b t))).carrier) :
    IsPlanarEvent N k ⟨X.diagram, X.uncoloured, X.apart, X.numComponents, L₀, c₀, hd₀⟩
      ⟨X.diagram, X.uncoloured, X.apart, X.numComponents, L₁, c₁, hd₁⟩ E LinearMap.id := by
  obtain ⟨C, hC, hCid⟩ := exists_isotopyMap_refl (N := N) X.uncoloured
  exact ⟨PlaneIsotopy.refl, Equiv.refl _, C, fun t => X.link.mapDiffeo (G (b t)),
    fun t => X.chart.trans (g (b t)), hC.isIsotopyMap, (homologyMap_eq_id k C hCid).symm,
    ⟨fun i => hG.comp ((hb.comp contDiff_fst).prodMk ((X.link.contDiff i).comp contDiff_snd)),
      fun t _ x => hE t x⟩,
    hg.comp ((hb.continuous.comp continuous_fst).prodMk (X.chart.continuous.comp continuous_snd)),
    fun t _ => draws_moved X.draws hΘ hg hgΘ hproj hz _, fun x _ => h₀ x, fun x _ => h₁ x⟩

/-- **Every move is, up to isotopy, a planar event, a move over a round disc and a planar event,
with the same map.** -/
theorem hasRounding (N : ℕ) (k : Type) [CommRing k] : HasRounding N k := by
  classical
  intro X Y E f hev
  obtain ⟨U, F, Φ, t₀, hF, rfl, htr, heq, hrest, hreg⟩ := hev
  obtain ⟨m, na, nk, nk', _, _, _, hag, -, hshape, -⟩ := hF.exists_pieces
  obtain ⟨c, r₀, r₁, Θ, hr₀, hlt, hΘ, hKR, hcross, hvert, hstub, hleave, hconn⟩ :=
    exists_rounding_motion hag.1 hag.2.1 hag.2.2.1 hag.2.2.2.2.2.1 (I := univ)
      fun i _ => exists_outside X.draws hshape i
  obtain ⟨G, g, hG, hG', hg, hgΘ, hG0, hproj, hz⟩ := exists_spaceMotion hΘ
  have hg0 : ∀ x, g 0 x = x := fun x => by rw [hgΘ, hΘ.2.1]
  -- the moved drawings
  have hdX := draws_moved X.draws hΘ hg hgΘ hproj hz 1
  have hdY := draws_moved Y.draws hΘ hg hgΘ hproj hz 1
  have hrefl : ∀ {n : ℕ} (L : Knot.Link 𝓘(ℝ, E3) E3 n), L.mapDiffeo (G 0) = L := fun L =>
    Knot.Link.ext fun i s => by rw [Knot.Link.mapDiffeo_apply, hG0]
  have hsm : ∀ {n : ℕ} (L : Knot.Link 𝓘(ℝ, E3) E3 n) {b : ℝ → ℝ}, ContDiff ℝ ∞ b → ∀ i,
      ContDiff ℝ ∞ fun p : ℝ × ℝ => L.mapDiffeo (G (b p.1)) i p.2 := fun L b hb i =>
    hG.comp ((hb.comp contDiff_fst).prodMk ((L.contDiff i).comp contDiff_snd))
  have hcs : ContDiff ℝ ∞ fun t : ℝ => step (1 - t) :=
    contDiff_step.comp (contDiff_const.sub contDiff_id)
  -- the three events
  have hpath₁ : Knot.IsIsotopyPath X.link (X.link.mapDiffeo (G 1))
      fun t => X.link.mapDiffeo (G (step t)) :=
    ⟨hsm X.link contDiff_step, 1 / 3, by norm_num,
      fun t ht => by show X.link.mapDiffeo (G (step t)) = X.link
                     rw [step_of_le ht.le, hrefl],
      fun t ht => by show X.link.mapDiffeo (G (step t)) = X.link.mapDiffeo (G 1)
                     rw [step_of_ge (by linarith)]⟩
  have hpath₃ : Knot.IsIsotopyPath (Y.link.mapDiffeo (G 1)) Y.link
      fun t => Y.link.mapDiffeo (G (step (1 - t))) :=
    ⟨hsm Y.link hcs, 1 / 3, by norm_num,
      fun t ht => by show Y.link.mapDiffeo (G (step (1 - t))) = Y.link.mapDiffeo (G 1)
                     rw [step_of_ge (by linarith)],
      fun t ht => by show Y.link.mapDiffeo (G (step (1 - t))) = Y.link
                     rw [step_of_le (by linarith), hrefl]⟩
  obtain ⟨E₂, hE₂⟩ := E.exists_spaceMap (G 1) (L₀' := X.link.mapDiffeo (G 1))
    (L₁' := Y.link.mapDiffeo (G 1))
    (fun _ _ => rfl) (fun _ _ => rfl)
  set E₁ := Knot.LinkCobordism.track _ hpath₁
  set E₃ := Knot.LinkCobordism.track _ hpath₃
  have hE₂' : ∀ x t, (x, t) ∈ E₂.carrier ↔ ((G 1).symm x, t) ∈ E.carrier := fun x t => by
    rw [hE₂]
    exact ⟨fun ⟨p, hp, e⟩ => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (G 1 p.1, p.2) = (x, t) from e)
        rwa [Diffeomorph.symm_apply_apply],
      fun hp => ⟨_, hp, Prod.ext (Diffeomorph.apply_symm_apply _ _) rfl⟩⟩
  have h₁ := isPlanarEvent_moved N k X hΘ hG hg hgΘ hproj hz contDiff_step (L₀ := X.link)
    (c₀ := X.chart) (hd₀ := X.draws) (c₁ := X.chart.trans (g 1)) (hd₁ := hdX)
    (fun x => by rw [step_of_le (by norm_num), hg0])
    (fun x => by rw [step_of_ge (by norm_num)]; rfl) E₁ fun t x => Iff.rfl
  have h₃ := isPlanarEvent_moved N k Y hΘ hG hg hgΘ hproj hz hcs (c₀ := Y.chart.trans (g 1))
    (hd₀ := hdY) (L₁ := Y.link) (c₁ := Y.chart) (hd₁ := Y.draws)
    (fun x => by rw [step_of_ge (by norm_num)]; rfl)
    (fun x => by rw [step_of_le (by norm_num), hg0]) E₃ fun t x => Iff.rfl
  -- radii between whose rims the moved pictures cross transversally and at no crossing
  obtain ⟨s₀, s₁, hs₀, hs, hs₁, hclean⟩ := Canon.Link.exists_cleanRadii
    (MovieUnique.placed
      ⟨X.diagram, X.uncoloured, X.apart, X.numComponents, _, _, hdX⟩).drawing.generic
    (MovieUnique.placed
      ⟨Y.diagram, Y.uncoloured, Y.apart, Y.numComponents, _, _, hdY⟩).drawing.generic c hr₀ hlt
  have hmono : ∀ {x : ℝ × ℝ} {u v : ℝ}, 0 ≤ u → u ≤ v →
      x ∈ Canon.roundDisc c u → x ∈ Canon.roundDisc c v :=
    fun hu huv hx => le_trans hx (pow_le_pow_left₀ hu huv 2)
  have h01 : 0 ≤ s₁ := hr₀.trans (hs₀.trans hs).le
  have h₂ := isRoundMove_moved hF htr heq hrest hreg (hr₀.trans hs₀.le) hs hΘ
    (fun x hx => hmono hr₀ hs₀.le (hKR x hx))
    (fun i p hp hpU hin => hcross i p hp hpU (hmono h01 hs₁.le hin))
    (fun e he hin => hvert e he (hmono h01 hs₁.le hin))
    (fun e q hq hin => hstub e q hq (hmono h01 hs₁.le hin))
    (fun i => (hleave i (mem_univ i)).imp fun θ hθ hin => hθ (hmono h01 hs₁.le hin))
    (fun r hr => hconn r ⟨hs₀.trans hr.1, hr.2.trans hs₁⟩) hgΘ
    hproj hz
    (hdX := hdX) (hdY := hdY) rfl rfl rfl rfl hclean hE₂'
  exact ⟨⟨X.diagram, X.uncoloured, X.apart, X.numComponents, _, _, hdX⟩,
    ⟨Y.diagram, Y.uncoloured, Y.apart, Y.numComponents, _, _, hdY⟩,
    E₁, E₂, E₃, _, _, U, F, c, s₀, s₁, h₁, h₂, h₃,
    isotopicB_moved_stack E htr.1 htr.2 hG hG' hG0 (fun t x => mem_carrier_moved _ _ x) hE₂'
      (fun t x => mem_carrier_moved _ _ x), by simp only [LinearMap.id_comp, LinearMap.comp_id]⟩

end FloerLinks.EventValues

end
