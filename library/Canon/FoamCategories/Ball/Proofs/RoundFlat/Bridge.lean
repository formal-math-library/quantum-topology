/-
Flat events split into planar events and Morse events.
-/
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Bridge.Isotopy
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Bridge.Rounded
import Canon.FoamCategories.Ball.Proofs.Rounding

/-!
# Flat events as sequences of Morse events

A motion rounds the disc of a flat event, keeping the crossings away, so that the links cross a
slightly larger rim cleanly.  The event is isotopic to the motion, the moved event with changed
times and the motion backwards; the moved event, inside a round disc, splits.

## Main results

* `FloerLinks.EventValues.hasMorseDecomposition`: **flat events split.**
-/

noncomputable section

open Set FoamCat
open FurtherNotions.CobordismSign (sign sign_mul_self)
open scoped Manifold ContDiff

namespace FloerLinks.EventValues

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The levels of a moved event are those of the moved piece. -/
theorem mem_iff_of_moved {N : ℕ} {X Y : DrawnLink} {E : Knot.LinkCobordism X.link Y.link}
    {U : Set (ℝ × ℝ)} {T : LocalTerm N} {z₀ : ℝ} {H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hrest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ X.chart '' U →
      ((x, t) ∈ E.carrier ↔ x ∈ X.link.carrier))
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∈ X.chart '' U →
      ((x, t) ∈ E.carrier ↔ x 2 = z₀ ∧ ∃ q ∈ U, H t q = planeProj x ∧ (q, t) ∈ T.support))
    (G : E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3) {g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hproj : ∀ x, planeProj (G x) = g (planeProj x)) (hz : ∀ x, G x 2 = x 2) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (x : E3) :
    (planeProj x ∉ X.chart.trans g '' U →
      ((G.symm x, t) ∈ E.carrier ↔ x ∈ (X.link.mapDiffeo G).carrier)) ∧
    (planeProj x ∈ X.chart.trans g '' U →
      ((G.symm x, t) ∈ E.carrier ↔
        x 2 = z₀ ∧ ∃ q ∈ U, (H t).trans g q = planeProj x ∧ (q, t) ∈ T.support)) := by
  have hp : planeProj x = g (planeProj (G.symm x)) := by rw [← hproj, G.apply_symm_apply]
  have hmem : planeProj x ∈ X.chart.trans g '' U ↔ planeProj (G.symm x) ∈ X.chart '' U := by
    rw [hp, show ⇑(X.chart.trans g) = g ∘ X.chart from rfl, image_comp,
      g.injective.mem_set_image]
  refine ⟨fun h => (hrest t ht _ (mt hmem.2 h)).trans (mem_carrier_moved _ G x).symm,
    fun h => (hin t ht _ (hmem.1 h)).trans ?_⟩
  rw [← hz (G.symm x), G.apply_symm_apply, hp]
  simp only [Homeomorph.trans_apply, g.injective.eq_iff]

/-- Round discs about one point grow with the radius. -/
private theorem roundDisc_mono {c : ℝ × ℝ} {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    Canon.roundDisc c u ⊆ Canon.roundDisc c v :=
  fun _ hx => le_trans hx (pow_le_pow_left₀ hu huv 2)

set_option maxHeartbeats 1000000 in
-- the moved drawn links are compared with the given ones in the types of the maps
/-- **Every flat event is, up to isotopy, a sequence of planar events and Morse events with the
same map up to its sign.** -/
theorem hasMorseDecomposition {N : ℕ} {k : Type} [CommRing k] (hN : 2 ≤ N) :
    HasMorseDecomposition N k := by
  classical
  intro X Y E f hev
  obtain ⟨U, T, d, F, z₀, H, hF, hf, heq, hH, hHout, hH0, hH1, hrest, hin⟩ := hev
  rw [show f = sign E • F.homologyMap k from hf, smul_smul, sign_mul_self, one_smul]
  obtain ⟨m, hag, -⟩ := id hF
  obtain ⟨c, r₀, r₁, Θ, hr₀, hlt, hΘ, hKR, hcross, hvert, hstub, -, hconn⟩ :=
    exists_rounding_motion hag.1 hag.2.1 hag.2.2.1 hag.2.2.2.2.2.1
        (I := (∅ : Set (Fin X.numComponents)))
      (by simp) (X := X)
  obtain ⟨G, g, hG, hG', hg, hgΘ, hG0, hproj, hz⟩ := exists_spaceMotion hΘ
  have hg0 : ∀ x, g 0 x = x := fun x => by rw [hgΘ, hΘ.2.1]
  -- the moved drawings
  have hdX := draws_moved X.draws hΘ hg hgΘ hproj hz 1
  have hdY := draws_moved Y.draws hΘ hg hgΘ hproj hz 1
  let X' : DrawnLink := ⟨X.diagram, X.uncoloured, X.apart, X.numComponents, _, _, hdX⟩
  let Y' : DrawnLink := ⟨Y.diagram, Y.uncoloured, Y.apart, Y.numComponents, _, _, hdY⟩
  -- the three events
  set b : ℝ → ℝ := fun t => Real.smoothTransition (3 * t - 1)
  have hb : ContDiff ℝ ∞ b := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hb0 : ∀ t ≤ 1 / 3, b t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hb1 : ∀ t, 2 / 3 ≤ t → b t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  set E₁ := Knot.LinkCobordism.track _ (isIsotopyPath_moved X.link hG hG0 hb hb0 hb1)
  set E₃ := Knot.LinkCobordism.track _ (isIsotopyPath_moved Y.link hG hG0 hb hb0 hb1).back
  obtain ⟨S, σ, hσ, hmono, hσ0, hσ1, hiso, hS⟩ := exists_isotopicB_moved E hG hG' hG0 hb hb0 hb1
    (E₁ := E₁) (E₃ := E₃) (fun t x => mem_carrier_moved _ _ x) fun t x => mem_carrier_moved _ _ x
  obtain ⟨E₂, hE₂⟩ := E.exists_spaceMap (G 1) (L₀' := X'.link) (L₁' := Y'.link)
    (fun _ _ => rfl) (fun _ _ => rfl)
  have hE₂' : ∀ x t, (x, t) ∈ E₂.carrier ↔ ((G 1).symm x, t) ∈ E.carrier := fun x t => by
    rw [hE₂]
    exact ⟨fun ⟨p, hp, e⟩ => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (G 1 p.1, p.2) = (x, t) from e)
        rwa [Diffeomorph.symm_apply_apply],
      fun hp => ⟨_, hp, Prod.ext (Diffeomorph.apply_symm_apply _ _) rfl⟩⟩
  -- a radius whose rim the moved pictures cross transversally and at no crossing
  obtain ⟨s₀, s₁, hs₀, hs, hs₁, hclean⟩ := Canon.Link.exists_cleanRadii
    (MovieUnique.placed X').drawing.generic (MovieUnique.placed Y').drawing.generic c hr₀ hlt
  obtain ⟨r, hr⟩ := exists_between hs
  have hr0 : r₀ < r := hs₀.trans hr.1
  have hr1 : r < r₁ := hr.2.trans hs₁
  have hrpos : 0 < r := hr₀.trans_lt hr0
  have hgX : ∀ q, X'.chart q = Θ 1 (X.chart q) := fun q => hgΘ 1 _
  have hband : ∀ q, X'.chart q ∈ FoamCat.roundDisc c r → Θ 1 (X.chart q) ∈ Canon.roundDisc c r₁ :=
    fun q h => roundDisc_mono hrpos.le hr1.le (hgX q ▸ h)
  have hmov : IsMorseMovie N k X' Y' S (F.homologyMap k) :=
    isMorseMovie_of_rounded (X := X') (Y := Y') (E := E₂) (H := fun t => (H t).trans (g 1)) hN hF
      (fun x hx => congrArg (g 1) (heq hx)) ((g 1).continuous.comp hH)
      (fun t ht x hx => congrArg (g 1) (hHout t ht hx)) (fun x hx => congrArg (g 1) (hH0 hx))
      (fun x hx => congrArg (g 1) (hH1 hx))
      (fun t ht x hx => (hE₂' x t).trans
        ((mem_iff_of_moved hrest hin (G 1) (hproj 1) (hz 1) ht x).1 hx))
      (fun t ht x hx => (hE₂' x t).trans
        ((mem_iff_of_moved hrest hin (G 1) (hproj 1) (hz 1) ht x).2 hx))
      hσ hmono hσ0 hσ1 (fun t ht x => (hS t ht x).trans (hE₂' x (σ t)).symm) hrpos
      (fun _ ⟨q, hq, e⟩ => by
        rw [← e, hgX]
        exact lt_of_le_of_lt (hKR _ (mem_image_of_mem _ hq))
          (pow_lt_pow_left₀ hr0 hr₀ two_ne_zero))
      ⟨fun e he h => hvert e he (hband _ h), fun i p hp hpU h => hcross i p hp hpU (hband _ h)⟩
      (fun e ⟨q, hq, hqV⟩ => hstub e q hq (hband _ hqV))
      (fun e => by
        have h : X'.chart ⁻¹' FoamCat.roundDisc c r =
            {q | Θ 1 (X.chart q) ∈ Canon.roundDisc c r} :=
          Set.ext fun q => by rw [mem_preimage, hgX]; rfl
        rw [h]
        exact hconn r ⟨hr0, hr1⟩ e)
      (hclean r hr).1 (hclean r hr).2
  have hcs : ContDiff ℝ ∞ fun t : ℝ => b (1 - t) := hb.comp (contDiff_const.sub contDiff_id)
  have h₁ : IsPlanarEvent N k X X' E₁ LinearMap.id :=
    isPlanarEvent_moved N k X hΘ hG hg hgΘ hproj hz hb (hd₀ := X.draws) (hd₁ := hdX)
      (fun x => by rw [hb0 0 (by norm_num), hg0])
      (fun x => by rw [hb1 1 (by norm_num)]; rfl) E₁ fun t x => Iff.rfl
  have h₃ : IsPlanarEvent N k Y' Y E₃ LinearMap.id :=
    isPlanarEvent_moved N k Y hΘ hG hg hgΘ hproj hz hcs (hd₀ := hdY) (hd₁ := Y.draws)
      (fun x => by rw [hb1 (1 - 0) (by norm_num)]; rfl)
      (fun x => by rw [hb0 (1 - 1) (by norm_num), hg0]) E₃ fun t x => Iff.rfl
  have hrefl : ∀ {n m : ℕ} {K : Knot.Link 𝓘(ℝ, E3) E3 n} {L : Knot.Link 𝓘(ℝ, E3) E3 m}
      (R : Knot.LinkCobordism K L), R.IsotopicB R := fun R =>
    (Knot.LinkCobordism.SameFrames.refl R).isotopicB
  exact .comp (Y := Y') (.comp (Y := X') (.planar h₁ (hrefl _)) hmov (hrefl _))
    (.planar h₃ (hrefl _)) hiso

end FloerLinks.EventValues

end
