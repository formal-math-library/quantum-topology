/-
The classes of the winding diagrams of a frame with the turns of their generators.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingRank
import Canon.Lemmas.FloerAnalysis.SURG.WindingLevels

/-!
# The generators of the middle classes of a frame

For lifts of the map of a frame that agree in the bands, the surgery label has odd classes and
the class of `C - a - t` of a winding diagram with many
turns consists, in the middle, of the generators with `k = a + baseTurns σ + t ≤ a + b` full
turns over the crossing tuples `σ` of the knot's diagram: the form in which the selected
triangles take their first corner.

## Main results

* `FloerAnalysis.Surgery.surgeryLabel_add_turns`: changing lifts by whole turns shifts the label.
* `FloerAnalysis.Surgery.WindingFrame.exists_middle_classes`: the classes of that label.
-/

open Set Function Module HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Surgery

/-- Lifts that differ by whole turns give labels that differ by the sum of the turns. -/
theorem surgeryLabel_add_turns {S : Type*} [TopologicalSpace S] {d N : ℕ} {c : Fin d → Circle → S}
    {H H' : Fin d → ℝ → ℝ} {k : Fin d → ℤ} (h : ∀ j θ, H' j θ = H j θ + k j * (2 * π))
    (x : SymmetricProductSpace S d) :
    surgeryLabel N c H' x = surgeryLabel N c H x + ∑ j, (k j : ZMod N) := by
  rw [surgeryLabel, surgeryLabel, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [turnLabel, turnLabel, h, add_div, mul_div_assoc, div_self (by positivity), mul_one,
    round_add_intCast, Int.cast_add]

namespace WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) {Hb H : Fin d → ℝ → ℝ} {M : Fin d → ℝ × ℝ → ℝ}

/-- **The middle classes.**  If the knot's diagram has an odd number of generators, the surgery
label of the lifts `Hw` that agree with `M` in the bands is kept by the hat differential of every
winding diagram with many turns and has odd classes, and a generator of the class of `C - a - t`
in the middle is a winding tuple over the generator of the knot's diagram below it, with
`t + a + baseTurns` full turns. -/
theorem exists_middle_classes (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily
    (F.level F.μ) F.μ F.s₀ (fun _ => id) F.map Hb H) (hM : F.IsBandLifts Hb M)
    (hodd : Odd (Nat.card ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)))) :
    ∃ C B : ℤ, ∀ a b : ℕ, B < a → B ≤ b → ∀ Hw : Fin d → ℝ → ℝ, F.IsWindingLifts a b M Hw →
      let lab := fun x : ((F.tripleW a b).pair 0 1 (by decide)).Generator =>
        surgeryLabel (a + b + 1) (F.winding a b) Hw x.1
      (∀ (J : ℝ → ∀ x : SymmetricProductSpace S d,
          TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) x y,
        ((F.tripleW a b).pair 0 1 (by decide)).hatDifferential J (Finsupp.single x 1) y ≠ 0 →
          lab y = lab x) ∧
        (∀ l, Odd (Nat.card {x // lab x ∈ ({l} : Set (ZMod (a + b + 1)))})) ∧
        ∀ t : ℤ, B - t < a → B + t ≤ b →
          ∃ E : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) ≃
              {x // lab x ∈ ({((C - a - t : ℤ) : ZMod (a + b + 1))} : Set (ZMod (a + b + 1)))},
            ∀ v, ∃ (σ : Fin d → Circle) (k : ℕ), IsCrossingTuple (range ∘ F.lower) F.core σ ∧
              v.1 = SymmetricProductSpace.mk (fun j => F.core j (σ j)) ∧ k ≤ a + b ∧
              t = (k : ℤ) - a - baseTurns F.s₀ F.μ Hb σ ∧
              (E v).1.1 = SymmetricProductSpace.mk fun j => F.winding a b j
                (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j) := by
  obtain ⟨Φ, R, m, hΦ, hμ, hw⟩ := F.exists_cutPotential
  obtain ⟨C, B, h⟩ := hW.exists_classes isMiddle (by norm_num) F.isCurveFamily_lower
    F.isCurveFamily_core F.finite_core_lower F.finite_longFamily_lower hΦ hμ hodd
  obtain ⟨B', hB'⟩ := (((Set.Finite.pi F.finite_core_lower).subset
    fun σ (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) j _ =>
      ⟨hσ.choose j, hσ.choose_spec j⟩).image fun σ => |baseTurns F.s₀ F.μ Hb σ|).bddAbove
  -- the lifts differ from those of the count of classes by turns that are the same for all turns
  have hturns : ∀ j, ∃ k : ℤ,
      (j = F.μ → M j (F.s₀, -(1 / 2)) = H j (-(1 / 2)) + k * (2 * π)) ∧
      (j ≠ F.μ → ∀ s, M j (s, translateHeight s) = H j s + k * (2 * π)) := by
    intro j
    rcases eq_or_ne j F.μ with rfl | hj
    · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (show Circle.exp (M F.μ (F.s₀, -(1 / 2))) =
          Circle.exp (H F.μ (-(1 / 2))) by
        rw [hM.exp_eq, (hW.isLift F.μ).2, longFamily, update_self,
          F.isRadius.apply_exp _ (by norm_num : |(-(1 / 2) : ℝ)| < 1)])
      exact ⟨k, fun _ => hk, fun h => absurd rfl h⟩
    · have hl : IsCircleLift F.map (F.longFamily j) fun s => M j (s, translateHeight s) :=
        ⟨(hM.continuous j).comp (continuous_id.prodMk translateHeight_spec.1.continuous),
          fun s => by
            rw [hM.exp_eq, longFamily, update_of_ne hj, graphCircle,
              Manifold.circleDescent_exp ((F.isBand j).periodic_graph translateHeight_spec.2.1)]⟩
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ((hl.2 0).trans ((hW.isLift j).2 0).symm)
      refine ⟨k, fun h => absurd h hj, fun _ s => ?_⟩
      have := hl.sub_eq_sub (hW.isLift j) 0 s
      linarith
  choose k hkμ hk using hturns
  refine ⟨C + ∑ j, k j, max B B', fun a b ha hb Hw hHw => ?_⟩
  have hμ' : IsCircleLift F.map (windingCurve (F.band F.μ) (F.longFamily F.μ) (1 / 2) (1 / 4) a b)
      fun θ => Hw F.μ θ - k F.μ * (2 * π) :=
    ⟨(hHw.isLift F.μ).1.sub continuous_const, fun θ => by
      rw [Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one, (hHw.isLift F.μ).2, winding,
        windingFamily, update_self]⟩
  have h0 : Hw F.μ (-(1 / 2)) - k F.μ * (2 * π) = H F.μ (-(1 / 2)) := by
    rw [hHw.apply_band _ (by norm_num), windingShift, isMiddle.windingTurns_of_le _ _ le_rfl,
      mul_zero, neg_zero, add_zero, hkμ _ rfl]
    ring
  have hsum : ∀ x, surgeryLabel (a + b + 1) (F.winding a b) Hw x =
      surgeryLabel (a + b + 1) (F.winding a b)
        (update H F.μ fun θ => Hw F.μ θ - k F.μ * (2 * π)) x + ∑ j, (k j : ZMod (a + b + 1)) :=
    surgeryLabel_add_turns fun j θ => by
      rcases eq_or_ne j F.μ with rfl | hj
      · rw [update_self]; ring
      · rw [update_of_ne hj, hHw.apply_translate j hj, hk j hj]
  obtain ⟨hlab, hpar, hE⟩ := h a b (by omega) (by omega) (F.isCurveFamily_winding a b)
    (hw a b) (F.finite_winding_lower a b) hμ' h0
  refine ⟨fun J x y hxy => (hsum y.1).trans ((congrArg (· + _)
    (hlab (fun _ : Fin 1 => F.wPoint) J x y hxy)).trans (hsum x.1).symm), fun l => ?_,
    fun t h1 h2 => ?_⟩
  · let e : {x : ((F.tripleW a b).pair 0 1 (by decide)).Generator //
        surgeryLabel (a + b + 1) (F.winding a b) Hw x.1 ∈ ({l} : Set (ZMod (a + b + 1)))} ≃
        {x : ((F.tripleW a b).pair 0 1 (by decide)).Generator //
          surgeryLabel (a + b + 1) (F.winding a b)
            (update H F.μ fun θ => Hw F.μ θ - k F.μ * (2 * π)) x.1 ∈
          ({l - ∑ j, (k j : ZMod (a + b + 1))} : Set (ZMod (a + b + 1)))} :=
      Equiv.subtypeEquivRight fun x => by
        simp only [mem_singleton_iff, eq_sub_iff_add_eq]
        exact (Eq.congr_left (hsum x.1))
    exact (Nat.card_congr e).symm ▸ hpar (l - ∑ j, (k j : ZMod (a + b + 1)))
  obtain ⟨E, hEs⟩ := hE t (by omega) (by omega)
  have hiff : ∀ x : ((F.tripleW a b).pair 0 1 (by decide)).Generator,
      surgeryLabel (a + b + 1) (F.winding a b)
          (update H F.μ fun θ => Hw F.μ θ - k F.μ * (2 * π)) x.1 ∈
          ({((C - a - t : ℤ) : ZMod (a + b + 1))} : Set (ZMod (a + b + 1))) ↔
        surgeryLabel (a + b + 1) (F.winding a b) Hw x.1 ∈
          ({((C + ∑ j, k j - a - t : ℤ) : ZMod (a + b + 1))} : Set (ZMod (a + b + 1))) := fun x => by
    simp only [mem_singleton_iff]
    refine Iff.trans ?_ (Eq.congr_left (hsum x.1)).symm
    push_cast
    exact ⟨fun h => (congrArg (· + _) h).trans (by ring),
      fun h => add_right_cancel (h.trans (by ring))⟩
  refine ⟨E.trans (Equiv.subtypeEquivRight hiff), fun v => ?_⟩
  have hσ : IsCrossingTuple (range ∘ F.lower) F.core (torusParam F.core v.1) :=
    (generatorEquiv F.isCurveFamily_core _ v).2
  have hbound := abs_le.1 (hB' (mem_image_of_mem _ hσ))
  refine ⟨_, ((a : ℤ) + baseTurns F.s₀ F.μ Hb (torusParam F.core v.1) + t).toNat, hσ,
    (mk_torusParam v.2.2).symm, by omega, by omega, ?_⟩
  rw [← hEs v]
  exact (mk_torusParam (E v).1.2.2).symm

end WindingFrame

end FloerAnalysis.Surgery

end
