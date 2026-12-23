/-
The classes of the hat complex of a winding diagram.
-/
import Canon.Lemmas.FloerAnalysis.SURG.LabelClassParity
import Canon.Lemmas.FloerAnalysis.SURG.WindingGenerators

/-!
# The classes of a large surgery

The hat differential of a winding diagram with `a + b + 1` turns splits into that many classes of
odd size, and with bounds that do not depend on `a` and `b` the classes near the middle consist of
one generator over each generator of the knot's diagram.  This is the input of the count of
classes, and the equivalences are those onto which a triangle map is triangular.

## Main results

* `FloerAnalysis.Surgery.finite_generators`: finitely many crossings give finitely many generators.
* `FloerAnalysis.Surgery.exists_windingLift_init`: the lift with the value of the longitude's.
* `FloerAnalysis.Surgery.IsWindingData.exists_classes`: the classes.
-/

open scoped Manifold ContDiff Real
open Set Function Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.Surgery

open FloerAnalysis.Isotopy (IsBand)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- Finitely many crossings give finitely many generators. -/
theorem finite_generators [T2Space S] {A : Fin d → Set S} {c : Fin d → Circle → S}
    (hc : CurveFamily.IsCurveFamily c) (hfin : ∀ j, {u | ∃ i, c j u ∈ A i}.Finite) :
    Finite ↥(torus A ∩ torus (range ∘ c)) := by
  have : Finite {σ : Fin d → Circle // IsCrossingTuple A c σ} :=
    ((Set.Finite.pi hfin).subset fun σ (hσ : IsCrossingTuple A c σ) j _ =>
      ⟨hσ.choose j, hσ.choose_spec j⟩).to_subtype
  exact Finite.of_equiv _ (generatorEquiv hc A).symm

/-- The winding curve has a lift that starts as that of the longitude. -/
theorem exists_windingLift_init [RiemannSurface S] {G : ℝ × ℝ → S} {c : Circle → S}
    {s₀ δ ε : ℝ} (hc : IsBandRadius G c s₀) (hG : IsBand G) (a b : ℕ) (h : IsMiddle δ ε)
    (hδ : δ < 1) {f : C(S, Circle)} {H₀ : ℝ → ℝ} (hH₀ : IsCircleLift f c H₀) :
    ∃ H, IsCircleLift f (windingCurve G c δ ε a b) H ∧ H (-δ) = H₀ (-δ) := by
  obtain ⟨H, hH⟩ :=
    exists_isCircleLift f (hc.isSmoothEmbedding_windingCurve hG a b h hδ).contMDiff.continuous
  have he : windingCurve G c δ ε a b (Circle.exp (-δ)) = c (Circle.exp (-δ)) := by
    refine hc.windingCurve_eq hG a b h hδ fun θ hθ he => ?_
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
    have hπ := Real.pi_gt_three
    rw [abs_lt] at hθ
    have h1 : (m : ℝ) < 0 := by nlinarith [hθ.1]
    have h2 : (-1 : ℝ) < m := by nlinarith [hθ.2]
    have : m < 0 := by exact_mod_cast h1
    have : (-1 : ℤ) < m := by exact_mod_cast h2
    omega
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ((hH.2 (-δ)).trans ((congrArg f he).trans (hH₀.2 (-δ)).symm))
  refine ⟨fun θ => H θ - k * (2 * π), ⟨hH.1.sub continuous_const, fun θ => ?_⟩, by simp [hk]⟩
  rw [Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one, hH.2]

variable [RiemannSurface S] [Nonempty S] {G : ℝ × ℝ → S} {α β γ : Fin d → Circle → S}
  {L : Fin d → Set ℝ} {μ : Fin d} {s₀ : ℝ} {e : Fin d → Circle → Circle} {f : C(S, Circle)}
  {Hb H : Fin d → ℝ → ℝ}

/-- **The classes of a large surgery.**  There are numbers `C`, `B`, independent of the turns,
such that for the lift `Hw` of the map along a wound longitude that starts as that of the
longitude, the surgery label modulo `a + b + 1` is kept by the hat differential of the winding
diagram, its classes are all odd, and the class of `C - a - t` consists of the generators over
those of `(α, β)` when `B - t` is below `a` and `B + t` at most `b`. -/
theorem IsWindingData.exists_classes (hW : IsWindingData G α β γ L μ s₀ e f Hb H) {δ ε : ℝ}
    (h : IsMiddle δ ε) (hδ : δ < 1) (hα : CurveFamily.IsCurveFamily α)
    (hβ : CurveFamily.IsCurveFamily β)
    (hfinβ : ∀ j, {u | ∃ i, β j u ∈ range (α i)}.Finite)
    (hfinγ : ∀ j, {u | ∃ i, γ j u ∈ range (α i)}.Finite) {Φ : S → ℝ} {R m : Fin d → ℤ}
    (hΦ : IsCutPotential f α Φ) (hμx : CrossesCut α Φ R m (β μ))
    (hodd : Odd (Nat.card ↥(torus (range ∘ α) ∩ torus (range ∘ β)))) :
    ∃ C B : ℤ, ∀ a b : ℕ, B < a → B ≤ b →
      CurveFamily.IsCurveFamily (windingFamily G γ μ δ ε a b) →
      (∀ j, CrossesCut α Φ R m (windingFamily G γ μ δ ε a b j)) →
      (∀ j, {u | ∃ i, windingFamily G γ μ δ ε a b j u ∈ range (α i)}.Finite) →
      ∀ {Hw : ℝ → ℝ}, IsCircleLift f (windingCurve G (γ μ) δ ε a b) Hw → Hw (-δ) = H μ (-δ) →
      let lab := fun x : ↥(torus (range ∘ α) ∩ torus (range ∘ windingFamily G γ μ δ ε a b)) =>
        surgeryLabel (a + b + 1) (windingFamily G γ μ δ ε a b) (update H μ Hw) x.1
      (∀ {k : ℕ} (w : Fin k → S) (J : ℝ → ∀ x : SymmetricProductSpace S d,
          TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) x y,
        hatFloerDifferential SymmetricProductSpace.mk (range ∘ α)
            (range ∘ windingFamily G γ μ δ ε a b) w w J (Finsupp.single x 1) y ≠ 0 →
          lab y = lab x) ∧
        (∀ l, Odd (Nat.card {x // lab x ∈ ({l} : Set (ZMod (a + b + 1)))})) ∧
        ∀ t : ℤ, B - t < a → B + t ≤ b →
          ∃ E : ↥(torus (range ∘ α) ∩ torus (range ∘ β)) ≃
              {x // lab x ∈ ({((C - a - t : ℤ) : ZMod (a + b + 1))} : Set (ZMod (a + b + 1)))},
            ∀ x, torusParam (windingFamily G γ μ δ ε a b) (E x).1.1 =
              windingTuple e μ δ ε a b s₀ (torusParam β x.1)
                (a + baseTurns s₀ μ Hb (torusParam β x.1) + t).toNat := by
  classical
  obtain ⟨C, hC⟩ := hW.exists_label h hδ
  have hbound : ∀ {c : Fin d → Circle → S} (F : (Fin d → Circle) → ℤ),
      (∀ j, {u | ∃ i, c j u ∈ range (α i)}.Finite) →
      ∃ B, 0 ≤ B ∧ ∀ σ, IsCrossingTuple (range ∘ α) c σ → |F σ| ≤ B := fun {c} F hfin => by
    obtain ⟨B, hB⟩ := (((Set.Finite.pi hfin).subset
      fun σ (hσ : IsCrossingTuple (range ∘ α) c σ) j _ => ⟨hσ.choose j, hσ.choose_spec j⟩).image
        fun σ => |F σ|).bddAbove
    exact ⟨max B 0, le_max_right _ _,
      fun σ hσ => (hB (mem_image_of_mem _ hσ)).trans (le_max_left _ _)⟩
  obtain ⟨B₁, hB₁0, hB₁⟩ := hbound (baseTurns s₀ μ Hb) hfinβ
  obtain ⟨B₂, hB₂0, hB₂⟩ := hbound (longTurns H) hfinγ
  refine ⟨C, |C| + max B₁ B₂, fun a b ha hb hw hx hfin Hw hHw h0 => ?_⟩
  obtain ⟨hband, hout⟩ := hC a b hHw h0
  have hHmG : ∀ s, Circle.exp (Hb μ s) = f (G (s, 0)) := fun s => by
    rw [hW.isLift_meridian.2, hW.meridian]
  obtain ⟨-, hdeg⟩ := hW.isRadius.windingLift_outside hW.isBand h hδ hW.isLift_meridian.1 hHmG
    hW.degree_meridian (hW.isLift μ) hHw h0 (n := 0) (fun θ => by simp [hW.degree_zero μ θ])
  let n : Fin d → ℤ := fun j => if j = μ then 0 - (a + b + 1 : ℤ) else 0
  have hH : ∀ j, IsCircleLift f (windingFamily G γ μ δ ε a b j) (update H μ Hw j) := fun j => by
    rcases eq_or_ne j μ with rfl | hj
    · simpa [windingFamily] using hHw
    · simpa [windingFamily, hj] using hW.isLift j
  have hn : ∀ j θ, update H μ Hw j (θ + 2 * π) = update H μ Hw j θ + n j * (2 * π) := fun j θ => by
    rcases eq_or_ne j μ with rfl | hj
    · simpa [n] using hdeg θ
    · simpa [n, hj] using hW.degree_zero j θ
  have hN : ∀ j, (n j : ZMod (a + b + 1)) = 0 := fun j => by
    simp only [n]
    split_ifs
    · rw [zero_sub, Int.cast_neg, neg_eq_zero]
      exact_mod_cast ZMod.natCast_self (a + b + 1)
    · exact Int.cast_zero
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ α) ∩
      torus.model SymmetricProductSpace.mk (range ∘ windingFamily G γ μ δ ε a b)) :=
    finite_generators hw (A := range ∘ α) hfin
  have hclass : ∀ t : ℤ, |C| + max B₁ B₂ - t < a → |C| + max B₁ B₂ + t ≤ b →
      ∃ E : ↥(torus (range ∘ α) ∩ torus (range ∘ β)) ≃
        {y : ↥(torus (range ∘ α) ∩ torus (range ∘ windingFamily G γ μ δ ε a b)) //
          surgeryLabel (a + b + 1) (windingFamily G γ μ δ ε a b) (update H μ Hw) y =
            ((C - a - t : ℤ) : ZMod (a + b + 1))},
        ∀ x, torusParam (windingFamily G γ μ δ ε a b) (E x).1.1 =
          windingTuple e μ δ ε a b s₀ (torusParam β x.1)
            (a + baseTurns s₀ μ Hb (torusParam β x.1) + t).toNat := fun t h1 h2 =>
    hW.exists_classEquiv h hδ hβ hw hband hout
      (fun σ hσ => (hB₁ σ hσ).trans (le_max_left _ _))
      (fun τ hτ => (hB₂ τ hτ).trans (le_max_right _ _)) h1 h2
  refine ⟨fun w J x y hxy => ?_, fun l => ?_, fun t h1 h2 => hclass t h1 h2⟩
  · exact surgeryLabel_eq_of_differential_ne_zero hα hw hW.apply_one hH hn hN x y hxy
  · obtain ⟨E, -⟩ := hclass 0 (by simpa using ha) (by simpa using hb)
    have hμc : Continuous (β μ) := hβ.continuous μ
    exact odd_card_surgeryLabel hΦ hW.apply_one hW.disjoint hw hx hH hn hN hfin hμc hμx
      hW.isLift_meridian hW.degree_meridian (hfinβ μ)
      (r₀ := ((C - a - (0 : ℤ) : ℤ) : ZMod (a + b + 1))) (by rwa [← Nat.card_congr E]) l

end FloerAnalysis.Surgery
