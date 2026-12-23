/-
Signs at the complex structure of glued representatives.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.CompactFraming
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.GaugeSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeGlue
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Nesting

/-!
# Gluing at the complex structure

For borders seen in windows, gluing commutes with reading in glued gauges, so a system of signs of
the normal forms multiplies under gluing at the complex structure, with the sign of reordering.

## Main results

* `FloerAnalysis.Orientation.changeBorder_gluedBorder`: glued borders in glued gauges.
* `FloerAnalysis.Orientation.exists_gaugeSign_glue`: signs at the complex structure multiply.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- **Glued borders in glued changes.** -/
theorem changeBorder_gluedBorder {G G' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hu : ∀ p ∈ strip, IsUnit (G' p)) (k : ℤ) {f f' : StripBorder d} {ρ ρ' T : ℝ}
    (hf : IsWindowed f ρ) (hf' : IsWindowed f' ρ') (hψ' : ∀ j, f'.ψ j ∈ stripTargets d)
    (hT : ρ ≤ T) (hT' : ρ' ≤ T) :
    changeBorder (glueField G (fun p => G' p * TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1) T)
        (fun p => Ring.inverse (glueField G
          (fun p => G' p * TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1) T p))
        (gluedBorder f f' T) =
      gluedBorder (changeBorder G (fun p => Ring.inverse (G p)) f)
        ((changeBorder G' (fun p => Ring.inverse (G' p)) f').transport
          (turnSection k) (turnSection (-k))) T := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  obtain ⟨m', n', ψ', Q', M'⟩ := f'
  obtain ⟨hv, he⟩ := hf
  obtain ⟨hv', he'⟩ := hf'
  replace hψ' : ∀ j, ψ' j ∈ stripTargets d := hψ'
  set K := glueField G (fun p => G' p * TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1) T
  simp only [changeBorder, gluedBorder_mk, Border.transport]
  refine congrArg₂ (fun a b => (⟨m + m', n + n', a, b, _⟩ : StripBorder d)) ?_ ?_
  · funext j
    induction j using Fin.addCases with
    | left j =>
      simp only [Fin.append_left]
      funext q
      show Ring.inverse (K q) (ψ j (q.1, q.2 - -T)) =
        Ring.inverse (G (q.1, q.2 - -T)) (ψ j (q.1, q.2 - -T))
      by_cases hq : q.2 ≤ 0
      · simp only [K, glueField, if_pos hq, sub_neg_eq_add]
      · have h0 : ψ j (q.1, q.2 - -T) = 0 := hv j _ (hT.trans ((le_abs_self _).trans' (by
          show T ≤ q.2 - -T
          linarith)))
        rw [h0, map_zero, map_zero]
    | right j =>
      simp only [Fin.append_right]
      funext q
      show Ring.inverse (K q) (ψ' j (q.1, q.2 - T)) =
        TR.endRotation (shiftEnd (-k) (0 : Fin d → ℝ)) q.1
          (Ring.inverse (G' (q.1, q.2 - T)) (ψ' j (q.1, q.2 - T)))
      by_cases hq : q.2 ≤ 0
      · have h0 : ψ' j (q.1, q.2 - T) = 0 := hv' j _ (hT'.trans ((neg_le_abs _).trans' (by
          show T ≤ -(q.2 - T)
          linarith)))
        rw [h0, map_zero, map_zero, map_zero]
      · by_cases hs : (q.1, q.2 - T) ∈ strip
        · simp only [K, glueField, if_neg hq]
          exact DFunLike.congr_fun (inverse_mul_turn (hu _ hs) k q.1) _
        · rw [(hψ' j).1 _ hs, map_zero, map_zero, map_zero]
  · funext u i
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      obtain ⟨x, ℓ, -, hx, hl⟩ := he i
      replace hl : ∀ w, Q w i = ℓ (w x) := congrFun hl
      rw [hl, hl]
      show ℓ (K (x.1, x.2 - T) (u (x.1, x.2 - T))) = ℓ (G x (u (x.1, x.2 - T)))
      have h := (le_abs_self x.2).trans_lt hx
      simp only [K, glueField, if_pos (show x.2 - T ≤ 0 by linarith), sub_add_cancel]
    | right i =>
      simp only [Fin.append_right]
      obtain ⟨x, ℓ, -, hx, hl⟩ := he' i
      replace hl : ∀ w, Q' w i = ℓ (w x) := congrFun hl
      rw [hl, hl]
      show ℓ (K (x.1, x.2 - -T) (u (x.1, x.2 - -T))) =
        ℓ (G' x (TR.endRotation (shiftEnd (- -k) (0 : Fin d → ℝ)) x.1 (u (x.1, x.2 - -T))))
      have h := (neg_le_abs x.2).trans_lt hx
      simp only [K, glueField, sub_neg_eq_add, if_neg (show ¬x.2 + T ≤ 0 by linarith),
        add_sub_cancel_right, neg_neg]
      rfl

/-- A changed border has as many unknowns and equations. -/
theorem changeBorder_level (G H : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f : StripBorder d) :
    (changeBorder G H f).m = f.m ∧ (changeBorder G H f).n = f.n := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  exact ⟨rfl, rfl⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X} {x y z : X}
  {φ : WhitneyClass Tα Tβ x y} {φ' : WhitneyClass Tα Tβ y z} {F : FramedTori (d := d) Tα Tβ}
  {r r' : StripRep d X}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- **At the complex structure the signs multiply under gluing.** -/
theorem exists_gaugeSign_glue (hI : IsTamedPath Tα Tβ (complexPath d X)) (hF : F.ExtendsLocally)
    (hsys : IsSignSystem sgn) {R : ℝ} (hr : r.IsOver φ) (hr' : r'.IsOver φ')
    (hst : r.IsStaticBeyond R) (hst' : r'.IsStaticBeyond R)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, |R|) = r'.frame (s, -|R|)) :
    ∃ (k k' : ℤ) (G G' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f f' : StripBorder d),
      IsGauge F r x y k G ∧ IsGauge F r' y z k' G' ∧
      f.IsFraming (r.operator (complexPath d X)) (stripSections d) (stripTargets d)
        (stripForms d) ∧
      f'.IsFraming (r'.operator (complexPath d X)) (stripSections d) (stripTargets d)
        (stripForms d) ∧
      ∃ T₀ : ℝ, ∀ T ≥ T₀, ∃ K, IsGauge F (r.glue r' T) x z (k + k') K ∧
        gaugeSign sgn F (r.glue r' T) x z (k + k') K (gluedBorder f f' T) =
          (-1) ^ (f.m * (f'.m + f'.n)) *
            (gaugeSign sgn F r x y k G f * gaugeSign sgn F r' y z k' G' f') := by
  obtain ⟨k, G, hG, hGs⟩ := exists_gauge hF hr
  obtain ⟨k', G', hG', hG's⟩ := exists_gauge hF hr'
  obtain ⟨R₁, hR₁⟩ := hGs R hst
  obtain ⟨R₂, hR₂⟩ := hG's R hst'
  set R' := max R₁ R₂
  have hG₁ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', 0 ≤ t * t' → R' ≤ |t| → R' ≤ |t'| →
      G (s, t) = G (s, t') := fun s hs t t' h ht ht' =>
    hR₁ s hs t t' h ((le_max_left _ _).trans ht) ((le_max_left _ _).trans ht')
  have hG₂ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', 0 ≤ t * t' → R' ≤ |t| → R' ≤ |t'| →
      G' (s, t) = G' (s, t') := fun s hs t t' h ht ht' =>
    hR₂ s hs t t' h ((le_max_right _ _).trans ht) ((le_max_right _ _).trans ht')
  obtain ⟨Ra, S, hSe, hS, hSs⟩ := hG.exists_static_potential hr hst hG₁
  obtain ⟨Rb, S', hS'e, hS', hS's⟩ := hG'.exists_static_potential hr' hst' hG₂
  obtain ⟨T₁, hT₁⟩ := IsGauge.exists_glue hr hr' hG hG' hst hst' hseam hG₁ hG₂
  obtain ⟨f, ρ, hf, hfw⟩ := exists_framing_windowed (hI.realises two_lt_four four_ne_top hF hr)
    (hI.isFredholm two_lt_four four_ne_top hF hr)
  obtain ⟨f', ρ', hf', hf'w⟩ := exists_framing_windowed (hI.realises two_lt_four four_ne_top hF hr')
    (hI.isFredholm two_lt_four four_ne_top hF hr')
  obtain ⟨ha, hb⟩ := isGeneric_ends (F := F) hr k
  obtain ⟨hb₀, hc⟩ := isGeneric_ends (F := F) hr' k'
  have hc' := hc.shiftEnd k
  set g := changeBorder G (fun p => Ring.inverse (G p)) f
  set g' := changeBorder G' (fun p => Ring.inverse (G' p)) f'
  have hg : IsModelFraming g S := by
    show g.IsFraming (modelOperator S) _ _ _
    rw [modelOperator_congr hSe]
    exact hG.isModelFraming hI hF hr hf
  have hg' : IsModelFraming g' S' := by
    show g'.IsFraming (modelOperator S') _ _ _
    rw [modelOperator_congr hS'e]
    exact hG'.isModelFraming hI hF hr' hf'
  set R'' := max Ra Rb
  obtain ⟨T₂, hT₂⟩ := hsys.glue _ _ _ ha hb hc' R'' S (turnPotential k S') g
    (g'.transport (turnSection k) (turnSection (-k))) hS (hSs.mono (le_max_left _ _))
    (hS'.turn k) ((hS's.mono (le_max_right _ _)).turn k) hg (hg'.turn hb₀ hc hS' k)
  refine ⟨k, k', G, G', f, f', hG, hG', hf, hf',
    max (max T₁ T₂) (max (max ρ ρ') (|R''| + 1)), fun T hT => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hT
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hT
  obtain ⟨hK, hKp⟩ := hT₁ T h1
  refine ⟨_, hK, ?_⟩
  have hsh : shiftEnd k (shiftEnd k' (F.angle z)) = shiftEnd (k + k') (F.angle z) :=
    shiftEnd_add k k' _
  obtain ⟨hframe, hval⟩ := hT₂ T h2
  have hpot : IsPotential (F.angle x) (shiftEnd k (shiftEnd k' (F.angle z)))
      (glueField S (turnPotential k S') T) :=
    hS.glue (hSs.mono (le_max_left _ _)) (hS'.turn k) ((hS's.mono (le_max_right _ _)).turn k)
      (show |R''| < T by linarith)
  have heq : EqOn (gaugePotential (r.glue r' T) (glueField G
      (fun p => G' p * TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1) T))
      (glueField S (turnPotential k S') T) strip := by
    intro p hp
    rw [hKp hp]
    simp only [glueField]
    split
    · exact (hSe (show (p.1, p.2 + T) ∈ strip from ⟨hp.1, mem_univ _⟩)).symm
    · simp only [turnPotential, hS'e (show (p.1, p.2 - T) ∈ strip from ⟨hp.1, mem_univ _⟩)]
  have hs := hsys.isModelSign _ _ ha hc'
  have e1 : sgn _ _ S g = gaugeSign sgn F r x y k G f :=
    (hsys.isModelSign _ _ ha hb).congr ha hb (hG.isPotential hr) hSe
      (hG.isModelFraming hI hF hr hf)
  have e2 : sgn _ _ S' g' = gaugeSign sgn F r' y z k' G' f' :=
    (hsys.isModelSign _ _ hb₀ hc).congr hb₀ hc (hG'.isPotential hr') hS'e
      (hG'.isModelFraming hI hF hr' hf')
  rw [gaugeSign, changeBorder_gluedBorder (fun p hp => hG'.isUnit hp) k hfw hf'w hf'.1 h3 h4,
    ← hsh, hs.congr ha hc' hpot heq hframe, hval, hsys.turn _ _ hb₀ hc S' g' k hS' hg', e1, e2,
    (changeBorder_level G _ f).1]
  congr 2

end FloerAnalysis.Orientation
