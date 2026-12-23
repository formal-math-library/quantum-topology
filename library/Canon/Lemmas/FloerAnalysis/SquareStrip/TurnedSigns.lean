/-
Signs of operators on the strip under turns of the first coordinate.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.MiddleTurn
import Canon.Lemmas.FloerAnalysis.SquareStrip.SquareSigns
import Canon.Lemmas.FloerAnalysis.SquareStrip.StaticTurns

/-!
# Signs and turns

Coherent signs of the normal forms of Cauchy-Riemann operators on the strip are invariant under
turns of the first coordinate.  So are the signs of the operators between square integrable paths.

## Main results

* `FloerAnalysis.Orientation.isFramePath_turn`: a turn as a change of frame.
* `FloerAnalysis.Orientation.isFramePath_movedTurn`: turns which move to the middle of the strip.
* `FloerAnalysis.Orientation.IsSignSystem.framesTurnSigns`: **turns keep the signs.**
-/

open scoped BoundedContinuousFunction ContDiff
open Set Filter MeasureTheory HeegaardFloer SingularInstanton
open FurtherProofs.InstantonKnot
open FurtherProofs.PropertyP (comp_mem_approximable mem_approximable_comp)

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- A turn of the first coordinate as a constant path of changes of frame. -/
theorem isFramePath_turn (k : ℤ) :
    IsFramePath (fun _ p => TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1)
      (fun _ => TR.endRotation (shiftEnd k 0)) fun _ => TR.endRotation (shiftEnd k 0) where
  isSupContinuousC1 := isSupContinuousC1_const _
  contDiffOn _ _ := ((TR.contDiff_endRotation _).comp contDiff_fst).contDiffOn
  isUnit _ _ p _ := isUnit_endRotation _ p.1
  commute _ _ p _ := commute_endRotation _ p.1
  mem_realVectors _ _ p _ he v hv := by
    have h1 : TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1 = 1 :=
      ContinuousLinearMap.ext (endRotation_shiftEnd_edge k he)
    rw [h1, Ring.inverse_one]
    exact ⟨hv, hv⟩
  left _ _ := .of_fst (TR.contDiff_endRotation _).contDiffOn _
  right _ _ := .of_fst (TR.contDiff_endRotation _).contDiffOn _
  isUnit_end _ _ s _ := ⟨isUnit_endRotation _ s, isUnit_endRotation _ s⟩

theorem movedTurn_add (j k : ℤ) (σ s : ℝ) :
    (movedTurn (j + k) σ s : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =
      movedTurn k σ s * movedTurn j σ s := by
  ext v i
  simp only [movedTurn, mul_apply_eq_comp, TR.endRotation_apply, shiftEnd]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  split <;> push_cast [Pi.zero_apply] <;> ring

/-- The turns which are moved to the middle of the strip are static changes of frame. -/
theorem isFramePath_movedTurn (k : ℤ) :
    IsFramePath (d := d) (fun σ p => movedTurn k σ p.1) (movedTurn k) (movedTurn k) := by
  obtain ⟨Z, hZ, -⟩ := exists_turnPath (d := d) k
  have h1 := (isFramePath_turn (d := d) k).mul (hZ.limit_right.comp_parameter
    (f := fun σ => min (2 * σ) 1) (by fun_prop) fun _ hσ => ⟨le_min (by linarith [hσ.1])
      zero_le_one, min_le_right _ _⟩)
  have h2 (σ s : ℝ) : TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) s *
      TR.endRotation (shiftEnd k 0) (min (2 * σ) 1 * (middleStep s - s)) = movedTurn k σ s := by
    rw [endRotation_mul_turn]
    ext v i
    simp
  simpa only [h2] using h1

/-- A turn carries the normal form to the turned one. -/
theorem intertwines_turnPotential (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (k : ℤ) :
    Intertwines (turnPotential k S) S fun p =>
      TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1 where
  contDiffOn := ((TR.contDiff_endRotation _).comp contDiff_fst).contDiffOn
  commute p _ := commute_endRotation _ p.1
  eq p hp := by
    obtain ⟨h1, h2⟩ := fderivWithin_turn (d := d) k hp
    refine ContinuousLinearMap.ext fun v => ?_
    have h3 := turn_inv (-k) p.1 (S p (TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1 v))
    rw [neg_neg] at h3
    rw [dbarField, h1, h2, mul_zero, add_zero, add_comm]
    exact (congrArg (· + _) h3.symm).trans (map_add
      (TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1) _ (diagI (shiftEnd k 0) v)).symm

variable {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) →
    StripBorder d → ℤ}
  {β : {a : Fin d → ℝ // IsGeneric a} → IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
  {τ : {a : Fin d → ℝ // IsGeneric a} → {a : Fin d → ℝ // IsGeneric a} →
    BorderFunction (SquarePaths (IntervalFunctions d 0 1)) (SquarePaths (IntervalFunctions d 0 1))}

/-- Turns keep the signs of the normal forms between square integrable paths. -/
private theorem IsSignSystem.exists_turn (h : IsSignSystem sgn)
    (hβ : ∀ a, IsSliceTerm (fun _ => diagI a.1) (β a))
    (hτ : IsGreenLine (one_mul (1 : ℝ)) (timeGreen (intervalInverse 0 1)) β τ)
    (hread : ∀ (a b : {a : Fin d → ℝ // IsGeneric a}) (S) (f : StripBorder d) (B : ℝ →ᵇ _),
      IsPotential a.1 b.1 S → (∀ t, IsSliceTerm (fun s => S (s, t)) (B t)) → IsModelFraming f S →
        (squareRealisation d).HasReadSign (greenOperator (timeGreen (intervalInverse 0 1)) B)
          (τ a b) f (sgn a b S f)) (k : ℤ) :
    ∃ M Φ : SquarePaths (IntervalFunctions d 0 1) ≃L[ℝ] SquarePaths (IntervalFunctions d 0 1),
      (∀ f g : targetSubmodule d, (∀ p ∈ strip, (g : ℝ × ℝ → Fin d → ℂ) p =
        TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1 ((f : ℝ × ℝ → Fin d → ℂ) p)) →
          M (squareTarget d g) = squareTarget d f) ∧
      (∀ u v : sectionSubmodule d, (∀ p ∈ strip, (v : ℝ × ℝ → Fin d → ℂ) p =
        TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1 ((u : ℝ × ℝ → Fin d → ℂ) p)) →
          Φ (squareEmb d v) = squareEmb d u) ∧
      ∀ {a b a' b' : {a : Fin d → ℝ // IsGeneric a}}, a'.1 = shiftEnd k a.1 →
        b'.1 = shiftEnd k b.1 → ∀ {m n : ℕ} {S : SquarePaths (IntervalFunctions d 0 1) ×
          (Fin m → ℝ) →L[ℝ] SquarePaths (IntervalFunctions d 0 1) × (Fin n → ℝ)},
          corner S ∈ greenHull 1 (timeGreen (intervalInverse 0 1)) (β a) (β b) → S.IsInvertible →
            corner (carried Φ M S) ∈
              greenHull 1 (timeGreen (intervalInverse 0 1)) (β a') (β b') ∧
                τ a' b' (carried Φ M S) = τ a b S := by
  obtain ⟨M, Φ, -, -, hi, hM, hΦ, hK⟩ := (isFramePath_turn (d := d) k).exists_changes
  obtain ⟨⟨m, hm⟩, e, he⟩ := hi 0
  refine ⟨m, e.symm, fun f g hg => (DFunLike.congr_fun hm _).trans (hM 0 f g hg), fun u v hv => ?_,
    fun {a b a' b'} ha hb => ?_⟩
  · rw [e.symm_apply_eq]
    exact ((DFunLike.congr_fun he _).trans (hΦ 0 u v hv)).symm
  -- one potential, before and after the turn
  obtain ⟨S₀, hS₀, -⟩ := exists_static_potential a.1 b.1
  obtain ⟨C, hC⟩ := hS₀.exists_bound
  obtain ⟨B₀, hB₀⟩ := exists_isSliceTerm hS₀.contDiffOn.continuousOn hC
  have hS₁ := hS₀.turn k
  obtain ⟨C', hC'⟩ := hS₁.exists_bound
  obtain ⟨B₁, hB₁⟩ := exists_isSliceTerm hS₁.contDiffOn.continuousOn hC'
  rw [← ha, ← hb] at hS₁
  have h1 := hK 0 a.2 b.2 hS₀ (intertwines_turnPotential S₀ k) hB₀ hB₁
  rw [← hm, ← he] at h1
  have hclass := (isGreen_interval.isOperatorClass (one_mul 1) (hτ.isInvertible a)
    (hτ.isInvertible b)).hull
  have hK₀ := subset_hull _ (greenOperator_mem_greenOperators hS₀ hB₀ (hβ a) (hβ b))
  have hK₁ := greenOperator_mem_greenOperators hS₁ hB₁ (hβ a') (hβ b')
  have hsub (K) (hK : K ∈ greenHull 1 (timeGreen (intervalInverse 0 1)) (β a) (β b)) :
      m.toContinuousLinearMap ∘L K ∘L e.symm.symm.toContinuousLinearMap ∈
        greenHull 1 (timeGreen (intervalInverse 0 1)) (β a') (β b') := by
    refine ⟨_, hK₁, ?_⟩
    rw [h1]
    convert comp_mem_approximable m.toContinuousLinearMap (mem_approximable_comp
      (hclass.sub_mem hK₀ hK) e.toContinuousLinearMap) using 1
    ext
    simp
  -- a border and its turned border
  obtain ⟨f, hf⟩ := (realisation d).exists_framing ((stripModel d).realises _ _ S₀ a.2 b.2 hS₀)
    ((stripModel d).isFredholm _ _ S₀ a.2 b.2 hS₀)
  obtain ⟨T, hT, hs⟩ := hread a b S₀ f B₀ hS₀ hB₀ hf
  have hD := realises_greenOperator a'.2 b'.2 hS₁ hB₁
  have hlin : ∀ q ∈ stripForms d, IsLinearMap ℝ fun u : sectionSubmodule d => q u := fun q hq =>
    (areControlled_stripForms d q hq).1
  obtain ⟨h5, h6⟩ := turnChange_maps (d := d) k
  have hQ (i) : (fun u => (f.transport (turnSection k) (turnSection (-k))).Q u i) ∈ stripForms d :=
    h6 ▸ (turnChange d k).form_mem _ (hf.2.1 i)
  have h2 : (squareRealisation d).Reads (greenOperator (timeGreen (intervalInverse 0 1)) B₁)
      (f.transport (turnSection k) (turnSection (-k))) (carried e.symm m T) := by
    have h7 (j) : turnSection k (f.ψ j) ∈ stripTargets d :=
      h5 ▸ (turnChange d k).bijOn_out.mapsTo (hf.1 j)
    refine ⟨⟨h7, fun x p => ?_⟩, isInvertible_carried hT.isInvertible, ?_⟩
    · refine (congrArg m (hT.fst_eq (e x) p)).trans ?_
      rw [map_add, map_sum, h1]
      refine congrArg (m _ + ·) (Finset.sum_congr rfl fun j _ => (map_smul m _ _).trans ?_)
      refine congrArg (p j • ·) ((DFunLike.congr_fun hm _).trans (hM 0 ⟨_, h7 j⟩ _ fun q _ => ?_))
      have h8 := turn_inv (-k) q.1 (f.ψ j q)
      rw [neg_neg] at h8
      exact h8.symm
    · obtain ⟨A, hA, hAQ⟩ := hT.exists_lastMap
      refine ⟨A, hA, fun u p y hu => ?_⟩
      have h8 : turnSection (-k) (u : ℝ × ℝ → Fin d → ℂ) ∈ stripSections d :=
        h6 ▸ (turnChange d k).bijOn_back.mapsTo u.2
      have h9 : e (squareEmb d u) = squareEmb d ⟨_, h8⟩ :=
        (DFunLike.congr_fun he _).trans (hΦ 0 u ⟨_, h8⟩ fun q _ => by
          change TR.endRotation (shiftEnd (- -k) (0 : Fin d → ℝ)) q.1 _ = _
          rw [neg_neg])
      have h10 : (m (T (e (squareEmb d u), p)).1, (T (e (squareEmb d u), p)).2) = (0, y) := hu
      rw [h9] at h10
      have h11 : (T (squareEmb d ⟨_, h8⟩, p)).2 = y := congrArg Prod.snd h10
      exact hAQ ⟨_, h8⟩ p y (Prod.ext ((map_eq_zero_iff m m.injective).1 (congrArg Prod.fst h10))
        h11)
  have h3 := h.turn a.1 b.1 a.2 b.2 S₀ f k hS₀ hf
  rw [← ha, ← hb] at h3
  have h4 : τ a' b' (carried e.symm m T) = τ a b T := by
    rw [hs, ← h3]
    exact Realisation.HasReadSign.eq ⟨_, h2, rfl⟩ (hread a' b' _ _ B₁ hS₁ hB₁
      (h2.isFraming hD hlin hQ)) hD (hτ.isSignedLine.orients a' b') (subset_hull _ hK₁) hlin hQ
  intro m' n' S hS iS
  refine ⟨by rw [corner_carried]; exact hsub _ hS, ?_⟩
  exact (hτ.isSignedLine.orients a b).carried_eq (hτ.isSignedLine.orients a' b') hclass hsub
    (hT.corner_eq ▸ hK₀) hT.isInvertible h4 hS iS

/-- **Turns keep the signs** of the normal forms. -/
theorem IsSignSystem.framesTurnSigns (h : IsSignSystem sgn)
    (hβ : ∀ a, IsSliceTerm (fun _ => diagI a.1) (β a))
    (hτ : IsGreenLine (one_mul (1 : ℝ)) (timeGreen (intervalInverse 0 1)) β τ)
    (hread : ∀ (a b : {a : Fin d → ℝ // IsGeneric a}) (S) (f : StripBorder d) (B : ℝ →ᵇ _),
      IsPotential a.1 b.1 S → (∀ t, IsSliceTerm (fun s => S (s, t)) (B t)) → IsModelFraming f S →
        (squareRealisation d).HasReadSign (greenOperator (timeGreen (intervalInverse 0 1)) B)
          (τ a b) f (sgn a b S f)) {k : ℤ} {a b a' b' : {a : Fin d → ℝ // IsGeneric a}}
    (ha : a.1 = shiftEnd k a'.1) (hb : b.1 = shiftEnd k b'.1) :
    FramesTurnSigns (TR.endRotation (shiftEnd k 0)) β τ a b a' b' := by
  intro g c hg
  have hE {a a' : {a : Fin d → ℝ // IsGeneric a}} (ha : a.1 = shiftEnd k a'.1) :
      g ∘L β a = c + β a' ∘L g :=
    hg.comp_eq (fun s _ => commute_endRotation _ s) (hβ a') (hβ a) fun s hs => by
      rw [derivWithin_endRotation _ hs, ha]
      ext v i
      simp only [mul_apply_eq_comp, add_apply, diagI, CR.diagTerm_apply, TR.endRotation_apply,
        shiftEnd, Pi.add_apply, Pi.zero_apply]
      split <;> push_cast <;> ring
  refine ⟨hE ha, hE hb, fun p q T hT iT => ?_⟩
  have hk (a a' : Fin d → ℝ) (ha : a = shiftEnd k a') : a' = shiftEnd (-k) a := by
    rw [ha]
    funext i
    simp only [shiftEnd]
    split <;> push_cast <;> ring
  obtain ⟨M, Φ, hM, hΦ, h1⟩ := h.exists_turn hβ hτ hread (-k)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hW := isFramePath_turn (d := d) k
  have hturn : IsTurn (timeGreen (intervalInverse 0 1)) (.const ℝ g) (.const ℝ c) :=
    hg.isTurn (l := fun _ => TR.endRotation (shiftEnd k 0)) hW h0
  rw [← (h1 (hk _ _ ha) (hk _ _ hb) hT iT).2]
  have h2 : M.toContinuousLinearMap = g.compLpL 2 volume := by
    refine ContinuousLinearMap.coeFn_injective ((squareRealisation d).denseRange_tgt.equalizer
      M.continuous (g.compLpL 2 volume).continuous (funext fun f => ?_))
    refine (hM (targetMul (hW.hasBoundedDeriv h0) f) f fun p _ => (turn_inv k p.1 _).symm).trans ?_
    refine (hg.isFrameMul.compLpL_stripPath fun p hp => ?_).symm
    exact (DFunLike.congr_fun (hW.commute 0 h0 p hp).neg_right ((f : ℝ × ℝ → Fin d → ℂ) p)).symm
  have h3 : Φ.toContinuousLinearMap =
      turnUnknowns (timeGreen (intervalInverse 0 1)) (.const ℝ g) (.const ℝ c) := by
    refine ext_squareEmb fun v => ?_
    obtain ⟨u, hu⟩ := hW.exists_section h0 v
    refine (hΦ u v fun p hp => ?_).trans (injective_timeGreen
      (isSymmetric_intervalInverse zero_lt_one subset_rfl) (injective_intervalInverse zero_lt_one)
        ?_).symm
    · rw [hu p hp]
      exact (turn_inv k p.1 _).symm
    · rw [hturn.apply_turnUnknowns, timeGreen_squareEmb, timeGreen_squareEmb, fibreMul_const]
      exact hg.isFrameMul.compLpL_stripPath hu
  rw [turnedOperator, ← h2, ← h3, ContinuousLinearMap.inverse_equiv, carried]

end FloerAnalysis.Orientation
