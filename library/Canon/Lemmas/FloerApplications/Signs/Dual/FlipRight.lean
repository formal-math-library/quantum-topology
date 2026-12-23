/-
The sign of the half turn does not change when an end is turned.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.System
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockSignSystem
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The half turn and whole turns of an end

Between the ends `a` and `b`, a system of signs and the system read on the half turned strip differ
by a sign.  For a normalised system it does not change when `b` is turned through a whole turn: the
half turn of an insertion of one zero, turned once, is an insertion of one zero.  So the two systems
agree between ends that differ by whole turns.

## Main results

* `FarFloer.Signs.flip_shiftEnd_right`: the sign does not change when an end is turned.
* `FarFloer.Signs.flip_shiftEnd_self`: ends that differ by whole turns.
-/

open Set HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.StripTurn (turn)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {s : (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- The border of an insertion of one zero after the half turn and one turn. -/
theorem transport_flip_sphereSumBorder {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {p : Fin 1 → ℝ × ℝ} {v : Fin 1 → (Fin d → ℂ) →L[ℝ] ℂ} {g : StripBorder d}
    {Q : (ℝ × ℝ → Fin d → ℂ) → Fin g.n → ℝ} (hQ : IsLift M g Q) :
    ∃ Q', IsLift (flipInsertion M) (g.transport (flipOut d) (flipBack d)) Q' ∧
      ((StripRep.sphereSumBorder g M Q p v).transport (flipOut d) (flipBack d)).transport
          (turnSection 1) (turnSection (-1)) =
        StripRep.sphereSumBorder (g.transport (flipOut d) (flipBack d)) (flipInsertion M) Q'
          (fun k => turn (p k)) fun k => (v k).comp
            (FloerAnalysis.TR.endRotation (shiftEnd 1 (0 : Fin d → ℝ)) (turn (p k)).1) := by
  obtain ⟨m, n, ψ, Q₀, A⟩ := g
  refine ⟨fun u => Q (flipBack d (turnSection (-1) u)), ⟨fun i => ?_, fun ξ hξ => ?_⟩, ?_⟩
  · have h := (turnChange d 1).form_mem _ ((flipChange d).form_mem _ (hQ.mem i))
    rwa [(turnChange_maps (d := d) 1).2] at h
  · refine Eq.trans (congrArg Q (funext fun q => ?_)) (hQ.eq _ (flipBack_mem_stripSections hξ))
    have h := endRotation_one_neg_one (turn q).1 (M q (flipBack d ξ q))
    simp only [turnSection, flipBack, flipInsertion, StripTurn.turn_turn, LinearMap.coe_mk,
      AddHom.coe_mk, ContinuousLinearMap.comp_apply] at h ⊢
    exact h
  · refine congrArg₂ (fun a b => (⟨_, _, a, b, _⟩ : StripBorder d)) (funext fun j => ?_)
      (funext fun u => funext fun i => ?_)
    · induction j using Fin.addCases with
      | left j =>
        refine (congrArg (fun w => turnSection 1 (flipOut d w)) (Fin.append_left _ _ j)).trans
          (Eq.trans ?_ (Fin.append_left _ _ j).symm)
        exact flipInsertion_fieldMul M (ψ j)
      | right j => exact Fin.elim0 j
    · induction i using Fin.addCases with
      | left i => exact (Fin.append_left _ _ i).trans (Fin.append_left _ _ i).symm
      | right i =>
        refine (Fin.append_right _ _ i).trans (Eq.trans ?_ (Fin.append_right _ _ i).symm)
        simp [turnSection, flipBack]
        rfl

/-- Between two ends, a system of signs and the system read on the half turned strip differ by a
sign. -/
theorem exists_flip_eq_mul (hs : IsSignSystem s) {a b : Fin d → ℝ} (ha : IsGeneric a)
    (hb : IsGeneric b) : ∃ c : ℤ, ∀ S f, IsPotential a b S → IsModelFraming f S →
      s (-b) (-a) (flipField S) (f.transport (flipOut d) (flipBack d)) = c * s a b S f := by
  obtain ⟨c, -, hc⟩ := (hs.isModelSign a b ha hb).exists_eq_mul (stripModel d) ha hb
    (isModelSign_flip ha hb (hs.isModelSign _ _ (isGeneric_neg hb) (isGeneric_neg ha)))
  exact ⟨c, hc⟩

/-- **The sign of the half turn** does not change when an end is turned through a whole turn. -/
theorem flip_shiftEnd_right (hs : IsSignSystem s) (hins : IsNormalised s) {a b : Fin d → ℝ}
    (ha : IsGeneric a) (hb : IsGeneric b) {c : ℤ}
    (h : ∀ S f, IsPotential a b S → IsModelFraming f S →
      s (-b) (-a) (flipField S) (f.transport (flipOut d) (flipBack d)) = c * s a b S f) :
    ∀ S f, IsPotential a (shiftEnd 1 b) S → IsModelFraming f S →
      s (-shiftEnd 1 b) (-a) (flipField S) (f.transport (flipOut d) (flipBack d)) =
        c * s a (shiftEnd 1 b) S f := by
  rcases d.eq_zero_or_pos with rfl | hd
  · rwa [Subsingleton.elim (shiftEnd 1 b) b]
  have := NeZero.mk hd.ne'
  have hb' := hb.shiftEnd 1
  obtain ⟨η, hη⟩ := exists_flip_eq_mul hs ha hb'
  -- an insertion of one zero, and its half turn
  have hI := isInsertion_normal (d := d) a b (p := (1 / 2, 0)) (by norm_num)
  obtain ⟨g, Q, hg, hQ⟩ := hI.exists_framing_isLift ha hb
  obtain ⟨Q', hQ', e⟩ := transport_flip_sphereSumBorder (p := fun _ => (1 / 2, 0))
    (v := fun _ => ContinuousLinearMap.proj 0) hQ
  have hP := hI.potential'
  have hB := hI.isFraming_of_isLift ha hb hg hQ
  have hflip {a b : Fin d → ℝ} (ha : IsGeneric a) (hb : IsGeneric b) {S} (hS : IsPotential a b S)
      {f} (hf : IsModelFraming f S) :
      IsModelFraming (f.transport (flipOut d) (flipBack d)) (flipField S) :=
    (flipChange d).isFraming ⟨((stripModel d).realises a b S ha hb hS).isLinearMap,
      fun u hu => ((stripModel d).realises a b S ha hb hS).mapsTo ⟨u, hu⟩,
      fun u hu => modelOperator_flip hu⟩ hf
  have e1 := hins a b ha hb 1 _ _ _ _ _ hI g Q hg hQ
  have e2 := hins _ _ (isGeneric_neg hb) (isGeneric_neg ha) 1 _ _ _ _ _ (isInsertion_flip hI) _ Q'
    (hflip ha hb hI.potential hg) hQ'
  have e3 := hs.turn _ _ (isGeneric_neg hb') (isGeneric_neg ha) _ _ 1 (isPotential_flip hP)
    (hflip ha hb' hP hB)
  have e4 := hη _ _ hP hB
  have e5 : shiftEnd 1 (-shiftEnd 1 b) = -b := by
    funext i
    simp only [shiftEnd, Pi.neg_apply]
    split <;> push_cast <;> ring
  rw [e, e5] at e3
  rw [Nat.cast_one, one_mul] at e1 e2
  rw [← e3, e2, h _ _ hI.potential hg, e1] at e4
  obtain rfl : c = η := by
    rcases (hs.isModelSign a b ha hb).eq_one_or _ _ hI.potential hg with h | h <;> rw [h] at e4 <;>
      linarith
  exact hη

/-- **The half turn has the sign one** for ends that differ by whole turns. -/
theorem flip_shiftEnd_self (hs : IsSignSystem s) (hins : IsNormalised s) {a : Fin d → ℝ}
    (ha : IsGeneric a) (k : ℤ) {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {f : StripBorder d}
    (hS : IsPotential a (shiftEnd k a) S) (hf : IsModelFraming f S) :
      s (-shiftEnd k a) (-a) (flipField S) (f.transport (flipOut d) (flipBack d)) =
        s a (shiftEnd k a) S f := by
  suffices h : ∀ S f, IsPotential a (shiftEnd k a) S → IsModelFraming f S →
      s (-shiftEnd k a) (-a) (flipField S) (f.transport (flipOut d) (flipBack d)) =
        1 * s a (shiftEnd k a) S f from (h S f hS hf).trans (one_mul _)
  clear hS hf
  induction k using Int.induction_on with
  | zero =>
    obtain ⟨c, hc⟩ := exists_flip_eq_mul hs ha ha
    have h1 := hc _ _ (isPotential_diagI a) (isModelFraming_noBorder ha)
    rw [sign_noBorder_eq_one hs ha, mul_one,
      show (flipField fun _ => diagI a) = fun _ => diagI (-a) from
        funext fun _ => (diagI_neg a).symm,
      show (noBorder d).transport (flipOut d) (flipBack d) = noBorder d from eq_noBorder rfl rfl,
      sign_noBorder_eq_one hs (isGeneric_neg ha)] at h1
    rwa [shiftEnd_zero, h1]
  | succ i h =>
    have h1 := flip_shiftEnd_right hs hins ha (ha.shiftEnd i) h
    rwa [shiftEnd_add, add_comm] at h1
  | pred i h =>
    obtain ⟨c, hc⟩ := exists_flip_eq_mul hs ha (ha.shiftEnd (-i - 1))
    have h1 := flip_shiftEnd_right hs hins ha (ha.shiftEnd (-i - 1)) hc
    rw [shiftEnd_add, add_sub_cancel] at h1
    have hS := (isPotential_stdPotential a (shiftEnd (-i) a)).1
    obtain ⟨g, -, -, hg, -⟩ := exists_framing_avoiding ha (ha.shiftEnd (-i)) hS finite_empty
    have h2 := (h1 _ _ hS hg).symm.trans (h _ _ hS hg)
    obtain rfl : c = 1 := by
      rcases (hs.isModelSign _ _ ha (ha.shiftEnd (-i))).eq_one_or _ _ hS hg with h | h <;>
        rw [h] at h2 <;> linarith
    exact hc

end FarFloer.Signs
