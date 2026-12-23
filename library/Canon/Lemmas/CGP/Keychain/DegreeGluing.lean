/-
The gluings of the degree shifts of the bent cylinder.
-/
import Canon.Lemmas.CGP.DegreeShiftDifference
import Canon.Lemmas.CGP.DiffeomorphicEquivalence
import Canon.Lemmas.CGP.Keychain.Deformation
import Canon.Lemmas.CGP.Keychain.Gluing
import Canon.Lemmas.CGP.Keychain.GraphImage
import Canon.Lemmas.CGP.Keychain.Instance

/-!
# The gluings of the degree shifts of a bent cylinder

The bent cylinder from the empty surface to the mirror of `Ŝ_{-m}` and `Ŝ_{-m}`, shifted by the
class with the values `x` and `y` on the two spheres, glues with the bent cylinder back to the
keychain of the class `x - y`.  When `x - y` is not an integer its value is
`η λ r³ q^{-2 r m (x - y)}`.  Diffeomorphic shifts have the same `x - y` modulo `2`, so one linear
form on `V` takes all these values.  Nothing here uses the maps of the degree action on `V`.

## Main results

* `CGP.Keychain.exists_isGluing_isValue`: the values of the gluings.
* `CGP.Keychain.exists_linearMap_of_degreeShift`: the linear form.
-/

open RibbonGraphB Set CategoryTheory MonoidalCategory
open QuantumGroup QuantumGroup.UnrolledSl2

noncomputable section

namespace CGP.Keychain

variable {r : ℕ} [NeZero r]

/-- The class with the values `x` on the mirror sphere and `y` on `Ŝ_k`. -/
abbrev twoValues (hr : Odd r) (k : ℤ) (x y : ℂ) :
    Fin (surface hr k).numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
  Fin.addCases (fun _ => (x : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) fun _ => y

/-- Classes modulo `2` with the same difference give the same power `q ^ (2 r k z)`. -/
theorem qPow_eq_of_mk_eq (k : ℤ) {z z' : ℂ}
    (h : (z : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = z') :
    qPow r (2 * r * k * z) = qPow r (2 * r * k * z') := by
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
  rw [zsmul_eq_mul] at hn
  have e : 2 * (r : ℂ) * k * z' = 2 * r * k * z + ((2 * k * n : ℤ) : ℂ) * (2 * r) := by
    push_cast
    linear_combination (-2 * (r : ℂ) * k) * hn
  rw [e, mul_comm ((2 * k * n : ℤ) : ℂ)]
  exact (qPow_add_two_mul_cast_mul_intCast (NeZero.ne r) _ _).symm

/-- The two base points of the outgoing end of the bent cylinder are joined off its graph. -/
theorem exists_path_inCobordism (hr : Odd r) {k : ℤ} (hk : k ≠ 0) :
    ∃ (a b : ↥((inCobordism hr hk).graph.support)ᶜ) (_ : Path a b),
      (inCobordism hr hk).toBordismB.outEnd
          ((surface hr k).base (Fin.castAdd (sphere r k).numComponentsB ⟨0, Nat.one_pos⟩)) = a.1 ∧
        (inCobordism hr hk).toBordismB.outEnd
          ((surface hr k).base
            (Fin.natAdd (mirrorSphere hr k).numComponentsB ⟨0, Nat.one_pos⟩)) = b.1 := by
  let F := BordismB.ClosedOrientedManifold.sphere 2
  have hout : ∀ t : ℝ, cylinderPoint F t bottomPole ∉ (inCobordism hr hk).graph.support := by
    intro t h
    have h1 := (mem_support_inCobordism hr hk _).1 h
    rw [cylinderProj_cylinderPoint] at h1
    exact (sphere r k).base_notMem (⟨0, Nat.one_pos⟩ : Fin 1) h1
  have hmir : mirror bottomPole = bottomPole := by
    exact Subtype.ext (axisReflection_single_of_ne (by decide) (-1))
  have hc : Continuous fun t : unitInterval =>
      (⟨cylinderPoint F t bottomPole, hout t⟩ : ↥((inCobordism hr hk).graph.support)ᶜ) :=
    (((BordismB.cylinderDiffeomorph F).symm.continuous.comp
      ((continuous_projIcc.comp continuous_subtype_val).prodMk continuous_const))).subtype_mk _
  refine ⟨_, _, ⟨⟨_, hc⟩, rfl, rfl⟩, ?_, ?_⟩
  · have e : (surface hr k).base (Fin.castAdd _ ⟨0, Nat.one_pos⟩) = Sum.inl bottomPole :=
      DecoratedSurface.sumBase_castAdd (mirrorSphere hr k) (sphere r k) ⟨0, Nat.one_pos⟩
    rw [e]
    show (BordismB.cylinder F).inEnd (mirror bottomPole) = cylinderPoint F 0 bottomPole
    rw [hmir, cylinder_inEnd_eq]
  · have e : (surface hr k).base (Fin.natAdd _ ⟨0, Nat.one_pos⟩) = Sum.inr bottomPole :=
      DecoratedSurface.sumBase_natAdd (mirrorSphere hr k) (sphere r k) ⟨0, Nat.one_pos⟩
    rw [e]
    exact cylinder_outEnd_eq F bottomPole

/-- Diffeomorphic shifts of the bent cylinder have the same difference of values. -/
theorem sub_eq_sub_of_isDiffeomorphic (hr : Odd r) {k : ℤ} (hk : k ≠ 0) {x y x' y' : ℂ}
    (h : ((inCobordism hr hk).degreeShift (twoValues hr k x y)).IsDiffeomorphic
      ((inCobordism hr hk).degreeShift (twoValues hr k x' y'))) :
    ((x - y : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = ((x' - y' : ℂ) : ℂ ⧸ _) := by
  obtain ⟨a, b, γ, ha, hb⟩ := exists_path_inCobordism hr hk
  have e := DecoratedCobordism.sub_eq_sub_of_isDiffeomorphic_degreeShift
    (M := inCobordism hr hk) (φ := twoValues hr k x y) (φ' := twoValues hr k x' y')
    (i := Fin.natAdd (mirrorSphere hr k).numComponentsB ⟨0, Nat.one_pos⟩)
    (j := Fin.castAdd (sphere r k).numComponentsB ⟨0, Nat.one_pos⟩) rfl γ.symm hb ha h
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub]
  unfold twoValues at e
  rw [Fin.addCases_left, Fin.addCases_left, Fin.addCases_right, Fin.addCases_right] at e
  exact e

/-- The gluing of a shifted bent cylinder with the bent cylinder back has the value
`η λ r³ q ^ (-2 r m (x - y))`, when `x - y` is not an integer. -/
theorem exists_isGluing_isValue (hr : Odd r) (hr2 : 2 ≤ r) {m : ℤ} (hm : m ≠ 0) {x y : ℂ}
    (hxy : ∀ n : ℤ, x - y ≠ n) :
    ∃ X : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r),
      ((inCobordism hr (neg_ne_zero.2 hm)).degreeShift (twoValues hr (-m) x y)).IsGluing
          (outCobordism hr (neg_ne_zero.2 hm)) X ∧
        X.IsValue (eta r * lambda r * (r : ℂ) ^ 3 * qPow r (2 * r * (-m : ℤ) * (x - y))) := by
  obtain ⟨β, hβ⟩ := BordismB.exists_isCylinderReparam
  obtain ⟨δ₀, hδ₀, hlinks⟩ := RibbonDiagramB.HopfRing.exists_isPresentedBy_threeLinks
    (C := WeightModuleB r) (θ := loopAngle)
    (fun a b h => by fin_cases a <;> fin_cases b <;> simp [loopAngle] at h ⊢ <;> norm_num)
    (fun j k => by fin_cases j <;> fin_cases k <;> simp [loopAngle] <;> norm_num)
  have hδ : 0 < min δ₀ (1 / 8) := lt_min hδ₀ (by norm_num)
  have hδ' : min δ₀ (1 / 8) < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  have hv := isKirbyColouredValue_loops hr2 hr hxy (-m) (typicalModule r 0) hδ hδ'
    (μ := fun _ => 1) (fun _ => one_ne_zero) fun b _ => by
      obtain ⟨h, hp⟩ := hlinks (min δ₀ (1 / 8)) ⟨hδ, min_le_left _ _⟩ (typicalModule r b)
        ![sigmaModule r (-m), typicalModule r 0, typicalModule r 0]
      exact ⟨_, RibbonDiagramB.IsotopicB.refl _, hp⟩
  refine ⟨loopsKeychain hr (-m) (x - y) 0,
    isGluing_keychain hr (neg_ne_zero.2 hm) hβ _ isSurgeryMap_surgeryMap loops.isLoopSystem
      (loopColours r (-m) (typicalModule r 0)) (isAnnulusOf_loops _)
      (hasDegree_tail_loopColours r hr (-m) _) (exists_projective_tail_loopColours r (-m) _)
      ?_ (figure_loopsKeychain (neg_ne_zero.2 hm) hr (x - y) 0)
      (support_loopsKeychain (neg_ne_zero.2 hm) hr (x - y) 0), ?_⟩
  · simp [twoValues]
  · have h := isValue_loopsKeychain hr2 hr (-m) hxy 0 hv
    rw [zpow_zero, one_mul, ← mul_assoc] at h
    exact h

/-- **The values on the shifts.**  For `m ≠ 0` one linear form on the vector space of the mirror
of `Ŝ_{-m}` and `Ŝ_{-m}` takes the value `η λ r³ q ^ (-2 r m (x - y))` on the vector of every
shift of the bent cylinder by `(x, y)` for which `x - y` is not an integer. -/
theorem exists_linearMap_of_degreeShift (hr : Odd r) (hr2 : 2 ≤ r) {m : ℤ} (hm : m ≠ 0) :
    ∃ g : StateSpace r (surface hr (-m)) →ₗ[ℂ] ℂ, ∀ x y : ℂ, (∀ n : ℤ, x - y ≠ n) →
      g (StateSpace.of
          ((inCobordism hr (neg_ne_zero.2 hm)).degreeShift (twoValues hr (-m) x y))) =
        eta r * lambda r * (r : ℂ) ^ 3 * qPow r (2 * r * (-m : ℤ) * (x - y)) := by
  classical
  set W := inCobordism hr (neg_ne_zero.2 hm)
  set N := outCobordism hr (neg_ne_zero.2 hm)
  set c := eta r * lambda r * (r : ℂ) ^ 3
  let P : Filling (surface hr (-m)) → ℂ × ℂ → Prop := fun M p => (∀ n : ℤ, p.1 - p.2 ≠ n) ∧
    ∃ M' : DecoratedCobordism (DecoratedSurface.empty r) (surface hr (-m)),
      M = ⟨⟨_, inferInstance⟩, M'⟩ ∧
        M'.IsDiffeomorphic (W.degreeShift (twoValues hr (-m) p.1 p.2))
  let val : ℂ × ℂ → ℂ := fun p => c * qPow r (2 * r * (-m : ℤ) * (p.1 - p.2))
  have huniq : ∀ M p p', P M p → P M p' → val p = val p' := by
    rintro M p p' ⟨-, M', rfl, h⟩ ⟨-, M'', e, h'⟩
    obtain rfl : M' = M'' := eq_of_heq (Sigma.mk.inj_iff.1 e).2
    exact congrArg (c * ·)
      (qPow_eq_of_mk_eq _ (sub_eq_sub_of_isDiffeomorphic hr _ (h.symm.trans h')))
  let z₀ : Filling (surface hr (-m)) → ℂ := fun M =>
    if h : (pairingValues N M).Nonempty then h.choose else 0
  have hz₀ : IsPairing N z₀ := by
    refine fun M => ⟨?_, fun M' hd => ?_⟩
    · by_cases h : (pairingValues N M).Nonempty
      · exact Or.inl (by simpa only [z₀, dif_pos h] using h.choose_spec)
      · exact Or.inr ⟨Set.not_nonempty_iff_eq_empty.1 h, by simp only [z₀, dif_neg h]⟩
    · have e : pairingValues N ⟨M.1, M'⟩ = pairingValues N M := by
        ext v
        constructor
        · rintro ⟨A, X, hA, hX, hv⟩
          exact ⟨A, X, hd.trans hA, hX, hv⟩
        · rintro ⟨A, X, hA, hX, hv⟩
          exact ⟨A, X, hd.symm.trans hA, hX, hv⟩
      simp only [z₀, e]
  let z : Filling (surface hr (-m)) → ℂ := fun M =>
    if h : ∃ p, P M p then val h.choose else z₀ M
  have hzval : ∀ M p, P M p → z M = val p := fun M p h => by
    show dite _ _ _ = _
    rw [dif_pos ⟨p, h⟩]
    exact huniq M _ _ (Exists.choose_spec (⟨p, h⟩ : ∃ p, P M p)) h
  have hz : IsPairing N z := by
    intro M
    by_cases h : ∃ p, P M p
    · obtain ⟨p, hp⟩ := h
      rw [hzval M p hp]
      obtain ⟨hne, M', rfl, hd⟩ := hp
      obtain ⟨X, hX, hv⟩ := exists_isGluing_isValue hr hr2 hm hne
      refine ⟨Or.inl ⟨_, X, hd, hX, hv⟩, fun M'' h'' => ?_⟩
      exact hzval _ p ⟨hne, M'', rfl, h''.symm.trans hd⟩
    · have hM : ∀ M' : DecoratedCobordism M.1.1 _, M.2.IsDiffeomorphic M' →
          ¬ ∃ p, P ⟨M.1, M'⟩ p := by
        rintro M' hd ⟨p, hne, M'', e, h'⟩
        obtain ⟨⟨E, hE⟩, M₀⟩ := M
        obtain ⟨e₁, e₂⟩ := Sigma.mk.inj_iff.1 e
        obtain rfl : E = DecoratedSurface.empty r := congrArg Subtype.val e₁
        obtain rfl : M' = M'' := eq_of_heq e₂
        exact h ⟨p, hne, M₀, rfl, hd.trans h'⟩
      simp only [z, dif_neg h]
      refine ⟨(hz₀ M).1, fun M' hd => ?_⟩
      rw [dif_neg (hM M' hd)]
      exact (hz₀ M).2 M' hd
  let g : StateSpace r (surface hr (-m)) →ₗ[ℂ] ℂ :=
    Submodule.liftQ _ (Finsupp.linearCombination ℂ z) fun x hx => by
      simp only [stateKernel, Submodule.mem_iInf] at hx
      exact hx ⟨_, inferInstance⟩ N ⟨z, hz⟩
  refine ⟨g, fun x y hxy => ?_⟩
  refine ((Finsupp.linearCombination_single ℂ 1 _).trans (one_smul ℂ _)).trans ?_
  exact hzval _ (x, y) ⟨hxy, _, rfl, DecoratedCobordism.IsDiffeomorphic.refl _⟩

end CGP.Keychain
