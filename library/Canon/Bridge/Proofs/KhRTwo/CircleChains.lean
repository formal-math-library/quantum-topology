/-
Khovanov's chains of a code with one free circle more.
-/
import Canon.Bridge.Proofs.KhRTwo.States

/-!
# One free circle more

A labelled state of a code with one free circle more is a labelled state of the code with a label of
the circle.  In these terms births and deaths of the circle commute with the differentials.

## Main definitions

* `KhRTwo.addLabel`: a labelled state with a label of the new circle.

## Main results

* `KhRTwo.birthChains_addLabel`, `KhRTwo.deathChains_apply`: births and deaths.
* `KhRTwo.khovanovDifferential_comp_birthChains`, `KhRTwo.khovanovDifferential_comp_deathChains`.
-/

noncomputable section

open Canon Canon.LinkHomology

namespace KhRTwo

variable {D : LinkDiagram}

/-- A labelled state with a label of one more free circle. -/
def addLabel (ℓ : KhovanovLabel) (g : KhovanovGenerator D.toUnorientedDiagram) :
    KhovanovGenerator D.addCircle.toUnorientedDiagram :=
  ⟨g.state, Sum.elim (fun C => g.label (.inl C))
    (Fin.snoc (α := fun _ => KhovanovLabel) (fun k => g.label (.inr k)) ℓ)⟩

variable {ℓ ℓ' : KhovanovLabel} {g h : KhovanovGenerator D.toUnorientedDiagram}

theorem addLabel_last : (addLabel ℓ g).label (.inr (Fin.last D.numFreeCircles)) = ℓ :=
  (Fin.snoc_last (α := fun _ => KhovanovLabel) ℓ fun k => g.label (.inr k) :)

/-- The labels of the old circles are kept. -/
theorem addLabel_keptPoint (p : MarkedPoint D.toUnorientedDiagram) :
    (addLabel ℓ g).label (markedCircle (keptPoint D p) g.state) =
      g.label (markedCircle p g.state) := by
  rcases p with u | k
  · rfl
  · exact (Fin.snoc_castSucc (α := fun _ => KhovanovLabel) ℓ (fun k => g.label (.inr k)) k :)

/-- Every labelled state is one with a label more. -/
theorem exists_addLabel (k : KhovanovGenerator D.addCircle.toUnorientedDiagram) :
    ∃ ℓ g, addLabel (D := D) ℓ g = k := by
  refine ⟨k.label (.inr (Fin.last D.numFreeCircles)), ⟨k.state, Sum.elim (fun C => k.label (.inl C))
    fun i => k.label (.inr (Fin.castSucc i))⟩, ?_⟩
  obtain ⟨B, x⟩ := k
  refine congrArg (KhovanovGenerator.mk B) (funext fun C => ?_)
  rcases C with C | i
  · rfl
  · exact congrFun (Fin.snoc_init_self fun i => x (.inr i)) i

/-- Only one state agrees with it off the new circle. -/
theorem agreeOffNewCircle_addLabel : AgreeOffNewCircle D h (addLabel ℓ g) ↔ h = g := by
  constructor
  · obtain ⟨B, x⟩ := g
    obtain ⟨B', y⟩ := h
    rintro ⟨hB, hp⟩
    obtain rfl : B = B' := hB
    refine congrArg (KhovanovGenerator.mk B) (funext fun C => ?_)
    obtain ⟨p, rfl⟩ := markedCircle_surjective B C
    exact (hp p).symm.trans (addLabel_keptPoint p)
  · rintro rfl
    exact ⟨rfl, addLabel_keptPoint⟩

variable {R : Type*} [CommRing R]

/-- A birth labels the new circle `1`. -/
theorem birthChains_addLabel (v : Chains R D) :
    birthChains R D v (addLabel ℓ g) = frobeniusUnit ℓ * v g := by
  classical
  refine (Finset.sum_eq_single g (fun h _ hh => ?_) fun h => absurd (Finset.mem_univ _) h).trans ?_
  · exact mul_eq_zero_of_left (if_neg fun h => hh (agreeOffNewCircle_addLabel.1 h)) _
  · refine congrArg (· * v g) ((if_pos (agreeOffNewCircle_addLabel.2 rfl)).trans ?_)
    rw [addLabel_last]

/-- A death keeps the states where the circle is labelled `x`. -/
theorem deathChains_apply (w : Chains R D.addCircle) :
    deathChains R D w g = w (addLabel .x g) := by
  classical
  refine (Finset.sum_eq_single (addLabel .x g) (fun k _ hk => ?_)
    fun h => absurd (Finset.mem_univ _) h).trans ?_
  · obtain ⟨ℓ, h, rfl⟩ := exists_addLabel k
    refine mul_eq_zero_of_left ?_ _
    show ite _ _ _ = _
    split_ifs with hg
    · obtain rfl := agreeOffNewCircle_addLabel.1 hg
      rw [addLabel_last]
      cases ℓ
      exacts [rfl, absurd rfl hk]
    · rfl
  · refine (congrArg (· * w _) ((if_pos (agreeOffNewCircle_addLabel.2 rfl)).trans ?_)).trans
      (one_mul _)
    rw [addLabel_last]
    rfl

/-- The degree of a state with a label more. -/
theorem quantumDegree_addLabel :
    (addLabel ℓ g).quantumDegree = g.quantumDegree + ℓ.degree := by
  have h : ∑ C, ((addLabel ℓ g).label C).degree = ∑ C, (g.label C).degree + ℓ.degree :=
    calc
      _ = ∑ C, (g.label (.inl C)).degree + (∑ k, (g.label (.inr k)).degree + ℓ.degree) :=
        (Fintype.sum_sum_type _).trans (congrArg _ ((Fin.sum_univ_castSucc _).trans
          (congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => congrArg KhovanovLabel.degree
            (addLabel_keptPoint (.inr k))) (congrArg KhovanovLabel.degree addLabel_last))))
      _ = _ := (add_assoc _ _ _).symm.trans
        (congrArg (· + ℓ.degree) (Fintype.sum_sum_type fun C => (g.label C).degree).symm)
  show ∑ C, ((addLabel ℓ g).label C).degree + (g.state.card : ℤ) + D.numPositive -
    2 * D.numNegative = ∑ C, (g.label C).degree + g.state.card + D.numPositive - 2 * D.numNegative +
      ℓ.degree
  rw [h]
  ring

/-- The edges of the cube do not see the label of the circle. -/
theorem edgeCoeff_addLabel (a : Fin D.numCrossings) :
    KhovanovGenerator.edgeCoeff (D := D.addCircle.toUnorientedDiagram) (0 : R) 0 a (addLabel ℓ g)
        (addLabel ℓ h) =
      KhovanovGenerator.edgeCoeff 0 0 a g h := by
  have hc : ∀ {B : Finset (Fin D.numCrossings)} {x y}, D.addCircle.circleThrough B x ≠
      D.addCircle.circleThrough B y ↔ D.circleThrough B x ≠ D.circleThrough B y := fun {B x y} =>
    (Sum.inl_injective.eq_iff.trans Sum.inl_injective.eq_iff.symm).not
  refine @if_congr _ _ _ (_) (_) _ _ _ _ (and_congr (forall_congr' fun x => imp_congr hc
    (imp_congr hc Iff.rfl)) ⟨fun e k => ?_, fun e i => ?_⟩)
    (if_congr hc rfl (if_congr hc rfl rfl)) rfl
  · exact (addLabel_keptPoint (.inr k)).symm.trans ((e (Fin.castSucc k)).trans
      (addLabel_keptPoint (.inr k)))
  · induction i using Fin.lastCases with
    | last => exact addLabel_last.trans addLabel_last.symm
    | cast k => exact (addLabel_keptPoint (.inr k)).trans ((e k).trans
        (addLabel_keptPoint (.inr k)).symm)

/-- The differential does not see it either. -/
theorem differentialCoeff_addLabel :
    KhovanovGenerator.differentialCoeff (0 : R) 0 (addLabel ℓ g) (addLabel ℓ h) =
      KhovanovGenerator.differentialCoeff 0 0 g h := by
  refine Finset.sum_congr rfl fun a _ => ?_
  have e := edgeCoeff_addLabel (R := R) (ℓ := ℓ) (g := g) (h := h) a
  refine @if_congr _ _ _ (_) (_) _ _ _ _ Iff.rfl ?_ rfl
  exact congrArg₂ (· * ·) rfl e

/-- Only states with one label of the circle are joined by an edge. -/
theorem differentialCoeff_addLabel_of_ne (hℓ : ℓ ≠ ℓ') :
    KhovanovGenerator.differentialCoeff (0 : R) 0 (addLabel ℓ g) (addLabel ℓ' h) = 0 := by
  refine Finset.sum_eq_zero fun a _ => ite_eq_right_iff.2 fun _ => mul_eq_zero_of_right _ ?_
  exact if_neg fun e : KhovanovGenerator.AgreeAwayFrom a _ _ =>
    hℓ (addLabel_last.symm.trans ((e.2 _).trans addLabel_last))

theorem addLabel_injective (ℓ : KhovanovLabel) : Function.Injective (addLabel (D := D) ℓ) :=
  fun _ _ h => agreeOffNewCircle_addLabel.1 (h ▸ agreeOffNewCircle_addLabel.2 rfl)

/-- **Births commute with the differentials.** -/
theorem khovanovDifferential_comp_birthChains : khovanovDifferential R D.addCircle ∘ₗ
    birthChains R D = birthChains R D ∘ₗ khovanovDifferential R D := by
  classical
  refine LinearMap.ext fun v => funext fun k => ?_
  obtain ⟨ℓ, h, rfl⟩ := exists_addLabel k
  refine Eq.trans ?_ (birthChains_addLabel _).symm
  show ∑ k', KhovanovGenerator.differentialCoeff 0 0 k' (addLabel ℓ h) * birthChains R D v k' =
    frobeniusUnit ℓ * ∑ g, KhovanovGenerator.differentialCoeff 0 0 g h * v g
  rw [Finset.mul_sum]
  refine (Fintype.sum_of_injective _ (addLabel_injective .one) _ _ (fun k' hk' => ?_)
    fun g => ?_).symm
  · obtain ⟨ℓ', g, rfl⟩ := exists_addLabel k'
    cases ℓ'
    · exact absurd ⟨g, rfl⟩ hk'
    · rw [birthChains_addLabel]
      simp [frobeniusUnit]
  · rw [birthChains_addLabel]
    cases ℓ
    · rw [differentialCoeff_addLabel]
      simp [frobeniusUnit]
    · rw [differentialCoeff_addLabel_of_ne (by simp)]
      simp [frobeniusUnit]

/-- **Deaths commute with the differentials.** -/
theorem khovanovDifferential_comp_deathChains : khovanovDifferential R D ∘ₗ deathChains R D =
    deathChains R D ∘ₗ khovanovDifferential R D.addCircle := by
  classical
  refine LinearMap.ext fun w => funext fun g => ?_
  refine Eq.trans ?_ (deathChains_apply _).symm
  refine Fintype.sum_of_injective _ (addLabel_injective .x) _ _ (fun k hk => ?_) fun h => ?_
  · obtain ⟨ℓ, h, rfl⟩ := exists_addLabel k
    refine mul_eq_zero_of_left (differentialCoeff_addLabel_of_ne fun hℓ => hk ?_) _
    exact ⟨h, by rw [hℓ]⟩
  · refine congrArg₂ (· * ·) differentialCoeff_addLabel.symm (deathChains_apply _)

end KhRTwo

end
