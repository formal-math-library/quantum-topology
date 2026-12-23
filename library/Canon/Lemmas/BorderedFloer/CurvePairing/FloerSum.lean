/-
The homology of the bigons of two curves as the pairing of their words, from its classes.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LiftedPair.ClassHomology
import Canon.Lemmas.BorderedFloer.CurvePairing.CurveCount

/-!
# The Floer homology of two curves from its classes

The homology of the bigon matrix of two decorated curves is the sum of the shares of all classes of
translations.  So it is the sum over the classes of the words of the two curves as soon as a class
without period has the product of the ranks or nothing, as its ends are linked or not, and a class
with a period twice the kernel of one plus its transport; the local system of the first curve
enters the sum by its contragredient.

## Main statements

* `BorderedFloer.CurvePairing.finrank_homology_bigonMatrix_eq_finsum`: all classes.
* `BorderedFloer.CurvePairing.finrank_homology_bigonMatrix_eq_classRank`: the sum over words.
-/

noncomputable section

namespace BorderedFloer.CurvePairing

open PuncturedTorus CurveFloer

variable {k k' : ℕ} {w : Fin (k + 1) → ZMod 4} {w' : Fin (k' + 1) → ZMod 4}

/-- The share of a translation only depends on its class. -/
theorem classRank_eq_of_class {r r' : ℕ} (Φ : GL (Fin r) (ZMod 2)) (Φ' : GL (Fin r') (ZMod 2))
    {Linked : FreeGroup (Fin 2) → Prop}
    (hclass : ∀ g g', periodClass w w' g = periodClass w w' g' → Linked g → Linked g')
    {g g' : FreeGroup (Fin 2)} (h : periodClass w w' g = periodClass w w' g') :
    classRank w w' Φ Φ' Linked g = classRank w w' Φ Φ' Linked g' := by
  classical
  have e : Linked g ↔ Linked g' := ⟨hclass g g' h, hclass g' g h.symm⟩
  simp only [classRank, hasCommonPeriod_iff_of_class h, e]
  rw [periodicFixed_eq_of_class h]

variable {c c' : DecoratedCurve} (L : LiftedPair c.curve c'.curve)
  [Fintype (intersectionParameters c.curve c'.curve)]

open Classical in
/-- The homology of the bigons is the sum over all classes: one without crossings adds nothing. -/
theorem finrank_homology_bigonMatrix_eq_finsum :
    Module.finrank (ZMod 2) (homology (bigonMatrix c c').vecMulLinear) =
      ∑ᶠ q : DoubleCoset.Quotient (Subgroup.zpowers L.period₁ : Set (FreeGroup (Fin 2)))
          (Subgroup.zpowers L.period₂ : Set (FreeGroup (Fin 2))),
        Module.finrank (ZMod 2) (homology (L.classMatrix (Quotient.out q)).vecMulLinear) := by
  rw [L.finrank_homology_bigonMatrix]
  refine (finsum_eq_sum_of_support_subset _ fun q hq => ?_).symm
  rw [Finset.mem_coe, Finset.mem_image]
  by_contra hn
  refine hq ?_
  have : IsEmpty (L.cosetCrossings (Quotient.out q)) :=
    ⟨fun x => hn ⟨x.1, Finset.mem_univ _, x.2.trans (DoubleCoset.out_eq' _ _ q)⟩⟩
  exact Module.finrank_zero_of_subsingleton

open Classical in
/-- The homology of the bigons of two curves is the pairing of their words, once the two kinds of
classes are computed. -/
theorem finrank_homology_bigonMatrix_eq_classRank (hw : IsReducedWord w) (hw' : IsReducedWord w')
    {u v : FreeGroup (Fin 2)} (hu : L.period₁ = u * periodWord w * u⁻¹)
    (hv : L.period₂ = v * periodWord w' * v⁻¹) {Linked : FreeGroup (Fin 2) → Prop}
    (hclass : ∀ g g', periodClass w w' g = periodClass w w' g' → Linked g → Linked g')
    (hfree : ∀ g, L.fixer g = ⊥ →
      Module.finrank (ZMod 2) (homology (L.classMatrix g).vecMulLinear) =
        if Linked (u⁻¹ * g * v) then c'.rank * c.rank else 0)
    (hperiodic : ∀ g (a : ℤ × ℤ), L.fixer g = AddSubgroup.zmultiples a → 0 < a.1 → a.2 ≠ 0 →
      Module.finrank (ZMod 2) (homology (L.classMatrix g).vecMulLinear) =
        2 * Module.finrank (ZMod 2) (LinearMap.ker (1 + transport c c' a).vecMulLinear)) :
    Module.finrank (ZMod 2) (homology (bigonMatrix c c').vecMulLinear) =
      ∑ᶠ q : PeriodQuotient w w', classRank w w' (contragredient c).monodromy c'.monodromy Linked q.out := by
  rw [finrank_homology_bigonMatrix_eq_finsum L]
  refine (finsum_classRank_eq L hu hv _ _ Linked _ fun g => ?_).symm
  set h := Quotient.out (DoubleCoset.mk (Subgroup.zpowers L.period₁) (Subgroup.zpowers L.period₂)
    (u * g * v⁻¹)) with hdef
  obtain ⟨g₁, hg₁⟩ : ∃ g₁, h = u * g₁ * v⁻¹ := ⟨u⁻¹ * h * v, by group⟩
  have hsame : periodClass w w' g₁ = periodClass w w' g := by
    refine (classEquiv L hu hv).injective ?_
    rw [classEquiv_periodClass, classEquiv_periodClass, ← hg₁, hdef]
    exact DoubleCoset.out_eq' _ _ _
  rw [← classRank_eq_of_class _ _ hclass hsame, classRank]
  have hperiod := hasCommonPeriod_iff_fixer_ne_bot L hu hv hw' g₁
  rw [← hg₁] at hperiod
  have h₁ : L.period₁ ≠ 1 := by rw [hu, ne_eq, conj_eq_one_iff]; exact periodWord_ne_one hw
  have h₂ : L.period₂ ≠ 1 := by rw [hv, ne_eq, conj_eq_one_iff]; exact periodWord_ne_one hw'
  rcases LiftedPair.fixer_eq_bot_or_eq_zmultiples h₁ h₂ h with hbot | ⟨a, ha1, ha2, ha⟩
  · rw [if_neg fun e => hperiod.1 e hbot, hfree h hbot]
    rw [show u⁻¹ * h * v = g₁ by rw [hg₁]; group, mul_comm]
  · rw [if_pos (hperiod.2 fun e => ?_), hperiodic h a ha ha1 ha2,
      finrank_periodicFixed_eq_ker L hu hv (g := g₁) (hg₁ ▸ ha)]
    have : a ∈ (⊥ : AddSubgroup (ℤ × ℤ)) := e ▸ ha ▸ AddSubgroup.mem_zmultiples a
    rw [AddSubgroup.mem_bot] at this
    simp [this] at ha1

end BorderedFloer.CurvePairing
