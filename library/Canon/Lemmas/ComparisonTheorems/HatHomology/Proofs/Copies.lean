/-
Lemmas only: diagrams whose groups are copies of given groups.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Chains.Proofs.FingerStep
import Canon.Lemmas.ComparisonTheorems.HatHomology.Finger.Proofs.FingerPartners
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.BigonSigns
import Canon.Lemmas.FloerApplications.Signs.Levels.Proofs.LevelGroups

/-!
# Copies of the groups of a diagram

A diagram with `n + 1` pairs of basepoints has `2 ^ n` copies of the groups of a diagram with one
pair: one for each subset of `n` elements, whose gradings are lowered by the number of its elements.
This property passes to diagrams with the same groups, and a finger over a nice diagram adds one
more pair of basepoints and doubles the groups.

## Main definitions

* `ComparisonTheorems.HatHomology.HasCopies C P n`: the groups of `P` are `2 ^ n` copies of `C`.

## Main results

* `ComparisonTheorems.HatHomology.HasPartners.hasCopies`: diagrams with the same groups.
* `ComparisonTheorems.HatHomology.isDoubledByFingers_hasCopies`: one more pair of basepoints.
-/

open Set Function HeegaardFloer FloerAnalysis
open FarFloer.Based (Systems NearlySymmetricData)
open FarFloer.Signs (toBasedDiagram toBasedData)

noncomputable section

namespace ComparisonTheorems.HatHomology

variable {C : Set ℤ → ℤ → Type} [∀ U m, AddCommGroup (C U m)]

/-- The groups of the marked diagram `P` are `2 ^ n` *copies* of the groups `C`, for all data, some
system and graded part, and generic paths. -/
def HasCopies (C : Set ℤ → ℤ → Type) [∀ U m, AddCommGroup (C U m)] (P : BP.MarkedDiagram) (n : ℕ) :
    Prop :=
  ∀ A : FarFloer.Based.AnalyticData (toBasedDiagram P.1),
    ∃ (o : Systems A) (N : GradedPart (toBasedDiagram P.1) P.2),
      A.HoldsForGenericPath fun J => ∀ U : Set ℤ, U.OrdConnected → ∀ m,
        Nonempty (N.group o J U m ≃+
          ∀ s : Finset (Fin n), C ((· - (s.card : ℤ)) ⁻¹' U) (m + s.card))

/-- **Diagrams with the same groups** have the same copies. -/
theorem HasPartners.hasCopies {P Q : BP.MarkedDiagram} {n : ℕ}
    (h : HasPartners ⟨toBasedDiagram P.1, P.2⟩ ⟨toBasedDiagram Q.1, Q.2⟩) (hQ : HasCopies C Q n) :
    HasCopies C P n := fun A => by
  obtain ⟨A'⟩ := FarFloer.Based.nonempty_analyticData (toBasedDiagram Q.1)
  obtain ⟨o', N', hN'⟩ := hQ A'
  obtain ⟨o, ho⟩ := h A A' o'
  obtain ⟨N, hN⟩ := ho N'
  obtain ⟨J', hJ', e⟩ := A'.exists_of_holdsForGenericPath hN hN'
  exact ⟨o, N, NearlySymmetricData.HoldsForGenericPath.mono hJ' fun J f U hU m =>
    ⟨(f U hU m).some.toAddEquiv.symm.trans (e U hU m).some⟩⟩

/-- One copy more is the sum of the copies and of those one lower in both gradings. -/
theorem nonempty_copies_succ (U : Set ℤ) (m : ℤ) (n : ℕ) :
    Nonempty ((∀ s : Finset (Fin (n + 1)), C ((· - (s.card : ℤ)) ⁻¹' U) (m + s.card)) ≃+
      (∀ s : Finset (Fin n), C ((· - (s.card : ℤ)) ⁻¹' U) (m + s.card)) ×
        ∀ s : Finset (Fin n), C ((· - (s.card : ℤ)) ⁻¹' ((· - 1) ⁻¹' U)) (m + 1 + s.card)) := by
  have hset : ∀ k l : ℤ, k = -l → (((· + k) ⁻¹' U : Set ℤ), m - k) = ((· - l) ⁻¹' U, m + l) := by
    rintro _ l rfl
    simp only [sub_neg_eq_add, ← sub_eq_add_neg]
  have hset' : ∀ l : ℤ, (((· + (0 - 1 - l)) ⁻¹' U : Set ℤ), m - (0 - 1 - l)) =
      ((· - l) ⁻¹' ((· - 1) ⁻¹' U), m + 1 + l) := fun l => by
    refine Prod.ext (Set.ext fun i => ?_) (by ring)
    simp only [mem_preimage]
    rw [show i + (0 - 1 - l) = i - l - 1 by ring]
  obtain ⟨e⟩ := FarFloer.Signs.nonempty_copiedGroup_succ (fun k => C ((· + k) ⁻¹' U) (m - k)) n 0
  exact ⟨(AddEquiv.piCongrRight fun s => AddEquiv.cast (M := fun p : Set ℤ × ℤ => C p.1 p.2)
    (hset _ _ (zero_sub _)).symm).trans (e.trans (AddEquiv.prodCongr
      (AddEquiv.piCongrRight fun s => AddEquiv.cast (M := fun p : Set ℤ × ℤ => C p.1 p.2)
        (hset _ _ (zero_sub _)))
      (AddEquiv.piCongrRight fun s => AddEquiv.cast (M := fun p : Set ℤ × ℤ => C p.1 p.2)
        (hset' _))))⟩

/-- **One more pair of basepoints** adds one copy. -/
theorem isDoubledByFingers_hasCopies : IsDoubledByFingers (HasCopies C) := by
  classical
  intro G P H V L j x₀ y₀ zn q h hz hbigon hχ hHV hd2 hn hn' hcross _ hG hF n hcopies A'
  obtain ⟨A⟩ := FarFloer.Based.nonempty_analyticData (toBasedDiagram G.1)
  obtain ⟨o, N, hN⟩ := hcopies A
  obtain ⟨o', ho'⟩ := exists_system_finger_groups h hz hd2 hn hn' hG.1 hF.1 hbigon hcross
    (fun A'' => exists_system_bigons h hbigon hχ hHV (toBasedData A'')) A' o
  refine ⟨o', N.finger h hz hd2, NearlySymmetricData.HoldsForGenericPath.mono (ho' N)
    fun J' hJ' U hU m => ?_⟩
  have hU' : ((· - 1) ⁻¹' U : Set ℤ).OrdConnected :=
    hU.preimage_mono fun a b hab => sub_le_sub_right hab 1
  obtain ⟨J, e, f⟩ := A.exists_of_holdsForGenericPath hN hJ'
  exact ⟨(f U hU m).some.trans ((AddEquiv.prodCongr (e U hU m).some (e _ hU' (m + 1)).some).trans
    (nonempty_copies_succ U m n).some.symm)⟩

end ComparisonTheorems.HatHomology

end
