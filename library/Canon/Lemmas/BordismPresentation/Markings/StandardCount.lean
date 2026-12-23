/-
The number of pairs of pants with standard seams separates classes of markings.
-/
import Canon.Lemmas.BordismPresentation.Markings.Diagram
import Canon.Lemmas.BordismPresentation.Markings.Reseam
import Canon.Lemmas.BordismPresentation.Markings.Transport

/-!
# Counting standard pairs of pants

Isotopic markings have equally many pairs of pants with standard seams.  So two markings which
agree outside a piece and have different numbers of them inside have different classes, and in
every piece a change of seams reaches a number different from a given one.

## Main results

* `BordismPresentation.Markings.standardTotal`, `BordismPresentation.Markings.standardIn`
* `BordismPresentation.Markings.standardTotal_eq_of_toClass_eq`
* `BordismPresentation.Markings.toClass_ne_of_standardIn_ne`
* `BordismPresentation.Markings.exists_standardIn_ne`
-/

open scoped Manifold ContDiff
open Set Surface

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {M M' N : Marking X} {U U' P : Set S}

/-- The number of pairs of pants with standard seams inside a set. -/
def standardIn (U : Set S) (M : Marking X) : ℕ :=
  {P | P ⊆ U ∧ IsPants M P ∧ IsStandardPants M P}.ncard

/-- The number of pairs of pants with standard seams. -/
def standardTotal (M : Marking X) : ℕ :=
  {P | IsPants M P ∧ IsStandardPants M P}.ncard

/-- A piece contains no pair of pants disjoint from it. -/
theorem not_disjoint_of_subset (hP : IsPants M P) (hPU : P ⊆ U) : ¬ Disjoint P U := fun hd => by
  obtain ⟨y, hy⟩ := (isConnected_of_isCutComponent hP).nonempty
  exact disjoint_left.1 hd hy (hPU hy)

/-- The count in a piece does not see a change in a disjoint one. -/
theorem standardIn_eq_of_agreeOutside (hd : Disjoint U U')
    (h : Marking.AgreeOutside U' M M') : standardIn U M = standardIn U M' := by
  refine congrArg Set.ncard (Set.ext fun P => ?_)
  simp only [mem_ofPred_eq]
  exact and_congr_right fun hPU =>
    (isStandardPants_iff_of_agreeOutside h (hd.mono_left hPU)).2

/-- The count inside a spliced marking is that of the inner one. -/
theorem standardIn_splice {D : Set (Set S)} (h : Compatible D U M N) :
    standardIn U (splice h) = standardIn U N := by
  refine congrArg Set.ncard (Set.ext fun P => ?_)
  simp only [mem_ofPred_eq]
  exact and_congr_right fun hPU => (isStandardPants_splice_iff h hPU).2

variable {g n : ℕ} (hS : IsOfType S g n 0)
include hS

/-- Markings which agree outside a piece differ in the total as they do inside. -/
theorem standardTotal_add (h : Marking.AgreeOutside U M M') :
    standardTotal M + standardIn U M' = standardTotal M' + standardIn U M := by
  have split : ∀ A : Marking X, A.IsAdapted U → standardTotal A =
      standardIn U A + {P | Disjoint P U ∧ IsPants A P ∧ IsStandardPants A P}.ncard := by
    intro A hA
    have e : {P | IsPants A P ∧ IsStandardPants A P} =
        {P | P ⊆ U ∧ IsPants A P ∧ IsStandardPants A P} ∪
          {P | Disjoint P U ∧ IsPants A P ∧ IsStandardPants A P} := by
      ext P
      exact ⟨fun h => (h.1.subset_or_disjoint hA).imp (⟨·, h⟩) (⟨·, h⟩),
        fun h => h.elim And.right And.right⟩
    rw [standardTotal, standardIn, e, ncard_union_eq ?_
      ((finite_isPants A hS).subset fun _ h => h.2.1)
      ((finite_isPants A hS).subset fun _ h => h.2.1)]
    exact disjoint_left.2 fun P h h' => not_disjoint_of_subset h.2.1 h.1 h'.1
  have e : {P | Disjoint P U ∧ IsPants M P ∧ IsStandardPants M P} =
      {P | Disjoint P U ∧ IsPants M' P ∧ IsStandardPants M' P} := Set.ext fun P => by
    simp only [mem_ofPred_eq]
    exact and_congr_right fun hd => (isStandardPants_iff_of_agreeOutside h hd).2
  rw [split M h.1, split M' h.2.1, e]
  omega

/-- In every adapted piece some change of seams gives a count different from a given one. -/
theorem exists_standardIn_ne (hU : M.IsAdapted U) (a : ℕ) :
    ∃ N : Marking X, N.curves = M.curves ∧ N.points = M.points ∧ standardIn U N ≠ a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · obtain ⟨N, hc, hp, hN⟩ := exists_forall_isStandardPants M
    have hUN : N.IsAdapted U := by
      obtain ⟨D, hD, hU⟩ := hU
      exact ⟨D, hc.symm ▸ hD, hU⟩
    obtain ⟨P, hP, hPU⟩ := exists_isPants_subset hUN
    exact ⟨N, hc, hp, ncard_ne_zero_of_mem (a := P) ⟨hPU, hP, hN P hP⟩
      ((finite_isPants N hS).subset fun _ h => h.2.1)⟩
  · obtain ⟨N, hc, hp, hN⟩ := exists_forall_not_isStandardPants M
    refine ⟨N, hc, hp, ?_⟩
    have e : {P | P ⊆ U ∧ IsPants N P ∧ IsStandardPants N P} = ∅ :=
      eq_empty_of_forall_notMem fun P h => hN P h.2.1 h.2.2
    rw [standardIn, e, ncard_empty]
    omega

variable [FiniteDimensional ℝ E]

/-- Isotopic markings have equally many pairs of pants with standard seams. -/
theorem standardTotal_eq_of_toClass_eq (h : M.toClass = M'.toClass) :
    standardTotal M = standardTotal M' := by
  have key : ∀ {A B : Marking X}, A.toClass = B.toClass → standardTotal A ≤ standardTotal B := by
    intro A B e
    obtain ⟨g, -, rfl⟩ := exists_imageMarking_eq e
    rw [standardTotal, standardTotal,
      ← ncard_image_of_injective _ (image_injective.2 (g : S ≃ₜ S).injective)]
    refine ncard_le_ncard ?_ ((finite_isPants _ hS).subset fun _ h => h.1)
    rintro _ ⟨P, ⟨hP, φ, hφ, hφP⟩, rfl⟩
    exact ⟨isCutComponent_image g hP, _, isStandardChart_comp g hφ, by rw [image_comp, hφP]⟩
  exact (key h).antisymm (key h.symm)

/-- Different counts in a piece outside which markings agree mean different classes. -/
theorem toClass_ne_of_standardIn_ne (h : Marking.AgreeOutside U M M')
    (hne : standardIn U M ≠ standardIn U M') : M.toClass ≠ M'.toClass := fun e => hne <| by
  have h1 := standardTotal_add hS h
  have h2 := standardTotal_eq_of_toClass_eq hS e
  omega

end BordismPresentation.Markings
