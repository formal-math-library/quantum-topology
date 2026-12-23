/-
The six twists of the spherical DAHA form a hexagon.
-/
import Canon.Lemmas.DAHA.GenusTwo.BTwist
import Canon.Lemmas.DAHA.GenusTwo.HexagonLoops

/-!
# The hexagon of the six loops

In the cyclic order `B₁₃, A₁, B₁₂, A₂, B₂₃, A₃` each loop crosses exactly its two neighbours. The
restricted operators and their twists form a hexagon of generators, and the twists have the
prescribed values on the generators.
-/

noncomputable section

namespace GenusTwoDAHA

variable {K : Type*} [Field K] [CharZero K] {u w : Kˣ}

/-- A generator of the spherical DAHA. -/
def loopGenerator (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) (l : Loop) : sphericalDAHA u w :=
  ⟨restrictedOperator h l, restrictedOperator_mem h l⟩

omit [CharZero K] in
/-- The inclusion of the spherical DAHA respects q-commutators. -/
theorem coe_qBracket (r : K) (x y : sphericalDAHA u w) :
    ((qBracket r x y : sphericalDAHA u w) : Module.End K (symmetricPolynomials K)) =
      qBracket r (x : Module.End K (symmetricPolynomials K)) y :=
  rfl

/-- The twist of a loop. -/
def loopTwist (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) :
    Loop → (sphericalDAHA u w ≃ₐ[K] sphericalDAHA u w)
  | .A k => twistA h k
  | .B k => twistB h k

/-- A twist fixes the loops that it does not cross. -/
theorem loopTwist_fixed (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) {c l : Loop}
    (hcl : ¬ HexAdjacent (hexIndex c) (hexIndex l)) :
    loopTwist h c (loopGenerator h l) = loopGenerator h l := by
  cases c with
  | A k =>
    obtain ⟨hA, hB, -⟩ := gaussianConj_restricted h k
    cases l with
    | A i => exact Subtype.ext (hA i)
    | B i =>
      obtain rfl : i = k := not_not.mp fun e => hcl ((hexAdjacent_hexIndex k i).2.2.1.mpr e)
      exact Subtype.ext hB
  | B k =>
    obtain ⟨hB, hA, -⟩ := twistB_generator h k
    cases l with
    | B i => exact hB i
    | A i =>
      obtain rfl : i = k := not_not.mp fun e => hcl ((hexAdjacent_hexIndex k i).2.2.2.mpr e)
      exact hA

/-- A twist sends a loop that it crosses to the q-commutator. -/
theorem loopTwist_adjacent (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) {c l : Loop}
    (hcl : HexAdjacent (hexIndex c) (hexIndex l)) :
    loopTwist h c (loopGenerator h l) =
      qBracket (u : K) (loopGenerator h l) (loopGenerator h c) := by
  cases c with
  | A k =>
    cases l with
    | A i => exact absurd hcl (hexAdjacent_hexIndex k i).1
    | B i =>
      have hik : i ≠ k := (hexAdjacent_hexIndex k i).2.2.1.mp hcl
      refine Subtype.ext ?_
      rw [coe_qBracket]
      exact (gaussianConj_restricted h k).2.2 i hik
  | B k =>
    cases l with
    | B i => exact absurd hcl (hexAdjacent_hexIndex k i).2.1
    | A i =>
      have hik : k ≠ i := ((hexAdjacent_hexIndex k i).2.2.2.mp hcl).symm
      exact (twistB_generator h k).2.2 i hik

/-- The generators at non-neighbouring places commute. -/
theorem commute_loopGenerator (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) {c l : Loop}
    (hcl : ¬ HexAdjacent (hexIndex c) (hexIndex l)) :
    Commute (loopGenerator h c) (loopGenerator h l) := by
  refine Subtype.ext ?_
  show restrictedOperator h c * restrictedOperator h l =
    restrictedOperator h l * restrictedOperator h c
  rcases c with k | k <;> rcases l with i | i
  · exact (commute_restricted_A h k i).eq
  · obtain rfl : i = k := not_not.mp fun e => hcl ((hexAdjacent_hexIndex k i).2.2.1.mpr e)
    exact (commute_restricted_AB h i).eq
  · obtain rfl : i = k := not_not.mp fun e => hcl ((hexAdjacent_hexIndex k i).2.2.2.mpr e)
    exact (commute_restricted_AB h i).eq.symm
  · exact (commute_restricted_B h k i).eq

/-- The q-Serre relation of two crossing loops. -/
theorem serre_loopGenerator (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) {c l : Loop}
    (hcl : HexAdjacent (hexIndex c) (hexIndex l)) :
    qBracket (u : K) (loopGenerator h c)
      (qBracket (u : K) (loopGenerator h l) (loopGenerator h c)) = loopGenerator h l := by
  refine Subtype.ext ?_
  rw [coe_qBracket, coe_qBracket]
  rcases c with k | k <;> rcases l with i | i
  · exact absurd hcl (hexAdjacent_hexIndex k i).1
  · exact serre_restricted_A h ((hexAdjacent_hexIndex k i).2.2.1.mp hcl).symm
  · exact serre_restricted_B h ((hexAdjacent_hexIndex k i).2.2.2.mp hcl)
  · exact absurd hcl (hexAdjacent_hexIndex k i).2.1

/-- The generators and twists of the spherical DAHA form a hexagon. -/
theorem isHexagonTwist_loopTwist (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) :
    IsHexagonTwist (u : K) (fun i => loopGenerator h (hexLoop i))
      (fun i => loopTwist h (hexLoop i)) := by
  have hidx : ∀ i, hexIndex (hexLoop i) = i := by decide
  have odd : ∀ {i j l : Fin 3}, i ≠ j → i ≠ l → j ≠ l →
      qBracket (u : K) (loopGenerator h (.A j))
          (qBracket (u : K) (loopGenerator h (.B i)) (loopGenerator h (.A l))) =
        qBracket (u : K) (qBracket (u : K) (loopGenerator h (.B j)) (loopGenerator h (.A i)))
          (loopGenerator h (.B l)) := fun hij hil hjl =>
    Subtype.ext (by simp only [coe_qBracket]; exact triple_restricted h hij hil hjl)
  have even : ∀ {i j l : Fin 3}, i ≠ j → i ≠ l → j ≠ l →
      qBracket (u : K) (loopGenerator h (.B j))
          (qBracket (u : K) (loopGenerator h (.A i)) (loopGenerator h (.B l))) =
        qBracket (u : K) (qBracket (u : K) (loopGenerator h (.A j)) (loopGenerator h (.B i)))
          (loopGenerator h (.A l)) := fun {i j l} hij hil hjl => by
    rw [qBracket_assoc (commute_loopGenerator h (c := .A j) (l := .A l) (hexAdjacent_hexIndex j l).1),
      odd hij hil hjl,
      qBracket_assoc (commute_loopGenerator h (c := .B j) (l := .B l) (hexAdjacent_hexIndex j l).2.1)]
  refine ⟨fun i l hl => commute_loopGenerator h (by rwa [hidx, hidx]),
    fun i l hl => serre_loopGenerator h (by rwa [hidx, hidx]), fun i => ?_, fun i => ?_,
    fun i l hl => loopTwist_adjacent h (by rwa [hidx, hidx]),
    fun i l hl => loopTwist_fixed h (by rwa [hidx, hidx]), ?_⟩
  · obtain rfl | rfl | rfl | rfl | rfl | rfl :
        i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by revert i; decide
    · exact even (i := 0) (j := 2) (l := 1) (by decide) (by decide) (by decide)
    · exact odd (i := 2) (j := 1) (l := 0) (by decide) (by decide) (by decide)
    · exact even (i := 1) (j := 0) (l := 2) (by decide) (by decide) (by decide)
    · exact odd (i := 0) (j := 2) (l := 1) (by decide) (by decide) (by decide)
    · exact even (i := 2) (j := 1) (l := 0) (by decide) (by decide) (by decide)
    · exact odd (i := 1) (j := 0) (l := 2) (by decide) (by decide) (by decide)
  · obtain rfl | rfl | rfl | rfl | rfl | rfl :
        i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by revert i; decide
    · exact even (i := 2) (j := 0) (l := 1) (by decide) (by decide) (by decide)
    · exact odd (i := 1) (j := 2) (l := 0) (by decide) (by decide) (by decide)
    · exact even (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide)
    · exact odd (i := 2) (j := 0) (l := 1) (by decide) (by decide) (by decide)
    · exact even (i := 1) (j := 2) (l := 0) (by decide) (by decide) (by decide)
    · exact odd (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide)
  · refine Subalgebra.map_injective (f := (sphericalDAHA u w).val) Subtype.val_injective ?_
    rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val]
    refine Eq.trans (congrArg (Algebra.adjoin K) (Set.ext fun v => ⟨?_, ?_⟩))
      (sphericalDAHA_eq_adjoin h).symm
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨l, rfl⟩
      exact ⟨loopGenerator h l, ⟨hexIndex l, congrArg (loopGenerator h) (hexLoop_hexIndex l)⟩, rfl⟩

/-- The twists send the restriction of the operator of a loop to the restriction of the
q-commutator, or of the same operator, that Arthamonov and Shakirov compute. -/
theorem isRestriction_loopTwist (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) (c l : Loop)
    (g : sphericalDAHA u w)
    (hg : IsRestriction (g : Module.End K (symmetricPolynomials K)) (knotOperator u w l)) :
    IsRestriction (loopTwist h c g : Module.End K (symmetricPolynomials K))
      (twistImage u w c l) := by
  have hgl : g = loopGenerator h l :=
    Subtype.ext (hg.eq (isRestriction_restrictedOperator h l))
  subst hgl
  have R := isRestriction_restrictedOperator h
  rcases c with k | k <;> rcases l with i | i
  · rw [loopTwist_fixed h (hexAdjacent_hexIndex k i).1]; exact R _
  · by_cases hik : i = k
    · rw [loopTwist_fixed h fun e => (hexAdjacent_hexIndex k i).2.2.1.mp e hik]
      simp only [twistImage, if_pos hik]
      exact R (.B i)
    · rw [loopTwist_adjacent h ((hexAdjacent_hexIndex k i).2.2.1.mpr hik), coe_qBracket]
      simp only [twistImage, if_neg hik]
      exact (R (.B i)).qBracket (R (.A k))
  · by_cases hik : i = k
    · rw [loopTwist_fixed h fun e => (hexAdjacent_hexIndex k i).2.2.2.mp e hik]
      simp only [twistImage, if_pos hik]
      exact R (.A i)
    · rw [loopTwist_adjacent h ((hexAdjacent_hexIndex k i).2.2.2.mpr hik), coe_qBracket]
      simp only [twistImage, if_neg hik]
      exact (R (.A i)).qBracket (R (.B k))
  · rw [loopTwist_fixed h (hexAdjacent_hexIndex k i).2.1]; exact R _

end GenusTwoDAHA
