import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory.Widening.Annulus

/-!
The annulus between two boundary-sector circles, cut along its middle circle, for the tests of
the sewing axiom and of the degree axiom of open-closed topological field theories.

* `OpenClosedAnnulus.isEnumeration_braneOut`, `OpenClosedAnnulus.isEnumeration_braneIn`,
  `OpenClosedAnnulus.isEnumeration_twoBranes`: the annulus whose lower circle bears a label and
  whose upper circle is an outgoing closed string, the annulus whose lower circle is an incoming
  closed string and whose upper circle bears a label, and the annulus whose two circles bear
  labels, with their enumerations.
* `OpenClosedAnnulus.isSewing_twoBranes`: the second sewn onto the first is the third.
-/

open Set Surface.CutExamples TensorProduct
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedAnnulus

open OpenClosedBorderedSurface OpenClosedTopologicalFieldTheory

variable {L : Type}

/-- The annulus whose lower circle bears the label `c` and whose upper circle is an outgoing
closed string: no incoming string, one outgoing string. -/
theorem isEnumeration_braneOut (c : L) (δ : Bool) :
    IsEnumeration (twoCircles ![δ, false] ![some c, none]) (fun _ : Fin 0 => none)
      (fun _ : Fin 1 => none) (Fin.elim0 : Fin 0 → Fin 2) (![1] : Fin 1 → Fin 2) := by
  refine isEnumeration_twoCircles _ _ _ _ (Function.injective_of_subsingleton _)
    (Function.injective_of_subsingleton _) ?_ ?_ ?_ ?_
  · intro i
    exact i.elim0
  · intro j
    fin_cases j
    exact ⟨rfl, rfl⟩
  · intro k hk hk'
    fin_cases k
    · exact absurd hk (by simp)
    · exact absurd hk' (by simp)
  · intro k hk _
    fin_cases k
    · exact absurd hk (by simp)
    · exact ⟨0, rfl⟩

/-- The annulus whose lower circle is an incoming closed string and whose upper circle bears
the label `d`: one incoming string, no outgoing string. -/
theorem isEnumeration_braneIn (d : L) (δ : Bool) :
    IsEnumeration (twoCircles ![true, δ] ![none, some d]) (fun _ : Fin 1 => none)
      (fun _ : Fin 0 => none) (![0] : Fin 1 → Fin 2) (Fin.elim0 : Fin 0 → Fin 2) := by
  refine isEnumeration_twoCircles _ _ _ _ (Function.injective_of_subsingleton _)
    (Function.injective_of_subsingleton _) ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    exact ⟨rfl, rfl⟩
  · intro j
    exact j.elim0
  · intro k hk _
    fin_cases k
    · exact ⟨0, rfl⟩
    · exact absurd hk (by simp)
  · intro k hk hk'
    fin_cases k
    · exact absurd hk' (by simp)
    · exact absurd hk (by simp)

/-- The annulus whose two circles bear the labels `c` and `d`: it has no string. -/
theorem isEnumeration_twoBranes (c d : L) (δ δ' : Bool) :
    IsEnumeration (twoCircles ![δ, δ'] ![some c, some d]) (fun _ : Fin 0 => none)
      (fun _ : Fin 0 => none) (Fin.elim0 : Fin 0 → Fin 2) (Fin.elim0 : Fin 0 → Fin 2) := by
  refine isEnumeration_twoCircles _ _ _ _ (Function.injective_of_subsingleton _)
    (Function.injective_of_subsingleton _) ?_ ?_ ?_ ?_
  · intro i
    exact i.elim0
  · intro j
    exact j.elim0
  · intro k hk _
    fin_cases k <;> exact absurd hk (by simp)
  · intro k hk _
    fin_cases k <;> exact absurd hk (by simp)

/-- **The annulus between two boundary-sector circles, cut along its middle circle.**  The
lower half is the annulus from the circle labelled `c` to an outgoing closed string, the upper
half the annulus from an incoming closed string to the circle labelled `d`; the outgoing circle
of the first and the incoming circle of the second are the middle circle. -/
theorem isSewing_twoBranes (c d : L) (δ δ' : Bool) :
    IsSewing (twoCircles ![δ, false] ![some c, none]) (twoCircles ![true, δ'] ![none, some d])
      (twoCircles ![δ, δ'] ![some c, some d]) (Fin.elim0 : Fin 0 → Fin 2)
      (![1] : Fin 1 → Fin 2) (![0] : Fin 1 → Fin 2) (Fin.elim0 : Fin 0 → Fin 2)
      (Fin.elim0 : Fin 0 → Fin 2) (Fin.elim0 : Fin 0 → Fin 2) := by
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have e1 : range (half 0) = {x | 0 ≤ annulusHeight x ∧ annulusHeight x ≤ 0 + 1 / 2} :=
    range_half le_rfl hh
  have e2 : range (half (1 / 2)) =
      {x | 1 / 2 ≤ annulusHeight x ∧ annulusHeight x ≤ 1 / 2 + 1 / 2} := range_half hh le_rfl
  refine ⟨half 0, half (1 / 2), continuous_half 0, injective_half le_rfl hh,
    continuous_half _, injective_half hh le_rfl, fun x hx => preservesAt_half le_rfl hh hx,
    fun x hx => preservesAt_half hh le_rfl hx, ?_, ?_, ?_, fun i => i.elim0,
    fun l => l.elim0, ?_, ?_⟩
  · refine eq_univ_of_forall fun x => ?_
    have hx := annulusHeight_mem x
    rcases le_total (annulusHeight x) (1 / 2) with h | h
    · exact Or.inl ((Set.ext_iff.1 e1 x).2 ⟨hx.1, by linarith⟩)
    · exact Or.inr ((Set.ext_iff.1 e2 x).2 ⟨h, by linarith [hx.2]⟩)
  · ext x
    constructor
    · rintro ⟨h1, h2⟩
      have h1' := ((Set.ext_iff.1 e1 x).1 h1).2
      have h2' := ((Set.ext_iff.1 e2 x).1 h2).1
      refine mem_iUnion.2 ⟨0, (Set.ext_iff.1 image_half_zero_annulusTopPt x).2 ?_⟩
      change annulusHeight x = 1 / 2
      linarith
    · intro hx
      obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      fin_cases k
      have hk' : annulusHeight x = 1 / 2 := (Set.ext_iff.1 image_half_zero_annulusTopPt x).1 hk
      exact ⟨(Set.ext_iff.1 e1 x).2 ⟨by linarith, by linarith⟩,
        (Set.ext_iff.1 e2 x).2 ⟨by linarith, by linarith⟩⟩
  · intro k
    fin_cases k
    refine ⟨?_, fun _ _ _ _ _ _ h => ?_⟩
    · change half 0 '' range annulusTopPt = half (1 / 2) '' range annulusPt
      rw [image_half_zero_annulusTopPt, image_half_half_annulusPt]
    · exact absurd (congrArg Prod.snd h) (by simp [twoCircles, circlePiece])
  · intro i c' h
    fin_cases i
    · refine ⟨(0 : Fin 2), h, ?_⟩
      change half 0 '' range annulusPt ⊆ range annulusPt
      rw [image_half_zero_annulusPt]
    · exact absurd h (by simp [twoCircles])
  · intro i c' h
    fin_cases i
    · exact absurd h (by simp [twoCircles])
    · refine ⟨(1 : Fin 2), h, ?_⟩
      change half (1 / 2) '' range annulusTopPt ⊆ range annulusTopPt
      rw [image_half_half_annulusTopPt]

end OpenClosedAnnulus

end
