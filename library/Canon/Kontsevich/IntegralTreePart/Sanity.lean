/-
Tests for the tree-reduced Kontsevich integral of a string link.
-/
import Canon.Jacobi.Symmetrization.Sanity
import Canon.Kontsevich.IntegralTreePart
import Canon.Kontsevich.StringLink.Sanity
import Canon.Lemmas.FurtherTheory.StringLinkIntegral.KeepStrands
import Canon.Lemmas.Jacobi.ColouredOpenAlgebra
import Canon.Lemmas.Jacobi.DegreeOnePart
import Canon.Lemmas.Kontsevich.Milnor.TreeLevelVanish
import Canon.FurtherNotions.TreeReduction.Sanity

/-!
# Tests for `Kontsevich.IsIntegralTreePart`

* The product on `B(m)` is that of `Jacobi.colouredOpenAlgebra`, the disjoint union, it commutes,
  and the diagrams with a cycle span an ideal, so the quotient `B^t(m)` is an algebra.
* Every tangle has a series that represents `Z^t`, and in every degree the representatives form
  exactly one class modulo the diagrams with a cycle.
* In degree `0` it is the empty diagram; for the trivial string link it vanishes in every positive
  degree; for the twist of two strands through the angle `a` it is `-a / (2π)` times the strut
  between the two colours in degree `1`, and in degree `2` it has the coefficient
  `(a / (2π)) ^ 2 / 2` at two such struts.
* In the first positive degree in which the integral is not a combination of diagrams with a
  cycle it has the same representatives as its logarithm.
* The integral of some of the strands of a tangle is what the deletion of the other strands makes of
  its integral.
-/

noncomputable section

namespace Kontsevich

namespace IntegralTreePartSanity

open Jacobi

variable {m : ℕ}

/-- The ring structure on the diagrams with coloured legs is that of `B(m)`: the product is the
disjoint union and the unit is the empty diagram. -/
theorem colourRing_eq :
    colourRing ℂ m = (inferInstanceAs (Ring (TangleSpace ℂ (colourKinds m)))) ∧
      (1 : TangleSpace ℂ (fun _ : Fin m => SiteKind.asterisk)) =
        TangleSpace.of ℂ _ (TangleDiagram.empty (Fin m)) ∧
      ∀ D E : TangleDiagram (Fin m),
        TangleSpace.of ℂ (fun _ : Fin m => SiteKind.asterisk) D * TangleSpace.of ℂ _ E =
          TangleSpace.of ℂ _ (D.stack E) :=
  ⟨rfl, rfl, fun D E => colouredOpenAlgebra.of_mul_of ℂ m D E⟩

/-- The product of `B(m)` commutes, and the diagrams with a cycle span an ideal. -/
theorem mul_mem_cyclePart {x : TangleSpace ℂ (fun _ : Fin m => SiteKind.asterisk)}
    (hx : x ∈ TangleSpace.cyclePart ℂ (fun _ : Fin m => SiteKind.asterisk))
    (y : TangleSpace ℂ (fun _ : Fin m => SiteKind.asterisk)) :
    y * x ∈ TangleSpace.cyclePart ℂ (fun _ : Fin m => SiteKind.asterisk) ∧ x * y = y * x :=
  ⟨TangleSpace.stack_mem_cyclePart_right (forall_asterisk_free m) y hx,
    colouredOpenAlgebra.mul_comm ℂ m x y⟩

/-- Adding a combination of diagrams with a cycle changes nothing. -/
theorem isIntegralTreePart_add_iff {T : TangleB m 0} {n : ℕ}
    {b c : TangleSpace ℂ (fun _ : Fin m => SiteKind.asterisk)}
    (hc : c ∈ TangleSpace.cyclePart ℂ (fun _ : Fin m => SiteKind.asterisk)) :
    IsIntegralTreePart T n (b + c) ↔ IsIntegralTreePart T n b := by
  constructor
  · rintro ⟨b', hb', h, hbc⟩
    refine ⟨b', hb', h, ?_⟩
    have h1 := Submodule.sub_mem _ hbc hc
    rwa [show b + c - b' - c = b - b' by abel] at h1
  · rintro ⟨b', hb', h, hbc⟩
    refine ⟨b', hb', h, ?_⟩
    have h1 := Submodule.add_mem _ hbc hc
    rwa [show b - b' + c = b + c - b' by abel] at h1

/-- A series of `B(m)` represents `Z^t` of every tangle. -/
theorem exists_series (T : TangleB m 0) :
    ∃ z : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Fin m => SiteKind.asterisk)),
      ∀ n, IsIntegralTreePart T n (GradedCompletion.component _ n z) :=
  exists_isIntegralTreePart T

/-- The representatives of one degree form one class modulo the diagrams with a cycle, by the
Poincaré–Birkhoff–Witt theorem for diagrams. -/
theorem isIntegralTreePart_iff_sub_mem {T : TangleB m 0} {n : ℕ}
    {b c : TangleSpace ℂ (fun _ : Fin m => SiteKind.asterisk)}
    (hc : IsIntegralTreePart T n c) :
    IsIntegralTreePart T n b ↔
      b - c ∈ TangleSpace.cyclePart ℂ (fun _ : Fin m => SiteKind.asterisk) := by
  constructor
  · rintro ⟨b', -, hbs, hbc⟩
    obtain ⟨c', -, hcs, hcc⟩ := hc
    obtain rfl : b' = c' :=
      SymmetrizationSanity.symmetrization_injective _ _ _ (fun _ e => by cases e)
        (hbs.trans hcs.symm)
    have h := Submodule.sub_mem _ hbc hcc
    rwa [sub_sub_sub_cancel_right] at h
  · intro h
    have h1 := (isIntegralTreePart_add_iff (T := T) (n := n) (b := c) h).2 hc
    rwa [add_sub_cancel] at h1

/-- In degree `0` the empty diagram represents `Z^t`, and up to diagrams with a cycle nothing
else does. -/
theorem isIntegralTreePart_zero_iff (T : TangleB m 0)
    (b : TangleSpace ℂ (fun _ : Fin m => SiteKind.asterisk)) :
    IsIntegralTreePart T 0 b ↔
      b - TangleSpace.of ℂ (fun _ : Fin m => SiteKind.asterisk) (TangleDiagram.empty (Fin m)) ∈
        TangleSpace.cyclePart ℂ (fun _ : Fin m => SiteKind.asterisk) := by
  refine isIntegralTreePart_iff_sub_mem ⟨_, TangleSpace.of_empty_mem_degreePart ℂ _, ?_,
    by rw [sub_self]; exact Submodule.zero_mem _⟩
  rw [component_zero_stringLinkIntegral, symmetrization_of_of_numLegs_le_one]
  · rfl
  · intro s _
    exact Nat.zero_le _

/-- In degree `0` zero does not represent `Z^t`: it differs there from the tree part of the
logarithm. -/
theorem not_isIntegralTreePart_zero (T : TangleB m 0) : ¬ IsIntegralTreePart T 0 0 := by
  intro h
  have h1 := TangleSpace.legCount_eq_zero_of_mem_cyclePart ℂ _ (fun _ => (1 : ℂ))
    ((isIntegralTreePart_zero_iff T 0).1 h)
  rw [map_sub, map_zero, TangleSpace.legCount_of, if_pos (by rfl), zero_sub] at h1
  exact neg_ne_zero.2 one_ne_zero h1

/-- The trivial string link: in every positive degree `Z^t` is zero. -/
theorem isIntegralTreePart_verticalStrands_iff (w h : ℝ) (hw : 0 < w) (hh : 0 < h)
    (p : Fin m → ℝ) (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Set.Ioo (0 : ℝ) w) {n : ℕ}
    (hn : 0 < n) (b : TangleSpace ℂ (fun _ : Fin m => SiteKind.asterisk)) :
    IsIntegralTreePart (TangleB.verticalStrands w h hw hh p hp hpw) n b ↔
      b ∈ TangleSpace.cyclePart ℂ (fun _ : Fin m => SiteKind.asterisk) := by
  have h0 : IsIntegralTreePart (TangleB.verticalStrands w h hw hh p hp hpw) n 0 := by
    refine ⟨0, Submodule.zero_mem _, ?_, by rw [sub_self]; exact Submodule.zero_mem _⟩
    rw [map_zero, stringLinkIntegral_verticalStrands, GradedCompletion.component_apply]
    change (0 : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) =
      PowerSeries.coeff n (1 : PowerSeries (TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)))
    rw [PowerSeries.coeff_one, if_neg hn.ne']
  rw [isIntegralTreePart_iff_sub_mem h0, sub_zero]

section TwoHelix

variable (h : ℝ) (hh : 0 < h) (a : ℝ) (ha : Real.sin a = 0)

/-- The twist through the angle `a`: in degree `1` the strut between the two colours with the
coefficient `-a / (2π)`, and no other multiple of it, represents `Z^t`. -/
theorem isIntegralTreePart_twoHelix_one_smul_iff (c : ℂ) :
    IsIntegralTreePart (TangleB.twoHelix h hh a ha) 1
        (c • TangleSpace.of ℂ (fun _ : Fin 2 => SiteKind.asterisk)
          (SmallDiagram.strandChord (0 : Fin 2) 1)) ↔
      c = -(a : ℂ) / (2 * (Real.pi : ℂ)) := by
  have hd : (SmallDiagram.strandChord (0 : Fin 2) 1).degree = 1 := by
    change (Fintype.card Empty + Fintype.card (Fin 2)) / 2 = 1
    simp
  have hm := TangleSpace.of_mem_degreePart ℂ (fun _ : Fin 2 => SiteKind.asterisk)
    (SmallDiagram.strandChord (0 : Fin 2) 1)
  rw [hd] at hm
  have h0 : IsIntegralTreePart (TangleB.twoHelix h hh a ha) 1
      ((-(a : ℂ) / (2 * (Real.pi : ℂ))) • TangleSpace.of ℂ
        (fun _ : Fin 2 => SiteKind.asterisk) (SmallDiagram.strandChord (0 : Fin 2) 1)) := by
    refine ⟨_, Submodule.smul_mem _ _ hm, ?_, by rw [sub_self]; exact Submodule.zero_mem _⟩
    rw [map_smul, GradedCompletion.component_apply, coeff_stringLinkIntegral,
      stringLinkIntegral.term_twoHelix_one, symmetrization_of_of_numLegs_le_one]
    intro s _
    fin_cases s <;> exact le_refl 1
  refine ⟨fun hc => ?_, fun hc => hc ▸ h0⟩
  have h1 := TangleSpace.legCount_eq_zero_of_mem_cyclePart ℂ _
    (fun c => if c = fun _ => 1 then 1 else 0) ((isIntegralTreePart_iff_sub_mem h0).1 hc)
  rwa [map_sub, map_smul, map_smul, TangleSpace.legCount_strandChord, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one, sub_eq_zero] at h1

/-- The twist in degree `2`: every representative has the coefficient `(a / (2π)) ^ 2 / 2` at the
diagrams of two struts between the two colours. -/
theorem legCount_isIntegralTreePart_twoHelix_two
    {b : TangleSpace ℂ (fun _ : Fin 2 => SiteKind.asterisk)}
    (hb : IsIntegralTreePart (TangleB.twoHelix h hh a ha) 2 b) :
    TangleSpace.legCount ℂ (fun _ : Fin 2 => SiteKind.asterisk)
        (fun c => if c = fun _ => 2 then 1 else 0) b =
      ((a : ℂ) / (2 * (Real.pi : ℂ))) ^ 2 / 2 := by
  obtain ⟨b', -, hs, hc⟩ := hb
  have h1 := TangleSpace.legCount_eq_zero_of_mem_cyclePart ℂ _
    (fun c => if c = fun _ => 2 then (1 : ℂ) else 0) hc
  rw [map_sub, sub_eq_zero] at h1
  have h2 := congrArg (TangleSpace.legCount ℂ (fun _ : Fin 2 => SiteKind.interval)
    fun c => if c = fun _ => 2 then 1 else 0) hs
  have hnum : (stringLinkIntegral.feetDiagram
      (![[(0, false), (1, false)], [(0, true), (1, true)]] : Fin 2 → List (Fin 2 × Bool))
      StringLinkSanity.isFeetCode_parallelChords).numLegs = fun _ => 2 := by
    funext s
    fin_cases s <;> rfl
  rw [legCount_symmetrization, GradedCompletion.component_apply, coeff_stringLinkIntegral,
    StringLinkSanity.term_twoHelix_two, map_smul, stringLinkIntegral.ofFeet,
    dif_pos StringLinkSanity.isFeetCode_parallelChords, TangleSpace.legCount_of,
    if_pos (by rfl), hnum, if_pos rfl, smul_eq_mul, mul_one] at h2
  rw [h1, h2]

/-- The twist in degree `2`: `Z^t` does not vanish. -/
theorem not_isIntegralTreePart_twoHelix_two (ha0 : a ≠ 0) :
    ¬ IsIntegralTreePart (TangleB.twoHelix h hh a ha) 2 0 := by
  intro h0
  have h1 := legCount_isIntegralTreePart_twoHelix_two h hh a ha h0
  rw [map_zero, eq_comm, div_eq_zero_iff] at h1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rcases h1 with h1 | h1
  · exact pow_ne_zero 2 (div_ne_zero (Complex.ofReal_ne_zero.mpr ha0)
      (mul_ne_zero two_ne_zero hpi)) h1
  · exact two_ne_zero h1

end TwoHelix

/-- Where the terms of `Z(T)` in the degrees `0 < n < k` are combinations of diagrams with a
cycle, `Z^t` has the same representatives in degree `k` as the tree reduction of `log Z(T)`. -/
theorem isIntegralTreePart_iff_log {T : TangleB m 0} {k : ℕ} (hk : 0 < k)
    (hlow : ∀ n, 0 < n → n < k → GradedCompletion.component _ n (stringLinkIntegral T 0) ∈
      TangleSpace.cyclePart ℂ (fun _ : Fin m => SiteKind.interval))
    (b : TangleSpace ℂ (fun _ : Fin m => SiteKind.asterisk)) :
    IsIntegralTreePart T k b ↔ (TangleSpace.cyclePart ℂ _).mkQ b =
      FurtherNotions.treeReduction (GradedCompletion.log (stringLinkIntegral T 0)) k := by
  rw [FurtherNotions.TreeReductionSanity.isIntegralTreePart_iff,
    FurtherNotions.treeReduction_eq_treeReduction_iff.2
      (GradedCompletion.component_log_sub_mem (fun y _ hx => Kontsevich.mul_mem_cyclePart y hx)
        (component_zero_stringLinkIntegral T 0) hk hlow)]

open FurtherTheory.StringLinkIntegral in
/-- **Deletion of strands.** Let all strands of a tangle in Morse position but the strands `e i` be
deleted. Then `Z^t` of the tangle that is left is that of the tangle, with the diagrams that have a
leg of a deleted colour sent to zero. -/
theorem isIntegralTreePart_keepStrands {k : ℕ} (e : Fin k ↪o Fin m) {T : TangleB m 0}
    (hM : T.IsMorse) {n : ℕ} {b : TangleSpace ℂ (fun _ : Fin m => SiteKind.asterisk)}
    (hb : IsIntegralTreePart T n b) :
    IsIntegralTreePart (keepStrands e T) n (keepSites SiteKind.asterisk e b) := by
  obtain ⟨b', hb', h, hc⟩ := hb
  refine ⟨keepSites SiteKind.asterisk e b', keepSites_mem_degreePart n b' hb', ?_, ?_⟩
  · refine (keepSites_symmEquiv b').symm.trans ?_
    rw [FurtherTheory.LogTree.symmEquiv_apply, h, stringLinkIntegral_keepStrands hM,
      GradedCompletion.component_map]
    rfl
  · rw [← map_sub]
    exact keepSites_mem_cyclePart hc

end IntegralTreePartSanity

end Kontsevich

end
