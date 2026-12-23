/-
The crossing families of the two kinds of twist complexes, and their kink and pair move.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.CapMoves
import Canon.Lemmas.BarNatan.JonesWenzl.DoubleSplitting
import Canon.Lemmas.BarNatan.JonesWenzl.SlideSound

/-!
# Crossings as crossing families

The complex of a crossing is an extension of two light smoothings, the identity tangle and a
generator, for the two conventions used for the twists: differentials raising the degree with the
identity at the end (`σ = -1`), and differentials lowering it with the identity first (`σ = 1`).
The kink and the pair move are restated for caps with one summand.

## Main results

* `BarNatan.upFamily`, `BarNatan.downFamily`: the two families.
* `BarNatan.upFamily_word`: the words of the first are the braid word complexes.
* `BarNatan.nonempty_kink_oneSummand`, `BarNatan.nonempty_pairMove_oneSummand`: the two moves.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

open TemperleyLiebB (Diagram)

attribute [local instance] additive_mapMat

variable {R : Type} [CommRing R] {n : ℕ} {sh : ComplexShape ℤ}

/-- A smoothed crossing is light when its shift, times `σ`, covers the loop that the generator
may close. -/
theorem light_crossingObj {σ r : ℤ} (i : ℕ) (h : i + 1 < n) (o b : Bool) (s : ℤ) (hr : r ≤ 0)
    (hs : (bif o == b then 0 else 1 : ℤ) ≤ σ * s) : Light σ r (crossingObj R i h o b s) := by
  refine ⟨hr, fun {m} D => ?_⟩
  rw [toDiagram_crossingObj, loopCount_crossingObj, shift_crossingObj, Nat.cast_zero, add_zero]
  refine le_trans ?_ hs
  cases hob : o == b
  · rw [crossingDiagram, hob, cond_false, cond_false]
    exact_mod_cast loops_cupCap_le h D
  · rw [crossingDiagram, hob, cond_true, cond_true, Diagram.loops_id_right, Nat.cast_zero]

variable (R n) in
/-- **The crossings of the twist complexes as a crossing family.** -/
def upFamily : CrossingFamily R (ComplexShape.up ℤ) (-1) n where
  cx j := crossingComplex R (j : ℕ) (by omega)
  bdd j := boundedAbove_crossingComplex R (j : ℕ) (by omega)
  ext j := ⟨0, -1, _, _, light_crossingObj j (by omega) true true (-1 + 1) le_rfl (by norm_num),
    light_crossingObj j (by omega) true false (-1) (by norm_num) (by norm_num),
    nonempty_doubleSplitting (crossingEdge R (j : ℕ) (by omega) true (-1))
      (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) (by norm_num)⟩

/-- The words of this family are the complexes of braid words. -/
theorem upFamily_word : ∀ w : List (Fin (n - 1)),
    (upFamily R n).word (Or.inl rfl) w = braidWordComplex R w := by
  have key : ∀ w : List (Fin (n - 1)),
      (upFamily R n).wordData (Or.inl rfl) w = braidWordData R w := fun w => by
    induction w with
    | nil => rfl
    | cons j w ih => simp only [CrossingFamily.wordData, braidWordData, ih]; rfl
  exact fun w => congrArg Subtype.val (key w)

variable (R n) in
/-- **The crossings from the identity in degree `0` to a generator in degree `-1` as a crossing
family**, for differentials lowering the degree. -/
def downFamily : CrossingFamily R (ComplexShape.down ℤ) 1 n where
  cx j := signedCrossing R (j : ℕ) (by omega) false 0
    (show (ComplexShape.down ℤ).Rel 0 (-1) by simp)
  bdd j := boundedAbove_twoTermOf _ (show (ComplexShape.down ℤ).Rel 0 (-1) by simp)
  ext j := ⟨-1, 0, _, _,
    light_crossingObj j (by omega) false true (0 + 1) (by norm_num) (by norm_num),
    light_crossingObj j (by omega) false false 0 le_rfl (by norm_num),
    nonempty_doubleSplitting (crossingEdge R (j : ℕ) (by omega) false 0)
      (show (ComplexShape.down ℤ).Rel 0 (-1) by simp) (by norm_num)⟩

section Moves

variable (hc : StepsByOne sh) (o : Bool) (s : ℤ) {p q : ℤ} (hpq : sh.Rel p q)

/-- **The kink under a cap with one summand.** -/
theorem nonempty_kink_oneSummand {i : ℕ} (hi : i + 1 < n)
    (hX : boundedAbove (signedCrossing R i hi o s hpq)) {d v : ℤ}
    (hd : (bif o then p else q) = d) (hv : (bif o then s - 1 else s + 2) = v) :
    Nonempty (HomotopyEquiv
      (stackComplex hc (oneSummand sh 0 (capObj R i hi 0)) (signedCrossing R i hi o s hpq)
        (boundedAbove_oneSummand 0 _) hX)
      (oneSummand sh d (capObj R i hi v))) := by
  subst hd hv
  obtain ⟨e⟩ := nonempty_stackComplex_oneSummand_top (a := n) hc (capObj R i hi 0)
    (signedCrossing R i hi o s hpq) (boundedAbove_oneSummand 0 _) hX
  obtain ⟨E⟩ := nonempty_homotopyEquiv_kink_cap (R := R) hc o s hpq hi
  exact ⟨((HomotopyEquiv.ofIso e).trans E).trans (HomotopyEquiv.ofIso (singleIsoOneSummand _ _))⟩

/-- **The pair move under a cap with one summand.** -/
theorem nonempty_pairMove_oneSummand {i j : ℕ} (hi : i + 1 < n) (hj : j + 1 < n)
    (hij : j + 1 = i ∨ i + 1 = j) (hY : boundedAbove (signedCrossing R i hi o s hpq))
    (hZ : boundedAbove (signedCrossing R j hj o s hpq)) {d v : ℤ} (hd : p + q = d)
    (hv : 2 * s + 1 = v) :
    Nonempty (HomotopyEquiv
      (stackComplex hc (oneSummand sh 0 (capObj R i hi 0))
        (stackComplex hc (signedCrossing R j hj o s hpq) (signedCrossing R i hi o s hpq) hZ hY)
        (boundedAbove_oneSummand 0 _) (boundedAbove_stackComplex hc hZ hY))
      (oneSummand sh d (capObj R j hj v))) := by
  subst hd hv
  obtain ⟨α⟩ := nonempty_stackComplex_assoc (hc := hc)
    (boundedAbove_oneSummand (c := sh) 0 (capObj R i hi 0)) hZ hY
  obtain ⟨e⟩ := nonempty_stackComplex_oneSummand_top (a := n) hc (capObj R i hi 0)
    (signedCrossing R j hj o s hpq) (boundedAbove_oneSummand 0 _) hZ
  have hM : boundedAbove (((stackTop n (capObj R i hi 0)).mapMat_.mapHomologicalComplex sh).obj
      (signedCrossing R j hj o s hpq)) :=
    let ⟨A, hA⟩ := hZ
    ⟨A, fun r hr => (stackTop n (capObj R i hi 0)).mapMat_.map_isZero (hA r hr)⟩
  obtain ⟨E⟩ := nonempty_homotopyEquiv_pairMove_cap (R := R) hc o s hpq hi hj hij hM hY
  exact ⟨((HomotopyEquiv.ofIso (α.symm ≪≫ stackComplexMapIso hc
    (boundedAbove_stackComplex hc (boundedAbove_oneSummand 0 _) hZ) hY hM hY e (Iso.refl _))).trans
      E).trans (HomotopyEquiv.ofIso (singleIsoOneSummand _ _))⟩

end Moves

end BarNatan

end
