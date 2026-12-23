import Canon.LinkPoly.FoamEvaluation.Homology
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickMovesFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.EulerSpecial
import Canon.Lemmas.LinkPoly.FoamEvaluation.GradedFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.ResolutionFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamFamilies

/-!
# The chain groups of foam homology, crossing by crossing

For an uncoloured diagram the sources choose a web at each crossing: the thick edge or the oriented
smoothing.

* `exists_chain_equiv`: Morrison, Walker and Wedrich send a positive crossing to
  `q (thick) → smoothing` and a negative one to `smoothing → q⁻¹ (thick)`, with the smoothing in
  height zero, and a diagram to the tensor product.  The chains of the library are the chains of
  this product, moved by `q ^ ((N - 1) w)` for the writhe `w`.
* `hasChainRank_flattenings`: Khovanov's groups for `sl(3)`, the sums of `F(D_J){3 p₋ - 2 p₊ - i}`
  over the sets `J` of `i` crossings in height `i - p₋`, have the graded rank of the chains here.
  His `p₋` crossings are those of writhe `1`.
-/

open GlFoam LaurentPolynomial

namespace Checks.FoamChains

set_option maxSynthPendingDepth 3

variable (D : DrawnDiagram)

open Classical in
/-- The number of positive crossings in `J`. -/
noncomputable def numPos (J : Finset (Fin D.numCrossings)) : ℤ :=
  (J.filter fun c => D.IsPositive c).card

open Classical in
/-- The number of negative crossings in `J`. -/
noncomputable def numNeg (J : Finset (Fin D.numCrossings)) : ℤ :=
  (J.filter fun c => ¬ D.IsPositive c).card

/-- The number of positive crossings in `J` less that of negative ones is the sum of the signs of
the crossings in `J`. -/
theorem numPos_sub_numNeg (J : Finset (Fin D.numCrossings)) :
    numPos D J - numNeg D J = ∑ c ∈ J, D.crossingSign c := by
  classical
  simp only [numPos, numNeg, DrawnDiagram.crossingSign, Finset.sum_ite, Finset.sum_const,
    nsmul_eq_mul]
  ring

variable (hD : ∀ e, D.colour e = 1)

/-- The resolution of an uncoloured diagram with thick edges at the crossings in `J` and oriented
smoothings at the others. -/
noncomputable def thickState (J : Finset (Fin D.numCrossings)) : D.State := fun c =>
  ⟨if c ∈ J then 1 else 0, by
    have : min (D.leftColour c) (D.rightColour c) = 1 := by
      simp [DrawnDiagram.leftColour, DrawnDiagram.rightColour, hD]
    split_ifs <;> omega⟩

/-- Every resolution has thick edges at one set of crossings. -/
theorem thickState_bijective : Function.Bijective (thickState D hD) := by
  classical
  have h1 (r : D.State) (c) : (r c : ℕ) = 0 ∨ (r c : ℕ) = 1 := by
    have := (r c).2
    simp only [DrawnDiagram.leftColour, DrawnDiagram.rightColour, hD] at this
    omega
  constructor
  · intro J J' h
    ext c
    have := congrArg (fun r : D.State => (r c : ℕ)) h
    simp only [thickState] at this
    split_ifs at this <;> simp_all
  · intro r
    refine ⟨Finset.univ.filter fun c => (r c : ℕ) = 1, funext fun c => Fin.ext ?_⟩
    rcases h1 r c with h | h <;> simp [thickState, h]

/-- The height of the resolution with thick edges at `J` is the number of negative crossings in `J`
less that of positive ones. -/
theorem stateDegree_thickState (J : Finset (Fin D.numCrossings)) :
    D.stateDegree (thickState D hD J) = numNeg D J - numPos D J := by
  classical
  rw [← neg_sub, numPos_sub_numNeg, DrawnDiagram.stateDegree]
  simp [thickState, Finset.sum_ite_mem]

/-- The shift of the resolution with thick edges at `J` is `N - 1` times the writhe, plus the sum of
the signs of the crossings in `J`. -/
theorem stateShift_thickState (N : ℕ) (J : Finset (Fin D.numCrossings)) :
    D.stateShift N (thickState D hD J) =
      (N - 1) * (numPos D Finset.univ - numNeg D Finset.univ) + (numPos D J - numNeg D J) := by
  classical
  have hb (c) : D.baseShift N c = N - 1 := by
    simp [DrawnDiagram.baseShift, DrawnDiagram.leftColour, DrawnDiagram.rightColour, hD]
  rw [numPos_sub_numNeg, numPos_sub_numNeg, DrawnDiagram.stateShift, Finset.mul_sum]
  simp only [hb, mul_add, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  · simp [thickState, Finset.sum_ite_mem]

/-- **The chains of a tensor product of crossing complexes.**  In height `i` they are the sum of
the state spaces of the webs with thick edges at the sets `J` of crossings, `i` being the number of
negative crossings in `J` less that of positive ones, each moved by `q` to the power `-i` and all of
them by `q ^ ((N - 1) w)`, where `w` is the writhe. -/
theorem exists_chain_equiv (N : ℕ) (k : Type) [CommRing k] (i : ℤ) :
    ∃ e : D.Chain N k i ≃ₗ[SymPoly N k]
        ∀ J : {J : Finset (Fin D.numCrossings) // numNeg D J - numPos D J = i},
          StateSpace N k (D.resolution (thickState D hD J)),
      ∀ (j : ℤ) (x : D.Chain N k i), x ∈ D.chainPart N k i j ↔
        ∀ J : {J : Finset (Fin D.numCrossings) // numNeg D J - numPos D J = i},
          e x J ∈ StateSpace.part N k (D.resolution (thickState D hD J))
          (j - ((N - 1) * (numPos D Finset.univ - numNeg D Finset.univ) +
            (numPos D J - numNeg D J))) := by
  let E : {J : Finset (Fin D.numCrossings) // numNeg D J - numPos D J = i} ≃
      {r : D.State // D.stateDegree r = i} :=
    (Equiv.ofBijective _ (thickState_bijective D hD)).subtypeEquiv fun J => by
      rw [← stateDegree_thickState D hD J]
      rfl
  refine ⟨(LinearEquiv.piCongrLeft (SymPoly N k)
    (fun r : {r : D.State // D.stateDegree r = i} => StateSpace N k (D.resolution r.1)) E).symm,
    fun j x => ?_⟩
  rw [DrawnDiagram.chainPart, Submodule.mem_pi]
  constructor
  · rintro h ⟨J, hJ⟩
    have := h (E ⟨J, hJ⟩) trivial
    rw [← stateShift_thickState D hD]
    exact this
  · intro h r _
    obtain ⟨J, rfl⟩ := E.surjective r
    have := h J
    rw [← stateShift_thickState D hD] at this
    exact this

open Classical in
/-- **Khovanov's groups for `sl(3)`.**  A set `J` of crossings gives the web `D_J` with the later
web at the crossings in `J`, the smoothing at those of writhe `1` and the thick edge at those of
writhe `-1`.  With `p` crossings of writhe `1` (his `p₋`) and `m` of writhe `-1` (his `p₊`) the
chains in height `i - p` have the graded rank of the sum of the groups `F(D_J){3 p - 2 m - i}` over
the sets `J` of `i` crossings. -/
theorem hasChainRank_flattenings (i : ℕ) :
    let P := Finset.univ.filter fun c => D.IsPositive c
    let p : ℤ := P.card
    let m : ℤ := (Finset.univ.filter fun c => ¬ D.IsPositive c).card
    D.HasChainRank 3 ℚ (i - p) (∑ J ∈ Finset.univ.powersetCard i,
      T (3 * p - 2 * m - i) * (D.resolution (thickState D hD (symmDiff J P))).moyEvaluation 3) := by
  intro P p m
  have hb : ∀ r : D.State, HasHomogeneousBasis 3 (D.resolution r) := fun r =>
    (D.hasDualFamilies_resolution_of_moves 3 (isTraceInvariant_hasDualFamilies 3)
      (Brick.brickMoves_hasDualFamilies 3) r).hasHomogeneousBasis
  have hJ (J : Finset (Fin D.numCrossings)) :
      numNeg D (symmDiff J P) - numPos D (symmDiff J P) = J.card - p := by
    have h₁ : (symmDiff J P).filter (fun c => ¬ D.IsPositive c) = J \ P := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_univ,
        true_and, P]
      tauto
    have h₂ : (symmDiff J P).filter (fun c => D.IsPositive c) = P \ J := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_univ,
        true_and, P]
      tauto
    have h₃ := Finset.card_sdiff_add_card_inter J P
    have h₄ := Finset.card_sdiff_add_card_inter P J
    rw [Finset.inter_comm] at h₄
    rw [numNeg, numPos, h₁, h₂]
    omega
  have hdeg (J : Finset (Fin D.numCrossings)) :
      D.stateDegree (thickState D hD (symmDiff J P)) = J.card - p :=
    (stateDegree_thickState D hD _).trans (hJ J)
  have hsum : ∑ J ∈ Finset.univ.powersetCard i, T (3 * p - 2 * m - i) *
      (D.resolution (thickState D hD (symmDiff J P))).moyEvaluation 3 =
        D.chainRank 3 (i - p) := by
    refine Finset.sum_bij (fun J h => ⟨thickState D hD (symmDiff J P), by
      rw [hdeg, (Finset.mem_powersetCard.1 h).2]⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro J _ J' _ h
      exact symmDiff_left_injective P ((thickState_bijective D hD).1 (congrArg Subtype.val h))
    · rintro ⟨r, hr⟩ _
      obtain ⟨K, rfl⟩ := (thickState_bijective D hD).2 r
      have hK := hdeg (symmDiff K P)
      rw [symmDiff_symmDiff_cancel_right] at hK
      exact ⟨symmDiff K P, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by omega⟩,
        Subtype.ext (congrArg (thickState D hD) (symmDiff_symmDiff_cancel_right P K))⟩
    · intro J h
      have hJ' := hJ J
      rw [(Finset.mem_powersetCard.1 h).2] at hJ'
      have hp : numPos D Finset.univ = p := rfl
      have hm : numNeg D Finset.univ = m := rfl
      congr 2
      rw [stateShift_thickState, hp, hm]
      push_cast
      linarith
  rw [hsum]
  exact D.hasChainRank_chainRank 3 hb (i - p)

end Checks.FoamChains
