import Canon.Lemmas.Khovanov.AnnularFiltration

/-!
# The symmetry of sutured annular Khovanov homology

Exchanging the two boundary points of the annulus exchanges the two labels on the essential
circles and keeps those on the trivial circles.  This involution `Θ` of the generators commutes with
the sutured differential, keeps the degrees `i` and `j' = j - k` and changes the sign of `k`.  So
the parts of annular degrees `k` and `-k` of the homology are isomorphic.

## Main results

* `Checks.AnnularSymmetry.annularDifferential_comp_exchange`: `Θ` is a chain map.
* `Checks.AnnularSymmetry.exists_linearEquiv_map_skhPiece_neg`: the isomorphism of the homology.
-/

namespace Checks.AnnularSymmetry

open Diagram KhovanovB Cancellation Finset

universe u

variable (A : AnnularPD)

/-- The labels changed on the circles that the path meets an odd number of times at the places of
the set `S`. -/
def flipAt (S : Finset (Fin A.gamma.length)) (x : Σ s : A.toPD.State, A.toPD.Circle s → Bool) :
    Σ s : A.toPD.State, A.toPD.Circle s → Bool :=
  ⟨x.1, fun C => if Odd (S.filter fun i => A.meetingCircle x.1 i = C).card then !x.2 C else x.2 C⟩

/-- Changing the labels at one more place changes the label of the circle met there. -/
theorem flipAt_insert {S : Finset (Fin A.gamma.length)} {i : Fin A.gamma.length} (hi : i ∉ S)
    (x : Σ s : A.toPD.State, A.toPD.Circle s → Bool) :
    flipAt A (insert i S) x =
      CubeDegree.flip A.toPD.circleOf (A.toPD.sideEdge (A.gamma.get i)) (flipAt A S x) := by
  refine Sigma.ext rfl (heq_of_eq (funext fun C => ?_))
  by_cases h : A.meetingCircle x.1 i = C
  · subst h
    rw [show (CubeDegree.flip A.toPD.circleOf (A.toPD.sideEdge (A.gamma.get i))
      (flipAt A S x)).2 (A.meetingCircle x.1 i) = !(flipAt A S x).2 (A.meetingCircle x.1 i) from
        Function.update_self ..]
    simp only [flipAt, filter_insert, if_true, card_insert_of_notMem fun h => hi (mem_filter.1 h).1,
      Nat.odd_add_one]
    split_ifs <;> simp
  · rw [show (CubeDegree.flip A.toPD.circleOf (A.toPD.sideEdge (A.gamma.get i))
      (flipAt A S x)).2 C = (flipAt A S x).2 C from Function.update_of_ne (Ne.symm h) ..]
    simp only [flipAt, filter_insert, if_neg h]

/-- Changing labels at places of the path changes no entry of Lee's cube. -/
theorem planarLeeCube_flipAt (S : Finset (Fin A.gamma.length))
    (x y : Σ s : A.toPD.State, A.toPD.Circle s → Bool) :
    planarLeeCube A.toPD (flipAt A S x) (flipAt A S y) = planarLeeCube A.toPD x y := by
  induction S using Finset.induction_on with
  | empty => simp [flipAt]
  | insert i S hi ih =>
    rw [flipAt_insert A hi, flipAt_insert A hi, ← ih]
    exact CubeDegree.cubeIncidence_flip A.toPD.circleOf (fun c => A.toPD.edgeOf (c, 0))
      (fun c => A.toPD.edgeOf (c, 2)) (mergeOrSplit_planar A.toPD.isPlanar) LeeCube.leeMul
      LeeCube.leeComul (by decide) (by decide) (by decide) (by decide) _ _ _

/-- The involution `Θ` of the generators: the labels of the essential circles are exchanged. -/
def exchange (x : EnhancedState A.toPD) : EnhancedState A.toPD :=
  ⟨x.state, fun C => if A.IsEssential x.state C then !x.label C else x.label C⟩

/-- Exchanging twice changes nothing. -/
theorem involutive_exchange : Function.Involutive (exchange A) := fun x => by
  refine congrArg (EnhancedState.mk x.state) (funext fun C => ?_)
  by_cases h : A.IsEssential x.state C <;> simp [exchange, h]

/-- The annular degree as a sum over the circles. -/
theorem kDegree_eq_sum (x : EnhancedState A.toPD) : kDegree A x =
    ∑ C, if A.IsEssential x.state C then if x.label C then -1 else 1 else 0 := by
  simp only [kDegree, card_filter, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun C _ => ?_
  by_cases h : A.IsEssential x.state C <;> cases hb : x.label C <;> simp [h]

/-- The internal degree as a sum over the circles. -/
theorem pDegree_eq_sum {D : PD} (x : EnhancedState D) :
    x.pDegree = ∑ C, if x.label C then -1 else 1 := by
  simp only [EnhancedState.pDegree, card_filter, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun C _ => ?_
  cases hb : x.label C <;> simp

/-- The involution changes the sign of the annular degree. -/
theorem kDegree_exchange (x : EnhancedState A.toPD) : kDegree A (exchange A x) = -kDegree A x := by
  rw [kDegree_eq_sum, kDegree_eq_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun C _ => ?_
  by_cases h : A.IsEssential x.state C <;> cases hb : x.label C <;> simp [exchange, h, hb]

/-- The involution keeps the difference of the internal and the annular degree. -/
theorem pDegree_exchange (x : EnhancedState A.toPD) :
    (exchange A x).pDegree - kDegree A (exchange A x) = x.pDegree - kDegree A x := by
  rw [kDegree_eq_sum, kDegree_eq_sum, pDegree_eq_sum, pDegree_eq_sum, ← sum_sub_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun C _ => ?_
  by_cases h : A.IsEssential x.state C <;> cases hb : x.label C <;> simp [exchange, h, hb]

/-- Khovanov's differential has the same entries, between generators of equal annular degree, when
both are exchanged. -/
theorem cubeIncidence_exchange {x y : EnhancedState A.toPD} (hk : kDegree A y = kDegree A x) :
    cubeIncidence mulCoeff comulCoeff A.toPD (exchange A x) (exchange A y) =
      cubeIncidence mulCoeff comulCoeff A.toPD x y := by
  have hx := pDegree_exchange A x
  have hy := pDegree_exchange A y
  rw [kDegree_exchange] at hx hy
  have hq : (exchange A y).qDegree = (exchange A x).qDegree ↔ y.qDegree = x.qDegree := by
    show (exchange A y).pDegree + y.height = (exchange A x).pDegree + x.height ↔
      y.pDegree + y.height = x.pDegree + x.height
    omega
  rw [cubeIncidence_mul_eq, cubeIncidence_mul_eq]
  exact if_congr hq (planarLeeCube_flipAt A univ (EnhancedState.equivSigma _ x)
    (EnhancedState.equivSigma _ y)) rfl

variable (R : Type u) [CommRing R]

/-- The entries of the sutured differential. -/
def entry (x y : EnhancedState A.toPD) : R :=
  if kDegree A y = kDegree A x + 0 then (cubeIncidence mulCoeff comulCoeff A.toPD x y : R) else 0

/-- The entries of the sutured differential do not change under the involution. -/
theorem entry_exchange (x y : EnhancedState A.toPD) :
    entry A R (exchange A x) (exchange A y) = entry A R x y := by
  simp only [entry, kDegree_exchange, add_zero, neg_inj]
  split_ifs with h
  · rw [cubeIncidence_exchange A h]
  · rfl

/-- **The involution is a chain map** for the sutured differential. -/
theorem annularDifferential_comp_exchange (f : EnhancedState A.toPD → R) :
    annularDifferential R A (f ∘ exchange A) = annularDifferential R A f ∘ exchange A := by
  funext y
  show ∑ x, f (exchange A x) * entry A R x y = ∑ x, f x * entry A R x (exchange A y)
  rw [← Equiv.sum_comp (involutive_exchange A).toPerm fun x => f x * entry A R x (exchange A y)]
  exact sum_congr rfl fun x _ => congrArg (f (exchange A x) * ·) (entry_exchange A R x y).symm

/-- The part of one tridegree, with the degrees of the generators given in another way. -/
theorem skhPiece_eq_classesIn_of_iff {ι : Type*} (o : A.toPD.Orientation)
    {deg : EnhancedState A.toPD → ι} {γ : ι} {i j k : ℤ}
    (h : ∀ x, deg x = γ ↔ x.homologicalDegree o = i ∧ x.quantumDegree o = j ∧ kDegree A x = k) :
    skhPiece R A o i j k = classesIn (annularDifferential R A) deg γ := by
  unfold skhPiece classesIn annularPiece
  simp only [h]
  rfl

/-- **The symmetry of sutured annular Khovanov homology**: an isomorphism carries the part of
degrees `i`, `j' = j - k` and `k` to the part of degrees `i`, `j'` and `-k`, and so the part of
annular degree `k` to that of annular degree `-k`. -/
theorem exists_linearEquiv_map_skhPiece_neg (o : A.toPD.Orientation) :
    ∃ e : SKh R A ≃ₗ[R] SKh R A,
      (∀ i j' k : ℤ, (skhPiece R A o i (j' + k) k).map e.toLinearMap =
        skhPiece R A o i (j' + -k) (-k)) ∧
      ∀ k : ℤ, (skhWeightPiece R A k).map e.toLinearMap = skhWeightPiece R A (-k) := by
  have h := homologyEquivOver_scale (J := Empty) (Matrix.of (entry A R)) (Matrix.of (entry A R))
    (fun j => j.elim) (fun j => j.elim) (involutive_exchange A).toPerm (fun _ => 1)
    (fun x y => by
      rw [Units.val_one, mul_one, one_mul]
      exact entry_exchange A R x y) (fun j => j.elim)
    (fun x => (x.homologicalDegree o, x.quantumDegree o - kDegree A x, kDegree A x))
    (fun x => (x.homologicalDegree o, x.quantumDegree o - kDegree A x, -kDegree A x)) fun x => by
      have hp := pDegree_exchange A x
      refine Prod.ext rfl (Prod.ext ?_ (kDegree_exchange A x))
      show (exchange A x).pDegree + x.homologicalDegree o + _ - _ - kDegree A (exchange A x) =
        x.pDegree + x.homologicalDegree o + _ - _ - kDegree A x
      omega
  obtain ⟨e, he, -⟩ := h.exists_linearEquiv_classesIn
  have hpiece : ∀ i j' k : ℤ, (skhPiece R A o i (j' + k) k).map e.toLinearMap =
      skhPiece R A o i (j' + -k) (-k) := fun i j' k => by
    refine (congrArg _ ?_).trans ((he (i, j', k)).trans (Eq.symm ?_)) <;>
      refine skhPiece_eq_classesIn_of_iff A R o fun x => ?_ <;>
      rw [Prod.mk.injEq, Prod.mk.injEq] <;>
      exact and_congr_right fun _ => by omega
  refine ⟨e, hpiece, fun k => ?_⟩
  rw [skhWeightPiece_eq_iSup A R o, skhWeightPiece_eq_iSup A R o, Submodule.map_iSup]
  refine le_antisymm (iSup_le fun t => ?_) (iSup_le fun t => ?_)
  · have ht := hpiece t.1 (t.2 - k) k
    rw [sub_add_cancel] at ht
    exact le_iSup_of_le (t.1, t.2 - k + -k) ht.le
  · have ht := hpiece t.1 (t.2 + k) k
    rw [add_neg_cancel_right] at ht
    exact le_iSup_of_le (t.1, t.2 + k + k) ht.ge

end Checks.AnnularSymmetry
