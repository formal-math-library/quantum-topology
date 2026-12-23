import Canon.BarNatan.MovieEntry
import Canon.Lemmas.BarNatan.CubeEquivBracket
import Canon.Lemmas.BarNatan.MatReduction

/-!
# From a reduction of two cubes to a homotopy equivalence of degree `0` between two brackets

For two oriented tangle diagrams `L` and `L'` with the same ends, let `h` and `h'` be homotopies
on the formal direct sums of their smoothings and `ι`, `ι'` matrices between them such that the
matrices `(1 - h d) ι (1 - d' h')` and `(1 - h' d') ι' (1 - d h)` satisfy
`BarNatan.IsMatReduction` for the differentials `d`, `d'` of the two cubes, the heights of the
states and the difference of the numbers of negative crossings.  If `L` and `L'` have the same
writhe, the first matrix gives the entries of a homotopy equivalence of degree `0` between the
brackets of `L` and `L'` (`BarNatan.LocalEquiv.ofMatReduction`).
-/

open CategoryTheory

namespace BarNatan

variable {s : List Bool} {L L' : OrientedTangleDiagram s}
  {h : cubeSum (fun a : L.State => L.smoothing a) ⟶ cubeSum fun a : L.State => L.smoothing a}
  {h' : cubeSum (fun a : L'.State => L'.smoothing a) ⟶
    cubeSum fun a : L'.State => L'.smoothing a}
  {ι : cubeSum (fun a : L.State => L.smoothing a) ⟶ cubeSum fun a : L'.State => L'.smoothing a}
  {ι' : cubeSum (fun a : L'.State => L'.smoothing a) ⟶ cubeSum fun a : L.State => L.smoothing a}

/-- The identity matrix of the formal direct sum of the vertices of a cube has the entries
`cubeDelta`. -/
theorem Mat_.id_apply_eq_cubeDelta {k : ℕ} {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀]
    (X : (ι₀ → Bool) → Smoothing k) (a b : ι₀ → Bool) :
    (𝟙 (cubeSum X) : cubeSum X ⟶ cubeSum X) a b = cubeDelta (fun s => Cob3l.of (X s)) a b := by
  by_cases hab : a = b
  · subst hab
    rw [Mat_.id_apply_self, cubeDelta_self]
  · rw [Mat_.id_apply_of_ne _ _ _ hab, cubeDelta_of_ne _ hab]

/-- **The entries of a homotopy equivalence between two cubes from a reduction.** -/
noncomputable def CubeEquivData.ofMatReduction
    (R : IsMatReduction (fun a : L.State => L.smoothing a) (fun a : L'.State => L'.smoothing a)
      (fun a => (cubeHeight a : ℤ)) (fun a => (cubeHeight a : ℤ))
      ((L'.numNegative : ℤ) - L.numNegative) (cubeDiff L.cubeEdgeMap inferInstance) h
      (cubeDiff L'.cubeEdgeMap inferInstance) h' ι ι') :
    CubeEquivData L.cubeEdgeMap inferInstance L.numNegative L'.cubeEdgeMap inferInstance
      L'.numNegative where
  hom := reducedHom (cubeDiff L.cubeEdgeMap inferInstance) h
    (cubeDiff L'.cubeEdgeMap inferInstance) h' ι
  inv := reducedHom (cubeDiff L'.cubeEdgeMap inferInstance) h'
    (cubeDiff L.cubeEdgeMap inferInstance) h ι'
  k := fun a b => -h a b
  k' := fun a b => -h' a b
  hom_comm := fun j a _ a' _ => by
    have e := congrFun (congrFun R.comm_hom a) a'
    rw [Mat_.comp_apply, Mat_.comp_apply] at e
    exact e.symm
  inv_comm := fun j a _ a' _ => by
    have e := congrFun (congrFun R.comm_inv a) a'
    rw [Mat_.comp_apply, Mat_.comp_apply] at e
    exact e.symm
  hom_inv := fun j a ha b _ => by
    have e := congrFun (congrFun R.hom_inv a) b
    rw [Mat_.comp_apply, Mat_.sub_apply', Mat_.sub_apply', Mat_.comp_apply, Mat_.comp_apply,
      Mat_.id_apply_eq_cubeDelta] at e
    rw [Finset.sum_subset (Finset.subset_univ _) (fun t _ ht => by
      rw [R.shift_hom a t (fun htt => ht ?_), Limits.zero_comp]
      rw [mem_cubeLayer_iff] at ha ⊢
      rw [htt, ha]
      ring), e]
    simp only [Preadditive.comp_neg, Preadditive.neg_comp, Finset.sum_neg_distrib]
    change cubeDelta _ a b - _ - _ = _
    abel
  inv_hom := fun j a ha b _ => by
    have e := congrFun (congrFun R.inv_hom a) b
    rw [Mat_.comp_apply, Mat_.sub_apply', Mat_.sub_apply', Mat_.comp_apply, Mat_.comp_apply,
      Mat_.id_apply_eq_cubeDelta] at e
    rw [Finset.sum_subset (Finset.subset_univ _) (fun t _ ht => by
      rw [R.shift_inv a t (fun htt => ht ?_), Limits.zero_comp]
      rw [mem_cubeLayer_iff] at ha ⊢
      rw [htt, ha]
      ring), e]
    simp only [Preadditive.comp_neg, Preadditive.neg_comp, Finset.sum_neg_distrib]
    change cubeDelta _ a b - _ - _ = _
    abel

/-- **A homotopy equivalence of degree `0` between two brackets from a reduction.**  If the
matrices `(1 - h d) ι (1 - d' h')` and `(1 - h' d') ι' (1 - d h)` form a reduction between the
cubes of two oriented tangle diagrams with the same writhe, the first one gives the entries of
a homotopy equivalence of degree `0` between their brackets. -/
noncomputable def LocalEquiv.ofMatReduction
    (R : IsMatReduction (fun a : L.State => L.smoothing a) (fun a : L'.State => L'.smoothing a)
      (fun a => (cubeHeight a : ℤ)) (fun a => (cubeHeight a : ℤ))
      ((L'.numNegative : ℤ) - L.numNegative) (cubeDiff L.cubeEdgeMap inferInstance) h
      (cubeDiff L'.cubeEdgeMap inferInstance) h' ι ι')
    (hw : (L.numPositive : ℤ) - L.numNegative = L'.numPositive - L'.numNegative) :
    LocalEquiv L L' where
  entry := reducedHom (cubeDiff L.cubeEdgeMap inferInstance) h
    (cubeDiff L'.cubeEdgeMap inferInstance) h' ι
  comm := (CubeEquivData.ofMatReduction R).hom_comm
  degree := fun a a' => by
    have e := R.deg_hom a a'
    have e2 : LocalEquiv.grade L a - LocalEquiv.grade L' a' =
        (cubeHeight a : ℤ) - cubeHeight a' + ((L'.numNegative : ℤ) - L.numNegative) := by
      unfold LocalEquiv.grade
      linarith
    rw [e2]
    exact e
  support := fun a a' hne => R.shift_hom a a' fun e => hne (by rw [e]; ring)
  isEquiv := fun so so' =>
    (isIso_quotient_map_bracketMap_iff so so' (CubeEquivData.ofMatReduction R).hom_comm).2
      (isIso_quotient_map_bracketHom_of_cubeEquivData L L' (CubeEquivData.ofMatReduction R) so so')

/-- The homotopy equivalence `BarNatan.LocalEquiv.ofMatReduction` has the entries of
`(1 - h d) ι (1 - d' h')`. -/
theorem LocalEquiv.ofMatReduction_entry
    (R : IsMatReduction (fun a : L.State => L.smoothing a) (fun a : L'.State => L'.smoothing a)
      (fun a => (cubeHeight a : ℤ)) (fun a => (cubeHeight a : ℤ))
      ((L'.numNegative : ℤ) - L.numNegative) (cubeDiff L.cubeEdgeMap inferInstance) h
      (cubeDiff L'.cubeEdgeMap inferInstance) h' ι ι')
    (hw : (L.numPositive : ℤ) - L.numNegative = L'.numPositive - L'.numNegative) :
    (LocalEquiv.ofMatReduction R hw).entry = reducedHom (cubeDiff L.cubeEdgeMap inferInstance) h
      (cubeDiff L'.cubeEdgeMap inferInstance) h' ι :=
  rfl

end BarNatan
