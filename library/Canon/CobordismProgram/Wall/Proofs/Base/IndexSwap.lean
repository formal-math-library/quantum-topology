import Canon.CobordismGeneral.Values.Proofs.Hemispheres.HalfEquivalence
import Canon.CobordismProgram.Wall.Proofs.Halves.HalfTilt

/-!
# Sliced values with the height before the last

The halves of `Canon.CobordismGeneral` have the height as last index, those of the sliced walls
have it before the last, the last being transverse to the wall.  Exchanging the two last indices
of sliced values is an automorphism of sliced bordisms which carries the tilts of framed bordisms
into halves to those at the height before the last.  So these are weak equivalences at every index
onto the halves where no wall is in sight.

## Main definitions

* `CobordismProgram.Walls.permuteIndices π`: sliced bordisms with permuted indices.
* `CobordismProgram.Walls.heightHalf k ε`, `heightOverlap k`: the exchanged halves and overlap.
* `CobordismProgram.Walls.heightHalfTilt`, `heightOverlapTilt`: the exchanged tilts.

## Main results

* `CobordismProgram.Walls.value_heightHalfTilt`: the values are those of the tilt of walls.
* `CobordismProgram.Walls.isWeakEquivalence_heightHalfTilt_app`.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism
open CobordismLow (Local.Sub Local.Index Local.IsLocal)
open CobordismLow.Opens (fieldBord fieldBordMap valueSub value)
open CobordismGeneral.Slices (LastTimes slicedType)
open CobordismGeneral.Values (halfTimes offAxis halfSub overlapSub regularFrames halfTilt
  overlapTilt tiltValue graphVector)

noncomputable section

namespace CobordismProgram.Walls

variable {n k : ℕ}

/-- A sliced value with permuted indices. -/
def permutedValue (π : Equiv.Perm (Fin (n + 1))) : C((slicedType n).Value, (slicedType n).Value) :=
  show C((Fin (n + 1) → Ambient n) × LastTimes n, (Fin (n + 1) → Ambient n) × LastTimes n) from
  ⟨fun x ↦ (x.1 ∘ π, ⟨x.2.1 ∘ π, fun e ↦ x.2.2 (funext fun i ↦ by
      simpa using congrFun e (π.symm i))⟩),
    (continuous_pi fun i ↦ (continuous_apply (π i)).comp continuous_fst).prodMk
      ((continuous_pi fun i ↦ (continuous_apply (π i)).comp
        (continuous_subtype_val.comp continuous_snd) :
          Continuous fun x : (Fin (n + 1) → Ambient n) × LastTimes n ↦ x.2.1 ∘ π).subtype_mk _)⟩

/-- Its tangential parts are permuted. -/
@[simp]
theorem permutedValue_fst (π : Equiv.Perm (Fin (n + 1))) (x : (slicedType n).Value)
    (i : Fin (n + 1)) : (permutedValue π x).1 i = x.1 (π i) :=
  rfl

/-- So are its last times. -/
@[simp]
theorem permutedValue_snd (π : Equiv.Perm (Fin (n + 1))) (x : (slicedType n).Value)
    (i : Fin (n + 1)) : (permutedValue π x).2.1 i = x.2.1 (π i) :=
  rfl

/-- Permuted values are admissible. -/
theorem isAdmissible_permutedValue (π : Equiv.Perm (Fin (n + 1))) (W : Submodule ℝ (Ambient n))
    (x : (slicedType n).Value) (h : (slicedType n).IsAdmissible W x) :
    (slicedType n).IsAdmissible W (permutedValue π x) := by
  obtain ⟨hspan, hsum, hker⟩ := h
  refine ⟨?_, ?_, fun c hc ↦ ?_⟩
  · have e : range (permutedValue π x).1 = range x.1 := π.surjective.range_comp x.1
    rw [e, hspan]
  · simp only [permutedValue_fst, permutedValue_snd]
    exact (Equiv.sum_comp π fun j ↦ x.2.1 j • x.1 j).trans hsum
  · simp only [permutedValue_fst] at hc
    obtain ⟨r, hr⟩ := hker (c ∘ π.symm) (by
      rw [← Equiv.sum_comp π fun j ↦ (c ∘ π.symm) j • x.1 j]
      simpa using hc)
    exact ⟨r, funext fun i ↦ by simpa using congrFun hr (π i)⟩

/-- **The sliced bordisms with permuted indices.** -/
def permuteIndices (π : Equiv.Perm (Fin (n + 1))) :
    fieldBord (slicedType n) ⟶ fieldBord (slicedType n) :=
  fieldBordMap (permutedValue π) (isAdmissible_permutedValue π)

/-- Inverse permutations give inverse maps. -/
theorem permuteIndices_comp_symm (π : Equiv.Perm (Fin (n + 1))) :
    permuteIndices π ≫ permuteIndices π.symm = 𝟙 _ := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun ρ ↦ ?_)
  refine StructuredFamily.eq_of_value_eq rfl fun p hp _ ↦ ?_
  let y : (slicedType n).Value :=
    value (ρ : StructuredFamily (fieldStructure (slicedType n)) _ _ L.unop) ⟨p, hp⟩
  change permutedValue π.symm (permutedValue π y) = y
  exact Prod.ext (funext fun i ↦ by simp) (Subtype.ext (funext fun i ↦ by simp))

/-- Permuting the indices is invertible. -/
theorem isIso_permuteIndices (π : Equiv.Perm (Fin (n + 1))) : IsIso (permuteIndices π) :=
  ⟨permuteIndices π.symm, permuteIndices_comp_symm π, by
    simpa using permuteIndices_comp_symm π.symm⟩

/-- The exchange of the height and the transverse index. -/
def heightSwap (k : ℕ) : Equiv.Perm (Fin (k + 1 + 1)) :=
  Equiv.swap (heightIndex k) (Fin.last (k + 1))

/-- The height goes to the last index. -/
theorem heightSwap_heightIndex : heightSwap k (heightIndex k) = Fin.last (k + 1) :=
  Equiv.swap_apply_left _ _

/-- The others keep their order. -/
theorem heightSwap_succAbove (i : Fin (k + 1)) :
    heightSwap k ((heightIndex k).succAbove i) = i.castSucc := by
  induction i using Fin.lastCases with
  | last => rw [heightIndex_succAbove_last, heightSwap, Equiv.swap_apply_right]
  | cast a =>
    rw [heightIndex_succAbove_castSucc, heightSwap, Equiv.swap_apply_of_ne_of_ne]
    · exact fun e ↦ Fin.castSucc_ne_last a (Fin.castSucc_injective _ e)
    · exact Fin.castSucc_ne_last _

/-- Exchanged last times are in a half when they are off its ray of the height. -/
theorem heightSwap_mem_halfTimes_iff (ε : ℝ) (y : (slicedType (k + 1)).Value) :
    (permutedValue (heightSwap k) y).2 ∈ halfTimes k ε ↔
      0 < ε * y.2.1 (heightIndex k) ∨ ∃ i, y.2.1 ((heightIndex k).succAbove i) ≠ 0 := by
  have e : ∀ j : Fin (k + 1 + 1), (heightSwap k).symm j = heightSwap k j :=
    fun j ↦ by rw [heightSwap, Equiv.symm_swap]
  have h₁ : heightSwap k (Fin.last (k + 1)) = heightIndex k := Equiv.swap_apply_right _ _
  have h₂ : ∀ i : Fin (k + 1), heightSwap k i.castSucc = (heightIndex k).succAbove i := fun i ↦ by
    rw [← e, Equiv.symm_apply_eq, heightSwap_succAbove]
  simp only [halfTimes, mem_ofPred_eq, permutedValue_snd, h₁, h₂]

variable (k) in
/-- **The sliced values with last times off a ray of the height.** -/
def heightHalf (ε : ℝ) : Local.Sub (fieldBord (slicedType (k + 1))) :=
  valueSub (slicedType (k + 1)) fun v ↦
    0 < ε * v.2.1 (heightIndex k) ∨ ∃ i, v.2.1 ((heightIndex k).succAbove i) ≠ 0

variable (k) in
/-- **The sliced values with last times off the axis of the height.** -/
def heightOverlap : Local.Sub (fieldBord (slicedType (k + 1))) :=
  valueSub (slicedType (k + 1)) fun v ↦ ∃ i, v.2.1 ((heightIndex k).succAbove i) ≠ 0

variable {ε : ℝ} (h : ε ≠ 0)

variable (k ε) in
/-- The exchanged half. -/
def swapHalf : (halfSub k ε).toDiagram ⟶ (heightHalf k ε).toDiagram :=
  Local.Sub.restrictMap (permuteIndices (heightSwap k)) _ _ fun {d L} ρ hρ p ↦ by
    let y : (slicedType (k + 1)).Value :=
      value (ρ : StructuredFamily (fieldStructure (slicedType (k + 1))) _ _ L.unop) ⟨p.1, p.2⟩
    refine (heightSwap_mem_halfTimes_iff ε (permutedValue (heightSwap k) y)).1 ?_
    have e : (permutedValue (heightSwap k) (permutedValue (heightSwap k) y)).2 = y.2 :=
      Subtype.ext (funext fun i ↦ by simp [heightSwap])
    rw [e]
    exact hρ ⟨p.1, p.2⟩

/-- It is invertible. -/
theorem isIso_swapHalf : IsIso (swapHalf k ε) := by
  refine Local.Sub.isIso_lift ((halfSub k ε).ι ≫ permuteIndices (heightSwap k)) _
    (fun {d l} z ↦ (((swapHalf k ε).app d).app l z).2) (fun {d L} x y e ↦ Subtype.ext ?_)
    fun {d L} z hz ↦ ?_
  · have := isIso_permuteIndices (heightSwap k)
    exact (CategoryTheory.ConcreteCategory.bijective_of_isIso
      (((permuteIndices (heightSwap k)).app d).app L)).1 e
  · refine ⟨⟨((permuteIndices (heightSwap k)).app d).app L z, fun p ↦ ?_⟩, ?_⟩
    · let y : (slicedType (k + 1)).Value :=
        value (z : StructuredFamily (fieldStructure (slicedType (k + 1))) _ _ L.unop) ⟨p.1, p.2⟩
      exact (heightSwap_mem_halfTimes_iff ε y).2 (hz ⟨p.1, p.2⟩)
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
        ((congrArg (permuteIndices (heightSwap k) ≫ permuteIndices ·)
          (show (heightSwap k) = (heightSwap k).symm from (Equiv.symm_swap _ _).symm)).trans
            (permuteIndices_comp_symm (heightSwap k))) d) L) z

variable (k) in
/-- The exchanged overlap. -/
def swapOverlap : (overlapSub k).toDiagram ⟶ (heightOverlap k).toDiagram :=
  Local.Sub.restrictMap (permuteIndices (heightSwap k)) _ _ fun {d L} ρ hρ p ↦ by
    let y : (slicedType (k + 1)).Value :=
      value (ρ : StructuredFamily (fieldStructure (slicedType (k + 1))) _ _ L.unop) ⟨p.1, p.2⟩
    obtain ⟨i, hi⟩ := hρ ⟨p.1, p.2⟩
    exact ⟨i, show y.2.1 (heightSwap k ((heightIndex k).succAbove i)) ≠ 0 by
      rwa [heightSwap_succAbove]⟩

/-- It is invertible. -/
theorem isIso_swapOverlap : IsIso (swapOverlap k) := by
  refine Local.Sub.isIso_lift ((overlapSub k).ι ≫ permuteIndices (heightSwap k)) _
    (fun {d l} z ↦ (((swapOverlap k).app d).app l z).2) (fun {d L} x y e ↦ Subtype.ext ?_)
    fun {d L} z hz ↦ ?_
  · have := isIso_permuteIndices (heightSwap k)
    exact (CategoryTheory.ConcreteCategory.bijective_of_isIso
      (((permuteIndices (heightSwap k)).app d).app L)).1 e
  · refine ⟨⟨((permuteIndices (heightSwap k)).app d).app L z, fun p ↦ ?_⟩, ?_⟩
    · let y : (slicedType (k + 1)).Value :=
        value (z : StructuredFamily (fieldStructure (slicedType (k + 1))) _ _ L.unop) ⟨p.1, p.2⟩
      obtain ⟨i, hi⟩ := hz ⟨p.1, p.2⟩
      refine ⟨i, show y.2.1 (heightSwap k i.castSucc) ≠ 0 from ?_⟩
      rwa [show heightSwap k i.castSucc = (heightIndex k).succAbove i from
        (congrArg (heightSwap k) (heightSwap_succAbove i).symm).trans
          (Equiv.swap_apply_self _ _ _)]
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
        ((congrArg (permuteIndices (heightSwap k) ≫ permuteIndices ·)
          (show (heightSwap k) = (heightSwap k).symm from (Equiv.symm_swap _ _).symm)).trans
            (permuteIndices_comp_symm (heightSwap k))) d) L) z

/-- The tilt at the height is the exchanged tilt. -/
theorem heightTilt_eq_permutedValue (v : Fin (k + 1) → Ambient (k + 1)) :
    heightTilt ε h v = permutedValue (heightSwap k) (tiltValue ε h v) := by
  refine Prod.ext (funext fun j ↦ ?_) (Subtype.ext (funext fun j ↦ ?_))
  · change graphVector (heightIndex k) (tiltedTimes ε v) v j =
      (tiltValue ε h v).1 (heightSwap k j)
    induction j using Fin.succAboveCases (heightIndex k) with
    | x =>
      refine (CobordismGeneral.Values.graphVector_self (heightIndex k) (tiltedTimes ε v) v).trans ?_
      rw [heightSwap_heightIndex, tiltedTimes_height]
      simp only [tiltedTimes, Fin.insertNth_apply_succAbove]
      exact (Fin.snoc_last (α := fun _ ↦ Ambient (k + 1)) _ _).symm
    | p i =>
      refine (CobordismGeneral.Values.graphVector_succAbove (heightIndex k) (tiltedTimes ε v) v
        i).trans ?_
      rw [heightSwap_succAbove]
      exact (Fin.snoc_castSucc (α := fun _ ↦ Ambient (k + 1)) _ _ i).symm
  · change tiltedTimes ε v j = (tiltValue ε h v).2.1 (heightSwap k j)
    induction j using Fin.succAboveCases (heightIndex k) with
    | x => rw [tiltedTimes_height, heightSwap_heightIndex, CobordismGeneral.Values.tiltValue_last]
    | p i =>
      rw [heightSwap_succAbove, CobordismGeneral.Values.tiltValue_castSucc]
      exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) _ _ _ i

variable (k) in
/-- **The tilt of framed bordisms into a half at the height before the last.** -/
def heightHalfTilt : fieldBord (frameType (k + 1) (k + 1)) ⟶ (heightHalf k ε).toDiagram :=
  halfTilt (n := k) h ≫ swapHalf k ε

variable (k) in
/-- **The tilt of the framed bordisms without critical points into the exchanged overlap.** -/
def heightOverlapTilt : (regularFrames k).toDiagram ⟶ (heightOverlap k).toDiagram :=
  overlapTilt (n := k) h ≫ swapOverlap k

/-- Its values are those of the tilt at the height. -/
theorem value_heightHalfTilt {d : Local.Index (k + 1)} {L : SimplexCategoryᵒᵖ}
    (σ : StructuredFamily (fieldStructure (frameType (k + 1) (k + 1))) _
      (fun i ↦ (d.2.unop i).len) L.unop) (p : σ.family.total) :
    value (((heightHalfTilt k h).app d).app L σ).1 ⟨p.1, p.2⟩ = heightTilt ε h (value σ p) :=
  (heightTilt_eq_permutedValue h _).symm

/-- **The tilt into a half is a weak equivalence at every index.** -/
theorem isWeakEquivalence_heightHalfTilt_app (d : Local.Index (k + 1)) :
    HigherCat.IsWeakEquivalence ((heightHalfTilt k h).app d) := by
  have := isIso_swapHalf (k := k) (ε := ε)
  rw [heightHalfTilt, NatTrans.comp_app]
  exact IsWeakEquivalence.comp (CobordismGeneral.Values.isWeakEquivalence_halfTilt_app ε h d)
    (isWeakEquivalence_of_isIso _)

end CobordismProgram.Walls
