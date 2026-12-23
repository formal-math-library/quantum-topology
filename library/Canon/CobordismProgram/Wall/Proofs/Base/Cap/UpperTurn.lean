import Canon.CobordismGeneral.Values.Proofs.CapBoundary.UpperImage
import Canon.CobordismProgram.Wall.Proofs.Base.BaseTilt
import Canon.CobordismProgram.Wall.Proofs.Base.Cap.Reversal
import Canon.CobordismProgram.Wall.Proofs.Base.Cap.TurnWalls

/-!
# The upper image of turned bordisms

Turned, the reflection of the last time with the flip of the values, which carries the lower half
of sliced bordisms to the upper one, is the same with the flip at the height before the last.  It
keeps sliced walls, carries their lower half to the upper one, and the tilt at height minus one of
frames to the reflected tilt at height one, the latter descended at the height.

## Main definitions

* `CobordismProgram.Walls.wallImageMap k`: the upper image at the height before the last.
* `CobordismProgram.Walls.heightDescend k`: descending at the height.

## Main results

* `CobordismProgram.Walls.turnSliced_upperImageMap`: turning commutes with the upper images.
* `CobordismProgram.Walls.heightMap_wallImageMap`: tilts go to descended tilts.
* `CobordismProgram.Walls.mem_wallImageMap`, `mem_heightDescend`: the classes of walls kept.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism
open CobordismLow (Local.Index Local.Sub)
open CobordismLow.Opens (fieldBord fieldBordMap value)
open CobordismGeneral.Slices (slicedType)
open CobordismGeneral.Values (revIndex upperImageMap upperImage upperTilt descendValue
  isAdmissible_descendValue frameReversal flipLast halfTilt halfSub timeSign timeSign_self
  timeSign_of_ne reflectTimes mem_total_reverseFamily)

noncomputable section

namespace CobordismProgram.Walls

variable (k : ℕ)

/-- **The upper image at the height before the last.** -/
def wallImageMap : revIndex (Fin.last k) ⋙ fieldBord (slicedType (k + 1)) ⟶
    fieldBord (slicedType (k + 1)) :=
  Functor.whiskerLeft (revIndex (Fin.last k)) (permuteIndices (heightSwap k)) ≫ upperImageMap k ≫
    permuteIndices (heightSwap k)

/-- **Descending at the height before the last.** -/
def heightDescend : fieldBord (slicedType (k + 1)) ⟶ fieldBord (slicedType (k + 1)) :=
  permuteIndices (heightSwap k) ≫ fieldBordMap descendValue isAdmissible_descendValue ≫
    permuteIndices (heightSwap k)

/-- The exchange of the height and the last index is its own inverse. -/
theorem permuteIndices_heightSwap_comp :
    permuteIndices (heightSwap k) ≫ permuteIndices (heightSwap k) = 𝟙 _ := by
  have e : (heightSwap k).symm = heightSwap k := Equiv.symm_swap _ _
  simpa only [e] using permuteIndices_comp_symm (heightSwap k)

/-- Descending at the height twice is the identity. -/
theorem heightDescend_heightDescend : heightDescend k ≫ heightDescend k = 𝟙 _ := by
  have e : fieldBordMap descendValue (isAdmissible_descendValue (n := k)) ≫
      fieldBordMap descendValue isAdmissible_descendValue = 𝟙 _ := by
    refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun L ↦
      ConcreteCategory.hom_ext _ _ fun ρ ↦ ?_)
    exact StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦
      CobordismGeneral.Values.descendValue_descendValue _
  simp only [heightDescend, Category.assoc]
  rw [reassoc_of% permuteIndices_heightSwap_comp k, reassoc_of% e,
    permuteIndices_heightSwap_comp k]

/-- **Tilts at height minus one go to descended tilts at height one.** -/
theorem heightMap_wallImageMap (h : (-1 : ℝ) ≠ 0) :
    Functor.whiskerLeft (revIndex (Fin.last k)) (heightMap k h) ≫ wallImageMap k =
      (frameReversal (r := k + 1) (Fin.last k)).inv ≫ heightMap k (one_ne_zero (α := ℝ)) ≫
        heightDescend k := by
  have e₁ : ∀ {ε : ℝ} (h : ε ≠ 0), heightMap k h =
      halfTilt (n := k) h ≫ (halfSub k ε).ι ≫ permuteIndices (heightSwap k) := fun _ ↦ rfl
  have e₂ : Functor.whiskerLeft (revIndex (Fin.last k)) (halfSub k (-1)).ι ≫ upperImageMap k =
      upperImage k ≫ (halfSub k 1).ι := rfl
  have e₃ : upperTilt k ≫ (halfSub k 1).ι = halfTilt (n := k) (one_ne_zero (α := ℝ)) ≫
      (halfSub k 1).ι ≫ fieldBordMap descendValue isAdmissible_descendValue := by
    rw [upperTilt, Category.assoc]
    exact congrArg (halfTilt (n := k) (one_ne_zero (α := ℝ)) ≫ ·) rfl
  rw [e₁ h, e₁ (one_ne_zero (α := ℝ)), wallImageMap, heightDescend]
  simp only [Functor.whiskerLeft_comp, Category.assoc]
  rw [← Functor.whiskerLeft_comp_assoc (revIndex (Fin.last k)) (permuteIndices (heightSwap k)),
    permuteIndices_heightSwap_comp, Functor.whiskerLeft_id', Category.id_comp,
    reassoc_of% e₂, reassoc_of% CobordismGeneral.Values.whiskerLeft_halfTilt_upperImage h,
    reassoc_of% e₃, reassoc_of% permuteIndices_heightSwap_comp k]

variable {k}

/-- The values of the upper image at the height. -/
theorem turnedValue_flipLast (x : (slicedType (k + 1)).Value) :
    turnedValue k (flipLast x) =
      permutedValue (heightSwap k) (flipLast (permutedValue (heightSwap k) (turnedValue k x))) := by
  have hs : ∀ i, heightSwap k (heightSwap k i) = i := fun i ↦ Equiv.swap_apply_self _ _ i
  refine Prod.ext (funext fun i ↦ ?_) (Subtype.ext (funext fun i ↦ ?_))
  · change timeSign _ i • timeSign _ (heightSwap k i) • x.1 (heightSwap k i) =
      timeSign _ (heightSwap k i) • timeSign _ (heightSwap k (heightSwap k i)) •
        x.1 (heightSwap k (heightSwap k (heightSwap k i)))
    simp only [hs]
    exact smul_comm _ _ _
  · change timeSign _ i * (timeSign _ (heightSwap k i) * x.2.1 (heightSwap k i)) =
      timeSign _ (heightSwap k i) * (timeSign _ (heightSwap k (heightSwap k i)) *
        x.2.1 (heightSwap k (heightSwap k (heightSwap k i))))
    simp only [hs]
    exact mul_left_comm _ _ _

/-- Turning commutes with reflecting the last time. -/
theorem turnedValue_map_reflectTimes (x : (slicedType (k + 1)).Value) :
    turnedValue k ((slicedType (k + 1)).map
        ((turnPositions k).place (k + 1) : Ambient (k + 1) →ₗ[ℝ] Ambient (k + 1))
        ((slicedType (k + 1)).map
          (reflectTimes (Fin.last k) : Ambient (k + 1) →ₗ[ℝ] Ambient (k + 1)) x)) =
      (slicedType (k + 1)).map
        (reflectTimes (Fin.last k) : Ambient (k + 1) →ₗ[ℝ] Ambient (k + 1))
        (turnedValue k ((slicedType (k + 1)).map
          ((turnPositions k).place (k + 1) : Ambient (k + 1) →ₗ[ℝ] Ambient (k + 1)) x)) := by
  refine Prod.ext (funext fun i ↦ ?_) rfl
  exact (map_smul (reflectTimes (Fin.last k)) (timeSign (Fin.last (k + 1)) i)
    ((turnPositions k).place (k + 1) (x.1 (heightSwap k i)))).symm

variable (k) in
/-- **Turning commutes with the upper images.** -/
theorem turnSliced_upperImageMap :
    upperImageMap k ≫ turnSliced k =
      Functor.whiskerLeft (revIndex (Fin.last k)) (turnSliced k) ≫ wallImageMap k := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun ρ ↦ ?_)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.whiskerLeft_app]
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext rfl (funext fun _ ↦ rfl))
    fun p hp hp' ↦ ?_
  let σ : StructuredFamily (fieldStructure (slicedType (k + 1))) _
    (fun i ↦ (((revIndex (Fin.last k)).obj d).2.unop i).len) L.unop := ρ
  let q : Point (k + 1) L.unop.len :=
    CobordismGeneral.Values.reversePoint (Fin.last k) ((turnPositions k).symm.point p)
  have hq : q ∈ σ.family.total :=
    (mem_total_reverseFamily (Fin.last k)).1 ((turnPositions k).mem_total_movedFamily.1 hp)
  let L' : Ambient (k + 1) →ₗ[ℝ] Ambient (k + 1) := ((turnPositions k).place (k + 1)).toLinearMap
  let R : Ambient (k + 1) →ₗ[ℝ] Ambient (k + 1) := (reflectTimes (Fin.last k)).toLinearMap
  change turnedValue k ((slicedType (k + 1)).map L'
      (flipLast ((slicedType (k + 1)).map R (value σ ⟨q, hq⟩)))) =
    permutedValue (heightSwap k) (flipLast ((slicedType (k + 1)).map R
      (permutedValue (heightSwap k) (turnedValue k ((slicedType (k + 1)).map L'
        (value σ ⟨q, hq⟩))))))
  rw [← CobordismGeneral.Values.flipLast_map L', turnedValue_flipLast,
    turnedValue_map_reflectTimes]
  rfl

/-- The last vector and the times of a value imaged at the height. -/
theorem permutedValue_flipLast (x : (slicedType (k + 1)).Value) :
    (permutedValue (heightSwap k) (flipLast (permutedValue (heightSwap k) x))).1
        (Fin.last (k + 1)) = x.1 (Fin.last (k + 1)) ∧
      (∀ i, i ≠ heightIndex k →
        (permutedValue (heightSwap k) (flipLast (permutedValue (heightSwap k) x))).2.1 i =
          x.2.1 i) ∧
      (permutedValue (heightSwap k) (flipLast (permutedValue (heightSwap k) x))).2.1
        (heightIndex k) = -x.2.1 (heightIndex k) := by
  have hs : ∀ i, heightSwap k (heightSwap k i) = i := fun i ↦ Equiv.swap_apply_self _ _ i
  refine ⟨?_, fun i hi ↦ ?_, ?_⟩
  · change timeSign _ (heightSwap k _) • x.1 (heightSwap k (heightSwap k _)) = _
    rw [hs, heightSwap_last, timeSign_of_ne _ (Fin.castSucc_ne_last _), one_smul]
  · change timeSign _ (heightSwap k i) * x.2.1 (heightSwap k (heightSwap k i)) = _
    rw [hs, timeSign_of_ne _ fun e ↦ hi ((heightSwap k).injective
      (e.trans heightSwap_heightIndex.symm)), one_mul]
  · change timeSign _ (heightSwap k _) * x.2.1 (heightSwap k (heightSwap k _)) = _
    rw [hs, heightSwap_heightIndex, timeSign_self, neg_one_mul]

/-- The last vector and the times of a value descended at the height. -/
theorem permutedValue_descendValue (x : (slicedType (k + 1)).Value) :
    (permutedValue (heightSwap k) (descendValue (permutedValue (heightSwap k) x))).1
        (Fin.last (k + 1)) = x.1 (Fin.last (k + 1)) ∧
      (∀ i, i ≠ heightIndex k →
        (permutedValue (heightSwap k) (descendValue (permutedValue (heightSwap k) x))).2.1 i =
          -x.2.1 i) ∧
      (permutedValue (heightSwap k) (descendValue (permutedValue (heightSwap k) x))).2.1
        (heightIndex k) = x.2.1 (heightIndex k) := by
  obtain ⟨h₁, h₂, h₃⟩ := permutedValue_flipLast x
  exact ⟨h₁, fun i hi ↦ congrArg Neg.neg (h₂ i hi), (congrArg Neg.neg h₃).trans (neg_neg _)⟩

/-- **The upper image keeps the sliced walls**, with the condition read at the imaged times. -/
theorem mem_wallImageMap {K K' : ℝ → (Fin (k + 1 + 1) → ℝ) → Prop}
    (hK : ∀ x (b b' : Fin (k + 1 + 1) → ℝ), (∀ i, i ≠ heightIndex k → b' i = b i) →
      b' (heightIndex k) = -b (heightIndex k) → K x b → K' x b')
    {d : Local.Index (k + 1)} {L : SimplexCategoryᵒᵖ}
    (z : ((revIndex (Fin.last k) ⋙ fieldBord (slicedType (k + 1))).obj d).obj L)
    (h : (slicedWallSubOn K).Mem (d := (revIndex (Fin.last k)).obj d) z) :
    (slicedWallSubOn K').Mem (((wallImageMap k).app d).app L z) := by
  refine ⟨isTransverse_reverseFamily _ h.1, fun q hq ↦ ?_, fun q ↦ ?_⟩
  · refine lt_of_lt_of_eq (h.2.1 ⟨_, (mem_total_reverseFamily (Fin.last k)).1 q.2⟩ hq) ?_
    exact (congrArg wallCoord (permutedValue_flipLast
      ((slicedType (k + 1)).map (reflectTimes (Fin.last k) :
        Ambient (k + 1) →ₗ[ℝ] Ambient (k + 1)) _)).1).symm
  · exact hK _ _ _ (permutedValue_flipLast _).2.1 (permutedValue_flipLast _).2.2
      (h.2.2 ⟨_, (mem_total_reverseFamily (Fin.last k)).1 q.2⟩)

/-- **Descending keeps the sliced walls**, with a condition even in the times off the height. -/
theorem mem_heightDescend {K : ℝ → (Fin (k + 1 + 1) → ℝ) → Prop}
    (hK : ∀ x (b b' : Fin (k + 1 + 1) → ℝ), (∀ i, i ≠ heightIndex k → b' i = -b i) →
      b' (heightIndex k) = b (heightIndex k) → K x b → K x b')
    {d : Local.Index (k + 1)} {L : SimplexCategoryᵒᵖ}
    (z : ((fieldBord (slicedType (k + 1))).obj d).obj L) (h : (slicedWallSubOn K).Mem z) :
    (slicedWallSubOn K).Mem (((heightDescend k).app d).app L z) := by
  refine ⟨h.1, fun q hq ↦ ?_, fun q ↦ ?_⟩
  · exact lt_of_lt_of_eq (h.2.1 ⟨q.1, q.2⟩ hq)
      (congrArg wallCoord (permutedValue_descendValue _).1).symm
  · exact hK _ _ _ (permutedValue_descendValue _).2.1 (permutedValue_descendValue _).2.2
      (h.2.2 ⟨q.1, q.2⟩)

/-- The lower half is the upper one with the height negated. -/
theorem InWallHalf.of_neg_height {ε x : ℝ} {b b' : Fin (k + 1 + 1) → ℝ}
    (h : InWallHalf ε x b) (hi : ∀ i, i ≠ heightIndex k → b' i = b i)
    (hh : b' (heightIndex k) = -b (heightIndex k)) : InWallHalf (-ε) x b' := by
  rw [inWallHalf_iff] at h ⊢
  rw [hh, neg_mul_neg, hi _ (Fin.castSucc_ne_last _).symm]
  exact h.imp_right (Or.imp_left fun ⟨a, ha⟩ ↦ ⟨a, by
    rwa [hi _ fun e ↦ Fin.castSucc_ne_last a (Fin.castSucc_injective _ e)]⟩)

/-- The halves are even in the times off the height. -/
theorem InWallHalf.of_neg_off_height {ε x : ℝ} {b b' : Fin (k + 1 + 1) → ℝ}
    (h : InWallHalf ε x b) (hi : ∀ i, i ≠ heightIndex k → b' i = -b i)
    (hh : b' (heightIndex k) = b (heightIndex k)) : InWallHalf ε x b' := by
  rw [inWallHalf_iff] at h ⊢
  rw [hh, hi _ (Fin.castSucc_ne_last _).symm, neg_ne_zero]
  exact h.imp_right (Or.imp_left fun ⟨a, ha⟩ ↦ ⟨a, by
    rwa [hi _ fun e ↦ Fin.castSucc_ne_last a (Fin.castSucc_injective _ e), neg_ne_zero]⟩)

end CobordismProgram.Walls
