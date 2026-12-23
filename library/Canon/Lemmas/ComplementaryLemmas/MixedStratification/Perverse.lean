import Canon.Lemmas.ComplementaryLemmas.StrataGluing.Basic
import Canon.RepresentationTheory.Modular.Koszul.MixedDerived

/-!
# The perverse t-structure of a mixed stratification

A mixed derived category stratified by affine spaces has its perverse t-structure: the halves
`ᵖD^{≤0}` and `ᵖD^{≥0}`, defined by restriction to the strata, are those of a t-structure.
-/

open CategoryTheory Limits Triangulated ZeroObject

namespace ComplementaryLemmas.MixedStratification

variable {Λ k D : Type*} [Field k] [Category* D] [Preadditive D] [Linear k D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {S : Λ → Type*} [∀ w, Category* (S w)] [∀ w, Preadditive (S w)] [∀ w, Linear k (S w)]
  [∀ w, HasZeroObject (S w)] [∀ w, HasShift (S w) ℤ]
  [∀ w (n : ℤ), (shiftFunctor (S w) n).Additive] [∀ w, Pretriangulated (S w)]
  {le : Λ → Λ → Prop} (M : MixedStratification k D S le)

/-- The twists of a stratum keep zero objects. -/
theorem isZero_tateStratum (w : Λ) (n : ℤ) {X : S w} (hX : IsZero X) :
    IsZero ((M.tateStratum w n).obj X) := by
  have h₁ : IsZero ((M.iStar w).obj (0 : D)) := (M.iStar w).map_isZero (isZero_zero D)
  have h₂ : IsZero ((M.iStar w).obj ((M.tate n).obj 0)) :=
    (M.iStar w).map_isZero ((M.tate n).map_isZero (isZero_zero D))
  exact (h₂.of_iso ((M.iStarTateIso w n).app 0).symm).of_iso
    ((M.tateStratum w n).mapIso (hX.iso h₁))

/-- The objects `X` of the stratum `w` with `i_v^* j_{w*} X = 0`. -/
def extensionKernel (v w : Λ) : ObjectProperty (S w) :=
  fun X ↦ IsZero ((M.iStar v).obj ((M.jStar w).obj X))

instance (v w : Λ) : (extensionKernel M v w).IsStableUnderRetracts where
  of_retract r h := by
    rw [extensionKernel, IsZero.iff_id_eq_zero]
    have r' := (r.map (M.jStar w)).map (M.iStar v)
    rw [← r'.retract]
    exact (congrArg (· ≫ r'.r) (IsZero.eq_of_tgt h r'.i 0)).trans zero_comp

instance (v w : Λ) : (extensionKernel M v w).IsTriangulated :=
  have := M.jStar_isTriangulated w
  { exists_zero := ⟨0, isZero_zero _,
      (M.iStar v).map_isZero ((M.jStar w).map_isZero (isZero_zero _))⟩
    isStableUnderShiftBy n :=
      { le_shift X hX := ((shiftFunctor (S v) n).map_isZero hX).of_iso
          ((M.iStar v).mapIso (((M.jStar w).commShiftIso n).app X) ≪≫
            ((M.iStar v).commShiftIso n).app _) }
    toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦ by
      exact Pretriangulated.Triangle.isZero₂_of_isZero₁₃ _ ((M.iStar v).map_distinguished _
        ((M.jStar w).map_distinguished _ hT)) h₁ h₃ }

/-- `i_v^* j_{w*} = 0` unless the stratum `v` lies in the closure of `w`. -/
theorem isZero_iStar_jStar {v w : Λ} (h : ¬ le v w) (X : S w) :
    IsZero ((M.iStar v).obj ((M.jStar w).obj X)) := by
  have h₁ : extensionKernel M v w X := by
    have : (⊤ : ObjectProperty (S w)) ≤ extensionKernel M v w := by
      rw [← M.E_generates w, ObjectProperty.triangEnvelope_le_iff]
      rintro X ⟨n, ⟨e⟩⟩
      have h₀ : IsZero ((M.iStar v).obj ((M.jStar w).obj (M.E w))) :=
        not_not.1 fun h' ↦ h ((M.le_iff v w).2 h')
      exact (isZero_tateStratum M v n h₀).of_iso
        ((M.iStar v).mapIso ((M.jStar w).mapIso e ≪≫ (M.jStarTateIso w n).app (M.E w)) ≪≫
          (M.iStarTateIso v n).app _)
    exact this X trivial
  exact h₁

/-- The closure order of a mixed stratification, as a partial order. -/
abbrev closureOrder : PartialOrder Λ where
  le := le
  le_refl := M.isPartialOrder.refl
  le_trans := M.isPartialOrder.trans
  le_antisymm := M.isPartialOrder.antisymm

/-- The functors of a mixed stratification, for its closure order, as data for gluing. -/
def strataGluing :
    letI := closureOrder M
    StrataGluing D S :=
  letI := closureOrder M
  { iStar := M.iStar
    iShriek := M.iShriek
    jShriek := M.jShriek
    jStar := M.jStar
    adjStar := M.adjStar
    adjShriek := M.adjShriek
    isIso_counit := M.isIso_counit
    isIso_unit := M.isIso_unit
    nonempty_iso_iStar := fun w X ↦ ⟨(M.jShriekIStarIso w).app X⟩
    nonempty_iso_iShriek := fun w X ↦ ⟨(M.jStarIShriekIso w).app X⟩
    isZero_iStar_jShriek := fun h X ↦ M.isZero_iStar_jShriek h X
    isZero_iStar_jStar := fun h X ↦ isZero_iStar_jStar M h X
    isZero_of_forall := M.isZero_of_forall_isZero_iStar
    finite_support := M.finite_support
    finite_Iic := M.finite_le }

/-- **The perverse t-structure exists**: `ᵖD^{≤0}` and `ᵖD^{≥0}` are the halves of a t-structure. -/
theorem exists_isPerverseTStructure [IsTriangulated D] :
    ∃ t : TStructure D, M.IsPerverseTStructure t :=
  letI := closureOrder M
  ⟨(strataGluing M).tStructure M.tStratum, fun _ ↦ ⟨rfl, rfl⟩⟩

end ComplementaryLemmas.MixedStratification
