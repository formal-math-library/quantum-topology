/-
An adjunction of central algebras of families along an injective map.
-/
import Canon.BraidedDualizability.CentralAdjunction
import Canon.Lemmas.BraidedDualizability.FamilyAdjunction.RegularEq
import Canon.Lemmas.BraidedDualizability.FamilyAdjunction.Associated
import Canon.Lemmas.BraidedDualizability.FamilyAdjunction.HComposite
import Canon.Lemmas.BraidedDualizability.FamilyAdjunction.LeftUnit
import Canon.Lemmas.BraidedDualizability.FamilyAdjunction.RightUnit
import Canon.Lemmas.BraidedDualizability.FamilyAdjunction.Vertical
import Canon.Lemmas.BraidedDualizability.FamilyDual.CentralComposite
import Canon.Lemmas.PrTensor.CenteredComposite
import Canon.Lemmas.PrTensor.HCompositeScalar

/-!
# An adjunction of families of vector spaces

For an injective map `i : P → S` of index types the families indexed by `P` are a 1-morphism
from the families on `S` to those on `P` and one back, along `i` and the identity.

* `FamilyDual.exists_centralAdjunction`: the first is left adjoint to the second; the composite
  on `S` is the families on `P` along `i` twice, the one on `P` is the identity 1-morphism.
* `FamilyDual.leftUnitComposite`, `FamilyDual.isLeftUnitComposite_leftUnitComposite`: an algebra
  of families with injective first map as its composite with the identity on the left.
* `FamilyDual.unitBimod`, `FamilyDual.counitBimod`: the unit and the counit.
-/

namespace BraidedDualizability.FamilyDual

open CategoryTheory MonoidalCategory PrTensor

universe u

attribute [local instance] famPreadditive famLinear

variable {k : Type u} [Field k] {P S T U : Type u}

/-- The composite of two algebras of families on one index type whose middle maps agree, the
second injective: the families on that index type along the two outer maps. -/
noncomputable abbrev injectiveDiagComposite {f : P → S} {g f' : P → T} {g' : P → U}
    (h : ∀ p, g p = f' p) (hf : Function.Injective f') :
    CentralAlg.Composite (famAlg (k := k) f g) (famAlg f' g') (famAlg f g') :=
  centralComposite f g f' g' id id h Function.injective_id hf fun r _ _ => ⟨r, rfl⟩

/-- An algebra of families as the composite of the identity with it, for an injective first
map. -/
noncomputable def leftUnitComposite (f : P → S) (g : P → T) (hf : Function.Injective f) :
    CentralAlg.Composite (CentralAlg.regular (famBr k S)) (famAlg (k := k) f g) (famAlg f g) :=
  cast (congrArg (fun R => CentralAlg.Composite R (famAlg (k := k) f g) (famAlg f g))
      regular_eq_famAlg.symm)
    (centralComposite id id f g f id (fun _ => rfl) hf hf fun _ r h => ⟨r, h.symm⟩)

section Transport

variable {A B C : BrTensCat k}

/-- Horizontal composites along an equal source algebra in the first factor. -/
theorem nonempty_hcomposite_cast_source_left {R R' D₁ : CentralAlg A B} {C₂ D₂ : CentralAlg B C}
    {CC DD : CentralAlg A C} (e : R = R') {M : CenteredBimod R D₁} {N : CenteredBimod C₂ D₂}
    {cC : CentralAlg.Composite R C₂ CC} {cD : CentralAlg.Composite D₁ D₂ DD}
    {Q : CenteredBimod CC DD} (h : Nonempty (CenteredBimod.HComposite M N cC cD Q)) :
    Nonempty (CenteredBimod.HComposite (cast (congrArg (CenteredBimod · D₁) e) M) N
      (cast (congrArg (fun R => CentralAlg.Composite R C₂ CC) e) cC) cD Q) := by
  subst e
  exact h

/-- Horizontal composites along an equal source algebra in the second factor. -/
theorem nonempty_hcomposite_cast_source_right {C₁ D₁ : CentralAlg A B} {R R' D₂ : CentralAlg B C}
    {CC DD : CentralAlg A C} (e : R = R') {M : CenteredBimod C₁ D₁} {N : CenteredBimod R D₂}
    {cC : CentralAlg.Composite C₁ R CC} {cD : CentralAlg.Composite D₁ D₂ DD}
    {Q : CenteredBimod CC DD} (h : Nonempty (CenteredBimod.HComposite M N cC cD Q)) :
    Nonempty (CenteredBimod.HComposite M (cast (congrArg (CenteredBimod · D₂) e) N)
      (cast (congrArg (fun R => CentralAlg.Composite C₁ R CC) e) cC) cD Q) := by
  subst e
  exact h

/-- Horizontal composites along an equal target algebra in the first factor. -/
theorem nonempty_hcomposite_cast_target_left {C₁ R R' : CentralAlg A B} {C₂ D₂ : CentralAlg B C}
    {CC DD : CentralAlg A C} (e : R = R') {M : CenteredBimod C₁ R} {N : CenteredBimod C₂ D₂}
    {cC : CentralAlg.Composite C₁ C₂ CC} {cD : CentralAlg.Composite R D₂ DD}
    {Q : CenteredBimod CC DD} (h : Nonempty (CenteredBimod.HComposite M N cC cD Q)) :
    Nonempty (CenteredBimod.HComposite (cast (congrArg (CenteredBimod C₁ ·) e) M) N cC
      (cast (congrArg (fun R => CentralAlg.Composite R D₂ DD) e) cD) Q) := by
  subst e
  exact h

/-- Horizontal composites along an equal target algebra in the second factor. -/
theorem nonempty_hcomposite_cast_target_right {C₁ D₁ : CentralAlg A B} {C₂ R R' : CentralAlg B C}
    {CC DD : CentralAlg A C} (e : R = R') {M : CenteredBimod C₁ D₁} {N : CenteredBimod C₂ R}
    {cC : CentralAlg.Composite C₁ C₂ CC} {cD : CentralAlg.Composite D₁ R DD}
    {Q : CenteredBimod CC DD} (h : Nonempty (CenteredBimod.HComposite M N cC cD Q)) :
    Nonempty (CenteredBimod.HComposite M (cast (congrArg (CenteredBimod C₂ ·) e) N) cC
      (cast (congrArg (fun R => CentralAlg.Composite D₁ R DD) e) cD) Q) := by
  subst e
  exact h

end Transport

/-- The left unit composite is the left unit constraint. -/
theorem isLeftUnitComposite_leftUnitComposite (f : P → S) (g : P → T)
    (hf : Function.Injective f) :
    IsLeftUnitComposite (leftUnitComposite (k := k) f g hf) := by
  have key : ∀ l : CentralAlg.Composite (CentralAlg.regular (famBr k S)) (famAlg (k := k) f g)
      (famAlg f g), HEq l (centralCompositeOfUniversal (k := k) id id f g f id (fun _ => rfl)
        (isRelativeDeligneKellyProduct_compositeBalanced id id f g f id (fun _ => rfl) hf hf
          fun _ r h => ⟨r, h.symm⟩)) →
      IsLeftUnitComposite l := fun l hl => exists_leftUnitConstraint_fam f g _ l hl
  exact key _ (cast_heq _ _)

/-- The right unit composite is the right unit constraint. -/
theorem isRightUnitComposite_rightUnitComposite (f : P → S) (g : P → T) :
    IsRightUnitComposite (rightUnitComposite (k := k) f g) := by
  have key : ∀ r : CentralAlg.Composite (famAlg (k := k) f g) (CentralAlg.regular (famBr k T))
      (famAlg f g), r = rightUnitComposite f g → IsRightUnitComposite r :=
    fun r hr => exists_rightUnitConstraint_rightUnitComposite f g r hr
  exact key _ rfl

/-! ### The adjunction -/

section Adjunction

variable (k) (i : P → S) (hi : Function.Injective i)

/-- The unit, from the identity of the families on `S` to the families on `P` along `i` twice. -/
noncomputable def unitBimod : CenteredBimod (CentralAlg.regular (famBr k S)) (famAlg i i) :=
  cast (congrArg (CenteredBimod · _) regular_eq_famAlg.symm)
    (famCentered id id i i i id (fun _ => rfl) fun _ => rfl)

/-- The counit, the identity 2-morphism of the identity of the families on `P`. -/
noncomputable def counitBimod :
    CenteredBimod (famAlg (k := k) (id : P → P) id) (CentralAlg.regular (famBr k P)) :=
  cast (congrArg (CenteredBimod _ ·) regular_eq_famAlg.symm)
    (CenteredBimod.regular (famAlg (k := k) (id : P → P) id))

include hi in
/-- The unit whiskered by the identity of the first algebra is the identity. -/
theorem hcomposite_unit_regular :
    Nonempty (CenteredBimod.HComposite
      (famCentered (k := k) id id i i i id (fun _ => rfl) fun _ => rfl)
      (CenteredBimod.regular (famAlg i id))
      (centralComposite id id i id i id (fun _ => rfl) hi hi fun _ r h => ⟨r, h.symm⟩)
      (injectiveDiagComposite (f := i) (fun _ => rfl) hi)
        (CenteredBimod.regular (famAlg i id))) := by
  rw [← famCentered_id (k := k)]
  exact ⟨famHComposite (k := k) (f := id) (g := id) (f₂ := i) (g₂ := id) (jC := i) (jC₂ := id)
    (p := i) (q := i) (p₂ := i) (q₂ := id) (jD := id) (jD₂ := id) (a := i) (b := id)
    (a₂ := id) (b₂ := id) (aQ := id) (bQ := id) (α := id) (β := id) _ _ _ _ _ _ _ _ (fun _ => rfl)
    (isRelativeDeligneKellyProduct_compositeBalanced _ _ _ _ _ _ _ Function.injective_id hi
      fun r _ _ => ⟨r, rfl⟩) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _ _⟩

include hi in
/-- The identity of the second algebra whiskered by the unit is the identity. -/
theorem hcomposite_regular_unit :
    Nonempty (CenteredBimod.HComposite (CenteredBimod.regular (famAlg id i))
      (famCentered (k := k) id id i i i id (fun _ => rfl) fun _ => rfl)
      (centralComposite id i id id id i (fun _ => rfl) Function.injective_id Function.injective_id
        fun r _ _ => ⟨r, rfl⟩)
      (injectiveDiagComposite (f := id) (fun _ => rfl) hi)
        (CenteredBimod.regular (famAlg id i))) := by
  rw [← famCentered_id (k := k)]
  exact ⟨famHComposite (k := k) (f := id) (g := i) (f₂ := id) (g₂ := id) (jC := id) (jC₂ := i)
    (p := id) (q := i) (p₂ := i) (q₂ := i) (jD := id) (jD₂ := id) (a := id) (b := id)
    (a₂ := i) (b₂ := id) (aQ := id) (bQ := id) (α := id) (β := id) _ _ _ _ _ _ _ _ (fun _ => rfl)
    (isRelativeDeligneKellyProduct_compositeBalanced _ _ _ _ _ _ _ Function.injective_id hi
      fun r _ _ => ⟨r, rfl⟩) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _ _⟩

variable {i} in
include hi in
/-- For an injective map `i : P → S` the families on `P`, from those on `S` to those on `P`
along `i` and the identity, are left adjoint to the same families the other way round; one
composite is the families on `P` along `i` twice, the other the identity 1-morphism. -/
theorem exists_centralAdjunction :
    ∃ h : CentralAdjunction (⊤ : SubBrTens k) (X := ⟨famBr k S, trivial⟩)
        (Y := ⟨famBr k P, trivial⟩) ⟨famAlg i id, trivial⟩ ⟨famAlg id i, trivial⟩,
      h.GF.1 = famAlg i i ∧ h.FG.1 = CentralAlg.regular (famBr k P) := by
  refine ⟨{
    GF := ⟨famAlg i i, trivial⟩
    compGF := injectiveDiagComposite (fun _ => rfl) Function.injective_id
    FG := ⟨famAlg id id, trivial⟩
    compFG := injectiveDiagComposite (fun _ => rfl) hi
    unit := ⟨unitBimod k i, trivial⟩
    counit := ⟨counitBimod k, trivial⟩
    left_zigzag := ?_
    right_zigzag := ?_ }, rfl, regular_eq_famAlg.symm⟩
  · exact ⟨⟨famAlg i id, trivial⟩, injectiveDiagComposite (fun _ => rfl) hi,
      injectiveDiagComposite (fun _ => rfl) Function.injective_id, leftUnitComposite i id hi,
      rightUnitComposite i id, ⟨CenteredBimod.regular _, trivial⟩,
      ⟨CenteredBimod.regular _, trivial⟩, ⟨CenteredBimod.regular _, trivial⟩,
      isAssociatedComposite_centralComposite (j₁ := id) (j₂ := id) (m₂ := id) (m₃ := id)
        (l := id) (r := id) _ _ _ _ _ _ _ _ fun _ => rfl,
      isLeftUnitComposite_leftUnitComposite _ _ hi,
      isRightUnitComposite_rightUnitComposite _ _,
      nonempty_hcomposite_cast_source_left regular_eq_famAlg.symm
        (hcomposite_unit_regular k i hi),
      nonempty_hcomposite_cast_target_right regular_eq_famAlg.symm
        ⟨PrTensorLemmas.hcompositeRegular _⟩,
      ⟨CenteredBimod.Composite.ofLeftAction _⟩,
      ⟨Bicategory.Equivalence.id _, trivial, trivial⟩⟩
  · exact ⟨⟨famAlg id i, trivial⟩, injectiveDiagComposite (fun _ => rfl) hi,
      injectiveDiagComposite (fun _ => rfl) Function.injective_id, rightUnitComposite id i,
      leftUnitComposite id i Function.injective_id, ⟨CenteredBimod.regular _, trivial⟩,
      ⟨CenteredBimod.regular _, trivial⟩, ⟨CenteredBimod.regular _, trivial⟩,
      isAssociatedComposite_centralComposite (j₁ := id) (j₂ := id) (m₂ := id) (m₃ := id)
        (l := id) (r := id) _ _ _ _ _ _ _ _ fun _ => rfl,
      isRightUnitComposite_rightUnitComposite _ _,
      isLeftUnitComposite_leftUnitComposite _ _ _,
      nonempty_hcomposite_cast_source_right regular_eq_famAlg.symm
        (hcomposite_regular_unit k i hi),
      nonempty_hcomposite_cast_target_left regular_eq_famAlg.symm
        ⟨PrTensorLemmas.hcompositeRegular _⟩,
      ⟨CenteredBimod.Composite.ofLeftAction _⟩,
      ⟨Bicategory.Equivalence.id _, trivial, trivial⟩⟩

end Adjunction

end BraidedDualizability.FamilyDual
