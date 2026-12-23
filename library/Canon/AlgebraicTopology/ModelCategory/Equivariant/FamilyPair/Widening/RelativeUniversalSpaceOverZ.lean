import Canon.AlgebraicTopology.ModelCategory.Equivariant.FamilyPair

open CategoryTheory HomotopicalAlgebra

namespace FamilyPair.Widening.RelativeUniversalSpaceOverZ

/-- The integers, written multiplicatively and discrete, acting on themselves by translation. -/
def regularZ : ContAction TopCat.{0} (Multiplicative ℤ) :=
  ⟨⟨TopCat.of (Multiplicative ℤ),
    { toFun := fun g =>
        TopCat.ofHom ⟨fun x : Multiplicative ℤ => g * x, continuous_of_discreteTopology⟩,
      map_one' := TopCat.ext fun x => one_mul (x : Multiplicative ℤ),
      map_mul' := fun g h => TopCat.ext fun x => mul_assoc g h (x : Multiplicative ℤ) }⟩,
    (Action.isContinuous_def _).2
      (show Continuous fun p : Multiplicative ℤ × Multiplicative ℤ => p.1 * p.2 from
        continuous_of_discreteTopology)⟩

/-- The empty space with the (trivial) action of the integers. -/
def emptyZ : ContAction TopCat.{0} (Multiplicative ℤ) :=
  ⟨Action.trivial _ (TopCat.of PEmpty),
    ⟨⟨fun s _ => by convert isOpen_empty; ext ⟨_, x⟩; exact PEmpty.elim x⟩⟩⟩

/-- The map from the empty space to a space with an action of the integers. -/
def fromEmptyZ (X : ContAction TopCat.{0} (Multiplicative ℤ)) : emptyZ ⟶ X :=
  ObjectProperty.homMk ⟨TopCat.ofHom ⟨fun x => PEmpty.elim x, continuous_of_discreteTopology⟩,
    fun _ => TopCat.ext fun x => PEmpty.elim x⟩

/-- The empty space is a universal space for the empty family, under the homotopical structure
written out in the statement (every map a weak equivalence, no map a fibration). -/
theorem isUniversalSpace_emptyZ :
    (letI : CategoryWithWeakEquivalences TopCat.{0} := ⟨⊤⟩
     letI : CategoryWithFibrations TopCat.{0} := ⟨⊥⟩
     ContAction.IsUniversalSpace TopCat.{0} (Multiplicative ℤ) ∅ emptyZ) :=
  ⟨fun X _ _ _ _ => ⟨fromEmptyZ X,
    ObjectProperty.hom_ext _ (Action.hom_ext _ _ (TopCat.ext fun x => PEmpty.elim x))⟩,
    fun _ h => h.elim⟩

/-- The integers acting on themselves by translation are a universal space for `{ℤ}`, under the
homotopical structure written out in the statement (every map a weak equivalence, no map a
fibration: a degenerate structure). -/
theorem isUniversalSpace_regularZ :
    (letI : CategoryWithWeakEquivalences TopCat.{0} := ⟨⊤⟩
     letI : CategoryWithFibrations TopCat.{0} := ⟨⊥⟩
     ContAction.IsUniversalSpace TopCat.{0} (Multiplicative ℤ)
       {(⟨⊤, isClosed_univ⟩ : ClosedSubgroup (Multiplicative ℤ))} regularZ) :=
  ⟨fun _ _ _ hp _ => (hp.1 _ rfl).elim, fun _ _ => trivial⟩

/-- `E({ℤ}, ∅)` for the integers: the unreduced mapping cone of `∅ ⟶ ℤ`, based at its cone point,
formed under the homotopical structure with every map a weak equivalence and no map a fibration. -/
noncomputable def relZ : ContAction.Based (Multiplicative ℤ) :=
  letI : CategoryWithWeakEquivalences TopCat.{0} := ⟨⊤⟩
  letI : CategoryWithFibrations TopCat.{0} := ⟨⊥⟩
  ContAction.relativeUniversalSpace (Set.empty_subset _) isUniversalSpace_emptyZ
    isUniversalSpace_regularZ (fromEmptyZ regularZ)

/-- `E({ℤ}, ∅)` evaluated, toward `ℤ₊`: the points `[y]` of `ℤ` are pairwise distinct in the cone,
and none of them is the basepoint, the cone point of the mapping cone. -/
theorem relZ_points_injective_ne_pt :
    Function.Injective (fun y : Multiplicative ℤ => (Quot.mk _ (.inr (.inr y)) : relZ.right.obj.V))
      ∧ (∀ y : Multiplicative ℤ,
        (Quot.mk _ (.inr (.inr y)) : relZ.right.obj.V) ≠ ContAction.Based.pt relZ) ∧
      ContAction.Based.pt relZ = ContAction.mappingCone.conePoint (fromEmptyZ regularZ) := by
  let φ : relZ.right.obj.V → Option (Multiplicative ℤ) :=
    Quot.lift (Sum.elim (fun _ => none) (Sum.elim (fun p => PEmpty.elim p.1) some))
      (by rintro _ _ (x | ⟨x, y, rfl⟩) <;> exact PEmpty.elim x)
  exact ⟨fun y y' h => Option.some_injective _ (congrArg φ h),
    fun y h => Option.some_ne_none _ (congrArg φ h), rfl⟩

/-- The integers are locally compact, as the definition asks, and not a compact Lie group, as the
source asks (a compact discrete group is finite); and `{ℤ}` is not a family: the trivial subgroup
lies in `ℤ` and is not a member. The last two negate the source's standing assumptions. -/
theorem int_not_compactLie_and_singleton_top_not_family :
    LocallyCompactSpace (Multiplicative ℤ) ∧ ¬ IsCompactLieGroup (Multiplicative ℤ) ∧
      (⊥ : Subgroup (Multiplicative ℤ)) ≤ ⊤ ∧
      (⟨⊥, isClosed_discrete _⟩ : ClosedSubgroup (Multiplicative ℤ)) ∉
        ({⟨⊤, isClosed_univ⟩} : Set (ClosedSubgroup (Multiplicative ℤ))) := by
  refine ⟨inferInstance, fun h => ?_, bot_le, fun h => ?_⟩
  · have := h.1
    have : Finite (Multiplicative ℤ) := finite_of_compact_of_discrete
    have : Infinite (Multiplicative ℤ) := inferInstanceAs (Infinite ℤ)
    exact not_finite (Multiplicative ℤ)
  · exact bot_ne_top (congrArg ClosedSubgroup.toSubgroup (Set.mem_singleton_iff.1 h))

end FamilyPair.Widening.RelativeUniversalSpaceOverZ
