import Canon.AlgebraicTopology.Theta.PointedMapping
import Canon.AlgebraicTopology.Theta.Delooping

universe u

open CategoryTheory Opposite unitInterval

namespace PointedMappingSpaceTests

open CategoryTheory.Theta

variable (n : ℕ)

/-- The pointed map `(Bool, false) → (I, 0)`, `true ↦ t`, of constant pointed presheaves, as a
point of the mapping space.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 3.14, pdf p. 22.

Catalogue: qt-def-space-of-pointed-functors-between-pointed-n-categories. -/
noncomputable def boolToInterval (t : I) :
    pointedMappingSpace (constPointed (n := n) (TopCat.of Bool) false)
      (constPointed (TopCat.of I) 0) :=
  ⟨{ app _ := TopCat.ofHom ⟨fun b => cond b t 0, continuous_of_discreteTopology⟩
     naturality _ _ _ := rfl }, rfl⟩

/-- `t ↦ boolToInterval t` is a continuous path in `Map_{∗/}((Bool, false), (I, 0))`.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 3.14, pdf p. 22.

Catalogue: qt-def-space-of-pointed-functors-between-pointed-n-categories. -/
theorem continuous_boolToInterval : Continuous (boolToInterval n) := by
  refine (continuous_to_pointedMappingSpace_iff _).2 fun T => ?_
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous fun p : I × Bool => cond p.2 p.1 0
  refine continuous_prod_of_discrete_right.2 fun b => ?_
  cases b
  · exact continuous_const
  · exact continuous_id

/-- Evaluation at `true` sends `boolToInterval t` to `t`: the path is not constant.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 3.14, pdf p. 22.

Catalogue: qt-def-space-of-pointed-functors-between-pointed-n-categories. -/
theorem pointedMapEval_boolToInterval (t : I) :
    pointedMapEval _ _ (op (cell n 0 (Nat.zero_le n))) true (boolToInterval n t) = t :=
  rfl

/-- The topology of `Map_{∗/}((Bool, false), (I, 0))` is not discrete (a reading that takes the
bare set of pointed functors, or its homotopy classes, fails this).
See more: Ayala–Francis, The cobordism hypothesis, Theorem 3.14, pdf p. 22.
Catalogue: qt-def-space-of-pointed-functors-between-pointed-n-categories. -/
theorem not_discreteTopology :
    ¬ DiscreteTopology (pointedMappingSpace (constPointed (n := n) (TopCat.of Bool) false)
      (constPointed (TopCat.of I) 0)) := by
  intro h
  have e := PreconnectedSpace.constant inferInstance (continuous_boolToInterval n)
    (x := 0) (y := 1)
  have e' := congrArg (pointedMapEval _ _ (op (cell n 0 (Nat.zero_le n))) true) e
  rw [pointedMapEval_boolToInterval, pointedMapEval_boolToInterval] at e'
  exact zero_ne_one (congrArg Subtype.val e')

/-- Evaluation at the non-base point `true` of `Map_{∗/}((Bool, false), (I, 0)) → I` is onto,
while evaluation at the base point `false` is constant at `0` (an unpointed reading would make
both onto).
See more: Ayala–Francis, The cobordism hypothesis, Theorem 3.14, pdf p. 22.
Catalogue: qt-def-space-of-pointed-functors-between-pointed-n-categories. -/
theorem pointedMapEval_true_surjective_false_const :
    Function.Surjective
        (pointedMapEval (constPointed (n := n) (TopCat.of Bool) false)
          (constPointed (TopCat.of I) 0) (op (cell n 0 (Nat.zero_le n))) true) ∧
      ∀ f, pointedMapEval (constPointed (n := n) (TopCat.of Bool) false)
          (constPointed (TopCat.of I) 0) (op (cell n 0 (Nat.zero_le n))) false f = (0 : I) :=
  ⟨fun t => ⟨boolToInterval n t, pointedMapEval_boolToInterval n t⟩,
    fun f => pointedMapEval_basepoint _ _ f⟩

/-- Evaluation into `kEnd` at `k = 0` (where `0End_Q(y) ≃ Q(c_0)`, the space of objects): on the
morphism coordinate, `ev_true : Map_{∗/}((Bool, false), (I, 0)) → I` is onto, while `ev_false`,
at the base point, is constant at `0`.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 3.14, pdf p. 22.
Catalogue: qt-def-space-of-pointed-functors-between-pointed-n-categories. -/
theorem pointedMapEvalEnd_zero :
    Function.Surjective (fun f => (pointedMapEvalEnd (constPointed (n := n) (TopCat.of Bool) false)
        (constPointed (TopCat.of I) 0) 0 (Nat.zero_le n) true rfl f).1.2.1) ∧
      ∀ f, (pointedMapEvalEnd (constPointed (n := n) (TopCat.of Bool) false)
        (constPointed (TopCat.of I) 0) 0 (Nat.zero_le n) false rfl f).1.2.1 = (0 : I) :=
  ⟨fun t => ⟨boolToInterval n t, rfl⟩, fun f => pointedMapEval_basepoint _ _ f⟩

/-- A natural transformation `(Bool, false) → (Bool, false)` of constant presheaves whose every
component is the constant map at `true` is natural but not pointed: it is no point of `Map_{∗/}`.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 3.14, pdf p. 22.
Catalogue: qt-def-space-of-pointed-functors-between-pointed-n-categories. -/
theorem no_pointed_map_constant_true :
    ¬ ∃ f : pointedMappingSpace (constPointed (n := n) (TopCat.of Bool) false)
        (constPointed (TopCat.of Bool) false),
      ∀ T, pointedMapComponents _ _ f T = ContinuousMap.const _ true := by
  rintro ⟨f, hf⟩
  have h1 := pointedMapEval_basepoint _ _ f
  have h2 := congrArg (fun g => g false) (hf (op (cell n 0 (Nat.zero_le n))))
  change pointedMapComponents _ _ f _ false = false at h1
  change pointedMapComponents _ _ f _ false = true at h2
  exact Bool.false_ne_true (h1.symm.trans h2)

/-- Pointed maps into the point `(∗, ∗)`: `Map_{∗/}(P, ∗)` has exactly one point.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 3.14, pdf p. 22.
Catalogue: qt-def-space-of-pointed-functors-between-pointed-n-categories. -/
theorem pointedMappingSpace_to_point_unique (P : PointedPresheaf.{0} n) :
    Nonempty (pointedMappingSpace P (constPointed (TopCat.of PUnit) PUnit.unit)) ∧
      Subsingleton (pointedMappingSpace P (constPointed (TopCat.of PUnit) PUnit.unit)) :=
  ⟨⟨⟨{ app _ := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
       naturality _ _ _ := rfl }, rfl⟩⟩,
    ⟨fun _ _ => pointedMapComponents_injective _ _ (funext fun _ =>
      ContinuousMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _)⟩⟩

end PointedMappingSpaceTests
