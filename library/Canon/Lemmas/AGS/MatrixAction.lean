import Canon.Lemmas.AGS.DualEval
import Canon.Lemmas.CoendAlgebra.Closed
import Canon.Lemmas.CoendAlgebra.Crossing

/-!
# Actions of the coend and natural families of operators

A map `act : F ⊗ W ⟶ W'` out of the coend `F` is the same as a family of maps
`φ V : V ⊗ W ⟶ V ⊗ W'` natural in `V`, the operator of the matrix `ι_V`.  It is an action of the
algebra `F` when the family is multiplicative in `V`.  Two actions satisfy an exchange relation
along a crossing when the corresponding operators do.

## Main results

* `AGS.IsActionFamily`: natural multiplicative families.
* `AGS.exists_action_of_natural`, `AGS.natural_matrixOperator`: the correspondence.
* `AGS.IsActionFamily.mul_comp`, `AGS.IsActionFamily.one_comp`: the laws of an action.
* `AGS.exchange_of_crossing`: the exchange relation of two actions from that of the operators.
* `AGS.IsActionFamily.isIso`: the members of a multiplicative family are invertible.
-/

open CategoryTheory MonoidalCategory CategoryTheory.BraidedCategory

namespace AGS

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The operator on `V ⊗ W` of a matrix at `V` with entries in an object that acts. -/
def matrixOperator {A W W' : C} (act : A ⊗ W ⟶ W') {V : C} [HasRightDual V]
    (x : (Vᘁ : C) ⊗ V ⟶ A) : V ⊗ W ⟶ V ⊗ W' :=
  tensorLeftHomEquiv (V ⊗ W) V (Vᘁ : C) W' ((α_ (Vᘁ : C) V W).inv ≫ x ▷ W ≫ act)

/-- The operator of a matrix, evaluated, is the matrix acting. -/
theorem dualEval_matrixOperator {A W W' : C} (act : A ⊗ W ⟶ W') {V : C} [HasRightDual V]
    (x : (Vᘁ : C) ⊗ V ⟶ A) :
    dualEval V (matrixOperator act x) = (α_ (Vᘁ : C) V W).inv ≫ x ▷ W ≫ act :=
  Equiv.symm_apply_apply _ _

/-- The action of a matrix is read off its operator. -/
theorem whiskerRight_comp_eq {A W W' : C} (act : A ⊗ W ⟶ W') {V : C} [HasRightDual V]
    (x : (Vᘁ : C) ⊗ V ⟶ A) :
    x ▷ W ≫ act = (α_ (Vᘁ : C) V W).hom ≫ dualEval V (matrixOperator act x) := by
  rw [dualEval_matrixOperator, Iso.hom_inv_id_assoc]

/-- A map is the operator of a matrix as soon as its evaluation is the action. -/
theorem matrixOperator_eq {A W W' : C} (act : A ⊗ W ⟶ W') {V : C} [HasRightDual V]
    (x : (Vᘁ : C) ⊗ V ⟶ A) {φ : V ⊗ W ⟶ V ⊗ W'}
    (h : x ▷ W ≫ act = (α_ (Vᘁ : C) V W).hom ≫ dualEval V φ) : matrixOperator act x = φ := by
  apply dualEval_injective
  rw [dualEval_matrixOperator, h, Iso.inv_hom_id_assoc]

variable [BraidedCategory C]

/-- A family of maps `V ⊗ W ⟶ V ⊗ W`, natural in `V`, in which a tensor product `U ⊗ V` acts by
the map of `V` and then that of `U` carried past `V`, and the unit acts trivially. -/
structure IsActionFamily {W : C} (φ : ∀ V : C, V ⊗ W ⟶ V ⊗ W) : Prop where
  /-- The family is natural. -/
  natural : ∀ {V V' : C} (f : V ⟶ V'), f ▷ W ≫ φ V' = φ V ≫ f ▷ W
  /-- A tensor product acts through its factors. -/
  tensor : ∀ U V : C,
    φ (U ⊗ V) = (α_ U V W).hom ≫ (U ◁ φ V ≫ conjLeft V (φ U)) ≫ (α_ U V W).inv
  /-- The unit acts trivially. -/
  unit : φ (𝟙_ C) = 𝟙 _

/-- The operators of an action at the two duals of one object, or at two objects, commute with
maps between them. -/
theorem natural_matrixOperator (F : CoendAlgebra C) {W W' : C} (act : F.X ⊗ W ⟶ W') {V V' : C}
    [HasRightDual V] [HasRightDual V'] (f : V ⟶ V') :
    f ▷ W ≫ matrixOperator act (F.ι V') = matrixOperator act (F.ι V) ≫ f ▷ W' := by
  apply dualEval_injective
  rw [← whiskerLeft_dualEval, ← dualEval_mate, dualEval_matrixOperator, dualEval_matrixOperator,
    associator_inv_naturality_middle_assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, F.dinatural]

variable (F : CoendAlgebra C)

section Closed

variable [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- A natural family of maps `V ⊗ W ⟶ V ⊗ W'` is the family of operators of exactly one map
`F ⊗ W ⟶ W'`. -/
theorem exists_action_of_natural {W W' : C} (φ : ∀ V : C, V ⊗ W ⟶ V ⊗ W')
    (hφ : ∀ {V V' : C} (f : V ⟶ V'), f ▷ W ≫ φ V' = φ V ≫ f ▷ W') :
    ∃ act : F.X ⊗ W ⟶ W', ∀ (V : C) [HasRightDual V],
      F.ι V ▷ W ≫ act = (α_ (Vᘁ : C) V W).hom ≫ dualEval V (φ V) := by
  refine F.exists_desc_whiskerRight W (fun V _ => (α_ (Vᘁ : C) V W).hom ≫ dualEval V (φ V))
    fun V V' _ _ f => ?_
  rw [associator_naturality_left_assoc, associator_naturality_middle_assoc, dualEval_mate,
    whiskerLeft_dualEval, hφ]

/-- Maps out of `(F ⊗ F) ⊗ W` are determined by their restrictions along two legs. -/
theorem tensor_whiskerRight_hom_ext {W M : C} {f g : (F.X ⊗ F.X) ⊗ W ⟶ M}
    (h : ∀ (U V : C) [HasRightDual U] [HasRightDual V],
      (F.ι U ⊗ₘ F.ι V) ▷ W ≫ f = (F.ι U ⊗ₘ F.ι V) ▷ W ≫ g) : f = g := by
  rw [← cancel_epi (α_ F.X F.X W).inv]
  refine F.whiskerRight_hom_ext _ fun U _ => ?_
  rw [← cancel_epi (α_ ((Uᘁ : C) ⊗ U) F.X W).hom,
    ← cancel_epi ((β_ F.X ((Uᘁ : C) ⊗ U)).hom ▷ W), ← cancel_epi (α_ F.X ((Uᘁ : C) ⊗ U) W).inv]
  refine F.whiskerRight_hom_ext _ fun V _ => ?_
  have key : ∀ k : (F.X ⊗ F.X) ⊗ W ⟶ M,
      F.ι V ▷ (((Uᘁ : C) ⊗ U) ⊗ W) ≫ (α_ F.X ((Uᘁ : C) ⊗ U) W).inv ≫
          (β_ F.X ((Uᘁ : C) ⊗ U)).hom ▷ W ≫ (α_ ((Uᘁ : C) ⊗ U) F.X W).hom ≫
          F.ι U ▷ (F.X ⊗ W) ≫ (α_ F.X F.X W).inv ≫ k =
        (α_ _ _ W).inv ≫ (β_ ((Vᘁ : C) ⊗ V) ((Uᘁ : C) ⊗ U)).hom ▷ W ≫
          (F.ι U ⊗ₘ F.ι V) ▷ W ≫ k := fun k => by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
      braiding_naturality_left, comp_whiskerRight_assoc, ← associator_naturality_left_assoc,
      Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc (_ ◁ F.ι V),
      ← MonoidalCategory.tensorHom_def']
  rw [key, key, h U V]

end Closed

variable {F}

/-- The rebracketing of two pairs of legs in front of an object. -/
abbrev legBracket (U V W : C) [HasRightDual U] [HasRightDual V] :
    (((Uᘁ : C) ⊗ U) ⊗ ((Vᘁ : C) ⊗ V)) ⊗ W ⟶ (Uᘁ : C) ⊗ (U ⊗ ((Vᘁ : C) ⊗ (V ⊗ W))) :=
  (α_ _ _ _).hom ≫ ((Uᘁ : C) ⊗ U) ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).hom

omit [BraidedCategory C] in
/-- Two maps in succession on a pair of matrices. -/
theorem tensorHom_whiskerRight_comp {A B X Y W W₁ W₂ : C} (x : X ⟶ A) (y : Y ⟶ B)
    (f : B ⊗ W ⟶ W₁) (f' : A ⊗ W₁ ⟶ W₂) :
    (x ⊗ₘ y) ▷ W ≫ (α_ A B W).hom ≫ A ◁ f ≫ f' =
      (α_ X Y W).hom ≫ X ◁ (y ▷ W ≫ f) ≫ x ▷ W₁ ≫ f' := by
  rw [MonoidalCategory.tensorHom_def', comp_whiskerRight_assoc,
    associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_naturality_middle_assoc, MonoidalCategory.whiskerLeft_comp_assoc]

/-- Two actions in succession, on a pair of legs. -/
theorem leg_comp_leg {W W₁ W₂ : C} {a : F.X ⊗ W ⟶ W₁} {b : F.X ⊗ W₁ ⟶ W₂} (U V : C)
    [HasRightDual U] [HasRightDual V] :
    (F.ι U ⊗ₘ F.ι V) ▷ W ≫ (α_ F.X F.X W).hom ≫ F.X ◁ a ≫ b =
      legBracket U V W ≫ (legShuffle U V (V ⊗ W)).hom ≫
        dualEval V (dualEval U (U ◁ matrixOperator a (F.ι V) ≫
          conjLeft V (matrixOperator b (F.ι U)))) := by
  rw [← whiskerLeft_dualEval_comp_dualEval, tensorHom_whiskerRight_comp, whiskerRight_comp_eq a,
    whiskerRight_comp_eq b]
  simp only [legBracket, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

/-- The crossing braid on two pairs of legs, up to its last step, is the shuffle. -/
theorem coendBraid_eq_legShuffle (U V W : C) [HasRightDual U] [HasRightDual V] :
    coendBraid (Uᘁ : C) U (Vᘁ : C) V ▷ W ≫ (α_ _ _ W).hom ≫
        ((Vᘁ : C) ⊗ (Uᘁ : C)) ◁ (α_ U V W).hom ≫ (α_ (Vᘁ : C) (Uᘁ : C) _).hom =
      legBracket U V W ≫ (legShuffle U V (V ⊗ W)).hom := by
  simp only [coendBraid, legBracket, legShuffle, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom]
  monoidal

namespace IsActionFamily

variable {W : C} {φ : ∀ V : C, V ⊗ W ⟶ V ⊗ W} {act : F.X ⊗ W ⟶ W}
  (hφ : IsActionFamily φ)
  (hact : ∀ (V : C) [HasRightDual V],
    F.ι V ▷ W ≫ act = (α_ (Vᘁ : C) V W).hom ≫ dualEval V (φ V))

include hφ hact

/-- The map of a multiplicative family respects the product of `F`. -/
theorem mul_comp [∀ X : C, (tensorLeft X).IsLeftAdjoint] :
    F.mul ▷ W ≫ act = (α_ F.X F.X W).hom ≫ F.X ◁ act ≫ act := by
  refine tensor_whiskerRight_hom_ext F fun U V _ _ => ?_
  rw [leg_comp_leg, matrixOperator_eq act _ (hact U), matrixOperator_eq act _ (hact V),
    ← comp_whiskerRight_assoc, F.mul_ι]
  erw [comp_whiskerRight, Category.assoc, @hact (U ⊗ V) hasRightDualTensor, hφ.tensor U V]
  erw [← whiskerLeft_dualEval, dualEval_tensor]
  have key := congrArg (fun k => k ≫ dualEval V (dualEval U (U ◁ φ V ≫ conjLeft V (φ U))))
    (coendBraid_eq_legShuffle U V W)
  simp only [legBracket, Category.assoc] at key ⊢
  exact key

/-- The map of a multiplicative family respects the unit of `F`. -/
theorem one_comp : F.one ▷ W ≫ act = (λ_ W).hom := by
  rw [F.one_eq, comp_whiskerRight_assoc, hact, hφ.unit, dualEval_eq]
  have e : ε_ (𝟙_ C) ((𝟙_ C)ᘁ : C) = (ρ_ (𝟙_ C)).hom := rfl
  erw [e]
  monoidal

end IsActionFamily

/-- The crossing of two pairs of legs whose inner two strands cross by `e`. -/
abbrev innerCrossing {a b c d : C} (e : a ⊗ d ⟶ d ⊗ a) :
    (a ⊗ b) ⊗ (c ⊗ d) ⟶ (c ⊗ d) ⊗ (a ⊗ b) :=
  tensorμ a b c d ≫ ((β_ a c).hom ⊗ₘ (β_ b d).hom) ≫ (α_ c a (d ⊗ b)).hom ≫
    c ◁ (α_ a d b).inv ≫ c ◁ (e ▷ b) ≫ c ◁ (α_ d a b).hom ≫ (α_ c d (a ⊗ b)).inv

/-- The linked braid is the crossing whose inner strands cross by the inverse braiding. -/
theorem linkedBraid_eq_innerCrossing (a b c d : C) :
    (linkedBraid a b c d).hom = innerCrossing (β_ d a).inv := by
  simp only [linkedBraid, innerCrossing, tensorδ]

/-- The braiding of two pairs is the crossing whose inner strands cross by the braiding. -/
theorem braiding_eq_innerCrossing (a b c d : C) :
    (β_ (a ⊗ b) (c ⊗ d)).hom = innerCrossing (β_ a d).hom := by
  rw [braiding_tensor_tensor]
  simp only [innerCrossing]
  conv_lhs => rw [tensorμ, tensorμ]
  simp only [tensorμ, Category.assoc]

/-- **The exchange relation of two actions.** If the operators of `a` and `b` satisfy
`U ◁ a_V ; b_U = b_U ; q ; U ◁ a_V`, with `b_U` carried past `V`, then `b` passes `a` along a
crossing whose legs are braids in which the inner strands cross by an `e` matching `q`. -/
theorem exchange_of_crossing [∀ X : C, (tensorLeft X).IsLeftAdjoint] {W : C}
    (a b : F.X ⊗ W ⟶ W) (c : F.X ⊗ F.X ⟶ F.X ⊗ F.X)
    (e : ∀ (U V : C) [HasRightDual U] [HasRightDual V], (Uᘁ : C) ⊗ V ⟶ V ⊗ (Uᘁ : C))
    (q : ∀ U V : C, U ⊗ V ⟶ U ⊗ V)
    (hc : ∀ (U V : C) [HasRightDual U] [HasRightDual V],
      (F.ι U ⊗ₘ F.ι V) ≫ c = innerCrossing (e U V) ≫ (F.ι V ⊗ₘ F.ι U))
    (he : ∀ (U V : C) [HasRightDual U] [HasRightDual V],
      𝟙 _ ⊗≫ e U V ▷ U ⊗≫ V ◁ ε_ U (Uᘁ : C) ⊗≫ 𝟙 V =
        (Uᘁ : C) ◁ ((β_ U V).inv ≫ q U V) ⊗≫ ε_ U (Uᘁ : C) ▷ V ⊗≫ 𝟙 V)
    (h : ∀ (U V : C) [HasRightDual U] [HasRightDual V],
      U ◁ matrixOperator a (F.ι V) ≫ conjLeft V (matrixOperator b (F.ι U)) =
        conjLeft V (matrixOperator b (F.ι U)) ≫ (α_ U V W).inv ≫ q U V ▷ W ≫ (α_ U V W).hom ≫
          U ◁ matrixOperator a (F.ι V)) :
    (α_ F.X F.X W).hom ≫ F.X ◁ a ≫ b =
      c ▷ W ≫ (α_ F.X F.X W).hom ≫ F.X ◁ b ≫ a := by
  refine tensor_whiskerRight_hom_ext F fun U V _ _ => ?_
  rw [leg_comp_leg, h, ← comp_whiskerRight_assoc, hc, comp_whiskerRight_assoc,
    tensorHom_whiskerRight_comp, whiskerRight_comp_eq b, whiskerRight_comp_eq a]
  generalize matrixOperator a (F.ι V) = g
  generalize matrixOperator b (F.ι U) = k
  have hU : dualEval U (conjLeft V k ≫ (α_ U V W).inv ≫ q U V ▷ W ≫ (α_ U V W).hom ≫ U ◁ g) =
      ((Uᘁ : C) ◁ ((α_ U V W).inv ≫ (β_ U V).hom ▷ W ≫ (α_ V U W).hom ≫ V ◁ k) ⊗≫
        (e U V ▷ U ⊗≫ V ◁ ε_ U (Uᘁ : C) ⊗≫ 𝟙 V) ▷ W ⊗≫ g) := by
    calc _ = (Uᘁ : C) ◁ ((α_ U V W).inv ≫ (β_ U V).hom ▷ W ≫ (α_ V U W).hom ≫ V ◁ k) ⊗≫
          ((Uᘁ : C) ◁ ((β_ U V).inv ≫ q U V) ⊗≫ ε_ U (Uᘁ : C) ▷ V ⊗≫ 𝟙 V) ▷ W ⊗≫ g := by
          rw [show conjLeft V k ≫ (α_ U V W).inv ≫ q U V ▷ W ≫ (α_ U V W).hom ≫ U ◁ g =
              (conjLeft V k ≫ (α_ U V W).inv ≫ q U V ▷ W ≫ (α_ U V W).hom) ≫ U ◁ g by
            simp only [Category.assoc], ← dualEval_comp]
          simp only [dualEval_eq, conjLeft]
          monoidal
      _ = _ := by rw [← he]; monoidal
  rw [hU]
  simp only [legBracket, legShuffle, innerCrossing, dualEval_eq, tensorμ, Iso.trans_hom,
    Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  calc _ = 𝟙 _ ⊗≫ (β_ ((Uᘁ : C) ⊗ U) (Vᘁ : C)).hom ▷ (V ⊗ W) ⊗≫
        (Vᘁ : C) ◁ (Uᘁ : C) ◁ (β_ U V).hom ▷ W ⊗≫
        (Vᘁ : C) ◁ (((Uᘁ : C) ⊗ V) ◁ k ≫ e U V ▷ (U ⊗ W)) ⊗≫
        (Vᘁ : C) ◁ V ◁ ε_ U (Uᘁ : C) ▷ W ⊗≫ (Vᘁ : C) ◁ g ⊗≫
        ε_ V (Vᘁ : C) ▷ W ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [whisker_exchange, braiding_tensor_left_hom (Uᘁ : C) U (Vᘁ : C)]
      simp only [MonoidalCategory.tensorHom_def]
      monoidal

end AGS
