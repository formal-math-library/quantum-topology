/-
The tensor product of a square-zero extension is cocontinuous in each variable.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SquareZero.Tensor

/-!
# A square-zero extension is a tensor category in `Pr k`

The sum of two objects is left adjoint to the diagonal of the pairs, so tensoring with a pair is
linear and cocontinuous.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory MonoidalRightAction

noncomputable section

namespace FactorizationHomology.Bridge.SquareZero

variable {k : Type w} [CommRing k] {A M : Pr.{w, v, u} k}

variable (M) in
/-- The sum of a pair of objects. -/
@[simps]
def sumFunctor : SquareZero M M ⥤ M.carrier where
  obj X := X.fst ⊞ X.snd
  map f := biprod.map f.fst f.snd
  map_id _ := biprod.hom_ext' _ _ (by simp) (by simp)
  map_comp _ _ := biprod.hom_ext' _ _ (by simp) (by simp)

variable (M) in
/-- The diagonal of the pairs. -/
def diagFunctor : M.carrier ⥤ SquareZero M M :=
  lift (𝟭 M.carrier) (𝟭 M.carrier)

variable (M) in
/-- The sum is left adjoint to the diagonal. -/
def sumAdjunction : sumFunctor M ⊣ diagFunctor M :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := fun f => ⟨biprod.inl ≫ f, biprod.inr ≫ f⟩
          invFun := fun g => biprod.desc g.fst g.snd
          left_inv := fun _ => biprod.hom_ext' _ _ (biprod.inl_desc _ _) (biprod.inr_desc _ _)
          right_inv := fun _ => hom_ext (biprod.inl_desc _ _) (biprod.inr_desc _ _) }
      homEquiv_naturality_left_symm := fun f g => by
        change biprod.desc (f.fst ≫ g.fst) (f.snd ≫ g.snd) =
          biprod.map f.fst f.snd ≫ biprod.desc g.fst g.snd
        exact biprod.hom_ext' _ _
          ((biprod.inl_desc _ _).trans ((congrArg (f.fst ≫ ·) (biprod.inl_desc _ _).symm).trans
            (biprod.inl_map_assoc _ _ _).symm))
          ((biprod.inr_desc _ _).trans ((congrArg (f.snd ≫ ·) (biprod.inr_desc _ _).symm).trans
            (biprod.inr_map_assoc _ _ _).symm))
      homEquiv_naturality_right := fun _ _ =>
        hom_ext (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm }

instance : PreservesColimitsOfSize.{v, v} (sumFunctor M) :=
  (sumAdjunction M).leftAdjoint_preservesColimits

variable [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [Pr.IsTensorCategory k A]
  [MonoidalRightAction A.carrier M.carrier] [Pr.IsRightModuleCategory k A M]

omit [BraidedCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
  [Pr.IsRightModuleCategory k A M] in
theorem preservesColimits_tensorLeft_part (a : A.carrier) :
    PreservesColimitsOfSize.{v, v} (tensorLeft a) ∧
      PreservesColimitsOfSize.{v, v} (tensorRight a) :=
  ⟨((Pr.IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A)).1 a).choose_spec.2,
    ((Pr.IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A)).2 a).choose_spec.2⟩

omit [BraidedCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
  [Pr.IsRightModuleCategory k A M] in
theorem linear_tensor (a : A.carrier) :
    (∀ {x y : A.carrier} (f : x ⟶ y) (r : k), a ◁ (r • f) = r • a ◁ f) ∧
      ∀ {x y : A.carrier} (f : x ⟶ y) (r : k), (r • f) ▷ a = r • f ▷ a :=
  have h := Pr.IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A)
  ⟨fun f r => ((h.1 a).choose_spec.1).map_smul f r,
    fun f r => ((h.2 a).choose_spec.1).map_smul f r⟩

omit [BraidedCategory A.carrier] in
theorem actionHomRight_add (m : M.carrier) {a b : A.carrier} (f g : a ⟶ b) :
    m ⊴ᵣ (f + g) = m ⊴ᵣ f + m ⊴ᵣ g :=
  (actionLeft A.carrier m).map_add

omit [BraidedCategory A.carrier] in
theorem linear_action (m : M.carrier) (a : A.carrier) :
    (∀ {x y : A.carrier} (f : x ⟶ y) (r : k), m ⊴ᵣ (r • f) = r • m ⊴ᵣ f) ∧
      ∀ {x y : M.carrier} (f : x ⟶ y) (r : k), (r • f) ⊵ᵣ a = r • f ⊵ᵣ a :=
  have h := Pr.IsRightModuleCategory.isBilinearCocontinuous_rightAction (k := k) (A := A) (M := M)
  ⟨fun f r => ((h.1 m).choose_spec.1).map_smul f r,
    fun f r => ((h.2 a).choose_spec.1).map_smul f r⟩

instance preservesColimitsOfSize_actionLeft (m : M.carrier) :
    PreservesColimitsOfSize.{v, v} (actionLeft A.carrier m) :=
  ((Pr.IsRightModuleCategory.isBilinearCocontinuous_rightAction (k := k) (A := A) (M := M)).1
    m).choose_spec.2

instance preservesColimitsOfSize_actionRight (a : A.carrier) :
    PreservesColimitsOfSize.{v, v} (actionRight M.carrier a) :=
  ((Pr.IsRightModuleCategory.isBilinearCocontinuous_rightAction (k := k) (A := A) (M := M)).2
    a).choose_spec.2

/-- Tensoring with a pair on the left preserves colimits. -/
theorem preservesColimits_tensorLeft (X : SquareZero A M) :
    PreservesColimitsOfSize.{v, v} (tensorLeft X) := by
  have := (preservesColimits_tensorLeft_part (k := k) X.fst).1
  let F := fstFunctor A M ⋙ actionLeft A.carrier X.snd
  let G := sndFunctor A M ⋙ actionRight M.carrier X.fst
  have : PreservesColimitsOfSize.{v, v} (lift F G ⋙ fstFunctor M M) :=
    show PreservesColimitsOfSize.{v, v} F from inferInstance
  have : PreservesColimitsOfSize.{v, v} (lift F G ⋙ sndFunctor M M) :=
    show PreservesColimitsOfSize.{v, v} G from inferInstance
  have := preservesColimitsOfSize_of_parts (lift F G)
  have : PreservesColimitsOfSize.{v, v} (tensorLeft X ⋙ fstFunctor A M) :=
    show PreservesColimitsOfSize.{v, v} (fstFunctor A M ⋙ tensorLeft X.fst) from inferInstance
  have : PreservesColimitsOfSize.{v, v} (tensorLeft X ⋙ sndFunctor A M) :=
    preservesColimits_of_natIso (show lift F G ⋙ sumFunctor M ≅ tensorLeft X ⋙ sndFunctor A M from
      NatIso.ofComponents (fun _ => Iso.refl _)
        fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
  exact preservesColimitsOfSize_of_parts (tensorLeft X)

/-- Tensoring with a pair on the right preserves colimits. -/
theorem preservesColimits_tensorRight (X : SquareZero A M) :
    PreservesColimitsOfSize.{v, v} (tensorRight X) := by
  have := (preservesColimits_tensorLeft_part (k := k) X.fst).2
  let F := sndFunctor A M ⋙ actionRight M.carrier X.fst
  let G := fstFunctor A M ⋙ actionLeft A.carrier X.snd
  have : PreservesColimitsOfSize.{v, v} (lift F G ⋙ fstFunctor M M) :=
    show PreservesColimitsOfSize.{v, v} F from inferInstance
  have : PreservesColimitsOfSize.{v, v} (lift F G ⋙ sndFunctor M M) :=
    show PreservesColimitsOfSize.{v, v} G from inferInstance
  have := preservesColimitsOfSize_of_parts (lift F G)
  have : PreservesColimitsOfSize.{v, v} (tensorRight X ⋙ fstFunctor A M) :=
    show PreservesColimitsOfSize.{v, v} (fstFunctor A M ⋙ tensorRight X.fst) from inferInstance
  have : PreservesColimitsOfSize.{v, v} (tensorRight X ⋙ sndFunctor A M) :=
    preservesColimits_of_natIso (show lift F G ⋙ sumFunctor M ≅ tensorRight X ⋙ sndFunctor A M from
      NatIso.ofComponents (fun _ => Iso.refl _)
        fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
  exact preservesColimitsOfSize_of_parts (tensorRight X)

section Linearity

variable (X : SquareZero A M) {Y Z : SquareZero A M} (f g : Y ⟶ Z) (r : k)

theorem whiskerLeft_add : X ◁ (f + g) = X ◁ f + X ◁ g :=
  hom_ext (MonoidalPreadditive.whiskerLeft_add (X := X.fst) f.fst g.fst)
    (biprod.hom_ext' _ _
      (by simp [actionHomRight_add, Preadditive.comp_add])
      (by simp [add_actionHomLeft, Preadditive.comp_add]))

theorem add_whiskerRight : (f + g) ▷ X = f ▷ X + g ▷ X :=
  hom_ext (MonoidalPreadditive.add_whiskerRight (X := X.fst) f.fst g.fst)
    (biprod.hom_ext' _ _
      (by simp [add_actionHomLeft, Preadditive.comp_add])
      (by simp [actionHomRight_add, Preadditive.comp_add]))

theorem whiskerLeft_smul : X ◁ (r • f) = r • X ◁ f :=
  hom_ext ((linear_tensor (k := k) X.fst).1 f.fst r)
    (biprod.hom_ext' _ _
      (by simp [(linear_action (k := k) X.snd X.fst).1])
      (by simp [(linear_action (k := k) X.snd X.fst).2]))

theorem smul_whiskerRight : (r • f) ▷ X = r • f ▷ X :=
  hom_ext ((linear_tensor (k := k) X.fst).2 f.fst r)
    (biprod.hom_ext' _ _
      (by simp [(linear_action (k := k) X.snd X.fst).2])
      (by simp [(linear_action (k := k) X.snd X.fst).1]))

end Linearity

/-- The square-zero extension is a tensor category in `Pr k`. -/
instance isTensorCategory : Pr.IsTensorCategory k (pr A M) where
  isBilinearCocontinuous_tensor :=
    ⟨fun X => ⟨⟨fun {_ _ f g} => whiskerLeft_add X f g⟩,
        ⟨fun f r => whiskerLeft_smul X f r⟩, preservesColimits_tensorLeft X⟩,
      fun X => ⟨⟨fun {_ _ f g} => add_whiskerRight X f g⟩,
        ⟨fun f r => smul_whiskerRight X f r⟩, preservesColimits_tensorRight X⟩⟩

/-- The square-zero extension is monoidal preadditive. -/
instance monoidalPreadditive : MonoidalPreadditive (SquareZero A M) :=
  monoidalPreadditive_part (A := pr A M)

end FactorizationHomology.Bridge.SquareZero
