import Canon.HigherFusion.FusionTwo.EndMonoidal
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Canon.Lemmas.TopologicalTheories.Fusion.OppositeEnd.Coherence
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Fusion
import Canon.Lemmas.HigherFusion.FusionTwo.Module.LinearEndModels
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.LinearisedMonoidal
import Canon.Lemmas.HigherFusion.FusionTwo.RegularModule

/-!
# Tests of the monoidal 2-category of module endofunctors

Translations by permutations multiply in the order of the factors, so the tensor product is not
symmetric; composition in the other order is its monoidal opposite. The unit changes nothing, and
the associator and the unitors have identity components. At the unit the pentagonator and the
2-unitors are coherence isomorphisms, not their opposites.
The tensor product of two transformations shows the order in the skew sum, and it is linear in
either modification. On the regular module a value at the unit determines an endofunctor on objects,
and evaluation there takes the tensor product to that of `C` in the same order, up to equivalence.
For the linearisation of any monoidal category over the field with two elements this is a monoidal
equivalence of linear 2-categories from `End` to the linearisation itself.
-/

namespace HigherFusion.EndMonoidalSanity

open CategoryTheory Bicategory LinearEndModels ChaoticEndo CategoryTheory.Linearisation
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

attribute [local instance] fact_prime_two subsingleton_units_two skewPreadditive skewLinear

universe w w₁ v₁ u₁ w₂ v₂ u₂

/-- Tensoring translations multiplies the permutations in order. -/
theorem tensorObj_shift (σ τ π : S₃) :
    ((LinearModuleEnd.monoidal (ZMod 2) permModule).tensorObj (shift σ) (shift τ)).1.obj
      ⟨⟨π⟩⟩ = ⟨⟨π * σ * τ⟩⟩ :=
  rfl

/-- The tensor product is not symmetric on objects. -/
theorem tensorObj_shift_ne :
    (LinearModuleEnd.monoidal (ZMod 2) permModule).tensorObj
        (shift (Equiv.swap 0 1)) (shift (Equiv.swap 1 2)) ≠
      (LinearModuleEnd.monoidal (ZMod 2) permModule).tensorObj
        (shift (Equiv.swap 1 2)) (shift (Equiv.swap 0 1)) := by
  intro h
  exact absurd
    (congrArg (fun F : LinearModuleEnd (ZMod 2) permModule =>
      (F.1.obj ⟨⟨(1 : S₃)⟩⟩).as.as) h)
    (show (1 : S₃) * Equiv.swap 0 1 * Equiv.swap 1 2 ≠ 1 * Equiv.swap 1 2 * Equiv.swap 0 1 by
      decide)

/-- The tensor product applies the first factor first to 1-cells. -/
theorem tensorObj_map (φ φ' : ℕ → ℕ) (x x' : ℕ) {X Y : Skew} (g : X ⟶ Y) :
    num (((LinearModuleEnd.monoidal ℚ ChaoticEndo.module).tensorObj
      (skewEnd φ x) (skewEnd φ' x')).1.map g) = φ' (φ (num g)) :=
  rfl

/-- The tensor of two transformations is the image of the first followed by the second. -/
theorem tensorHom_component (φ φ' ψ ψ' : ℕ → ℕ) (x x' z z' y w : ℕ) (m : Skew) :
    let θ : skewEnd φ x ⟶ skewEnd φ' x' := skewHom y
    let τ : skewEnd ψ z ⟶ skewEnd ψ' z' := skewHom w
    num (((LinearModuleEnd.monoidal ℚ ChaoticEndo.module).tensorHom θ τ).hom.trans.app m) =
      2 * ψ y + w + 1 :=
  rfl

section Components

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- The unit fixes objects and 1-cells. -/
theorem unit_apply {m n : M} (f : m ⟶ n) :
    (LinearModuleEnd.monoidal k A).tensorUnit.unit.1.obj m = m ∧
      (LinearModuleEnd.monoidal k A).tensorUnit.unit.1.map f = f :=
  ⟨rfl, rfl⟩

/-- Composition in the other order, `F ∘ G`, is the monoidal opposite. -/
theorem tensor_opposite {E E' F F' : LinearModuleEnd k A} (f : E ⟶ E') (g : F ⟶ F') :
    let S := LinearModuleEnd.monoidal k A
    let R := FarTopology.Fusion.OppEnd.monoidal k A
    S.tensorObj E F = R.tensorObj F E ∧ S.tensorHom f g = R.tensorHom g f :=
  ⟨rfl, rfl⟩

/-- The associator has identity components. -/
theorem associator_components (E F G : LinearModuleEnd k A) (m : M) :
    ((LinearModuleEnd.monoidal k A).assocApp E F G).hom.trans.app m =
      𝟙 (G.1.obj (F.1.obj (E.1.obj m))) :=
  rfl

/-- Both unitors have identity components. -/
theorem unitor_components (E : LinearModuleEnd k A) (m : M) :
    let I := (LinearModuleEnd.monoidal k A).tensorUnit
    (I.lApp E).hom.trans.app m = 𝟙 (E.1.obj m) ∧ (I.rApp E).hom.trans.app m = 𝟙 (E.1.obj m) :=
  ⟨rfl, rfl⟩

end Components

section Coherence

open scoped Bicategory

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- On units the pentagonator is the coherence isomorphism of identities of `M`. -/
theorem pentagonator_unit (m : M) :
    let S := LinearModuleEnd.monoidal k A
    let I := S.tensorUnit.unit
    (S.pentagonator.app I I I I).hom.hom.1.as.app m =
      (show (𝟙 m ≫ 𝟙 m) ≫ 𝟙 m ≫ 𝟙 m ≫ 𝟙 m ⟶ 𝟙 m ≫ 𝟙 m from ⊗𝟙.hom) := by
  have h : (((Pseudofunctor.id M).comp (Pseudofunctor.id M)).comp
      (Pseudofunctor.id M)).mapId m = Iso.refl (𝟙 m) := Iso.ext (by
    show ((𝟙 (𝟙 m) ≫ 𝟙 (𝟙 m)) ≫ 𝟙 (𝟙 m) : 𝟙 m ⟶ 𝟙 m) = 𝟙 (𝟙 m)
    simp)
  show (((whiskerRightIso (whiskerRightIso (Iso.refl (𝟙 m)) (𝟙 m) ≪≫ λ_ (𝟙 m)) _ ≪≫ λ_ _ ≪≫
    λ_ _ ≪≫ whiskerRightIso (((Pseudofunctor.id M).comp (Pseudofunctor.id M)).comp
      (Pseudofunctor.id M) |>.mapId m) (𝟙 m)))).hom = _
  rw [h]
  show (whiskerRightIso (whiskerRightIso (Iso.refl (𝟙 m)) (𝟙 m) ≪≫ λ_ (𝟙 m))
    (𝟙 m ≫ 𝟙 m ≫ 𝟙 m) ≪≫ λ_ (𝟙 m ≫ 𝟙 m ≫ 𝟙 m) ≪≫ λ_ (𝟙 m ≫ 𝟙 m) ≪≫
      whiskerRightIso (Iso.refl (𝟙 m)) (𝟙 m)).hom = _
  simp
  bicategory

/-- On units the 2-unitors are coherence isomorphisms of identities of `M`. -/
theorem twoUnitors_unit (m : M) :
    let S := LinearModuleEnd.monoidal k A
    let I := S.tensorUnit.unit
    (S.twoUnitors.lambda I I).hom.hom.1.as.app m =
        (show 𝟙 m ≫ 𝟙 m ⟶ 𝟙 m ≫ 𝟙 m from ⊗𝟙.hom) ∧
      (S.twoUnitors.mu I I).hom.hom.1.as.app m =
        (show 𝟙 m ≫ 𝟙 m ⟶ 𝟙 m ≫ 𝟙 m ≫ 𝟙 m from ⊗𝟙.hom) ∧
      (S.twoUnitors.rho I I).hom.hom.1.as.app m =
        (show 𝟙 m ⟶ 𝟙 m ≫ 𝟙 m ≫ 𝟙 m from ⊗𝟙.hom) := by
  refine ⟨?_, ?_, ?_⟩
  · show (whiskerRightIso (Iso.refl (𝟙 m)) (𝟙 m)).hom = _
    simp
  · show (λ_ (𝟙 m ≫ 𝟙 m)).inv = _
    bicategory
  · show ((λ_ (𝟙 m)).symm ≪≫ whiskerLeftIso _
        ((λ_ (𝟙 m)).symm ≪≫ whiskerRightIso (Iso.refl (𝟙 m)).symm _)).hom = _
    simp
    bicategory

end Coherence

section Regular

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C} (k : Type w) [Field k]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]

/-- On the regular module a linear module endofunctor is determined on objects by its value at
the unit: `F(c)` is equivalent to `c ⊗ F(I)`. -/
theorem regular_obj (F : LinearModuleEnd k (ModuleTwoCategory.regular MC)) (c : C) :
    Bicategory.Equivalent C (MC.tensorObj c (F.1.obj MC.tensorUnit.unit)) (F.1.obj c) := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ : Bicategory.IsEquivalence (MC.tensorUnit.rApp c) :=
    let e := MC.tensorUnit.rightUnitor
    ⟨e.inv.app c, ⟨⟨e.unit.hom.as.app c, e.unit.inv.as.app c,
        congrArg (fun t => t.as.app c) e.unit.hom_inv_id,
        congrArg (fun t => t.as.app c) e.unit.inv_hom_id⟩⟩,
      ⟨⟨e.counit.hom.as.app c, e.counit.inv.as.app c,
        congrArg (fun t => t.as.app c) e.counit.hom_inv_id,
        congrArg (fun t => t.as.app c) e.counit.inv_hom_id⟩⟩⟩
  obtain ⟨e, he⟩ := F.1.χ_isEquivalence (c, MC.tensorUnit.unit)
  refine ⟨F.1.χApp c MC.tensorUnit.unit ≫ F.1.map (MC.tensorUnit.rApp c),
    Bicategory.IsEquivalence.comp ?_ ?_⟩
  · unfold ModuleTwoFunctorData.χApp
    rw [← he]
    exact ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩
  · exact ⟨F.1.map g, ⟨(F.1.mapId _).symm ≪≫ F.1.map₂Iso η ≪≫ F.1.mapComp _ _⟩,
      ⟨(F.1.mapComp _ _).symm ≪≫ F.1.map₂Iso ε ≪≫ F.1.mapId _⟩⟩

/-- Evaluation at the unit takes `F ⊗ G` to `F(I) ⊗ G(I)`, in the same order. -/
theorem regular_eval_tensor (F G : LinearModuleEnd k (ModuleTwoCategory.regular MC)) :
    Bicategory.Equivalent C
      (MC.tensorObj (F.1.obj MC.tensorUnit.unit) (G.1.obj MC.tensorUnit.unit))
      (((LinearModuleEnd.monoidal k (ModuleTwoCategory.regular MC)).tensorObj F G).1.obj
        MC.tensorUnit.unit) :=
  regular_obj k G _

/-- Evaluation at the unit takes the unit to the unit. -/
theorem regular_eval_unit :
    (LinearModuleEnd.monoidal k (ModuleTwoCategory.regular MC)).tensorUnit.unit.1.obj
      MC.tensorUnit.unit = MC.tensorUnit.unit :=
  rfl

end Regular

section Linearity

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  [∀ a b : C, Preadditive (a ⟶ b)]
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : C, Linear k (a ⟶ b)] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] [LocallyLinear k M] (A : ModuleTwoCategory MC M) [A.IsLinear k]
  {F F' G G' : LinearModuleEnd k A} {f f' : F ⟶ F'} {g g' : G ⟶ G'}

/-- The tensor product is linear in the modification of the first factor. -/
theorem tensor_map₂_linear_left (η η' : f ⟶ f') (θ : g ⟶ g') (r : k) :
    (LinearModuleEnd.monoidal k A).tensor.map₂ (f := f ×ₘ g) (g := f' ×ₘ g') ((η + r • η') ×ₘ θ) =
      (LinearModuleEnd.monoidal k A).tensor.map₂ (f := f ×ₘ g) (g := f' ×ₘ g') (η ×ₘ θ) +
      r • (LinearModuleEnd.monoidal k A).tensor.map₂ (f := f ×ₘ g) (g := f' ×ₘ g') (η' ×ₘ θ) := by
  refine InducedBicategory.hom₂_ext (ModuleTwoFunctor.modification_ext fun m => ?_)
  have := G.2.additive (F.1.obj m) (F'.1.obj m)
  have := G.2.linear (F.1.obj m) (F'.1.obj m)
  let T := fun ζ : f.hom.trans.app m ⟶ f'.hom.trans.app m =>
    (G.1.map₂ ζ ▷ g.hom.trans.app (F'.1.obj m) ≫
      G.1.map (f'.hom.trans.app m) ◁ θ.hom.1.as.app (F'.1.obj m) :
      G.1.map (f.hom.trans.app m) ≫ g.hom.trans.app (F'.1.obj m) ⟶
        G.1.map (f'.hom.trans.app m) ≫ g'.hom.trans.app (F'.1.obj m))
  have h : T (η.hom.1.as.app m + r • η'.hom.1.as.app m) =
      T (η.hom.1.as.app m) + r • T (η'.hom.1.as.app m) := by
    simp only [T]
    rw [show G.1.map₂ (η.hom.1.as.app m + r • η'.hom.1.as.app m) =
        G.1.map₂ (η.hom.1.as.app m) + r • G.1.map₂ (η'.hom.1.as.app m) from
      ((G.1.toPseudofunctor.mapFunctor _ _).map_add).trans
        (congrArg _ ((G.1.toPseudofunctor.mapFunctor _ _).map_smul _ _)),
      LocallyLinear.add_whiskerRight (k := k), LocallyLinear.smul_whiskerRight,
      Preadditive.add_comp, Linear.smul_comp]
  exact h

/-- The tensor product is linear in the modification of the second factor. -/
theorem tensor_map₂_linear_right (η : f ⟶ f') (θ θ' : g ⟶ g') (r : k) :
    (LinearModuleEnd.monoidal k A).tensor.map₂ (f := f ×ₘ g) (g := f' ×ₘ g') (η ×ₘ (θ + r • θ')) =
      (LinearModuleEnd.monoidal k A).tensor.map₂ (f := f ×ₘ g) (g := f' ×ₘ g') (η ×ₘ θ) +
      r • (LinearModuleEnd.monoidal k A).tensor.map₂ (f := f ×ₘ g) (g := f' ×ₘ g') (η ×ₘ θ') := by
  refine InducedBicategory.hom₂_ext (ModuleTwoFunctor.modification_ext fun m => ?_)
  let T := fun ζ : g.hom.trans.app (F'.1.obj m) ⟶ g'.hom.trans.app (F'.1.obj m) =>
    (G.1.map₂ (η.hom.1.as.app m) ▷ g.hom.trans.app (F'.1.obj m) ≫
      G.1.map (f'.hom.trans.app m) ◁ ζ :
      G.1.map (f.hom.trans.app m) ≫ g.hom.trans.app (F'.1.obj m) ⟶
        G.1.map (f'.hom.trans.app m) ≫ g'.hom.trans.app (F'.1.obj m))
  have h : T (θ.hom.1.as.app (F'.1.obj m) + r • θ'.hom.1.as.app (F'.1.obj m)) =
      T (θ.hom.1.as.app (F'.1.obj m)) + r • T (θ'.hom.1.as.app (F'.1.obj m)) := by
    simp only [T]
    rw [LocallyLinear.whiskerLeft_add (k := k), LocallyLinear.whiskerLeft_smul,
      Preadditive.comp_add, Linear.comp_smul]
  exact h

end Linearity

section Graded

open GradedTwoVect

open scoped Bicategory

/-- For a finite group the middle 2-unitor of the unit enters with the sign `+`, also where the
characteristic is not two and the opposite sign is another 2-cell. -/
theorem twoUnitors_mu_graded (k : Type) [Field k] [IsAlgClosed k] {G : Type} [Group G] [Finite G]
    (ω : (Fin 4 → G) → kˣ) (hω : IsNormalizedCocycle ω) :
    letI := (monoidal_isLinear ω hω).toLocallyLinear
    letI := isLinear_regular k (monoidal_isLinear ω hω)
    let S := LinearModuleEnd.monoidal k (ModuleTwoCategory.regular (monoidal ω hω))
    let I := S.tensorUnit.unit
    (S.twoUnitors.mu I I).hom.hom.1.as.app (unitObj k G) =
      (show 𝟙 (unitObj k G) ≫ 𝟙 (unitObj k G) ⟶
          𝟙 (unitObj k G) ≫ 𝟙 (unitObj k G) ≫ 𝟙 (unitObj k G) from ⊗𝟙.hom) := by
  show (λ_ (𝟙 (unitObj k G) ≫ 𝟙 (unitObj k G))).inv = _
  bicategory

/-- For a finite group the pentagonator of the unit enters with the sign `+` as well. -/
theorem pentagonator_graded (k : Type) [Field k] [IsAlgClosed k] {G : Type} [Group G] [Finite G]
    (ω : (Fin 4 → G) → kˣ) (hω : IsNormalizedCocycle ω) :
    letI := (monoidal_isLinear ω hω).toLocallyLinear
    letI := isLinear_regular k (monoidal_isLinear ω hω)
    let S := LinearModuleEnd.monoidal k (ModuleTwoCategory.regular (monoidal ω hω))
    let I := S.tensorUnit.unit
    let i := 𝟙 (unitObj k G)
    (S.pentagonator.app I I I I).hom.hom.1.as.app (unitObj k G) =
      (show (i ≫ i) ≫ i ≫ i ≫ i ⟶ i ≫ i from ⊗𝟙.hom) :=
  pentagonator_unit k (ModuleTwoCategory.regular (monoidal ω hω)) (unitObj k G)

end Graded

section Linearised

/-- `End` of the regular module of a linearised monoidal category is monoidally equivalent to it:
a monoidal homomorphism that takes `F` to `F(I)` and a transformation to its component at `I` is
an equivalence of linear 2-categories. -/
theorem regular_monoidallyEquivalent (D : Type) [SmallCategory D]
    [CategoryTheory.MonoidalCategory D] :
    letI := CategoryTheory.Linearisation.locallyLinear (ZMod 2) D
    letI := LinearisedEndo.regularModule_isLinear D
    ∃ H : MonoidalHomomorphism (LinearModuleEnd.monoidal (ZMod 2) (LinearisedEndo.regularModule D))
        (Linearisation.monoidalBicategory (ZMod 2) D),
      IsLinearBiequivalence (ZMod 2) H.toPseudofunctor ∧
        ∀ F : LinearisedEndo.RegularEnd D,
          H.obj F = F.1.obj (Linearisation.monoidalBicategory (ZMod 2) D).tensorUnit.unit :=
  ⟨LinearisedEndo.evalHomomorphism D, LinearisedEndo.isLinearBiequivalence_eval D, fun _ => rfl⟩

/-- For the permutations of three letters the target is not symmetric: the homomorphism compares
`shift σ ⊗ shift τ` with `σ * τ`, and `τ * σ` can differ. -/
theorem perm_eval_order :
    let v := fun F => ((LinearisedEndo.evalHomomorphism (Discrete S₃)).obj F).as.as
    let F := shift (Equiv.swap 0 1)
    let G := shift (Equiv.swap 1 2)
    v ((LinearModuleEnd.monoidal (ZMod 2) permModule).tensorObj F G) = v F * v G ∧
      v F * v G ≠ v G * v F :=
  ⟨show (1 : S₃) * Equiv.swap 0 1 * Equiv.swap 1 2 =
      (1 * Equiv.swap 0 1) * (1 * Equiv.swap 1 2) by decide,
    show ((1 : S₃) * Equiv.swap 0 1) * (1 * Equiv.swap 1 2) ≠
      (1 * Equiv.swap 1 2) * (1 * Equiv.swap 0 1) by decide⟩

end Linearised

end HigherFusion.EndMonoidalSanity
