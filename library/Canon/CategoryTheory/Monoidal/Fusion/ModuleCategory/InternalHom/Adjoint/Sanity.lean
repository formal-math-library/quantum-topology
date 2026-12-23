/-
Tests of the module functor structures on the adjoints of a module functor.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom.Adjoint
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests of the module functor structures on the adjoints of a module functor

* General properties: the structure maps are the mates of those of the other adjoint, the counit
  and the unit are compatible with them, and the inverse structure map does not depend on the
  chosen duals.
* The identity adjunction, the internal Hom adjunction.
* The identity functor of a one-object category whose module structure is twisted by the
  identity character of a commutative group `A`: the adjoint carries the twisted structure, with
  inverse the inverse twist; for `ℤˣ` this is not the trivial structure, and for the cyclic
  group of order three the inverse structure map is not the structure map.
* A monoidal category acting on itself, and the adjunction of tensoring on the right with an
  object and with its dual: the structure maps of the adjoint are the associator and its inverse;
  in particular for finite-dimensional rational vector spaces and `ℚ²`.
* The chains of bijections through the adjunction and the duality adjunction of a module
  category (`dualityHomEquiv`), for every adjunction: the inverse structure map of the right
  adjoint and that of the left adjoint are the maps that the Yoneda lemma attaches to them.
* The two constructions are inverse to each other: if the structure maps of one adjoint are
  those constructed from the other, the structure maps constructed from them in turn are the
  ones started from.
* The lax part of the structure of the right adjoint and the oplax part of the structure of the
  left adjoint are the structures that Mathlib gives to an adjoint without any duals.
-/

namespace CategoryTheory

namespace AdjointLeftLinearTests

universe v₁ u₁ v₂ u₂ v₃ u₃

open MonoidalCategory MonoidalCategory.MonoidalLeftAction Functor.LaxLeftLinear
  Functor.OplaxLeftLinear

section General

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction C N]
  {F : M ⥤ N} {G : N ⥤ M}

/-- The counit of the adjunction is compatible with the structure maps of `F` and of its right
adjoint `G`: `F (c ⊙ₗ G n) ⟶ F (G (c ⊙ₗ n)) ⟶ c ⊙ₗ n` is `F (c ⊙ₗ G n) ⟶ c ⊙ₗ F (G n) ⟶ c ⊙ₗ n`.
By the adjunction, this equation determines the structure map of `G`. -/
theorem map_rightAdjoint_mate_comp_counit (adj : F ⊣ G) [F.OplaxLeftLinear C] (c : C) (n : N) :
    F.map (Adjunction.rightAdjointLeftLinear.mate adj c n) ≫ adj.counit.app (c ⊙ₗ n) =
      δₗ F c (G.obj n) ≫ c ⊴ₗ adj.counit.app n :=
  (adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)

/-- The unit of the adjunction is compatible with the structure maps of `G` and of its left
adjoint `F`: `c ⊙ₗ m ⟶ G (F (c ⊙ₗ m)) ⟶ G (c ⊙ₗ F m)` is `c ⊙ₗ m ⟶ c ⊙ₗ G (F m) ⟶ G (c ⊙ₗ F m)`.
By the adjunction, this equation determines the structure map of `F`. -/
theorem unit_comp_map_leftAdjoint_mate (adj : F ⊣ G) [G.LaxLeftLinear C] (c : C) (m : M) :
    adj.unit.app (c ⊙ₗ m) ≫ G.map (Adjunction.leftAdjointLeftLinear.mate adj c m) =
      c ⊴ₗ adj.unit.app m ≫ μₗ G c (F.obj m) :=
  (adj.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)

/-- The inverse structure map of the right adjoint is the only left inverse of
`rightAdjointLeftLinear.mate`: it does not depend on the duals chosen in `C`. -/
theorem rightAdjointLeftLinear_δₗ_unique [RightRigidCategory C] (adj : F ⊣ G)
    [F.OplaxLeftLinear C] (c : C) (n : N) (δ' : G.obj (c ⊙ₗ n) ⟶ c ⊙ₗ G.obj n)
    (h : Adjunction.rightAdjointLeftLinear.mate adj c n ≫ δ' = 𝟙 _) :
    δ' = (adj.rightAdjointLeftLinear (C := C)).δₗ c n := by
  let L := adj.rightAdjointLeftLinear (C := C)
  calc δ' = (L.δₗ c n ≫ L.μₗ c n) ≫ δ' := by rw [L.δₗ_comp_μₗ c n, Category.id_comp]
    _ = L.δₗ c n ≫ Adjunction.rightAdjointLeftLinear.mate adj c n ≫ δ' := Category.assoc _ _ _
    _ = L.δₗ c n := by rw [h, Category.comp_id]

/-- The inverse structure map of the left adjoint is the only right inverse of
`leftAdjointLeftLinear.mate`: it does not depend on the duals chosen in `C`. -/
theorem leftAdjointLeftLinear_μₗ_unique [LeftRigidCategory C] (adj : F ⊣ G)
    [G.LaxLeftLinear C] (c : C) (m : M) (μ' : c ⊙ₗ F.obj m ⟶ F.obj (c ⊙ₗ m))
    (h : μ' ≫ Adjunction.leftAdjointLeftLinear.mate adj c m = 𝟙 _) :
    μ' = (adj.leftAdjointLeftLinear (C := C)).μₗ c m := by
  let L := adj.leftAdjointLeftLinear (C := C)
  calc μ' = μ' ≫ L.δₗ c m ≫ L.μₗ c m := by rw [L.δₗ_comp_μₗ c m, Category.comp_id]
    _ = (μ' ≫ Adjunction.leftAdjointLeftLinear.mate adj c m) ≫ L.μₗ c m :=
      (Category.assoc _ _ _).symm
    _ = L.μₗ c m := by rw [h, Category.id_comp]

/-- The structure map `c ⊙ₗ F m ⟶ F (c ⊙ₗ m)` of the left adjoint and the structure map of `G`
are compatible with the unit: `c ⊙ₗ m ⟶ c ⊙ₗ G (F m) ⟶ G (c ⊙ₗ F m) ⟶ G (F (c ⊙ₗ m))` is the
unit at `c ⊙ₗ m`. -/
theorem leftAdjointLeftLinear_unit_μₗ [LeftRigidCategory C] (adj : F ⊣ G) [G.LaxLeftLinear C]
    (c : C) (m : M) :
    c ⊴ₗ adj.unit.app m ≫ μₗ G c (F.obj m) ≫
        G.map ((adj.leftAdjointLeftLinear (C := C)).μₗ c m) = adj.unit.app (c ⊙ₗ m) := by
  let L := adj.leftAdjointLeftLinear (C := C)
  rw [← reassoc_of% (unit_comp_map_leftAdjoint_mate adj c m), ← G.map_comp]
  have h : Adjunction.leftAdjointLeftLinear.mate adj c m ≫ L.μₗ c m = 𝟙 _ := L.δₗ_comp_μₗ c m
  rw [h, G.map_id, Category.comp_id]

/-- For the identity adjunction of the identity functor with its identity module structure, the
inverse structure map of the right adjoint is the identity. -/
theorem rightAdjointLeftLinear_id_δₗ [RightRigidCategory C] (c : C) (m : M) :
    ((Adjunction.id (C := M)).rightAdjointLeftLinear (C := C)).δₗ c m = 𝟙 (c ⊙ₗ m) := by
  let L := (Adjunction.id (C := M)).rightAdjointLeftLinear (C := C)
  have hμ : L.μₗ c m = 𝟙 _ := by
    change (Adjunction.id (C := M)).homEquiv (c ⊙ₗ m) (c ⊙ₗ m) (𝟙 (c ⊙ₗ m) ≫ c ⊴ₗ 𝟙 m) = _
    rw [Adjunction.homEquiv_unit]
    simp
  have h := L.μₗ_comp_δₗ c m
  rw [hμ, Category.id_comp] at h
  exact h

end General

section InternalHom

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M] [HasInternalHom C M]

/-- For the internal Hom adjunction `(- ⊙ₗ m) ⊣ Hom(m, -)`, the inverse structure map of the
right adjoint is the canonical map `Hom(m, c ⊙ₗ n) ⟶ c ⊗ Hom(m, n)` (`internalHomLineatorInv`). -/
theorem internalHom_rightAdjointLeftLinear_δₗ (m : M) (c : C) (n : M) :
    ((internalHomAdjunction C m).rightAdjointLeftLinear (C := C)).δₗ c n =
      internalHomLineatorInv C m c n := by
  let L := (internalHomAdjunction C m).rightAdjointLeftLinear (C := C)
  have h1 := L.δₗ_comp_μₗ c n
  have h2 := μₗ_comp_internalHomLineatorInv C m c n
  calc L.δₗ c n = L.δₗ c n ≫ (μₗ (internalHomFunctor C m) c n ≫
        internalHomLineatorInv C m c n) := by rw [h2, Category.comp_id]
    _ = (L.δₗ c n ≫ L.μₗ c n) ≫ internalHomLineatorInv C m c n := (Category.assoc _ _ _).symm
    _ = internalHomLineatorInv C m c n := by rw [h1, Category.id_comp]

/-- The inverse lineator of `Hom(m, -)` as a module functor is that of the general construction for lax module functors over a right
rigid category, applied to `Hom(m, -)`. -/
theorem internalHomFunctorLeftLinear_δₗ_eq_leftLinearOfRightRigid (m : M) (c : C) (n : M) :
    (internalHomFunctorLeftLinear C m).δₗ c n =
      ((internalHomFunctor C m).leftLinearOfRightRigid C).δₗ c n :=
  rfl

end InternalHom

section Twisted

variable {A : Type u₁} [CommGroup A]

/-- The discrete monoidal category of a group `A` has right duals: the dual of `a` is `a⁻¹`. -/
@[instance_reducible]
def discreteGroupRightRigid : RightRigidCategory (Discrete A) where
  rightDual X :=
    { rightDual := Discrete.mk X.as⁻¹
      exact :=
        { coevaluation' := Discrete.eqToHom (by simp)
          evaluation' := Discrete.eqToHom (by simp)
          coevaluation_evaluation' := Subsingleton.elim _ _
          evaluation_coevaluation' := Subsingleton.elim _ _ } }

/-- The discrete monoidal category of a group `A` has left duals: the dual of `a` is `a⁻¹`. -/
@[instance_reducible]
def discreteGroupLeftRigid : LeftRigidCategory (Discrete A) where
  leftDual X :=
    { leftDual := Discrete.mk X.as⁻¹
      exact :=
        { coevaluation' := Discrete.eqToHom (by simp)
          evaluation' := Discrete.eqToHom (by simp)
          coevaluation_evaluation' := Subsingleton.elim _ _
          evaluation_coevaluation' := Subsingleton.elim _ _ } }

/-- The trivial action of the discrete monoidal category of a commutative group `A` on the
category with one object `⋆` and `End ⋆ = A`. -/
@[instance_reducible]
def trivialAction : MonoidalLeftAction (Discrete A) (SingleObj A) where
  actionObj _ d := d
  actionHomLeft _ d := 𝟙 d
  actionHomRight _ _ _ f := f
  actionAssocIso _ _ d := Iso.refl d
  actionUnitIso d := Iso.refl d

attribute [local instance] discreteGroupRightRigid discreteGroupLeftRigid trivialAction

/-- The identity functor of the one-object category with the oplax module structure twisted by
the identity character of `A`: the structure map at `a` is the endomorphism `a` of `⋆`. -/
@[instance_reducible]
def twistedId : (𝟭 (SingleObj A)).OplaxLeftLinear (Discrete A) where
  δₗ c d := (show d ⟶ d from (c.as : A))
  δₗ_naturality_left {c c'} f d := by
    obtain ⟨c⟩ := c
    obtain ⟨c'⟩ := c'
    have h : c = c' := Discrete.eq_of_hom f
    subst h
    change 𝟙 d ≫ _ = _ ≫ 𝟙 d
    rw [Category.id_comp, Category.comp_id]
  δₗ_naturality_right c {d d'} f := mul_comm (c.as : A) (show A from f)
  δₗ_associativity c c' d := by
    change (1 : A) * (c.as * c'.as) = c'.as * c.as * 1
    rw [one_mul, mul_one, mul_comm]
  δₗ_unitality_inv d := by
    change (1 : A) = 1 * 1
    rw [one_mul]

/-- The identity functor of the one-object category with the lax module structure twisted by
the identity character of `A`: the structure map at `a` is the endomorphism `a` of `⋆`. -/
@[instance_reducible]
def twistedIdLax : (𝟭 (SingleObj A)).LaxLeftLinear (Discrete A) where
  μₗ c d := (show d ⟶ d from (c.as : A))
  μₗ_naturality_left {c c'} f d := by
    obtain ⟨c⟩ := c
    obtain ⟨c'⟩ := c'
    have h : c = c' := Discrete.eq_of_hom f
    subst h
    change 𝟙 d ≫ _ = _ ≫ 𝟙 d
    rw [Category.id_comp, Category.comp_id]
  μₗ_naturality_right c {d d'} f := mul_comm (c.as : A) (show A from f)
  μₗ_associativity c c' d := by
    change (1 : A) * (c.as * c'.as) = c.as * c'.as * 1
    rw [one_mul, mul_one]
  μₗ_unitality d := by
    change (1 : A) = 1 * 1
    rw [one_mul]

/-- For the identity adjunction of the twisted identity functor, the structure map of the right
adjoint at `a` is the endomorphism `a` of `⋆`: the right adjoint carries the twist of the left
adjoint. -/
theorem twistedId_rightAdjoint_mate (a : A) :
    letI := twistedId (A := A)
    Adjunction.rightAdjointLeftLinear.mate (Adjunction.id (C := SingleObj A)) (Discrete.mk a)
      (SingleObj.star A) = (a : A) := by
  let _ := twistedId (A := A)
  change (Adjunction.id (C := SingleObj A)).homEquiv _ _ _ = _
  rw [Adjunction.homEquiv_unit]
  change (1 : A) * a * 1 = a
  rw [one_mul, mul_one]

/-- For the identity adjunction of the twisted identity functor over the group `ℤˣ`, the
structure map of the right adjoint at `-1` is not the identity: the module functor structure of
the right adjoint is not the trivial structure of the identity functor. -/
theorem twistedId_rightAdjoint_mate_ne_id :
    letI := twistedId (A := ℤˣ)
    Adjunction.rightAdjointLeftLinear.mate (Adjunction.id (C := SingleObj ℤˣ))
      (Discrete.mk (-1 : ℤˣ)) (SingleObj.star ℤˣ) ≠ 𝟙 (SingleObj.star ℤˣ) := by
  intro h
  have h' : (-1 : ℤˣ) = 1 := (twistedId_rightAdjoint_mate (-1 : ℤˣ)).symm.trans h
  exact absurd h' (by decide)

/-- For the identity adjunction of the twisted identity functor, the inverse structure map of
the right adjoint at `a` is the endomorphism `a⁻¹` of `⋆`. -/
theorem twistedId_rightAdjoint_δₗ (a : A) :
    letI := twistedId (A := A)
    ((Adjunction.id (C := SingleObj A)).rightAdjointLeftLinear (C := Discrete A)).δₗ
      (Discrete.mk a) (SingleObj.star A) = (a⁻¹ : A) := by
  let _ := twistedId (A := A)
  let L := (Adjunction.id (C := SingleObj A)).rightAdjointLeftLinear (C := Discrete A)
  have h : L.μₗ (Discrete.mk a) (SingleObj.star A) ≫ L.δₗ (Discrete.mk a) (SingleObj.star A) =
      𝟙 _ := L.μₗ_comp_δₗ _ _
  have hμ : L.μₗ (Discrete.mk a) (SingleObj.star A) = (a : A) := twistedId_rightAdjoint_mate a
  rw [hμ] at h
  exact @eq_inv_of_mul_eq_one_left A _ (L.δₗ (Discrete.mk a) (SingleObj.star A)) a h

/-- For the identity adjunction of the identity functor with the twisted lax structure, the
structure map of the left adjoint at `a` is the endomorphism `a` of `⋆`. -/
theorem twistedIdLax_leftAdjoint_mate (a : A) :
    letI := twistedIdLax (A := A)
    Adjunction.leftAdjointLeftLinear.mate (Adjunction.id (C := SingleObj A)) (Discrete.mk a)
      (SingleObj.star A) = (a : A) := by
  let _ := twistedIdLax (A := A)
  change ((Adjunction.id (C := SingleObj A)).homEquiv _ _).symm _ = _
  rw [Adjunction.homEquiv_counit]
  change (1 : A) * (a * 1) = a
  rw [one_mul, mul_one]

/-- For the identity adjunction of the identity functor with the twisted lax structure over the
group `ℤˣ`, the structure map of the left adjoint at `-1` is not the identity. -/
theorem twistedIdLax_leftAdjoint_mate_ne_id :
    letI := twistedIdLax (A := ℤˣ)
    Adjunction.leftAdjointLeftLinear.mate (Adjunction.id (C := SingleObj ℤˣ))
      (Discrete.mk (-1 : ℤˣ)) (SingleObj.star ℤˣ) ≠ 𝟙 (SingleObj.star ℤˣ) := by
  intro h
  have h' : (-1 : ℤˣ) = 1 := (twistedIdLax_leftAdjoint_mate (-1 : ℤˣ)).symm.trans h
  exact absurd h' (by decide)

/-- For the identity adjunction of the identity functor with the twisted lax structure, the
inverse structure map of the left adjoint at `a` is the endomorphism `a⁻¹` of `⋆`. -/
theorem twistedIdLax_leftAdjoint_μₗ (a : A) :
    letI := twistedIdLax (A := A)
    ((Adjunction.id (C := SingleObj A)).leftAdjointLeftLinear (C := Discrete A)).μₗ
      (Discrete.mk a) (SingleObj.star A) = (a⁻¹ : A) := by
  let _ := twistedIdLax (A := A)
  let L := (Adjunction.id (C := SingleObj A)).leftAdjointLeftLinear (C := Discrete A)
  have h : L.μₗ (Discrete.mk a) (SingleObj.star A) ≫ L.δₗ (Discrete.mk a) (SingleObj.star A) =
      𝟙 _ := L.μₗ_comp_δₗ _ _
  have hδ : L.δₗ (Discrete.mk a) (SingleObj.star A) = (a : A) := twistedIdLax_leftAdjoint_mate a
  rw [hδ] at h
  exact @eq_inv_of_mul_eq_one_right A _ a (L.μₗ (Discrete.mk a) (SingleObj.star A)) h

/-- For the twisted identity functor over the cyclic group of order three, the inverse structure
map of the right adjoint at a generator `ω` is `ω⁻¹`, which is not the structure map `ω`: the
values tell the inverse from the structure map itself. -/
theorem twistedId_rightAdjoint_δₗ_ne_mate :
    letI := twistedId (A := Multiplicative (ZMod 3))
    ((Adjunction.id (C := SingleObj (Multiplicative (ZMod 3)))).rightAdjointLeftLinear
        (C := Discrete (Multiplicative (ZMod 3)))).δₗ (Discrete.mk (Multiplicative.ofAdd 1))
        (SingleObj.star (Multiplicative (ZMod 3))) ≠
      Adjunction.rightAdjointLeftLinear.mate
        (Adjunction.id (C := SingleObj (Multiplicative (ZMod 3))))
        (Discrete.mk (Multiplicative.ofAdd 1)) (SingleObj.star (Multiplicative (ZMod 3))) := by
  intro h
  have h' : (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ = Multiplicative.ofAdd (1 : ZMod 3) :=
    (twistedId_rightAdjoint_δₗ (Multiplicative.ofAdd (1 : ZMod 3))).symm.trans
      (h.trans (twistedId_rightAdjoint_mate (Multiplicative.ofAdd (1 : ZMod 3))))
  exact absurd h' (by decide)

/-- For the identity functor with the twisted lax structure over the cyclic group of order
three, the inverse structure map of the left adjoint at a generator `ω` is `ω⁻¹`, which is not
the structure map `ω`. -/
theorem twistedIdLax_leftAdjoint_μₗ_ne_mate :
    letI := twistedIdLax (A := Multiplicative (ZMod 3))
    ((Adjunction.id (C := SingleObj (Multiplicative (ZMod 3)))).leftAdjointLeftLinear
        (C := Discrete (Multiplicative (ZMod 3)))).μₗ (Discrete.mk (Multiplicative.ofAdd 1))
        (SingleObj.star (Multiplicative (ZMod 3))) ≠
      Adjunction.leftAdjointLeftLinear.mate
        (Adjunction.id (C := SingleObj (Multiplicative (ZMod 3))))
        (Discrete.mk (Multiplicative.ofAdd 1)) (SingleObj.star (Multiplicative (ZMod 3))) := by
  intro h
  have h' : (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ = Multiplicative.ofAdd (1 : ZMod 3) :=
    (twistedIdLax_leftAdjoint_μₗ (Multiplicative.ofAdd (1 : ZMod 3))).symm.trans
      (h.trans (twistedIdLax_leftAdjoint_mate (Multiplicative.ofAdd (1 : ZMod 3))))
  exact absurd h' (by decide)

end Twisted

section SelfAction

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- For an exact pairing of `V` and `W` (evaluation `W ⊗ V ⟶ 𝟙_ C`) in a monoidal category
acting on itself, the adjunction `(- ⊗ V) ⊣ (- ⊗ W)`; its left adjoint is written as the action
functor `- ⊙ₗ V`, a module functor by the associator. -/
abbrev actionRightAdjunction (V W : C) [ExactPairing V W] : actionRight C V ⊣ tensorRight W :=
  (tensorRightAdjunction V W).ofNatIsoLeft (Iso.refl _)

/-- The bijection `Hom(X ⊗ V, Z) ≃ Hom(X, Z ⊗ W)` of `actionRightAdjunction` sends `f` to
`X ⟶ X ⊗ (V ⊗ W) ⟶ (X ⊗ V) ⊗ W ⟶ Z ⊗ W`. -/
theorem actionRightAdjunction_homEquiv (V W : C) [ExactPairing V W] {X Z : C}
    (f : X ⊗ V ⟶ Z) :
    (actionRightAdjunction V W).homEquiv X Z f =
      (ρ_ X).inv ≫ X ◁ η_ V W ≫ (α_ X V W).inv ≫ f ▷ W := by
  refine (Adjunction.homEquiv_ofNatIsoLeft_apply (tensorRightAdjunction V W)
    (Iso.refl (tensorRight V)) f).trans ?_
  rw [tensorRightAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  simp [tensorRightHomEquiv]

/-- The counit of `actionRightAdjunction` at `n` is `(n ⊗ W) ⊗ V ⟶ n ⊗ (W ⊗ V) ⟶ n`. -/
theorem actionRightAdjunction_counit (V W : C) [ExactPairing V W] (n : C) :
    (actionRightAdjunction V W).counit.app n =
      (α_ n W V).hom ≫ n ◁ ε_ V W ≫ (ρ_ n).hom := by
  rw [← Adjunction.homEquiv_symm_id]
  refine (Adjunction.homEquiv_ofNatIsoLeft_symm_apply (tensorRightAdjunction V W)
    (Iso.refl (tensorRight V)) (𝟙 ((tensorRight W).obj n))).trans ?_
  rw [tensorRightAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  simp [tensorRightHomEquiv]

/-- A monoidal category acting on itself: the structure map `c ⊗ (n ⊗ W) ⟶ (c ⊗ n) ⊗ W` of the
right adjoint `- ⊗ W` of the module functor `- ⊗ V` is the inverse of the associator. -/
theorem selfAction_rightAdjoint_mate (V W : C) [ExactPairing V W] (c n : C) :
    Adjunction.rightAdjointLeftLinear.mate (actionRightAdjunction V W) c n = (α_ c n W).inv :=
  calc Adjunction.rightAdjointLeftLinear.mate (actionRightAdjunction V W) c n
      = (actionRightAdjunction V W).homEquiv (c ⊗ (n ⊗ W)) (c ⊗ n)
          ((α_ c (n ⊗ W) V).hom ≫ c ◁ (actionRightAdjunction V W).counit.app n) := rfl
    _ = (actionRightAdjunction V W).homEquiv (c ⊗ (n ⊗ W)) (c ⊗ n)
          ((α_ c (n ⊗ W) V).hom ≫ c ◁ ((α_ n W V).hom ≫ n ◁ ε_ V W ≫ (ρ_ n).hom)) :=
        congrArg (fun t => (actionRightAdjunction V W).homEquiv (c ⊗ (n ⊗ W)) (c ⊗ n)
          ((α_ c (n ⊗ W) V).hom ≫ c ◁ t)) (actionRightAdjunction_counit V W n)
    _ = (ρ_ (c ⊗ (n ⊗ W))).inv ≫ (c ⊗ (n ⊗ W)) ◁ η_ V W ≫
          (α_ (c ⊗ (n ⊗ W)) V W).inv ≫ ((α_ c (n ⊗ W) V).hom ≫
            c ◁ ((α_ n W V).hom ≫ n ◁ ε_ V W ≫ (ρ_ n).hom)) ▷ W :=
        actionRightAdjunction_homEquiv V W _
    _ = 𝟙 _ ⊗≫ c ◁ n ◁ (W ◁ η_ V W ⊗≫ ε_ V W ▷ W) ⊗≫ 𝟙 _ := by monoidal
    _ = (α_ c n W).inv := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- A monoidal category with right duals acting on itself: the inverse structure map
`(c ⊗ n) ⊗ W ⟶ c ⊗ (n ⊗ W)` of the right adjoint `- ⊗ W` of the module functor `- ⊗ V` is the
associator. -/
theorem selfAction_rightAdjoint_δₗ [RightRigidCategory C] (V W : C) [ExactPairing V W]
    (c n : C) :
    ((actionRightAdjunction V W).rightAdjointLeftLinear (C := C)).δₗ c n = (α_ c n W).hom :=
  (rightAdjointLeftLinear_δₗ_unique (actionRightAdjunction V W) c n (α_ c n W).hom
    (by rw [selfAction_rightAdjoint_mate]; exact (α_ c n W).inv_hom_id)).symm

/-- For an exact pairing of `W` and `V` (evaluation `V ⊗ W ⟶ 𝟙_ C`) in a monoidal category
acting on itself, the adjunction `(- ⊗ W) ⊣ (- ⊗ V)`; its right adjoint is written as the action
functor `- ⊙ₗ V`, a module functor by the associator. -/
abbrev tensorRightActionAdjunction (W V : C) [ExactPairing W V] :
    tensorRight W ⊣ actionRight C V :=
  (tensorRightAdjunction W V).ofNatIsoRight (Iso.refl _)

/-- The bijection `Hom(X, Z ⊗ V) ≃ Hom(X ⊗ W, Z)` of `tensorRightActionAdjunction` sends `f` to
`X ⊗ W ⟶ (Z ⊗ V) ⊗ W ⟶ Z ⊗ (V ⊗ W) ⟶ Z`. -/
theorem tensorRightActionAdjunction_homEquiv_symm (W V : C) [ExactPairing W V] {X Z : C}
    (f : X ⟶ Z ⊗ V) :
    ((tensorRightActionAdjunction W V).homEquiv X Z).symm f =
      f ▷ W ≫ (α_ Z V W).hom ≫ Z ◁ ε_ W V ≫ (ρ_ Z).hom := by
  refine (Adjunction.homEquiv_ofNatIsoRight_symm_apply (tensorRightAdjunction W V)
    (Iso.refl (tensorRight V)) f).trans ?_
  rw [tensorRightAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  simp [tensorRightHomEquiv]

/-- The unit of `tensorRightActionAdjunction` at `m` is `m ⟶ m ⊗ (W ⊗ V) ⟶ (m ⊗ W) ⊗ V`. -/
theorem tensorRightActionAdjunction_unit (W V : C) [ExactPairing W V] (m : C) :
    (tensorRightActionAdjunction W V).unit.app m =
      (ρ_ m).inv ≫ m ◁ η_ W V ≫ (α_ m W V).inv := by
  rw [← Adjunction.homEquiv_id]
  refine (Adjunction.homEquiv_ofNatIsoRight_apply (tensorRightAdjunction W V)
    (Iso.refl (tensorRight V)) (𝟙 ((tensorRight W).obj m))).trans ?_
  rw [tensorRightAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  simp [tensorRightHomEquiv]

/-- A monoidal category acting on itself: the structure map `(c ⊗ m) ⊗ W ⟶ c ⊗ (m ⊗ W)` of the
left adjoint `- ⊗ W` of the module functor `- ⊗ V` is the associator. -/
theorem selfAction_leftAdjoint_mate (W V : C) [ExactPairing W V] (c m : C) :
    Adjunction.leftAdjointLeftLinear.mate (tensorRightActionAdjunction W V) c m = (α_ c m W).hom :=
  calc Adjunction.leftAdjointLeftLinear.mate (tensorRightActionAdjunction W V) c m
      = ((tensorRightActionAdjunction W V).homEquiv (c ⊗ m) (c ⊗ (m ⊗ W))).symm
          (c ◁ (tensorRightActionAdjunction W V).unit.app m ≫ (α_ c (m ⊗ W) V).inv) := rfl
    _ = ((tensorRightActionAdjunction W V).homEquiv (c ⊗ m) (c ⊗ (m ⊗ W))).symm
          (c ◁ ((ρ_ m).inv ≫ m ◁ η_ W V ≫ (α_ m W V).inv) ≫ (α_ c (m ⊗ W) V).inv) :=
        congrArg (fun t => ((tensorRightActionAdjunction W V).homEquiv (c ⊗ m)
          (c ⊗ (m ⊗ W))).symm (c ◁ t ≫ (α_ c (m ⊗ W) V).inv))
          (tensorRightActionAdjunction_unit W V m)
    _ = (c ◁ ((ρ_ m).inv ≫ m ◁ η_ W V ≫ (α_ m W V).inv) ≫ (α_ c (m ⊗ W) V).inv) ▷ W ≫
          (α_ (c ⊗ (m ⊗ W)) V W).hom ≫ (c ⊗ (m ⊗ W)) ◁ ε_ W V ≫ (ρ_ (c ⊗ (m ⊗ W))).hom :=
        tensorRightActionAdjunction_homEquiv_symm W V _
    _ = 𝟙 _ ⊗≫ c ◁ m ◁ (η_ W V ▷ W ⊗≫ W ◁ ε_ W V) ⊗≫ 𝟙 _ := by monoidal
    _ = (α_ c m W).hom := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- A monoidal category with left duals acting on itself: the inverse structure map
`c ⊗ (m ⊗ W) ⟶ (c ⊗ m) ⊗ W` of the left adjoint `- ⊗ W` of the module functor `- ⊗ V` is the
inverse of the associator. -/
theorem selfAction_leftAdjoint_μₗ [LeftRigidCategory C] (W V : C) [ExactPairing W V]
    (c m : C) :
    ((tensorRightActionAdjunction W V).leftAdjointLeftLinear (C := C)).μₗ c m =
      (α_ c m W).inv :=
  (leftAdjointLeftLinear_μₗ_unique (tensorRightActionAdjunction W V) c m (α_ c m W).inv
    (by rw [selfAction_leftAdjoint_mate]; exact (α_ c m W).inv_hom_id)).symm

end SelfAction

section Vec

/-- Finite-dimensional rational vector spaces acting on themselves, `V = ℚ²`: the structure map
`c ⊗ (n ⊗ Vᘁ) ⟶ (c ⊗ n) ⊗ Vᘁ` of the right adjoint `- ⊗ Vᘁ` of `- ⊗ V` is the inverse of the
associator, and its inverse is the associator. -/
theorem vec_rightAdjoint (c n : FGModuleCat.{0} ℚ) :
    let V := FGModuleCat.of ℚ (Fin 2 → ℚ)
    Adjunction.rightAdjointLeftLinear.mate (actionRightAdjunction V Vᘁ) c n = (α_ c n Vᘁ).inv ∧
      ((actionRightAdjunction V Vᘁ).rightAdjointLeftLinear (C := FGModuleCat.{0} ℚ)).δₗ c n =
        (α_ c n Vᘁ).hom :=
  ⟨selfAction_rightAdjoint_mate _ _ c n, selfAction_rightAdjoint_δₗ _ _ c n⟩

/-- Finite-dimensional rational vector spaces acting on themselves, `V = ℚ²`: the inverse
structure map `(c ⊗ n) ⊗ Vᘁ ⟶ c ⊗ (n ⊗ Vᘁ)` of the right adjoint `- ⊗ Vᘁ` of `- ⊗ V` is the
map that the Yoneda lemma attaches to the chain of bijections
`Hom(m, (c ⊗ n) ⊗ Vᘁ) ≃ Hom(m ⊗ V, c ⊗ n) ≃ Hom(cᘁ ⊗ (m ⊗ V), n) ≃ Hom((cᘁ ⊗ m) ⊗ V, n)
≃ Hom(cᘁ ⊗ m, n ⊗ Vᘁ) ≃ Hom(m, c ⊗ (n ⊗ Vᘁ))`. -/
theorem vec_rightAdjoint_δₗ_chain (c n m : FGModuleCat.{0} ℚ) :
    let V := FGModuleCat.of ℚ (Fin 2 → ℚ)
    let adj : actionRight (FGModuleCat.{0} ℚ) V ⊣ tensorRight Vᘁ := actionRightAdjunction V Vᘁ
    ∀ f : m ⟶ (tensorRight Vᘁ).obj (c ⊙ₗ n),
      f ≫ (adj.rightAdjointLeftLinear (C := FGModuleCat.{0} ℚ)).δₗ c n =
        (λₗ m).inv ≫ η_ c cᘁ ⊵ₗ m ≫ (αₗ c cᘁ m).hom ≫
          c ⊴ₗ adj.homEquiv _ _ (δₗ (actionRight (FGModuleCat.{0} ℚ) V) cᘁ m ≫
            cᘁ ⊴ₗ ((actionRight (FGModuleCat.{0} ℚ) V).map f ≫ adj.counit.app (c ⊙ₗ n)) ≫
              (αₗ cᘁ c n).inv ≫ ε_ c cᘁ ⊵ₗ n ≫ (λₗ n).hom) := by
  intro V adj f
  exact adj.rightAdjointLeftLinear_δₗ_eq_chain c n f

/-- Finite-dimensional rational vector spaces acting on themselves (left duals through the
symmetry), `V = ℚ²` and `W` its left dual: the structure map `(c ⊗ m) ⊗ W ⟶ c ⊗ (m ⊗ W)` of
the left adjoint `- ⊗ W` of `- ⊗ V` is the associator, and its inverse is the inverse of the
associator. -/
theorem vec_leftAdjoint (c m : FGModuleCat.{0} ℚ) :
    letI : LeftRigidCategory (FGModuleCat.{0} ℚ) :=
      BraidedCategory.leftRigidCategoryOfRightRigidCategory
    let V := FGModuleCat.of ℚ (Fin 2 → ℚ)
    let W : FGModuleCat.{0} ℚ := ᘁV
    Adjunction.leftAdjointLeftLinear.mate (tensorRightActionAdjunction W V) c m = (α_ c m W).hom ∧
      ((tensorRightActionAdjunction W V).leftAdjointLeftLinear (C := FGModuleCat.{0} ℚ)).μₗ c m =
        (α_ c m W).inv := by
  let _ : LeftRigidCategory (FGModuleCat.{0} ℚ) :=
    BraidedCategory.leftRigidCategoryOfRightRigidCategory
  exact ⟨selfAction_leftAdjoint_mate _ _ c m, selfAction_leftAdjoint_μₗ _ _ c m⟩

end Vec

section Chain

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction C N]
  {F : M ⥤ N} {G : N ⥤ M}

/-- A triangle identity of the duality adjunction of an exact pairing of `c` and `d`
(evaluation `d ⊗ c ⟶ 𝟙_ C`): `c ⊙ₗ b ⟶ c ⊙ₗ d ⊙ₗ c ⊙ₗ b ⟶ c ⊙ₗ b` is the identity. -/
theorem actionZigzagOfExactPairing (c d : C) [ExactPairing c d] (b : M) :
    (λₗ (c ⊙ₗ b)).inv ≫ η_ c d ⊵ₗ (c ⊙ₗ b) ≫ (αₗ c d (c ⊙ₗ b)).hom ≫
      c ⊴ₗ ((αₗ d c b).inv ≫ ε_ c d ⊵ₗ b ≫ (λₗ b).hom) = 𝟙 _ :=
  letI : HasRightDual c := ⟨d⟩
  actionZigzag C c b

/-- The duality adjunction of a module category: for an exact pairing of `c` and `d` in `C`
(evaluation `d ⊗ c ⟶ 𝟙_ C`, so that `d` is what the source calls the left dual of `c`), the
bijection `Hom(d ⊙ₗ a, b) ≃ Hom(a, c ⊙ₗ b)`: a map `h` goes to
`a ⟶ c ⊙ₗ d ⊙ₗ a ⟶ c ⊙ₗ b`, the coevaluation followed by `c` acting on `h`, and a map `g` comes
from `d ⊙ₗ a ⟶ d ⊙ₗ c ⊙ₗ b ⟶ b`, `d` acting on `g` followed by the evaluation. -/
def dualityHomEquiv (c d : C) [ExactPairing c d] (a b : M) : (d ⊙ₗ a ⟶ b) ≃ (a ⟶ c ⊙ₗ b) where
  toFun h := (λₗ a).inv ≫ η_ c d ⊵ₗ a ≫ (αₗ c d a).hom ≫ c ⊴ₗ h
  invFun g := d ⊴ₗ g ≫ (αₗ d c b).inv ≫ ε_ c d ⊵ₗ b ≫ (λₗ b).hom
  left_inv h := by
    have hz := actionZigzagLeftDual c d a
    have key : d ⊴ₗ c ⊴ₗ h ≫ (αₗ d c b).inv ≫ ε_ c d ⊵ₗ b ≫ (λₗ b).hom =
        (αₗ d c (d ⊙ₗ a)).inv ≫ ε_ c d ⊵ₗ (d ⊙ₗ a) ≫ (λₗ (d ⊙ₗ a)).hom ≫ h := by
      rw [actionUnitIso_hom_naturality, ← action_exchange_assoc, tensor_actionHomRight_assoc,
        Iso.inv_hom_id_assoc]
    change d ⊴ₗ ((λₗ a).inv ≫ η_ c d ⊵ₗ a ≫ (αₗ c d a).hom ≫ c ⊴ₗ h) ≫ (αₗ d c b).inv ≫
      ε_ c d ⊵ₗ b ≫ (λₗ b).hom = h
    rw [show (λₗ a).inv ≫ η_ c d ⊵ₗ a ≫ (αₗ c d a).hom ≫ c ⊴ₗ h =
      ((λₗ a).inv ≫ η_ c d ⊵ₗ a ≫ (αₗ c d a).hom) ≫ c ⊴ₗ h by simp only [Category.assoc],
      actionHomRight_comp, Category.assoc, key, reassoc_of% hz]
  right_inv g := by
    have hz := actionZigzagOfExactPairing c d b
    have key : (λₗ a).inv ≫ η_ c d ⊵ₗ a ≫ (αₗ c d a).hom ≫ c ⊴ₗ d ⊴ₗ g =
        g ≫ (λₗ (c ⊙ₗ b)).inv ≫ η_ c d ⊵ₗ (c ⊙ₗ b) ≫ (αₗ c d (c ⊙ₗ b)).hom := by
      rw [← actionUnitIso_inv_naturality_assoc, action_exchange_assoc,
        tensor_actionHomRight_assoc, Iso.inv_hom_id, Category.comp_id]
    change (λₗ a).inv ≫ η_ c d ⊵ₗ a ≫ (αₗ c d a).hom ≫
      c ⊴ₗ (d ⊴ₗ g ≫ (αₗ d c b).inv ≫ ε_ c d ⊵ₗ b ≫ (λₗ b).hom) = g
    rw [actionHomRight_comp, reassoc_of% key, hz, Category.comp_id]

/-- The inverse structure map `G (c ⊙ₗ n) ⟶ c ⊙ₗ G n` of the right adjoint is the map that the
Yoneda lemma attaches to the composite of
`Hom(m, G (c ⊙ₗ n)) ≃ Hom(F m, c ⊙ₗ n)` (the adjunction),
`Hom(F m, c ⊙ₗ n) ≃ Hom(cᘁ ⊙ₗ F m, n)` (the duality adjunction),
`Hom(cᘁ ⊙ₗ F m, n) ⟶ Hom(F (cᘁ ⊙ₗ m), n)` (the structure map of `F`; a bijection when `F` is
a module functor),
`Hom(F (cᘁ ⊙ₗ m), n) ≃ Hom(cᘁ ⊙ₗ m, G n)` (the adjunction) and
`Hom(cᘁ ⊙ₗ m, G n) ≃ Hom(m, c ⊙ₗ G n)` (the duality adjunction). -/
theorem rightAdjointLeftLinear_δₗ_eq_dualityHomEquiv [RightRigidCategory C] (adj : F ⊣ G)
    [F.OplaxLeftLinear C] (c : C) (n : N) {m : M} (f : m ⟶ G.obj (c ⊙ₗ n)) :
    f ≫ (adj.rightAdjointLeftLinear (C := C)).δₗ c n =
      dualityHomEquiv c cᘁ m (G.obj n)
        (adj.homEquiv (cᘁ ⊙ₗ m) n
          (δₗ F cᘁ m ≫
            (dualityHomEquiv c cᘁ (F.obj m) n).symm ((adj.homEquiv m (c ⊙ₗ n)).symm f))) := by
  rw [adj.rightAdjointLeftLinear_δₗ_eq_chain c n f, Adjunction.homEquiv_counit]
  rfl

/-- The inverse structure map `c ⊙ₗ F m ⟶ F (c ⊙ₗ m)` of the left adjoint is the map that the
Yoneda lemma attaches to the composite of
`Hom(F (c ⊙ₗ m), n) ≃ Hom(c ⊙ₗ m, G n)` (the adjunction),
`Hom(c ⊙ₗ m, G n) ≃ Hom(m, ᘁc ⊙ₗ G n)` (the duality adjunction),
`Hom(m, ᘁc ⊙ₗ G n) ⟶ Hom(m, G (ᘁc ⊙ₗ n))` (the structure map of `G`; a bijection when `G` is
a module functor),
`Hom(m, G (ᘁc ⊙ₗ n)) ≃ Hom(F m, ᘁc ⊙ₗ n)` (the adjunction) and
`Hom(F m, ᘁc ⊙ₗ n) ≃ Hom(c ⊙ₗ F m, n)` (the duality adjunction). -/
theorem leftAdjointLeftLinear_μₗ_eq_dualityHomEquiv [LeftRigidCategory C] (adj : F ⊣ G)
    [G.LaxLeftLinear C] (c : C) (m : M) {n : N} (g : F.obj (c ⊙ₗ m) ⟶ n) :
    (adj.leftAdjointLeftLinear (C := C)).μₗ c m ≫ g =
      (dualityHomEquiv (ᘁc) c (F.obj m) n).symm
        ((adj.homEquiv m ((ᘁc : C) ⊙ₗ n)).symm
          (dualityHomEquiv (ᘁc) c m (G.obj n) (adj.homEquiv (c ⊙ₗ m) n g) ≫
            μₗ G (ᘁc : C) n)) := by
  have key : F.map ((λₗ m).inv ≫ η_ (ᘁc : C) c ⊵ₗ m ≫ (αₗ (ᘁc : C) c m).hom) ≫
        Adjunction.leftAdjointLeftLinear.mate adj (ᘁc : C) (c ⊙ₗ m) ≫ (ᘁc : C) ⊴ₗ g =
      (adj.homEquiv m ((ᘁc : C) ⊙ₗ n)).symm ((λₗ m).inv ≫ η_ (ᘁc : C) c ⊵ₗ m ≫
        (αₗ (ᘁc : C) c m).hom ≫ (ᘁc : C) ⊴ₗ adj.homEquiv (c ⊙ₗ m) n g ≫ μₗ G (ᘁc : C) n) := by
    apply (adj.homEquiv _ _).injective
    rw [Equiv.apply_symm_apply, Adjunction.homEquiv_naturality_left,
      Adjunction.homEquiv_naturality_right, Adjunction.leftAdjointLeftLinear.mate,
      Equiv.apply_symm_apply]
    simp only [Category.assoc]
    rw [← μₗ_naturality_right, ← actionHomRight_comp_assoc, ← Adjunction.homEquiv_unit]
  change (c ⊴ₗ (F.map ((λₗ m).inv ≫ η_ (ᘁc : C) c ⊵ₗ m ≫ (αₗ (ᘁc : C) c m).hom) ≫
        Adjunction.leftAdjointLeftLinear.mate adj (ᘁc : C) (c ⊙ₗ m)) ≫
      (αₗ c (ᘁc : C) (F.obj (c ⊙ₗ m))).inv ≫ ε_ (ᘁc : C) c ⊵ₗ F.obj (c ⊙ₗ m) ≫
        (λₗ (F.obj (c ⊙ₗ m))).hom) ≫ g =
    c ⊴ₗ ((adj.homEquiv m ((ᘁc : C) ⊙ₗ n)).symm (((λₗ m).inv ≫ η_ (ᘁc : C) c ⊵ₗ m ≫
        (αₗ (ᘁc : C) c m).hom ≫ (ᘁc : C) ⊴ₗ adj.homEquiv (c ⊙ₗ m) n g) ≫ μₗ G (ᘁc : C) n)) ≫
      (αₗ c (ᘁc : C) n).inv ≫ ε_ (ᘁc : C) c ⊵ₗ n ≫ (λₗ n).hom
  simp only [Category.assoc]
  rw [actionUnitIso_hom_naturality, ← action_exchange_assoc, tensor_actionHomRight_assoc,
    Iso.inv_hom_id_assoc, ← actionHomRight_comp_assoc, Category.assoc, key]

/-- The two constructions are inverse to each other (structure maps of the right adjoint): if
the structure maps of `F` are the ones that `Adjunction.leftAdjointLeftLinear` constructs from
structure maps of `G`, then the structure maps that `Adjunction.rightAdjointLeftLinear`
constructs from them in turn are those of `G`. -/
theorem rightAdjoint_mate_of_leftAdjoint_mate (adj : F ⊣ G) [F.OplaxLeftLinear C]
    [G.LaxLeftLinear C]
    (h : ∀ (c : C) (m : M), δₗ F c m = Adjunction.leftAdjointLeftLinear.mate adj c m) (c : C)
    (n : N) : Adjunction.rightAdjointLeftLinear.mate adj c n = μₗ G c n := by
  rw [Adjunction.rightAdjointLeftLinear.mate, h, Adjunction.homEquiv_naturality_right,
    Adjunction.leftAdjointLeftLinear.mate, Equiv.apply_symm_apply, Category.assoc,
    ← μₗ_naturality_right, ← actionHomRight_comp_assoc, Adjunction.right_triangle_components,
    actionHomRight_id, Category.id_comp]

/-- The two constructions are inverse to each other (structure maps of the left adjoint): if
the structure maps of `G` are the ones that `Adjunction.rightAdjointLeftLinear` constructs from
structure maps of `F`, then the structure maps that `Adjunction.leftAdjointLeftLinear`
constructs from them in turn are those of `F`. -/
theorem leftAdjoint_mate_of_rightAdjoint_mate (adj : F ⊣ G) [F.OplaxLeftLinear C]
    [G.LaxLeftLinear C]
    (h : ∀ (c : C) (n : N), μₗ G c n = Adjunction.rightAdjointLeftLinear.mate adj c n) (c : C)
    (m : M) : Adjunction.leftAdjointLeftLinear.mate adj c m = δₗ F c m := by
  rw [Adjunction.leftAdjointLeftLinear.mate, h, Adjunction.homEquiv_naturality_left_symm,
    Adjunction.rightAdjointLeftLinear.mate]
  dsimp only [Functor.comp_obj, Functor.id_obj]
  rw [Equiv.symm_apply_apply, δₗ_naturality_right_assoc, ← actionHomRight_comp,
    Adjunction.left_triangle_components, actionHomRight_id, Category.comp_id]

end Chain

section Doctrinal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction C N]
  {F : M ⥤ N} {G : N ⥤ M}

/-- The structure maps of the right adjoint of a module functor are isomorphisms when the objects
of `C` have right duals. -/
theorem isIso_rightAdjoint_mate [RightRigidCategory C] (adj : F ⊣ G) [F.OplaxLeftLinear C] (c : C)
    (n : N) : IsIso (Adjunction.rightAdjointLeftLinear.mate adj c n) :=
  ⟨(adj.rightAdjointLeftLinear (C := C)).δₗ c n, (adj.rightAdjointLeftLinear (C := C)).μₗ_comp_δₗ c n,
    (adj.rightAdjointLeftLinear (C := C)).δₗ_comp_μₗ c n⟩

/-- The structure maps of the left adjoint of a module functor are isomorphisms when the objects
of `C` have left duals. -/
theorem isIso_leftAdjoint_mate [LeftRigidCategory C] (adj : F ⊣ G) [G.LaxLeftLinear C] (c : C)
    (m : M) : IsIso (Adjunction.leftAdjointLeftLinear.mate adj c m) :=
  ⟨(adj.leftAdjointLeftLinear (C := C)).μₗ c m, (adj.leftAdjointLeftLinear (C := C)).δₗ_comp_μₗ c m,
    (adj.leftAdjointLeftLinear (C := C)).μₗ_comp_δₗ c m⟩

end Doctrinal

end AdjointLeftLinearTests

end CategoryTheory
