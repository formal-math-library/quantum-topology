import Canon.Associator.DrinfeldSeries
import Canon.Lemmas.AffineGroup.InfinitesimalAction
import Canon.Lemmas.DrinfeldCategory.ConstantAction
import Canon.DrinfeldCategory.Linear
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The Drinfeld category of an affine algebraic group

Let `G` be an affine algebraic group over a field `k` of characteristic zero, given by its
coordinate ring `O`, with Lie algebra `g`.  Data for a deformation of `Rep G` are a symmetric
tensor `t` in `g ⊗ g` fixed by `G` and a Drinfeld associator `Φ`, a group-like series in two
noncommuting variables with the pentagon and hexagon relations.  They give a braided monoidal
category, linear over `k⟦ħ⟧`: the objects are the representations of `G`, the morphisms are the
series in `ħ` of morphisms of representations, the tensor product is that of representations, the associativity
constraint is `Φ(ħ t₁₂, ħ t₂₃)` after the reassociation and the braiding is the flip after
`exp (ħ t / 2)`.

## Main definitions

* `AffineGroup.DeformationData k O`: the pair of `t` and `Φ`, with their conditions.
* `AffineGroup.DeformedRep d`: the category of representations and series of morphisms.
* `AffineGroup.DeformedRep.drinfeldCategory d`: its braided monoidal structure, with a tensor
  product bilinear over `k⟦ħ⟧`.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u

attribute [local instance] LieRing.ofAssociativeRing

namespace AffineGroup

/-- The data that deform the representations of the affine group with coordinate ring `O`: a
tensor `t` in `g ⊗ g` that is symmetric and fixed by the group, the `(g ⊗ g)^G` of the symmetric
tensors, and a Drinfeld associator `Φ` in two noncommuting variables, normalised by the half
twist `exp (t / 2)`. -/
def DeformationData (k O : Type u) [Field k] [CharZero k] [CommRing O] [HopfAlgebra k O] :
    Type u :=
  {p : (lieAlgebra k O ⊗[k] lieAlgebra k O) × KV.Ass k (Fin 2) //
    (TensorProduct.comm k (lieAlgebra k O) (lieAlgebra k O) p.1 = p.1 ∧ IsFixedTensor p.1) ∧
      Associator.IsDrinfeldSeries p.2}

variable {k O : Type u} [Field k] [CharZero k] [CommRing O] [HopfAlgebra k O]

/-- The tensor `t` of the data. -/
def DeformationData.tensor (d : DeformationData k O) : lieAlgebra k O ⊗[k] lieAlgebra k O :=
  d.1.1

/-- The series `Φ` of the data. -/
def DeformationData.series (d : DeformationData k O) : KV.Ass k (Fin 2) :=
  d.1.2

theorem DeformationData.comm_tensor (d : DeformationData k O) :
    TensorProduct.comm k (lieAlgebra k O) (lieAlgebra k O) d.tensor = d.tensor :=
  d.2.1.1

theorem DeformationData.fixed_tensor (d : DeformationData k O) : IsFixedTensor d.tensor :=
  d.2.1.2

theorem DeformationData.isAssociator (d : DeformationData k O) :
    Associator.IsDrinfeldSeries d.series :=
  d.2.2

theorem DeformationData.isSymmInvariantTensor (d : DeformationData k O) :
    LieAlgebra.IsSymmInvariantTensor k d.tensor :=
  ⟨d.comm_tensor, d.fixed_tensor.lie_eq_zero⟩

/-- The type of objects of the deformed category: the representations of the group, that is the
finite-dimensional comodules over the coordinate ring. -/
def DeformedRep (_d : DeformationData k O) : Type (u + 1) :=
  FDComod k O

/-- A representation as an object of the deformed category. -/
abbrev DeformedRep.of (d : DeformationData k O) (M : FDComod k O) : DeformedRep d :=
  M

/-- The representation of an object of the deformed category. -/
abbrev DeformedRep.rep {d : DeformationData k O} (M : DeformedRep d) : FDComod k O :=
  M

namespace DeformedRep

variable {d : DeformationData k O}

/-- The morphisms are the series `∑ fₙ ħⁿ` of morphisms of representations; the identity is the
constant series and composition is the Cauchy product. -/
instance category : Category.{u} (DeformedRep d) where
  Hom M N := ℕ → (M.rep ⟶ N.rep)
  id M n := if n = 0 then 𝟙 M.rep else 0
  comp f g n := ∑ p ∈ Finset.antidiagonal n, f p.2 ≫ g p.1
  id_comp {M N} f := funext fun n => FDComod.hom_ext (by
    refine (FDComod.toLinearMap_sum _ _).trans (Eq.trans (Finset.sum_congr rfl fun p _ => ?_)
      (congrFun (FormalHom.comp_const_id fun i => FDComod.Hom.toLinearMap (f i)) n))
    obtain ⟨i, _ | j⟩ := p <;> rfl)
  comp_id {M N} f := funext fun n => FDComod.hom_ext (by
    refine (FDComod.toLinearMap_sum _ _).trans (Eq.trans (Finset.sum_congr rfl fun p _ => ?_)
      (congrFun (FormalHom.const_id_comp fun i => FDComod.Hom.toLinearMap (f i)) n))
    obtain ⟨_ | i, j⟩ := p <;> rfl)
  assoc {M N P Q} f g h := funext fun n => FDComod.hom_ext (by
    simp only [FDComod.toLinearMap_sum, FDComod.toLinearMap_comp]
    exact (congrFun (FormalHom.comp_assoc (fun i => FDComod.Hom.toLinearMap (h i))
      (fun i => FDComod.Hom.toLinearMap (g i)) (fun i => FDComod.Hom.toLinearMap (f i))) n).symm)

/-- The series of linear maps underlying a morphism. -/
def linearSeries {M N : DeformedRep d} (f : M ⟶ N) : ℕ → (M.rep →ₗ[k] N.rep) :=
  fun n => FDComod.Hom.toLinearMap (f n)

theorem linearSeries_injective {M N : DeformedRep d} :
    Function.Injective (linearSeries (M := M) (N := N)) :=
  fun _ _ h => funext fun n => FDComod.hom_ext (congrFun h n)

theorem linearSeries_comp {M N P : DeformedRep d} (f : M ⟶ N) (g : N ⟶ P) :
    linearSeries (f ≫ g) = FormalHom.comp (linearSeries g) (linearSeries f) :=
  funext fun _ => FDComod.toLinearMap_sum _ _

theorem linearSeries_id (M : DeformedRep d) :
    linearSeries (𝟙 M) = FormalHom.const LinearMap.id :=
  funext fun n => by cases n <;> rfl

/-- A morphism of representations, as a series that is constant in `ħ`. -/
def constHom {M N : DeformedRep d} (f : M.rep ⟶ N.rep) : M ⟶ N :=
  fun n => if n = 0 then f else 0

theorem linearSeries_constHom {M N : DeformedRep d} (f : M.rep ⟶ N.rep) :
    linearSeries (constHom f) = FormalHom.const (FDComod.Hom.toLinearMap f) :=
  funext fun n => by cases n <;> rfl

/-- Morphisms are added coefficient by coefficient, and composition is additive in each
argument. -/
instance preadditive : Preadditive (DeformedRep d) where
  homGroup M N := inferInstanceAs (AddCommGroup (ℕ → (M.rep ⟶ N.rep)))
  add_comp _ _ _ f f' g := linearSeries_injective (by
    rw [linearSeries_comp]
    exact (FormalHom.comp_add _ _ _).trans
      (congrArg₂ (· + ·) (linearSeries_comp f g).symm (linearSeries_comp f' g).symm))
  comp_add _ _ _ f g g' := linearSeries_injective (by
    rw [linearSeries_comp]
    exact (FormalHom.add_comp _ _ _).trans
      (congrArg₂ (· + ·) (linearSeries_comp f g).symm (linearSeries_comp f g').symm))

/-- A power series of scalars multiplies a series of morphisms by the Cauchy product:
`(a • f)ₙ = ∑_{i + j = n} aᵢ • fⱼ`. -/
noncomputable instance homSMul (M N : DeformedRep d) : SMul (PowerSeries k) (M ⟶ N) :=
  ⟨fun a f n => ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 a • f p.2⟩

theorem linearSeries_smul {M N : DeformedRep d} (a : PowerSeries k) (f : M ⟶ N) :
    linearSeries (a • f) = FormalHom.comp
      (FormalHom.ofSeries (PowerSeries.map (algebraMap k (Module.End k N.rep.carrier)) a))
      (linearSeries f) :=
  funext fun _ => (FDComod.toLinearMap_sum _ _).trans (Finset.sum_congr rfl fun p _ => by
    rw [FormalHom.ofSeries_apply, PowerSeries.coeff_map]
    rfl)

/-- The morphisms between two objects form a module over `k⟦ħ⟧`. -/
noncomputable instance homModule (M N : DeformedRep d) : Module (PowerSeries k) (M ⟶ N) where
  one_smul f := linearSeries_injective
    ((linearSeries_smul _ _).trans (TopologicallyFreeLieModule.smul_one_val _))
  mul_smul a b f := linearSeries_injective (by
    rw [linearSeries_smul, linearSeries_smul, linearSeries_smul]
    exact TopologicallyFreeLieModule.mul_smul_val a b _)
  smul_zero a := linearSeries_injective ((linearSeries_smul _ _).trans (FormalHom.comp_zero _))
  smul_add a f g := linearSeries_injective ((linearSeries_smul _ _).trans
    ((FormalHom.comp_add _ _ _).trans
      (congrArg₂ (· + ·) (linearSeries_smul a f).symm (linearSeries_smul a g).symm)))
  add_smul a b f := linearSeries_injective ((linearSeries_smul _ _).trans
    ((TopologicallyFreeLieModule.add_smul_val a b _).trans
      (congrArg₂ (· + ·) (linearSeries_smul a f).symm (linearSeries_smul b f).symm)))
  zero_smul f := linearSeries_injective ((linearSeries_smul _ _).trans
    (TopologicallyFreeLieModule.zero_smul_val _))

/-- The category is linear over `k⟦ħ⟧`. -/
noncomputable instance linear : Linear (PowerSeries k) (DeformedRep d) where
  smul_comp _ _ _ a f g := linearSeries_injective (by
    rw [linearSeries_comp, linearSeries_smul, linearSeries_smul, linearSeries_comp]
    exact TopologicallyFreeLieModule.comp_smul_val _ a _)
  comp_smul _ _ _ f a g := linearSeries_injective (by
    rw [linearSeries_comp, linearSeries_smul, linearSeries_smul, linearSeries_comp]
    exact FormalHom.comp_assoc _ _ _)

/-- An isomorphism of representations, as an isomorphism that is constant in `ħ`. -/
def constIso {M N : DeformedRep d} (e : M.rep ≅ N.rep) : M ≅ N where
  hom := constHom e.hom
  inv := constHom e.inv
  hom_inv_id := linearSeries_injective (by
    rw [linearSeries_comp, linearSeries_constHom, linearSeries_constHom,
      FormalHom.const_comp_const, ← FDComod.toLinearMap_comp, e.hom_inv_id, linearSeries_id]
    rfl)
  inv_hom_id := linearSeries_injective (by
    rw [linearSeries_comp, linearSeries_constHom, linearSeries_constHom,
      FormalHom.const_comp_const, ← FDComod.toLinearMap_comp, e.inv_hom_id, linearSeries_id]
    rfl)

/-- A power series of endomorphisms of a representation, as an endomorphism. -/
noncomputable def seriesHom (M : DeformedRep d) (a : PowerSeries (End M.rep)) : M ⟶ M :=
  fun n => @id (End M.rep) (PowerSeries.coeff n a)

variable (k) in
/-- Taking the underlying linear map, as a homomorphism of algebras of endomorphisms. -/
noncomputable def endToLinearMap (M : FDComod k O) : End M →ₐ[k] Module.End k M where
  toFun := FDComod.Hom.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem linearSeries_seriesHom (M : DeformedRep d) (a : PowerSeries (End M.rep)) :
    linearSeries (seriesHom M a) =
      FormalHom.ofSeries (PowerSeries.map (endToLinearMap k M.rep).toRingHom a) :=
  funext fun n => (PowerSeries.coeff_map (endToLinearMap k M.rep).toRingHom n a).symm

/-- An invertible power series of endomorphisms of a representation, as an automorphism. -/
noncomputable def seriesIso (M : DeformedRep d) (a b : PowerSeries (End M.rep)) (hab : a * b = 1)
    (hba : b * a = 1) : M ≅ M where
  hom := seriesHom M a
  inv := seriesHom M b
  hom_inv_id := linearSeries_injective (by
    rw [linearSeries_comp, linearSeries_seriesHom, linearSeries_seriesHom, linearSeries_id,
      ← FormalHom.ofSeries_mul, ← map_mul, hba, map_one, FormalHom.ofSeries_one])
  inv_hom_id := linearSeries_injective (by
    rw [linearSeries_comp, linearSeries_seriesHom, linearSeries_seriesHom, linearSeries_id,
      ← FormalHom.ofSeries_mul, ← map_mul, hab, map_one, FormalHom.ofSeries_one])

/-- The action of `t` on the tensor product of two representations, a morphism of
representations as `t` is fixed by the group. -/
noncomputable def tensorEnd (d : DeformationData k O) (M N : FDComod k O) : End (M ⊗ N) :=
  FDComod.ofHom (pairAction O M N d.tensor) (d.fixed_tensor.pairAction_mem_homSubmodule M N)

/-- The action of `t` on the first two factors of `M ⊗ (N ⊗ P)`. -/
noncomputable def tensorEnd₁₂ (d : DeformationData k O) (M N P : FDComod k O) :
    End (M ⊗ (N ⊗ P)) :=
  (α_ M N P).inv ≫ tensorEnd d M N ▷ P ≫ (α_ M N P).hom

/-- The action of `t` on the last two factors of `M ⊗ (N ⊗ P)`. -/
noncomputable def tensorEnd₂₃ (d : DeformationData k O) (M N P : FDComod k O) :
    End (M ⊗ (N ⊗ P)) :=
  M ◁ tensorEnd d N P

/-- The tensor product of two representations, as an object. -/
noncomputable abbrev tensorRep (M N : DeformedRep d) : DeformedRep d := of d (M.rep ⊗ N.rep)

/-- The associativity constraint: the reassociation followed by the action of
`Φ(ħ t₁₂, ħ t₂₃)`, the coefficient of `ħⁿ` being the part of degree `n` of `Φ` on `t₁₂` and
`t₂₃`; its inverse is the action of `Φ(ħ t₂₃, ħ t₁₂)` followed by the reassociation. -/
noncomputable def assocIso (M N P : DeformedRep d) :
    tensorRep (tensorRep M N) P ≅ tensorRep M (tensorRep N P) :=
  constIso (α_ M.rep N.rep P.rep) ≪≫
    seriesIso (tensorRep M (tensorRep N P))
      (Associator.eval d.series (tensorEnd₁₂ d M.rep N.rep P.rep)
        (tensorEnd₂₃ d M.rep N.rep P.rep))
      (Associator.eval d.series (tensorEnd₂₃ d M.rep N.rep P.rep)
        (tensorEnd₁₂ d M.rep N.rep P.rep))
      (d.isAssociator.eval_swap_mul _ _) (d.isAssociator.eval_swap_mul _ _)

/-- The flip of the two factors of a tensor product of representations. -/
noncomputable def flipIso (M N : FDComod k O) : M ⊗ N ≅ N ⊗ M :=
  FDComod.isoOfLinearEquiv (TensorProduct.comm k M.carrier N.carrier) (by
    have key : ∀ (x : M ⊗[k] O) (y : N ⊗[k] O),
        FDComod.mulTensor k N M O (y ⊗ₜ x) =
          (TensorProduct.comm k M.carrier N.carrier).toLinearMap.rTensor O
            (FDComod.mulTensor k M N O (x ⊗ₜ y)) := by
      intro x y
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x x' h h' => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, h, h']
      | tmul m a =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add y y' h h' =>
          simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, h, h']
        | tmul n b => simp [mul_comm]
    exact TensorProduct.ext' fun m n => key (M.coact m) (N.coact n))

/-- The braiding: the action of `exp (ħ t / 2) = ∑ (ħ t / 2) ^ n / n !` followed by the flip. -/
noncomputable def braidingIso (M N : DeformedRep d) : tensorRep M N ≅ tensorRep N M :=
  seriesIso (tensorRep M N) (PowerSeries.halfExp k (tensorEnd d M.rep N.rep))
      (PowerSeries.halfExp k (-tensorEnd d M.rep N.rep))
      (PowerSeries.halfExp_mul_neg k _) (PowerSeries.halfExp_neg_mul k _) ≪≫
    constIso (flipIso M.rep N.rep)

/-- A representation tensored with a series of morphisms, term by term. -/
def whiskerLeftHom (M : DeformedRep d) {N N' : DeformedRep d} (f : N ⟶ N') :
    tensorRep M N ⟶ tensorRep M N' :=
  fun n => M.rep ◁ f n

/-- A series of morphisms tensored with a representation, term by term. -/
def whiskerRightHom {M M' : DeformedRep d} (f : M ⟶ M') (N : DeformedRep d) :
    tensorRep M N ⟶ tensorRep M' N :=
  fun n => f n ▷ N.rep

theorem linearSeries_whiskerLeftHom (M : DeformedRep d) {N N' : DeformedRep d} (f : N ⟶ N') :
    linearSeries (whiskerLeftHom M f) = FormalHom.lTensor M.rep.carrier (linearSeries f) :=
  rfl

theorem linearSeries_whiskerRightHom {M M' : DeformedRep d} (f : M ⟶ M') (N : DeformedRep d) :
    linearSeries (whiskerRightHom f N) = FormalHom.rTensor N.rep.carrier (linearSeries f) :=
  rfl

section Comparison

open TopologicallyFreeLieModule UniversalEnvelopingAlgebra

/-- The topologically free module of the Lie algebra of an object. -/
noncomputable abbrev toModule (M : DeformedRep d) :
    TopologicallyFreeLieModule k (lieAlgebra k O) :=
  constModule M.rep.carrier (infinitesimalAction M.rep)

theorem tensorObj_toModule (M N : DeformedRep d) :
    TopologicallyFreeLieModule.tensorObj (toModule M) (toModule N) = toModule (tensorRep M N) :=
  tensorObj_constModule (infinitesimalAction M.rep) (infinitesimalAction N.rep)
    (infinitesimalAction (FDComod.tensorObj M.rep N.rep))
    (infinitesimalAction_tensorObj M.rep N.rep)

theorem unit_eq_toModule :
    TopologicallyFreeLieModule.unit k (lieAlgebra k O) =
      toModule (of d (FDComod.unitObj k O)) :=
  unit_eq_constModule (infinitesimalAction (FDComod.unitObj k O)) infinitesimalAction_unitObj

theorem isEquivariant_linearSeries {M N : DeformedRep d} (f : M ⟶ N) :
    IsEquivariant (toModule M) (toModule N) (linearSeries f) :=
  isEquivariant_constModule (infinitesimalAction M.rep) (infinitesimalAction N.rep)
    fun x n => infinitesimalAction_comm (f n) x

variable (d) in
/-- The value `Φ(t₁₂, t₂₃)` in the third tensor power of the enveloping algebra. -/
noncomputable abbrev algSeries :
    PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k (lieAlgebra k O)) :=
  Associator.eval d.series (legPair k _ 3 0 1 d.tensor) (legPair k _ 3 1 2 d.tensor)

theorem isAlgAssociator_algSeries (d : DeformationData k O) :
    LieAlgebra.IsAlgAssociator k (lieAlgebra k O) d.tensor (algSeries d) :=
  d.isAssociator.isAlgAssociator_eval d.isSymmInvariantTensor

theorem isUnit_algSeries (d : DeformationData k O) : IsUnit (algSeries d) :=
  isUnit_iff_exists.2 ⟨_, d.isAssociator.eval_swap_mul _ _, d.isAssociator.eval_swap_mul _ _⟩

theorem linearSeries_assocIso_hom (M N P : DeformedRep d)
    {X Y Z : TopologicallyFreeLieModule k (lieAlgebra k O)}
    (hX : X = toModule M) (hY : Y = toModule N) (hZ : Z = toModule P) :
    HEq (linearSeries (assocIso M N P).hom) (assocSeries (algSeries d) X Y Z) := by
  subst hX hY hZ
  refine heq_of_eq (Eq.trans ?_ (assocSeries_eval_constModule (infinitesimalAction M.rep)
    (infinitesimalAction N.rep) (infinitesimalAction P.rep) (isUnit_algSeries d)
    (isAlgAssociator_algSeries d).invariant).symm)
  change linearSeries (constHom _ ≫ seriesHom _ _) = _
  rw [linearSeries_comp, linearSeries_constHom, linearSeries_seriesHom, Associator.map_eval,
    FormalHom.comp_const]
  rfl

theorem linearSeries_assocIso_inv (M N P : DeformedRep d)
    {X Y Z : TopologicallyFreeLieModule k (lieAlgebra k O)}
    (hX : X = toModule M) (hY : Y = toModule N) (hZ : Z = toModule P) :
    HEq (linearSeries (assocIso M N P).inv) (assocInvSeries (algSeries d) X Y Z) := by
  subst hX hY hZ
  refine heq_of_eq (Eq.trans ?_ (assocInvSeries_eval_constModule (infinitesimalAction M.rep)
    (infinitesimalAction N.rep) (infinitesimalAction P.rep)
    (isAlgAssociator_algSeries d).invariant
    (d.isAssociator.eval_swap_mul _ _) (d.isAssociator.eval_swap_mul _ _)).symm)
  change linearSeries (seriesHom _ _ ≫ constHom _) = _
  rw [linearSeries_comp, linearSeries_constHom, linearSeries_seriesHom, Associator.map_eval,
    FormalHom.const_comp]
  rfl

theorem linearSeries_braidingIso_hom (M N : DeformedRep d)
    {X Y : TopologicallyFreeLieModule k (lieAlgebra k O)}
    (hX : X = toModule M) (hY : Y = toModule N) :
    HEq (linearSeries (braidingIso M N).hom) (braidSeries d.tensor X Y) := by
  subst hX hY
  refine heq_of_eq (Eq.trans ?_ (braidSeries_constModule (infinitesimalAction M.rep)
    (infinitesimalAction N.rep) d.fixed_tensor.lie_eq_zero).symm)
  change linearSeries (seriesHom _ _ ≫ constHom _) = _
  rw [linearSeries_comp, linearSeries_constHom, linearSeries_seriesHom,
    PowerSeries.map_halfExp, FormalHom.const_comp]
  funext n
  rw [FormalHom.ofSeries_apply, PowerSeries.coeff_halfExp]
  rfl

end Comparison

open TopologicallyFreeLieModule in
/-- The monoidal structure: the tensor product and the unit of representations, tensor products
of morphisms extended linearly in `ħ`, the constraint `assocIso` and the unit constraints of
representations. -/
noncomputable instance monoidalCategory : MonoidalCategory (DeformedRep d) where
  tensorObj := tensorRep
  whiskerLeft M _ _ f := whiskerLeftHom M f
  whiskerRight f N := whiskerRightHom f N
  tensorUnit := of d (FDComod.unitObj k O)
  associator := assocIso
  leftUnitor M := constIso (λ_ M.rep)
  rightUnitor M := constIso (ρ_ M.rep)
  tensorHom_def _ _ := rfl
  id_tensorHom_id M N := linearSeries_injective (by
    rw [linearSeries_comp, linearSeries_whiskerLeftHom, linearSeries_whiskerRightHom,
      linearSeries_id, linearSeries_id, linearSeries_id]
    rw [FormalHom.rTensor_const_id, FormalHom.lTensor_const_id, FormalHom.const_id_comp])
  tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ := linearSeries_injective (by
    simp only [linearSeries_comp, linearSeries_whiskerLeftHom, linearSeries_whiskerRightHom]
    rw [FormalHom.lTensor_comp, FormalHom.rTensor_comp, FormalHom.comp_assoc,
      ← FormalHom.comp_assoc (FormalHom.rTensor _ (linearSeries g₁)),
      FormalHom.rTensor_comp_lTensor, FormalHom.comp_assoc, FormalHom.comp_assoc])
  whiskerLeft_id M N := linearSeries_injective (by
    rw [linearSeries_whiskerLeftHom, linearSeries_id, linearSeries_id]
    exact FormalHom.lTensor_const_id)
  id_whiskerRight M N := linearSeries_injective (by
    rw [linearSeries_whiskerRightHom, linearSeries_id, linearSeries_id]
    exact FormalHom.rTensor_const_id)
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := linearSeries_injective (by
    simp only [linearSeries_comp, linearSeries_whiskerLeftHom, linearSeries_whiskerRightHom]
    rw [eq_of_heq (linearSeries_assocIso_hom X₁ X₂ X₃ rfl rfl rfl),
      eq_of_heq (linearSeries_assocIso_hom Y₁ Y₂ Y₃ rfl rfl rfl)]
    exact (assocSeries_naturality (algSeries d) (isEquivariant_linearSeries f₁)
      (isEquivariant_linearSeries f₂) (isEquivariant_linearSeries f₃) :))
  leftUnitor_naturality {M N} f := linearSeries_injective (by
    simp only [linearSeries_comp, linearSeries_whiskerLeftHom, constIso, linearSeries_constHom]
    exact FormalHom.lid_lTensor (linearSeries f))
  rightUnitor_naturality {M N} f := linearSeries_injective (by
    simp only [linearSeries_comp, linearSeries_whiskerRightHom, constIso, linearSeries_constHom]
    exact FormalHom.rid_rTensor (linearSeries f))
  pentagon W X Y Z := linearSeries_injective (by
    simp only [linearSeries_comp, linearSeries_whiskerLeftHom, linearSeries_whiskerRightHom]
    rw [eq_of_heq (linearSeries_assocIso_hom W X Y rfl rfl rfl),
      eq_of_heq (linearSeries_assocIso_hom X Y Z rfl rfl rfl),
      eq_of_heq (linearSeries_assocIso_hom W (tensorRep X Y) Z rfl (tensorObj_toModule X Y) rfl),
      eq_of_heq (linearSeries_assocIso_hom W X (tensorRep Y Z) rfl rfl (tensorObj_toModule Y Z)),
      eq_of_heq (linearSeries_assocIso_hom (tensorRep W X) Y Z (tensorObj_toModule W X) rfl rfl)]
    exact (pentagon_assocSeries (isUnit_algSeries d) (isAlgAssociator_algSeries d).invariant
      (isAlgAssociator_algSeries d).pentagon (toModule W) (toModule X) (toModule Y) (toModule Z) :))
  triangle M N := linearSeries_injective (by
    simp only [linearSeries_comp, linearSeries_whiskerLeftHom, linearSeries_whiskerRightHom,
      constIso, linearSeries_constHom]
    rw [eq_of_heq (linearSeries_assocIso_hom M (of d (FDComod.unitObj k O)) N rfl unit_eq_toModule rfl)]
    exact ((triangle_assocSeries_iff (isUnit_algSeries d) (isAlgAssociator_algSeries d).invariant
      (toModule M) (toModule N)).2 :)
        (by rw [(isAlgAssociator_algSeries d).counit 1, map_one]))

/-- The tensor product of morphisms is additive in each argument. -/
instance monoidalPreadditive : MonoidalPreadditive (DeformedRep d) where
  whiskerLeft_zero {X _ _} := funext fun _ =>
    (MonoidalPreadditive.whiskerLeft_zero (X := X.rep) :)
  zero_whiskerRight {X _ _} := funext fun _ =>
    (MonoidalPreadditive.zero_whiskerRight (X := X.rep) :)
  whiskerLeft_add {X _ _} f g := funext fun n =>
    (MonoidalPreadditive.whiskerLeft_add (X := X.rep) (f n) (g n) :)
  add_whiskerRight {X _ _} f g := funext fun n =>
    (MonoidalPreadditive.add_whiskerRight (X := X.rep) (f n) (g n) :)

/-- The tensor product of morphisms is linear over `k⟦ħ⟧` in each argument. -/
instance monoidalLinear : MonoidalLinear (PowerSeries k) (DeformedRep d) where
  whiskerLeft_smul M {_ _} a f := funext fun n =>
    (CategoryTheory.whiskerLeft_sum M.rep _ _).trans
      (Finset.sum_congr rfl fun _ _ => MonoidalLinear.whiskerLeft_smul _ _ _)
  smul_whiskerRight a {_ _} f M := funext fun n => by
    refine FDComod.hom_ext (Eq.trans ?_ (FDComod.toLinearMap_sum _ _).symm)
    exact ((congrArg (LinearMap.rTensor M.rep.carrier) (FDComod.toLinearMap_sum _ _)).trans
      (map_sum (LinearMap.rTensorHom M.rep.carrier) _ _)).trans
      (Finset.sum_congr rfl fun p _ => map_smul (LinearMap.rTensorHom M.rep.carrier) _ _)

open TopologicallyFreeLieModule in
/-- The braiding `flip ∘ exp (ħ t / 2)` makes the category braided, by the hexagon relations of
`Φ`. -/
noncomputable instance braidedCategory (d : DeformationData k O) :
    BraidedCategory (DeformedRep d) where
  braiding := braidingIso
  braiding_naturality_right M {N P} f := linearSeries_injective (by
    change linearSeries (whiskerLeftHom M f ≫ (braidingIso M P).hom) =
      linearSeries ((braidingIso M N).hom ≫ whiskerRightHom f M)
    simp only [linearSeries_comp, linearSeries_whiskerLeftHom, linearSeries_whiskerRightHom]
    rw [eq_of_heq (linearSeries_braidingIso_hom M N rfl rfl),
      eq_of_heq (linearSeries_braidingIso_hom M P rfl rfl)]
    exact (braidSeries_comp_lTensor d.tensor (toModule M) (isEquivariant_linearSeries f) :))
  braiding_naturality_left {M N} f P := linearSeries_injective (by
    change linearSeries (whiskerRightHom f P ≫ (braidingIso N P).hom) =
      linearSeries ((braidingIso M P).hom ≫ whiskerLeftHom P f)
    simp only [linearSeries_comp, linearSeries_whiskerLeftHom, linearSeries_whiskerRightHom]
    rw [eq_of_heq (linearSeries_braidingIso_hom M P rfl rfl),
      eq_of_heq (linearSeries_braidingIso_hom N P rfl rfl)]
    exact (braidSeries_comp_rTensor d.tensor (isEquivariant_linearSeries f) (toModule P) :))
  hexagon_forward M N P := linearSeries_injective (by
    change linearSeries ((assocIso M N P).hom ≫ (braidingIso M (tensorRep N P)).hom ≫
        (assocIso N P M).hom) =
      linearSeries (whiskerRightHom (braidingIso M N).hom P ≫ (assocIso N M P).hom ≫
        whiskerLeftHom N (braidingIso M P).hom)
    simp only [linearSeries_comp, linearSeries_whiskerLeftHom, linearSeries_whiskerRightHom]
    rw [eq_of_heq (linearSeries_assocIso_hom M N P rfl rfl rfl),
      eq_of_heq (linearSeries_assocIso_hom N P M rfl rfl rfl),
      eq_of_heq (linearSeries_assocIso_hom N M P rfl rfl rfl),
      eq_of_heq (linearSeries_braidingIso_hom M N rfl rfl),
      eq_of_heq (linearSeries_braidingIso_hom M P rfl rfl),
      eq_of_heq (linearSeries_braidingIso_hom M (tensorRep N P) rfl (tensorObj_toModule N P))]
    exact (hexagon_forward_iff d.fixed_tensor.lie_eq_zero (isUnit_algSeries d)
      (isAlgAssociator_algSeries d).invariant (toModule M) (toModule N) (toModule P)).2
        (by rw [(isAlgAssociator_algSeries d).hexagon]))
  hexagon_reverse M N P := linearSeries_injective (by
    change linearSeries ((assocIso M N P).inv ≫ (braidingIso (tensorRep M N) P).hom ≫
        (assocIso P M N).inv) =
      linearSeries (whiskerLeftHom M (braidingIso N P).hom ≫ (assocIso M P N).inv ≫
        whiskerRightHom (braidingIso M P).hom N)
    simp only [linearSeries_comp, linearSeries_whiskerLeftHom, linearSeries_whiskerRightHom]
    rw [eq_of_heq (linearSeries_assocIso_inv M N P rfl rfl rfl),
      eq_of_heq (linearSeries_assocIso_inv P M N rfl rfl rfl),
      eq_of_heq (linearSeries_assocIso_inv M P N rfl rfl rfl),
      eq_of_heq (linearSeries_braidingIso_hom M P rfl rfl),
      eq_of_heq (linearSeries_braidingIso_hom N P rfl rfl),
      eq_of_heq (linearSeries_braidingIso_hom (tensorRep M N) P (tensorObj_toModule M N) rfl)]
    exact (hexagon_reverse_iff d.fixed_tensor.lie_eq_zero (isAlgAssociator_algSeries d).invariant
      (isAlgAssociator_algSeries d).mul_swap (isAlgAssociator_algSeries d).swap_mul
      (toModule M) (toModule N) (toModule P)).2
        (by rw [LieAlgebra.hexagon_reverse_of_hexagon d.comm_tensor
          (isAlgAssociator_algSeries d).hexagon]))

/-- The **Drinfeld braided tensor category** of an affine algebraic group `G` over a field `k` of
characteristic zero, for a symmetric tensor `t` in `g ⊗ g` fixed by `G` and a Drinfeld associator
`Φ`.  Its objects are the representations of `G` and a morphism from `V` to `W` is a series
`∑ fₙ ħⁿ` with every `fₙ` in `Hom_G(V, W)`, a module over `k⟦ħ⟧` by the Cauchy product; composition
and tensor product are bilinear over `k⟦ħ⟧`.  The tensor product and the unit are those of
representations, extended linearly in `ħ`; the associativity isomorphism
`(U ⊗ V) ⊗ W ≅ U ⊗ (V ⊗ W)` is the action of `Φ(ħ t₁₂, ħ t₂₃)` after the reassociation; the
braiding `V ⊗ W ≅ W ⊗ V` is the flip after the action of `exp (ħ t / 2)`.  The pentagon and
hexagon relations of `Φ` are what makes this braided monoidal, and the terms of degree `0` in
`ħ` are the reassociation and the flip of `Rep G`.

See more: egno-tensor-categories p.285
See more: bzbj-integrating-quantum-groups p.15
Convention: `G` is affine and given by its coordinate ring, any commutative Hopf algebra `O`, so `Rep G` is the category of finite-dimensional comodules over `O` and `g` the point derivations at the counit; no finiteness of `O` is needed. The associator is normalised by the half twist, as the braiding `exp (ħ t / 2)` requires. -/
noncomputable def drinfeldCategory (d : DeformationData k O) :
    {_B : BraidedCategory (DeformedRep d) //
      ∃ _ : MonoidalPreadditive (DeformedRep d),
        MonoidalLinear (PowerSeries k) (DeformedRep d)} :=
  ⟨braidedCategory d, inferInstance, inferInstance⟩

end DeformedRep

end AffineGroup
