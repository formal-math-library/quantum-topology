import Canon.GradedModule.RightTensor
import Canon.Lemmas.GradedModule.Internal
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.Bifunctor
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Logic.Small.Defs

/-!
# The category of graded bimodules and their tensor product

The graded bimodules over two `ℤ`-graded algebras form a preadditive category, with the maps of
bimodules that preserve the degree. It has direct sums, the grading shifts `{a}`, and the tensor
product over the middle algebra, which gives the tensor product of complexes of graded bimodules.

## Main definitions

* `RightGradedModuleCat.GradedBimodule.shift`: the grading shift `M{a}`.
* `RightGradedModuleCat.GradedBimodule.tensorOver`: the bifunctor `(M, N) ↦ M ⊗_B N`.
* `RightGradedModuleCat.GradedBimodule.tensorComplex`: the tensor product of two complexes of
  graded bimodules over the middle algebra.
-/

universe u v w t

open CategoryTheory Limits MulOpposite

namespace RightGradedModuleCat.GradedBimodule

variable {k : Type w} [CommRing k] {A B C : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring C] [Algebra k C] {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
  {𝒞 : ℤ → Submodule k C} {Λ : Type v} [AddCommGroupWithOne Λ] [DecidableEq Λ]

/-! ### The category -/

/-- The maps of bimodules that preserve the degree. -/
def homSubgroup (G G' : GradedBimodule 𝒜 ℬ Λ) : AddSubgroup (G.carrier →+ G'.carrier) where
  carrier := {f | (∀ (a : A) x, f (a • x) = a • f x) ∧
    (∀ (b : Bᵐᵒᵖ) x, f (b • x) = b • f x) ∧ ∀ z, ∀ x ∈ G.deg z, f x ∈ G'.deg z}
  zero_mem' := ⟨by simp, by simp, fun z _ _ => (G'.deg z).zero_mem⟩
  add_mem' {f g} hf hg := ⟨fun a x => by simp [hf.1 a x, hg.1 a x, smul_add],
    fun b x => by simp [hf.2.1 b x, hg.2.1 b x, smul_add],
    fun z x hx => add_mem (hf.2.2 z x hx) (hg.2.2 z x hx)⟩
  neg_mem' {f} hf := ⟨fun a x => by simp [hf.1 a x], fun b x => by simp [hf.2.1 b x],
    fun z x hx => neg_mem (hf.2.2 z x hx)⟩

/-- The category of graded bimodules, with the maps of bimodules that preserve the degree. -/
instance category : Category.{u} (GradedBimodule 𝒜 ℬ Λ) where
  Hom G G' := homSubgroup G G'
  id G := ⟨AddMonoidHom.id _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ hx => hx⟩
  comp f g := ⟨g.1.comp f.1,
    fun a x => (congrArg g.1 (f.2.1 a x)).trans (g.2.1 a _),
    fun b x => (congrArg g.1 (f.2.2.1 b x)).trans (g.2.2.1 b _),
    fun z x hx => g.2.2.2 z _ (f.2.2.2 z x hx)⟩

/-- The degree-preserving maps of bimodules form abelian groups. -/
instance preadditive : Preadditive (GradedBimodule 𝒜 ℬ Λ) where
  homGroup G G' := AddSubgroup.toAddCommGroup (homSubgroup G G')
  add_comp _ _ _ f f' g := Subtype.ext (AddMonoidHom.comp_add g.1 f.1 f'.1)
  comp_add _ _ _ f g g' := Subtype.ext (AddMonoidHom.add_comp g.1 g'.1 f.1)

/-- Two morphisms with the same values are equal. -/
@[ext]
theorem hom_ext {G G' : GradedBimodule 𝒜 ℬ Λ} {f g : G ⟶ G'} (h : ∀ x, f.1 x = g.1 x) : f = g :=
  Subtype.ext (AddMonoidHom.ext h)

/-- A graded bimodule as a graded right module. -/
abbrev toRight (G : GradedBimodule 𝒜 ℬ Λ) : RightGradedModuleCat ℬ Λ where
  carrier := G.carrier
  deg := G.deg
  isInternal := G.isInternal
  smul_mem := G.op_smul_mem

/-- A map of graded bimodules as a map of graded right modules. -/
def toRightHom {G G' : GradedBimodule 𝒜 ℬ Λ} (f : G ⟶ G') : G.toRight ⟶ G'.toRight :=
  ⟨{ toFun := f.1, map_add' := map_add f.1, map_smul' := f.2.2.1 }, f.2.2.2⟩

/-! ### Direct sums -/

section DirectSum

open scoped DirectSum

variable {J : Type u} (G : J → GradedBimodule 𝒜 ℬ Λ)

/-- The degree `z` part of a direct sum: all components have degree `z`. -/
def sumDeg (z : Λ) : AddSubgroup (⨁ j, (G j).carrier) where
  carrier := {x | ∀ j, x j ∈ (G j).deg z}
  zero_mem' j := ((G j).deg z).zero_mem
  add_mem' hx hy j := add_mem (hx j) (hy j)
  neg_mem' hx j := neg_mem (hx j)

/-- A direct sum of graded bimodules is the internal direct sum of its degree parts. -/
theorem isInternal_sumDeg : DirectSum.IsInternal (sumDeg G) := by
  classical
  have map_apply : ∀ (z : Λ) (x : ⨁ j, (G j).carrier) (j : J),
      DirectSum.map (fun j => (G j).toRight.proj z) x j = (G j).toRight.proj z (x j) :=
    fun z x j => DirectSum.map_apply _ j x
  refine IdemModule.isInternal_of_proj _ (fun z => DirectSum.map fun j => (G j).toRight.proj z)
    (fun z x j => (map_apply z x j).symm ▸ (G j).toRight.proj_mem z _)
    (fun z x hx => DFinsupp.ext fun j => (map_apply z x j).trans ((G j).toRight.proj_of_mem (hx j)))
    (fun z z' h x hx => DFinsupp.ext fun j =>
      (map_apply z' x j).trans ((G j).toRight.proj_of_mem_ne (hx j) h))
    fun x => ?_
  suffices ∃ s : Finset Λ, ∀ t, s ⊆ t →
      ∑ z ∈ t, DirectSum.map (fun j => (G j).toRight.proj z) x = x by
    obtain ⟨s, hs⟩ := this
    exact ⟨s, hs s subset_rfl⟩
  induction x using DirectSum.induction_on with
  | zero => exact ⟨∅, fun t _ => by simp⟩
  | of j g =>
    obtain ⟨s, hs⟩ := (G j).toRight.exists_sum_proj g
    refine ⟨s, fun t ht => ?_⟩
    simp only [DirectSum.map_of]
    rw [← map_sum, hs t ht]
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨s', hs'⟩ := hy
    exact ⟨s ∪ s', fun t ht => by
      simp only [map_add, Finset.sum_add_distrib]
      rw [hs t (Finset.union_subset_left ht), hs' t (Finset.union_subset_right ht)]⟩

/-- The direct sum of a family of graded bimodules. -/
noncomputable abbrev sum : GradedBimodule 𝒜 ℬ Λ where
  carrier := ⨁ j, (G j).carrier
  smulComm := ⟨fun a b x => DFinsupp.ext fun j => smul_comm a b (x j)⟩
  central r x := DFinsupp.ext fun j => (G j).central r (x j)
  deg := sumDeg G
  isInternal := isInternal_sumDeg G
  smul_mem ha hx j := (G j).smul_mem ha (hx j)
  op_smul_mem hb hx j := (G j).op_smul_mem hb (hx j)
  algebraMap_smul_mem r _ _ hx j := (G j).algebraMap_smul_mem r (hx j)

/-- The inclusion of a summand. -/
noncomputable def sumInj [DecidableEq J] (j : J) : G j ⟶ sum G :=
  ⟨DirectSum.of (fun j => (G j).carrier) j,
    fun a x => (DirectSum.lof A J (fun j => (G j).carrier) j).map_smul a x,
    fun b x => (DirectSum.lof Bᵐᵒᵖ J (fun j => (G j).carrier) j).map_smul b x,
    fun z x hx i => by
      by_cases h : i = j
      · subst h; rw [DirectSum.of_eq_same]; exact hx
      · rw [DirectSum.of_eq_of_ne _ _ _ h]; exact zero_mem _⟩

/-- The map out of a direct sum with given restrictions to the summands. -/
noncomputable def sumDesc [DecidableEq J] {H : GradedBimodule 𝒜 ℬ Λ} (f : ∀ j, G j ⟶ H) :
    sum G ⟶ H :=
  ⟨DirectSum.toAddMonoid fun j => (f j).1,
    fun a x => (DirectSum.toModule A J H.carrier fun j =>
      { toFun := (f j).1, map_add' := map_add (f j).1, map_smul' := (f j).2.1 }).map_smul a x,
    fun b x => (DirectSum.toModule Bᵐᵒᵖ J H.carrier fun j =>
      { toFun := (f j).1, map_add' := map_add (f j).1, map_smul' := (f j).2.2.1 }).map_smul b x,
    fun z x hx => by
      classical
      rw [← DirectSum.sum_support_of x, map_sum]
      exact AddSubgroup.sum_mem _ fun j _ => by
        rw [DirectSum.toAddMonoid_of]; exact (f j).2.2.2 z _ (hx j)⟩

/-- The inclusions of the summands make the direct sum a coproduct. -/
noncomputable def sumIsColimit [DecidableEq J] : IsColimit (Cofan.mk (sum G) (sumInj G)) :=
  Cofan.IsColimit.mk _ (fun s => sumDesc G s.inj)
    (fun s j => hom_ext fun x => DirectSum.toAddMonoid_of (fun j => (s.inj j).1) j x)
    fun s m hm => Subtype.ext (DirectSum.addHom_ext' fun j => AddMonoidHom.ext fun x => by
      refine Eq.trans ?_ (DirectSum.toAddMonoid_of (fun j => (s.inj j).1) j x).symm
      exact DFunLike.congr_fun (congrArg Subtype.val (hm j)) x)

end DirectSum

/-- The category of graded bimodules has coproducts of every family indexed by a small type. -/
instance hasColimitsOfShape_discrete (J : Type t) [Small.{u} J] :
    HasColimitsOfShape (Discrete J) (GradedBimodule 𝒜 ℬ Λ) := by
  classical
  have : HasColimitsOfShape (Discrete (Shrink.{u} J)) (GradedBimodule 𝒜 ℬ Λ) :=
    ⟨fun F => by
      have : HasColimit (Discrete.functor fun j : Shrink.{u} J => F.obj ⟨j⟩) :=
        ⟨⟨⟨_, sumIsColimit _⟩⟩⟩
      exact @hasColimit_of_iso _ _ _ _ _ _ this Discrete.natIsoFunctor⟩
  exact hasColimitsOfShape_of_equivalence (Discrete.equivalence (equivShrink.{u} J).symm)

/-- The empty direct sum is a zero object. -/
instance hasZeroObject : HasZeroObject (GradedBimodule 𝒜 ℬ Λ) := by
  classical
  let G : PEmpty.{u + 1} → GradedBimodule 𝒜 ℬ Λ := fun j => j.elim
  refine ⟨sum G, fun H => ⟨⟨⟨sumDesc G fun j => j.elim⟩, fun f => ?_⟩⟩,
    fun H => ⟨⟨⟨0⟩, fun f => hom_ext fun x => DFinsupp.ext fun j => j.elim⟩⟩⟩
  exact Subtype.ext (DirectSum.addHom_ext' fun j => j.elim)

/-- Graded bimodules have finite biproducts. -/
instance hasFiniteBiproducts : HasFiniteBiproducts (GradedBimodule 𝒜 ℬ Λ) :=
  have : HasFiniteCoproducts (GradedBimodule 𝒜 ℬ Λ) := ⟨fun _ => inferInstance⟩
  HasFiniteBiproducts.of_hasFiniteCoproducts

/-! ### Shifts -/

/-- The grading shift `M{a}` of a graded bimodule: the same bimodule with the grading raised by
`a`, so that the piece of degree `z` of `M{a}` is the piece of degree `z - a` of `M`.

See more: khovanov-functor-valued-tangles p.9
Convention: `M{a}` raises the degrees by `a`, as in the source, which remarks that other authors use the opposite sign. -/
abbrev shift (G : GradedBimodule 𝒜 ℬ Λ) (a : Λ) : GradedBimodule 𝒜 ℬ Λ where
  carrier := G.carrier
  central := G.central
  deg z := G.deg (z - a)
  isInternal := GradedModule.isInternal_comp_equiv (Equiv.subRight a) G.isInternal
  smul_mem {n z _ _} ha hp := by
    have := G.smul_mem ha hp
    rwa [← add_sub_assoc] at this
  op_smul_mem {n z _ _} hb hp := by
    have := G.op_smul_mem hb hp
    rwa [sub_add_eq_add_sub] at this
  algebraMap_smul_mem r _ _ hp := G.algebraMap_smul_mem r hp

/-- The shift as a functor: a map `M ⟶ N` is the same map `M{a} ⟶ N{a}`. -/
def shiftFunctor (a : Λ) : GradedBimodule 𝒜 ℬ Λ ⥤ GradedBimodule 𝒜 ℬ Λ where
  obj G := G.shift a
  map f := ⟨f.1, f.2.1, f.2.2.1, fun z x hx => f.2.2.2 (z - a) x hx⟩

instance (a : Λ) : (shiftFunctor (𝒜 := 𝒜) (ℬ := ℬ) a).Additive where

/-! ### Tensor product over the middle algebra -/

section Tensor

variable [GradedAlgebra ℬ] (G : GradedBimodule 𝒜 ℬ Λ) (H : GradedBimodule ℬ 𝒞 Λ)

/-- An element of `A` acting on `M ⊗_B N` through `M`. -/
noncomputable def leftAct (a : A) :
    BalancedTensorProduct B G.carrier H.carrier →+ BalancedTensorProduct B G.carrier H.carrier :=
  BalancedTensorProduct.lift
    (AddMonoidHom.mk' (fun m => tmulHom (a • m)) fun m n => by rw [smul_add, map_add])
    fun m b p => by
      show tmulHom (a • op b • m) p = tmulHom (a • m) (b • p)
      rw [smul_comm a (op b) m, tmulHom_smul]

omit [GradedAlgebra ℬ] in
/-- The left action on an elementary tensor. -/
theorem leftAct_tmul (a : A) (m : G.carrier) (p : H.carrier) :
    leftAct G H a (tmulHom m p) = tmulHom (a • m) p :=
  rfl

/-- The left `A`-module structure of `M ⊗_B N`. -/
noncomputable abbrev leftModule :
    Module A (BalancedTensorProduct B G.carrier H.carrier) where
  smul a x := leftAct G H a x
  one_smul := DFunLike.congr_fun (f := leftAct G H 1) (g := AddMonoidHom.id _)
    (balanced_ext fun m p => congrArg (tmulHom · p) (one_smul A m))
  mul_smul a a' := DFunLike.congr_fun (f := leftAct G H (a * a'))
    (g := (leftAct G H a).comp (leftAct G H a'))
    (balanced_ext fun m p => congrArg (tmulHom · p) (mul_smul a a' m))
  smul_zero a := map_zero (leftAct G H a)
  smul_add a := map_add (leftAct G H a)
  add_smul a a' := DFunLike.congr_fun (f := leftAct G H (a + a'))
    (g := leftAct G H a + leftAct G H a') (balanced_ext fun m p => by
      show tmulHom ((a + a') • m) p = tmulHom (a • m) p + tmulHom (a' • m) p
      rw [add_smul, map_add, AddMonoidHom.add_apply])
  zero_smul := DFunLike.congr_fun (f := leftAct G H 0) (g := 0) (balanced_ext fun m p => by
      show tmulHom ((0 : A) • m) p = 0
      rw [zero_smul, map_zero, AddMonoidHom.zero_apply])

omit [GradedAlgebra ℬ] in
/-- The left action of homogeneous elements adds the degrees. -/
theorem leftAct_mem {n : ℤ} {z : Λ} {a : A}
    {x : BalancedTensorProduct B G.carrier H.carrier} (ha : a ∈ 𝒜 n)
    (hx : x ∈ tensorDeg H G.toRight z) :
    leftAct G H a x ∈ tensorDeg H G.toRight ((n : Λ) + z) := by
  induction hx using AddSubgroup.closure_induction with
  | mem x h =>
    obtain ⟨c, d, m, hm, p, hp, rfl, rfl⟩ := h
    exact AddSubgroup.subset_closure
      ⟨(n : Λ) + c, d, a • m, G.smul_mem ha hm, p, hp, add_assoc _ _ _, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx

omit [GradedAlgebra ℬ] in
/-- A scalar acts alike from both sides. -/
theorem leftAct_algebraMap (r : k) (x : BalancedTensorProduct B G.carrier H.carrier) :
    leftAct G H (algebraMap k A r) x = rightAct (op (algebraMap k C r)) x :=
  DFunLike.congr_fun (balanced_ext fun m p => by
    show tmulHom (algebraMap k A r • m) p = tmulHom m (op (algebraMap k C r) • p)
    rw [G.central, tmulHom_smul, H.central]) x

omit [GradedAlgebra ℬ] in
/-- A scalar keeps the degree parts. -/
theorem leftAct_algebraMap_mem (r : k) {z : Λ}
    {x : BalancedTensorProduct B G.carrier H.carrier} (hx : x ∈ tensorDeg H G.toRight z) :
    leftAct G H (algebraMap k A r) x ∈ tensorDeg H G.toRight z := by
  induction hx using AddSubgroup.closure_induction with
  | mem x h =>
    obtain ⟨c, d, m, hm, p, hp, rfl, rfl⟩ := h
    exact AddSubgroup.subset_closure
      ⟨c, d, algebraMap k A r • m, G.algebraMap_smul_mem r hm, p, hp, rfl, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx

omit [GradedAlgebra ℬ] in
/-- The two actions on `M ⊗_B N` commute. -/
theorem leftAct_rightAct (a : A) (c : Cᵐᵒᵖ) (x : BalancedTensorProduct B G.carrier H.carrier) :
    leftAct G H a (rightAct c x) = rightAct c (leftAct G H a x) :=
  DFunLike.congr_fun (f := (leftAct G H a).comp (rightAct c))
    (g := (rightAct c).comp (leftAct G H a))
    (balanced_ext fun m p => by
      show leftAct G H a (rightAct c (tmulHom m p)) = rightAct c (leftAct G H a (tmulHom m p))
      rw [rightAct_tmul, leftAct_tmul, leftAct_tmul, rightAct_tmul]) x

/-- The graded `A`-`C`-bimodule `M ⊗_B N`. -/
noncomputable abbrev tensorOverObj : GradedBimodule 𝒜 𝒞 Λ where
  carrier := BalancedTensorProduct B G.carrier H.carrier
  isLeftModule := leftModule G H
  isRightModule := rightModule
  smulComm :=
    letI := leftModule G H
    letI : Module Cᵐᵒᵖ (BalancedTensorProduct B G.carrier H.carrier) := rightModule
    ⟨leftAct_rightAct G H⟩
  central := leftAct_algebraMap G H
  deg := tensorDeg H G.toRight
  isInternal := isInternal_tensorDeg H G.toRight
  smul_mem := leftAct_mem G H
  op_smul_mem := rightAct_mem H G.toRight
  algebraMap_smul_mem := leftAct_algebraMap_mem G H

variable {G H}

/-- The additive map underlying the tensor product of two maps. -/
noncomputable def tensorOverFun {G' : GradedBimodule 𝒜 ℬ Λ} {H' : GradedBimodule ℬ 𝒞 Λ}
    (f : G ⟶ G') (g : H ⟶ H') :
    BalancedTensorProduct B G.carrier H.carrier →+ BalancedTensorProduct B G'.carrier H'.carrier :=
  BalancedTensorProduct.lift
    (AddMonoidHom.mk' (fun m => (tmulHom (f.1 m)).comp g.1) fun m n => by
      rw [map_add, map_add, AddMonoidHom.add_comp])
    fun m b p => by
      show tmulHom (f.1 (op b • m)) (g.1 p) = tmulHom (f.1 m) (g.1 (b • p))
      rw [f.2.2.1, g.2.1, tmulHom_smul]

omit [GradedAlgebra ℬ] in
/-- The tensor product of two maps commutes with the left action. -/
theorem tensorOverFun_leftAct {G' : GradedBimodule 𝒜 ℬ Λ} {H' : GradedBimodule ℬ 𝒞 Λ}
    (f : G ⟶ G') (g : H ⟶ H') (a : A) (x : BalancedTensorProduct B G.carrier H.carrier) :
    tensorOverFun f g (leftAct G H a x) = leftAct G' H' a (tensorOverFun f g x) :=
  DFunLike.congr_fun (f := (tensorOverFun f g).comp (leftAct G H a))
    (g := (leftAct G' H' a).comp (tensorOverFun f g)) (balanced_ext fun m p => by
      show tmulHom (f.1 (a • m)) (g.1 p) = tmulHom (a • f.1 m) (g.1 p)
      rw [f.2.1]) x

omit [GradedAlgebra ℬ] in
/-- The tensor product of two maps commutes with the right action. -/
theorem tensorOverFun_rightAct {G' : GradedBimodule 𝒜 ℬ Λ} {H' : GradedBimodule ℬ 𝒞 Λ}
    (f : G ⟶ G') (g : H ⟶ H') (c : Cᵐᵒᵖ) (x : BalancedTensorProduct B G.carrier H.carrier) :
    tensorOverFun f g (rightAct c x) = rightAct c (tensorOverFun f g x) :=
  DFunLike.congr_fun (f := (tensorOverFun f g).comp (rightAct c))
    (g := (rightAct c).comp (tensorOverFun f g)) (balanced_ext fun m p => by
      show tmulHom (f.1 m) (g.1 (c • p)) = tmulHom (f.1 m) (c • g.1 p)
      rw [g.2.2.1]) x

/-- The map of tensor products given by maps of both factors. -/
noncomputable def tensorOverMap {G' : GradedBimodule 𝒜 ℬ Λ} {H' : GradedBimodule ℬ 𝒞 Λ}
    (f : G ⟶ G') (g : H ⟶ H') : tensorOverObj G H ⟶ tensorOverObj G' H' :=
  ⟨tensorOverFun f g, tensorOverFun_leftAct f g, tensorOverFun_rightAct f g,
    fun z x hx => by
      induction hx using AddSubgroup.closure_induction with
      | mem x h =>
        obtain ⟨c, d, m, hm, p, hp, rfl, rfl⟩ := h
        exact AddSubgroup.subset_closure
          ⟨c, d, f.1 m, f.2.2.2 c m hm, g.1 p, g.2.2.2 d p hp, rfl, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | neg x _ hx => rw [map_neg]; exact neg_mem hx⟩

/-- The map of tensor products on an elementary tensor. -/
theorem tensorOverMap_tmul {G' : GradedBimodule 𝒜 ℬ Λ} {H' : GradedBimodule ℬ 𝒞 Λ}
    (f : G ⟶ G') (g : H ⟶ H') (m : G.carrier) (p : H.carrier) :
    (tensorOverMap f g).1 (tmulHom m p) = tmulHom (f.1 m) (g.1 p) :=
  rfl

/-- Maps out of a tensor product that agree on elementary tensors are equal. -/
theorem tensorOverObj_hom_ext {K : GradedBimodule 𝒜 𝒞 Λ} {f g : tensorOverObj G H ⟶ K}
    (h : ∀ m p, f.1 (tmulHom m p) = g.1 (tmulHom m p)) : f = g :=
  Subtype.ext (balanced_ext (A := B) (M := G.carrier) (P := H.carrier) h)

variable (𝒜 ℬ 𝒞 Λ)

/-- The **tensor product over the middle algebra**: the bifunctor sending a graded
`A`-`B`-bimodule `M` and a graded `B`-`C`-bimodule `N` to the graded `A`-`C`-bimodule `M ⊗_B N`,
in which the tensor of elements of degrees `c` and `d` has degree `c + d`, and `(f, g)` to
`f ⊗ g`.

See more: khovanov-functor-valued-tangles p.20 -/
noncomputable def tensorOver :
    GradedBimodule 𝒜 ℬ Λ ⥤ GradedBimodule ℬ 𝒞 Λ ⥤ GradedBimodule 𝒜 𝒞 Λ where
  obj G :=
    { obj := fun H => tensorOverObj G H
      map := fun g => tensorOverMap (𝟙 G) g
      map_id := fun _ => tensorOverObj_hom_ext fun _ _ => rfl
      map_comp := fun _ _ => tensorOverObj_hom_ext fun _ _ => rfl }
  map f :=
    { app := fun H => tensorOverMap f (𝟙 H)
      naturality := fun _ _ _ => tensorOverObj_hom_ext fun _ _ => rfl }
  map_id _ := NatTrans.ext (funext fun _ => tensorOverObj_hom_ext fun _ _ => rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ => tensorOverObj_hom_ext fun _ _ => rfl)

instance tensorOver_additive : (tensorOver 𝒜 ℬ 𝒞 Λ).Additive where
  map_add {G G' f f'} := NatTrans.ext (funext fun H => tensorOverObj_hom_ext fun m p => by
    show tmulHom (f.1 m + f'.1 m) p = tmulHom (f.1 m) p + tmulHom (f'.1 m) p
    rw [map_add, AddMonoidHom.add_apply])

instance tensorOver_obj_additive (G : GradedBimodule 𝒜 ℬ Λ) :
    ((tensorOver 𝒜 ℬ 𝒞 Λ).obj G).Additive where
  map_add {H H' g g'} := tensorOverObj_hom_ext fun m p => by
    show tmulHom m (g.1 p + g'.1 p) = tmulHom m (g.1 p) + tmulHom m (g'.1 p)
    rw [map_add]

variable {𝒜 ℬ 𝒞 Λ}

/-- The **tensor product over the middle algebra of two complexes** of graded bimodules: in
degree `i` the direct sum over `j` of `Kʲ ⊗_B Lⁱ⁻ʲ`, with differential
`d (m ⊗ n) = d m ⊗ n + (-1)ʲ m ⊗ d n` for `m` in `Kʲ`.

See more: khovanov-functor-valued-tangles p.21
Convention: a complex is indexed by the integers with differential raising the degree, bounded or not, and the direct sum of the bimodules is a chosen coproduct. -/
noncomputable def tensorComplex (K : CochainComplex (GradedBimodule 𝒜 ℬ Λ) ℤ)
    (L : CochainComplex (GradedBimodule ℬ 𝒞 Λ) ℤ) :
    CochainComplex (GradedBimodule 𝒜 𝒞 Λ) ℤ :=
  HomologicalComplex.mapBifunctor K L (tensorOver 𝒜 ℬ 𝒞 Λ) (ComplexShape.up ℤ)

end Tensor

end RightGradedModuleCat.GradedBimodule
