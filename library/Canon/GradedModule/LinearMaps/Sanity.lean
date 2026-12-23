import Canon.GradedModule.LinearMaps
import Canon.Lemmas.GradedModule.Examples
import Canon.Lemmas.GradedModule.NilpotentExample
import Canon.Lemmas.GradedModule.Shift
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Tests for the functor of linear maps out of a graded module

A map has degree `t` exactly when it raises every degree by `t`; the algebra acts through `φ`; a
morphism acts by composition; every linear map occurs. Example: for the ground field placed in
degree `p` and in degree `q` the maps are concentrated in degree `q - p`. Example: out of `k[x] / x²` the variable carries the map that
reads off the degree `1` to the map that reads off the degree `0`, with sign `+1`.
-/

namespace GradedModuleCatB.LinearMapsSanity

open CategoryTheory MulOpposite

universe u v

section General

variable {k : Type v} [Field k] {A A' : Type u} [Ring A] [Algebra k A] [Ring A'] [Algebra k A']
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {𝒜' : ℤ → Submodule k A'} [GradedAlgebra 𝒜']
  (φ : A →ₐ[k] Aᵐᵒᵖ) (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
  (L : GradedModuleCatB 𝒜) [Module.Finite k (RestrictScalars k A L)]
  (M N : (isFiniteDimensional k 𝒜').FullSubcategory)

/-- Property. A map has degree `t` exactly when it raises every degree by `t`. -/
theorem mem_deg_iff (t : ℤ) (f : ((linearMapsFunctor φ hφ L).obj M).obj) :
    f ∈ ((linearMapsFunctor φ hφ L).obj M).obj.deg t ↔
      ∀ j, ∀ x ∈ L.deg j, f.1 x ∈ M.obj.deg (j + t) :=
  Iff.rfl

/-- Property. The algebra acts on maps through `φ`. -/
theorem smul_apply (a : A) (f : ((linearMapsFunctor φ hφ L).obj M).obj) (x : L) :
    (a • f).1 x = f.1 (unop (φ a) • x) :=
  rfl

/-- Property. A morphism acts by composition. -/
theorem map_apply (g : M ⟶ N) (f : ((linearMapsFunctor φ hφ L).obj M).obj) (x : L) :
    (((linearMapsFunctor φ hφ L).map g).hom.1 f).1 x = g.hom.1 (f.1 x) :=
  rfl

/-- Property. The functor commutes with shifts: a map into the shift of `M` by `a` has degree
`t` exactly when, as a map into `M`, it has the degree that the shift by `a` gives it. -/
theorem mem_deg_shift_iff (a t : ℤ) (f : ((linearMapsFunctor φ hφ L).obj M).obj) :
    f ∈ ((linearMapsFunctor φ hφ L).obj ⟨M.obj.shift a, M.property⟩).obj.deg t ↔
      f ∈ (((linearMapsFunctor φ hφ L).obj M).obj.shift a).deg t :=
  forall_congr' fun j => forall₂_congr fun x _ => by
    show f.1 x ∈ M.obj.deg (j + t - a) ↔ f.1 x ∈ M.obj.deg (j + (t - a))
    rw [add_sub_assoc]

/-- Property. Over a field the functor is exact on the right: a surjective morphism gives a
surjection on maps out of `L`. -/
theorem map_surjective (g : M ⟶ N) (hg : Function.Surjective g.hom.1) :
    Function.Surjective ((linearMapsFunctor φ hφ L).map g).hom.1 := by
  intro f
  let _ : Module k L := Module.compHom L (algebraMap k A)
  let _ : Module k M.obj := Module.compHom M.obj (algebraMap k A')
  let _ : Module k N.obj := Module.compHom N.obj (algebraMap k A')
  let G : M.obj →ₗ[k] N.obj :=
    { toFun := g.hom.1, map_add' := map_add g.hom.1, map_smul' := fun _ x => map_smul g.hom.1 _ x }
  let F : L →ₗ[k] N.obj := { toFun := f.1, map_add' := map_add f.1, map_smul' := f.2 }
  obtain ⟨H, hH⟩ := Module.projective_lifting_property G F hg
  exact ⟨⟨H.toAddMonoidHom, fun r x => H.map_smul r x⟩,
    Subtype.ext (AddMonoidHom.ext fun x => LinearMap.congr_fun hH x)⟩

/-- Value. The dimension of the maps out of `L` into `M` is the product of the dimensions of
`L` and `M`. -/
theorem finrank_obj :
    Module.finrank k (RestrictScalars k A ((linearMapsFunctor φ hφ L).obj M).obj) =
      Module.finrank k (RestrictScalars k A L) *
        Module.finrank k (RestrictScalars k A' M.obj) := by
  let O := ((linearMapsFunctor φ hφ L).obj M).obj
  let _ : Module k L := Module.compHom L (algebraMap k A)
  let _ : Module k M.obj := Module.compHom M.obj (algebraMap k A')
  let _ : Module k O := Module.compHom O (algebraMap k A)
  let eL : RestrictScalars k A L ≃ₗ[k] L :=
    { RestrictScalars.addEquiv k A L with map_smul' := fun _ _ => rfl }
  let eM : RestrictScalars k A' M.obj ≃ₗ[k] M.obj :=
    { RestrictScalars.addEquiv k A' M.obj with map_smul' := fun _ _ => rfl }
  let eO : RestrictScalars k A O ≃ₗ[k] O :=
    { RestrictScalars.addEquiv k A O with map_smul' := fun _ _ => rfl }
  have : Module.Finite k L := (Module.Finite.equiv_iff eL).1 inferInstance
  let F : O ≃ₗ[k] (L →ₗ[k] M.obj) :=
    { toFun := fun f : linearMaps k A A' L M.obj =>
        ({ toFun := f.1, map_add' := map_add f.1, map_smul' := f.2 } : L →ₗ[k] M.obj)
      invFun := fun g => (⟨g.toAddMonoidHom, fun r x => g.map_smul r x⟩ : linearMaps k A A' L M.obj)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r f => LinearMap.ext fun x => by
        change (f : linearMaps k A A' L M.obj).1 (unop (φ (algebraMap k A r)) • x) =
          algebraMap k A' r • (f : linearMaps k A A' L M.obj).1 x
        rw [AlgHom.commutes]
        exact (f : linearMaps k A A' L M.obj).2 r x }
  rw [eO.finrank_eq, F.finrank_eq, eL.finrank_eq, eM.finrank_eq]
  exact Module.finrank_linearMap k k L M.obj

/-- Property. The underlying set is that of all linear maps: every additive map that commutes
with the scalars occurs, once. -/
theorem existsUnique_eq (g : L →+ M.obj)
    (hg : ∀ (r : k) (x : L), g (algebraMap k A r • x) = algebraMap k A' r • g x) :
    ∃! f : ((linearMapsFunctor φ hφ L).obj M).obj, f.1 = g :=
  ⟨⟨g, hg⟩, rfl, fun _ h => Subtype.ext h⟩

end General

section Line

variable (k : Type) [Field k]

/-- The ground field, as the algebra of the trivial monoid with its grading in degree `0`. -/
abbrev scalars : ℤ → Submodule k (AddMonoidAlgebra k PUnit.{1}) :=
  AddMonoidAlgebra.gradeBy k (0 : PUnit.{1} →+ ℤ)

theorem mem_scalars_zero (x : AddMonoidAlgebra k PUnit.{1}) : x ∈ scalars k 0 :=
  fun _ _ => rfl

theorem scalars_of_ne {n : ℤ} (h : n ≠ 0) {x : AddMonoidAlgebra k PUnit.{1}}
    (hx : x ∈ scalars k n) : x = 0 :=
  AddMonoidAlgebra.ext (Finsupp.support_eq_empty.1
    (Finset.eq_empty_of_forall_notMem fun a ha => h (hx a ha).symm))

/-- The ground field placed in degree `p`. -/
noncomputable def line (p : ℤ) : GradedModuleCatB (scalars k) :=
  (regular (scalars k)).shift p

instance finite_line (p : ℤ) :
    Module.Finite k (RestrictScalars k (AddMonoidAlgebra k PUnit.{1}) (line k p)) :=
  Module.Finite.of_surjective
    ({ toFun := fun x : AddMonoidAlgebra k PUnit.{1} =>
         (RestrictScalars.addEquiv k (AddMonoidAlgebra k PUnit.{1}) (line k p)).symm x
       map_add' := fun _ _ => rfl
       map_smul' := fun (r : k) (x : AddMonoidAlgebra k PUnit.{1}) => by
         show (r • x : AddMonoidAlgebra k PUnit.{1}) = algebraMap k _ r * x
         exact Algebra.smul_def r x } :
      AddMonoidAlgebra k PUnit.{1} →ₗ[k] RestrictScalars k _ (line k p))
    (RestrictScalars.addEquiv k (AddMonoidAlgebra k PUnit.{1}) (line k p)).symm.surjective

/-- Example and value. For the ground field placed in degrees `p` and `q` the maps are
concentrated in degree `q - p`, and are not zero there. -/
theorem deg_line_ne_bot_iff (p q t : ℤ) :
    ((linearMapsFunctor (𝒜' := scalars k)
        (AlgEquiv.toOpposite k (AddMonoidAlgebra k PUnit.{1})).toAlgHom (fun _ _ h => h)
        (line k p)).obj ⟨line k q, finite_line k q⟩).obj.deg t ≠ ⊥ ↔ t = q - p := by
  constructor
  · intro hne
    by_contra ht
    refine hne ((AddSubgroup.eq_bot_iff_forall _).2 fun f hf => ?_)
    refine Subtype.ext (AddMonoidHom.ext fun (x : AddMonoidAlgebra k PUnit.{1}) => ?_)
    exact scalars_of_ne k (by omega : p + t - q ≠ 0)
      (hf p x (show x ∈ scalars k (p - p) by rw [sub_self]; exact mem_scalars_zero k x))
  · intro ht hb
    let f : ((linearMapsFunctor (𝒜' := scalars k)
        (AlgEquiv.toOpposite k (AddMonoidAlgebra k PUnit.{1})).toAlgHom (fun _ _ h => h)
        (line k p)).obj ⟨line k q, finite_line k q⟩).obj :=
      ⟨AddMonoidHom.id (AddMonoidAlgebra k PUnit.{1}), fun _ _ => rfl⟩
    have hf := (AddSubgroup.eq_bot_iff_forall _).1 hb f (fun j x hx => by
      show (x : AddMonoidAlgebra k PUnit.{1}) ∈ scalars k (j + t - q)
      rwa [ht, show j + (q - p) - q = j - p by ring])
    exact one_ne_zero (α := AddMonoidAlgebra k PUnit.{1})
      (congrArg (fun g => g.1 (1 : AddMonoidAlgebra k PUnit.{1})) hf)

/-- The linear map that reads off the second coordinate of `k[x] / x²`, into the ground field in
degree `0`. -/
noncomputable def readTop : ((linearMapsFunctor (𝒜' := scalars k)
    (AlgEquiv.toOpposite k (AddMonoidAlgebra k ℕ)).toAlgHom (fun _ _ h => h)
    (nilpotentPair k)).obj ⟨line k 0, finite_line k 0⟩).obj :=
  ⟨{ toFun := fun p : k × k => AddMonoidAlgebra.single PUnit.unit p.2
     map_zero' := AddMonoidAlgebra.single_zero _
     map_add' := fun _ _ => AddMonoidAlgebra.single_add _ _ _ },
   fun r (p : k × k) => by
    show AddMonoidAlgebra.single PUnit.unit (pairAction k (algebraMap k _ r) p).2 =
      algebraMap k _ r * AddMonoidAlgebra.single PUnit.unit p.2
    rw [AlgHom.commutes, ← Algebra.smul_def]
    simp⟩

/-- Example and value. The map that reads off the degree `1` of `k[x] / x²` has degree `-1`, and
the variable sends it to the map that reads off the degree `0`, with sign `+1`, of degree `0`. -/
theorem variable_smul_readTop :
    readTop k ∈ ((linearMapsFunctor (𝒜' := scalars k)
      (AlgEquiv.toOpposite k (AddMonoidAlgebra k ℕ)).toAlgHom (fun _ _ h => h)
      (nilpotentPair k)).obj ⟨line k 0, finite_line k 0⟩).obj.deg (-1) ∧
    ∀ a b : k, ((AddMonoidAlgebra.single 1 1 : AddMonoidAlgebra k ℕ) • readTop k).1
      ((a, b) : k × k) = AddMonoidAlgebra.single PUnit.unit a := by
  refine ⟨fun j p hp => ?_, fun a b => ?_⟩
  · show AddMonoidAlgebra.single PUnit.unit (p : k × k).2 ∈ scalars k (j + -1 - 0)
    by_cases hj : j = 1
    · subst hj; exact mem_scalars_zero k _
    · rw [show (p : k × k).2 = 0 from hp.2 hj, AddMonoidAlgebra.single_zero]
      exact Submodule.zero_mem _
  · show AddMonoidAlgebra.single PUnit.unit
      (pairAction k (AddMonoidAlgebra.single 1 1) (a, b)).2 = _
    simp [pairAction_apply]

end Line

end GradedModuleCatB.LinearMapsSanity
