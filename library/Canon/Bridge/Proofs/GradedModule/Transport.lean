/-
Graded modules of this library as those of the other part of the library.
-/
import Canon.GradedModule.Restriction
import Canon.GradedModule.Shift
import Canon.Lemmas.GradedModule.InduceFinite
import Canon.Lemmas.GradedModule.Linear
import Canon.Other.Proofs.Category.GradedModule.Restrict
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Equivalence

/-!
# Graded modules along an isomorphism of graded algebras

An isomorphism `e : A ≃ A'` of algebras over `k` that carries the grading `𝒜` to `𝒜'` turns the
graded `A`-modules of this library into the graded `A'`-modules of the other one: the module and
the degrees stay and `a'` acts as `e⁻¹ a'`.

## Main definitions

* `GradedModuleCatB.otherEquivalence`: the equivalence of the two categories; it is linear.
* `GradedModuleCatB.finiteOtherEquivalence`: its restriction to the finite-dimensional modules.
* `GradedModuleCatB.toOtherRestrictIso`: it commutes with restriction along maps that `e`
  intertwines.
* `GradedModuleCatB.finiteOtherShiftIso`, `GradedModuleCatB.finiteOtherRestrictShiftIso`,
  `GradedModuleCatB.finiteOtherInduceIso`: shifts, shifted restriction and induction on the
  finite-dimensional modules.
-/

noncomputable section

universe u v

open CategoryTheory

namespace GradedModuleCatB

variable {k : Type v} [CommRing k] {A A' : Type u} [Ring A] [Algebra k A] [Ring A'] [Algebra k A']
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {𝒜' : ℤ → Submodule k A'}
  (e : A ≃ₐ[k] A') (he : ∀ n a, e a ∈ 𝒜' n ↔ a ∈ 𝒜 n)

/-- Two families of subgroups or submodules with the same elements are direct sum decompositions
together. -/
theorem isInternal_of_mem_iff {X σ τ : Type*} [AddCommGroup X] [SetLike σ X]
    [AddSubmonoidClass σ X] [SetLike τ X] [AddSubmonoidClass τ X] {d d' : DecidableEq ℤ}
    {P : ℤ → σ} {R : ℤ → τ} (h : ∀ n x, x ∈ P n ↔ x ∈ R n)
    (hP : @DirectSum.IsInternal _ _ _ d _ _ _ P) : @DirectSum.IsInternal _ _ _ d' _ _ _ R := by
  obtain rfl : d = d' := Subsingleton.elim _ _
  let E : ∀ n, R n ≃+ P n := fun n =>
    { toFun := fun x => ⟨x.1, (h n x.1).2 x.2⟩
      invFun := fun x => ⟨x.1, (h n x.1).1 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  have key : DirectSum.coeAddMonoidHom R =
      (DirectSum.coeAddMonoidHom P).comp (DFinsupp.mapRange.addEquiv E).toAddMonoidHom := by
    refine DirectSum.addHom_ext fun n x => ?_
    show DirectSum.coeAddMonoidHom R (DirectSum.of (fun n => R n) n x) =
      DirectSum.coeAddMonoidHom P (DFinsupp.mapRange (fun n => E n) (fun n => map_zero (E n))
        (DFinsupp.single (β := fun n => R n) n x))
    rw [DFinsupp.mapRange_single, DirectSum.coeAddMonoidHom_of]
    exact (DirectSum.coeAddMonoidHom_of P n (E n x)).symm
  unfold DirectSum.IsInternal at hP ⊢
  rw [key]
  exact hP.comp (DFinsupp.mapRange.addEquiv E).bijective

/-- The structure of a module over the ground ring of a graded module. -/
@[implicit_reducible] def groundModule (M : GradedModuleCatB 𝒜) : Module k M :=
  Module.compHom M (algebraMap k A)

/-- The structure of a module over the target of an isomorphism of algebras. -/
@[implicit_reducible] def transportModule (M : GradedModuleCatB 𝒜) : Module A' M :=
  Module.compHom M e.symm.toRingEquiv.toRingHom

/-- A scalar acts in the same way through both algebras. -/
theorem transport_isScalarTower (M : GradedModuleCatB 𝒜) :
    letI := groundModule M
    letI := transportModule e M
    IsScalarTower k A' M := by
  let := groundModule M
  let := transportModule e M
  refine IsScalarTower.of_algebraMap_smul fun r x => ?_
  show e.symm (algebraMap k A' r) • x = algebraMap k A r • x
  rw [AlgEquiv.commutes]

/-- A component of a graded module as a submodule over the ground ring. -/
def groundPiece (M : GradedModuleCatB 𝒜) (n : ℤ) : letI := groundModule M; Submodule k M :=
  letI := groundModule M
  { carrier := M.deg n
    add_mem' := (M.deg n).add_mem
    zero_mem' := (M.deg n).zero_mem
    smul_mem' := fun r x hx => by
      have h := M.smul_mem (SetLike.algebraMap_mem_graded 𝒜 r) hx
      rwa [zero_add] at h }

include he in
omit [GradedAlgebra 𝒜] in
/-- The inverse isomorphism keeps the degrees. -/
theorem symm_mem_of_mem {n : ℤ} {a : A'} (ha : a ∈ 𝒜' n) : e.symm a ∈ 𝒜 n :=
  (he n _).1 (by rwa [AlgEquiv.apply_symm_apply])

/-- A graded module of this library as a graded module of the other part of the library, along an
isomorphism of the algebras. -/
def toOtherObj (M : GradedModuleCatB 𝒜) : Canon.GradedLeftModule.{u} 𝒜' where
  carrier := M
  module := groundModule M
  algebraModule := transportModule e M
  isScalarTower := transport_isScalarTower e M
  piece := groundPiece M
  isInternal := isInternal_of_mem_iff (fun _ _ => Iff.rfl) M.isInternal
  smul_mem ha hx := M.smul_mem (symm_mem_of_mem e he ha) hx

/-- The transport of graded modules to the other part of the library, as a functor. -/
def toOther : GradedModuleCatB 𝒜 ⥤ Canon.GradedLeftModule.{u} 𝒜' where
  obj M := toOtherObj e he M
  map {M N} f :=
    { toLinearMap :=
        { toFun := fun x : M => (f.1 x : N)
          map_add' := fun x y : M => map_add f.1 x y
          map_smul' := fun a (x : M) => map_smul f.1 (e.symm a) x }
      map_mem := fun {n} x hx => f.2 n x hx }

/-- A graded module of the other part of the library as a graded module of this library, along an
isomorphism of the algebras. -/
def ofOtherObj (N : Canon.GradedLeftModule.{u} 𝒜') : GradedModuleCatB 𝒜 where
  carrier := N.carrier
  isModule := Module.compHom N.carrier e.toRingEquiv.toRingHom
  deg n := (N.piece n).toAddSubgroup
  isInternal := isInternal_of_mem_iff (fun _ _ => Iff.rfl) N.isInternal
  smul_mem ha hm := N.smul_mem ((he _ _).2 ha) hm

/-- The transport of graded modules from the other part of the library, as a functor. -/
def ofOther : Canon.GradedLeftModule.{u} 𝒜' ⥤ GradedModuleCatB 𝒜 where
  obj N := ofOtherObj e he N
  map {M N} f :=
    ⟨{ toFun := fun x : M.carrier => (f.toLinearMap x : N.carrier)
       map_add' := fun x y : M.carrier => map_add f.toLinearMap x y
       map_smul' := fun a (x : M.carrier) => map_smul f.toLinearMap (e a) x },
      fun n x hx => f.map_mem hx⟩

/-- The two transports of a module of this library give it back. -/
def ofOtherToOtherIso (M : GradedModuleCatB 𝒜) : M ≅ (ofOther e he).obj ((toOther e he).obj M) where
  hom :=
    ⟨{ toFun := fun x : M => x
       map_add' := fun _ _ => rfl
       map_smul' := fun a (x : M) => by
        show a • x = e.symm (e a) • x
        rw [AlgEquiv.symm_apply_apply] },
      fun _ _ hx => hx⟩
  inv :=
    ⟨{ toFun := fun x : M => x
       map_add' := fun _ _ => rfl
       map_smul' := fun a (x : M) => by
        show e.symm (e a) • x = a • x
        rw [AlgEquiv.symm_apply_apply] },
      fun _ _ hx => hx⟩

/-- The two transports of a module of the other part of the library give it back. -/
def toOtherOfOtherIso (N : Canon.GradedLeftModule.{u} 𝒜') :
    (toOther e he).obj ((ofOther e he).obj N) ≅ N where
  hom :=
    { toLinearMap :=
        { toFun := fun x : N.carrier => x
          map_add' := fun _ _ => rfl
          map_smul' := fun a (x : N.carrier) => by
            show e (e.symm a) • x = a • x
            rw [AlgEquiv.apply_symm_apply] }
      map_mem := fun hx => hx }
  inv :=
    { toLinearMap :=
        { toFun := fun x : N.carrier => x
          map_add' := fun _ _ => rfl
          map_smul' := fun a (x : N.carrier) => by
            show a • x = e (e.symm a) • x
            rw [AlgEquiv.apply_symm_apply] }
      map_mem := fun hx => hx }

/-- Graded modules of the two parts of the library over isomorphic graded algebras are the same. -/
def otherEquivalence : GradedModuleCatB 𝒜 ≌ Canon.GradedLeftModule.{u} 𝒜' :=
  CategoryTheory.Equivalence.mk (toOther e he) (ofOther e he)
    (NatIso.ofComponents (ofOtherToOtherIso e he) fun _ => rfl)
    (NatIso.ofComponents (toOtherOfOtherIso e he) fun _ => rfl)

/-- The transport is additive. -/
instance toOther_additive : (toOther e he).Additive where
  map_add := rfl

/-- The transport is linear over the ground ring. -/
instance toOther_linear : Functor.Linear k (toOther e he) where
  map_smul _ _ := rfl

section Restrict

variable {B B' : Type u} [Ring B] [Algebra k B] [Ring B'] [Algebra k B']
  {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ] {ℬ' : ℤ → Submodule k B'} [SetLike.GradedOne 𝒜']
  (f : B ≃ₐ[k] B') (hf : ∀ n b, f b ∈ ℬ' n ↔ b ∈ ℬ n)
  (φ : A →ₙ+* B) (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n)
  (φ' : A' →ₙₐ[k] B') (hφ' : ∀ n, ∀ a ∈ 𝒜' n, φ' a ∈ ℬ' n)
  (h : ∀ a, φ' (e a) = f (φ a))

include h in
/-- The two restricted actions agree. -/
theorem symm_map_eq (a : A') : f.symm (φ' a) = φ (e.symm a) := by
  conv_lhs => rw [← e.apply_symm_apply a, h, f.symm_apply_apply]

include h in
/-- The two idempotents agree. -/
theorem symm_map_one : f.symm (φ' 1) = φ 1 := by
  rw [symm_map_eq e f φ φ' h, map_one]

/-- The transport commutes with restriction along maps that the isomorphisms intertwine. -/
def toOtherRestrictIso :
    restrict φ hφ ⋙ toOther e he ≅
      toOther f hf ⋙ Canon.GradedLeftModule.restrictFunctor hφ' :=
  NatIso.ofComponents (fun N =>
    { hom :=
        { toLinearMap :=
            { toFun := fun x : restrictCarrier φ N =>
                (⟨(x : N), by
                  show f.symm (φ' 1) • (x : N) = (x : N)
                  rw [symm_map_one e f φ φ' h]
                  exact x.2⟩ :
                  Canon.GradedLeftModule.fixedPart φ' ((toOther f hf).obj N))
              map_add' := fun _ _ => rfl
              map_smul' := fun a x => Subtype.ext (by
                show φ (e.symm a) • (x : restrictCarrier φ N).1 =
                  f.symm (φ' a) • (x : restrictCarrier φ N).1
                rw [symm_map_eq e f φ φ' h]) }
          map_mem := fun hx => hx }
      inv :=
        { toLinearMap :=
            { toFun := fun x : Canon.GradedLeftModule.fixedPart φ' ((toOther f hf).obj N) =>
                (⟨(fun y : N => y) x.1, by
                  show φ 1 • ((fun y : N => y) x.1) = (fun y : N => y) x.1
                  rw [← symm_map_one e f φ φ' h]
                  exact x.2⟩ : restrictCarrier φ N)
              map_add' := fun _ _ => rfl
              map_smul' := fun a x => Subtype.ext (by
                show f.symm (φ' a) • ((fun y : N => y)
                    (x : Canon.GradedLeftModule.fixedPart φ' ((toOther f hf).obj N)).1) =
                  φ (e.symm a) • _
                rw [symm_map_eq e f φ φ' h]) }
          map_mem := fun hx => hx } })
    fun _ => rfl

end Restrict

section Finite

variable {k : Type v} [Field k] {A A' : Type u} [Ring A] [Algebra k A] [Ring A'] [Algebra k A']
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {𝒜' : ℤ → Submodule k A'}
  (e : A ≃ₐ[k] A') (he : ∀ n a, e a ∈ 𝒜' n ↔ a ∈ 𝒜 n)

/-- A module of the other part of the library of finite dimension has a transport of finite dimension. -/
theorem isFiniteDimensional_ofOther (N : Canon.GradedLeftModule.{u} 𝒜')
    (hN : Canon.GradedLeftModule.finiteDimensional 𝒜' N) :
    isFiniteDimensional k 𝒜 ((ofOther e he).obj N) := by
  let : Module k ((ofOther e he).obj N).carrier := groundModule ((ofOther e he).obj N)
  have : Module.Finite k N.carrier := hN
  show Module.Finite k ((ofOther e he).obj N).carrier
  exact Module.Finite.equiv (R := k) (M := N.carrier) (N := ((ofOther e he).obj N).carrier)
    { AddEquiv.refl N.carrier with
      map_smul' := fun r x => by
        show r • x = e (algebraMap k A r) • x
        rw [AlgEquiv.commutes, algebraMap_smul] }

/-- Finite-dimensional graded modules of the two parts of the library over isomorphic graded algebras are
the same. -/
def finiteOtherEquivalence :
    (isFiniteDimensional k 𝒜).FullSubcategory ≌
      (Canon.GradedLeftModule.finiteDimensional.{u} 𝒜').FullSubcategory :=
  CategoryTheory.Equivalence.mk
    ((Canon.GradedLeftModule.finiteDimensional 𝒜').lift
      ((isFiniteDimensional k 𝒜).ι ⋙ toOther e he) fun M => M.property)
    ((isFiniteDimensional k 𝒜).lift
      ((Canon.GradedLeftModule.finiteDimensional 𝒜').ι ⋙ ofOther e he)
      fun N => isFiniteDimensional_ofOther e he N.obj N.property)
    (NatIso.ofComponents (fun M => ObjectProperty.isoMk _ (ofOtherToOtherIso e he M.obj))
      fun _ => rfl)
    (NatIso.ofComponents (fun N => ObjectProperty.isoMk _ (toOtherOfOtherIso e he N.obj))
      fun _ => rfl)

/-- The equivalence of the finite-dimensional modules commutes with the shifts of the grading. -/
def finiteOtherShiftIso (a : ℤ) :
    (finiteOtherEquivalence e he).functor ⋙ Canon.GradedLeftModule.finiteShiftFunctor a ⋙
        (finiteOtherEquivalence e he).inverse ⋙ (isFiniteDimensional k 𝒜).ι ≅
      (isFiniteDimensional k 𝒜).ι ⋙ CategoryTheory.shiftFunctor (GradedModuleCatB 𝒜) a :=
  NatIso.ofComponents (fun M => (ofOtherToOtherIso e he (M.obj.shift a)).symm) fun _ => rfl

variable {B B' : Type u} [Ring B] [Algebra k B] [Ring B'] [Algebra k B']
  {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ] {ℬ' : ℤ → Submodule k B'} [SetLike.GradedOne 𝒜']
  (f : B ≃ₐ[k] B') (hf : ∀ n b, f b ∈ ℬ' n ↔ b ∈ ℬ n)
  (φ : A →ₙ+* B) (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n)
  (hk : ∀ (c : k) (a : A), φ (c • a) = c • φ a)
  (φ' : A' →ₙₐ[k] B') (hφ' : ∀ n, ∀ a ∈ 𝒜' n, φ' a ∈ ℬ' n)
  (h : ∀ a, φ' (e a) = f (φ a))

/-- The equivalences of the finite-dimensional modules commute with restriction. -/
def finiteOtherRestrictIso :
    finiteRestrict φ hφ hk ⋙ (finiteOtherEquivalence e he).functor ≅
      (finiteOtherEquivalence f hf).functor ⋙
        Canon.GradedLeftModule.finiteRestrictFunctor φ' hφ' :=
  NatIso.ofComponents
    (fun N => ObjectProperty.isoMk _ ((toOtherRestrictIso e he f hf φ hφ φ' hφ' h).app N.obj))
    fun _ => rfl

include h hk in
/-- A shifted restriction of the other part of the library is a shifted restriction of this one. -/
def finiteOtherRestrictShiftIso {s s' : ℤ} (hs : s' = s) :
    (finiteOtherEquivalence f hf).functor ⋙
        (Canon.GradedLeftModule.finiteRestrictFunctor φ' hφ' ⋙
          Canon.GradedLeftModule.finiteShiftFunctor s) ⋙
        (finiteOtherEquivalence e he).inverse ⋙ (isFiniteDimensional k 𝒜).ι ≅
      (isFiniteDimensional k ℬ).ι ⋙ restrict φ hφ ⋙
        CategoryTheory.shiftFunctor (GradedModuleCatB 𝒜) s' :=
  Functor.isoWhiskerRight (finiteOtherRestrictIso e he f hf φ hφ hk φ' hφ' h).symm
    (Canon.GradedLeftModule.finiteShiftFunctor s ⋙ (finiteOtherEquivalence e he).inverse ⋙
      (isFiniteDimensional k 𝒜).ι) ≪≫
  Functor.isoWhiskerLeft (finiteRestrict φ hφ hk) (finiteOtherShiftIso e he s) ≪≫
  Functor.isoWhiskerLeft ((isFiniteDimensional k ℬ).ι ⋙ restrict φ hφ)
    (eqToIso (congrArg (CategoryTheory.shiftFunctor (GradedModuleCatB 𝒜)) hs.symm))

include h hk in
/-- A left adjoint of the restriction of the other part of the library is induction. -/
def finiteOtherInduceIso (hB : Module.Finite k B)
    {L : (Canon.GradedLeftModule.finiteDimensional.{u} 𝒜').FullSubcategory ⥤
      (Canon.GradedLeftModule.finiteDimensional.{u} ℬ').FullSubcategory}
    (adj : L ⊣ Canon.GradedLeftModule.finiteRestrictFunctor φ' hφ') :
    (finiteOtherEquivalence e he).functor ⋙ L ⋙ (finiteOtherEquivalence f hf).inverse ⋙
        (isFiniteDimensional k ℬ).ι ≅
      (isFiniteDimensional k 𝒜).ι ⋙ induce φ hφ :=
  let E := finiteOtherEquivalence e he
  let F := finiteOtherEquivalence f hf
  let adj₁ := (E.toAdjunction.comp (adj.comp F.symm.toAdjunction)).ofNatIsoRight
    (Functor.isoWhiskerRight (finiteOtherRestrictIso e he f hf φ hφ hk φ' hφ' h).symm E.inverse ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ E.unitIso.symm ≪≫
      Functor.rightUnitor _)
  Functor.isoWhiskerRight
    (adj₁.leftAdjointUniq (finiteInduceRestrictAdjunction φ hφ hk))
    (isFiniteDimensional k ℬ).ι

end Finite

end GradedModuleCatB
