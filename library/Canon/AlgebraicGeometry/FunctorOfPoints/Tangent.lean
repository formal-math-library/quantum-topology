import Canon.AlgebraicGeometry.FunctorOfPoints.Scheme
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes

universe v u

open CategoryTheory

namespace AlgebraicGeometry.FunctorOfPoints

variable {R : Type u} [CommRing R]

/-- The functor `A ↦ A ⋊ A^ι` on commutative `R`-algebras: Mathlib's square-zero extension
`TrivSqZeroExt A (ι → A)`, a map `f : A → B` acting on both coordinates. For finite `ι` it is
`A[xᵢ : i ∈ ι]/(xᵢxⱼ : i, j ∈ ι)` (`ι → A` is a product, not a direct sum). For `ι` a point it is
`A(ε)`, for `ι` two points `A(ε₁, ε₂)`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.2, p. 20, prose.
Catalogue: ht-def-dual-numbers. -/
abbrev squareZeroFunctor (ι : Type v) : CommAlgCat.{v} R ⥤ CommAlgCat.{v} R where
  obj A := CommAlgCat.of R (TrivSqZeroExt A (ι → A))
  map {A B} f := CommAlgCat.ofHom
    { toFun := fun x => TrivSqZeroExt.inl (f.hom x.fst) + TrivSqZeroExt.inr (f.hom ∘ x.snd)
      map_one' := by ext <;> simp only [TrivSqZeroExt.fst_one, map_one, TrivSqZeroExt.inl_one,
          TrivSqZeroExt.snd_one, Pi.comp_zero, map_zero, Function.const_zero,
          TrivSqZeroExt.inr_zero, add_zero, Pi.zero_apply]
      map_mul' := fun x y => by ext <;> simp only [TrivSqZeroExt.fst_mul, map_mul,
          TrivSqZeroExt.inl_mul, TrivSqZeroExt.snd_mul, op_smul_eq_smul, map_comp_add,
          TrivSqZeroExt.inr_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, smul_zero,
          TrivSqZeroExt.snd_inr, Pi.add_apply, Pi.zero_apply, Function.comp_apply, Pi.smul_apply,
          smul_eq_mul, zero_add]
      map_zero' := by ext <;> simp only [TrivSqZeroExt.fst_zero, map_zero, TrivSqZeroExt.inl_zero,
          TrivSqZeroExt.snd_zero, Pi.comp_zero, Function.const_zero, TrivSqZeroExt.inr_zero,
          add_zero, Pi.zero_apply]
      map_add' := fun x y => by ext <;> simp only [TrivSqZeroExt.fst_add, map_add,
          TrivSqZeroExt.inl_add, TrivSqZeroExt.snd_add, map_comp_add, TrivSqZeroExt.inr_add,
          TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.snd_inr, Pi.add_apply, Pi.zero_apply, Function.comp_apply, zero_add]
      commutes' := fun r => by ext <;> simp only [TrivSqZeroExt.algebraMap_eq_inl',
          TrivSqZeroExt.fst_inl, AlgHom.commutes, TrivSqZeroExt.snd_inl, Pi.comp_zero, map_zero,
          Function.const_zero, TrivSqZeroExt.inr_zero, add_zero, Pi.zero_apply] }
  map_id _ := by ext <;> simp only [CommAlgCat.hom_id, AlgHom.coe_id, id_eq, CompTriple.comp_eq,
      ConcreteCategory.hom_ofHom, AlgHom.coe_comp, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, Function.comp_apply, TrivSqZeroExt.inlAlgHom_apply, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.inr_zero, add_zero, AlgHom.id_comp, Pi.zero_apply,
      LinearMap.coe_comp, AlgHom.coe_toLinearMap, LinearMap.coe_restrictScalars,
      TrivSqZeroExt.inrHom_apply, TrivSqZeroExt.fst_inr, TrivSqZeroExt.inl_zero,
      TrivSqZeroExt.snd_inr, zero_add, AlgHom.toLinearMap_id, LinearMap.id_comp]
  map_comp _ _ := by ext <;> simp only [CommAlgCat.hom_comp, AlgHom.coe_comp, Function.comp_apply,
      ConcreteCategory.hom_ofHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      TrivSqZeroExt.inlAlgHom_apply, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, Pi.comp_zero,
      map_zero, Function.const_zero, TrivSqZeroExt.inr_zero, add_zero, Pi.zero_apply,
      LinearMap.coe_comp, AlgHom.coe_toLinearMap, LinearMap.coe_restrictScalars,
      TrivSqZeroExt.inrHom_apply, TrivSqZeroExt.fst_inr, TrivSqZeroExt.inl_zero,
      TrivSqZeroExt.snd_inr, zero_add, AlgHom.comp_toLinearMap]

/-- The augmentation `q : A ⋊ A^ι → A`, `xᵢ ↦ 0`, natural in `A`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.2, p. 20, prose.
Catalogue: ht-def-dual-numbers. -/
@[simps]
def squareZeroFunctor.aug (ι : Type v) : squareZeroFunctor (R := R) ι ⟶ 𝟭 _ where
  app A := CommAlgCat.ofHom (TrivSqZeroExt.fstHom R A (ι → A))
  naturality _ _ _ := CommAlgCat.hom_ext <| AlgHom.ext fun _ => by simp only [Functor.id_obj,
      CommAlgCat.hom_comp, ConcreteCategory.hom_ofHom, AlgHom.coe_comp, AlgHom.coe_mk,
      RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_apply,
      TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, add_zero, Functor.id_map]

/-- The unit `A → A ⋊ A^ι`, `a ↦ a`, natural in `A`; it splits the augmentation.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.2, p. 20, prose.
Catalogue: ht-def-dual-numbers. -/
@[simps]
def squareZeroFunctor.unit (ι : Type v) : 𝟭 _ ⟶ squareZeroFunctor (R := R) ι where
  app A := CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom R A (ι → A))
  naturality _ _ _ := CommAlgCat.hom_ext <| AlgHom.ext fun _ =>
    TrivSqZeroExt.ext (by simp only [Functor.id_obj, Functor.id_map, CommAlgCat.hom_comp,
        ConcreteCategory.hom_ofHom, AlgHom.coe_comp, Function.comp_apply,
        TrivSqZeroExt.inlAlgHom_apply, TrivSqZeroExt.fst_inl, AlgHom.coe_mk, RingHom.coe_mk,
        MonoidHom.coe_mk, OneHom.coe_mk, TrivSqZeroExt.snd_inl, Pi.comp_zero, map_zero,
        Function.const_zero, TrivSqZeroExt.inr_zero,
        add_zero]) (funext fun _ => by simp only [Functor.id_obj, Functor.id_map,
        CommAlgCat.hom_comp, ConcreteCategory.hom_ofHom, AlgHom.coe_comp, Function.comp_apply,
        TrivSqZeroExt.inlAlgHom_apply, TrivSqZeroExt.snd_inl, Pi.zero_apply, AlgHom.coe_mk,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, TrivSqZeroExt.fst_inl, Pi.comp_zero,
        map_zero, Function.const_zero, TrivSqZeroExt.inr_zero, add_zero])

/-- The dual numbers `A(ε) = A[x]/(x²)` of a commutative `R`-algebra `A`, as a functor of `A`; the
augmentation `q : A(ε) → A` is `squareZeroFunctor.aug`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.2, p. 20, prose.
Catalogue: ht-def-dual-numbers. -/
abbrev dualNumbers : CommAlgCat.{v} R ⥤ CommAlgCat.{v} R := squareZeroFunctor PUnit

/-- The tangent functor `Tan_X(A) = X(A(ε))` of an `R`-functor `X`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.2, p. 20, prose.
Catalogue: ht-con-tangent-functor. -/
def tangentFunctor (X : CommAlgCat.{v} R ⥤ Type v) : CommAlgCat.{v} R ⥤ Type v := dualNumbers ⋙ X

/-- The projection `Tan_X → X`, induced by the augmentation `q : A(ε) → A`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.2, p. 20, prose.
Catalogue: ht-con-tangent-functor. -/
def tangentFunctor.proj (X : CommAlgCat.{v} R ⥤ Type v) : tangentFunctor X ⟶ X :=
  Functor.whiskerRight (squareZeroFunctor.aug _) X

/-- The zero section `s : X → Tan_X`, induced by the unit `A → A(ε)`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.2, p. 20, prose.
Catalogue: ht-con-tangent-functor. -/
def tangentFunctor.zeroSection (X : CommAlgCat.{v} R ⥤ Type v) : X ⟶ tangentFunctor X :=
  Functor.whiskerRight (squareZeroFunctor.unit _) X

/-- The map `Tan_f : Tan_X → Tan_S` of a morphism `f : X → S` of `R`-functors, `f` at `A(ε)`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.2, p. 20, prose.
Catalogue: ht-con-tangent-functor. -/
def tangentFunctor.map {X S : CommAlgCat.{v} R ⥤ Type v} (f : X ⟶ S) :
    tangentFunctor X ⟶ tangentFunctor S :=
  Functor.whiskerLeft dualNumbers f

/-- The relative tangent functor `Tan_{X/S} = Tan_X ×_{Tan_S} S` of `f : X → S`, the pullback of
`Tan_f` along the zero section `s : S → Tan_S`, as the subfunctor of `Tan_X` of the `t` with
`Tan_f t = s(f(q t))`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.2, p. 20, prose.
Catalogue: ht-con-relative-tangent-functor. -/
def relTangentFunctor {X S : CommAlgCat.{v} R ⥤ Type v} (f : X ⟶ S) :
    Subfunctor (tangentFunctor X) where
  obj A := {t | (tangentFunctor.map f).app A t =
    (tangentFunctor.proj X ≫ f ≫ tangentFunctor.zeroSection S).app A t}
  map {A B} g t ht := by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at ht ⊢
    exact (NatTrans.naturality_apply (tangentFunctor.map f) g t).trans ((congrArg _ ht).trans
      (NatTrans.naturality_apply
        (tangentFunctor.proj X ≫ f ≫ tangentFunctor.zeroSection S) g t).symm)

/-- The algebra `A(ε₁, ε₂) = A[x, y]/(x², xy, y²)`, as a functor of `A`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.2, p. 20, prose.
Catalogue: ht-con-abelian-group-structure-on-the-relative-tangent-functor. -/
abbrev dualNumbers₂ : CommAlgCat.{v} R ⥤ CommAlgCat.{v} R := squareZeroFunctor (ULift (Fin 2))

/-- The first projection `A(ε₁, ε₂) → A(ε)`, `ε₁ ↦ ε`, `ε₂ ↦ 0`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.2, p. 20, prose.
Catalogue: ht-con-abelian-group-structure-on-the-relative-tangent-functor. -/
def dualNumbers₂.fst (A : CommAlgCat.{v} R) : dualNumbers₂.obj A ⟶ dualNumbers.obj A :=
  CommAlgCat.ofHom
    ((TrivSqZeroExt.map (LinearMap.pi fun _ => LinearMap.proj ⟨0⟩)).restrictScalars R)

/-- The second projection `A(ε₁, ε₂) → A(ε)`, `ε₁ ↦ 0`, `ε₂ ↦ ε`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.2, p. 20, prose.
Catalogue: ht-con-abelian-group-structure-on-the-relative-tangent-functor. -/
def dualNumbers₂.snd (A : CommAlgCat.{v} R) : dualNumbers₂.obj A ⟶ dualNumbers.obj A :=
  CommAlgCat.ofHom
    ((TrivSqZeroExt.map (LinearMap.pi fun _ => LinearMap.proj ⟨1⟩)).restrictScalars R)

/-- The fold map `A(ε₁, ε₂) → A(ε)`, `ε₁, ε₂ ↦ ε`, which induces the addition.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.2, p. 20, prose.
Catalogue: ht-con-abelian-group-structure-on-the-relative-tangent-functor. -/
def dualNumbers₂.fold (A : CommAlgCat.{v} R) : dualNumbers₂.obj A ⟶ dualNumbers.obj A :=
  CommAlgCat.ofHom ((TrivSqZeroExt.map
    (LinearMap.pi fun _ => LinearMap.proj ⟨0⟩ + LinearMap.proj ⟨1⟩)).restrictScalars R)

/-- The comparison map `X(A(ε₁, ε₂)) → Tan_X(A) ×_{X(A)} Tan_X(A)`, `u ↦ (X(fst) u, X(snd) u)`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.2, p. 20, prose.
Catalogue: ht-con-abelian-group-structure-on-the-relative-tangent-functor. -/
def tangentPair (X : CommAlgCat.{v} R ⥤ Type v) (A : CommAlgCat.{v} R) :
    X.obj (dualNumbers₂.obj A) → {p : (tangentFunctor X).obj A × (tangentFunctor X).obj A //
      (tangentFunctor.proj X).app A p.1 = (tangentFunctor.proj X).app A p.2} := fun u =>
  ⟨(X.map (dualNumbers₂.fst A) u, X.map (dualNumbers₂.snd A) u), by
    have e : dualNumbers₂.fst A ≫ (squareZeroFunctor.aug _).app A =
        dualNumbers₂.snd A ≫ (squareZeroFunctor.aug _).app A :=
      CommAlgCat.hom_ext <| AlgHom.ext fun _ => by simp only [Functor.id_obj, dualNumbers₂.fst,
          Fin.isValue, squareZeroFunctor.aug_app, CommAlgCat.hom_comp, ConcreteCategory.hom_ofHom,
          AlgHom.coe_comp, AlgHom.coe_restrictScalars', Function.comp_apply,
          TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_map, dualNumbers₂.snd]
    change X.map _ (X.map _ u) = X.map _ (X.map _ u)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, e]⟩

/-- The restriction `A ⋊ A^ι → A(ε)` to the coordinate `j`, `xⱼ ↦ ε` and `xᵢ ↦ 0` for `i ≠ j`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.2, p. 20, prose.
Catalogue: ht-con-abelian-group-structure-on-the-relative-tangent-functor. -/
def squareZeroFunctor.coord {ι : Type v} (j : ι) (A : CommAlgCat.{v} R) :
    (squareZeroFunctor ι).obj A ⟶ dualNumbers.obj A :=
  CommAlgCat.ofHom
    ((TrivSqZeroExt.map (LinearMap.pi fun _ => LinearMap.proj j)).restrictScalars R)

/-- The comparison map `X(A ⋊ A^ι) → Tan_X(A) ×_{X(A)} ⋯ ×_{X(A)} Tan_X(A)` (`ι` factors),
`u ↦ (X(coord j) u)_j`; for `ι` two points it is `tangentPair`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.2, p. 20, prose.
Catalogue: ht-con-abelian-group-structure-on-the-relative-tangent-functor. -/
def tangentTuple (X : CommAlgCat.{v} R ⥤ Type v) (ι : Type v) (A : CommAlgCat.{v} R) :
    X.obj ((squareZeroFunctor ι).obj A) → {t : ι → (tangentFunctor X).obj A //
      ∀ j j', (tangentFunctor.proj X).app A (t j) = (tangentFunctor.proj X).app A (t j')} :=
  fun u => ⟨fun j => X.map (squareZeroFunctor.coord j A) u, fun j j' => by
    have e : ∀ j, squareZeroFunctor.coord j A ≫ (squareZeroFunctor.aug _).app A =
        (squareZeroFunctor.aug ι).app A := fun j =>
      CommAlgCat.hom_ext <| AlgHom.ext fun _ => by simp only [Functor.id_obj,
          squareZeroFunctor.coord, squareZeroFunctor.aug_app, CommAlgCat.hom_comp,
          ConcreteCategory.hom_ofHom, AlgHom.coe_comp, AlgHom.coe_restrictScalars',
          Function.comp_apply, TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_map]
    change X.map _ (X.map _ u) = X.map _ (X.map _ u)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, e, e]⟩

/-- `X` glues tangent vectors: for every finite nonempty `ι`, the comparison map
`X(A ⋊ A^ι) → Tan_X(A) ×_{X(A)} ⋯ ×_{X(A)} Tan_X(A)` is bijective, i.e. `X` takes the pullback
`A ⋊ A^ι = A(ε) ×_A ⋯ ×_A A(ε)` to a pullback. Schemes satisfy it.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.2, p. 20, prose.
Catalogue: ht-con-abelian-group-structure-on-the-relative-tangent-functor. -/
def SquareZeroGluing (X : CommAlgCat.{v} R ⥤ Type v) : Prop :=
  ∀ (ι : Type v) [Finite ι] [Nonempty ι] (A : CommAlgCat.{v} R),
    Function.Bijective (tangentTuple X ι A)

/-- `S` separates tangent vectors: the comparison maps of `SquareZeroGluing` are injective.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.2, p. 20, prose.
Catalogue: ht-con-abelian-group-structure-on-the-relative-tangent-functor. -/
def SquareZeroSeparated (S : CommAlgCat.{v} R ⥤ Type v) : Prop :=
  ∀ (ι : Type v) [Finite ι] [Nonempty ι] (A : CommAlgCat.{v} R),
    Function.Injective (tangentTuple S ι A)

/-- The fibre product `Tan_{X/S} ×_X Tan_{X/S}` of `f : X → S`: the pairs of relative tangent
vectors over the same point of `X`, as a subfunctor of the pointwise product.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.2, p. 20, prose.
Catalogue: ht-con-abelian-group-structure-on-the-relative-tangent-functor. -/
def relTangentFibreProd {X S : CommAlgCat.{v} R ⥤ Type v} (f : X ⟶ S) :
    Subfunctor (FunctorToTypes.prod (relTangentFunctor f).toFunctor
      (relTangentFunctor f).toFunctor) where
  obj A := {p | (tangentFunctor.proj X).app A p.1.1 = (tangentFunctor.proj X).app A p.2.1}
  map {A B} g p hp := by
    change (tangentFunctor.proj X).app B ((tangentFunctor X).map g p.1.1) =
      (tangentFunctor.proj X).app B ((tangentFunctor X).map g p.2.1)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
    exact congrArg (X.map g) hp

/-- The sum of two relative tangent vectors over the same point of `X`, at one algebra `A`:
`(t₁, t₂) ↦ X(fold)(u)` for the unique `u ∈ X(A(ε₁, ε₂))` restricting to `t₁` and `t₂`, where
`tangentTuple X _ A` is bijective and `tangentTuple S _ A` injective.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.2, p. 20, prose.
Catalogue: ht-con-abelian-group-structure-on-the-relative-tangent-functor. -/
noncomputable def relTangentAddApp {X S : CommAlgCat.{v} R ⥤ Type v} (f : X ⟶ S)
    {A : CommAlgCat.{v} R} (hXA : Function.Bijective (tangentTuple X (ULift.{v} (Fin 2)) A))
    (hSA : Function.Injective (tangentTuple S (ULift.{v} (Fin 2)) A))
    (t₁ t₂ : (relTangentFunctor f).obj A)
    (h : (tangentFunctor.proj X).app A t₁ = (tangentFunctor.proj X).app A t₂) :
    (relTangentFunctor f).obj A :=
  ⟨X.map (dualNumbers₂.fold A) ((Equiv.ofBijective _ hXA).symm ⟨fun j => ![t₁.1, t₂.1] j.down,
    fun ⟨j⟩ ⟨j'⟩ => by fin_cases j <;> fin_cases j' <;> first | rfl | exact h | exact h.symm⟩), by
    have hu := Equiv.ofBijective_apply_symm_apply _ hXA ⟨fun j => ![t₁.1, t₂.1] j.down,
      fun ⟨j⟩ ⟨j'⟩ => by fin_cases j <;> fin_cases j' <;> first | rfl | exact h | exact h.symm⟩
    generalize (Equiv.ofBijective _ hXA).symm _ = u at hu ⊢
    have h₁ : X.map (squareZeroFunctor.coord ⟨0⟩ A) u = t₁.1 := congrArg (fun p => p.1 ⟨0⟩) hu
    have h₂ : X.map (squareZeroFunctor.coord ⟨1⟩ A) u = t₂.1 := congrArg (fun p => p.1 ⟨1⟩) hu
    have ht₁ := t₁.2; have ht₂ := t₂.2
    simp only [Set.mem_ofPred_eq, relTangentFunctor] at ht₁ ht₂ ⊢
    let ι₂ := (squareZeroFunctor.unit (ULift.{v} (Fin 2))).app A
    have e : ∀ j, ι₂ ≫ squareZeroFunctor.coord j A = (squareZeroFunctor.unit _).app A := fun j =>
      CommAlgCat.hom_ext <| AlgHom.ext fun _ => by simp only [Functor.id_obj,
          squareZeroFunctor.unit_app, squareZeroFunctor.coord, CommAlgCat.hom_comp,
          ConcreteCategory.hom_ofHom, AlgHom.coe_comp, AlgHom.coe_restrictScalars',
          Function.comp_apply, TrivSqZeroExt.inlAlgHom_apply, TrivSqZeroExt.map_inl, ι₂]
    have e₃ : ι₂ ≫ dualNumbers₂.fold A = (squareZeroFunctor.unit _).app A :=
      CommAlgCat.hom_ext <| AlgHom.ext fun _ => by simp only [Functor.id_obj,
          squareZeroFunctor.unit_app, dualNumbers₂.fold, Fin.isValue, CommAlgCat.hom_comp,
          ConcreteCategory.hom_ofHom, AlgHom.coe_comp, AlgHom.coe_restrictScalars',
          Function.comp_apply, TrivSqZeroExt.inlAlgHom_apply, TrivSqZeroExt.map_inl, ι₂]
    have e₄ : dualNumbers₂.fold A ≫ (squareZeroFunctor.aug _).app A =
        squareZeroFunctor.coord ⟨0⟩ A ≫ (squareZeroFunctor.aug _).app A :=
      CommAlgCat.hom_ext <| AlgHom.ext fun _ => by
        simp only [Functor.id_obj, dualNumbers₂.fold, Fin.isValue, squareZeroFunctor.aug_app,
            CommAlgCat.hom_comp, ConcreteCategory.hom_ofHom, AlgHom.coe_comp,
            AlgHom.coe_restrictScalars', Function.comp_apply, TrivSqZeroExt.fstHom_apply,
            TrivSqZeroExt.fst_map, squareZeroFunctor.coord]
    change f.app _ t₁.1 = S.map _ (f.app A (X.map _ t₁.1)) at ht₁
    change f.app _ t₂.1 = S.map _ (f.app A (X.map _ t₂.1)) at ht₂
    change X.map _ t₁.1 = X.map _ t₂.1 at h
    have hv : f.app _ u = S.map ι₂ (f.app A (X.map ((squareZeroFunctor.aug _).app A) t₁.1)) := by
      refine hSA (Subtype.ext (funext (ULift.forall.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩))))
      · change S.map _ (f.app _ u) = S.map _ (S.map _ _)
        rw [← NatTrans.naturality_apply, h₁, ht₁, ← Functor.map_comp_apply, e]
      · change S.map _ (f.app _ u) = S.map _ (S.map _ _)
        rw [← NatTrans.naturality_apply, h₂, ht₂, ← Functor.map_comp_apply, e, h]
    change f.app _ (X.map _ u) = S.map _ (f.app A (X.map _ (X.map _ u)))
    rw [NatTrans.naturality_apply, hv, ← Functor.map_comp_apply, e₃, ← Functor.map_comp_apply,
      e₄, Functor.map_comp_apply, h₁]⟩

/-- The addition `Tan_{X/S} ×_X Tan_{X/S} → Tan_{X/S}` of a map `f : X → S` of `R`-functors, a
natural transformation over `X`: `(t₁, t₂) ↦ X(fold)(u)` for the unique `u ∈ X(A(ε₁, ε₂))`
restricting to `t₁` and `t₂`. It is defined when `X` glues and `S` separates square-zero
extensions (`SquareZeroGluing`, `SquareZeroSeparated`), as for schemes.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.2, p. 20, prose.
Catalogue: ht-con-abelian-group-structure-on-the-relative-tangent-functor. -/
noncomputable def relTangentAdd {X S : CommAlgCat.{v} R ⥤ Type v} (f : X ⟶ S)
    (hX : SquareZeroGluing X) (hS : SquareZeroSeparated S) :
    (relTangentFibreProd f).toFunctor ⟶ (relTangentFunctor f).toFunctor where
  app A := ↾fun p => relTangentAddApp f (hX _ A) (hS _ A) p.1.1 p.1.2 p.2
  naturality A B g := by
    ext p
    apply Subtype.ext
    have n : ∀ j, dualNumbers₂.map g ≫ squareZeroFunctor.coord j B =
        squareZeroFunctor.coord j A ≫ dualNumbers.map g := fun j =>
      CommAlgCat.hom_ext <| AlgHom.ext fun _ => TrivSqZeroExt.ext
        (by simp only [squareZeroFunctor.coord, CommAlgCat.hom_comp, ConcreteCategory.hom_ofHom,
            AlgHom.coe_comp, AlgHom.coe_restrictScalars', AlgHom.coe_mk, RingHom.coe_mk,
            MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_apply, map_add, TrivSqZeroExt.map_inl,
            TrivSqZeroExt.map_inr, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.fst_map,
            TrivSqZeroExt.snd_map]) (funext fun _ => by simp only [squareZeroFunctor.coord,
            CommAlgCat.hom_comp, ConcreteCategory.hom_ofHom, AlgHom.coe_comp,
            AlgHom.coe_restrictScalars', AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
            OneHom.coe_mk, Function.comp_apply, map_add, TrivSqZeroExt.map_inl,
            TrivSqZeroExt.map_inr, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
            TrivSqZeroExt.snd_inr, Pi.add_apply, Pi.zero_apply, LinearMap.pi_apply,
            LinearMap.coe_proj, Function.eval, zero_add, TrivSqZeroExt.fst_map,
            TrivSqZeroExt.snd_map])
    have n₃ : dualNumbers₂.map g ≫ dualNumbers₂.fold B =
        dualNumbers₂.fold A ≫ dualNumbers.map g :=
      CommAlgCat.hom_ext <| AlgHom.ext fun _ => TrivSqZeroExt.ext (by simp only [dualNumbers₂.fold,
          Fin.isValue, CommAlgCat.hom_comp, ConcreteCategory.hom_ofHom, AlgHom.coe_comp,
          AlgHom.coe_restrictScalars', AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, Function.comp_apply, map_add, TrivSqZeroExt.map_inl, TrivSqZeroExt.map_inr,
          TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
          TrivSqZeroExt.fst_map, TrivSqZeroExt.snd_map])
        (funext fun _ => by simp only [dualNumbers₂.fold, Fin.isValue, CommAlgCat.hom_comp,
            ConcreteCategory.hom_ofHom, AlgHom.coe_comp, AlgHom.coe_restrictScalars', AlgHom.coe_mk,
            RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_apply, map_add,
            TrivSqZeroExt.map_inl, TrivSqZeroExt.map_inr, TrivSqZeroExt.snd_add,
            TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, Pi.add_apply, Pi.zero_apply,
            LinearMap.pi_apply, LinearMap.add_apply, LinearMap.coe_proj, Function.eval, zero_add,
            TrivSqZeroExt.fst_map, TrivSqZeroExt.snd_map])
    let q := (relTangentFibreProd f).toFunctor.map g p
    let u := (Equiv.ofBijective _ (hX (ULift.{v} (Fin 2)) A)).symm
      ⟨fun j => ![p.1.1.1, p.1.2.1] j.down,
        fun ⟨j⟩ ⟨j'⟩ => by
          fin_cases j <;> fin_cases j' <;> first | rfl | exact p.2 | exact p.2.symm⟩
    have hu := Equiv.ofBijective_apply_symm_apply _ (hX (ULift.{v} (Fin 2)) A)
      ⟨fun j => ![p.1.1.1, p.1.2.1] j.down,
        fun ⟨j⟩ ⟨j'⟩ => by
          fin_cases j <;> fin_cases j' <;> first | rfl | exact p.2 | exact p.2.symm⟩
    have hw : (Equiv.ofBijective _ (hX (ULift.{v} (Fin 2)) B)).symm
        ⟨fun j => ![q.1.1.1, q.1.2.1] j.down,
          fun ⟨j⟩ ⟨j'⟩ => by
          fin_cases j <;> fin_cases j' <;> first | rfl | exact q.2 | exact q.2.symm⟩ =
        X.map (dualNumbers₂.map g) u := by
      refine (Equiv.symm_apply_eq _).2
        (Subtype.ext (funext (ULift.forall.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩))))
      · change _ = X.map (squareZeroFunctor.coord ⟨0⟩ B) (X.map (dualNumbers₂.map g) u)
        rw [← Functor.map_comp_apply, n, Functor.map_comp_apply]
        exact (congrArg (fun r => X.map (dualNumbers.map g) (r.1 ⟨0⟩)) hu).symm
      · change _ = X.map (squareZeroFunctor.coord ⟨1⟩ B) (X.map (dualNumbers₂.map g) u)
        rw [← Functor.map_comp_apply, n, Functor.map_comp_apply]
        exact (congrArg (fun r => X.map (dualNumbers.map g) (r.1 ⟨1⟩)) hu).symm
    refine (congrArg (X.map (dualNumbers₂.fold B)) hw).trans ?_
    rw [← Functor.map_comp_apply, n₃, Functor.map_comp_apply]
    rfl

/-- The negation `A(ε) → A(ε)`, `ε ↦ -ε`, natural in `A`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.2, p. 20, prose.
Catalogue: ht-con-abelian-group-structure-on-the-relative-tangent-functor. -/
def dualNumbers.neg : dualNumbers (R := R) ⟶ dualNumbers where
  app A := CommAlgCat.ofHom ((TrivSqZeroExt.map (-LinearMap.id)).restrictScalars R)
  naturality _ _ _ := CommAlgCat.hom_ext <| AlgHom.ext fun _ =>
    TrivSqZeroExt.ext (by simp only [CommAlgCat.hom_comp, ConcreteCategory.hom_ofHom,
        AlgHom.coe_comp, AlgHom.coe_restrictScalars', AlgHom.coe_mk, RingHom.coe_mk,
        MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_apply, map_add, TrivSqZeroExt.map_inl,
        TrivSqZeroExt.map_inr, LinearMap.neg_apply, LinearMap.id_coe, id_eq, TrivSqZeroExt.inr_neg,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_neg, TrivSqZeroExt.fst_inr,
        neg_zero, add_zero, TrivSqZeroExt.fst_map, TrivSqZeroExt.snd_map,
        map_comp_neg]) (funext fun _ => by simp only [CommAlgCat.hom_comp,
        ConcreteCategory.hom_ofHom, AlgHom.coe_comp, AlgHom.coe_restrictScalars', AlgHom.coe_mk,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_apply, map_add,
        TrivSqZeroExt.map_inl, TrivSqZeroExt.map_inr, LinearMap.neg_apply, LinearMap.id_coe, id_eq,
        TrivSqZeroExt.inr_neg, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_neg,
        TrivSqZeroExt.snd_inr, Pi.add_apply, Pi.zero_apply, Pi.neg_apply, zero_add,
        TrivSqZeroExt.fst_map, TrivSqZeroExt.snd_map, map_comp_neg])

/-- The negation `Tan_{X/S} → Tan_{X/S}` of a map `f : X → S` of `R`-functors, `X` of the negation
`ε ↦ -ε` of `A(ε)`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.2, p. 20, prose.
Catalogue: ht-con-abelian-group-structure-on-the-relative-tangent-functor. -/
def relTangentNeg {X S : CommAlgCat.{v} R ⥤ Type v} (f : X ⟶ S) :
    (relTangentFunctor f).toFunctor ⟶ (relTangentFunctor f).toFunctor where
  app A := ↾fun (t : (relTangentFunctor f).obj A) => ⟨X.map (dualNumbers.neg.app A) t.1, by
    have ht := t.2
    have e₁ : (squareZeroFunctor.unit _).app A ≫ dualNumbers.neg.app A =
        (squareZeroFunctor.unit _).app A :=
      CommAlgCat.hom_ext <| AlgHom.ext fun _ => by simp only [Functor.id_obj,
          squareZeroFunctor.unit_app, dualNumbers.neg, CommAlgCat.hom_comp,
          ConcreteCategory.hom_ofHom, AlgHom.coe_comp, AlgHom.coe_restrictScalars',
          Function.comp_apply, TrivSqZeroExt.inlAlgHom_apply, TrivSqZeroExt.map_inl]
    have e₂ : dualNumbers.neg.app A ≫ (squareZeroFunctor.aug _).app A =
        (squareZeroFunctor.aug _).app A :=
      CommAlgCat.hom_ext <| AlgHom.ext fun _ => by simp only [Functor.id_obj, dualNumbers.neg,
          squareZeroFunctor.aug_app, CommAlgCat.hom_comp, ConcreteCategory.hom_ofHom,
          AlgHom.coe_comp, AlgHom.coe_restrictScalars', Function.comp_apply,
          TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_map]
    change f.app _ t.1 = S.map ((squareZeroFunctor.unit _).app A)
      (f.app A (X.map ((squareZeroFunctor.aug _).app A) t.1)) at ht
    change f.app (dualNumbers.obj A) (X.map (dualNumbers.neg.app A) t.1) =
      S.map ((squareZeroFunctor.unit _).app A) (f.app A (X.map ((squareZeroFunctor.aug _).app A)
        (X.map (dualNumbers.neg.app A) t.1)))
    refine (NatTrans.naturality_apply f (dualNumbers.neg.app A) t.1).trans
      ((congrArg (S.map (dualNumbers.neg.app A)) ht).trans
        ((Functor.map_comp_apply S _ _ _).symm.trans ?_))
    rw [e₁]
    exact congrArg (fun y => S.map ((squareZeroFunctor.unit _).app A) (f.app A y))
      ((congrArg (fun φ => X.map φ t.1) e₂).symm.trans (Functor.map_comp_apply X _ _ t.1))⟩
  naturality A B g := by
    ext (t : (relTangentFunctor f).obj A)
    apply Subtype.ext
    change X.map (dualNumbers.neg.app B) (X.map (dualNumbers.map g) t.1) =
      X.map (dualNumbers.map g) (X.map (dualNumbers.neg.app A) t.1)
    exact (Functor.map_comp_apply X _ _ t.1).symm.trans
      ((congrArg (fun φ => X.map φ t.1) (dualNumbers.neg.naturality g)).trans
        (Functor.map_comp_apply X _ _ t.1))

end AlgebraicGeometry.FunctorOfPoints
