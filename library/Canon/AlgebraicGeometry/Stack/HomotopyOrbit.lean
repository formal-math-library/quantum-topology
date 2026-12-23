import Canon.AlgebraicGeometry.Group.Torsor
import Canon.AlgebraicGeometry.Stack.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Action

universe u v' u'

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open scoped MonObj

namespace CategoryTheory

variable {C : Type*} [Category C] [CartesianMonoidalCategory C]

/-- `f : X ⟶ Y` is a map of right actions along `φ : M ⟶ N`: `f (x g) = f(x) φ(g)` on `T`-points
(Goerss's `Λ`-morphisms for `φ = 𝟙`, and `Λ₁`-maps via `Λ₁ → Λ₂`).
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 51-52, prose.
Catalogue: ht-con-homotopy-orbit-stack-x-e-of-a-group-scheme-action. -/
def RightActObj.IsEquivariant {M N X Y : C} [MonObj M] [MonObj N] [RightActObj M X]
    [RightActObj N Y] (φ : M ⟶ N) (f : X ⟶ Y) : Prop :=
  ∀ {T : C} (x : T ⟶ X) (g : T ⟶ M),
    (lift x g ≫ RightActObj.act) ≫ f = lift (x ≫ f) (g ≫ φ) ≫ RightActObj.act

/-- The right action `(u, g) h = (u, g h)` on `U ⊗ M`: the trivial torsor `U ×_S Λ → U`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 51-52, prose.
Catalogue: ht-con-homotopy-orbit-stack-x-e-of-a-group-scheme-action. -/
@[instance_reducible]
def RightActObj.prodRight (U M : C) [MonObj M] : RightActObj M (U ⊗ M) where
  act := lift (fst _ _ ≫ fst U M) ((fst _ _ ≫ snd U M) * snd _ M)
  act_one x := by
    simp only [comp_lift, lift_fst_assoc, MonObj.comp_mul, lift_snd, mul_one, lift_comp_fst_snd]
  act_mul x g h := by
    simp only [comp_lift, lift_fst_assoc, MonObj.comp_mul, lift_snd, lift_fst, mul_assoc]

/-- The (necessarily trivial) right action of `M` on the terminal object: over `S`, on `S`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Example 3.2, first ex.
Catalogue: ht-def-classifying-stack-of-a-group-scheme. -/
instance RightActObj.tensorUnit (M : C) [MonObj M] : RightActObj M (𝟙_ C) where
  act := toUnit _
  act_one _ := toUnit_unique _ _
  act_mul _ _ _ := toUnit_unique _ _

end CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} (Λ : Over S) [GrpObj Λ] (X : Over S) [RightActObj Λ X]

/-- An object of `X ×_Λ EΛ` over `U`: a `Λ ×_S U`-torsor `P → U` (`Λ` acts over `U`, freely and
transitively on fibres of `P(T) → U(T)`, sections fpqc-locally) with a `Λ`-map `α : P → U ×_S X`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 51-52, prose.
Catalogue: ht-con-homotopy-orbit-stack-x-e-of-a-group-scheme-action. -/
structure HomotopyOrbit where
  /-- The base `U → S`. -/
  base : Over S
  /-- The total space `P` of the torsor. -/
  tot : Over S
  [rightActObj : RightActObj Λ tot]
  /-- The torsor projection `P → U`. -/
  proj : tot ⟶ base
  proj_act : RightActObj.act (M := Λ) ≫ proj = fst tot Λ ≫ proj
  existsUnique_act {T : Over S} (x y : T ⟶ tot) (h : x ≫ proj = y ≫ proj) :
    ∃! g : T ⟶ Λ, lift x g ≫ RightActObj.act = y
  generate_mem_fpqcTopology : Sieve.generate (Presieve.singleton proj.left) ∈ fpqcTopology base.left
  /-- The `X`-component `P ⟶ X` of `α : P → U ×_S X`. -/
  orbit : tot ⟶ X
  isEquivariant_orbit : RightActObj.IsEquivariant (𝟙 Λ) orbit

attribute [instance] HomotopyOrbit.rightActObj

/-- The classifying stack `BΛ := S ×_Λ EΛ` of `Λ`-torsors, for the trivial action on `S`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Example 3.2, first ex.
Catalogue: ht-def-classifying-stack-of-a-group-scheme. -/
abbrev ClassifyingStack : Type (u + 1) := HomotopyOrbit Λ (𝟙_ (Over S))

namespace HomotopyOrbit

variable {Λ X}

/-- A morphism `(P', α') → (P, α)` over `f : U' ⟶ U`: an equivariant `P' ⟶ P` over `f` and `X`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 51-52, prose.
Catalogue: ht-con-homotopy-orbit-stack-x-e-of-a-group-scheme-action. -/
@[ext]
structure Hom (a b : HomotopyOrbit Λ X) where
  /-- The map of bases `U' ⟶ U`. -/
  base : a.base ⟶ b.base
  /-- The map of torsors `P' ⟶ P`. -/
  tot : a.tot ⟶ b.tot
  proj_comp : a.proj ≫ base = tot ≫ b.proj
  isEquivariant_tot : RightActObj.IsEquivariant (𝟙 Λ) tot
  tot_comp_orbit : tot ≫ b.orbit = a.orbit

/-- The category structure on `X ×_Λ EΛ`, composing maps of bases and of torsors.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 51-52, prose.
Catalogue: ht-con-homotopy-orbit-stack-x-e-of-a-group-scheme-action. -/
instance : Category (HomotopyOrbit Λ X) where
  Hom := Hom
  id a :=
    { base := 𝟙 _, tot := 𝟙 _, proj_comp := by simp only [Category.comp_id, Category.id_comp]
      tot_comp_orbit := by simp only [Category.id_comp]
      isEquivariant_tot := by intro T x k; simp only [Category.comp_id] }
  comp f g :=
    { base := f.base ≫ g.base, tot := f.tot ≫ g.tot
      proj_comp := by simp only [reassoc_of% f.proj_comp, g.proj_comp, Category.assoc]
      isEquivariant_tot := by
        intro T x k
        have h₁ := f.isEquivariant_tot x k
        have h₂ := g.isEquivariant_tot (x ≫ f.tot) k
        simp only [Category.comp_id, Category.assoc] at h₁ h₂ ⊢
        rw [reassoc_of% h₁, h₂]
      tot_comp_orbit := by simp only [Category.assoc, g.tot_comp_orbit, f.tot_comp_orbit] }
  id_comp f := Hom.ext (Category.id_comp f.base) (Category.id_comp f.tot)
  comp_id f := Hom.ext (Category.comp_id f.base) (Category.comp_id f.tot)
  assoc f g h := Hom.ext (Category.assoc f.base g.base h.base) (Category.assoc f.tot g.tot h.tot)

variable (Λ X) in
/-- The structure functor `X ×_Λ EΛ ⥤ Over S`, `(U, P, α) ↦ U`, exhibiting it as fibred over `S`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 51-52, prose.
Catalogue: ht-con-homotopy-orbit-stack-x-e-of-a-group-scheme-action. -/
def toBase : HomotopyOrbit Λ X ⥤ Over S where
  obj a := a.base
  map f := f.base

variable (Λ) in
/-- The presentation `q : X → X ×_Λ EΛ` on `U`-points: `f : U ⟶ X` goes to `P = U ×_S Λ` with
`α(u, g) = (u, f(u) g)`. The map `q` itself is `orbitPoint Λ (𝟙 X)`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 51-52, prose.
Catalogue: ht-con-homotopy-orbit-stack-x-e-of-a-group-scheme-action. -/
noncomputable def orbitPoint {U : Over S} (f : U ⟶ X) : HomotopyOrbit Λ X :=
  letI := RightActObj.prodRight U Λ
  have act_eq {T : Over S} (x : T ⟶ U ⊗ Λ) (g : T ⟶ Λ) :
      lift x g ≫ RightActObj.act = lift (x ≫ fst U Λ) ((x ≫ snd U Λ) * g) := by
    change lift x g ≫ lift (fst _ _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) = _
    simp only [comp_lift, MonObj.comp_mul, lift_fst_assoc, lift_snd]
  { base := U, tot := U ⊗ Λ, proj := fst U Λ, proj_act := lift_fst _ _
    existsUnique_act := fun x y h => ⟨(x ≫ snd U Λ)⁻¹ * (y ≫ snd U Λ), by
      beta_reduce
      rw [act_eq, mul_inv_cancel_left, h, lift_comp_fst_snd], fun g hg => by
      beta_reduce at hg
      rw [act_eq] at hg
      rw [← hg, lift_snd, inv_mul_cancel_left]⟩
    generate_mem_fpqcTopology := by
      rw [Sieve.id_mem_iff_eq_top.mp (show Sieve.generate (Presieve.singleton (fst U Λ).left)
        (𝟙 _) from ⟨_, (lift (𝟙 U) 1).left, (fst U Λ).left, Presieve.singleton_self _,
          by rw [← Over.comp_left, lift_fst, Over.id_left]⟩)]
      exact GrothendieckTopology.top_mem _ _
    orbit := lift (fst U Λ ≫ f) (snd U Λ) ≫ RightActObj.act
    isEquivariant_orbit := by
      intro T x g
      rw [act_eq]
      simp only [comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc, Category.comp_id,
        RightActObj.act_mul] }

variable {Λ₁ Λ₂ X₁ X₂ : Over S} [GrpObj Λ₁] [GrpObj Λ₂] [RightActObj Λ₁ X₁] [RightActObj Λ₂ X₂]

/-- The induced `X₁ ×_{Λ₁} EΛ₁ → X₂ ×_{Λ₂} EΛ₂`, `(P, α) ↦ (P ×^{Λ₁} Λ₂, qα)`, for `φ : Λ₁ ⟶ Λ₂`,
`q : X₁ ⟶ X₂`: a functor over `S` with natural `φ`-maps `P ⟶ P ×^{Λ₁} Λ₂` over `U`, compatible
with `q`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 54, prose.
Catalogue: ht-con-induced-morphism-of-homotopy-orbit-stacks-from-a-compatible. -/
structure InducedMap (φ : Λ₁ ⟶ Λ₂) [IsMonHom φ] (q : X₁ ⟶ X₂) where
  /-- `(P, α) ↦ (P ×^{Λ₁} Λ₂, qα)` on objects and morphisms. -/
  functor : HomotopyOrbit Λ₁ X₁ ⥤ HomotopyOrbit Λ₂ X₂
  functor_comp_toBase : functor ⋙ toBase Λ₂ X₂ = toBase Λ₁ X₁
  /-- The map `P ⟶ P ×^{Λ₁} Λ₂`, `x ↦ [x, 1]`. -/
  incl (a : HomotopyOrbit Λ₁ X₁) : a.tot ⟶ (functor.obj a).tot
  incl_proj (a : HomotopyOrbit Λ₁ X₁) : incl a ≫ (functor.obj a).proj =
    a.proj ≫ eqToHom (Functor.congr_obj functor_comp_toBase a).symm
  isEquivariant_incl (a : HomotopyOrbit Λ₁ X₁) : RightActObj.IsEquivariant φ (incl a)
  incl_orbit (a : HomotopyOrbit Λ₁ X₁) : incl a ≫ (functor.obj a).orbit = a.orbit ≫ q
  incl_natural {a b : HomotopyOrbit Λ₁ X₁} (f : a ⟶ b) :
    incl a ≫ (functor.map f).tot = f.tot ≫ incl b

section SemidirectInclusion

open RightMulDistribModObj

variable (H Λ₀ X : Over S) [GrpObj H] [GrpObj Λ₀] [RightMulDistribModObj H Λ₀]
  [RightActObj (semidirectProduct H Λ₀).X X]

/-- The right `Λ₀`-action on a right `Λ₀ ⋉ H`-object `X` restricted along `inl`, `x g = x (g, 1)`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 3.14, Eq. 3.2.
Catalogue: ht-not-notation-x-0-x-and-the-induced-morphism-between-them. -/
@[instance_reducible]
noncomputable def SemidirectInclusion.rightActObjRestrict : RightActObj Λ₀ X :=
  RightActObj.comap (inl H Λ₀).hom.hom

/-- The source `X//Λ₀ = X ×_{Λ₀} EΛ₀` of `X//Λ₀ → X//Λ`, for the action restricted along `inl`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 3.14, Eq. 3.2.
Catalogue: ht-not-notation-x-0-x-and-the-induced-morphism-between-them. -/
abbrev SemidirectInclusion.Source : Type (u + 1) :=
  letI := SemidirectInclusion.rightActObjRestrict H Λ₀ X
  HomotopyOrbit Λ₀ X

/-- `X//Λ₀ → X//Λ` (`X//Λ := X ×_Λ EΛ`) for `Λ = Λ₀ ⋉ H` on `X`: induced along `inl`, `𝟙 X`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 3.14, Eq. 3.2.
Catalogue: ht-not-notation-x-0-x-and-the-induced-morphism-between-them. -/
abbrev SemidirectInclusion : Type (u + 1) :=
  letI := SemidirectInclusion.rightActObjRestrict H Λ₀ X
  InducedMap (inl H Λ₀).hom.hom (𝟙 X)

end SemidirectInclusion

end HomotopyOrbit

end AlgebraicGeometry.Scheme

/-- Simplicial homotopy orbits `X ×_Λ EΛ` of a group on a right `Λ`-set (`MulAction Λᵐᵒᵖ X`): the
nerve of the action category, with objects `X` and morphisms `X × Λ`, `x ⟶ x g`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 3.5.
Catalogue: ht-con-homotopy-orbit-quotient-space-of-a-group-action-on-a-set. -/
def SSet.homotopyOrbit (Λ X : Type u) [Group Λ] [MulAction Λᵐᵒᵖ X] : SSet.{u} :=
  nerve (ActionCategory Λᵐᵒᵖ X)

namespace CategoryTheory.Pseudofunctor

open AlgebraicGeometry Bicategory

variable {X : Scheme.{u}} (F : LocallyDiscrete (Over X)ᵒᵖ ⥤ᵖ Cat.{v', u'})

/-- A gerbe over `X`: an fpqc stack in groupoids `G → X` in which, after pulling back along some
faithfully flat `V → U` with `V` affine, objects over affine `U` become isomorphic and exist.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 5.38(1).
Catalogue: ht-def-gerbe. -/
class IsGerbe : Prop extends F.IsStack (Scheme.fpqcTopology.over X) where
  isGroupoid (U : Over X) : IsGroupoid (F.obj (.mk (op U)))
  locallyIso {U : Over X} (hU : IsAffine U.left) (x₁ x₂ : F.obj (.mk (op U))) :
    ∃ (V : Over X) (f : V ⟶ U), IsAffine V.left ∧ Flat f.left ∧ Surjective f.left ∧
      Nonempty ((F.map f.op.toLoc).toFunctor.obj x₁ ≅ (F.map f.op.toLoc).toFunctor.obj x₂)
  locallyNonempty {U : Over X} (hU : IsAffine U.left) :
    ∃ (V : Over X) (f : V ⟶ U), IsAffine V.left ∧ Flat f.left ∧ Surjective f.left ∧
      Nonempty (F.obj (.mk (op V)))

/-- A neutral gerbe: a gerbe `q : G → X` with a section `s : X → G`, i.e. an object over `𝟙 X`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 5.38(2).
Catalogue: ht-def-neutral-gerbe. -/
class IsNeutralGerbe : Prop extends F.IsGerbe where
  nonempty_section : Nonempty (F.obj (.mk (op (Over.mk (𝟙 X)))))

end CategoryTheory.Pseudofunctor
