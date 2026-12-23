import Canon.AlgebraicGeometry.Stack.BunG.VectorBundle
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Data.Complex.Basic
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RingTheory.Adjoin.Basic

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory TensorProduct

attribute [-instance] Pseudofunctor.CoGrothendieck.categoryStruct

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}}

/-- The functor `- ⊗ N` on `𝒪_Y`-modules: `M ⊗ N` is the sheafification of the presheaf
`U ↦ M(U) ⊗_{𝒪(U)} N(U)`.
See more: gaitsgory-seminar-notes-2009, §2.7, unnumbered.
Catalogue: rt-def-higgs-bundle-moduli. -/
def sheafTensorRight (N : Y.Modules) : Y.Modules ⥤ Y.Modules :=
  letI := Presheaf.isLocallyInjective_of_injective (Opens.grothendieckTopology Y)
    (𝟙 Y.ringCatSheaf.obj) fun _ _ _ h => h
  letI := Presheaf.isLocallySurjective_of_surjective (J := Opens.grothendieckTopology Y)
    (𝟙 Y.ringCatSheaf.obj) fun _ x => ⟨x, rfl⟩
  toPresheafOfModules Y ⋙
    (𝟭 _ : Y.PresheafOfModules ⥤
      _root_.PresheafOfModules (Y.presheaf ⋙ forget₂ CommRingCat RingCat)) ⋙
    MonoidalCategory.tensorRight
      (C := _root_.PresheafOfModules (Y.presheaf ⋙ forget₂ CommRingCat RingCat))
      ((toPresheafOfModules Y).obj N) ⋙
    PresheafOfModules.sheafification (R₀ := Y.ringCatSheaf.obj) (𝟙 Y.ringCatSheaf.obj)

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry

/-- A Higgs pair of rank `n` on `Y` with values in `Ω`: a rank-`n` vector bundle `M` with a Higgs
field `f : M ⟶ M ⊗ Ω` (no integrability condition: on a curve `f ∧ f = 0` is automatic).
See more: gaitsgory-seminar-notes-2009, §2.7, unnumbered.
Catalogue: rt-def-higgs-bundle-moduli. -/
structure HiggsPair (Y : Scheme.{u}) (Ω : Y.Modules) (n : ℕ) where
  /-- The vector bundle `M`. -/
  bundle : Y.Modules
  isLocallyFreeOfRank : Scheme.Modules.IsLocallyFreeOfRank n bundle
  /-- The Higgs field `f : M → M ⊗ Ω`. -/
  field : bundle ⟶ (Scheme.Modules.sheafTensorRight Ω).obj bundle

namespace HiggsPair

variable {Y : Scheme.{u}} {Ω : Y.Modules} {n : ℕ}

/-- A morphism of Higgs pairs: `φ : M ⟶ M'` with `f ≫ (φ ⊗ Ω) = φ ≫ f'`.
See more: gaitsgory-seminar-notes-2009, §2.7, unnumbered.
Catalogue: rt-def-higgs-bundle-moduli. -/
@[ext]
structure Hom (E E' : HiggsPair Y Ω n) where
  /-- The map of vector bundles. -/
  hom : E.bundle ⟶ E'.bundle
  comm : E.field ≫ (Scheme.Modules.sheafTensorRight Ω).map hom = hom ≫ E'.field

/-- The category of Higgs pairs of rank `n` on `Y`.
See more: gaitsgory-seminar-notes-2009, §2.7, unnumbered.
Catalogue: rt-def-higgs-bundle-moduli. -/
instance : Category (HiggsPair Y Ω n) where
  Hom := Hom
  id E := ⟨𝟙 _, by
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]⟩
  comp φ ψ := ⟨φ.hom ≫ ψ.hom, by
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc, φ.comm, Category.assoc, ψ.comm,
      Category.assoc]⟩

end HiggsPair

variable {X S : Scheme.{u}} (p : X ⟶ S) (Ω : X.Modules) (n : ℕ)

/-- The twist `pr_X^* Ω` on `X ×_S T`, pulled back along `pr_X : X ×_S T → X`.
See more: gaitsgory-seminar-notes-2009, §2.7, unnumbered.
Catalogue: rt-def-higgs-bundle-moduli. -/
abbrev higgsTwist (T : Over S) : ((Over.pullback p).obj T).left.Modules :=
  (Scheme.Modules.pullback ((Over.pullback p).obj T).hom).obj Ω

/-- `T^*Bun_n` over `Sch/S`, as the moduli of Higgs pairs over `Bun_n`: a point over `T → S` is a
point `(T, M)` of `Bun_n = BunVect p n` (`M` a rank-`n` vector bundle on `X ×_S T`) with a Higgs
field `f : M → M ⊗ pr_X^* Ω` (`Ω = Ω_{X/S}` in the source). `toBunVect` is the projection
`T^*Bun_n → Bun_n`.
See more: gaitsgory-seminar-notes-2009, §2.7, unnumbered.
Catalogue: rt-def-higgs-bundle-moduli. -/
structure HiggsModuli where
  /-- The point `(T, M)` of `Bun_n` under the Higgs bundle. -/
  toBunVect : BunVect p n
  /-- The Higgs field `f : M → M ⊗ pr_X^* Ω` on `X ×_S T`. -/
  field : (toBunVect.obj.obj.fiber : ((Over.pullback p).obj toBunVect.obj.obj.base).left.Modules) ⟶
    (Scheme.Modules.sheafTensorRight (higgsTwist p Ω toBunVect.obj.obj.base)).obj
      toBunVect.obj.obj.fiber

variable {p Ω n} in
/-- The Higgs pair `(M, f)` on `X ×_S T` of a point of `T^*Bun_n` over `T`.
See more: gaitsgory-seminar-notes-2009, §2.7, unnumbered.
Catalogue: rt-def-higgs-bundle-moduli. -/
def HiggsModuli.pair (E : HiggsModuli p Ω n) :
    HiggsPair ((Over.pullback p).obj E.toBunVect.obj.obj.base).left
      (higgsTwist p Ω E.toBunVect.obj.obj.base) n where
  bundle := E.toBunVect.obj.obj.fiber
  isLocallyFreeOfRank := E.toBunVect.property
  field := E.field

/-- The fibre of `T^*Bun_n` over `T`: the groupoid of Higgs pairs on `X ×_S T`.
See more: gaitsgory-seminar-notes-2009, §2.7, unnumbered.
Catalogue: rt-def-higgs-bundle-moduli. -/
abbrev HiggsModuli.Fibre (T : Over S) : Type _ :=
  Core (HiggsPair ((Over.pullback p).obj T).left (higgsTwist p Ω T) n)

end AlgebraicGeometry

namespace Matrix.GeneralLinearGroup

variable (n : ℕ)

/-- The coordinate ring `ℂ[g_ij, det⁻¹]` of `GL_n`, as functions on `GL_n(ℂ)`.
See more: simpson-moduli-ii, §9, unnumbered, immediately before Theorem 9.6.
Catalogue: rt-def-monodromy-framed-higgs-bundle-contained-subgroup-monodromy-g. -/
def regularFunctions : Subalgebra ℂ (GL (Fin n) ℂ → ℂ) :=
  Algebra.adjoin ℂ (Set.range (fun ij : Fin n × Fin n => fun g : GL (Fin n) ℂ =>
    (g : Matrix (Fin n) (Fin n) ℂ) ij.1 ij.2) ∪
    {fun g : GL (Fin n) ℂ => (g : Matrix (Fin n) (Fin n) ℂ).det⁻¹})

/-- An algebraic subgroup of `GL_n(ℂ)`: the common zeros of a set of regular functions.
See more: simpson-moduli-ii, §9, unnumbered, immediately before Theorem 9.6.
Catalogue: rt-def-monodromy-framed-higgs-bundle-contained-subgroup-monodromy-g. -/
def IsAlgebraicSubgroup (G : Subgroup (GL (Fin n) ℂ)) : Prop :=
  ∃ I : Set (GL (Fin n) ℂ → ℂ), I ⊆ regularFunctions n ∧
    (G : Set (GL (Fin n) ℂ)) = {g | ∀ φ ∈ I, φ g = 0}

/-- An algebraic representation of `GL_n(ℂ)`: finite-dimensional, with regular matrix coefficients
`g ↦ ℓ(ρ(g) v)`.
See more: simpson-moduli-ii, §9, unnumbered, immediately before Theorem 9.6.
Catalogue: rt-def-monodromy-framed-higgs-bundle-contained-subgroup-monodromy-g. -/
def IsAlgebraicRep : ObjectProperty (Rep.{0} ℂ (GL (Fin n) ℂ)) := fun V =>
  FiniteDimensional ℂ V ∧
    ∀ (v : V) (ℓ : Module.Dual ℂ V), (fun g => ℓ (V.ρ g v)) ∈ regularFunctions n

/-- The standard representation of `GL_n(ℂ)` on `ℂ^n`, `g • v = g v`.
See more: simpson-moduli-ii, §9, unnumbered, immediately before Theorem 9.6.
Catalogue: rt-def-monodromy-framed-higgs-bundle-contained-subgroup-monodromy-g. -/
def stdRep : Representation ℂ (GL (Fin n) ℂ) (Fin n → ℂ) :=
  (Matrix.toLinAlgEquiv'.toRingEquiv.toMonoidHom).comp (Units.coeHom _)

/-- `ℂ^n` as an algebraic representation.
See more: simpson-moduli-ii, §9, unnumbered, immediately before Theorem 9.6.
Catalogue: rt-def-monodromy-framed-higgs-bundle-contained-subgroup-monodromy-g. -/
def stdAlgRep : (IsAlgebraicRep n).FullSubcategory :=
  ⟨Rep.of (stdRep n), inferInstanceAs (FiniteDimensional ℂ (Fin n → ℂ)), fun v ℓ => by
    have h : (fun g => ℓ (stdRep n g v)) =
        ∑ i, ∑ j, (v j * ℓ (fun k => if i = k then 1 else 0)) •
        fun g : GL (Fin n) ℂ => (g : Matrix (Fin n) (Fin n) ℂ) i j := by
      funext g
      rw [LinearMap.pi_apply_eq_sum_univ ℓ]
      simp only [stdRep, RingHom.toMonoidHom_eq_coe, RingEquiv.toRingHom_eq_coe,
        AlgEquiv.toRingEquiv_toRingHom, MonoidHom.coe_comp, MonoidHom.coe_coe, RingHom.coe_coe,
        Function.comp_apply, Units.coeHom_apply, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec,
        dotProduct, mul_comm, smul_eq_mul, Finset.sum_mul, mul_assoc, Finset.sum_apply,
        Pi.smul_apply, mul_left_comm]
    rw [show (Rep.of (stdRep n)).ρ = stdRep n from rfl, h]
    exact sum_mem fun i _ => sum_mem fun j _ =>
      Subalgebra.smul_mem (S := regularFunctions n)
        (Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩)) _⟩

/-- Algebraic representations contain the trivial representation `ℂ` and are closed under `⊗`
(the coefficients of `V ⊗ W` are sums of products of those of `V` and `W`), so they form a
monoidal full subcategory of `Rep GL_n(ℂ)`.
See more: simpson-moduli-ii, §9, unnumbered, immediately before Theorem 9.6.
Catalogue: rt-def-monodromy-framed-higgs-bundle-contained-subgroup-monodromy-g. -/
instance : (IsAlgebraicRep n).IsMonoidal where
  prop_unit := ⟨inferInstanceAs (FiniteDimensional ℂ ℂ), fun v ℓ =>
    (congrArg (· ∈ regularFunctions n) (funext fun _ => rfl :
      (fun g => ℓ ((𝟙_ (Rep.{0} ℂ (GL (Fin n) ℂ))).ρ g v)) = algebraMap ℂ _ (ℓ v))).mpr
      (Subalgebra.algebraMap_mem _ _)⟩
  prop_tensor V W hV hW := by
    have := hV.1
    have := hW.1
    refine ⟨inferInstanceAs (FiniteDimensional ℂ (V.V ⊗[ℂ] W.V)), fun x ℓ => ?_⟩
    induction x using TensorProduct.induction_on with
    | zero =>
      simp only [map_zero]
      exact zero_mem _
    | add x y hx hy =>
      simp only [map_add]
      exact add_mem hx hy
    | tmul v w =>
      let bV := Module.finBasis ℂ V.V
      let bW := Module.finBasis ℂ W.V
      have h : (fun g => ℓ ((V ⊗ W).ρ g (v ⊗ₜ w))) = ∑ i, ∑ j, ℓ (bV i ⊗ₜ bW j) •
          ((fun g => bV.coord i (V.ρ g v)) * fun g => bW.coord j (W.ρ g w)) := by
        funext g
        change ℓ (V.ρ g v ⊗ₜ W.ρ g w) = _
        conv_lhs => rw [← bV.sum_repr (V.ρ g v), ← bW.sum_repr (W.ρ g w)]
        simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul,
          map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply,
          Module.Basis.coord_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h]
      exact sum_mem fun i _ => sum_mem fun j _ => Subalgebra.smul_mem _
        (mul_mem (hV.2 v (bV.coord i)) (hW.2 w (bW.coord j))) _

end Matrix.GeneralLinearGroup

open Matrix.GeneralLinearGroup Functor.LaxMonoidal

/-- A framed Higgs bundle `(E, β)` of semiharmonic type, rank `n`, on `X` over `S = Spec A` with a
section `σ`, through its frame bundle `(P, b)` (Lemma 9.5), in Tannakian form: the tensor functor
`V ↦ P ×^{GL_n} V` from algebraic representations into the monoidal category `𝒞` of Higgs bundles
of semiharmonic type, the tensor functor `σ^*` (fibre at `σ`), and the point
`b : σ^*(P ×^{GL_n} V) ≅ A ⊗ V`, natural in `V` and compatible with `⊗` and the unit.
`E = P ×^{GL_n} ℂ^n` and `β = b_{ℂ^n}`. Conversely `(E, β)` determines these data up to
isomorphism: `P` is the frame bundle `Isom(𝒪^n, E)`, `b` is the point given by `β`, and a tensor
functor on `Rep GL_n` with a tensor frame is fixed by its value `E` on `ℂ^n` (Tannaka duality:
every algebraic representation is a subquotient of sums of `(ℂ^n)^{⊗a} ⊗ (det⁻¹)^{⊗b}`). So
`IsMonodromyIn` depends only on `(E, β)`.
See more: simpson-moduli-ii, §9, unnumbered, immediately before Theorem 9.6.
Catalogue: rt-def-monodromy-framed-higgs-bundle-contained-subgroup-monodromy-g. -/
structure FramedHiggsBundle (𝒞 : Type*) [Category 𝒞] [MonoidalCategory 𝒞] (A : Type)
    [CommRing A] [Algebra ℂ A] (n : ℕ) where
  /-- The fibre `σ^*` along the section, an `A`-module. -/
  fibre : 𝒞 ⥤ ModuleCat.{0} A
  /-- `σ^*` is a tensor functor. -/
  fibreMonoidal : fibre.Monoidal
  /-- `V ↦ P ×^{GL_n} V`. -/
  assoc : (IsAlgebraicRep n).FullSubcategory ⥤ 𝒞
  /-- `V ↦ P ×^{GL_n} V` is a tensor functor. -/
  assocMonoidal : assoc.Monoidal
  /-- The point `b`: `σ^*(P ×^{GL_n} V) ≅ A ⊗ V`. -/
  frame (V : (IsAlgebraicRep n).FullSubcategory) : fibre.obj (assoc.obj V) ≃ₗ[A] A ⊗[ℂ] V.obj.V
  frame_natural {V W : (IsAlgebraicRep n).FullSubcategory} (φ : V ⟶ W) :
    (frame W).toLinearMap ∘ₗ (fibre.map (assoc.map φ)).hom =
      ((IsAlgebraicRep n).ι.map φ).hom.toLinearMap.baseChange A ∘ₗ (frame V).toLinearMap
  frame_tensor (V W : (IsAlgebraicRep n).FullSubcategory) (x : fibre.obj (assoc.obj V))
    (y : fibre.obj (assoc.obj W)) :
    frame (V ⊗ W) ((fibre.map (μ assoc V W)).hom ((μ fibre (assoc.obj V) (assoc.obj W)).hom
      (x ⊗ₜ[A] y))) =
      (AlgebraTensorModule.distribBaseChange ℂ A V.obj.V W.obj.V).symm (frame V x ⊗ₜ frame W y)
  frame_unit : frame (𝟙_ _) ((fibre.map (ε assoc)).hom ((ε fibre).hom (1 : A))) =
    (1 : A) ⊗ₜ[ℂ] (1 : ℂ)

attribute [instance] FramedHiggsBundle.fibreMonoidal FramedHiggsBundle.assocMonoidal

namespace FramedHiggsBundle

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] {A : Type} [CommRing A] [Algebra ℂ A] {n : ℕ}

/-- The Higgs bundle `E = P ×^{GL_n} ℂ^n` of a framed Higgs bundle.
See more: simpson-moduli-ii, §9, unnumbered, immediately before Theorem 9.6.
Catalogue: rt-def-monodromy-framed-higgs-bundle-contained-subgroup-monodromy-g. -/
def higgsBundle (E : FramedHiggsBundle 𝒞 A n) : 𝒞 := E.assoc.obj (stdAlgRep n)

/-- The monodromy of `(E, β)` is contained in `G`: for every algebraic representation `V` and every
`G`-stable subspace `W ⊆ V` there is a sub-Higgs bundle `F ↪ P ×^{GL_n} V` with `b(σ^*F) = A ⊗ W`.
See more: simpson-moduli-ii, §9, unnumbered, immediately before Theorem 9.6.
Catalogue: rt-def-monodromy-framed-higgs-bundle-contained-subgroup-monodromy-g. -/
def IsMonodromyIn (E : FramedHiggsBundle 𝒞 A n) (G : Subgroup (GL (Fin n) ℂ)) : Prop :=
  ∀ (V : (IsAlgebraicRep n).FullSubcategory) (W : Submodule ℂ V.obj.V),
    (∀ g ∈ G, ∀ w ∈ W, V.obj.ρ g w ∈ W) →
      ∃ (F : 𝒞) (i : F ⟶ E.assoc.obj V), Mono i ∧
        (LinearMap.range (E.fibre.map i).hom).map (E.frame V).toLinearMap = W.baseChange A

/-- `Mono(E, β)` (`S` a point): the intersection of the algebraic subgroups `G ⊆ GL_n(ℂ)` such
that the monodromy of `(E, β)` is contained in `G`.
See more: simpson-moduli-ii, §9, unnumbered, immediately before Theorem 9.6.
Catalogue: rt-def-monodromy-framed-higgs-bundle-contained-subgroup-monodromy-g. -/
def monodromyGroup (E : FramedHiggsBundle 𝒞 ℂ n) : Subgroup (GL (Fin n) ℂ) :=
  sInf {G | IsAlgebraicSubgroup n G ∧ E.IsMonodromyIn G}

end FramedHiggsBundle
