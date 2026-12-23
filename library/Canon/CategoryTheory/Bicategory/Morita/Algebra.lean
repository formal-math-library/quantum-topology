import Canon.CategoryTheory.Bicategory.Morita
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Preadditive.SingleObj
import Mathlib.CategoryTheory.SingleObj
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.TensorProduct.Finite

universe w u u₁ u₂ u₃ v₁

open CategoryTheory MonoidalCategory Limits Opposite Bicategory

namespace CategoryTheory

attribute [local instance] Bimod.monBicategory

/-- The Morita 2-category `ALG_K` of a commutative ring `K`: its objects are the `K`-algebras, a
1-cell `A ⟶ B` is an `(A, B)`-bimodule on which `K` acts equally from both sides, a 2-cell is a map
of bimodules, and `M ≫ N` is the relative tensor product `M ⊗_B N`.  It is the full sub-bicategory
of Mathlib's bicategory `Bimod.monBicategory` of monoids and bimodules in `K`-modules on the
`K`-algebras; the product `⊗_K` of algebras is `MoritaAlg.tensorObj`.

See more: bdsv-modular-categories-bordism p.57
Convention: bimodules, their maps and `⊗_B` are those of Mathlib's `Bimod`; the monoidal product `⊗_K` on algebras, bimodules and maps is `MoritaAlg.tensorObj`, `MoritaAlg.tensorHom` and `MoritaAlg.tensorHom₂`, the other declarations of the same passage. -/
abbrev MoritaAlg (K : Type u) [CommRing K] : Type (u + 1) :=
  letI : Bicategory (Mon (ModuleCat.{u} K)) := Bimod.monBicategory
  InducedBicategory (Mon (ModuleCat.{u} K)) ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj

/-- The bicategory structure of `ALG_K`, induced from `Bimod.monBicategory`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition A.1.
Catalogue: qt-def-morita-2-category-of-algebras-bimodules-and-bimodule-maps. -/
noncomputable instance MoritaAlg.bicategory (K : Type u) [CommRing K] : Bicategory (MoritaAlg K) :=
  InducedBicategory.bicategory

namespace MoritaAlg

variable (K : Type u) [Field K]

/-- The 1-cells of `Alg_K` between finite-dimensional algebras: finite-dimensional bimodules.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §A.2, unnumbered (prose following Definition A.1).
Catalogue: qt-def-the-sub-2-categories-alg-k-and-algl-k-of-alg-k. -/
def finiteClass : OneCellPredicate (InducedBicategory (Mon (ModuleCat.{u} K))
    fun A : {A : AlgCat.{u} K // FiniteDimensional K A} =>
      ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj A.1) where
  mem f := Module.Finite K f.hom.X
  id_mem A := A.2
  comp_mem {_ _ _ f g} hf hg := by
    let π := coequalizer.π (f.hom.actRight ▷ g.hom.X)
      ((MonoidalCategory.associator _ _ _).hom ≫ f.hom.X ◁ g.hom.actLeft)
    have h : Module.Finite K (TensorProduct K f.hom.X g.hom.X) := Module.Finite.tensorProduct K _ _
    have : Module.Finite K (f.hom.X ⊗ g.hom.X : ModuleCat.{u} K) := h
    exact Module.Finite.of_surjective π.hom ((ModuleCat.epi_iff_surjective π).1 inferInstance)

/-- `Alg_K`: finite-dimensional `K`-algebras, finite-dimensional bimodules, bimodule maps.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §A.2, unnumbered (prose following Definition A.1).
Catalogue: qt-def-the-sub-2-categories-alg-k-and-algl-k-of-alg-k. -/
abbrev FinDim : Type (u + 1) := PredicateSubbicategory (finiteClass K)

/-- The 1-cells of `ALG_K` that are left adjoints (have a right adjoint in `ALG_K`).
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §A.2, unnumbered (prose following Definition A.1).
Catalogue: qt-def-the-sub-2-categories-alg-k-and-algl-k-of-alg-k. -/
def leftAdjointClass : OneCellPredicate (MoritaAlg K) where
  mem f := Bicategory.IsLeftAdjoint f
  id_mem A := .mk (Bicategory.Adjunction.id A)
  comp_mem {_ _ _ f g} _ _ :=
    .mk ((Bicategory.Adjunction.ofIsLeftAdjoint f).comp (Bicategory.Adjunction.ofIsLeftAdjoint g))

/-- `ALGL_K`: all `K`-algebras, left-adjoint bimodules, bimodule maps.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §A.2, unnumbered (prose following Definition A.1).
Catalogue: qt-def-the-sub-2-categories-alg-k-and-algl-k-of-alg-k. -/
abbrev LeftAdj : Type (u + 1) := PredicateSubbicategory (leftAdjointClass K)

end MoritaAlg

variable (k : Type w) [CommRing k]

/-- A bimodule (linear profunctor) `P : C ⇸ D` of `k`-linear categories: a functor
`(d, c) ↦ P(d, c)`, `Dᵒᵖ ⥤ C ⥤ ModuleCat k`, additive and `k`-linear in each variable.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.8.
See more: Gunningham–Jordan–Safronov, The finiteness conjecture for skein modules, Definition 1.4.
Catalogue: qt-def-the-bicategory-bimod. -/
structure LinearProfunctor (C : Type u₁) [Category.{w} C] [Preadditive C] [Linear k C]
    (D : Type u₂) [Category.{w} D] [Preadditive D] [Linear k D] where
  /-- The functor `(d, c) ↦ P(d, c)`. -/
  functor : Dᵒᵖ ⥤ C ⥤ ModuleCat.{w} k
  additive (d : Dᵒᵖ) : (functor.obj d).Additive
  linear (d : Dᵒᵖ) : (functor.obj d).Linear k
  map_add {d d' : D} (f g : d ⟶ d') : functor.map (f + g).op = functor.map f.op + functor.map g.op
  map_smul {d d' : D} (r : k) (f : d ⟶ d') : functor.map (r • f).op = r • functor.map f.op

namespace LinearProfunctor

variable {k}
variable {C : Type u₁} [Category.{w} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{w} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{w} E] [Preadditive E] [Linear k E]

/-- The 2-cells of `Bimod_k`: natural transformations of the underlying functors.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.8.
Catalogue: qt-def-the-bicategory-bimod. -/
instance category : Category (LinearProfunctor k C D) :=
  inferInstanceAs (Category (InducedCategory _ LinearProfunctor.functor))

variable (k C) in
/-- The identity bimodule `C ⇸ C`, the Hom-functor `(c', c) ↦ C(c', c)`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.8.
Catalogue: qt-def-the-bicategory-bimod. -/
def id : LinearProfunctor k C C where
  functor := linearCoyoneda k C
  additive _ := inferInstance
  linear _ := ⟨fun f r => by ext x; exact Linear.comp_smul _ _ _ x r f⟩
  map_add f g := by ext c x; exact Preadditive.add_comp _ _ _ f g x
  map_smul r f := by ext c x; exact Linear.smul_comp _ _ _ r f x

/-- The integrand `(d', d) ↦ P(d', c) ⊗ Q(e, d)` of the composite `Q ∘ P` at `(e, c)`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.8.
Catalogue: qt-def-the-bicategory-bimod. -/
def compIntegrand (P : LinearProfunctor k C D) (Q : LinearProfunctor k D E) :
    Eᵒᵖ ⥤ C ⥤ Dᵒᵖ ⥤ D ⥤ ModuleCat.{w} k :=
  (((Functor.whiskeringLeft₂ _).obj Q.functor).obj P.functor.flip).obj
      (Functor.whiskeringLeft₂ (ModuleCat.{w} k) ⋙ (Functor.whiskeringRight _ _ _).obj
        ((evaluation _ _).obj (curriedTensor (ModuleCat.{w} k)))).flip

/-- The composite `Q ∘ P : C ⇸ E` of `P : C ⇸ D` and `Q : D ⇸ E`: the coend
`(e, c) ↦ ∫^d P(d, c) ⊗ Q(e, d)`, the quotient of `⨁_d P(d, c) ⊗ Q(e, d)` by
`p·f ⊗ q ∼ p ⊗ f·q`; it is additive and `k`-linear. The factors stand in the
order of Gunningham–Jordan–Safronov (Definition 1.4, p. 6: `F(c, d) ⊗ G(d, e)`); BDSV
(Definition 2.8, p. 10) print them swapped, `Q(e, d) ⊗ P(d, c)` with `(q·f, p) ∼ (q, f·p)`,
the same quotient through the braiding of `ModuleCat`. The middle category `D` is small, as the
objects of `Bimod_k` are in the sources, so the coend exists.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.8.
See more: Gunningham–Jordan–Safronov, The finiteness conjecture for skein modules, Definition 1.4,
p. 6.
Catalogue: qt-def-the-bicategory-bimod. -/
noncomputable def comp {D : Type w} [Category.{w} D] [Preadditive D] [Linear k D]
    (P : LinearProfunctor k C D) (Q : LinearProfunctor k D E) : LinearProfunctor k C E where
  functor := P.compIntegrand Q ⋙ (Functor.whiskeringRight _ _ _).obj (coendFunctor D _)
  additive e := ⟨fun {c c' f g} => by
    have := fun d : D => P.additive (op d)
    show coend.map (((P.compIntegrand Q).obj e).map (f + g)) =
      coend.map (((P.compIntegrand Q).obj e).map f) + coend.map (((P.compIntegrand Q).obj e).map g)
    refine coend.hom_ext fun d => ?_
    rw [Preadditive.comp_add, coend.ι_map, coend.ι_map, coend.ι_map]
    simp only [compIntegrand, Functor.whiskeringLeft₂_obj_obj_obj_obj_obj, Functor.flip_obj_obj,
      Functor.comp_obj, Functor.whiskeringRight_obj_obj, evaluation_obj_obj, curriedTensor_obj_obj,
      Functor.whiskeringLeft₂_obj_obj_obj_obj_map, Functor.flip_obj_map, Functor.comp_map,
      Functor.whiskeringRight_obj_map, Functor.whiskerRight_app, evaluation_obj_map,
      Functor.whiskeringLeft₂_map_app_app_app_app, Functor.flip_map_app, curriedTensor_map_app,
      Functor.map_add, NatTrans.app_add, Preadditive.add_comp]
    rfl⟩
  linear e := ⟨fun {c c'} f r => by
    have := fun d : D => P.linear (op d)
    show coend.map (((P.compIntegrand Q).obj e).map (r • f)) =
      r • coend.map (((P.compIntegrand Q).obj e).map f)
    refine coend.hom_ext fun d => ?_
    rw [Linear.comp_smul, coend.ι_map, coend.ι_map]
    simp only [compIntegrand, Functor.whiskeringLeft₂_obj_obj_obj_obj_obj, Functor.flip_obj_obj,
      Functor.comp_obj, Functor.whiskeringRight_obj_obj, evaluation_obj_obj, curriedTensor_obj_obj,
      Functor.whiskeringLeft₂_obj_obj_obj_obj_map, Functor.flip_obj_map, Functor.comp_map,
      Functor.whiskeringRight_obj_map, Functor.whiskerRight_app, evaluation_obj_map,
      Functor.whiskeringLeft₂_map_app_app_app_app, Functor.flip_map_app, curriedTensor_map_app,
      Functor.map_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]
    rfl⟩
  map_add f g := by
    refine NatTrans.ext (funext fun c => ?_)
    show coend.map (((P.compIntegrand Q).map (f + g).op).app c) =
      coend.map (((P.compIntegrand Q).map f.op).app c) +
        coend.map (((P.compIntegrand Q).map g.op).app c)
    refine coend.hom_ext fun d => ?_
    rw [Preadditive.comp_add, coend.ι_map, coend.ι_map, coend.ι_map]
    simp only [compIntegrand, Functor.whiskeringLeft₂_obj_obj_obj_obj_obj, Functor.flip_obj_obj,
      Functor.comp_obj, Functor.whiskeringRight_obj_obj, evaluation_obj_obj, curriedTensor_obj_obj,
      Functor.whiskeringLeft₂_obj_obj_obj_map_app, Functor.flip_map_app, Functor.comp_map,
      evaluation_obj_map, Functor.whiskeringLeft₂_obj_map_app_app_app, curriedTensor_obj_map,
      Q.map_add, NatTrans.app_add, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp]
    rfl
  map_smul r f := by
    refine NatTrans.ext (funext fun c => ?_)
    show coend.map (((P.compIntegrand Q).map (r • f).op).app c) =
      r • coend.map (((P.compIntegrand Q).map f.op).app c)
    refine coend.hom_ext fun d => ?_
    rw [Linear.comp_smul, coend.ι_map, coend.ι_map]
    simp only [compIntegrand, Functor.whiskeringLeft₂_obj_obj_obj_obj_obj, Functor.flip_obj_obj,
      Functor.comp_obj, Functor.whiskeringRight_obj_obj, evaluation_obj_obj, curriedTensor_obj_obj,
      Functor.whiskeringLeft₂_obj_obj_obj_map_app, Functor.flip_map_app, Functor.comp_map,
      evaluation_obj_map, Functor.whiskeringLeft₂_obj_map_app_app_app, curriedTensor_obj_map,
      Q.map_smul, NatTrans.app_smul, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]
    rfl

variable (k) in
/-- The bimodule `F_* : C ⇸ D`, `F_*(d, c) = D(d, F c)`, of a linear functor `F : C ⥤ D`.
Here `k` is any commutative ring and homs lie in the universe of `k`; BDSV take vector spaces
over `k`: wider than the print.
Here `k` is any commutative ring, with homs in the universe of `k`; BDSV work over a field;
users needing a field carry it.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.9.
Catalogue: qt-def-representable-profunctor. -/
def _root_.CategoryTheory.Functor.toLinearProfunctor (F : C ⥤ D) [F.Additive] [F.Linear k] :
    LinearProfunctor k C D where
  functor := linearCoyoneda k D ⋙ (Functor.whiskeringLeft C D _).obj F
  additive d := show (F ⋙ (linearCoyoneda k D).obj d).Additive from inferInstance
  linear _ := ⟨fun g r => by
    ext x; exact (congrArg (x ≫ ·) (F.map_smul r g)).trans (Linear.comp_smul _ _ _ x r _)⟩
  map_add f g := by ext c x; exact Preadditive.add_comp _ _ _ f g x
  map_smul r f := by ext c x; exact Linear.smul_comp _ _ _ r f x

variable (k) in
/-- The bimodule `F^* : D ⇸ C`, `F^*(c, d) = D(F c, d)`, of a linear functor `F : C ⥤ D`.
Here `k` is any commutative ring and homs lie in the universe of `k`; BDSV take vector spaces
over `k`: wider than the print.
Here `k` is any commutative ring, with homs in the universe of `k`; BDSV work over a field;
users needing a field carry it.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.9.
Catalogue: qt-def-representable-profunctor. -/
def _root_.CategoryTheory.Functor.toLinearProfunctorRev (F : C ⥤ D) [F.Additive] [F.Linear k] :
    LinearProfunctor k D C where
  functor := F.op ⋙ linearCoyoneda k D
  additive c := show ((linearCoyoneda k D).obj (F.op.obj c)).Additive from inferInstance
  linear _ := ⟨fun g r => by ext x; exact Linear.comp_smul _ _ _ x r g⟩
  map_add f g := by
    ext c x
    exact (congrArg (· ≫ (x : F.obj _ ⟶ c)) (F.map_add (f := f) (g := g))).trans
      (Preadditive.add_comp _ _ _ _ _ _)
  map_smul r f := by
    ext c x
    exact (congrArg (· ≫ (x : F.obj _ ⟶ c)) (F.map_smul r f)).trans
      (Linear.smul_comp _ _ _ r _ _)

variable (k) in
/-- `(−)_*` on 2-cells: a natural transformation `α : F ⟶ G` gives `F_* ⟶ G_*`,
`x ↦ x ≫ α_c`.
Definition 2.9 prints no formula on 2-cells; this is the induced one.
Here `k` is any commutative ring and homs lie in the universe of `k`; BDSV take vector spaces
over `k`: wider than the print.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.9.
Catalogue: qt-def-representable-profunctor. -/
def _root_.CategoryTheory.Functor.toLinearProfunctorMap {F G : C ⥤ D} [F.Additive] [F.Linear k]
    [G.Additive] [G.Linear k] (α : F ⟶ G) : F.toLinearProfunctor k ⟶ G.toLinearProfunctor k :=
  ⟨Functor.whiskerLeft (linearCoyoneda k D) ((Functor.whiskeringLeft C D _).map α)⟩

/-- `P` is *representable* if `P ≅ F_*` for some linear functor `F`.
Here `k` is any commutative ring and homs lie in the universe of `k`; BDSV take vector spaces
over `k`: wider than the print.
Here `k` is any commutative ring, with homs in the universe of `k`; BDSV work over a field;
users needing a field carry it.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.9.
Catalogue: qt-def-representable-profunctor. -/
def IsRepresentable (P : LinearProfunctor k C D) : Prop :=
  ∃ (F : C ⥤ D) (_ : F.Additive) (_ : F.Linear k), Nonempty (P ≅ F.toLinearProfunctor k)

/-- `P : D ⇸ C` is *corepresentable* if `P ≅ F^*` for some linear functor `F : C ⥤ D`.
Here `k` is any commutative ring and homs lie in the universe of `k`; BDSV take vector spaces
over `k`: wider than the print.
Here `k` is any commutative ring, with homs in the universe of `k`; BDSV work over a field;
users needing a field carry it.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.9.
Catalogue: qt-def-representable-profunctor. -/
def IsCorepresentable (P : LinearProfunctor k D C) : Prop :=
  ∃ (F : C ⥤ D) (_ : F.Additive) (_ : F.Linear k), Nonempty (P ≅ F.toLinearProfunctorRev k)

end LinearProfunctor

/-- The `k`-linear structure of the one-object category of a `k`-algebra `A`: `End(⋆) = A`,
`g ∘ f = g * f`, sums in `A` (Mathlib's `instPreadditiveSingleObj`), scalars of `k` acting on `A`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §A.2, unnumbered (prose following the sub-2-categories).
Catalogue: qt-con-algebras-as-one-object-enriched-categories. -/
instance SingleObj.linear (A : Type u) [Ring A] [Algebra k A] : Linear k (SingleObj A) where
  homModule _ _ := inferInstanceAs (Module k A)
  smul_comp _ _ _ r f g := mul_smul_comm r g f
  comp_smul _ _ _ f r g := smul_mul_assoc r g f

/-- An `(A, B)`-bimodule `M` as a bimodule `A ⇸ B` of one-object categories: `a` acts by
`m ↦ a • m`, `b` by `m ↦ m • b` (the action of `op b`).
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §A.2, unnumbered (prose following the sub-2-categories).
Catalogue: qt-con-algebras-as-one-object-enriched-categories. -/
def LinearProfunctor.ofBimodule (A B M : Type w) [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    [AddCommGroup M] [Module k M] [Module A M] [Module Bᵐᵒᵖ M] [IsScalarTower k A M]
    [IsScalarTower k Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] :
    LinearProfunctor k (SingleObj A) (SingleObj B) where
  functor :=
    { obj _ :=
        { obj _ := ModuleCat.of k M
          map a := ModuleCat.ofHom (DistribSMul.toLinearMap k M (a : A))
          map_id _ := by ext; exact one_smul A _
          map_comp f g := by ext; exact mul_smul (g : A) f _ }
      map b := { app _ := ModuleCat.ofHom (DistribSMul.toLinearMap k M (MulOpposite.op b.unop))
                 naturality _ _ a := by ext; exact (smul_comm (a : A) _ _).symm }
      map_id _ := by ext; exact one_smul Bᵐᵒᵖ _
      map_comp f g := by ext; exact mul_smul (MulOpposite.op g.unop) (MulOpposite.op f.unop) _ }
  additive _ := ⟨fun {_ _ f g} => by ext; exact add_smul (f : A) g _⟩
  linear _ := ⟨fun f r => by ext; exact smul_assoc r (f : A) _⟩
  map_add f g := by ext; exact add_smul (MulOpposite.op f) (MulOpposite.op g) _
  map_smul r f := by ext; exact smul_assoc r (MulOpposite.op f) _

/-- A bimodule map `φ : M → N` (`k`-linear, `A`-linear and `Bᵐᵒᵖ`-linear) as a 2-cell
`ofBimodule M ⟶ ofBimodule N` of bimodules of one-object categories: `φ` at the single object.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §A.2, unnumbered (prose following the sub-2-categories).
Catalogue: qt-con-algebras-as-one-object-enriched-categories. -/
def LinearProfunctor.ofBimoduleMap (A B : Type w) [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    {M N : Type w} [AddCommGroup M] [Module k M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    [AddCommGroup N] [Module k N] [Module A N] [Module Bᵐᵒᵖ N]
    [IsScalarTower k A N] [IsScalarTower k Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]
    (φ : M →ₗ[k] N) (hA : ∀ (a : A) (m : M), φ (a • m) = a • φ m)
    (hB : ∀ (b : Bᵐᵒᵖ) (m : M), φ (b • m) = b • φ m) :
    LinearProfunctor.ofBimodule k A B M ⟶ LinearProfunctor.ofBimodule k A B N :=
  ⟨{ app _ :=
      { app _ := ModuleCat.ofHom φ
        naturality _ _ a := by ext m; exact hA a m }
     naturality _ _ b := by ext _ m; exact hB (MulOpposite.op b.unop) m }⟩

namespace MoritaAlg

variable {K : Type u} [Field K]

/-- A `K`-algebra `A` as an object of `ALG_K`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §A.2, unnumbered (prose following the sub-2-categories).
Catalogue: qt-con-algebras-as-one-object-enriched-categories. -/
abbrev of {K : Type u} [CommRing K] (A : AlgCat.{u} K) : MoritaAlg K := A

/-- A 1-cell `f : A ⟶ B` of `ALG_K` (a Mathlib `Bimod`) as a bimodule `A ⇸ B` of one-object
categories: the value at the single object is the carrier `f.X`, `a ∈ A` acts covariantly by
`x ↦ actLeft (a ⊗ x)` and `b ∈ B` contravariantly by `x ↦ actRight (x ⊗ b)`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §A.2, unnumbered (prose following the sub-2-categories).
Catalogue: qt-con-algebras-as-one-object-enriched-categories. -/
noncomputable def toLinearProfunctor {A B : AlgCat.{u} K} (f : of A ⟶ of B) :
    LinearProfunctor K (SingleObj A) (SingleObj B) where
  functor :=
    { obj _ :=
        { obj _ := f.hom.X
          map a := ModuleCat.ofHom (f.hom.actLeft.hom ∘ₗ TensorProduct.mk K A f.hom.X a)
          map_id _ := by
            ext x
            have h := congrArg (fun φ => φ.hom ((1 : K) ⊗ₜ[K] x)) f.hom.one_actLeft
            change f.hom.actLeft.hom (algebraMap K A 1 ⊗ₜ[K] x) = (1 : K) • x at h
            rw [map_one, one_smul] at h
            exact h
          map_comp a a' := by
            ext x; exact congrArg (fun φ => φ.hom (((a' : A) ⊗ₜ[K] (a : A)) ⊗ₜ[K] x))
              f.hom.left_assoc }
      map b :=
        { app _ := ModuleCat.ofHom
            (f.hom.actRight.hom ∘ₗ (TensorProduct.mk K f.hom.X B).flip (b.unop : B))
          naturality _ _ a := by
            ext x; exact congrArg (fun φ => φ.hom (((a : A) ⊗ₜ[K] x) ⊗ₜ[K] (b.unop : B)))
              f.hom.middle_assoc }
      map_id _ := by
        ext _ x
        have h := congrArg (fun φ => φ.hom (x ⊗ₜ[K] (1 : K))) f.hom.actRight_one
        change f.hom.actRight.hom (x ⊗ₜ[K] algebraMap K B 1) = (1 : K) • x at h
        rw [map_one, one_smul] at h
        exact h
      map_comp b b' := by
        ext _ x
        exact congrArg (fun φ => φ.hom (x ⊗ₜ[K] ((b.unop : B) ⊗ₜ[K] (b'.unop : B))))
          f.hom.right_assoc }
  additive _ := ⟨fun {_ _ a a'} => by
    ext x
    exact (congrArg f.hom.actLeft.hom (TensorProduct.add_tmul (M := A) a a' x)).trans
      (map_add _ _ _)⟩
  linear _ := ⟨fun a r => by
    ext x
    exact (congrArg f.hom.actLeft.hom ((TensorProduct.mk K A f.hom.X).map_smul₂ r a x)).trans
      (map_smul _ _ _)⟩
  map_add b b' := by
    ext _ x
    exact (congrArg f.hom.actRight.hom (TensorProduct.tmul_add (N := B) x b b')).trans
      (map_add _ _ _)
  map_smul r b := by
    ext _ x
    exact (congrArg f.hom.actRight.hom ((TensorProduct.mk K f.hom.X B x).map_smul r b)).trans
      (map_smul _ _ _)

/-- A 2-cell `η : f ⟶ g` of `ALG_K` (a bimodule map) as a 2-cell
`toLinearProfunctor f ⟶ toLinearProfunctor g`: the map `η` of carriers at the single object.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §A.2, unnumbered (prose following the sub-2-categories).
Catalogue: qt-con-algebras-as-one-object-enriched-categories. -/
noncomputable def toLinearProfunctorMap {A B : AlgCat.{u} K}
    {f g : of A ⟶ of B} (η : f ⟶ g) :
    toLinearProfunctor f ⟶ toLinearProfunctor g :=
  ⟨{ app _ :=
      { app _ := η.hom.hom
        naturality _ _ a := by
          ext x; exact congrArg (fun φ => φ.hom ((a : A) ⊗ₜ[K] x)) η.hom.left_act_hom }
     naturality _ _ b := by
       ext _ x
       exact congrArg (fun φ => φ.hom (x ⊗ₜ[K] (b.unop : B))) η.hom.right_act_hom }⟩

end MoritaAlg

namespace MoritaAlg

section MonoidalProduct

open scoped TensorProduct

variable {K : Type u} [CommRing K]

/-- The monoidal product of `ALG_K` on objects: the `K`-algebra `A ⊗_K B`.

See more: bdsv-modular-categories-bordism p.57 -/
noncomputable def tensorObj (A B : AlgCat.{u} K) : AlgCat.{u} K :=
  AlgCat.of K (A ⊗[K] B)

section Elementwise

variable {A B : AlgCat.{u} K} (f : of A ⟶ of B)

/-- `1` acts as the identity on the left. -/
theorem one_actLeft_apply (x : f.hom.X) : f.hom.actLeft.hom ((1 : A) ⊗ₜ[K] x) = x := by
  have h := congrArg (fun φ => φ.hom ((1 : K) ⊗ₜ[K] x)) f.hom.one_actLeft
  change f.hom.actLeft.hom (algebraMap K A 1 ⊗ₜ[K] x) = (1 : K) • x at h
  rwa [map_one, one_smul] at h

/-- `1` acts as the identity on the right. -/
theorem actRight_one_apply (x : f.hom.X) : f.hom.actRight.hom (x ⊗ₜ[K] (1 : B)) = x := by
  have h := congrArg (fun φ => φ.hom (x ⊗ₜ[K] (1 : K))) f.hom.actRight_one
  change f.hom.actRight.hom (x ⊗ₜ[K] algebraMap K B 1) = (1 : K) • x at h
  rwa [map_one, one_smul] at h

/-- The left action is associative. -/
theorem left_assoc_apply (a a' : A) (x : f.hom.X) :
    f.hom.actLeft.hom ((a * a') ⊗ₜ[K] x) =
      f.hom.actLeft.hom (a ⊗ₜ[K] f.hom.actLeft.hom (a' ⊗ₜ[K] x)) :=
  congrArg (fun φ => φ.hom ((a ⊗ₜ[K] a') ⊗ₜ[K] x)) f.hom.left_assoc

/-- The right action is associative. -/
theorem right_assoc_apply (x : f.hom.X) (b b' : B) :
    f.hom.actRight.hom (x ⊗ₜ[K] (b * b')) =
      f.hom.actRight.hom (f.hom.actRight.hom (x ⊗ₜ[K] b) ⊗ₜ[K] b') :=
  congrArg (fun φ => φ.hom (x ⊗ₜ[K] (b ⊗ₜ[K] b'))) f.hom.right_assoc

/-- The two actions commute. -/
theorem middle_assoc_apply (a : A) (x : f.hom.X) (b : B) :
    f.hom.actRight.hom (f.hom.actLeft.hom (a ⊗ₜ[K] x) ⊗ₜ[K] b) =
      f.hom.actLeft.hom (a ⊗ₜ[K] f.hom.actRight.hom (x ⊗ₜ[K] b)) :=
  congrArg (fun φ => φ.hom ((a ⊗ₜ[K] x) ⊗ₜ[K] b)) f.hom.middle_assoc

end Elementwise

variable {A A' B B' : AlgCat.{u} K}

/-- The left action of `A ⊗_K A'` on `M ⊗_K M'`: `(a ⊗ a') (x ⊗ x') = a x ⊗ a' x'`. -/
noncomputable def tensorActLeft (f : of A ⟶ of B) (g : of A' ⟶ of B') :
    (A ⊗[K] A') ⊗[K] (f.hom.X ⊗[K] g.hom.X) →ₗ[K] f.hom.X ⊗[K] g.hom.X :=
  TensorProduct.map f.hom.actLeft.hom g.hom.actLeft.hom ∘ₗ
    (TensorProduct.tensorTensorTensorComm K A A' f.hom.X g.hom.X).toLinearMap

/-- The right action of `B ⊗_K B'` on `M ⊗_K M'`: `(x ⊗ x') (b ⊗ b') = x b ⊗ x' b'`. -/
noncomputable def tensorActRight (f : of A ⟶ of B) (g : of A' ⟶ of B') :
    (f.hom.X ⊗[K] g.hom.X) ⊗[K] (B ⊗[K] B') →ₗ[K] f.hom.X ⊗[K] g.hom.X :=
  TensorProduct.map f.hom.actRight.hom g.hom.actRight.hom ∘ₗ
    (TensorProduct.tensorTensorTensorComm K f.hom.X g.hom.X B B').toLinearMap

section Laws

variable (f : of A ⟶ of B) (g : of A' ⟶ of B')

/-- `1` acts as the identity on the left of `M ⊗_K M'`. -/
theorem one_tensorActLeft (y : f.hom.X ⊗[K] g.hom.X) :
    tensorActLeft f g ((1 : A ⊗[K] A') ⊗ₜ[K] y) = y := by
  induction y using TensorProduct.induction_on with
  | zero => rw [TensorProduct.tmul_zero, map_zero]
  | add y z hy hz => rw [TensorProduct.tmul_add, map_add, hy, hz]
  | tmul x x' => exact congrArg₂ (· ⊗ₜ[K] ·) (one_actLeft_apply f x) (one_actLeft_apply g x')

/-- `1` acts as the identity on the right of `M ⊗_K M'`. -/
theorem tensorActRight_one (y : f.hom.X ⊗[K] g.hom.X) :
    tensorActRight f g (y ⊗ₜ[K] (1 : B ⊗[K] B')) = y := by
  induction y using TensorProduct.induction_on with
  | zero => rw [TensorProduct.zero_tmul, map_zero]
  | add y z hy hz => rw [TensorProduct.add_tmul, map_add, hy, hz]
  | tmul x x' => exact congrArg₂ (· ⊗ₜ[K] ·) (actRight_one_apply f x) (actRight_one_apply g x')

/-- The left action on `M ⊗_K M'` is associative. -/
theorem tensorActLeft_mul (p q : A ⊗[K] A') (y : f.hom.X ⊗[K] g.hom.X) :
    tensorActLeft f g ((p * q) ⊗ₜ[K] y) =
      tensorActLeft f g (p ⊗ₜ[K] tensorActLeft f g (q ⊗ₜ[K] y)) := by
  induction p using TensorProduct.induction_on with
  | zero => simp only [zero_mul, TensorProduct.zero_tmul, map_zero]
  | add p p' hp hp' => simp only [add_mul, TensorProduct.add_tmul, map_add, hp, hp']
  | tmul a a' =>
    induction q using TensorProduct.induction_on with
    | zero => simp only [mul_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero]
    | add q q' hq hq' =>
      simp only [mul_add, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hq, hq']
    | tmul c c' =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]
      | tmul x x' =>
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        exact congrArg₂ (· ⊗ₜ[K] ·) (left_assoc_apply f a c x) (left_assoc_apply g a' c' x')

/-- The right action on `M ⊗_K M'` is associative. -/
theorem tensorActRight_mul (y : f.hom.X ⊗[K] g.hom.X) (p q : B ⊗[K] B') :
    tensorActRight f g (y ⊗ₜ[K] (p * q)) =
      tensorActRight f g (tensorActRight f g (y ⊗ₜ[K] p) ⊗ₜ[K] q) := by
  induction p using TensorProduct.induction_on with
  | zero => simp only [zero_mul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero]
  | add p p' hp hp' =>
    simp only [add_mul, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hp, hp']
  | tmul b b' =>
    induction q using TensorProduct.induction_on with
    | zero => simp only [mul_zero, TensorProduct.tmul_zero, map_zero]
    | add q q' hq hq' => simp only [mul_add, TensorProduct.tmul_add, map_add, hq, hq']
    | tmul c c' =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.zero_tmul, map_zero]
      | add y z hy hz => simp only [TensorProduct.add_tmul, map_add, hy, hz]
      | tmul x x' =>
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        exact congrArg₂ (· ⊗ₜ[K] ·) (right_assoc_apply f x b c) (right_assoc_apply g x' b' c')

/-- The two actions on `M ⊗_K M'` commute. -/
theorem tensorActLeft_actRight (p : A ⊗[K] A') (y : f.hom.X ⊗[K] g.hom.X) (q : B ⊗[K] B') :
    tensorActRight f g (tensorActLeft f g (p ⊗ₜ[K] y) ⊗ₜ[K] q) =
      tensorActLeft f g (p ⊗ₜ[K] tensorActRight f g (y ⊗ₜ[K] q)) := by
  induction p using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, map_zero]
  | add p p' hp hp' => simp only [TensorProduct.add_tmul, map_add, hp, hp']
  | tmul a a' =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero]
    | add y z hy hz =>
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hy, hz]
    | tmul x x' =>
      induction q using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add q q' hq hq' => simp only [TensorProduct.tmul_add, map_add, hq, hq']
      | tmul b b' =>
        exact congrArg₂ (· ⊗ₜ[K] ·) (middle_assoc_apply f a x b) (middle_assoc_apply g a' x' b')

/-- The unit of `A ⊗_K A'` acts by the scalar. -/
theorem tensorActLeft_algebraMap (r : K) (y : f.hom.X ⊗[K] g.hom.X) :
    tensorActLeft f g (algebraMap K (A ⊗[K] A') r ⊗ₜ[K] y) = r • y := by
  rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul', map_smul, one_tensorActLeft]

/-- The unit of `B ⊗_K B'` acts by the scalar. -/
theorem tensorActRight_algebraMap (r : K) (y : f.hom.X ⊗[K] g.hom.X) :
    tensorActRight f g (y ⊗ₜ[K] algebraMap K (B ⊗[K] B') r) = r • y := by
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, map_smul, tensorActRight_one]

end Laws

/-- The monoidal product of `ALG_K` on 1-morphisms: for an `(A, B)`-bimodule `M` and an
`(A', B')`-bimodule `M'`, the `(A ⊗_K A', B ⊗_K B')`-bimodule `M ⊗_K M'` with
`(a ⊗ a') (x ⊗ x') (b ⊗ b') = a x b ⊗ a' x' b'`.

See more: bdsv-modular-categories-bordism p.57 -/
noncomputable def tensorHom (f : of A ⟶ of B) (g : of A' ⟶ of B') :
    of (tensorObj A A') ⟶ of (tensorObj B B') :=
  Bicategory.InducedBicategory.mkHom
    { X := ModuleCat.of K (f.hom.X ⊗[K] g.hom.X)
      actLeft := ModuleCat.ofHom (tensorActLeft f g)
      one_actLeft := ModuleCat.hom_ext (TensorProduct.ext' fun r y =>
        tensorActLeft_algebraMap f g r y)
      left_assoc := ModuleCat.hom_ext (TensorProduct.ext_threefold fun p q y =>
        tensorActLeft_mul f g p q y)
      actRight := ModuleCat.ofHom (tensorActRight f g)
      actRight_one := ModuleCat.hom_ext (TensorProduct.ext' fun y r =>
        tensorActRight_algebraMap f g r y)
      right_assoc := ModuleCat.hom_ext (TensorProduct.ext (LinearMap.ext fun y =>
        TensorProduct.ext' fun p q => tensorActRight_mul f g y p q))
      middle_assoc := ModuleCat.hom_ext (TensorProduct.ext_threefold fun p y q =>
        tensorActLeft_actRight f g p y q) }

/-- The map `φ ⊗ φ'` commutes with the left actions. -/
theorem map_tensorActLeft {f f' : of A ⟶ of B} {g g' : of A' ⟶ of B'} (η : f ⟶ f')
    (θ : g ⟶ g') (p : A ⊗[K] A') (y : f.hom.X ⊗[K] g.hom.X) :
    TensorProduct.map η.hom.hom.hom θ.hom.hom.hom (tensorActLeft f g (p ⊗ₜ[K] y)) =
      tensorActLeft f' g' (p ⊗ₜ[K] TensorProduct.map η.hom.hom.hom θ.hom.hom.hom y) := by
  induction p using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, map_zero]
  | add p q hp hq => simp only [TensorProduct.add_tmul, map_add, hp, hq]
  | tmul a a' =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]
    | tmul x x' =>
      exact congrArg₂ (· ⊗ₜ[K] ·)
        (congrArg (fun φ => φ.hom (a ⊗ₜ[K] x)) η.hom.left_act_hom)
        (congrArg (fun φ => φ.hom (a' ⊗ₜ[K] x')) θ.hom.left_act_hom)

/-- The map `φ ⊗ φ'` commutes with the right actions. -/
theorem map_tensorActRight {f f' : of A ⟶ of B} {g g' : of A' ⟶ of B'} (η : f ⟶ f')
    (θ : g ⟶ g') (y : f.hom.X ⊗[K] g.hom.X) (p : B ⊗[K] B') :
    TensorProduct.map η.hom.hom.hom θ.hom.hom.hom (tensorActRight f g (y ⊗ₜ[K] p)) =
      tensorActRight f' g' (TensorProduct.map η.hom.hom.hom θ.hom.hom.hom y ⊗ₜ[K] p) := by
  induction p using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero, map_zero]
  | add p q hp hq => simp only [TensorProduct.tmul_add, map_add, hp, hq]
  | tmul b b' =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add y z hy hz => simp only [TensorProduct.add_tmul, map_add, hy, hz]
    | tmul x x' =>
      exact congrArg₂ (· ⊗ₜ[K] ·)
        (congrArg (fun φ => φ.hom (x ⊗ₜ[K] b)) η.hom.right_act_hom)
        (congrArg (fun φ => φ.hom (x' ⊗ₜ[K] b')) θ.hom.right_act_hom)

/-- The monoidal product of `ALG_K` on 2-morphisms: the bimodule map `φ ⊗ φ'` of two bimodule
maps `φ` and `φ'`.

See more: bdsv-modular-categories-bordism p.57 -/
noncomputable def tensorHom₂ {f f' : of A ⟶ of B} {g g' : of A' ⟶ of B'}
    (η : f ⟶ f') (θ : g ⟶ g') : tensorHom f g ⟶ tensorHom f' g' :=
  ⟨{ hom := ModuleCat.ofHom (TensorProduct.map η.hom.hom.hom θ.hom.hom.hom)
     left_act_hom := ModuleCat.hom_ext (TensorProduct.ext' fun p y => map_tensorActLeft η θ p y)
     right_act_hom := ModuleCat.hom_ext (TensorProduct.ext' fun y p =>
       map_tensorActRight η θ y p) }⟩

end MonoidalProduct

end MoritaAlg

/-- The bimodule associated to a monoidal functor `F : C ⥤ C`: the regular bimodule `C` with the
left action twisted by `F`, `c ⊙ₗ m = F c ⊗ m`, and the right action `m ⊙ᵣ c = m ⊗ c`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, p. 6, unnumbered, prose.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, p. 46, prose.
Catalogue: qt-con-the-bimodule-associated-to-a-functor. -/
def Functor.TwistedBimodule {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    (_F : C ⥤ C) : Type u₁ := C

namespace Functor.TwistedBimodule

attribute [local instance] endofunctorMonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] (F : C ⥤ C)

/-- The underlying category of the twisted bimodule is `C`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, p. 6, unnumbered, prose.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, p. 46, prose.
Catalogue: qt-con-the-bimodule-associated-to-a-functor. -/
instance category : Category.{v₁} F.TwistedBimodule := inferInstanceAs (Category C)

/-- The twisted left action `c ⊙ₗ m = F c ⊗ m`, through the monoidal functor `F`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, p. 6, unnumbered, prose.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, p. 46, prose.
Catalogue: qt-con-the-bimodule-associated-to-a-functor. -/
instance leftAction [F.Monoidal] : MonoidalLeftAction C F.TwistedBimodule :=
  haveI : (MonoidalLeftAction.curriedActionMop C C).Monoidal :=
    MonoidalLeftAction.curriedActionMopMonoidal C C
  (MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop (D := C)
    (F ⋙ MonoidalLeftAction.curriedActionMop C C) : MonoidalLeftAction C C)

/-- The untwisted right action `m ⊙ᵣ c = m ⊗ c`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, p. 6, unnumbered, prose.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, p. 46, prose.
Catalogue: qt-con-the-bimodule-associated-to-a-functor. -/
instance rightAction : MonoidalRightAction C F.TwistedBimodule :=
  inferInstanceAs (MonoidalRightAction C C)

open MonoidalLeftAction MonoidalRightAction in
/-- The middle associator `(c ⊙ₗ m) ⊙ᵣ c' ≅ c ⊙ₗ (m ⊙ᵣ c')` of the twisted
bimodule, the associator `(F c ⊗ m) ⊗ c' ≅ F c ⊗ (m ⊗ c')` of `C`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, p. 6, unnumbered, prose.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, p. 46, prose.
Catalogue: qt-con-the-bimodule-associated-to-a-functor. -/
def middleAssoc [F.Monoidal] (c : C) (m : F.TwistedBimodule) (c' : C) :
    (c ⊙ₗ m) ⊙ᵣ c' ≅ c ⊙ₗ (m ⊙ᵣ c') :=
  let m₀ : C := m
  (α_ (F.obj c) m₀ c' : (F.obj c ⊗ m₀) ⊗ c' ≅ F.obj c ⊗ (m₀ ⊗ c'))

end Functor.TwistedBimodule

end CategoryTheory
