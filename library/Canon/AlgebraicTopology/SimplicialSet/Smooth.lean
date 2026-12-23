import Canon.Geometry.Manifold.StructuredManifold.Site
import Mathlib.AlgebraicTopology.CechNerve
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.CategoryTheory.Enriched.FunctorCategory
import Mathlib.CategoryTheory.Limits.Presheaf
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.Monoidal.ExternalProduct.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.Order.Category.PartOrd

open CategoryTheory Limits MonoidalCategory Opposite Simplicial
open scoped Manifold ContDiff MonoidalCategory.ExternalProduct

noncomputable section

universe u v w

/-- Weak equivalences of simplicial sets: `f : X ⟶ Y` is one when, for every Kan complex `Z`,
precomposition with `f` is a bijection `[Y, Z] → [X, Z]` of simplicial homotopy classes.
See more: Grady–Pavlov, Extended field theories are local, Notation 2.1.9.
Catalogue: qt-not-presheaf-notation-psh-c-v-psh-c-psh-c-and-day-convolution. -/
def SSet.weakEquivalences : MorphismProperty SSet.{u} := fun X Y f =>
  ∀ Z : SSet.{u}, SSet.KanComplex Z →
    (∀ g : X ⟶ Z, ∃ h : Y ⟶ Z, Nonempty (SSet.Homotopy (f ≫ h) g)) ∧
      ∀ h h' : Y ⟶ Z, Nonempty (SSet.Homotopy (f ≫ h) (f ≫ h')) → Nonempty (SSet.Homotopy h h')

/-- `C∞C = PSh(Cart, C)`: smooth `C`-objects.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.5.1.
Catalogue: qt-def-smooth-c-objects-smooth-sets-posets-and-simplicial-sets. -/
abbrev SmoothObject (D : Type u) [Category.{v} D] := CartesianSpaceᵒᵖ ⥤ D

/-- `C∞Set`: smooth sets.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.5.1.
Catalogue: qt-def-smooth-c-objects-smooth-sets-posets-and-simplicial-sets. -/
abbrev SmoothSet := SmoothObject (Type u)

/-- `C∞PoSet`: smooth posets.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.5.1.
Catalogue: qt-def-smooth-c-objects-smooth-sets-posets-and-simplicial-sets. -/
abbrev SmoothPoset := SmoothObject PartOrd.{u}

/-- `C∞sSet`: smooth simplicial sets.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.5.1.
Catalogue: qt-def-smooth-c-objects-smooth-sets-posets-and-simplicial-sets. -/
abbrev SmoothSSet := SmoothObject SSet.{u}

/-- The extended `l`-simplex `∆̄^l = {t ∈ ℝ^{l+1} | ∑ tᵢ = 1}`, coordinates of any sign.
Convention: the underlying space of Definition 2.5.2's manifold, the hyperplane with its subspace topology; its canonical smooth structure is the ChartedSpace and IsManifold instances on this type, given by the one global affine chart ExtendedSimplex.chart.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.5.2.
Catalogue: qt-def-extended-l-simplex-smooth-manifold-model. -/
abbrev ExtendedSimplex (l : ℕ) := {t : Fin (l + 1) → ℝ // ∑ i, t i = 1}

/-- The affine chart `t ↦ (t₁, …, t_l)` of `∆̄^l`, inverse `s ↦ (1 - ∑ sᵢ, s)`.
Global chart: the vertex `e₀` goes to the origin and `e_(i+1)` to the `i`-th basis vector.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.5.2.
Catalogue: qt-def-extended-l-simplex-smooth-manifold-model. -/
def ExtendedSimplex.chart (l : ℕ) : ExtendedSimplex l ≃ₜ EuclideanSpace ℝ (Fin l) :=
  Homeomorph.trans
    { toFun := fun t i => t.1 i.succ
      invFun := fun s => ⟨Fin.cons (α := fun _ => ℝ) (1 - ∑ i, s i) s, by
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, sub_add_cancel]⟩
      left_inv := fun t => by
        ext i; refine Fin.cases ?_ (fun j => by simp only [Fin.cons_succ]) i
        have h := t.2; rw [Fin.sum_univ_succ] at h; simp only [Fin.cons_zero]; linarith
      right_inv := fun s => rfl
      continuous_toFun := continuous_pi fun i => (continuous_apply _).comp continuous_subtype_val
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun i => Fin.cases
        (by simp only [Fin.cons_zero]; fun_prop)
        (fun j => by simp only [Fin.cons_succ]; fun_prop) i) _ }
    (EuclideanSpace.equiv (Fin l) ℝ).toHomeomorph.symm

/-- `∆̄^l` is charted on `ℝ^l` by its affine chart.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.5.2.
Catalogue: qt-def-extended-l-simplex-smooth-manifold-model. -/
instance (l : ℕ) : ChartedSpace (EuclideanSpace ℝ (Fin l)) (ExtendedSimplex l) :=
  (ExtendedSimplex.chart l).toOpenPartialHomeomorph.singletonChartedSpace
    (by simp only [Homeomorph.toOpenPartialHomeomorph_source])

/-- `∆̄^l` is a smooth manifold (its canonical structure as an affine hyperplane).
See more: Grady–Pavlov, Extended field theories are local, Definition 2.5.2.
Catalogue: qt-def-extended-l-simplex-smooth-manifold-model. -/
instance (l : ℕ) : IsManifold (𝓡 l) ∞ (ExtendedSimplex l) :=
  (ExtendedSimplex.chart l).toOpenPartialHomeomorph.isManifold_singleton
    (by simp only [Homeomorph.toOpenPartialHomeomorph_source])

/-- `∆̄^l` as an object of `Cart`: all of `ℝ^l`, identified with `∆̄^l` by its affine chart.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.5.2, Proposition 2.5.3.
Catalogue: qt-def-smooth-presheaf-category-on-c-with-injective-model-structure. -/
abbrev ExtendedSimplex.cartesianSpace (l : ℕ) : CartesianSpace where
  dim := l
  carrier := ⊤
  diffeomorphic := ⟨
    { toFun := Subtype.val
      invFun := fun x => ⟨x, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := contMDiff_subtype_val
      contMDiff_invFun := fun x =>
        (ContMDiffAt.subtypeVal_comp_iff (I := 𝓡 l) (I' := 𝓡 l) ⊤ _ x).1 contMDiffAt_id }⟩

/-- The affine map `∆̄^m → ∆̄^n`, `(f_* t)_j = ∑_{f i = j} tᵢ`, induced by `f : [m] → [n]`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.5.2, Proposition 2.5.3.
Catalogue: qt-def-smooth-presheaf-category-on-c-with-injective-model-structure. -/
def ExtendedSimplex.map {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (t : ExtendedSimplex m) :
    ExtendedSimplex n :=
  ⟨FunOnFinite.linearMap ℝ ℝ f t.1, by
    classical
    simp only [FunOnFinite.linearMap_apply_apply, ← t.2]
    exact Finset.sum_fiberwise Finset.univ f t.1⟩

/-- The affine map `∆̄^m → ∆̄^n` of `f : [m] → [n]` as a smooth map of `Cart`, in affine charts.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.5.2, Proposition 2.5.3.
Catalogue: qt-def-smooth-presheaf-category-on-c-with-injective-model-structure. -/
def ExtendedSimplex.cartesianMap {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    ExtendedSimplex.cartesianSpace m ⟶ ExtendedSimplex.cartesianSpace n :=
  ⟨fun x => ⟨ExtendedSimplex.chart n (ExtendedSimplex.map f ((ExtendedSimplex.chart m).symm x.1)),
      trivial⟩, by
    have hcons : ∀ c : ℝ, ContDiff ℝ ∞
        (fun s : Fin m → ℝ => (Fin.cons (c - ∑ i, s i) s : Fin (m + 1) → ℝ)) :=
      fun c => contDiff_pi.2 fun i => Fin.cases (by simp only [Fin.cons_zero]; fun_prop)
        (fun j => by simp only [Fin.cons_succ]; exact contDiff_apply ℝ ℝ j) i
    have hlin : ContDiff ℝ ∞ (FunOnFinite.linearMap ℝ ℝ f) :=
      (LinearMap.toContinuousLinearMap (FunOnFinite.linearMap ℝ ℝ f)).contDiff
    have htail : ContDiff ℝ ∞ (fun t : Fin (n + 1) → ℝ => fun j : Fin n => t j.succ) :=
      contDiff_pi.2 fun j => contDiff_apply ℝ ℝ j.succ
    have h : ContDiff ℝ ∞ fun s =>
        ExtendedSimplex.chart n (ExtendedSimplex.map f ((ExtendedSimplex.chart m).symm s)) :=
      (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp
        (htail.comp (hlin.comp ((hcons _).comp (EuclideanSpace.equiv (Fin m) ℝ).contDiff)))
    have hmk : ContMDiff (𝓡 n) (𝓡 n) ∞ (fun x => ⟨x, trivial⟩ :
        EuclideanSpace ℝ (Fin n) → (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))) :=
      fun x => (ContMDiffAt.subtypeVal_comp_iff (I := 𝓡 n) (I' := 𝓡 n) ⊤ _ x).1 contMDiffAt_id
    exact hmk.comp (h.contMDiff.comp contMDiff_subtype_val)⟩

/-- The cosimplicial object `∆̄^• : Δ ⥤ Cart` of extended simplices and affine maps.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.5.2, Proposition 2.5.3.
Catalogue: qt-def-smooth-presheaf-category-on-c-with-injective-model-structure. -/
def ExtendedSimplex.cosimplicial : SimplexCategory ⥤ CartesianSpace where
  obj l := ExtendedSimplex.cartesianSpace l.len
  map θ := ExtendedSimplex.cartesianMap θ.toOrderHom
  map_id l := ContMDiffMap.ext fun x => Subtype.ext <| by
    change ExtendedSimplex.chart _ (ExtendedSimplex.map (⇑(𝟙 l : l ⟶ l).toOrderHom) _) = x.1
    rw [SimplexCategory.id_toOrderHom]
    refine (congrArg _ (Subtype.ext ?_)).trans (Homeomorph.apply_symm_apply _ _)
    ext i
    simp only [ExtendedSimplex.map, FunOnFinite.linearMap_apply_apply, OrderHom.id_coe, id_eq,
      Finset.filter_eq', Finset.mem_univ, if_true, Finset.sum_singleton]
  map_comp θ φ := ContMDiffMap.ext fun x => Subtype.ext <| by
    change ExtendedSimplex.chart _ (ExtendedSimplex.map (⇑(θ ≫ φ).toOrderHom) _) =
      ExtendedSimplex.chart _ (ExtendedSimplex.map (⇑φ.toOrderHom) ((ExtendedSimplex.chart _).symm
        (ExtendedSimplex.chart _ (ExtendedSimplex.map (⇑θ.toOrderHom) _))))
    rw [Homeomorph.symm_apply_apply, SimplexCategory.comp_toOrderHom]
    refine congrArg _ (Subtype.ext ?_)
    simp only [ExtendedSimplex.map, FunOnFinite.linearMap_comp, OrderHom.comp_coe,
      LinearMap.comp_apply]

/-- The smooth singular complex `C∞sSet ⥤ sSet`, `F ↦ (l ↦ F(∆̄^l)_l)`: the diagonal of
`F ∘ (∆̄^•)ᵒᵖ`.
See more: Grady–Pavlov, Extended field theories are local, p. 14, Proposition 2.5.3.
Catalogue: qt-def-smooth-presheaf-category-on-c-with-injective-model-structure. -/
def SmoothSSet.singular : SmoothSSet.{u} ⥤ SSet.{u} :=
  (Functor.whiskeringLeft _ _ _).obj ExtendedSimplex.cosimplicial.op ⋙ Functor.uncurry ⋙
    (Functor.whiskeringLeft _ _ _).obj (Functor.diag SimplexCategoryᵒᵖ)

/-- Weak equivalences of `C∞sSet` (Proposition 2.5.3): maps whose image under the smooth singular
complex is a weak equivalence of simplicial sets (transferred along `SmoothSSet.singular`).
See more: Grady–Pavlov, Extended field theories are local, p. 14, Proposition 2.5.3.
Catalogue: qt-def-smooth-presheaf-category-on-c-with-injective-model-structure. -/
def SmoothSSet.weakEquivalences : MorphismProperty SmoothSSet.{u} :=
  SSet.weakEquivalences.inverseImage SmoothSSet.singular

/-- The realisation `|K| : C∞Set` of a simplicial set: the left Kan extension of
`[l] ↦ Y(∆̄^l)` along the Yoneda embedding of `Δ`.
See more: Grady–Pavlov, Extended field theories are local, p. 14, Proposition 2.5.3.
Catalogue: qt-def-smooth-presheaf-category-on-c-with-injective-model-structure. -/
def SmoothSet.realization : SSet.{u} ⥤ SmoothSet.{u} :=
  (uliftYoneda.{u} (C := SimplexCategory)).leftKanExtension
    (ExtendedSimplex.cosimplicial ⋙ uliftYoneda.{u})

/-- The inclusion `∂∆̄^n = |∂∆^n| → ∆̄^n` of smooth sets (`|∆^n| ≅ Y(∆̄^n)`).
See more: Grady–Pavlov, Extended field theories are local, p. 14, Proposition 2.5.3.
Catalogue: qt-def-smooth-presheaf-category-on-c-with-injective-model-structure. -/
def ExtendedSimplex.boundaryInclusion (n : ℕ) :
    SmoothSet.realization.obj ∂Δ[n] ⟶ uliftYoneda.{u}.obj (ExtendedSimplex.cartesianSpace n) :=
  SmoothSet.realization.map ∂Δ[n].ι ≫
    (Presheaf.isExtensionAlongULiftYoneda.{u}
      (ExtendedSimplex.cosimplicial ⋙ uliftYoneda.{u})).hom.app ⦋n⦌

/-- The external product `A ⊠̄ B : C∞sSet` of `A : sSet` and `B : C∞Set`, `(U, m) ↦ A_m × B(U)`.
See more: Grady–Pavlov, Extended field theories are local, p. 14, Proposition 2.5.3.
Catalogue: qt-def-smooth-presheaf-category-on-c-with-injective-model-structure. -/
def SmoothSSet.boxProduct : SSet.{u} ⥤ SmoothSet.{u} ⥤ SmoothSSet.{u} :=
  (externalProductBifunctorCurried CartesianSpaceᵒᵖ SimplexCategoryᵒᵖ (Type u)).flip

/-- Generating cofibrations of `C∞sSet`: the pushout-products
`(∂∆^m → ∆^m) ⊠̄ (∂∆̄^n → ∆̄^n)`, for `m, n ≥ 0`.
See more: Grady–Pavlov, Extended field theories are local, p. 14, Proposition 2.5.3.
Catalogue: qt-def-smooth-presheaf-category-on-c-with-injective-model-structure. -/
def SmoothSSet.generatingCofibrations : MorphismProperty SmoothSSet.{u} :=
  MorphismProperty.ofHoms fun k : ℕ × ℕ =>
    (Functor.PushoutObjObj.ofHasPushout SmoothSSet.boxProduct.{u} ∂Δ[k.1].ι
      (ExtendedSimplex.boundaryInclusion.{u} k.2)).ι

/-- Cofibrations of `C∞sSet` (Proposition 2.5.3): the maps generated by
`SmoothSSet.generatingCofibrations`, i.e. with the left lifting property against every map
having the right lifting property against them.
See more: Grady–Pavlov, Extended field theories are local, p. 14, Proposition 2.5.3.
Catalogue: qt-def-smooth-presheaf-category-on-c-with-injective-model-structure. -/
def SmoothSSet.cofibrations : MorphismProperty SmoothSSet.{u} :=
  SmoothSSet.generatingCofibrations.rlp.llp

/-- Fibrations of `C∞sSet` (Proposition 2.5.3): lifting against trivial cofibrations.
See more: Grady–Pavlov, Extended field theories are local, p. 14, Proposition 2.5.3.
Catalogue: qt-def-smooth-presheaf-category-on-c-with-injective-model-structure. -/
def SmoothSSet.fibrations : MorphismProperty SmoothSSet.{u} :=
  (SmoothSSet.cofibrations ⊓ SmoothSSet.weakEquivalences).rlp

/-- `C∞PSh∆(C) = PSh(C, C∞sSet)`, for a small category `C`.
This declaration is the bare category only. The injective model structure of the source is
carried by the classes `SmoothSimplicialPresheaf.weakEquivalences`,
`SmoothSimplicialPresheaf.cofibrations` and `SmoothSimplicialPresheaf.fibrations`.
Not claimed: no `ModelCategory` instance is attached here (that these classes form a model
structure is not proved), and for monoidal `C` no Day convolution monoidal structure is attached. A user who needs the model structure to
exist should tie the universe `w` of the values to the universe `u` of `C` (`w = u`).
See more: Grady–Pavlov, Extended field theories are local, p. 14, within Proposition 2.5.3.
Catalogue: qt-def-smooth-presheaf-category-on-c-with-injective-model-structure. -/
abbrev SmoothSimplicialPresheaf (C : Type u) [SmallCategory C] := Cᵒᵖ ⥤ SmoothSSet.{w}

/-- Injective weak equivalences of `C∞PSh∆(C)`: at every `c ∈ C`, a weak equivalence of the
Proposition 2.5.3 model structure on `C∞sSet` (nothing is asked objectwise in `Cart`).
See more: Grady–Pavlov, Extended field theories are local, p. 14, within Proposition 2.5.3.
Catalogue: qt-def-smooth-presheaf-category-on-c-with-injective-model-structure. -/
def SmoothSimplicialPresheaf.weakEquivalences (C : Type u) [SmallCategory C] :
    MorphismProperty (Cᵒᵖ ⥤ SmoothSSet.{w}) :=
  SmoothSSet.weakEquivalences.functorCategory Cᵒᵖ

/-- Injective cofibrations of `C∞PSh∆(C)`: at every `c ∈ C`, a cofibration of the
Proposition 2.5.3 model structure on `C∞sSet`.
See more: Grady–Pavlov, Extended field theories are local, p. 14, within Proposition 2.5.3.
Catalogue: qt-def-smooth-presheaf-category-on-c-with-injective-model-structure. -/
def SmoothSimplicialPresheaf.cofibrations (C : Type u) [SmallCategory C] :
    MorphismProperty (Cᵒᵖ ⥤ SmoothSSet.{w}) :=
  SmoothSSet.cofibrations.functorCategory Cᵒᵖ

/-- Injective fibrations of `C∞PSh∆(C)`: lifting against trivial cofibrations.
See more: Grady–Pavlov, Extended field theories are local, p. 14, within Proposition 2.5.3.
Catalogue: qt-def-smooth-presheaf-category-on-c-with-injective-model-structure. -/
def SmoothSimplicialPresheaf.fibrations (C : Type u) [SmallCategory C] :
    MorphismProperty (Cᵒᵖ ⥤ SmoothSSet.{w}) :=
  (SmoothSimplicialPresheaf.cofibrations C ⊓ SmoothSimplicialPresheaf.weakEquivalences C).rlp

namespace CategoryTheory

/-- The external product `F ⊠ G : PSh(C × D, V)`, `(c, d) ↦ F c ⊗ G d`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.1.10.
Catalogue: qt-def-external-product-of-presheaves. -/
def Presheaf.externalProduct {C : Type u} [Category.{v} C] {D : Type*} [Category* D]
    {V : Type*} [Category* V] [MonoidalCategory V] (F : Cᵒᵖ ⥤ V) (G : Dᵒᵖ ⥤ V) :
    (C × D)ᵒᵖ ⥤ V :=
  (prodOpEquiv (C := C) (D := D)).functor ⋙ F ⊠ G

/-- `U_α = U_{α 0} ×_V ⋯ ×_V U_{α n}` for a family `U_a → V` and a multi-index `α : [n] → A`.
See more: Grady–Pavlov, Extended field theories are local, Notation 6.0.3.
Catalogue: qt-not-multi-index-restriction-notation-p-w-u-for-a-covering-family. -/
abbrev coverIntersection {C : Type u} [Category.{v} C] {A : Type w} {U : A → C} {V : C}
    (f : ∀ a, U a ⟶ V) {n : ℕ} (α : Fin (n + 1) → A)
    [HasWidePullback V (fun i => U (α i)) fun i => f (α i)] : C :=
  widePullback V (fun i => U (α i)) fun i => f (α i)

namespace Presheaf

variable {C : Type u} [Category.{v} C] {I : Type v} {U : I → C} {V : C}

/-- The map `∐ᵢ Y(Uᵢ) → Y(V)` of presheaves induced by a family `fᵢ : Uᵢ ⟶ V`: on the summand
of `i` it is composition with `fᵢ`. It is degree zero of the Čech nerve `c_U` with its canonical
map to `Y_V`, and the arrow whose Čech nerve is taken in `cechNerve`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(iv).
Catalogue: qt-con-ech-nerve. -/
def cechNerveArrow (f : ∀ i, U i ⟶ V) : Arrow (Cᵒᵖ ⥤ Type v) :=
  Arrow.mk (Sigma.desc fun i => yoneda.map (f i))

/-- The Čech nerve `c_U`: the Čech nerve of the arrow `∐ᵢ Y(Uᵢ) → Y(V)`, flipped into a
simplicial presheaf. In degree `m` it is `∐_{α : [m] → I}` of the `α`-summand: the isomorphism with
the coproduct of the presheaf fibre products `Y(U_{α 0}) ×_{Y V} ⋯ ×_{Y V} Y(U_{α m})` is
`Presheaf.cechNerveIsoFibreProductForm` (degree by degree `Presheaf.isIso_cechNerveComparison`);
where the fibre products exist in `C`, each summand is `Y(U_{α 0} ×_V ⋯ ×_V U_{α m})`
(`Presheaf.isIso_yonedaCoverIntersectionHom`). The `α`-summand is empty over `X` exactly when no
maps `X ⟶ U (α k)` agree over `V` (`Presheaf.cechSummand_isEmpty_iff`), and it is initial when no
object maps compatibly to all the `U (α k)` (`Presheaf.cechSummandIsInitial`). All five stand in
`Smooth/Widening/Agreement.lean`.
Convention: every tuple `α` is kept. A tuple to whose members no object maps compatibly
contributes the empty presheaf, and the restriction of the source to the tuples with a nonempty
intersection is read in this sense. Where an object of `C` represents the intersection, its
summand is kept, also if that object is initial.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(iv).
Catalogue: qt-con-ech-nerve. -/
def cechNerve (f : ∀ i, U i ⟶ V) : Cᵒᵖ ⥤ SSet.{v} := (cechNerveArrow f).cechNerve.flip

/-- The canonical map `i_{U,V} : c_U → Y_V` to the discrete simplicial presheaf on `Y_V`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(iv).
Catalogue: qt-con-ech-nerve. -/
def cechNerveAugmentation (f : ∀ i, U i ⟶ V) :
    cechNerve f ⟶ ((Functor.const SimplexCategoryᵒᵖ).obj (yoneda.obj V)).flip :=
  (flipFunctor _ _ _).map (cechNerveArrow f).augmentedCechNerve.hom

end Presheaf

namespace SimplicialPresheaf

/-- Weak equivalences of the injective model structure on `J ⥤ sSet`: objectwise.
See more: Grady–Pavlov, Extended field theories are local, Notation 2.1.9.
Catalogue: qt-not-presheaf-notation-psh-c-v-psh-c-psh-c-and-day-convolution. -/
def injectiveWeakEquivalences (J : Type u) [Category.{v} J] : MorphismProperty (J ⥤ SSet.{w}) :=
  SSet.weakEquivalences.functorCategory J

/-- Cofibrations of the injective model structure on `J ⥤ sSet`: objectwise monomorphisms.
See more: Grady–Pavlov, Extended field theories are local, Notation 2.1.9.
Catalogue: qt-not-presheaf-notation-psh-c-v-psh-c-psh-c-and-day-convolution. -/
def injectiveCofibrations (J : Type u) [Category.{v} J] : MorphismProperty (J ⥤ SSet.{w}) :=
  (MorphismProperty.monomorphisms SSet.{w}).functorCategory J

/-- Fibrations of the injective model structure: lifting against trivial cofibrations.
See more: Grady–Pavlov, Extended field theories are local, Notation 2.1.9.
Catalogue: qt-not-presheaf-notation-psh-c-v-psh-c-psh-c-and-day-convolution. -/
def injectiveFibrations (J : Type u) [Category.{v} J] : MorphismProperty (J ⥤ SSet.{w}) :=
  (injectiveCofibrations J ⊓ injectiveWeakEquivalences J).rlp

variable {J : Type u} [SmallCategory J]

/-- The simplicial mapping space `Map(A, X)`: Mathlib's
`SSet`-enriched hom of `J ⥤ SSet`, the end `∫_j (A j ⟶[SSet] X j)`.
This is the strict simplicial hom: no derived replacement is taken here. The predicate
`IsInfinitySheaf` applies it to an injectively fibrant replacement `R`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(iv) (p. 10),
Definition 2.2.1 (p. 9), Notation 2.1.9 (p. 8).
Catalogue: qt-def-sheaf. -/
abbrev mappingSpace (A X : J ⥤ SSet.{u}) : SSet.{u} :=
  Enriched.FunctorCategory.enrichedHom SSet.{u} A X

/-- Precomposition on the strict (underived) simplicial hom: `Map(B, X) ⟶ Map(A, X)` with
`i : A ⟶ B`, by enriched composition.
The hom is the strict simplicial hom: no derived replacement is taken here. The predicate
`IsInfinitySheaf` applies it to an injectively fibrant replacement `R`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(iv) (p. 10),
Definition 2.2.1 (p. 9), Notation 2.1.9 (p. 8).
Catalogue: qt-def-sheaf. -/
def mappingSpacePrecomp {A B : J ⥤ SSet.{u}} (i : A ⟶ B) (X : J ⥤ SSet.{u}) :
    mappingSpace B X ⟶ mappingSpace A X :=
  CategoryStruct.comp (λ_ _).inv <| CategoryStruct.comp
    (Enriched.FunctorCategory.homEquiv SSet.{u} i ▷ mappingSpace B X)
    (Enriched.FunctorCategory.enrichedComp SSet.{u} A B X)

/-- `X` is an ∞-sheaf for `K`: for every fibrant replacement `X ⟶ R` in the injective model
structure and every covering family `S` of `V`, `Map(Y_V, R) → Map(c_S, R)` is a weak equivalence.
Definition 2.2.1's locality uses the homotopy function complex `map`; this text reads it as
`Map(-, R)` for a fibrant replacement `R`. The two agree by classical theorems: the injective
simplicial model structure of Heller and Jardine, in which fibrant replacements exist (Lurie,
Higher Topos Theory, A.2.8.2 and A.3.3.2); Hirschhorn, chapter 17, by which `Map(A, R)` is a
homotopy function complex, independent of the choice of `R`; and Čech descent (2.2.9), see
Dugger–Hollander–Isaksen, Appendix A.
Agrees with Definition 2.2.1's locality only by these theorems, unproved here; X is not asked
fibrant; K is any precoverage, families read as presieves.
c_S keeps summands that the print's ≠∅, as we read it, leaves out; see cechNerve.
Descent form: X itself is not asked fibrant, so wider than fibrant local objects (K = ⊥ admits
every X); existence of R and independence of R are unproved here.
The citations of Heller and Jardine and of Higher Topos Theory, A.2.8.2 and A.3.3.2, are this
text's own additions, not drawn from the cited pages of the source.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(iv) (p. 10),
Definition 2.2.1 (p. 9), Notation 2.1.9 (p. 8).
Catalogue: qt-def-sheaf. -/
def IsInfinitySheaf {C : Type u} [SmallCategory C] (K : Precoverage C) (X : Cᵒᵖ ⥤ SSet.{u}) :
    Prop :=
  ∀ (R : Cᵒᵖ ⥤ SSet.{u}) (j : X ⟶ R), injectiveWeakEquivalences Cᵒᵖ j →
    injectiveFibrations Cᵒᵖ (terminal.from R) → ∀ (V : C), ∀ S ∈ K.coverings V,
      SSet.weakEquivalences
        (mappingSpacePrecomp (Presheaf.cechNerveAugmentation fun i : S.uncurry => i.1.2) R)

end SimplicialPresheaf

end CategoryTheory
