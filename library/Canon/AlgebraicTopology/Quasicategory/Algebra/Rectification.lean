import Canon.AlgebraicTopology.Quasicategory.Algebra.Associative
import Canon.AlgebraicTopology.Quasicategory.Algebra.Rectification.Operators
import Canon.AlgebraicTopology.Quasicategory.Operad.Monoidal
import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic.Localization
import Canon.AlgebraicTopology.ModelCategory.Monoidal
import Canon.AlgebraicTopology.Spectrum.Diagram.MonoidAxiom
import Canon.AlgebraicTopology.Operad.Colored
import Canon.CategoryTheory.Enriched.FreeCocompletion
import Canon.Lemmas.ComplementaryLemmas.OrderedOperation
import Canon.Lemmas.ComplementaryLemmas.SimplicialOperators
/-!
# Underlying ∞-categories of monoidal model categories

Simplicial monoidal model categories, the monoidal ∞-category given by the cofibrant objects of a
monoidal model category, localized at the weak equivalences, and the simplicial category of
operators whose objects are families of cofibrant objects and families of cofibrant and fibrant
ones.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory MonoidalOpposite CartesianMonoidalCategory Simplicial
  SimplicialCategory

noncomputable section

namespace HomotopicalAlgebra

open SSet ComplementaryLemmas

section SimplicialMonoidal

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [ModelCategory C]
  [SimplicialCategory C] [MonoidalClosed C] [MonoidalClosed Cᴹᵒᵖ]

/-- A simplicial monoidal model category: a monoidal model category (cofibrant unit, closed,
`⊗` a left Quillen bifunctor) and a simplicial model category whose simplicial and closed
monoidal structures are compatible (HA 4.1.7.7).
See more: Lurie, Higher Algebra, Definition 4.1.7.8.
Catalogue: ht-def-simplicial-monoidal-model-category. -/
structure SimplicialMonoidalModelCategory where
  monoidalModel : MonoidalModelCategory C
  isCofibrant_unit : IsCofibrant (𝟙_ C)
  simplicialModel : SimplicialModelCategory C
  /-- `⊗` is simplicial and `Map(Z, X^Y) ≅ Map(Z ⊗ Y, X)`,
  `Map(Z, Y^X) ≅ Map(Y ⊗ Z, X)`. -/
  compatible : SimplicialCategory.CompatibleClosedMonoidal C

/-- A simplicial symmetric monoidal model category: the symmetry is moreover simplicially
natural.
See more: Lurie, Higher Algebra, Definition 4.1.7.8.
Catalogue: ht-def-simplicial-monoidal-model-category. -/
structure SimplicialSymmetricMonoidalModelCategory [SymmetricCategory C] extends
    SimplicialMonoidalModelCategory C where
  isSymmetric : ∃ h : SimplicialCategory.WeaklyCompatibleSymmetric C,
    h.toWeaklyCompatibleMonoidal = compatible.toWeaklyCompatibleMonoidal

end SimplicialMonoidal

section Underlying

variable (M : Type u) [Category.{v} M] [MonoidalCategory M] [ModelCategory M]

/-- The category of operators of the cofibrant objects of a monoidal model category, over the
finite pointed sets with ordered fibres. -/
abbrev CofibrantPlanarOperators : Type _ :=
  ObjectProperty.FullSubcategory fun X : PlanarOperators M => ∀ i, IsCofibrant (X.obj i)

/-- The structure map of the monoidal ∞-category `N(M^c)^⊗` of the cofibrant objects. -/
def cofibrantPlanarProj : nerve (CofibrantPlanarOperators M) ⟶ assNerve.{max u v} where
  app n := ↾fun x => ULift.up (x ⋙ ObjectProperty.ι _ ⋙ PlanarOperators.forget M)

/-- The morphisms of `N(M^c)^⊗` that lie over an identity and whose members are weak
equivalences. -/
def IsPlanarWeakEquivalence (e : (nerve (CofibrantPlanarOperators M)) _⦋1⦌) : Prop :=
  (∃ n : ℕ, (cofibrantPlanarProj M).app _ e = assEdge (𝟙 (show Assoc from n))) ∧
    ∀ j, weakEquivalences M (((ObjectProperty.ι _).map e.hom).comp j)

/-- The underlying monoidal ∞-category `N(M^c)[W⁻¹]` of a monoidal model category `M` with
cofibrant unit: the monoidal ∞-category `N(M^c)^⊗` of the cofibrant objects, localized over
`N(Assoc^⊗)` at the weak equivalences. A term is one choice of this localization.
See more: Lurie, Higher Algebra, Example 4.1.7.6.
Catalogue: ht-def-underlying-category-of-a-model-category-2. -/
structure UnderlyingMonoidalInfinityCategory [MonoidalModelCategory M] [IsCofibrant (𝟙_ M)] where
  /-- The total space `C^⊗`. -/
  total : SSet.{max u v}
  /-- The structure map `C^⊗ ⟶ N(Assoc^⊗)`. -/
  q : total ⟶ assNerve.{max u v}
  /-- The monoidal functor `N(M^c)^⊗ ⟶ C^⊗`. -/
  loc : nerve (CofibrantPlanarOperators M) ⟶ total
  loc_q : loc ≫ q = cofibrantPlanarProj M
  isIsofibration : IsIsofibration q
  isLocalization : IsLocalizationAt (IsPlanarWeakEquivalence M) loc

variable [SymmetricCategory M]

/-- The category of operators of the cofibrant objects of a symmetric monoidal model category, over
the finite pointed sets. -/
abbrev CofibrantOperators : Type _ :=
  ObjectProperty.FullSubcategory fun X : SymmetricOperators M => ∀ i, IsCofibrant (X.obj i)

/-- The structure map of the symmetric monoidal ∞-category `N(M^c)^⊗` of the cofibrant objects. -/
def cofibrantProj : nerve (CofibrantOperators M) ⟶ finPointedNerve.{max u v} where
  app n := ↾fun x => ULift.up (x ⋙ ObjectProperty.ι _ ⋙ SymmetricOperators.forget M)

/-- The weak equivalences of cofibrant objects, as edges of the underlying ∞-category of
`N(M^c)^⊗`. -/
def IsCofibrantWeakEquivalence (e : (underlyingCategory (cofibrantProj M)) _⦋1⦌) : Prop :=
  ∀ j, weakEquivalences M (((ObjectProperty.ι _).map ((underlyingι _).app _ e).hom).comp j)

/-- The underlying symmetric monoidal ∞-category `N(M^c)[W⁻¹]` of a symmetric monoidal model
category `M` with cofibrant unit: the symmetric monoidal ∞-category `N(M^c)^⊗` of the cofibrant
objects, localized over `N(Fin∗)` at the weak equivalences. A term is one choice of this
localization.
See more: Lurie, Higher Algebra, Example 4.1.7.6.
Catalogue: ht-def-underlying-category-of-a-model-category-2. -/
abbrev UnderlyingSymmetricMonoidalInfinityCategory [MonoidalModelCategory M]
    [IsCofibrant (𝟙_ M)] : Type _ :=
  SymmetricMonoidalLocalization (cofibrantProj M) (IsCofibrantWeakEquivalence M)

end Underlying

variable (A : Type u) [Category.{v} A] [MonoidalCategory A] [ModelCategory A]
  [SimplicialCategory A]

/-- An object `(i, A₁, …, Aₙ)` of `M^⊗`: cofibrant `A_j`, fibrant as well when `i = 1`.
See more: Lurie, Higher Algebra, Construction 4.1.7.12.
Catalogue: ht-con-the-simplicial-category-m-interpolating-cofibrant-and-fibran. -/
structure InterpolatingObj where
  /-- The kind of the family: `0` for cofibrant objects, `1` for cofibrant and fibrant ones. -/
  i : Fin 2
  /-- The number of objects. -/
  n : ℕ
  /-- The objects `A₁, …, Aₙ`. -/
  obj : Fin n → A
  isCofibrant (j : Fin n) : IsCofibrant (obj j)
  isFibrant : i = 1 → ∀ j, IsFibrant (obj j)

variable {A}

/-- The factor `Map(⊗_{α(j)=j'} A_j, A'_{j'})` of `Map_{M^⊗}(A⃗, A⃗')`: simplicial if
`i' = 1`, the discrete `Hom` if `i' = 0`.
See more: Lurie, Higher Algebra, Construction 4.1.7.12.
Catalogue: ht-con-the-simplicial-category-m-interpolating-cofibrant-and-fibran. -/
def InterpolatingObj.factor (a b : InterpolatingObj A)
    (α : FinPointed.of a.n ⟶ FinPointed.of b.n) (j' : Fin b.n) : SSet.{v} :=
  let X := listTensor a.obj (FinPointed.fibreList α j')
  if b.i = 1 then sHom X (b.obj j') else (Functor.const _).obj (X ⟶ b.obj j')

/-- `Map_{M^⊗}(A⃗, A⃗') = ∐_{α : ⟨n⟩ → ⟨n'⟩} ∏_{j'} Map(⊗_{α(j)=j'} A_j, A'_{j'})`,
empty if `i' < i`.
See more: Lurie, Higher Algebra, Construction 4.1.7.12.
Catalogue: ht-con-the-simplicial-category-m-interpolating-cofibrant-and-fibran. -/
def InterpolatingObj.mapSpace (a b : InterpolatingObj A) : SSet.{v} where
  obj m := Σ α : {α : FinPointed.of a.n ⟶ FinPointed.of b.n // a.i ≤ b.i},
    ∀ j', (a.factor b α.1 j').obj m
  map f := ↾fun x ↦ ⟨x.1, fun j' ↦ (a.factor b x.1.1 j').map f (x.2 j')⟩
  map_id _ := by
    ext x <;> first | rfl | exact heq_of_eq (funext fun _ ↦ by
      simp only [TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk,
        CategoryTheory.Functor.map_id, id_apply, types_id_apply])
  map_comp _ _ := by
    ext x <;> first | rfl | exact heq_of_eq (funext fun _ ↦ by
      simp only [TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk,
        CategoryTheory.Functor.map_comp, comp_apply, types_comp_apply])

namespace InterpolatingObj

/-- A morphism of a simplicial category, as a constant simplex of the mapping space. -/
def constHom (X Y : A) : (Functor.const SimplexCategoryᵒᵖ).obj (X ⟶ Y) ⟶ sHom X Y where
  app m := ↾fun f => (eHomEquiv SSet.{v} f).app m PUnit.unit
  naturality _ _ θ := by
    ext f
    exact (eHomEquiv SSet.{v} f).naturality_apply θ PUnit.unit

omit [MonoidalCategory A] [ModelCategory A] in
theorem constHom_injective (X Y : A) (m : SimplexCategoryᵒᵖ) :
    Function.Injective ((constHom X Y).app m) := by
  intro f g h
  refine (eHomEquiv SSet.{v}).injective (NatTrans.ext (funext fun n => ?_))
  let θ : m ⟶ n := (SimplexCategory.const n.unop m.unop 0).op
  ext x
  exact ((eHomEquiv SSet.{v} f).naturality_apply θ PUnit.unit).trans
    ((congrArg ((sHom X Y).map θ) h).trans
      ((eHomEquiv SSet.{v} g).naturality_apply θ PUnit.unit).symm)

variable {a b c : InterpolatingObj A} {α : FinPointed.of a.n ⟶ FinPointed.of b.n}
  {β : FinPointed.of b.n ⟶ FinPointed.of c.n} {m : SimplexCategoryᵒᵖ}

/-- For `i' = 1` the factors are mapping spaces. -/
def factorOne (hb : b.i = 1) (j' : Fin b.n) :
    a.factor b α j' ≅ sHom (fibreTensor α a.obj j') (b.obj j') :=
  eqToIso (if_pos hb)

/-- For `i' = 0` the factors are sets of morphisms. -/
def factorZero (hb : b.i ≠ 1) (j' : Fin b.n) :
    a.factor b α j' ≅ (Functor.const _).obj (fibreTensor α a.obj j' ⟶ b.obj j') :=
  eqToIso (if_neg hb)

/-- The simplices of a factor, as simplices of the mapping space of `A`. -/
def toHom (j' : Fin b.n) : a.factor b α j' ⟶ sHom (fibreTensor α a.obj j') (b.obj j') :=
  if hb : b.i = 1 then (factorOne hb j').hom else (factorZero hb j').hom ≫ constHom _ _

theorem toHom_one (hb : b.i = 1) (j' : Fin b.n) :
    toHom (a := a) (α := α) j' = (factorOne hb j').hom :=
  dif_pos hb

theorem toHom_zero (hb : b.i ≠ 1) (j' : Fin b.n) :
    toHom (a := a) (α := α) j' = (factorZero hb j').hom ≫ constHom _ _ :=
  dif_neg hb

theorem toHom_injective (j' : Fin b.n) :
    Function.Injective ((toHom (a := a) (α := α) j').app m) := by
  intro x y h
  by_cases hb : b.i = 1
  · rw [toHom_one hb] at h
    exact ((factorOne hb j').app m).toEquiv.injective h
  · rw [toHom_zero hb] at h
    exact ((factorZero hb j').app m).toEquiv.injective (constHom_injective _ _ m h)

/-- Simplices of a mapping space agree if they lie over the same map and their members agree in the
mapping spaces of `A`. -/
theorem mapSpace_ext {p : {_α : FinPointed.of a.n ⟶ FinPointed.of b.n // a.i ≤ b.i}}
    {x y : ∀ j, (a.factor b p.1 j).obj m}
    (e : ∀ j, (toHom j).app m (x j) = (toHom j).app m (y j)) :
    (⟨p, x⟩ : (a.mapSpace b).obj m) = ⟨p, y⟩ :=
  congrArg _ (funext fun j => toHom_injective j (e j))

variable [SymmetricCategory A] (h : WeaklyCompatibleSymmetric A)

/-- The members of a composite in `M^⊗`: the factors are regrouped, and the members multiplied and
composed; all this in the mapping spaces if `i'' = 1`, and with morphisms of `A` if `i'' = 0`. -/
def factorComp (hi : b.i ≤ c.i) (x : ∀ j, (a.factor b α j).obj m)
    (y : ∀ k, (b.factor c β k).obj m) (k : Fin c.n) : (a.factor c (α ≫ β) k).obj m :=
  if hc : c.i = 1 then (factorOne hc k).inv.app m (LevelCat.compOperator (h := h)
    (fun j => (toHom j).app m (x j)) (fun k => (toHom k).app m (y k)) k)
  else (factorZero hc k).inv.app m ((ComplementaryLemmas.regroup α β a.obj k).hom ≫
    listTensorMap (fun j => (factorZero (by omega) j).hom.app m (x j))
      (FinPointed.fibreList β k) ≫ (factorZero hc k).hom.app m (y k))

theorem toHom_factorComp (hi : b.i ≤ c.i) (x : ∀ j, (a.factor b α j).obj m)
    (y : ∀ k, (b.factor c β k).obj m) (k : Fin c.n) :
    (toHom k).app m (factorComp h hi x y k) = LevelCat.compOperator (h := h)
      (fun j => (toHom j).app m (x j)) (fun k => (toHom k).app m (y k)) k := by
  by_cases hc : c.i = 1
  · rw [toHom_one hc, factorComp, dif_pos hc]
    exact ((factorOne hc k).app m).toEquiv.apply_symm_apply _
  · have hb : b.i ≠ 1 := by omega
    have e : factorComp h hi x y k = (factorZero hc k).inv.app m
      ((ComplementaryLemmas.regroup α β a.obj k).hom ≫
        listTensorMap (fun j => (factorZero hb j).hom.app m (x j))
          (FinPointed.fibreList β k) ≫ (factorZero hc k).hom.app m (y k)) := dif_neg hc
    have ex : (fun j => (toHom j).app m (x j)) = fun j => (LevelCat.ofCategory
        h.toWeaklyCompatibleMonoidal m).map ((factorZero hb j).hom.app m (x j)) :=
      funext fun j => by
        rw [toHom_zero hb]
        rfl
    have ey : (fun k => (toHom k).app m (y k)) = fun k => (LevelCat.ofCategory
        h.toWeaklyCompatibleMonoidal m).map ((factorZero hc k).hom.app m (y k)) :=
      funext fun k => by
        rw [toHom_zero hc]
        rfl
    rw [e, toHom_zero hc]
    refine (congrArg ((constHom _ _).app m)
      (((factorZero hc k).app m).toEquiv.apply_symm_apply _)).trans ?_
    exact (LevelCat.compOperator_ofCategory _ _ k).symm.trans
      (congrArg₂ (fun φ ψ => LevelCat.compOperator (h := h) (n := m) φ ψ k) ex ey).symm

/-- The members of an identity of `M^⊗`. -/
def factorId (a : InterpolatingObj A) (j : Fin a.n) :
    (a.factor a (𝟙 (FinPointed.of a.n)) j).obj m :=
  if ha : a.i = 1 then (factorOne ha j).inv.app m (LevelCat.idOperator h m a.obj j)
  else (factorZero ha j).inv.app m (fibreTensorIdHom a.obj j)

theorem toHom_factorId (a : InterpolatingObj A) (j : Fin a.n) :
    (toHom j).app m (factorId h (m := m) a j) = LevelCat.idOperator h m a.obj j := by
  by_cases ha : a.i = 1
  · rw [toHom_one ha, factorId, dif_pos ha]
    exact ((factorOne ha j).app m).toEquiv.apply_symm_apply _
  · rw [toHom_zero ha, factorId, dif_neg ha]
    exact congrArg ((constHom _ _).app m)
      (((factorZero ha j).app m).toEquiv.apply_symm_apply _)

end InterpolatingObj

/-- The simplicial category `M^⊗` of a simplicial symmetric monoidal model category: its objects
are the `(i, A₁, …, Aₙ)` and its mapping spaces the `mapSpace`. A composite lies over the composite
map of finite pointed sets; its members are formed by regrouping the factors with the symmetry,
multiplying and composing in `A`.
See more: Lurie, Higher Algebra, Construction 4.1.7.12.
Catalogue: ht-con-the-simplicial-category-m-interpolating-cofibrant-and-fibran. -/
def InterpolatingCategory [SymmetricCategory A] (_ : WeaklyCompatibleSymmetric A) : Type _ :=
  InterpolatingObj A

namespace InterpolatingCategory

open InterpolatingObj

variable [SymmetricCategory A] {h : WeaklyCompatibleSymmetric A}

/-- The identities of `M^⊗`. -/
def idMap (a : InterpolatingObj A) : 𝟙_ SSet.{v} ⟶ a.mapSpace a where
  app m := ↾fun _ => ⟨⟨𝟙 _, le_rfl⟩, factorId h a⟩
  naturality m n θ := by
    ext x
    exact mapSpace_ext fun j => (toHom_factorId h a j).trans
      ((LevelCat.restrict_idOperator θ a.obj j).symm.trans
        ((congrArg ((sHom _ _).map θ) (toHom_factorId h a j)).symm.trans
          ((toHom j).naturality_apply θ _).symm))

/-- The composition of `M^⊗`. -/
def compMap (a b c : InterpolatingObj A) : a.mapSpace b ⊗ b.mapSpace c ⟶ a.mapSpace c where
  app m := ↾fun x => ⟨⟨x.1.1.1 ≫ x.2.1.1, x.1.1.2.trans x.2.1.2⟩,
    factorComp h x.2.1.2 x.1.2 x.2.2⟩
  naturality m n θ := by
    ext ⟨x, y⟩
    refine mapSpace_ext fun k => (toHom_factorComp h y.1.2 _ _ k).trans (Eq.trans ?_
      ((congrArg ((sHom _ _).map θ) (toHom_factorComp h y.1.2 x.2 y.2 k)).symm.trans
        ((toHom k).naturality_apply θ _).symm))
    exact (congrArg₂ (fun φ ψ => LevelCat.compOperator (h := h) (n := n) φ ψ k)
      (funext fun j => (toHom j).naturality_apply θ (x.2 j))
      (funext fun k => (toHom k).naturality_apply θ (y.2 k))).trans
        (LevelCat.restrict_compOperator θ _ _ k).symm

instance : EnrichedCategory SSet.{v} (InterpolatingCategory h) where
  Hom a b := InterpolatingObj.mapSpace a b
  id a := idMap (h := h) a
  comp a b c := compMap (h := h) a b c
  id_comp a b := by
    ext m x
    exact mapSpace_ext fun k => (toHom_factorComp h _ _ _ k).trans
      ((congrArg (fun φ => LevelCat.compOperator (h := h) (n := m) φ _ k)
        (funext fun j => toHom_factorId h a j)).trans
          (congrFun (LevelCat.id_compOperator fun k => (toHom k).app m (x.2 k)) k))
  comp_id a b := by
    ext m x
    exact mapSpace_ext fun k => (toHom_factorComp h _ _ _ k).trans
      ((congrArg (fun ψ => LevelCat.compOperator (h := h) (n := m) _ ψ k)
        (funext fun j => toHom_factorId h b j)).trans
          (congrFun (LevelCat.compOperator_id fun k => (toHom k).app m (x.2 k)) k))
  assoc a b c d := by
    ext m ⟨x, y, z⟩
    refine mapSpace_ext fun k => (toHom_factorComp h z.1.2 _ z.2 k).trans (Eq.trans ?_
      (toHom_factorComp h (y.1.2.trans z.1.2) x.2 (factorComp h z.1.2 y.2 z.2) k).symm)
    exact (congrArg (fun φ => LevelCat.compOperator (h := h) (n := m) φ _ k)
      (funext fun j => toHom_factorComp h y.1.2 x.2 y.2 j)).trans
        ((congrFun (LevelCat.compOperator_assoc (fun j => (toHom j).app m (x.2 j))
          (fun j => (toHom j).app m (y.2 j)) (fun j => (toHom j).app m (z.2 j))) k).trans
            (congrArg (fun ψ => LevelCat.compOperator (h := h) (n := m) _ ψ k)
              (funext fun j => toHom_factorComp h z.1.2 y.2 z.2 j)).symm)

end InterpolatingCategory

/-- `Mul^{Assoc}({X_i}_{i∈I}, Y) = ∐_α Map(X_{α(1)} ⊗ ⋯ ⊗ X_{α(n)}, Y)`, `α` over the
orderings of `I`.
See more: Lurie, Higher Algebra, Variant 4.1.7.17.
Catalogue: ht-con-the-assoc-colored-operad-on-the-fibrant-cofibrant-objects-of. -/
def assocMul {I : Type} (X : I → A) (Y : A) : SSet.{v} where
  obj m := Σ l : {l : List I // l.Nodup ∧ ∀ i, i ∈ l}, (sHom (listTensor X l.1) Y).obj m
  map f := ↾fun x ↦ ⟨x.1, (sHom _ Y).map f x.2⟩
  map_id _ := by
    ext x <;> first | rfl | exact heq_of_eq (by
      simp only [TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk,
        CategoryTheory.Functor.map_id, id_apply, types_id_apply])
  map_comp _ _ := by
    ext x <;> first | rfl | exact heq_of_eq (by
      simp only [TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk,
        CategoryTheory.Functor.map_comp, comp_apply, types_comp_apply])

/-- `A°` as a simplicial colored operad: the colors are the fibrant-cofibrant objects and the
multimorphisms are `assocMul`. Operations are composed by substituting the orders of their inputs,
regrouping the factors, multiplying and composing in `A`; the identity of `X` is the right unitor
`X ⊗ 1 ⟶ X`.
See more: Lurie, Higher Algebra, Variant 4.1.7.17.
Catalogue: ht-con-the-assoc-colored-operad-on-the-fibrant-cofibrant-objects-of. -/
def AssocOperad (h : WeaklyCompatibleMonoidal A) : SimplicialColoredOperad.{u, v} where
  Color := ObjectProperty.FullSubcategory fun X : A => IsFibrant X ∧ IsCofibrant X
  Mul _ _ X Y := assocMul (fun i => (X i).obj) Y.obj
  level n :=
    { relabel e φ := OrderedOperation.relabel (h := h) e φ
      id X := OrderedOperation.unit h n X.obj
      comp φ ω := OrderedOperation.comp (h := h) φ ω
      relabel_refl := OrderedOperation.relabel_refl
      relabel_trans := OrderedOperation.relabel_trans
      id_comp := OrderedOperation.id_comp
      comp_id := OrderedOperation.comp_id
      comp_assoc := OrderedOperation.comp_assoc
      comp_relabel_outer := OrderedOperation.comp_relabel_outer
      comp_relabel_inner := OrderedOperation.comp_relabel_inner }
  map_relabel f e φ := OrderedOperation.map_relabel f e φ
  map_id f X := OrderedOperation.map_unit f X.obj
  map_comp f φ ω := OrderedOperation.map_comp f φ ω

end HomotopicalAlgebra

namespace CategoryTheory.SimplicialCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [MonoidalCategory C]

/-- `Map_{Alg}(A, B) ⊆ Map(A, B)`: the simplices `σ` with `σ ∘ η_A = η_B` and
`σ ∘ μ_A = μ_B ∘ (σ ⊗ σ)`.
See more: Lurie, Higher Algebra, Remark 4.1.8.5.
Catalogue: ht-con-simplicial-mapping-space-in-alg-a. -/
def WeaklyCompatibleMonoidal.algebraMapSpace (h : WeaklyCompatibleMonoidal C) (A B : Mon C) :
    (sHom A.X B.X).Subcomplex where
  obj m := {σ | (eHomWhiskerRight SSet.{v} (MonObj.one (X := A.X)) B.X).app m σ =
      (toUnit _ ≫ eHomEquiv SSet.{v} (MonObj.one (X := B.X))).app m σ ∧
    (eHomWhiskerRight SSet.{v} (MonObj.mul (X := A.X)) B.X).app m σ =
      (lift (𝟙 _) (𝟙 _) ≫ h.tensorHom _ _ _ _ ≫
        eHomWhiskerLeft SSet.{v} _ (MonObj.mul (X := B.X))).app m σ}
  map f σ hσ := ⟨by rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hσ.1],
    by rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hσ.2]⟩

end CategoryTheory.SimplicialCategory
