import Canon.AlgebraicTopology.Quasicategory.Operad.Basic
import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra
import Canon.AlgebraicTopology.Quasicategory.Operad.OrderedTensor
import Canon.AlgebraicTopology.SimplicialSet.Cone
import Canon.Lemmas.ComplementaryLemmas.SymmetricCoherence.Reassociation
/-!
# Monoidal infinity-categories and slices of algebras

The category of operators `C^⊗` of a symmetric monoidal category `C`, and the slices of
infinity-categories over an ∞-operad from which those under and over an algebra are made.
-/

universe v w u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace CategoryTheory

/-- An object `[X₁, …, Xₙ]` of the category `C^⊗` of a symmetric monoidal category `C`: a finite
sequence of objects of `C`, possibly empty.

See more: standard; lurie-ha p.165 -/
structure SymmetricOperators (C : Type w) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] : Type w where
  /-- The length of the sequence. -/
  n : ℕ
  /-- The objects of the sequence. -/
  obj : Fin n → C

namespace SymmetricOperators

open ComplementaryLemmas.SymmetricCoherence

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- A morphism `[X₁, …, Xₙ] ⟶ [Y₁, …, Yₘ]` of `C^⊗`: a map `f` from a part of `{1, …, n}` to
`{1, …, m}`, given as a map `⟨n⟩ ⟶ ⟨m⟩` of pointed sets, and for every `j` a morphism from the
tensor product of the `Xᵢ` with `f i = j` to `Yⱼ`.

See more: standard; lurie-ha p.165
Convention: a tensor product of several factors is taken in increasing order of the indices, bracketed to the right and with a unit at its end. -/
@[ext] structure Hom (X Y : SymmetricOperators C) where
  /-- The map of indices; those outside the part go to the base point. -/
  base : FinPointed.of X.n ⟶ FinPointed.of Y.n
  /-- The morphisms out of the tensor products over the fibres. -/
  comp : ∀ j, fibreTensor base X.obj j ⟶ Y.obj j

/-- The category `C^⊗`. Two morphisms are composed by collecting the factors over the fibres of the
first map of indices, with the canonical isomorphism `ComplementaryLemmas.regroup`, and applying first the
one family of morphisms, then the other. -/
instance : Category.{v} (SymmetricOperators C) where
  Hom := Hom
  id X := ⟨𝟙 _, fibreTensorIdHom X.obj⟩
  comp {X _ _} f g := ⟨f.base ≫ g.base, fun k =>
    (ComplementaryLemmas.regroup f.base g.base X.obj k).hom ≫ listTensorMap f.comp _ ≫ g.comp k⟩
  id_comp {X _} f := by
    obtain ⟨b, c⟩ := f
    refine Hom.ext rfl (heq_of_eq (funext fun k => ?_))
    exact (Category.assoc _ _ _).symm.trans
      ((eq_whisker (regroup_id_left b X.obj k) _).trans (Category.id_comp _))
  comp_id {X Y} f := by
    obtain ⟨b, c⟩ := f
    refine Hom.ext rfl (heq_of_eq (funext fun j => ?_))
    have nat : ∀ {l : List (Fin Y.n)} (hl : l = [j]), listTensorMap c l ≫
        listTensorSingletonHom Y.obj hl =
          listTensorSingletonHom (fibreTensor b X.obj) hl ≫ c j := by
      rintro l rfl
      simp only [listTensorSingletonHom, eqToHom_refl, listTensorMap, tensorHom_id,
        Category.id_comp]
      exact rightUnitor_naturality (c j)
    exact (whisker_eq _ (nat _)).trans ((Category.assoc _ _ _).symm.trans
      ((eq_whisker (regroup_id_right b X.obj j) _).trans (Category.id_comp _)))
  assoc {W X Y Z} f₁ f₂ f₃ := by
    obtain ⟨b₁, c₁⟩ := f₁
    obtain ⟨b₂, c₂⟩ := f₂
    obtain ⟨b₃, c₃⟩ := f₃
    refine Hom.ext rfl (heq_of_eq (funext fun s => ?_))
    have mapComp : ∀ {A B D : Fin Y.n → C} (a : ∀ i, A i ⟶ B i) (b : ∀ i, B i ⟶ D i) l,
        listTensorMap (fun i => a i ≫ b i) l = listTensorMap a l ≫ listTensorMap b l := by
      intro A B D a b l; induction l with
      | nil => exact (Category.comp_id _).symm
      | cons i l ih =>
        show (a i ≫ b i) ⊗ₘ listTensorMap (fun i => a i ≫ b i) l =
          (a i ⊗ₘ listTensorMap a l) ≫ (b i ⊗ₘ listTensorMap b l)
        rw [ih, tensorHom_comp_tensorHom]
    change (ComplementaryLemmas.regroup (b₁ ≫ b₂) b₃ W.obj s).hom ≫
      listTensorMap (fun k => (ComplementaryLemmas.regroup b₁ b₂ W.obj k).hom ≫
        listTensorMap c₁ _ ≫ c₂ k) _ ≫ c₃ s = (ComplementaryLemmas.regroup b₁ (b₂ ≫ b₃) W.obj s).hom ≫
          listTensorMap c₁ _ ≫ (ComplementaryLemmas.regroup b₂ b₃ X.obj s).hom ≫ listTensorMap c₂ _ ≫ c₃ s
    rw [mapComp, mapComp]
    simp only [Category.assoc]
    refine (Category.assoc _ _ _).symm.trans ((eq_whisker (regroup_assoc b₁ b₂ b₃ W.obj s) _).trans
      ((Category.assoc _ _ _).trans
        (congrArg ((ComplementaryLemmas.regroup b₁ (b₂ ≫ b₃) W.obj s).hom ≫ ·) ?_)))
    exact (Category.assoc _ _ _).symm.trans
      ((eq_whisker (regroup_natural b₂ b₃ c₁ s).symm _).trans (Category.assoc _ _ _))

variable (C) in
/-- The functor `C^⊗ ⥤ Fin∗`, `[X₁, …, Xₙ] ↦ ⟨n⟩`. -/
def forget : SymmetricOperators C ⥤ FinPointed where
  obj X := FinPointed.of X.n
  map f := f.base

end SymmetricOperators

end CategoryTheory

namespace SSet

variable {C E K L LM O P RM S X : SSet.{u}}

/-- The part of `C` over the underlying infinity-category of `O`, the fibre of `O` over `⟨1⟩`. -/
abbrev operadFibreUnderlying (pO : O ⟶ finPointedNerve.{u}) (p : C ⟶ O) : SSet.{u} :=
  pullback p (underlyingι pO)

/-- The fibre of `Assoc^⊗` over `⟨1⟩`. -/
abbrev assUnderlying : SSet.{u} := underlyingCategory assProj.{u}

/-- For a map `ι` from `K` to `L` and a family `p (s, -)` of diagrams of shape `K` in the fibres of
`q`, the simplicial set over `S` of the maps from `L` to the fibre over `s` that extend `p (s, -)`
along `ι`. -/
def relativeSlice (ι : K ⟶ L) (q : X ⟶ S) (p : S ⊗ K ⟶ X) : SSet.{u} :=
  pullback (lift ((pre ι).app X) ((ihom L).map q))
    (lift (curry ((β_ K S).hom ≫ p)) (curry (snd L S)))

/-- The projection to `S`. -/
def relativeSlice.proj (ι : K ⟶ L) (q : X ⟶ S) (p : S ⊗ K ⟶ X) : relativeSlice ι q p ⟶ S :=
  pullback.snd _ _

/-- The cones under the diagrams `p (s, -)` in the fibres of `q`, as a simplicial set over `S`. -/
abbrev relativeUnderSlice (q : X ⟶ S) (p : S ⊗ K ⟶ X) : SSet.{u} :=
  relativeSlice (rightConeIncl.app K) q p

/-- The cones over the diagrams `p (s, -)` in the fibres of `q`, as a simplicial set over `S`. -/
abbrev relativeOverSlice (q : X ⟶ S) (p : S ⊗ K ⟶ X) : SSet.{u} :=
  relativeSlice (leftConeIncl.app K) q p

/-- A diagram of shape `K` of sections of `q` that preserve inert edges, as a map from `O × K` to
`C`. -/
def operadicSlice.diagram (q : C ⟶ O) (pO : O ⟶ finPointedNerve.{u})
    (p : K ⟶ (edgePreservingFunctors (𝟙 O) q (IsInertOver pO) (IsInertOver (q ≫ pO)) :
      SSet.{u})) : O ⊗ K ⟶ C :=
  uncurry (p ≫ Subcomplex.ι _ ≫ pullback.fst _ _)

/-- The relative slice of `q` for a diagram of shape `K` of sections of `q` that preserve inert
edges. -/
def operadicSlice (ι : K ⟶ L) (q : C ⟶ O) (pO : O ⟶ finPointedNerve.{u})
    (p : K ⟶ (edgePreservingFunctors (𝟙 O) q (IsInertOver pO) (IsInertOver (q ≫ pO)) :
      SSet.{u})) : SSet.{u} :=
  relativeSlice ι q (operadicSlice.diagram q pO p)

/-- The projection to `O`. -/
def operadicSlice.proj (ι : K ⟶ L) (q : C ⟶ O) (pO : O ⟶ finPointedNerve.{u})
    (p : K ⟶ (edgePreservingFunctors (𝟙 O) q (IsInertOver pO) (IsInertOver (q ≫ pO)) :
      SSet.{u})) : operadicSlice ι q pO p ⟶ O :=
  relativeSlice.proj ι q _

/-- The cones under a diagram of sections of `q` that preserve inert edges, as a simplicial set over
`O`. -/
abbrev operadicUnderSlice (q : C ⟶ O) (pO : O ⟶ finPointedNerve.{u})
    (p : K ⟶ (edgePreservingFunctors (𝟙 O) q (IsInertOver pO) (IsInertOver (q ≫ pO)) :
      SSet.{u})) : SSet.{u} :=
  operadicSlice (rightConeIncl.app K) q pO p

/-- The cones over a diagram of sections of `q` that preserve inert edges, as a simplicial set over
`O`. -/
abbrev operadicOverSlice (q : C ⟶ O) (pO : O ⟶ finPointedNerve.{u})
    (p : K ⟶ (edgePreservingFunctors (𝟙 O) q (IsInertOver pO) (IsInertOver (q ≫ pO)) :
      SSet.{u})) : SSet.{u} :=
  operadicSlice (leftConeIncl.app K) q pO p

/-- The slice under a single section `A` of `q` that preserves inert edges. -/
abbrev algebraUnderSlice (q : C ⟶ O) (pO : O ⟶ finPointedNerve.{u})
    (A : (edgePreservingFunctors (𝟙 O) q (IsInertOver pO) (IsInertOver (q ≫ pO)) :
      SSet.{u}) _⦋0⦌) : SSet.{u} :=
  operadicUnderSlice q pO (const (X := Δ[0]) A)

/-- The slice over a single section `A` of `q` that preserves inert edges. -/
abbrev algebraOverSlice (q : C ⟶ O) (pO : O ⟶ finPointedNerve.{u})
    (A : (edgePreservingFunctors (𝟙 O) q (IsInertOver pO) (IsInertOver (q ≫ pO)) :
      SSet.{u}) _⦋0⦌) : SSet.{u} :=
  operadicOverSlice q pO (const (X := Δ[0]) A)

/-- The base change of `e` along a map from the nerve of the opposite of the simplex category to
`Assoc^⊗`. -/
abbrev assocSq (cut : deltaOpNerve.{u} ⟶ assNerve.{u}) (e : E ⟶ assNerve.{u}) : SSet.{u} :=
  pullback cut e

/-- The slice of `X` under the vertex `x`: its simplices of dimension `n` are the maps from the left
cone of `Δ[n]` to `X` that send the cone point to `x`. -/
def underSlice (x : X _⦋0⦌) : SSet.{u} where
  obj n := {f : leftCone (stdSimplex.obj n.unop) ⟶ X // leftConePoint.app _ ≫ f = const x}
  map g := ↾fun f => ⟨leftConeFunctor.map ((stdSimplex.{u}).map g.unop) ≫ f.1,
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f.1)
      (leftConePoint.naturality ((stdSimplex.{u}).map g.unop)).symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) f.2).trans (Category.id_comp _))))⟩
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun f => Subtype.ext ?_
    change leftConeFunctor.map ((stdSimplex.{u}).map (𝟙 n.unop)) ≫ f.1 = f.1
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
  map_comp g h := by
    refine ConcreteCategory.hom_ext _ _ fun f => Subtype.ext ?_
    change leftConeFunctor.map ((stdSimplex.{u}).map (h.unop ≫ g.unop)) ≫ f.1 =
      leftConeFunctor.map ((stdSimplex.{u}).map h.unop) ≫
        leftConeFunctor.map ((stdSimplex.{u}).map g.unop) ≫ f.1
    erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc]

/-- The projection from the slice under `x` to `X`, which forgets the cone point. -/
def underSlice.proj (x : X _⦋0⦌) : underSlice x ⟶ X where
  app n := ↾fun f => yonedaEquiv (leftConeIncl.app _ ≫ f.1)
  naturality n m g := by
    refine ConcreteCategory.hom_ext _ _ fun f => ?_
    change yonedaEquiv (leftConeIncl.app _ ≫ leftConeFunctor.map ((stdSimplex.{u}).map g.unop) ≫
      f.1) = X.map g (yonedaEquiv (leftConeIncl.app _ ≫ f.1))
    exact (congrArg yonedaEquiv ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f.1)
      (leftConeIncl.naturality ((stdSimplex.{u}).map g.unop)).symm).trans
        (Category.assoc _ _ _)))).trans (yonedaEquiv_naturality g.unop _).symm

/-- The vertex `([0], 0)`. -/
abbrev lmSqInitialVertex : (deltaOpNerve.{u} ⊗ Δ[1]) _⦋0⦌ :=
  (ULift.up (ComposableArrows.mk₀ (op ⦋0⦌)), stdSimplex.obj₀Equiv.symm 0)

/-- The slice of the base change of `e` along `m` and `r` under a vertex `x` that lies over
`([0], 0)`. -/
def lmSq (m : deltaOpNerve.{u} ⊗ Δ[1] ⟶ RM) (r : RM ⟶ assNerve.{u}) (e : E ⟶ assNerve.{u})
    (x : {x : (pullback m (pullback.fst r e)) _⦋0⦌ //
      (pullback.fst m (pullback.fst r e)).app _ x = lmSqInitialVertex}) : SSet.{u} :=
  underSlice x.1

/-- The projection from the slice to the product of the nerve with `Δ[1]`. -/
def lmSq.proj (m : deltaOpNerve.{u} ⊗ Δ[1] ⟶ RM) (r : RM ⟶ assNerve.{u})
    (e : E ⟶ assNerve.{u})
    (x : {x : (pullback m (pullback.fst r e)) _⦋0⦌ //
      (pullback.fst m (pullback.fst r e)).app _ x = lmSqInitialVertex}) :
    lmSq m r e x ⟶ deltaOpNerve.{u} ⊗ Δ[1] :=
  underSlice.proj x.1 ≫ pullback.fst _ _

/-- The image of the edge `e` under `φ` is inert. -/
def IsInertVia (φ : P ⟶ LM) (pLM : LM ⟶ finPointedNerve.{u}) (e : P _⦋1⦌) : Prop :=
  IsInertOver pLM (φ.app _ e)

/-- The fibre of `θ` over `[1]`. -/
abbrev fibreOverOne (θ : P ⟶ deltaOpNerve.{u}) : SSet.{u} :=
  fiber θ (ULift.up (ComposableArrows.mk₀ (op ⦋1⦌)))

end SSet
