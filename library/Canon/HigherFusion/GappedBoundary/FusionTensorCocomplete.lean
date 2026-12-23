/-
Relative tensor products over fusion categories in a symmetric monoidal 3-category.
-/
import Canon.HigherFusion.GappedBoundary.BarShape
import Canon.HigherFusion.GappedBoundary.Fus
import Canon.Lemmas.HigherCat.CoherentReindex
import Mathlib.AlgebraicTopology.SimplicialObject.II

/-!
# Fusion tensor cocompleteness

A fusion category is an algebra object in the monoidal 2-category of endomorphisms of the unit
object, the monad of the adjunction of its regular module. A left module over it in a
2-category of arrows and a right module among the endomorphisms of the unit are homotopy coherent
maps out of walking module shapes; together they give the bar resolution, a simplicial object of
the 2-category of arrows. Fusion tensor cocompleteness asks that it has a colimit, and that the
colimit is preserved by composition on either side.

## Main definitions

* `HigherFusion.IsColimitCocone`: colimits of diagrams in a 2-uple simplicial space.
* `HigherFusion.IsModulePair`: a left and a right module over an algebra at the unit.
* `HigherFusion.FusEmbedding.IsFusionAlgebra`: the algebra of a fusion category.
* `HigherFusion.FusEmbedding.IsAlgebraObjectAtUnit`: a fusion category as an algebra object.
* `HigherFusion.FusEmbedding.IsBarResolution`: the bar resolution of two modules.
* `HigherFusion.FusEmbedding.IsFusionTensorCocomplete`: Definition 1.25 of Freed and Teleman.
-/

noncomputable section

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory Simplicial
  Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat

open TensorCat.TCPresentation (homSpaceArrow)

section Diagrams

variable {n : ℕ}

/-- The degenerate images of an object, as a map from the point. -/
def pointMap (X : NUpleSimplicialSpace.{0} n) (x : X.Obj) :
    NUpleSimplicialSpace.const n Δ[0] ⟶ X where
  app k := SSet.const ((X.map (toZero k.unop).op).app (op ⦋0⦌) x)
  naturality k k' φ := by
    have h : toZero k'.unop = φ.unop ≫ toZero k.unop := hom_zeroIndex_ext _ _
    refine (Category.id_comp _).trans ?_
    rw [h, op_comp, X.map_comp]
    exact (SSet.const_comp ((X.map (toZero k.unop).op).app (op ⦋0⦌) x) (X.map φ)).symm

/-- The homotopy coherent maps `S ⟶ X`: the vertices of `coherentNat S X`. -/
abbrev CoherentMap (S X : NUpleSimplicialSpace.{0} n) : Type :=
  coherentNat S X _⦋0⦌

/-- The constant diagram at an object. -/
def constDiagram (S X : NUpleSimplicialSpace.{0} n) (x : X.Obj) : CoherentMap S X :=
  coherentNat.ofNatTrans
    (({ app := fun _ => SSet.stdSimplex.isTerminalObj₀.from _
        naturality := fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ } :
      S ⟶ NUpleSimplicialSpace.const n Δ[0]) ≫ pointMap X x)

/-- A homotopy coherent map as an object of the n-uple space of functors. -/
def functorObj {S X : NUpleSimplicialSpace.{0} n} (D : CoherentMap S X) :
    (coherentHom (𝟭 _) S X).Obj :=
  (coherentNat.precomp (fst _ _) X).app (op ⦋0⦌) D

/-- A homotopy coherent cocone `c` is a colimit cocone on its restriction along `i : J ⟶ J'`, the
inclusion of a shape in the shape of its cocones: for every object `q`, restriction from the
transformations to the constant diagram at `q` is an equivalence. Since the tip is terminal in
`J'`, the transformations out of `c` are the arrows out of the tip, and those out of its
restriction are the cocones with tip `q`.

See more: freed-teleman-gapped-boundary-3d p.9
See more: lurie-htt p.275
Convention: stated for any map of shapes and n-uple simplicial space, where `c` is universal relative to its restriction; it is the colimit, of weak higher categories, when `i` includes a shape in its cocones, with terminal tip, so that maps from `c` to a constant diagram are arrows out of the tip. -/
def IsColimitCocone {J J' X : NUpleSimplicialSpace.{0} (n + 1)} (i : J ⟶ J')
    (c : CoherentMap J' X) : Prop :=
  ∀ q : X.Obj, IsDwyerKanEquivalence
    (homSpaceMap
      (coherentHom.map (𝟭 _) rfl i (𝟙 X) :
        coherentHom (𝟭 _) J' X ⟶ coherentHom (𝟭 _) J X)
      (functorObj c) (functorObj (constDiagram J' X q)))

/-- The cocone `c` is a colimit of the diagram `D`: it restricts to `D` and is a colimit cocone. -/
def IsColimitOf {J J' X : NUpleSimplicialSpace.{0} (n + 1)} (i : J ⟶ J')
    (D : CoherentMap J X) (c : CoherentMap J' X) : Prop :=
  SSet.π₀.mk ((coherentNat.precomp i X).app (op ⦋0⦌) c) = SSet.π₀.mk D ∧ IsColimitCocone i c

end Diagrams

namespace FusEmbedding.IsFusionTensorCocomplete

section Composition

variable {n : ℕ}

/-- The operation that takes an object of `X`, lifts it along `first` to `P` and applies
`composite` sends the colimit cocone `c` to colimit cocones: every lift of `c` has one as image. -/
def PreservesColimit {J J' X P Z : NUpleSimplicialSpace.{0} (n + 1)} (i : J ⟶ J') (first : P ⟶ X)
    (composite : P ⟶ Z) (c : CoherentMap J' X) : Prop :=
  ∀ l : CoherentMap J' P,
    SSet.π₀.mk ((coherentNat.postcomp J' first).app (op ⦋0⦌) l) = SSet.π₀.mk c →
      IsColimitCocone i ((coherentNat.postcomp J' composite).app (op ⦋0⦌) l)

variable (X : NUpleSimplicialSpace.{0} (n + 1)) {x y z : X.Obj}

/-- The composition witnesses over `(x, y, z)` with second arrow `h`. -/
def postSpace (x : X.Obj) (h : (X.homSpace y z).Obj) : NUpleSimplicialSpace.{0} n :=
  hoPullbackFunctor (X.compSecond x y z) (pointMap _ h)

/-- The witness underlying one with given second arrow. -/
def postSpace.witness (x : X.Obj) (h : (X.homSpace y z).Obj) :
    postSpace X x h ⟶ X.compSpace x y z where
  app _ := hoPullback.fst _ _
  naturality _ _ φ := by
    dsimp only [postSpace, hoPullbackFunctor]
    exact hoPullback.map_fst _ _ _ _ _

/-- The composition witnesses over `(z, x, y)` with first arrow `k`. -/
def preSpace (y : X.Obj) (k : (X.homSpace z x).Obj) : NUpleSimplicialSpace.{0} n :=
  hoPullbackFunctor (X.compFirst z x y) (pointMap _ k)

/-- The witness underlying one with given first arrow. -/
def preSpace.witness (y : X.Obj) (k : (X.homSpace z x).Obj) :
    preSpace X y k ⟶ X.compSpace z x y where
  app _ := hoPullback.fst _ _
  naturality _ _ φ := by
    dsimp only [preSpace, hoPullbackFunctor]
    exact hoPullback.map_fst _ _ _ _ _

end Composition

/-- The diagram `D` in the arrows from `x` to `y` has a colimit that composition preserves: (a) some
cocone is a colimit of `D`, and every colimit `c` of `D` is preserved (b) by composition with every
arrow out of `y` and (c) by composition with every arrow into `x`. The map `i` includes the shape
of `D` in that of its cocones. -/
def HasPreservedColimit {J J' : NUpleSimplicialSpace.{0} 2} (X : NUpleSimplicialSpace.{0} 3)
    (i : J ⟶ J') {x y : X.Obj} (D : CoherentMap J (X.homSpace x y)) : Prop :=
  (∃ c, IsColimitOf i D c) ∧
  ∀ c, IsColimitOf i D c →
    (∀ (z : X.Obj) (h : (X.homSpace y z).Obj),
      PreservesColimit i (postSpace.witness X x h ≫ X.compFirst x y z)
        (postSpace.witness X x h ≫ X.compComposite x y z) c) ∧
    ∀ (z : X.Obj) (k : (X.homSpace z x).Obj),
      PreservesColimit i (preSpace.witness X y k ≫ X.compSecond z x y)
        (preSpace.witness X y k ≫ X.compComposite z x y) c

/-- The intervals as the opposite of the simplex category: `⦋n⦌` is the interval of `n + 2` letters,
and a monotone map goes to the map of intervals adjoint to it, the `i`-th face to the one that
merges the letters `i` and `i + 1`. -/
def intervals : SimplexCategoryᵒᵖ ⥤ BarIndex where
  obj d := (show BarIndex from d.unop.len)
  map f := ⟨(SimplexCategory.II.map f.unop).unop.toOrderHom, SimplexCategory.II.map'_zero _,
    SimplexCategory.II.map'_last _⟩
  map_id d := BarIndex.Hom.ext
    (congrArg (fun g => g.unop.toOrderHom) (SimplexCategory.II.map_id d.unop))
  map_comp f g := BarIndex.Hom.ext
    (congrArg (fun g => g.unop.toOrderHom) (SimplexCategory.II.map_comp g.unop f.unop))

/-- A diagram on the intervals as a simplicial object: its `n`-simplices are the value at the
interval of `n + 2` letters. -/
def simplicialObject {X : NUpleSimplicialSpace.{0} 2} (B : CoherentMap (chainShape BarIndex) X) :
    CoherentMap (chainShape SimplexCategoryᵒᵖ) X :=
  (coherentNat.precomp (chainShapeMap intervals) X).app (op ⦋0⦌) B

end FusEmbedding.IsFusionTensorCocomplete

/-- The value of a homotopy coherent map out of a shape with discrete levels at a cell, as a vertex.
-/
def cellValue {C : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Type} {X : NUpleSimplicialSpace.{0} 3}
    (G : CoherentMap (C ⋙ discrete) X) (K : (Fin 3 → SimplexCategory)ᵒᵖ)
    (w : C.obj K) : (X.obj K) _⦋0⦌ :=
  (coherentNat.evalAt K w).app (op ⦋0⦌) G

/-- The object `f` is, up to equivalence, the label of a regular module of `Φ`. -/
def IsRegularLabel {n : ℕ} {X : NUpleSimplicialSpace.{0} n} {Φ : FinTensorCat.{0, 0, 1} ℂ}
    (label : FinBimodCat ℂ (FinTensorCat.vect ℂ) Φ → X.Obj) (f : X.Obj) : Prop :=
  ∃ M, IsRegularModule M ∧ IsEquivalentObj X f (label M)

section Models

variable {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The monad `α` is the image under `ι` of that of an adjunction in `D` that has the unit as
the source of its left adjoint and satisfies `Left`. -/
def IsMonadOfUnit (ι : D ⟶ C) (Left : CoherentMap adjunctionShape (D.obj (1 : ℕ)) → Prop)
    (α : CoherentMap monadShape (C.obj (1 : ℕ))) : Prop :=
  ∃ a : CoherentMap adjunctionShape (D.obj (1 : ℕ)),
    IsUnitObj D (cellValue a (op (zeroIndex 3)) FreeAdjunctionCell.leftAdjointSource) ∧
    Left a ∧
    SSet.π₀.mk α = SSet.π₀.mk ((coherentNat.postcomp monadShape
      (ι.app (1 : ℕ))).app (op ⦋0⦌) ((coherentNat.precomp monadToAdjunction _).app (op ⦋0⦌) a))

/-- Some monad in `X` is an algebra of the kind `Alg`. -/
def HasAlgebra {X : NUpleSimplicialSpace.{0} 3} (Alg : CoherentMap monadShape X → Prop) : Prop :=
  ∃ α, Alg α

variable (C)

/-- The right module part of `G` is the tensor product of the identity of `y` with a right module
`ν` over `α` among the endomorphisms of the unit, the product being presented by `R`. -/
def IsModuleData (α : CoherentMap monadShape (C.obj (1 : ℕ))) (y : (C.obj (1 : ℕ)).Obj)
    (ν : CoherentMap rightModuleShape (C.obj (1 : ℕ)))
    (R : CoherentMap rightModuleShape (C.obj (2 : ℕ)))
    (G : CoherentMap moduleShape (C.obj (1 : ℕ))) : Prop :=
  SSet.π₀.mk ((coherentNat.precomp monadToRightModule _).app (op ⦋0⦌) ν) = SSet.π₀.mk α ∧
  (∀ w : (moduleCells {0}ᶜ).obj (op (zeroIndex 3)),
    IsUnitObj C (cellValue ν (op (zeroIndex 3)) w)) ∧
  SSet.π₀.mk ((coherentNat.postcomp rightModuleShape
    (C.map (SegalGamma.segalMorphism 2 0))).app (op ⦋0⦌) R) = SSet.π₀.mk ν ∧
  SSet.π₀.mk ((coherentNat.postcomp rightModuleShape
    (C.map (SegalGamma.segalMorphism 2 1))).app (op ⦋0⦌) R) =
      SSet.π₀.mk (constDiagram rightModuleShape (C.obj (1 : ℕ)) y) ∧
  SSet.π₀.mk ((coherentNat.postcomp rightModuleShape (C.map foldMorphism)).app (op ⦋0⦌) R) =
    SSet.π₀.mk ((coherentNat.precomp rightModuleIncl _).app (op ⦋0⦌) G)

/-- `M` is a left module over the algebra object `α` in the arrows from `x` to `y` and `N` a right
module over `α` among the endomorphisms of the unit object: both are homotopy coherent maps out of
walking modules; `N` restricts to `α` and its objects are units; `M` restricts to the tensor
product of `α` with the identity of `y`, presented by some `P` in `C⟨2⟩`, and its object `0` is `x`.

Convention: an algebra object among the endomorphisms of the unit is a monad on the unit and acts on arrows from `x` to `y` by tensor product with the identity of `y`; `α` is any monad, put at the unit by `N`; restrictions are compared up to homotopy and `x` up to equivalence.

See more: freed-teleman-gapped-boundary-3d p.9 -/
def IsModulePair (α : CoherentMap monadShape (C.obj (1 : ℕ))) (x y : (C.obj (1 : ℕ)).Obj)
    (M : CoherentMap leftModuleShape (C.obj (1 : ℕ)))
    (N : CoherentMap rightModuleShape (C.obj (1 : ℕ))) : Prop :=
  SSet.π₀.mk ((coherentNat.precomp monadToRightModule _).app (op ⦋0⦌) N) = SSet.π₀.mk α ∧
  (∀ w : (moduleCells {0}ᶜ).obj (op (zeroIndex 3)),
    IsUnitObj C (cellValue N (op (zeroIndex 3)) w)) ∧
  (∃ P : CoherentMap monadShape (C.obj (2 : ℕ)),
    SSet.π₀.mk ((coherentNat.postcomp monadShape
      (C.map (SegalGamma.segalMorphism 2 0))).app (op ⦋0⦌) P) = SSet.π₀.mk α ∧
    SSet.π₀.mk ((coherentNat.postcomp monadShape
      (C.map (SegalGamma.segalMorphism 2 1))).app (op ⦋0⦌) P) =
        SSet.π₀.mk (constDiagram monadShape (C.obj (1 : ℕ)) y) ∧
    SSet.π₀.mk ((coherentNat.postcomp monadShape (C.map foldMorphism)).app (op ⦋0⦌) P) =
      SSet.π₀.mk ((coherentNat.precomp monadToLeftModule _).app (op ⦋0⦌) M)) ∧
  ∀ w : (moduleCells {2}ᶜ).obj (op (zeroIndex 3)), w.1.obj 0 = 0 →
    IsEquivalentObj (C.obj (1 : ℕ)) (cellValue M (op (zeroIndex 3)) w) x

/-- The diagram `B` in the arrows from `x` to `y` is the bar resolution `N ⊗ α^{⊗ n} ⊗ M` of the
left module `M` and the right module `N` over some algebra `α` of the class `Alg`: `N` is a right
module over `α` in the endomorphisms of the unit; `M` and the tensor product of `N` with the
identity of `y` are the left and right parts of one map `G` out of the monad with two modules,
which sends the object `0` to `x`; and `B` is the part of `G` between `0` and `2`. -/
def IsBarDiagram (Alg : CoherentMap monadShape (C.obj (1 : ℕ)) → Prop)
    (x y : (C.obj (1 : ℕ)).Obj) (M : CoherentMap leftModuleShape (C.obj (1 : ℕ)))
    (N : CoherentMap rightModuleShape (C.obj (1 : ℕ)))
    (B : CoherentMap (chainShape BarIndex) ((C.obj (1 : ℕ)).homSpace x y)) : Prop :=
  ∃ (α : CoherentMap monadShape (C.obj (1 : ℕ)))
    (R : CoherentMap rightModuleShape (C.obj (2 : ℕ)))
    (G : CoherentMap moduleShape (C.obj (1 : ℕ))),
    Alg α ∧ IsModuleData C α y N R G ∧
    SSet.π₀.mk ((coherentNat.precomp leftModuleIncl _).app (op ⦋0⦌) G) = SSet.π₀.mk M ∧
    (∀ w : (moduleCells Set.univ).obj (op (zeroIndex 3)), w.1.obj 0 = 0 →
      IsEquivalentObj (C.obj (1 : ℕ)) (cellValue G (op (zeroIndex 3)) w) x) ∧
    SSet.π₀.mk ((coherentNat.postcomp (chainShape BarIndex)
        (homSpaceArrow (C.obj (1 : ℕ)) x y)).app (op ⦋0⦌) B) =
      SSet.π₀.mk ((coherentNat.precomp barIncl (arrowIndexFunctor ⋙ C.obj (1 : ℕ))).app (op ⦋0⦌)
        ((coherentNat.reindex arrowIndexFunctor moduleShape (C.obj (1 : ℕ))).app (op ⦋0⦌) G))

end Models

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- A homotopy coherent map `α` from the walking monad is a fusion category `Φ`, as an algebra
object among the endomorphisms of the unit object: some adjunction in the model of `Fus` has the
unit as the source of its left adjoint, a regular module of `Φ` as that left adjoint, and the
image of its monad in `C` is `α`. That every fusion category has such an algebra is the first
assertion of Theorem A′ (`HigherFusion.turaevViro_of_nonzero_boundary`).

Convention: an algebra object is a monad on the unit; that of `Φ` is the monad `R ∘ L` of its regular module `L` with its right adjoint `R`, composites taken as the presentation takes them, the category of the arrow traversed first as left factor.

See more: freed-teleman-gapped-boundary-3d p.9 -/
def IsFusionAlgebra (Φ : FinTensorCat.{0, 0, 1} ℂ)
    (α : CoherentMap monadShape (C.obj (1 : ℕ))) : Prop :=
  IsFusionCat Φ ∧ IsMonadOfUnit (E.incl ≫ E.partι) (fun a =>
    IsRegularLabel (X := (E.tc.obj (1 : ℕ)).curry _⦋1⦌)
      (fun M => objMap (homSpaceArrow _ (E.pres.obj (FinTensorCat.vect ℂ)) (E.pres.obj Φ))
        (E.pres.one M))
      (objMap ((curryMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))).app (op ⦋1⦌))
        (cellValue a (op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2)))
          FreeAdjunctionCell.leftAdjoint))) α

/-- `Φ` is a fusion category that is an algebra object in the monoidal 2-category of endomorphisms
of the unit object of `C`: some homotopy coherent monad on the unit is its algebra. That algebra
itself is the monad `α` of `IsFusionAlgebra Φ α`. That every fusion category is one is the first
assertion of Theorem A′ (`HigherFusion.turaevViro_of_nonzero_boundary`); it rests on extending an
adjunction to a map of the walking adjunction, coherent in all dimensions.

Convention: being viewed as an algebra object is the property that such a monad exists; the monad is the one of the regular module of the fusion category with its right adjoint, as in `IsFusionAlgebra`, which fixes it by the embedding of the fusion categories.

See more: freed-teleman-gapped-boundary-3d p.9 -/
def IsAlgebraObjectAtUnit (Φ : FinTensorCat.{0, 0, 1} ℂ) : Prop :=
  IsFusionCat Φ ∧ HasAlgebra (E.IsFusionAlgebra Φ)

/-- For a fusion category `Φ`, viewed as an algebra object among the endomorphisms of the unit
object, a left `Φ`-module `M` in the arrows from `x` to `y` and a right `Φ`-module `N` among the
endomorphisms of the unit, `D` is a bar resolution of `M` and `N`, with `n`-th term
`N ⊗ Φ^{⊗ n} ⊗ M`: the bar resolution of the triple that some identification of the algebras of
`M` and `N` with that of `Φ` gives. The modules are homotopy coherent maps out of the walking
left and right module: `N` restricts to the algebra of `Φ` and its objects are the unit; some map
`G` out of the walking monad with two modules has left part `M` and, read through `C⟨2⟩`, right
part the tensor product of `N` with the identity of `y`; its value at `0` is `x`, and `D` is its
part between `0` and `2`.

Convention: `Φ` acts on arrows from `x` to `y` by tensor product, composition with its tensor product with the identity of `y`; `C` is symmetric monoidal, complete by `E`; modules and diagrams are compared up to homotopy, ends up to paths: so `D` resolves for some identification of the algebras with `Φ`.

See more: freed-teleman-gapped-boundary-3d p.9 -/
def IsBarResolution (Φ : FinTensorCat.{0, 0, 1} ℂ) (x y : (C.obj (1 : ℕ)).Obj)
    (M : CoherentMap leftModuleShape (C.obj (1 : ℕ)))
    (N : CoherentMap rightModuleShape (C.obj (1 : ℕ)))
    (D : CoherentMap (chainShape BarIndex) ((C.obj (1 : ℕ)).homSpace x y)) : Prop :=
  IsFusionCat Φ ∧ IsBarDiagram C (E.IsFusionAlgebra Φ) x y M N D

/-- Fusion tensor cocompleteness of the symmetric monoidal 3-category `C`: for every triple of a
fusion category `Φ`, viewed as an algebra `α` at the unit, a left module `M` over `α` in the arrows
from `x` to `y` and a right module `N` over `α` in the endomorphisms of the unit, and for its bar
resolution `B`: (a) The simplicial object `B` has a colimit, the relative tensor product `N ⊠_Φ M`.
(b) The image of this colimit cocone under composition with an arrow `H` out of `y` is a colimit
cocone, that is, the natural comparison `N ⊠_Φ (H ∘ M) ⟶ H ∘ (N ⊠_Φ M)` is an equivalence. (c)
Likewise for composition with an arrow into `x`. Every triple has a bar resolution
(`HigherFusion.FusEmbedding.exists_isBarResolution`).

Convention: the unit may be non-simple (Rem. 1.11); printed (b), (c) mix up the modules, read in their evident sense; a comparison is an equivalence iff the composed cocone is a colimit, the form used; C is complete Segal (first clause): witnesses lie over all diagrams; bar resolutions up to homotopy.

See more: freed-teleman-gapped-boundary-3d p.9
See more: freed-teleman-gapped-boundary-3d p.5 -/
def IsFusionTensorCocomplete : Prop :=
  IsSymmetricMonoidalComplete C ∧
  ∀ Φ : FinTensorCat.{0, 0, 1} ℂ, IsFusionCat Φ →
  ∀ (α : CoherentMap monadShape (C.obj (1 : ℕ))) (x y : (C.obj (1 : ℕ)).Obj)
    (M : CoherentMap leftModuleShape (C.obj (1 : ℕ)))
    (N : CoherentMap rightModuleShape (C.obj (1 : ℕ)))
    (B : CoherentMap (chainShape BarIndex) ((C.obj (1 : ℕ)).homSpace x y)),
    E.IsFusionAlgebra Φ α → IsModulePair C α x y M N → E.IsBarResolution Φ x y M N B →
      IsFusionTensorCocomplete.HasPreservedColimit (C.obj (1 : ℕ))
        (chainShapeMap (WithTerminal.incl (C := SimplexCategoryᵒᵖ)))
        (IsFusionTensorCocomplete.simplicialObject B)

end FusEmbedding

end HigherFusion
