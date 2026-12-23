/-
Tests of the image of a Calabi–Yau object under a symmetric monoidal homomorphism: the
identity homomorphism of every symmetric monoidal bicategory, the braided monoidal functors
between symmetric monoidal categories, the double delooping of `ℤ/4`, ordered groups, and
commutative separable Frobenius algebras in the Morita bicategory.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.CalabiYauImage
import Canon.Lemmas.Bicategory.CalabiYauImageExists
import Canon.Lemmas.Bicategory.CalabiYauImageUnique
import Canon.Lemmas.Bicategory.DeloopFourDual
import Canon.Lemmas.Bicategory.LocallyDiscreteCalabiYauImage
import Canon.Lemmas.Bicategory.SerreCharacterisation
import Canon.Lemmas.Bicategory.ThinSymmetricDual
import Canon.Lemmas.FurtherTheory.Morita.BaseChangeSerre
import Canon.Lemmas.FurtherTheory.SerreComposite.Image
import Canon.Lemmas.Morita.FrobeniusDual
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Tests of the image of a Calabi–Yau object

In every symmetric monoidal bicategory, with arbitrary 1-cells and no strictness assumed, each
Calabi–Yau object is an image of itself under the identity homomorphism
(`isCalabiYauImage_idHom_self`): the evaluation and its right adjoint are their own images
through their unit squares, and the comparison of Serre automorphisms which these give, a
pasting of the seven squares of the constraints of the identity homomorphism, is the identity
2-cell.

A symmetric monoidal category is a symmetric monoidal bicategory with identity 2-cells only, and
a braided monoidal functor `F` is a symmetric monoidal homomorphism whose constraints `χ` and
`ι` are the tensorator and the unit of `F`.  There an adjunction has identity unit and counit,
so that the evaluation of a Calabi–Yau object is an isomorphism `X ⊗ X^∨ ≅ 𝟙`: the Calabi–Yau
objects are invertible objects, the unit object among them.  Every Calabi–Yau object has an
image under `F` (`isCalabiYauImage_mapCalabiYauObject`), on `F X` and `F X^∨` with the
evaluation `F X ⊗ F X^∨ ⟶ F (X ⊗ X^∨) ⟶ F 𝟙 ⟶ 𝟙`, and each image of the unit object is on
`F 𝟙`.  The comparison of Serre automorphisms says there that `F` carries the Serre
automorphism of `X` to that of `F X` (`mapSerreAutomorphism_braidedFunctor`).  The forgetful
functor from the representations of a monoid on the modules of a commutative ring to the modules
is such a functor.

For every symmetric monoidal homomorphism every Calabi–Yau object has an image
(`exists_image_of_calabiYauObject`), two images of one Calabi–Yau object are joined by
an identity 1-morphism of Calabi–Yau objects, and are equal when their duality data are
(`exists_isCompatible_of_isCalabiYauImage`, `eq_of_isCalabiYauImage`).  On the images of the
duality data the trivialisation of an image is the image of `λ` read along the comparison of
Serre automorphisms, and nothing else (`mapSerreAutomorphism_isImage`).  The comparison of a
composite of two homomorphisms is the image under the second of the comparison of the first,
followed by the comparison of the second (`mapSerreAutomorphism_comp`), and images compose
(`isCalabiYauImage_comp`).

Three families of models carry the other tests.

* In the double delooping of `ℤ/4` every 2-cell is an element of `ℤ/4`, and the symmetric
  monoidal homomorphisms `DeloopFour.symHom` multiply 2-cells by `k` and have constraint cells
  `ω`, `γ`, `δ`, `u` that are not zero.  There the comparison of Serre automorphisms has the
  value `-(u + εev + εR)`, and a Calabi–Yau object `(X′, λ′)` is an image of `(X, λ)` exactly
  when `λ′ + η′ = k (λ + η) + u`, where `η`, `η′` are the units of the adjunctions of the two
  evaluations and `u` is the braiding constraint of the homomorphism.  So the trivialisation
  of the image is determined by its duality data, it sees the image of `λ`, the mate condition
  and the braiding constraint, and signs are visible since `1 ≠ -1` in `ℤ/4`.  For the identity
  homomorphism the condition is `λ′ + η′ = λ + η`.  A 1-cell is a 1-morphism of Calabi–Yau
  objects exactly when `λ + η` agrees for its
  source and target; hence every Calabi–Yau object has an image, any two images are joined by
  1-morphisms of Calabi–Yau objects, equivalent objects have the same images, and under the
  identity homomorphism the images of `(X, λ)` are the objects that receive a 1-morphism from
  it.
* In the thin bicategory of an ordered commutative group every equation between 2-cells holds,
  and a Calabi–Yau object is an image under the homomorphism of a monotone additive map `f`
  exactly when its object is the value of `f`: under doubling of the integers the object `3`
  goes to `6` and not to `5`.
* In the Morita bicategory of a commutative ring `k` the algebra `k^n`, with itself as dual, is
  a Calabi–Yau object for every unit `u`, whose trivialisation is multiplication by `u`.  Its
  evaluation is not an equivalence once `n` is at least two, so these objects are not invertible.
  Under the identity homomorphism the one of `v` is an image of the one of `u` exactly when
  `v = u`: the comparison of the evaluations and its mate leave no freedom in the trivialisation.
  For a commutative `k`-algebra `K`, extension of scalars `A ↦ K ⊗ A` is a symmetric monoidal
  homomorphism to the Morita bicategory of `K` which is not the identity.  It carries the
  Calabi–Yau object of `A` and `u` to that of `K ⊗ A` and `1 ⊗ u`, and to none of another unit
  (`isCalabiYauImage_extensionOfScalars_iff`), since the comparison `K ⊗ S_A ≅ S_{K ⊗ A}` carries
  the trivialisation of the one to that of the other (`mapSerreAutomorphism_extensionOfScalars`).
-/

namespace CategoryTheory.Bicategory.CalabiYauImageSanity

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

universe u

/-! ### Every symmetric monoidal homomorphism -/

section General

open FurtherTheory

variable {M M' : SymMonBicat.{u, u, u}} {Z : SymmetricMonoidalHomomorphism M M'}
  {X : M.CalabiYauObject} {X' : M'.CalabiYauObject}

/-- The object under an image of `(X, λ)` is the image `Z X` of the object `X`. -/
theorem left_eq_of_isCalabiYauImage (h : Z.IsCalabiYauImage X X') :
    X'.dual.pair.left = Z.obj X.dual.pair.left := by
  obtain ⟨ev', coev', cl', cr', evR', adj', hfd, εev, εR, -, rfl⟩ := h
  rfl

/-- The dual which an image of `(X, λ)` carries is the image `Z X^∨` of the dual of `X`. -/
theorem right_eq_of_isCalabiYauImage (h : Z.IsCalabiYauImage X X') :
    X'.dual.pair.right = Z.obj X.dual.pair.right := by
  obtain ⟨ev', coev', cl', cr', evR', adj', hfd, εev, εR, -, rfl⟩ := h
  rfl

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

variable {N : SymMonBicat.{w₁, v₁, u₁}} {N' : SymMonBicat.{w₂, v₂, u₂}}
  {W : SymmetricMonoidalHomomorphism N N'} {Y : N.CalabiYauObject} {Y' Y'' : N'.CalabiYauObject}

/-- Under every symmetric monoidal homomorphism every Calabi–Yau object has an image, and the
object of this image is the value of the homomorphism at its object. -/
theorem exists_image_of_calabiYauObject (W : SymmetricMonoidalHomomorphism N N')
    (Y : N.CalabiYauObject) :
    ∃ Y', W.IsCalabiYauImage Y Y' ∧ Y'.dual.pair.left = W.obj Y.dual.pair.left := by
  obtain ⟨Y', h⟩ := W.exists_isCalabiYauImage Y
  refine ⟨Y', h, ?_⟩
  obtain ⟨ev', coev', cl', cr', evR', adj', hfd, εev, εR, -, rfl⟩ := h
  rfl

/-- Under every symmetric monoidal homomorphism, two images of one Calabi–Yau object have the
same underlying object and its identity is a 1-morphism of Calabi–Yau objects between them. -/
theorem exists_isCompatible_of_isCalabiYauImage (h' : W.IsCalabiYauImage Y Y')
    (h'' : W.IsCalabiYauImage Y Y'') :
    ∃ e : Y'.dual.pair.left = Y''.dual.pair.left, Y'.IsCompatible Y'' (eqToHom e) :=
  h'.exists_isCompatible h''

/-- Under every symmetric monoidal homomorphism, two images of one Calabi–Yau object with the
same duality data are equal: the trivialisation of an image is determined by these data. -/
theorem eq_of_isCalabiYauImage (h' : W.IsCalabiYauImage Y Y') (h'' : W.IsCalabiYauImage Y Y'')
    (hd : Y'.dual = Y''.dual) : Y' = Y'' :=
  h'.eq_of_dual_eq h'' hd

/-- The comparison of Serre automorphisms is natural in the images of the two 1-cells: changing
them by invertible 2-cells `φ`, `ψ` composes it with the 2-cell that `φ` and `ψ` induce between
the two Serre composites of the target. -/
theorem serreSquarePasting_natural {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂}
    [Bicategory.{w₂, v₂} B'] {C : MonoidalBicategory B} {C' : MonoidalBicategory B'}
    {Br : BraidedMonoidalBicategory C.toTensorAssociator C.pentagonator C.associahedron
      C.tensorUnit C.twoUnitors}
    {Br' : BraidedMonoidalBicategory C'.toTensorAssociator C'.pentagonator C'.associahedron
      C'.tensorUnit C'.twoUnitors}
    (H : BraidedMonoidalHomomorphismData Br Br') {X Y : B}
    (ev : C.tensorObj X Y ⟶ C.tensorUnit.unit) (evR : C.tensorUnit.unit ⟶ C.tensorObj X Y)
    {ev' ev'' : C'.tensorObj (H.obj X) (H.obj Y) ⟶ C'.tensorUnit.unit}
    {evR' evR'' : C'.tensorUnit.unit ⟶ C'.tensorObj (H.obj X) (H.obj Y)}
    (εev : ev' ≫ H.ι.hom ≅ H.χApp X Y ≫ H.map ev)
    (εR : evR' ≫ H.χApp X Y ≅ H.ι.hom ≫ H.map evR) (φ : ev'' ≅ ev') (ψ : evR'' ≅ evR') :
    TensorComparison.serreSquarePasting H.χ.hom H.ι.hom H.ω H.δ H.u ev evR ev'' evR''
        (whiskerRightIso φ H.ι.hom ≪≫ εev) (whiskerRightIso ψ (H.χApp X Y) ≪≫ εR) =
      TensorComparison.serreSquarePasting H.χ.hom H.ι.hom H.ω H.δ H.u ev evR ev' evR' εev εR ≪≫
        C'.serreMapIso Br' φ.symm ψ.symm :=
  H.serreSquarePasting_trans ev evR εev εR φ ψ

/-- The target of the comparison is the Serre automorphism of the image: of every dual pair on
`Z X`, `Z X^∨` with the evaluation `χ ≫ Z ev ≫ ι⁻¹` and the right adjoint `(ι ≫ Z evR) ≫ χ⁻¹`, in
particular of the image of the dual pair of `X` with the adjunction of the images. -/
theorem mapSerreAutomorphism_target (W : SymmetricMonoidalHomomorphism N N')
    (D : N.AdjointDualPair) :
    Nonempty (W.map D.serre ≅ SymMonBicat.AdjointDualPair.serre (C := N')
      ⟨W.mapDualPair D.pair, _, W.mapEvAdjunction D.adj⟩) :=
  ⟨TensorComparison.mapSerreAutomorphism W D⟩

/-- The comparison `Z S_X ≅ S_{Z X}` does not depend on the choices of the duality data of
`Z X`: for any evaluation `ev′` of `Z X` with a comparison `εev` to `Z ev` and any right adjoint
`evR′` with the mate comparison `εR`, there is one invertible 2-cell `φ : ev′ ≅ χ ≫ Z ev ≫ ι⁻¹`
under `εev`, and the pasting formed with `ev′`, `evR′` is the comparison followed by the 2-cell
that `φ` and its conjugate induce between the two Serre automorphisms. -/
theorem mapSerreAutomorphism_unique (W : SymmetricMonoidalHomomorphism N N')
    (D : N.AdjointDualPair)
    {ev' : N'.monoidal.tensorObj (W.obj D.pair.left) (W.obj D.pair.right) ⟶
      N'.monoidal.tensorUnit.unit}
    {evR' : N'.monoidal.tensorUnit.unit ⟶
      N'.monoidal.tensorObj (W.obj D.pair.left) (W.obj D.pair.right)}
    (adj' : ev' ⊣ evR')
    (εev : ev' ≫ W.ι.hom ≅ W.χApp D.pair.left D.pair.right ≫ W.map D.pair.ev)
    (εR : evR' ≫ W.χApp D.pair.left D.pair.right ≅ W.ι.hom ≫ W.map D.evR)
    (hm : mateEquiv adj' (W.toPseudofunctor.mapAdjunction D.adj) εev.inv = εR.hom) :
    ∃ φ : ev' ≅ W.mapEv D.pair.ev,
      εev = whiskerRightIso φ W.ι.hom ≪≫ W.mapEvSquare D.pair.ev ∧
      TensorComparison.serreSquarePasting W.χ.hom W.ι.hom W.ω W.δ W.u D.pair.ev D.evR ev' evR'
          εev εR =
        TensorComparison.mapSerreAutomorphism W D ≪≫
          N'.monoidal.serreMapIso N'.symmetric.toBraidedMonoidalBicategory φ.symm
            (conjugateIsoEquiv adj' (W.mapEvAdjunction D.adj) φ.symm).symm := by
  obtain ⟨χ, hχ⟩ := exists_whiskerRight_eq ⟨W.ι.inv, ⟨W.ι.unit⟩, ⟨W.ι.counit⟩⟩
    (εev.hom ≫ (W.mapEvSquare D.pair.ev).inv)
  have hi : IsIso (χ ▷ W.ι.hom) := by
    rw [hχ]
    infer_instance
  have : IsIso χ := isIso_of_isIso_whiskerRight W.ι.unit.symm χ
  let φ : ev' ≅ W.mapEv D.pair.ev := asIso χ
  have e₁ : εev = whiskerRightIso φ W.ι.hom ≪≫ W.mapEvSquare D.pair.ev := by
    ext
    simp [φ, hχ]
  refine ⟨φ, e₁, ?_⟩
  refine (congrArg₂ (TensorComparison.serreSquarePasting W.χ.hom W.ι.hom W.ω W.δ W.u D.pair.ev
    D.evR ev' evR') e₁ (Iso.ext ?_)).trans
    (W.toBraidedMonoidalHomomorphismData.serreSquarePasting_trans D.pair.ev D.evR
      (W.mapEvSquare D.pair.ev) _ φ (conjugateIsoEquiv adj' (W.mapEvAdjunction D.adj) φ.symm))
  rw [← hm, e₁]
  refine (conjugateEquiv_mateEquiv_vcomp adj' (W.mapEvAdjunction D.adj)
    (W.toPseudofunctor.mapAdjunction D.adj) φ.inv (W.mapEvSquare D.pair.ev).inv).trans ?_
  rw [W.mateEquiv_mapEvSquare D.adj]
  rfl

/-- The comparison is the one by which Calabi–Yau objects are carried along `W`: the object
`W X` with the images of the duality data and the trivialisation `c⁻¹ ≫ W λ`, for the comparison
`c`, is an image of `(X, λ)`, and no other Calabi–Yau object with these duality data is one. -/
theorem mapSerreAutomorphism_isImage (W : SymmetricMonoidalHomomorphism N N')
    (Y : N.CalabiYauObject)
    (t : SymMonBicat.AdjointDualPair.serre (C := N')
      ⟨W.mapDualPair Y.dual.pair, _, W.mapEvAdjunction Y.dual.adj⟩ ≅
        𝟙 (W.obj Y.dual.pair.left)) :
    W.IsCalabiYauImage Y ⟨⟨W.mapDualPair Y.dual.pair, _, W.mapEvAdjunction Y.dual.adj⟩,
        W.isFullyDualizableObject_obj Y.fullyDualizable, t⟩ ↔
      t = (TensorComparison.mapSerreAutomorphism W Y.dual).symm ≪≫ W.map₂Iso Y.triv ≪≫
        W.mapId _ := by
  have key : W.IsCalabiYauImage Y ⟨⟨W.mapDualPair Y.dual.pair, _, W.mapEvAdjunction Y.dual.adj⟩,
      W.isFullyDualizableObject_obj Y.fullyDualizable,
      (TensorComparison.mapSerreAutomorphism W Y.dual).symm ≪≫ W.map₂Iso Y.triv ≪≫ W.mapId _⟩ :=
    ⟨_, _, (W.mapDualPair Y.dual.pair).cuspLeft, (W.mapDualPair Y.dual.pair).cuspRight, _,
      W.mapEvAdjunction Y.dual.adj, W.isFullyDualizableObject_obj Y.fullyDualizable,
      W.mapEvSquare Y.dual.pair.ev,
      α_ _ _ _ ≪≫ whiskerLeftIso _
        (W.χ.appEquivalence (Y.dual.pair.left, Y.dual.pair.right)).counit ≪≫ ρ_ _,
      W.mateEquiv_mapEvSquare Y.dual.adj, rfl⟩
  refine ⟨fun h => ?_, ?_⟩
  · injection h.eq_of_dual_eq key rfl
  · rintro rfl
    exact key

/-- Images compose: an image under `W'` of an image of a Calabi–Yau object under `W` is an image of
this object under the composite of `W` and `W'`. -/
theorem isCalabiYauImage_comp {N'' : SymMonBicat.{w₃, v₃, u₃}}
    {W' : SymmetricMonoidalHomomorphism N' N''} {Z' : N''.CalabiYauObject}
    (h : W.IsCalabiYauImage Y Y') (h' : W'.IsCalabiYauImage Y' Z') :
    (W.comp W').IsCalabiYauImage Y Z' :=
  SerreComposite.isCalabiYauImage_comp h h'

/-- The comparisons of Serre automorphisms compose.  The image under `W'` of the comparison
`W S_X ≅ S_{W X}`, followed by the comparison `W' S_{W X} ≅ S_{W' W X}`, is the comparison of the
composite of `W` and `W'`, once the two evaluations of `W' W X` are identified. -/
theorem mapSerreAutomorphism_comp {N'' : SymMonBicat.{w₃, v₃, u₃}}
    (W : SymmetricMonoidalHomomorphism N N') (W' : SymmetricMonoidalHomomorphism N' N'')
    (D : N.AdjointDualPair) :
    let D' : N'.AdjointDualPair := ⟨W.mapDualPair D.pair, _, W.mapEvAdjunction D.adj⟩
    ∃ φ : W'.mapEv (W.mapEv D.pair.ev) ≅ (W.comp W').mapEv D.pair.ev,
      W'.map₂Iso (TensorComparison.mapSerreAutomorphism W D) ≪≫
          TensorComparison.mapSerreAutomorphism W' D' =
        TensorComparison.mapSerreAutomorphism (W.comp W') D ≪≫
          N''.monoidal.serreMapIso N''.symmetric.toBraidedMonoidalBicategory φ.symm
            (conjugateIsoEquiv (W'.mapEvAdjunction D'.adj) ((W.comp W').mapEvAdjunction D.adj)
              φ.symm).symm := by
  intro D'
  have hm : mateEquiv (W'.mapEvAdjunction D'.adj) ((W.comp W').toPseudofunctor.mapAdjunction D.adj)
      (pasteNat (W'.mapEvSquare D'.pair.ev) (W'.mapSquare (W.mapEvSquare D.pair.ev))).inv = _ :=
    (congrArg (fun A => mateEquiv (W'.mapEvAdjunction D'.adj) A _)
      (SerreComposite.mapAdjunction_comp _ _ _)).trans
      (SerreComposite.mateEquiv_pasteNat W'.toPseudofunctor (W'.mapEvAdjunction D'.adj)
        (W.mapEvAdjunction D.adj) _ (W'.mateEquiv_mapEvSquare D'.adj)
        (W.mateEquiv_mapEvSquare D.adj))
  obtain ⟨φ, -, h⟩ := mapSerreAutomorphism_unique (W.comp W') D (W'.mapEvAdjunction D'.adj) _ _ hm
  exact ⟨φ, (SerreComposite.serreSquarePasting_comp W W' _ _ _ _).symm.trans h⟩

/-- The inverse Serre automorphism is preserved as well.  For a left adjoint `evL ⊣ ev` of the
evaluation and a right adjoint of the coevaluation, the composite `T` formed with `evL` in place
of `evR` is inverse to `S_X`; the image `(ι ≫ Z evL) ≫ χ⁻¹` of `evL` is left adjoint to the image
of `ev`, the constraints of `Z` identify `Z T` with the composite formed with it, and this
composite is inverse to the Serre automorphism of `Z X`. -/
theorem mapSerreAutomorphism_inverse (W : SymmetricMonoidalHomomorphism N N')
    (D : N.AdjointDualPair)
    {evL : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorObj D.pair.left D.pair.right}
    (hL : evL ⊣ D.pair.ev)
    {coevR : N.monoidal.tensorObj D.pair.right D.pair.left ⟶ N.monoidal.tensorUnit.unit}
    (hc : D.pair.coev ⊣ coevR) :
    let evL' := (W.ι.hom ≫ W.map evL) ≫ W.χ.inv.app (D.pair.left, D.pair.right)
    let T := N.monoidal.serreComposite N.symmetric.toBraidedMonoidalBicategory evL D.pair.ev
    let T' := N'.monoidal.serreComposite N'.symmetric.toBraidedMonoidalBicategory evL'
      (W.mapEv D.pair.ev)
    let S' := SymMonBicat.AdjointDualPair.serre (C := N')
      ⟨W.mapDualPair D.pair, _, W.mapEvAdjunction D.adj⟩
    Nonempty (D.serre ≫ T ≅ 𝟙 _) ∧ Nonempty (T ≫ D.serre ≅ 𝟙 _) ∧
      Nonempty (evL' ⊣ W.mapEv D.pair.ev) ∧ Nonempty (W.map T ≅ T') ∧
      Nonempty (S' ≫ T' ≅ 𝟙 _) ∧ Nonempty (T' ≫ S' ≅ 𝟙 _) := by
  intro evL' T T' S'
  obtain ⟨T₀, ⟨c₀⟩, ⟨i₀⟩, ⟨j₀⟩⟩ := D.exists_inverse_of_leftAdjoint hc hL
  have hT : Nonempty (T₀ ≅ T) := by
    let := Ho.monoidalCategory N.monoidal
    let := Ho.symmetricCategory N
    let := Ho.exactPairing D.pair
    exact Ho.nonempty_iso_of_homMk_eq
      (SymmetricCategory.eq_of_coev_braiding_comp_whiskerRight_eq (R := ⟨D.pair.right⟩)
        (L := (⟨D.pair.left⟩ : Ho N.carrier)) (f := Ho.homMk T₀) (f' := Ho.homMk T)
        ((Ho.homMk_congr c₀).trans
          (SymmetricCategory.coev_braiding_comp_whiskerRight (R := ⟨D.pair.right⟩)
            (L := ⟨D.pair.left⟩) (Ho.homMk evL)).symm))
  obtain ⟨e⟩ := hT
  let i : D.serre ≫ T ≅ 𝟙 _ := whiskerLeftIso _ e.symm ≪≫ i₀
  let j : T ≫ D.serre ≅ 𝟙 _ := whiskerRightIso e.symm _ ≪≫ j₀
  let c := TensorComparison.mapSerreAutomorphism W D
  let d : W.map T ≅ T' :=
    TensorComparison.serreSquarePasting W.χ.hom W.ι.hom W.ω W.δ W.u D.pair.ev evL
      (W.mapEv D.pair.ev) evL' (W.mapEvSquare D.pair.ev)
      (α_ _ _ _ ≪≫ whiskerLeftIso _
        (W.χ.appEquivalence (D.pair.left, D.pair.right)).counit ≪≫ ρ_ _)
  exact ⟨⟨i⟩, ⟨j⟩, ⟨(W.ι.homAdj.comp (W.toPseudofunctor.mapAdjunction hL)).comp
      (W.χ.appEquivalence (D.pair.left, D.pair.right)).invAdj⟩, ⟨d⟩,
    ⟨whiskerRightIso c.symm _ ≪≫ whiskerLeftIso _ d.symm ≪≫ (W.mapComp _ _).symm ≪≫
      W.map₂Iso i ≪≫ W.mapId _⟩,
    ⟨whiskerRightIso d.symm _ ≪≫ whiskerLeftIso _ c.symm ≪≫ (W.mapComp _ _).symm ≪≫
      W.map₂Iso j ≪≫ W.mapId _⟩⟩

end General

/-! ### The identity homomorphism of every symmetric monoidal bicategory -/

section Identity

universe w v

/-- Under the identity homomorphism of a symmetric monoidal bicategory every Calabi–Yau object
is an image of itself.  The duality data of the image are those of the object; the evaluation
and its right adjoint are their own images through their unit squares `ev ≫ 𝟙 ≅ 𝟙 ≫ ev` and
`evR ≫ 𝟙 ≅ 𝟙 ≫ evR`, which are mates; and the comparison of Serre automorphisms formed with
these squares is the identity 2-cell, so that the trivialisation is its own image. -/
theorem isCalabiYauImage_idHom_self (M : SymMonBicat.{w, v, u}) (X : M.CalabiYauObject) :
    (SymMonBicat.idHom M).IsCalabiYauImage X X :=
  (SymMonBicat.isCalabiYauImage_idHom_iff_eq M X X rfl).2 rfl

/-- Under the identity homomorphism of a symmetric monoidal bicategory the only image of a
Calabi–Yau object on its own duality data is the object itself. -/
theorem isCalabiYauImage_idHom_iff_eq (M : SymMonBicat.{w, v, u}) (X X' : M.CalabiYauObject)
    (hd : X'.dual = X.dual) : (SymMonBicat.idHom M).IsCalabiYauImage X X' ↔ X' = X :=
  SymMonBicat.isCalabiYauImage_idHom_iff_eq M X X' hd

/-- Under the identity homomorphism of every symmetric monoidal bicategory the comparison of
Serre automorphisms, formed with the unit squares of any two 1-cells, is the identity 2-cell. -/
theorem serreSquarePasting_idHom_inv (M : SymMonBicat.{w, v, u}) {X Y : M}
    (ev : M.monoidal.tensorObj X Y ⟶ M.monoidal.tensorUnit.unit)
    (evR : M.monoidal.tensorUnit.unit ⟶ M.monoidal.tensorObj X Y) :
    (TensorComparison.serreSquarePasting (SymMonBicat.idHom M).χ.hom
      (SymMonBicat.idHom M).ι.hom (SymMonBicat.idHom M).ω (SymMonBicat.idHom M).δ
      (SymMonBicat.idHom M).u ev evR ev evR (idNat ev) (idNat evR)).inv = 𝟙 _ :=
  SymMonBicat.idHom_serreSquarePasting_inv M ev evR

/-- Under the identity homomorphism the comparison of Serre automorphisms is the canonical
2-cell between the Serre automorphisms formed with `ev`, `evR` and with their images
`𝟙 ≫ ev ≫ 𝟙`, `(𝟙 ≫ evR) ≫ 𝟙`: its composite with the 2-cell that the isomorphism of the two
evaluations induces is the identity. -/
theorem mapSerreAutomorphism_idHom (M : SymMonBicat.{w, v, u}) (D : M.AdjointDualPair) :
    ∃ φ : D.pair.ev ≅ (SymMonBicat.idHom M).mapEv D.pair.ev,
      (TensorComparison.mapSerreAutomorphism (SymMonBicat.idHom M) D ≪≫
        M.monoidal.serreMapIso M.symmetric.toBraidedMonoidalBicategory φ.symm
          (conjugateIsoEquiv D.adj ((SymMonBicat.idHom M).mapEvAdjunction D.adj) φ.symm).symm).inv =
        𝟙 _ := by
  obtain ⟨φ, -, h⟩ := mapSerreAutomorphism_unique (SymMonBicat.idHom M) D D.adj
    (idNat D.pair.ev) (idNat D.evR) (by
      rw [SymMonBicat.idHom_mapAdjunction]
      exact mateEquiv_leftUnitor_hom_rightUnitor_inv D.adj)
  exact ⟨φ, (congrArg Iso.inv h).symm.trans
    (SymMonBicat.idHom_serreSquarePasting_inv M D.pair.ev D.evR)⟩

end Identity

/-! ### Braided monoidal functors between symmetric monoidal categories -/

section Braided

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ u₁ v₂ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]

/-- For symmetric monoidal categories `C` and `D`, seen as symmetric monoidal bicategories with
identity 2-cells only, every Calabi–Yau object `(X, λ)` of `C` has an image under the symmetric
monoidal homomorphism of every braided monoidal functor `F : C ⥤ D`: the Calabi–Yau object
`mapCalabiYauObject F X` on `F X` with dual `F X^∨`. -/
theorem isCalabiYauImage_mapCalabiYauObject (F : C ⥤ D) [F.Braided]
    (X : (LocallyDiscrete.symMonBicat C).CalabiYauObject) :
    (LocallyDiscrete.symmetricMonoidalHomomorphism F).IsCalabiYauImage X
        (LocallyDiscrete.mapCalabiYauObject F X) ∧
      (LocallyDiscrete.mapCalabiYauObject F X).dual.pair.left = ⟨F.obj X.dual.pair.left.as⟩ ∧
      (LocallyDiscrete.mapCalabiYauObject F X).dual.pair.right = ⟨F.obj X.dual.pair.right.as⟩ :=
  ⟨LocallyDiscrete.isCalabiYauImage_mapCalabiYauObject F X, rfl, rfl⟩

/-- The evaluation of the image `mapCalabiYauObject F X` of a Calabi–Yau object under a braided
monoidal functor `F` with tensorator `μ` and unit `ε`, whose inverse is `η`: it is
`μ ≫ F ev ≫ η : F X ⊗ F X^∨ ⟶ 𝟙`, the image of the evaluation `ev` of `X`. -/
theorem isCalabiYauImage_mapCalabiYauObject_ev (F : C ⥤ D) [F.Braided]
    (X : (LocallyDiscrete.symMonBicat C).CalabiYauObject) :
    (LocallyDiscrete.symmetricMonoidalHomomorphism F).IsCalabiYauImage X
        (LocallyDiscrete.mapCalabiYauObject F X) ∧
      (LocallyDiscrete.mapCalabiYauObject F X).dual.pair.ev.as =
        μ F X.dual.pair.left.as X.dual.pair.right.as ≫ F.map X.dual.pair.ev.as ≫ η F :=
  ⟨LocallyDiscrete.isCalabiYauImage_mapCalabiYauObject F X, rfl⟩

/-- The right adjoint of the evaluation of the image `mapCalabiYauObject F X` of a Calabi–Yau
object under a braided monoidal functor `F` with unit `ε` and tensorator `μ`, whose inverse is
`δ`: it is `ε ≫ F evR ≫ δ : 𝟙 ⟶ F X ⊗ F X^∨`, the image of the right adjoint `evR` of the
evaluation of `X`. -/
theorem isCalabiYauImage_mapCalabiYauObject_evR (F : C ⥤ D) [F.Braided]
    (X : (LocallyDiscrete.symMonBicat C).CalabiYauObject) :
    (LocallyDiscrete.symmetricMonoidalHomomorphism F).IsCalabiYauImage X
        (LocallyDiscrete.mapCalabiYauObject F X) ∧
      (LocallyDiscrete.mapCalabiYauObject F X).dual.evR.as =
        ε F ≫ F.map X.dual.evR.as ≫ δ F X.dual.pair.left.as X.dual.pair.right.as :=
  ⟨LocallyDiscrete.isCalabiYauImage_mapCalabiYauObject F X, rfl⟩

/-- For a braided monoidal functor `F`, with identity 2-cells only, the comparison says that `F`
carries the Serre automorphism of `X` to the Serre automorphism of `F X` formed with the images of
the duality data, an equation of morphisms of `D`. -/
theorem mapSerreAutomorphism_braidedFunctor (F : C ⥤ D) [F.Braided]
    (A : (LocallyDiscrete.symMonBicat C).AdjointDualPair) :
    F.map A.serre.as = (LocallyDiscrete.mapAdjointDualPair F A).serre.as := by
  have h := Discrete.eq_of_hom (TensorComparison.mapSerreAutomorphism
    (LocallyDiscrete.symmetricMonoidalHomomorphism F) A).hom
  have e : (ε F ≫ F.map A.evR.as) ≫ δ F A.pair.left.as A.pair.right.as =
      ε F ≫ F.map A.evR.as ≫ δ F A.pair.left.as A.pair.right.as := Category.assoc _ _ _
  exact h.trans (congrArg (fun x => (MonoidalBicategory.serreComposite
    (LocallyDiscrete.symMonBicat D).monoidal
    (LocallyDiscrete.symMonBicat D).symmetric.toBraidedMonoidalBicategory
    (X := ⟨F.obj A.pair.left.as⟩) (Y := ⟨F.obj A.pair.right.as⟩) ⟨x⟩
    ((LocallyDiscrete.symmetricMonoidalHomomorphism F).mapEv A.pair.ev)).as) e)

/-- The unit object of `C`, a Calabi–Yau object with the unitor `𝟙 ⊗ 𝟙 ⟶ 𝟙` as evaluation, has
an image under the homomorphism of a braided monoidal functor `F : C ⥤ D`, and the object of
each of its images is `F 𝟙`. -/
theorem isCalabiYauImage_unitCalabiYauObject (F : C ⥤ D) [F.Braided] :
    (LocallyDiscrete.symmetricMonoidalHomomorphism F).IsCalabiYauImage
        (LocallyDiscrete.unitCalabiYauObject C)
        (LocallyDiscrete.mapCalabiYauObject F (LocallyDiscrete.unitCalabiYauObject C)) ∧
      ∀ X' : (LocallyDiscrete.symMonBicat D).CalabiYauObject,
        (LocallyDiscrete.symmetricMonoidalHomomorphism F).IsCalabiYauImage
          (LocallyDiscrete.unitCalabiYauObject C) X' → X'.dual.pair.left = ⟨F.obj (𝟙_ C)⟩ := by
  refine ⟨LocallyDiscrete.isCalabiYauImage_mapCalabiYauObject F _, fun X' h => ?_⟩
  obtain ⟨ev', coev', cl', cr', evR', adj', hfd, εev, εR, -, rfl⟩ := h
  rfl

/-- Representations: for a commutative ring `k` and a monoid `G`, every Calabi–Yau object of the
symmetric monoidal category of the actions of `G` on `k`-modules has an image under the
forgetful functor to the `k`-modules, a braided monoidal functor.  With identity 2-cells only,
these Calabi–Yau objects are invertible representations, not all dualizable ones: their
evaluations are isomorphisms. -/
theorem isCalabiYauImage_forget (k : Type u) [CommRing k] (G : Type u) [Monoid G]
    (X : (LocallyDiscrete.symMonBicat (Action (ModuleCat.{u} k) G)).CalabiYauObject) :
    (LocallyDiscrete.symmetricMonoidalHomomorphism
      (Action.forget (ModuleCat.{u} k) G)).IsCalabiYauImage X
        (LocallyDiscrete.mapCalabiYauObject (Action.forget (ModuleCat.{u} k) G) X) :=
  LocallyDiscrete.isCalabiYauImage_mapCalabiYauObject _ X

/-- The trivial representation of a monoid `G` on a commutative ring `k`, the unit object of the
actions of `G` on `k`-modules, is a Calabi–Yau object, and the object of each of its images
under the forgetful functor is the module `k`, the unit object of the `k`-modules. -/
theorem left_eq_of_isCalabiYauImage_forget_unit (k : Type u) [CommRing k] (G : Type u) [Monoid G]
    (X' : (LocallyDiscrete.symMonBicat (ModuleCat.{u} k)).CalabiYauObject)
    (h : (LocallyDiscrete.symmetricMonoidalHomomorphism
      (Action.forget (ModuleCat.{u} k) G)).IsCalabiYauImage
        (LocallyDiscrete.unitCalabiYauObject (Action (ModuleCat.{u} k) G)) X') :
    X'.dual.pair.left = ⟨𝟙_ (ModuleCat.{u} k)⟩ :=
  (isCalabiYauImage_unitCalabiYauObject (Action.forget (ModuleCat.{u} k) G)).2 X' h

end Braided

/-! ### The double delooping of `ℤ/4` -/

section DeloopFour

open DeloopFour

/-- In the double delooping of `ℤ/4`, for braided monoidal homomorphism data with cells
`ω = w`, `γ = g`, `δ = d` and `u = v`, the comparison of Serre automorphisms formed with
2-cells `εev` and `εR` has the value `-(u + εev + εR)`: the two occurrences of `ω` cancel, as
do those of `δ`, and the braiding constraint `u` and the two given 2-cells enter once each,
inverted. -/
theorem val_serreSquarePasting (p m y p' m' y' k w g d v : ZMod 4)
    {ev evR ev' evR' : (pt : Deloop) ⟶ pt} (εev : ev' ≫ 𝟙 pt ≅ 𝟙 pt ≫ ev)
    (εR : evR' ≫ 𝟙 pt ≅ 𝟙 pt ≫ evR) :
    val (TensorComparison.serreSquarePasting (C := monoidal p m) (C' := monoidal p' m')
      (braidedData p m y p' m' y' k w g d v).χ.hom (braidedData p m y p' m' y' k w g d v).ι.hom
      (braidedData p m y p' m' y' k w g d v).ω (braidedData p m y p' m' y' k w g d v).δ
      (braidedData p m y p' m' y' k w g d v).u (X := pt) (Y := pt)
      ev evR ev' evR' εev εR).hom = -(v + val εev.hom + val εR.hom) := by
  have core : ∀ k w d v x z : ZMod 4,
      val (TensorComparison.serreSquarePasting (C := monoidal 0 0) (C' := monoidal 0 0)
      (braidedData 0 0 0 0 0 0 k w 0 d v).χ.hom (braidedData 0 0 0 0 0 0 k w 0 d v).ι.hom
      (braidedData 0 0 0 0 0 0 k w 0 d v).ω (braidedData 0 0 0 0 0 0 k w 0 d v).δ
      (braidedData 0 0 0 0 0 0 k w 0 d v).u (X := pt) (Y := pt)
        (𝟙 pt) (𝟙 pt) (𝟙 pt) (𝟙 pt) (isoOf x) (isoOf z)).hom = -(v + x + z) := by
    decide +kernel
  have h₁ : εev = isoOf (val εev.hom) := iso_ext rfl
  have h₂ : εR = isoOf (val εR.hom) := iso_ext rfl
  rw [h₁, h₂]
  exact core k w d v _ _

/-- One value of the comparison of Serre automorphisms in the double delooping of `ℤ/4`: for
the data with `ω = 1`, `γ = 2`, `δ = 3`, `u = 1` and the 2-cells `εev = 1`, `εR = 2` it is
`-(1 + 1 + 2) = 0`. -/
theorem val_serreSquarePasting_example :
    val (TensorComparison.serreSquarePasting (C := monoidal 0 0) (C' := monoidal 0 0)
      (braidedData 0 0 1 0 0 0 1 1 2 3 1).χ.hom (braidedData 0 0 1 0 0 0 1 1 2 3 1).ι.hom
      (braidedData 0 0 1 0 0 0 1 1 2 3 1).ω (braidedData 0 0 1 0 0 0 1 1 2 3 1).δ
      (braidedData 0 0 1 0 0 0 1 1 2 3 1).u (X := pt) (Y := pt)
      (𝟙 pt) (𝟙 pt) (𝟙 pt) (𝟙 pt) (isoOf 1) (isoOf 2)).hom = 0 := by
  decide +kernel

/-- The comparison of Serre automorphisms is not an identity 2-cell in general: for the data
whose only non-zero cell is the braiding constraint `u = 1` and for identity 2-cells `εev`,
`εR`, it has the value `-1`. -/
theorem val_serreSquarePasting_braiding :
    val (TensorComparison.serreSquarePasting (C := monoidal 0 0) (C' := monoidal 0 0)
      (braidedData 0 0 0 0 0 0 1 0 0 0 1).χ.hom (braidedData 0 0 0 0 0 0 1 0 0 0 1).ι.hom
      (braidedData 0 0 0 0 0 0 1 0 0 0 1).ω (braidedData 0 0 0 0 0 0 1 0 0 0 1).δ
      (braidedData 0 0 0 0 0 0 1 0 0 0 1).u (X := pt) (Y := pt)
      (𝟙 pt) (𝟙 pt) (𝟙 pt) (𝟙 pt) (isoOf 0) (isoOf 0)).hom = 3 := by
  decide +kernel

/-- For adjunctions of units `n` and `n'` the comparison of Serre automorphisms does not depend on
the choice of the comparison `εev` of the evaluations when `εR` is its mate: whatever the value
`x` of `εev`, it is `-(v + k n - n')`, since the mate has the value `k n - x - n'`. -/
theorem val_serreSquarePasting_mate (p m y p' m' y' k w g d v n n' x x' : ZMod 4) :
    val (TensorComparison.serreSquarePasting (C := monoidal p m) (C' := monoidal p' m')
        (braidedData p m y p' m' y' k w g d v).χ.hom (braidedData p m y p' m' y' k w g d v).ι.hom
        (braidedData p m y p' m' y' k w g d v).ω (braidedData p m y p' m' y' k w g d v).δ
        (braidedData p m y p' m' y' k w g d v).u (X := pt) (Y := pt)
        (𝟙 pt) (𝟙 pt) (𝟙 pt) (𝟙 pt) (isoOf x) (isoOf (k * n - x - n'))).hom =
      val (TensorComparison.serreSquarePasting (C := monoidal p m) (C' := monoidal p' m')
        (braidedData p m y p' m' y' k w g d v).χ.hom (braidedData p m y p' m' y' k w g d v).ι.hom
        (braidedData p m y p' m' y' k w g d v).ω (braidedData p m y p' m' y' k w g d v).δ
        (braidedData p m y p' m' y' k w g d v).u (X := pt) (Y := pt)
        (𝟙 pt) (𝟙 pt) (𝟙 pt) (𝟙 pt) (isoOf x') (isoOf (k * n - x' - n'))).hom := by
  rw [val_serreSquarePasting, val_serreSquarePasting]
  simp only [val, isoOf]
  ring

/-- For the identity homomorphism of the double delooping of `ℤ/4`, with any structure
constants, the comparison of Serre automorphisms formed with 2-cells `εev` and `εR` has the
value `-(εev + εR)`; with identity 2-cells it is the identity. -/
theorem val_serreSquarePasting_idHom (p m y : ZMod 4)
    {ev evR ev' evR' : (pt : Deloop) ⟶ pt} (εev : ev' ≫ 𝟙 pt ≅ 𝟙 pt ≫ ev)
    (εR : evR' ≫ 𝟙 pt ≅ 𝟙 pt ≫ evR) :
    val (TensorComparison.serreSquarePasting (SymMonBicat.idHom (sym p m y)).χ.hom
      (SymMonBicat.idHom (sym p m y)).ι.hom (SymMonBicat.idHom (sym p m y)).ω
      (SymMonBicat.idHom (sym p m y)).δ (SymMonBicat.idHom (sym p m y)).u (X := pt) (Y := pt)
      ev evR ev' evR' εev εR).hom = -(0 + val εev.hom + val εR.hom) := by
  have core : ∀ x z : ZMod 4,
      val (TensorComparison.serreSquarePasting (SymMonBicat.idHom (sym 0 0 0)).χ.hom
        (SymMonBicat.idHom (sym 0 0 0)).ι.hom (SymMonBicat.idHom (sym 0 0 0)).ω
        (SymMonBicat.idHom (sym 0 0 0)).δ (SymMonBicat.idHom (sym 0 0 0)).u (X := pt) (Y := pt)
        (𝟙 pt) (𝟙 pt) (𝟙 pt) (𝟙 pt) (isoOf x) (isoOf z)).hom = -(0 + x + z) := by
    decide +kernel
  have h₁ : εev = isoOf (val εev.hom) := iso_ext rfl
  have h₂ : εR = isoOf (val εR.hom) := iso_ext rfl
  rw [h₁, h₂]
  exact core _ _

/-- The criterion behind the tests in the double delooping of `ℤ/4`.  Let `Z` be a symmetric
monoidal homomorphism between two of its structures which multiplies 2-cells by `k`, whose unit
constraint of identities is zero, and whose comparison of Serre automorphisms has the value
`-(u + εev + εR)`.  Then `(X′, λ′)` is an image of `(X, λ)` under `Z` exactly when
`λ′ + η′ = k (λ + η) + u`, where `η` and `η′` are the values of the units of the adjunctions
of the evaluations of `X` and of `X′`. -/
theorem isCalabiYauImage_deloop_iff {p m y p' m' y' : ZMod 4}
    (Z : SymmetricMonoidalHomomorphism (sym p m y) (sym p' m' y')) (k u : ZMod 4)
    (hcmp : ∀ {ev evR ev' evR' : (pt : Deloop) ⟶ pt} (εev : ev' ≫ 𝟙 pt ≅ 𝟙 pt ≫ ev)
      (εR : evR' ≫ 𝟙 pt ≅ 𝟙 pt ≫ evR),
      val (TensorComparison.serreSquarePasting Z.χ.hom Z.ι.hom Z.ω Z.δ Z.u (X := pt) (Y := pt)
        ev evR ev' evR' εev εR).hom = -(u + val εev.hom + val εR.hom))
    (hadj : ∀ {f g : (pt : Deloop) ⟶ pt} (adj : f ⊣ g),
      val (Z.toPseudofunctor.mapAdjunction adj).unit = k * val adj.unit)
    (hmap : ∀ {f g : (pt : Deloop) ⟶ pt} (t : f ⟶ g), val (Z.map₂ t) = k * val t)
    (hid : val (Z.mapId pt).hom = 0)
    (X : (sym p m y).CalabiYauObject) (X' : (sym p' m' y').CalabiYauObject) :
    Z.IsCalabiYauImage X X' ↔
      val X'.triv.hom + val X'.dual.adj.unit =
        k * (val X.triv.hom + val X.dual.adj.unit) + u := by
  constructor
  · rintro ⟨ev', coev', cl', cr', evR', adj', hfd, εev, εR, hmate, rfl⟩
    let U' : ZMod 4 := val adj'.unit
    let CU' : ZMod 4 := val adj'.counit
    let EI : ZMod 4 := val εev.inv
    let EH : ZMod 4 := val εev.hom
    let R : ZMod 4 := val εR.hom
    let AU : ZMod 4 := val (Z.toPseudofunctor.mapAdjunction X.dual.adj).unit
    let N : ZMod 4 := val X.dual.adj.unit
    let T : ZMod 4 := val X.triv.hom
    let ZT : ZMod 4 := val (Z.map₂ X.triv.hom)
    let I : ZMod 4 := val (Z.mapId pt).hom
    let CI : ZMod 4 := val (TensorComparison.serreSquarePasting Z.χ.hom Z.ι.hom Z.ω Z.δ Z.u
      X.dual.pair.ev X.dual.evR ev' evR' εev εR).inv
    let CH : ZMod 4 := val (TensorComparison.serreSquarePasting Z.χ.hom Z.ι.hom Z.ω Z.δ Z.u
      X.dual.pair.ev X.dual.evR ev' evR' εev εR).hom
    have e₀ : CH = -(u + EH + R) := hcmp εev εR
    have e₁ : R = AU + EI + CU' := (congrArg val hmate).symm.trans (val_mateEquiv _ _ _)
    have e₂ : CU' = -U' := val_counit adj'
    have e₃ : EI = -EH := val_inv εev
    have e₄ : AU = k * N := hadj X.dual.adj
    have e₅ : CI = -CH := val_inv _
    have e₆ : ZT = k * T := hmap X.triv.hom
    have e₇ : I = 0 := hid
    have goal' : CI + (ZT + I) + U' = k * (T + N) + u := by
      clear_value U' CU' EI EH R AU N T ZT I CI CH
      subst e₅ e₀ e₁ e₂ e₃ e₄ e₆ e₇
      ring
    exact goal'
  · intro h
    rw [eq_calabiYau X, eq_calabiYau X']
    generalize val X.dual.pair.cuspLeft.hom = a
    generalize val X.dual.pair.cuspRight.hom = b
    generalize val X'.dual.pair.cuspLeft.hom = a'
    generalize val X'.dual.pair.cuspRight.hom = b'
    generalize val X.dual.adj.unit = n at h ⊢
    generalize val X.triv.hom = t at h ⊢
    generalize val X'.dual.adj.unit = n' at h ⊢
    generalize val X'.triv.hom = t' at h ⊢
    let AU : ZMod 4 := val (Z.toPseudofunctor.mapAdjunction (calabiYau p m y a b n t).dual.adj).unit
    have e₄ : AU = k * n := hadj (adjOf _ _ n)
    refine ⟨𝟙 pt, 𝟙 pt, isoOf a', isoOf b', 𝟙 pt, adjOf _ _ n', isFullyDualizableObject p' m' pt,
      isoOf 0, isoOf (k * n - n'), ?_, ?_⟩
    · refine (val_mateEquiv _ _ _).trans ?_
      have goal' : AU + -0 + -n' = k * n - n' := by
        clear_value AU
        subst e₄
        ring
      exact goal'
    · refine congrArg (SymMonBicat.CalabiYauObject.mk _ _) (iso_ext ?_)
      let CI : ZMod 4 := val (TensorComparison.serreSquarePasting Z.χ.hom Z.ι.hom Z.ω Z.δ Z.u
        (X := pt) (Y := pt) (𝟙 pt) (𝟙 pt) (𝟙 pt) (𝟙 pt) (isoOf 0) (isoOf (k * n - n'))).inv
      let CH : ZMod 4 := val (TensorComparison.serreSquarePasting Z.χ.hom Z.ι.hom Z.ω Z.δ Z.u
        (X := pt) (Y := pt) (𝟙 pt) (𝟙 pt) (𝟙 pt) (𝟙 pt) (isoOf 0) (isoOf (k * n - n'))).hom
      let ZT : ZMod 4 := val (Z.map₂ (calabiYau p m y a b n t).triv.hom)
      let I : ZMod 4 := val (Z.mapId pt).hom
      have e₀ : CH = -(u + 0 + (k * n - n')) := hcmp (isoOf 0) (isoOf (k * n - n'))
      have e₅ : CI = -CH := val_inv _
      have e₆ : ZT = k * t := hmap (calabiYau p m y a b n t).triv.hom
      have e₇ : I = 0 := hid
      have goal' : t' = CI + (ZT + I) := by
        clear_value CI CH ZT I
        obtain rfl : t' = k * (t + n) + u - n' := eq_sub_of_add_eq h
        subst e₅ e₀ e₆ e₇
        ring
      exact goal'

/-- In the double delooping of `ℤ/4`, under the symmetric monoidal homomorphism
`symHom p m y p' m' y' k g`, which multiplies 2-cells by `k` and has the braiding constraint
`u = k y - y' + (k p - p')`, a Calabi–Yau object `(X′, λ′)` is an image of `(X, λ)` exactly when
`λ′ + η′ = k (λ + η) + u`, where `η` and `η′` are the values of the units of the adjunctions
of the evaluations. -/
theorem isCalabiYauImage_symHom_iff (p m y p' m' y' k g : ZMod 4)
    (X : (sym p m y).CalabiYauObject) (X' : (sym p' m' y').CalabiYauObject) :
    (symHom p m y p' m' y' k g).IsCalabiYauImage X X' ↔
      val X'.triv.hom + val X'.dual.adj.unit =
        k * (val X.triv.hom + val X.dual.adj.unit) + (k * y - y' + (k * p - p')) :=
  isCalabiYauImage_deloop_iff (symHom p m y p' m' y' k g) k (k * y - y' + (k * p - p'))
    (fun εev εR => val_serreSquarePasting p m y p' m' y' k (k * p - p') g
      (k * p - p' - k * m + m' - g) (k * y - y' + (k * p - p')) εev εR)
    (fun adj => val_mapAdjunction_scale_unit k adj) (fun _ => rfl) rfl X X'

/-- The criterion for the Calabi–Yau objects `calabiYau … n t`, with adjunction of unit `n` and
trivialisation `t`: the image condition is `t' + n' = k (t + n) + u`, whatever the cusp
isomorphisms are. -/
theorem isCalabiYauImage_calabiYau_iff (p m y p' m' y' k g a b n t a' b' n' t' : ZMod 4) :
    (symHom p m y p' m' y' k g).IsCalabiYauImage (calabiYau p m y a b n t)
        (calabiYau p' m' y' a' b' n' t') ↔
      t' + n' = k * (t + n) + (k * y - y' + (k * p - p')) :=
  isCalabiYauImage_symHom_iff p m y p' m' y' k g _ _

/-- An image under a homomorphism whose cells are not zero: for `symHom 1 0 1 0 0 0 1 3`, with
`ω = 1`, `γ = 3`, `δ = 2` and `u = 2`, the Calabi–Yau object with unit `1` and trivialisation
`2` has the image with unit `3` and trivialisation `2`. -/
theorem isCalabiYauImage_example :
    (symHom 1 0 1 0 0 0 1 3).IsCalabiYauImage (calabiYau 1 0 1 2 3 1 2)
      (calabiYau 0 0 0 1 1 3 2) :=
  (isCalabiYauImage_calabiYau_iff ..).2 (by decide)

/-- The trivialisation of the image is determined: with the trivialisation of the image
shifted by `c`, the object is an image exactly when `c = 0`. -/
theorem isCalabiYauImage_shift_iff (p m y p' m' y' k g a b n t a' b' n' c : ZMod 4) :
    (symHom p m y p' m' y' k g).IsCalabiYauImage (calabiYau p m y a b n t)
        (calabiYau p' m' y' a' b' n' (k * (t + n) + (k * y - y' + (k * p - p')) - n' + c)) ↔
      c = 0 := by
  rw [isCalabiYauImage_calabiYau_iff]
  constructor
  · intro h
    have h' : k * (t + n) + (k * y - y' + (k * p - p')) - n' + c + n' =
        k * (t + n) + (k * y - y' + (k * p - p')) + c := by
      ring
    exact add_left_cancel ((h'.symm.trans h).trans (add_zero _).symm)
  · rintro rfl
    ring

/-- The image sees the image of the trivialisation: under `symHom 0 0 0 0 0 0 k 0`, all of
whose constraint cells are zero, the Calabi–Yau object with trivialisation `t` and unit `0`
has the image with trivialisation `k t`, and for `k = -1` and `t = 1` not the one with
trivialisation `t`. -/
theorem isCalabiYauImage_scale (k t : ZMod 4) :
    (symHom 0 0 0 0 0 0 k 0).IsCalabiYauImage (calabiYau 0 0 0 0 0 0 t)
        (calabiYau 0 0 0 0 0 0 (k * t)) ∧
      ¬ (symHom 0 0 0 0 0 0 3 0).IsCalabiYauImage (calabiYau 0 0 0 0 0 0 1)
        (calabiYau 0 0 0 0 0 0 1) :=
  ⟨(isCalabiYauImage_calabiYau_iff ..).2 (by ring),
    fun h => absurd ((isCalabiYauImage_calabiYau_iff ..).1 h) (by decide)⟩

/-- The image sees the braiding constraint of the homomorphism: under `symHom 0 0 1 0 0 0 1 0`,
which is the identity on 2-cells and whose only non-zero cell is `u = 1`, the Calabi–Yau
object with trivialisation `t` has the image with trivialisation `t + 1` and not the one with
trivialisation `t`, for the same duality data. -/
theorem isCalabiYauImage_braiding (a b n t : ZMod 4) :
    (symHom 0 0 1 0 0 0 1 0).IsCalabiYauImage (calabiYau 0 0 1 a b n t)
        (calabiYau 0 0 0 a b n (t + 1)) ∧
      ¬ (symHom 0 0 1 0 0 0 1 0).IsCalabiYauImage (calabiYau 0 0 1 a b n t)
        (calabiYau 0 0 0 a b n t) := by
  have key : ∀ n t : ZMod 4, ¬ t + n = 1 * (t + n) + (1 * 1 - 0 + (1 * 0 - 0)) := by decide
  exact ⟨(isCalabiYauImage_calabiYau_iff ..).2 (by ring),
    fun h => key n t ((isCalabiYauImage_calabiYau_iff ..).1 h)⟩

/-- The image sees the hexagonators of the target with their sign: under
`symHom 0 0 0 0 0 1 1 0`, the identity on 2-cells from `sym 0 0 0`, with zero structure cells,
to `sym 0 0 1`, with hexagonators `R = S = 1`, whose only non-zero cell is `u = -1`, the
Calabi–Yau object with trivialisation `t` has the image with trivialisation `t - 1` and not the
one with trivialisation `t + 1`, for the same duality data. -/
theorem isCalabiYauImage_braiding_target (a b n t : ZMod 4) :
    (symHom 0 0 0 0 0 1 1 0).IsCalabiYauImage (calabiYau 0 0 0 a b n t)
        (calabiYau 0 0 1 a b n (t - 1)) ∧
      ¬ (symHom 0 0 0 0 0 1 1 0).IsCalabiYauImage (calabiYau 0 0 0 a b n t)
        (calabiYau 0 0 1 a b n (t + 1)) := by
  have key : ∀ n t : ZMod 4, ¬ t + 1 + n = 1 * (t + n) + (1 * 0 - 1 + (1 * 0 - 0)) := by decide
  exact ⟨(isCalabiYauImage_calabiYau_iff ..).2 (by ring),
    fun h => key n t ((isCalabiYauImage_calabiYau_iff ..).1 h)⟩

/-- The image sees the pentagonator of the target with its sign: under
`symHom 0 0 0 1 0 0 1 0`, the identity on 2-cells from `sym 0 0 0`, with zero structure cells,
to `sym 1 0 0`, with pentagonator `π = 1` (and with it `λ⁻¹ = ρ⁻¹ = 1` and `R = 2`), whose cells are
`ω = δ = u = -1`, the Calabi–Yau object with trivialisation `t` has the image with
trivialisation `t - 1` and not the one with trivialisation `t + 1`, for the same duality
data. -/
theorem isCalabiYauImage_pentagonator_target (a b n t : ZMod 4) :
    (symHom 0 0 0 1 0 0 1 0).IsCalabiYauImage (calabiYau 0 0 0 a b n t)
        (calabiYau 1 0 0 a b n (t - 1)) ∧
      ¬ (symHom 0 0 0 1 0 0 1 0).IsCalabiYauImage (calabiYau 0 0 0 a b n t)
        (calabiYau 1 0 0 a b n (t + 1)) := by
  have key : ∀ n t : ZMod 4, ¬ t + 1 + n = 1 * (t + n) + (1 * 0 - 0 + (1 * 0 - 1)) := by decide
  exact ⟨(isCalabiYauImage_calabiYau_iff ..).2 (by ring),
    fun h => key n t ((isCalabiYauImage_calabiYau_iff ..).1 h)⟩

/-- The image sees the adjunctions: a change of the unit of the adjunction of the evaluation of
the image by `c` is made up for by the change of the trivialisation by `-c`. -/
theorem isCalabiYauImage_unit_shift (p m y a b n t c : ZMod 4) :
    (symHom p m y p m y 1 0).IsCalabiYauImage (calabiYau p m y a b n t)
      (calabiYau p m y a b (n + c) (t - c)) :=
  (isCalabiYauImage_calabiYau_iff ..).2 (by ring)

/-- Two images of one Calabi–Yau object with the same duality data are equal: the
trivialisation of an image is determined by its dual pair and its adjunction. -/
theorem eq_of_isCalabiYauImage_of_dual_eq (p m y p' m' y' k g : ZMod 4)
    {X : (sym p m y).CalabiYauObject} {X' X'' : (sym p' m' y').CalabiYauObject}
    (h' : (symHom p m y p' m' y' k g).IsCalabiYauImage X X')
    (h'' : (symHom p m y p' m' y' k g).IsCalabiYauImage X X'') (hd : X'.dual = X''.dual) :
    X' = X'' := by
  have e' := (isCalabiYauImage_symHom_iff ..).1 h'
  have e'' := (isCalabiYauImage_symHom_iff ..).1 h''
  obtain ⟨D', hfd', t'⟩ := X'
  obtain ⟨D'', hfd'', t''⟩ := X''
  obtain rfl : D' = D'' := hd
  exact congrArg (SymMonBicat.CalabiYauObject.mk _ _)
    (iso_ext (add_right_cancel (e'.trans e''.symm)))

/-- Every Calabi–Yau object has an image under `symHom`, on any duality data of the target:
any cusp isomorphisms and any adjunction of the evaluation. -/
theorem exists_isCalabiYauImage (p m y p' m' y' k g a' b' n' : ZMod 4)
    (X : (sym p m y).CalabiYauObject) :
    ∃ t' : ZMod 4, (symHom p m y p' m' y' k g).IsCalabiYauImage X
      (calabiYau p' m' y' a' b' n' t') :=
  ⟨k * (val X.triv.hom + val X.dual.adj.unit) + (k * y - y' + (k * p - p')) - n',
    (isCalabiYauImage_symHom_iff ..).2 (sub_add_cancel _ n')⟩

/-- Two images of one Calabi–Yau object are equivalent Calabi–Yau objects: every 1-cell
between them, in particular the identity, is compatible with their trivialisations, and every
1-cell of the double delooping is an equivalence.  So the image is determined up to the
1-morphisms of the bigroupoid of Calabi–Yau objects. -/
theorem isCompatible_of_isCalabiYauImage (p m y p' m' y' k g : ZMod 4)
    {X : (sym p m y).CalabiYauObject} {X' X'' : (sym p' m' y').CalabiYauObject}
    (h' : (symHom p m y p' m' y' k g).IsCalabiYauImage X X')
    (h'' : (symHom p m y p' m' y' k g).IsCalabiYauImage X X'')
    (f : X'.dual.pair.left ⟶ X''.dual.pair.left) : X'.IsCompatible X'' f :=
  (isCompatible_iff X' X'' f).2
    (((isCalabiYauImage_symHom_iff ..).1 h').trans ((isCalabiYauImage_symHom_iff ..).1 h'').symm)

/-- A Calabi–Yau object to which an image of `(X, λ)` has a 1-cell compatible with the
trivialisations is an image of `(X, λ)`: the images of one object form a whole class of
equivalent objects. -/
theorem isCalabiYauImage_of_isCompatible (p m y p' m' y' k g : ZMod 4)
    {X : (sym p m y).CalabiYauObject} {X' X'' : (sym p' m' y').CalabiYauObject}
    (h' : (symHom p m y p' m' y' k g).IsCalabiYauImage X X')
    {f : X'.dual.pair.left ⟶ X''.dual.pair.left} (hf : X'.IsCompatible X'' f) :
    (symHom p m y p' m' y' k g).IsCalabiYauImage X X'' :=
  (isCalabiYauImage_symHom_iff ..).2
    (((isCompatible_iff X' X'' f).1 hf).symm.trans ((isCalabiYauImage_symHom_iff ..).1 h'))

/-- Equivalent Calabi–Yau objects have the same images: if a 1-cell from `(X, λ)` to `(Y, μ)`
is compatible with the trivialisations, an image of `(Y, μ)` is an image of `(X, λ)`. -/
theorem isCalabiYauImage_of_isCompatible_source (p m y p' m' y' k g : ZMod 4)
    {X Y : (sym p m y).CalabiYauObject} {X' : (sym p' m' y').CalabiYauObject}
    {f : X.dual.pair.left ⟶ Y.dual.pair.left} (hf : X.IsCompatible Y f)
    (h : (symHom p m y p' m' y' k g).IsCalabiYauImage Y X') :
    (symHom p m y p' m' y' k g).IsCalabiYauImage X X' := by
  have e := (isCalabiYauImage_symHom_iff ..).1 h
  rw [← (isCompatible_iff X Y f).1 hf] at e
  exact (isCalabiYauImage_symHom_iff ..).2 e

/-- Under the identity homomorphism of the double delooping of `ℤ/4`, with any structure
constants, `(X′, λ′)` is an image of `(X, λ)` exactly when `λ′ + η′ = λ + η`. -/
theorem isCalabiYauImage_idHom_iff (p m y : ZMod 4) (X X' : (sym p m y).CalabiYauObject) :
    (SymMonBicat.idHom (sym p m y)).IsCalabiYauImage X X' ↔
      val X'.triv.hom + val X'.dual.adj.unit = val X.triv.hom + val X.dual.adj.unit := by
  have h := isCalabiYauImage_deloop_iff (SymMonBicat.idHom (sym p m y)) 1 0
    (val_serreSquarePasting_idHom p m y)
    (fun adj => (val_mapAdjunction_id_unit adj).trans (one_mul _).symm)
    (fun t => (one_mul (val t)).symm) rfl X X'
  rwa [one_mul, add_zero] at h

/-- Under the identity homomorphism of the double delooping of `ℤ/4` the images of `(X, λ)` are
the Calabi–Yau objects to which a 1-cell from `(X, λ)`, for instance the identity, is compatible
with the trivialisations. -/
theorem isCalabiYauImage_idHom_iff_isCompatible (p m y : ZMod 4)
    (X X' : (sym p m y).CalabiYauObject)
    (f : X.dual.pair.left ⟶ X'.dual.pair.left) :
    (SymMonBicat.idHom (sym p m y)).IsCalabiYauImage X X' ↔ X.IsCompatible X' f :=
  (isCalabiYauImage_idHom_iff p m y X X').trans (eq_comm.trans (isCompatible_iff X X' f).symm)

/-- Under the identity homomorphism a Calabi–Yau object is not an image of the object with the
same duality data and another trivialisation. -/
theorem not_isCalabiYauImage_idHom (p m y a b n : ZMod 4) :
    ¬ (SymMonBicat.idHom (sym p m y)).IsCalabiYauImage (calabiYau p m y a b n 0)
      (calabiYau p m y a b n 1) := fun h => by
  have h' : (1 : ZMod 4) + n = 0 + n := (isCalabiYauImage_idHom_iff ..).1 h
  exact absurd (add_right_cancel h') (by decide)

/-- In the double delooping of `ℤ/4` the comparison `Z S_X ≅ S_{Z X}` of `symHom` has the value
`-(u + k η - η′)`, for the braiding constraint `u` and the units `η`, `η′` of the adjunctions of
the evaluations of `X` and of its image: the image of the adjunction enters through the mate. -/
theorem val_mapSerreAutomorphism (p m y p' m' y' k g : ZMod 4)
    (D : (sym p m y).AdjointDualPair) :
    val (TensorComparison.mapSerreAutomorphism (symHom p m y p' m' y' k g) D).hom =
      -((k * y - y' + (k * p - p')) + k * val D.adj.unit -
        val ((symHom p m y p' m' y' k g).mapEvAdjunction D.adj).unit) := by
  obtain ⟨⟨l, r, ev, coev, cl, cr⟩, evR, adj⟩ := D
  let Z := symHom p m y p' m' y' k g
  let adj' := Z.mapEvAdjunction adj
  let εev := Z.mapEvSquare ev
  let εR : ((Z.ι.hom ≫ Z.map evR) ≫ Z.χ.inv.app (pt, pt)) ≫ Z.χApp pt pt ≅
      Z.ι.hom ≫ Z.map evR :=
    α_ _ _ _ ≪≫ whiskerLeftIso _ (Z.χ.appEquivalence (pt, pt)).counit ≪≫ ρ_ _
  have hm : mateEquiv adj' (Z.toPseudofunctor.mapAdjunction adj) εev.inv = εR.hom :=
    Z.mateEquiv_mapEvSquare adj
  have e₀ := val_serreSquarePasting p m y p' m' y' k (k * p - p') g
    (k * p - p' - k * m + m' - g) (k * y - y' + (k * p - p')) εev εR
  refine e₀.trans ?_
  let R : ZMod 4 := val εR.hom
  let AU : ZMod 4 := val (Z.toPseudofunctor.mapAdjunction adj).unit
  let EH : ZMod 4 := val εev.hom
  let EI : ZMod 4 := val εev.inv
  let CU' : ZMod 4 := val adj'.counit
  let U' : ZMod 4 := val adj'.unit
  let N : ZMod 4 := val adj.unit
  have e₁ : R = AU + EI + CU' := (congrArg val hm).symm.trans (val_mateEquiv _ _ _)
  have e₂ : CU' = -U' := val_counit adj'
  have e₃ : EI = -EH := val_inv εev
  have e₄ : AU = k * N := val_mapAdjunction_scale_unit k adj
  have goal' : -((k * y - y' + (k * p - p')) + EH + R) =
      -((k * y - y' + (k * p - p')) + k * N - U') := by
    clear_value R AU EH EI CU' U' N
    subst e₁ e₂ e₃ e₄
    ring
  exact goal'

/-- In closed form the comparison `Z S_X ≅ S_{Z X}` of `symHom` is minus the braiding constraint
`u = k y - y' + (k p - p')` at every dual pair and adjunction: the associativity and unit
constraints cancel, and the unit of the adjunction of the image is the image of the unit. -/
theorem val_mapSerreAutomorphism_closed (p m y p' m' y' k g : ZMod 4)
    (D : (sym p m y).AdjointDualPair) :
    val (TensorComparison.mapSerreAutomorphism (symHom p m y p' m' y' k g) D).hom =
      -(k * y - y' + (k * p - p')) := by
  obtain ⟨⟨l, r, ev, coev, cl, cr⟩, evR, adj⟩ := D
  have core : ∀ k n : ZMod 4,
      val ((symHom 0 0 0 0 0 0 k 0).mapEvAdjunction (X := pt) (Y := pt)
        (adjOf (𝟙 pt : pt ⟶ pt) (𝟙 pt) n)).unit = k * n := by
    decide +kernel
  have key : val ((symHom p m y p' m' y' k g).mapEvAdjunction adj).unit = k * val adj.unit := by
    rw [adj_eq_adjOf adj]
    exact core k (val adj.unit)
  rw [val_mapSerreAutomorphism, key]
  simp

/-- The comparison sees the braiding constraint: for the homomorphism `symHom 0 0 1 0 0 0 1 0`,
whose only non-zero cell is `u = 1`, it has the value `-1` at every choice of the unit of the
adjunction, although the homomorphism is the identity on 2-cells. -/
theorem val_mapSerreAutomorphism_example : ∀ n : ZMod 4,
    val (TensorComparison.mapSerreAutomorphism (symHom 0 0 1 0 0 0 1 0)
      (calabiYau 0 0 1 0 0 n 0).dual).hom = 3 := by
  intro n
  have key : ∀ n : ZMod 4,
      val ((symHom 0 0 1 0 0 0 1 0).mapEvAdjunction (calabiYau 0 0 1 0 0 n 0).dual.adj).unit =
        n := by
    decide +kernel
  rw [val_mapSerreAutomorphism, key]
  exact (by decide : ∀ n : ZMod 4, -((1 * 1 - 0 + (1 * 0 - 0)) + 1 * n - n) = 3) n

end DeloopFour

/-! ### Ordered groups -/

section Thin

open ThinModel

variable {P Q : Type u} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
  [AddCommGroup Q] [PartialOrder Q] [IsOrderedAddMonoid Q]

/-- In the thin bicategories of ordered commutative groups, under the homomorphism of a
monotone additive map `f`, a Calabi–Yau object is an image of `(X, λ)` exactly when its object
is the value of `f` at the object of `X`. -/
theorem isCalabiYauImage_thin_iff (f : P →+o Q) (X : (symMonBicat P).CalabiYauObject)
    (X' : (symMonBicat Q).CalabiYauObject) :
    (symHom f).IsCalabiYauImage X X' ↔ X'.dual.pair.left.as = f X.dual.pair.left.as := by
  constructor
  · rintro ⟨ev', coev', cl', cr', evR', adj', hfd, εev, εR, -, rfl⟩
    rfl
  · intro h
    have h₁ := left_add_right X.dual.pair
    have h₂ := left_add_right X'.dual.pair
    obtain ⟨⟨⟨⟨l⟩, ⟨r⟩, e, c, cl, cr⟩, eR, adj⟩, hfd, triv⟩ := X'
    have hl : l = f X.dual.pair.left.as := h
    have hr : r = f X.dual.pair.right.as := by
      have h₃ : l + r = 0 := h₂
      have h₄ : f X.dual.pair.left.as + f X.dual.pair.right.as = 0 := by
        rw [← map_add, h₁, map_zero]
      rw [hl] at h₃
      exact add_left_cancel (h₃.trans h₄.symm)
    subst hl hr
    exact ⟨e, c, cl, cr, eR, adj, hfd, thinIso _ _, thinIso _ _, Subsingleton.elim _ _,
      congrArg (SymMonBicat.CalabiYauObject.mk _ _) (iso_ext _ _)⟩

/-- The Calabi–Yau object on `a` has the Calabi–Yau object on `f a` as an image. -/
theorem isCalabiYauImage_thin_map (f : P →+o Q) (a : P) :
    (symHom f).IsCalabiYauImage (calabiYau P a) (calabiYau Q (f a)) :=
  (isCalabiYauImage_thin_iff f _ _).2 rfl

/-- Doubling `n ↦ n + n` on the integers, a monotone additive map. -/
def doubleInt : ℤ →+o ℤ where
  toFun n := n + n
  map_zero' := rfl
  map_add' a b := by omega
  monotone' a b h := by
    change a + a ≤ b + b
    omega

/-- Under doubling of the integers, the Calabi–Yau object on `a` has the Calabi–Yau object on
`b` as an image exactly when `b = a + a`: the one on `3` goes to the one on `6`. -/
theorem isCalabiYauImage_doubleInt_iff (a b : ℤ) :
    (symHom doubleInt).IsCalabiYauImage (calabiYau ℤ a) (calabiYau ℤ b) ↔ b = a + a :=
  isCalabiYauImage_thin_iff doubleInt _ _

/-- Under doubling of the integers, the Calabi–Yau object on `6` is an image of the one on `3`,
and the one on `5` is not. -/
theorem isCalabiYauImage_doubleInt_three :
    (symHom doubleInt).IsCalabiYauImage (calabiYau ℤ 3) (calabiYau ℤ 6) ∧
      ¬ (symHom doubleInt).IsCalabiYauImage (calabiYau ℤ 3) (calabiYau ℤ 5) :=
  ⟨(isCalabiYauImage_doubleInt_iff 3 6).2 rfl,
    fun h => absurd ((isCalabiYauImage_doubleInt_iff 3 5).1 h) (by decide)⟩

end Thin

/-! ### Commutative separable Frobenius algebras -/

section Frobenius

open Morita Morita.Alg2 FurtherTheory
open scoped TensorProduct

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]

/-- In the Morita bicategory, for the Calabi–Yau objects of the units of a commutative separable
Frobenius algebra, the one of `v` is an image of the one of `u` under the identity homomorphism
exactly when `v = u`. -/
theorem isCalabiYauImage_frobenius_iff (F : FrobeniusForm k A) (u v : Aˣ) :
    (SymMonBicat.idHom (Morita.Alg2.symMonBicat k)).IsCalabiYauImage (F.calabiYau u)
        (F.calabiYau v) ↔ v = u :=
  (SymMonBicat.isCalabiYauImage_idHom_iff_eq (Morita.Alg2.symMonBicat k) (F.calabiYau u)
    (F.calabiYau v) rfl).trans F.calabiYau_injective.eq_iff

/-- The algebra `k^n`, for two indices `i ≠ j`, gives Calabi–Yau objects whose
evaluation is not an equivalence, so that they are not invertible, and each is an image of
itself. -/
theorem isCalabiYauImage_pi_not_invertible [Nontrivial k] {n : ℕ}
    {i j : Fin n} (h : i ≠ j) (u : (Fin n → k)ˣ) :
    ¬ IsEquivalence ((piForm k n).calabiYau u).dual.pair.ev ∧
      (SymMonBicat.idHom (Morita.Alg2.symMonBicat k)).IsCalabiYauImage ((piForm k n).calabiYau u)
        ((piForm k n).calabiYau u) :=
  ⟨not_isEquivalence_multEv_pi h, (isCalabiYauImage_frobenius_iff (piForm k n) u u).2 rfl⟩

/-- Over the rationals, on the non-invertible object `ℚ × ℚ` the image sees the trivialisation:
the object whose trivialisation is multiplication by `-1` is not an image of the one whose
trivialisation is the identity. -/
theorem not_isCalabiYauImage_rat_prod :
    ¬ IsEquivalence ((piForm ℚ 2).calabiYau 1).dual.pair.ev ∧
      ¬ (SymMonBicat.idHom (Morita.Alg2.symMonBicat ℚ)).IsCalabiYauImage
        ((piForm ℚ 2).calabiYau 1) ((piForm ℚ 2).calabiYau (-1)) := by
  refine ⟨not_isEquivalence_multEv_pi (i := 0) (j := 1) (by decide), fun h => ?_⟩
  have h' := congrArg (fun u : (Fin 2 → ℚ)ˣ => (u : Fin 2 → ℚ) 0)
    ((isCalabiYauImage_frobenius_iff _ _ _).1 h)
  norm_num at h'

/-- On the Morita bicategory, at the non-invertible algebra `ℚ × ℚ`, whose Serre automorphism is
a bimodule, the comparison of the identity homomorphism is the identity, once the two evaluations
`ev` and `𝟙 ≫ ev ≫ 𝟙` are identified. -/
theorem mapSerreAutomorphism_rat_prod :
    ¬ IsEquivalence ((piForm ℚ 2).calabiYau 1).dual.pair.ev ∧
      ∃ φ : ((piForm ℚ 2).calabiYau 1).dual.pair.ev ≅
          (SymMonBicat.idHom (Morita.Alg2.symMonBicat ℚ)).mapEv
            ((piForm ℚ 2).calabiYau 1).dual.pair.ev,
        (TensorComparison.mapSerreAutomorphism (SymMonBicat.idHom (Morita.Alg2.symMonBicat ℚ))
            ((piForm ℚ 2).calabiYau 1).dual ≪≫
          (Morita.Alg2.symMonBicat ℚ).monoidal.serreMapIso
            (Morita.Alg2.symMonBicat ℚ).symmetric.toBraidedMonoidalBicategory φ.symm
            (conjugateIsoEquiv ((piForm ℚ 2).calabiYau 1).dual.adj
              ((SymMonBicat.idHom (Morita.Alg2.symMonBicat ℚ)).mapEvAdjunction
                ((piForm ℚ 2).calabiYau 1).dual.adj) φ.symm).symm).inv = 𝟙 _ :=
  ⟨not_isEquivalence_multEv_pi (i := 0) (j := 1) (by decide),
    mapSerreAutomorphism_idHom (Morita.Alg2.symMonBicat ℚ) ((piForm ℚ 2).calabiYau 1).dual⟩

/-- Let `K` be a commutative `k`-algebra.  Extension of scalars `A ↦ K ⊗ A` is a symmetric monoidal
homomorphism of Morita bicategories, and it carries the Calabi–Yau object of the algebra `A` and the
unit `u` to that of `K ⊗ A` and `1 ⊗ u`, and to none of another unit. -/
theorem isCalabiYauImage_extensionOfScalars_iff (K : Type u) [CommRing K] [Algebra k K]
    (F : FrobeniusForm k A) (u : Aˣ) (v : (K ⊗[k] A)ˣ) :
    (MoritaBaseChange.hom k K).IsCalabiYauImage (F.calabiYau u)
        ((MoritaBaseChange.frobeniusForm K F).calabiYau v) ↔ (v : K ⊗[k] A) = 1 ⊗ₜ[k] (u : A) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact congrArg Units.val ((MoritaBaseChange.frobeniusForm K F).calabiYau_injective
      (h.eq_of_dual_eq (MoritaBaseChange.isCalabiYauImage K F u) rfl))
  · rw [show v = MoritaBaseChange.unit K u from Units.ext h]
    exact MoritaBaseChange.isCalabiYauImage K F u

/-- Under extension of scalars the comparison `K ⊗ S_A ≅ S_{K ⊗ A}` carries the trivialisation of
the Serre automorphism of `A` to that of `K ⊗ A`, once the two evaluations of `K ⊗ A` are
identified. -/
theorem mapSerreAutomorphism_extensionOfScalars (K : Type u) [CommRing K] [Algebra k K]
    (F : FrobeniusForm k A) :
    let Z := MoritaBaseChange.hom k K
    let F' := MoritaBaseChange.frobeniusForm K F
    ∃ φ : F'.adjointDualPair.pair.ev ≅ Z.mapEv F.adjointDualPair.pair.ev,
      TensorComparison.mapSerreAutomorphism Z F.adjointDualPair ≪≫
          (Morita.Alg2.symMonBicat K).monoidal.serreMapIso
            (Morita.Alg2.symMonBicat K).symmetric.toBraidedMonoidalBicategory φ.symm
            (conjugateIsoEquiv F'.evAdjunction (Z.mapEvAdjunction F.evAdjunction) φ.symm).symm ≪≫
          F'.serreIso =
        Z.map₂Iso F.serreIso ≪≫ Z.mapId _ := by
  intro Z F'
  obtain ⟨φ, -, h⟩ := mapSerreAutomorphism_unique Z F.adjointDualPair (MoritaBaseChange.adjK K F)
    (MoritaBaseChange.evIso K A) (MoritaBaseChange.coevIso K A)
    (MoritaBaseChange.mateEquiv_evIso K F)
  exact ⟨φ, (Iso.trans_assoc _ _ _).symm.trans ((congrArg (· ≪≫ F'.serreIso) h.symm).trans
    (MoritaBaseChange.serreCell_trans_serreIsoK K A))⟩

/-- The evaluation of the real algebra `ℝ × ℝ` is not an equivalence.  The Calabi–Yau object of
`ℝ × ℝ` and the unit `(1, -1)` goes under extension of scalars to the complex numbers to that of
`ℂ ⊗ (ℝ × ℝ)` and `1 ⊗ (1, -1)`, and not to that of the unit `1`. -/
theorem isCalabiYauImage_complexification :
    let u : (Fin 2 → ℝ)ˣ := MulEquiv.piUnits.symm ![1, -1]
    let F' := MoritaBaseChange.frobeniusForm ℂ (piForm ℝ 2)
    ¬ IsEquivalence ((piForm ℝ 2).calabiYau u).dual.pair.ev ∧
      (MoritaBaseChange.hom ℝ ℂ).IsCalabiYauImage ((piForm ℝ 2).calabiYau u)
        (F'.calabiYau (MoritaBaseChange.unit ℂ u)) ∧
      ¬ (MoritaBaseChange.hom ℝ ℂ).IsCalabiYauImage ((piForm ℝ 2).calabiYau u)
        (F'.calabiYau 1) := by
  intro u F'
  refine ⟨not_isEquivalence_multEv_pi (i := 0) (j := 1) (by decide),
    (isCalabiYauImage_extensionOfScalars_iff ℂ (piForm ℝ 2) u _).2 rfl, fun h => ?_⟩
  have h' := congrArg (Algebra.TensorProduct.lift (Algebra.ofId ℂ ℂ)
    ((Algebra.ofId ℝ ℂ).comp (Pi.evalAlgHom ℝ (fun _ : Fin 2 => ℝ) 1)) fun _ _ => Commute.all _ _)
    ((isCalabiYauImage_extensionOfScalars_iff ℂ (piForm ℝ 2) u 1).1 h)
  have hu : (u : Fin 2 → ℝ) 1 = -1 := rfl
  rw [Algebra.TensorProduct.lift_tmul] at h'
  simp [hu, Algebra.ofId_apply] at h'
  norm_num at h'

end Frobenius

end CategoryTheory.Bicategory.CalabiYauImageSanity
