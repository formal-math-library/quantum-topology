import Canon.AlgebraicTopology.SimplicialObject.TwoSidedBar
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

universe v u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

namespace CategoryTheory.Monad

variable (R : Type u) [CommRing R]

/-- The monad of finite affine `R`-combinations on `Type`: `S ↦ {f : S →₀ R | Σ f = 1}`, unit the
Dirac combination `s ↦ 1·s`, multiplication `Σ rᵢ (Σ sᵢⱼ xⱼ) ↦ Σ (rᵢ sᵢⱼ) xⱼ`.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Perrone, Notes on Category Theory, arXiv:1912.10642, Exercise 5.1.3; [BK72, §I.2].
Catalogue: ht-con-free-simplicial-r-module-monad-on-simplicial-sets. -/
noncomputable def affineCombination : Monad (Type u) where
  obj S := {f : S →₀ R // Finsupp.linearCombination R (fun _ ↦ (1 : R)) f = 1}
  map {S S'} g := ↾fun f ↦ ⟨Finsupp.mapDomain (g : S → S') f.1, by
    rw [Finsupp.linearCombination_mapDomain]; exact f.2⟩
  map_id _ := by ext f a; exact DFunLike.congr_fun Finsupp.mapDomain_id a
  map_comp g₁ g₂ := by
    ext f a
    exact DFunLike.congr_fun (Finsupp.mapDomain_comp (v := Subtype.val f) (f := (g₁ : _ → _))
      (g := (g₂ : _ → _))) a
  η :=
    { app S := ↾fun s ↦ ⟨Finsupp.single s 1, by rw [Finsupp.linearCombination_single, one_smul]⟩
      naturality _ _ g := by
        ext s a
        exact DFunLike.congr_fun (Finsupp.mapDomain_single (f := (g : _ → _)) (a := s)
          (b := (1 : R))).symm a }
  μ :=
    { app S := ↾fun F ↦ ⟨Finsupp.linearCombination R Subtype.val F.1, by
        rw [Finsupp.linearCombination_linearCombination]
        exact (congrArg (fun v ↦ Finsupp.linearCombination R v F.1) (funext fun b ↦ b.2)).trans
          F.2⟩
      naturality S S' g := by
        ext F a
        refine DFunLike.congr_fun ?_ a
        change Finsupp.linearCombination R Subtype.val (Finsupp.mapDomain _ F.1) =
          Finsupp.mapDomain (g : S → S') (Finsupp.linearCombination R Subtype.val F.1)
        rw [Finsupp.linearCombination_mapDomain]
        exact (Finsupp.apply_linearCombination R (Finsupp.lmapDomain R R g) Subtype.val F.1).symm }
  assoc S := by
    ext F a
    refine DFunLike.congr_fun ?_ a
    change Finsupp.linearCombination R Subtype.val (Finsupp.mapDomain _ F.1) =
      Finsupp.linearCombination R Subtype.val (Finsupp.linearCombination R Subtype.val F.1)
    rw [Finsupp.linearCombination_mapDomain]
    exact (Finsupp.linearCombination_linearCombination (R := R) (A := Subtype.val)
      (B := Subtype.val) (f := F.1)).symm
  left_unit S := by
    ext f a
    refine DFunLike.congr_fun ?_ a
    change Finsupp.linearCombination R Subtype.val (Finsupp.single f 1) = f.1
    rw [Finsupp.linearCombination_single, one_smul]
  right_unit S := by
    ext f a
    refine DFunLike.congr_fun ?_ a
    change Finsupp.linearCombination R Subtype.val (Finsupp.mapDomain _ f.1) = f.1
    rw [Finsupp.linearCombination_mapDomain]
    refine Eq.trans ?_ (Finsupp.sum_single f.1)
    rw [Finsupp.linearCombination_apply]
    exact congrArg f.1.sum (funext fun s ↦ funext fun r ↦ Finsupp.smul_single_one s r)

variable {C : Type u} [Category.{v} C] (T : Monad C) (X : C)

/-- The iterate `Tⁿ X`, with `T` applied on the outside: `T⁰ X = X`, `T^{n+1} X = T (Tⁿ X)`.
Original citation: Riehl, Categorical Homotopy Theory, p. 199-200.
See more: Bousfield, Cosimplicial resolutions and homotopy spectral sequences in model categories,
arXiv:math/0312531, §7.1; Riehl–Verity, Homotopy coherent adjunctions and the formal theory of
monads, arXiv:1310.8279.
Catalogue: ht-con-cosimplicial-resolution-associated-to-a-monad. -/
def powObj (n : ℕ) : C :=
  match n with
  | 0 => X
  | n + 1 => T.obj (powObj n)

/-- The coface `T^i η_{T^{n-i} X} : Tⁿ X ⟶ T^{n+1} X` inserting the unit at position `i`
(counted from the outside, `0 ≤ i ≤ n`).
Original citation: Riehl, Categorical Homotopy Theory, p. 199-200.
See more: Bousfield, Cosimplicial resolutions and homotopy spectral sequences in model categories,
arXiv:math/0312531, §7.1; Riehl–Verity, Homotopy coherent adjunctions and the formal theory of
monads, arXiv:1310.8279.
Catalogue: ht-con-cosimplicial-resolution-associated-to-a-monad. -/
def insertUnit (n i : ℕ) : T.powObj X n ⟶ T.powObj X (n + 1) :=
  match n, i with
  | n, 0 => T.η.app (T.powObj X n)
  | 0, _ + 1 => T.η.app X
  | n + 1, i + 1 => T.map (insertUnit n i)

/-- The codegeneracy `T^i μ_{T^{n-i} X} : T^{n+2} X ⟶ T^{n+1} X` multiplying at position `i`
(counted from the outside, `0 ≤ i ≤ n`).
Original citation: Riehl, Categorical Homotopy Theory, p. 199-200.
See more: Bousfield, Cosimplicial resolutions and homotopy spectral sequences in model categories,
arXiv:math/0312531, §7.1; Riehl–Verity, Homotopy coherent adjunctions and the formal theory of
monads, arXiv:1310.8279.
Catalogue: ht-con-cosimplicial-resolution-associated-to-a-monad. -/
def multiplyAt (n i : ℕ) : T.powObj X (n + 2) ⟶ T.powObj X (n + 1) :=
  match n, i with
  | n, 0 => T.μ.app (T.powObj X n)
  | 0, _ + 1 => T.μ.app X
  | n + 1, i + 1 => T.map (multiplyAt n i)

/-- The monad resolution `X → T^•X`: an augmented cosimplicial object with `(T^•X)ⁿ ≅ T^{n+1} X`,
augmented object `X`, coface `δ i` equal to `T^i η T^{n+1-i}`, codegeneracy `σ i` equal to
`T^i μ T^{n-i}` and augmentation `η_X : X ⟶ T X`; this is `X → TX ⇉ T²X ⋯`.
Original citation: Riehl, Categorical Homotopy Theory, p. 199-200.
See more: Bousfield, Cosimplicial resolutions and homotopy spectral sequences in model categories,
arXiv:math/0312531, §7.1; Riehl–Verity, Homotopy coherent adjunctions and the formal theory of
monads, arXiv:1310.8279.
Catalogue: ht-con-cosimplicial-resolution-associated-to-a-monad. -/
structure CosimplicialResolution where
  /-- The underlying augmented cosimplicial object `X → T^•X`. -/
  toAugmented : CosimplicialObject.Augmented C
  /-- The identification `(T^•X)ⁿ ≅ T^{n+1} X`. -/
  iso (n : ℕ) : toAugmented.right.obj ⦋n⦌ ≅ T.powObj X (n + 1)
  /-- The augmented object is `X`. -/
  isoLeft : toAugmented.left ≅ X
  /-- The cofaces are the whiskered units. -/
  δ_eq (n : ℕ) (i : Fin (n + 2)) :
    toAugmented.right.δ i = (iso n).hom ≫ T.insertUnit X (n + 1) i ≫ (iso (n + 1)).inv
  /-- The codegeneracies are the whiskered multiplications. -/
  σ_eq (n : ℕ) (i : Fin (n + 1)) :
    toAugmented.right.σ i = (iso (n + 1)).hom ≫ T.multiplyAt X n i ≫ (iso n).inv
  /-- Under `isoLeft` and `iso 0`, the augmentation is the unit `η_X`. -/
  hom_eq : toAugmented.hom.app ⦋0⦌ = isoLeft.hom ≫ T.η.app X ≫ (iso 0).inv

/-- The augmentation `η_X : X ⟶ (T^•X)⁰ ≅ T X` of the monad resolution.
Original citation: Riehl, Categorical Homotopy Theory, p. 199-200.
See more: Bousfield, Cosimplicial resolutions and homotopy spectral sequences in model categories,
arXiv:math/0312531, §7.1; Riehl–Verity, Homotopy coherent adjunctions and the formal theory of
monads, arXiv:1310.8279.
Catalogue: ht-con-cosimplicial-resolution-associated-to-a-monad. -/
def CosimplicialResolution.augmentation {T : Monad C} {X : C} (Y : T.CosimplicialResolution X) :
    X ⟶ Y.toAugmented.right.obj ⦋0⦌ :=
  T.η.app X ≫ (Y.iso 0).inv

end CategoryTheory.Monad

namespace SSet

variable (R : Type u) [CommRing R]

/-- The Bousfield–Kan monad `X ↦ RX` on simplicial sets: affine `R`-combinations of simplices,
levelwise.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Perrone, Notes on Category Theory, arXiv:1912.10642, Exercise 5.1.3; [BK72, §I.2].
Catalogue: ht-con-free-simplicial-r-module-monad-on-simplicial-sets. -/
noncomputable def bousfieldKanMonad : Monad SSet.{u} where
  toFunctor := (Functor.whiskeringRight _ _ _).obj (Monad.affineCombination R).toFunctor
  η :=
    { app X := Functor.whiskerLeft X (Monad.affineCombination R).η
      naturality _ _ f :=
        NatTrans.ext <| funext fun n ↦ (Monad.affineCombination R).η.naturality (f.app n) }
  μ :=
    { app X := Functor.whiskerLeft X (Monad.affineCombination R).μ
      naturality _ _ f :=
        NatTrans.ext <| funext fun n ↦ (Monad.affineCombination R).μ.naturality (f.app n) }
  assoc X := NatTrans.ext <| funext fun n ↦ (Monad.affineCombination R).assoc (X.obj n)
  left_unit X := NatTrans.ext <| funext fun n ↦ (Monad.affineCombination R).left_unit (X.obj n)
  right_unit X := NatTrans.ext <| funext fun n ↦ (Monad.affineCombination R).right_unit (X.obj n)

/-- The free simplicial `R`-module `R ⊗ X`: the free `R`-module functor applied levelwise.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Perrone, Notes on Category Theory, arXiv:1912.10642, Exercise 5.1.3; [BK72, §I.2].
Catalogue: ht-con-free-simplicial-r-module-monad-on-simplicial-sets. -/
noncomputable def freeSimplicialModule : SSet.{u} ⥤ SimplicialObject (ModuleCat.{u} R) :=
  (Functor.whiskeringRight _ _ _).obj (ModuleCat.free R)

/-- The reduced free simplicial module `R ⊗ X / R ⊗ ∗` of a simplicial set based at `x`.
Original citation: Riehl, Categorical Homotopy Theory, p. 199.
See more: Radulescu-Banu, Cofibrance and Completion, arXiv:math/0612203, Introduction.
Catalogue: ht-def-reduced-homology-with-coefficients-in-r. -/
noncomputable def reducedFreeSimplicialModule (X : SSet.{u}) (x : X _⦋0⦌) :
    SimplicialObject (ModuleCat.{u} R) :=
  cokernel ((freeSimplicialModule R).map (yonedaEquiv.symm x))

/-- Reduced homology `H̃_n(X; R) = π_n (R ⊗ X / R ⊗ ∗)`, computed as the `n`-th homology of the
alternating face map (Moore) complex of the reduced free simplicial module.
Original citation: Riehl, Categorical Homotopy Theory, p. 199.
See more: Radulescu-Banu, Cofibrance and Completion, arXiv:math/0612203, Introduction.
Catalogue: ht-def-reduced-homology-with-coefficients-in-r. -/
noncomputable def reducedHomology (X : SSet.{u}) (x : X _⦋0⦌) (n : ℕ) : ModuleCat.{u} R :=
  ((AlgebraicTopology.alternatingFaceMapComplex _).obj
    (reducedFreeSimplicialModule R X x)).homology n

/-- The Bousfield–Kan `R`-completion `R_∞ X = Tot R^•X`: the totalization, for the cotensor
`(K, Y) ↦ Y^K` of `sSet`, of the monad resolution of `X` for `X ↦ RX`.
Original citation: Riehl, Categorical Homotopy Theory, Definition 14.4.7.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §11; Bousfield,
Cosimplicial resolutions and homotopy spectral sequences in model categories, arXiv:math/0312531.
Catalogue: ht-def-bousfield-kan-r-completion. -/
noncomputable def bousfieldKanCompletion {X : SSet.{u}}
    (Y : (bousfieldKanMonad R).CosimplicialResolution X) : SSet.{u} :=
  CosimplicialObject.totalization MonoidalClosed.internalHom Y.toAugmented.right

/-- The natural map `φ : X → R_∞ X = Tot R^•X` through which the augmentation factors: the lift to
the end of the wedge `n ↦ curry (Δⁿ × X → X → (R^•X)ⁿ)` given by the augmentation.
Original citation: Riehl, Categorical Homotopy Theory, Definition 14.4.7.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §11; Bousfield,
Cosimplicial resolutions and homotopy spectral sequences in model categories, arXiv:math/0312531.
Catalogue: ht-def-bousfield-kan-r-completion. -/
noncomputable def toBousfieldKanCompletion {X : SSet.{u}}
    (Y : (bousfieldKanMonad R).CosimplicialResolution X) : X ⟶ bousfieldKanCompletion R Y :=
  end_.lift (fun n ↦ MonoidalClosed.curry (CartesianMonoidalCategory.snd _ _ ≫
      Y.isoLeft.inv ≫ Y.toAugmented.hom.app n)) fun i j g ↦ by
    have h : 𝟙 _ ≫ _ = _ ≫ Y.toAugmented.right.map g := Y.toAugmented.hom.naturality g
    rw [Category.id_comp] at h
    have key : MonoidalClosed.curry (CartesianMonoidalCategory.snd (stdSimplex.obj i) X ≫
        Y.isoLeft.inv ≫ Y.toAugmented.hom.app i) ≫
          (ihom (stdSimplex.obj i)).map (Y.toAugmented.right.map g) =
        MonoidalClosed.curry (CartesianMonoidalCategory.snd (stdSimplex.obj j) X ≫
          Y.isoLeft.inv ≫ Y.toAugmented.hom.app j) ≫
          (MonoidalClosed.pre (SSet.stdSimplex.map g)).app (Y.toAugmented.right.obj j) := by
      refine (MonoidalClosed.curry_natural_right _ _).symm.trans
        (Eq.trans ?_ (MonoidalClosed.curry_pre_app _ _).symm)
      refine congrArg MonoidalClosed.curry ?_
      rw [CartesianMonoidalCategory.whiskerRight_snd_assoc, Category.assoc, Category.assoc, h]
    exact key

end SSet
