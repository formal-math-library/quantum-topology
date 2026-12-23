import Canon.Algebra.Category.CommAlgCat.RestrictScalars
import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# Products with a scheme after a change of the base ring

Let `K` be an algebra over `k`.  A scheme `X` over `k` has a base change `X_K`, a scheme over `K`.
For a `K`-algebra `A` the product of `X_K` with `Spec A` over `K` is that of `X` with `Spec A` over
`k`, naturally in `A`.

## Main definitions

* `ClassicalLanglands.fieldChange K X`: the base change of `X`.
* `ClassicalLanglands.productFieldChange K X A`: the isomorphism of products.

## Main results

* `ClassicalLanglands.productFieldChange_naturality`: it is natural in the algebra.
-/

noncomputable section

universe u v w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Limits Opposite

namespace CategoryTheory.Limits.pullback

variable {C : Type w} [Category.{v} C] [HasPullbacks C] {X Y Z T : C} (f : X ⟶ Z) (g : Y ⟶ Z)
  {t : T ⟶ Y} {s : T ⟶ Z} (h : t ≫ g = s)

/-- The pullback of `f` along `t ≫ g` is the pullback along `t` of its pullback along `g`. -/
def alongComp : pullback f s ≅ pullback (pullback.snd f g) t :=
  congrHom rfl h.symm ≪≫ (pullbackLeftPullbackSndIso f g t).symm

/-- The first projection of the iterated pullback. -/
@[reassoc]
theorem alongComp_hom_fst_fst : (alongComp f g h).hom ≫ fst _ _ ≫ fst f g = fst f s := by
  subst h
  simp [alongComp]

/-- The second projection of the iterated pullback. -/
@[reassoc]
theorem alongComp_hom_snd : (alongComp f g h).hom ≫ snd _ _ = snd f s := by
  subst h
  simp [alongComp]

/-- Two morphisms to the pullback agree if their parts do. -/
theorem hom_ext_of_snd {W : C} {a b : W ⟶ pullback (pullback.snd f g) t}
    (h₁ : a ≫ fst _ _ ≫ fst f g = b ≫ fst _ _ ≫ fst f g) (h₂ : a ≫ snd _ _ = b ≫ snd _ _) :
    a = b := by
  refine hom_ext (hom_ext (by simpa using h₁) ?_) h₂
  rw [Category.assoc, condition, reassoc_of% h₂, Category.assoc, condition]

end CategoryTheory.Limits.pullback

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] (K : Type u) [CommRing K] [Algebra k K]
  (X : Over (Spec (CommRingCat.of k)))

/-- The base change to `K` of a scheme over `k`. -/
def fieldChange : Over (Spec (CommRingCat.of K)) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj X

/-- The projection of the base change of a scheme. -/
def fieldChangeFst : (fieldChange K X).left ⟶ X.left :=
  pullback.fst _ _

variable (k) in
/-- The spectrum of a `K`-algebra, as a scheme over `k`. -/
abbrev scalarSpec (A : CommAlgCat.{u} K) : Over (Spec (CommRingCat.of k)) :=
  (algSpec (CommRingCat.of k)).obj (op ((CommAlgCat.restrictScalarsAlgebraMap k K).obj A))

variable (k) in
/-- The structure map over `k` of the spectrum of a `K`-algebra. -/
theorem algSpec_hom_comp (A : CommAlgCat.{u} K) :
    ((algSpec (CommRingCat.of K)).obj (op A)).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) =
      (scalarSpec k K A).hom :=
  (Spec.map_comp (CommRingCat.ofHom (algebraMap k K)) (CommRingCat.ofHom (algebraMap K A))).symm

/-- The product over `k` of `X` with the spectrum of a `K`-algebra is the product over `K` of its
base change. -/
def productFieldChange (A : CommAlgCat.{u} K) :
    (X ⊗ scalarSpec k K A).left ≅
      (fieldChange K X ⊗ (algSpec (CommRingCat.of K)).obj (op A)).left :=
  pullback.alongComp _ _ (algSpec_hom_comp k K A)

variable {A B : CommAlgCat.{u} K}

/-- The isomorphism of products respects the projections to `X`. -/
@[reassoc]
theorem productFieldChange_hom_fst :
    (productFieldChange K X A).hom ≫
        (fst (fieldChange K X) ((algSpec (CommRingCat.of K)).obj (op A))).left ≫
          fieldChangeFst K X =
      (fst X (scalarSpec k K A)).left :=
  pullback.alongComp_hom_fst_fst _ _ _

/-- The isomorphism of products respects the projections to the spectrum. -/
@[reassoc]
theorem productFieldChange_hom_snd :
    (productFieldChange K X A).hom ≫
        (snd (fieldChange K X) ((algSpec (CommRingCat.of K)).obj (op A))).left =
      (snd X (scalarSpec k K A)).left :=
  pullback.alongComp_hom_snd _ _ _

/-- The isomorphism of products is natural in the algebra. -/
@[reassoc]
theorem productFieldChange_naturality (f : A ⟶ B) :
    (productFieldChange K X B).hom ≫
        (fieldChange K X ◁ (algSpec (CommRingCat.of K)).map f.op).left =
      (X ◁ (algSpec (CommRingCat.of k)).map
        ((CommAlgCat.restrictScalarsAlgebraMap k K).map f).op).left ≫
          (productFieldChange K X A).hom := by
  let g := (algSpec (CommRingCat.of K)).map f.op
  let g' := (algSpec (CommRingCat.of k)).map ((CommAlgCat.restrictScalarsAlgebraMap k K).map f).op
  refine pullback.hom_ext_of_snd _ _ ?_ ?_
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ ((congrArg ((X ◁ g').left ≫ ·) (productFieldChange_hom_fst K X)).trans
      (Over.whiskerLeft_left_fst g')).symm
    exact (congrArg ((productFieldChange K X B).hom ≫ ·)
      (Over.whiskerLeft_left_fst_assoc (R := fieldChange K X) g _)).trans
        (productFieldChange_hom_fst K X)
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ ((congrArg ((X ◁ g').left ≫ ·) (productFieldChange_hom_snd K X)).trans
      (Over.whiskerLeft_left_snd g')).symm
    exact (congrArg ((productFieldChange K X B).hom ≫ ·)
      (Over.whiskerLeft_left_snd (R := fieldChange K X) g)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.left) (productFieldChange_hom_snd K X)))

end ClassicalLanglands

end
