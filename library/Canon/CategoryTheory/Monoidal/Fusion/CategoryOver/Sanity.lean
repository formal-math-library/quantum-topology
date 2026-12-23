import Canon.CategoryTheory.Monoidal.Fusion.CategoryOver
import Canon.CategoryTheory.Monoidal.Fusion.SVec.Bundled
import Canon.Lemmas.CategoryTheory.SquareCancel
import Canon.Lemmas.PointedFusion.ChangeSign

noncomputable section

namespace FusionCategoryOverSymmetricTests

open CategoryTheory MonoidalCategory BraidedCategory Limits
open scoped PointedFusion.HMat PointedFusion.GMat

universe w v u v₁ u₁

section Projections

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E]
  [Preadditive E] [HasFiniteBiproducts E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear k E] [SymmetricCategory E]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsFusionCategory k C]

def centralFunctorOf (T : FusionCategoryOverSymmetric k E C) : CentralFunctor E C :=
  T.toCentralFunctor

theorem additive_composite (T : FusionCategoryOverSymmetric k E C) :
    (T.toFunctor ⋙ Center.forget C).Additive :=
  inferInstance

theorem linear_composite (T : FusionCategoryOverSymmetric k E C) :
    (T.toFunctor ⋙ Center.forget C).Linear k :=
  inferInstance

theorem toFusionCategoryOverSymmetric_obj [BraidedCategory C] (B : BraidedCategoryOver k E C)
    (X : E) : (Center.forget C).obj (B.toFusionCategoryOverSymmetric.toFunctor.obj X) =
      B.toFunctor.obj X :=
  rfl

end Projections

section Self

variable (k : Type w) [Field k] (E : Type u₁) [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E]

def selfOver : BraidedCategoryOver k E E where
  toFunctor := 𝟭 E
  obj_mem_mugerCenter := fun X Y => SymmetricCategory.symmetry X Y

end Self

section SVec

open PointedFusion

attribute [local instance] Abelian.hasFiniteBiproducts

def sVecOverSelf : FusionCategoryOverSymmetric ℂ SVecFD SVecFD :=
  (selfOver ℂ SVecFD).toFusionCategoryOverSymmetric

theorem sVecOverSelf_halfBraiding_odd :
    ((sVecOverSelf.toFunctor.obj SVecFD.odd).2.β SVecFD.odd).hom =
      -𝟙 (SVecFD.odd ⊗ SVecFD.odd) := by
  change (β_ SVecFD.odd SVecFD.odd).inv = _
  refine Iso.inv_ext ?_
  rw [SVecFD.braiding_odd]
  simp

theorem sVecOverSelf_halfBraiding_odd_ne_id :
    ((sVecOverSelf.toFunctor.obj SVecFD.odd).2.β SVecFD.odd).hom ≠
      𝟙 (SVecFD.odd ⊗ SVecFD.odd) := by
  rw [sVecOverSelf_halfBraiding_odd]
  intro h
  have h2 : (2 : ℂ) • 𝟙 (SVecFD.odd ⊗ SVecFD.odd) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    simp
  have h3 : 𝟙 (SVecFD.odd ⊗ SVecFD.odd) = 0 :=
    (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have h4 : SVecFD.oddSq.inv ≫ 𝟙 _ ≫ SVecFD.oddSq.hom = 𝟙 (𝟙_ SVecFD) := by simp
  rw [h3, zero_comp, comp_zero] at h4
  exact GMat.one_ne_zero_end (σ := superSign) 0 h4.symm

instance repZ2FDSymmetric : SymmetricCategory RepZ2FD where
  symmetry X Y := Subtype.ext (by
    rw [GMat.monodromy_val, GMat.id_val, HMat.id_eq_wperm]
    refine HMat.wperm_congr (fun _ => rfl) (fun p => ?_)
    have h : ∀ x y : ZMod 2, trivialSign.b x y * trivialSign.b y x = 1 := by decide
    simp only [GMat.bc]; exact_mod_cast h _ _)

def repZ2OverSelf : FusionCategoryOverSymmetric ℂ RepZ2FD RepZ2FD :=
  (selfOver ℂ RepZ2FD).toFusionCategoryOverSymmetric

theorem repZ2OverSelf_halfBraiding_odd :
    ((repZ2OverSelf.toFunctor.obj RepZ2FD.odd).2.β RepZ2FD.odd).hom =
      𝟙 (RepZ2FD.odd ⊗ RepZ2FD.odd) := by
  change (β_ RepZ2FD.odd RepZ2FD.odd).inv = _
  refine Iso.inv_ext ?_
  rw [RepZ2FD.braiding_odd]
  simp

end SVec

section BraidedCondition

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E]
  [Preadditive E] [HasFiniteBiproducts E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear k E] [SymmetricCategory E]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsFusionCategory k C]

/-- The central functor of a fusion category over `E` carries the symmetry of `E` to the
half-braidings: up to the tensor comparison maps, the image of `c_{X,Y}` is the inverse of the
half-braiding of `T(Y)` at the object under `T(X)`. -/
theorem tensorator_comp_map_braiding (T : FusionCategoryOverSymmetric k E C) (X Y : E) :
    letI := T.braided.toMonoidal
    (Functor.LaxMonoidal.μ T.toFunctor X Y).f ≫ (T.toFunctor.map (β_ X Y).hom).f =
      ((T.toFunctor.obj Y).2.β (T.toFunctor.obj X).1).inv ≫
        (Functor.LaxMonoidal.μ T.toFunctor Y X).f := by
  let _ : BraidedCategory (Center C) := reverseBraiding (Center C)
  let _ : T.toFunctor.Braided := T.braided
  have h := congrArg Center.Hom.f (Functor.Braided.braided (F := T.toFunctor) X Y)
  rw [Center.comp_f, Center.comp_f] at h
  refine h.trans ?_
  congr 1
  show inv ((T.toFunctor.obj Y).2.β (T.toFunctor.obj X).1).hom = _
  simp

/-- The image of `E` in the centre is a symmetric family: the half-braidings of `T(X)` and
`T(Y)` at each other compose to the identity, because `E` is symmetric. -/
theorem halfBraiding_comp_halfBraiding (T : FusionCategoryOverSymmetric k E C) (X Y : E) :
    ((T.toFunctor.obj X).2.β (T.toFunctor.obj Y).1).hom ≫
      ((T.toFunctor.obj Y).2.β (T.toFunctor.obj X).1).hom = 𝟙 _ := by
  let _ := T.braided.toMonoidal
  have h3 : (T.toFunctor.map (β_ X Y).hom).f ≫ (T.toFunctor.map (β_ Y X).hom).f = 𝟙 _ := by
    rw [← Center.comp_f, ← CategoryTheory.Functor.map_comp, SymmetricCategory.symmetry,
      CategoryTheory.Functor.map_id, Center.id_f]
  have hμ : IsIso (Functor.LaxMonoidal.μ T.toFunctor X Y).f :=
    inferInstanceAs (IsIso ((Center.forget C).map (Functor.LaxMonoidal.μ T.toFunctor X Y)))
  exact Iso.hom_comp_hom_eq_id_of_squares (Functor.LaxMonoidal.μ T.toFunctor X Y).f
    (Functor.LaxMonoidal.μ T.toFunctor Y X).f _ _ _ _ (tensorator_comp_map_braiding T X Y)
    (tensorator_comp_map_braiding T Y X) h3

/-- The functor `E → C` under a fusion category over `E` respects linear combinations. -/
theorem map_smul_add_f (T : FusionCategoryOverSymmetric k E C) {X Y : E} (r : k)
    (f g : X ⟶ Y) :
    (T.toFunctor.map (r • f + g)).f = r • (T.toFunctor.map f).f + (T.toFunctor.map g).f := by
  have h := (T.toFunctor ⋙ Center.forget C).map_add (f := r • f) (g := g)
  rw [(T.toFunctor ⋙ Center.forget C).map_smul] at h
  exact h

/-- If the self-symmetry of `X` is the scalar `c`, then the half-braiding of `T(X)` at the
object under `T(X)` has inverse the scalar `c`. Braidedness, additivity and linearity of the
central functor are all used. -/
theorem halfBraiding_inv_of_braiding_eq_smul (T : FusionCategoryOverSymmetric k E C) (X : E)
    (c : k) (hc : (β_ X X).hom = c • 𝟙 (X ⊗ X)) :
    ((T.toFunctor.obj X).2.β (T.toFunctor.obj X).1).inv = c • 𝟙 _ := by
  let _ := T.braided.toMonoidal
  have h2 : (T.toFunctor.map (β_ X X).hom).f = c • 𝟙 _ := by
    rw [hc]
    have e1 := (T.toFunctor ⋙ Center.forget C).map_smul c (𝟙 (X ⊗ X))
    rw [CategoryTheory.Functor.map_id] at e1
    exact e1
  have hμ : IsIso (Functor.LaxMonoidal.μ T.toFunctor X X).f :=
    inferInstanceAs (IsIso ((Center.forget C).map (Functor.LaxMonoidal.μ T.toFunctor X X)))
  exact eq_smul_id_of_comp_eq_comp (Functor.LaxMonoidal.μ T.toFunctor X X).f _ _ c h2
    (tensorator_comp_map_braiding T X X)

end BraidedCondition

section Parity

open PointedFusion

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusionCategory ℂ C]

/-- In every fusion category over super vector spaces the image of the odd line is a fermion
of the centre: its half-braiding at itself is `-1`. -/
theorem halfBraiding_odd_of_sVec (T : FusionCategoryOverSymmetric ℂ SVecFD C) :
    ((T.toFunctor.obj SVecFD.odd).2.β (T.toFunctor.obj SVecFD.odd).1).hom = -𝟙 _ := by
  have h := halfBraiding_inv_of_braiding_eq_smul T SVecFD.odd (-1)
    (by rw [SVecFD.braiding_odd, neg_one_smul])
  rw [neg_one_smul] at h
  rw [← cancel_mono ((T.toFunctor.obj SVecFD.odd).2.β (T.toFunctor.obj SVecFD.odd).1).inv,
    Iso.hom_inv_id, h, Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Category.id_comp]

/-- In every fusion category over `Rep(ℤ/2)` the image of the sign character is a boson of
the centre: its half-braiding at itself is the identity. -/
theorem halfBraiding_odd_of_repZ2 (T : FusionCategoryOverSymmetric ℂ RepZ2FD C) :
    ((T.toFunctor.obj RepZ2FD.odd).2.β (T.toFunctor.obj RepZ2FD.odd).1).hom = 𝟙 _ := by
  have h := halfBraiding_inv_of_braiding_eq_smul T RepZ2FD.odd 1
    (by rw [RepZ2FD.braiding_odd, one_smul])
  rw [one_smul] at h
  rw [← cancel_mono ((T.toFunctor.obj RepZ2FD.odd).2.β (T.toFunctor.obj RepZ2FD.odd).1).inv,
    Iso.hom_inv_id, h, Category.id_comp]

/-- Super vector spaces as a fusion category over themselves, in any way: the odd line goes
to a fermion. -/
theorem sVec_over_sVec_halfBraiding_odd (T : FusionCategoryOverSymmetric ℂ SVecFD SVecFD) :
    ((T.toFunctor.obj SVecFD.odd).2.β (T.toFunctor.obj SVecFD.odd).1).hom = -𝟙 _ :=
  halfBraiding_odd_of_sVec T

/-- The identity of the square of the odd line of super vector spaces is not its negative. -/
theorem id_odd_sq_ne_neg : 𝟙 (SVecFD.odd ⊗ SVecFD.odd) ≠ -𝟙 (SVecFD.odd ⊗ SVecFD.odd) := by
  intro h
  have h2 : (2 : ℂ) • 𝟙 (SVecFD.odd ⊗ SVecFD.odd) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    simp
  have h3 : 𝟙 (SVecFD.odd ⊗ SVecFD.odd) = 0 :=
    (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have h4 : SVecFD.oddSq.inv ≫ 𝟙 _ ≫ SVecFD.oddSq.hom = 𝟙 (𝟙_ SVecFD) := by simp
  rw [h3, zero_comp, comp_zero] at h4
  exact GMat.one_ne_zero_end (σ := superSign) 0 h4.symm

/-- A non-example: no structure of fusion category over `Rep(ℤ/2)` on super vector spaces
sends the sign character to the odd line with its canonical half-braiding. The functor that
keeps the graded vector space is monoidal, additive and linear, but the odd line is a fermion
and the image of the sign character must be a boson. -/
theorem toFunctor_obj_odd_ne (T : FusionCategoryOverSymmetric ℂ RepZ2FD SVecFD) :
    T.toFunctor.obj RepZ2FD.odd ≠ repZ2ToCenterSVec.obj RepZ2FD.odd := by
  intro h
  have h1 := halfBraiding_odd_of_repZ2 T
  rw [h] at h1
  have h2 : ((repZ2ToCenterSVec.obj RepZ2FD.odd).2.β (repZ2ToCenterSVec.obj RepZ2FD.odd).1).hom =
      -𝟙 (SVecFD.odd ⊗ SVecFD.odd) := by
    change (β_ SVecFD.odd SVecFD.odd).inv = _
    refine Iso.inv_ext ?_
    rw [SVecFD.braiding_odd]
    simp
  exact id_odd_sq_ne_neg (h1.symm.trans h2)

/-- The same non-example on the level of the braided condition: the monoidal functor
`repZ2ToCenterSVec` fails the square that a central functor satisfies
(`tensorator_comp_map_braiding`). -/
theorem repZ2ToCenterSVec_square_ne :
    (Functor.LaxMonoidal.μ repZ2ToCenterSVec RepZ2FD.odd RepZ2FD.odd).f ≫
        (repZ2ToCenterSVec.map (β_ RepZ2FD.odd RepZ2FD.odd).hom).f ≠
      ((repZ2ToCenterSVec.obj RepZ2FD.odd).2.β (repZ2ToCenterSVec.obj RepZ2FD.odd).1).inv ≫
        (Functor.LaxMonoidal.μ repZ2ToCenterSVec RepZ2FD.odd RepZ2FD.odd).f := by
  intro h
  refine repZ2ToCenterSVec_not_braided (Center.ext _ _ ?_)
  rw [Center.comp_f, Center.comp_f]
  refine h.trans ?_
  congr 1
  show _ = inv ((repZ2ToCenterSVec.obj RepZ2FD.odd).2.β (repZ2ToCenterSVec.obj RepZ2FD.odd).1).hom
  simp

end Parity

section Remark

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E]
  [Preadditive E] [HasFiniteBiproducts E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear k E] [SymmetricCategory E]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsFusionCategory k C]
  [BraidedCategory C]

/-- The central functor of Remark 4.17 is `T` on morphisms. -/
theorem toFusionCategoryOverSymmetric_map_f (B : BraidedCategoryOver k E C) {X Y : E}
    (f : X ⟶ Y) : (B.toFusionCategoryOverSymmetric.toFunctor.map f).f = B.toFunctor.map f :=
  rfl

/-- The half-braiding that Remark 4.17 puts on `T(X)` is `c_{-,T(X)}⁻¹`, the convention of
Drinfeld, Gelaki, Nikshych and Ostrik. -/
theorem toFusionCategoryOverSymmetric_halfBraiding (B : BraidedCategoryOver k E C) (X : E)
    (Y : C) : (B.toFusionCategoryOverSymmetric.toFunctor.obj X).2.β Y =
      (β_ Y (B.toFunctor.obj X)).symm :=
  rfl

/-- Because `T(X)` lies in the Müger centre, that half-braiding is also `c_{T(X),-}`: the two
embeddings of `C` into its centre agree on the image of `E`, so the remark does not depend on
which of them is taken. -/
theorem toFusionCategoryOverSymmetric_halfBraiding_hom (B : BraidedCategoryOver k E C) (X : E)
    (Y : C) : ((B.toFusionCategoryOverSymmetric.toFunctor.obj X).2.β Y).hom =
      (β_ (B.toFunctor.obj X) Y).hom := by
  have h : (β_ (B.toFunctor.obj X) Y).hom ≫ (β_ Y (B.toFunctor.obj X)).hom = 𝟙 _ :=
    B.obj_mem_mugerCenter X Y
  have h' : (β_ Y (B.toFunctor.obj X)).inv = (β_ (B.toFunctor.obj X) Y).hom := by
    rw [← cancel_mono (β_ Y (B.toFunctor.obj X)).hom, Iso.inv_hom_id, h]
  exact h'

/-- The tensor comparison maps of the central functor of Remark 4.17 are those of `T`. -/
theorem toFusionCategoryOverSymmetric_μ_f (B : BraidedCategoryOver k E C) (X Y : E) :
    letI := B.toFusionCategoryOverSymmetric.braided.toMonoidal
    (Functor.LaxMonoidal.μ B.toFusionCategoryOverSymmetric.toFunctor X Y).f =
      Functor.LaxMonoidal.μ B.toFunctor X Y := by
  show 𝟙 _ ≫ _ = _
  exact Category.id_comp _

end Remark

end FusionCategoryOverSymmetricTests
