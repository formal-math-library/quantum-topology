import Canon.Lemmas.ComplementaryLemmas.EtalePush.Comp
import Canon.Lemmas.ComplementaryLemmas.EtalePush.Finite
import Canon.Lemmas.ComplementaryLemmas.EtalePush.Injective
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Cohomology of correspondences

Let `r : V → U` be a finite morphism of schemes over `B`. Its direct image is exact, so the higher
direct images of `r_* G` to `B` are those of `G`. Maps of coefficients `F → r_* G` and `r_* G → F`
then give maps between the higher direct images of `F` and of `G`.

## Main definitions

* `ComplementaryLemmas.higherPullback`: the pull-back along `r`.
* `ComplementaryLemmas.higherTrace`: the map in the opposite direction.
* `ComplementaryLemmas.extendPullback`, `ComplementaryLemmas.extendTrace`: the same maps of coefficients after
  direct images to compactifications.
-/

universe u

open CategoryTheory Limits Opposite

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace ComplementaryLemmas

open AlgebraicGeometry AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}}

/-- The direct image along a finite morphism is exact. -/
instance preservesFiniteColimits_etalePush (q : Y ⟶ X) [IsFinite q] :
    PreservesFiniteColimits (etalePush q) :=
  (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).2 fun S hS ↦
    ⟨((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).1 inferInstance S hS).1,
      have := hS.epi_g
      inferInstanceAs (Epi ((etalePush q).map S.g))⟩

variable {J : Type*} [Category* J] {U V C D B : Scheme.{u}}

/-- The canonical map `a(q_* P) → q_*(a P)` for presheaves `P`, where `a` is sheafification. -/
def sheafifyPush (q : Y ⟶ X) :
    (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj q.etaleBaseChange.op ⋙ presheafToSheaf _ _ ⟶
      presheafToSheaf _ _ ⋙ etalePush q :=
  ((mateEquiv (sheafificationAdjunction Y.smallEtaleTopology AddCommGrpCat.{u})
    (sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u})).symm (.mk _ _ _ _
      (q.etaleBaseChange.sheafPushforwardContinuousCompSheafToPresheafIso AddCommGrpCat.{u}
        X.smallEtaleTopology Y.smallEtaleTopology).inv)).natTrans

variable {F : J ⥤ Sheaf U.smallEtaleTopology AddCommGrpCat.{u}}
  {G : J ⥤ Sheaf V.smallEtaleTopology AddCommGrpCat.{u}}

/-- For a commutative square `r ∘ j' = j ∘ q`, the isomorphism `j_* q_* ≅ r_* j'_*`. -/
def etalePushSquare (q : V ⟶ U) (j : U ⟶ C) (j' : V ⟶ D) (r : D ⟶ C) (h : q ≫ j = j' ≫ r) :
    etalePush q ⋙ etalePush j ≅ etalePush j' ⋙ etalePush r :=
  etalePushComp q j _ rfl ≪≫ (etalePushComp j' r _ h.symm).symm

/-- The pull-back `R^n a_* F → R^n c_* G` along a finite map `r`, with `c = a ∘ r`, given by a map
`u : F → r_* G` on coefficients. -/
def higherPullback (r : V ⟶ U) [IsFinite r] (a : U ⟶ B) (c : V ⟶ B) (h : r ≫ a = c)
    (u : F ⟶ G ⋙ etalePush r) (n : ℕ) :
    F ⋙ a.etaleHigherDirectImage n ⟶ G ⋙ c.etaleHigherDirectImage n :=
  Functor.whiskerRight u (a.etaleHigherDirectImage n) ≫ (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft G (higherDirectImagePushIso r a c h n).hom

/-- The map `R^n c_* G → R^n a_* F` in the opposite direction, given by a map `t : r_* G → F` on
coefficients. -/
def higherTrace (r : V ⟶ U) [IsFinite r] (a : U ⟶ B) (c : V ⟶ B) (h : r ≫ a = c)
    (t : G ⋙ etalePush r ⟶ F) (n : ℕ) :
    G ⋙ c.etaleHigherDirectImage n ⟶ F ⋙ a.etaleHigherDirectImage n :=
  Functor.whiskerLeft G (higherDirectImagePushIso r a c h n).inv ≫
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight t (a.etaleHigherDirectImage n)

/-- An additive functor takes multiplication by `d` on a diagram to multiplication by `d`. -/
lemma whiskerRight_nsmul_id {A B : Type*} [Category* A] [Category* B] [Preadditive A]
    [Preadditive B] (F : J ⥤ A) (G : A ⥤ B) [G.Additive] (d : ℕ) :
    Functor.whiskerRight (d • 𝟙 F) G = d • 𝟙 (F ⋙ G) := by
  ext j : 2
  rw [NatTrans.app_nsmul, Functor.whiskerRight_app, NatTrans.app_nsmul, Functor.map_nsmul]
  exact congrArg (d • ·) (G.map_id _)

instance (a : X ⟶ Y) (n : ℕ) : (a.etaleHigherDirectImage n).Additive := by
  unfold Scheme.Hom.etaleHigherDirectImage
  infer_instance

lemma higherPullback_higherTrace (r : V ⟶ U) [IsFinite r] (a : U ⟶ B) (c : V ⟶ B) (h : r ≫ a = c)
    (u : F ⟶ G ⋙ etalePush r) (t : G ⋙ etalePush r ⟶ F) (n : ℕ) :
    higherPullback r a c h u n ≫ higherTrace r a c h t n =
      Functor.whiskerRight (u ≫ t) (a.etaleHigherDirectImage n) := by
  ext j : 2
  simp [higherPullback, higherTrace]

/-- A map `F → q_* G` gives a map `j_* F → r_*(j'_* G)`, for a commutative square
`r ∘ j' = j ∘ q`. -/
def extendPullback (q : V ⟶ U) (j : U ⟶ C) (j' : V ⟶ D) (r : D ⟶ C) (h : q ≫ j = j' ≫ r)
    (u : F ⟶ G ⋙ etalePush q) : F ⋙ etalePush j ⟶ (G ⋙ etalePush j') ⋙ etalePush r :=
  Functor.whiskerRight u (etalePush j) ≫ (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft G (etalePushSquare q j j' r h).hom ≫ (Functor.associator _ _ _).inv

/-- A map `q_* G → F` gives a map `r_*(j'_* G) → j_* F`, for a commutative square
`r ∘ j' = j ∘ q`. -/
def extendTrace (q : V ⟶ U) (j : U ⟶ C) (j' : V ⟶ D) (r : D ⟶ C) (h : q ≫ j = j' ≫ r)
    (t : G ⋙ etalePush q ⟶ F) : (G ⋙ etalePush j') ⋙ etalePush r ⟶ F ⋙ etalePush j :=
  (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft G (etalePushSquare q j j' r h).inv ≫
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight t (etalePush j)

lemma extendPullback_extendTrace (q : V ⟶ U) (j : U ⟶ C) (j' : V ⟶ D) (r : D ⟶ C)
    (h : q ≫ j = j' ≫ r) (u : F ⟶ G ⋙ etalePush q) (t : G ⋙ etalePush q ⟶ F) :
    extendPullback q j j' r h u ≫ extendTrace q j j' r h t =
      Functor.whiskerRight (u ≫ t) (etalePush j) := by
  ext j : 2
  simp [extendPullback, extendTrace]

end ComplementaryLemmas
