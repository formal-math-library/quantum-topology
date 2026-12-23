import Canon.Lemmas.ClassicalLanglands.SixOperations.BaseChangeProjection

/-!
# Base change along any map

For direct and extraordinary inverse images on triangulated categories over smooth varieties, base
change holds in every cartesian square as soon as both compose, Kashiwara's equivalence holds,
restriction to an open is left adjoint to direct image with invertible counit, points detect zero,
and the extraordinary inverse image along a projection is left adjoint to the direct image up to
an automorphism.

## Main results

* `ClassicalLanglands.ProperComparison.nonempty_baseChange`
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry

noncomputable section

namespace ClassicalLanglands.ProperComparison

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)]

/-- **Base change along any map.** -/
theorem nonempty_baseChange
    (pull : ∀ {X Y : SmoothVariety k}, (X ⟶ Y) → (H Y ⥤ H X))
    (push : ∀ {X Y : SmoothVariety k}, (X ⟶ Y) → (H X ⥤ H Y))
    [∀ {X Y : SmoothVariety k} (f : X ⟶ Y), (pull f).CommShift ℤ]
    [∀ {X Y : SmoothVariety k} (f : X ⟶ Y), (pull f).IsTriangulated]
    [∀ {X Y : SmoothVariety k} (f : X ⟶ Y), (push f).CommShift ℤ]
    [∀ {X Y : SmoothVariety k} (f : X ⟶ Y), (push f).IsTriangulated]
    (pullComp : ∀ {X Y Z : SmoothVariety k} (f : X ⟶ Y) (g : Y ⟶ Z),
      Nonempty (pull g ⋙ pull f ≅ pull (f ≫ g)))
    (pullId : ∀ X : SmoothVariety k, Nonempty (pull (𝟙 X) ≅ 𝟭 (H X)))
    (pushComp : ∀ {X Y Z : SmoothVariety k} (f : X ⟶ Y) (g : Y ⟶ Z),
      Nonempty (push f ⋙ push g ≅ push (f ≫ g)))
    (closedAdj : ∀ {X Y : SmoothVariety k} (g : X ⟶ Y), IsClosedImmersion (toSchemeHom g) →
      (push g ⊣ pull g))
    (hunit : ∀ {X Y : SmoothVariety k} (g : X ⟶ Y) (hg : IsClosedImmersion (toSchemeHom g)),
      IsIso (closedAdj g hg).unit)
    (openAdj : ∀ (X : SmoothVariety k) (U : X.obj.left.Opens),
      pull (openInclusion X U) ⊣ push (openInclusion X U))
    (hcounit : ∀ (X : SmoothVariety k) (U : X.obj.left.Opens), IsIso (openAdj X U).counit)
    (hvanish : ∀ {X Y : SmoothVariety k} (g : X ⟶ Y) (_ : IsClosedImmersion (toSchemeHom g))
      (U : Y.obj.left.Opens) (_ : (U : Set Y.obj.left) = (Set.range (toSchemeHom g))ᶜ) (M : H X),
      IsZero ((pull (openInclusion Y U)).obj ((push g).obj M)))
    (hker : ∀ {X Y : SmoothVariety k} (g : X ⟶ Y) (_ : IsClosedImmersion (toSchemeHom g))
      (U : Y.obj.left.Opens) (_ : (U : Set Y.obj.left) = (Set.range (toSchemeHom g))ᶜ) (M : H Y),
      IsZero ((pull (openInclusion Y U)).obj M) → (push g).essImage M)
    (hpoint : ∀ {X : SmoothVariety k} (M : H X),
      (∀ x : point ⟶ X, IsZero ((pull x).obj M)) → IsZero M)
    (twist : ∀ X Y : SmoothVariety k,
      H (pullbackVariety (toPoint X) (toPoint Y)) ⥤ H (pullbackVariety (toPoint X) (toPoint Y)))
    (htwist : ∀ X Y, (twist X Y).IsEquivalence)
    (projectionAdj : ∀ X Y : SmoothVariety k,
      pull (pullbackSnd (toPoint X) (toPoint Y)) ⊣
        twist X Y ⋙ push (pullbackSnd (toPoint X) (toPoint Y)))
    (twistComm : ∀ (X Y Y' : SmoothVariety k) (h : Y' ⟶ Y)
      (q : pullbackVariety (toPoint X) (toPoint Y') ⟶ pullbackVariety (toPoint X) (toPoint Y)),
      q ≫ pullbackFst _ _ = pullbackFst _ _ → q ≫ pullbackSnd _ _ = pullbackSnd _ _ ≫ h →
        Nonempty (twist X Y ⋙ pull q ≅ pull q ⋙ twist X Y'))
    {X Y W V : SmoothVariety k} (g' : V ⟶ X) (f' : V ⟶ W) (f : X ⟶ Y) (g : W ⟶ Y)
    (h : IsPullback (toSchemeHom g') (toSchemeHom f') (toSchemeHom f) (toSchemeHom g)) :
    Nonempty (push f ⋙ pull g ≅ pull g' ⋙ push f') :=
  nonempty_baseChange_of_graph pull push pullComp
    (fun g' f' f g hg h => nonempty_baseChange_of_isClosedImmersion pull push pushComp closedAdj
      hunit openAdj hcounit hvanish hker g' f' f g (hg := hg) h)
    (fun f p' f' h => nonempty_baseChange_of_projection pull push pullComp closedAdj hunit hvanish
      hker pullId hpoint twist htwist projectionAdj twistComm pushComp f p' f' h)
    g' f' f g h

end ClassicalLanglands.ProperComparison
