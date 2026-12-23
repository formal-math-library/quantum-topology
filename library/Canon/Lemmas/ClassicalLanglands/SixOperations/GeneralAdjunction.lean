import Canon.Lemmas.ClassicalLanglands.SixOperations.AdjunctionAssembly
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.PointComparison

/-!
# The adjunctions of any map

For extraordinary inverse images, direct images and dualities on categories over smooth varieties,
the adjunctions `D f^! D ⊣ f_*` and `D f_* D ⊣ f^!` hold for every map as soon as they hold for
closed immersions and for the projections `X × Y → Y` and inverse images compose: a map is the
projection after its graph.  Then direct images compose for all pairs of maps, and along the
identity they are the identity.

## Main results

* `ClassicalLanglands.ProperComparison.nonempty_conjugate_adjunctions`
* `ClassicalLanglands.ProperComparison.nonempty_pushComp`
-/

universe u v w

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace ClassicalLanglands.ProperComparison

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  {dual : ∀ X, (H X)ᵒᵖ ⥤ H X} (biduality : ∀ X, 𝟭 (H X) ≅ (dual X).rightOp ⋙ dual X)
  {pull : ∀ {X Y : SmoothVariety k}, (X ⟶ Y) → (H Y ⥤ H X)}
  {push : ∀ {X Y : SmoothVariety k}, (X ⟶ Y) → (H X ⥤ H Y)}
  (pullComp : ∀ {X Y Z : SmoothVariety k} (f : X ⟶ Y) (g : Y ⟶ Z),
    Nonempty (pull g ⋙ pull f ≅ pull (f ≫ g)))
  (closedAdj : ∀ {X Y : SmoothVariety k} (g : X ⟶ Y), IsClosedImmersion (toSchemeHom g) →
    Nonempty (push g ⊣ pull g))
  (closedDual : ∀ {X Y : SmoothVariety k} (g : X ⟶ Y), IsClosedImmersion (toSchemeHom g) →
    Nonempty (dual X ⋙ push g ≅ (push g).op ⋙ dual Y))
  (projectionAdj : ∀ X Y : SmoothVariety k,
    Nonempty ((dual Y).rightOp ⋙ (pull (pullbackSnd (toPoint X) (toPoint Y))).op ⋙
      dual (pullbackVariety (toPoint X) (toPoint Y)) ⊣ push (pullbackSnd (toPoint X) (toPoint Y))))
  (graphComp : ∀ {X Y Z : SmoothVariety k} (g : X ⟶ pullbackVariety (toPoint Y) (toPoint Z)),
    IsClosedImmersion (toSchemeHom g) →
    Nonempty (push g ⋙ push (pullbackSnd (toPoint Y) (toPoint Z)) ≅
      push (g ≫ pullbackSnd (toPoint Y) (toPoint Z))))

include biduality pullComp closedAdj closedDual projectionAdj graphComp

/-- **`D f^! D ⊣ f_*` and `D f_* D ⊣ f^!` for every map.** -/
theorem nonempty_conjugate_adjunctions {X Y : SmoothVariety k} (f : X ⟶ Y) :
    Nonempty ((dual Y).rightOp ⋙ (pull f).op ⋙ dual X ⊣ push f) ∧
      Nonempty ((dual X).rightOp ⋙ (push f).op ⋙ dual Y ⊣ pull f) := by
  obtain ⟨γ, hγ₁, hγ₂⟩ := exists_lift (toPoint X) (toPoint Y) (𝟙 X) f
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      ((Category.id_comp _).trans (Over.w f.hom).symm)))
  have hγ := isClosedImmersion_of_comp_eq_id hγ₁
  obtain ⟨adjγ⟩ := closedAdj γ hγ
  obtain ⟨eγ⟩ := closedDual γ hγ
  obtain ⟨adjp⟩ := projectionAdj X Y
  obtain ⟨eUp⟩ := pullComp γ (pullbackSnd (toPoint X) (toPoint Y))
  obtain ⟨eDir⟩ := graphComp γ hγ
  exact Adjunction.nonempty_conjugate_adjunctions_of_factorisation (biduality X) (biduality _)
    (biduality Y) adjγ eγ adjp (Iso.refl _) (eDir ≪≫ eqToIso (congrArg push hγ₂))
    (eUp ≪≫ eqToIso (congrArg pull hγ₂))

/-- **Direct images compose.** -/
theorem nonempty_pushComp {X Y Z : SmoothVariety k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Nonempty (push f ⋙ push g ≅ push (f ≫ g)) := by
  obtain ⟨adjf⟩ := (nonempty_conjugate_adjunctions biduality pullComp closedAdj closedDual
    projectionAdj graphComp f).1
  obtain ⟨adjg⟩ := (nonempty_conjugate_adjunctions biduality pullComp closedAdj closedDual
    projectionAdj graphComp g).1
  obtain ⟨adjh⟩ := (nonempty_conjugate_adjunctions biduality pullComp closedAdj closedDual
    projectionAdj graphComp (f ≫ g)).1
  obtain ⟨e⟩ := pullComp f g
  exact Adjunction.nonempty_iso_of_conjugate_adjunctions (biduality Y) adjf adjg adjh e

omit pullComp closedAdj projectionAdj graphComp in
/-- Along a closed immersion `D f_* D` is `f_*`. -/
theorem nonempty_conjugate_iso_of_isClosedImmersion {X Y : SmoothVariety k} (g : X ⟶ Y)
    (hg : IsClosedImmersion (toSchemeHom g)) :
    Nonempty ((dual X).rightOp ⋙ (push g).op ⋙ dual Y ≅ push g) := by
  obtain ⟨e⟩ := closedDual g hg
  exact ⟨Functor.conjugateIso (biduality X) e⟩

omit biduality pullComp closedDual projectionAdj graphComp in
/-- Direct image along an identity is the identity, as inverse image is. -/
theorem nonempty_push_id (X : SmoothVariety k) (e : Nonempty (pull (𝟙 X) ≅ 𝟭 (H X))) :
    Nonempty (push (𝟙 X) ≅ 𝟭 (H X)) := by
  obtain ⟨adj⟩ := closedAdj (𝟙 X) (inferInstanceAs (IsClosedImmersion (𝟙 X.obj.left)))
  obtain ⟨e⟩ := e
  exact ⟨(adj.ofNatIsoRight e).leftAdjointUniq Adjunction.id⟩

end ClassicalLanglands.ProperComparison
