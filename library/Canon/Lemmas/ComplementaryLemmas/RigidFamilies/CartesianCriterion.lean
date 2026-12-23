import Canon.Lemmas.ComplementaryLemmas.RigidFamilies.Compatible
import Canon.Lemmas.InfinityCat.Descent.TransportCartesian

/-!
# Right adjointable squares and cartesian arrows

A square of fibres of a coCartesian fibration over a nerve, whose transports along the top and the
bottom have right adjoints, is right adjointable as soon as the square of the base preserves
cartesian arrows in the homotopy category of the total space.

## Main results

* `ComplementaryLemmas.isRightAdjointableAlong_of_preservesCartesianAlong`
-/

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆ u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open SSet.Truncated (HomotopyCategory)

namespace ComplementaryLemmas

section Mate

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳] {π : 𝒳 ⥤ 𝒮}
  {R S R' S' : 𝒮} {f : R ⟶ S} {u : R ⟶ R'} {v : S ⟶ S'} {f' : R' ⟶ S'}
  {A : Type u₃} [Category.{v₃} A] {ιA : A ⥤ 𝒳} {B : Type u₄} [Category.{v₄} B] {ιB : B ⥤ 𝒳}
  {G : A ⥤ B} {H : B ⥤ A} {A' : Type u₅} [Category.{v₅} A'] {ιA' : A' ⥤ 𝒳} {B' : Type u₆}
  [Category.{v₆} B'] {ιB' : B' ⥤ 𝒳} {G' : A' ⥤ B'} {H' : B' ⥤ A'} {U : A ⥤ A'} {V : B ⥤ B'}

/-- A map of a model of a fibre that factors one cartesian arrow through another is invertible. -/
theorem isIso_of_isCartesian (hA' : π.IsFibreModel R' ιA') {x y : A'} {c : 𝒳} (m : x ⟶ y)
    {φ : ιA'.obj y ⟶ c} (hφ : π.IsCartesian f' φ) (h : π.IsCartesian f' (ιA'.map m ≫ φ)) :
    IsIso m := by
  have := hA'.isHomLift m
  obtain ⟨n, hn⟩ := hA'.exists_map_eq
    (Functor.IsCartesian.map π f' (ιA'.map m ≫ φ) φ) inferInstance
  have := hA'.isHomLift n
  have h₁ : ιA'.map n ≫ ιA'.map m ≫ φ = φ := by
    rw [hn]
    exact Functor.IsCartesian.fac π f' (ιA'.map m ≫ φ) φ
  refine ⟨n, hA'.map_injective ?_, hA'.map_injective ?_⟩
  · have := hA'.isHomLift (m ≫ n)
    have := hA'.isHomLift (𝟙 x)
    exact Functor.IsCartesian.ext π f' (ιA'.map m ≫ φ) _ _ (by
      rw [ιA'.map_comp, Category.assoc, h₁, ιA'.map_id, Category.id_comp])
  · have := hA'.isHomLift (n ≫ m)
    have := hA'.isHomLift (𝟙 y)
    exact Functor.IsCartesian.ext π f' φ _ _ (by
      rw [ιA'.map_comp, Category.assoc, h₁, ιA'.map_id, Category.id_comp])

/-- Transports around a square that preserves cartesian arrows: the mates are invertible. -/
theorem isIso_mate_of_preservesCartesianAlong (hA : π.IsFibreModel R ιA)
    (hB : π.IsFibreModel S ιB) (hA' : π.IsFibreModel R' ιA') (hB' : π.IsFibreModel S' ιB')
    (τ : ∀ y : A, ιA.obj y ⟶ ιB.obj (G.obj y)) (hτ : ∀ y, π.IsStronglyCocartesian f (τ y))
    (hnat : ∀ {y y' : A} (m : y ⟶ y'), ιA.map m ≫ τ y' = τ y ≫ ιB.map (G.map m))
    (τ' : ∀ y : A', ιA'.obj y ⟶ ιB'.obj (G'.obj y))
    (hτ' : ∀ y, π.IsStronglyCocartesian f' (τ' y))
    (hnat' : ∀ {y y' : A'} (m : y ⟶ y'), ιA'.map m ≫ τ' y' = τ' y ≫ ιB'.map (G'.map m))
    (μ : ∀ y : A, ιA.obj y ⟶ ιA'.obj (U.obj y)) (hμ : ∀ y, π.IsStronglyCocartesian u (μ y))
    (ν : ∀ z : B, ιB.obj z ⟶ ιB'.obj (V.obj z)) (hν : ∀ z, π.IsStronglyCocartesian v (ν z))
    (hnatV : ∀ {z z' : B} (m : z ⟶ z'), ιB.map m ≫ ν z' = ν z ≫ ιB'.map (V.map m))
    (α : ∀ y : A, V.obj (G.obj y) ≅ G'.obj (U.obj y))
    (hα : ∀ y, τ y ≫ ν (G.obj y) ≫ ιB'.map (α y).hom = μ y ≫ τ' (U.obj y))
    (adj : G ⊣ H) (adj' : G' ⊣ H') (h : π.PreservesCartesianAlong f u v f') (x : B)
    (m : U.obj (H.obj x) ⟶ H'.obj (V.obj x))
    (hm : G'.map m ≫ adj'.counit.app (V.obj x) =
      (α (H.obj x)).inv ≫ V.map (adj.counit.app x)) : IsIso m := by
  have := hτ' (U.obj (H.obj x))
  have := hB'.isHomLift ((α (H.obj x)).inv ≫ V.map (adj.counit.app x))
  refine isIso_of_isCartesian (f' := f') hA' m
    (Functor.isCartesian_counit hA' hB' τ' hτ' hnat' adj' (V.obj x)) ?_
  refine (congrArg (π.IsCartesian f') ?_).mp (h _ (Functor.isCartesian_counit hA hB τ hτ hnat adj x)
    (μ (H.obj x)) (ν x) (τ' (U.obj (H.obj x)) ≫
      ιB'.map ((α (H.obj x)).inv ≫ V.map (adj.counit.app x))) (hμ _) (hν x)
    (Functor.isHomLift_comp_of_id_right _ _) ?_)
  · rw [← hm, ιB'.map_comp, ← reassoc_of% (hnat' m)]
  · rw [← reassoc_of% (hα (H.obj x)), ← ιB'.map_comp, Iso.hom_inv_id_assoc, Category.assoc]
    exact congrArg (τ _ ≫ ·) (hnatV (adj.counit.app x)).symm

end Mate

attribute [local instance] TwoCells.homCategoryQCat

/-- A 2-cell of quasicategories with invertible components is invertible. -/
theorem isIso_of_isIso_app {C D : SSet.QCat.{u}} {f g : C ⟶ D} (θ : f ⟶ g)
    (h : ∀ x, IsIso (TwoCells.app θ x)) : IsIso θ := by
  obtain ⟨a, a₀, a₁, rfl⟩ := TwoCells.exists_twoCell_eq θ
  exact TwoCells.isIso_twoCell a a₀ a₁ ((TwoCells.isInvertibleTransformation_iff_isIso a a₀ a₁).2
    fun k => (congrArg (fun z => IsIso z) (TwoCells.app_twoCell a a₀ a₁ k)).mp (h k))

variable {P : Type u} [Category.{0} P] {X : SSet.{u}} {p : X ⟶ nerve P} [InnerFibration p]
  {i j k l : P} {top : i ⟶ j} {left : i ⟶ k} {right : j ⟶ l} {bottom : k ⟶ l}

/-- **Right adjointable squares from cartesian arrows.**  If the transports along the top and the
bottom have right adjoints, it suffices that the square of the base preserves cartesian arrows. -/
theorem isRightAdjointableAlong_of_preservesCartesianAlong (hp : IsCoCartesianFibration p)
    (w : top ≫ right = left ≫ bottom) {G : Transport p top} {G' : Transport p bottom}
    {H : fibreQCat p j ⟶ fibreQCat p i} {H' : fibreQCat p l ⟶ fibreQCat p k}
    (adj : Bicategory.Adjunction G.functor H) (adj' : Bicategory.Adjunction G'.functor H')
    (h : (indexFunctor p).PreservesCartesianAlong top left right bottom) :
    IsRightAdjointableAlong p top left right bottom := by
  obtain ⟨U⟩ := Transport.exists_transport hp left
  obtain ⟨V⟩ := Transport.exists_transport hp right
  obtain ⟨α, hα⟩ := exists_isCompatibleTransformation hp w G U V G'
  refine ⟨G, U, V, G', α, hα, H, H', adj, adj', isIso_of_isIso_app _ fun x => ?_⟩
  exact isIso_mate_of_preservesCartesianAlong
    (isFibreModel_fibreHo i) (isFibreModel_fibreHo j) (isFibreModel_fibreHo k)
    (isFibreModel_fibreHo l) G.arrowAt G.isStronglyCocartesian_arrowAt G.map_comp_arrowAt
    G'.arrowAt G'.isStronglyCocartesian_arrowAt G'.map_comp_arrowAt
    U.arrowAt U.isStronglyCocartesian_arrowAt V.arrowAt V.isStronglyCocartesian_arrowAt
    V.map_comp_arrowAt (squareIsoAt α) hα.arrowAt_comp (TwoCells.homotopyAdjunction adj)
    (TwoCells.homotopyAdjunction adj') h (HomotopyCategory.mk x) _
    ((app_mate_counit adj adj' α.inv x).trans (congrArg (· ≫ _) ((Iso.hom_comp_eq_id _).1
      ((TwoCells.app_comp α.hom α.inv _).symm.trans
        ((congrArg (TwoCells.app · _) α.hom_inv_id).trans (TwoCells.app_id _ _))))))

end ComplementaryLemmas
