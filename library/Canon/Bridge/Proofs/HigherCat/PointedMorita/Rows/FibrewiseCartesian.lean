/-
Fibrewise homotopy pullback squares of coCartesian fibrations give such squares of maps over the
base.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.SegalReindex
import Canon.Bridge.Proofs.InfinityCat.Rectification.ElementsEquivalence
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FibrewiseCartesian.Absolute
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FibrewiseCartesian.Straighten

/-!
# Fibrewise homotopy pullback squares of coCartesian fibrations

Let a square of coCartesian fibrations over the nerve of a category and of maps over it keeping
coCartesian edges be, in every fibre, a homotopy pullback square of the cores of the maps out of
every simplex. Slice sections join it to the relative nerves of the rectified diagrams, so it is
one of the cores of the maps out of every simplicial set.

The base is small up to isomorphism; finite pointed sets are such a base.

## Main results

* `SSet.isHomotopyPullback_coreMap_ihom`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory Limits HomotopicalAlgebra InfinityCat
  SSet.modelCategoryQuillen
open InfinityCat.Rectification
open Canon (relativeNerve)
open Canon.RelativeNerve (mapNat reindex)

namespace SSet

/-- Equivalent squares of quasicategories give homotopy pullback squares of the cores of maps
together. -/
theorem isHomotopyPullback_coreMap_ihom_iff {W X Y Z W' X' Y' Z' : SSet.{u}} [Quasicategory W]
    [Quasicategory X] [Quasicategory Y] [Quasicategory Z] [Quasicategory W'] [Quasicategory X']
    [Quasicategory Y'] [Quasicategory Z'] {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    {a' : W' ⟶ X'} {b' : W' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} {ω : W ⟶ W'} {α : X ⟶ X'}
    {β : Y ⟶ Y'} {γ : Z ⟶ Z'} (hω : IsCategoricalEquivalence_o ω)
    (hα : IsCategoricalEquivalence_o α) (hβ : IsCategoricalEquivalence_o β)
    (hγ : IsCategoricalEquivalence_o γ) (ha : a ≫ α = ω ≫ a') (hb : b ≫ β = ω ≫ b')
    (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') (w : a ≫ f = b ≫ g) (w' : a' ≫ f' = b' ≫ g')
    (K : SSet.{u}) :
    HigherCat.IsHomotopyPullback (InfinityCat.coreMap ((ihom K).map a))
        (InfinityCat.coreMap ((ihom K).map b)) (InfinityCat.coreMap ((ihom K).map f))
        (InfinityCat.coreMap ((ihom K).map g)) ↔
      HigherCat.IsHomotopyPullback (InfinityCat.coreMap ((ihom K).map a'))
        (InfinityCat.coreMap ((ihom K).map b')) (InfinityCat.coreMap ((ihom K).map f'))
        (InfinityCat.coreMap ((ihom K).map g')) := by
  refine HigherCat.isHomotopyPullback_iff_of_isWeakEquivalence
    (isWeakEquivalence_coreMap_of_isCategoricalEquivalence (hω.ihom K))
    (isWeakEquivalence_coreMap_of_isCategoricalEquivalence (hα.ihom K))
    (isWeakEquivalence_coreMap_of_isCategoricalEquivalence (hβ.ihom K))
    (isWeakEquivalence_coreMap_of_isCategoricalEquivalence (hγ.ihom K)) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    rw [← InfinityCat.coreMap_comp, ← InfinityCat.coreMap_comp, ← Functor.map_comp,
      ← Functor.map_comp]
  · rw [ha]
  · rw [hb]
  · rw [hf]
  · rw [hg]
  · rw [w]
  · rw [w']

variable {D : Type u} [Category.{0} D] {I : Type} [SmallCategory I] (G : I ⥤ D) (G' : D ⥤ I)
  (h₁ : G ⋙ G' = 𝟭 I) (h₂ : G' ⋙ G = 𝟭 D) {W X Y Z : SSet.{u}} {pW : W ⟶ nerve D}
  {pX : X ⟶ nerve D} {pY : Y ⟶ nerve D} {pZ : Z ⟶ nerve D} (hW : IsCoCartesianFibration pW)
  (hX : IsCoCartesianFibration pX) (hY : IsCoCartesianFibration pY)
  (hZ : IsCoCartesianFibration pZ) {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
  (ha : a ≫ pX = pW) (hb : b ≫ pY = pW) (hf : f ≫ pZ = pX) (hg : g ≫ pZ = pY)
  (w : a ≫ f = b ≫ g)
  (hae : ∀ e : W _⦋1⦌, IsCoCartesianEdge pW e → IsCoCartesianEdge pX (a.app _ e))
  (hbe : ∀ e : W _⦋1⦌, IsCoCartesianEdge pW e → IsCoCartesianEdge pY (b.app _ e))
  (hfe : ∀ e : X _⦋1⦌, IsCoCartesianEdge pX e → IsCoCartesianEdge pZ (f.app _ e))
  (hge : ∀ e : Y _⦋1⦌, IsCoCartesianEdge pY e → IsCoCartesianEdge pZ (g.app _ e))
  (h : ∀ (c : (nerve D) _⦋0⦌) (j : ℕ), HigherCat.IsHomotopyPullback
    (InfinityCat.coreMap ((ihom Δ[j]).map (fibreOverMap a ha c)))
    (InfinityCat.coreMap ((ihom Δ[j]).map (fibreOverMap b hb c)))
    (InfinityCat.coreMap ((ihom Δ[j]).map (fibreOverMap f hf c)))
    (InfinityCat.coreMap ((ihom Δ[j]).map (fibreOverMap g hg c))))

include h₁ h₂ hW hX hY hZ w hae hbe hfe hge h

/-- A square of coCartesian fibrations which is fibrewise a homotopy pullback square of the cores
of maps out of simplices is one of the cores of maps out of every simplicial set. -/
theorem isHomotopyPullback_coreMap_ihom (K : SSet.{u}) :
    HigherCat.IsHomotopyPullback (InfinityCat.coreMap ((ihom K).map a))
      (InfinityCat.coreMap ((ihom K).map b)) (InfinityCat.coreMap ((ihom K).map f))
      (InfinityCat.coreMap ((ihom K).map g)) := by
  have := hW.1
  have := hX.1
  have := hY.1
  have := hZ.1
  have := quasicategory_of_innerFibration pW
  have := quasicategory_of_innerFibration pX
  have := quasicategory_of_innerFibration pY
  have := quasicategory_of_innerFibration pZ
  -- the rectified diagrams
  have wS : straightenMap a ha hae ≫ straightenMap f hf hfe =
      straightenMap b hb hbe ≫ straightenMap g hg hge := NatTrans.ext (funext fun d =>
    SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s => Subtype.ext
      ((Category.assoc _ _ _).trans ((congrArg (s.1 ≫ ·) w).trans (Category.assoc _ _ _).symm)))
  have qS : ∀ {C : SSet.{u}} {p : C ⟶ nerve D}, IsCoCartesianFibration p →
      ∀ i, Quasicategory ((G ⋙ straighten p).obj i) := fun hp i =>
    quasicategory_straightenObj hp (G.obj i)
  have := qS hW
  have := qS hX
  have := qS hY
  have := qS hZ
  have hS : ∀ (i : I) (j : ℕ), HigherCat.IsHomotopyPullback
      (InfinityCat.coreMap ((ihom Δ[j]).map
        ((Functor.whiskerLeft G (straightenMap a ha hae)).app i)))
      (InfinityCat.coreMap ((ihom Δ[j]).map
        ((Functor.whiskerLeft G (straightenMap b hb hbe)).app i)))
      (InfinityCat.coreMap ((ihom Δ[j]).map
        ((Functor.whiskerLeft G (straightenMap f hf hfe)).app i)))
      (InfinityCat.coreMap ((ihom Δ[j]).map
        ((Functor.whiskerLeft G (straightenMap g hg hge)).app i))) := fun i j => by
    have := quasicategory_straightenObj hW (G.obj i)
    have := quasicategory_straightenObj hX (G.obj i)
    have := quasicategory_straightenObj hY (G.obj i)
    have := quasicategory_straightenObj hZ (G.obj i)
    have := quasicategory_fibre pW (nerveEquiv.symm (G.obj i))
    have := quasicategory_fibre pX (nerveEquiv.symm (G.obj i))
    have := quasicategory_fibre pY (nerveEquiv.symm (G.obj i))
    have := quasicategory_fibre pZ (nerveEquiv.symm (G.obj i))
    refine (isHomotopyPullback_coreMap_ihom_iff
      (isCategoricalEquivalence_of_rlp (rlp_evalFibre hW (G.obj i)))
      (isCategoricalEquivalence_of_rlp (rlp_evalFibre hX (G.obj i)))
      (isCategoricalEquivalence_of_rlp (rlp_evalFibre hY (G.obj i)))
      (isCategoricalEquivalence_of_rlp (rlp_evalFibre hZ (G.obj i)))
      (straightenMap_evalFibre_fibreOverMap a ha hae _)
      (straightenMap_evalFibre_fibreOverMap b hb hbe _)
      (straightenMap_evalFibre_fibreOverMap f hf hfe _)
      (straightenMap_evalFibre_fibreOverMap g hg hge _)
      (NatTrans.congr_app wS (G.obj i)) ?_ Δ[j]).2 (h _ j)
    refine (fibreOverMap_comp a ha f hf _).trans (Eq.trans ?_ (fibreOverMap_comp b hb g hg _).symm)
    congr 1
  -- their relative nerves
  have qN : ∀ {C : SSet.{u}} {p : C ⟶ nerve D}, IsCoCartesianFibration p →
      Quasicategory (relativeNerve (G ⋙ straighten p)) ∧
        Quasicategory (relativeNerve (straighten p)) ∧ Quasicategory (elements p) := by
    intro C p hp
    have := hp.1
    have : Quasicategory C := quasicategory_of_innerFibration p
    have h₀ := Canon.RelativeNerve.quasicategory_relativeNerve (G ⋙ straighten p) (qS hp)
    have := Canon.RelativeNerve.isIso_reindex G (straighten p) h₁ h₂
    exact ⟨h₀, InfinityCat.quasicategory_of_iso (asIso (reindex G (straighten p))),
      quasicategory_of_rlp (rlp_elementsToTotal hp)⟩
  obtain ⟨_, _, _⟩ := qN hW
  obtain ⟨_, _, _⟩ := qN hX
  obtain ⟨_, _, _⟩ := qN hY
  obtain ⟨_, _, _⟩ := qN hZ
  have eR : ∀ {C : SSet.{u}} {p : C ⟶ nerve D}, IsCoCartesianFibration p →
      IsCategoricalEquivalence_o (reindex G (straighten p)) := fun {_} {p} hp =>
    have := Canon.RelativeNerve.isIso_reindex G (straighten p) h₁ h₂
    have := (qN hp).1
    isCategoricalEquivalence_of_isIso _
  have wR : mapNat (straightenMap a ha hae) ≫ mapNat (straightenMap f hf hfe) =
      mapNat (straightenMap b hb hbe) ≫ mapNat (straightenMap g hg hge) :=
    congrArg (fun φ => mapNat φ) wS
  have wE : elementsMap a ha hae ≫ elementsMap f hf hfe =
      elementsMap b hb hbe ≫ elementsMap g hg hge :=
    SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s => by
      refine SectionSimplex.ext' rfl fun Δ z _ _ => ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app w Δ) _
  have hN := InfinityCat.isHomotopyPullback_coreMap_mapNat
    (congrArg (Functor.whiskerLeft G) wS :
      Functor.whiskerLeft G (straightenMap a ha hae) ≫
          Functor.whiskerLeft G (straightenMap f hf hfe) =
        Functor.whiskerLeft G (straightenMap b hb hbe) ≫
          Functor.whiskerLeft G (straightenMap g hg hge)) hS K
  have hR := (isHomotopyPullback_coreMap_ihom_iff (eR hW) (eR hX) (eR hY) (eR hZ)
    (Canon.RelativeNerve.mapNat_reindex G (straightenMap a ha hae))
    (Canon.RelativeNerve.mapNat_reindex G (straightenMap b hb hbe))
    (Canon.RelativeNerve.mapNat_reindex G (straightenMap f hf hfe))
    (Canon.RelativeNerve.mapNat_reindex G (straightenMap g hg hge))
    (congrArg (fun φ => mapNat φ) (congrArg (Functor.whiskerLeft G) wS)) wR K).1 hN
  have hE := (isHomotopyPullback_coreMap_ihom_iff
    (hasVerticalLifts_elementsToRelativeNerve hW).isCategoricalEquivalence
    (hasVerticalLifts_elementsToRelativeNerve hX).isCategoricalEquivalence
    (hasVerticalLifts_elementsToRelativeNerve hY).isCategoricalEquivalence
    (hasVerticalLifts_elementsToRelativeNerve hZ).isCategoricalEquivalence
    (elementsMap_elementsToRelativeNerve a ha hae) (elementsMap_elementsToRelativeNerve b hb hbe)
    (elementsMap_elementsToRelativeNerve f hf hfe) (elementsMap_elementsToRelativeNerve g hg hge)
    wE wR K).2 hR
  exact (isHomotopyPullback_coreMap_ihom_iff
    (isCategoricalEquivalence_of_rlp (rlp_elementsToTotal hW))
    (isCategoricalEquivalence_of_rlp (rlp_elementsToTotal hX))
    (isCategoricalEquivalence_of_rlp (rlp_elementsToTotal hY))
    (isCategoricalEquivalence_of_rlp (rlp_elementsToTotal hZ))
    (elementsMap_elementsToTotal a ha hae) (elementsMap_elementsToTotal b hb hbe)
    (elementsMap_elementsToTotal f hf hfe) (elementsMap_elementsToTotal g hg hge) wE w K).1 hE

end SSet
