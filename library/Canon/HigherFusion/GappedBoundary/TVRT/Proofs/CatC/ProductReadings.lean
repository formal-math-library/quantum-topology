/-
Categories over `⟨2⟩` read as products in `Cat_ℂ`.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.EquivRex
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Pushes
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.UnitReading
import Canon.Lemmas.FurtherProofs.CatC.Proofs.KellyUnique

/-!
# Readings of categories over `⟨2⟩`

The categories over the three maps `⟨2⟩ ⟶ ⟨1⟩` of a displayed category that comes from finitely
cocomplete linear categories are the factors and the total category of every product of the first
two in `Cat_ℂ`.

## Main results

* `FurtherProofs.CatC.Displayed.IsRexFamily.exists_isProductReading`
* `FurtherProofs.CatC.Displayed.IsProductReading.of_isEquiv`
-/

open CategoryTheory CategoryTheory.Limits HigherCat HigherFusion
open TensorCat (foldMorphism)

namespace FurtherProofs.CatC.Displayed

/-- A product of the categories over the points is read from the map that joins them. -/
theorem IsRexFamily.exists_isProductReading {V : Displayed (2 : ℕ) (Fin 1)} (hV : V.IsRexFamily)
    {τ : CatCProducts} {ε₁ : V.Fib 0 (SegalGamma.segalMorphism 2 0) ⥤ τ.1} (h₁ : IsReading ε₁)
    {ε₂ : V.Fib 0 (SegalGamma.segalMorphism 2 1) ⥤ τ.2.1} (h₂ : IsReading ε₂) :
    ∃ ε₃ : V.Fib 0 foldMorphism ⥤ τ.2.2.1, IsProductReading ε₁ ε₂ ε₃ := by
  obtain ⟨_, _, hs, h⟩ := hV.exists_isKelly
  have := hV.hasFiniteColimits
  obtain ⟨π, γ, q, ⟨e⟩, hq⟩ := h (𝟙 _) foldMorphism
  obtain ⟨L, u, hu⟩ := (hV.restrict foldMorphism).exists_isReading
  let e₁ : V.Fib 0 (𝟙 _ ≫ SegalGamma.segalMorphism 2 0) ⥤ τ.1 := ε₁
  let e₂ : V.Fib 0 (𝟙 _ ≫ SegalGamma.segalMorphism 2 1) ⥤ τ.2.1 := ε₂
  let u' : V.Fib 0 (𝟙 _ ≫ foldMorphism) ⥤ L := u
  have : e₁.IsEquivalence := h₁.isEquivalence
  have : e₂.IsEquivalence := h₂.isEquivalence
  have : u'.IsEquivalence := hu.isEquivalence
  obtain ⟨_, _, -⟩ : IsRex e₁ := isRex_of_map_scal hs h₁.map_scal
  obtain ⟨_, _, -⟩ : IsRex e₂ := isRex_of_map_scal hs h₂.map_scal
  obtain ⟨G, hG, ⟨_, _, _⟩, ⟨i⟩⟩ := hq.exists_isEquivalence e₁ e₂ (by decide)
    (isRex_of_map_scal hs hu.map_scal : IsRex u') τ.2.2.2.2
  refine ⟨G, h₁, h₂, ⟨hG, fun x z => ?_⟩, π 0, π 1, γ, ⟨?_⟩⟩
  · exact (congrArg G.map (hs x z).symm).trans ((G.map_smul ..).trans (congrArg _ (G.map_id x)))
  · exact (Functor.isoWhiskerLeft (Functor.pi' fun j => (π j).functor) i).symm ≪≫
      Functor.isoWhiskerRight e G

/-- Readings pass along equivalences. -/
theorem IsReading.of_isEquiv {m : SegalGamma} {V V' : Displayed m (Fin 1)} {F : V' ⟶ V}
    (hF : IsEquiv F) {r : m ⟶ (1 : ℕ)} {A : CatCObj} {ε : V.Fib 0 r ⥤ A} (h : IsReading ε)
    {ε' : V'.Fib 0 r ⥤ A} (e : Map.fib F 0 r ⋙ ε ≅ ε') : IsReading ε' where
  isEquivalence := by
    have := hF.isEquivalence_fib 0 r
    have := h.isEquivalence
    exact Functor.isEquivalence_of_iso e
  map_scal x z := by
    have h₁ : ε.map ((Map.fib F 0 r).map (V'.scal x z)) = z • 𝟙 _ :=
      (congrArg ε.map (hF.map_scal x z)).trans (h.map_scal (F.obj x) z)
    refine (NatIso.naturality_1 e (V'.scal x z : x ⟶ x)).symm.trans
      ((congrArg (fun f => e.inv.app x ≫ f ≫ e.hom.app x) h₁).trans ?_)
    simp

/-- Readings of products pass along equivalences. -/
theorem IsProductReading.of_isEquiv {V V' : Displayed (2 : ℕ) (Fin 1)} {F : V' ⟶ V}
    (hF : IsEquiv F) {τ : CatCProducts} {ε₁ : V.Fib 0 (SegalGamma.segalMorphism 2 0) ⥤ τ.1}
    {ε₂ : V.Fib 0 (SegalGamma.segalMorphism 2 1) ⥤ τ.2.1} {ε₃ : V.Fib 0 foldMorphism ⥤ τ.2.2.1}
    (h : IsProductReading ε₁ ε₂ ε₃) {ε₁' : V'.Fib 0 (SegalGamma.segalMorphism 2 0) ⥤ τ.1}
    {ε₂' : V'.Fib 0 (SegalGamma.segalMorphism 2 1) ⥤ τ.2.1}
    {ε₃' : V'.Fib 0 foldMorphism ⥤ τ.2.2.1} (e₁ : Map.fib F 0 _ ⋙ ε₁ ≅ ε₁')
    (e₂ : Map.fib F 0 _ ⋙ ε₂ ≅ ε₂') (e₃ : Map.fib F 0 _ ⋙ ε₃ ≅ ε₃') :
    IsProductReading ε₁' ε₂' ε₃' where
  first := h.first.of_isEquiv hF e₁
  second := h.second.of_isEquiv hF e₂
  total := h.total.of_isEquiv hF e₃
  exists_iso := by
    obtain ⟨π₁, π₂, π₃, ⟨i⟩⟩ := h.exists_iso
    obtain ⟨π₁', ⟨i₁⟩⟩ := hF.exists_pushFunctor π₁
    obtain ⟨π₂', ⟨i₂⟩⟩ := hF.exists_pushFunctor π₂
    obtain ⟨π₃', ⟨i₃⟩⟩ := hF.exists_pushFunctor π₃
    exact ⟨π₁', π₂', π₃', ⟨Functor.isoWhiskerRight ((prodFunctorToFunctorProd _ _ _).mapIso
      ((Functor.isoWhiskerLeft π₁'.functor e₁.symm ≪≫ Functor.isoWhiskerRight i₁ ε₁).prod
        (Functor.isoWhiskerLeft π₂'.functor e₂.symm ≪≫ Functor.isoWhiskerRight i₂ ε₂)))
          (Functor.uncurry.obj τ.2.2.2.1) ≪≫
      Functor.isoWhiskerLeft (Map.fib F 0 _) i ≪≫ (Functor.isoWhiskerRight i₃ ε₃).symm ≪≫
        Functor.isoWhiskerLeft π₃'.functor e₃⟩⟩

end FurtherProofs.CatC.Displayed
