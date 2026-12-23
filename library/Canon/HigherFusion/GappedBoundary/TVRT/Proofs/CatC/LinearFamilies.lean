/-
Functors between families of linear categories that are right exact over maps to `⟨1⟩`.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.NaturalFamilies
import Canon.Lemmas.FurtherProofs.CatC.MapBijective
import Canon.Lemmas.FurtherProofs.CatC.Proofs.KellyTargets

/-!
# Functors that are right exact over maps to `⟨1⟩`

Right exact functors on the objects over a map to `⟨1⟩` and their transformations are known on the
objects that are moved there. A family of right exact functors gives a functor between the
categories of families of objects, which stays right exact when the objects move to `⟨1⟩`.

## Main definitions

* `FurtherProofs.CatC.Displayed.IsLinearFamily`: families of finitely cocomplete linear
  categories with given linear structures.
* `FurtherProofs.CatC.Displayed.IsRexOver`: functors that are right exact after moving objects to
  `⟨1⟩`.

## Main results

* `FurtherProofs.CatC.Displayed.IsLinearFamily.bijective_whiskerLeft`: transformations are known
  on the objects that are moved.
* `FurtherProofs.CatC.Displayed.exists_isRexOver`: families of right exact functors.
-/

open CategoryTheory CategoryTheory.Limits HigherCat

namespace FurtherProofs.CatC.Displayed

variable {m : SegalGamma}

section Family

variable (V : Displayed m (Fin 1)) [∀ r : m ⟶ (1 : ℕ), Preadditive (V.Fib 0 r)]
  [∀ r : m ⟶ (1 : ℕ), Linear ℂ (V.Fib 0 r)]

/-- The given linear structures on the categories over maps to `⟨1⟩` are those of a family of
finitely cocomplete linear categories. -/
structure IsLinearFamily : Prop extends V.IsRexFamily where
  /-- They have the given scalars. -/
  smul_id : ∀ {r : m ⟶ (1 : ℕ)} (x : V.Fib 0 r) (z : ℂ), z • 𝟙 x = V.scal x z
  /-- Moving objects is a Kelly product. -/
  exists_kelly : ∀ {k : SegalGamma} (r : m ⟶ k) (g : k ⟶ (1 : ℕ)),
    ∃ (π : ∀ j : Fin k, V.PushFunctor (le_refl 0) r (SegalGamma.segalMorphism k j))
      (γ : V.PushFunctor (le_refl 0) r g)
      (q : (∀ j : Fin k, V.Fib 0 (r ≫ SegalGamma.segalMorphism k j)) ⥤ V.Fib 0 (r ≫ g)),
      Nonempty (Functor.pi' (fun j => (π j).functor) ⋙ q ≅ γ.functor) ∧
        IsKelly {j | g.hom.toFun j.succ ≠ 0} q

variable {V} {E : Type} [SmallCategory E] [Preadditive E] [Linear ℂ E]

/-- Transformations of right exact functors are known on the objects that are moved. -/
theorem IsLinearFamily.bijective_whiskerLeft (hV : V.IsLinearFamily) {k : SegalGamma} {r : m ⟶ k}
    {g : k ⟶ (1 : ℕ)} (γ : V.PushFunctor (le_refl 0) r g) {G G' : V.Fib 0 (r ≫ g) ⥤ E}
    (hG : IsRex G) (hG' : IsRex G') :
    Function.Bijective (((Functor.whiskeringLeft _ _ E).obj γ.functor).map : (G ⟶ G') → _) := by
  obtain ⟨π, γ', q, ⟨e⟩, hq⟩ := hV.exists_kelly r g
  obtain ⟨e'⟩ := γ'.nonempty_iso γ
  have := hV.isEquivalence_pi π
  have h := (Functor.FullyFaithful.ofFullyFaithful ((Functor.whiskeringLeft _ _ E).obj
    (Functor.pi' fun j => (π j).functor))).map_bijective (q ⋙ G) (q ⋙ G')
  exact map_bijective_of_iso ((Functor.whiskeringLeft _ _ E).mapIso (e ≪≫ e')) (.refl _) (.refl _)
    (h.comp (hq.bijective_whiskerLeft_small hG hG'))

/-- Transformations of right exact functors of moved objects are known on the objects that are moved
from `𝟙`. -/
theorem IsLinearFamily.bijective_whiskerLeft_comp (hV : V.IsLinearFamily) {k : SegalGamma}
    {r : m ⟶ k} {g : k ⟶ (1 : ℕ)} (κ : V.PushFunctor (le_refl 0) (𝟙 m) r)
    (γ : V.PushFunctor (le_refl 0) r g) {G G' : V.Fib 0 (r ≫ g) ⥤ E} (hG : IsRex G)
    (hG' : IsRex G') : Function.Bijective (((Functor.whiskeringLeft _ _ E).obj κ.functor).map :
      (γ.functor ⋙ G ⟶ γ.functor ⋙ G') → _) :=
  (Function.Bijective.of_comp_iff _ (hV.bijective_whiskerLeft γ hG hG')).1
    (hV.bijective_whiskerLeft (κ.comp γ) hG hG')

end Family

variable {V V' : Displayed m (Fin 1)} [∀ r : m ⟶ (1 : ℕ), Preadditive (V.Fib 0 r)]
  [∀ r : m ⟶ (1 : ℕ), Linear ℂ (V.Fib 0 r)] [∀ r : m ⟶ (1 : ℕ), Preadditive (V'.Fib 0 r)]
  [∀ r : m ⟶ (1 : ℕ), Linear ℂ (V'.Fib 0 r)]

/-- Right exact functors keep scalars. -/
theorem IsLinearFamily.map_scal (hV : V.IsLinearFamily) (hV' : V'.IsLinearFamily)
    {r : m ⟶ (1 : ℕ)} {F : V.Fib 0 r ⥤ V'.Fib 0 r} (hF : IsRex F) (x : V.Fib 0 r) (z : ℂ) :
    F.map (V.scal x z) = V'.scal (F.obj x) z := by
  obtain ⟨_, _, _⟩ := hF
  rw [← hV.smul_id, ← hV'.smul_id, F.map_smul, F.map_id]

/-- Functors that preserve finite colimits and keep scalars are right exact. -/
theorem IsLinearFamily.isRex (hV : V.IsLinearFamily) (hV' : V'.IsLinearFamily)
    {r : m ⟶ (1 : ℕ)} {F : V.Fib 0 r ⥤ V'.Fib 0 r} (hF : PreservesFiniteColimits F)
    (h : ∀ (x : V.Fib 0 r) (z : ℂ), F.map (V.scal x z) = V'.scal (F.obj x) z) : IsRex F :=
  have := hV.hasFiniteColimits r
  have := hV'.hasFiniteColimits r
  isRex_of_map_scal hV.smul_id fun x z => (h x z).trans (hV'.smul_id _ z).symm

/-- Functors to the objects over `r ≫ g` that are right exact after moving objects to `⟨1⟩`. -/
def IsRexOver {k l : SegalGamma} {r : m ⟶ k} (g : k ⟶ l) (H : V.Fib 0 r ⥤ V'.Fib 0 (r ≫ g)) :
    Prop :=
  ∀ (h : l ⟶ (1 : ℕ)) (γ : V.PushFunctor (le_refl 0) r (g ≫ h)),
    ∃ (K : V.Fib 0 (r ≫ g ≫ h) ⥤ V'.Fib 0 (r ≫ g ≫ h))
      (c : V'.Cross (r := r ≫ g) h H (γ.functor ⋙ K)), IsRex K ∧ ∀ x, V'.IsCocart (c.app x)

theorem IsRexOver.comp_push (hV : V.IsRexFamily) {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l}
    {H : V.Fib 0 (r ≫ g) ⥤ V'.Fib 0 (r ≫ g)} (hH : IsRexOver (r := r ≫ g) (𝟙 l) H)
    (γ : V.PushFunctor (le_refl 0) r g) : IsRexOver g (γ.functor ⋙ H) := fun h δ => by
  obtain ⟨ε⟩ := hV.nonempty_pushFunctor (r ≫ g) h
  obtain ⟨K, c, hK, hc⟩ := hH h ε
  obtain ⟨e⟩ := (γ.comp ε).nonempty_iso δ
  exact ⟨K, (c.whisker γ.functor).compTrans (Functor.isoWhiskerRight e K).hom, hK,
    Cross.isCocart_compTrans (σ := c.whisker γ.functor) (fun x => hc _)
      (Functor.isoWhiskerRight e K)⟩

theorem IsRexOver.isRex {r : m ⟶ (1 : ℕ)} {H : V.Fib 0 r ⥤ V'.Fib 0 r}
    (hH : IsRexOver (CategoryStruct.id (obj := SegalGamma) (1 : ℕ)) H) : IsRex H := by
  obtain ⟨K, c, hK, hc⟩ := hH (𝟙 _) (PushFunctor.refl V 0 r)
  have : ∀ x, IsIso (X := H.obj x) (Y := K.obj x) (c.app x) := fun x => IsCocart.isIso (hc x)
  exact hK.of_iso (NatIso.ofComponents
    (fun x => asIso (X := H.obj x) (Y := K.obj x) (c.app x)) fun f => c.naturality f).symm

/-- A family of right exact functors over maps to `⟨1⟩` gives a functor that is right exact after
moving objects to `⟨1⟩`. -/
theorem exists_isRexOver (hV : V.IsLinearFamily) (hV' : V'.IsLinearFamily) {k : ℕ}
    {r : m ⟶ k} (π : ∀ j : Fin k, V.PushFunctor (le_refl 0) r (SegalGamma.segalMorphism k j))
    {L : ∀ j : Fin k, V.Fib 0 (r ≫ SegalGamma.segalMorphism k j) ⥤
      V'.Fib 0 (r ≫ SegalGamma.segalMorphism k j)} (hL : ∀ j, IsRex (L j)) :
    ∃ (H : V.Fib 0 r ⥤ V'.Fib 0 r)
      (c : ∀ j, V'.Cross (SegalGamma.segalMorphism k j) H ((π j).functor ⋙ L j)),
      (∀ j x, V'.IsCocart ((c j).app x)) ∧
        IsRexOver (r := r) (CategoryStruct.id (obj := SegalGamma) k) H := by
  have π' := fun j => (hV'.nonempty_pushFunctor r (SegalGamma.segalMorphism k j)).some
  have := hV'.isEquivalence_pi π'
  let P := Functor.pi' fun j => (π j).functor
  let P' := Functor.pi' fun j => (π' j).functor
  let H := P ⋙ Functor.pi L ⋙ P'.inv
  let e : H ⋙ P' ≅ P ⋙ Functor.pi L :=
    Functor.isoWhiskerLeft (P ⋙ Functor.pi L) P'.asEquivalence.counitIso
  refine ⟨H, fun j => ((π' j).cross.whisker H).compTrans
    (Functor.isoWhiskerRight e (Pi.eval _ j)).hom, fun j => Cross.isCocart_compTrans
      (fun x => (π' j).isCocart _) (Functor.isoWhiskerRight e (Pi.eval _ j)), fun h γ => ?_⟩
  obtain ⟨π₁, γ₁, q₁, ⟨e₁⟩, hq₁⟩ := hV.exists_kelly r h
  obtain ⟨π₂, γ₂, q₂, ⟨e₂⟩, hq₂⟩ := hV'.exists_kelly r h
  have := hV'.hasFiniteColimits (r ≫ h)
  have := fun j => hV.hasFiniteColimits (r ≫ SegalGamma.segalMorphism k j)
  obtain ⟨K, hK, ⟨i⟩⟩ := hq₁.exists_extension_small (hq₂.isMultiRex.pi hL)
  obtain ⟨e₃⟩ := γ₁.nonempty_iso γ
  let a₁ : P ≅ Functor.pi' fun j => (π₁ j).functor :=
    NatIso.pi' fun j => ((π j).nonempty_iso (π₁ j)).some
  let a₂ : (Functor.pi' fun j => (π₂ j).functor) ≅ P' :=
    NatIso.pi' fun j => ((π₂ j).nonempty_iso (π' j)).some
  let e₄ : H ⋙ γ₂.functor ≅ γ.functor ⋙ K :=
    Functor.isoWhiskerLeft H (e₂.symm ≪≫ Functor.isoWhiskerRight a₂ q₂) ≪≫
      Functor.isoWhiskerRight e q₂ ≪≫ Functor.isoWhiskerRight a₁ (Functor.pi L ⋙ q₂) ≪≫
        Functor.isoWhiskerLeft (Functor.pi' fun j => (π₁ j).functor) i.symm ≪≫
          Functor.isoWhiskerRight (e₁ ≪≫ e₃) K
  exact ⟨K, (γ₂.cross.whisker H).compTrans e₄.hom, hK,
    Cross.isCocart_compTrans (fun x => γ₂.isCocart _) e₄⟩

end FurtherProofs.CatC.Displayed
