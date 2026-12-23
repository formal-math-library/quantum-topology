import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.LiftDwyerKan
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.NerveLiftFaithful
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.StrictRow
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.StringColumn
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.ToChains
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.ToChainsEquivalence
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.VertexFibrations
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.LiftedTarget
import Canon.Lemmas.HigherCat.NUplePi
import Canon.Lemmas.FurtherProofs.CatC.Proofs.FullyFaithfulExtension

/-!
# Fully faithful maps out of a small model

A symmetric monoidal 2-category with a small injectively fibrant model maps to the nerve of a
diagram of categories as soon as the categories of strings in the model do. The map is fully
faithful if the functors between the categories of strings are, and essentially surjective on the
strings between two objects.

## Main results

* `FurtherProofs.CatC.exists_loopMap`
-/

open CategoryTheory HigherCat Simplicial Opposite HigherCat.NUpleSimplicialSpace
  BraidedDualizability.BrTensModel.Universe CobordismLurie FurtherProofs.TVRT

universe u

noncomputable section

namespace FurtherProofs.CatC

/-- The map from the strict part to the space of the categories of strings is a levelwise weak
equivalence. -/
theorem isWeakEquivalence_toStringCats
    {η : 𝟭 (NUpleSimplicialSpace.{u} 1) ⟶ hoCatFunctor 0 ⋙ chainNerve}
    (hη : ∀ W, Nonempty (hoCat.map (η.app W) ≅ toHoCat (Cat.of (hoCat W))))
    {L : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {m : SegalGamma}
    (hf : HasVertexFibrations (L.obj m)) (hL : IsNCategory (L.obj m))
    (K : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((toStringCats L η).app m).app K) := by
  have : IsIso (consEta K.unop) := (isIso_pi_iff _).2 fun j => by
    fin_cases j <;> exact inferInstanceAs (IsIso (𝟙 _))
  exact (isWeakEquivalence_of_isIso ((strictPart.obj (L.obj m)).map (consEta K.unop).op)).comp
    (isWeakEquivalence_toChains hη (isNCategory_strictRow hf hL (op (K.unop 0))) _)

/-- Fully faithful maps compose. -/
theorem fullyFaithful_comp {n : ℕ} {X Y Z : NUpleSimplicialSpace.{u} (n + 1)} {f : X ⟶ Y}
    {g : Y ⟶ Z} (hf : ∀ x y, IsDwyerKanEquivalence (homSpaceMap f x y))
    (hg : ∀ x y, IsDwyerKanEquivalence (homSpaceMap g x y)) (hZ : IsNFoldSegal Z) (x y : X.Obj) :
    IsDwyerKanEquivalence (homSpaceMap (f ≫ g) x y) := by
  rw [homSpaceMap_comp]
  exact (hf x y).comp_of_isNFoldSegal (hg _ _) (hZ.homSpace _ _)

/-- **Fully faithful maps from functors between categories of strings.** A space `M` with a small
injectively fibrant model `L` maps fully faithfully to every space that contains the nerve of a
diagram of categories fully faithfully, if the categories of strings of `L` map to the diagram and
the functors are bijective on morphisms and essentially surjective on the strings between two
objects. -/
theorem exists_loopMap {M : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2}
    {Z L : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {ζ : liftGamma.{1} Z ⟶ M}
    (hζ : ∀ m, IsDwyerKanEquivalence (ζ.app m)) (hM : ∀ m, IsNFoldSegal (M.obj m))
    (hZ : ∀ m, IsNFoldSegal (Z.obj m)) {r : Z ⟶ L}
    (hr : ∀ m K, IsWeakEquivalence ((r.app m).app K))
    (hL : Canon.IsInjectivelyFibrant (Bridge.toGammaSpace L))
    (hLc : ∀ m, IsCompleteNFoldSegal (L.obj m)) (hLn : IsNCategory (L.obj (1 : ℕ)))
    {Q' : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{1, 1}} [IsDiscrete (Q'.obj ((1 : ℕ), op ⦋0⦌))]
    {J : ∀ p, (stringCats L).obj p ⥤ Q'.obj p}
    (hJ : ∀ {p p' : SegalGamma × SimplexCategoryᵒᵖ} (f : p ⟶ p'),
      ((stringCats L).map f).toFunctor ⋙ J p' = J p ⋙ (Q'.map f).toFunctor)
    (hb : ∀ {x y : (stringCats L).obj ((1 : ℕ), op ⦋0⦌)}
      (s s' : Strings (C := (Functor.curry.obj (stringCats L)).obj (1 : ℕ)) ![x, y]),
      Function.Bijective fun u : s.obj ⟶ s'.obj => (J ((1 : ℕ), op ⦋1⦌)).map u)
    (he : ∀ (x y : (stringCats L).obj ((1 : ℕ), op ⦋0⦌)) (e : Strings (C := column Q' (1 : ℕ))
        ![(J ((1 : ℕ), op ⦋0⦌)).obj x, (J ((1 : ℕ), op ⦋0⦌)).obj y]),
      ∃ s : Strings (C := (Functor.curry.obj (stringCats L)).obj (1 : ℕ)) ![x, y],
        Nonempty ((J ((1 : ℕ), op ⦋1⦌)).obj s.obj ≅ e.obj))
    {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} {i : nerveGamma Q' ⟶ K}
    (hi : ∀ x y, IsDwyerKanEquivalence (homSpaceMap (i.app (1 : ℕ)) x y))
    (hK : ∀ m, IsCompleteNFoldSegal (K.obj m))
    (hK' : Canon.IsInjectivelyFibrant (Bridge.toGammaSpace K)) :
    ∃ g : M ⟶ K, ∀ x y, IsDwyerKanEquivalence (homSpaceMap (g.app (1 : ℕ)) x y) := by
  obtain ⟨η, hη⟩ := exists_toChains.{0}
  have hf := fun m => hasVertexFibrations hL m
  have hS := fun m => isNFoldSegal_strictPart (hf m) (hLc m).1
  let X := L ⋙ strictPart
  let up {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (φ : A ⟶ B) :
      liftGamma.{1} A ⟶ liftGamma.{1} B := Functor.whiskerRight φ _
  let w : X ⟶ L := Functor.whiskerLeft L strictPartι
  let f : liftGamma.{1} X ⟶ K := up (toStringCats L η) ≫ nerveLift J hJ ≫ i
  have hw : ∀ m, IsDwyerKanEquivalence ((up w).app m) := fun m =>
    isDwyerKanEquivalence_uliftFunctor (isDwyerKanEquivalence_strictPartι (hf m) (hLc m).1)
  have hu {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {φ : A ⟶ B}
      (hA : IsNFoldSegal (A.obj (1 : ℕ))) (hB : ∀ K, SSet.KanComplex ((B.obj (1 : ℕ)).obj K))
      (hφ : ∀ K, IsWeakEquivalence ((φ.app (1 : ℕ)).app K)) :
      ∀ x y, IsDwyerKanEquivalence (homSpaceMap ((up φ).app (1 : ℕ)) x y) := fun x y =>
    (isDwyerKanEquivalence_uliftFunctor (isDwyerKanEquivalence_of_forall_isWeakEquivalence
      (φ.app (1 : ℕ)) hA.kanComplex_level hB hφ)).2 x y
  have := isDiscrete_stringCats L (1 : ℕ)
  have hff : ∀ x y, IsDwyerKanEquivalence (homSpaceMap (f.app (1 : ℕ)) x y) :=
    fullyFaithful_comp (hu (hS (1 : ℕ)) (fun K => kanComplex_coreNerve _)
      (isWeakEquivalence_toStringCats hη (hf (1 : ℕ)) hLn))
      (fullyFaithful_comp (isDwyerKanEquivalence_homSpaceMap_nerveLift hJ (1 : ℕ) hb he) hi
        (hK (1 : ℕ)).1) (hK (1 : ℕ)).1
  obtain ⟨g₁, hg₁⟩ := exists_fullyFaithful_extension
    (fun m => AnyUniverse.isNFoldSegal_uliftFunctor (hS m))
    (fun m => AnyUniverse.isNFoldSegal_uliftFunctor (hLc m).1) hw hK hK' hff
  have hg₂ : ∀ x y, IsDwyerKanEquivalence (homSpaceMap ((up r ≫ g₁).app (1 : ℕ)) x y) :=
    fullyFaithful_comp (hu (hZ (1 : ℕ)) (fun K => (hLc (1 : ℕ)).2.1 K.unop) (hr (1 : ℕ))) hg₁
      (hK (1 : ℕ)).1
  exact exists_fullyFaithful_extension (fun m => AnyUniverse.isNFoldSegal_uliftFunctor (hZ m)) hM hζ
    hK hK' hg₂

end FurtherProofs.CatC
