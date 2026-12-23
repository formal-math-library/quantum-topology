import Canon.Bridge.Proofs.HigherCat.Completion.Transfer
import Canon.Bridge.Proofs.HigherCat.HoMonoidal.Diagram
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.GammaMappingSpace

/-!
# Maps out of completions of replacements

A completion of a replacement, value by value, of a functor on Segal's category has the universal
property for mapping spaces into complete values, so every map from the functor to a fibrant one
with complete values extends along it, uniquely up to homotopy.

## Main results

* `HigherCat.Bridge.isWeakEquivalence_precomp_of_isCompletion`: the property, value by value.
* `HigherCat.Bridge.exists_extension_of_isCompletion`: the extension.
-/

universe u

open CategoryTheory Simplicial Opposite
open Canon (mapSpace)

namespace HigherCat.Bridge

variable {n : ℕ}

/-- A completion between spaces with Kan levels has the universal property of completions for
mapping spaces into fibrant complete spaces. -/
theorem isWeakEquivalence_precomp_of_isCompletion_of_kan {X Y Z : NUpleSimplicialSpace.{u} n}
    {g : X ⟶ Y} (hg : IsCompletion g) (kX : ∀ K, SSet.KanComplex (X.obj K))
    (kY : ∀ K, SSet.KanComplex (Y.obj K))
    (hZ : Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace Z)
    (hZ' : Canon.IsInjectivelyFibrant Z) :
    Canon.IsWeakEquivalence (mapSpace.precomp g Z) := by
  obtain ⟨L, η, hL⟩ := Canon.MultiSimplicialSpace.exists_completion_functor.{u} n
  have hX : Canon.MultiSimplicialSpace.IsCompletion (η.app X) :=
    Canon.MultiSimplicialSpace.isCompletion_of_completionCells (canon_isNFoldSegalSpace hg.1 kX)
      (hL _).1 (hL _).2
  have hY : Canon.MultiSimplicialSpace.IsCompletion (η.app Y) :=
    Canon.MultiSimplicialSpace.isCompletion_of_completionCells
      (canon_isNFoldSegalSpace hg.2.1.1 kY) (hL _).1 (hL _).2
  have hl := hg.isWeakEquivalence_app_map_completion η
    ⟨hg.1, isCompleteNFoldSegal_of_canon hX.isComplete, isDwyerKanEquivalence_of_universal hX⟩
    ⟨hg.2.1.1, isCompleteNFoldSegal_of_canon hY.isComplete, isDwyerKanEquivalence_of_universal hY⟩
  have h₁ : Canon.IsWeakEquivalence (mapSpace.precomp (η.app X ≫ L.map g) Z) := by
    rw [mapSpace.precomp_comp]
    exact (mapSpace.isWeakEquivalence_precomp_of_levelwise
      (fun K => (isWeakEquivalence_iff _).2 (hl K)) hZ').comp (hX.universal Z hZ hZ')
  have e : g ≫ η.app Y = η.app X ≫ L.map g := η.naturality g
  rw [← e, mapSpace.precomp_comp] at h₁
  exact (Canon.IsWeakEquivalence.comp_iff_right (hY.universal Z hZ hZ')).1 h₁

/-- A completion of a replacement has the universal property of completions for mapping spaces
into fibrant complete spaces. -/
theorem isWeakEquivalence_precomp_of_isCompletion {A P B Z : NUpleSimplicialSpace.{u} n}
    {j : A ⟶ P} {i : P ⟶ B} (hj : ∀ K, IsWeakEquivalence (j.app K)) (hi : IsCompletion i)
    (hZ : Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace Z)
    (hZ' : Canon.IsInjectivelyFibrant Z) :
    Canon.IsWeakEquivalence (mapSpace.precomp (j ≫ i) Z) := by
  let W : NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} n :=
    (Functor.whiskeringRight _ _ _).obj kanReplacement
  let N : 𝟭 (NUpleSimplicialSpace.{u} n) ⟶ W :=
    { app := fun X =>
        { app := fun K => kanReplacementUnit.app (X.obj K)
          naturality := fun _ _ g => kanReplacementUnit.naturality (X.map g) }
      naturality := fun _ _ g => NatTrans.ext (funext fun K =>
        kanReplacementUnit.naturality (g.app K)) }
  have hW : ∀ X K, SSet.KanComplex ((W.obj X).obj K) := fun _ _ => kanComplex_kanReplacement_obj _
  have hN : ∀ X K, IsWeakEquivalence ((N.app X).app K) := fun _ _ =>
    isWeakEquivalence_kanReplacementUnit_app _
  have level : ∀ {X Y : NUpleSimplicialSpace.{u} n} {g : X ⟶ Y},
      (∀ K, IsWeakEquivalence (g.app K)) → Canon.IsWeakEquivalence (mapSpace.precomp g Z) :=
    fun hg => mapSpace.isWeakEquivalence_precomp_of_levelwise
      (fun K => (isWeakEquivalence_iff _).2 (hg K)) hZ'
  have hf : Canon.IsWeakEquivalence (mapSpace.precomp (W.map (j ≫ i)) Z) :=
    isWeakEquivalence_precomp_of_isCompletion_of_kan (hi.map_kanReplacement hj hW hN) (hW A) (hW B)
      hZ hZ'
  have h₁ : Canon.IsWeakEquivalence (mapSpace.precomp (N.app A ≫ W.map (j ≫ i)) Z) := by
    rw [mapSpace.precomp_comp]
    exact hf.comp (level (hN A))
  have e : (j ≫ i) ≫ N.app B = N.app A ≫ W.map (j ≫ i) := N.naturality _
  rw [← e, mapSpace.precomp_comp] at h₁
  exact (Canon.IsWeakEquivalence.comp_iff_right (level (hN B))).1 h₁

/-- A functor on Segal's category as one diagram on `Γ × (Δ^op)^n` of the other part of the library. -/
def toGammaSpace (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) : Canon.GammaSpace.{u} n :=
  Functor.uncurry.obj (fromCanonGamma ⋙ A)

/-- A natural map of functors on Segal's category as one of diagrams. -/
def toGammaSpaceMap {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (f : A ⟶ B) :
    toGammaSpace A ⟶ toGammaSpace B :=
  Functor.uncurry.map (Functor.whiskerLeft fromCanonGamma f)

variable {A B T : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- Every map of diagrams comes from a natural map. -/
theorem exists_toGammaSpaceMap_eq (g : toGammaSpace A ⟶ toGammaSpace B) :
    ∃ f : A ⟶ B, toGammaSpaceMap f = g := by
  let g' : fromCanonGamma ⋙ A ⟶ fromCanonGamma ⋙ B :=
    (Functor.fullyFaithfulUncurry (C := _) (D := _) (E := _)).preimage g
  refine ⟨{ app := fun m => g'.app (toCanonGamma.obj m), naturality := fun m k a => ?_ }, ?_⟩
  · have h := g'.naturality (toCanonGamma.map a)
    simp only [Functor.comp_map, fromCanonGamma_map_toCanonGamma] at h
    exact h
  · refine Eq.trans ?_ ((Functor.fullyFaithfulUncurry (C := _) (D := _) (E := _)).map_preimage g)
    rfl

/-- The values of the diagram are those of the functor. -/
noncomputable def toGammaSpaceLevel (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (m : ℕ) :
    (toGammaSpace A).level m ≅ A.obj m :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {K L} u => by
    change ((A.map (fromCanonGamma.map (𝟙 _))).app K ≫ (A.obj m).map u) ≫ 𝟙 _ = 𝟙 _ ≫ _
    simp

/-- A levelwise weak equivalence followed by a completion at each value is local at each level. -/
theorem isLevelwiseLocal_of_isCompletion {P : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (j : A ⟶ P) (i : P ⟶ B) (hj : ∀ m K, IsWeakEquivalence ((j.app m).app K))
    (hi : ∀ m, IsCompletion (i.app m)) :
    Canon.GammaSpace.IsLevelwiseLocal (toGammaSpaceMap (j ≫ i)) := fun m Z hZ hZ' => by
  have key : (Functor.curry.map (toGammaSpaceMap (j ≫ i))).app (Canon.SegalGamma.mk m) =
      (toGammaSpaceLevel A m).hom ≫ (j.app m ≫ i.app m) ≫ (toGammaSpaceLevel B m).inv := by
    refine NatTrans.ext (funext fun K => ?_)
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [key]
  show Canon.IsWeakEquivalence (mapSpace.precomp (J := (Canon.MultiSimplex n)ᵒᵖ) _ Z)
  erw [mapSpace.precomp_comp, mapSpace.precomp_comp]
  have iso : ∀ {X Y : NUpleSimplicialSpace.{u} n} (e : X ≅ Y),
      Canon.IsWeakEquivalence (mapSpace.precomp e.hom Z) := fun e =>
    mapSpace.isWeakEquivalence_precomp_of_levelwise
      (fun K => Canon.IsWeakEquivalence.of_isIso (e.hom.app K)) hZ'
  exact ((iso (toGammaSpaceLevel B m).symm).comp
    (isWeakEquivalence_precomp_of_isCompletion (hj m) (hi m) hZ hZ')).comp
      (iso (toGammaSpaceLevel A m))

/-- **Maps extend along completions of replacements.** A map from `A` to a fibrant functor with
complete values extends to the completion up to homotopy, and the extension is unique up to
homotopy. -/
theorem exists_extension_of_isCompletion {P : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (j : A ⟶ P) (i : P ⟶ B) (hj : ∀ m K, IsWeakEquivalence ((j.app m).app K))
    (hi : ∀ m, IsCompletion (i.app m))
    (hT : ∀ m, Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace (T.obj m))
    (hT' : Canon.IsInjectivelyFibrant (toGammaSpace T)) (f : A ⟶ T) :
    ∃ Z : B ⟶ T,
      SSet.π₀.mk (mapSpace.ofHom (toGammaSpaceMap (j ≫ i ≫ Z))) =
          SSet.π₀.mk (mapSpace.ofHom (toGammaSpaceMap f)) ∧
      (∀ m K, Canon.IsHomotopic ((j.app m).app K ≫ (i.app m).app K ≫ (Z.app m).app K)
        ((f.app m).app K)) ∧
      ∀ Z' : B ⟶ T,
        SSet.π₀.mk (mapSpace.ofHom (toGammaSpaceMap (j ≫ i ≫ Z'))) =
            SSet.π₀.mk (mapSpace.ofHom (toGammaSpaceMap f)) →
          SSet.π₀.mk (mapSpace.ofHom (toGammaSpaceMap Z')) =
            SSet.π₀.mk (mapSpace.ofHom (toGammaSpaceMap Z)) := by
  have hlevel : ∀ m, ((toGammaSpace T).level m).IsCompleteNFoldSegalSpace := fun m =>
    (hT m).of_levelwise (F := (toGammaSpaceLevel T m).inv)
      (fun K => Canon.IsWeakEquivalence.of_isIso ((toGammaSpaceLevel T m).inv.app K))
      (hT'.gammaLevel (Canon.SegalGamma.mk m)).kanComplex_obj
  have hb := Canon.GammaSpace.bijective_mapπ₀_precomp
    (isLevelwiseLocal_of_isCompletion j i hj hi) hlevel hT'
  have hcomp : ∀ Z' : B ⟶ T, SSet.mapπ₀ (mapSpace.precomp (toGammaSpaceMap (j ≫ i))
      (toGammaSpace T)) (SSet.π₀.mk (mapSpace.ofHom (toGammaSpaceMap Z'))) =
        SSet.π₀.mk (mapSpace.ofHom (toGammaSpaceMap (j ≫ i ≫ Z'))) := fun Z' => by
    rw [SSet.mapπ₀_mk, mapSpace.precomp_ofHom, ← Category.assoc]
    exact congrArg (fun g => SSet.π₀.mk (mapSpace.ofHom g))
      ((Functor.uncurry.map_comp _ _).symm.trans
        (congrArg _ (Functor.whiskerLeft_comp _ _ _).symm))
  obtain ⟨c, hc⟩ := hb.2 (SSet.π₀.mk (mapSpace.ofHom (toGammaSpaceMap f)))
  obtain ⟨φ, rfl⟩ := c.mk_surjective
  obtain ⟨g, rfl⟩ := mapSpace.ofHom_surjective φ
  obtain ⟨Z, rfl⟩ := exists_toGammaSpaceMap_eq g
  rw [hcomp] at hc
  exact ⟨Z, hc, fun m K => mapSpace.isHomotopic_app_of_π₀_eq hT' hc (Canon.SegalGamma.mk m, K),
    fun Z' h => hb.1 (((hcomp Z').trans (h.trans hc.symm)).trans (hcomp Z).symm)⟩

end HigherCat.Bridge
