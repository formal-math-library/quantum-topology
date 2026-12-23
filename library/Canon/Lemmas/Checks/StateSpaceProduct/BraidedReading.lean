/-
Readings of closed cells in modules that are braided functors.
-/
import Canon.Lemmas.CategoryTheory.BraidedToModules
import Canon.Lemmas.Checks.StateSpaceProduct.StateSpaces
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.NaturalFamily
import Canon.Lemmas.HigherCat.HoMonoidalBraided
import Canon.Lemmas.HigherCat.LoopGammaMonoidal

/-!
# Braided readings of closed cells

The closed cells of a symmetric monoidal Segal space are again symmetric monoidal, and so are those
of its resolution, where field theories take their values.  So the homotopy category of the closed
cells of the resolution has a symmetric monoidal structure.

A functor from it to modules that turns monoidal products into tensor products, naturally, is
braided as soon as the value at the unit is free on a generator of which all elements of all values
are images: the coherence laws hold automatically.

## Main statements

* `Supplements.isSymmetricMonoidal_closedCellsGamma`,
  `Supplements.isSymmetricMonoidal_closedCellsGamma_resolution`: closed cells are
  symmetric monoidal.
* `Supplements.nonempty_braided_of_isMultiplicative`: the criterion for braided
  functors.
-/

universe v u

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace
open Checks.StateSpaceProduct

namespace Supplements

section ClosedCells

variable {k : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} (1 + k)}

/-- The closed cells of a symmetric monoidal Segal space form a symmetric monoidal Segal space. -/
theorem isSymmetricMonoidal_closedCellsGamma (hA : IsSymmetricMonoidal A)
    (e : (A.obj (0 : ℕ)).Obj) : IsSymmetricMonoidal (closedCellsGamma k A) := by
  have kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K) := fun m K =>
    (hA.1 m).1.kanComplex_obj ⟨0, by omega⟩ K.unop
  exact (FurtherTheory.FusionLoops.HigherCat.isSymmetricMonoidal_iff_of_levelwise (loopToCells A e)
    (fun m K => kanComplex_iteratedLooping_obj k (kA m) _ K)
    (fun m K => kanComplex_relLooping_obj k _ (kA _) (kA m) K)
    fun m K => isWeakEquivalence_loopToRel_app k _ e (kA _) (kA m)
      hA.isWeakEquivalence_toUnit_obj_zero K).1 (hA.loopGamma e)

/-- The closed cells of the resolution of a symmetric monoidal Segal space form one, too. -/
theorem isSymmetricMonoidal_closedCellsGamma_resolution (hA : IsSymmetricMonoidal A)
    (e : (A.obj (0 : ℕ)).Obj) :
    IsSymmetricMonoidal (closedCellsGamma k (symmMonoidalFun.resolution A)) :=
  isSymmetricMonoidal_closedCellsGamma
    ((FurtherTheory.FusionLoops.HigherCat.isSymmetricMonoidal_iff_of_levelwise
      (symmMonoidalFun.resolutionUnit A)
      (fun m K => (hA.1 m).1.kanComplex_obj ⟨0, by omega⟩ K.unop) (fun _ _ => inferInstance)
      (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A)).1 hA)
    (objMap ((symmMonoidalFun.resolutionUnit A).app (0 : ℕ)) e)

/-- A reading of the closed cells of the resolution of a symmetric monoidal target is
multiplicative when it is so on the values of the identity. -/
theorem isMultiplicative_resolution_of_closedCellsValue (hA : IsSymmetricMonoidal A)
    (e : (A.obj (0 : ℕ)).Obj)
    {C : Type*} [Category* C] {m : C × C ⥤ C}
    {V : hoCat (closedCells k (n := 1) (symmMonoidalFun.resolution A)) ⥤ C}
    (h : IsMultiplicative (closedCellsGamma k A)
      (hoCat.map (symmMonoidalFun.closedCellsValue k (symmMonoidalFun.ofNatTrans (𝟙 A))) ⋙ V) m) :
    IsMultiplicative (closedCellsGamma k (symmMonoidalFun.resolution A)) V m := by
  have := isEquivalence_loopToResolution e hA (2 : ℕ)
  refine IsMultiplicative.of_comp (loopToResolution A e) ?_
  have h₁ : symmMonoidalFun.closedCellsValue k (symmMonoidalFun.ofNatTrans (𝟙 A)) =
      closedCellsMap k (symmMonoidalFun.resolutionUnit A) :=
    (symmMonoidalFun.closedCellsMap_strictify_ofNatTrans k (𝟙 A)).trans (by
      rw [closedCellsMap_id, Category.id_comp])
  rw [h₁] at h
  have h₂ : hoCat.map ((loopToResolution A e).app (1 : ℕ)) =
      hoCat.map ((loopToCells A e).app (1 : ℕ)) ⋙
        hoCat.map (closedCellsMap k (symmMonoidalFun.resolutionUnit A)) :=
    hoCat.map_comp (X := (loopGamma k A e).obj (1 : ℕ)) ((loopToCells A e).app (1 : ℕ)) _
  rw [h₂]
  exact h.comp (loopToCells A e)

end ClosedCells

section Braided

variable {E : SegalGamma ⥤ NUpleSimplicialSpace.{v} (0 + 1)}
  [MonoidalCategory (hoCat (E.obj (1 : ℕ)))] [SymmetricCategory (hoCat (E.obj (1 : ℕ)))]

/-- A multiplicative functor turns the tensor product read off `E` into the operation. -/
theorem nonempty_tensor_comp_iso {C : Type*} [Category* C] {m : C × C ⥤ C}
    (hI : InducedComparisons E) {U : hoCat (E.obj (1 : ℕ)) ⥤ C} (hU : IsMultiplicative E U m) :
    Nonempty (U.prod U ⋙ m ≅ tensor _ ⋙ U) := by
  obtain ⟨ν⟩ := hU
  have := Bridge.isEquivalence_segalPair hI.isSymmetricMonoidal
  let Q := (hoCat.map (E.map (SegalGamma.segalMorphism 2 0))).prod'
    (hoCat.map (E.map (SegalGamma.segalMorphism 2 1)))
  have hf : SegalGamma.fold = SegalGamma.ofFun ![1, 1] := SegalGamma.hom_ext (by decide)
  let ν' : Q ⋙ U.prod U ⋙ m ≅ Q ⋙ tensor _ ⋙ U :=
    ν.symm ≪≫ eqToIso (by rw [hf]) ≪≫ (Functor.isoWhiskerRight hI.tensorIso U).symm
  exact ⟨((Functor.whiskeringLeft _ _ C).obj Q).preimageIso ν'⟩

/-- Let `U` be an equivalence to a category `C` that turns products into an operation `m` with a
left unit `u`, and `V` a functor from `C` to modules that turns `m` into the tensor product.  If the
value of `V` at `u` is free on a generator of which all elements of all values are images, then
`U ⋙ V` is a braided functor. -/
theorem nonempty_braided_of_isMultiplicative {K : Type u} [CommRing K] {C : Type*} [Category* C]
    {m : C × C ⥤ C} (hI : InducedComparisons E) {U : hoCat (E.obj (1 : ℕ)) ⥤ C} [U.IsEquivalence]
    (hU : IsMultiplicative E U m) (u : C) (hu : ∀ c, Nonempty (m.obj (u, c) ≅ c))
    (V : C ⥤ ModuleCat.{u} K) (hV : Nonempty (m ⋙ V ≅ V.prod V ⋙ tensor (ModuleCat.{u} K)))
    (ε : 𝟙_ (ModuleCat.{u} K) ≅ V.obj u)
    (hε : ∀ (c : C) (v : V.obj c), ∃ f : u ⟶ c, V.map f (ε.hom (1 : K)) = v) :
    Nonempty (U ⋙ V).Braided := by
  obtain ⟨θ⟩ := nonempty_tensor_comp_iso hI hU
  obtain ⟨χ⟩ := hV
  -- the unit is read as `u`
  obtain ⟨i⟩ : Nonempty (u ≅ U.obj (𝟙_ (hoCat (E.obj (1 : ℕ))))) := by
    let e : U.obj (U.objPreimage u) ≅ u := U.objObjPreimageIso u
    obtain ⟨j⟩ := hu (U.obj (𝟙_ _))
    exact ⟨e.symm ≪≫ U.mapIso (ρ_ _).symm ≪≫ (θ.app (_, 𝟙_ _)).symm ≪≫
      m.mapIso (Iso.prod e (Iso.refl _)) ≪≫ j⟩
  let μ : (U ⋙ V).prod (U ⋙ V) ⋙ tensor (ModuleCat.{u} K) ≅ tensor _ ⋙ U ⋙ V :=
    Functor.isoWhiskerLeft (U.prod U) χ.symm ≪≫ Functor.isoWhiskerRight θ V
  refine nonempty_braided_of_exists_map_unit (U ⋙ V) (fun X Y => μ.app (X, Y))
    (fun f g => μ.hom.naturality (Prod.mkHom f g)) (ε ≪≫ V.mapIso i) fun X v => ?_
  obtain ⟨f, hf⟩ := hε (U.obj X) v
  refine ⟨U.preimage (i.inv ≫ f), ?_⟩
  have h : (ε ≪≫ V.mapIso i).hom ≫ (U ⋙ V).map (U.preimage (i.inv ≫ f)) = ε.hom ≫ V.map f := by
    rw [Iso.trans_hom, Functor.mapIso_hom, Functor.comp_map, U.map_preimage, Category.assoc,
      ← V.map_comp, Iso.hom_inv_id_assoc]
  exact (congrArg (fun t => t.hom (1 : K)) h).trans hf

end Braided

end Supplements
