import Canon.Lemmas.Algebra.Homology.DerivedCategory.GrothendieckTStructure
import Canon.Lemmas.MicrolocalSheaf.Manifold.Basic
import Canon.Lemmas.MicrolocalSheaf.Manifold.OpenEmbedding
import Canon.Lemmas.MicrolocalSheaf.Manifold.TubePropagation

/-!
# Complexes of sheaves with vanishing stalks

The stalk at a point of the sections of a complex of sheaves that are supported outside an open set
enters the definition of the micro-support. For the empty open set all sections are allowed, and the
condition speaks of the stalks of the cohomology sheaves.

## Main results

* `ComplementaryLemmas.supportStalkVanishes_bot_iff`: the supported stalk for the empty open set.
* `ComplementaryLemmas.isZero_iff_stalk`: a complex is zero if the stalks of its cohomology sheaves vanish.
* `ComplementaryLemmas.not_supportStalkVanishes_skyscraper`: the supported stalks of a skyscraper sheaf.
-/

universe w u

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal MicrolocalSheaf

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [Ring k] {X : TopCat.{u}}
  [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]

/-- The stalk at `x` of all sections of a complex vanishes exactly if the stalks at `x` of its
cohomology sheaves vanish. -/
theorem supportStalkVanishes_bot_iff (F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) X))
    (x : X) : SupportStalkVanishes ⊥ x F ↔
      ∀ n, IsZero (((DerivedCategory.homologyFunctor _ n).obj F).presheaf.stalk x) := by
  obtain ⟨I, hI, -, ⟨e⟩⟩ := DerivedCategory.exists_fibrant_iso.{w} F
  have h (n : ℤ) := (moduleStalk k x).mapIso ((DerivedCategory.homologyFunctor _ n).mapIso e)
  have h1 : SupportStalkVanishes ⊥ x F ↔ SupportStalkVanishes ⊥ x (DerivedCategory.Q.obj I) :=
    ⟨.of_iso e, .of_iso e.symm⟩
  rw [h1, supportStalkVanishes_iff_relAcyclicAt]
  exact ⟨fun H n => (TopCat.SheafComplex.isZero_stalk_of_relAcyclicAt_bot H n).of_iso (h n),
    fun H => TopCat.SheafComplex.relAcyclicAt_bot_of_isZero_stalk fun n => (H n).of_iso (h n).symm⟩

omit [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)] in
/-- A sheaf is zero if its stalks vanish. -/
theorem isZero_of_isZero_stalk {F : TopCat.Sheaf (ModuleCat.{u} k) X}
    (h : ∀ x, IsZero (F.presheaf.stalk x)) : IsZero F :=
  ((isIsoZero_iff_source_target_isZero F F).1
    ((TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso (0 : F ⟶ F)).2
      fun x => ⟨0, (h x).eq_of_src _ _, (h x).eq_of_src _ _⟩)).1

/-- A complex of sheaves is zero exactly if the stalks of its cohomology sheaves vanish. -/
theorem isZero_iff_stalk (F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) X)) :
    IsZero F ↔ ∀ x n, IsZero (((DerivedCategory.homologyFunctor _ n).obj F).presheaf.stalk x) :=
  ⟨fun h x n => (DerivedCategory.homologyFunctor _ n ⋙ moduleStalk k x).map_isZero h,
    fun h => DerivedCategory.isZero_of_forall_isGE F fun n => (DerivedCategory.isGE_iff F n).2
      fun i _ => isZero_of_isZero_stalk fun x => h x i⟩

open scoped Classical in
/-- The supported stalk of a skyscraper sheaf at its point. -/
theorem not_supportStalkVanishes_skyscraper {x : X} {M : ModuleCat.{u} k} (hM : ¬ IsZero M)
    {Ω : Opens X} (hx : x ∉ Ω) : ¬ SupportStalkVanishes Ω x
      ((DerivedCategory.singleFunctor _ 0).obj (skyscraperSheaf x M)) := by
  let i (U : Opens X) (hU : x ∈ U) : M ≅ (skyscraperSheaf x M).obj.obj (Opposite.op U) :=
    eqToIso (if_pos hU).symm
  have hi {U V : Opens X} (h : U ≤ V) (hU : x ∈ U) :
      (i V (h hU)).hom ≫ (skyscraperSheaf x M).obj.map (homOfLE h).op = (i U hU).hom := by
    change eqToHom (if_pos (h hU)).symm ≫ (skyscraperPresheaf x M).map (homOfLE h).op =
      eqToHom (if_pos hU).symm
    rw [skyscraperPresheaf_map, dif_pos hU]
    exact eqToHom_trans _ _
  obtain ⟨m, hm⟩ : ∃ m : M, m ≠ 0 := by
    by_contra h
    push Not at h
    exact hM (ModuleCat.isZero_iff_subsingleton.2 ⟨fun a b => (h a).trans (h b).symm⟩)
  refine not_supportStalkVanishes_of_section (V := ⊤) trivial ((i ⊤ trivial).hom m) ?_ ?_
  · have h0 : IsZero ((skyscraperSheaf x M).obj.obj (Opposite.op (⊤ ⊓ Ω))) :=
      (isZero_zero _).of_iso
        (eqToIso (if_neg fun h => hx h.2) ≪≫ HasZeroObject.zeroIsoTerminal.symm)
    exact (ModuleCat.isZero_iff_subsingleton.1 h0).elim _ _
  · intro W hW hxW h
    refine hm ((ModuleCat.mono_iff_injective (i W hxW).hom).1 inferInstance ?_)
    exact (congrArg (fun φ => φ.hom m) (hi hW hxW)).symm.trans
      (h.trans (map_zero (i W hxW).hom.hom).symm)

open scoped Classical in
/-- The stalks of the cohomology of a skyscraper sheaf at other points. -/
theorem isZero_stalk_skyscraper {x y : X} (h : ¬ x ⤳ y) (M : ModuleCat.{u} k) (n : ℤ) :
    IsZero (((DerivedCategory.homologyFunctor _ n).obj
      ((DerivedCategory.singleFunctor _ 0).obj (skyscraperSheaf x M))).presheaf.stalk y) := by
  obtain hn | rfl | hn := lt_trichotomy n 0
  · exact (moduleStalk k y).map_isZero (DerivedCategory.isZero_of_isGE _ 0 n hn)
  · refine .of_iso (isZero_zero _) ((moduleStalk k y).mapIso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app (skyscraperSheaf x M)) ≪≫
        skyscraperPresheafStalkOfNotSpecializes x M h ≪≫ HasZeroObject.zeroIsoTerminal.symm)
  · exact (moduleStalk k y).map_isZero (DerivedCategory.isZero_of_isLE _ 0 n hn)

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

/-- Where the cohomology of a complex of sheaves vanishes, all its supported stalks vanish. -/
theorem supportStalkVanishes_of_isZero_stalk
    {F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) X)} {U : Opens X}
    (h : ∀ x ∈ U, ∀ n, IsZero (((DerivedCategory.homologyFunctor _ n).obj F).presheaf.stalk x))
    {x : X} (hx : x ∈ U) (Ω : Opens X) : SupportStalkVanishes Ω x F := by
  let := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{u} k) ((Opens.toTopCat X).obj U))
  refine (supportStalkVanishes_derivedInverseImage_iff rfl U.isOpenEmbedding ⟨x, hx⟩ F).1
    (supportStalkVanishes_of_isZero ((isZero_iff_stalk _).2 fun y n => ?_))
  exact (h y.1 y.2 n).of_iso ((moduleStalk k y).mapIso
    (((TopCat.Sheaf.pullback (ModuleCat.{u} k) U.inclusion').mapDerivedHomologyIso n).app F) ≪≫
      (pullbackStalkIso U.inclusion' y).app _)

end ComplementaryLemmas
