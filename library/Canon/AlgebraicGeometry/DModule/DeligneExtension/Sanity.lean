import Canon.AlgebraicGeometry.DModule.DeligneExtension
import Canon.Lemmas.ComplementaryLemmas.DModule.PointSolutions

/-!
# Tests of the inverse of the Riemann–Hilbert functor

An inverse exists exactly when the Riemann–Hilbert functor is an equivalence onto the given class of
complexes, and it is unique.  On a point there is one; where all solutions vanish there is none.
-/

namespace DModule.InverseRiemannHilbert

open CategoryTheory Opposite Limits

universe w u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {𝒟 : Sheaf J RingCat.{u}}
  {k : Type u} [CommRing k] {κ : (Functor.const Cᵒᵖ).obj (RingCat.of k) ⟶ 𝒟.obj}
  {hκ : ∀ (U : Cᵒᵖ) (c : k) (r : 𝒟.obj.obj U), (κ.app U).hom c * r = r * (κ.app U).hom c}
  [HasDerivedCategory.{w} (Sheaf J (ModuleCat.{u} k))]
  {I : CochainComplex (SheafOfModules.{u} 𝒟) ℤ} [I.IsKInjective]
  {rh : ObjectProperty (SheafOfModules.{u} 𝒟)} {n : ℤ}
  {c : ObjectProperty (DerivedCategory (Sheaf J (ModuleCat.{u} k)))}

/-- A module of the class is rebuilt from its solutions: these lie in the class `c`, up to
isomorphism, and the module made from them is the given one. -/
theorem exists_iso_functor_obj (S : InverseRiemannHilbert κ hκ I rh n c) (M : rh.FullSubcategory) :
    ∃ K : c.FullSubcategory,
      Nonempty (K.obj ≅ (SheafOfModules.riemannHilbert κ hκ I rh n).obj (op M)) ∧
        Nonempty (S.functor.obj (op K) ≅ M) := by
  have := S.isEquivalence
  let e := S.functor.objObjPreimageIso M
  exact ⟨(S.functor.objPreimage M).unop, ⟨(S.solutionIso.app _).symm ≪≫
    (SheafOfModules.riemannHilbert κ hκ I rh n).mapIso e.symm.op⟩, ⟨e⟩⟩

/-- With an inverse, the maps of modules are the maps of their solutions. -/
theorem full_faithful (S : InverseRiemannHilbert κ hκ I rh n c) :
    (SheafOfModules.riemannHilbert κ hκ I rh n).Full ∧
      (SheafOfModules.riemannHilbert κ hκ I rh n).Faithful := by
  have := S.isEquivalence
  have e : SheafOfModules.riemannHilbert κ hκ I rh n ≅ S.functor.rightOp.inv ⋙ c.ι :=
    (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight S.functor.rightOp.asEquivalence.counitIso.symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ S.solutionIso
  exact ⟨Functor.Full.of_iso e.symm, Functor.Faithful.of_iso e.symm⟩

/-- An inverse of the Riemann–Hilbert functor is unique up to isomorphism. -/
theorem nonempty_iso (S T : InverseRiemannHilbert κ hκ I rh n c) :
    Nonempty (S.functor ≅ T.functor) := by
  obtain ⟨_, _⟩ := S.full_faithful
  have F := Functor.FullyFaithful.ofFullyFaithful (SheafOfModules.riemannHilbert κ hκ I rh n)
  exact ⟨((Functor.leftOpRightOpEquiv _ _).functor.preimageIso (X := op S.functor)
    (Y := op T.functor)
    ((F.whiskeringRight _).preimageIso (S.solutionIso ≪≫ T.solutionIso.symm))).unop.symm⟩

/-- There is an inverse exactly when the Riemann–Hilbert functor is an equivalence of the modules of
the class `rh` with the complexes of the class `c`. -/
theorem nonempty_iff :
    Nonempty (InverseRiemannHilbert κ hκ I rh n c) ↔
      (SheafOfModules.riemannHilbert κ hκ I rh n).Full ∧
      (SheafOfModules.riemannHilbert κ hκ I rh n).Faithful ∧
      (SheafOfModules.riemannHilbert κ hκ I rh n).essImage = c.isoClosure := by
  constructor
  · rintro ⟨S⟩
    refine ⟨S.full_faithful.1, S.full_faithful.2, le_antisymm ?_ ?_⟩
    · rintro K ⟨M, ⟨e⟩⟩
      obtain ⟨K', ⟨e'⟩, -⟩ := S.exists_iso_functor_obj M.unop
      exact ⟨K'.obj, K'.property, ⟨e.symm ≪≫ e'.symm⟩⟩
    · rintro K ⟨K', h, ⟨e⟩⟩
      exact ⟨_, ⟨S.solutionIso.app ⟨K', h⟩ ≪≫ e.symm⟩⟩
  · rintro ⟨_, _, h⟩
    have hc (K : c.FullSubcategory) :
        (SheafOfModules.riemannHilbert κ hκ I rh n).essImage (c.ι.obj K) := by
      rw [h]
      exact c.le_isoClosure _ K.property
    let G := Functor.essImage.liftFunctor c.ι (SheafOfModules.riemannHilbert κ hκ I rh n) hc
    let e : G ⋙ SheafOfModules.riemannHilbert κ hκ I rh n ≅ c.ι :=
      Functor.essImage.liftFunctorCompIso c.ι _ hc
    have : G.Faithful := Functor.Faithful.of_comp_iso e
    have : G.Full := Functor.Full.of_comp_faithful_iso e
    have : G.EssSurj := ⟨fun M => by
      obtain ⟨K, hK, ⟨f⟩⟩ : c.isoClosure ((SheafOfModules.riemannHilbert κ hκ I rh n).obj M) := by
        rw [← h]
        exact Functor.obj_mem_essImage _ M
      exact ⟨⟨K, hK⟩, ⟨(SheafOfModules.riemannHilbert κ hκ I rh n).preimageIso
        (e.app ⟨K, hK⟩ ≪≫ f.symm)⟩⟩⟩
    have : G.IsEquivalence := { }
    exact ⟨⟨G.leftOp, inferInstance, e⟩⟩

/-- Where all solutions vanish there is no inverse, unless the modules are zero. -/
theorem isEmpty_of_isZero (hI : ∀ i, IsZero (I.X i)) {M : SheafOfModules.{u} 𝒟} (hM : rh M)
    (h : ¬ IsZero M) : IsEmpty (InverseRiemannHilbert κ hκ I rh n c) := by
  refine ⟨fun S => h ((IsZero.iff_id_eq_zero M).2 ?_)⟩
  have := S.full_faithful.2
  have hS (i : ℤ) : IsZero ((presheafToSheaf J (ModuleCat.{u} k)).obj
      (((SheafOfModules.homPresheafBifunctor κ hκ).flip.obj (I.X i)).obj (op M))) :=
    (presheafToSheaf J _).map_isZero
      (((SheafOfModules.homPresheafBifunctor κ hκ).flip.map_isZero (hI i)).obj (op M))
  let N : rh.FullSubcategory := ⟨M, hM⟩
  have hN : IsZero ((SheafOfModules.riemannHilbert κ hκ I rh n).obj (op N)) :=
    (shiftFunctor _ n).map_isZero (DerivedCategory.Q.map_isZero ((IsZero.iff_id_eq_zero _).2
      (HomologicalComplex.hom_ext _ _ fun i => (hS i).eq_of_src _ _)))
  have e : 𝟙 (op N) = (ObjectProperty.homMk (0 : M ⟶ M) : N ⟶ N).op :=
    (SheafOfModules.riemannHilbert κ hκ I rh n).map_injective (hN.eq_of_src _ _)
  exact congrArg (fun f : op N ⟶ op N => f.unop.hom) e

/-- A real example: on a point the finite-dimensional spaces are made from their solutions, the
complexes with a finite-dimensional space in degree zero. -/
theorem nonempty_point (k : Type u) [Field k] [HasDerivedCategory.{w} (Sheaf
      (⊥ : GrothendieckTopology ComplementaryLemmas.PointSolutions.Point.{u}) (ModuleCat.{u} k))] :
    Nonempty (InverseRiemannHilbert (ComplementaryLemmas.PointSolutions.scalars k)
      (ComplementaryLemmas.PointSolutions.scalars_comm k) (ComplementaryLemmas.PointSolutions.functions k)
      (ComplementaryLemmas.PointSolutions.finite k) 0
      (ComplementaryLemmas.PointSolutions.finiteInDegreeZero k)) := by
  refine nonempty_iff.2 ⟨ComplementaryLemmas.PointSolutions.full_riemannHilbert k,
    ComplementaryLemmas.PointSolutions.faithful_riemannHilbert k, ?_⟩
  refine (ComplementaryLemmas.PointSolutions.essImage_riemannHilbert k).trans
    (le_antisymm (ObjectProperty.le_isoClosure _) ?_)
  rintro K ⟨K', ⟨V, hV, ⟨e⟩⟩, ⟨f⟩⟩
  exact ⟨V, hV, ⟨f ≪≫ e⟩⟩

end DModule.InverseRiemannHilbert
