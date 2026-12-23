import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# The long exact sequence of a right derived functor for a mapping cone

For an additive functor `F` out of an abelian category with enough injectives, the cohomology of
the right derived functor on bounded below complexes sits in a long exact sequence for every
mapping cone. The proof lifts the morphism to injective resolutions, where the derived functor is
computed termwise. For a two-term complex `E ⟶ E ⊗ Ω` this gives the sequence from which the top
de Rham cohomology of a connection is the cokernel on the top cohomology of the terms.

## Main results

* `CategoryTheory.Functor.exists_exact_derived_mappingCone`: the three exactness statements, with
  the first two maps those induced by the morphism and by the inclusion into the cone.
-/

noncomputable section

open CategoryTheory Category Limits Pretriangulated

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] (F : C ⥤ D) [F.Additive] [EnoughInjectives C]

/-- The cohomology of the value of the right derived functor on a bounded below complex. -/
def derivedCohomology (n : ℤ) : CochainComplex.Plus C ⥤ D :=
  DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n

/-- The cohomology of `F` applied termwise maps to the cohomology of the derived functor. -/
def termwiseToDerived (n : ℤ) :
    CochainComplex.Plus.ι C ⋙ HomotopyCategory.quotient C (.up ℤ) ⋙
        F.mapHomotopyCategory (.up ℤ) ⋙ HomotopyCategory.homologyFunctor D (.up ℤ) n ⟶
      F.derivedCohomology n where
  app K := (DerivedCategory.homologyFunctorFactorsh D n).inv.app
      ((F.mapHomotopyCategory (.up ℤ)).obj ((HomotopyCategory.quotient C (.up ℤ)).obj K.obj)) ≫
    (DerivedCategory.Plus.homologyFunctor D n).map
      (F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj K))
  naturality K L f := by
    have h₁ := (DerivedCategory.homologyFunctorFactorsh D n).inv.naturality
      ((F.mapHomotopyCategory (.up ℤ)).map ((HomotopyCategory.quotient C (.up ℤ)).map f.hom))
    have h₂ := F.rightDerivedFunctorPlusUnit.naturality ((HomotopyCategory.Plus.quotient C).map f)
    have h₃ := (DerivedCategory.Plus.homologyFunctor D n).congr_map h₂
    rw [Functor.map_comp, Functor.map_comp] at h₃
    exact ((reassoc_of% h₁) _).trans ((congrArg _ h₃).trans (assoc _ _ _).symm)

/-- On a complex of injectives the termwise cohomology is the derived one. -/
theorem isIso_termwiseToDerived (n : ℤ) (K : CochainComplex.Plus C)
    [hK : ∀ i, Injective (K.obj.X i)] : IsIso ((F.termwiseToDerived n).app K) := by
  obtain ⟨p, hp⟩ := K.property
  let L : CochainComplex (InjectiveObject C) ℤ :=
    HomologicalComplex.liftObjectProperty _ K.obj hK
  have hL : L.IsStrictlyGE p := by
    rwa [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)]
  have : IsIso (F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj K)) :=
    inferInstanceAs (IsIso (F.rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient C).obj
        ((InjectiveObject.ι C).mapCochainComplexPlus.obj ⟨L, p, hL⟩))))
  have : IsIso ((DerivedCategory.Plus.homologyFunctor D n).map
      (F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj K))) :=
    @Functor.map_isIso _ _ _ _ _ _ (DerivedCategory.Plus.homologyFunctor D n) _ this
  exact IsIso.comp_isIso' inferInstance this

omit [F.Additive] [HasDerivedCategory D] [EnoughInjectives C] in
/-- A morphism of bounded below complexes lifts, up to homotopy, to complexes of injectives
receiving quasi-isomorphisms. -/
theorem exists_lift_to_injectives {K L I J : CochainComplex.Plus C} (φ : K ⟶ L) (a : K ⟶ I)
    (b : L ⟶ J) (ha : QuasiIso a.hom) (hJ : CochainComplex.IsKInjective J.obj) :
    ∃ ψ : I ⟶ J, Nonempty (Homotopy (φ.hom ≫ b.hom) (a.hom ≫ ψ.hom)) := by
  have : IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map a.hom)) :=
    Localization.inverts DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ)) _
      ((HomotopyCategory.quotient_map_mem_quasiIso_iff a.hom).2 ((HomologicalComplex.mem_quasiIso_iff _).2 ha))
  obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective _ J.obj).surjective
    (CategoryTheory.inv (DerivedCategory.Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map a.hom)) ≫
      DerivedCategory.Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map (φ.hom ≫ b.hom)))
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient C (.up ℤ)).map_surjective g
  refine ⟨ObjectProperty.homMk g, ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩⟩
  refine (CochainComplex.IsKInjective.Qh_map_bijective _ J.obj).injective ?_
  rw [show (ObjectProperty.homMk g : I ⟶ J).hom = g from rfl, Functor.map_comp _ a.hom g,
    Functor.map_comp DerivedCategory.Qh _ ((HomotopyCategory.quotient C (.up ℤ)).map g), hg,
    IsIso.hom_inv_id_assoc]

omit [HasDerivedCategory C] in
/-- Bounded below complexes map by quasi-isomorphisms to complexes of injectives. -/
theorem exists_quasiIso_to_injectives (K : CochainComplex.Plus C) :
    ∃ (I : CochainComplex.Plus C) (a : K ⟶ I), QuasiIso a.hom ∧ (∀ i, Injective (I.obj.X i)) ∧
      CochainComplex.IsKInjective I.obj := by
  obtain ⟨p, hp⟩ := K.property
  obtain ⟨I', -, a, ha⟩ := CochainComplex.Plus.exists_quasiIso_injective K p
  exact ⟨_, a, ha, fun i => inferInstanceAs (Injective ((InjectiveObject.ι C).obj (I'.obj.X i))),
    inferInstanceAs (CochainComplex.IsKInjective
      (((InjectiveObject.ι C).mapHomologicalComplex (.up ℤ)).obj I'.obj))⟩

/-- The mapping cone of a morphism of bounded below complexes. -/
abbrev plusCone {K L : CochainComplex.Plus C} (φ : K ⟶ L) : CochainComplex.Plus C :=
  ⟨CochainComplex.mappingCone φ.hom, by
    obtain ⟨p, hp⟩ := K.property
    obtain ⟨q, hq⟩ := L.property
    exact ⟨min (p - 1) q, CochainComplex.isStrictlyGE_mappingCone φ.hom p q _⟩⟩

/-- The inclusion of the target into the mapping cone. -/
abbrev plusConeInr {K L : CochainComplex.Plus C} (φ : K ⟶ L) : L ⟶ plusCone φ :=
  ObjectProperty.homMk (CochainComplex.mappingCone.inr φ.hom)

/-- The long exact sequence of the derived functor attached to a mapping cone. -/
theorem exists_exact_derived_mappingCone {K L : CochainComplex.Plus C} (φ : K ⟶ L) (n m : ℤ)
    (h : n + 1 = m) :
    ∃ (δ : (F.derivedCohomology n).obj (plusCone φ) ⟶ (F.derivedCohomology m).obj K)
      (w₁ : (F.derivedCohomology n).map φ ≫ (F.derivedCohomology n).map (plusConeInr φ) = 0)
      (w₂ : (F.derivedCohomology n).map (plusConeInr φ) ≫ δ = 0)
      (w₃ : δ ≫ (F.derivedCohomology m).map φ = 0),
      (ShortComplex.mk _ _ w₁).Exact ∧ (ShortComplex.mk _ _ w₂).Exact ∧
        (ShortComplex.mk _ _ w₃).Exact := by
  obtain ⟨I, a, ha', hIinj, -⟩ := exists_quasiIso_to_injectives K
  obtain ⟨J, b, hb', hJinj, hJK⟩ := exists_quasiIso_to_injectives L
  obtain ⟨ψ, ⟨H⟩⟩ := exists_lift_to_injectives φ a b ha' hJK
  let c : plusCone φ ⟶ plusCone ψ := ObjectProperty.homMk (CochainComplex.mappingCone.mapOfHomotopy H)
  have hc : ∀ i, Injective ((plusCone ψ).obj.X i) := fun i =>
    Injective.of_iso (HomologicalComplex.homotopyCofiber.XIsoBiprod ψ.hom i (i + 1) rfl).symm
      inferInstance
  -- the images of the resolutions in the derived category
  let QF := DerivedCategory.Qh (C := C)
  let q := HomotopyCategory.quotient C (.up ℤ)
  have hqa : IsIso (QF.map (q.map a.hom)) := Localization.inverts QF
    (HomotopyCategory.quasiIso C (.up ℤ)) _ ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 ((HomologicalComplex.mem_quasiIso_iff _).2 ha'))
  have hqb : IsIso (QF.map (q.map b.hom)) := Localization.inverts QF
    (HomotopyCategory.quasiIso C (.up ℤ)) _ ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 ((HomologicalComplex.mem_quasiIso_iff _).2 hb'))
  have hqc : IsIso (QF.map (q.map c.hom)) := by
    exact isIso₃_of_isIso₁₂ (QF.mapTriangle.map (CochainComplex.mappingCone.trianglehMapOfHomotopy H))
      (QF.map_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished _))
      (QF.map_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished _)) hqa hqb
  have hiso : ∀ (i : ℤ) {X Y : CochainComplex.Plus C} (f : X ⟶ Y),
      IsIso (QF.map (q.map f.hom)) → IsIso ((F.derivedCohomology i).map f) := fun i X Y f hf => by
    have : IsIso (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map f)) := hf
    have : IsIso (DerivedCategory.Plus.Q.map f) := isIso_of_fully_faithful DerivedCategory.Plus.ι _
    dsimp [derivedCohomology]
    infer_instance
  -- comparison isomorphisms
  let e : ∀ (i : ℤ) {X Y : CochainComplex.Plus C} (f : X ⟶ Y) [∀ j, Injective (Y.obj.X j)],
      IsIso (QF.map (q.map f.hom)) →
        ((F.derivedCohomology i).obj X ≅ (HomotopyCategory.homologyFunctor D (.up ℤ) i).obj
          ((F.mapHomotopyCategory (.up ℤ)).obj (q.obj Y.obj))) := fun i X Y f _ hf =>
    have := hiso i f hf
    have := F.isIso_termwiseToDerived i Y
    asIso ((F.derivedCohomology i).map f) ≪≫ (asIso ((F.termwiseToDerived i).app Y)).symm
  let eK := fun i => e i a hqa
  let eL := fun i => e i b hqb
  let eC := fun i => e i c hqc
  -- the two squares
  have hφ : ∀ i, (F.derivedCohomology i).map φ ≫ (eL i).hom = (eK i).hom ≫
      (HomotopyCategory.homologyFunctor D (.up ℤ) i).map
        ((F.mapHomotopyCategory (.up ℤ)).map (q.map ψ.hom)) := fun i => by
    have := F.isIso_termwiseToDerived i I
    have := F.isIso_termwiseToDerived i J
    have hab : (HomotopyCategory.Plus.quotient C).map (φ ≫ b) =
        (HomotopyCategory.Plus.quotient C).map (a ≫ ψ) :=
      ObjectProperty.hom_ext _ (HomotopyCategory.eq_of_homotopy _ _ H)
    have hmap : (F.derivedCohomology i).map φ ≫ (F.derivedCohomology i).map b =
        (F.derivedCohomology i).map a ≫ (F.derivedCohomology i).map ψ := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact (DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D i).congr_map hab
    simp only [eK, eL, e, Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv]
    rw [reassoc_of% hmap, assoc]
    congr 1
    rw [← cancel_mono ((F.termwiseToDerived i).app J), assoc, assoc, IsIso.inv_hom_id, comp_id,
      IsIso.eq_inv_comp]
    exact ((F.termwiseToDerived i).naturality ψ).symm
  have hinr : (F.derivedCohomology n).map (plusConeInr φ) ≫ (eC n).hom = (eL n).hom ≫
      (HomotopyCategory.homologyFunctor D (.up ℤ) n).map
        ((F.mapHomotopyCategory (.up ℤ)).map (q.map (CochainComplex.mappingCone.inr ψ.hom))) := by
    have := F.isIso_termwiseToDerived n J
    have := F.isIso_termwiseToDerived n (plusCone ψ)
    have hsq : plusConeInr φ ≫ c = b ≫ plusConeInr ψ :=
      ObjectProperty.hom_ext _ (CochainComplex.mappingCone.triangleMapOfHomotopy_comm₂ H)
    have hmap := (F.derivedCohomology n).congr_map hsq
    rw [Functor.map_comp, Functor.map_comp] at hmap
    simp only [eC, eL, e, Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv]
    rw [reassoc_of% hmap, assoc]
    congr 1
    rw [← cancel_mono ((F.termwiseToDerived n).app (plusCone ψ)), assoc, assoc, IsIso.inv_hom_id,
      comp_id, IsIso.eq_inv_comp]
    exact ((F.termwiseToDerived n).naturality (plusConeInr ψ)).symm
  -- the long exact sequence of the termwise image
  let T := (F.mapHomotopyCategory (.up ℤ)).mapTriangle.obj
    (CochainComplex.mappingCone.triangleh ψ.hom)
  have hT : T ∈ distTriang _ := (F.mapHomotopyCategory (.up ℤ)).map_distinguished _
    (HomotopyCategory.mappingCone_triangleh_distinguished _)
  let G := HomotopyCategory.homologyFunctor D (.up ℤ) 0
  let d : (HomotopyCategory.homologyFunctor D (.up ℤ) n).obj
      ((F.mapHomotopyCategory (.up ℤ)).obj (q.obj (plusCone ψ).obj)) ⟶
    (HomotopyCategory.homologyFunctor D (.up ℤ) m).obj
      ((F.mapHomotopyCategory (.up ℤ)).obj (q.obj I.obj)) := G.homologySequenceδ T n m h
  let δ := (eC n).hom ≫ d ≫ (eK m).inv
  let τ₁ : ShortComplex.mk _ _ (G.homologySequence_comp T hT n) |>.Exact :=
    G.homologySequence_exact₂ T hT n
  let τ₂ : ShortComplex.mk _ _ (G.comp_homologySequenceδ T hT n m h) |>.Exact :=
    G.homologySequence_exact₃ T hT n m h
  let τ₃ : ShortComplex.mk _ _ (G.homologySequenceδ_comp T hT n m h) |>.Exact :=
    G.homologySequence_exact₁ T hT n m h
  have w₁ : (F.derivedCohomology n).map φ ≫ (F.derivedCohomology n).map (plusConeInr φ) = 0 := by
    rw [← cancel_mono (eC n).hom, assoc, hinr, reassoc_of% (hφ n), zero_comp]
    exact (congrArg _ (G.homologySequence_comp T hT n)).trans comp_zero
  have w₂ : (F.derivedCohomology n).map (plusConeInr φ) ≫ δ = 0 := by
    simp only [δ]
    rw [reassoc_of% hinr]
    have := G.comp_homologySequenceδ T hT n m h
    exact (congrArg _ ((reassoc_of% this) _ |>.trans zero_comp)).trans comp_zero
  have w₃ : δ ≫ (F.derivedCohomology m).map φ = 0 := by
    rw [← cancel_mono (eL m).hom, assoc, hφ m, zero_comp]
    simp only [δ, assoc, Iso.inv_hom_id_assoc]
    exact (congrArg _ (G.homologySequenceδ_comp T hT n m h)).trans comp_zero
  have hδ : δ ≫ (eK m).hom = (eC n).hom ≫ d := by simp [δ]
  refine ⟨δ, w₁, w₂, w₃, ?_, ?_, ?_⟩
  · exact (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk (S₂ := ShortComplex.mk _ _
      (G.homologySequence_comp T hT n)) (eK n) (eL n) (eC n) (hφ n).symm hinr.symm)).2 τ₁
  · exact (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk (S₂ := ShortComplex.mk _ _
      (G.comp_homologySequenceδ T hT n m h)) (eL n) (eC n) (eK m) hinr.symm
      hδ.symm)).2 τ₂
  · exact (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk (S₂ := ShortComplex.mk _ _
      (G.homologySequenceδ_comp T hT n m h)) (eC n) (eK m) (eL m)
      hδ.symm (hφ m).symm)).2 τ₃

end CategoryTheory.Functor
