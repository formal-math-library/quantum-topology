import Canon.Lemmas.DerivedGeometry.DeRhamLine.ConstantFamilySections
import Canon.Lemmas.DerivedGeometry.DeRhamLine.PointClause
import Canon.Lemmas.InfinityCat.CatTransfer.OverFactor
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport

/-!
# Pullback of D-modules from the point is the constant connections

When dg algebras model animated algebras, the dg points of the de Rham prestack of the spectrum
of the ground ring form a trivial fibration over the algebras.  So the points of finite type of
the line with the ground ring adjoined lift to them, with prescribed values on the points and at
the ground ring.  Complexes over the ground ring are D-modules on the point, and where restriction
to the points of finite type is an equivalence, their pullback to the line is the constant
connections.

## Main results

* `DerivedGeometry.DeRhamLine.nonempty_hom_spec_ground`: every prestack maps to the spectrum of
  the ground ring;
* `DerivedGeometry.DeRhamLine.exists_dmodPullback_constantConnections`: the two clauses.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry.DeRhamLine

open Prestack

section Initial

/-- An initial object is strongly initial in the nerve. -/
theorem isStronglyInitial_nerve_star (C : Type (u + 1)) [Category.{u} C] :
    IsStronglyInitial (X := nerve (WithInitial C))
      (nerveEquiv.symm (WithInitial.star : WithInitial C)) :=
  fun n σ hσ => nerve_boundary_extension_of_isInitial WithInitial.starInitial n σ hσ

/-- The chains of a category are chains with an initial object adjoined. -/
theorem mono_nerveMap_incl (C : Type (u + 1)) [Category.{u} C] :
    Mono (nerveMap (WithInitial.incl : C ⥤ WithInitial C)) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2 fun G G' h => ?_
  have hobj : ∀ j, G.obj j = G'.obj j := fun j => WithInitial.of.inj (Functor.congr_obj h j)
  refine CategoryTheory.Functor.ext hobj fun i j g => WithInitial.incl.map_injective ?_
  have h' : G ⋙ WithInitial.incl = G' ⋙ WithInitial.incl := h
  refine (Functor.congr_hom h' g).trans ?_
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  rfl

end Initial

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- Every prestack maps to the spectrum of the ground ring, if dg algebras model animated
algebras. -/
theorem nonempty_hom_spec_ground (hT : InfinityCat.IsEquivalence (toAnimated k)) (Y : Prestack k) :
    Nonempty (Y ⟶ Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k)))) := by
  obtain ⟨s, hs⟩ := exists_section_of_trivialFibrations (trivialFibrations_spec_ground hT)
  exact ⟨ObjectProperty.homMk (Over.homMk (Y.proj ≫ s) (by
    change (Y.proj ≫ s) ≫ Prestack.proj _ = _
    rw [Category.assoc, hs]
    exact Category.comp_id _))⟩

variable (k) in
/-- The ground ring, as the initial one of the extended points. -/
def constantStar : (nerve (WithInitial (finitePoints k).FullSubcategory)) _⦋0⦌ :=
  nerveEquiv.symm WithInitial.star

/-- The algebra of the initial point is the ground ring. -/
theorem constantPointsMap_star :
    (constantPointsMap k).app _ (constantStar k) = algebraVertex (groundSemifree k) :=
  congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌))
    (ComposableArrows.ext₀ rfl)

/-- The value at the ground ring of sections over the extended points. -/
theorem range_constantEval_le :
    Subcomplex.range (coCartesianSectionsEval (moduleFamilyProj k)
        (constantPointsMap k ▷ InfinityCat.NFin.{u + 1}) (constantStar k)) ≤
      Mod (algebraVertex (groundSemifree k)) :=
  InfinityCat.range_le_fibre _ _ _ (by
    have h := InfinityCat.coCartesianSectionsEval_comp (moduleFamilyProj k)
      (constantPointsMap k ▷ InfinityCat.NFin.{u + 1}) (constantStar k) =≫ fst _ _
    rw [moduleFamilyProj, Category.assoc, lift_fst, Category.assoc, whiskerRight_fst,
      lift_fst_assoc] at h
    exact h.trans ((SSet.const_comp _ _).trans (congrArg SSet.const constantPointsMap_star)))

variable (k) in
/-- Evaluation at the ground ring, as modules over it. -/
def constantEval :
    (coCartesianSections (moduleFamilyProj k) (constantPointsMap k ▷ InfinityCat.NFin.{u + 1}) :
      SSet.{u + 1}) ⟶ Mod (algebraVertex (groundSemifree k)) :=
  Subcomplex.lift _ range_constantEval_le

/-- Evaluation at the ground ring lies over the positions. -/
theorem constantEval_proj :
    constantEval k ≫ modProj _ = coCartesianSectionsProj (moduleFamilyProj k)
      (constantPointsMap k ▷ InfinityCat.NFin.{u + 1}) := by
  refine (Subcomplex.lift_ι_assoc _ _ _).trans ?_
  have h := InfinityCat.coCartesianSectionsEval_comp (moduleFamilyProj k)
    (constantPointsMap k ▷ InfinityCat.NFin.{u + 1}) (constantStar k) =≫ snd _ _
  rw [moduleFamilyProj, Category.assoc, lift_snd, Category.assoc, whiskerRight_snd, lift_snd] at h
  exact h

/-- The value of the constant connections at the ground ring is the constant forms. -/
theorem constantSections_constantEval :
    constantSections k ≫ constantEval k = constantForms (groundSemifree k) := by
  refine (cancel_mono (Mod (algebraVertex (groundSemifree k))).ι).1 ?_
  rw [Category.assoc, constantEval, Subcomplex.lift_ι]
  exact constantSections_eval k

/-- The modules over an algebra are a coCartesian fibration over the positions. -/
theorem isCoCartesianFibration_modProj (R : (DGAlgebra k) _⦋0⦌) :
    IsCoCartesianFibration (modProj R) :=
  (isCoCartesianFibration_moduleFamilyProj k).of_isPullback (isPullback_mod R)

/-- Evaluation at the ground ring is an equivalence over the positions. -/
theorem isEquivalenceOver_constantEval :
    IsEquivalenceOver (coCartesianSectionsProj (moduleFamilyProj k)
      (constantPointsMap k ▷ InfinityCat.NFin.{u + 1})) (modProj _) (constantEval k) := by
  have := quasicategory_dgAlgebra k
  have := innerFibration_fst (DGAlgebra k) InfinityCat.NFin.{u + 1}
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (fst (DGAlgebra k) InfinityCat.NFin.{u + 1})
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have hg : lift (SSet.const (constantStar k)) (𝟙 InfinityCat.NFin.{u + 1}) ≫
      constantPointsMap k ▷ InfinityCat.NFin.{u + 1} =
        lift (SSet.const (algebraVertex (groundSemifree k))) (𝟙 _) := by
    rw [lift_whiskerRight]
    exact congrArg (lift · (𝟙 _))
      ((SSet.const_comp _ _).trans (congrArg SSet.const constantPointsMap_star))
  obtain ⟨e, -, he, h⟩ := hq.exists_evaluation_trivialFibration_of_isStronglyInitial
    (v₀ := constantStar k) (isStronglyInitial_nerve_star (finitePoints k).FullSubcategory)
    (hg ▸ isPullback_mod (algebraVertex (groundSemifree k)))
  have hev : constantEval k = e :=
    (cancel_mono (Mod (algebraVertex (groundSemifree k))).ι).1
      ((Subcomplex.lift_ι _ _).trans he.symm)
  have hm := isCoCartesianFibration_modProj (k := k) (algebraVertex (groundSemifree k))
  have := hm.1
  have : Quasicategory (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (modProj _)
  have := SSet.quasicategory_of_trivialFibrations h
  have hE : InfinityCat.IsEquivalence (constantEval k) :=
    hev ▸ InfinityCat.isEquivalence_of_trivialFibration e
      fun _ => h _ (MorphismProperty.monomorphisms.infer_property _)
  exact hE.isEquivalenceOver hq.isCoCartesianFibration_familiesProj hm constantEval_proj

/-- The extended points lift along a trivial fibration of dg points, with prescribed values. -/
theorem exists_extendedPoints {P : Prestack k} (hP : SSet.trivialFibrations (dgPoints.algebra P))
    (j : nerve (finitePoints k).FullSubcategory ⟶ (dgPoints P : SSet.{u + 1}))
    (hj : j ≫ dgPoints.algebra P = finitePointsMap k) (y : (dgPoints P : SSet.{u + 1}) _⦋0⦌)
    (hy : (dgPoints.algebra P).app _ y = algebraVertex (groundSemifree k)) :
    ∃ ext : nerve (WithInitial (finitePoints k).FullSubcategory) ⟶ (dgPoints P : SSet.{u + 1}),
      ext ≫ dgPoints.algebra P = constantPointsMap k ∧ nerveMap WithInitial.incl ≫ ext = j ∧
        ext.app _ (constantStar k) = y := by
  let C := (finitePoints k).FullSubcategory
  let i₁ : nerve C ⟶ nerve (WithInitial C) := nerveMap WithInitial.incl
  let i₂ : Δ[0] ⟶ nerve (WithInitial C) := SSet.const (constantStar k)
  have : Mono i₁ := mono_nerveMap_incl C
  have : Mono i₂ := (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2
    fun a b _ => SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨w, hw₁, hw₂⟩ := exists_map_on_union i₁ i₂ j (SSet.const y) fun d a b h => absurd
    (show WithInitial.of (a.obj 0) = (WithInitial.star : WithInitial C) from
      Functor.congr_obj h 0) (by simp)
  have hsq : CommSq w (Subcomplex.range i₁ ⊔ Subcomplex.range i₂ :
      (nerve (WithInitial C)).Subcomplex).ι (dgPoints.algebra P) (constantPointsMap k) := ⟨by
    ext d ⟨z, (⟨a, rfl⟩ | ⟨b, rfl⟩)⟩
    · refine (congrArg ((dgPoints.algebra P).app d) (hw₁ d a _)).trans ?_
      have h : j ≫ dgPoints.algebra P = i₁ ≫ constantPointsMap k :=
        hj.trans (nerveMap_incl_constantPointsMap k).symm
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) a
    · refine (congrArg ((dgPoints.algebra P).app d) (hw₂ d b _)).trans ?_
      have h : (SSet.const y : Δ[0] ⟶ _) ≫ dgPoints.algebra P = i₂ ≫ constantPointsMap k :=
        (SSet.const_comp _ _).trans (Eq.trans
          (congrArg SSet.const (hy.trans constantPointsMap_star.symm)) (SSet.const_comp _ _).symm)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) b⟩
  have := hP _ (MorphismProperty.monomorphisms.infer_property
    (Subcomplex.range i₁ ⊔ Subcomplex.range i₂ : (nerve (WithInitial C)).Subcomplex).ι)
  refine ⟨hsq.lift, hsq.fac_right, ?_, ?_⟩
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun a => ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hsq.fac_left d)
      ⟨i₁.app d a, Or.inl ⟨a, rfl⟩⟩).trans (hw₁ d a _)
  · let b : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := SSet.stdSimplex.const 0 0 _
    have hb : i₂.app _ b = constantStar k := SSet.const_app_vertex (Z := Δ[0]) _ _
    refine (congrArg (hsq.lift.app _) hb.symm).trans ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hsq.fac_left _)
      ⟨i₂.app _ b, Or.inr ⟨b, rfl⟩⟩).trans ((hw₂ _ b _).trans
        (SSet.const_app_vertex (Z := Δ[0]) y _))

/-- A map of sections that restricts along `a` sends evaluation to evaluation at the image. -/
theorem comp_eval_of_restriction {X B T K K' : SSet.{u + 1}} {q : X ⟶ B} {g : K' ⊗ T ⟶ B}
    {g' : K ⊗ T ⟶ B} {a : K ⟶ K'}
    {R : (coCartesianSections q g : SSet.{u + 1}) ⟶ coCartesianSections q g'}
    (hR : R ≫ (coCartesianSections q g').ι =
      (coCartesianSections q g).ι ≫ (MonoidalClosed.pre a).app X ▷ T) (v : K _⦋0⦌) :
    R ≫ coCartesianSectionsEval q g' v = coCartesianSectionsEval q g (a.app _ v) := by
  rw [coCartesianSectionsEval, comp_lift_const_assoc, ← MonoidalClosed.uncurry_natural_left,
    reassoc_of% hR, whiskerRight_fst, ← Category.assoc, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_pre, whisker_exchange_assoc, coCartesianSectionsEval,
    MonoidalClosed.uncurry_eq, ← Category.assoc, lift_whiskerRight, SSet.const_comp]

/-- A map of sections that restricts families lies over the parameters. -/
theorem comp_proj_of_restriction {X B T K K' : SSet.{u + 1}} {q : X ⟶ B} {g : K' ⊗ T ⟶ B}
    {g' : K ⊗ T ⟶ B} {a : K ⟶ K'}
    {R : (coCartesianSections q g : SSet.{u + 1}) ⟶ coCartesianSections q g'}
    (hR : R ≫ (coCartesianSections q g').ι =
      (coCartesianSections q g).ι ≫ (MonoidalClosed.pre a).app X ▷ T) :
    R ≫ coCartesianSectionsProj q g' = coCartesianSectionsProj q g := by
  rw [coCartesianSectionsProj, coCartesianSectionsProj, reassoc_of% hR, whiskerRight_snd]

/-- Restriction of sheaves along dg points over given algebras. -/
theorem exists_restrictSections {P : Prestack k} {K : SSet.{u + 1}}
    (a : K ⟶ (dgPoints P : SSet.{u + 1})) (g : K ⟶ DGAlgebra k)
    (h : a ≫ dgPoints.algebra P = g) :
    ∃ R : (QCohTensor P : SSet.{u + 1}) ⟶
        coCartesianSections (moduleFamilyProj k) (g ▷ InfinityCat.NFin.{u + 1}),
      R ≫ (coCartesianSections (moduleFamilyProj k) (g ▷ InfinityCat.NFin.{u + 1})).ι =
        (QCohTensor P).ι ≫ (MonoidalClosed.pre a).app (moduleFamily k) ▷ _ :=
  ⟨coCartesianSectionsRestrict _ _ a ≫ Subcomplex.homOfLE (le_of_eq (by
      rw [← comp_whiskerRight, h])),
    (Category.assoc _ _ _).trans ((congrArg (coCartesianSectionsRestrict _ _ _ ≫ ·)
      (Subcomplex.homOfLE_ι _)).trans (Subcomplex.lift_ι _ _))⟩

/-- A family with constant forms at the ground ring restricts to the constant connections. -/
theorem areNaturallyEquivalentOver_restrict_constantConnections {P : Prestack k}
    (R : (QCohTensor P : SSet.{u + 1}) ⟶
      coCartesianSections (moduleFamilyProj k) (constantPointsMap k ▷ InfinityCat.NFin.{u + 1}))
    (V : nerve (SemifreeOperators (groundAlgebra k)) ⟶ (QCohTensor P : SSet.{u + 1}))
    (hV : AreNaturallyEquivalentOver (modProj _) (V ≫ R ≫ constantEval k)
      (constantForms (groundSemifree k))) :
    ∃ R' : (coCartesianSections (moduleFamilyProj k)
        (constantPointsMap k ▷ InfinityCat.NFin.{u + 1}) : SSet.{u + 1}) ⟶
      coCartesianSections (moduleFamilyProj k) (finitePointsMap k ▷ InfinityCat.NFin.{u + 1}),
      R' ≫ (coCartesianSections (moduleFamilyProj k)
          (finitePointsMap k ▷ InfinityCat.NFin.{u + 1})).ι =
        (coCartesianSections (moduleFamilyProj k)
          (constantPointsMap k ▷ InfinityCat.NFin.{u + 1})).ι ≫
            (MonoidalClosed.pre (nerveMap WithInitial.incl)).app (moduleFamily k) ▷ _ ∧
      AreNaturallyEquivalentOver (coCartesianSectionsProj (moduleFamilyProj k)
        (finitePointsMap k ▷ InfinityCat.NFin.{u + 1})) (V ≫ R ≫ R')
        (nerveMap (constantConnections (lineDerivation k)) ≫ connectionSections k) := by
  have := quasicategory_dgAlgebra k
  have := innerFibration_fst (DGAlgebra k) InfinityCat.NFin.{u + 1}
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (fst (DGAlgebra k) InfinityCat.NFin.{u + 1})
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have hS : AreNaturallyEquivalentOver (coCartesianSectionsProj (moduleFamilyProj k)
      (constantPointsMap k ▷ InfinityCat.NFin.{u + 1})) (V ≫ R) (constantSections k) := by
    refine CatTransfer.areNaturallyEquivalentOver_of_comp hq.isCoCartesianFibration_familiesProj
      (isCoCartesianFibration_modProj (algebraVertex (groundSemifree k)))
      isEquivalenceOver_constantEval ?_
    rw [Category.assoc, constantSections_constantEval]
    exact hV
  let R' : (coCartesianSections (moduleFamilyProj k)
        (constantPointsMap k ▷ InfinityCat.NFin.{u + 1}) : SSet.{u + 1}) ⟶
      coCartesianSections (moduleFamilyProj k) (finitePointsMap k ▷ InfinityCat.NFin.{u + 1}) :=
    coCartesianSectionsRestrict _ _ (nerveMap WithInitial.incl) ≫ Subcomplex.homOfLE (le_of_eq (by
      rw [← comp_whiskerRight, nerveMap_incl_constantPointsMap]))
  have hR'ι : R' ≫ (coCartesianSections (moduleFamilyProj k)
      (finitePointsMap k ▷ InfinityCat.NFin.{u + 1})).ι =
        (coCartesianSections (moduleFamilyProj k)
          (constantPointsMap k ▷ InfinityCat.NFin.{u + 1})).ι ≫
            (MonoidalClosed.pre (nerveMap WithInitial.incl)).app (moduleFamily k) ▷ _ :=
    (Category.assoc _ _ _).trans ((congrArg (coCartesianSectionsRestrict _ _ _ ≫ ·)
      (Subcomplex.homOfLE_ι _)).trans (Subcomplex.lift_ι _ _))
  have hfam := hq.isCoCartesianFibration_familiesProj
    (g := finitePointsMap k ▷ InfinityCat.NFin.{u + 1})
  have := hfam.1
  have hR'p : R' ≫ coCartesianSectionsProj (moduleFamilyProj k)
      (finitePointsMap k ▷ InfinityCat.NFin.{u + 1}) = coCartesianSectionsProj (moduleFamilyProj k)
        (constantPointsMap k ▷ InfinityCat.NFin.{u + 1}) :=
    comp_proj_of_restriction hR'ι
  have hSR : constantSections k ≫ R' =
      nerveMap (constantConnections (lineDerivation k)) ≫ connectionSections k :=
    (cancel_mono (coCartesianSections (moduleFamilyProj k)
      (finitePointsMap k ▷ InfinityCat.NFin.{u + 1})).ι).1 (constantSections_restrict k)
  refine ⟨R', hR'ι, ?_⟩
  have h := CatTransfer.areNaturallyEquivalentOver_comp_right R' hR'p hS
  rw [hSR, Category.assoc] at h
  exact h

/-- **Pullback from the point is the constant connections.**  Let `π` be any map to the spectrum
of the ground ring, and let restriction of D-modules on the line along dg points over the points
of finite type be an equivalence.  Then complexes over the ground ring are D-modules on the point,
as constant forms, and their pullback along `π` is the constant connections, under any family of
D-modules that restricts to the tuples of connections. -/
theorem exists_dmodPullback_constantConnections
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (q₀ : Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k))) ⟶
      deRham (Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k)))))
    {Y : Prestack k} (π : Y ⟶ Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k))))
    (j : nerve (finitePoints k).FullSubcategory ⟶ (dgPoints (deRham Y) : SSet.{u + 1}))
    (hj : j ≫ dgPoints.algebra (deRham Y) = finitePointsMap k)
    (res : (DModTensor Y : SSet.{u + 1}) ⟶
      coCartesianSections (moduleFamilyProj k) (finitePointsMap k ▷ InfinityCat.NFin.{u + 1}))
    (hres : res ≫ (coCartesianSections (moduleFamilyProj k)
        (finitePointsMap k ▷ InfinityCat.NFin.{u + 1})).ι =
      (DModTensor Y).ι ≫ (MonoidalClosed.pre j).app (moduleFamily k) ▷ _)
    (hre : InfinityCat.IsEquivalence res) :
    ∃ V : nerve (SemifreeOperators (groundAlgebra k)) ⟶
        DModTensor (Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k)))),
      V ≫ qcohProj (deRham (Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k))))) =
        SemifreeOperators.toNFin (groundAlgebra k) ∧
      AreNaturallyEquivalentOver (modProj _)
        (V ≫ pullback q₀ ≫ evaluation (Spec ((toAnimated k).app _
          (algebraVertex (groundSemifree k)))) (Spec.dgIdentityPoint (algebraVertex (groundSemifree k))))
        (constantForms (groundSemifree k)) ∧
      ∀ Λ : nerve (ConnectionTuples (lineDerivation k)) ⟶ DModTensor Y,
        AreNaturallyEquivalentOver (coCartesianSectionsProj (moduleFamilyProj k)
          (finitePointsMap k ▷ InfinityCat.NFin.{u + 1})) (Λ ≫ res) (connectionSections k) →
        AreNaturallyEquivalentOver (qcohProj (deRham Y)) (V ≫ dmodPullback π)
          (nerveMap (constantConnections (lineDerivation k)) ≫ Λ) := by
  let S₀ := Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k)))
  let P := deRham S₀
  have := quasicategory_dgAlgebra k
  have := innerFibration_fst (DGAlgebra k) InfinityCat.NFin.{u + 1}
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (fst (DGAlgebra k) InfinityCat.NFin.{u + 1})
  have hq := isCoCartesianFibration_moduleFamilyProj k
  -- the dg points of the de Rham prestack of the point are a trivial fibration over the algebras
  have hP : SSet.trivialFibrations (dgPoints.algebra P) :=
    MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
      (isPullback_dgPoints P) (trivialFibrations_deRham _ (trivialFibrations_spec_ground hT))
  let y : (dgPoints P : SSet.{u + 1}) _⦋0⦌ :=
    (dgPointsMap q₀).app _ (Spec.dgIdentityPoint (algebraVertex (groundSemifree k)))
  obtain ⟨ext, hext, hext₁, hext₂⟩ := exists_extendedPoints hP (j ≫ dgPointsMap (deRhamMap π))
    (by rw [Category.assoc, dgPointsMap_algebra, hj]) y rfl
  obtain ⟨R, hRι⟩ := exists_restrictSections ext (constantPointsMap k) hext
  have hRev := fun v => comp_eval_of_restriction (g := dgPoints.algebra P ▷ InfinityCat.NFin.{u + 1})
    (g' := constantPointsMap k ▷ InfinityCat.NFin.{u + 1}) (R := R) hRι v
  let Ey := pullback q₀ ≫ evaluation S₀ (Spec.dgIdentityPoint (algebraVertex (groundSemifree k)))
  have hEp : Ey ≫ modProj _ = qcohProj P :=
    (Category.assoc _ _ _).trans ((congrArg (pullback q₀ ≫ ·) (evaluation_proj _ _)).trans
      (pullback_proj q₀))
  have hRE : R ≫ constantEval k = Ey := by
    refine (cancel_mono (Mod (algebraVertex (groundSemifree k))).ι).1 ?_
    have hcE : constantEval k ≫ (Mod (algebraVertex (groundSemifree k))).ι =
        coCartesianSectionsEval (moduleFamilyProj k) (constantPointsMap k ▷ InfinityCat.NFin.{u + 1})
          (constantStar k) := Subcomplex.lift_ι _ _
    have heE : evaluation S₀ (Spec.dgIdentityPoint (algebraVertex (groundSemifree k))) ≫
        (Mod (algebraVertex (groundSemifree k))).ι =
          coCartesianSectionsEval (moduleFamilyProj k)
            (dgPoints.algebra S₀ ▷ InfinityCat.NFin.{u + 1})
            (Spec.dgIdentityPoint (algebraVertex (groundSemifree k))) := Subcomplex.lift_ι _ _
    refine ((Category.assoc _ _ _).trans (congrArg (R ≫ ·) hcE)).trans ?_
    refine Eq.trans ?_ ((congrArg (pullback q₀ ≫ ·) heE).symm.trans (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ (coCartesianSectionsRestrict_comp_eval (moduleFamilyProj k)
      (dgPoints.algebra P ▷ InfinityCat.NFin.{u + 1}) (dgPointsMap q₀)
        (Spec.dgIdentityPoint (algebraVertex (groundSemifree k)))).symm
    exact (hRev _).trans (congrArg (coCartesianSectionsEval (moduleFamilyProj k)
      (dgPoints.algebra P ▷ InfinityCat.NFin.{u + 1})) hext₂)
  have hm := isCoCartesianFibration_modProj (k := k) (algebraVertex (groundSemifree k))
  obtain ⟨-, g, hg, -, hgE⟩ := (isEquivalence_pullback_evaluation_ground hT q₀).isEquivalenceOver
    hq.isCoCartesianFibration_familiesProj hm hEp
  let V := constantForms (groundSemifree k) ≫ g
  have hV : AreNaturallyEquivalentOver (modProj _) (V ≫ Ey) (constantForms (groundSemifree k)) := by
    have h := CatTransfer.areNaturallyEquivalentOver_comp_left (constantForms (groundSemifree k)) hgE
    have e₁ : constantForms (groundSemifree k) ≫ g ≫ Ey = V ≫ Ey := (Category.assoc _ _ _).symm
    have e₂ : constantForms (groundSemifree k) ≫ 𝟙 _ = constantForms (groundSemifree k) :=
      Category.comp_id _
    exact e₂ ▸ e₁ ▸ h
  have hc : constantForms (groundSemifree k) ≫ modProj _ =
      SemifreeOperators.toNFin (groundAlgebra k) := by
    rw [← constantSections_constantEval, Category.assoc, constantEval_proj, constantSections_proj]
  refine ⟨V, ?_, hV, fun Λ hΛ => ?_⟩
  · exact ((Category.assoc _ _ _).trans (congrArg (constantForms (groundSemifree k) ≫ ·) hg)).trans
      hc
  -- on the extended points the D-modules are the constant connections
  obtain ⟨R', hR'ι, h₁⟩ :=
    areNaturallyEquivalentOver_restrict_constantConnections R V (by rw [hRE]; exact hV)
  have hfam := hq.isCoCartesianFibration_familiesProj
    (g := finitePointsMap k ▷ InfinityCat.NFin.{u + 1})
  have := hfam.1
  have hRR : R ≫ R' = dmodPullback π ≫ res := by
    refine (cancel_mono (coCartesianSections (moduleFamilyProj k)
      (finitePointsMap k ▷ InfinityCat.NFin.{u + 1})).ι).1 ?_
    rw [Category.assoc, Category.assoc, hR'ι, hres, reassoc_of% hRι, dmodPullback,
      reassoc_of% (pullback_ι (deRhamMap π)), ← comp_whiskerRight, ← comp_whiskerRight,
      ← NatTrans.comp_app, ← NatTrans.comp_app, ← MonoidalClosed.pre_map, ← MonoidalClosed.pre_map,
      hext₁]
  have hresp : res ≫ coCartesianSectionsProj (moduleFamilyProj k)
      (finitePointsMap k ▷ InfinityCat.NFin.{u + 1}) = qcohProj (deRham Y) := by
    exact comp_proj_of_restriction (g := dgPoints.algebra (deRham Y) ▷ InfinityCat.NFin.{u + 1}) hres
  refine CatTransfer.areNaturallyEquivalentOver_of_comp hq.isCoCartesianFibration_familiesProj hfam
    (hre.isEquivalenceOver hq.isCoCartesianFibration_familiesProj hfam hresp) ?_
  rw [hRR, ← Category.assoc] at h₁
  have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_left
    (nerveMap (constantConnections (lineDerivation k))) hΛ
  rw [← Category.assoc] at h₂
  exact CatTransfer.areNaturallyEquivalentOver_trans hfam h₁
    (CatTransfer.areNaturallyEquivalentOver_symm hfam h₂)

end DerivedGeometry.DeRhamLine
