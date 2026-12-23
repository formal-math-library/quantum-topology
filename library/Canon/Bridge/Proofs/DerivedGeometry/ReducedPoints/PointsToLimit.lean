import Canon.Bridge.Proofs.DerivedGeometry.ReducedPoints.ExtensionFibres
import Canon.Bridge.Proofs.InfinityCat.LeftBaseChange.SmoothFibres
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.ReducedPoints.ArrowsTarget
import Canon.Lemmas.DerivedGeometry.ReducedPoints.LaftPoints
import Canon.Lemmas.InfinityCat.LeftAnodyneDescent
import Canon.Lemmas.InfinityCat.LeftAnodyneFactorisation
import Canon.Lemmas.InfinityCat.RestrictionDescent

/-!
# D-modules are the limit over the points over reduced algebras of finite type

The dg points of the de Rham prestacks of the points over reduced algebras of finite type map to
those of the de Rham prestack.  Factor this map over dg algebras as a left anodyne map, along
which sections descend, and a map of left fibrations, which is a weak equivalence on every fibre
since a point extension is one over reduced algebras.  So pullback to the family is an
equivalence.

## Main results

* `ReducedPoints.isSymMonFunctor_dmodToLimit`.
* `ReducedPoints.isEquivalence_dmodToLimit`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open DerivedGeometry

noncomputable section

namespace ReducedPoints

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k} {K : SSet.{u + 1}}
  {f : K ⟶ Y.points} {ev : (arrowsFrom (f ≫ Y.proj) : SSet.{u + 1}) ⟶ Y.points}
  (h : Prestack.IsPointExtension f ev)

/-- Pullback to a family of points is a symmetric monoidal functor. -/
theorem isSymMonFunctor_dmodToLimit :
    InfinityCat.IsSymmetricMonoidal (Prestack.dmodProj Y) ∧
      InfinityCat.IsSymmetricMonoidal (dmodLimitProj (f ≫ Y.proj)) ∧
      InfinityCat.IsSymMonFunctor (Prestack.dmodProj Y) (dmodLimitProj (f ≫ Y.proj))
        (Prestack.dmodToLimit f ev h) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  refine ⟨hq.isSymmetricMonoidal_sections _, hq.isSymmetricMonoidal_sections _, ?_⟩
  have hr := hq.isSymMonFunctor_restrict (Prestack.dgPoints.algebra (Prestack.deRham Y))
    (Prestack.deRhamPointsMap ev h.1)
  have key : ∀ (g : (deRhamPointsOfFamily (arrowsFrom.target (f ≫ Y.proj)) : SSet.{u + 1}) ⊗
      InfinityCat.NFin.{u + 1} ⟶ DGAlgebra k ⊗ InfinityCat.NFin.{u + 1})
      (e : Prestack.deRhamPointsMap ev h.1 ▷ _ ≫
        Prestack.dgPoints.algebra (Prestack.deRham Y) ▷ _ = g),
      InfinityCat.IsSymMonFunctor (Prestack.dmodProj Y)
        (InfinityCat.coCartesianSectionsProj (moduleFamilyProj k) g)
        (InfinityCat.coCartesianSectionsRestrict _ _ (Prestack.deRhamPointsMap ev h.1) ≫
          SSet.Subcomplex.homOfLE
            (le_of_eq (congrArg (InfinityCat.coCartesianSections (moduleFamilyProj k)) e))) := by
    rintro g rfl
    exact (Category.comp_id (InfinityCat.coCartesianSectionsRestrict (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (Prestack.deRham Y) ▷ InfinityCat.NFin.{u + 1})
      (Prestack.deRhamPointsMap ev h.1))).symm ▸ hr
  rw [Prestack.dmodToLimit_id]
  exact key _ (by rw [← comp_whiskerRight, Prestack.deRhamPointsMap_algebra])

/-- Pullback to a family of points is an equivalence when the point extension is a weak
equivalence over every reduced algebra. -/
theorem isEquivalence_dmodToLimit
    (hev : ∀ A : CommAlgCat.{u} k, IsReduced A → HigherCat.IsWeakEquivalence
      (SSet.pullbackFibreMap ev h.1 (SSet.const (X := Δ[0]) (discreteAlgebra A)))) :
    InfinityCat.IsEquivalence (Prestack.dmodToLimit f ev h) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have := InfinityCat.quasicategory_tensor_NFin (DGAlgebra k)
  have := hq.1.1
  have : SSet.Quasicategory (moduleFamily k) :=
    SSet.quasicategory_of_innerFibration (moduleFamilyProj k)
  have : SSet.Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  let g := Prestack.deRhamPointsMap ev h.1
  let alg := Prestack.dgPoints.algebra (Prestack.deRham Y)
  let alg' := deRhamPointsOfFamily.algebra (arrowsFrom.target (f ≫ Y.proj))
  have hg : g ≫ alg = alg' := Prestack.deRhamPointsMap_algebra ev h.1
  have halg : SSet.leftFibrations alg := MorphismProperty.of_isPullback
    (P := SSet.leftHornInclusions.rlp) (Prestack.isPullback_dgPoints (Prestack.deRham Y))
    (Prestack.deRham Y).property
  obtain ⟨L, a, π, _, ha, hπ, haπ⟩ := SSet.exists_leftAnodyne_comp_leftFibration alg'
  have := ha _ halg
  have sq : CommSq g a alg π := ⟨hg.trans haπ.symm⟩
  let b := sq.lift
  have hb : a ≫ b = g := sq.fac_left
  have hbπ : b ≫ alg = π := sq.fac_right
  -- the comparison of left fibrations is a weak equivalence on every fibre
  have hfib : ∀ R, HigherCat.IsWeakEquivalence
      (SSet.pullbackFibreMap b hbπ (SSet.const (X := Δ[0]) R)) := fun R => by
    let c : (Δ[0] : SSet.{u + 1}) ⟶ DGAlgebra k := SSet.const R
    have hac := SSet.isWeakEquivalence_fibreMap_of_leftAnodyne
      (fun {P} => deRhamPointsOfFamily.exists_lift_algebra (f ≫ Y.proj) (P := P)) hπ ha haπ R
    refine hac.of_comp_left ?_
    have e : SSet.pullbackFibreMap a haπ c ≫ SSet.pullbackFibreMap b hbπ c =
        SSet.pullbackFibreMap g hg c := by
      refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, SSet.pullbackFibreMap_fst, SSet.pullbackFibreMap_fst_assoc,
        SSet.pullbackFibreMap_fst, hb]
    rw [e]
    let d : (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k :=
      c ≫ toAnimated k ≫ animatedAlgebras.reducedPoints k
    have sq₁ := (IsPullback.of_hasPullback alg' c).paste_horiz
      (isPullback_fibreProduct (arrowsFrom.target (f ≫ Y.proj))
        (toAnimated k ≫ animatedAlgebras.reducedPoints k))
    have sq₂ := (IsPullback.of_hasPullback alg c).paste_horiz
      ((Prestack.isPullback_dgPoints (Prestack.deRham Y)).paste_horiz
        (isPullback_fibreProduct Y.proj (animatedAlgebras.reducedPoints k)))
    have e' : SSet.pullbackFibreMap g hg c =
        sq₁.isoPullback.hom ≫ SSet.pullbackFibreMap ev h.1 d ≫ sq₂.isoPullback.inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, Category.assoc, SSet.pullbackFibreMap_fst, sq₂.isoPullback_hom_fst,
        sq₁.isoPullback_hom_fst_assoc, SSet.pullbackFibreMap_fst_assoc]
      rfl
    rw [e']
    refine (HigherCat.isWeakEquivalence_of_isIso _).comp
      (HigherCat.IsWeakEquivalence.comp ?_ (HigherCat.isWeakEquivalence_of_isIso _))
    have hd : d = SSet.const (discreteAlgebra ((CommAlgCat.nilradicalReduction k).obj
        (nerveEquiv ((animatedAlgebras.piZero k).app _ ((toAnimated k).app _ R))))) := by
      change c ≫ toAnimated k ≫ animatedAlgebras.reducedPoints k = _
      rw [← Category.assoc, SSet.const_comp, const_comp_reducedPoints]
    have hev' : ∀ (d' : (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k) (A : CommAlgCat.{u} k),
        IsReduced A → d' = SSet.const (discreteAlgebra A) →
          HigherCat.IsWeakEquivalence (SSet.pullbackFibreMap ev h.1 d') := by
      rintro _ A hA rfl
      exact hev A hA
    exact hev' d _ isReduced_quotient_nilradical hd
  obtain ⟨b', hb'π, ⟨Φ, hΦ₀, hΦ₁, hΦ⟩, Ψ, hΨ₀, hΨ₁, hΨ⟩ :=
    SSet.leftFibrations.exists_inverse_over hπ halg b hbπ hfib
  let q := moduleFamilyProj k
  let N := InfinityCat.NFin.{u + 1}
  have ebπ : b ▷ N ≫ alg ▷ N = π ▷ N := by rw [← comp_whiskerRight, hbπ]
  have eaπ : a ▷ N ≫ π ▷ N = alg' ▷ N := by rw [← comp_whiskerRight, haπ]
  let Fb : (InfinityCat.coCartesianSections q (alg ▷ N) : SSet.{u + 1}) ⟶
      InfinityCat.coCartesianSections q (π ▷ N) :=
    InfinityCat.coCartesianSectionsRestrict q _ b ≫
      SSet.Subcomplex.homOfLE (le_of_eq (congrArg (InfinityCat.coCartesianSections q) ebπ))
  have hFb : Fb ≫ (InfinityCat.coCartesianSections q (π ▷ N)).ι =
      (InfinityCat.coCartesianSections q (alg ▷ N)).ι ≫ (MonoidalClosed.pre b).app _ ▷ N := by
    rw [Category.assoc, SSet.Subcomplex.homOfLE_ι]
    exact SSet.Subcomplex.lift_ι _ _
  have hFbEq : InfinityCat.IsEquivalence Fb :=
    (InfinityCat.isEquivalence_of_homotopyEquivalence_over q (a := b) (b := b')
      (by rw [← comp_whiskerRight, hb'π]) Ψ hΨ₀ hΨ₁
      (by rw [← comp_whiskerRight, hΨ, comp_whiskerRight]) Φ hΦ₀ hΦ₁
      (by rw [← comp_whiskerRight, hΦ, comp_whiskerRight]) Fb hFb).1
  let Fa : (InfinityCat.coCartesianSections q (π ▷ N) : SSet.{u + 1}) ⟶
      InfinityCat.coCartesianSections q (alg' ▷ N) :=
    InfinityCat.coCartesianSectionsRestrict q _ a ≫
      SSet.Subcomplex.homOfLE (le_of_eq (congrArg (InfinityCat.coCartesianSections q) eaπ))
  have key : ∀ (g' : (deRhamPointsOfFamily (arrowsFrom.target (f ≫ Y.proj)) : SSet.{u + 1}) ⊗ N ⟶
      DGAlgebra k ⊗ N) (e : a ▷ N ≫ π ▷ N = g'), InfinityCat.IsEquivalence
        (InfinityCat.coCartesianSectionsRestrict q (π ▷ N) a ≫ SSet.Subcomplex.homOfLE
          (le_of_eq (congrArg (InfinityCat.coCartesianSections q) e))) := by
    rintro _ rfl
    convert (?_ : InfinityCat.IsEquivalence
      (InfinityCat.coCartesianSectionsRestrict q (π ▷ N) a)) using 1
    · exact Category.comp_id _
    exact InfinityCat.isEquivalence_coCartesianSectionsRestrict_of_descends hq.1 _ a fun _ =>
      InfinityCat.MarkedPair.descends_of_leftAnodyne hq.1 ha _
  have e : Prestack.dmodToLimit f ev h = Fb ≫ Fa := by
    have h₁ : Prestack.dmodToLimit f ev h ≫ (InfinityCat.coCartesianSections q (alg' ▷ N)).ι =
        (InfinityCat.coCartesianSections q (alg ▷ N)).ι ≫ (MonoidalClosed.pre g).app _ ▷ N :=
      ((congrArg (· ≫ _) (Prestack.dmodToLimit_id _ _ h)).trans (Category.assoc _ _ _)).trans
        ((congrArg (_ ≫ ·) (SSet.Subcomplex.homOfLE_ι _)).trans (SSet.Subcomplex.lift_ι _ _))
    have h₂ : Fa ≫ (InfinityCat.coCartesianSections q (alg' ▷ N)).ι =
        (InfinityCat.coCartesianSections q (π ▷ N)).ι ≫ (MonoidalClosed.pre a).app _ ▷ N :=
      (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (SSet.Subcomplex.homOfLE_ι _)).trans (SSet.Subcomplex.lift_ι _ _))
    refine (cancel_mono (InfinityCat.coCartesianSections q (alg' ▷ N)).ι).1 ?_
    refine h₁.trans (Eq.symm ?_)
    refine (Category.assoc Fb Fa _).trans ((congrArg (Fb ≫ ·) h₂).trans
      (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hFb).trans
        (Category.assoc _ _ _))).trans ?_))
    rw [← comp_whiskerRight, ← NatTrans.comp_app, ← MonoidalClosed.pre_map, hb]
  rw [e]
  exact hFbEq.comp (key _ eaπ)

end ReducedPoints
