import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CoherenceCriterion
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Localizing
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SndSystemSections
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TotalisationNatural
import Canon.Lemmas.Algebra.Homology.AlternatingCech.PostcompMap

/-!
# Coherence of pushforwards along the second projection

For a complex on a product with coherent cohomology objects, the Čech complex of its restrictions
to the opens of the second factor has coherent cohomology objects as soon as its sections over
each open have finitely generated cohomology: its cohomology localises in the second factor.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.isCoherent_homology_totalOn_sndSystem`
-/

open CategoryTheory Limits TensorProduct

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} {ι : Type} (pos : Finset ι → P)
  (hpos : ∀ {S T : Finset ι}, S.Nonempty → S ⊆ T → pos S ≤ pos T)

variable (X) in
/-- The sums over the weights of the system over an open `V`. -/
abbrev sndTotSystem {B : Type 1} [Category B] (H : Y.Modules ⥤ B) :
    (X.prod Y).Modules ⥤ Finset ι ⥤ B :=
  sndSystem (X := X) (Y := Y) pos hpos ⋙ (Functor.whiskeringRight _ _ _).obj H

instance {B : Type 1} [Category B] [Preadditive B] (H : Y.Modules ⥤ B) [H.Additive] :
    (sndTotSystem X (Y := Y) pos hpos H).Additive where
  map_add {_ _ φ ψ} := by
    ext S : 2
    exact (congrArg H.map (congrArg (fun a => NatTrans.app a S)
      ((sndSystem (X := X) (Y := Y) pos hpos).map_add (f := φ) (g := ψ)))).trans H.map_add

/-- The comparison with the Čech system over a smaller open, as modules over the larger one. -/
def sndSectionsRestrictedIso {V V' : Q} (h : V ≤ V') :
    sndTotSystem X (Y := Y) pos hpos
        (totFunctor V' ⋙ ModuleCat.restrictScalars (Y.res h).toRingHom) ≅
      cechSystemRestricted X (Y := Y) pos hpos h :=
  Functor.isoWhiskerRight (sndSectionsIso (X := X) (Y := Y) pos hpos V')
    ((Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars (Y.res h).toRingHom))

/-- The comparisons are compatible with restriction. -/
theorem whiskerLeft_totResNat_comp {V V' : Q} (h : V ≤ V') :
    Functor.whiskerLeft (sndSystem (X := X) (Y := Y) pos hpos)
          ((Functor.whiskeringRight (Finset ι) _ _).map (totResNat (X := Y) h)) ≫
        (sndSectionsRestrictedIso pos hpos h).hom =
      (sndSectionsIso (X := X) (Y := Y) pos hpos V).hom ≫
        cechRestrict (X := X) (Y := Y) pos hpos h := by
  refine NatTrans.ext <| funext fun M => NatTrans.ext <| funext fun S => ModuleCat.hom_ext <|
    LinearMap.ext fun (y : Tot (sndObj pos M S) V) => valueAt_ext (V := V') fun hS => ?_
  exact sndToCech_totRes pos V h M S y hS

variable [LinearOrder ι] [Fintype ι]

/-- The sums over the weights of the Čech complex of restrictions. -/
def sndTotalOnIso (V : Q) (K : CochainComplex (X.prod Y).Modules ℤ) :
    ((totFunctor (X := Y) V).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((AlternatingCech.totalOn (sndSystem (X := X) (Y := Y) pos hpos)
          (AlternatingCech.isUpperFamily_nonemptyFamily ι)).obj K) ≅
      (AlternatingCech.totalOn (cechSystem (X := X) (Y := Y) pos hpos V)
        (AlternatingCech.isUpperFamily_nonemptyFamily ι)).obj K :=
  (AlternatingCech.totalOnPostcompIso (sndSystem (X := X) (Y := Y) pos hpos)
      (AlternatingCech.isUpperFamily_nonemptyFamily ι) (totFunctor (X := Y) V)).app K ≪≫
    (AlternatingCech.totalOnIso (AlternatingCech.isUpperFamily_nonemptyFamily ι)
      (sndSectionsIso (X := X) (Y := Y) pos hpos V)).app K

/-- Restriction of the sums over the weights of the Čech complex of restrictions is restriction of
the Čech complexes. -/
theorem totResNat_comp_sndTotalOnIso {V V' : Q} (h : V ≤ V')
    (K : CochainComplex (X.prod Y).Modules ℤ) :
    (NatTrans.mapHomologicalComplex (totResNat (X := Y) h) (ComplexShape.up ℤ)).app
          ((AlternatingCech.totalOn (sndSystem (X := X) (Y := Y) pos hpos)
            (AlternatingCech.isUpperFamily_nonemptyFamily ι)).obj K) ≫
        ((AlternatingCech.totalOnPostcompIso (sndSystem (X := X) (Y := Y) pos hpos)
            (AlternatingCech.isUpperFamily_nonemptyFamily ι)
            (totFunctor (X := Y) V' ⋙ ModuleCat.restrictScalars (Y.res h).toRingHom)).app K ≪≫
          (AlternatingCech.totalOnIso (AlternatingCech.isUpperFamily_nonemptyFamily ι)
            (sndSectionsRestrictedIso pos hpos h)).app K).hom =
      (sndTotalOnIso pos hpos V K).hom ≫
        (AlternatingCech.totalOnMap (AlternatingCech.isUpperFamily_nonemptyFamily ι)
          (cechRestrict (X := X) (Y := Y) pos hpos h)).app K := by
  simp only [sndTotalOnIso, Iso.trans_hom, Iso.app_hom, AlternatingCech.totalOnIso_hom]
  rw [← Category.assoc, AlternatingCech.map_totalOn_comp_totalOnPostcompIso, Category.assoc,
    Category.assoc, ← NatTrans.comp_app, ← NatTrans.comp_app, ← AlternatingCech.totalOnMap_comp,
    whiskerLeft_totResNat_comp, AlternatingCech.totalOnMap_comp, NatTrans.comp_app,
    NatTrans.comp_app]

/-- **Coherence of the pushforward.** The Čech complex of restrictions of a complex with coherent
cohomology objects has coherent cohomology objects, its sections having finite cohomology. -/
theorem isCoherent_homology_totalOn_sndSystem [IsLocalizing Y]
    (K : CochainComplex (X.prod Y).Modules ℤ) (hK : ∀ p, IsCoherent (K.homology p))
    (hfin : ∀ V m, Module.Finite (Y.ring V)
      (((AlternatingCech.totalOn (cechSystem (X := X) (Y := Y) pos hpos V)
        (AlternatingCech.isUpperFamily_nonemptyFamily ι)).obj K).homology m)) (n : ℤ) :
    IsCoherent (((AlternatingCech.totalOn (sndSystem (X := X) (Y := Y) pos hpos)
      (AlternatingCech.isUpperFamily_nonemptyFamily ι)).obj K).homology n) := by
  let T := (AlternatingCech.totalOn (sndSystem (X := X) (Y := Y) pos hpos)
    (AlternatingCech.isUpperFamily_nonemptyFamily ι)).obj K
  refine isCoherent_of_finite_of_isLocalized (fun V => ?_) fun {V V'} h => ?_
  · have : Module.Finite (Y.ring V) ((HomologicalComplex.homologyFunctor
        (ModuleCat.{0} (Y.ring V)) (ComplexShape.up ℤ) n).obj
          ((AlternatingCech.totalOn (cechSystem (X := X) (Y := Y) pos hpos V)
            (AlternatingCech.isUpperFamily_nonemptyFamily ι)).obj K)) := hfin V n
    exact Module.Finite.equiv (((T.sc n).mapHomologyIso (totFunctor (X := Y) V)).symm ≪≫
      (HomologicalComplex.homologyFunctor _ _ n).mapIso
        (sndTotalOnIso pos hpos V K)).toLinearEquiv.symm
  obtain ⟨g, hg⟩ := IsLocalizing.exists_away (X := Y) h
  refine ⟨g, hg, ?_⟩
  let B : ((totFunctor (X := Y) V' ⋙ ModuleCat.restrictScalars
      (Y.res h).toRingHom).mapHomologicalComplex (ComplexShape.up ℤ)).obj T ≅ _ :=
    (AlternatingCech.totalOnPostcompIso (sndSystem (X := X) (Y := Y) pos hpos)
      (AlternatingCech.isUpperFamily_nonemptyFamily ι)
      (totFunctor (X := Y) V' ⋙ ModuleCat.restrictScalars (Y.res h).toRingHom)).app K ≪≫
    (AlternatingCech.totalOnIso (AlternatingCech.isUpperFamily_nonemptyFamily ι)
      (sndSectionsRestrictedIso pos hpos h)).app K
  let σ := (NatTrans.mapHomologicalComplex (totResNat (X := Y) h) (ComplexShape.up ℤ)).app T
  have hσ : σ = (sndTotalOnIso pos hpos V K).hom ≫
      (AlternatingCech.totalOnMap (AlternatingCech.isUpperFamily_nonemptyFamily ι)
        (cechRestrict (X := X) (Y := Y) pos hpos h)).app K ≫ B.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact totResNat_comp_sndTotalOnIso pos hpos h K
  have hL := isLocalizedModule_homologyMap_cechRestrict (X := X) (Y := Y) (pos := pos) hpos
    (h := h) g hg K hK n
  have hm : IsLocalizedModule (Submonoid.powers g) (HomologicalComplex.homologyMap σ n).hom := by
    rw [hσ, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
      ModuleCat.hom_comp, ModuleCat.hom_comp]
    let e := ((HomologicalComplex.homologyFunctor _ _ n).mapIso B.symm).toLinearEquiv
    let e' := ((HomologicalComplex.homologyFunctor _ _ n).mapIso
      (sndTotalOnIso pos hpos V K)).toLinearEquiv
    have h1 := IsLocalizedModule.of_linearEquiv (Submonoid.powers g) _ e (hf := hL)
    exact IsLocalizedModule.of_linearEquiv_right (Submonoid.powers g) _ e' (hf := h1)
  have : PreservesFiniteLimits (totFunctor (X := Y) V' ⋙
      ModuleCat.restrictScalars (Y.res h).toRingHom) := comp_preservesFiniteLimits _ _
  have : PreservesFiniteColimits (totFunctor (X := Y) V' ⋙
      ModuleCat.restrictScalars (Y.res h).toRingHom) := comp_preservesFiniteColimits _ _
  show IsLocalizedModule (Submonoid.powers g) ((totResNat (X := Y) h).app (T.sc n).homology).hom
  rw [NatTrans.app_homology (totResNat (X := Y) h) (T.sc n), ModuleCat.hom_comp,
    ModuleCat.hom_comp]
  have h2 := IsLocalizedModule.of_linearEquiv (Submonoid.powers g) _
    ((T.sc n).mapHomologyIso (totFunctor (X := Y) V' ⋙
      ModuleCat.restrictScalars (Y.res h).toRingHom)).toLinearEquiv (hf := hm)
  exact IsLocalizedModule.of_linearEquiv_right (Submonoid.powers g) _
    ((T.sc n).mapHomologyIso (totFunctor (X := Y) V)).symm.toLinearEquiv (hf := h2)

end AlgebraicGeometry.GradedRingDiagram
