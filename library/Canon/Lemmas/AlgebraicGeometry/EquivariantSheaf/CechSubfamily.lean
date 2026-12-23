import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CechSystemModule
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TotalisationNatural
import Canon.Lemmas.Algebra.Homology.AlternatingCech.ChangeOfIndex
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Complexes
import Canon.Lemmas.Algebra.Homology.AlternatingCech.LocalizationCover
import Canon.Lemmas.Algebra.Homology.AlternatingCech.MapAugmentation

/-!
# Computing Čech complexes in a subfamily covering the support

Let `f` select some of the opens of the first factor.  If, on the intersection at `s`, the members
selected are cut out by functions that generate the unit ideal together with an ideal killing the
terms of a complex of coherent modules, then these members cover the support there, and the Čech
complex of the complex may be computed with the selected opens alone.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.quasiIso_augmentation_openFamily`: exactness over a family
  of opens cut out by such functions.
* `AlgebraicGeometry.GradedRingDiagram.quasiIso_augmentation_unionSystem_cechSystem`: the
  hypothesis of the change of index for the Čech system.
-/

open CategoryTheory Limits TensorProduct

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} {κ : Type}

section Value

variable {ι : Type} (pos : Finset ι → P) (V : Q)

/-- The functions on `V` map to themselves along restrictions of the first factor. -/
theorem res_sndRing_fst {U U' : P} (h : ((U, V) : P × Q) ≤ (U', V)) (r : Y.ring V) :
    (X.prod Y).res h (sndRing X Y V U r) = sndRing X Y V U' r := by
  refine (Algebra.TensorProduct.map_tmul _ _ (1 : X.ring U) r).trans ?_
  rw [map_one, Y.res_self]
  rfl

variable (M : (X.prod Y).Modules) {S : Finset ι} (hS : S.Nonempty) {U : P}
  (h : ((U, V) : P × Q) ≤ (pos S, V))

/-- Scalars of `V` act on the components through any larger open. -/
theorem valueAt_smul_of_le (r : Y.ring V) (x : cechValue (X := X) pos V M S) :
    valueAt (r • x) hS = (X.prod Y).res h (sndRing X Y V U r) • valueAt x hS := by
  rw [res_sndRing_fst V h r]
  rfl

/-- The value of the Čech system at a non-empty set is the sum of the sections there, as modules
over the functions on a larger open. -/
def cechValueEquiv :
    cechValue (X := X) pos V M S ≃ₗ[Y.ring V]
      (ModuleCat.restrictScalars (sndRing X Y V U)).obj
        ((ModuleCat.restrictScalars ((X.prod Y).res h).toRingHom).obj
          ((totFunctor (pos S, V)).obj M)) where
  toFun x := valueAt x hS
  invFun (y : Tot M (pos S, V)) := fun _ => y
  map_add' _ _ := rfl
  map_smul' r x := valueAt_smul_of_le pos V M hS h r x
  left_inv _ := valueAt_ext fun _ => rfl
  right_inv := fun (y : Tot M (pos S, V)) => Eq.refl y

/-- The comparison, as an isomorphism of modules. -/
def cechValueIso :
    cechValue (X := X) pos V M S ≅ (ModuleCat.restrictScalars (sndRing X Y V U)).obj
      ((ModuleCat.restrictScalars ((X.prod Y).res h).toRingHom).obj
        ((totFunctor (pos S, V)).obj M)) :=
  (cechValueEquiv pos V M hS h).toModuleIso

theorem cechValueIso_hom_apply (x : cechValue (X := X) pos V M S) :
    (show Tot M (pos S, V) from (cechValueIso pos V M hS h).hom x) = valueAt x hS :=
  rfl

end Value

section OpenFamily

variable (q : Finset κ → P) (hq : Monotone q) (V : Q)

include hq in
theorem openFamily_le {t t' : Finset κ} (h : t ⊆ t') :
    ((q t, V) : P × Q) ≤ (q t', V) :=
  ⟨hq h, le_rfl⟩

/-- Restriction between the opens of a family, as modules over the functions on the first. -/
def openFamilyTrans (M : (X.prod Y).Modules) {t t' : Finset κ} (h : t ⊆ t') :
    (ModuleCat.restrictScalars
        ((X.prod Y).res (openFamily_le q hq V t.empty_subset)).toRingHom).obj
      ((totFunctor (q t, V)).obj M) ⟶
    (ModuleCat.restrictScalars
        ((X.prod Y).res (openFamily_le q hq V t'.empty_subset)).toRingHom).obj
      ((totFunctor (q t', V)).obj M) :=
  ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars
        ((X.prod Y).res (openFamily_le q hq V t.empty_subset)).toRingHom).obj
      ((totFunctor (q t, V)).obj M))
    (Y := (ModuleCat.restrictScalars
        ((X.prod Y).res (openFamily_le q hq V t'.empty_subset)).toRingHom).obj
      ((totFunctor (q t', V)).obj M))
    { toFun := totRes M (openFamily_le q hq V h)
      map_add' := map_add _
      map_smul' := fun a (x : Tot M (q t, V)) => by
        show totRes M _ ((X.prod Y).res (openFamily_le q hq V t.empty_subset) a • x) =
          (X.prod Y).res (openFamily_le q hq V t'.empty_subset) a •
            totRes M (openFamily_le q hq V h) x
        rw [LinearMap.map_smulₛₗ]
        exact congrArg (· • _) ((X.prod Y).res_trans _ _ a) }

variable (X Y) in
/-- A module over a family of opens, as modules over the functions on the first one. -/
def openFamilySystem :
    (X.prod Y).Modules ⥤ Finset κ ⥤ ModuleCat.{0} ((X.prod Y).ring (q ∅, V)) where
  obj M :=
    { obj := fun t => (ModuleCat.restrictScalars
        ((X.prod Y).res (openFamily_le q hq V t.empty_subset)).toRingHom).obj
          ((totFunctor (q t, V)).obj M)
      map := fun h => openFamilyTrans q hq V M (leOfHom h)
      map_id := fun _ => ModuleCat.hom_ext <| LinearMap.ext fun x => totRes_self x
      map_comp := fun _ _ => ModuleCat.hom_ext <| LinearMap.ext fun x =>
        (totRes_trans _ _ x).symm }
  map φ :=
    { app := fun t => (ModuleCat.restrictScalars _).map ((totFunctor (q t, V)).map φ)
      naturality := fun _ _ _ => ModuleCat.hom_ext <| LinearMap.ext fun x =>
        totRes_totMap _ φ x }
  map_id M := NatTrans.ext <| funext fun t =>
    ((totFunctor (q t, V)) ⋙ ModuleCat.restrictScalars
      ((X.prod Y).res (openFamily_le q hq V t.empty_subset)).toRingHom).map_id M
  map_comp φ ψ := NatTrans.ext <| funext fun t =>
    ((totFunctor (q t, V)) ⋙ ModuleCat.restrictScalars
      ((X.prod Y).res (openFamily_le q hq V t.empty_subset)).toRingHom).map_comp φ ψ

instance : (openFamilySystem X Y q hq V).Additive where
  map_add {_ _ φ ψ} := NatTrans.ext <| funext fun t =>
    ((totFunctor (q t, V)) ⋙ ModuleCat.restrictScalars
      ((X.prod Y).res (openFamily_le q hq V t.empty_subset)).toRingHom).map_add (f := φ) (g := ψ)

/-- On a coherent module, a member cut out by a function is the localisation at it. -/
theorem isLocalizedModule_openFamilyTrans {M : (X.prod Y).Modules} (hM : IsCoherent M)
    (t : Finset κ) (g : X.ring (q ∅))
    (hg : letI := (X.res (hq t.empty_subset)).toRingHom.toAlgebra
      IsLocalization.Away g (X.ring (q t))) :
    IsLocalizedModule (Submonoid.powers (fstRing X Y V (q ∅) g))
      (openFamilyTrans q hq V M t.empty_subset).hom := by
  have hle := openFamily_le q hq V t.empty_subset
  have := hM.isLocalizedModule_totRes hle _ (isLocalization_away_fstRing hle g hg)
  let e : ((ModuleCat.restrictScalars
        ((X.prod Y).res (openFamily_le q hq V (∅ : Finset κ).empty_subset)).toRingHom).obj
      ((totFunctor (q ∅, V)).obj M)) ≃ₗ[(X.prod Y).ring (q ∅, V)] Tot M (q ∅, V) :=
    { toFun := id
      invFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun a (x : Tot M (q ∅, V)) =>
        congrArg (fun c : (X.prod Y).ring (q ∅, V) => c • x) ((X.prod Y).res_self _ a) }
  exact IsLocalizedModule.of_linearEquiv_right (Submonoid.powers (fstRing X Y V (q ∅) g))
    (totResHom M hle).hom e

variable [LinearOrder κ] [Fintype κ]

/-- **Exactness over a family covering the support.** -/
theorem quasiIso_augmentation_openFamily (K : CochainComplex (X.prod Y).Modules ℤ)
    (hK : ∀ p, IsCoherent (K.X p)) (g : κ → X.ring (q ∅))
    (hg : ∀ t : Finset κ, letI := (X.res (hq t.empty_subset)).toRingHom.toAlgebra
      IsLocalization.Away (∏ k ∈ t, g k) (X.ring (q t)))
    (I : Ideal ((X.prod Y).ring (q ∅, V)))
    (hI : ∀ (p : ℤ), ∀ b ∈ I, ∀ x : Tot (K.X p) (q ∅, V), b • x = 0)
    (hspan : Ideal.span (Set.range fun k => fstRing X Y V (q ∅) (g k)) ⊔ I = ⊤) :
    QuasiIso (AlternatingCech.augmentation
      ((AlternatingCech.system (openFamilySystem X Y q hq V)).obj K)) := by
  refine AlternatingCech.quasiIso_augmentation_of_span_sup_eq_top
    (g := fun k => fstRing X Y V (q ∅) (g k)) (fun t p => ?_) I (fun p b hb x => ?_) hspan
  · rw [← map_prod]
    exact isLocalizedModule_openFamilyTrans q hq V (hK p) t _ (hg t)
  · exact (congrArg (fun c : (X.prod Y).ring (q ∅, V) =>
      c • (show Tot (K.X p) (q ∅, V) from x)) ((X.prod Y).res_self _ b)).trans (hI p b hb x)

end OpenFamily

section Subfamily

variable {ι : Type} [LinearOrder ι] {pos : Finset ι → P}
  (hpos : ∀ {S T : Finset ι}, S.Nonempty → S ⊆ T → pos S ≤ pos T) (f : κ → ι)
  {s : Finset ι} (hs : s.Nonempty)

include hpos hs in
/-- The intersections of the one at `s` with the members selected. -/
theorem monotone_subfamily : Monotone fun t : Finset κ => pos (s ∪ t.image f) :=
  fun _ _ h => hpos (hs.mono Finset.subset_union_left)
    (Finset.union_subset_union subset_rfl (Finset.image_subset_image h))

variable (V : Q)

variable [LinearOrder κ] [Fintype κ]

/-- The Čech system at the unions with `s`, as modules over the functions on the intersection. -/
def cechSubfamilyIso (K : CochainComplex (X.prod Y).Modules ℤ) :
    (AlternatingCech.unionSystem f
        ((AlternatingCech.system (cechSystem (X := X) (Y := Y) pos hpos V)).obj K)).obj s ≅
      (AlternatingCech.system
          (openFamilySystem X Y _ (monotone_subfamily hpos f hs) V)).obj K ⋙
        (ModuleCat.restrictScalars (sndRing X Y V
          (pos (s ∪ (∅ : Finset κ).image f)))).mapHomologicalComplex (ComplexShape.up ℤ) :=
  NatIso.ofComponents
    (fun t => HomologicalComplex.Hom.isoOfComponents
      (fun p => cechValueIso pos V (K.X p) (hs.mono Finset.subset_union_left)
        (openFamily_le _ (monotone_subfamily hpos f hs) V t.empty_subset))
      fun _ _ _ => ModuleCat.hom_ext <| LinearMap.ext fun _ => rfl)
    fun h => HomologicalComplex.hom_ext _ _ fun p => ModuleCat.hom_ext <|
      LinearMap.ext fun x => cechTrans_apply pos hpos V (K.X p)
        (Finset.union_subset_union subset_rfl (Finset.image_subset_image (leOfHom h)))
        (hs.mono Finset.subset_union_left) (hs.mono Finset.subset_union_left) x

include hs in
/-- **The selected members compute the Čech complex at `s`** if, modulo an annihilator, the
functions cutting them out generate the unit ideal. -/
theorem quasiIso_augmentation_unionSystem_cechSystem (K : CochainComplex (X.prod Y).Modules ℤ)
    (hK : ∀ p, IsCoherent (K.X p)) (g : κ → X.ring (pos (s ∪ (∅ : Finset κ).image f)))
    (hg : ∀ t : Finset κ,
      letI := (X.res (monotone_subfamily hpos f hs t.empty_subset)).toRingHom.toAlgebra
      IsLocalization.Away (∏ k ∈ t, g k) (X.ring (pos (s ∪ t.image f))))
    (I : Ideal ((X.prod Y).ring (pos (s ∪ (∅ : Finset κ).image f), V)))
    (hI : ∀ (p : ℤ), ∀ b ∈ I,
      ∀ x : Tot (K.X p) (pos (s ∪ (∅ : Finset κ).image f), V), b • x = 0)
    (hspan : Ideal.span (Set.range fun k => fstRing X Y V _ (g k)) ⊔ I = ⊤) :
    QuasiIso (AlternatingCech.augmentation ((AlternatingCech.unionSystem f
      ((AlternatingCech.system (cechSystem (X := X) (Y := Y) pos hpos V)).obj K)).obj s)) := by
  let F := ModuleCat.restrictScalars.{0} (sndRing X Y V (pos (s ∪ (∅ : Finset κ).image f)))
  let Φ := openFamilySystem X Y _ (monotone_subfamily hpos f hs) V
  have := quasiIso_augmentation_openFamily _ (monotone_subfamily hpos f hs) V K hK g hg I hI hspan
  have : QuasiIso (AlternatingCech.augmentation
      ((AlternatingCech.system Φ).obj K ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ))) := by
    rw [← AlternatingCech.map_augmentation_mapTotalIso F]
    infer_instance
  let e := cechSubfamilyIso hpos f hs V K
  rw [← quasiIso_iff_comp_right _ ((AlternatingCech.cech κ _).map e.hom),
    AlternatingCech.augmentation_naturality e.hom]
  infer_instance

end Subfamily

end AlgebraicGeometry.GradedRingDiagram
