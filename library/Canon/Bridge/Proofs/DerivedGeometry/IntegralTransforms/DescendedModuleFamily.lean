import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.DescendedBaseChange
import Canon.Bridge.Proofs.DerivedGeometry.SimplicialAlgebraLocalization
import Canon.Bridge.Proofs.DerivedGeometry.SimplicialAlgebraPushouts.StrictPushouts
import Canon.Bridge.Proofs.DerivedGeometry.SimplicialModules.RestrictionConservative
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.FibreGenerated
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.TensorColimits
import Canon.Lemmas.InfinityCat.FamilySheaves.MemberTransfer
import Canon.Lemmas.InfinityCat.RelativeLocalization.Comparison

/-!
# The modules over animated algebras are a family of modules

A coCartesian family over animated algebras that pulls back to the family of modules over
simplicial algebras is a family of modules: its members are compactly generated stable with
dualisable compact objects and colimit preserving tensor product, its transports have cocontinuous
conservative right adjoints, and base change holds (Ben-Zvi, Francis and Nadler, Section 3.1).

## Main results

* `DerivedGeometry.isModuleFamily_descendedModules`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory
open scoped Cardinal

noncomputable section

namespace DerivedGeometry

open FamilySheaves

variable {k : Type u} [CommRing k] [Quasicategory (animatedAlgebras k)]
  {M N : SSet.{u + 1}} {q₂ : M ⟶ animatedAlgebras k ⊗ NFin.{u + 1}} {t : N ⟶ M}
  {r : N ⟶ (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗ NFin.{u + 1}}
  {Ψ : N ⟶ simplicialModuleFamily k}

/-- The members of the descended family have the properties of the modules over an algebra. -/
theorem member_fields_descendedModules (hq₂ : IsCoCartesianFamily q₂)
    (sq : IsPullback t r q₂ (animatedAlgebras.ofSimplicialAlgebraFunctor k ▷ NFin.{u + 1}))
    (hΨ : IsEquivalenceOver r (simplicialModuleFamilyProj k) Ψ) (s : (animatedAlgebras k) _⦋0⦌) :
    InfinityCat.IsCompactlyGenerated.{u} (underlying (familyFibreProj q₂ s) : SSet.{u + 1}) ∧
      (∀ x : (underlying (familyFibreProj q₂ s) : SSet.{u + 1}) _⦋0⦌,
        SSet.IsCardinalCompact (ℵ₀ : Cardinal.{u}) x → IsDualisable (familyFibreProj q₂ s) x) ∧
      IsStableCategory (underlying (familyFibreProj q₂ s) : SSet.{u + 1}) ∧
      ∀ K : SSet.{u + 1}, (∀ n, Small.{u} (K.obj n)) →
        IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1}) (familyFibreProj q₂ s) := by
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  obtain ⟨a, ⟨i⟩⟩ := exists_vertexIso_of_isLocalizationAt
    (isLocalizationAt_ofSimplicialAlgebraFunctor k) s
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq i.inv
  have hfi : (animatedAlgebras k).IsInvertibleEdge f.edge :=
    (isInvertibleEdge_iff_isIso_homMk f).2
      (by rw [hf]; exact ⟨i.hom, i.inv_hom_id, i.hom_inv_id⟩)
  obtain ⟨e₀, he₀, heq₀⟩ := hq₂.exists_equivalence_member_of_invertible f hfi
  obtain ⟨e₁, he₁⟩ := exists_iso_member_of_isPullback sq a
  have hp := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hr : IsCoCartesianFibration r := hq₂.1.of_isPullback sq
  obtain ⟨e', -, he'⟩ := hΨ.exists_baseChange hr hp.1 (isPullback_familyFibre r a)
    (isPullback_familyFibre (simplicialModuleFamilyProj k) a)
  have := (hr.of_isPullback (isPullback_familyFibre r a)).1
  have := (hp.2 a).isCoCartesianFibration.1
  have := (hq₂.2 ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app _ a)).isCoCartesianFibration.1
  have : Quasicategory (fibre (r ≫ fst _ NFin.{u + 1}) a : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (familyFibreProj r a)
  have : Quasicategory (fibre (simplicialModuleFamilyProj k ≫ fst _ NFin.{u + 1}) a :
      SSet.{u + 1}) :=
    quasicategory_of_innerFibration (familyFibreProj (simplicialModuleFamilyProj k) a)
  have : Quasicategory (fibre (q₂ ≫ fst _ NFin.{u + 1})
      ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app _ a) : SSet.{u + 1}) :=
    quasicategory_of_innerFibration
      (familyFibreProj q₂ ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app _ a))
  obtain ⟨B, rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨hst, hcg, hd⟩ := SimplicialModuleTuple.compactlyGenerated_member B fun K hK =>
    isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj
      _ K hK
  exact (hq₂.2 s).member_fields_of_isEquivalence (hp.2 _)
    (e := e₀ ≫ e₁.hom ≫ e')
    (he₀.comp ((isEquivalence_of_isIso e₁.hom).comp he'.isEquivalence))
    (by rw [Category.assoc, Category.assoc, he'.1, he₁, heq₀]) hcg (fun x hx => (hd x).1 hx) hst
    fun K hK =>
      isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj
        _ K hK

/-- Transports of the descended family have cocontinuous conservative right adjoints. -/
theorem exists_conservativeRightAdjoint_descendedModules (hq₂ : IsCoCartesianFamily q₂)
    (sq : IsPullback t r q₂ (animatedAlgebras.ofSimplicialAlgebraFunctor k ▷ NFin.{u + 1}))
    (hΨ : IsEquivalenceOver r (simplicialModuleFamilyProj k) Ψ)
    {s t' : (animatedAlgebras k) _⦋0⦌} (f : Edge s t')
    (hs : Quasicategory (InfinityCat.fibre (oneProj q₂) s : SSet.{u + 1}))
    (ht : Quasicategory (InfinityCat.fibre (oneProj q₂) t' : SSet.{u + 1})) :
    ∃ (F : (⟨_, hs⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, ht⟩)
      (G : (⟨_, ht⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hs⟩),
      IsAssociatedFunctor (oneProj q₂) f F.hom ∧ Nonempty (InfinityCat.Adjunction F G) ∧
        (∀ K : SSet.{u + 1}, (∀ n, Small.{u} (K.obj n)) → PreservesColimitsOfShape K G.hom) ∧
        IsConservative G.hom := by
  let L := animatedAlgebras.ofSimplicialAlgebraFunctor k
  have hp := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hr : IsCoCartesianFibration r := hq₂.1.of_isPullback sq
  have hq' := isCoCartesianFibration_oneProj hq₂.1
  have hr₁ := isCoCartesianFibration_oneProj hr
  have hp₁ := isCoCartesianFibration_oneProj hp.1
  have hbase : lift (𝟙 (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}))
      (SSet.const (NFin.pt.{u + 1} 1)) ≫ L ▷ NFin.{u + 1} =
        L ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)) := by
    rw [lift_whiskerRight, Category.id_comp, comp_lift, Category.comp_id, comp_const]
  have houter := (isPullback_oneProj (p := r)).paste_horiz sq
  rw [hbase] at houter
  let t₁ := (isPullback_oneProj (p := q₂)).lift _ _ (houter.w.trans (Category.assoc _ _ _).symm)
  have sq₁ : IsPullback t₁ (oneProj r) (oneProj q₂) L := by
    refine IsPullback.of_right ?_ ((isPullback_oneProj (p := q₂)).lift_snd _ _ _)
      (isPullback_oneProj (p := q₂))
    rwa [IsPullback.lift_fst]
  obtain ⟨Ψ₁, -, hΨ₁⟩ := hΨ.exists_baseChange hr hp.1 (isPullback_oneProj (p := r))
    (isPullback_oneProj (p := simplicialModuleFamilyProj k))
  have hΨc := (CatTransfer.exists_inverse_preserving hr₁ hp₁ hΨ₁).2.1
  refine exists_conservativeRightAdjoint_of_isLocalizationAt hq'
    (isLocalizationAt_ofSimplicialAlgebraFunctor k) (fun {a b} g ha hb => ?_) f hs ht
  have := hr₁.1
  have := hp₁.1
  have := hq'.1
  have hqa := quasicategory_fibre (oneProj (simplicialModuleFamilyProj k)) (nerveEquiv.symm a)
  have hqb := quasicategory_fibre (oneProj (simplicialModuleFamilyProj k)) (nerveEquiv.symm b)
  obtain ⟨F', G', hF', ⟨adj⟩, hc, hcs⟩ :=
    exists_rightAdjoint_familyAt_simplicialModuleFamilyProj k (nerve.edgeMk g) hqa hqb
  obtain ⟨Fr, hFr⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hr₁ (nerve.edgeMk g)
  have hF : IsAssociatedFunctor (oneProj q₂) ((nerve.edgeMk g).map L) _ :=
    IsAssociatedFunctor.of_isPullback_of_forall sq₁
      (fun _ he => hq'.isCoCartesianEdge_app_of_isPullback sq₁ he) _ hFr
  have hsq := IsAssociatedFunctor.areNaturallyEquivalent_fibreMap hp₁ Ψ₁ hΨ₁.1 hΨc hFr hF'
  let i := fun c : SimplicialObject (CommAlgCat.{u} k) =>
    fibreIsoOfIsPullback sq₁ (nerveEquiv.symm c)
  let φ := fun c : SimplicialObject (CommAlgCat.{u} k) =>
    InfinityCat.fibreMap Ψ₁ hΨ₁.1 (nerveEquiv.symm c)
  have hφ : ∀ c, IsEquivalence ((i c).inv ≫ φ c) := fun c =>
    have := quasicategory_fibre (oneProj q₂) (L.app _ (nerveEquiv.symm c))
    have := quasicategory_fibre (oneProj r) (nerveEquiv.symm c)
    (isEquivalence_of_isIso (i c).inv).comp (hΨ₁.isEquivalence_fibreMap _)
  refine (exists_conservativeRightAdjoint_of_square (C := ⟨_, ha⟩) (D := ⟨_, hb⟩)
    (ObjectProperty.homMk ((i a).inv ≫ Fr ≫ (i b).hom)) adj
    (ΦC := ObjectProperty.homMk ((i a).inv ≫ φ a)) (ΦD := ObjectProperty.homMk ((i b).inv ≫ φ b))
    (hφ a) (hφ b) ?_ (fun K hK => ?_) hc hcs).elim fun G hG =>
      ⟨_, G, hF, hG.1, hG.2.1, hG.2.2⟩
  · change AreNaturallyEquivalent (((i a).inv ≫ Fr ≫ (i b).hom) ≫ (i b).inv ≫ φ b)
      (((i a).inv ≫ φ a) ≫ F'.hom)
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact hsq.symm.comp_left _
  · have hcg := (SimplicialModuleTuple.compactlyGenerated_member a fun K hK =>
      isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj
        _ K hK).2.1
    have := hcg.1
    have := hqa
    exact ((isEquivalence_of_isIso (oneFibreIso (simplicialModuleFamilyProj k)
      (nerveEquiv.symm a)).hom).isPresentable_iff.2 hcg.isPresentable).hasColimitsOfShape hK

/-- **The modules over animated algebras are a family of modules.** -/
theorem isModuleFamily_descendedModules (hq₂ : IsCoCartesianFamily q₂)
    (sq : IsPullback t r q₂ (animatedAlgebras.ofSimplicialAlgebraFunctor k ▷ NFin.{u + 1}))
    (hΨ : IsEquivalenceOver r (simplicialModuleFamilyProj k) Ψ) :
    IsModuleFamily q₂ :=
  have hfields := member_fields_descendedModules hq₂ sq hΨ
  have hadj := hasRightAdjointTransport_oneProj hq₂.1
    (exists_conservativeRightAdjoint_descendedModules hq₂ sq hΨ)
  { family := hq₂
    compactlyGenerated := fun s => (hfields s).1
    dualisable := fun s => (hfields s).2.1
    stable := fun s => (hfields s).2.2.1
    tensor := fun s => (hfields s).2.2.2
    adjunction := exists_conservativeRightAdjoint_descendedModules hq₂ sq hΨ
    cartesian := fun e x hx => exists_isCartesianEdge_oneProj hq₂.1 hadj e x hx
    baseChange := fun zz => isCartesianEdge_descendedModules_of_isPushoutSquare hq₂.1 sq hΨ hadj
      (exists_strictPushout_of_isPushoutSquare k) zz }

end DerivedGeometry
