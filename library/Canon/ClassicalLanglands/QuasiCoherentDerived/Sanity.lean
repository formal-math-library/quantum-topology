import Canon.ClassicalLanglands.QuasiCoherentDerived.Witnesses.DerivedCategory
import Canon.Lemmas.ClassicalLanglands.KFlatEmpty
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.DerivedTransport.Integral
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.DerivedTransport.RightDerived
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Family
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.IdentityTransport
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.ObjectCohomology
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.ShiftComplex
import Canon.Lemmas.ClassicalLanglands.Mukai.IntegralBoundedCoherent
import Canon.Lemmas.ClassicalLanglands.Mukai.LinearPullback
import Canon.Lemmas.ClassicalLanglands.Mukai.LinearTensor
import Canon.Lemmas.ClassicalLanglands.Mukai.LinearTensoring
import Canon.Lemmas.ClassicalLanglands.Mukai.ModelKernel
import Canon.Lemmas.ClassicalLanglands.Mukai.ModelProjectionFormula
import Canon.Lemmas.ClassicalLanglands.Mukai.ModelShift
import Canon.Lemmas.InfinityCat.GraphKernel
import Canon.Lemmas.FurtherNotions.ModuleFunctors.LeftModules

/-!
# Tests for derived functors read off from a family over schemes

Families of derived categories of quasi-coherent sheaves exist over every quasi-compact separated
scheme.  In them `D(X)` is the derived infinity-category of quasi-coherent sheaves; derived pullback
and derived tensor product are those of K-flat complexes; derived pushforward along an affine
morphism is the direct image of sheaves; `[n]` is the shift of complexes; integral functors are the
composites of the classical derived functors, and the structure sheaf of the diagonal is the kernel
of the identity; functors linear over `D(B)` commute with tensoring by inverse images from `B` and
carry modules over an algebra in `D(B)` to such modules, and pullback over `B` and tensoring with an
object are linear.
-/

noncomputable section

namespace AlgebraicGeometry.Scheme.QuasiCoherentDerivedSanity

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat HomologicalComplex

variable {S : Scheme.{u}} [S.IsSeparated] [CompactSpace S] {E : SSet.{u + 1}}
  {L : nerve (KFlatTuple (quasicompactSeparated S)) ⟶ E}
  {q : E ⟶ operatorBase (quasicompactSeparated S)}
  {X Y Z : (quasicompactSeparated S).FullSubcategory}

instance isSeparated_obj (X : (quasicompactSeparated S).FullSubcategory) : X.obj.left.IsSeparated :=
  have := X.property.2
  isSeparated_left X.obj

instance compactSpace_obj (X : (quasicompactSeparated S).FullSubcategory) :
    CompactSpace X.obj.left :=
  have := X.property.1
  QuasiCompact.compactSpace_of_compactSpace X.obj.hom

section Category

variable (S) in
/-- **The localisation of the tuples of K-flat complexes is a family of derived categories.** -/
theorem isDerivedQCohFamily :
    IsDerivedQCohFamily (quasicompactSeparated S) (qcohLocalization S) (qcohFamily S) :=
  isDerivedQCohFamily_qcohFamily S

variable (S) in
/-- The family is a coCartesian fibration. -/
theorem isCoCartesianFibration : InfinityCat.IsCoCartesianFibration (qcohFamily S) :=
  (isDerivedQCohFamily S).isCoCartesianFibration

/-- **Every family of derived categories is equivalent to this one over the base**, with the same
objects of K-flat complexes. -/
theorem exists_isEquivalence_family (h : IsDerivedQCohFamily (quasicompactSeparated S) L q) :
    ∃ T : qcohTotal S ⟶ E, InfinityCat.IsEquivalence T ∧ T ≫ q = qcohFamily S ∧
      AreNaturallyEquivalentOver q (qcohLocalization S ≫ T) L :=
  have := h.isLocalization.1
  exists_equivalence_over_of_isLocalizationAt h.isCoCartesianFibration
    (isLocalizationAt_mem_of_isLocalization (isDerivedQCohFamily S).isLocalization)
    (isLocalizationAt_mem_of_isLocalization h.isLocalization)
    ((isDerivedQCohFamily S).comp_proj.trans h.comp_proj.symm)

/-- The derived category of a scheme lies over the pointed set with one other point. -/
theorem derivedQCoh_toFinPointed (x : (derivedQCoh q X : SSet.{u + 1}) _⦋0⦌) :
    operatorBase.toFinPointed.app (op ⦋0⦌) ((qcohFamily S).app (op ⦋0⦌) x.1) = NFin.pt 1 :=
  (congrArg (fun t => operatorBase.toFinPointed.app (op ⦋0⦌) t)
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (fibre_ι_comp (qcohFamily S) (operatorBase.pt X 1)) (op ⦋0⦌)) x)).trans
        (ComposableArrows.ext₀ rfl)

/-- `D(X)` is a quasicategory. -/
theorem quasicategory (X : (quasicompactSeparated S).FullSubcategory) :
    Quasicategory (derivedQCoh q X : SSet.{u + 1}) :=
  (isDerivedQCohFamily S).quasicategory_derivedQCoh X

/-- **`D(X)` is the localisation of K-flat complexes at quasi-isomorphisms.** -/
theorem exists_isLocalizationAt (X : (quasicompactSeparated S).FullSubcategory) :
    ∃ l : nerve (isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶
        (derivedQCoh q X : SSet.{u + 1}),
      l ≫ (fibre (qcohFamily S) (operatorBase.pt X 1)).ι =
          nerveMap (KFlatTuple.single X) ≫ qcohLocalization S ∧
        SSet.IsLocalizationAt (InfinityCat.nerveEdges (kFlatQuasiIso X.obj.left)) l :=
  ⟨(isDerivedQCohFamily S).modelLocalization X, (isDerivedQCohFamily S).modelLocalization_ι X,
    (isDerivedQCohFamily S).isLocalizationAt_modelLocalization X⟩

/-- **`D(X)` is the derived infinity-category of the category of quasi-coherent sheaves.** -/
theorem exists_isEquivalence_derivedInfinityCategory
    (X : (quasicompactSeparated S).FullSubcategory) :
    ∃ e : (derivedQCoh q X : SSet.{u + 1}) ⟶
        derivedInfinityCategory (Modules.qcProp X.obj.left).FullSubcategory,
      InfinityCat.IsEquivalence e :=
  (isDerivedQCohFamily S).exists_isEquivalence_derivedInfinityCategory X

/-- **`D(Spec R)` is the derived infinity-category of the category of `R`-modules.** -/
theorem exists_isEquivalence_moduleCat
    {R : CommRingCat.{u}} (a : Spec R ⟶ S) (ha : quasicompactSeparated S (Over.mk a)) :
    ∃ e : (derivedQCoh q ⟨Over.mk a, ha⟩ : SSet.{u + 1}) ⟶
        derivedInfinityCategory (ModuleCat.{u} R), InfinityCat.IsEquivalence e :=
  (isDerivedQCohFamily S).exists_isEquivalence_moduleCat a ha

/-- **The homotopy category of `D(X)` is the derived category of quasi-coherent sheaves**, in which
a sheaf in degree `n` is that sheaf, as a complex in degree `n`. -/
theorem exists_homotopyEquivalence (X : (quasicompactSeparated S).FullSubcategory)
    [HasDerivedCategory.{u + 1} (Modules.qcProp X.obj.left).FullSubcategory] :
    ∃ e : SSet.hoFunctor.obj (derivedQCoh q X : SSet.{u + 1}) ≌
        DerivedCategory (Modules.qcProp X.obj.left).FullSubcategory,
      ∀ (M : (Modules.qcProp X.obj.left).FullSubcategory) (n : ℤ) (x),
        IsSheafInDegree q L M.obj n x → Nonempty (e.functor.obj (Truncated.HomotopyCategory.mk x) ≅
          (DerivedCategory.singleFunctor _ n).obj M) :=
  ⟨(isDerivedQCohFamily S).homotopyEquivalence X, fun M _ _ hx =>
    (isDerivedQCohFamily S).nonempty_iso_single M (isSheafInDegree_iff.1 hx)⟩

end Category

section FinitePresentation

open Limits

/-- Finite free sheaves are of finite presentation. -/
theorem isFinitePresentation_free {W : Scheme.{u}} (I : Type u) [Finite I] :
    SheafOfModules.IsFinitePresentation (R := W.ringCatSheaf)
      (SheafOfModules.free (R := W.ringCatSheaf) I) := by
  let Q : SheafOfModules.Presentation (SheafOfModules.free (R := W.ringCatSheaf) I) :=
    SheafOfModules.presentationOfIsCokernelFree
      (0 : SheafOfModules.free (R := W.ringCatSheaf) PEmpty.{u + 1} ⟶ _) (𝟙 _) zero_comp
      (CokernelCofork.IsColimit.ofId _ rfl)
  have hQ : Q.quasicoherentData.shrink.IsFinitePresentation :=
    SheafOfModules.QuasicoherentData.IsFinitePresentation.mk.{u, u, u, u} fun _ =>
      ⟨⟨inferInstanceAs (Finite I)⟩, ⟨inferInstanceAs (Finite PEmpty)⟩⟩
  constructor
  exact ⟨_, hQ⟩

/-- The zero sheaf is of finite presentation. -/
theorem isFinitePresentation_of_isZero {W : Scheme.{u}} {M : W.Modules} (h : IsZero M) :
    SheafOfModules.IsFinitePresentation (R := W.ringCatSheaf) M := by
  have h₀ : IsZero (SheafOfModules.free (R := W.ringCatSheaf) PEmpty.{u + 1}) :=
    (IsZero.iff_id_eq_zero _).2 ((SheafOfModules.freeHomEquiv _).injective
      (funext fun a => a.elim))
  exact (SheafOfModules.isFinitePresentation W.ringCatSheaf).prop_of_iso (h₀.iso h)
    (isFinitePresentation_free _)

/-- The structure sheaf is of finite presentation. -/
theorem isFinitePresentation_of_iso_unit {W : Scheme.{u}} {M : W.Modules}
    (e : M ≅ SheafOfModules.unit W.ringCatSheaf) :
    SheafOfModules.IsFinitePresentation (R := W.ringCatSheaf) M :=
  (SheafOfModules.isFinitePresentation W.ringCatSheaf).prop_of_iso
    (@coproductUniqueIso _ (SheafOfModules W.ringCatSheaf) _ _
      (fun _ : PUnit.{u + 1} => SheafOfModules.unit W.ringCatSheaf) ≪≫ e.symm)
    (isFinitePresentation_free PUnit)

end FinitePresentation

section Objects

/-- Every object is represented by a complex. -/
theorem exists_isRepresentedBy (x : (derivedQCoh q X : SSet.{u + 1}) _⦋0⦌) :
    ∃ K, IsRepresentedBy q x K :=
  (isDerivedQCohFamily S).exists_isRepresentedBy x

/-- Complexes that represent one object have isomorphic cohomology sheaves. -/
theorem nonempty_homology_iso {x : (derivedQCoh q X : SSet.{u + 1}) _⦋0⦌}
    {K K' : (isKFlatQuasicoherent X.obj.left).FullSubcategory} (hK : IsRepresentedBy q x K)
    (hK' : IsRepresentedBy q x K') (m : ℤ) :
    Nonempty (K.obj.homology m ≅ K'.obj.homology m) :=
  (isDerivedQCohFamily S).nonempty_homology_iso hK hK' m

/-- A complex represents an object. -/
theorem exists_isRepresentedBy_of_complex
    (K : (isKFlatQuasicoherent X.obj.left).FullSubcategory) :
    ∃ x : (derivedQCoh q X : SSet.{u + 1}) _⦋0⦌, IsRepresentedBy q x K :=
  ⟨_, (isDerivedQCohFamily S).isModelledOn K⟩

/-- A complex represents an object exactly if the object is equivalent to that of the complex. -/
theorem isRepresentedBy_iff {x : (derivedQCoh q X : SSet.{u + 1}) _⦋0⦌}
    {K : (isKFlatQuasicoherent X.obj.left).FullSubcategory} :
    IsRepresentedBy q x K ↔ ∃ e : SSet.Edge x
      (((isDerivedQCohFamily S).modelLocalization X).app (op ⦋0⦌) (nerveEquiv.symm K)),
        InfinityCat.IsInvertibleEdge e :=
  (isDerivedQCohFamily S).isRepresentedBy_iff x K

/-- Representation is invariant under equivalence. -/
theorem isRepresentedBy_of_edge {x y : (derivedQCoh q X : SSet.{u + 1}) _⦋0⦌} {e : SSet.Edge x y}
    (he : InfinityCat.IsInvertibleEdge e) {K : (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    (hK : IsRepresentedBy q y K) : IsRepresentedBy q x K := by
  obtain ⟨a, ha⟩ := isRepresentedBy_iff.1 hK
  exact isRepresentedBy_iff.2 (exists_invertible_composite_edge he ha)

/-- **`D(X)` is the value at `X` of every family of derived categories**, up to an equivalence under
which the objects of K-flat complexes correspond. -/
theorem exists_isEquivalence_familyValue
    (h : IsDerivedQCohFamily (quasicompactSeparated S) L q)
    (X : (quasicompactSeparated S).FullSubcategory) :
    ∃ e : (derivedQCoh q X : SSet.{u + 1}) ⟶ familyValue q X, InfinityCat.IsEquivalence e ∧
      ∀ x K, IsRepresentedBy q x K → IsModelledOn q L (e.app _ x) K := by
  have := h.quasicategory_derivedQCoh X
  obtain ⟨e, he, hL⟩ := exists_isEquivalence_of_isLocalizationAt
    ((isDerivedQCohFamily S).isLocalizationAt_modelLocalization X)
    (h.isLocalizationAt_modelLocalization X)
  refine ⟨e, he, fun x K hK => ?_⟩
  obtain ⟨a, ha⟩ := isRepresentedBy_iff.1 hK
  have i := CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv hL
  obtain ⟨b, hb⟩ := i.exists_edge (nerveEquiv.symm K)
  exact (h.isRepresentedBy_iff _ K).2 (exists_invertible_composite_edge (ha.map e) hb)

/-- Being a sheaf in a degree is invariant under equivalence. -/
theorem isSheafInDegree_of_edge {x y : (derivedQCoh q X : SSet.{u + 1}) _⦋0⦌} {e : SSet.Edge x y}
    (he : InfinityCat.IsInvertibleEdge e) {M : X.obj.left.Modules} {n : ℤ}
    (hy : IsSheafInDegree q L M n y) : IsSheafInDegree q L M n x := by
  obtain ⟨K, hK, h₀⟩ := hy
  exact ⟨K, isRepresentedBy_of_edge he hK, h₀⟩

/-- The structure sheaf in each degree is an object of `D(X)`. -/
theorem exists_isSheafInDegree_unit (X : (quasicompactSeparated S).FullSubcategory) (n : ℤ) :
    ∃ x, IsSheafInDegree q L (SheafOfModules.unit X.obj.left.ringCatSheaf) n x :=
  (isDerivedQCohFamily S).exists_isPlacedSheaf_unit X n

/-- Each quasi-coherent sheaf in each degree is an object of `D(X)`. -/
theorem exists_isSheafInDegree {M : X.obj.left.Modules} (hM : M.IsQuasicoherent) (n : ℤ) :
    ∃ x, IsSheafInDegree q L M n x :=
  (isDerivedQCohFamily S).exists_isSheafInDegree M hM n

/-- A sheaf in a degree is unique up to equivalence. -/
theorem exists_edge_of_isSheafInDegree
    {M : X.obj.left.Modules} {n : ℤ} {x y : (derivedQCoh q X : SSet.{u + 1}) _⦋0⦌}
    (hx : IsSheafInDegree q L M n x) (hy : IsSheafInDegree q L M n y) :
    ∃ e : SSet.Edge x y, InfinityCat.IsInvertibleEdge e :=
  (isDerivedQCohFamily S).exists_edge_of_isSheafInDegree (Iso.refl M) hx hy

/-- The sheaf is determined by the object. -/
theorem nonempty_iso_of_isSheafInDegree {M N : X.obj.left.Modules} {n : ℤ}
    {x : (derivedQCoh q X : SSet.{u + 1}) _⦋0⦌} (hM : IsSheafInDegree q L M n x)
    (hN : IsSheafInDegree q L N n x) : Nonempty (M ≅ N) := by
  obtain ⟨K, hK, -, ⟨i⟩⟩ := hM
  obtain ⟨K', hK', -, ⟨i'⟩⟩ := hN
  obtain ⟨j⟩ := nonempty_homology_iso hK hK' n
  exact ⟨i.symm ≪≫ j ≪≫ i'⟩

/-- The structure sheaf of a non-empty scheme in degree `n` is no sheaf in another degree. -/
theorem not_isSheafInDegree_of_ne [Nonempty X.obj.left] {m n : ℤ} (hmn : m ≠ n)
    {x : (derivedQCoh q X : SSet.{u + 1}) _⦋0⦌}
    (hx : IsSheafInDegree q L (SheafOfModules.unit X.obj.left.ringCatSheaf) n x)
    (M : X.obj.left.Modules) : ¬ IsSheafInDegree q L M m x :=
  (isDerivedQCohFamily S).not_isPlacedSheaf_of_ne hmn hx M

/-- A sheaf in a degree has bounded coherent cohomology exactly if it is of finite presentation. -/
theorem hasBoundedCoherentCohomology_iff {M : X.obj.left.Modules} {n : ℤ}
    {x : (derivedQCoh q X : SSet.{u + 1}) _⦋0⦌} (hx : IsSheafInDegree q L M n x) :
    HasBoundedCoherentCohomology q L x ↔
      SheafOfModules.IsFinitePresentation (R := X.obj.left.ringCatSheaf) M := by
  obtain ⟨K, hK, h₀, ⟨i⟩⟩ := hx
  refine ⟨fun ⟨K', hK', hf, _⟩ => ?_, fun hM => ⟨K, hK, fun m => ?_, {n}, fun m hm =>
    h₀ m (by simpa using hm)⟩⟩
  · obtain ⟨j⟩ := nonempty_homology_iso hK' hK n
    exact (SheafOfModules.isFinitePresentation X.obj.left.ringCatSheaf).prop_of_iso (j ≪≫ i) (hf n)
  · by_cases hm : m = n
    · subst hm
      exact (SheafOfModules.isFinitePresentation X.obj.left.ringCatSheaf).prop_of_iso i.symm hM
    · exact isFinitePresentation_of_isZero (h₀ m hm)

end Objects

section Degrees

open Limits
open scoped Classical ZeroObject

/-- The structure sheaf in each of the degrees in `s`, and zero in the others. -/
def unitOn (W : Scheme.{u}) (s : Set ℤ) (n : ℤ) : W.Modules :=
  if n ∈ s then SheafOfModules.unit W.ringCatSheaf else 0

/-- The complex with zero differential of these sheaves is K-flat. -/
theorem isKFlatQuasicoherent_unitOn (W : Scheme.{u}) (s : Set ℤ) :
    isKFlatQuasicoherent W (zeroDifferential (unitOn W s)) := by
  refine isKFlatQuasicoherent_of_d_eq_zero (fun n => ?_) (fun _ _ => rfl) fun U _ n => ?_
  · change (unitOn W s n).IsQuasicoherent
    by_cases hn : n ∈ s
    · exact (Modules.qcProp W).prop_of_iso (eqToIso (if_pos hn).symm)
        Modules.isQuasicoherent_functionsModule
    · exact (Modules.qcProp W).prop_of_isZero ((isZero_zero _).of_iso (eqToIso (if_neg hn)))
  · by_cases hn : n ∈ s
    · exact projective_sections_of_iso_unit (eqToIso (if_pos hn)) U
    · exact projective_sections_of_isZero ((isZero_zero _).of_iso (eqToIso (if_neg hn))) U

/-- **For every set `s` of degrees some object has coherent cohomology that is not zero exactly in
the degrees in `s`, and it is bounded exactly if `s` is finite.** -/
theorem exists_hasBoundedCoherentCohomology_iff
    (X : (quasicompactSeparated S).FullSubcategory) [Nonempty X.obj.left] (s : Set ℤ) :
    ∃ (x : (derivedQCoh q X : SSet.{u + 1}) _⦋0⦌)
      (K : (isKFlatQuasicoherent X.obj.left).FullSubcategory), IsRepresentedBy q x K ∧
      (∀ n, SheafOfModules.IsFinitePresentation (R := X.obj.left.ringCatSheaf)
        (K.obj.homology n)) ∧ (∀ n, IsZero (K.obj.homology n) ↔ n ∉ s) ∧
      (HasBoundedCoherentCohomology q L x ↔ s.Finite) := by
  let K : (isKFlatQuasicoherent X.obj.left).FullSubcategory :=
    ⟨_, isKFlatQuasicoherent_unitOn X.obj.left s⟩
  obtain ⟨x, hx⟩ := exists_isRepresentedBy_of_complex (q := q) K
  let i (n : ℤ) : K.obj.homology n ≅ unitOn X.obj.left s n :=
    homologyIsoOfDEqZero _ (fun _ _ => rfl) n
  have h₀ {n : ℤ} (hn : n ∉ s) : IsZero (K.obj.homology n) :=
    (isZero_zero _).of_iso (i n ≪≫ eqToIso (if_neg hn))
  have h₁ {n : ℤ} (hn : n ∈ s) : ¬ IsZero (K.obj.homology n) := fun hz =>
    not_isZero_structureSheaf (hz.of_iso (i n ≪≫ eqToIso (if_pos hn)).symm)
  have hf (n : ℤ) : SheafOfModules.IsFinitePresentation (R := X.obj.left.ringCatSheaf)
      (K.obj.homology n) := by
    by_cases hn : n ∈ s
    · exact isFinitePresentation_of_iso_unit (i n ≪≫ eqToIso (if_pos hn))
    · exact isFinitePresentation_of_isZero (h₀ hn)
  refine ⟨x, K, hx, hf, fun n => ⟨fun hz hn => h₁ hn hz, h₀⟩,
    fun ⟨K', hK', _, t, ht⟩ => t.finite_toSet.subset fun n hn => ?_, fun hs =>
    ⟨K, hx, hf, hs.toFinset, fun n hn => h₀ fun h => hn (hs.mem_toFinset.2 h)⟩⟩
  by_contra hnt
  obtain ⟨j⟩ := nonempty_homology_iso hx hK' n
  exact h₁ hn ((ht n hnt).of_iso j)

end Degrees

section Functors

omit [S.IsSeparated] [CompactSpace S] in
/-- The inverse image of the zero complex has no cohomology. -/
theorem isZero_homology_pullback_zeroFlat (f : Y ⟶ X) (m : ℤ) :
    Limits.IsZero (((kFlatPullback f.hom.left).obj (KFlatEmpty.zeroFlat X)).obj.homology m) :=
  ((Modules.pullback f.hom.left).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    homologyFunctor Y.obj.left.Modules (ComplexShape.up ℤ) m).map_isZero (Limits.isZero_zero _)

/-- Derived pullback exists and is unique up to natural equivalence. -/
theorem exists_isDerivedPullback (f : Y ⟶ X) :
    ∃ F, IsDerivedPullback q f F ∧
      ∀ G, IsDerivedPullback q f G → InfinityCat.AreNaturallyEquivalent F G := by
  obtain ⟨F, hF⟩ := (isCoCartesianFibration S).exists_isAssociatedFunctor
    (operatorBase.edge f (𝟙 (FinPtd.of 1)))
  exact ⟨F, hF, fun G hG => hF.areNaturallyEquivalent (isCoCartesianFibration S) rfl hG⟩

/-- **Derived pullback takes the object of a K-flat complex to that of its inverse image.** -/
theorem isRepresentedBy_pullback {f : Y ⟶ X} {F} (hF : IsDerivedPullback q f F)
    {x : (derivedQCoh q X : SSet.{u + 1}) _⦋0⦌}
    {K : (isKFlatQuasicoherent X.obj.left).FullSubcategory} (hK : IsRepresentedBy q x K) :
    IsRepresentedBy q (F.app _ x) ((kFlatPullback f.hom.left).obj K) :=
  isRepresentedBy_iff.2 ((isDerivedPullback_iff.1 hF).exists_edge_modelLocalization
    (isDerivedQCohFamily S) hK)

/-- Derived pullback along a flat morphism is the inverse image of sheaves. -/
theorem isSheafInDegree_pullback {f : Y ⟶ X} [Flat f.hom.left] [QuasiCompact f.hom.left]
    [QuasiSeparated f.hom.left] {F} (hF : IsDerivedPullback q f F) {M : X.obj.left.Modules} {n : ℤ}
    {x} (hx : IsSheafInDegree q L M n x) :
    IsSheafInDegree q L ((Modules.pullback f.hom.left).obj M) n (F.app _ x) :=
  (isDerivedPullback_iff.1 hF).isSheafInDegree_of_flat (isDerivedQCohFamily S) hx

/-- Derived pullbacks compose. -/
theorem isDerivedPullback_comp {f : Y ⟶ X} {g : Z ⟶ Y} {F G H} (hF : IsDerivedPullback q f F)
    (hG : IsDerivedPullback q g G) (hH : IsDerivedPullback q (g ≫ f) H) :
    InfinityCat.AreNaturallyEquivalent (F ≫ G) H :=
  areNaturallyEquivalent_transport_comp.{u, u + 1} (isCoCartesianFibration S)
    (op_comp (f := g) (g := f)).symm (Category.id_comp _) hF hG hH

/-- Derived pullback takes the structure sheaf in a degree to the structure sheaf. -/
theorem isSheafInDegree_pullback_unit {f : Y ⟶ X}
    {F} (hF : IsDerivedPullback q f F) {n : ℤ} {x}
    (hx : IsSheafInDegree q L (SheafOfModules.unit X.obj.left.ringCatSheaf) n x) :
    IsSheafInDegree q L (SheafOfModules.unit Y.obj.left.ringCatSheaf) n (F.app _ x) :=
  (isDerivedPullback_iff.1 hF).isSheafInDegree_unit (isDerivedQCohFamily S) hx

/-- A functor constant at the structure sheaf of a non-empty scheme is no derived pullback. -/
theorem not_isDerivedPullback_const [Nonempty Y.obj.left] {f : Y ⟶ X} {n : ℤ} {c}
    (hc : IsSheafInDegree q L (SheafOfModules.unit Y.obj.left.ringCatSheaf) n c) :
    ¬ IsDerivedPullback q f (SSet.const c) := fun hF => by
  obtain ⟨K, hK, -, ⟨i⟩⟩ := hc
  obtain ⟨x, hx⟩ := exists_isRepresentedBy_of_complex (q := q) (KFlatEmpty.zeroFlat X)
  have h := isRepresentedBy_pullback hF hx
  rw [const_app_zero] at h
  obtain ⟨j⟩ := nonempty_homology_iso hK h n
  exact not_isZero_structureSheaf
    (((isZero_homology_pullback_zeroFlat f n).of_iso j).of_iso i.symm)

/-- The derived tensor product exists and is unique up to natural equivalence. -/
theorem exists_isDerivedTensor (X : (quasicompactSeparated S).FullSubcategory) :
    ∃ T, IsDerivedTensor q X T ∧
      ∀ T', IsDerivedTensor q X T' → InfinityCat.AreNaturallyEquivalent T T' := by
  obtain ⟨T, hT⟩ := IsTransportTensor.exists_isTransportTensor.{u, u + 1}
    (isCoCartesianFibration S) ((isDerivedQCohFamily S).isEquivalence_lift_rho X)
  exact ⟨T, isDerivedTensor_iff.2 hT, fun T' hT' =>
    IsTransportTensor.areNaturallyEquivalent.{u, u + 1} (isCoCartesianFibration S)
      ((isDerivedQCohFamily S).isEquivalence_lift_rho X) hT (isDerivedTensor_iff.1 hT')⟩

/-- **The derived tensor product takes the objects of two K-flat complexes to that of their tensor
product.** -/
theorem isRepresentedBy_tensor {T} (hT : IsDerivedTensor q X T)
    {x y : (derivedQCoh q X : SSet.{u + 1}) _⦋0⦌}
    {K M : (isKFlatQuasicoherent X.obj.left).FullSubcategory} (hK : IsRepresentedBy q x K)
    (hM : IsRepresentedBy q y M) :
    IsRepresentedBy q (T.app _ (x, y)) ((kFlatTensor X.obj.left).obj (K, M)) :=
  isRepresentedBy_iff.2 ((isDerivedTensor_iff.1 hT).exists_edge_modelLocalization
    (isDerivedQCohFamily S) hK hM)

/-- The derived tensor product of the structure sheaves in degrees `m` and `n` is the structure
sheaf in degree `m + n`. -/
theorem isSheafInDegree_tensor_unit {T}
    (hT : IsDerivedTensor q X T) {m n : ℤ} {x y}
    (hx : IsSheafInDegree q L (SheafOfModules.unit X.obj.left.ringCatSheaf) m x)
    (hy : IsSheafInDegree q L (SheafOfModules.unit X.obj.left.ringCatSheaf) n y) :
    IsSheafInDegree q L (SheafOfModules.unit X.obj.left.ringCatSheaf) (m + n) (T.app _ (x, y)) :=
  (isDerivedTensor_iff.1 hT).isSheafInDegree_unit (isDerivedQCohFamily S) hx hy

/-- On a non-empty scheme the first projection is no derived tensor product. -/
theorem not_isDerivedTensor_fst [Nonempty X.obj.left] :
    ¬ IsDerivedTensor q X (fst _ _) := fun hT => by
  obtain ⟨c, hc⟩ := exists_isSheafInDegree_unit (L := qcohLocalization S) (q := qcohFamily S) X 0
  obtain ⟨d, hd⟩ := exists_isSheafInDegree_unit (L := qcohLocalization S) (q := qcohFamily S) X 1
  exact not_isSheafInDegree_of_ne one_ne_zero hc _
    (isSheafInDegree_tensor_unit (q := qcohFamily S) hT hc hd)

end Functors

section Derived

open MainEquivalence.DerivedTransport

section Maps

variable [HasDerivedCategory.{u + 1} (Modules.qcProp X.obj.left).FullSubcategory]

section

variable [HasDerivedCategory.{u + 1} (Modules.qcProp Y.obj.left).FullSubcategory] {f : Y ⟶ X}

/-- **Derived pullback is the left derived functor of the inverse image** on the derived categories
of quasi-coherent sheaves. -/
theorem isLeftDerivedFunctor_pullback {F} (hF : IsDerivedPullback q f F) :
    ∃ α : DerivedCategory.Q ⋙ onDerived (isDerivedQCohFamily S) F ⟶
        (Modules.qcPullback f.hom.left).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q,
      (onDerived (isDerivedQCohFamily S) F).IsLeftDerivedFunctor α (quasiIso _ (.up ℤ)) :=
  exists_isLeftDerivedFunctor_pullback (isDerivedQCohFamily S) hF

/-- **Derived pushforward is the right derived functor of the direct image** on the derived
categories of quasi-coherent sheaves. -/
theorem isRightDerivedFunctor_pushforward [QuasiCompact f.hom.left] [QuasiSeparated f.hom.left] {R}
    (hR : IsDerivedPushforward q f R) :
    ∃ β : (Modules.qcPushforward f.hom.left).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ⟶
        DerivedCategory.Q ⋙ onDerived (isDerivedQCohFamily S) R,
      (onDerived (isDerivedQCohFamily S) R).IsRightDerivedFunctor β (quasiIso _ (.up ℤ)) := by
  obtain ⟨F, _, _, hF, ⟨adj⟩⟩ := hR
  exact exists_isRightDerivedFunctor_pushforward (isDerivedQCohFamily S) hF adj

end

/-- **The derived tensor product is the left derived functor, in both variables, of the tensor
product** of complexes of quasi-coherent sheaves. -/
theorem isLeftDerivedFunctor_tensor {T} (hT : IsDerivedTensor q X T) :
    ∃ α : DerivedCategory.Q.prod DerivedCategory.Q ⋙ onDerived₂ (isDerivedQCohFamily S) T ⟶
        Modules.qcTensor X.obj.left ⋙ DerivedCategory.Q,
      (onDerived₂ (isDerivedQCohFamily S) T).IsLeftDerivedFunctor α
        ((quasiIso _ (.up ℤ)).prod (quasiIso _ (.up ℤ))) :=
  exists_isLeftDerivedFunctor_tensor (isDerivedQCohFamily S) (isDerivedTensor_iff.1 hT)

/-- **On the derived categories of quasi-coherent sheaves an integral functor is
`x ↦ Rp₂_* (Lp₁^* x ⊗ c)`**, for the left derived functors of inverse image and tensor product and
the right derived functor of the direct image. -/
theorem exists_derivedFunctors_integralFunctor {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y}
    [HasDerivedCategory.{u + 1} (Modules.qcProp Y.obj.left).FullSubcategory]
    [HasDerivedCategory.{u + 1} (Modules.qcProp Z.obj.left).FullSubcategory]
    [QuasiCompact p₂.hom.left] [QuasiSeparated p₂.hom.left] {c Φ}
    (hΦ : IsIntegralFunctor q p₁ p₂ c Φ) :
    ∃ (F : DerivedCategory (Modules.qcProp X.obj.left).FullSubcategory ⥤
          DerivedCategory (Modules.qcProp Z.obj.left).FullSubcategory)
      (T : DerivedCategory (Modules.qcProp Z.obj.left).FullSubcategory ×
          DerivedCategory (Modules.qcProp Z.obj.left).FullSubcategory ⥤
        DerivedCategory (Modules.qcProp Z.obj.left).FullSubcategory)
      (R : DerivedCategory (Modules.qcProp Z.obj.left).FullSubcategory ⥤
          DerivedCategory (Modules.qcProp Y.obj.left).FullSubcategory)
      (α : DerivedCategory.Q ⋙ F ⟶
        (Modules.qcPullback p₁.hom.left).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
      (β : DerivedCategory.Q.prod DerivedCategory.Q ⋙ T ⟶
        Modules.qcTensor Z.obj.left ⋙ DerivedCategory.Q)
      (γ : (Modules.qcPushforward p₂.hom.left).mapHomologicalComplex (.up ℤ) ⋙
        DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ R),
      F.IsLeftDerivedFunctor α (quasiIso _ (.up ℤ)) ∧
      T.IsLeftDerivedFunctor β ((quasiIso _ (.up ℤ)).prod (quasiIso _ (.up ℤ))) ∧
      R.IsRightDerivedFunctor γ (quasiIso _ (.up ℤ)) ∧
      Nonempty (onDerived (isDerivedQCohFamily S) Φ ≅ F ⋙
        Prod.sectL _ (((isDerivedQCohFamily S).homotopyEquivalence Z).functor.obj
          (Truncated.HomotopyCategory.mk c)) ⋙ T ⋙ R) := by
  obtain ⟨-, F, G, R, hF, ⟨T, hT, eG⟩, hR, e⟩ := hΦ
  obtain ⟨α, hα⟩ := isLeftDerivedFunctor_pullback hF
  obtain ⟨β, hβ⟩ := isLeftDerivedFunctor_tensor hT
  obtain ⟨γ, hγ⟩ := isRightDerivedFunctor_pushforward hR
  exact ⟨_, _, _, α, β, γ, hα, hβ, hγ, nonempty_iso_onDerived_integral _ eG e⟩

end Maps

/-- The derived category of the abelian category of quasi-coherent sheaves on `X`. -/
abbrev QCohDerived (X : (quasicompactSeparated S).FullSubcategory)
    [HasDerivedCategory.{u + 1} (Modules.qcProp X.obj.left).FullSubcategory] :=
  DerivedCategory (Modules.qcProp X.obj.left).FullSubcategory

variable [HasDerivedCategory.{u + 1} (Modules.qcProp X.obj.left).FullSubcategory]

/-- The object of the derived category given by an object of `D(X)`, through the equivalence of the
homotopy category of `D(X)` with the derived category. -/
def derivedObject (c : (derivedQCoh (qcohFamily S) X : SSet.{u + 1}) _⦋0⦌) : QCohDerived X :=
  ((isDerivedQCohFamily S).homotopyEquivalence X).functor.obj (Truncated.HomotopyCategory.mk c)

/-- The functor of two variables of derived categories given by one on `D(X)`. -/
def derivedFunctor₂ (T : (derivedQCoh (qcohFamily S) X : SSet.{u + 1}) ⊗
      (derivedQCoh (qcohFamily S) X : SSet.{u + 1}) ⟶ derivedQCoh (qcohFamily S) X) :
    QCohDerived X × QCohDerived X ⥤ QCohDerived X :=
  let e := (isDerivedQCohFamily S).homotopyEquivalence X
  e.inverse.prod e.inverse ⋙ (Functor.LaxMonoidal.μ hoFunctor _ _).toFunctor ⋙
    (hoFunctor.map T).toFunctor ⋙ e.functor

variable [HasDerivedCategory.{u + 1} (Modules.qcProp Y.obj.left).FullSubcategory]

/-- The functor of derived categories given by a functor `D(X) ⟶ D(Y)`. -/
def derivedFunctor (Φ : (derivedQCoh (qcohFamily S) X : SSet.{u + 1}) ⟶
    derivedQCoh (qcohFamily S) Y) : QCohDerived X ⥤ QCohDerived Y :=
  ((isDerivedQCohFamily S).homotopyEquivalence X).inverse ⋙ (hoFunctor.map Φ).toFunctor ⋙
    ((isDerivedQCohFamily S).homotopyEquivalence Y).functor

/-- `F` is the left derived functor of the inverse image of quasi-coherent sheaves along `f`. -/
def IsLeftDerivedPullback (f : Y ⟶ X) (F : QCohDerived X ⥤ QCohDerived Y) : Prop :=
  ∃ α : DerivedCategory.Q ⋙ F ⟶
      (Modules.qcPullback f.hom.left).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q,
    F.IsLeftDerivedFunctor α (quasiIso _ (.up ℤ))

/-- `R` is the right derived functor of the direct image of quasi-coherent sheaves along `f`. -/
def IsRightDerivedPushforward (f : Y ⟶ X) [QuasiCompact f.hom.left] [QuasiSeparated f.hom.left]
    (R : QCohDerived Y ⥤ QCohDerived X) : Prop :=
  ∃ β : (Modules.qcPushforward f.hom.left).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ R,
    R.IsRightDerivedFunctor β (quasiIso _ (.up ℤ))

/-- `T` is the left derived functor, in both variables, of the tensor product of complexes of
quasi-coherent sheaves. -/
def IsLeftDerivedTensor (T : QCohDerived X × QCohDerived X ⥤ QCohDerived X) : Prop :=
  ∃ α : DerivedCategory.Q.prod DerivedCategory.Q ⋙ T ⟶
      Modules.qcTensor X.obj.left ⋙ DerivedCategory.Q,
    T.IsLeftDerivedFunctor α ((quasiIso _ (.up ℤ)).prod (quasiIso _ (.up ℤ)))

/-- A derived pullback gives the left derived functor of the inverse image. -/
theorem isLeftDerivedPullback {f : Y ⟶ X} {F} (hF : IsDerivedPullback q f F) :
    IsLeftDerivedPullback f (derivedFunctor F) :=
  isLeftDerivedFunctor_pullback hF

/-- A derived pushforward gives the right derived functor of the direct image. -/
theorem isRightDerivedPushforward {f : Y ⟶ X} [QuasiCompact f.hom.left]
    [QuasiSeparated f.hom.left] {R} (hR : IsDerivedPushforward q f R) :
    IsRightDerivedPushforward f (derivedFunctor R) :=
  isRightDerivedFunctor_pushforward hR

/-- A derived tensor product gives the left derived functor of the tensor product. -/
theorem isLeftDerivedTensor {T} (hT : IsDerivedTensor q X T) :
    IsLeftDerivedTensor (derivedFunctor₂ T) :=
  isLeftDerivedFunctor_tensor hT

variable [HasDerivedCategory.{u + 1} (Modules.qcProp Z.obj.left).FullSubcategory]

/-- `G` is the functor `x ↦ Rp₂_* (Lp₁^* x ⊗ c)` of derived categories, for the left derived
functors of inverse image and tensor product and the right derived functor of the direct image. -/
def IsClassicalIntegral (p₁ : Z ⟶ X) (p₂ : Z ⟶ Y) [QuasiCompact p₂.hom.left]
    [QuasiSeparated p₂.hom.left] (c : QCohDerived Z) (G : QCohDerived X ⥤ QCohDerived Y) : Prop :=
  ∃ F T R, IsLeftDerivedPullback p₁ F ∧ IsLeftDerivedTensor T ∧ IsRightDerivedPushforward p₂ R ∧
    Nonempty (G ≅ F ⋙ Prod.sectL _ c ⋙ T ⋙ R)

/-- An integral functor gives the classical one, `x ↦ Rp₂_* (Lp₁^* x ⊗ c)`. -/
theorem isClassicalIntegral {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y} [QuasiCompact p₂.hom.left]
    [QuasiSeparated p₂.hom.left] {c Φ} (hΦ : IsIntegralFunctor q p₁ p₂ c Φ) :
    IsClassicalIntegral p₁ p₂ (derivedObject c) (derivedFunctor Φ) := by
  obtain ⟨F, T, R, α, β, γ, hα, hβ, hγ, e⟩ := exists_derivedFunctors_integralFunctor hΦ
  exact ⟨F, T, R, ⟨α, hα⟩, ⟨β, hβ⟩, ⟨γ, hγ⟩, e⟩

end Derived

section External

variable {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y}

/-- The external tensor product exists on the product of two schemes, and it is unique up to natural
equivalence. -/
theorem exists_isExternalTensor
    (hZ : IsPullback p₁.hom.left p₂.hom.left X.obj.hom Y.obj.hom) :
    ∃ G, IsExternalTensor q p₁ p₂ G ∧
      ∀ G', IsExternalTensor q p₁ p₂ G' → InfinityCat.AreNaturallyEquivalent G G' := by
  obtain ⟨F₁, h₁, u₁⟩ := exists_isDerivedPullback (q := q) p₁
  obtain ⟨F₂, h₂, u₂⟩ := exists_isDerivedPullback (q := q) p₂
  obtain ⟨T, hT, uT⟩ := exists_isDerivedTensor (q := q) Z
  refine ⟨_, ⟨hZ, F₁, F₂, T, h₁, h₂, hT, areNaturallyEquivalent_refl _⟩,
    fun G' ⟨_, F₁', F₂', T', h₁', h₂', hT', e⟩ => ?_⟩
  exact ((((u₁ F₁' h₁').tensorHom (u₂ F₂' h₂')).comp_right T).trans
    ((uT T' hT').comp_left (F₁' ⊗ₘ F₂'))).trans e.symm

/-- The tensor product of the inverse images of two complexes. -/
def boxTensor (p₁ : Z ⟶ X) (p₂ : Z ⟶ Y) (K : (isKFlatQuasicoherent X.obj.left).FullSubcategory)
    (M : (isKFlatQuasicoherent Y.obj.left).FullSubcategory) :
    (isKFlatQuasicoherent Z.obj.left).FullSubcategory :=
  (kFlatTensor Z.obj.left).obj
    ((kFlatPullback p₁.hom.left).obj K, (kFlatPullback p₂.hom.left).obj M)

/-- **The external tensor product takes the objects of two K-flat complexes to that of the tensor
product of their inverse images.** -/
theorem isRepresentedBy_externalTensor {G} (hG : IsExternalTensor q p₁ p₂ G)
    {x : (derivedQCoh q X : SSet.{u + 1}) _⦋0⦌} {y : (derivedQCoh q Y : SSet.{u + 1}) _⦋0⦌}
    {K : (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    {M : (isKFlatQuasicoherent Y.obj.left).FullSubcategory} (hK : IsRepresentedBy q x K)
    (hM : IsRepresentedBy q y M) :
    IsRepresentedBy q (G.app _ (x, y)) (boxTensor p₁ p₂ K M) := by
  obtain ⟨-, F₁, F₂, T, h₁, h₂, hT, e⟩ := hG
  obtain ⟨a, ha⟩ := e.exists_edge (x, y)
  exact isRepresentedBy_of_edge ha (isRepresentedBy_tensor hT (isRepresentedBy_pullback h₁ hK)
    (isRepresentedBy_pullback h₂ hM))

/-- On `X` itself the tensor product `x ⊗ y` is an external one only if `X` is its own square over
the base. -/
theorem mono_of_isExternalTensor {G} (hG : IsExternalTensor q (𝟙 X) (𝟙 X) G) : Mono X.obj.hom :=
  ⟨fun a b h => (hG.1.lift_fst a b h).symm.trans (hG.1.lift_snd a b h)⟩

/-- The same holds for integral functors with the identity of `X` as both projections. -/
theorem mono_of_isIntegralFunctor {c Φ} (hΦ : IsIntegralFunctor q (𝟙 X) (𝟙 X) c Φ) :
    Mono X.obj.hom :=
  ⟨fun a b h => (hΦ.1.lift_fst a b h).symm.trans (hΦ.1.lift_snd a b h)⟩

end External

section Linear

/-- **The infinity-category that underlies `D(X)`, as tensored over `D(B)`, is `D(X)`**: exactly one
functor between them respects the family, and it is an equivalence. -/
theorem existsUnique_underlying {B : (quasicompactSeparated S).FullSubcategory} {a : X ⟶ B}
    {F : monoidalQCoh (qcohFamily S) B ⟶ monoidalQCoh (qcohFamily S) X}
    (hF : IsMonoidalPullback (qcohFamily S) a F) :
    ∃! U : (tensoredUnderlying (monoidalQCoh.proj (qcohFamily S) B)
        (leftModuleOfFunctor.toAlgebra (monoidalQCoh.proj (qcohFamily S) X) F) : SSet.{u + 1}) ⟶
          derivedQCoh q X,
      InfinityCat.IsEquivalence U ∧ U ≫ (familyValue (qcohFamily S) X).ι = (Subcomplex.ι _) ≫
        leftModuleOfFunctor.source (monoidalQCoh.proj (qcohFamily S) X) F ≫
          monoidalQCoh.incl (qcohFamily S) X := by
  obtain ⟨j, hj⟩ := exists_deltaUnderlyingIso (qcohFamily S) X
  have hU := fibreSource_comp_ι hF.1 hj
  exact ⟨_, ⟨(isDerivedQCohFamily S).isEquivalence_underlying hF.1 hU, hU⟩,
    fun V hV => (cancel_mono (familyValue (qcohFamily S) X).ι).1 (hV.2.trans hU.symm)⟩

/-- Derived pullback along a morphism of schemes over `B` is linear over `B`. -/
theorem isBaseLinear_of_isDerivedPullback {B : (quasicompactSeparated S).FullSubcategory}
    (a : X ⟶ B) {f : Y ⟶ X} {F} (hF : IsDerivedPullback q f F) : IsBaseLinear q a (f ≫ a) F :=
  isBaseLinear_iff.2 (IsFamilyPullback.isBaseLinear (isCoCartesianFibration S) a hF)

/-- A functor linear over `D(Z)`, followed by tensoring with an object, is linear over `D(Z)`. -/
theorem isBaseLinear_comp_tensor {a : X ⟶ Z} {b : Y ⟶ Z} {Φ} (hΦ : IsBaseLinear q a b Φ) {c T}
    (hT : IsTensorWith q c T) : IsBaseLinear q a b (Φ ≫ T) :=
  isBaseLinear_iff.2 ((isBaseLinear_iff.1 hΦ).comp_tensoring (isCoCartesianFibration S)
    (isCoCartesianFibration_monoidalQCoh (isCoCartesianFibration S) Z)
    ((isDerivedQCohFamily S).isDeltaMonoidal Y) (isTensorWith_iff.1 hT))

/-- **Tensoring with an object of `D(X)` is linear over `D(Z)`.** -/
theorem isBaseLinear_of_isTensorWith (a : X ⟶ Z) {c T} (hT : IsTensorWith q c T) :
    IsBaseLinear q a a T := by
  have h := isBaseLinear_of_isDerivedPullback (q := q) a
    (isFamilyPullback_id (isCoCartesianFibration S) X)
  rw [Category.id_comp] at h
  exact isBaseLinear_comp_tensor h hT

/-- **A functor linear over `D(B)` commutes with tensoring by inverse images from `B`.** -/
theorem areNaturallyEquivalent_of_isBaseLinear {B : (quasicompactSeparated S).FullSubcategory}
    {a : X ⟶ B} {b : Y ⟶ B} {Φ}
    (hΦ : IsBaseLinear q a b Φ) {A A' T T'} (hA : IsDerivedPullback q a A)
    (hA' : IsDerivedPullback q b A') (hT : IsDerivedTensor q X T) (hT' : IsDerivedTensor q Y T') :
    InfinityCat.AreNaturallyEquivalent ((A ⊗ₘ 𝟙 _) ≫ T ≫ Φ) ((A' ⊗ₘ Φ) ≫ T') :=
  hΦ.areNaturallyEquivalent_tensor hA hA' hT hT'

/-- A linear functor lifts to the modules over an algebra. -/
theorem exists_functor_leftModulesOver {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}
    {r' : N ⟶ A} {G : M ⟶ N} (hG : IsLinearFunctor p r r' G) (c : (algebraObjects p) _⦋0⦌) :
    ∃ Ψ : leftModulesOver p r c ⟶ leftModulesOver p r' c,
      Ψ ≫ leftModulesForget p r' c = leftModulesForget p r c ≫ hG.underlying := by
  let g : (InfinityCat.linearFunctors p r r' : SSet.{u}) _⦋0⦌ :=
    ⟨homVertexEquiv M N G, (vertex_mem_fibre_iff _ _ _).2 (congrArg (homVertexEquiv M A) hG.1),
      (vertex_mem_fullSubcomplex_iff _).2
        ((Equiv.symm_apply_apply (homVertexEquiv M N) G).symm ▸ hG)⟩
  let f := (ihom (leftModulesOver p r c)).map (leftModulesForget p r' c)
  obtain ⟨Ψ, hΨ⟩ := (homVertexEquiv _ _).surjective
    ((FurtherNotions.functorsOfModules p r r' c).app _ g)
  exact ⟨Ψ, (homVertexEquiv _ _).injective ((congrArg (f.app _) hΨ).trans
    (congrArg (fun f => f.app _ g) (FurtherNotions.functorsOfModules_forget p r r' c)))⟩

/-- The modules in `D(X)` over an algebra `c` in `D(B)`, which acts through the inverse image. -/
abbrev modulesOver {B : (quasicompactSeparated S).FullSubcategory}
    (F : monoidalQCoh (qcohFamily S) B ⟶ monoidalQCoh (qcohFamily S) X)
    (c : (algebraObjects (monoidalQCoh.proj (qcohFamily S) B)) _⦋0⦌) : SSet.{u + 1} :=
  leftModulesOver (monoidalQCoh.proj (qcohFamily S) B)
    (leftModuleOfFunctor.toAlgebra (monoidalQCoh.proj (qcohFamily S) X) F) c

/-- The functor `U` takes a module to its underlying object in `D(X)`. -/
abbrev IsForgetful {B : (quasicompactSeparated S).FullSubcategory}
    {F : monoidalQCoh (qcohFamily S) B ⟶ monoidalQCoh (qcohFamily S) X} {c}
    (U : modulesOver F c ⟶ derivedQCoh q X) : Prop :=
  U ≫ (familyValue (qcohFamily S) X).ι = leftModulesForget _ _ c ≫ Subcomplex.ι _ ≫
    leftModuleOfFunctor.source (monoidalQCoh.proj (qcohFamily S) X) F ≫
      monoidalQCoh.incl (qcohFamily S) X

/-- **A functor linear over `D(B)` carries modules to modules**: it lifts to a functor from the
modules in `D(X)` over an algebra in `D(B)` to those in `D(Y)` over the same algebra. -/
theorem exists_functor_modulesOver {B : (quasicompactSeparated S).FullSubcategory} {a : X ⟶ B}
    {b : Y ⟶ B} {Φ} (hΦ : IsBaseLinear q a b Φ) :
    ∃ F F', IsMonoidalPullback (qcohFamily S) a F ∧ IsMonoidalPullback (qcohFamily S) b F' ∧
      ∀ c, ∃ (U : modulesOver F c ⟶ derivedQCoh q X) (V : modulesOver F' c ⟶ derivedQCoh q Y)
        (Ψ : modulesOver F c ⟶ modulesOver F' c), IsForgetful U ∧ IsForgetful V ∧
          InfinityCat.AreNaturallyEquivalent (Ψ ≫ V) (U ≫ Φ) := by
  obtain ⟨F, F', hF, hF', G, hG, U, V, -, -, hU, hV, h⟩ := hΦ
  refine ⟨F, F', hF, hF', fun c => ?_⟩
  obtain ⟨Ψ, hΨ⟩ := exists_functor_leftModulesOver hG c
  refine ⟨leftModulesForget _ _ c ≫ U, leftModulesForget _ _ c ≫ V, Ψ, ?_, ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans (congrArg _ hU)
  · exact (Category.assoc _ _ _).trans (congrArg _ hV)
  · rw [reassoc_of% hΨ, Category.assoc]
    exact h.comp_left _

end Linear

section SeparatedFamily

open Modules

/-- The value of a functor of two variables with the second one held constant. -/
theorem lift_const_comp_app {A C D : SSet.{u + 1}} (T : A ⊗ C ⟶ D) (d : C _⦋0⦌) (a : A _⦋0⦌) :
    (lift (𝟙 A) (SSet.const d) ≫ T).app _ a = T.app _ (a, d) :=
  congrArg (T.app _) (Prod.ext rfl (const_app_zero d a))

/-- The value of a functor of two variables with the first one held constant. -/
theorem const_lift_comp_app {A C D : SSet.{u + 1}} (T : A ⊗ C ⟶ D) (a : A _⦋0⦌) (d : C _⦋0⦌) :
    (lift (SSet.const a) (𝟙 C) ≫ T).app _ d = T.app _ (a, d) :=
  congrArg (T.app _) (Prod.ext (const_app_zero a d) rfl)

/-- There are derived functors that compose and satisfy flat base change and the projection formula;
the structure sheaf is the unit of the tensor product. -/
theorem exists_kernelFunctors :
    ∃ T : KernelFunctors
        (fun (X Y : (quasicompactSeparated S).FullSubcategory) (f : X ⟶ Y) => Flat f.hom.left)
        (fun X => (derivedQCoh q X : SSet.{u + 1})),
      (∀ {X Y : (quasicompactSeparated S).FullSubcategory} (f : X ⟶ Y),
        IsDerivedPullback q f (T.pull f) ∧ IsDerivedPushforward q f (T.push f)) ∧
      ∀ X, IsDerivedTensor q X (T.tensor X) ∧
        IsSheafInDegree q L (SheafOfModules.unit X.obj.left.ringCatSheaf) 0 (T.unit X) := by
  obtain ⟨T, hT, hT'⟩ := (isDerivedQCohFamily S).exists_kernelFunctors
  exact ⟨T, hT, fun X => ⟨isDerivedTensor_iff.2 (hT' X).1,
    (isDerivedQCohFamily S).isSheafInDegree_of_isTransportUnit (hT' X).2⟩⟩

/-- **The tensor product is the inverse image of the external one along the diagonal.** -/
theorem externalTensor_comp_diagonal {p₁ p₂ : Z ⟶ X} {δ : X ⟶ Z} (h₁ : δ ≫ p₁ = 𝟙 X)
    (h₂ : δ ≫ p₂ = 𝟙 X) {G D T} (hG : IsExternalTensor q p₁ p₂ G) (hD : IsDerivedPullback q δ D)
    (hT : IsDerivedTensor q X T) : InfinityCat.AreNaturallyEquivalent (G ≫ D) T := by
  obtain ⟨K, hf, hK⟩ := exists_kernelFunctors (L := qcohLocalization S) (q := qcohFamily S)
  obtain ⟨-, F₁, F₂, U, hF₁, hF₂, hU, e⟩ := hG
  have u {V W} {f : V ⟶ W} {A B} (hA : IsDerivedPullback q f A) (hB : IsDerivedPullback q f B) :
      InfinityCat.AreNaturallyEquivalent A B :=
    ((exists_isDerivedPullback f).choose_spec.2 A hA).symm.trans
      ((exists_isDerivedPullback f).choose_spec.2 B hB)
  have t {V} {A B} (hA : IsDerivedTensor q V A) (hB : IsDerivedTensor q V B) :
      InfinityCat.AreNaturallyEquivalent A B :=
    ((exists_isDerivedTensor V).choose_spec.2 A hA).symm.trans
      ((exists_isDerivedTensor V).choose_spec.2 B hB)
  have e₁ := (((u hF₁ (hf p₁).1).comp_right (K.pull δ)).trans (K.pullComp δ p₁)).trans
    (h₁ ▸ K.pullId X)
  have e₂ := (((u hF₂ (hf p₂).1).comp_right (K.pull δ)).trans (K.pullComp δ p₂)).trans
    (h₂ ▸ K.pullId X)
  have e₃ := (e.comp_right D).trans (((t hU (hK Z).1).comp_left (F₁ ⊗ₘ F₂)).comp_right D)
  have e₄ := ((u hD (hf δ).1).comp_left ((F₁ ⊗ₘ F₂) ≫ K.tensor Z))
  have e₅ := (K.pullTensor δ).comp_left (F₁ ⊗ₘ F₂)
  rw [Category.assoc] at e₄
  have e₆ := (e₁.tensorHom e₂).comp_right (K.tensor X)
  rw [← tensorHom_comp_tensorHom, Category.assoc, id_tensorHom_id, Category.id_comp] at e₆
  exact e₃.trans (e₄.trans (e₅.trans (e₆.trans (t (hK X).1 hT))))

/-- Derived pushforward exists and is unique up to natural equivalence. -/
theorem exists_isDerivedPushforward (f : Z ⟶ Y) : ∃ R, IsDerivedPushforward q f R ∧
      ∀ R', IsDerivedPushforward q f R' → InfinityCat.AreNaturallyEquivalent R R' := by
  obtain ⟨T, hT, -⟩ := exists_kernelFunctors (L := qcohLocalization S) (q := qcohFamily S)
  refine ⟨_, (hT f).2, fun R' ⟨F', hY', hZ', hF', ⟨adj'⟩⟩ => ?_⟩
  obtain ⟨F, hY, hZ, hF, ⟨adj⟩⟩ := (hT f).2
  obtain ⟨F₀, -, u⟩ := exists_isDerivedPullback (q := q) f
  exact adj.areNaturallyEquivalent_right adj' ((u F hF).symm.trans (u F' hF'))

/-- Along an affine morphism derived pushforward takes a quasi-coherent sheaf in a degree to its
direct image in the same degree. -/
theorem derivedPushforward_affine {f : Z ⟶ Y} [IsAffineHom f.hom.left] {R}
    (hR : IsDerivedPushforward q f R) {M : Z.obj.left.Modules} (hM : M.IsQuasicoherent) {m : ℤ} {c}
    (hc : IsSheafInDegree q L M m c) :
    IsSheafInDegree q L ((Modules.pushforward f.hom.left).obj M) m (R.app _ c) :=
  (isDerivedPushforward_iff.1 hR).isSheafInDegree_of_isAffineHom (isDerivedQCohFamily S)
    (M := ⟨M, hM⟩) hc

/-- A functor constant at the structure sheaf of a non-empty scheme is no derived pushforward. -/
theorem not_isDerivedPushforward_const [Nonempty Y.obj.left] {f : Z ⟶ Y} [IsAffineHom f.hom.left]
    {n : ℤ} {c} (hc : IsSheafInDegree q L (SheafOfModules.unit Y.obj.left.ringCatSheaf) n c) :
    ¬ IsDerivedPushforward q f (SSet.const c) := fun hR => by
  obtain ⟨d, hd⟩ := exists_isSheafInDegree_unit (L := L) (q := q) Z (n + 1)
  exact not_isSheafInDegree_of_ne (by simp) hc _ (const_app_zero c d ▸
    derivedPushforward_affine hR Modules.isQuasicoherent_functionsModule hd)

/-- The shift `[n]` exists and is unique up to natural equivalence. -/
theorem exists_isShiftFunctor (n : ℤ) :
    ∃ F, IsShiftFunctor q L (X := X) n F ∧
      ∀ G, IsShiftFunctor q L n G → InfinityCat.AreNaturallyEquivalent F G := by
  obtain ⟨T, hT, uT⟩ := exists_isDerivedTensor (q := q) X
  obtain ⟨c, hc⟩ := exists_isSheafInDegree_unit (L := L) (q := q) X (-n)
  refine ⟨_, ⟨c, hc, T, hT, areNaturallyEquivalent_refl _⟩, fun G ⟨d, hd, T', hT', e⟩ => ?_⟩
  obtain ⟨a, ha⟩ := exists_edge_of_isSheafInDegree hc hd
  exact (((uT T' hT').comp_left _).trans (((areNaturallyEquivalent_refl _).prod_lift
    (areNaturallyEquivalent_const_of_edge a ha)).comp_right T')).trans e.symm

/-- The shift by `0` is the identity. -/
theorem isShiftFunctor_zero : IsShiftFunctor q L 0 (𝟙 (derivedQCoh q X : SSet.{u + 1})) := by
  obtain ⟨T, -, hT⟩ := exists_kernelFunctors (L := L) (q := q)
  exact ⟨_, neg_zero (G := ℤ) ▸ (hT X).2, _, (hT X).1, (T.rightUnit X).symm⟩

/-- Shifts add. -/
theorem isShiftFunctor_comp {m n : ℤ} {F G} (hF : IsShiftFunctor q L (X := X) m F)
    (hG : IsShiftFunctor q L n G) : IsShiftFunctor q L (m + n) (F ≫ G) := by
  obtain ⟨c, hc, T₁, h₁, e₁⟩ := hF
  obtain ⟨d, hd, T₂, h₂, e₂⟩ := hG
  obtain ⟨T, -, hT⟩ := exists_kernelFunctors (L := L) (q := q)
  obtain ⟨T₀, -, u⟩ := exists_isDerivedTensor (q := q) X
  have t₁ := e₁.trans (((u _ h₁).symm.trans (u _ (hT X).1)).comp_left _)
  have t₂ := e₂.trans (((u _ h₂).symm.trans (u _ (hT X).1)).comp_left _)
  exact ⟨_, neg_add m n ▸ isSheafInDegree_tensor_unit (hT X).1 hc hd, _, (hT X).1,
    ((t₁.comp_right G).trans (t₂.comp_left _)).trans (T.areNaturallyEquivalent_tensor_tensor c d)⟩

/-- The shift `[n]` takes the structure sheaf in degree `m` to itself in degree `m - n`. -/
theorem shift_unit {n m : ℤ} {F} (hF : IsShiftFunctor q L (X := X) n F) {c}
    (hc : IsSheafInDegree q L (SheafOfModules.unit X.obj.left.ringCatSheaf) m c) :
    IsSheafInDegree q L (SheafOfModules.unit X.obj.left.ringCatSheaf) (m - n) (F.app _ c) := by
  obtain ⟨d, hd, T, hT, e⟩ := hF
  obtain ⟨a, ha⟩ := e.exists_edge c
  rw [sub_eq_add_neg]
  refine isSheafInDegree_of_edge ha ?_
  rw [lift_const_comp_app]
  exact isSheafInDegree_tensor_unit hT hc hd

/-- **The shift `[n]` takes the object of a K-flat complex `K` to that of the shifted complex
`K[n]`.** -/
theorem isRepresentedBy_shift {n : ℤ} {F} (hF : IsShiftFunctor q L (X := X) n F) {x}
    {K : (isKFlatQuasicoherent X.obj.left).FullSubcategory} (hK : IsRepresentedBy q x K) :
    ∃ K' : (isKFlatQuasicoherent X.obj.left).FullSubcategory,
      Nonempty (K'.obj ≅ K.obj⟦n⟧) ∧ IsRepresentedBy q (F.app _ x) K' := by
  obtain ⟨c, hc, T, hT, e⟩ := hF
  let O : (isKFlatQuasicoherent X.obj.left).FullSubcategory :=
    ⟨_, isKFlatQuasicoherent_single_unit_degree X.obj.left (-n)⟩
  obtain ⟨d, hd⟩ := exists_isRepresentedBy_of_complex (q := q) O
  obtain ⟨a, ha⟩ := exists_edge_of_isSheafInDegree hc ⟨_, hd, fun m hm =>
    (exactAt_iff_isZero_homology _ m).1 (exactAt_single_obj _ _ _ m hm),
    ⟨singleObjHomologySelfIso _ _ _⟩⟩
  obtain ⟨b, hb⟩ := e.exists_edge x
  refine ⟨(kFlatTensor X.obj.left).obj (K, O),
    Modules.nonempty_tensorComplex_single_unit_iso K.obj n, isRepresentedBy_of_edge hb ?_⟩
  rw [lift_const_comp_app]
  exact isRepresentedBy_tensor hT hK (isRepresentedBy_of_edge ha hd)

/-- The identity of a non-empty scheme is the shift by `0` only. -/
theorem not_isShiftFunctor_id [Nonempty X.obj.left] {n : ℤ} (hn : n ≠ 0) :
    ¬ IsShiftFunctor q L n (𝟙 (derivedQCoh q X : SSet.{u + 1})) := fun h => by
  obtain ⟨c, hc⟩ := exists_isSheafInDegree_unit (L := L) (q := q) X 0
  exact not_isSheafInDegree_of_ne (by simpa using hn) hc _ (shift_unit h hc)

/-- The integral functor of a kernel exists and is unique up to natural equivalence. -/
theorem exists_isIntegralFunctor
    {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y} (hZ : IsPullback p₁.hom.left p₂.hom.left X.obj.hom Y.obj.hom)
    (c : (derivedQCoh q Z : SSet.{u + 1}) _⦋0⦌) : ∃ Φ, IsIntegralFunctor q p₁ p₂ c Φ ∧
      ∀ Ψ, IsIntegralFunctor q p₁ p₂ c Ψ → InfinityCat.AreNaturallyEquivalent Φ Ψ := by
  obtain ⟨F, hF, uF⟩ := exists_isDerivedPullback (q := q) p₁
  obtain ⟨T, hT, uT⟩ := exists_isDerivedTensor (q := q) Z
  obtain ⟨R, hR, uR⟩ := exists_isDerivedPushforward (q := q) p₂
  refine ⟨_, ⟨hZ, F, _, R, hF, ⟨T, hT, areNaturallyEquivalent_refl _⟩, hR,
    areNaturallyEquivalent_refl _⟩, fun Ψ ⟨_, F', t, R', hF', ⟨T', hT', et⟩, hR', e⟩ => ?_⟩
  have t' := ((uT T' hT').comp_left _).trans et.symm
  exact (((uF F' hF').comp_right _).trans ((t'.comp_right R).comp_left F')).trans
    ((((uR R' hR').comp_left t).comp_left F').trans e.symm)

/-- If the second projection is affine, the integral functor with kernel a quasi-coherent sheaf
takes the structure sheaf to the direct image of the kernel. -/
theorem isSheafInDegree_integralFunctor {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y} [IsAffineHom p₂.hom.left] {c Φ}
    (hΦ : IsIntegralFunctor q p₁ p₂ c Φ) {M : Z.obj.left.Modules} (hM : M.IsQuasicoherent) {n : ℤ}
    (hc : IsSheafInDegree q L M n c) {x}
    (hx : IsSheafInDegree q L (SheafOfModules.unit X.obj.left.ringCatSheaf) 0 x) :
    IsSheafInDegree q L ((Modules.pushforward p₂.hom.left).obj M) n (Φ.app _ x) := by
  obtain ⟨T, -, hT⟩ := exists_kernelFunctors (L := L) (q := q)
  obtain ⟨T₀, -, u⟩ := exists_isDerivedTensor (q := q) Z
  obtain ⟨-, F, t, R, hF, ⟨T', hT', et⟩, hR, e⟩ := hΦ
  obtain ⟨a, ha⟩ := exists_edge_of_isSheafInDegree (isSheafInDegree_pullback_unit hF hx) (hT Z).2
  obtain ⟨b, hb⟩ := e.exists_edge x
  refine isSheafInDegree_of_edge hb (derivedPushforward_affine hR hM ?_)
  obtain ⟨b', hb'⟩ := (et.trans (((u _ hT').symm.trans (u _ (hT Z).1)).comp_left _)).exists_edge
    (F.app _ x)
  refine isSheafInDegree_of_edge hb' (isSheafInDegree_of_edge (ha.map _) ?_)
  obtain ⟨v, hv⟩ := (T.leftUnit Z).exists_edge c
  rw [lift_const_comp_app, ← const_lift_comp_app]
  exact isSheafInDegree_of_edge hv hc

/-- **An integral functor whose kernel is a line bundle preserves bounded coherent cohomology** if
the first projection is flat and the second one proper. -/
theorem hasBoundedCoherentCohomology_integralFunctor {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y}
    [Flat p₁.hom.left] [IsProper p₂.hom.left] [IsLocallyNoetherian Z.obj.left]
    [IsLocallyNoetherian Y.obj.left] {M : Z.obj.left.Modules} (hM : M.IsInvertible) {c Φ}
    (hc : IsSheafInDegree q L M 0 c) (hΦ : IsIntegralFunctor q p₁ p₂ c Φ) {x}
    (hx : HasBoundedCoherentCohomology q L x) : HasBoundedCoherentCohomology q L (Φ.app _ x) := by
  obtain ⟨_, _⟩ := quasiCompact_isSeparated_hom_left p₁
  exact ((isIntegralFunctor_iff hΦ.1).1 hΦ).hasBoundedCoherentCohomology
    (isDerivedQCohFamily S) hM hc hx

/-- If the second projection is affine and the kernel is a quasi-coherent sheaf in degree `n`, the
functor constant at the structure sheaf in another degree is not the integral functor. -/
theorem not_isIntegralFunctor_const {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y} [IsAffineHom p₂.hom.left]
    [Nonempty Y.obj.left] {M : Z.obj.left.Modules} (hM : M.IsQuasicoherent) {m n : ℤ} (hmn : n ≠ m)
    {c d} (hc : IsSheafInDegree q L M n c)
    (hd : IsSheafInDegree q L (SheafOfModules.unit Y.obj.left.ringCatSheaf) m d) :
    ¬ IsIntegralFunctor q p₁ p₂ c (SSet.const d) := fun hΦ => by
  obtain ⟨x, hx⟩ := exists_isSheafInDegree_unit (L := L) (q := q) X 0
  exact not_isSheafInDegree_of_ne hmn hd _ (const_app_zero d x ▸
    isSheafInDegree_integralFunctor hΦ hM hc hx)

/-- **The structure sheaf of the graph of `f` is the kernel of derived pushforward along `f`**; that
of the diagonal is the kernel of the identity. -/
theorem isIntegralFunctor_graph {f : X ⟶ Y} {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y}
    (hZ : IsPullback p₁.hom.left p₂.hom.left X.obj.hom Y.obj.hom) {γ : X ⟶ Z} (h₁ : γ ≫ p₁ = 𝟙 X)
    (h₂ : γ ≫ p₂ = f) {R} (hR : IsDerivedPushforward q f R) {c} (hc : IsSheafInDegree q L
      ((Modules.pushforward γ.hom.left).obj (SheafOfModules.unit X.obj.left.ringCatSheaf)) 0 c) :
    IsIntegralFunctor q p₁ p₂ c R := by
  subst h₂
  have hγ : γ.hom.left ≫ p₁.hom.left = 𝟙 _ := congrArg (fun g : X ⟶ X => g.hom.left) h₁
  obtain ⟨_, _⟩ := quasiCompact_isSeparated_hom_left p₁
  have : IsClosedImmersion (γ.hom.left ≫ p₁.hom.left) := hγ ▸ inferInstance
  have := IsClosedImmersion.of_comp γ.hom.left p₁.hom.left
  obtain ⟨T, hf, hT⟩ := exists_kernelFunctors (L := L) (q := q)
  obtain ⟨a, ha⟩ := exists_edge_of_isSheafInDegree hc (derivedPushforward_affine (hf γ).2
    Modules.isQuasicoherent_functionsModule (hT X).2)
  have e := (((areNaturallyEquivalent_refl (𝟙 _)).prod_lift
    (areNaturallyEquivalent_const_of_edge a ha)).comp_right (T.tensor Z)).trans
      (T.areNaturallyEquivalent_tensor_push_unit γ)
  refine ⟨hZ, _, _, _, (hf p₁).1, ⟨_, (hT Z).1, areNaturallyEquivalent_refl _⟩, (hf p₂).2, ?_⟩
  have e₁ := (T.pullComp γ p₁).trans (h₁ ▸ T.pullId X)
  have e₂ := ((e.comp_right (T.push p₂)).comp_left (T.pull p₁)).trans
    ((e₁.comp_right _).trans ((T.pushComp γ p₂).comp_left (𝟙 _)))
  obtain ⟨R', -, uR⟩ := exists_isDerivedPushforward (q := q) (γ ≫ p₂)
  exact ((uR R hR).symm.trans (uR _ (hf _).2)).trans e₂.symm

/-- **Correspondences give integral functors**: for `γ : W ⟶ Z` and an object `c` of `D(W)` the
functor `x ↦ R(p₂γ)_* (L(p₁γ)^* x ⊗ c)` has the kernel `Rγ_* c`. -/
theorem isIntegralFunctor_correspondence {W : (quasicompactSeparated S).FullSubcategory}
    {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y}
    (hZ : IsPullback p₁.hom.left p₂.hom.left X.obj.hom Y.obj.hom) {γ : W ⟶ Z} {c F T R G}
    (hF : IsDerivedPullback q (γ ≫ p₁) F) (hT : IsTensorWith q c T)
    (hR : IsDerivedPushforward q (γ ≫ p₂) R) (hG : IsDerivedPushforward q γ G) :
    IsIntegralFunctor q p₁ p₂ (G.app _ c) (F ≫ T ≫ R) := by
  obtain ⟨K, hf, hK⟩ := exists_kernelFunctors (L := qcohLocalization S) (q := qcohFamily S)
  obtain ⟨T', hT', e⟩ := hT
  obtain ⟨F₀, -, uF⟩ := exists_isDerivedPullback (q := q) (γ ≫ p₁)
  obtain ⟨T₀, -, uT⟩ := exists_isDerivedTensor (q := q) W
  obtain ⟨R₀, -, uR⟩ := exists_isDerivedPushforward (q := q) (γ ≫ p₂)
  obtain ⟨G₀, -, uG⟩ := exists_isDerivedPushforward (q := q) γ
  obtain ⟨a, ha⟩ := ((uG _ hG).symm.trans (uG _ (hf γ).2)).exists_edge c
  have e₁ := ((uF _ hF).symm.trans (uF _ (hf _).1)).trans (K.pullComp γ p₁).symm
  have e₂ := e.trans (((uT _ hT').symm.trans (uT _ (hK W).1)).comp_left _)
  have e₃ := ((uR _ hR).symm.trans (uR _ (hf _).2)).trans (K.pushComp γ p₂).symm
  have e₄ := (K.projection γ).comp_left (lift (𝟙 (derivedQCoh q Z : SSet.{u + 1})) (SSet.const c))
  rw [lift_whiskerLeft_assoc, const_comp, lift_whiskerRight_assoc, Category.id_comp] at e₄
  have e₅ := ((areNaturallyEquivalent_refl (𝟙 (derivedQCoh q Z : SSet.{u + 1}))).prod_lift
    (areNaturallyEquivalent_const_of_edge a ha)).comp_right (K.tensor Z)
  have e₆ := ((e₁.comp_right (T ≫ R)).trans ((e₂.comp_right R).comp_left _)).trans
    ((e₃.comp_left _).comp_left _)
  refine ⟨hZ, _, _, _, (hf p₁).1, ⟨_, (hK Z).1, areNaturallyEquivalent_refl _⟩, (hf p₂).2,
    e₆.trans (InfinityCat.AreNaturallyEquivalent.trans ?_
      (((e₄.trans e₅.symm).comp_right (K.push p₂)).comp_left (K.pull p₁)))⟩
  simp only [Category.assoc, comp_lift_assoc, Category.comp_id, SSet.comp_const]
  exact areNaturallyEquivalent_refl _

/-- The identity of `D(X)` is linear for two morphisms to `Z` only if derived pullback along them is
the same. -/
theorem areNaturallyEquivalent_of_isBaseLinear_id {a b : X ⟶ Z}
    (h : IsBaseLinear q a b (𝟙 (derivedQCoh q X : SSet.{u + 1}))) {A A'}
    (hA : IsDerivedPullback q a A) (hA' : IsDerivedPullback q b A') :
    InfinityCat.AreNaturallyEquivalent A A' := by
  obtain ⟨T, -, hT⟩ := exists_kernelFunctors (L := qcohLocalization S) (q := qcohFamily S)
  let r := lift (𝟙 (derivedQCoh q X : SSet.{u + 1})) (SSet.const (T.unit X))
  have hr : InfinityCat.AreNaturallyEquivalent (r ≫ T.tensor X) (𝟙 _) := by
    refine ((T.comm X).comp_left _).trans ?_
    rw [← Category.assoc, lift_braiding_hom]
    exact T.leftUnit X
  have key (F : (derivedQCoh q Z : SSet.{u + 1}) ⟶ derivedQCoh q X) :
      lift (𝟙 _) (SSet.const (T.unit X)) ≫ (F ⊗ₘ 𝟙 _) = F ≫ r := by
    simp [r]
  have e := (areNaturallyEquivalent_of_isBaseLinear h hA hA' (hT X).1 (hT X).1).comp_left
    (lift (𝟙 _) (SSet.const (T.unit X)))
  rw [Category.comp_id, ← Category.assoc, ← Category.assoc, key, key, Category.assoc,
    Category.assoc] at e
  exact (hr.comp_left A).symm.trans (e.trans (hr.comp_left A'))

/-- **Linearity depends on the morphisms to the base**: for open immersions with disjoint images the
identity is not linear. -/
theorem not_isBaseLinear_id [Nonempty X.obj.left] {a b : X ⟶ Z} [IsOpenImmersion a.hom.left]
    [IsOpenImmersion b.hom.left] (hab : Disjoint (Set.range a.hom.left) (Set.range b.hom.left)) :
    ¬ IsBaseLinear q a b (𝟙 (derivedQCoh q X : SSet.{u + 1})) := fun h => by
  obtain ⟨_, _⟩ := quasiCompact_isSeparated_hom_left a
  obtain ⟨_, _⟩ := quasiCompact_isSeparated_hom_left b
  obtain ⟨A, hA, -⟩ := exists_isDerivedPullback (q := qcohFamily S) a
  obtain ⟨A', hA', -⟩ := exists_isDerivedPullback (q := qcohFamily S) b
  let O : X.obj.left.Modules := SheafOfModules.unit X.obj.left.ringCatSheaf
  let M := (Modules.pushforward a.hom.left).obj O
  obtain ⟨c, hc⟩ := exists_isSheafInDegree (L := qcohLocalization S) (q := qcohFamily S) (M := M)
    (isQuasicoherent_pushforward_obj _) 0
  obtain ⟨e, he⟩ := (areNaturallyEquivalent_of_isBaseLinear_id (q := qcohFamily S) h hA
    hA').exists_edge c
  obtain ⟨i⟩ := nonempty_iso_of_isSheafInDegree (isSheafInDegree_pullback hA hc)
    (isSheafInDegree_of_edge he (isSheafInDegree_pullback hA' hc))
  let j : O ≅ M.restrict b.hom.left :=
    (Modules.restrictFunctorAdjCounitIso a.hom.left).symm.app O ≪≫
      (Modules.restrictFunctorIsoPullback a.hom.left).app M ≪≫ i ≪≫
        (Modules.restrictFunctorIsoPullback b.hom.left).symm.app M
  have : Subsingleton Γ(M.restrict b.hom.left, ⊤) := by
    change Subsingleton Γ(X.obj.left, a.hom.left ⁻¹ᵁ b.hom.left ''ᵁ ⊤)
    have h0 : a.hom.left ⁻¹ᵁ b.hom.left ''ᵁ ⊤ = ⊥ := by
      rw [Scheme.Hom.image_top_eq_opensRange]
      exact TopologicalSpace.Opens.ext (show a.hom.left ⁻¹' Set.range b.hom.left = ∅ from
        Set.preimage_eq_empty hab.symm)
    rw [h0]
    infer_instance
  have : Nonempty (⊤ : X.obj.left.Opens) := ⟨⟨Classical.arbitrary _, trivial⟩⟩
  have key (s : Γ(O, ⊤)) : s = Modules.Hom.app j.inv ⊤ (Modules.Hom.app j.hom ⊤ s) :=
    (congrArg (fun φ : O ⟶ O => Modules.Hom.app φ ⊤ s) j.hom_inv_id).symm
  exact one_ne_zero (α := Γ(X.obj.left, ⊤)) ((key _).trans ((congrArg _
    (Subsingleton.elim _ _)).trans (key _).symm))

/-- **The shift is linear over every base, and it is no derived pullback.** -/
theorem isBaseLinear_shift [Nonempty X.obj.left] (a : X ⟶ Z) {n : ℤ} (hn : n ≠ 0) {F}
    (hF : IsShiftFunctor q L n F) : IsBaseLinear q a a F ∧ ∀ f, ¬ IsDerivedPullback q f F := by
  refine ⟨?_, fun f hf => ?_⟩
  · obtain ⟨c, -, hc⟩ := hF
    exact isBaseLinear_of_isTensorWith a hc
  · obtain ⟨c, hc⟩ := exists_isSheafInDegree_unit (L := L) (q := q) X 0
    exact not_isSheafInDegree_of_ne (by simpa using hn) (isSheafInDegree_pullback_unit hf hc) _
      (shift_unit hF hc)

/-- A functor constant at the structure sheaf of a non-empty scheme is not linear. -/
theorem not_isBaseLinear_const [Nonempty Y.obj.left] {a : X ⟶ Z} {b : Y ⟶ Z} {n : ℤ} {d}
    (hd : IsSheafInDegree q L (SheafOfModules.unit Y.obj.left.ringCatSheaf) n d) :
    ¬ IsBaseLinear q a b (SSet.const d) := fun hΦ => by
  obtain ⟨A, hA, -⟩ := exists_isDerivedPullback (q := q) a
  obtain ⟨A', hA', -⟩ := exists_isDerivedPullback (q := q) b
  obtain ⟨T, hT, -⟩ := exists_isDerivedTensor (q := q) X
  obtain ⟨T', hT', -⟩ := exists_isDerivedTensor (q := q) Y
  obtain ⟨x, -⟩ := exists_isSheafInDegree_unit (L := L) (q := q) X 0
  obtain ⟨z, hz⟩ := exists_isSheafInDegree_unit (L := L) (q := q) Z 1
  obtain ⟨e, he⟩ := (areNaturallyEquivalent_of_isBaseLinear hΦ hA hA' hT hT').exists_edge (z, x)
  have key := isSheafInDegree_of_edge he (isSheafInDegree_tensor_unit hT'
    (isSheafInDegree_pullback_unit hA' hz) (const_app_zero d x ▸ hd))
  rw [SSet.comp_const, SSet.comp_const] at key
  exact not_isSheafInDegree_of_ne (by simp) hd _ ((const_app_zero d _).subst (motive := fun v =>
    IsSheafInDegree q L _ (1 + n) v) key)

end SeparatedFamily

end AlgebraicGeometry.Scheme.QuasiCoherentDerivedSanity

end
