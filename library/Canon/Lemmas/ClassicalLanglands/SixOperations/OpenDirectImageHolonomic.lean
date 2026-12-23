import Canon.Lemmas.ClassicalLanglands.DModule.InjectiveSections
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenDirectImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.HomologyIn
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenExtensionHolonomic
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Derived direct image from an open preserves holonomic cohomology

Let `X` be separated and smooth over a field of characteristic zero and `D` a quasi-compact open.
For an affine open `V` the extension `j_* j^*` of an injective resolution of a quasi-coherent
`D_X`-module resolves the extension of the module, and by Mayer–Vietoris the derived direct image
from `D` of a module whose direct image is holonomic has bounded holonomic cohomology.

## Main results

* `ClassicalLanglands.nonempty_iso_extendComplex_cochainComplex`
* `ClassicalLanglands.boundedHomologyIn_obj_of_directImage`
* `ClassicalLanglands.boundedHomologyIn_obj_restrictModules`
* `ClassicalLanglands.boundedHomologyIn_of_distTriang_unit`: so do sections with support outside.
-/

universe w w' u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits Opposite TopologicalSpace
  Pretriangulated DerivedCategory

namespace DerivedCategory

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

/-- An object in degree `n` has no cohomology in other degrees. -/
theorem isZero_homology_singleFunctor_obj (Y : C) {i n : ℤ} (hi : i ≠ n) :
    IsZero ((homologyFunctor C i).obj ((singleFunctor C n).obj Y)) := by
  rcases lt_or_gt_of_ne hi with hi | hi
  · exact isZero_of_isGE _ n i hi
  · exact isZero_of_isLE _ n i hi

/-- A left exact functor takes an injective resolution to a complex that is quasi-isomorphic to
the value on the object, if it is exact in positive degrees. -/
theorem nonempty_iso_map_cochainComplex {A : Type*} [Category A] [Abelian A] (e : A ⥤ C)
    [e.Additive] [PreservesFiniteLimits e] {M : A} (I : InjectiveResolution M)
    (h : ∀ i : ℤ, 0 < i →
      ((e.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex).ExactAt i) :
    Nonempty ((singleFunctor C 0).obj (e.obj M) ≅
      DerivedCategory.Q.obj ((e.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        I.cochainComplex)) := by
  let φ := (e.mapHomologicalComplex (ComplexShape.up ℤ)).map I.ι'
  have hz (i : ℤ) (hi : i ≠ 0) : IsZero (((CochainComplex.singleFunctor A 0).obj M).X i) :=
    HomologicalComplex.isZero_single_obj_X _ _ _ _ hi
  have hI (i : ℤ) (hi : i < 0) : IsZero (I.cochainComplex.X i) :=
    CochainComplex.isZero_of_isStrictlyGE I.cochainComplex 0 i hi
  have h0 : QuasiIsoAt φ 0 := by
    have h : QuasiIsoAt I.ι' 0 := (inferInstance : QuasiIso I.ι').quasiIsoAt 0
    rw [quasiIsoAt_iff' _ (-1) 0 1 (by simp) (by simp)] at h ⊢
    rw [ShortComplex.quasiIso_iff_of_zeros _ ((hz (-1) (by simp)).eq_of_src _ _)
      ((hz 1 (by simp)).eq_of_tgt _ _) ((hI (-1) (by simp)).eq_of_src _ _)] at h
    rw [ShortComplex.quasiIso_iff_of_zeros _ ((e.map_isZero (hz (-1) (by simp))).eq_of_src _ _)
      ((e.map_isZero (hz 1 (by simp))).eq_of_tgt _ _)
      ((e.map_isZero (hI (-1) (by simp))).eq_of_src _ _)]
    obtain ⟨hex, hmono⟩ := h
    refine ⟨hex.map_of_mono_of_preservesKernel e hmono inferInstance, ?_⟩
    exact @Functor.map_mono _ _ _ _ e _ _ _ _ hmono
  have hφ : QuasiIso φ := by
    rw [quasiIso_iff]
    intro i
    rcases eq_or_ne i 0 with rfl | hi
    · exact h0
    have hsingle : ((e.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((CochainComplex.singleFunctor _ 0).obj M)).ExactAt i :=
      ShortComplex.exact_of_isZero_X₂ _ (e.map_isZero (hz i hi))
    rw [quasiIsoAt_iff_exactAt _ i hsingle]
    rcases lt_or_gt_of_ne hi with hi | hi
    · exact ShortComplex.exact_of_isZero_X₂ _ (e.map_isZero (hI i hi))
    · exact h i hi
  exact ⟨Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex e _ 0).app M).symm ≪≫
    @asIso _ _ _ _ (Q.map φ)
      (Localization.inverts Q (HomologicalComplex.quasiIso _ _) φ hφ)⟩

end DerivedCategory

namespace ClassicalLanglands

instance {X : TopCat.{u}} (D : Opens X) (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) :
    PreservesFiniteLimits (extendFromOpen D R) :=
  preservesFiniteLimits_of_natIso (restrictDirectImageIso D R)

/-- A triangulated property of the extensions from the opens of a family stable under
intersection holds for the extension from a finite union. -/
private theorem prop_extendFromOpen {X : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    [HasDerivedCategory.{w} (SheafOfModules.{u} R)] {D : Opens X}
    {K : CochainComplex (SheafOfModules.{u} R) ℤ}
    (P : ObjectProperty (DerivedCategory (SheafOfModules.{u} R))) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] (hK : ∀ n, IsFlasqueModule (K.X n)) (S : Set (Opens X))
    (hinf : ∀ U ∈ S, ∀ V ∈ S, U ⊓ V ∈ S)
    (h : ∀ U ∈ S, P (DerivedCategory.Q.obj (extendComplex U K)))
    (hD : ∃ s : Finset (Opens X), (∀ U ∈ s, U ∈ S) ∧ s.sup id = D) :
    P (DerivedCategory.Q.obj (((extendFromOpen D R).mapHomologicalComplex _).obj K)) := by
  obtain ⟨s, hs, rfl⟩ := hD
  exact prop_extendFromOpen_finset_sup P hK S hinf h s hs

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- Over an affine open the sections of an injective resolution of a quasi-coherent module,
indexed by the integers, are exact in positive degrees. -/
theorem exists_app_d_cochainComplex_eq (hM : isQuasicoherentDModule X M) (I : InjectiveResolution M)
    {U : X.left.Opens} (hU : IsAffineOpen U) {i j l : ℤ} (hij : i + 1 = j) (hjl : j + 1 = l)
    (hi : 0 ≤ i) (s : (I.cochainComplex.X j).val.obj (op U))
    (hs : (I.cochainComplex.d j l).val.app (op U) s = 0) :
    ∃ t, (I.cochainComplex.d i j).val.app (op U) t = s := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  have h1 : ((m + 1 : ℕ) : ℤ) = j := by omega
  have h2 : ((m + 1 + 1 : ℕ) : ℤ) = l := by omega
  let e₀ := I.cochainComplexXIso (m : ℤ) m rfl
  let e₁ := I.cochainComplexXIso j (m + 1) h1
  let e₂ := I.cochainComplexXIso l (m + 1 + 1) h2
  have hd₁ := I.cochainComplex_d (m : ℤ) j m (m + 1) rfl h1
  have hd₂ := I.cochainComplex_d j l (m + 1) (m + 1 + 1) h1 h2
  have hw : (I.cocomplex.d (m + 1) (m + 1 + 1)).val.app (op U) (e₁.hom.val.app (op U) s) = 0 := by
    refine (congr(($(e₂.inv_hom_id)).val.app (op U) _)).symm.trans ?_
    exact (congrArg (e₂.hom.val.app (op U))
      ((congr(($hd₂).val.app (op U) s)).symm.trans hs)).trans (map_zero (e₂.hom.val.app (op U)).hom)
  let ε : M ⟶ I.cocomplex.X 0 := I.ι.f 0
  have : Mono ε := inferInstanceAs (Mono (I.ι.f 0))
  obtain ⟨t, ht⟩ := exists_app_d_eq_of_injective hM I.cocomplex (fun n => I.injective n) ε
    I.ι_f_zero_comp_complex_d I.exact₀ (fun n => I.exact_succ n) hU m _ hw
  refine ⟨e₀.inv.val.app (op U) t, ?_⟩
  refine (congr(($hd₁).val.app (op U) (e₀.inv.val.app (op U) t))).trans ?_
  refine (congrArg (fun z => e₁.inv.val.app (op U) ((I.cocomplex.d m (m + 1)).val.app (op U) z))
    (congr(($(e₀.inv_hom_id)).val.app (op U) t))).trans ?_
  exact (congrArg (e₁.inv.val.app (op U)) ht).trans (congr(($(e₁.hom_inv_id)).val.app (op U) s))

variable [X.left.IsSeparated]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- For an affine open `V` the extension from `V` of an injective resolution of a quasi-coherent
module resolves the extension of the module. -/
theorem nonempty_iso_extendComplex_cochainComplex (hM : isQuasicoherentDModule X M)
    (I : InjectiveResolution M) {V : X.left.Opens} (hV : IsAffineOpen V) :
    Nonempty ((singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf X)) 0).obj
        ((extendFromOpen V (differentialOperatorSheaf X)).obj M) ≅
      DerivedCategory.Q.obj (extendComplex V I.cochainComplex)) := by
  refine nonempty_iso_map_cochainComplex (extendFromOpen V (differentialOperatorSheaf X)) I
    fun i hi => ?_
  rw [HomologicalComplex.exactAt_iff' _ (i - 1) i (i + 1) (by simp) (by simp)]
  refine exact_of_locally_exact _ fun W s hs x hx => ?_
  obtain ⟨_, ⟨W', hW', rfl⟩, hxW', hle⟩ :=
    (X.left.isBasis_affineOpens).exists_subset_of_mem_open hx W.2
  refine ⟨W', hle, hxW', ?_⟩
  exact exists_app_d_cochainComplex_eq hM I (hV.inf hW') (by omega) rfl (by omega)
    (((extendFromOpen V (differentialOperatorSheaf X)).obj (I.cochainComplex.X i)).val.map
      (homOfLE hle).op s)
    ((PresheafOfModules.naturality_apply ((extendFromOpen V (differentialOperatorSheaf X)).map
      (I.cochainComplex.d i (i + 1))).val (homOfLE hle).op s).trans
        ((congrArg _ hs).trans (map_zero _)))

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [X.left.IsSeparated] (D : X.left.Opens)
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'}
    (SheafOfModules.{u} (restrictSheafRing D (differentialOperatorSheaf X)))]
  {J : DerivedCategory (SheafOfModules.{u} (restrictSheafRing D (differentialOperatorSheaf X))) ⥤
    DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}

/-- **Derived direct image from an open preserves holonomic cohomology**: it takes bounded
complexes whose cohomology has holonomic direct image to bounded complexes with holonomic
cohomology. -/
theorem boundedHomologyIn_obj_of_directImage
    (adj : (restrictModules D (differentialOperatorSheaf X)).mapDerivedCategory ⊣ J)
    (hD : IsCompact (D : Set X.left))
    {Y : DerivedCategory (SheafOfModules.{u} (restrictSheafRing D (differentialOperatorSheaf X)))}
    (hY : boundedHomologyIn ((IsHolonomicDModule (X := X)).inverseImage
      (directImageModules D (differentialOperatorSheaf X))) Y) :
    boundedHomologyIn (IsHolonomicDModule (X := X)) (J.obj Y) := by
  let R := differentialOperatorSheaf X
  let P := boundedHomologyIn (IsHolonomicDModule (X := X))
  let : J.CommShift ℤ := adj.rightAdjointCommShift ℤ
  have : adj.CommShift ℤ := adj.commShift_of_leftAdjoint ℤ
  have : J.IsTriangulated := adj.isTriangulated_rightAdjoint
  refine boundedHomologyIn_obj_of_single _ J _ (fun n Y hY => ?_) hY
  suffices P (J.obj ((singleFunctor _ 0).obj Y)) by
    refine P.prop_of_iso (J.mapIso (((singleFunctors _).shiftIso (-n) n 0 (by omega)).app Y)) ?_
    exact P.prop_of_iso ((J.commShiftIso (-n)).app _).symm (P.le_shift (-n) _ this)
  let M := (directImageModules D R).obj Y
  have hM : IsHolonomicDModule M := hY
  have := SheafOfModules.isGrothendieckAbelian R
  let I : InjectiveResolution M := InjectiveResolution.of M
  have hflasque : ∀ n, IsFlasqueModule (I.cochainComplex.X n) := fun n U V h =>
    Scheme.Modules.surjective_map_of_injective (I.cochainComplex.X n) (homOfLE h)
  obtain ⟨e⟩ := nonempty_obj_restrict_iso_extendFromOpen D adj I.cochainComplex 0 hflasque
  have e₀ : (singleFunctor _ 0).obj M ≅ DerivedCategory.Q.obj I.cochainComplex :=
    @asIso _ _ _ _ (DerivedCategory.Q.map I.ι') (Localization.inverts DerivedCategory.Q
      (HomologicalComplex.quasiIso _ _) I.ι' (inferInstance : QuasiIso I.ι'))
  have e₁ : (singleFunctor _ 0).obj Y ≅
      (restrictModules D R).mapDerivedCategory.obj (DerivedCategory.Q.obj I.cochainComplex) :=
    (singleFunctor _ 0).mapIso ((asIso (restrictModulesAdjunction D R).counit).app Y).symm ≪≫
      (((restrictModules D R).mapDerivedCategorySingleFunctor 0).app M).symm ≪≫
      (restrictModules D R).mapDerivedCategory.mapIso e₀
  refine P.prop_of_iso (J.mapIso e₁ ≪≫ e).symm ?_
  obtain ⟨s, hs, hsup⟩ : ∃ s : Finset X.left.Opens,
      (∀ U ∈ s, IsAffineOpen U) ∧ s.sup id = D := by
    classical
    choose! f hf using fun x (hx : x ∈ D) =>
      X.left.isBasis_affineOpens.exists_subset_of_mem_open hx D.2
    choose! g hg hfg using fun x (hx : x ∈ D) => (hf x hx).1
    obtain ⟨t, ht⟩ := hD.elim_finite_subcover (fun x : D => (g x.1 : Set X.left))
      (fun x => (g x.1).2) fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, by
        rw [hfg x hx]; exact (hf x hx).2.1⟩
    refine ⟨t.image fun x => g x.1, fun U hU => ?_, le_antisymm ?_ ?_⟩
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hU
      exact hg x.1 x.2
    · refine Finset.sup_le fun U hU => ?_
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hU
      intro y hy
      refine (hf x.1 x.2).2.2 ?_
      rw [← hfg x.1 x.2]
      exact hy
    · intro y hy
      obtain ⟨x, hxt, hxy⟩ := Set.mem_iUnion₂.1 (ht hy)
      exact Finset.le_sup (f := id) (Finset.mem_image_of_mem (fun x : D => g x.1) hxt) hxy
  refine prop_extendFromOpen P hflasque {U | IsAffineOpen U} (fun U hU V hV => hU.inf hV)
    (fun (V : X.left.Opens) (hV : IsAffineOpen V) => ?_) ⟨s, hs, hsup⟩
  obtain ⟨eV⟩ := nonempty_iso_extendComplex_cochainComplex hM.1.1 I hV
  have : IsAffine (V : X.left.Opens) := hV
  have : IsAffineHom V.ι := MorphismProperty.of_postcomp (W := @IsAffineHom)
    (W' := @IsSeparated) V.ι (terminal.from X.left) inferInstance inferInstance
  refine P.prop_of_iso eV ⟨⟨⟨0, ?_⟩, 0, ?_⟩, fun i => ?_⟩
  · exact inferInstanceAs (DerivedCategory.IsGE _ 0)
  · exact inferInstanceAs (DerivedCategory.IsLE _ 0)
  · rcases eq_or_ne i 0 with rfl | hi
    · exact (IsHolonomicDModule (X := X)).prop_of_iso
        ((singleFunctorCompHomologyFunctorIso _ 0).app _).symm
        (isHolonomicDModule_extendFromOpen V hM)
    · exact (IsHolonomicDModule (X := X)).prop_of_isZero (isZero_homology_singleFunctor_obj _ hi)

/-- Restriction to a quasi-compact open followed by derived direct image preserves bounded
complexes with holonomic cohomology. -/
theorem boundedHomologyIn_obj_restrictModules
    (adj : (restrictModules D (differentialOperatorSheaf X)).mapDerivedCategory ⊣ J)
    [QuasiCompact D.ι] (hD : IsCompact (D : Set X.left))
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hN : boundedHomologyIn (IsHolonomicDModule (X := X)) N) :
    boundedHomologyIn (IsHolonomicDModule (X := X))
      (J.obj ((restrictModules D (differentialOperatorSheaf X)).mapDerivedCategory.obj N)) := by
  let R := differentialOperatorSheaf X
  let : J.CommShift ℤ := adj.rightAdjointCommShift ℤ
  have : adj.CommShift ℤ := adj.commShift_of_leftAdjoint ℤ
  have : J.IsTriangulated := adj.isTriangulated_rightAdjoint
  refine boundedHomologyIn_obj_of_single _ ((restrictModules D R).mapDerivedCategory ⋙ J) _
    (fun n M hM => boundedHomologyIn_obj_of_directImage D adj hD ?_) hN
  refine (boundedHomologyIn _).prop_of_iso
    (((restrictModules D R).mapDerivedCategorySingleFunctor n).app M).symm
    ⟨⟨⟨n, ?_⟩, n, ?_⟩, fun i => ?_⟩
  · exact inferInstanceAs (((singleFunctor _ n).obj _).IsGE n)
  · exact inferInstanceAs (((singleFunctor _ n).obj _).IsLE n)
  · change IsHolonomicDModule ((directImageModules D R).obj _)
    rcases eq_or_ne i n with rfl | hi
    · exact (IsHolonomicDModule (X := X)).prop_of_iso
        (((directImageModules D R).mapIso
          ((singleFunctorCompHomologyFunctorIso _ i).app _)).symm)
        ((IsHolonomicDModule (X := X)).prop_of_iso
          ((restrictDirectImageIso D R).app M).symm (isHolonomicDModule_extendFromOpen D hM))
    · exact (IsHolonomicDModule (X := X)).prop_of_isZero
        ((directImageModules D R).map_isZero (isZero_homology_singleFunctor_obj _ hi))

/-- The sections with support outside a quasi-compact open of a bounded complex with holonomic
cohomology are again such a complex. -/
theorem boundedHomologyIn_of_distTriang_unit
    (adj : (restrictModules D (differentialOperatorSheaf X)).mapDerivedCategory ⊣ J)
    [QuasiCompact D.ι] (hD : IsCompact (D : Set X.left))
    {A N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))} {a : A ⟶ N}
    {h : J.obj ((restrictModules D (differentialOperatorSheaf X)).mapDerivedCategory.obj N) ⟶
      A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk a (adj.unit.app N) h ∈ distTriang _)
    (hN : boundedHomologyIn (IsHolonomicDModule (X := X)) N) :
    boundedHomologyIn (IsHolonomicDModule (X := X)) A :=
  (boundedHomologyIn (IsHolonomicDModule (X := X))).ext_of_isTriangulatedClosed₁ _ hT hN
    (boundedHomologyIn_obj_restrictModules D adj hD hN)

end ClassicalLanglands
