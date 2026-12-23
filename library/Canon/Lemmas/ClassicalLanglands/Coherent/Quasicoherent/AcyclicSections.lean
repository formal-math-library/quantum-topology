import Canon.Lemmas.Algebra.Homology.TruncationResolution
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Support
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.KInjectiveSections
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian

/-!
# Sections of K-injective complexes with quasi-coherent cohomology

On an affine scheme a K-injective complex with quasi-coherent cohomology, bounded or not, is acyclic
as soon as its global sections are: it is the homotopy limit of resolutions of its truncations, and
affine opens do not see the lower ones.

## Main results

* `AlgebraicGeometry.Scheme.Modules.acyclic_of_acyclic_sections`
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex AlgebraicGeometry ClassicalLanglands

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- Sections over an affine open of a K-injective complex whose only cohomology is quasi-coherent
in degree `b` are exact in the other degrees. -/
theorem exactAt_sections_of_single {M : CochainComplex X.Modules ℤ} [M.IsKInjective] {b : ℤ}
    (hM : ∀ n, n ≠ b → M.ExactAt n) (hb : qcProp X (M.homology b)) {W : X.Opens}
    (hW : IsAffineOpen W) {n : ℤ} (hn : n ≠ b) :
    (((openSectionsFunctor W).mapHomologicalComplex (ComplexShape.up ℤ)).obj M).ExactAt n := by
  let := HasDerivedCategory.standard X.Modules
  have : (DerivedCategory.Q.obj M).IsGE b := (DerivedCategory.isGE_Q_obj_iff M b).2
    ((CochainComplex.isGE_iff M b).2 fun i hi => hM i (by omega))
  have : (DerivedCategory.Q.obj M).IsLE b := (DerivedCategory.isLE_Q_obj_iff M b).2
    ((CochainComplex.isLE_iff M b).2 fun i hi => hM i (by omega))
  obtain ⟨H, ⟨e⟩⟩ :=
    DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE (DerivedCategory.Q.obj M) b
  let S := (single X.Modules (ComplexShape.up ℤ) b).obj H
  let e' : DerivedCategory.Q.obj S ≅ DerivedCategory.Q.obj M :=
    ((DerivedCategory.singleFunctorIsoCompQ X.Modules b).app H).symm ≪≫ e.symm
  have hH : qcProp X H := (qcProp X).prop_of_iso
    ((singleObjHomologySelfIso (ComplexShape.up ℤ) b H).symm ≪≫
      ((DerivedCategory.homologyFunctorFactors X.Modules b).app S).symm ≪≫
        (DerivedCategory.homologyFunctor X.Modules b).mapIso e' ≪≫
          (DerivedCategory.homologyFunctorFactors X.Modules b).app M).symm hb
  have hS (i : ℤ) (hi : i ≠ b) : IsZero (S.X i) :=
    isZero_single_obj_X (ComplexShape.up ℤ) b H i hi
  have hSX (i : ℤ) : qcProp X (S.X i) := by
    by_cases hi : i = b
    · subst hi
      exact (qcProp X).prop_of_iso (singleObjXSelf (ComplexShape.up ℤ) i H).symm hH
    · exact (qcProp X).prop_of_isZero (hS i hi)
  obtain ⟨g, hg⟩ := DerivedCategory.Q_map_surjective_of_isKInjective S M e'.hom
  have : IsIso (DerivedCategory.Q.map g) := by
    dsimp only at hg
    rw [hg]
    infer_instance
  have : QuasiIso g := (DerivedCategory.isIso_Q_map_iff_quasiIso _ g).1 this
  have hq := (isAcyclicClass_isAcyclicOn W).quasiIso_map_of_isKInjective b
    (fun i => have : (S.X i).IsQuasicoherent := hSX i
      isAcyclicOn_of_isAffineOpen (M := S.X i) hW) g
  refine (exactAt_iff_of_quasiIsoAt (((openSectionsFunctor W).mapHomologicalComplex
    (ComplexShape.up ℤ)).map g) n).1 ((exactAt_iff _ n).2 ?_)
  exact ShortComplex.exact_of_isZero_X₂ _ ((openSectionsFunctor W).map_isZero (hS n hn))

/-- A complex of modules is exact in a degree if its sections over affine opens are. -/
theorem exactAt_of_openSections {K : CochainComplex X.Modules ℤ} {n : ℤ}
    (h : ∀ W : X.Opens, IsAffineOpen W →
      (((openSectionsFunctor W).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).ExactAt n) :
    K.ExactAt n := by
  refine exact_of_locally_exact _ fun U s hs x hx => ?_
  obtain ⟨W, hW, hxW, hWU⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens hx
  obtain ⟨t, ht⟩ := (ShortComplex.ab_exact_iff _).1 (h W hW) ((K.sc n).X₂.res hWU s)
    ((res_app (K.sc n).g hWU s).symm.trans ((congrArg _ hs).trans (map_zero _)))
  exact ⟨W, hWU, hxW, t, ht⟩

/-- If the sections of a K-injective resolution of a truncated complex are exact in the lowest
degree, then the cohomology there has no sections. -/
theorem eq_zero_of_exactAt_resolution {T J : CochainComplex X.Modules ℤ} (a : ℤ) [T.IsStrictlyGE a]
    (η : T ⟶ J) [QuasiIsoAt η a] {W : X.Opens}
    (h : (((openSectionsFunctor W).mapHomologicalComplex (ComplexShape.up ℤ)).obj J).ExactAt a)
    (x : Γ(T.homology a, W)) : x = 0 := by
  have hd : T.d (a - 1) a = 0 := (T.isZero_of_isStrictlyGE a (a - 1) (by omega)).eq_of_src _ _
  have : IsIso (T.homologyπ a) := T.isIso_homologyπ (a - 1) a (by simp) hd
  let s : T.homology a ⟶ J.cycles a := inv (T.homologyπ a) ≫ cyclesMap η a
  have hs : s ≫ J.homologyπ a = homologyMap η a := by
    simp [s]
  have := (quasiIsoAt_iff_isIso_homologyMap η a).1 inferInstance
  refine app_injective_of_mono (homologyMap η a) W ?_
  let F := openSectionsFunctor W
  have comp {A B D : X.Modules} (f : A ⟶ B) (g : B ⟶ D) (y : F.obj A) :
      F.map (f ≫ g) y = F.map g (F.map f y) := by rw [F.map_comp]; rfl
  have zer {A B : X.Modules} (y : F.obj A) : F.map (0 : A ⟶ B) y = 0 := by rw [F.map_zero]; rfl
  let x : F.obj (T.homology a) := x
  let c : F.obj (J.cycles a) := F.map s x
  obtain ⟨z, hz⟩ := (ShortComplex.ab_exact_iff _).1 h (F.map (J.iCycles a) c)
    ((comp (J.iCycles a) (J.d a _) c).symm.trans (by rw [J.iCycles_d]; exact zer c))
  let i := (ComplexShape.up ℤ).prev a
  let z : F.obj (J.X i) := z
  have hc : F.map (J.toCycles i a) z = c := app_injective_of_mono (J.iCycles a) W <| by
    refine (comp (J.toCycles i a) (J.iCycles a) z).symm.trans ?_
    rw [J.toCycles_i]
    exact hz
  have e : F.map (homologyMap η a) x = 0 := by
    rw [← hs, comp]
    change F.map (J.homologyπ a) c = 0
    rw [← hc, ← comp, J.toCycles_comp_homologyπ, zer]
  exact e.trans (map_zero _).symm

/-- **A K-injective complex with quasi-coherent cohomology is acyclic on an affine scheme if its
global sections are.** -/
theorem acyclic_of_acyclic_sections [IsAffine X] {I : CochainComplex X.Modules ℤ} [I.IsKInjective]
    (hI : ∀ n, qcProp X (I.homology n))
    (h : (((openSectionsFunctor ⊤).mapHomologicalComplex (ComplexShape.up ℤ)).obj I).Acyclic) :
    I.Acyclic := by
  intro a
  have := SheafOfModules.isGrothendieckAbelian X.ringCatSheaf
  obtain ⟨R, η, hR⟩ := CochainComplex.exists_functorial_kInjective_resolution.{u} X.Modules
  have hη (L) := (hR L).2.1
  have hK (L) := (hR L).2.2.1
  let b (l : ℕ) : ℤ := a - l
  have hb (l : ℕ) : b (l + 1) + 1 = b l := by simp only [b]; push_cast; omega
  let J (l : ℕ) := R.obj (I.truncGE (b l))
  let t (l : ℕ) : J (l + 1) ⟶ J l := R.map (I.truncGETransition (show b (l + 1) ≤ b l by
    have := hb l; omega))
  let π (l : ℕ) : I ⟶ J l := I.πTruncGE (b l) ≫ η.app (I.truncGE (b l))
  have hπ (l : ℕ) : π (l + 1) ≫ t l = π l := by
    have e := η.naturality (I.truncGETransition (show b (l + 1) ≤ b l by have := hb l; omega))
    rw [Functor.id_map] at e
    simp only [π, t]
    rw [Category.assoc, ← e, I.πTruncGE_truncGETransition_assoc]
  let D := CochainComplex.piDiff t
  let P := CochainComplex.mappingCocone D
  let v : I ⟶ P := CochainComplex.mappingCocone.lift D (CochainComplex.piLift π) 0 (by
    rw [CochainComplex.piLift_comp_piDiff hπ]
    simp)
  let w (N : ℕ) : P ⟶ J N := CochainComplex.mappingCocone.fst D ≫ CochainComplex.piProj J N
  have hvw (N : ℕ) : v ≫ w N = π N := by
    simp [v, w]
  have ht (l : ℕ) {W : X.Opens} (hW : IsAffineOpen W) {n : ℤ} (hn : n + 1 ≠ b (l + 1)) :
      (((openSectionsFunctor W).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (CochainComplex.mappingCone (t l))).ExactAt n := by
    have := hK (I.truncGE (b l))
    have := hK (I.truncGE (b (l + 1)))
    have : (CochainComplex.mappingCone (t l)).IsKInjective :=
      CochainComplex.isKInjective_mappingCone (φ := t l)
    obtain ⟨e⟩ := CochainComplex.nonempty_homology_mappingCone_transition η hη I (hb l)
      (c := b (l + 1) - 1) (by omega)
    exact exactAt_sections_of_single (M := CochainComplex.mappingCone (t l)) (b := b (l + 1) - 1)
      (fun m hm => CochainComplex.exactAt_mappingCone_transition η hη I (hb l) (by omega))
      ((qcProp X).prop_of_iso e.symm (hI _)) hW (by omega)
  have hw {N : ℕ} {W : X.Opens} (hW : IsAffineOpen W) {n : ℤ} (hn : b (N + 1) ≤ n) :
      (((openSectionsFunctor W).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (CochainComplex.mappingCone (w N))).ExactAt n :=
    CochainComplex.exactAt_map_mappingCone_tower _ t fun l hl => ht l hW (by
      simp only [b] at hn ⊢; push_cast at hn ⊢; omega)
  have hv : QuasiIso v := ⟨fun n => by
    obtain ⟨N, hN⟩ : ∃ N, b N ≤ n := ⟨(a - n).toNat, by simp only [b]; omega⟩
    have : QuasiIsoAt (w N) n := by
      have hex (m : ℤ) (hm : b (N + 1) ≤ m) : (CochainComplex.mappingCone (w N)).ExactAt m :=
        exactAt_of_openSections fun W hW => hw hW hm
      have := hb N
      have := CochainComplex.epi_homologyMap_of_exactAt (w N) n (hex n (by omega))
      have := CochainComplex.mono_homologyMap_of_exactAt (w N) (n - 1) n (by omega)
        (hex (n - 1) (by omega))
      exact (quasiIsoAt_iff_isIso_homologyMap _ n).2 (isIso_of_mono_of_epi _)
    have := CochainComplex.quasiIsoAt_πTruncGE I (b N) n hN
    have := hη (I.truncGE (b N))
    have : QuasiIsoAt (v ≫ w N) n := by
      rw [hvw]
      exact inferInstanceAs (QuasiIsoAt (I.πTruncGE (b N) ≫ η.app (I.truncGE (b N))) n)
    exact quasiIsoAt_of_comp_right v (w N) n⟩
  have : P.IsKInjective := by
    have (l : ℕ) : (J l).IsKInjective := hK _
    have : (CochainComplex.piComplex J).IsKInjective := CochainComplex.isKInjective_piComplex
    have : (CochainComplex.mappingCone D).IsKInjective :=
      CochainComplex.isKInjective_mappingCone (φ := D)
    exact inferInstanceAs ((CochainComplex.mappingCone D)⟦(-1 : ℤ)⟧).IsKInjective
  let F := (openSectionsFunctor (⊤ : X.Opens)).mapHomologicalComplex (ComplexShape.up ℤ)
  have hb0 : b 0 = a := by simp [b]
  obtain ⟨e, he⟩ := (CochainComplex.IsKInjective.quasiIso_iff v).1 hv
  have : QuasiIso (F.map v) := by
    rw [← he]
    exact ((openSectionsFunctor (⊤ : X.Opens)).mapHomotopyEquiv e).quasiIso_hom
  have hP : (F.obj P).ExactAt (b 0) := (exactAt_iff_of_quasiIsoAt (F.map v) (b 0)).1 (h _)
  have h₀ : (CochainComplex.mappingCone (F.map (w 0))).ExactAt (b 0) :=
    (hw (isAffineOpen_top X) (by have := hb 0; omega)).of_iso
      (CochainComplex.mappingCone.mapHomologicalComplexIso (w 0) (openSectionsFunctor ⊤))
  have := CochainComplex.epi_homologyMap_of_exactAt (F.map (w 0)) (b 0) h₀
  have hJ : (F.obj (J 0)).ExactAt (b 0) := (exactAt_iff_isZero_homology _ _).2
    (IsZero.of_epi (homologyMap (F.map (w 0)) (b 0)) hP.isZero_homology)
  have := hη (I.truncGE (b 0))
  have hz := eq_zero_of_exactAt_resolution (T := I.truncGE (b 0)) (b 0) (η.app (I.truncGE (b 0))) hJ
  have := CochainComplex.quasiIsoAt_πTruncGE I (b 0) (b 0) le_rfl
  let i := isoOfQuasiIsoAt (I.πTruncGE (b 0)) (b 0)
  have : ((I.truncGE (b 0)).homology (b 0)).IsQuasicoherent := (qcProp X).prop_of_iso i (hI _)
  have : Subsingleton Γ((I.truncGE (b 0)).homology (b 0), (⊤ : X.Opens)) :=
    ⟨fun x y => (hz x).trans (hz y).symm⟩
  rw [← hb0, exactAt_iff_isZero_homology]
  refine (isZero_of_forall_isZeroAt fun x => ?_).of_iso i
  rw [isZeroAt_iff_notMem_support (isAffineOpen_top X) (show x ∈ (⊤ : X.Opens) from trivial), Module.support_eq_empty]
  exact Set.notMem_empty _

end AlgebraicGeometry.Scheme.Modules
