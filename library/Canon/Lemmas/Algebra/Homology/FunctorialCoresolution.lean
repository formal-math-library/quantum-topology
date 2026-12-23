import Canon.Lemmas.Algebra.Homology.AcyclicAmplitude
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.SingleHomology

/-!
# Functorial coresolutions of finite length

A natural monomorphism `ι : X ⟶ E X` gives a functorial coresolution of `X` by values of `E`:
the cokernels are iterated. Cut off in degree `d`, its last term is the `d`-th cokernel, which is
in a class `P` as soon as the values of `E` are and the `d`-th cosyzygies end in `P`.

## Main definitions

* `CategoryTheory.iteratedCokernel`, `CategoryTheory.cokernelCoresolution`,
  `CategoryTheory.truncatedCoresolution`.

## Main results

* `CategoryTheory.quasiIso_toTruncatedCoresolution_app`
* `CategoryTheory.truncatedCoresolution_X_mem`
-/

noncomputable section

universe v u

open CategoryTheory Limits ZeroObject

namespace CategoryTheory

variable {A : Type u} [Category.{v} A] [Abelian A] {E : A ⥤ A} (ι : 𝟭 A ⟶ E)

/-- The cokernel of `ι`, as a functor. -/
def cokernelFunctor : A ⥤ A where
  obj X := cokernel (ι.app X)
  map f := cokernel.map _ _ f (E.map f) (ι.naturality f).symm
  map_id X := by ext; simp
  map_comp f g := by ext; simp

/-- The step `E X ⟶ E (coker ι_X)` of the coresolution. -/
def cokernelStep : E ⟶ cokernelFunctor ι ⋙ E :=
  { app := fun X => cokernel.π (ι.app X)
    naturality := fun _ _ _ => (cokernel.π_desc _ _ _).symm } ≫
  (cokernelFunctor ι).rightUnitor.inv ≫ Functor.whiskerLeft (cokernelFunctor ι) ι

/-- Two steps compose to zero. -/
lemma cokernelStep_comp (X : A) :
    (cokernelStep ι).app X ≫ (cokernelStep ι).app ((cokernelFunctor ι).obj X) = 0 := by
  change (cokernel.π (ι.app X) ≫ 𝟙 _ ≫ ι.app (cokernel (ι.app X))) ≫
    cokernel.π (ι.app (cokernel (ι.app X))) ≫ 𝟙 _ ≫
      ι.app (cokernel (ι.app (cokernel (ι.app X)))) = 0
  simp only [Category.id_comp, Category.assoc, cokernel.condition_assoc, zero_comp, comp_zero]

/-- The iterated cokernels of `ι`. -/
def iteratedCokernel : ℕ → A ⥤ A
  | 0 => 𝟭 A
  | n + 1 => iteratedCokernel n ⋙ cokernelFunctor ι

/-- The terms of the coresolution. -/
def coresolutionX (M : A) : ℤ → A
  | .ofNat n => E.obj ((iteratedCokernel ι n).obj M)
  | .negSucc _ => 0

/-- The differentials of the coresolution. -/
def coresolutionD (M : A) : ∀ n : ℤ, coresolutionX ι M n ⟶ coresolutionX ι M (n + 1)
  | .ofNat n => (cokernelStep ι).app ((iteratedCokernel ι n).obj M)
  | .negSucc _ => 0

lemma coresolutionD_comp (M : A) :
    ∀ n, coresolutionD ι M n ≫ coresolutionD ι M (n + 1) = 0
  | .ofNat n => cokernelStep_comp ι ((iteratedCokernel ι n).obj M)
  | .negSucc _ => zero_comp

/-- The action on the terms. -/
def coresolutionMap {M N : A} (f : M ⟶ N) : ∀ n, coresolutionX ι M n ⟶ coresolutionX ι N n
  | .ofNat n => E.map ((iteratedCokernel ι n).map f)
  | .negSucc _ => 0

lemma coresolutionMap_comp_d {M N : A} (f : M ⟶ N) :
    ∀ n, coresolutionMap ι f n ≫ coresolutionD ι N n =
      coresolutionD ι M n ≫ coresolutionMap ι f (n + 1)
  | .ofNat n => (cokernelStep ι).naturality ((iteratedCokernel ι n).map f)
  | .negSucc _ => zero_comp.trans zero_comp.symm

/-- The coresolution by the values of `E`, in degrees `≥ 0`. -/
def cokernelCoresolution : A ⥤ CochainComplex A ℤ where
  obj M := CochainComplex.of (coresolutionX ι M) (coresolutionD ι M) (coresolutionD_comp ι M)
  map f := CochainComplex.ofHom (coresolutionMap ι f) fun n => by
    simpa using coresolutionMap_comp_d ι f n
  map_id M := by
    ext n
    rcases n with n | n
    · change E.map _ = _
      simp
      rfl
    · exact (isZero_zero A).eq_of_src _ _
  map_comp f g := by
    ext n
    rcases n with n | n
    · change E.map _ = E.map _ ≫ E.map _
      rw [Functor.map_comp, Functor.map_comp]
    · exact (isZero_zero A).eq_of_src _ _

section

variable [E.PreservesZeroMorphisms]

instance : (cokernelFunctor ι).PreservesZeroMorphisms where
  map_zero X Y := by
    exact (cancel_epi (cokernel.π (ι.app X))).1
      ((cokernel.π_desc _ _ _).trans (((congrArg (· ≫ cokernel.π (ι.app Y)) (E.map_zero X Y)).trans
        zero_comp).trans comp_zero.symm))

instance preservesZeroMorphisms_iteratedCokernel :
    ∀ n, (iteratedCokernel ι n).PreservesZeroMorphisms
  | 0 => ⟨fun _ _ => rfl⟩
  | n + 1 =>
    have := preservesZeroMorphisms_iteratedCokernel n
    ⟨fun X Y => (congrArg (cokernelFunctor ι).map ((iteratedCokernel ι n).map_zero X Y)).trans
      ((cokernelFunctor ι).map_zero _ _)⟩

instance : (cokernelCoresolution ι).PreservesZeroMorphisms where
  map_zero X Y := by
    ext n
    rcases n with n | n
    · exact (congrArg E.map ((iteratedCokernel ι n).map_zero X Y)).trans (E.map_zero _ _)
    · exact (isZero_zero A).eq_of_src _ _

end

/-- The first map of the coresolution is killed by the differential. -/
lemma app_comp_coresolutionD (M : A) :
    (ι.app M ≫ ((cokernelCoresolution ι).obj M).d 0 1 : M ⟶ _) = 0 := by
  have h : ((cokernelCoresolution ι).obj M).d 0 1 =
      cokernel.π (ι.app M) ≫ 𝟙 _ ≫ ι.app (cokernel (ι.app M)) :=
    CochainComplex.of_d (coresolutionX ι M) (coresolutionD ι M) 0
  rw [h]
  exact (cokernel.condition_assoc _ _).trans zero_comp

/-- The first map of the coresolution, as a map of complexes. -/
def toCokernelCoresolutionApp (M : A) :
    (HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj M ⟶ (cokernelCoresolution ι).obj M :=
  HomologicalComplex.mkHomFromSingle (ι.app M) fun i hi => by
    obtain rfl : i = 1 := by change 0 + 1 = i at hi; omega
    exact app_comp_coresolutionD ι M

/-- It is `ι` in degree `0`. -/
lemma toCokernelCoresolutionApp_f_zero (M : A) :
    (toCokernelCoresolutionApp ι M).f 0 =
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).hom ≫ ι.app M :) :=
  HomologicalComplex.mkHomFromSingle_f _ _

/-- The augmentation of the coresolution. -/
def toCokernelCoresolution :
    HomologicalComplex.single A (ComplexShape.up ℤ) 0 ⟶ cokernelCoresolution ι where
  app := toCokernelCoresolutionApp ι
  naturality M N f := HomologicalComplex.from_single_hom_ext (by
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, toCokernelCoresolutionApp_f_zero,
      toCokernelCoresolutionApp_f_zero, HomologicalComplex.single_map_f_self]
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (f ≫ ·) (Iso.inv_hom_id_assoc _ _)).trans (ι.naturality f)))).trans
        (Category.assoc _ _ _).symm)))

variable [∀ X, Mono (ι.app X)]

/-- The inclusion of `X` in `E X` is a monomorphism out of `X`. -/
local instance mono_app_self (X : A) : @Mono A _ X (E.obj X) (ι.app X) :=
  inferInstanceAs (Mono (ι.app X))

/-- A value of `ι` is a kernel of the step out of it. -/
def stepIsKernel (X : A) :
    IsLimit (KernelFork.ofι (f := (cokernelStep ι).app X) (ι.app X)
      ((cokernel.condition_assoc (ι.app X) _).trans zero_comp)) :=
  haveI : Mono (𝟙 (cokernel (ι.app X)) ≫ ι.app (cokernel (ι.app X))) := inferInstance
  isKernelCompMono (Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel (ι.app X)))
    (𝟙 (cokernel (ι.app X)) ≫ ι.app (cokernel (ι.app X))) rfl

/-- A map of the coresolution is exact after the previous one. -/
lemma exact_cokernelStep (X : A) :
    (ShortComplex.mk ((cokernelStep ι).app X) ((cokernelStep ι).app ((cokernelFunctor ι).obj X))
      (cokernelStep_comp ι X)).Exact := by
  let Y := cokernel (ι.app X)
  let φ : ShortComplex.mk ((cokernelStep ι).app X)
      ((cokernelStep ι).app ((cokernelFunctor ι).obj X)) (cokernelStep_comp ι X) ⟶
      ShortComplex.mk (ι.app Y) ((cokernelStep ι).app Y)
        ((cokernel.condition_assoc (ι.app Y) _).trans zero_comp) :=
    { τ₁ := cokernel.π (ι.app X)
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by
        change cokernel.π (ι.app X) ≫ ι.app Y = (cokernel.π _ ≫ 𝟙 _ ≫ ι.app Y) ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id]
      comm₂₃ := (Category.id_comp _).trans (Category.comp_id _).symm }
  have : IsIso φ.τ₂ := IsIso.id _
  have : Mono φ.τ₃ := CategoryTheory.instMonoId _
  have : Epi φ.τ₁ := inferInstanceAs (Epi (cokernel.π _))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2
    (ShortComplex.exact_of_f_is_kernel _ (stepIsKernel ι Y))

/-- Above degree `0` the coresolution is exact. -/
lemma exactAt_cokernelCoresolution (M : A) (n : ℕ) :
    ((cokernelCoresolution ι).obj M).ExactAt ((n : ℤ) + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n : ℤ) ((n : ℤ) + 1) ((n : ℤ) + 1 + 1) (by simp)
    (by simp)]
  refine (ShortComplex.exact_iff_of_iso ?_).1
    (exact_cokernelStep ι ((iteratedCokernel ι n).obj M))
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · exact (Category.id_comp _).trans ((CochainComplex.of_d (coresolutionX ι M)
      (coresolutionD ι M) (n : ℤ)).trans (Category.comp_id _).symm)
  · exact (Category.id_comp _).trans ((CochainComplex.of_d (coresolutionX ι M)
      (coresolutionD ι M) ((n : ℤ) + 1)).trans (Category.comp_id _).symm)

omit [∀ X, Mono (ι.app X)] in
/-- The differentials of the coresolution are the steps. -/
lemma cokernelCoresolution_d (M : A) (n : ℕ) :
    ((cokernelCoresolution ι).obj M).d (n : ℤ) ((n : ℤ) + 1) =
      (cokernelStep ι).app ((iteratedCokernel ι n).obj M) ≫ 𝟙 _ :=
  (CochainComplex.of_d (coresolutionX ι M) (coresolutionD ι M) (n : ℤ)).trans
    (Category.comp_id _).symm

/-- The cycles in degree `n` are the `n`-th iterated cokernel. -/
def cyclesCokernelCoresolutionIso (M : A) (n : ℕ) :
    ((cokernelCoresolution ι).obj M).cycles n ≅ (iteratedCokernel ι n).obj M :=
  (((cokernelCoresolution ι).obj M).cyclesIsKernel n ((n : ℤ) + 1) (by simp)
    ).conePointUniqueUpToIso
    (isKernelCompMono (stepIsKernel ι ((iteratedCokernel ι n).obj M)) (𝟙 _)
      (cokernelCoresolution_d ι M n))

/-- The augmentation is a quasi-isomorphism. -/
theorem quasiIso_toCokernelCoresolution_app (M : A) :
    QuasiIso ((toCokernelCoresolution ι).app M) := by
  refine ⟨fun i => ?_⟩
  by_cases hi : i = 0
  · subst hi
    rw [quasiIsoAt_iff' _ (-1) 0 1 (by simp) (by simp), ShortComplex.quasiIso_iff_of_zeros]
    rotate_left
    · exact HomologicalComplex.single_obj_d (ComplexShape.up ℤ) _ _ _ _
    · exact HomologicalComplex.single_obj_d (ComplexShape.up ℤ) _ _ _ _
    · exact (isZero_zero A).eq_of_src _ _
    have hφ : ((toCokernelCoresolution ι).app M).f 0 =
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).hom ≫ ι.app M :=
      toCokernelCoresolutionApp_f_zero ι M
    have : Mono (((toCokernelCoresolution ι).app M).f 0) :=
      hφ ▸ @mono_comp _ _ _ _ _ _ _ _ (mono_app_self ι M)
    refine ⟨?_, this⟩
    refine (ShortComplex.exact_iff_of_iso ?_).1 (ShortComplex.exact_of_f_is_kernel
      (ShortComplex.mk (ι.app M) ((cokernelStep ι).app M)
        ((cokernel.condition_assoc (ι.app M) _).trans zero_comp))
      (stepIsKernel ι M))
    exact ShortComplex.isoMk (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).symm
      (Iso.refl _) (Iso.refl _)
      (((congrArg (_ ≫ ·) hφ).trans (Iso.inv_hom_id_assoc _ _)).trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (cokernelCoresolution_d ι M 0))
  · rw [quasiIsoAt_iff_exactAt _ _ (HomologicalComplex.exactAt_single_obj _ 0 _ i hi)]
    rcases i with n | n
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by change (n : ℤ) ≠ 0 at hi; omega⟩
      exact exactAt_cokernelCoresolution ι M n
    · exact ShortComplex.exact_of_isZero_X₂ _ (isZero_zero A)

omit [∀ X, Mono (ι.app X)] in
/-- Below degree `0` the coresolution vanishes. -/
lemma isStrictlyGE_cokernelCoresolution (M : A) :
    ((cokernelCoresolution ι).obj M).IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  rintro (n | n) hn
  · exact absurd hn (by simp)
  · exact isZero_zero A

/-- The coresolution cut off in degree `d`. -/
abbrev truncatedCoresolution (d : ℕ) : A ⥤ CochainComplex A ℤ :=
  cokernelCoresolution ι ⋙ (ComplexShape.embeddingUpIntLE (d : ℤ)).truncLEFunctor A

omit [∀ X, Mono (ι.app X)] in
instance [E.PreservesZeroMorphisms] (d : ℕ) :
    (truncatedCoresolution ι d).PreservesZeroMorphisms where
  map_zero M N := by
    change CochainComplex.truncLEMap ((cokernelCoresolution ι).map 0) d = 0
    have : Mono (((cokernelCoresolution ι).obj N).ιTruncLE (d : ℤ)) :=
      inferInstanceAs (Mono (HomologicalComplex.ιTruncLE ((cokernelCoresolution ι).obj N) _))
    rw [← cancel_mono (((cokernelCoresolution ι).obj N).ιTruncLE (d : ℤ)),
      CochainComplex.ιTruncLE_naturality, (cokernelCoresolution ι).map_zero, comp_zero, zero_comp]

/-- The augmentation of the cut off coresolution. -/
def toTruncatedCoresolution (d : ℕ) :
    HomologicalComplex.single A (ComplexShape.up ℤ) 0 ⟶ truncatedCoresolution ι d :=
  haveI : ∀ M : A,
      CochainComplex.IsStrictlyLE
        ((HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj M) (d : ℤ) :=
    fun M => (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi =>
      HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
  let τ : HomologicalComplex.single A (ComplexShape.up ℤ) 0 ⋙
      (ComplexShape.embeddingUpIntLE (d : ℤ)).truncLEFunctor A ⟶
      HomologicalComplex.single A (ComplexShape.up ℤ) 0 :=
    Functor.whiskerLeft (HomologicalComplex.single A (ComplexShape.up ℤ) 0)
      ((ComplexShape.embeddingUpIntLE (d : ℤ)).ιTruncLENatTrans A)
  haveI : ∀ M, IsIso (τ.app M) := fun M => inferInstanceAs (IsIso (CochainComplex.ιTruncLE
    ((HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj M) (d : ℤ)))
  haveI : IsIso τ := NatIso.isIso_of_isIso_app τ
  inv τ ≫
    Functor.whiskerRight (toCokernelCoresolution ι) _

/-- The augmentation of the cut off coresolution is a quasi-isomorphism. -/
theorem quasiIso_toTruncatedCoresolution_app (d : ℕ) (M : A) :
    QuasiIso ((toTruncatedCoresolution ι d).app M) := by
  have := quasiIso_toCokernelCoresolution_app ι M
  have : QuasiIso (CochainComplex.truncLEMap ((toCokernelCoresolution ι).app M) (d : ℤ)) :=
    (CochainComplex.quasiIso_truncLEMap_iff _ _).2 fun i _ => inferInstance
  unfold toTruncatedCoresolution
  dsimp only
  rw [NatTrans.comp_app]
  have : QuasiIso ((Functor.whiskerRight (toCokernelCoresolution ι)
      ((ComplexShape.embeddingUpIntLE (d : ℤ)).truncLEFunctor A)).app M) :=
    inferInstanceAs (QuasiIso (CochainComplex.truncLEMap _ _))
  infer_instance

omit [∀ X, Mono (ι.app X)] in
/-- Outside the degrees `0, …, d` the cut off coresolution vanishes. -/
lemma isZero_truncatedCoresolution_X (d : ℕ) (M : A) {n : ℤ} (hn : n < 0 ∨ (d : ℤ) < n) :
    IsZero (((truncatedCoresolution ι d).obj M).X n) := by
  rcases hn with hn | hn
  · exact IsZero.of_iso (have := isStrictlyGE_cokernelCoresolution ι M
      ((cokernelCoresolution ι).obj M).isZero_of_isStrictlyGE 0 n hn)
      (((cokernelCoresolution ι).obj M).truncLEXIso (d : ℤ) n (by omega))
  · exact CochainComplex.isZero_of_isStrictlyLE
      (((cokernelCoresolution ι).obj M).truncLE (d : ℤ)) (d : ℤ) n hn

/-- The terms of the cut off coresolution are in a class containing the values of `E` in which
the `d`-th cosyzygies end. -/
theorem truncatedCoresolution_X_mem {P : ObjectProperty A} [P.IsClosedUnderIsomorphisms]
    (h0 : ∀ X, IsZero X → P X) (hE : ∀ X, P (E.obj X)) (d : ℕ)
    (hd : ∀ X, P.CosyzygiesIn d X) (M : A) (n : ℤ) :
    P (((truncatedCoresolution ι d).obj M).X n) := by
  by_cases hn : n < 0 ∨ (d : ℤ) < n
  · exact h0 _ (isZero_truncatedCoresolution_X ι d M hn)
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, by omega⟩
    rcases lt_or_eq_of_le (show m ≤ d by omega) with hm | rfl
    · exact P.prop_of_iso (((cokernelCoresolution ι).obj M).truncLEXIso (d : ℤ) m
        (by omega)).symm (hE _)
    · refine P.prop_of_iso ((((cokernelCoresolution ι).obj M).truncLEXIsoCycles (m : ℤ)) ≪≫
        cyclesCokernelCoresolutionIso ι M m).symm ?_
      have : ∀ (e : ℕ) (j : ℕ), P.CosyzygiesIn e ((iteratedCokernel ι j).obj M) →
          P ((iteratedCokernel ι (j + e)).obj M) := fun e => by
        induction e with
        | zero => exact fun j h => h
        | succ e ih =>
          intro j h
          have hs : (ShortComplex.mk (ι.app ((iteratedCokernel ι j).obj M))
              (cokernel.π (ι.app ((iteratedCokernel ι j).obj M)))
              (cokernel.condition _)).ShortExact :=
            { exact := ShortComplex.exact_cokernel _
              mono_f := mono_app_self ι _
              epi_g := inferInstanceAs (Epi (cokernel.π _)) }
          exact (show j + 1 + e = j + (e + 1) by omega) ▸ ih (j + 1) (h _ _ _ hs (hE _))
      simpa using this m 0 (hd _)


end CategoryTheory
