import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-!
# Computing a right derived functor by acyclic complexes

Let `F : C ⥤ D` be a left exact functor of abelian categories and `P` a class of objects of `C`
that behaves like the flasque sheaves for the sections functor: `F` is exact on short exact
sequences that start in `P`, and `P` is stable under quotients of objects of `P` by objects of
`P`. If `P` contains the injective objects, then the unit of the right derived functor of `F` is
an isomorphism on bounded below complexes with terms in `P`.
-/

universe w w' v v' u u'

open CategoryTheory Limits

namespace CochainComplex

/-- A morphism of cochain complexes is a quasi-isomorphism if and only if its mapping cone is
acyclic. -/
theorem quasiIso_iff_acyclic_mappingCone {E : Type u} [Category.{v} E] [Abelian E]
    {K L : CochainComplex E ℤ} (φ : K ⟶ L) :
    QuasiIso φ ↔ (mappingCone φ).Acyclic := by
  rw [← HomologicalComplex.mem_quasiIso_iff, ← HomotopyCategory.quotient_map_mem_quasiIso_iff,
    HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
  exact ((HomotopyCategory.subcategoryAcyclic E).trW_iff_of_distinguished _
    (HomotopyCategory.mappingCone_triangleh_distinguished φ)).trans
    (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic _)

end CochainComplex

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

/-- A class of objects that is adapted to computing the right derived functor of `F`. -/
structure IsAcyclicClass (P : ObjectProperty C) : Prop where
  /-- Every zero object belongs to the class. -/
  of_isZero {X : C} : IsZero X → P X
  /-- Every injective object belongs to the class. -/
  of_injective (X : C) [Injective X] : P X
  /-- The class is closed under isomorphism. -/
  of_iso {X Y : C} (e : X ≅ Y) : P X → P Y
  /-- The class is closed under binary biproducts. -/
  biprod {X Y : C} : P X → P Y → P (X ⊞ Y)
  /-- The functor is right exact on a short exact sequence that starts in the class. -/
  epi_map {S : ShortComplex C} : S.ShortExact → P S.X₁ → Epi (F.map S.g)
  /-- A quotient of an object of the class by another one is in the class. -/
  of_shortExact {S : ShortComplex C} : S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃

variable {F} {P : ObjectProperty C}

namespace IsAcyclicClass

/-- The sequence of cycles of an acyclic complex, in one degree, is short exact. -/
theorem shortExact_cycles {K : CochainComplex C ℤ} (hK : K.Acyclic) (n : ℤ) :
    (ShortComplex.mk (K.iCycles n) (K.toCycles n (n + 1))
      (by simp [← cancel_mono (K.iCycles (n + 1))])).ShortExact := by
  have : Epi (K.toCycles n (n + 1)) := by
    have h := hK (n + 1)
    rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)] at h
    rw [ShortComplex.exact_iff_epi_toCycles] at h
    let e := K.cyclesIsoSc' n (n + 1) (n + 1 + 1) (by simp) (by simp)
    have he : K.toCycles n (n + 1) ≫ e.hom = (K.sc' n (n + 1) (n + 1 + 1)).toCycles :=
      HomologicalComplex.toCycles_cyclesIsoSc'_hom ..
    rw [← Category.comp_id (K.toCycles n (n + 1)), ← e.hom_inv_id, reassoc_of% he]
    exact CategoryTheory.epi_comp' h inferInstance
  refine ⟨ShortComplex.exact_of_f_is_kernel _ ?_⟩
  exact KernelFork.IsLimit.ofι _ _
    (fun g hg ↦ K.liftCycles g (n + 1) (by simp) (by
      have := hg =≫ K.iCycles (n + 1)
      simpa using this))
    (fun g hg ↦ by simp)
    (fun g hg b hb ↦ by
      dsimp at hb
      simp [← cancel_mono (K.iCycles n), hb])

variable (hP : IsAcyclicClass F P)
include hP

omit [Abelian D] [F.Additive] in
/-- The cycles of a bounded below acyclic complex with terms in the class are in the class. -/
theorem cycles {K : CochainComplex C ℤ} (a : ℤ) [K.IsStrictlyGE a] (hK : K.Acyclic)
    (hX : ∀ n, P (K.X n)) (n : ℤ) : P (K.cycles n) := by
  rcases le_or_gt n (a - 1) with h | h
  · exact hP.of_isZero (IsZero.of_mono (K.iCycles n) (K.isZero_of_isStrictlyGE a n (by lia)))
  · obtain ⟨k, rfl⟩ := Int.le.dest h.le
    clear h
    induction k with
    | zero =>
      exact hP.of_isZero (IsZero.of_mono (K.iCycles _) (K.isZero_of_isStrictlyGE a _ (by lia)))
    | succ k ih =>
      have h := hP.of_shortExact (shortExact_cycles hK (a - 1 + k)) ih (hX _)
      rwa [Nat.cast_succ, ← add_assoc]

variable [PreservesFiniteLimits F]

/-- The functor carries an acyclic complex whose cycles are in the class to an acyclic complex. -/
theorem acyclic_map_of_cycles {K : CochainComplex C ℤ} (hK : K.Acyclic)
    (hZ : ∀ n, P (K.cycles n)) : ((F.mapHomologicalComplex _).obj K).Acyclic := by
  intro m
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, m = n + 1 := ⟨m - 1, by simp⟩
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)]
  have hepi : Epi (F.map (K.toCycles n (n + 1))) :=
    hP.epi_map (shortExact_cycles hK n) (hZ n)
  let T := ShortComplex.mk (K.iCycles (n + 1)) (K.d (n + 1) (n + 1 + 1)) (K.iCycles_d _ _)
  have hT : T.Exact := ShortComplex.exact_of_f_is_kernel _
    (K.cyclesIsKernel (n + 1) (n + 1 + 1) (by simp))
  have hFT : (T.map F).Exact := hT.map_of_mono_of_preservesKernel F (by dsimp [T]; infer_instance)
    inferInstance
  let φ : ((F.mapHomologicalComplex _).obj K).sc' n (n + 1) (n + 1 + 1) ⟶ T.map F :=
    { τ₁ := F.map (K.toCycles n (n + 1))
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by
        dsimp [T]
        erw [Category.comp_id, ← F.map_comp, K.toCycles_i]
        rfl
      comm₂₃ := by
        dsimp [T]
        erw [Category.id_comp, Category.comp_id]
        rfl }
  have : IsIso φ.τ₂ := IsIso.id _
  have : Mono φ.τ₃ := CategoryTheory.instMonoId _
  have : Epi φ.τ₁ := hepi
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 hFT

/-- The functor carries a bounded below acyclic complex with terms in the class to an acyclic
complex. -/
theorem acyclic_map {K : CochainComplex C ℤ} (a : ℤ) [K.IsStrictlyGE a] (hK : K.Acyclic)
    (hX : ∀ n, P (K.X n)) : ((F.mapHomologicalComplex _).obj K).Acyclic :=
  hP.acyclic_map_of_cycles hK (hP.cycles a hK hX)

/-- The functor carries a quasi-isomorphism between bounded below complexes with terms in the
class to a quasi-isomorphism. -/
theorem quasiIso_map {K L : CochainComplex C ℤ} (φ : K ⟶ L) [QuasiIso φ] (a b : ℤ)
    [K.IsStrictlyGE a] [L.IsStrictlyGE b] (hKX : ∀ n, P (K.X n)) (hLX : ∀ n, P (L.X n)) :
    QuasiIso ((F.mapHomologicalComplex _).map φ) := by
  have := CochainComplex.isStrictlyGE_mappingCone φ a b (min (a - 1) b)
  have hcone := hP.acyclic_map (min (a - 1) b) ((CochainComplex.quasiIso_iff_acyclic_mappingCone φ).1 inferInstance) (fun n ↦
    hP.of_iso (HomologicalComplex.homotopyCofiber.XIsoBiprod φ n (n + 1) rfl).symm
      (hP.biprod (hKX _) (hLX _)))
  exact (CochainComplex.quasiIso_iff_acyclic_mappingCone _).2 fun n ↦
    (hcone n).of_iso (CochainComplex.mappingCone.mapHomologicalComplexIso φ F)

variable [EnoughInjectives C] [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]

/-- The unit of the right derived functor is an isomorphism on a bounded below complex with
terms in the class. -/
theorem isIso_rightDerivedFunctorPlusUnit_app (K : CochainComplex.Plus C)
    (hKX : ∀ n, P (K.obj.X n)) :
    IsIso (F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj K)) := by
  obtain ⟨a, ha⟩ := K.property
  obtain ⟨L, hL, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective K a
  have : QuasiIso i.hom := hi
  have hI : ((InjectiveObject.ι C).mapCochainComplexPlus.obj L).obj.IsStrictlyGE a := by
    have := hL
    exact (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ _ _).2 this
  let I := (InjectiveObject.ι C).mapCochainComplexPlus.obj L
  have hI' : ∀ n, Injective (I.obj.X n) := fun n ↦ (L.obj.X n).property
  let q := (HomotopyCategory.Plus.quotient C).map i
  let η := F.rightDerivedFunctorPlusUnit
  have h1 : IsIso (η.app ((HomotopyCategory.Plus.quotient C).obj I)) :=
    inferInstanceAs (IsIso (η.app _))
  have hq : HomotopyCategory.Plus.quasiIso C q :=
    (HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 hi
  have h2 : IsIso ((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).map q) := by
    have : QuasiIso ((F.mapHomologicalComplex _).map i.hom) :=
      hP.quasiIso_map i.hom a a hKX (fun n ↦ hP.of_injective _)
    refine Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso D) _ ?_
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 this
  have h3 : IsIso ((DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus).map q) := by
    have := Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C) q hq
    dsimp
    infer_instance
  have := η.naturality q
  exact IsIso.of_isIso_fac_right this.symm

end IsAcyclicClass

end CategoryTheory.Functor
