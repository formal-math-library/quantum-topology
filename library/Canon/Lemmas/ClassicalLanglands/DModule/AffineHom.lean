/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.SimpleSections

/-!
# Maps of quasi-coherent D-modules over an affine open

Over an affine open `U` a map of quasi-coherent D-modules is the same as a linear map of their
sections on `U` over the operators on `U`.

## Main results

* `ClassicalLanglands.exists_overApp_eq`: every linear map of sections is induced.
* `ClassicalLanglands.hom_over_ext`: maps over `U` agreeing on the sections on `U` agree.
* `ClassicalLanglands.nonempty_iso_over_of_linearEquiv`: an isomorphism of sections gives one
  over `U`.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite TopologicalSpace

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} {U : X.left.Opens}

omit [CharZero k] in
/-- A power of a function cancels on opens inside its basic open subset. -/
theorem eq_of_pow_smul_eq (hU : IsAffineOpen U) (g : Γ(X.left, U)) {V : X.left.Opens}
    (hV : V ≤ X.left.basicOpen g) {i : ℕ} {x y : sectionsModule X M V}
    (h : mulOn X V (restrictSections X (hV.trans (X.left.basicOpen_le g)) g ^ i) • x =
      mulOn X V (restrictSections X (hV.trans (X.left.basicOpen_le g)) g ^ i) • y) : x = y := by
  obtain ⟨v, hv⟩ := exists_mul_pow_restrictSections_eq_one hU g i
  have hv' : restrictSections X hV v *
      restrictSections X (hV.trans (X.left.basicOpen_le g)) g ^ i = 1 := by
    rw [← restrictSections_restrictSections X (X.left.basicOpen_le g) hV g, ← map_pow,
      ← map_mul, hv, map_one]
  have := congrArg (mulOn X V (restrictSections X hV v) • ·) h
  simpa only [mulOn_smul_smul, hv', map_one, one_smul] using this

section Basic

variable (hU : IsAffineOpen U) (hM : isQuasicoherentDModule X M)
  (φ : sectionsModule X M U →ₗ[differentialOperatorsOn X U] sectionsModule X N U)
  (g : Γ(X.left, U))

/-- The value on a section over a basic open subset of the extension of a map of sections. -/
def IsBasicValue (m : sectionsModule X M (X.left.basicOpen g))
    (n : sectionsModule X N (X.left.basicOpen g)) : Prop :=
  ∀ (a : ℕ) (t : sectionsModule X M U), restrictModule X M (X.left.basicOpen_le g) t =
      mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ a) • m →
    restrictModule X N (X.left.basicOpen_le g) (φ t) =
      mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ a) • n

include hU hM in
omit [CharZero k] in
/-- If two sections agree on a basic open subset, so do their images. -/
theorem restrictModule_map_eq {t t' : sectionsModule X M U}
    (h : restrictModule X M (X.left.basicOpen_le g) t =
      restrictModule X M (X.left.basicOpen_le g) t') :
    restrictModule X N (X.left.basicOpen_le g) (φ t) =
      restrictModule X N (X.left.basicOpen_le g) (φ t') := by
  obtain ⟨j, hj⟩ := exists_pow_smul_eq_zero hM hU g (t - t') (by rw [map_sub, h, sub_self])
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  refine eq_of_pow_smul_eq hU g le_rfl (i := j) ?_
  rw [smul_zero, ← restrictModule_pow_smul, ← map_smul, hj, map_zero, map_zero]

include hU hM in
omit [CharZero k] in
/-- Two lifts of multiples of a section by powers of functions give proportional values. -/
theorem smul_pow_lift {g' : Γ(X.left, U)} (hV : X.left.basicOpen g' ≤ U)
    {m : sectionsModule X M (X.left.basicOpen g')} {n : sectionsModule X N (X.left.basicOpen g')}
    {a a' : ℕ} {t t' : sectionsModule X M U}
    (hm : restrictModule X M hV t = mulOn X _ (restrictSections X hV g ^ a) • m)
    (hn : restrictModule X N hV (φ t) = mulOn X _ (restrictSections X hV g ^ a) • n)
    (hm' : restrictModule X M hV t' = mulOn X _ (restrictSections X hV g' ^ a') • m) :
    mulOn X _ (restrictSections X hV g ^ a) • restrictModule X N hV (φ t') =
      mulOn X _ (restrictSections X hV g ^ a) •
        mulOn X _ (restrictSections X hV g' ^ a') • n := by
  have e1 : restrictModule X M hV (mulOn X U (g ^ a) • t') =
      restrictModule X M hV (mulOn X U (g' ^ a') • t) := by
    refine (restrictModule_pow_smul hV g a t').trans ?_
    refine (congrArg (_ • ·) hm').trans ?_
    refine ((mulOn_smul_smul _ _ _ _).trans ?_).trans (restrictModule_pow_smul hV g' a' t).symm
    refine (congrArg (fun c => mulOn X _ c • m) (mul_comm _ _)).trans ?_
    exact ((mulOn_smul_smul _ _ _ _).symm.trans (congrArg (_ • ·) hm.symm))
  have e2 := restrictModule_map_eq hU hM φ g' e1
  have e3 (f : Γ(X.left, U)) (i : ℕ) (z : sectionsModule X M U) :
      restrictModule X N hV (φ (mulOn X U (f ^ i) • z)) =
        mulOn X _ (restrictSections X hV f ^ i) • restrictModule X N hV (φ z) :=
    (congrArg (restrictModule X N hV) (φ.map_smul _ z)).trans (restrictModule_pow_smul hV f i _)
  refine (e3 g a t').symm.trans (e2.trans ((e3 g' a' t).trans ?_))
  refine (congrArg (_ • ·) hn).trans ((mulOn_smul_smul _ _ _ _).trans ?_)
  exact (congrArg (fun c => mulOn X _ c • n) (mul_comm _ _)).trans (mulOn_smul_smul _ _ _ _).symm

include hU hM in
omit [CharZero k] in
/-- One lift determines the value. -/
theorem isBasicValue_of_eq {m : sectionsModule X M (X.left.basicOpen g)}
    {n : sectionsModule X N (X.left.basicOpen g)} {a : ℕ} {t : sectionsModule X M U}
    (hm : restrictModule X M (X.left.basicOpen_le g) t =
      mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ a) • m)
    (hn : restrictModule X N (X.left.basicOpen_le g) (φ t) =
      mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ a) • n) :
    IsBasicValue φ g m n := by
  intro a' t' ht'
  refine eq_of_pow_smul_eq hU g le_rfl (i := a) ?_
  exact smul_pow_lift hU hM φ g (X.left.basicOpen_le g) hm hn ht'

include hU hM in
omit [CharZero k] in
/-- There is exactly one value. -/
theorem existsUnique_isBasicValue (m : sectionsModule X M (X.left.basicOpen g)) :
    ∃! n, IsBasicValue φ g m n := by
  obtain ⟨a, t, ht⟩ := exists_restrictModule_eq_pow_smul hM hU g m
  obtain ⟨v, hv⟩ := exists_mul_pow_restrictSections_eq_one hU g a
  refine ⟨mulOn X _ v • restrictModule X N (X.left.basicOpen_le g) (φ t),
    isBasicValue_of_eq hU hM φ g ht ?_, fun n hn => ?_⟩
  · rw [mulOn_smul_smul, mul_comm, hv, map_one, one_smul]
  · rw [hn a t ht, mulOn_smul_smul, hv, map_one, one_smul]

include hU hM in
omit [CharZero k] in
/-- Values restrict to smaller basic open subsets. -/
theorem isBasicValue_restrictModule {g' : Γ(X.left, U)}
    (h : X.left.basicOpen g' ≤ X.left.basicOpen g) {m : sectionsModule X M (X.left.basicOpen g)}
    {n : sectionsModule X N (X.left.basicOpen g)} (hn : IsBasicValue φ g m n) :
    IsBasicValue φ g' (restrictModule X M h m) (restrictModule X N h n) := by
  intro a' t' ht'
  obtain ⟨a, t, ht⟩ := exists_restrictModule_eq_pow_smul hM hU g m
  have hm' : restrictModule X M (X.left.basicOpen_le g') t =
      mulOn X _ (restrictSections X (h.trans (X.left.basicOpen_le g)) g ^ a) •
        restrictModule X M h m := by
    rw [← restrictModule_restrictModule (X.left.basicOpen_le g) h, ht, restrictModule_smul,
      restrictOperators_mulOn, map_pow, restrictSections_restrictSections]
  have hn' : restrictModule X N (X.left.basicOpen_le g') (φ t) =
      mulOn X _ (restrictSections X (h.trans (X.left.basicOpen_le g)) g ^ a) •
        restrictModule X N h n := by
    rw [← restrictModule_restrictModule (X.left.basicOpen_le g) h, hn a t ht, restrictModule_smul,
      restrictOperators_mulOn, map_pow, restrictSections_restrictSections]
  refine eq_of_pow_smul_eq hU g h (i := a) ?_
  exact smul_pow_lift hU hM φ g (X.left.basicOpen_le g') hm' hn' ht'

include hU hM in
/-- Values are linear over the operators. -/
theorem isBasicValue_smul [Smooth X.hom] (P : differentialOperatorsOn X (X.left.basicOpen g))
    {m : sectionsModule X M (X.left.basicOpen g)} {n : sectionsModule X N (X.left.basicOpen g)}
    (hn : IsBasicValue φ g m n) : IsBasicValue φ g (P • m) (P • n) := by
  obtain ⟨a, t, ht⟩ := exists_restrictModule_eq_pow_smul hM hU g m
  obtain ⟨l, Q, hQ⟩ := exists_restrictOperators_mul_eq hU g P a
  refine isBasicValue_of_eq hU hM φ g (a := l) (t := Q • t) ?_ ?_
  · rw [restrictModule_smul, ht, ← mul_smul, hQ, mul_smul]
  · rw [map_smul, restrictModule_smul, hn a t ht, ← mul_smul, hQ, mul_smul]

end Basic

section Value

variable (φ : sectionsModule X M U →ₗ[differentialOperatorsOn X U] sectionsModule X N U)

/-- The value on a section over an open inside `U` of the extension of a map of sections. -/
def IsValue {V : X.left.Opens} (m : sectionsModule X M V) (n : sectionsModule X N V) : Prop :=
  ∀ (g : Γ(X.left, U)) (h : X.left.basicOpen g ≤ V),
    IsBasicValue φ g (restrictModule X M h m) (restrictModule X N h n)

omit [CharZero k] in
/-- Values restrict. -/
theorem IsValue.restrictModule {V V' : X.left.Opens} (h : V' ≤ V) {m : sectionsModule X M V}
    {n : sectionsModule X N V} (hn : IsValue φ m n) :
    IsValue φ (DerivedGeometry.restrictModule X M h m)
      (DerivedGeometry.restrictModule X N h n) := by
  intro g hg
  rw [restrictModule_restrictModule, restrictModule_restrictModule]
  exact hn g (hg.trans h)

variable (hU : IsAffineOpen U) (hM : isQuasicoherentDModule X M)

include hU hM in
omit [CharZero k] in
/-- There is exactly one value. -/
theorem existsUnique_isValue {V : X.left.Opens} (hV : V ≤ U) (m : sectionsModule X M V) :
    ∃! n, IsValue φ m n := by
  choose val hval huniq using fun i : {g : Γ(X.left, U) // X.left.basicOpen g ≤ V} =>
    existsUnique_isBasicValue hU hM φ i.1 (restrictModule X M i.2 m)
  have hcover :
      V ≤ ⨆ i : {g : Γ(X.left, U) // X.left.basicOpen g ≤ V}, X.left.basicOpen i.1 := by
    intro x hx
    obtain ⟨g, hg, hxg⟩ := hU.exists_basicOpen_le (V := V) ⟨x, hx⟩ (hV hx)
    exact Opens.mem_iSup.2 ⟨⟨g, hg⟩, hxg⟩
  have hcompat (i j : {g : Γ(X.left, U) // X.left.basicOpen g ≤ V}) :
      restrictModule X N (inf_le_left : X.left.basicOpen i.1 ⊓ X.left.basicOpen j.1 ≤ _)
          (val i) =
        restrictModule X N (inf_le_right : X.left.basicOpen i.1 ⊓ X.left.basicOpen j.1 ≤ _)
          (val j) := by
    have hl : X.left.basicOpen (i.1 * j.1) ≤ X.left.basicOpen i.1 :=
      (X.left.basicOpen_mul _ _).le.trans inf_le_left
    have hr : X.left.basicOpen (i.1 * j.1) ≤ X.left.basicOpen j.1 :=
      (X.left.basicOpen_mul _ _).le.trans inf_le_right
    have hi := isBasicValue_restrictModule hU hM φ i.1 hl (hval i)
    have hj := isBasicValue_restrictModule hU hM φ j.1 hr (hval j)
    rw [restrictModule_restrictModule] at hi hj
    have := (existsUnique_isBasicValue hU hM φ (i.1 * j.1) _).unique hi hj
    refine Scheme.Modules.res_injective_of_le (M := (forgetAction X).obj N)
      (X.left.basicOpen_mul i.1 j.1).le (X.left.basicOpen_mul i.1 j.1).ge ?_
    change restrictModule X N _ (restrictModule X N _ _) =
      restrictModule X N _ (restrictModule X N _ _)
    rw [restrictModule_restrictModule, restrictModule_restrictModule]
    exact this
  obtain ⟨n, hn, hnuniq⟩ := (SheafOfModules.abSheaf N).existsUnique_gluing' _ V
    (fun i : {g : Γ(X.left, U) // X.left.basicOpen g ≤ V} => homOfLE i.2) hcover val
    (fun i j => hcompat i j)
  refine ⟨n, fun g h => ?_, fun n' hn' => hnuniq n' fun i => huniq i _ (hn' i.1 i.2)⟩
  rw [show restrictModule X N h n = val ⟨g, h⟩ from hn ⟨g, h⟩]
  exact hval ⟨g, h⟩

/-- The component on an open inside `U` of the extension of a map of sections. -/
def value {V : X.left.Opens} (hV : V ≤ U) (m : sectionsModule X M V) : sectionsModule X N V :=
  (existsUnique_isValue φ hU hM hV m).choose

omit [CharZero k] in
theorem isValue_value {V : X.left.Opens} (hV : V ≤ U) (m : sectionsModule X M V) :
    IsValue φ m (value φ hU hM hV m) :=
  (existsUnique_isValue φ hU hM hV m).choose_spec.1

omit [CharZero k] in
theorem value_eq {V : X.left.Opens} (hV : V ≤ U) {m : sectionsModule X M V}
    {n : sectionsModule X N V} (h : IsValue φ m n) : value φ hU hM hV m = n :=
  (existsUnique_isValue φ hU hM hV m).unique (isValue_value φ hU hM hV m) h

omit [CharZero k] in
theorem value_add {V : X.left.Opens} (hV : V ≤ U) (m m' : sectionsModule X M V) :
    value φ hU hM hV (m + m') = value φ hU hM hV m + value φ hU hM hV m' := by
  refine value_eq φ hU hM hV fun g hg => ?_
  obtain ⟨a, t, ht⟩ := exists_restrictModule_eq_pow_smul hM hU g (restrictModule X M hg m)
  obtain ⟨a', t', ht'⟩ := exists_restrictModule_eq_pow_smul hM hU g (restrictModule X M hg m')
  rw [map_add, map_add]
  refine isBasicValue_of_eq hU hM φ g (restrictModule_add_pow_smul g a a' t t' _ _ ht ht') ?_
  rw [map_add φ, map_smul, map_smul]
  exact restrictModule_add_pow_smul g a a' _ _ _ _ (isValue_value φ hU hM hV m g hg a t ht)
    (isValue_value φ hU hM hV m' g hg a' t' ht')

theorem value_smul [Smooth X.hom] {V : X.left.Opens} (hV : V ≤ U)
    (P : differentialOperatorsOn X V) (m : sectionsModule X M V) :
    value φ hU hM hV (P • m) = P • value φ hU hM hV m := by
  refine value_eq φ hU hM hV fun g hg => ?_
  rw [restrictModule_smul, restrictModule_smul]
  exact isBasicValue_smul hU hM φ g _ (isValue_value φ hU hM hV m g hg)

/-- The map over `U` given by a map of sections. -/
def overHomOfSections [Smooth X.hom] : M.over U ⟶ N.over U :=
  ⟨PresheafOfModules.homMk
    { app := fun T => AddCommGrpCat.ofHom
        (AddMonoidHom.mk' (value φ hU hM (leOfHom T.unop.hom)) (value_add φ hU hM _))
      naturality := fun T T' f => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m =>
        value_eq φ hU hM (leOfHom T'.unop.hom)
          ((isValue_value φ hU hM (leOfHom T.unop.hom) m).restrictModule φ f.unop.left.le)) }
    fun T P m => value_smul φ hU hM (leOfHom T.unop.hom) P m⟩

theorem overApp_overHomOfSections [Smooth X.hom] (m : sectionsModule X M U) :
    SheafOfModules.overApp (overHomOfSections φ hU hM) le_rfl m = φ m := by
  refine value_eq φ hU hM le_rfl fun g hg => ?_
  refine isBasicValue_of_eq hU hM φ g (a := 0) (t := m) ?_ ?_ <;> rw [pow_zero, map_one, one_smul]

end Value

variable [Smooth X.hom] (hU : IsAffineOpen U) (hM : isQuasicoherentDModule X M)

include hU hM in
/-- A linear map of sections on an affine open is induced by a map over the open. -/
theorem exists_overApp_eq
    (φ : sectionsModule X M U →ₗ[differentialOperatorsOn X U] sectionsModule X N U) :
    ∃ s : M.over U ⟶ N.over U, ∀ m, SheafOfModules.overApp s le_rfl m = φ m :=
  ⟨overHomOfSections φ hU hM, overApp_overHomOfSections φ hU hM⟩

include hU hM in
omit [CharZero k] [Smooth X.hom] in
/-- Maps over an affine open agreeing on the sections there agree. -/
theorem hom_over_ext {s s' : M.over U ⟶ N.over U}
    (h : ∀ m, SheafOfModules.overApp s le_rfl m = SheafOfModules.overApp s' le_rfl m) :
    s = s' := by
  let φ : sectionsModule X M U →ₗ[differentialOperatorsOn X U] sectionsModule X N U :=
    { toFun := SheafOfModules.overApp s (le_refl U)
      map_add' := SheafOfModules.overApp_add s (le_refl U)
      map_smul' := SheafOfModules.overApp_smul s (le_refl U) }
  have key (σ : M.over U ⟶ N.over U) (hσ : ∀ m, SheafOfModules.overApp σ le_rfl m = φ m)
      {V : X.left.Opens} (hV : V ≤ U) (m : sectionsModule X M V) :
      SheafOfModules.overApp σ hV m = value φ hU hM hV m := by
    refine (value_eq φ hU hM hV fun g hg a t ht => ?_).symm
    have h1 := SheafOfModules.overApp_map σ le_rfl (X.left.basicOpen_le g)
      (X.left.basicOpen_le g) t
    rw [hσ] at h1
    refine h1.trans ((congrArg (SheafOfModules.overApp σ _) ht).trans ?_)
    refine (SheafOfModules.overApp_smul σ _ _ _).trans (congrArg (_ • ·) ?_)
    exact (SheafOfModules.overApp_map σ hV (X.left.basicOpen_le g) hg m).symm
  ext ⟨T⟩ m
  exact (key s (fun _ => rfl) (leOfHom T.hom) m).trans
    (key s' (fun m => (h m).symm) (leOfHom T.hom) m).symm

include hU hM in
/-- Quasi-coherent modules with isomorphic sections on an affine open are isomorphic over it. -/
theorem nonempty_iso_over_of_linearEquiv (hN : isQuasicoherentDModule X N)
    (e : sectionsModule X M U ≃ₗ[differentialOperatorsOn X U] sectionsModule X N U) :
    Nonempty (M.over U ≅ N.over U) := by
  refine ⟨⟨overHomOfSections e.toLinearMap hU hM, overHomOfSections e.symm.toLinearMap hU hN,
    hom_over_ext hU hM fun m => ?_, hom_over_ext hU hN fun m => ?_⟩⟩
  · exact ((congrArg (SheafOfModules.overApp _ le_rfl)
      (overApp_overHomOfSections e.toLinearMap hU hM m)).trans
        (overApp_overHomOfSections e.symm.toLinearMap hU hN _)).trans (e.symm_apply_apply m)
  · exact ((congrArg (SheafOfModules.overApp _ le_rfl)
      (overApp_overHomOfSections e.symm.toLinearMap hU hN m)).trans
        (overApp_overHomOfSections e.toLinearMap hU hM _)).trans (e.apply_symm_apply m)

end ClassicalLanglands
