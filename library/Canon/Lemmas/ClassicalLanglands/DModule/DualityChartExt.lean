import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.LocalizingCokernel
import Canon.Lemmas.ClassicalLanglands.DModule.DualityChartHom
import Canon.Lemmas.RingTheory.Filtered.DualExtSequence
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-!
# The cohomology of the dual of a coherent module on a chart

On a chart with `m` coordinates the sections in degree `j - m` of the cohomology of the dual of a
coherent module are the extensions of degree `j` of its sections by the operators, the operators
acting through the transposition, and this cohomology localises on the chart.

## Main results

* `ClassicalLanglands.exists_chartDual_dualExt_equiv`
* `ClassicalLanglands.exists_homology_duality_dualExt_equiv`
-/

universe w u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry Opposite
  LanglandsStatement SheafOfModules FilteredAlgebra

namespace FilteredAlgebra

variable {D : Type u} [Ring D] [HasExt.{u} (ModuleCat.{u} D)]

/-- The extensions of degree `0` as maps, additively. -/
def dualExtZeroAddEquiv (M : ModuleCat.{u} D) : DualExt.{u} M 0 ≃+ (M →ₗ[D] D) :=
  (dualExtZeroEquiv M).symm.toAddEquiv

theorem dualExtZeroAddEquiv_smul {M : ModuleCat.{u} D} (a : Dᵐᵒᵖ) (x : DualExt.{u} M 0) :
    dualExtZeroAddEquiv M (a • x) = a • dualExtZeroAddEquiv M x :=
  (dualExtZeroEquiv M).symm.map_smul a x

theorem dualExtZeroAddEquiv_map {M N : ModuleCat.{u} D} (f : M ⟶ N) (x : DualExt.{u} N 0) :
    dualExtZeroAddEquiv M (dualExtMap f 0 x) = (dualExtZeroAddEquiv N x).comp f.hom := by
  obtain ⟨φ, rfl⟩ := (dualExtZeroEquiv N).surjective x
  rw [dualExtMap_dualExtZeroEquiv]
  exact ((dualExtZeroEquiv M).symm_apply_apply _).trans
    (congrArg (LinearMap.comp · f.hom) ((dualExtZeroEquiv N).symm_apply_apply φ)).symm

end FilteredAlgebra

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing Abelian.hasFiniteBiproducts
attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing SubmonoidClass.instPow
  OneMemClass.one ZeroMemClass.zero AddSubgroupClass.sub

/-- Two surjections with corresponding kernels have corresponding targets. -/
theorem exists_bijective_cokernel {A₁ B₁ C₁ A₂ B₂ C₂ : Type*} [AddCommGroup A₁] [AddCommGroup B₁]
    [AddCommGroup C₁] [AddCommGroup A₂] [AddCommGroup B₂] [AddCommGroup C₂] {f₁ : A₁ →+ B₁}
    {g₁ : B₁ →+ C₁} {f₂ : A₂ →+ B₂} {g₂ : B₂ →+ C₂} (hg₁ : Function.Surjective g₁)
    (h₁ : Function.Exact f₁ g₁) (hg₂ : Function.Surjective g₂) (h₂ : Function.Exact f₂ g₂)
    (E : B₁ →+ B₂) (hE : Function.Bijective E)
    (hr : ∀ y, (∃ x, f₂ x = E y) ↔ ∃ x, f₁ x = y) :
    ∃ E' : C₁ →+ C₂, Function.Bijective E' ∧ ∀ x, E' (g₁ x) = g₂ (E x) := by
  have key : ∀ x x', g₁ x = g₁ x' ↔ g₂ (E x) = g₂ (E x') := fun x x' => by
    rw [← sub_eq_zero, ← map_sub, ← sub_eq_zero (a := g₂ (E x)), ← map_sub g₂, ← map_sub E]
    exact (h₁ _).trans ((hr _).symm.trans (h₂ _).symm)
  let F : C₁ → C₂ := fun c => g₂ (E (Function.surjInv hg₁ c))
  have hF : ∀ x, F (g₁ x) = g₂ (E x) := fun x =>
    (key _ _).1 (Function.surjInv_eq hg₁ _)
  refine ⟨AddMonoidHom.mk' F fun a b => ?_, ⟨fun a b h => ?_, fun z => ?_⟩, hF⟩
  · obtain ⟨a, rfl⟩ := hg₁ a
    obtain ⟨b, rfl⟩ := hg₁ b
    rw [← map_add, hF, hF, hF, map_add, map_add]
  · obtain ⟨a, rfl⟩ := hg₁ a
    obtain ⟨b, rfl⟩ := hg₁ b
    exact (key a b).2 ((hF a).symm.trans (h.trans (hF b)))
  · obtain ⟨y, rfl⟩ := hg₂ z
    obtain ⟨x, rfl⟩ := hE.2 y
    exact ⟨g₁ x, hF x⟩

/-- Corresponding ranges when both maps vanish. -/
theorem exists_eq_iff_of_eq_zero {A₁ B₁ A₂ B₂ : Type*} [AddCommGroup A₁] [AddCommGroup B₁]
    [AddCommGroup A₂] [AddCommGroup B₂] (hA : ∀ x : A₁, x = 0) (f₂ : A₂ →+ B₂)
    (h₂ : ∀ z, f₂ z = 0) (f₁ : A₁ →+ B₁) (E : B₁ →+ B₂) (hE : Function.Injective E) (y : B₁) :
    (∃ z, f₂ z = E y) ↔ ∃ x, f₁ x = y := by
  refine ⟨fun ⟨z, h⟩ => ⟨0, (map_zero f₁).trans (hE ?_).symm⟩, fun ⟨x, h⟩ => ⟨0, ?_⟩⟩
  · rw [map_zero, ← h, h₂]
  · rw [map_zero, ← h, hA x, map_zero, map_zero]

section Chart

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {U : X.left.Opens} {m : ℕ} (hU : IsAffineOpen U)
  (c : CoordinateSystem k Γ(X.left, U) (Fin m))
  [HasExt.{u} (ModuleCat.{u} (differentialOperatorsOn X U))]

variable (U) in
/-- A map of modules on the sections over an open. -/
def chartSectionsHom {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : M ⟶ N) :
    dSections M U ⟶ dSections N U :=
  ModuleCat.ofHom (sectionsMapLinear f U)

/-- An extension class gives the section of the dual through a bijection semilinear along the
transposition. -/
def IsSemilinearBijection {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {j : ℕ}
    {A : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (E : DualExt.{u} (dSections M U) j →+ sectionsModule X A U) : Prop :=
  Function.Bijective E ∧
    ∀ P x, E ((differentialFrameOn X hU c).transposeEquiv P • x) = P • E x

variable (hn : U ≤ dimensionLocus X m) [IsNoetherianRing (differentialOperatorsOn X U)]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- In degree zero the sections of the dual are the maps to the operators. -/
def lowestDualEquiv (hM : IsChartModule U M) :
    DualExt.{u} (dSections M U) 0 ≃+
      sectionsModule X ((chartDual X U (-(m : ℤ))).obj (op M)) U :=
  (dualExtZeroAddEquiv (dSections M U)).trans
    (AddEquiv.ofBijective (AddMonoidHom.mk' (chartDualEval hU c hn) (chartDualEval_add hU c hn))
      (bijective_chartDualEval hU c hn hM)).symm

theorem chartDualEval_lowestDualEquiv (hM : IsChartModule U M)
    (x : DualExt.{u} (dSections M U) 0) :
    chartDualEval hU c hn (lowestDualEquiv hU c hn hM x) =
      dualExtZeroAddEquiv (dSections M U) x :=
  (AddEquiv.ofBijective (AddMonoidHom.mk' (chartDualEval hU c hn) (chartDualEval_add hU c hn))
    (bijective_chartDualEval hU c hn hM)).apply_symm_apply _

theorem isSemilinearBijection_lowestDualEquiv (hM : IsChartModule U M) :
    IsSemilinearBijection hU c (lowestDualEquiv hU c hn hM).toAddMonoidHom := by
  refine ⟨(lowestDualEquiv hU c hn hM).bijective, fun P x => ?_⟩
  refine (bijective_chartDualEval hU c hn hM).1 ?_
  refine (chartDualEval_lowestDualEquiv hU c hn hM _).trans ?_
  refine (dualExtZeroAddEquiv_smul _ x).trans ?_
  refine Eq.trans ?_ (chartDualEval_smul hU c hn P _).symm
  exact congrArg _ (chartDualEval_lowestDualEquiv hU c hn hM x).symm

/-- The identification in degree zero is natural. -/
theorem lowestDualEquiv_map {N : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : M ⟶ N)
    (hM : IsChartModule U M) (hN : IsChartModule U N) (x : DualExt.{u} (dSections N U) 0) :
    lowestDualEquiv hU c hn hM
        (dualExtMap (chartSectionsHom U f) 0 x) =
      sectionsMapLinear ((chartDual X U (-(m : ℤ))).map f.op) U
        (lowestDualEquiv hU c hn hN x) := by
  refine (bijective_chartDualEval hU c hn hM).1 ?_
  refine (chartDualEval_lowestDualEquiv hU c hn hM _).trans
    (Eq.trans ?_ (chartDualEval_map hU c hn f _).symm)
  refine Eq.trans ?_
    (congrArg (LinearMap.comp · _) (chartDualEval_lowestDualEquiv hU c hn hN x).symm)
  exact dualExtZeroAddEquiv_map _ x

omit [CharZero k] [Smooth X.hom] [HasExt.{u} (ModuleCat.{u} (differentialOperatorsOn X U))]
  [IsNoetherianRing (differentialOperatorsOn X U)] in
/-- The sections of a presentation form a short exact sequence. -/
theorem exists_shortExact_sections {P : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (p : P ⟶ M) (hp : Function.Surjective (sectionsMapLinear p U)) :
    ∃ w, (ShortComplex.mk (X₁ := dSections (kernel p) U) (X₂ := dSections P U)
      (X₃ := dSections M U) (chartSectionsHom U (kernel.ι p))
      (chartSectionsHom U p) w).ShortExact := by
  refine ⟨ModuleCat.hom_ext (LinearMap.ext fun y => sectionsMapLinear_kernel_condition p U y),
    ShortComplex.ShortExact.mk' ?_
      ((ModuleCat.mono_iff_injective _).2 (injective_sectionsMapLinear_kernel_ι p U))
      ((ModuleCat.epi_iff_surjective _).2 hp)⟩
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 fun x =>
    ⟨exists_sectionsMapLinear_kernel_ι_eq p U x, by
      rintro ⟨y, rfl⟩
      exact sectionsMapLinear_kernel_condition p U y⟩

omit [CharZero k] [Smooth X.hom] [HasExt.{u} (ModuleCat.{u} (differentialOperatorsOn X U))]
  [IsNoetherianRing (differentialOperatorsOn X U)] in
/-- The sections on a chart of a right exact sequence of modules localising there. -/
theorem exact_sections_of_epi (hU : IsAffineOpen U)
    {A B C : SheafOfModules.{u} (differentialOperatorSheaf X)} (a : A ⟶ B) (b : B ⟶ C)
    (w : a ≫ b = 0) (h : (ShortComplex.mk a b w).Exact) [Epi b]
    (hA : ((forgetAction X).obj A).IsLocalizingOn U)
    (hB : ((forgetAction X).obj B).IsLocalizingOn U) :
    Function.Exact (sectionsMapLinear a U) (sectionsMapLinear b U) ∧
      Function.Surjective (sectionsMapLinear b U) ∧
        ((forgetAction X).obj C).IsLocalizingOn U := by
  let S := (ShortComplex.mk a b w).map (forgetAction X)
  have : Epi S.g := (forgetAction X).map_epi b
  have hS : S.Exact := h.map (forgetAction X)
  obtain ⟨h₁, h₂⟩ := Scheme.Modules.IsLocalizingOn.exact_sections hU hS hA hB hU le_rfl
  exact ⟨h₁, h₂, Scheme.Modules.IsLocalizingOn.cokernel hU hS hA hB⟩

omit [IsNoetherianRing (differentialOperatorsOn X U)] in
/-- The step up one degree along a presentation. -/
theorem exists_step {P : SheafOfModules.{u} (differentialOperatorSheaf X)} (p : P ⟶ M)
    (hp : Function.Surjective (sectionsMapLinear p U)) [Projective (dSections P U)]
    (hpe : ∀ x ∈ U, Epi ((stalkAb _ x).map p)) (j : ℕ) (i i' : ℤ) (hi : i + 1 = i')
    (hzero : IsZero ((chartDual X U i').obj (op P)))
    (hP : ((forgetAction X).obj ((chartDual X U i).obj (op P))).IsLocalizingOn U)
    (hK : ((forgetAction X).obj ((chartDual X U i).obj (op (kernel p)))).IsLocalizingOn U)
    (E : DualExt.{u} (dSections (kernel p) U) j →+
      sectionsModule X ((chartDual X U i).obj (op (kernel p))) U)
    (hE : IsSemilinearBijection hU c E)
    (hr : ∀ y, (∃ z, sectionsMapLinear ((chartDual X U i).map (kernel.ι p).op) U z = E y) ↔
      ∃ x : DualExt.{u} (dSections P U) j, dualExtMap (chartSectionsHom U (kernel.ι p)) j x = y) :
    ((forgetAction X).obj ((chartDual X U i').obj (op M))).IsLocalizingOn U ∧
      ∃ E' : DualExt.{u} (dSections M U) (j + 1) →+
        sectionsModule X ((chartDual X U i').obj (op M)) U, IsSemilinearBijection hU c E' := by
  obtain ⟨w, hS⟩ := exists_shortExact_sections p hp
  obtain ⟨-, δ, w₁, w₂, h₁, h₂⟩ := exists_chartDual_kernel_sequence p hpe i i' hi
  have : Epi δ := h₂.epi_f (hzero.eq_of_tgt _ _)
  obtain ⟨hex, hsurj, hloc⟩ := exact_sections_of_epi hU _ δ w₁ h₁ hP hK
  refine ⟨hloc, ?_⟩
  let g := dualExtDelta.{u} hS (add_comm 1 j)
  have hg : Function.Surjective g := dualExtDelta_surjective hS (add_comm 1 j)
    (Abelian.Ext.subsingleton_of_projective (dSections P U) _ j)
  obtain ⟨E', hE', hE'g⟩ := exists_bijective_cokernel
    (f₁ := (dualExtMap (chartSectionsHom U (kernel.ι p)) j).toAddMonoidHom)
    (g₁ := g.toAddMonoidHom)
    (f₂ := (sectionsMapLinear ((chartDual X U i).map (kernel.ι p).op) U).toAddMonoidHom)
    (g₂ := (sectionsMapLinear δ U).toAddMonoidHom)
    hg (dualExtMap_delta_exact hS (add_comm 1 j)) hsurj hex E hE.1 hr
  refine ⟨E', hE', fun Q x => ?_⟩
  obtain ⟨y, rfl⟩ := hg x
  refine ((congrArg E' (g.map_smul _ y).symm).trans (hE'g _)).trans ?_
  refine (congrArg (sectionsMapLinear δ U) (hE.2 Q y)).trans ?_
  exact ((sectionsMapLinear δ U).map_smul Q _).trans (congrArg (Q • ·) (hE'g y).symm)

omit [CharZero k] [Smooth X.hom] [HasExt.{u} (ModuleCat.{u} (differentialOperatorsOn X U))]
  [IsNoetherianRing (differentialOperatorsOn X U)] in
theorem sectionsMapLinear_zero_apply {A B : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (z : sectionsModule X A U) : sectionsMapLinear (0 : A ⟶ B) U z = 0 :=
  rfl

omit [IsNoetherianRing (differentialOperatorsOn X U)] in
/-- In positive degrees the maps from the free term of a presentation vanish on both sides. -/
theorem range_iff_of_pos {P : SheafOfModules.{u} (differentialOperatorSheaf X)} (p : P ⟶ M)
    [Projective (dSections P U)] {j : ℕ} (hj : 0 < j) {i : ℤ}
    (hz : IsZero ((chartDual X U i).obj (op P)))
    (E : DualExt.{u} (dSections (kernel p) U) j →+
      sectionsModule X ((chartDual X U i).obj (op (kernel p))) U) (hE : Function.Injective E)
    (y : DualExt.{u} (dSections (kernel p) U) j) :
    (∃ z, sectionsMapLinear ((chartDual X U i).map (kernel.ι p).op) U z = E y) ↔
      ∃ x : DualExt.{u} (dSections P U) j,
        dualExtMap (chartSectionsHom U (kernel.ι p)) j x = y := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  exact exists_eq_iff_of_eq_zero (fun x => Abelian.Ext.eq_zero_of_projective x)
    (sectionsMapLinear ((chartDual X U i).map (kernel.ι p).op) U).toAddMonoidHom
    (fun z => (congrArg (fun q : _ ⟶ _ => sectionsMapLinear q U z)
      (hz.eq_of_src ((chartDual X U i).map (kernel.ι p).op) 0)).trans
        (sectionsMapLinear_zero_apply z))
    (dualExtMap (chartSectionsHom U (kernel.ι p)) (j + 1)).toAddMonoidHom E hE y

include hn in
/-- **The sections of the cohomology of the dual of a chart module are extensions.** -/
theorem exists_chartDual_dualExt_equiv_aux : ∀ (j : ℕ)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)), IsChartModule U M →
    ((forgetAction X).obj ((chartDual X U ((j : ℤ) - m)).obj (op M))).IsLocalizingOn U ∧
      ∃ E : DualExt.{u} (dSections M U) j →+
        sectionsModule X ((chartDual X U ((j : ℤ) - m)).obj (op M)) U,
        IsSemilinearBijection hU c E
  | 0, M, hM => by
    rw [show ((0 : ℕ) : ℤ) - m = -(m : ℤ) by omega]
    exact ⟨isLocalizingOn_chartDual_lowest hU c hn hM,
      _, isSemilinearBijection_lowestDualEquiv hU c hn hM⟩
  | j + 1, M, hM => by
    obtain ⟨l, p, hK, hp, hpe⟩ := exists_chart_presentation hU hM
    have hP : IsChartModule U (sumFreeOn (X := X) U l) :=
      ⟨isLocalizingOn_sumFreeOn U hU, finite_sections_sumFreeOn U⟩
    have hproj : Projective (dSections (sumFreeOn U l) U) := projective_sectionsAt_sumFreeOn U
    have hzero := isZero_chartDual_sumFreeOn (U := U) hn
      (i := ((j + 1 : ℕ) : ℤ) - m) (by omega) l
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have hm : -(m : ℤ) + 1 = ((0 + 1 : ℕ) : ℤ) - m := by omega
      refine exists_step hU c p hp hpe 0 (-(m : ℤ)) _ hm hzero
        (isLocalizingOn_chartDual_lowest hU c hn hP) (isLocalizingOn_chartDual_lowest hU c hn hK)
        _ (isSemilinearBijection_lowestDualEquiv hU c hn hK) fun y => ⟨?_, ?_⟩
      · rintro ⟨z, hz⟩
        obtain ⟨x, rfl⟩ := (lowestDualEquiv hU c hn hP).surjective z
        exact ⟨x, (lowestDualEquiv hU c hn hK).injective
          ((lowestDualEquiv_map hU c hn (kernel.ι p) hK hP x).trans hz)⟩
      · rintro ⟨x, rfl⟩
        exact ⟨_, (lowestDualEquiv_map hU c hn (kernel.ι p) hK hP x).symm⟩
    · obtain ⟨hlP, -⟩ := exists_chartDual_dualExt_equiv_aux j _ hP
      obtain ⟨hlK, E, hE⟩ := exists_chartDual_dualExt_equiv_aux j _ hK
      exact exists_step hU c p hp hpe j _ _ (by omega) hzero hlP hlK E hE
        (range_iff_of_pos p hj
          (isZero_chartDual_sumFreeOn (U := U) hn (by omega) l) E hE.1.1)

end Chart

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {U : X.left.Opens} {m : ℕ} (hU : IsAffineOpen U)
  (c : CoordinateSystem k Γ(X.left, U) (Fin m))
  [HasExt.{u} (ModuleCat.{u} (differentialOperatorsOn X U))]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- **The cohomology of the dual of a chart module is given by extensions.** -/
theorem exists_chartDual_dualExt_equiv (hM : IsChartModule U M) (j : ℕ) :
    ((forgetAction X).obj ((chartDual X U ((j : ℤ) - m)).obj (op M))).IsLocalizingOn U ∧
      ∃ E : DualExt.{u} (dSections M U) j →+
        sectionsModule X ((chartDual X U ((j : ℤ) - m)).obj (op M)) U,
        IsSemilinearBijection hU c E :=
  haveI : Algebra.Smooth k Γ(X.left, U) := smooth_sections (k := k) (X := X) hU
  haveI := finiteType_sections (X := X) hU
  haveI := isNoetherianRing_sections (X := X) hU
  haveI := isNoetherianRing_differentialOperatorsOn U hU c
  exists_chartDual_dualExt_equiv_aux hU c (le_dimensionLocus_of_coordinateSystem hU c) j M hM

omit [CharZero k] [Smooth X.hom] [HasExt.{u} (ModuleCat.{u} (differentialOperatorsOn X U))] in
/-- Inside the open a sheaf has the sections of its part supported there. -/
theorem bijective_app_sectionsSupportedInι {V : X.left.Opens} (hV : V ≤ U)
    (N : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Function.Bijective ((sectionsSupportedInι N U).val.app (op V)) :=
  ⟨fun _ _ h => Subtype.ext h, fun t => ⟨⟨t, fun _ hx hxU => absurd (hV hx) hxU⟩, rfl⟩⟩

omit [Smooth X.hom] in
/-- A map bijective on the sections over the open keeps semilinear bijections. -/
theorem IsSemilinearBijection.transfer
    {A B : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : A ⟶ B)
    (hf : Function.Bijective (f.val.app (op U))) {j : ℕ}
    {E : DualExt.{u} (dSections M U) j →+ sectionsModule X A U}
    (hE : IsSemilinearBijection hU c E) :
    IsSemilinearBijection hU c ((sectionsMapLinear f U).toAddMonoidHom.comp E) :=
  ⟨hf.comp hE.1, fun P x => (congrArg (sectionsMapLinear f U) (hE.2 P x)).trans
    ((sectionsMapLinear f U).map_smul P (E x))⟩

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **The cohomology of the dual of a coherent module on a chart** localises there, and its
sections in degree `j - m` are the extensions of degree `j` by the operators, on which operators
act through the transposition. -/
theorem exists_homology_duality_dualExt_equiv (hM : IsCoherentDModule M) (j : ℕ) :
    ((forgetAction X).obj ((DerivedCategory.homologyFunctor _ ((j : ℤ) - m)).obj
        ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj M))))).IsLocalizingOn U ∧
      ∃ E : DualExt.{u} (dSections M U) j →+ sectionsModule X
          ((DerivedCategory.homologyFunctor _ ((j : ℤ) - m)).obj
            ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj M)))) U,
        IsSemilinearBijection hU c E := by
  obtain ⟨hloc, E, hE⟩ := exists_chartDual_dualExt_equiv hU c
    (isChartModule_of_isCoherentDModule U hU hM) j
  let H := (singleDualComplex X ⋙ HomologicalComplex.homologyFunctor _ _ ((j : ℤ) - m)).obj (op M)
  let f : (chartDual X U ((j : ℤ) - m)).obj (op M) ⟶
      (DerivedCategory.homologyFunctor _ ((j : ℤ) - m)).obj
        ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj M))) :=
    sectionsSupportedInι H U ≫ (singleDualHomologyIso X ((j : ℤ) - m)).inv.app (op M)
  have hf : ∀ V ≤ U, Function.Bijective (f.val.app (op V)) := fun V hV =>
    (ConcreteCategory.bijective_of_isIso ((SheafOfModules.evaluation _ (op V)).mapIso
      ((singleDualHomologyIso X ((j : ℤ) - m)).app (op M))).inv).comp
      (bijective_app_sectionsSupportedInι hV H)
  exact ⟨isLocalizingOn_of_bijective f hf hloc, _, hE.transfer hU c f (hf U le_rfl)⟩

end ClassicalLanglands

end
