/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.Coherent
import Canon.Lemmas.ClassicalLanglands.DModule.ExtendRange
import Canon.Lemmas.ClassicalLanglands.DModule.FiniteLength
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Sections of simple D-modules on affine opens

A submodule of the sections of a quasi-coherent D-module on an affine open `U` meeting every
affine open in a quasi-compact set extends to a quasi-coherent submodule on the whole scheme. So
the non-zero sections on `U` of a simple D-module form a simple module over the operators on `U`.

## Main results

* `ClassicalLanglands.isQuasicoherentDModule_spanExtend`
* `ClassicalLanglands.IsSimpleDModule.isSimpleModule_sectionsModule`
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite TopologicalSpace

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {U : X.left.Opens}

omit [CharZero k] in
/-- Restricting twice is restricting once. -/
theorem restrictModule_restrictModule {A B C : X.left.Opens} (h : B ≤ A) (h' : C ≤ B)
    (m : sectionsModule X M A) :
    restrictModule X M h' (restrictModule X M h m) = restrictModule X M (h'.trans h) m :=
  (PresheafOfModules.map_comp_apply M.val (homOfLE h).op (homOfLE h').op m).symm

/-- The span of the restrictions of a set of sections to a smaller open. -/
def restrictSpan (S : Set (sectionsModule X M U)) {V : X.left.Opens} (h : V ≤ U) :
    Submodule (differentialOperatorsOn X V) (sectionsModule X M V) :=
  Submodule.span _ (restrictModule X M h '' S)

omit [CharZero k] in
/-- Restriction sends one span of restrictions into the other. -/
theorem restrictModule_mem_restrictSpan {S : Set (sectionsModule X M U)} {V V' : X.left.Opens}
    (h : V ≤ U) (h' : V' ≤ V) {m : sectionsModule X M V} (hm : m ∈ restrictSpan S h) :
    restrictModule X M h' m ∈ restrictSpan S (h'.trans h) := by
  rw [restrictSpan] at hm
  induction hm using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, rfl⟩ := hz
    rw [restrictModule_restrictModule]
    exact Submodule.subset_span (Set.mem_image_of_mem _ hx)
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul P a _ ha => rw [restrictModule_smul]; exact Submodule.smul_mem _ _ ha

/-- The sections which on each basic open of `U` inside their domain lie in the span of the
restrictions of a set of sections on `U`. -/
def spanExtendSubmodule (S : Set (sectionsModule X M U)) : M.val.Submodule where
  obj V :=
    { carrier := {m | ∀ (g : Γ(X.left, U)) (h : X.left.basicOpen g ≤ V.unop),
        restrictModule X M h m ∈ restrictSpan S (X.left.basicOpen_le g)}
      add_mem' := fun ha hb g h => by rw [map_add]; exact add_mem (ha g h) (hb g h)
      zero_mem' := fun g h => by rw [map_zero]; exact zero_mem _
      smul_mem' := fun P m hm g h =>
        (restrictModule_smul X M h P m).symm ▸ Submodule.smul_mem _ _ (hm g h) }
  map {V V'} f := fun m hm g h => by
    have := hm g (h.trans f.unop.le)
    rwa [← restrictModule_restrictModule f.unop.le h] at this

omit [CharZero k] in
/-- Membership in the extension of a span. -/
theorem mem_spanExtendSubmodule {S : Set (sectionsModule X M U)} {V : X.left.Opens}
    {m : sectionsModule X M V} :
    m ∈ (spanExtendSubmodule S).obj (op V) ↔
      ∀ (g : Γ(X.left, U)) (h : X.left.basicOpen g ≤ V),
        restrictModule X M h m ∈ restrictSpan S (X.left.basicOpen_le g) :=
  Iff.rfl

variable [Smooth X.hom]

/-- A section over a smaller open lying in the span of the restrictions is, up to a power of the
function, the restriction of one in the span. -/
theorem exists_mem_restrictSpan_eq_pow_smul {A : X.left.Opens} (hA : IsAffineOpen A) (hAU : A ≤ U)
    (g : Γ(X.left, A)) (S : Set (sectionsModule X M U))
    (m : sectionsModule X M (X.left.basicOpen g))
    (hm : m ∈ restrictSpan S ((X.left.basicOpen_le g).trans hAU)) :
    ∃ i, ∃ z ∈ restrictSpan S hAU, restrictModule X M (X.left.basicOpen_le g) z =
      mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ i) • m := by
  refine exists_mem_restrictModule_eq_pow_smul hA g (restrictSpan S hAU) _ ?_ m hm
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨0, restrictModule X M hAU x, Submodule.subset_span (Set.mem_image_of_mem _ hx), ?_⟩
  rw [restrictModule_restrictModule, pow_zero, map_one, one_smul]

/-- Membership in the span of the restrictions may be checked on basic opens covering an affine
open. -/
theorem mem_restrictSpan_of_span (hM : isQuasicoherentDModule X M) {A : X.left.Opens}
    (hA : IsAffineOpen A) (hAU : A ≤ U) (S : Set (sectionsModule X M U))
    {m : sectionsModule X M A} {s : Set Γ(X.left, A)} (hs : Ideal.span s = ⊤)
    (h : ∀ g ∈ s, restrictModule X M (X.left.basicOpen_le g) m ∈
      restrictSpan S ((X.left.basicOpen_le g).trans hAU)) :
    m ∈ restrictSpan S hAU := by
  refine mem_of_forall_pow_smul_mem hs _ m fun g hg => ?_
  obtain ⟨i, z, hz, hzy⟩ := exists_mem_restrictSpan_eq_pow_smul hA hAU g S _ (h g hg)
  obtain ⟨i', hi'⟩ := exists_pow_smul_eq_zero hM hA g (mulOn X A (g ^ i) • m - z)
    (by rw [map_sub, restrictModule_pow_smul, ← hzy, sub_self])
  refine ⟨i' + i, ?_⟩
  rw [smul_sub, sub_eq_zero] at hi'
  rw [pow_add, map_mul, mul_smul, hi']
  exact Submodule.smul_mem _ _ hz

variable (hU : IsAffineOpen U) (hM : isQuasicoherentDModule X M) (S : Set (sectionsModule X M U))

include hU hM in
/-- A section belongs to the extension of a span once it does near the points of `U`. -/
theorem mem_spanExtendSubmodule_of_locally {V : X.left.Opens} {m : sectionsModule X M V}
    (h : ∀ x ∈ V ⊓ U, ∃ W : X.left.Opens, ∃ hW : W ≤ V, x ∈ W ∧
      restrictModule X M hW m ∈ (spanExtendSubmodule S).obj (op W)) :
    m ∈ (spanExtendSubmodule S).obj (op V) := by
  rw [mem_spanExtendSubmodule]
  intro g hg
  let ρ := X.left.presheaf.map (homOfLE (X.left.basicOpen_le g)).op
  have hρ (g' : Γ(X.left, U)) :
      X.left.basicOpen (ρ g') = X.left.basicOpen g ⊓ X.left.basicOpen g' :=
    X.left.basicOpen_res g' _
  refine mem_restrictSpan_of_span hM (hU.basicOpen g) _ S
    (s := {a | restrictModule X M ((X.left.basicOpen_le a).trans hg) m ∈
      restrictSpan S ((X.left.basicOpen_le a).trans (X.left.basicOpen_le g))}) ?_ fun a ha => by
        rw [restrictModule_restrictModule]; exact ha
  rw [← (hU.basicOpen g).self_le_iSup_basicOpen_iff]
  intro x hx
  obtain ⟨W, hWV, hxW, hW⟩ := h x ⟨hg hx, X.left.basicOpen_le g hx⟩
  obtain ⟨g', hg', hxg'⟩ :=
    hU.exists_basicOpen_le (V := X.left.basicOpen g ⊓ W) ⟨x, hx, hxW⟩
      (X.left.basicOpen_le g hx)
  refine Opens.mem_iSup.2 ⟨⟨ρ g', ?_⟩, ?_⟩
  · change restrictModule X M _ m ∈ restrictSpan S _
    have hle : X.left.basicOpen (ρ g') ≤ X.left.basicOpen g' := (hρ g').le.trans inf_le_right
    have := restrictModule_mem_restrictSpan (X.left.basicOpen_le g') hle
      (hW g' (hg'.trans inf_le_right))
    rwa [restrictModule_restrictModule, restrictModule_restrictModule] at this
  · change x ∈ X.left.basicOpen (ρ g')
    rw [hρ]
    exact ⟨hx, hxg'⟩

include hU hM in
/-- The extension of a span is a subsheaf. -/
theorem isSheaf_spanExtendSubmodule :
    Presheaf.IsSheaf (Opens.grothendieckTopology X.left)
      (spanExtendSubmodule S).toPresheafOfModules.presheaf := by
  change TopCat.Presheaf.IsSheaf (X := X.left.toTopCat) _
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι V sf hsf
  obtain ⟨m, hm, huniq⟩ := (SheafOfModules.abSheaf M).existsUnique_gluing' V (iSup V)
    (fun i => homOfLE (le_iSup V i)) le_rfl
    (fun i => (sf i).1) (fun i j => congrArg Subtype.val (hsf i j))
  refine ⟨⟨m, mem_spanExtendSubmodule_of_locally hU hM S fun x hx => ?_⟩,
    fun i => Subtype.ext (hm i), fun t ht => Subtype.ext ?_⟩
  · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx.1
    refine ⟨V i, le_iSup V i, hi, ?_⟩
    have := (sf i).2
    rwa [← hm i] at this
  · exact huniq t.1 fun i => congrArg Subtype.val (ht i)

/-- The largest submodule whose sections lie locally in the span of given sections on `U`. -/
def spanExtend : SheafOfModules.{u} (differentialOperatorSheaf X) where
  val := (spanExtendSubmodule S).toPresheafOfModules
  isSheaf := isSheaf_spanExtendSubmodule hU hM S

/-- The inclusion of the extension of a span. -/
def spanExtendι : spanExtend hU hM S ⟶ M :=
  ⟨(spanExtendSubmodule S).ι⟩

instance : Mono (spanExtendι hU hM S) :=
  (SheafOfModules.forget (differentialOperatorSheaf X)).mono_of_mono_map
    (inferInstanceAs (Mono (spanExtendSubmodule S).ι))

include hU hM in
/-- On `U` the extension of a span is the span. -/
theorem mem_spanExtendSubmodule_self_iff {m : sectionsModule X M U} :
    m ∈ (spanExtendSubmodule S).obj (op U) ↔
      m ∈ Submodule.span (differentialOperatorsOn X U) S := by
  have hid : restrictSpan S (le_refl U) = Submodule.span (differentialOperatorsOn X U) S := by
    refine congrArg (Submodule.span _) ((Set.image_congr fun x _ => ?_).trans (Set.image_id S))
    exact ConcreteCategory.congr_hom (M.val.map_id _) x
  rw [mem_spanExtendSubmodule]
  refine ⟨fun h => ?_, fun h g hg => restrictModule_mem_restrictSpan le_rfl hg (hid ▸ h)⟩
  have h1 := h 1 (X.left.basicOpen_le 1)
  rw [← hid]
  refine mem_restrictSpan_of_span hM hU le_rfl S (s := {1}) (Ideal.span_singleton_one) ?_
  rintro _ rfl
  exact h1

include hU hM in
/-- If a section over `D(f)` lies in the extension of a span, a lift to the affine open times a
high power of `f` lies in the span on each basic open of `U` inside it. -/
theorem exists_forall_pow_smul_mem_restrictSpan {A : X.left.Opens} (f : Γ(X.left, A))
    {a : ℕ} {y : sectionsModule X M (X.left.basicOpen f)} {t : sectionsModule X M A}
    (ht : restrictModule X M (X.left.basicOpen_le f) t =
      mulOn X (X.left.basicOpen f) (restrictSections X (X.left.basicOpen_le f) f ^ a) • y)
    (hy : y ∈ (spanExtendSubmodule S).obj (op (X.left.basicOpen f)))
    (g : Γ(X.left, U)) (hgA : X.left.basicOpen g ≤ A) :
    ∃ b : ℕ, ∀ c, b ≤ c → restrictModule X M hgA (mulOn X A (f ^ c) • t) ∈
      restrictSpan S (X.left.basicOpen_le g) := by
  let f' := restrictSections X hgA f
  have hD : X.left.basicOpen f' ≤ X.left.basicOpen f :=
    (X.left.basicOpen_res f _).le.trans inf_le_right
  have hmem : restrictModule X M (X.left.basicOpen_le f') (restrictModule X M hgA t) ∈
      restrictSpan S ((X.left.basicOpen_le f').trans (X.left.basicOpen_le g)) := by
    rw [restrictModule_restrictModule, ← restrictModule_restrictModule (X.left.basicOpen_le f)
      hD, ht, restrictModule_smul]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨g', hg'⟩ := hU.basicOpen_basicOpen_is_basicOpen g f'
    have h' := hy g' (hg'.le.trans hD)
    have := restrictModule_mem_restrictSpan (X.left.basicOpen_le g') hg'.ge h'
    rwa [restrictModule_restrictModule] at this
  obtain ⟨i, z, hz, hzy⟩ := exists_mem_restrictSpan_eq_pow_smul (hU.basicOpen g)
    (X.left.basicOpen_le g) f' S _ hmem
  obtain ⟨i', hi'⟩ := exists_pow_smul_eq_zero hM (hU.basicOpen g) f'
    (mulOn X _ (f' ^ i) • restrictModule X M hgA t - z)
    (by rw [map_sub, restrictModule_pow_smul, ← hzy, sub_self])
  rw [smul_sub, sub_eq_zero, mulOn_smul_smul, ← pow_add] at hi'
  refine ⟨i' + i, fun c hc => ?_⟩
  rw [restrictModule_pow_smul, ← Nat.sub_add_cancel hc, pow_add, map_mul, mul_smul, hi']
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hz)

include hU hM in
/-- The extension of a span is quasi-coherent. -/
theorem isQuasicoherentDModule_spanExtend
    (hUc : ∀ A : X.left.Opens, IsAffineOpen A →
      IsCompact ((A ⊓ U : X.left.Opens) : Set X.left)) :
    isQuasicoherentDModule X (spanExtend hU hM S) := by
  refine (Scheme.Modules.isQuasicoherent_iff_forall_isLocalizingOn
    ((forgetAction X).obj (spanExtend hU hM S))).2 fun A hA => ⟨fun f y => ?_, fun f t ht => ?_⟩
  · obtain ⟨a, t, ht⟩ := exists_restrictModule_eq_pow_smul hM hA f y.1
    -- cover `A ∩ U` by finitely many basic opens of `U`
    obtain ⟨s, hs⟩ : ∃ s : Finset {g : Γ(X.left, U) // X.left.basicOpen g ≤ A},
        ((A ⊓ U : X.left.Opens) : Set X.left) ⊆
          ⋃ g ∈ s, (X.left.basicOpen g.1 : Set X.left) := by
      refine (hUc A hA).elim_finite_subcover _ (fun g => (X.left.basicOpen g.1).2) fun x hx => ?_
      obtain ⟨g, hg, hxg⟩ := hU.exists_basicOpen_le (V := A ⊓ U) ⟨x, hx⟩ hx.2
      exact Set.mem_iUnion.2 ⟨⟨g, hg.trans inf_le_left⟩, hxg⟩
    choose b hb using fun g : {g : Γ(X.left, U) // X.left.basicOpen g ≤ A} =>
      exists_forall_pow_smul_mem_restrictSpan hU hM S f ht y.2 g.1 g.2
    let c := s.sup b
    refine ⟨c + a, ⟨mulOn X A (f ^ c) • t,
      mem_spanExtendSubmodule_of_locally hU hM S fun x hx => ?_⟩, Subtype.ext ?_⟩
    · obtain ⟨g, hgs, hxg⟩ := Set.mem_iUnion₂.1 (hs hx)
      refine ⟨_, g.2, hxg, fun g' hg' => ?_⟩
      exact restrictModule_mem_restrictSpan (X.left.basicOpen_le g.1) hg'
        (hb g c (Finset.le_sup hgs))
    · refine (restrictModule_pow_smul (X.left.basicOpen_le f) f c t).trans ?_
      rw [ht, mulOn_smul_smul, ← pow_add]
      rfl
  · obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero hM hA f t.1 (congrArg Subtype.val ht)
    exact ⟨n, Subtype.ext hn⟩

include hU in
/-- The non-zero sections of a simple D-module on an affine open meeting affine opens in
quasi-compact sets form a simple module over the operators. -/
theorem IsSimpleDModule.isSimpleModule_sectionsModule {N : SheafOfModules.{u}
    (differentialOperatorSheaf X)} (hN : IsSimpleDModule N)
    (hUc : ∀ A : X.left.Opens, IsAffineOpen A →
      IsCompact ((A ⊓ U : X.left.Opens) : Set X.left))
    [Nontrivial (sectionsModule X N U)] :
    IsSimpleModule (differentialOperatorsOn X U) (sectionsModule X N U) := by
  obtain ⟨hqc, hsimple⟩ := hN
  rw [isSimpleModule_iff]
  refine ⟨fun S => ?_⟩
  let P : DModule X := ⟨_, isQuasicoherentDModule_spanExtend hU hqc S hUc⟩
  let ι : P ⟶ (⟨N, hqc⟩ : DModule X) := ObjectProperty.homMk (spanExtendι hU hqc S)
  have : Mono ι := (ObjectProperty.ι _).mono_of_mono_map
    (inferInstanceAs (Mono (spanExtendι hU hqc S)))
  by_cases h0 : ι = 0
  · left
    rw [eq_bot_iff]
    intro m hm
    exact congr(($h0).hom.val.app (op U)
      ⟨m, (mem_spanExtendSubmodule_self_iff hU hqc S).2 (Submodule.subset_span hm)⟩)
  · right
    have : IsIso ι := isIso_of_mono_of_nonzero h0
    rw [eq_top_iff]
    intro m _
    obtain ⟨⟨m', hm'⟩, rfl⟩ : ∃ y, ι.hom.val.app (op U) y = m :=
      ⟨(inv ι).hom.val.app (op U) m, congr(($(IsIso.inv_hom_id ι)).hom.val.app (op U) m)⟩
    have := (mem_spanExtendSubmodule_self_iff hU hqc S).1 hm'
    rwa [Submodule.span_eq] at this

end ClassicalLanglands
