import Canon.CategoryTheory.Abelian.ProjectiveClass
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Homology.Single
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Abelian.LeftDerived
import Mathlib.Algebra.Category.ModuleCat.Abelian

namespace CategoryTheory.ProjectiveClass.Sanity

open Limits

universe v₁ v₂ u₁ u₂ u

variable {C : Type u₁} [Category.{v₁} C]

/-- In a category with enough projectives, (projective objects, epimorphisms) is a projective
class. Catalogue: ht-def-projective-class. -/
theorem exists_projective_epi [EnoughProjectives C] :
    ∃ pc : ProjectiveClass C,
      (∀ U, pc.P U ↔ Projective U) ∧ ∀ ⦃X Y : C⦄ (p : X ⟶ Y), pc.E p ↔ Epi p := by
  refine ⟨⟨fun U => Projective U, fun _ _ p => Epi p, ?_, ?_, ?_⟩,
    fun _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  · intro U
    constructor
    · intro hU X Y p hp g
      have: Projective U := hU
      have: Epi p := hp
      exact Projective.factors g p
    · intro h
      exact ⟨fun f e he => h e he f⟩
  · intro X Y p
    constructor
    · intro hp U hU g
      have: Projective U := hU
      have: Epi p := hp
      exact Projective.factors g p
    · intro h
      obtain ⟨q, hq⟩ := h (Projective.over Y) inferInstance (Projective.π Y)
      exact epi_of_epi_fac hq
  · intro X
    exact ⟨Projective.over X, Projective.π X, inferInstance, inferInstance⟩

/-- Test (Dugger, Example 17.3(a)): on `R`-modules the categorical projective class consists
of the projective modules and the surjective linear maps. Catalogue: ht-def-projective-class. -/
theorem moduleCat_projective_surjective (R : Type u) [Ring R] :
    ∃ pc : ProjectiveClass (ModuleCat.{u} R), (∀ U, pc.P U ↔ Projective U) ∧
      ∀ ⦃X Y : ModuleCat.{u} R⦄ (p : X ⟶ Y), pc.E p ↔ Function.Surjective p := by
  obtain ⟨pc, hP, hE⟩ := exists_projective_epi (C := ModuleCat.{u} R)
  exact ⟨pc, hP, fun X Y p => (hE p).trans (ModuleCat.epi_iff_surjective p)⟩

/-- The trivial projective class: all objects, and the split epimorphisms.
Catalogue: ht-def-projective-class. -/
theorem exists_top_splitEpi :
    ∃ pc : ProjectiveClass C, (∀ U, pc.P U) ∧ ∀ ⦃X Y : C⦄ (p : X ⟶ Y), pc.E p ↔ IsSplitEpi p := by
  refine ⟨⟨fun _ => True, fun _ _ p => IsSplitEpi p, ?_, ?_, ?_⟩,
    fun _ => trivial, fun _ _ _ => Iff.rfl⟩
  · intro U
    refine ⟨fun _ X Y p hp g => ?_, fun _ => trivial⟩
    have: IsSplitEpi p := hp
    exact ⟨g ≫ section_ p, by simp only [Category.assoc, IsSplitEpi.id, Category.comp_id]⟩
  · intro X Y p
    constructor
    · intro hp U _ g
      have: IsSplitEpi p := hp
      exact ⟨g ≫ section_ p, by simp only [Category.assoc, IsSplitEpi.id, Category.comp_id]⟩
    · intro h
      obtain ⟨s, hs⟩ := h Y trivial (𝟙 Y)
      exact IsSplitEpi.mk' ⟨s, hs⟩
  · intro X
    exact ⟨X, 𝟙 X, trivial, inferInstance⟩

/-- A projective class is determined by its class of `P`-epimorphisms (axiom (1) is an ⸢iff⸣).
Catalogue: ht-def-projective-class. -/
theorem eq_of_E_eq (pc pc' : ProjectiveClass C) (h : pc.E = pc'.E) : pc = pc' := by
  have hP : pc.P = pc'.P := by
    funext U
    apply propext
    rw [pc.mem_P_iff, pc'.mem_P_iff, h]
  cases pc
  cases pc'
  cases hP
  cases h
  rfl

/-- In a category with enough injectives, (injective objects, monomorphisms) is an injective
class. Catalogue: ht-def-injective-class. -/
theorem exists_injective_mono [EnoughInjectives C] :
    ∃ ic : InjectiveClass C,
      (∀ J, ic.I J ↔ Injective J) ∧ ∀ ⦃X Y : C⦄ (m : X ⟶ Y), ic.M m ↔ Mono m := by
  refine ⟨⟨fun J => Injective J, fun _ _ m => Mono m, ?_, ?_, ?_⟩,
    fun _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  · intro J
    constructor
    · intro hJ X Y m hm g
      have: Injective J := hJ
      have: Mono m := hm
      exact Injective.factors g m
    · intro h
      exact ⟨fun g f hf => h f hf g⟩
  · intro X Y m
    constructor
    · intro hm J hJ g
      have: Injective J := hJ
      have: Mono m := hm
      exact Injective.factors g m
    · intro h
      obtain ⟨q, hq⟩ := h (Injective.under X) inferInstance (Injective.ι X)
      exact mono_of_mono_fac hq
  · intro X
    exact ⟨Injective.under X, Injective.ι X, inferInstance, inferInstance⟩

/-- An injective class in `C` is a projective class in `Cᵒᵖ`, with the same objects and the
opposite morphisms. Catches a dual axiom with an arrow composed on the wrong side.
Catalogue: ht-def-injective-class. -/
theorem exists_projectiveClass_op (ic : InjectiveClass C) :
    ∃ pc : ProjectiveClass Cᵒᵖ, (∀ U, pc.P U ↔ ic.I U.unop) ∧
      ∀ ⦃X Y : Cᵒᵖ⦄ (p : X ⟶ Y), pc.E p ↔ ic.M p.unop := by
  refine ⟨⟨fun U => ic.I U.unop, fun _ _ p => ic.M p.unop, ?_, ?_, ?_⟩,
    fun _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  · intro U
    rw [ic.mem_I_iff]
    constructor
    · intro h X Y p hp g
      obtain ⟨h', hh'⟩ := h p.unop hp g.unop
      exact ⟨h'.op, Quiver.Hom.unop_inj
        (by simpa only [unop_comp, Quiver.Hom.unop_op] using hh')⟩
    · intro h X Y m hm g
      obtain ⟨h', hh'⟩ := h (X := Opposite.op Y) (Y := Opposite.op X) m.op hm g.op
      exact ⟨h'.unop, Quiver.Hom.op_inj
        (by simpa only [Opposite.op_unop, op_comp, Quiver.Hom.op_unop] using hh')⟩
  · intro X Y p
    rw [ic.mem_M_iff]
    constructor
    · intro h U hU g
      obtain ⟨h', hh'⟩ := h U.unop hU g.unop
      exact ⟨h'.op, Quiver.Hom.unop_inj
        (by simpa only [unop_comp, Quiver.Hom.unop_op] using hh')⟩
    · intro h J hJ g
      obtain ⟨h', hh'⟩ := h (Opposite.op J) hJ g.op
      exact ⟨h'.unop, Quiver.Hom.op_inj
        (by simpa only [Opposite.op_unop, op_comp, Quiver.Hom.op_unop] using hh')⟩
  · intro X
    obtain ⟨J, m, hJ, hm⟩ := ic.exists_mem X.unop
    exact ⟨Opposite.op J, m.op, hJ, hm⟩

/-- The trivial injective class: all objects, and the split monomorphisms. Not a consequence of
`exists_top_splitEpi`, since duality runs from injective to projective classes.
Catalogue: ht-def-injective-class. -/
theorem exists_top_splitMono :
    ∃ ic : InjectiveClass C,
      (∀ J, ic.I J) ∧ ∀ ⦃X Y : C⦄ (m : X ⟶ Y), ic.M m ↔ IsSplitMono m := by
  refine ⟨⟨fun _ => True, fun _ _ m => IsSplitMono m, ?_, ?_, ?_⟩,
    fun _ => trivial, fun _ _ _ => Iff.rfl⟩
  · intro J
    refine ⟨fun _ X Y m hm g => ?_, fun _ => trivial⟩
    have: IsSplitMono m := hm
    exact ⟨retraction m ≫ g, by simp only [IsSplitMono.id_assoc]⟩
  · intro X Y m
    constructor
    · intro hm J _ g
      have: IsSplitMono m := hm
      exact ⟨retraction m ≫ g, by simp only [IsSplitMono.id_assoc]⟩
    · intro h
      obtain ⟨r, hr⟩ := h X trivial (𝟙 X)
      exact IsSplitMono.mk' ⟨r, hr⟩
  · intro X
    exact ⟨X, 𝟙 X, trivial, inferInstance⟩

/-- If `R ∈ P`, a `P`-exact sequence of `R`-modules is exact. Catches a definition that tests
only some of the hom groups, or none. Catalogue: ht-def-p-exact-sequence. -/
theorem exact_of_isPExact {R : Type u} [Ring R] (pc : ProjectiveClass (ModuleCat.{u} R))
    (hR : pc.P (ModuleCat.of R R)) (S : ShortComplex (ModuleCat.{u} R)) (hS : pc.IsPExact S) :
    S.Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x₂ hx₂
  obtain ⟨h, hh⟩ := hS _ hR (ModuleCat.ofHom (LinearMap.toSpanSingleton R S.X₂ x₂))
    (by
      ext
      simp only [ModuleCat.hom_comp, ConcreteCategory.hom_ofHom, LinearMap.coe_comp,
        Function.comp_apply, LinearMap.toSpanSingleton_apply, one_smul, hx₂, ModuleCat.hom_zero,
        LinearMap.zero_apply])
  refine ⟨h (1 : R), ?_⟩
  have := congrArg (fun φ => φ.hom (1 : R)) hh
  simpa only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
    ConcreteCategory.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul] using this

/-- The reduction map `ℤ → ℤ/2` in `ModuleCat ℤ`. -/
noncomputable abbrev reduction : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 2) :=
  ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap

/-- The short complex `ℤ → ℤ/2 → ℤ/2` (reduction, then zero). -/
noncomputable abbrev reductionComplex : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk reduction (0 : ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ (ZMod 2))
    (by simp only [comp_zero])

/-- Non-instance: `ℤ → ℤ/2 → ℤ/2` is exact but not `P`-exact for any projective class with
`ℤ/2 ∈ P` (e.g. the trivial one), since `ℤ → ℤ/2` has no section. Catches `P`-exact read as
plain exactness. Catalogue: ht-def-p-exact-sequence. -/
theorem reductionComplex_exact_not_isPExact (pc : ProjectiveClass (ModuleCat.{0} ℤ))
    (h2 : pc.P (ModuleCat.of ℤ (ZMod 2))) :
    reductionComplex.Exact ∧ ¬ pc.IsPExact reductionComplex := by
  constructor
  · rw [ShortComplex.moduleCat_exact_iff]
    intro (x₂ : ZMod 2) _
    exact ⟨ZMod.cast x₂, ZMod.intCast_zmod_cast x₂⟩
  · intro hS
    obtain ⟨h, hh⟩ := hS _ h2 (𝟙 _) (Category.id_comp _)
    have h1 := congrArg (fun φ => φ.hom (1 : ZMod 2)) hh
    have h2' : (2 : ℤ) • h.hom (1 : ZMod 2) = 0 := by
      rw [← map_zsmul]
      have : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
      rw [this, map_zero]
    have h0 : (h.hom (1 : ZMod 2) : ℤ) = 0 := by
      have key : ∀ y : ℤ, (2 : ℤ) • y = 0 → y = 0 := fun y hy => by
        rw [smul_eq_mul] at hy
        omega
      exact key _ h2'
    have h1' : ((h.hom (1 : ZMod 2) : ℤ) : ZMod 2) = 1 := h1
    rw [h0] at h1'
    exact absurd h1' (by decide)

section Resolution

variable [HasZeroMorphisms C] [HasZeroObject C] {pc : ProjectiveClass C}

/-- The self-resolution of a `P`-projective `U`: `U` in degree `0`, zero elsewhere, with the
identity as augmentation. -/
noncomputable def selfResolution {U : C} (hU : pc.P U) : pc.Resolution U where
  complex := (ChainComplex.single₀ C).obj U
  mem n := by
    rcases n with _ | n
    · exact hU
    · have hZ := HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 U (n + 1)
        n.succ_ne_zero
      exact (pc.mem_P_iff _).2 fun _ _ _ _ g => ⟨hZ.to_ _, hZ.eq_of_src _ _⟩
  π := 𝟙 U
  d_comp_π := zero_comp
  isPExact n := by
    intro V _ g hg
    refine ⟨0, ?_⟩
    rw [zero_comp]
    rcases n with _ | n
    · exact ((Category.comp_id g).symm.trans hg).symm
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 U (n + 1)
        n.succ_ne_zero).eq_of_tgt _ _
  E_π := (pc.mem_E_iff _).2 fun _ _ g => ⟨g, Category.comp_id g⟩

/-- A `P`-projective is resolved by itself (degree `0`, augmentation `𝟙`). Shows that
`Resolution` is inhabited and that its `P`-exactness and `E_π` fields are consistent.
Catalogue: ht-def-relative-derived-functor. -/
theorem nonempty_resolution {U : C} (hU : pc.P U) : Nonempty (pc.Resolution U) :=
  ⟨selfResolution hU⟩

end Resolution

section Derived

variable [Preadditive C] {pc : ProjectiveClass C} {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {F : C ⥤ D} [F.Additive] {k : ℕ}

/-- `L^rel_k F (X)` vanishes when the chosen `P`-resolution of `X` vanishes in degree `k`
(e.g. `L^rel_k F (U) = 0` for `k ≥ 1` and `U ∈ P` resolved by itself). Catches an off-by-one
degree or homology taken on the augmented complex. Catalogue: ht-def-relative-derived-functor. -/
theorem isZero_obj_of_isZero_X (L : pc.LeftDerivedFunctor F k) (X : C)
    (hX : IsZero ((L.resolution X).complex.X k)) : IsZero (L.functor.obj X) :=
  IsZero.of_iso (ShortComplex.isZero_homology_of_isZero_X₂ _ (F.map_isZero hX)) (L.iso X)

/-- If `F` kills every `P`-projective, every relative left derived functor of `F` is zero.
Catches a definition that applies `F` to `X` rather than to a resolution.
Catalogue: ht-def-relative-derived-functor. -/
theorem isZero_obj_of_forall_isZero (L : pc.LeftDerivedFunctor F k)
    (hF : ∀ U, pc.P U → IsZero (F.obj U)) (X : C) : IsZero (L.functor.obj X) :=
  IsZero.of_iso (ShortComplex.isZero_homology_of_isZero_X₂ _ (hF _ ((L.resolution X).mem k)))
    (L.iso X)

open ZeroObject in
/-- For the trivial class (every object is `P`-projective) and `k > 0`, the relative left
derived functor exists: the zero functor, with every object resolved by itself. So the
`map_eq` law is satisfiable and the propositions above are not vacuous.
Catalogue: ht-def-relative-derived-functor. -/
theorem nonempty_leftDerivedFunctor_of_forall [HasZeroObject C] (hP : ∀ U, pc.P U)
    (hk : 0 < k) : Nonempty (pc.LeftDerivedFunctor F k) := by
  have hZ : ∀ X, IsZero (((F.mapHomologicalComplex _).obj
      (selfResolution (hP X)).complex).homology k) := fun X =>
    ShortComplex.isZero_homology_of_isZero_X₂ _ (F.map_isZero
      (HomologicalComplex.isZero_single_obj_X _ _ _ _ hk.ne'))
  exact ⟨{ functor := (Functor.const C).obj (0 : D)
           resolution := fun X => selfResolution (hP X)
           iso := fun X => (isZero_zero D).iso (hZ X)
           map_eq := fun _ _ _ _ _ => (isZero_zero D).eq_of_src _ _ }⟩

end Derived

section Categorical

variable [Abelian C] [EnoughProjectives C] {pc : ProjectiveClass C}
  (hP : ∀ U, pc.P U ↔ Projective U) (hE : ∀ ⦃X Y : C⦄ (p : X ⟶ Y), pc.E p ↔ Epi p)

include hP in
/-- For the categorical projective class, a `P`-exact short complex is exact (lift a projective
cover of the cycles).
Catalogue: ht-def-relative-derived-functor. -/
theorem exact_of_isPExact_of_projective {S : ShortComplex C} (hS : pc.IsPExact S) :
    S.Exact := by
  rw [S.exact_iff_epi_toCycles]
  obtain ⟨h, hh⟩ := hS _ ((hP _).2 inferInstance) (Projective.π S.cycles ≫ S.iCycles)
    (by simp only [Category.assoc, ShortComplex.iCycles_g, comp_zero])
  have : h ≫ S.toCycles = Projective.π S.cycles := by
    rw [← cancel_mono S.iCycles, Category.assoc, ShortComplex.toCycles_i, hh]
  exact epi_of_epi_fac this

set_option backward.isDefEq.respectTransparency.types false in
include hP hE in
/-- For the categorical projective class, a `P`-projective resolution is a projective
resolution in Mathlib's sense. -/
noncomputable def toProjectiveResolution {X : C} (R : pc.Resolution X) :
    ProjectiveResolution X where
  complex := R.complex
  projective n := (hP _).1 (R.mem n)
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨R.π, R.d_comp_π⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2
          ⟨exact_of_isPExact_of_projective hP (S := ShortComplex.mk _ _ R.d_comp_π)
            fun U hU g hg => R.isPExact 0 U hU g hg, (hE R.π).1 R.E_π⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          ((Category.id_comp _).trans (Category.comp_id _).symm)
          (by
            erw [Category.id_comp, Category.comp_id]
            simp only [HomologicalComplex.shortComplexFunctor'_map_τ₂,
              ChainComplex.toSingle₀Equiv_symm_apply_f_zero])
      all_goals
        simp only [HomologicalComplex.shortComplexFunctor'_obj_f,
          HomologicalComplex.shortComplexFunctor'_obj_g, HomologicalComplex.single_obj_d,
          ComplexShape.down_Rel, zero_add, one_ne_zero, not_false_eq_true,
          HomologicalComplex.shape]
        exact rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _),
        HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n
        (by simp only [ChainComplex.prev, Nat.reduceEqDiff])
        (by simp only [ChainComplex.next_nat_succ])]
      exact exact_of_isPExact_of_projective hP fun U hU g hg => R.isPExact (n + 1) U hU g hg⟩

include hP hE in
/-- Test (Dugger, Example 17.3(a)): for the categorical projective class (projectives,
epimorphisms) in an abelian category with enough projectives, `L^rel_k F ≅ F.leftDerived k`
as functors. Catches a wrong degree, homology of the augmented complex, or a `map_eq` law that
does not pin down the action on morphisms. Catalogue: ht-def-relative-derived-functor. -/
theorem nonempty_iso_leftDerived {D : Type u₂} [Category.{v₂} D] [Abelian D] {F : C ⥤ D}
    [F.Additive] {k : ℕ} (L : pc.LeftDerivedFunctor F k) :
    Nonempty (L.functor ≅ F.leftDerived k) :=
  ⟨NatIso.ofComponents (fun X => L.iso X ≪≫
      ((toProjectiveResolution hP hE (L.resolution X)).isoLeftDerivedObj F k).symm)
    (fun {X Y} f => by
      let P := toProjectiveResolution hP hE (L.resolution X)
      let Q := toProjectiveResolution hP hE (L.resolution Y)
      have comm := ProjectiveResolution.lift_commutes_zero f P Q
      have hφ : (ProjectiveResolution.lift f P Q).f 0 ≫ (L.resolution Y).π =
          (L.resolution X).π ≫ f := by
        simpa only [P, Q, toProjectiveResolution, ChainComplex.single₀_obj_zero,
          ChainComplex.toSingle₀Equiv_symm_apply_f_zero] using comm
      rw [L.map_eq f _ hφ]
      erw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      erw [ProjectiveResolution.isoLeftDerivedObj_inv_naturality f P Q _ comm F k]
      rfl)⟩

include hP hE in
/-- Test, object level: for the categorical projective class,
`(L^rel_k F)(X) ≅ (F.leftDerived k)(X)`. Catalogue: ht-def-relative-derived-functor. -/
theorem nonempty_iso_leftDerived_obj {D : Type u₂} [Category.{v₂} D] [Abelian D] {F : C ⥤ D}
    [F.Additive] {k : ℕ} (L : pc.LeftDerivedFunctor F k) (X : C) :
    Nonempty (L.functor.obj X ≅ (F.leftDerived k).obj X) :=
  (nonempty_iso_leftDerived hP hE L).map fun e => e.app X

end Categorical

/-- Test (Dugger, Example 17.3(a)), on `R`-modules: for the projective class of projective
modules and surjections, `L^rel_k F ≅ F.leftDerived k`.
Catalogue: ht-def-relative-derived-functor. -/
theorem moduleCat_nonempty_iso_leftDerived (R : Type u) [Ring R]
    {pc : ProjectiveClass (ModuleCat.{u} R)} (hP : ∀ U, pc.P U ↔ Projective U)
    (hE : ∀ ⦃X Y : ModuleCat.{u} R⦄ (p : X ⟶ Y), pc.E p ↔ Function.Surjective p)
    {D : Type u₂} [Category.{v₂} D] [Abelian D] {F : ModuleCat.{u} R ⥤ D} [F.Additive] {k : ℕ}
    (L : pc.LeftDerivedFunctor F k) : Nonempty (L.functor ≅ F.leftDerived k) :=
  nonempty_iso_leftDerived hP (fun _ _ p => (hE p).trans (ModuleCat.epi_iff_surjective p).symm) L

section Diagrams

variable (I : Type u₁) [Category.{v₁} I] (A : Type u₂) [Category.{v₂} A]
  [∀ i j : I, HasCoproductsOfShape (i ⟶ j) A]

/-- Each free diagram `F_i(a)` is a standard projective (a one-term coproduct).
Catalogue: ht-def-standard-relative-projective-class-on-a-diagram-category. -/
theorem free_mem (i : I) (a : A) :
    standardRelativeProjectives I A ((evaluationLeftAdjoint A i).obj a) :=
  ⟨PUnit, fun _ => i, fun _ => a, Cofan.mk _ (fun _ => 𝟙 _),
    ⟨Cofan.IsColimit.mk _ (fun t => t.inj PUnit.unit)
      (fun t j => by cases j; simp only [Cofan.mk_pt, cofan_mk_inj, Category.id_comp])
      (fun t m hm => by
        simpa only [Cofan.mk_pt, cofan_mk_inj, Category.id_comp] using hm PUnit.unit)⟩,
    ⟨Retract.mk (𝟙 _) (𝟙 _) (by simp only [Cofan.mk_pt, Category.comp_id])⟩⟩

/-- Axiom (1), ⸢only if⸣: every standard projective lifts against every objectwise split
epimorphism. Catches free diagrams with the wrong variance or `E` widened to objectwise epis.
Catalogue: ht-def-standard-relative-projective-class-on-a-diagram-category. -/
theorem exists_lift {X Y Z : I ⥤ A} (hX : standardRelativeProjectives I A X) (p : Y ⟶ Z)
    (hp : objectwiseSplitEpi I A p) (g : X ⟶ Z) : ∃ l : X ⟶ Y, l ≫ p = g := by
  obtain ⟨ι, i, a, c, ⟨hc⟩, ⟨r⟩⟩ := hX
  have key : ∀ t, ∃ l : (evaluationLeftAdjoint A (i t)).obj (a t) ⟶ Y,
      l ≫ p = c.inj t ≫ r.r ≫ g := by
    intro t
    have:= hp (i t)
    let adj := evaluationAdjunctionRight A (i t)
    refine ⟨(adj.homEquiv _ _).symm
      (adj.homEquiv _ _ (c.inj t ≫ r.r ≫ g) ≫ section_ (p.app (i t))), ?_⟩
    apply (adj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
    simp only [evaluation_obj_obj, evaluation_obj_map, Category.assoc, IsSplitEpi.id,
      Category.comp_id]
  choose l hl using key
  refine ⟨r.i ≫ Cofan.IsColimit.desc hc l, ?_⟩
  have : Cofan.IsColimit.desc hc l ≫ p = r.r ≫ g :=
    Cofan.IsColimit.hom_ext hc _ _ (fun t => by simp only [Cofan.IsColimit.fac_assoc, hl])
  rw [Category.assoc, this, ← Category.assoc, r.retract, Category.id_comp]

/-- Axiom (2), ⸢if⸣: a map against which every standard projective lifts is an objectwise
split epimorphism. Catches `E` read as objectwise epimorphisms.
Catalogue: ht-def-standard-relative-projective-class-on-a-diagram-category. -/
theorem objectwiseSplitEpi_of_lift {Y Z : I ⥤ A} (p : Y ⟶ Z)
    (h : ∀ X, standardRelativeProjectives I A X → ∀ g : X ⟶ Z, ∃ l : X ⟶ Y, l ≫ p = g) :
    objectwiseSplitEpi I A p := by
  intro i
  let adj := evaluationAdjunctionRight A i
  obtain ⟨l, hl⟩ := h _ (free_mem I A i (Z.obj i)) ((adj.homEquiv _ _).symm (𝟙 _))
  refine IsSplitEpi.mk' ⟨adj.homEquiv _ _ l, ?_⟩
  have := congrArg (adj.homEquiv _ _) hl
  rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply] at this
  simpa only [evaluation_obj_obj, evaluation_obj_map] using this

end Diagrams

section SingleObj

variable (G : Type u) [Group G] (A : Type u₂) [Category.{v₂} A] [HasCoproductsOfShape G A]

/-- Test (Dugger, Example 17.3(c), `I = BG`): the free diagram `F_*(a)` on `SingleObj G` has
value `∐_{g : G} a` at the object, and `g ∈ G` acts by translating summands (the summand `h`
goes to the summand `g * h`, i.e. `h ≫ g` in `SingleObj G`). This is `a[G]`, the regular
representation, so the class recovers the ordinary projective class on `G`-objects. Catches
free diagrams with the trivial `G`-action or the wrong variance.
Catalogue: ht-def-standard-relative-projective-class-on-a-diagram-category. -/
theorem singleObj_free_obj (a : A) :
    letI : ∀ i j : SingleObj G, HasCoproductsOfShape (i ⟶ j) A := fun _ _ => ‹_›
    ∃ e : ((evaluationLeftAdjoint A (SingleObj.star G)).obj a).obj (SingleObj.star G) ≅
        ∐ fun _ : G => a,
      ∀ g h : G, Sigma.ι (fun _ : G => a) h ≫ e.inv ≫
        ((evaluationLeftAdjoint A (SingleObj.star G)).obj a).map
          (g : SingleObj.star G ⟶ SingleObj.star G) ≫ e.hom =
        Sigma.ι (fun _ : G => a) (g * h) := by
  refine ⟨Iso.refl _, fun g h => ?_⟩
  simp only [Iso.refl_inv, Iso.refl_hom, evaluationLeftAdjoint_obj_map, SingleObj.comp_as_mul]
  exact (congrArg _ ((Category.id_comp _).trans (Category.comp_id _))).trans
    (Sigma.ι_desc (fun g' : G => Sigma.ι (fun _ : G => a) (g * g')) h)

end SingleObj

end CategoryTheory.ProjectiveClass.Sanity
