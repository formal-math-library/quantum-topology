/-
Semisimplicity of comodules through the action of the linear functionals on the coalgebra.
-/
import Canon.Lemmas.Comodule.Abelian
import Canon.Lemmas.Comodule.CoeffSpan
import Canon.Lemmas.Comodule.Simple
import Canon.Lemmas.TensorCat.SemisimpleSplitting
import Mathlib.Algebra.FreeAlgebra
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Semisimple comodules and the action of the linear functionals

Let `A` be a coalgebra over a field `k`. The linear functionals on `A` act on every
finite-dimensional right comodule (`FDComod.act`), and the subcomodules are the subspaces
stable under all of them. A comodule `N` is called act-semisimple (`FDComod.IsActSemisimple`)
when every stable subspace has a stable complement.

* `FDComod.IsActSemisimple.isSemisimpleObject`: an act-semisimple comodule is a semisimple
  object, a finite direct sum of simple comodules.
* `FDComod.isActSemisimple_of_forall_exists_idempotent`: a comodule is act-semisimple when
  every stable subspace is the image of an idempotent comodule endomorphism.
* `FDComod.IsActSemisimple.of_coeffSpan_le`: a comodule whose matrix coefficients lie in the
  span of the matrix coefficients of a family of act-semisimple comodules is act-semisimple.
* `FDComod.exists_retract_of_coeffSpan_le`: such a comodule, when simple, is a retract of a
  member of the family.
* `FDComod.isSemisimple_of_iSup_coeffSpan_eq_top`: if the matrix coefficients of a family of
  act-semisimple comodules span the coalgebra, every finite-dimensional comodule is semisimple;
  `FDComod.exists_retract_of_iSup_coeffSpan_eq_top`: and every simple comodule is a retract of
  a member of the family.

The proofs regard every comodule, and the coalgebra itself, as a module over the free algebra
on the linear functionals: submodules are the stable subspaces, module maps between comodules
are the comodule maps, and the coefficient maps `FDComod.coeffMap` are module maps into the
coalgebra.
-/

open scoped TensorProduct

open CategoryTheory CategoryTheory.Limits

universe u v

namespace FDComod

section Definition

variable {k : Type u} {A : Type v} [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- A comodule is act-semisimple when every subspace that is stable under the action of all
linear functionals on the coalgebra has a complement that is stable too. -/
def IsActSemisimple (N : FDComod k A) : Prop :=
  ∀ W : Submodule k N, (∀ φ : A →ₗ[k] k, ∀ w ∈ W, act φ N w ∈ W) →
    ∃ W' : Submodule k N, IsCompl W W' ∧ ∀ φ : A →ₗ[k] k, ∀ w ∈ W', act φ N w ∈ W'

/-- A comodule in which every stable subspace is the image of an idempotent linear map that
commutes with the action of all linear functionals is act-semisimple. -/
theorem isActSemisimple_of_forall_exists_idempotent (N : FDComod k A)
    (h : ∀ W : Submodule k N, (∀ φ : A →ₗ[k] k, ∀ w ∈ W, act φ N w ∈ W) →
      ∃ e : N →ₗ[k] N, e ∘ₗ e = e ∧ (∀ φ : A →ₗ[k] k, e ∘ₗ act φ N = act φ N ∘ₗ e) ∧
        LinearMap.range e = W) : IsActSemisimple N := by
  intro W hW
  obtain ⟨e, he, hcomm, rfl⟩ := h W hW
  refine ⟨LinearMap.ker e, ?_, fun φ w hw => ?_⟩
  · exact LinearMap.IsIdempotentElem.isCompl (f := e) he
  · rw [LinearMap.mem_ker] at hw ⊢
    rw [← LinearMap.comp_apply, hcomm, LinearMap.comp_apply, hw, map_zero]

end Definition

section ActModule

variable {k : Type u} {A : Type v} [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- The free algebra on the linear functionals on the coalgebra acts on a comodule, a
functional `φ` acting by `act φ N`. -/
def actAlgHom (N : FDComod k A) : FreeAlgebra k (A →ₗ[k] k) →ₐ[k] Module.End k N :=
  FreeAlgebra.lift k fun φ => act φ N

/-- A comodule as a module over the free algebra on the linear functionals on the
coalgebra. -/
abbrev actModule (N : FDComod k A) : Module (FreeAlgebra k (A →ₗ[k] k)) N :=
  Module.compHom N (actAlgHom N).toRingHom

attribute [local instance] actModule

theorem actModule_smul_def (N : FDComod k A) (x : FreeAlgebra k (A →ₗ[k] k)) (v : N) :
    x • v = actAlgHom N x v := rfl

theorem ι_smul (N : FDComod k A) (φ : A →ₗ[k] k) (v : N) :
    FreeAlgebra.ι k φ • v = act φ N v := by
  rw [actModule_smul_def, actAlgHom, FreeAlgebra.lift_ι_apply]

theorem algebraMap_smul_eq (N : FDComod k A) (c : k) (v : N) :
    algebraMap k (FreeAlgebra k (A →ₗ[k] k)) c • v = c • v := by
  rw [actModule_smul_def, AlgHom.commutes, Module.algebraMap_end_apply]

instance actModule_isScalarTower (N : FDComod k A) :
    IsScalarTower k (FreeAlgebra k (A →ₗ[k] k)) N where
  smul_assoc c x v := by
    rw [actModule_smul_def, actModule_smul_def, map_smul, LinearMap.smul_apply]

/-- A subspace stable under the action of all linear functionals, as a submodule over the
free algebra. -/
def actSubmodule (N : FDComod k A) (W : Submodule k N)
    (hW : ∀ φ : A →ₗ[k] k, ∀ w ∈ W, act φ N w ∈ W) :
    Submodule (FreeAlgebra k (A →ₗ[k] k)) N where
  carrier := W
  add_mem' := W.add_mem
  zero_mem' := W.zero_mem
  smul_mem' := by
    intro x
    induction x using FreeAlgebra.induction with
    | grade0 c =>
      intro v hv
      rw [algebraMap_smul_eq]
      exact W.smul_mem c hv
    | grade1 φ =>
      intro v hv
      rw [ι_smul]
      exact hW φ v hv
    | mul x y hx hy =>
      intro v hv
      rw [mul_smul]
      exact hx (hy hv)
    | add x y hx hy =>
      intro v hv
      rw [add_smul]
      exact W.add_mem (hx hv) (hy hv)

/-- A submodule over the free algebra is stable under the action of all linear functionals. -/
theorem act_mem_of_mem (N : FDComod k A) (U : Submodule (FreeAlgebra k (A →ₗ[k] k)) N)
    (φ : A →ₗ[k] k) (w : N) (hw : w ∈ U.restrictScalars k) : act φ N w ∈ U.restrictScalars k := by
  rw [← ι_smul]
  exact U.smul_mem _ hw

/-- A comodule is act-semisimple exactly when it is a semisimple module over the free algebra
on the linear functionals. -/
theorem isSemisimpleModule_iff_isActSemisimple (N : FDComod k A) :
    IsSemisimpleModule (FreeAlgebra k (A →ₗ[k] k)) N ↔ IsActSemisimple N := by
  constructor
  · intro h W hW
    obtain ⟨U', hU'⟩ := exists_isCompl (actSubmodule N W hW)
    refine ⟨U'.restrictScalars k, ?_, act_mem_of_mem N U'⟩
    rw [isCompl_iff, Submodule.disjoint_def, Submodule.codisjoint_iff_exists_add_eq] at hU' ⊢
    exact hU'
  · intro h
    refine (isSemisimpleModule_iff _ _).2 ⟨fun U => ?_⟩
    obtain ⟨W', hW', hst⟩ := h (U.restrictScalars k) (act_mem_of_mem N U)
    refine ⟨actSubmodule N W' hst, ?_⟩
    rw [isCompl_iff, Submodule.disjoint_def, Submodule.codisjoint_iff_exists_add_eq] at hW' ⊢
    exact hW'

/-- A linear map between comodules that commutes with the action of all linear functionals,
as a module map over the free algebra. -/
def actLinearMap {M N : FDComod k A} (f : M →ₗ[k] N)
    (hf : ∀ φ : A →ₗ[k] k, f ∘ₗ act φ M = act φ N ∘ₗ f) :
    M →ₗ[FreeAlgebra k (A →ₗ[k] k)] N where
  toFun := f
  map_add' := f.map_add
  map_smul' := by
    intro x
    induction x using FreeAlgebra.induction with
    | grade0 c =>
      intro v
      rw [algebraMap_smul_eq, RingHom.id_apply, algebraMap_smul_eq, map_smul]
    | grade1 φ =>
      intro v
      rw [ι_smul, RingHom.id_apply, ι_smul, ← LinearMap.comp_apply, hf, LinearMap.comp_apply]
    | mul x y hx hy =>
      intro v
      rw [mul_smul, hx, hy, RingHom.id_apply, RingHom.id_apply, RingHom.id_apply, mul_smul]
    | add x y hx hy =>
      intro v
      rw [add_smul, map_add, hx, hy, RingHom.id_apply, RingHom.id_apply, RingHom.id_apply,
        add_smul]

@[simp]
theorem actLinearMap_apply {M N : FDComod k A} (f : M →ₗ[k] N)
    (hf : ∀ φ : A →ₗ[k] k, f ∘ₗ act φ M = act φ N ∘ₗ f) (v : M) :
    actLinearMap f hf v = f v := rfl

/-- A comodule map as a module map over the free algebra. -/
def actLinearMapOfHom {M N : FDComod k A} (f : M ⟶ N) :
    M →ₗ[FreeAlgebra k (A →ₗ[k] k)] N :=
  actLinearMap (Hom.toLinearMap f) fun φ => act_comm φ f

@[simp]
theorem actLinearMapOfHom_apply {M N : FDComod k A} (f : M ⟶ N) (v : M) :
    actLinearMapOfHom f v = Hom.toLinearMap f v := rfl

/-- A module map over the free algebra between comodules is a comodule map. -/
def homOfActLinearMap {M N : FDComod k A} (g : M →ₗ[FreeAlgebra k (A →ₗ[k] k)] N) : M ⟶ N :=
  ⟨g.restrictScalars k, mem_homSubmodule_of_forall_act_comm _ fun φ => LinearMap.ext fun v => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.restrictScalars_apply, ← ι_smul, ← ι_smul, map_smul]⟩

@[simp]
theorem toLinearMap_homOfActLinearMap {M N : FDComod k A}
    (g : M →ₗ[FreeAlgebra k (A →ₗ[k] k)] N) (v : M) :
    Hom.toLinearMap (homOfActLinearMap g) v = g v := rfl

/-- A simple comodule is a simple module over the free algebra on the linear functionals. -/
theorem isSimpleModule_of_simple (N : FDComod k A) [Simple N] :
    IsSimpleModule (FreeAlgebra k (A →ₗ[k] k)) N := by
  have hN : Nontrivial N :=
    Module.nontrivial_of_finrank_pos (R := k) (Nat.pos_of_ne_zero (finrank_ne_zero_of_simple N))
  have hnt : Nontrivial (Submodule (FreeAlgebra k (A →ₗ[k] k)) N) :=
    (Submodule.nontrivial_iff _).2 hN
  refine (isSimpleModule_iff _ _).2 { toNontrivial := hnt, eq_bot_or_eq_top := fun U => ?_ }
  rcases eq_bot_or_eq_top_of_simple N (U.restrictScalars k) (act_mem_of_mem N U) with h | h
  · exact Or.inl ((Submodule.restrictScalars_eq_bot_iff _ _ _).1 h)
  · exact Or.inr ((Submodule.restrictScalars_eq_top_iff _ _ _).1 h)

/-- A comodule that is a semisimple module over the free algebra on the linear functionals is
a semisimple object of the category of comodules. -/
theorem isSemisimpleObject_of_isSemisimpleModule (N : FDComod k A)
    (h : IsSemisimpleModule (FreeAlgebra k (A →ₗ[k] k)) N) : TensorCat.IsSemisimpleObject N := by
  induction hn : Module.finrank k N using Nat.strong_induction_on generalizing N with
  | _ n ih =>
    by_cases h0 : Module.finrank k N = 0
    · exact TensorCat.isSemisimpleObject_of_isZero (isZero_of_finrank_eq_zero N h0)
    · obtain ⟨Z, p, hZ, hp⟩ := exists_simple_quotient N h0
      obtain ⟨s', hs'⟩ := IsSemisimpleModule.lifting_property (actLinearMapOfHom p) hp
        LinearMap.id
      let s : Z ⟶ N := homOfActLinearMap s'
      have hsp : s ≫ p = 𝟙 Z := hom_ext (LinearMap.ext fun z => LinearMap.congr_fun hs' z)
      have hK : IsSemisimpleModule (FreeAlgebra k (A →ₗ[k] k)) (kernel p) :=
        IsSemisimpleModule.of_injective (actLinearMapOfHom (kernelι p)) (kernelι_injective p)
      have hadd := finrank_of_shortExact (shortExact_kernelι p hp)
      change Module.finrank k N = Module.finrank k (kernel p) + Module.finrank k Z at hadd
      have hZ0 := finrank_ne_zero_of_simple Z
      have hKss : TensorCat.IsSemisimpleObject (kernel p) := ih _ (by omega) (kernel p) hK rfl
      have hmono : Mono (kernelι p) := mono_of_injective (kernelι_injective p)
      have hq : (𝟙 N - p ≫ s) ≫ p = 0 := by
        rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hsp, Category.comp_id,
          sub_self]
      let b : BinaryBicone Z (kernel p) :=
        { pt := N
          fst := p
          snd := kernelLift p (𝟙 N - p ≫ s) hq
          inl := s
          inr := kernelι p
          inl_fst := hsp
          inl_snd := by
            rw [← cancel_mono (kernelι p), Category.assoc, kernelLift_ι, Preadditive.comp_sub,
              Category.comp_id, ← Category.assoc, hsp, Category.id_comp, sub_self, zero_comp]
          inr_fst := kernelι_comp p
          inr_snd := by
            rw [← cancel_mono (kernelι p), Category.assoc, kernelLift_ι, Preadditive.comp_sub,
              Category.comp_id, ← Category.assoc, kernelι_comp, zero_comp, sub_zero,
              Category.id_comp] }
      have hb : b.IsBilimit := isBinaryBilimitOfTotal b (by
        change p ≫ s + kernelLift p (𝟙 N - p ≫ s) hq ≫ kernelι p = 𝟙 N
        rw [kernelLift_ι, add_sub_cancel])
      exact TensorCat.isSemisimpleObject_of_binaryBicone b hb hZ hKss

/-- An act-semisimple comodule is a semisimple object of the category of comodules: a finite
direct sum of simple comodules. -/
theorem IsActSemisimple.isSemisimpleObject {N : FDComod k A} (h : IsActSemisimple N) :
    TensorCat.IsSemisimpleObject N :=
  isSemisimpleObject_of_isSemisimpleModule N ((isSemisimpleModule_iff_isActSemisimple N).2 h)

end ActModule

section Transfer

variable {k : Type u} {A : Type v} [Field k] [AddCommGroup A] [Module k A] [Coalgebra k A]

attribute [local instance] actModule

variable (k A) in
/-- The free algebra on the linear functionals on the coalgebra acts on the coalgebra, a
functional `φ` acting by `regAct φ`. -/
def regActAlgHom : FreeAlgebra k (A →ₗ[k] k) →ₐ[k] Module.End k A :=
  FreeAlgebra.lift k regAct

/-- The coalgebra as a module over the free algebra on its linear functionals. -/
abbrev regModule : Module (FreeAlgebra k (A →ₗ[k] k)) A :=
  Module.compHom A (regActAlgHom k A).toRingHom

attribute [local instance] regModule

theorem regModule_smul_def (x : FreeAlgebra k (A →ₗ[k] k)) (a : A) :
    x • a = regActAlgHom k A x a := rfl

theorem reg_ι_smul (φ : A →ₗ[k] k) (a : A) : FreeAlgebra.ι k φ • a = regAct φ a := by
  rw [regModule_smul_def, regActAlgHom, FreeAlgebra.lift_ι_apply]

theorem reg_algebraMap_smul_eq (c : k) (a : A) :
    algebraMap k (FreeAlgebra k (A →ₗ[k] k)) c • a = c • a := by
  rw [regModule_smul_def, AlgHom.commutes, Module.algebraMap_end_apply]

/-- The coefficient map of a functional on a comodule, as a module map over the free algebra
on the linear functionals on the coalgebra. -/
def coeffLinearMap (N : FDComod k A) (ξ : N →ₗ[k] k) :
    N →ₗ[FreeAlgebra k (A →ₗ[k] k)] A where
  toFun := coeffMap N ξ
  map_add' := (coeffMap N ξ).map_add
  map_smul' := by
    intro x
    induction x using FreeAlgebra.induction with
    | grade0 c =>
      intro v
      rw [algebraMap_smul_eq, RingHom.id_apply, reg_algebraMap_smul_eq, map_smul]
    | grade1 φ =>
      intro v
      rw [ι_smul, RingHom.id_apply, reg_ι_smul, coeffMap_act]
    | mul x y hx hy =>
      intro v
      rw [mul_smul, hx, hy, RingHom.id_apply, RingHom.id_apply, RingHom.id_apply, mul_smul]
    | add x y hx hy =>
      intro v
      rw [add_smul, map_add, hx, hy, RingHom.id_apply, RingHom.id_apply, RingHom.id_apply,
        add_smul]

@[simp]
theorem coeffLinearMap_apply (N : FDComod k A) (ξ : N →ₗ[k] k) (v : N) :
    coeffLinearMap N ξ v = coeffMap N ξ v := rfl

open scoped Classical in
/-- All coefficient maps of a family of comodules together, as one module map from the direct
sum of copies of the comodules, one for each functional, to the coalgebra. -/
noncomputable def totalCoeff {ι : Type*} (W : ι → FDComod k A) :
    (Π₀ t : Σ j, (W j →ₗ[k] k), W t.1) →ₗ[FreeAlgebra k (A →ₗ[k] k)] A :=
  DFinsupp.lsum ℕ fun t => coeffLinearMap (W t.1) t.2

/-- The matrix coefficients of the members of a family lie in the image of the total
coefficient map. -/
theorem mem_range_totalCoeff {ι : Type*} (W : ι → FDComod k A) {a : A}
    (ha : a ∈ ⨆ j, coeffSpan (W j)) : a ∈ LinearMap.range (totalCoeff W) := by
  classical
  refine Submodule.iSup_induction _ (motive := (· ∈ LinearMap.range (totalCoeff W))) ha ?_
    (zero_mem _) fun _ _ => add_mem
  intro j a ha
  refine Submodule.iSup_induction _ (motive := (· ∈ LinearMap.range (totalCoeff W))) ha ?_
    (zero_mem _) fun _ _ => add_mem
  rintro ξ _ ⟨v, rfl⟩
  refine ⟨DFinsupp.single ⟨j, ξ⟩ v, ?_⟩
  rw [totalCoeff, DFinsupp.lsum_single]
  rfl

/-- A comodule whose matrix coefficients lie in the span of those of a family embeds, as a
module over the free algebra, into a finite power of the image of the total coefficient map of
the family. -/
theorem exists_linearMap_range_totalCoeff {ι : Type*} (W : ι → FDComod k A) (N : FDComod k A)
    (h : coeffSpan N ≤ ⨆ j, coeffSpan (W j)) :
    ∃ κ : Fin (Module.finrank k N) →
        (N →ₗ[FreeAlgebra k (A →ₗ[k] k)] LinearMap.range (totalCoeff W)),
      ∀ v, (∀ i, κ i v = 0) → v = 0 := by
  let b := Module.finBasis k N
  have hmem : ∀ (ξ : N →ₗ[k] k) (v : N),
      coeffLinearMap N ξ v ∈ LinearMap.range (totalCoeff W) :=
    fun ξ v => mem_range_totalCoeff W (h (coeffMap_mem_coeffSpan N ξ v))
  refine ⟨fun i => (coeffLinearMap N (b.coord i)).codRestrict _ (hmem (b.coord i)), ?_⟩
  intro v hv
  rw [← b.forall_coord_eq_zero_iff]
  intro i
  have h1 : coeffMap N (b.coord i) v = 0 := congrArg Subtype.val (hv i)
  rw [← counit_coeffMap, h1, map_zero]

/-- A comodule whose matrix coefficients lie in the span of those of a family of comodules
that are semisimple modules over the free algebra is a semisimple module. -/
theorem isSemisimpleModule_of_coeffSpan_le {ι : Type*} (W : ι → FDComod k A)
    (hW : ∀ j, IsSemisimpleModule (FreeAlgebra k (A →ₗ[k] k)) (W j)) (N : FDComod k A)
    (h : coeffSpan N ≤ ⨆ j, coeffSpan (W j)) :
    IsSemisimpleModule (FreeAlgebra k (A →ₗ[k] k)) N := by
  classical
  have hE : IsSemisimpleModule (FreeAlgebra k (A →ₗ[k] k)) (LinearMap.range (totalCoeff W)) :=
    IsSemisimpleModule.range _
  obtain ⟨κ, hκ⟩ := exists_linearMap_range_totalCoeff W N h
  refine IsSemisimpleModule.of_injective (LinearMap.pi κ) ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  exact hκ v fun i => congrFun hv i

/-- A comodule that is a simple module over the free algebra and whose matrix coefficients
lie in the span of those of a family of semisimple modules is a retract of a member of the
family. -/
theorem exists_linearMap_retract_of_coeffSpan_le {ι : Type*} (W : ι → FDComod k A)
    (hW : ∀ j, IsSemisimpleModule (FreeAlgebra k (A →ₗ[k] k)) (W j)) (N : FDComod k A)
    [IsSimpleModule (FreeAlgebra k (A →ₗ[k] k)) N] (h : coeffSpan N ≤ ⨆ j, coeffSpan (W j)) :
    ∃ (j : ι) (i : N →ₗ[FreeAlgebra k (A →ₗ[k] k)] W j)
      (r : W j →ₗ[FreeAlgebra k (A →ₗ[k] k)] N), r ∘ₗ i = LinearMap.id := by
  classical
  have hE : IsSemisimpleModule (FreeAlgebra k (A →ₗ[k] k)) (LinearMap.range (totalCoeff W)) :=
    IsSemisimpleModule.range _
  obtain ⟨κ, hκ⟩ := exists_linearMap_range_totalCoeff W N h
  have hN : Nontrivial N := IsSimpleModule.nontrivial (FreeAlgebra k (A →ₗ[k] k)) N
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : N)
  obtain ⟨i₀, hi₀⟩ : ∃ i, κ i ≠ 0 := by
    by_contra hall
    exact hv₀ (hκ v₀ fun i => by
      rw [not_not.1 (not_exists.1 hall i), LinearMap.zero_apply])
  obtain ⟨p, hp⟩ := IsSemisimpleModule.extension_property (κ i₀)
    (LinearMap.injective_of_ne_zero hi₀) LinearMap.id
  have hg : p ∘ₗ (totalCoeff W).rangeRestrict ≠ 0 := by
    intro hg0
    have hp0 : p = 0 := by
      refine LinearMap.ext fun a => ?_
      obtain ⟨a, x, rfl⟩ := a
      exact LinearMap.congr_fun hg0 x
    rw [hp0, LinearMap.zero_comp] at hp
    exact hv₀ (LinearMap.congr_fun hp v₀).symm
  obtain ⟨t, ht⟩ : ∃ t, (p ∘ₗ (totalCoeff W).rangeRestrict) ∘ₗ DFinsupp.lsingle t ≠ 0 := by
    by_contra hall
    exact hg (DFinsupp.lhom_ext' fun t => by
      rw [not_not.1 (not_exists.1 hall t), LinearMap.zero_comp])
  have hWt := hW t.1
  obtain ⟨i, hi⟩ := IsSemisimpleModule.lifting_property _
    (LinearMap.surjective_of_ne_zero ht) LinearMap.id
  exact ⟨t.1, i, _, hi⟩

/-- The transfer of act-semisimplicity along matrix coefficients, for a coalgebra whose
underlying additive monoid is a group. -/
theorem IsActSemisimple.of_coeffSpan_le_aux {ι : Type*} (W : ι → FDComod k A)
    (hW : ∀ j, IsActSemisimple (W j)) (N : FDComod k A)
    (h : coeffSpan N ≤ ⨆ j, coeffSpan (W j)) : IsActSemisimple N :=
  (isSemisimpleModule_iff_isActSemisimple N).1 (isSemisimpleModule_of_coeffSpan_le W
    (fun j => (isSemisimpleModule_iff_isActSemisimple (W j)).2 (hW j)) N h)

/-- Simple comodules are retracts of the members of an act-semisimple family carrying their
matrix coefficients, for a coalgebra whose underlying additive monoid is a group. -/
theorem exists_retract_of_coeffSpan_le_aux {ι : Type*} (W : ι → FDComod k A)
    (hW : ∀ j, IsActSemisimple (W j)) (N : FDComod k A) [Simple N]
    (h : coeffSpan N ≤ ⨆ j, coeffSpan (W j)) :
    ∃ (j : ι) (i : N ⟶ W j) (r : W j ⟶ N), i ≫ r = 𝟙 N := by
  have hN := isSimpleModule_of_simple N
  obtain ⟨j, i, r, hir⟩ := exists_linearMap_retract_of_coeffSpan_le W
    (fun j => (isSemisimpleModule_iff_isActSemisimple (W j)).2 (hW j)) N h
  exact ⟨j, homOfActLinearMap i, homOfActLinearMap r,
    hom_ext (LinearMap.ext fun v => LinearMap.congr_fun hir v)⟩

end Transfer

section Main

variable {k : Type u} {A : Type v} [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- **Transfer of semisimplicity along matrix coefficients.** Let `W j` be a family of
act-semisimple comodules. A comodule whose matrix coefficients lie in the span of the matrix
coefficients of the `W j` is act-semisimple. -/
theorem IsActSemisimple.of_coeffSpan_le {ι : Type*} (W : ι → FDComod k A)
    (hW : ∀ j, IsActSemisimple (W j)) (N : FDComod k A)
    (h : coeffSpan N ≤ ⨆ j, coeffSpan (W j)) : IsActSemisimple N := by
  let _ : AddCommGroup A := Module.addCommMonoidToAddCommGroup k
  exact IsActSemisimple.of_coeffSpan_le_aux W hW N h

/-- Let `W j` be a family of act-semisimple comodules. A simple comodule whose matrix
coefficients lie in the span of the matrix coefficients of the `W j` is a retract of one of
them. -/
theorem exists_retract_of_coeffSpan_le {ι : Type*} (W : ι → FDComod k A)
    (hW : ∀ j, IsActSemisimple (W j)) (N : FDComod k A) [Simple N]
    (h : coeffSpan N ≤ ⨆ j, coeffSpan (W j)) :
    ∃ (j : ι) (i : N ⟶ W j) (r : W j ⟶ N), i ≫ r = 𝟙 N := by
  let _ : AddCommGroup A := Module.addCommMonoidToAddCommGroup k
  exact exists_retract_of_coeffSpan_le_aux W hW N h

/-- **Semisimplicity of the category of comodules.** If the matrix coefficients of a family of
act-semisimple comodules span the coalgebra, then every finite-dimensional comodule is a
semisimple object. -/
theorem isSemisimple_of_iSup_coeffSpan_eq_top {ι : Type*} (W : ι → FDComod k A)
    (hW : ∀ j, IsActSemisimple (W j)) (h : ⨆ j, coeffSpan (W j) = ⊤) :
    TensorCat.IsSemisimple (FDComod k A) :=
  ⟨fun N => (IsActSemisimple.of_coeffSpan_le W hW N (h ▸ le_top)).isSemisimpleObject⟩

/-- If the matrix coefficients of a family of act-semisimple comodules span the coalgebra,
then every simple comodule is a retract of a member of the family. -/
theorem exists_retract_of_iSup_coeffSpan_eq_top {ι : Type*} (W : ι → FDComod k A)
    (hW : ∀ j, IsActSemisimple (W j)) (h : ⨆ j, coeffSpan (W j) = ⊤) (N : FDComod k A)
    [Simple N] : ∃ (j : ι) (i : N ⟶ W j) (r : W j ⟶ N), i ≫ r = 𝟙 N :=
  exists_retract_of_coeffSpan_le W hW N (h ▸ le_top)

end Main

end FDComod
