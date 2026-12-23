import Canon.Algebra.Module.GradedModule.FiniteType
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Noetherian.Basic

open scoped DirectSum

namespace GradedModule

abbrev dimVec (d : ℤ → ℕ) (i : ℤ) : Type := Fin (d i) → ℚ

def deltaZero (i : ℤ) : ℕ := if i = 0 then 1 else 0

def lowerSeq (i : ℤ) : ℕ := if -5 ≤ i then 1 else 0

def upperSeq (i : ℤ) : ℕ := if i ≤ 5 then 1 else 0

theorem nontrivial_dimVec_iff (d : ℤ → ℕ) (i : ℤ) : Nontrivial (dimVec d i) ↔ d i ≠ 0 := by
  constructor
  · intro h hd
    have : IsEmpty (Fin (d i)) := by rw [hd]; infer_instance
    exact not_nontrivial (dimVec d i) h
  · intro hd
    have : Nonempty (Fin (d i)) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    infer_instance

theorem subsingleton_dimVec (d : ℤ → ℕ) (i : ℤ) (h : d i = 0) : Subsingleton (dimVec d i) :=
  not_nontrivial_iff_subsingleton.1 fun hn => (nontrivial_dimVec_iff d i).1 hn h

theorem finiteType_const : FiniteType ℚ (dimVec fun _ => 1) :=
  fun _ => inferInstance

theorem not_finiteType_finsupp : ¬ FiniteType ℚ (fun _ : ℤ => ℕ →₀ ℚ) := fun h =>
  Module.not_finite_of_infinite_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ)) (h 0)

theorem finiteType_of_subsingleton (R : Type*) [Semiring R] [Subsingleton R] {ι : Type*}
    (A : ι → Type*) [∀ i, AddCommMonoid (A i)] [∀ i, Module R (A i)] : FiniteType R A :=
  fun _ => Module.IsNoetherian.finite _ _

theorem finite_directSum_of_isBounded {R : Type*} [Semiring R] {ι : Type*} (A : ι → Type*)
    [∀ i, AddCommMonoid (A i)] [∀ i, Module R (A i)] (hb : IsBounded A) (hf : FiniteType R A) :
    Module.Finite R (⨁ i, A i) := by
  classical
  have : Finite {i | Nontrivial (A i)} := hb.to_subtype
  have : ∀ i : {i | Nontrivial (A i)}, Module.Finite R (A i) := fun i => hf i
  let f := DirectSum.toModule R {i | Nontrivial (A i)} (⨁ i, A i) fun i => DirectSum.lof R ι A i
  refine Module.Finite.of_surjective f fun x => ?_
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero f⟩
  | of i a =>
    by_cases h : Nontrivial (A i)
    · exact ⟨DirectSum.lof R _ (fun j : {i | Nontrivial (A i)} => A j) ⟨i, h⟩ a,
        by simp only [f]; rw [DirectSum.toModule_lof]; rfl⟩
    · have := not_nontrivial_iff_subsingleton.1 h
      exact ⟨0, by rw [map_zero, Subsingleton.elim a 0, map_zero]⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add f a b⟩

theorem not_isBounded_const : ¬ IsBounded (dimVec fun _ => 1) := by
  intro h
  have : {i | Nontrivial (dimVec (fun _ => 1) i)} = Set.univ :=
    Set.eq_univ_of_forall fun i => (nontrivial_dimVec_iff _ i).2 one_ne_zero
  unfold IsBounded at h
  rw [this] at h
  exact Set.infinite_univ h

theorem isBounded_deltaZero : IsBounded (dimVec deltaZero) :=
  (Set.finite_singleton (0 : ℤ)).subset fun i hi => by
    by_contra h
    exact (nontrivial_dimVec_iff deltaZero i).1 hi
      (by unfold deltaZero; rw [if_neg (by simpa using h)])

theorem isBounded_of_subsingleton {ι : Type*} (A : ι → Type*) [∀ i, Subsingleton (A i)] :
    IsBounded A := by
  have : {i | Nontrivial (A i)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun i (hi : Nontrivial (A i)) => not_nontrivial (A i) hi
  unfold IsBounded
  rw [this]
  exact Set.finite_empty

/-- The converse of `finite_directSum_of_isBounded`: a graded module whose direct sum is finitely
generated is bounded and of finite type. The finitely many generators have finitely many non-zero
components in all, and the component map onto `A i` is onto. -/
theorem isBounded_and_finiteType_of_finite_directSum {R : Type*} [Semiring R] {ι : Type*}
    (A : ι → Type*) [∀ i, AddCommMonoid (A i)] [∀ i, Module R (A i)]
    (h : Module.Finite R (⨁ i, A i)) : IsBounded A ∧ FiniteType R A := by
  classical
  refine ⟨?_, fun i => Module.Finite.of_surjective (DirectSum.component R ι A i)
    fun a => ⟨DirectSum.lof R ι A i a, DirectSum.component.lof_self R i a⟩⟩
  obtain ⟨S, hS⟩ := Module.finite_def.1 h
  have hT : (⋃ x ∈ S, {i | x i ≠ 0}).Finite :=
    Set.Finite.biUnion S.finite_toSet fun x _ => DFinsupp.finite_support x
  refine hT.subset fun i (hi : Nontrivial (A i)) => ?_
  by_contra hiT
  have hker : (⊤ : Submodule R (⨁ i, A i)) ≤ LinearMap.ker (DirectSum.component R ι A i) := by
    rw [← hS, Submodule.span_le]
    intro x hx
    by_contra hne
    exact hiT (Set.mem_biUnion hx hne)
  obtain ⟨a, ha⟩ := exists_ne (0 : A i)
  have h0 := hker (Submodule.mem_top (x := DirectSum.lof R ι A i a))
  rw [LinearMap.mem_ker, DirectSum.component.lof_self] at h0
  exact ha h0

/-- The source's characterisation: a graded module is finitely generated, as the direct sum of its
components, precisely when it is bounded and of finite type. -/
theorem finite_directSum_iff {R : Type*} [Semiring R] {ι : Type*} (A : ι → Type*)
    [∀ i, AddCommMonoid (A i)] [∀ i, Module R (A i)] :
    Module.Finite R (⨁ i, A i) ↔ IsBounded A ∧ FiniteType R A :=
  ⟨isBounded_and_finiteType_of_finite_directSum A,
    fun h => finite_directSum_of_isBounded A h.1 h.2⟩

/-- The graded module with `ℚ` in every degree is of finite type, but not finitely generated: it
is not bounded. -/
theorem not_finite_directSum_const : ¬ Module.Finite ℚ (⨁ i : ℤ, dimVec (fun _ => 1) i) :=
  fun h => not_isBounded_const (isBounded_and_finiteType_of_finite_directSum _ h).1

abbrev finsuppDeltaZero (i : ℤ) : Type := Fin (deltaZero i) → ℕ →₀ ℚ

theorem isBounded_finsuppDeltaZero_not_finiteType :
    IsBounded finsuppDeltaZero ∧ ¬ FiniteType ℚ finsuppDeltaZero := by
  refine ⟨(Set.finite_singleton (0 : ℤ)).subset fun i hi => ?_, fun h => ?_⟩
  · by_contra h
    have : IsEmpty (Fin (deltaZero i)) := by
      unfold deltaZero; rw [if_neg (Set.mem_singleton_iff.not.1 h)]; infer_instance
    exact not_nontrivial (finsuppDeltaZero i) hi
  · have : Module.Finite ℚ (Fin 1 → ℕ →₀ ℚ) := h 0
    exact Module.not_finite_of_infinite_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ))
      (Module.Finite.of_surjective (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 1 => ℕ →₀ ℚ) 0)
        fun x => ⟨fun _ => x, rfl⟩)

theorem isBoundedBelow_lowerSeq : IsBoundedBelow (dimVec lowerSeq) :=
  Filter.eventually_atBot.2
    ⟨-6, fun i hi => subsingleton_dimVec _ _ (by unfold lowerSeq; rw [if_neg]; omega)⟩

theorem not_isBoundedAbove_lowerSeq : ¬ IsBoundedAbove (dimVec lowerSeq) := by
  intro h
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 h
  have h := hn (max n (-5)) (le_max_left _ _)
  exact not_nontrivial (dimVec lowerSeq (max n (-5))) ((nontrivial_dimVec_iff _ _).2
    (by unfold lowerSeq; rw [if_pos (le_max_right _ _)]; exact one_ne_zero))

theorem isBoundedAbove_upperSeq : IsBoundedAbove (dimVec upperSeq) :=
  Filter.eventually_atTop.2
    ⟨6, fun i hi => subsingleton_dimVec _ _ (by unfold upperSeq; rw [if_neg]; omega)⟩

theorem not_isBoundedBelow_upperSeq : ¬ IsBoundedBelow (dimVec upperSeq) := by
  intro h
  obtain ⟨n, hn⟩ := Filter.eventually_atBot.1 h
  have h := hn (min n 5) (min_le_left _ _)
  exact not_nontrivial (dimVec upperSeq (min n 5)) ((nontrivial_dimVec_iff _ _).2
    (by unfold upperSeq; rw [if_pos (min_le_right _ _)]; exact one_ne_zero))

theorem isBoundedBelow_isBoundedAbove_of_subsingleton (A : ℤ → Type*)
    [∀ i, Subsingleton (A i)] : IsBoundedBelow A ∧ IsBoundedAbove A :=
  ⟨Filter.Eventually.of_forall fun _ => inferInstance,
    Filter.Eventually.of_forall fun _ => inferInstance⟩

theorem isBoundedBelow_isBoundedAbove_of_isBounded (A : ℤ → Type*) (h : IsBounded A) :
    IsBoundedBelow A ∧ IsBoundedAbove A := by
  obtain ⟨m, hm⟩ := Set.Finite.bddBelow h
  obtain ⟨M, hM⟩ := Set.Finite.bddAbove h
  refine ⟨Filter.eventually_atBot.2 ⟨m - 1, fun i hi => ?_⟩,
    Filter.eventually_atTop.2 ⟨M + 1, fun i hi => ?_⟩⟩
  · refine not_nontrivial_iff_subsingleton.1 fun hn => ?_
    have := hm (show i ∈ {i | Nontrivial (A i)} from hn)
    omega
  · refine not_nontrivial_iff_subsingleton.1 fun hn => ?_
    have := hM (show i ∈ {i | Nontrivial (A i)} from hn)
    omega

theorem projective_of_free (R : Type*) [Semiring R] {ι : Type*} (A : ι → Type*)
    [∀ i, AddCommMonoid (A i)] [∀ i, Module R (A i)] [∀ i, Module.Free R (A i)] :
    Projective R A :=
  fun _ => inferInstance

theorem projective_finsupp : Projective ℚ (fun _ : ℤ => ℕ →₀ ℚ) :=
  fun _ => Module.Projective.of_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ))

theorem projective_of_subsingleton (R : Type*) [Semiring R] [Subsingleton R] {ι : Type*}
    (A : ι → Type*) [∀ i, AddCommMonoid (A i)] [∀ i, Module R (A i)] : Projective R A :=
  fun i =>
    have : Subsingleton (A i) := Module.subsingleton R (A i)
    inferInstance

abbrev firstFactor : Submodule (ℚ × ℚ) (ℚ × ℚ) :=
  LinearMap.ker (LinearMap.mulLeft (ℚ × ℚ) ((0, 1) : ℚ × ℚ))

theorem mem_firstFactor {x : ℚ × ℚ} : x ∈ firstFactor ↔ x.2 = 0 := by
  simp [firstFactor, Prod.ext_iff]

theorem projective_firstFactor : Module.Projective (ℚ × ℚ) firstFactor := by
  refine Module.Projective.of_split firstFactor.subtype
    (LinearMap.codRestrict firstFactor (LinearMap.mulLeft (ℚ × ℚ) ((1, 0) : ℚ × ℚ))
      fun x => mem_firstFactor.2 (by simp)) ?_
  refine LinearMap.ext fun x => Subtype.ext ?_
  have hx := mem_firstFactor.1 x.2
  ext <;> simp [hx]

theorem not_free_firstFactor : ¬ Module.Free (ℚ × ℚ) firstFactor := by
  intro hfree
  have : Nontrivial firstFactor := ⟨⟨⟨(1, 0), mem_firstFactor.2 rfl⟩, 0, fun h => by
    simpa using congrArg (fun x : firstFactor => (x : ℚ × ℚ).1) h⟩⟩
  let b := Module.Free.chooseBasis (ℚ × ℚ) firstFactor
  obtain ⟨j⟩ := (inferInstance : Nonempty (Module.Free.ChooseBasisIndex (ℚ × ℚ) firstFactor))
  have hj := mem_firstFactor.1 (b j).2
  have h0 : ((0, 1) : ℚ × ℚ) • b j = 0 := by
    apply Subtype.ext
    ext <;> simp [hj]
  have := congrArg (fun x => b.repr x j) h0
  simp at this

theorem projective_firstFactor_not_free :
    Projective (ℚ × ℚ) (fun _ : ℤ => ↥firstFactor) ∧ ¬ Module.Free (ℚ × ℚ) firstFactor :=
  ⟨fun _ => projective_firstFactor, not_free_firstFactor⟩

theorem not_projective_zmod_two : ¬ Projective ℤ (fun _ : ℤ => ZMod 2) := by
  intro h
  have := h 0
  have hreg : IsSMulRegular (ZMod 2) (2 : ℤ) :=
    Module.IsTorsionFree.isSMulRegular (isRegular_iff_ne_zero.2 two_ne_zero)
  have h2 : (2 : ℤ) • (1 : ZMod 2) = (2 : ℤ) • (0 : ZMod 2) := by decide
  exact absurd (hreg h2) (by decide)

theorem finiteType_rat : FiniteType ℚ (fun _ : ℤ => ℚ) :=
  fun _ => inferInstance

theorem isBounded_fin_two_at_zero : IsBounded (fun i : ℤ => Fin (if i = 0 then 2 else 1)) :=
  (Set.finite_singleton (0 : ℤ)).subset fun i hi => by
    by_contra h
    have hi' : Nontrivial (Fin (if i = 0 then 2 else 1)) := hi
    rw [if_neg (Set.mem_singleton_iff.not.1 h)] at hi'
    exact not_nontrivial _ hi'

theorem isBoundedBelow_fin_two_nonneg :
    IsBoundedBelow (fun i : ℤ => Fin (if 0 ≤ i then 2 else 1)) :=
  Filter.eventually_atBot.2 ⟨-1, fun i hi => by beta_reduce; rw [if_neg (by omega)]; infer_instance⟩

theorem isBoundedAbove_fin_two_nonpos :
    IsBoundedAbove (fun i : ℤ => Fin (if i ≤ 0 then 2 else 1)) :=
  Filter.eventually_atTop.2 ⟨1, fun i hi => by beta_reduce; rw [if_neg (by omega)]; infer_instance⟩

theorem projective_ker_mulLeft :
    Projective (ℚ × ℚ)
      (fun _ : ℤ => ↥(LinearMap.ker (LinearMap.mulLeft (ℚ × ℚ) ((0, 1) : ℚ × ℚ)))) :=
  fun _ => projective_firstFactor

theorem isSplitMono_ofHom_inl_not_surjective :
    CategoryTheory.IsSplitMono (ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)) ∧
      ¬ Function.Surjective (LinearMap.inl ℤ ℤ ℤ) :=
  ⟨CategoryTheory.IsSplitMono.mk'
    { retraction := ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ)
      id := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl) },
    fun h => by
      obtain ⟨x, hx⟩ := h (0, 1)
      rw [LinearMap.inl_apply, Prod.mk.injEq] at hx
      exact absurd hx.2 (by decide)⟩

theorem injective_not_isSplitMono_ofHom_mulLeft_two :
    Function.Injective (LinearMap.mulLeft ℤ (2 : ℤ)) ∧
      ¬ CategoryTheory.IsSplitMono (ModuleCat.ofHom (LinearMap.mulLeft ℤ (2 : ℤ))) := by
  refine ⟨fun x y h => ?_, fun ⟨⟨s⟩⟩ => ?_⟩
  · have h' : 2 * x = 2 * y := h
    omega
  · have h1 : @Eq ℤ (s.retraction.hom (2 * 1)) 1 :=
      congrArg (fun g => ModuleCat.Hom.hom g (1 : ℤ)) s.id
    have h2 : @Eq ℤ (s.retraction.hom (2 * 1)) (2 * s.retraction.hom 1) :=
      map_smul s.retraction.hom (2 : ℤ) (1 : ℤ)
    omega

theorem isSplitEpi_ofHom_fst_not_injective :
    CategoryTheory.IsSplitEpi (ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ)) ∧
      ¬ Function.Injective (LinearMap.fst ℤ ℤ ℤ) :=
  ⟨CategoryTheory.IsSplitEpi.mk'
    { section_ := ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)
      id := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl) },
    fun h => absurd (congrArg Prod.snd (@h (0, 1) (0, 0) rfl)) (by decide)⟩

theorem surjective_not_isSplitEpi_ofHom_zmod_two :
    Function.Surjective (Algebra.linearMap ℤ (ZMod 2)) ∧
      ¬ CategoryTheory.IsSplitEpi (ModuleCat.ofHom (Algebra.linearMap ℤ (ZMod 2))) := by
  refine ⟨fun y => ?_, fun ⟨⟨s⟩⟩ => ?_⟩
  · obtain ⟨x, rfl⟩ := ZMod.intCast_surjective y
    exact ⟨x, by rw [Algebra.linearMap_apply, eq_intCast]⟩
  · have h1 : Algebra.linearMap ℤ (ZMod 2) (s.section_.hom 1) = 1 :=
      congrArg (fun g => ModuleCat.Hom.hom g (1 : ZMod 2)) s.id
    have h3 : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
    have h2 : @Eq ℤ 0 (2 * s.section_.hom 1) := by
      have h := map_smul s.section_.hom (2 : ℤ) (1 : ZMod 2)
      rw [h3, map_zero] at h
      exact h
    have h4 : @Eq ℤ (s.section_.hom 1) 0 := by omega
    rw [h4, map_zero] at h1
    exact absurd h1 (by decide)

/-- Every component of a graded rational vector space is flat as an abelian group: it is
torsion-free. -/
theorem flat_int_dimVec (d : ℤ → ℕ) (i : ℤ) : Module.Flat ℤ (dimVec d i) :=
  inferInstance

/-- A non-zero rational vector space is not projective as an abelian group: a linear map from
it to a free abelian group vanishes, its values being divisible by every integer. -/
theorem not_projective_int_dimVec (d : ℤ → ℕ) (i : ℤ) (h : d i ≠ 0) :
    ¬ Module.Projective ℤ (dimVec d i) := by
  intro hP
  obtain ⟨s, hs⟩ := Module.projective_def.1 hP
  have hzero : ∀ x : dimVec d i, s x = 0 := by
    intro x
    ext p
    have hdvd : ∀ n : ℤ, n ≠ 0 → n ∣ s x p := by
      intro n hn
      have hx : x = n • ((n : ℚ)⁻¹ • x) := by
        rw [← Int.cast_smul_eq_zsmul ℚ n, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.2 hn),
          one_smul]
      refine ⟨s ((n : ℚ)⁻¹ • x) p, ?_⟩
      conv_lhs => rw [hx, map_smul]
      rfl
    have hpos : 0 ≤ |s x p| := abs_nonneg _
    rw [Finsupp.zero_apply]
    exact Int.eq_zero_of_abs_lt_dvd (hdvd (2 * |s x p| + 1) (by omega)) (by omega)
  have hx := hs (fun _ => 1)
  rw [hzero, map_zero] at hx
  exact zero_ne_one (congrFun hx ⟨0, Nat.pos_of_ne_zero h⟩)

/-- The graded abelian group with `ℚ` in degree `0` and zero elsewhere is not projective: its
component in degree `0` is not, although all the others are zero. -/
theorem not_projective_dimVec_deltaZero : ¬ Projective ℤ (dimVec deltaZero) :=
  fun h => not_projective_int_dimVec deltaZero 0 (by decide) (h 0)

/-- Projective is more than flat, and it is asked of every component: the graded abelian group
with `ℚ` in degree `0` and zero elsewhere is flat in every degree and projective in every degree
but `0`, and it is not projective. -/
theorem flat_not_projective_dimVec_deltaZero :
    (∀ i, Module.Flat ℤ (dimVec deltaZero i)) ∧
      (∀ i, i ≠ 0 → Module.Projective ℤ (dimVec deltaZero i)) ∧
      ¬ Projective ℤ (dimVec deltaZero) := by
  refine ⟨flat_int_dimVec deltaZero, fun i hi => ?_, not_projective_dimVec_deltaZero⟩
  have : Subsingleton (dimVec deltaZero i) :=
    subsingleton_dimVec deltaZero i (by unfold deltaZero; rw [if_neg hi])
  infer_instance

end GradedModule
