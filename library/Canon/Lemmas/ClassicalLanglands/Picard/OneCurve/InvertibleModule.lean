import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.PicardGroup

/-!
# Invertible modules over a domain at a point

An invertible module over a domain embeds in the ring by every non-zero form. Hence its fibre at
a point `ev : B → k` is a line, and its quotient by a non-zero submodule is finite over `k` when
those of `B` by non-zero ideals are.
-/

open scoped TensorProduct

universe u v

namespace ClassicalLanglands.Picard

section Invertible

variable {B : Type u} [CommRing B] [IsDomain B] {M : Type v} [AddCommGroup M] [Module B M]
  [Module.Invertible B M]

/-- For a form `φ` on an invertible module, `φ x • y = φ y • x`. -/
theorem dual_apply_smul_comm (φ : Module.Dual B M) (x y : M) : φ x • y = φ y • x := by
  by_cases hφ : φ = 0
  · simp [hφ]
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, φ m₀ ≠ 0 := by
    by_contra! h
    exact hφ (LinearMap.ext h)
  obtain ⟨c, hc⟩ :=
    (Module.Invertible.toModuleEnd_bijective B M).2 (φ.smulRight x)
  have hc' : ∀ m, c • m = φ m • x := fun m ↦ LinearMap.congr_fun hc m
  have h : c * φ m₀ = φ x * φ m₀ := by
    simpa [mul_comm] using congrArg φ (hc' m₀)
  rw [← hc' y, mul_right_cancel₀ hm₀ h]

omit [IsDomain B] in
/-- Forms separate the elements of an invertible module from zero. -/
theorem exists_dual_apply_ne_zero {x : M} (hx : x ≠ 0) : ∃ φ : Module.Dual B M, φ x ≠ 0 := by
  obtain ⟨σ, hσ⟩ := Module.projective_def'.1 (inferInstance : Module.Projective B M)
  by_contra! h
  refine hx ?_
  have hσx : σ x = 0 := Finsupp.ext fun i ↦ h ((Finsupp.lapply i).comp σ)
  rw [← LinearMap.id_apply (R := B) x, ← hσ, LinearMap.comp_apply, hσx, map_zero]

omit [IsDomain B] in
/-- No proper ideal contains all values of the forms on an invertible module. -/
theorem exists_dual_apply_notMem {p : Ideal B} (hp : p ≠ ⊤) :
    ∃ (φ : Module.Dual B M) (m : M), φ m ∉ p := by
  by_contra! h
  refine hp ((Ideal.eq_top_iff_one p).2 ?_)
  obtain ⟨z, hz⟩ := (Module.Invertible.bijective (R := B) (M := M)).2 1
  rw [← hz]
  clear hz
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul φ m => rw [contractLeft_apply]; exact h φ m
  | add z w hz hw => rw [map_add]; exact add_mem hz hw

/-- An invertible module over a domain has no torsion. -/
theorem eq_zero_of_smul_eq_zero {b : B} {x : M} (hb : b ≠ 0) (h : b • x = 0) : x = 0 := by
  by_contra hx
  obtain ⟨φ, hφ⟩ := exists_dual_apply_ne_zero (B := B) hx
  exact mul_ne_zero hb hφ (by rw [← smul_eq_mul, ← map_smul, h, map_zero])

/-- A non-zero element of an invertible module generates the module up to a non-zero factor. -/
theorem exists_ne_zero_forall_smul_mem_span {x : M} (hx : x ≠ 0) :
    ∃ a : B, a ≠ 0 ∧ ∀ m, a • m ∈ Submodule.span B {x} := by
  obtain ⟨φ, hφ⟩ := exists_dual_apply_ne_zero (B := B) hx
  exact ⟨φ x, hφ, fun m ↦ Submodule.mem_span_singleton.2
    ⟨φ m, (dual_apply_smul_comm φ x m).symm⟩⟩

variable {k : Type*} [Field k] [Algebra k B] [Module k M] [IsScalarTower k B M]

variable (M) in
omit [IsDomain B] in
/-- A form on the fibre at a point. -/
theorem exists_fibreForm (ev : B →ₐ[k] k) :
    ∃ ε : M →ₗ[k] k, ε ≠ 0 ∧ ∀ (b : B) (m : M), ε (b • m) = ev b * ε m := by
  obtain ⟨φ, m, hm⟩ := exists_dual_apply_notMem (M := M) (RingHom.ker_ne_top ev.toRingHom)
  refine ⟨ev.toLinearMap.comp (φ.restrictScalars k), fun h ↦ hm ?_, fun b x ↦ by simp⟩
  exact LinearMap.congr_fun h m

/-- The kernel of a non-zero form on the fibre at a point is the maximal ideal times the
module. -/
theorem fibreForm_eq_zero_iff {ev : B →ₐ[k] k} {ε : M →ₗ[k] k} (hε : ε ≠ 0)
    (hsmul : ∀ (b : B) (m : M), ε (b • m) = ev b * ε m) (m : M) :
    ε m = 0 ↔ m ∈ RingHom.ker ev.toRingHom • (⊤ : Submodule B M) := by
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · obtain ⟨φ, m₀, hm₀⟩ := exists_dual_apply_notMem (M := M) (RingHom.ker_ne_top ev.toRingHom)
    replace hm₀ : ev (φ m₀) ≠ 0 := hm₀
    have key : ∀ y, ev (φ m₀) * ε y = ev (φ y) * ε m₀ := fun y ↦ by
      rw [← hsmul, ← hsmul, dual_apply_smul_comm φ m₀ y]
    have hε₀ : ε m₀ ≠ 0 := fun h ↦ hε (LinearMap.ext fun y ↦ by
      simpa [h, hm₀] using key y)
    have h₁ : φ m₀ • m ∈ RingHom.ker ev.toRingHom • (⊤ : Submodule B M) := by
      rw [dual_apply_smul_comm φ m₀ m]
      refine Submodule.smul_mem_smul ?_ trivial
      change ev (φ m) = 0
      simpa [hm, hε₀] using (key m).symm
    have h₂ : (φ m₀ - algebraMap k B (ev (φ m₀))) • m ∈
        RingHom.ker ev.toRingHom • (⊤ : Submodule B M) := by
      refine Submodule.smul_mem_smul ?_ trivial
      change ev (φ m₀ - algebraMap k B (ev (φ m₀))) = 0
      simp
    have h₃ := sub_mem h₁ h₂
    rw [← sub_smul, sub_sub_cancel, algebraMap_smul] at h₃
    simpa [smul_smul, hm₀] using Submodule.smul_of_tower_mem _ (ev (φ m₀))⁻¹ h₃
  · refine Submodule.smul_induction_on hm (fun b hb x _ ↦ ?_) (fun x y hx hy ↦ ?_)
    · rw [hsmul, show ev b = 0 from hb, zero_mul]
    · rw [map_add, hx, hy, add_zero]

end Invertible

variable {B : Type u} [CommRing B] {M : Type v} [AddCommGroup M] [Module B M] [Module.Finite B M]
  {k : Type*} [Field k] [Algebra k B] [Module k M] [IsScalarTower k B M]

/-- A quotient of a finite module killed by `a` is finite over `k` if `B / a` is. -/
theorem finite_quotient_of_forall_smul_mem (N : Submodule B M) (a : B)
    [Module.Finite k (B ⧸ Ideal.span {a})] (h : ∀ m, a • m ∈ N) :
    Module.Finite k (M ⧸ N.restrictScalars k) := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := B) (M := M)
  have hle : ∀ g : M, Ideal.span {a} ≤
      LinearMap.ker (LinearMap.toSpanSingleton B (M ⧸ N) (N.mkQ g)) := fun g ↦ by
    rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply,
      ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact h g
  let Ψ : (S → B ⧸ Ideal.span {a}) →ₗ[B] M ⧸ N :=
    ∑ g : S, (Submodule.liftQ _ _ (hle g)).comp (LinearMap.proj g)
  have hgen : ∀ g ∈ S, N.mkQ g ∈ LinearMap.range Ψ := fun g hg ↦
    ⟨Pi.single ⟨g, hg⟩ (Ideal.Quotient.mk _ 1), by
      simp only [Ψ, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
        LinearMap.proj_apply]
      rw [Finset.sum_eq_single (⟨g, hg⟩ : S) (fun g' _ hne ↦ by simp [hne])
        (fun hne ↦ absurd (Finset.mem_univ _) hne), Pi.single_eq_same]
      rw [← Ideal.Quotient.mk_eq_mk, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply,
        one_smul]⟩
  have hsurj : Function.Surjective Ψ := by
    intro q
    obtain ⟨m, rfl⟩ := N.mkQ_surjective q
    have : Submodule.span B (S : Set M) ≤ (LinearMap.range Ψ).comap N.mkQ :=
      Submodule.span_le.2 hgen
    exact this (hS ▸ Submodule.mem_top)
  exact Module.Finite.of_surjective
    ((Submodule.Quotient.restrictScalarsEquiv k N).symm.toLinearMap.comp (Ψ.restrictScalars k))
    ((Submodule.Quotient.restrictScalarsEquiv k N).symm.surjective.comp hsurj)

/-- A finite dimensional subspace stable under an injective map, reached from every vector by
iterates of it, is everything. -/
theorem eq_top_of_forall_exists_iterate_mem {V : Type*} [AddCommGroup V] [Module k V]
    (S : Submodule k V) [FiniteDimensional k S] (T : V →ₗ[k] V) (hT : Function.Injective T)
    (hS : ∀ y ∈ S, T y ∈ S) (h : ∀ y, ∃ n : ℕ, (T^[n]) y ∈ S) : S = ⊤ := by
  have hsurj : Function.Surjective (T.restrict hS) :=
    LinearMap.injective_iff_surjective.1 fun x y hxy ↦
      Subtype.ext (hT (congrArg Subtype.val hxy))
  have step : ∀ y, T y ∈ S → y ∈ S := fun y hy ↦ by
    obtain ⟨z, hz⟩ := hsurj ⟨T y, hy⟩
    exact hT (congrArg Subtype.val hz) ▸ z.2
  refine eq_top_iff.2 fun y _ ↦ ?_
  obtain ⟨n, hn⟩ := h y
  induction n with
  | zero => exact hn
  | succ n ih => exact ih (step _ (by rwa [← Function.iterate_succ_apply' (f := ⇑T)]))

section SameUniverse

variable {B M : Type u} [CommRing B] [AddCommGroup M] [Module B M] [Module.Invertible B M]

/-- The values of the forms at an element times the module are the multiples of the element. -/
theorem range_eval_smul_top [IsDomain B] (y : M) :
    LinearMap.range (Module.Dual.eval B M y) • (⊤ : Submodule B M) = Submodule.span B {y} := by
  refine le_antisymm (Submodule.smul_le.2 ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  · rintro _ ⟨φ, rfl⟩ m -
    exact Submodule.mem_span_singleton.2 ⟨φ m, (dual_apply_smul_comm φ y m).symm⟩
  · obtain ⟨σ, hσ⟩ := Module.projective_def'.1 (inferInstance : Module.Projective B M)
    have hy : Finsupp.linearCombination B id (σ y) = y := LinearMap.congr_fun hσ y
    rw [← hy]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem_smul ⟨(Finsupp.lapply i).comp σ, by rw [hy]; rfl⟩ trivial

/-- An invertible module has, modulo an ideal of finite codimension, the dimension of the
quotient ring. -/
theorem finrank_quotient_smul_top {K : Type u} [Field K] [Algebra K B] [Module K M]
    [IsScalarTower K B M] (I : Ideal B) [Module.Finite K (B ⧸ I)] :
    Module.finrank K (M ⧸ (I • (⊤ : Submodule B M)).restrictScalars K) =
      Module.finrank K (B ⧸ I) := by
  have : IsArtinianRing (B ⧸ I) := .of_finite K _
  have : Module.Free (B ⧸ I) ((B ⧸ I) ⊗[B] M) := inferInstance
  obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.1 this
  exact ((Submodule.Quotient.restrictScalarsEquiv K _) ≪≫ₗ
    (((TensorProduct.quotTensorEquivQuotSMul M I).symm ≪≫ₗ
      e.restrictScalars B).restrictScalars K)).finrank_eq

end SameUniverse

end ClassicalLanglands.Picard
