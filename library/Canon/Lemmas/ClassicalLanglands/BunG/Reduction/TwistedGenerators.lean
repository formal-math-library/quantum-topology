/-
Generators of algebras on two charts glued by a power of the coordinate.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Reduction.Basic
import Mathlib.RingTheory.Adjoin.FG

/-!
# Twisted generators on two charts

Let `C` be generated over `C₀` by the inverse of `t` and over `C₁` by the inverse of `s`, with
`t s = 1`, and let algebras `B₀`, `B₁` over the charts have images generating an algebra `B` over
`C`.  Finitely many generators of the two can be chosen so that they differ on `C` by one power of
`t`; two points of the charts then agree exactly when their values on the generators differ by
this power, so a family of points is a section of a sum of copies of one twisted line bundle.

* `Algebra.exists_twistedGenerators`: the generators.
* `Algebra.exists_glue_iff`: the points that agree.
* `Algebra.EntryAlgebra.baseChange`: restriction of an algebra cut out by the entries of a matrix.
-/

noncomputable section

open TensorProduct

universe u v

namespace Algebra

variable {C₀ C₁ C B₀ B₁ B : Type u} [CommRing C₀] [CommRing C₁] [CommRing C]
  [Algebra C₀ C] [Algebra C₁ C] [CommRing B₀] [Algebra C₀ B₀] [CommRing B₁] [Algebra C₁ B₁]
  [CommRing B] [Algebra C B] [Algebra C₀ B] [Algebra C₁ B] [IsScalarTower C₀ C B]
  [IsScalarTower C₁ C B]

/-- Multiples by high powers of `t` come from the chart. -/
theorem exists_pow_mul_mem_range {t : C₀}
    (ht : ∀ c : C, ∃ m : ℕ, ∃ c₀, algebraMap C₀ C c₀ = algebraMap C₀ C t ^ m * c)
    (j₀ : B₀ →ₐ[C₀] B) (hj₀ : Algebra.adjoin C (Set.range j₀) = ⊤) (b : B) :
    ∃ m : ℕ, ∀ N ≥ m, algebraMap C₀ B t ^ N * b ∈ j₀.range := by
  have htmem : ∀ i : ℕ, algebraMap C₀ B t ^ i ∈ j₀.range := fun i ↦
    pow_mem ((AlgHom.mem_range j₀).2 ⟨algebraMap C₀ B₀ t, j₀.commutes t⟩) i
  suffices h : ∃ m : ℕ, algebraMap C₀ B t ^ m * b ∈ j₀.range by
    obtain ⟨m, hm⟩ := h
    refine ⟨m, fun N hN ↦ ?_⟩
    rw [show N = (N - m) + m by omega, pow_add, mul_assoc]
    exact mul_mem (htmem _) hm
  have hb : b ∈ Algebra.adjoin C (Set.range j₀) := hj₀ ▸ Algebra.mem_top
  induction hb using Algebra.adjoin_induction with
  | mem x hx => exact ⟨0, by rwa [pow_zero, one_mul]⟩
  | algebraMap c =>
    obtain ⟨m, c₀, hc₀⟩ := ht c
    refine ⟨m, (AlgHom.mem_range j₀).2 ⟨algebraMap C₀ B₀ c₀, ?_⟩⟩
    rw [j₀.commutes, IsScalarTower.algebraMap_apply C₀ C B,
      hc₀, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
  | add x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨m', hm'⟩ := hy
    refine ⟨m + m', ?_⟩
    rw [mul_add, pow_add, mul_assoc, mul_assoc]
    refine add_mem ?_ (mul_mem (htmem m) hm')
    rw [mul_left_comm]
    exact mul_mem (htmem m') hm
  | mul x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨m', hm'⟩ := hy
    refine ⟨m + m', ?_⟩
    rw [pow_add, mul_mul_mul_comm]
    exact mul_mem hm hm'

variable {t : C₀} {s : C₁} (hts : algebraMap C₀ C t * algebraMap C₁ C s = 1)
  (j₀ : B₀ →ₐ[C₀] B) (j₁ : B₁ →ₐ[C₁] B)

include hts in
/-- Finitely many generators on the two charts that differ on the overlap by one power of `t`. -/
theorem exists_twistedGenerators [Algebra.FiniteType C₀ B₀] [Algebra.FiniteType C₁ B₁]
    (ht : ∀ c : C, ∃ m : ℕ, ∃ c₀, algebraMap C₀ C c₀ = algebraMap C₀ C t ^ m * c)
    (hs : ∀ c : C, ∃ m : ℕ, ∃ c₁, algebraMap C₁ C c₁ = algebraMap C₁ C s ^ m * c)
    (hj₀ : Algebra.adjoin C (Set.range j₀) = ⊤) (hj₁ : Algebra.adjoin C (Set.range j₁) = ⊤) :
    ∃ (r N : ℕ) (x₀ : Fin r → B₀) (x₁ : Fin r → B₁),
      Algebra.adjoin C₀ (Set.range x₀) = ⊤ ∧ Algebra.adjoin C₁ (Set.range x₁) = ⊤ ∧
        ∀ l, j₀ (x₀ l) = algebraMap C₀ B t ^ N * j₁ (x₁ l) := by
  obtain ⟨G₀, hG₀⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra C₀ B₀).FG)
  obtain ⟨G₁, hG₁⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra C₁ B₁).FG)
  choose m₁ hm₁ using fun g : G₁ ↦ exists_pow_mul_mem_range ht j₀ hj₀ (j₁ g)
  choose m₀ hm₀ using fun g : G₀ ↦ exists_pow_mul_mem_range hs j₁ hj₁ (j₀ g)
  let N := Finset.univ.sup m₀ + Finset.univ.sup m₁
  choose y₀ hy₀ using fun g : G₁ ↦
    hm₁ g N ((Finset.le_sup (Finset.mem_univ g)).trans (Nat.le_add_left _ _))
  choose y₁ hy₁ using fun g : G₀ ↦
    hm₀ g N ((Finset.le_sup (Finset.mem_univ g)).trans (Nat.le_add_right _ _))
  let e := Fintype.equivFin (G₀ ⊕ G₁)
  refine ⟨_, N, Sum.elim (fun g : G₀ ↦ (g : B₀)) y₀ ∘ e.symm,
    Sum.elim y₁ (fun g : G₁ ↦ (g : B₁)) ∘ e.symm, ?_, ?_, fun l ↦ ?_⟩
  · rw [EquivLike.range_comp, Set.Sum.elim_range, Subtype.range_coe_subtype, ← top_le_iff]
    exact hG₀.ge.trans (Algebra.adjoin_mono fun x hx ↦ Or.inl hx)
  · rw [EquivLike.range_comp, Set.Sum.elim_range, Subtype.range_coe_subtype, ← top_le_iff]
    exact hG₁.ge.trans (Algebra.adjoin_mono fun x hx ↦ Or.inr hx)
  · simp only [Function.comp_apply]
    rcases e.symm l with g | g
    · have h1 : algebraMap C₀ B t * algebraMap C₁ B s = 1 := by
        rw [IsScalarTower.algebraMap_apply C₀ C B, IsScalarTower.algebraMap_apply C₁ C B,
          ← map_mul, hts, map_one]
      simp only [Sum.elim_inl]
      rw [show j₁ (y₁ g) = algebraMap C₁ B s ^ N * j₀ g from hy₁ g, ← mul_assoc, ← mul_pow, h1,
        one_pow, one_mul]
    · exact hy₀ g

include hts in
/-- Points of the two charts agree on the overlap exactly when their values on twisted generators
differ by the power of `t`. -/
theorem exists_glue_iff {S : Type v} [CommRing S] [Algebra C S] [Algebra C₀ S] [Algebra C₁ S]
    [IsScalarTower C₀ C S] [IsScalarTower C₁ C S] {r N : ℕ} {x₀ : Fin r → B₀} {x₁ : Fin r → B₁}
    (hx₁ : Algebra.adjoin C₁ (Set.range x₁) = ⊤)
    (hx : ∀ l, j₀ (x₀ l) = algebraMap C₀ B t ^ N * j₁ (x₁ l))
    (hext : ∀ f₀ : B₀ →ₐ[C₀] S, ∃ f : B →ₐ[C] S, ∀ b, f (j₀ b) = f₀ b)
    (f₀ : B₀ →ₐ[C₀] S) (f₁ : B₁ →ₐ[C₁] S) :
    (∃ f : B →ₐ[C] S, (∀ b, f (j₀ b) = f₀ b) ∧ ∀ b, f (j₁ b) = f₁ b) ↔
      ∀ l, f₀ (x₀ l) = algebraMap C₀ S t ^ N * f₁ (x₁ l) := by
  have hu : algebraMap C₁ S s * algebraMap C₀ S t = 1 := by
    rw [IsScalarTower.algebraMap_apply C₀ C S, IsScalarTower.algebraMap_apply C₁ C S, ← map_mul,
      mul_comm, hts, map_one]
  constructor
  · rintro ⟨f, h₀, h₁⟩ l
    rw [← h₀, hx, map_mul, map_pow, h₁, IsScalarTower.algebraMap_apply C₀ C B, f.commutes,
      ← IsScalarTower.algebraMap_apply]
  · intro h
    obtain ⟨f, hf⟩ := hext f₀
    refine ⟨f, hf, fun b ↦ DFunLike.congr_fun (AlgHom.ext_of_adjoin_eq_top hx₁ ?_ :
      (f.restrictScalars C₁).comp j₁ = f₁) b⟩
    rintro _ ⟨l, rfl⟩
    have h2 := h l
    rw [← hf, hx, map_mul, map_pow, IsScalarTower.algebraMap_apply C₀ C B, f.commutes,
      ← IsScalarTower.algebraMap_apply] at h2
    calc f (j₁ (x₁ l))
        = (algebraMap C₁ S s * algebraMap C₀ S t) ^ N * f (j₁ (x₁ l)) := by
          rw [hu, one_pow, one_mul]
      _ = (algebraMap C₁ S s * algebraMap C₀ S t) ^ N * f₁ (x₁ l) := by
          rw [mul_pow, mul_assoc, h2, mul_assoc]
      _ = f₁ (x₁ l) := by rw [hu, one_pow, one_mul]

namespace EntryAlgebra

variable {k R R' B : Type u} [CommRing k] [CommRing R] [Algebra k R] [CommRing B] [Algebra k B]
  [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R'] {N : ℕ}
  (u : Fin N → Fin N → B) (e : Matrix (Fin N) (Fin N) R)

instance (priority := 100) (e' : Matrix (Fin N) (Fin N) R') : Algebra R (EntryAlgebra k u e') :=
  inferInstanceAs (Algebra R (_ ⧸ entryIdeal k u e'))

instance (e' : Matrix (Fin N) (Fin N) R') : IsScalarTower R R' (EntryAlgebra k u e') :=
  inferInstanceAs (IsScalarTower R R' (_ ⧸ entryIdeal k u e'))

instance (e' : Matrix (Fin N) (Fin N) R') : IsScalarTower k R (EntryAlgebra k u e') :=
  inferInstanceAs (IsScalarTower k R (_ ⧸ entryIdeal k u e'))

/-- Restriction of functions along a map of bases. -/
def baseChange : EntryAlgebra k u e →ₐ[R] EntryAlgebra k u (e.map (algebraMap R R')) :=
  (entryPointsEquiv k u e (EntryAlgebra k u (e.map (algebraMap R R')))).symm
    ⟨(entryPointsEquiv k u (e.map (algebraMap R R')) _ (AlgHom.id R' _)).1, fun r s ↦ by
      rw [(entryPointsEquiv k u (e.map (algebraMap R R')) _ (AlgHom.id R' _)).2 r s,
        Matrix.map_apply, ← IsScalarTower.algebraMap_apply]⟩

/-- Restriction on the generators. -/
theorem baseChange_mk (b : B) :
    baseChange (k := k) (R' := R') u e (mk k u e (1 ⊗ₜ b)) = mk k u (e.map (algebraMap R R')) (1 ⊗ₜ b) := by
  rw [← entryPointsEquiv_apply, baseChange, Equiv.apply_symm_apply]
  rfl

/-- The restricted functions generate the base change. -/
theorem adjoin_range_baseChange :
    Algebra.adjoin R' (Set.range (baseChange (k := k) (R' := R') u e)) = ⊤ := by
  refine Algebra.eq_top_iff.2 fun x ↦ ?_
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective (I := entryIdeal k u (e.map (algebraMap R R'))) x
  show mk k u (e.map (algebraMap R R')) z ∈
    Algebra.adjoin R' (Set.range (baseChange (k := k) (R' := R') u e))
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | add z z' hz hz' => rw [map_add]; exact add_mem hz hz'
  | tmul r b =>
    rw [← mul_one r, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, ← baseChange_mk]
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self _)) _

/-- Points over the old base with values in an algebra over the new one extend. -/
theorem exists_comp_baseChange {S : Type u} [CommRing S] [Algebra k S] [Algebra R S] [Algebra R' S]
    [IsScalarTower k R S] [IsScalarTower k R' S] [IsScalarTower R R' S]
    (f₀ : EntryAlgebra k u e →ₐ[R] S) :
    ∃ f : EntryAlgebra k u (e.map (algebraMap R R')) →ₐ[R'] S,
      ∀ x, f (baseChange (k := k) (R' := R') u e x) = f₀ x := by
  let g : EntryAlgebra k u (e.map (algebraMap R R')) →ₐ[R'] S :=
    (entryPointsEquiv k u (e.map (algebraMap R R')) S).symm
      ⟨(entryPointsEquiv k u e S f₀).1, fun r s ↦ by
        rw [(entryPointsEquiv k u e S f₀).2 r s, Matrix.map_apply,
          ← IsScalarTower.algebraMap_apply]⟩
  refine ⟨g, fun x ↦ ?_⟩
  refine DFunLike.congr_fun ((entryPointsEquiv k u e S).injective (Subtype.ext (AlgHom.ext
    fun b ↦ ?_)) : (g.restrictScalars R).comp (baseChange (k := k) (R' := R') u e) = f₀) x
  rw [entryPointsEquiv_apply, AlgHom.comp_apply, baseChange_mk, AlgHom.restrictScalars_apply,
    ← entryPointsEquiv_apply, Equiv.apply_symm_apply]

end EntryAlgebra

end Algebra
