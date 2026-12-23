import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Positively graded commutative bialgebras are polynomial algebras

Let `H` be a commutative bialgebra over a field `k`, graded by an abelian group `X` compatibly
with the comultiplication, and let `deg : X → ℤ` be a homomorphism which is positive on the
non-zero degrees that occur, the degree zero part being the scalars. For the functions on the
unipotent radical of a Borel subgroup, `X` is the character lattice of a maximal torus and `deg`
is the pairing with a strictly dominant cocharacter.

Choose, in each non-zero degree, lifts of a basis of the quotient by the decomposable elements.
They generate `H`, and in characteristic zero they are algebraically independent: the derivation
`(id ⊗ φ) ∘ Δ` for the coordinate `φ` of a lift of largest degree in a relation is its partial
derivative.

## Main results

* `IsPositiveGrading.counit_eq_zero`, `IsPositiveGrading.comul_sub_mem`: the shape of the counit
  and of the comultiplication.
* `exists_generators`: homogeneous minimal generators exist.
* `Generators.algebraicIndependent`, `Generators.aevalEquiv`: in characteristic zero they
  identify `H` with a polynomial algebra.
* `Generators.finite`: there are finitely many of them if `H` is of finite type.
-/

noncomputable section

open scoped TensorProduct

universe w v

namespace PositiveGradedBialgebra

variable {k : Type*} [Field k] {H : Type v} [CommRing H]
  {X : Type w} [AddCommGroup X] [DecidableEq X]

section Spans

variable [Algebra k H] (𝒜 : X → Submodule k H)

/-- The span of the tensors of homogeneous elements of total degree `x`. -/
def tensorSpan (x : X) : Submodule k (H ⊗[k] H) :=
  Submodule.span k {t | ∃ y z, y + z = x ∧ ∃ a ∈ 𝒜 y, ∃ b ∈ 𝒜 z, a ⊗ₜ[k] b = t}

/-- The span of the tensors of homogeneous elements of non-zero degrees adding up to `x`. -/
def reducedTensorSpan (x : X) : Submodule k (H ⊗[k] H) :=
  Submodule.span k
    {t | ∃ y z, y + z = x ∧ y ≠ 0 ∧ z ≠ 0 ∧ ∃ a ∈ 𝒜 y, ∃ b ∈ 𝒜 z, a ⊗ₜ[k] b = t}

/-- The decomposable elements of degree `x`: the span of the products of homogeneous elements of
non-zero degrees adding up to `x`. -/
def decomposable (x : X) : Submodule k H :=
  Submodule.span k {h | ∃ y z, y + z = x ∧ y ≠ 0 ∧ z ≠ 0 ∧ ∃ a ∈ 𝒜 y, ∃ b ∈ 𝒜 z, a * b = h}

end Spans

variable [Bialgebra k H]

/-- A grading of a bialgebra whose comultiplication preserves the degree, whose degree zero part
consists of scalars and whose other degrees are positive for `deg`. -/
structure IsPositiveGrading (deg : X →+ ℤ) (𝒜 : X → Submodule k H) : Prop where
  comul_mem : ∀ x, ∀ h ∈ 𝒜 x, Coalgebra.comul h ∈ tensorSpan 𝒜 x
  zero_le : 𝒜 0 ≤ 1
  eq_bot : ∀ x, x ≠ 0 → deg x ≤ 0 → 𝒜 x = ⊥

omit [DecidableEq X] in
/-- In a positive grading an element of non-zero degree is zero unless the degree is positive. -/
theorem IsPositiveGrading.deg_pos {deg : X →+ ℤ} {𝒜 : X → Submodule k H}
    (hA : IsPositiveGrading deg 𝒜) {x : X} (hx : x ≠ 0) {h : H} (hh : h ∈ 𝒜 x) (h0 : h ≠ 0) :
    0 < deg x := by
  by_contra hd
  exact h0 ((Submodule.mem_bot k).mp (hA.eq_bot x hx (not_lt.mp hd) ▸ hh))

variable {deg : X →+ ℤ} {𝒜 : X → Submodule k H} [GradedAlgebra 𝒜]

/-- A homogeneous component of a homogeneous element. -/
theorem proj_of_mem {x : X} {h : H} (hh : h ∈ 𝒜 x) (y : X) :
    GradedAlgebra.proj 𝒜 y h = if x = y then h else 0 := by
  rw [GradedAlgebra.proj_apply]
  split_ifs with hxy
  · subst hxy; exact DirectSum.decompose_of_mem_same 𝒜 hh
  · exact DirectSum.decompose_of_mem_ne 𝒜 hh hxy

omit [GradedAlgebra 𝒜] in
theorem IsPositiveGrading.comul_mem_decomp (hA : IsPositiveGrading deg 𝒜) {x : X} {h : H}
    (hh : h ∈ 𝒜 x) : ∃ u ∈ 𝒜 x, ∃ v ∈ 𝒜 x,
      Coalgebra.comul h - (1 ⊗ₜ[k] u + v ⊗ₜ[k] 1) ∈ reducedTensorSpan 𝒜 x := by
  have hspan := hA.comul_mem x h hh
  generalize Coalgebra.comul (R := k) h = t at hspan ⊢
  induction hspan using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨y, z, hyz, a, ha, b, hb, rfl⟩ := ht
    by_cases hy : y = 0
    · subst hy
      obtain ⟨c, rfl⟩ := Submodule.mem_one.mp (hA.zero_le ha)
      rw [zero_add] at hyz; subst hyz
      refine ⟨c • b, Submodule.smul_mem _ c hb, 0, zero_mem _, ?_⟩
      simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul']
    by_cases hz : z = 0
    · subst hz
      obtain ⟨c, rfl⟩ := Submodule.mem_one.mp (hA.zero_le hb)
      rw [add_zero] at hyz; subst hyz
      refine ⟨0, zero_mem _, c • a, Submodule.smul_mem _ c ha, ?_⟩
      simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul']
    have : a ⊗ₜ[k] b ∈ reducedTensorSpan 𝒜 x :=
      Submodule.subset_span ⟨y, z, hyz, hy, hz, a, ha, b, hb, rfl⟩
    exact ⟨0, zero_mem _, 0, zero_mem _, by simpa using this⟩
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | add s t _ _ hs ht =>
    obtain ⟨u, hu, v, hv, hs⟩ := hs
    obtain ⟨u', hu', v', hv', ht⟩ := ht
    refine ⟨u + u', add_mem hu hu', v + v', add_mem hv hv', ?_⟩
    have := add_mem hs ht
    rwa [sub_add_sub_comm, add_add_add_comm, ← TensorProduct.tmul_add,
      ← TensorProduct.add_tmul] at this
  | smul c t _ ht =>
    obtain ⟨u, hu, v, hv, ht⟩ := ht
    refine ⟨c • u, Submodule.smul_mem _ c hu, c • v, Submodule.smul_mem _ c hv, ?_⟩
    have := Submodule.smul_mem _ c ht
    rwa [smul_sub, smul_add, ← TensorProduct.tmul_smul, TensorProduct.smul_tmul'] at this

theorem IsPositiveGrading.counit_eq_zero_and_comul_sub_mem (hA : IsPositiveGrading deg 𝒜)
    {x : X} (hx : x ≠ 0) {h : H} (hh : h ∈ 𝒜 x) :
    Coalgebra.counit (R := k) h = 0 ∧
      Coalgebra.comul h - (1 ⊗ₜ[k] h + h ⊗ₜ[k] 1) ∈ reducedTensorSpan 𝒜 x := by
  obtain ⟨u, hu, v, hv, hr⟩ := hA.comul_mem_decomp hh
  obtain ⟨r, hr, hΔ⟩ : ∃ r ∈ reducedTensorSpan 𝒜 x,
      Coalgebra.comul h = 1 ⊗ₜ[k] u + v ⊗ₜ[k] 1 + r := ⟨_, hr, (add_sub_cancel _ _).symm⟩
  let L : H ⊗[k] H →ₗ[k] H :=
    (TensorProduct.lid k H).toLinearMap ∘ₗ LinearMap.rTensor H (Coalgebra.counit (R := k))
  let R : H ⊗[k] H →ₗ[k] H :=
    (TensorProduct.rid k H).toLinearMap ∘ₗ LinearMap.lTensor H (Coalgebra.counit (R := k))
  have hL : L (Coalgebra.comul h) = h := by simp [L, Coalgebra.rTensor_counit_comul]
  have hR : R (Coalgebra.comul h) = h := by simp [R, Coalgebra.lTensor_counit_comul]
  have key : ∀ s ∈ reducedTensorSpan 𝒜 x,
      GradedAlgebra.proj 𝒜 x (L s) = 0 ∧ GradedAlgebra.proj 𝒜 0 (L s) = 0 ∧
        GradedAlgebra.proj 𝒜 x (R s) = 0 ∧ GradedAlgebra.proj 𝒜 0 (R s) = 0 := by
    intro s hs
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨y, z, hyz, hy, hz, a, ha, b, hb, rfl⟩ := hs
      have h1 : z ≠ x := fun e => hy (by simpa [e] using hyz)
      have h2 : y ≠ x := fun e => hz (by simpa [e] using hyz)
      simp [L, R, proj_of_mem ha, proj_of_mem hb, h1, h2, hy, hz]
    | zero => simp
    | add s t _ _ hs ht => simp [map_add, hs, ht]
    | smul c s _ hs => simp [map_smul, hs]
  obtain ⟨hxL, h0L, hxR, -⟩ := key r hr
  have h1 : (1 : H) ∈ 𝒜 0 := SetLike.one_mem_graded 𝒜
  have eL : h = u + Coalgebra.counit (R := k) v • (1 : H) + L r := by
    conv_lhs => rw [← hL, hΔ]
    simp [L]
  have eR : h = Coalgebra.counit (R := k) u • (1 : H) + v + R r := by
    conv_lhs => rw [← hR, hΔ]
    simp [R]
  have hu' : u = h := by
    have := congr(GradedAlgebra.proj 𝒜 x $eL)
    simp only [map_add, map_smul, proj_of_mem hh, proj_of_mem hu, proj_of_mem h1, hxL, hx.symm,
      if_true, if_false, smul_zero, add_zero] at this
    exact this.symm
  have hv' : v = h := by
    have := congr(GradedAlgebra.proj 𝒜 x $eR)
    simp only [map_add, map_smul, proj_of_mem hh, proj_of_mem hv, proj_of_mem h1, hxR, hx.symm,
      if_true, if_false, smul_zero, add_zero, zero_add] at this
    exact this.symm
  subst hu'; subst hv'
  constructor
  · have := congr(GradedAlgebra.proj 𝒜 0 $eL)
    simp only [map_add, map_smul, proj_of_mem hh, proj_of_mem h1, h0L, hx, if_false, if_true,
      zero_add, add_zero] at this
    simpa using congr(Coalgebra.counit (R := k) $this.symm)
  · rw [hΔ, add_sub_cancel_left]; assumption

/-- The counit kills the homogeneous elements of non-zero degree. -/
theorem IsPositiveGrading.counit_eq_zero (hA : IsPositiveGrading deg 𝒜) {x : X} (hx : x ≠ 0)
    {h : H} (hh : h ∈ 𝒜 x) : Coalgebra.counit (R := k) h = 0 :=
  (hA.counit_eq_zero_and_comul_sub_mem hx hh).1

/-- The comultiplication of a homogeneous element of non-zero degree is
`1 ⊗ h + h ⊗ 1` up to tensors of lower degrees. -/
theorem IsPositiveGrading.comul_sub_mem (hA : IsPositiveGrading deg 𝒜) {x : X} (hx : x ≠ 0)
    {h : H} (hh : h ∈ 𝒜 x) :
    Coalgebra.comul h - (1 ⊗ₜ[k] h + h ⊗ₜ[k] 1) ∈ reducedTensorSpan 𝒜 x :=
  (hA.counit_eq_zero_and_comul_sub_mem hx hh).2

/-- Minimal homogeneous generators: lifts of a basis of the indecomposable elements, with linear
forms that pick out their coordinates. -/
structure Generators (𝒜 : X → Submodule k H) (I : Type*) where
  /-- The degree of a generator. -/
  degree : I → X
  /-- The generator. -/
  elem : I → H
  elem_mem : ∀ i, elem i ∈ 𝒜 (degree i)
  degree_ne_zero : ∀ i, degree i ≠ 0
  le_sup : ∀ x, x ≠ 0 →
    𝒜 x ≤ decomposable 𝒜 x ⊔ Submodule.span k (elem '' {i | degree i = x})
  exists_form : ∀ i, ∃ φ : H →ₗ[k] k, (∀ y, y ≠ degree i → ∀ h ∈ 𝒜 y, φ h = 0) ∧
    (∀ h ∈ decomposable 𝒜 (degree i), φ h = 0) ∧ φ (elem i) = 1 ∧ ∀ j, j ≠ i → φ (elem j) = 0

variable (deg 𝒜) in
/-- Minimal homogeneous generators exist. -/
theorem exists_generators :
    ∃ I : Type (max w v), Nonempty (Generators (k := k) 𝒜 I) := by
  classical
  let D : ∀ x, Submodule k (𝒜 x) := fun x => (decomposable 𝒜 x).comap (𝒜 x).subtype
  let b := fun x => Module.Free.chooseBasis k (𝒜 x ⧸ D x)
  let I := Σ x : {x : X // x ≠ 0}, Module.Free.ChooseBasisIndex k (𝒜 x.1 ⧸ D x.1)
  choose e he using fun i : I => (D i.1.1).mkQ_surjective (b i.1.1 i.2)
  refine ⟨I, ⟨{
    degree := fun i => i.1.1
    elem := fun i => (e i : H)
    elem_mem := fun i => (e i).2
    degree_ne_zero := fun i => i.1.2
    le_sup := ?_
    exists_form := ?_ }⟩⟩
  · intro x hx h hh
    have htop : (⊤ : Submodule k (𝒜 x)) ≤
        D x ⊔ Submodule.span k (Set.range fun j => e ⟨⟨x, hx⟩, j⟩) := by
      intro a _
      have ha : (D x).mkQ a ∈
          Submodule.map (D x).mkQ (Submodule.span k (Set.range fun j => e ⟨⟨x, hx⟩, j⟩)) := by
        rw [Submodule.map_span, ← Set.range_comp, show ((D x).mkQ ∘ fun j => e ⟨⟨x, hx⟩, j⟩) =
          b x from funext fun j => he ⟨⟨x, hx⟩, j⟩]
        simp [(b x).span_eq]
      obtain ⟨c, hc, hca⟩ := Submodule.mem_map.mp ha
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hca
      have := Submodule.sub_mem _ (Submodule.mem_sup_right (S := D x) hc)
        (Submodule.mem_sup_left hca)
      simpa using this
    have := Submodule.mem_map_of_mem (f := (𝒜 x).subtype) (htop (Submodule.mem_top (x := ⟨h, hh⟩)))
    rw [Submodule.map_sup, Submodule.map_span, ← Set.range_comp] at this
    refine SetLike.le_def.mp (sup_le_sup (Submodule.map_comap_le _ _) (Submodule.span_mono ?_)) this
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨⟨x, hx⟩, j⟩, rfl, rfl⟩
  · rintro i
    let φ : H →ₗ[k] k := (b i.1.1).coord i.2 ∘ₗ (D i.1.1).mkQ ∘ₗ
      (DirectSum.component k X (fun x => 𝒜 x) i.1.1) ∘ₗ (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap
    have hφ : ∀ (a : 𝒜 i.1.1), φ a = (b i.1.1).coord i.2 ((D i.1.1).mkQ a) := by
      intro a
      change (b i.1.1).coord i.2 ((D i.1.1).mkQ (DirectSum.decompose 𝒜 (a : H) i.1.1)) = _
      rw [DirectSum.decompose_coe, DirectSum.of_eq_same]
    have hφ0 : ∀ y, y ≠ i.1.1 → ∀ h ∈ 𝒜 y, φ h = 0 := by
      intro y hy h hh
      have : DirectSum.decompose 𝒜 h i.1.1 = 0 :=
        Subtype.ext (DirectSum.decompose_of_mem_ne 𝒜 hh hy)
      change (b i.1.1).coord i.2 ((D i.1.1).mkQ (DirectSum.decompose 𝒜 h i.1.1)) = 0
      rw [this, map_zero, map_zero]
    refine ⟨φ, hφ0, fun h hh => ?_, ?_, ?_⟩
    · have hle : decomposable 𝒜 i.1.1 ≤ 𝒜 i.1.1 := Submodule.span_le.mpr
        (by rintro _ ⟨y, z, hyz, -, -, a, ha, b, hb, rfl⟩; exact hyz ▸ SetLike.mul_mem_graded ha hb)
      rw [hφ ⟨h, hle hh⟩]
      have : ((D i.1.1).mkQ ⟨h, hle hh⟩) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hh
      rw [this, map_zero]
    · rw [hφ, he]; simp
    · rintro ⟨⟨y, hy⟩, j⟩ hne
      by_cases hyi : y = i.1.1
      · obtain ⟨⟨z, hz⟩, l⟩ := i
        simp only at hyi; subst hyi
        rw [hφ]
        have he' : (D y).mkQ (e ⟨⟨y, hy⟩, j⟩) = b y j := he ⟨⟨y, hy⟩, j⟩
        change (b y).coord l ((D y).mkQ (e ⟨⟨y, hy⟩, j⟩)) = 0
        rw [he']
        have : j ≠ l := fun e => hne (e ▸ rfl)
        simp [this]
      · exact hφ0 y hyi _ (e ⟨⟨y, hy⟩, j⟩).2

namespace Generators

variable {I : Type*} (G : Generators (k := k) 𝒜 I)

omit [GradedAlgebra 𝒜] in
/-- To bound the homogeneous parts it suffices to bound `1`, the generators and products. -/
theorem induction (hA : IsPositiveGrading deg 𝒜) (M : X → Submodule k H) (h1 : (1 : H) ∈ M 0)
    (hgen : ∀ i, G.elem i ∈ M (G.degree i))
    (hmul : ∀ y z, ∀ a ∈ M y, ∀ b ∈ M z, a * b ∈ M (y + z)) (x : X) : 𝒜 x ≤ M x := by
  induction hn : (deg x).toNat using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases hx : x = 0
    · subst hx
      refine hA.zero_le.trans ?_
      rw [Submodule.one_eq_span]
      exact Submodule.span_le.mpr (by simpa using h1)
    · refine (G.le_sup x hx).trans (sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_))
      · rintro _ ⟨y, z, rfl, hy, hz, a, ha, b, hb, rfl⟩
        by_cases ha0 : a = 0
        · simp [ha0]
        by_cases hb0 : b = 0
        · simp [hb0]
        have := hA.deg_pos hy ha ha0
        have := hA.deg_pos hz hb hb0
        rw [map_add] at hn
        exact hmul y z a (ih _ (by omega) y rfl ha) b (ih _ (by omega) z rfl hb)
      · rintro _ ⟨i, rfl, rfl⟩; exact hgen i

omit [GradedAlgebra 𝒜] in
/-- An element of degree `x` is a polynomial in the generators of degree at most `deg x`. -/
theorem mem_adjoin (hA : IsPositiveGrading deg 𝒜) {x : X} {h : H} (hh : h ∈ 𝒜 x) :
    h ∈ Algebra.adjoin k (G.elem '' {i | deg (G.degree i) ≤ deg x}) := by
  classical
  have key := G.induction hA (fun y => if 0 ≤ deg y then
    (Algebra.adjoin k (G.elem '' {i | deg (G.degree i) ≤ deg y})).toSubmodule else ⊥)
    (by simp only [map_zero, le_refl, if_true]; exact Subalgebra.one_mem _) (fun i => by
      by_cases h0 : G.elem i = 0
      · rw [h0]; exact zero_mem _
      rw [if_pos (hA.deg_pos (G.degree_ne_zero i) (G.elem_mem i) h0).le]
      exact Algebra.subset_adjoin ⟨i, (le_refl (deg (G.degree i)) : _), rfl⟩)
    (by
      intro y z a ha b hb
      by_cases hy : 0 ≤ deg y
      · by_cases hz : 0 ≤ deg z
        · rw [if_pos hy] at ha
          rw [if_pos hz] at hb
          rw [if_pos (map_add deg y z ▸ add_nonneg hy hz)]
          exact Subalgebra.mul_mem _
            (Algebra.adjoin_mono (Set.image_mono fun i (hi : deg (G.degree i) ≤ deg y) =>
              (map_add deg y z ▸ hi.trans (le_add_of_nonneg_right hz) : _ ≤ deg (y + z))) ha)
            (Algebra.adjoin_mono (Set.image_mono fun i (hi : deg (G.degree i) ≤ deg z) =>
              (map_add deg y z ▸ hi.trans (le_add_of_nonneg_left hy) : _ ≤ deg (y + z))) hb)
        · rw [if_neg hz, Submodule.mem_bot] at hb
          rw [hb, mul_zero]; exact zero_mem _
      · rw [if_neg hy, Submodule.mem_bot] at ha
        rw [ha, zero_mul]; exact zero_mem _) x hh
  split_ifs at key with h0
  · exact key
  · rw [(Submodule.mem_bot k).mp key]; exact zero_mem _

/-- The generators generate. -/
theorem aeval_surjective (hA : IsPositiveGrading deg 𝒜) :
    Function.Surjective (MvPolynomial.aeval (R := k) G.elem) := by
  intro h
  induction h using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => exact ⟨0, map_zero _⟩
  | homogeneous m =>
    have := Algebra.adjoin_mono (Set.image_subset_range _ _) (G.mem_adjoin hA m.2)
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    exact this
  | add m m' hm hm' =>
    obtain ⟨p, rfl⟩ := hm; obtain ⟨q, rfl⟩ := hm'
    exact ⟨p + q, map_add _ _ _⟩

/-- For each generator there is a derivation of `H` which acts as its partial derivative on the
generators of no higher degree. -/
theorem exists_derivation (hA : IsPositiveGrading deg 𝒜) (i : I) :
    ∃ D : H →ₗ[k] H, (∀ a b, D (a * b) = a * D b + b * D a) ∧ D (G.elem i) = 1 ∧
      ∀ j, j ≠ i → deg (G.degree j) ≤ deg (G.degree i) → D (G.elem j) = 0 := by
  obtain ⟨φ, hφne, hφdec, hφi, hφj⟩ := G.exists_form i
  have hφ1 : φ 1 = 0 := hφne 0 (G.degree_ne_zero i).symm 1 (SetLike.one_mem_graded 𝒜)
  have hder : ∀ a b : H, φ (a * b) =
      Coalgebra.counit a * φ b + φ a * Coalgebra.counit b := by
    intro a b
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add p q hp hq => simp only [add_mul, map_add, hp, hq]; ring
    | @homogeneous y a =>
      induction b using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp
      | add p q hp hq => simp only [mul_add, map_add, hp, hq]; ring
      | @homogeneous z b =>
        by_cases hy : y = 0
        · subst hy
          obtain ⟨c, hc⟩ := Submodule.mem_one.mp (hA.zero_le a.2)
          simp [← hc, Algebra.algebraMap_eq_smul_one, hφ1]
        by_cases hz : z = 0
        · subst hz
          obtain ⟨c, hc⟩ := Submodule.mem_one.mp (hA.zero_le b.2)
          simp [← hc, Algebra.algebraMap_eq_smul_one, hφ1, mul_comm]
        have : φ ((a : H) * b) = 0 := by
          by_cases hi : y + z = G.degree i
          · exact hφdec _ (Submodule.subset_span ⟨y, z, hi, hy, hz, a, a.2, b, b.2, rfl⟩)
          · exact hφne _ hi _ (SetLike.mul_mem_graded a.2 b.2)
        simp [this, hA.counit_eq_zero hy a.2, hA.counit_eq_zero hz b.2]
  let E : H ⊗[k] H →ₗ[k] H := (TensorProduct.rid k H).toLinearMap ∘ₗ LinearMap.lTensor H φ
  let F : H ⊗[k] H →ₗ[k] H :=
    (TensorProduct.rid k H).toLinearMap ∘ₗ LinearMap.lTensor H (Coalgebra.counit (R := k))
  have hE : ∀ u v, E (u * v) = F u * E v + F v * E u := by
    intro u v
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [add_mul, map_add, hp, hq, mul_add]; ring
    | tmul a b =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [mul_add, map_add, hp, hq, add_mul]; ring
      | tmul c d =>
        simp [E, F, hder, Algebra.smul_def]
        ring
  refine ⟨E ∘ₗ Coalgebra.comul, fun a b => ?_, ?_, ?_⟩
  · simp only [LinearMap.comp_apply, Bialgebra.comul_mul, hE]
    simp [F, Coalgebra.lTensor_counit_comul]
  all_goals
    have key : ∀ j, deg (G.degree j) ≤ deg (G.degree i) →
        E (Coalgebra.comul (G.elem j)) = φ (G.elem j) • (1 : H) := by
      intro j hj
      have hr := hA.comul_sub_mem (G.degree_ne_zero j) (G.elem_mem j)
      have : ∀ s ∈ reducedTensorSpan 𝒜 (G.degree j), E s = 0 := by
        intro s hs
        induction hs using Submodule.span_induction with
        | mem s hs =>
          obtain ⟨y, z, hyz, hy, hz, a, ha, b, hb, rfl⟩ := hs
          by_cases ha0 : a = 0
          · simp [ha0]
          have hpos := hA.deg_pos hy ha ha0
          have hne : z ≠ G.degree i := by
            intro e; rw [← hyz, map_add, e] at hj; omega
          simp [E, hφne z hne b hb]
        | zero => simp
        | add s t _ _ hs ht => simp [hs, ht]
        | smul c s _ hs => simp [hs]
      have := this _ hr
      rw [map_sub, sub_eq_zero] at this
      rw [this]
      simp [E, hφ1]
  · rw [LinearMap.comp_apply, key i le_rfl, hφi, one_smul]
  · intro j hne hj
    rw [LinearMap.comp_apply, key j hj, hφj j hne, zero_smul]

/-- In characteristic zero the generators are algebraically independent. -/
theorem algebraicIndependent [CharZero k] (hA : IsPositiveGrading deg 𝒜) :
    AlgebraicIndependent k G.elem := by
  classical
  refine algebraicIndependent_iff.mpr fun P hP => ?_
  induction hn : P.totalDegree using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    by_cases hv : P.vars = ∅
    · have hPc : P = MvPolynomial.C (P.coeff 0) := by
        have := (MvPolynomial.mem_supported (R := k) (s := (∅ : Set I)) (p := P)).mpr (by simp [hv])
        rw [MvPolynomial.supported_empty, Algebra.mem_bot] at this
        obtain ⟨c, rfl⟩ := this
        simp
      rw [hPc, MvPolynomial.aeval_C] at hP
      have h0 : P.coeff 0 = 0 := by simpa using congr(Coalgebra.counit (R := k) $hP)
      rw [hPc, h0, map_zero]
    obtain ⟨i, hi, hmax⟩ := P.vars.exists_max_image (fun j => deg (G.degree j))
      (Finset.nonempty_iff_ne_empty.mpr hv)
    obtain ⟨D, hD, hDi, hDj⟩ := G.exists_derivation hA i
    have hD1 : D 1 = 0 := by simpa using hD 1 1
    have hmem : P ∈ MvPolynomial.supported k {j | deg (G.degree j) ≤ deg (G.degree i)} :=
      MvPolynomial.mem_supported.mpr fun j hj => hmax j hj
    have hpd : ∀ Q, Q ∈ MvPolynomial.supported k {j | deg (G.degree j) ≤ deg (G.degree i)} →
        D (MvPolynomial.aeval G.elem Q) =
          MvPolynomial.aeval G.elem (MvPolynomial.pderiv i Q) := by
      intro Q hQ
      rw [MvPolynomial.supported_eq_adjoin_X] at hQ
      induction hQ using Algebra.adjoin_induction with
      | mem q hq =>
        obtain ⟨j, hj, rfl⟩ := hq
        by_cases hji : j = i
        · subst hji; simp [hDi]
        · simp [hDj j hji hj, MvPolynomial.pderiv_X_of_ne hji]
      | algebraMap c => simp [Algebra.algebraMap_eq_smul_one, hD1]
      | add p q _ _ hp hq => simp [hp, hq]
      | mul p q _ _ hp hq => simp [hD, hp, hq]
    have hz : MvPolynomial.aeval G.elem (MvPolynomial.pderiv i P) = 0 := by
      rw [← hpd P hmem, hP, map_zero]
    obtain ⟨m, hm, hmi⟩ := MvPolynomial.mem_vars_iff_mem_support _ |>.mp hi
    have hm' : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
      ext j
      by_cases hj : j = i
      · subst hj
        have := Finsupp.mem_support_iff.mp hmi
        simp; omega
      · simp [Finsupp.single_eq_of_ne hj]
    have hne : MvPolynomial.pderiv i P ≠ 0 := by
      intro h0
      have := MvPolynomial.coeff_pderiv (i := i) P (m - Finsupp.single i 1)
      rw [h0, MvPolynomial.coeff_zero, hm', eq_comm, mul_eq_zero] at this
      exact this.elim (MvPolynomial.mem_support_iff.mp hm) (Nat.cast_add_one_ne_zero _)
    refine absurd (ih _ ?_ _ hz rfl) hne
    obtain ⟨m', hm'', hmax'⟩ := Finset.exists_mem_eq_sup _
      (MvPolynomial.support_nonempty.mpr hne) fun s => s.sum fun _ e => e
    have hsup : m' + Finsupp.single i 1 ∈ P.support := by
      rw [MvPolynomial.mem_support_iff] at hm'' ⊢
      rw [MvPolynomial.coeff_pderiv] at hm''
      exact left_ne_zero_of_mul hm''
    have := MvPolynomial.le_totalDegree hsup
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl] at this
    have h2 : (MvPolynomial.pderiv i P).totalDegree = m'.sum fun _ e => e := hmax'
    omega

/-- In characteristic zero the generators identify `H` with a polynomial algebra. -/
def aevalEquiv [CharZero k] (hA : IsPositiveGrading deg 𝒜) : MvPolynomial I k ≃ₐ[k] H :=
  AlgEquiv.ofBijective (MvPolynomial.aeval G.elem)
    ⟨algebraicIndependent_iff_injective_aeval.mp (G.algebraicIndependent hA),
      G.aeval_surjective hA⟩

include G in
/-- A finitely generated algebra has finitely many generators. -/
theorem finite [CharZero k] [Algebra.FiniteType k H] (hA : IsPositiveGrading deg 𝒜) : Finite I := by
  classical
  obtain ⟨s, hs⟩ := (‹Algebra.FiniteType k H›.equiv (G.aevalEquiv hA).symm).out
  let J : Finset I := s.biUnion fun p => p.vars
  have hall : MvPolynomial.supported k (J : Set I) = ⊤ := by
    rw [eq_top_iff, ← hs]
    exact Algebra.adjoin_le fun p hp =>
      MvPolynomial.mem_supported.mpr (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem _ hp))
  have hJ : ∀ i, i ∈ J := fun i =>
    MvPolynomial.X_mem_supported.mp (hall ▸ Algebra.mem_top)
  exact Finite.of_injective (fun i => (⟨i, hJ i⟩ : J)) fun a b h => congrArg Subtype.val h

end Generators

end PositiveGradedBialgebra
