import Canon.Lemmas.ComplementaryLemmas.Almost.Elements
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Almost elements have to be indexed by the ideal of the base ring

Let `𝔪` be an ideal of `V` with `𝔪² = 𝔪`, let `J` be an ideal below `𝔪` and `A = V ⧸ J`. The pairs
`(a, b)` of elements of `A` with `a - b` in `𝔪 A` form an algebra `B` over `A`. The inclusion of `B`
in `A × A` is an almost isomorphism, and `A × A` is étale over `A`.

The diagonal idempotent of `A × A` gives an almost element of the tensor square of `B`, a `V`-linear
map on `𝔪`. It does not factor through the image `𝔪 A` of `𝔪` in `A`: if `2 j` is not in `J 𝔪` for
some `j` in `J`, there is no such idempotent among the `A`-linear maps on `𝔪 A`.
-/

open TensorProduct

namespace ComplementaryLemmas.Almost

variable {V : Type*} [CommRing V]

/-- The pairs of elements of `V ⧸ J` with difference in the image of `𝔪`. -/
def gluedSquare (𝔪 J : Ideal V) : Subalgebra (V ⧸ J) ((V ⧸ J) × (V ⧸ J)) where
  carrier := {p | p.1 - p.2 ∈ 𝔪.map (Ideal.Quotient.mk J)}
  mul_mem' {p q} hp hq := by
    have h : (p * q).1 - (p * q).2 = p.1 * (q.1 - q.2) + q.2 * (p.1 - p.2) := by
      rw [Prod.fst_mul, Prod.snd_mul]
      ring
    change (p * q).1 - (p * q).2 ∈ 𝔪.map (Ideal.Quotient.mk J)
    rw [h]
    exact add_mem (Ideal.mul_mem_left _ _ hq) (Ideal.mul_mem_left _ _ hp)
  add_mem' {p q} hp hq := by
    change (p + q).1 - (p + q).2 ∈ 𝔪.map (Ideal.Quotient.mk J)
    rw [Prod.fst_add, Prod.snd_add, add_sub_add_comm]
    exact add_mem hp hq
  algebraMap_mem' a := by
    change a - a ∈ 𝔪.map (Ideal.Quotient.mk J)
    rw [sub_self]
    exact zero_mem _

variable {𝔪 J : Ideal V}

/-- The class of `α β` in `𝔪 ⧸ J 𝔪`, for `α` and `β` in `𝔪`, only depends on their classes
modulo `J`. -/
theorem mk_smul_eq {α α' β β' : 𝔪} (hα : Ideal.Quotient.mk J (α : V) = Ideal.Quotient.mk J α')
    (hβ : Ideal.Quotient.mk J (β : V) = Ideal.Quotient.mk J β') :
    (Submodule.Quotient.mk ((α : V) • β) : 𝔪 ⧸ (J • ⊤ : Submodule V 𝔪)) =
      Submodule.Quotient.mk ((α' : V) • β') := by
  rw [Ideal.Quotient.eq] at hα hβ
  rw [Submodule.Quotient.eq]
  have h : (α : V) • β - (α' : V) • β' = ((α : V) - α') • β + ((β : V) - β') • α' := by
    refine Subtype.ext ?_
    change (α : V) * β - α' * β' = (α - α') * β + (β - β') * α'
    ring
  rw [h]
  exact add_mem (Submodule.smul_mem_smul hα trivial) (Submodule.smul_mem_smul hβ trivial)

/-- The linear map on the tensor square of the glued square that sends `p ⊗ q` to the class of
`(p₁ - p₂) (q₁ - q₂)` in `𝔪 ⧸ J 𝔪`. -/
theorem exists_gluedForm (𝔪 J : Ideal V) :
    ∃ φ : gluedSquare 𝔪 J ⊗[V ⧸ J] gluedSquare 𝔪 J →ₗ[V ⧸ J] 𝔪 ⧸ (J • ⊤ : Submodule V 𝔪),
      ∀ (p q : gluedSquare 𝔪 J) (α β : 𝔪), Ideal.Quotient.mk J (α : V) = p.1.1 - p.1.2 →
        Ideal.Quotient.mk J (β : V) = q.1.1 - q.1.2 →
          φ (p ⊗ₜ q) = Submodule.Quotient.mk ((α : V) • β) := by
  have H : ∀ p : gluedSquare 𝔪 J, ∃ α : 𝔪, Ideal.Quotient.mk J (α : V) = p.1.1 - p.1.2 := fun p => by
    obtain ⟨x, hx, h⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 p.2
    exact ⟨⟨x, hx⟩, h⟩
  choose s hs using H
  refine ⟨TensorProduct.lift (LinearMap.mk₂ (V ⧸ J)
    (fun p q => (Submodule.Quotient.mk ((s p : V) • s q) : 𝔪 ⧸ (J • ⊤ : Submodule V 𝔪)))
    (fun p p' q => ?_) (fun a p q => ?_) (fun p q q' => ?_) fun a p q => ?_),
    fun p q α β hα hβ => ?_⟩
  · refine (mk_smul_eq (α' := s p + s p') (β' := s q) ?_ rfl).trans ?_
    · rw [hs]
      change _ = Ideal.Quotient.mk J ((s p : V) + s p')
      rw [map_add, hs, hs]
      exact add_sub_add_comm _ _ _ _
    · rw [← Submodule.Quotient.mk_add, ← add_smul]
      rfl
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine (mk_smul_eq (α' := a • s p) (β' := s q) ?_ rfl).trans ?_
    · rw [hs]
      change _ = Ideal.Quotient.mk J (a * (s p : V))
      rw [map_mul, hs]
      exact (mul_sub _ _ _).symm
    · change _ = Submodule.Quotient.mk (a • (s p : V) • s q)
      rw [smul_smul]
      rfl
  · refine (mk_smul_eq (α' := s p) (β' := s q + s q') rfl ?_).trans ?_
    · rw [hs]
      change _ = Ideal.Quotient.mk J ((s q : V) + s q')
      rw [map_add, hs, hs]
      exact add_sub_add_comm _ _ _ _
    · rw [← Submodule.Quotient.mk_add, ← smul_add]
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine (mk_smul_eq (α' := s p) (β' := a • s q) rfl ?_).trans ?_
    · rw [hs]
      change _ = Ideal.Quotient.mk J (a * (s q : V))
      rw [map_mul, hs]
      exact (mul_sub _ _ _).symm
    · change _ = Submodule.Quotient.mk (a • (s p : V) • s q)
      rw [smul_comm]
  · rw [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
    exact mk_smul_eq ((hs p).trans hα.symm) ((hs q).trans hβ.symm)

/-- For `α` in `𝔪`, the pairs `(α, 0)` and `(0, α)` lie in the glued square. -/
theorem mk_zero_mem (α : 𝔪) : ((Ideal.Quotient.mk J (α : V), 0) : (V ⧸ J) × (V ⧸ J)) ∈
    gluedSquare 𝔪 J ∧ ((0, Ideal.Quotient.mk J (α : V)) : (V ⧸ J) × (V ⧸ J)) ∈
      gluedSquare 𝔪 J := by
  have h := Ideal.mem_map_of_mem (Ideal.Quotient.mk J) α.2
  constructor
  · change Ideal.Quotient.mk J (α : V) - 0 ∈ 𝔪.map (Ideal.Quotient.mk J)
    rwa [sub_zero]
  · change 0 - Ideal.Quotient.mk J (α : V) ∈ 𝔪.map (Ideal.Quotient.mk J)
    rw [zero_sub]
    exact neg_mem h

/-- If `2 j` is not in `J 𝔪` for some `j` in `J`, the tensor square of the glued square `B` has no
idempotent `e` with `μ(e) = 1`, killed by the kernel of the multiplication `μ`, among the
`V ⧸ J`-linear maps on the image of `𝔪` in `V ⧸ J`. -/
theorem not_exists_idempotent_gluedSquare (h𝔪 : IsIdempotentElem 𝔪) (hJ : J ≤ 𝔪) {j : V}
    (hj : j ∈ J) (h2 : 2 * j ∉ J * 𝔪) :
    ¬ ∃ e : 𝔪.map (Ideal.Quotient.mk J) →ₗ[V ⧸ J] gluedSquare 𝔪 J ⊗[V ⧸ J] gluedSquare 𝔪 J,
      (∀ ε, Algebra.TensorProduct.lmul' (V ⧸ J) (e ε) =
        algebraMap (V ⧸ J) (gluedSquare 𝔪 J) (ε : V ⧸ J)) ∧
      ∀ (x : 𝔪.map (Ideal.Quotient.mk J) →ₗ[V ⧸ J]
          LinearMap.ker (Algebra.TensorProduct.lmul' (V ⧸ J) (S := gluedSquare 𝔪 J)).toLinearMap)
        (ε δ : 𝔪.map (Ideal.Quotient.mk J)),
          (x ε : gluedSquare 𝔪 J ⊗[V ⧸ J] gluedSquare 𝔪 J) * e δ = 0 := by
  rintro ⟨e, he, hx⟩
  obtain ⟨φ, hφ⟩ := exists_gluedForm 𝔪 J
  let p : 𝔪 → gluedSquare 𝔪 J := fun α => ⟨_, (mk_zero_mem α).1⟩
  let q : 𝔪 → gluedSquare 𝔪 J := fun α => ⟨_, (mk_zero_mem α).2⟩
  let i : 𝔪 → 𝔪.map (Ideal.Quotient.mk J) := fun α => ⟨_, Ideal.mem_map_of_mem _ α.2⟩
  have hp : ∀ α (b : gluedSquare 𝔪 J), p α * b = b.1.1 • p α := fun α b => Subtype.ext
    (Prod.ext (mul_comm _ _) ((zero_mul _).trans (mul_zero _).symm))
  have hq : ∀ α (b : gluedSquare 𝔪 J), q α * b = b.1.2 • q α := fun α b => Subtype.ext
    (Prod.ext ((zero_mul _).trans (mul_zero _).symm) (mul_comm _ _))
  have hpp : ∀ α β y, (p α ⊗ₜ[V ⧸ J] p β) * y =
      (Algebra.TensorProduct.lmul' (V ⧸ J) y).1.1 • (p α ⊗ₜ[V ⧸ J] p β) := fun α β y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b c =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, hp, hp, smul_tmul_smul,
        Algebra.TensorProduct.lmul'_apply_tmul]
      rfl
    | add y z hy hz =>
      rw [mul_add, hy, hz, map_add, ← add_smul]
      rfl
  have hqq : ∀ α β y, (q α ⊗ₜ[V ⧸ J] q β) * y =
      (Algebra.TensorProduct.lmul' (V ⧸ J) y).1.2 • (q α ⊗ₜ[V ⧸ J] q β) := fun α β y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b c =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, hq, hq, smul_tmul_smul,
        Algebra.TensorProduct.lmul'_apply_tmul]
      rfl
    | add y z hy hz =>
      rw [mul_add, hy, hz, map_add, ← add_smul]
      rfl
  let T := 𝔪 ⧸ (J • ⊤ : Submodule V 𝔪)
  let cl : 𝔪 →ₗ[V] T := Submodule.mkQ _
  -- The value of the form at the idempotent is twice the class, up to elements killed by `𝔪`.
  have key : ∀ ε α β δ : 𝔪, (ε : V) • (α : V) • (β : V) • (φ (e (i δ)) - (2 : V) • cl δ) = 0 :=
    fun ε α β δ => by
      let E := p α ⊗ₜ[V ⧸ J] p β + q α ⊗ₜ[V ⧸ J] q β
      let x₀ := algebraMap (V ⧸ J) (gluedSquare 𝔪 J ⊗[V ⧸ J] gluedSquare 𝔪 J)
        (Ideal.Quotient.mk J ((α : V) * β)) - E
      have h0 : x₀ ∈ LinearMap.ker
          (Algebra.TensorProduct.lmul' (V ⧸ J) (S := gluedSquare 𝔪 J)).toLinearMap := by
        rw [LinearMap.mem_ker]
        change Algebra.TensorProduct.lmul' (V ⧸ J) (_ - (_ + _)) = 0
        rw [map_sub, map_add, AlgHom.commutes, Algebra.TensorProduct.lmul'_apply_tmul,
          Algebra.TensorProduct.lmul'_apply_tmul, sub_eq_zero]
        refine Subtype.ext (Prod.ext ?_ ?_)
        · change Ideal.Quotient.mk J ((α : V) * β) =
            Ideal.Quotient.mk J (α : V) * Ideal.Quotient.mk J (β : V) + 0 * 0
          rw [map_mul, mul_zero, add_zero]
        · change Ideal.Quotient.mk J ((α : V) * β) =
            0 * 0 + Ideal.Quotient.mk J (α : V) * Ideal.Quotient.mk J (β : V)
          rw [map_mul, mul_zero, zero_add]
      have h1 := hx (LinearMap.toSpanSingleton _ _ ⟨x₀, h0⟩ ∘ₗ Submodule.subtype _) (i ε) (i δ)
      change (Ideal.Quotient.mk J (ε : V) • x₀) * e (i δ) = 0 at h1
      have hE : E * e (i δ) = Ideal.Quotient.mk J (δ : V) • E := by
        change (_ + _) * _ = _ • (_ + _)
        rw [add_mul, hpp, hqq, he, smul_add]
        rfl
      have hφE : φ E = (2 : V) • (α : V) • cl β := by
        change φ (_ + _) = _
        rw [map_add, hφ (p α) (p β) α β (sub_zero _).symm (sub_zero _).symm,
          hφ (q α) (q β) (-α) (-β) ((map_neg _ _).trans (zero_sub _).symm)
            ((map_neg _ _).trans (zero_sub _).symm), two_smul]
        have h3 : ((-α : 𝔪) : V) • -β = (α : V) • β := by
          change (-(α : V)) • -β = _
          rw [neg_smul_neg]
        rw [h3]
        rfl
      have hx₀ : x₀ * e (i δ) = Ideal.Quotient.mk J ((α : V) * β) • e (i δ) -
          Ideal.Quotient.mk J (δ : V) • E := by
        refine (sub_mul (algebraMap _ (gluedSquare 𝔪 J ⊗[V ⧸ J] gluedSquare 𝔪 J) _) E _).trans ?_
        rw [hE, ← Algebra.smul_def]
      rw [smul_mul_assoc, hx₀] at h1
      have h2 := congrArg φ h1
      rw [map_smul, map_sub, map_smul, map_smul, hφE, map_zero] at h2
      change (ε : V) • (((α : V) * β) • φ (e (i δ)) - (δ : V) • (2 : V) • (α : V) • cl β) = 0 at h2
      have h3 : (δ : V) • (2 : V) • (α : V) • cl β = ((α : V) * β) • (2 : V) • cl δ := by
        rw [smul_comm (δ : V), smul_comm ((α : V) * β)]
        refine congrArg _ ?_
        rw [← map_smul, ← map_smul, ← map_smul]
        refine congrArg cl (Subtype.ext ?_)
        change (δ : V) * ((α : V) * β) = (α : V) * β * δ
        ring
      rw [h3, ← smul_sub, mul_smul] at h2
      exact h2
  have hsq : ∀ t : T, (∀ α β : 𝔪, (α : V) • (β : V) • t = 0) → ∀ ε ∈ 𝔪, ε • t = 0 :=
    fun t ht ε hε => by
      rw [← h𝔪.eq] at hε
      induction hε using Submodule.mul_induction_on' with
      | mem_mul_mem α hα β hβ => rw [mul_smul]; exact ht ⟨α, hα⟩ ⟨β, hβ⟩
      | add x hx y hy hx' hy' => rw [add_smul, hx', hy', add_zero]
  have key' : ∀ ε δ : 𝔪, (ε : V) • (φ (e (i δ)) - (2 : V) • cl δ) = 0 := fun ε δ =>
    hsq _ (fun α β => hsq _ (fun ε' α' => by
      rw [smul_comm (α' : V)]
      exact (smul_comm _ _ _).trans (key β ε' α' δ) ) _ α.2) _ ε.2
  have hall : ∀ x (_ : x ∈ 𝔪 * 𝔪) (hx : x ∈ 𝔪), φ (e (i ⟨x, hx⟩)) = (2 : V) • cl ⟨x, hx⟩ :=
    fun x hx => by
      induction hx using Submodule.mul_induction_on' with
      | mem_mul_mem ε hε δ hδ =>
        intro hx
        have h1 := key' ⟨ε, hε⟩ ⟨δ, hδ⟩
        rw [smul_sub, sub_eq_zero, smul_comm _ (2 : V), ← map_smul cl] at h1
        have h3 : i ⟨ε * δ, hx⟩ = Ideal.Quotient.mk J ε • i ⟨δ, hδ⟩ := Subtype.ext (map_mul _ _ _)
        rw [h3, map_smul, map_smul]
        exact h1
      | add x hx y hy hx' hy' =>
        intro hxy
        have h3 : i ⟨x + y, hxy⟩ = i ⟨x, h𝔪.eq ▸ hx⟩ + i ⟨y, h𝔪.eq ▸ hy⟩ :=
          Subtype.ext (map_add _ _ _)
        rw [h3, map_add, map_add, hx', hy', ← smul_add, ← map_add]
        rfl
  have h3 := hall j (by rw [h𝔪.eq]; exact hJ hj) (hJ hj)
  have h4 : i ⟨j, hJ hj⟩ = 0 := Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.2 hj)
  rw [h4, map_zero, map_zero, ← map_smul, eq_comm] at h3
  have h5 := (Submodule.Quotient.mk_eq_zero _).1 h3
  exact h2 ((Submodule.mem_smul_top_iff J 𝔪 _).1 h5)

/-- In a domain, `2 ϖ` is not in `(ϖ) 𝔪` if `ϖ` is not zero and `2` is not in `𝔪`: the ideal
`J = (ϖ)` meets the condition of `not_exists_idempotent_gluedSquare`. -/
theorem two_mul_notMem_span_mul [IsDomain V] {ϖ : V} (hϖ : ϖ ≠ 0) (h2 : (2 : V) ∉ 𝔪) :
    2 * ϖ ∉ Ideal.span {ϖ} * 𝔪 := by
  rw [Ideal.mem_span_singleton_mul]
  rintro ⟨z, hz, h⟩
  rw [mul_comm] at h
  exact h2 (mul_right_cancel₀ hϖ h ▸ hz)

end ComplementaryLemmas.Almost
