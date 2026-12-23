import Canon.Khovanov.ReducedPants
import Canon.Lemmas.Khovanov.ReducedQuotient
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Tests for the reduced pair-of-pants maps

Throughout `V = R[ε]` with `v₊ = 1`, `v₋ = ε`, and `[a]` is the class of `a` in `V / ⟨v₋⟩`; the
maps `∇r` and `Δr` are the two components `(reducedPants R).1` and `(reducedPants R).2` of the
pair `KhovanovB.reducedPants R`.

* The setting: `V` is free of rank two on `v₊`, `v₋` over `ℤ`, with the source's tables for `∇`
  and `Δ`; `V / ⟨v₋⟩` is free of rank one on `[v₊]` and `V ⊗ (V / ⟨v₋⟩)` is free of rank two on
  `v₊ ⊗ [v₊]`, `v₋ ⊗ [v₊]`.
* The formulas `∇r (a ⊗ [b]) = [a * b]` and `Δr [a] = (id ⊗ π) (Δ a)`, the two descent squares,
  and uniqueness: `∇r` and `Δr` are the only maps making the squares commute.
* Values over `ℤ`: `∇r (v₊ ⊗ [v₊]) = [v₊] ≠ 0`, `∇r (v₋ ⊗ [v₊]) = 0`,
  `Δr [v₊] = v₋ ⊗ [v₊] ≠ 0`; the matrices `∇r (a ⊗ [b]) = (a.fst * b.fst) • [v₊]` and
  `Δr [a] = a.fst • (v₋ ⊗ [v₊])`.
* The grading: for the source's degrees (`v₊` in `0`, `v₋` in `2`) `∇r` is homogeneous of degree
  `0` and `Δr` of degree `2`.
* Laws: `∇r` makes `V / ⟨v₋⟩` a module over the algebra `V`, `Δr` makes it a comodule over the
  coalgebra `V`, the two satisfy the Frobenius relations with `∇` and `Δ`, and `∇r ∘ Δr = 0`
  (the reduced handle operator vanishes, whereas `∇ ∘ Δ` is multiplication by `2 v₋`).
* `∇r` is onto and not one-to-one; `Δr` is one-to-one and not onto.
* Non-examples: `∇` and `Δ` do not pass to the quotient by the span of the other generator `v₊`.
-/

namespace KhovanovB

namespace ReducedPantsSanity

open scoped TensorProduct DualNumber

variable (R : Type*) [CommRing R]

/-! ### The setting -/

/-- Setting. Over `ℤ` the module `V` is free of rank two on the generators `v₊ = 1`, `v₋ = ε`:
every element is `m • v₊ + n • v₋` for unique integers `m`, `n`. -/
theorem existsUnique_generators (a : ℤ[ε]) :
    ∃! p : ℤ × ℤ, a = p.1 • (1 : ℤ[ε]) + p.2 • (ε : ℤ[ε]) := by
  refine ⟨(a.fst, a.snd), by ext <;> simp, ?_⟩
  rintro ⟨m, n⟩ h
  have h1 := congrArg TrivSqZeroExt.fst h
  have h2 := congrArg TrivSqZeroExt.snd h
  simp at h1 h2
  simp [h1, h2]

/-- Setting. The source's table for `∇`, the product of `V`: `∇ (v₊ ⊗ v₊) = v₊`,
`∇ (v₊ ⊗ v₋) = v₋`, `∇ (v₋ ⊗ v₊) = v₋`, `∇ (v₋ ⊗ v₋) = 0`. -/
theorem mul_generators :
    LinearMap.mul' ℤ ℤ[ε] ((1 : ℤ[ε]) ⊗ₜ[ℤ] (1 : ℤ[ε])) = 1 ∧
      LinearMap.mul' ℤ ℤ[ε] ((1 : ℤ[ε]) ⊗ₜ[ℤ] (ε : ℤ[ε])) = ε ∧
      LinearMap.mul' ℤ ℤ[ε] ((ε : ℤ[ε]) ⊗ₜ[ℤ] (1 : ℤ[ε])) = ε ∧
      LinearMap.mul' ℤ ℤ[ε] ((ε : ℤ[ε]) ⊗ₜ[ℤ] (ε : ℤ[ε])) = 0 := by
  simp

/-- Setting. The source's table for `Δ`: `Δ v₋ = v₋ ⊗ v₋` and `Δ v₊ = v₋ ⊗ v₊ + v₊ ⊗ v₋`. -/
theorem comul_generators :
    comul ℤ ε = (ε : ℤ[ε]) ⊗ₜ[ℤ] (ε : ℤ[ε]) ∧
      comul ℤ 1 = (ε : ℤ[ε]) ⊗ₜ[ℤ] (1 : ℤ[ε]) + (1 : ℤ[ε]) ⊗ₜ[ℤ] (ε : ℤ[ε]) := by
  simp [add_comm]

/-- Setting. The subgroup `⟨v₋⟩` consists of the multiples of `v₋`: the elements whose
`v₊`-coefficient vanishes. -/
theorem mem_span_iff (a : ℤ[ε]) : a ∈ ℤ ∙ (ε : ℤ[ε]) ↔ a.fst = 0 :=
  mem_span_eps_iff

/-- Setting. `V / ⟨v₋⟩` is free of rank one on `[v₊]`: there is an isomorphism with `R` sending
`[a]` to the `v₊`-coefficient of `a`, so `[v₊] ↦ 1`. -/
theorem exists_quotient_equiv :
    ∃ e : (R[ε] ⧸ R ∙ (ε : R[ε])) ≃ₗ[R] R, ∀ a : R[ε], e ((R ∙ (ε : R[ε])).mkQ a) = a.fst :=
  ⟨quotEpsEquiv, quotEpsEquiv_mkQ⟩

/-- Setting. `V ⊗ (V / ⟨v₋⟩)` is free of rank two on `v₊ ⊗ [v₊]` and `v₋ ⊗ [v₊]`: there is an
isomorphism with `V` sending `a ⊗ [b]` to `b.fst • a`, so `v₊ ⊗ [v₊] ↦ v₊` and
`v₋ ⊗ [v₊] ↦ v₋`. -/
theorem exists_tensor_equiv :
    ∃ e : R[ε] ⊗[R] (R[ε] ⧸ R ∙ (ε : R[ε])) ≃ₗ[R] R[ε],
      ∀ a b : R[ε], e (a ⊗ₜ[R] (R ∙ (ε : R[ε])).mkQ b) = b.fst • a :=
  ⟨tensorQuotEpsEquiv, tensorQuotEpsEquiv_tmul⟩

/-- Setting. Over `ℤ` the ranks are `2`, `1` and `2`: those of `V`, of `V / ⟨v₋⟩` and of
`V ⊗ (V / ⟨v₋⟩)`, the groups attached to the unknot, the marked unknot and the two-component
unlink with one marked component. -/
theorem finrank_eq :
    Module.finrank ℤ ℤ[ε] = 2 ∧ Module.finrank ℤ (ℤ[ε] ⧸ ℤ ∙ (ε : ℤ[ε])) = 1 ∧
      Module.finrank ℤ (ℤ[ε] ⊗[ℤ] (ℤ[ε] ⧸ ℤ ∙ (ε : ℤ[ε]))) = 2 := by
  have h : Module.finrank ℤ ℤ[ε] = 2 := by
    have e : ℤ[ε] ≃ₗ[ℤ] ℤ × ℤ :=
      LinearEquiv.ofLinearMap
        ((TrivSqZeroExt.fstHom ℤ ℤ ℤ).toLinearMap.prod (TrivSqZeroExt.sndHom ℤ ℤ))
        ((LinearMap.toSpanSingleton ℤ ℤ[ε] 1).coprod (TrivSqZeroExt.inrHom ℤ ℤ))
        (by ext <;> simp) (by ext <;> simp)
    rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]
  refine ⟨h, ?_, ?_⟩
  · exact (LinearEquiv.finrank_eq (quotEpsEquiv (R := ℤ))).trans (Module.finrank_self ℤ)
  · exact (LinearEquiv.finrank_eq (tensorQuotEpsEquiv (R := ℤ))).trans h

/-! ### The formulas and the descent squares -/

/-- Formula. `∇r (a ⊗ [b]) = [a * b]`: the class of the product `∇ (a ⊗ b)`. -/
theorem reducedMul_tmul (a b : R[ε]) :
    (reducedPants R).1 (a ⊗ₜ[R] (R ∙ (ε : R[ε])).mkQ b) = (R ∙ (ε : R[ε])).mkQ (a * b) :=
  rfl

/-- Formula. `Δr [a] = (id ⊗ π) (Δ a)`. -/
theorem reducedComul_mkQ (a : R[ε]) :
    (reducedPants R).2 ((R ∙ (ε : R[ε])).mkQ a) = (R ∙ (ε : R[ε])).mkQ.lTensor R[ε] (comul R a) :=
  rfl

/-- Formula, for the class written with `Submodule.Quotient.mk`. -/
theorem reducedMul_tmul_mk (a b : R[ε]) :
    (reducedPants R).1 (a ⊗ₜ[R] (Submodule.Quotient.mk b : R[ε] ⧸ R ∙ (ε : R[ε]))) =
      (Submodule.Quotient.mk (a * b) : R[ε] ⧸ R ∙ (ε : R[ε])) :=
  rfl

/-- Value. `Δr [v₊] = v₋ ⊗ [v₊]`, over every ring. -/
theorem reducedComul_mk_one :
    (reducedPants R).2 (Submodule.Quotient.mk 1 : R[ε] ⧸ R ∙ (ε : R[ε])) =
      (ε : R[ε]) ⊗ₜ[R] (Submodule.Quotient.mk 1 : R[ε] ⧸ R ∙ (ε : R[ε])) := by
  rw [← Submodule.mkQ_apply, reducedComul_mkQ, comul_one, map_add, LinearMap.lTensor_tmul,
    LinearMap.lTensor_tmul, mkQ_eps, TensorProduct.tmul_zero, zero_add]

/-- Descent. The square of `∇r` commutes: `∇r ∘ (id ⊗ π) = π ∘ ∇`. -/
theorem reducedMul_comp_lTensor :
    (reducedPants R).1 ∘ₗ (R ∙ (ε : R[ε])).mkQ.lTensor R[ε] =
      (R ∙ (ε : R[ε])).mkQ ∘ₗ LinearMap.mul' R R[ε] :=
  TensorProduct.ext' fun _ _ => rfl

/-- Descent. The square of `Δr` commutes: `Δr ∘ π = (id ⊗ π) ∘ Δ`. -/
theorem reducedComul_comp_mkQ :
    (reducedPants R).2 ∘ₗ (R ∙ (ε : R[ε])).mkQ = (R ∙ (ε : R[ε])).mkQ.lTensor R[ε] ∘ₗ comul R :=
  rfl

/-- Uniqueness. `∇r` is the only linear map `f` with `f ∘ (id ⊗ π) = π ∘ ∇`. -/
theorem eq_reducedMul_of_comp
    (f : R[ε] ⊗[R] (R[ε] ⧸ R ∙ (ε : R[ε])) →ₗ[R] R[ε] ⧸ R ∙ (ε : R[ε]))
    (hf : f ∘ₗ (R ∙ (ε : R[ε])).mkQ.lTensor R[ε] =
      (R ∙ (ε : R[ε])).mkQ ∘ₗ LinearMap.mul' R R[ε]) : f = (reducedPants R).1 := by
  rw [← reducedMul_comp_lTensor] at hf
  apply tensorQuotEps_linearMap_ext
  · exact LinearMap.congr_fun hf ((1 : R[ε]) ⊗ₜ[R] (1 : R[ε]))
  · exact LinearMap.congr_fun hf ((ε : R[ε]) ⊗ₜ[R] (1 : R[ε]))

/-- Uniqueness. `Δr` is the only linear map `g` with `g ∘ π = (id ⊗ π) ∘ Δ`. -/
theorem eq_reducedComul_of_comp
    (g : R[ε] ⧸ R ∙ (ε : R[ε]) →ₗ[R] R[ε] ⊗[R] (R[ε] ⧸ R ∙ (ε : R[ε])))
    (hg : g ∘ₗ (R ∙ (ε : R[ε])).mkQ = (R ∙ (ε : R[ε])).mkQ.lTensor R[ε] ∘ₗ comul R) :
    g = (reducedPants R).2 :=
  quotEps_linearMap_ext (LinearMap.congr_fun hg 1)

/-- Uniqueness. `(∇r, Δr)` is the only pair of linear maps making both descent squares
commute. -/
theorem eq_reducedPants_of_comp
    (p : (R[ε] ⊗[R] (R[ε] ⧸ R ∙ (ε : R[ε])) →ₗ[R] R[ε] ⧸ R ∙ (ε : R[ε])) ×
      (R[ε] ⧸ R ∙ (ε : R[ε]) →ₗ[R] R[ε] ⊗[R] (R[ε] ⧸ R ∙ (ε : R[ε]))))
    (h₁ : p.1 ∘ₗ (R ∙ (ε : R[ε])).mkQ.lTensor R[ε] =
      (R ∙ (ε : R[ε])).mkQ ∘ₗ LinearMap.mul' R R[ε])
    (h₂ : p.2 ∘ₗ (R ∙ (ε : R[ε])).mkQ = (R ∙ (ε : R[ε])).mkQ.lTensor R[ε] ∘ₗ comul R) :
    p = reducedPants R :=
  Prod.ext (eq_reducedMul_of_comp R p.1 h₁) (eq_reducedComul_of_comp R p.2 h₂)

/-! ### Values -/

/-- Value. Over `ℤ`: `∇r (v₊ ⊗ [v₊]) = [v₊]`, which is not zero, and `∇r (v₋ ⊗ [v₊]) = 0`.  With
`v₊` in degree `0` and `v₋` in degree `2`, as in the source, `∇r` preserves the degree. -/
theorem reducedMul_generators :
    (reducedPants ℤ).1 ((1 : ℤ[ε]) ⊗ₜ[ℤ] (ℤ ∙ (ε : ℤ[ε])).mkQ 1) = (ℤ ∙ (ε : ℤ[ε])).mkQ 1 ∧
      (reducedPants ℤ).1 ((1 : ℤ[ε]) ⊗ₜ[ℤ] (ℤ ∙ (ε : ℤ[ε])).mkQ 1) ≠ 0 ∧
      (reducedPants ℤ).1 ((ε : ℤ[ε]) ⊗ₜ[ℤ] (ℤ ∙ (ε : ℤ[ε])).mkQ 1) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [reducedMul_tmul, mul_one]
  · rw [reducedMul_tmul, mul_one]
    exact mkQ_one_ne_zero
  · rw [reducedMul_tmul, mul_one, mkQ_eps]

/-- Value. Over `ℤ`: `Δr [v₊] = v₋ ⊗ [v₊]`, which is neither zero nor `v₊ ⊗ [v₊]`, and
`Δr [v₋] = 0`.  With `v₊` in degree `0` and `v₋` in degree `2`, as in the source, `Δr` changes
the degree by `2`. -/
theorem reducedComul_generators :
    (reducedPants ℤ).2 ((ℤ ∙ (ε : ℤ[ε])).mkQ 1) = (ε : ℤ[ε]) ⊗ₜ[ℤ] (ℤ ∙ (ε : ℤ[ε])).mkQ 1 ∧
      (reducedPants ℤ).2 ((ℤ ∙ (ε : ℤ[ε])).mkQ 1) ≠ 0 ∧
      (reducedPants ℤ).2 ((ℤ ∙ (ε : ℤ[ε])).mkQ 1) ≠ (1 : ℤ[ε]) ⊗ₜ[ℤ] (ℤ ∙ (ε : ℤ[ε])).mkQ 1 ∧
      (reducedPants ℤ).2 ((ℤ ∙ (ε : ℤ[ε])).mkQ ε) = 0 := by
  have h : (reducedPants ℤ).2 ((ℤ ∙ (ε : ℤ[ε])).mkQ 1) =
      (ε : ℤ[ε]) ⊗ₜ[ℤ] (ℤ ∙ (ε : ℤ[ε])).mkQ 1 :=
    reducedComul_mk_one ℤ
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [h]
    exact eps_tmul_mkQ_one_ne_zero
  · rw [h]
    intro h'
    have := congrArg (fun x => (tensorQuotEpsEquiv x).fst) h'
    simp at this
  · rw [mkQ_eps, map_zero]

/-- Value. The matrix of `∇r`: `∇r (a ⊗ [b]) = (a.fst * b.fst) • [v₊]`, the product of the
`v₊`-coefficients. -/
theorem reducedMul_tmul_eq_smul (a b : R[ε]) :
    (reducedPants R).1 (a ⊗ₜ[R] (R ∙ (ε : R[ε])).mkQ b) =
      (a.fst * b.fst) • (R ∙ (ε : R[ε])).mkQ 1 := by
  rw [reducedMul_tmul, mkQ_eq_fst_smul, TrivSqZeroExt.fst_mul]

/-- Value. The matrix of `Δr`: `Δr [a] = a.fst • (v₋ ⊗ [v₊])`. -/
theorem reducedComul_mkQ_eq_smul (a : R[ε]) :
    (reducedPants R).2 ((R ∙ (ε : R[ε])).mkQ a) =
      a.fst • ((ε : R[ε]) ⊗ₜ[R] (R ∙ (ε : R[ε])).mkQ 1) := by
  rw [mkQ_eq_fst_smul, map_smul, Submodule.mkQ_apply, reducedComul_mk_one]

/-! ### The grading -/

/-- Grading. Give `V` the source's grading, `v₊` in degree `0` and `v₋` in degree `2`; then
`V / ⟨v₋⟩` lies in degree `0`, and the piece of degree `2` of `V ⊗ (V / ⟨v₋⟩)` consists of the
tensors `v₋ ⊗ x`.  `∇r` is homogeneous of degree `0`: it is zero on the piece of degree `2`, the
target having none. -/
theorem reducedMul_eps_tmul (x : R[ε] ⧸ R ∙ (ε : R[ε])) :
    (reducedPants R).1 ((ε : R[ε]) ⊗ₜ[R] x) = 0 := by
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [reducedMul_tmul_eq_smul, DualNumber.fst_eps, zero_mul, zero_smul]

/-- Grading. `Δr` is homogeneous of degree `2` for the source's grading: it sends `V / ⟨v₋⟩`,
which lies in degree `0`, into the span of `v₋ ⊗ [v₊]`, the piece of degree `2` of
`V ⊗ (V / ⟨v₋⟩)`. -/
theorem reducedComul_mem_span (x : R[ε] ⧸ R ∙ (ε : R[ε])) :
    (reducedPants R).2 x ∈ R ∙ ((ε : R[ε]) ⊗ₜ[R] (R ∙ (ε : R[ε])).mkQ 1) := by
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [reducedComul_mkQ_eq_smul]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-! ### Laws -/

/-- Law. The unit `v₊` acts as the identity: `∇r (v₊ ⊗ x) = x`. -/
theorem reducedMul_one_tmul (x : R[ε] ⧸ R ∙ (ε : R[ε])) :
    (reducedPants R).1 ((1 : R[ε]) ⊗ₜ[R] x) = x := by
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [reducedMul_tmul, one_mul]

/-- Law. `∇r` is an action of the algebra `V`: `∇r (a ⊗ ∇r (b ⊗ x)) = ∇r (∇ (a ⊗ b) ⊗ x)`. -/
theorem reducedMul_assoc (a b : R[ε]) (x : R[ε] ⧸ R ∙ (ε : R[ε])) :
    (reducedPants R).1 (a ⊗ₜ[R] (reducedPants R).1 (b ⊗ₜ[R] x)) =
      (reducedPants R).1 ((a * b) ⊗ₜ[R] x) := by
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [reducedMul_tmul, reducedMul_tmul, reducedMul_tmul, mul_assoc]

/-- Law. `Δr` is a coaction of the coalgebra `V`: `(Δ ⊗ id) ∘ Δr = (id ⊗ Δr) ∘ Δr` up to the
associator. -/
theorem reducedComul_coassoc :
    (comul R).rTensor (R[ε] ⧸ R ∙ (ε : R[ε])) ∘ₗ (reducedPants R).2 =
      (TensorProduct.assoc R R[ε] R[ε] (R[ε] ⧸ R ∙ (ε : R[ε]))).symm.toLinearMap ∘ₗ
        (reducedPants R).2.lTensor R[ε] ∘ₗ (reducedPants R).2 := by
  apply quotEps_linearMap_ext
  simp [reducedComul_mk_one]

/-- Law. The counit of `V` is a counit for the coaction: `(counit ⊗ id) (Δr x) = 1 ⊗ x`. -/
theorem counit_rTensor_reducedComul (x : R[ε] ⧸ R ∙ (ε : R[ε])) :
    (counit R).rTensor (R[ε] ⧸ R ∙ (ε : R[ε])) ((reducedPants R).2 x) = (1 : R) ⊗ₜ[R] x := by
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [reducedComul_mkQ_eq_smul, map_smul, LinearMap.rTensor_tmul, counit_eps,
    mkQ_eq_fst_smul a, TensorProduct.tmul_smul]

/-- Law. The Frobenius relation on the side of `V`: `Δr ∘ ∇r = (∇ ⊗ id) ∘ (id ⊗ Δr)` up to the
associator. -/
theorem reducedComul_comp_reducedMul :
    (reducedPants R).2 ∘ₗ (reducedPants R).1 =
      (LinearMap.mul' R R[ε]).rTensor (R[ε] ⧸ R ∙ (ε : R[ε])) ∘ₗ
        (TensorProduct.assoc R R[ε] R[ε] (R[ε] ⧸ R ∙ (ε : R[ε]))).symm.toLinearMap ∘ₗ
          (reducedPants R).2.lTensor R[ε] := by
  apply tensorQuotEps_linearMap_ext
  · simp [reducedMul_tmul_mk, reducedComul_mk_one]
  · simp [reducedMul_tmul_mk, reducedComul_mk_one]

/-- Law. The Frobenius relation on the marked side: `Δr ∘ ∇r = (id ⊗ ∇r) ∘ (Δ ⊗ id)` up to the
associator. -/
theorem reducedComul_comp_reducedMul' :
    (reducedPants R).2 ∘ₗ (reducedPants R).1 =
      (reducedPants R).1.lTensor R[ε] ∘ₗ
        (TensorProduct.assoc R R[ε] R[ε] (R[ε] ⧸ R ∙ (ε : R[ε]))).toLinearMap ∘ₗ
          (comul R).rTensor (R[ε] ⧸ R ∙ (ε : R[ε])) := by
  apply tensorQuotEps_linearMap_ext
  · simp [reducedMul_tmul_mk, reducedComul_mk_one, TensorProduct.add_tmul]
  · simp [reducedMul_tmul_mk]

/-- Law. The reduced handle operator vanishes: `∇r ∘ Δr = 0`. -/
theorem reducedMul_comp_reducedComul : (reducedPants R).1 ∘ₗ (reducedPants R).2 = 0 := by
  apply quotEps_linearMap_ext
  simp [reducedMul_tmul_mk, reducedComul_mk_one]

/-- Contrast. The unreduced handle operator `∇ ∘ Δ` does not vanish over `ℤ`: it sends `v₊` to
`2 v₋`. -/
theorem mul_comp_comul_one :
    LinearMap.mul' ℤ ℤ[ε] (comul ℤ 1) = (2 : ℤ) • (ε : ℤ[ε]) ∧
      LinearMap.mul' ℤ ℤ[ε] (comul ℤ 1) ≠ 0 := by
  have h : LinearMap.mul' ℤ ℤ[ε] (comul ℤ 1) = (2 : ℤ) • (ε : ℤ[ε]) := by
    simp [two_smul]
  refine ⟨h, ?_⟩
  rw [h]
  intro h'
  have := congrArg TrivSqZeroExt.snd h'
  rw [TrivSqZeroExt.snd_smul] at this
  simp at this

/-! ### Image and kernel -/

/-- `∇r` is onto. -/
theorem reducedMul_surjective : Function.Surjective (reducedPants R).1 := fun x =>
  ⟨(1 : R[ε]) ⊗ₜ[R] x, reducedMul_one_tmul R x⟩

/-- `Δr` is one-to-one. -/
theorem reducedComul_injective : Function.Injective (reducedPants R).2 := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [reducedComul_mkQ_eq_smul] at hx
  have h := congrArg (fun y => (tensorQuotEpsEquiv y).snd) hx
  simp only [map_smul, tensorQuotEpsEquiv_tmul, TrivSqZeroExt.fst_one, one_smul,
    TrivSqZeroExt.snd_smul, DualNumber.snd_eps, smul_eq_mul, mul_one, map_zero,
    TrivSqZeroExt.snd_zero] at h
  rw [mkQ_eq_fst_smul, h, zero_smul]

/-- Fails. Over `ℤ` the map `∇r` is not one-to-one: it kills `v₋ ⊗ [v₊] ≠ 0`. -/
theorem not_injective_reducedMul : ¬ Function.Injective (reducedPants ℤ).1 := by
  intro h
  refine eps_tmul_mkQ_one_ne_zero (R := ℤ) (h ?_)
  rw [(reducedMul_generators).2.2, map_zero]

/-- Fails. Over `ℤ` the map `Δr` is not onto: `v₊ ⊗ [v₊]` is not a value. -/
theorem not_surjective_reducedComul : ¬ Function.Surjective (reducedPants ℤ).2 := by
  intro h
  obtain ⟨x, hx⟩ := h ((1 : ℤ[ε]) ⊗ₜ[ℤ] (ℤ ∙ (ε : ℤ[ε])).mkQ 1)
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [reducedComul_mkQ_eq_smul] at hx
  have h' := congrArg (fun y => (tensorQuotEpsEquiv y).fst) hx
  simp at h'

/-! ### The other generator -/

/-- Fails. `∇` does not pass to the quotient by the span of the other generator `v₊`: no linear
map `f : V ⊗ (V / ⟨v₊⟩) → V / ⟨v₊⟩` has `f (a ⊗ [b]) = [a * b]`, since `v₋ ⊗ [v₊] = 0` and
`[v₋ * v₊] = [v₋] ≠ 0` there. -/
theorem not_exists_mul_span_one :
    ¬ ∃ f : ℤ[ε] ⊗[ℤ] (ℤ[ε] ⧸ ℤ ∙ (1 : ℤ[ε])) →ₗ[ℤ] ℤ[ε] ⧸ ℤ ∙ (1 : ℤ[ε]),
      ∀ a b : ℤ[ε], f (a ⊗ₜ[ℤ] (ℤ ∙ (1 : ℤ[ε])).mkQ b) = (ℤ ∙ (1 : ℤ[ε])).mkQ (a * b) := by
  rintro ⟨f, hf⟩
  have h := hf ε 1
  have h1 : (ℤ ∙ (1 : ℤ[ε])).mkQ 1 = 0 := by simp
  rw [h1, TensorProduct.tmul_zero, map_zero, mul_one] at h
  have h2 : (ε : ℤ[ε]) ∈ ℤ ∙ (1 : ℤ[ε]) := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← h]
  obtain ⟨n, hn⟩ := Submodule.mem_span_singleton.1 h2
  have h3 := congrArg TrivSqZeroExt.snd hn
  simp at h3

/-- Fails. `Δ` does not pass to the quotient by the span of the other generator `v₊`: no linear
map `g : V / ⟨v₊⟩ → V ⊗ (V / ⟨v₊⟩)` has `g [a] = (id ⊗ π) (Δ a)`, since `[v₊] = 0` and
`(id ⊗ π) (Δ v₊) = v₊ ⊗ [v₋] ≠ 0` there. -/
theorem not_exists_comul_span_one :
    ¬ ∃ g : ℤ[ε] ⧸ ℤ ∙ (1 : ℤ[ε]) →ₗ[ℤ] ℤ[ε] ⊗[ℤ] (ℤ[ε] ⧸ ℤ ∙ (1 : ℤ[ε])),
      ∀ a : ℤ[ε], g ((ℤ ∙ (1 : ℤ[ε])).mkQ a) =
        (ℤ ∙ (1 : ℤ[ε])).mkQ.lTensor ℤ[ε] (comul ℤ a) := by
  rintro ⟨g, hg⟩
  have h := hg 1
  have h1 : (ℤ ∙ (1 : ℤ[ε])).mkQ 1 = 0 := by simp
  rw [h1, map_zero, comul_one, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, h1,
    TensorProduct.tmul_zero, add_zero] at h
  -- the functional `a ⊗ [b] ↦ a.fst * b.snd` is well defined and is `1` on `1 ⊗ [ε]`
  let φ : ℤ[ε] ⧸ ℤ ∙ (1 : ℤ[ε]) →ₗ[ℤ] ℤ :=
    (ℤ ∙ (1 : ℤ[ε])).liftQ (TrivSqZeroExt.sndHom ℤ ℤ) <|
      (Submodule.span_singleton_le_iff_mem _ _).2 (by simp)
  have h2 := congrArg (fun x => TensorProduct.lid ℤ ℤ
    (TensorProduct.map (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toLinearMap φ x)) h
  simp [φ] at h2

end ReducedPantsSanity

end KhovanovB
