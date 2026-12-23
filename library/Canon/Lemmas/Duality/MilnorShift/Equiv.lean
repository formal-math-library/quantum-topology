/-
Milnor's shift as an equivariant linear equivalence of cohomology groups.
-/
import Canon.Lemmas.Duality.MilnorShift.HeightSystem
import Canon.Lemmas.LinearAlgebra.Subquotient

/-!
# Milnor's shift on cohomology

On a space with a shift (`AlgebraicTopology.MilnorShift.ShiftData`) let `H_b^k` be the cohomology
of the cochains supported in a member of the family of supports and `H_c^k` the cohomology of the
cochains with bounded support, both as subquotients of the cochains
(`Submodule.Subquotient`), and let `T` be the pull-back along the shift.  If every class of
`H_b^k` and of `H_c^k`, for `k = q` and `k = q + 1`, is killed by a non-zero polynomial in `T`,
the connecting relation `ShiftData.IsShift` induces a linear equivalence `H_b^q ≃ H_c^(q+1)`
which commutes with `T`.

## Main statements

* `ShiftData.act_ofPolynomial`: a polynomial in a power of the shift is a finite combination of
  powers of the shift.
* `ShiftData.isTorsionAt_of_forall_aeval`: torsion for polynomials gives `ShiftData.IsTorsionAt`.
* `ShiftData.singularCochainMap_eq_shiftPow`: the pull-back along the shift is the action of the
  inverse of the shift.
* `ShiftData.exists_linearEquiv_subquotient`: the equivariant linear equivalence
  `H_b^q ≃ H_c^(q+1)`.
* `ShiftData.exists_linearEquiv_compactSupport`: the same when the cochains with bounded support
  are the cochains with compact support, in the notation of
  `AlgebraicTopology.compactSupportCocycles`.
-/

universe u v w

open Polynomial Submodule

namespace AlgebraicTopology.MilnorShift

namespace ShiftData

variable {X : Type u} [TopologicalSpace X] (D : ShiftData X)

section Ring

variable (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]

/-- The operator `∑ i, q i • t ^ i` is additive in `q`. -/
theorem act_add (q q' : ℤ →₀ R) (n : ℕ) :
    D.act R A (q + q') n = D.act R A q n + D.act R A q' n := by
  unfold act
  exact Finsupp.sum_add_index' (fun i => zero_smul _ _) (fun i c c' => add_smul _ _ _)

/-- The operator of the zero combination is zero. -/
theorem act_zero (n : ℕ) : D.act R A 0 n = 0 := by
  unfold act
  exact Finsupp.sum_zero_index

/-- The operator `∑ i, q i • t ^ i` is additive in `q`, for finite sums. -/
theorem act_sum {ι : Type*} (s : Finset ι) (g : ι → ℤ →₀ R) (n : ℕ) :
    D.act R A (∑ j ∈ s, g j) n = ∑ j ∈ s, D.act R A (g j) n := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, act_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, act_add, ih]

/-- The powers of the action of `t ^ σ` are the actions of the powers `t ^ (σ * i)`. -/
theorem shiftPow_pow (σ : ℤ) (n : ℕ) (i : ℕ) :
    (D.shiftPow R A σ n : Module.End R (singularCochain X A n)) ^ i =
      D.shiftPow R A (σ * i) n := by
  induction i with
  | zero =>
    rw [pow_zero, Nat.cast_zero, mul_zero, shiftPow_zero]
    rfl
  | succ i ih =>
    rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, shiftPow_add]
    rfl

/-- The finite combination of powers of the shift given by a polynomial `a` in `t ^ σ`: the
coefficient of `a` of index `i` at the exponent `σ * i`. -/
noncomputable def ofPolynomial (σ : ℤ) (a : R[X]) : ℤ →₀ R :=
  ∑ i ∈ Finset.range (a.natDegree + 1), Finsupp.single (σ * i) (a.coeff i)

/-- The operator of the finite combination given by a polynomial `a` in `t ^ σ` is the value of
`a` at the action of `t ^ σ`. -/
theorem act_ofPolynomial (σ : ℤ) (a : R[X]) (n : ℕ) :
    D.act R A (ofPolynomial R σ a) n =
      aeval (D.shiftPow R A σ n : Module.End R (singularCochain X A n)) a := by
  rw [aeval_eq_sum_range, ofPolynomial, act_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext φ : 1
  rw [act_single, shiftPow_pow]
  rfl

variable {R} in
/-- The finite combination given by a non-zero polynomial in `t ^ σ`, `σ ≠ 0`, is not zero. -/
theorem ofPolynomial_ne_zero {σ : ℤ} (hσ : σ ≠ 0) {a : R[X]} (ha : a ≠ 0) :
    ofPolynomial R σ a ≠ 0 := by
  intro h
  have h1 : ofPolynomial R σ a (σ * a.natDegree) = a.leadingCoeff := by
    rw [ofPolynomial, Finsupp.finsetSum_apply, Finset.sum_eq_single a.natDegree]
    · rw [Finsupp.single_eq_same]
      rfl
    · intro i _ hi
      rw [Finsupp.single_apply, if_neg]
      intro e
      exact hi (by exact_mod_cast mul_left_cancel₀ hσ e)
    · intro hn
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) hn
  rw [h, Finsupp.zero_apply] at h1
  exact leadingCoeff_ne_zero.2 ha h1.symm

/-- The pull-back of cochains along the shift is the action of the inverse of the shift. -/
theorem singularCochainMap_eq_shiftPow (f : C(X, X)) (hf : ∀ x, f x = D.τ x) (n : ℕ) :
    singularCochainMap R A n f = D.shiftPow R A (-1) n := by
  have h : f = ⟨(D.τ ^ (-(-1 : ℤ)) : X ≃ₜ X), (D.τ ^ (-(-1 : ℤ))).continuous⟩ := by
    ext x
    rw [hf]
    simp
  rw [h]
  rfl

variable {R A}

/-- The action of a power of the shift preserves the cocycles of a family that it preserves. -/
theorem shiftPow_mem_inf_ker {C : ∀ n, Submodule R (singularCochain X A n)} (i : ℤ) {k : ℕ}
    (hC : ∀ φ ∈ C k, D.shiftPow R A i k φ ∈ C k) {φ : singularCochain X A k}
    (h : φ ∈ C k ⊓ LinearMap.ker (singularCoboundary R X A k)) :
    D.shiftPow R A i k φ ∈ C k ⊓ LinearMap.ker (singularCoboundary R X A k) := by
  refine ⟨hC φ h.1, ?_⟩
  have h2 : singularCoboundary R X A k φ = 0 := h.2
  change singularCoboundary R X A k (D.shiftPow R A i k φ) = 0
  rw [← shiftPow_coboundary, h2, map_zero]

/-- The action of a power of the shift preserves the coboundaries of a family that it
preserves. -/
theorem shiftPow_mem_coboundariesOf {C : ∀ n, Submodule R (singularCochain X A n)} (i : ℤ)
    (hC : ∀ n, ∀ φ ∈ C n, D.shiftPow R A i n φ ∈ C n) {k : ℕ} {φ : singularCochain X A k}
    (h : φ ∈ coboundariesOf C k) : D.shiftPow R A i k φ ∈ coboundariesOf C k := by
  cases k with
  | zero =>
    rw [mem_coboundariesOf_zero] at h ⊢
    rw [h, map_zero]
  | succ k =>
    obtain ⟨γ, hγ, rfl⟩ := mem_coboundariesOf_succ.1 h
    exact mem_coboundariesOf_succ.2 ⟨_, hC k γ hγ, (D.shiftPow_coboundary R A i k γ).symm⟩

/-- The pull-back along the shift preserves the cocycles supported in a member of the family of
supports. -/
theorem singularCochainMap_mem_proper_inf_ker (f : C(X, X)) (hf : ∀ x, f x = D.τ x) {k : ℕ}
    {φ : singularCochain X A k}
    (h : φ ∈ D.proper R A k ⊓ LinearMap.ker (singularCoboundary R X A k)) :
    singularCochainMap R A k f φ ∈ D.proper R A k ⊓ LinearMap.ker (singularCoboundary R X A k) := by
  rw [D.singularCochainMap_eq_shiftPow R A f hf]
  exact D.shiftPow_mem_inf_ker (-1) (fun _ hφ => D.shiftPow_mem_proper (-1) hφ) h

/-- The pull-back along the shift preserves the coboundaries of the cochains supported in a
member of the family of supports. -/
theorem singularCochainMap_mem_coboundariesOf_proper (f : C(X, X)) (hf : ∀ x, f x = D.τ x)
    {k : ℕ} {φ : singularCochain X A k} (h : φ ∈ coboundariesOf (D.proper R A) k) :
    singularCochainMap R A k f φ ∈ coboundariesOf (D.proper R A) k := by
  rw [D.singularCochainMap_eq_shiftPow R A f hf]
  exact D.shiftPow_mem_coboundariesOf (-1) (fun _ _ hφ => D.shiftPow_mem_proper (-1) hφ) h

end Ring

section Field

variable {𝕜 : Type w} [Field 𝕜] {V : Type v} [AddCommGroup V] [Module 𝕜 V]

/-- **Torsion for polynomials.**  If every cocycle of the family `C` of degree `k` is sent into
the coboundaries of `C` by a non-zero polynomial in the action of `t ^ σ`, `σ ≠ 0`, the
cohomology of `C` is torsion in degree `k`. -/
theorem isTorsionAt_of_forall_aeval {C : ∀ n, Submodule 𝕜 (singularCochain X V n)} {k : ℕ}
    {σ : ℤ} (hσ : σ ≠ 0)
    (h : ∀ φ ∈ C k, singularCoboundary 𝕜 X V k φ = 0 → ∃ a : 𝕜[X], a ≠ 0 ∧
      aeval (D.shiftPow 𝕜 V σ k : Module.End 𝕜 (singularCochain X V k)) a φ ∈
        coboundariesOf C k) :
    D.IsTorsionAt C k := by
  intro φ hφ hδ
  obtain ⟨a, ha, hmem⟩ := h φ hφ hδ
  refine ⟨ofPolynomial 𝕜 σ a, ofPolynomial_ne_zero hσ ha, ?_⟩
  rw [act_ofPolynomial]
  exact hmem

/-- **Milnor's shift on cohomology.**  Let `H_b^k` and `H_c^k` be the cohomology of the cochains
supported in a member of the family of supports, and of the cochains with bounded support, as
subquotients of the cochains, and let `T` be the pull-back along the shift.  If every class of
`H_b^k` and of `H_c^k`, for `k = q` and `k = q + 1`, is killed by a non-zero polynomial in `T`,
there is a linear equivalence `H_b^q ≃ H_c^(q+1)` that commutes with `T` and sends the class of a
cocycle `β` to the class of every cocycle `ζ` with bounded support such that
`D.IsShift 𝕜 β ζ`. -/
theorem exists_linearEquiv_shift (f : C(X, X)) (hf : ∀ x, f x = D.τ x)
    (hfZb : ∀ k, ∀ φ ∈ D.proper 𝕜 V k ⊓ LinearMap.ker (singularCoboundary 𝕜 X V k),
      singularCochainMap 𝕜 V k f φ ∈
        D.proper 𝕜 V k ⊓ LinearMap.ker (singularCoboundary 𝕜 X V k))
    (hfBb : ∀ k, ∀ φ ∈ D.proper 𝕜 V k ⊓ LinearMap.ker (singularCoboundary 𝕜 X V k),
      φ ∈ coboundariesOf (D.proper 𝕜 V) k →
        singularCochainMap 𝕜 V k f φ ∈ coboundariesOf (D.proper 𝕜 V) k)
    (hfZc : ∀ k, ∀ φ ∈ D.bounded 𝕜 V k ⊓ LinearMap.ker (singularCoboundary 𝕜 X V k),
      singularCochainMap 𝕜 V k f φ ∈
        D.bounded 𝕜 V k ⊓ LinearMap.ker (singularCoboundary 𝕜 X V k))
    (hfBc : ∀ k, ∀ φ ∈ D.bounded 𝕜 V k ⊓ LinearMap.ker (singularCoboundary 𝕜 X V k),
      φ ∈ coboundariesOf (D.bounded 𝕜 V) k →
        singularCochainMap 𝕜 V k f φ ∈ coboundariesOf (D.bounded 𝕜 V) k)
    (q : ℕ)
    (htb : ∀ k, k = q ∨ k = q + 1 →
      ∀ x : Subquotient (D.proper 𝕜 V k ⊓ LinearMap.ker (singularCoboundary 𝕜 X V k))
        (coboundariesOf (D.proper 𝕜 V) k), ∃ a : 𝕜[X], a ≠ 0 ∧
      aeval (Subquotient.map (singularCochainMap 𝕜 V k f) (hfZb k) (hfBb k) :
        Module.End 𝕜 (Subquotient (D.proper 𝕜 V k ⊓ LinearMap.ker (singularCoboundary 𝕜 X V k))
          (coboundariesOf (D.proper 𝕜 V) k))) a x = 0)
    (htc : ∀ k, k = q ∨ k = q + 1 →
      ∀ x : Subquotient (D.bounded 𝕜 V k ⊓ LinearMap.ker (singularCoboundary 𝕜 X V k))
        (coboundariesOf (D.bounded 𝕜 V) k), ∃ a : 𝕜[X], a ≠ 0 ∧
      aeval (Subquotient.map (singularCochainMap 𝕜 V k f) (hfZc k) (hfBc k) :
        Module.End 𝕜 (Subquotient (D.bounded 𝕜 V k ⊓ LinearMap.ker (singularCoboundary 𝕜 X V k))
          (coboundariesOf (D.bounded 𝕜 V) k))) a x = 0) :
    ∃ e : Subquotient (D.proper 𝕜 V q ⊓ LinearMap.ker (singularCoboundary 𝕜 X V q))
        (coboundariesOf (D.proper 𝕜 V) q) ≃ₗ[𝕜]
        Subquotient (D.bounded 𝕜 V (q + 1) ⊓ LinearMap.ker (singularCoboundary 𝕜 X V (q + 1)))
          (coboundariesOf (D.bounded 𝕜 V) (q + 1)),
      (∀ x, e (Subquotient.map (singularCochainMap 𝕜 V q f) (hfZb q) (hfBb q) x) =
        Subquotient.map (singularCochainMap 𝕜 V (q + 1) f) (hfZc (q + 1)) (hfBc (q + 1))
          (e x)) ∧
      ∀ (β : singularCochain X V q) (ζ : singularCochain X V (q + 1))
        (hβ : β ∈ D.proper 𝕜 V q ⊓ LinearMap.ker (singularCoboundary 𝕜 X V q))
        (hζ : ζ ∈ D.bounded 𝕜 V (q + 1) ⊓ LinearMap.ker (singularCoboundary 𝕜 X V (q + 1))),
        D.IsShift 𝕜 β ζ → e (Subquotient.mk hβ) = Subquotient.mk hζ := by
  have hS : ∀ k, singularCochainMap 𝕜 V k f = D.shiftPow 𝕜 V (-1) k :=
    D.singularCochainMap_eq_shiftPow 𝕜 V f hf
  -- the torsion hypotheses, on representatives
  have hp : ∀ k, k = q ∨ k = q + 1 → D.IsTorsionAt (D.proper 𝕜 V) k := by
    intro k hk
    refine D.isTorsionAt_of_forall_aeval (σ := -1) (by norm_num) fun φ hφ hδ => ?_
    have hφZ : φ ∈ D.proper 𝕜 V k ⊓ LinearMap.ker (singularCoboundary 𝕜 X V k) := ⟨hφ, hδ⟩
    obtain ⟨a, ha, h0⟩ := htb k hk (Subquotient.mk hφZ)
    refine ⟨a, ha, ?_⟩
    rw [Subquotient.aeval_map_mk, Subquotient.mk_eq_zero_iff] at h0
    rw [← hS]
    exact h0
  have hb : ∀ k, k = q ∨ k = q + 1 → D.IsTorsionAt (D.bounded 𝕜 V) k := by
    intro k hk
    refine D.isTorsionAt_of_forall_aeval (σ := -1) (by norm_num) fun φ hφ hδ => ?_
    have hφZ : φ ∈ D.bounded 𝕜 V k ⊓ LinearMap.ker (singularCoboundary 𝕜 X V k) := ⟨hφ, hδ⟩
    obtain ⟨a, ha, h0⟩ := htc k hk (Subquotient.mk hφZ)
    refine ⟨a, ha, ?_⟩
    rw [Subquotient.aeval_map_mk, Subquotient.mk_eq_zero_iff] at h0
    rw [← hS]
    exact h0
  -- vanishing of the cohomology with support bounded on one side
  have hva : ∀ k, k = q ∨ k = q + 1 → ∀ φ ∈ D.above 𝕜 V k,
      singularCoboundary 𝕜 X V k φ = 0 → φ ∈ coboundariesOf (D.above 𝕜 V) k :=
    fun k hk φ hφ hδ => mem_coboundariesOf_above_of_isTorsionAt (hp k hk) (hb k hk) hφ hδ
  have hvb : ∀ k, k = q ∨ k = q + 1 → ∀ φ ∈ D.below 𝕜 V k,
      singularCoboundary 𝕜 X V k φ = 0 → φ ∈ coboundariesOf (D.below 𝕜 V) k :=
    fun k hk φ hφ hδ => mem_coboundariesOf_below_of_isTorsionAt (hp k hk) (hb k hk) hφ hδ
  -- the map induced by the connecting relation
  have hadd : ∀ (x x' : singularCochain X V q) (y y' : singularCochain X V (q + 1)),
      D.IsShift 𝕜 x y → D.IsShift 𝕜 x' y' → D.IsShift 𝕜 (x + x') (y + y') :=
    fun _ _ _ _ h h' => h.add h'
  have hsmul : ∀ (c : 𝕜) (x : singularCochain X V q) (y : singularCochain X V (q + 1)),
      D.IsShift 𝕜 x y → D.IsShift 𝕜 (c • x) (c • y) :=
    fun c _ _ h => h.smul c
  have htot : ∀ x ∈ D.proper 𝕜 V q ⊓ LinearMap.ker (singularCoboundary 𝕜 X V q),
      ∃ y ∈ D.bounded 𝕜 V (q + 1) ⊓ LinearMap.ker (singularCoboundary 𝕜 X V (q + 1)),
        D.IsShift 𝕜 x y := by
    intro x hx
    obtain ⟨ζ, hζ, hζδ, hs⟩ := exists_isShift hx.1 hx.2
    exact ⟨ζ, ⟨hζ, hζδ⟩, hs⟩
  have hwd : ∀ (x : singularCochain X V q) (y : singularCochain X V (q + 1)),
      x ∈ D.proper 𝕜 V q ⊓ LinearMap.ker (singularCoboundary 𝕜 X V q) →
      x ∈ coboundariesOf (D.proper 𝕜 V) q →
      y ∈ D.bounded 𝕜 V (q + 1) ⊓ LinearMap.ker (singularCoboundary 𝕜 X V (q + 1)) →
      D.IsShift 𝕜 x y → y ∈ coboundariesOf (D.bounded 𝕜 V) (q + 1) :=
    fun x y _ hxB hy hs => hs.mem_coboundariesOf_bounded hxB hy.1
  have hinj : Function.Injective (Subquotient.ofRel (D.IsShift 𝕜) hadd hsmul htot hwd) :=
    Subquotient.ofRel_injective _ hadd hsmul htot hwd fun x y hx _ hs hyB =>
      hs.mem_coboundariesOf_proper hx.2 hyB (hva q (Or.inl rfl)) (hvb q (Or.inl rfl))
  have hsurj : Function.Surjective (Subquotient.ofRel (D.IsShift 𝕜) hadd hsmul htot hwd) :=
    Subquotient.ofRel_surjective _ hadd hsmul htot hwd fun y hy => by
      obtain ⟨β, hβ, hβδ, hs⟩ := exists_isShift_of_mem_bounded hy.1 hy.2
        (hva (q + 1) (Or.inr rfl)) (hvb (q + 1) (Or.inr rfl))
      exact ⟨β, ⟨hβ, hβδ⟩, hs⟩
  have hr : ∀ (x : singularCochain X V q) (y : singularCochain X V (q + 1)),
      D.IsShift 𝕜 x y →
        D.IsShift 𝕜 (singularCochainMap 𝕜 V q f x) (singularCochainMap 𝕜 V (q + 1) f y) := by
    intro x y hs
    rw [hS q, hS (q + 1)]
    exact hs.map (fun k => D.shiftPow 𝕜 V (-1) k) (fun φ => D.shiftPow_coboundary 𝕜 V (-1) q φ)
      (fun _ h => D.shiftPow_mem_above (-1) h) (fun _ h => D.shiftPow_mem_below (-1) h)
  exact ⟨LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩,
    fun x => Subquotient.ofRel_map (D.IsShift 𝕜) hadd hsmul htot hwd _ (hfZb q) (hfBb q) _
      (hfZc (q + 1)) (hfBc (q + 1)) hr x,
    fun β ζ hβ hζ hs => Subquotient.ofRel_mk _ hadd hsmul htot hwd hβ hζ hs⟩

/-- **Milnor's shift on cohomology**, for cocycles and coboundaries given as families of
submodules `Zb`, `Bb`, `Zc`, `Bc` equal to those of the cochains supported in a member of the
family of supports and of the cochains with bounded support: under the torsion hypotheses of
`ShiftData.exists_linearEquiv_shift` there is a linear equivalence
`Zb q / Bb q ≃ Zc (q + 1) / Bc (q + 1)` that commutes with the pull-back along the shift and
sends the class of a cocycle `β` to the class of every `ζ` in `Zc (q + 1)` such that
`D.IsShift 𝕜 β ζ`. -/
theorem exists_linearEquiv_subquotient
    {Zb Bb Zc Bc : ∀ k, Submodule 𝕜 (singularCochain X V k)}
    (hZb : ∀ k, Zb k = D.proper 𝕜 V k ⊓ LinearMap.ker (singularCoboundary 𝕜 X V k))
    (hBb : ∀ k, Bb k = coboundariesOf (D.proper 𝕜 V) k)
    (hZc : ∀ k, Zc k = D.bounded 𝕜 V k ⊓ LinearMap.ker (singularCoboundary 𝕜 X V k))
    (hBc : ∀ k, Bc k = coboundariesOf (D.bounded 𝕜 V) k)
    (f : C(X, X)) (hf : ∀ x, f x = D.τ x)
    (hfZb : ∀ k, ∀ φ ∈ Zb k, singularCochainMap 𝕜 V k f φ ∈ Zb k)
    (hfBb : ∀ k, ∀ φ ∈ Zb k, φ ∈ Bb k → singularCochainMap 𝕜 V k f φ ∈ Bb k)
    (hfZc : ∀ k, ∀ φ ∈ Zc k, singularCochainMap 𝕜 V k f φ ∈ Zc k)
    (hfBc : ∀ k, ∀ φ ∈ Zc k, φ ∈ Bc k → singularCochainMap 𝕜 V k f φ ∈ Bc k)
    (q : ℕ)
    (htb : ∀ k, k = q ∨ k = q + 1 → ∀ x : Subquotient (Zb k) (Bb k), ∃ a : 𝕜[X], a ≠ 0 ∧
      aeval (Subquotient.map (singularCochainMap 𝕜 V k f) (hfZb k) (hfBb k) :
        Module.End 𝕜 (Subquotient (Zb k) (Bb k))) a x = 0)
    (htc : ∀ k, k = q ∨ k = q + 1 → ∀ x : Subquotient (Zc k) (Bc k), ∃ a : 𝕜[X], a ≠ 0 ∧
      aeval (Subquotient.map (singularCochainMap 𝕜 V k f) (hfZc k) (hfBc k) :
        Module.End 𝕜 (Subquotient (Zc k) (Bc k))) a x = 0) :
    ∃ e : Subquotient (Zb q) (Bb q) ≃ₗ[𝕜] Subquotient (Zc (q + 1)) (Bc (q + 1)),
      (∀ x, e (Subquotient.map (singularCochainMap 𝕜 V q f) (hfZb q) (hfBb q) x) =
        Subquotient.map (singularCochainMap 𝕜 V (q + 1) f) (hfZc (q + 1)) (hfBc (q + 1))
          (e x)) ∧
      ∀ (β : singularCochain X V q) (ζ : singularCochain X V (q + 1)) (hβ : β ∈ Zb q)
        (hζ : ζ ∈ Zc (q + 1)), D.IsShift 𝕜 β ζ → e (Subquotient.mk hβ) = Subquotient.mk hζ := by
  obtain rfl : Zb = _ := funext hZb
  obtain rfl : Bb = _ := funext hBb
  obtain rfl : Zc = _ := funext hZc
  obtain rfl : Bc = _ := funext hBc
  exact D.exists_linearEquiv_shift f hf hfZb hfBb hfZc hfBc q htb htc

end Field

/-- **Milnor's shift on cohomology, for compact supports.**  On a space with a shift whose
cochains with bounded support are the cochains with compact support, let `H_b^k` be the
cohomology of the rational cochains supported in a member of the family of supports, `H_c^k` the
rational cohomology with compact supports, and `T` the pull-back along the shift.  If every class
of `H_b^k` and of `H_c^k`, for `k = q` and `k = q + 1`, is killed by a non-zero polynomial in
`T`, there is a linear equivalence `H_b^q ≃ H_c^(q+1)` that commutes with `T` and sends the class
of a cocycle `β` to the class of every cocycle `ζ` with compact support such that
`D.IsShift ℚ β ζ`. -/
theorem exists_linearEquiv_compactSupport
    (hD : ∀ k, D.bounded ℚ ℚ k = compactSupportCochains Set.univ k)
    (f : C(X, X)) (hf : ∀ x, f x = D.τ x)
    (hfZb : ∀ k, ∀ φ ∈ D.proper ℚ ℚ k ⊓ LinearMap.ker (singularCoboundary ℚ X ℚ k),
      singularCochainMap ℚ ℚ k f φ ∈ D.proper ℚ ℚ k ⊓ LinearMap.ker (singularCoboundary ℚ X ℚ k))
    (hfBb : ∀ k, ∀ φ ∈ D.proper ℚ ℚ k ⊓ LinearMap.ker (singularCoboundary ℚ X ℚ k),
      φ ∈ coboundariesOf (D.proper ℚ ℚ) k →
        singularCochainMap ℚ ℚ k f φ ∈ coboundariesOf (D.proper ℚ ℚ) k)
    (hfZc : ∀ k, ∀ φ ∈ compactSupportCocycles (Set.univ : Set X) k,
      singularCochainMap ℚ ℚ k f φ ∈ compactSupportCocycles (Set.univ : Set X) k)
    (hfBc : ∀ k, ∀ φ ∈ compactSupportCocycles (Set.univ : Set X) k,
      φ ∈ compactSupportCoboundaries (Set.univ : Set X) k →
        singularCochainMap ℚ ℚ k f φ ∈ compactSupportCoboundaries (Set.univ : Set X) k)
    (q : ℕ)
    (htb : ∀ k, k = q ∨ k = q + 1 →
      ∀ x : Subquotient (D.proper ℚ ℚ k ⊓ LinearMap.ker (singularCoboundary ℚ X ℚ k))
        (coboundariesOf (D.proper ℚ ℚ) k), ∃ a : ℚ[X], a ≠ 0 ∧
      aeval (Subquotient.map (singularCochainMap ℚ ℚ k f) (hfZb k) (hfBb k) :
        Module.End ℚ (Subquotient (D.proper ℚ ℚ k ⊓ LinearMap.ker (singularCoboundary ℚ X ℚ k))
          (coboundariesOf (D.proper ℚ ℚ) k))) a x = 0)
    (htc : ∀ k, k = q ∨ k = q + 1 →
      ∀ x : Subquotient (compactSupportCocycles (Set.univ : Set X) k)
        (compactSupportCoboundaries (Set.univ : Set X) k), ∃ a : ℚ[X], a ≠ 0 ∧
      aeval (Subquotient.map (singularCochainMap ℚ ℚ k f) (hfZc k) (hfBc k) :
        Module.End ℚ (Subquotient (compactSupportCocycles (Set.univ : Set X) k)
          (compactSupportCoboundaries (Set.univ : Set X) k))) a x = 0) :
    ∃ e : Subquotient (D.proper ℚ ℚ q ⊓ LinearMap.ker (singularCoboundary ℚ X ℚ q))
        (coboundariesOf (D.proper ℚ ℚ) q) ≃ₗ[ℚ]
        Subquotient (compactSupportCocycles (Set.univ : Set X) (q + 1))
          (compactSupportCoboundaries (Set.univ : Set X) (q + 1)),
      (∀ x, e (Subquotient.map (singularCochainMap ℚ ℚ q f) (hfZb q) (hfBb q) x) =
        Subquotient.map (singularCochainMap ℚ ℚ (q + 1) f) (hfZc (q + 1)) (hfBc (q + 1))
          (e x)) ∧
      ∀ (β : singularCochain X ℚ q) (ζ : singularCochain X ℚ (q + 1))
        (hβ : β ∈ D.proper ℚ ℚ q ⊓ LinearMap.ker (singularCoboundary ℚ X ℚ q))
        (hζ : ζ ∈ compactSupportCocycles (Set.univ : Set X) (q + 1)),
        D.IsShift ℚ β ζ → e (Subquotient.mk hβ) = Subquotient.mk hζ := by
  have hD' : D.bounded ℚ ℚ = compactSupportCochains (Set.univ : Set X) := funext hD
  exact D.exists_linearEquiv_subquotient (fun _ => rfl) (fun _ => rfl)
    (fun k => by rw [hD]; rfl)
    (fun k => by rw [hD', coboundariesOf_compactSupportCochains])
    f hf hfZb hfBb hfZc hfBc q htb htc

end ShiftData

end AlgebraicTopology.MilnorShift
