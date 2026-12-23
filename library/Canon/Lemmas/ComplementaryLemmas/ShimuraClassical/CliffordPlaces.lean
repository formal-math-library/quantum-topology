import Canon.Lemmas.ComplementaryLemmas.ShimuraClassical.RealSplitting
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-!
# The Clifford algebra of a quadratic form at the real places

For a quadratic form `q` over a totally real number field `F`, the algebra `C(q) ⊗ ℝ` is the product
of the Clifford algebras of the real forms of `q` at the real places of `F`.
-/

open TensorProduct Module

noncomputable section

namespace ComplementaryLemmas.ShimuraClassical

section Dimension

variable {K V : Type*} [Field K] [NeZero (2 : K)] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (Q : QuadraticForm K V)

/-- A basis of the Clifford algebra, indexed by the finite sets of basis vectors. -/
def cliffordBasis : Basis (Finset (Fin (finrank K V))) K (CliffordAlgebra Q) :=
  let : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne 2)
  (finBasis K V).ExteriorAlgebra.map (CliffordAlgebra.equivExterior Q).symm

/-- The Clifford algebra of a space of finite dimension has finite dimension. -/
theorem finiteDimensional_clifford : FiniteDimensional K (CliffordAlgebra Q) :=
  .of_basis (cliffordBasis Q)

/-- The Clifford algebra of a space of dimension `n` has dimension `2ⁿ`. -/
theorem finrank_clifford : finrank K (CliffordAlgebra Q) = 2 ^ finrank K V := by
  rw [finrank_eq_card_basis (cliffordBasis Q), Fintype.card_finset, Fintype.card_fin]

end Dimension

section Semilinear

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module ℝ W]
  {q : QuadraticForm F V} {v : F →+* ℝ} {Q : QuadraticForm ℝ W} {f : V →ₛₗ[v] W}
  (hf : ∀ x, Q (f x) = v (q x))

/-- The homomorphism `C(q) → C(Q)` of a `v`-semilinear map `f` with `Q(f x) = v(q x)`. -/
def cliffordMap : CliffordAlgebra q →+* CliffordAlgebra Q :=
  letI : Algebra F (CliffordAlgebra Q) := Algebra.compHom _ v
  (CliffordAlgebra.lift q ⟨{
    toFun := fun x => CliffordAlgebra.ι Q (f x)
    map_add' := fun x y => by rw [map_add, map_add]
    map_smul' := fun c x => by rw [map_smulₛₗ, map_smul]; rfl },
    fun x => (CliffordAlgebra.ι_sq_scalar Q (f x)).trans (by rw [hf]; rfl)⟩).toRingHom

/-- `cliffordMap` on vectors. -/
@[simp]
theorem cliffordMap_ι (x : V) :
    cliffordMap hf (CliffordAlgebra.ι q x) = CliffordAlgebra.ι Q (f x) := by
  let : Algebra F (CliffordAlgebra Q) := Algebra.compHom _ v
  exact CliffordAlgebra.lift_ι_apply _ _ _

/-- `cliffordMap` on scalars. -/
@[simp]
theorem cliffordMap_algebraMap (c : F) :
    cliffordMap hf (algebraMap F _ c) = algebraMap ℝ _ (v c) := by
  let : Algebra F (CliffordAlgebra Q) := Algebra.compHom _ v
  exact AlgHom.commutes _ c

/-- `cliffordMap` is compatible with the involutions that are `-1` on vectors. -/
theorem cliffordMap_involute (x : CliffordAlgebra q) :
    cliffordMap hf (CliffordAlgebra.involute x) = CliffordAlgebra.involute (cliffordMap hf x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap c =>
    rw [(CliffordAlgebra.involute (Q := q)).commutes, cliffordMap_algebraMap,
      (CliffordAlgebra.involute (Q := Q)).commutes]
  | ι x => rw [CliffordAlgebra.involute_ι, map_neg, cliffordMap_ι, CliffordAlgebra.involute_ι]
  | mul x y hx hy => simp only [map_mul, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- If the values of `f` span `W`, then the values of `cliffordMap` span the Clifford algebra. -/
theorem span_cliffordMap (hs : Submodule.span ℝ (Set.range f) = ⊤) :
    Submodule.span ℝ (Set.range (cliffordMap hf)) = ⊤ := by
  have h1 : (Algebra.adjoin ℝ (Set.range (cliffordMap hf))).toSubmodule =
      Submodule.span ℝ (Set.range (cliffordMap hf)) := by
    have h2 : Submonoid.closure (Set.range (cliffordMap hf)) =
        MonoidHom.mrange (cliffordMap hf).toMonoidHom :=
      Submonoid.closure_eq (MonoidHom.mrange (cliffordMap hf).toMonoidHom)
    rw [Algebra.adjoin_eq_span, h2]
    rfl
  rw [← h1, Algebra.toSubmodule_eq_top, Algebra.eq_top_iff]
  intro x
  induction x using CliffordAlgebra.induction with
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | ι w =>
    have hw : w ∈ Submodule.span ℝ (Set.range f) := hs ▸ trivial
    induction hw using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨x, rfl⟩ := h
      exact Algebra.subset_adjoin ⟨_, cliffordMap_ι hf x⟩
    | zero => rw [map_zero]; exact Subalgebra.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
    | smul t x _ hx => rw [map_smul]; exact Subalgebra.smul_mem _ hx t
  | mul x y hx hy => exact Subalgebra.mul_mem _ hx hy
  | add x y hx hy => exact Subalgebra.add_mem _ hx hy

end Semilinear

section Places

variable {F V W : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [AddCommGroup V]
  [Module F V] [FiniteDimensional F V] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  {q : QuadraticForm F V} {Q : (F →+* ℝ) → QuadraticForm ℝ W} {f : ∀ v : F →+* ℝ, V →ₛₗ[v] W}

/-- `C(q) ⊗_F (F ⊗ ℝ) = ∏ᵥ C(Qᵥ)` for the real forms `Qᵥ` of `q`. -/
def cliffordPlaces (hf : ∀ v x, Q v (f v x) = v (q x))
    (hs : ∀ v, Submodule.span ℝ (Set.range (f v)) = ⊤) (hd : finrank ℝ W = finrank F V) :
    CliffordAlgebra q ⊗[F] (F ⊗[ℚ] ℝ) ≃+* ∀ v, CliffordAlgebra (Q v) :=
  haveI := finiteDimensional_clifford q
  haveI := fun v => finiteDimensional_clifford (Q v)
  placesEquiv (fun v => cliffordMap (hf v))
    (fun v _ => (cliffordMap_algebraMap (hf v) _).trans (Algebra.algebraMap_eq_smul_one _))
    (fun v => span_cliffordMap (hf v) (hs v))
    fun v => by rw [finrank_clifford, finrank_clifford, hd]

/-- `cliffordPlaces` on a pure tensor. -/
theorem cliffordPlaces_tmul (hf : ∀ v x, Q v (f v x) = v (q x))
    (hs : ∀ v, Submodule.span ℝ (Set.range (f v)) = ⊤) (hd : finrank ℝ W = finrank F V)
    (c : CliffordAlgebra q) (y : F ⊗[ℚ] ℝ) (v : F →+* ℝ) :
    cliffordPlaces hf hs hd (c ⊗ₜ y) v = realPlaces F ℝ y v • cliffordMap (hf v) c :=
  have := finiteDimensional_clifford q
  have := fun v => finiteDimensional_clifford (Q v)
  placesEquiv_tmul _ _ _ _ _ _ _

end Places

end ComplementaryLemmas.ShimuraClassical
