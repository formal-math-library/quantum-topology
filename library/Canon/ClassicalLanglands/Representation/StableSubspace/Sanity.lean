import Canon.ClassicalLanglands.Representation.StableSubspace
import Canon.Lemmas.Comodule.ActComm
import Canon.Lemmas.Comodule.Biproduct
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Tests for stable subspaces
-/

noncomputable section StableTests

open scoped TensorProduct

universe u

namespace StableSubspaceTests

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H] (V : FDComod k H)

/-- The zero subspace and the whole space are stable. -/
theorem isStableUnder_bot_top (J : Ideal H) :
    FDComod.IsStableUnder J (⊥ : Submodule k V) ∧ FDComod.IsStableUnder J (⊤ : Submodule k V) := by
  refine ⟨fun v hv => ?_, fun v _ => ?_⟩
  · rw [(Submodule.mem_bot k).1 hv, map_zero]
    exact zero_mem _
  · exact LinearMap.rTensor_surjective _ (fun w => ⟨⟨w, trivial⟩, rfl⟩) _

/-- The trivial subgroup, cut out by the augmentation ideal, stabilises every subspace. -/
theorem isStableUnder_augmentation (W : Submodule k V) :
    FDComod.IsStableUnder (RingHom.ker (Bialgebra.counitAlgHom k H)) W := by
  intro v hv
  set J := RingHom.ker (Bialgebra.counitAlgHom k H)
  have h : ∀ a : H, Ideal.Quotient.mkₐ k J a = Coalgebra.counit (R := k) a • 1 := fun a => by
    rw [← map_one (Ideal.Quotient.mkₐ k J), ← map_smul (Ideal.Quotient.mkₐ k J)]
    refine Ideal.Quotient.eq.2 ?_
    simp [J, RingHom.mem_ker]
  refine ⟨(⟨v, hv⟩ : W) ⊗ₜ 1, ?_⟩
  have key : ∀ t : V ⊗[k] H, (Ideal.Quotient.mkₐ k J).toLinearMap.lTensor V t =
      TensorProduct.rid k V ((Coalgebra.counit (R := k) (A := H)).lTensor V t) ⊗ₜ 1 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
    | tmul x a => simp [h, TensorProduct.smul_tmul]
  refine Eq.trans ?_ (key (V.coact v)).symm
  rw [FDComod.counit_apply]
  simp

/-- A smaller subgroup stabilises more: stability passes to a larger ideal. -/
theorem isStableUnder_mono {J J' : Ideal H} (hJ : J ≤ J') (W : Submodule k V)
    (h : FDComod.IsStableUnder J W) : FDComod.IsStableUnder J' W := by
  intro v hv
  obtain ⟨t, ht⟩ := h v hv
  refine ⟨(Ideal.Quotient.factorₐ k hJ).toLinearMap.lTensor W t, ?_⟩
  have : FDComod.restrictCoact J' V v =
      (Ideal.Quotient.factorₐ k hJ).toLinearMap.lTensor V (FDComod.restrictCoact J V v) := by
    simp only [FDComod.restrictCoact, LinearMap.comp_apply, ← LinearMap.lTensor_comp_apply]
    rfl
  rw [this, ← ht, ← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
    LinearMap.lTensor_comp_rTensor]

/-- Stability under the whole group is stability under all linear forms on `H`, which makes the
subspace a subrepresentation. -/
theorem isStableUnder_zero_ideal_iff (W : Submodule k V) :
    FDComod.IsStableUnder (⊥ : Ideal H) W ↔
      ∀ φ : H →ₗ[k] k, ∀ w ∈ W, FDComod.act φ V w ∈ W := by
  constructor
  · intro h φ w hw
    obtain ⟨t, ht⟩ := h w hw
    let e : (H ⧸ (⊥ : Ideal H)) →ₗ[k] H := (AlgEquiv.quotientBot k H).toLinearMap
    have he : e.lTensor V (FDComod.restrictCoact ⊥ V w) = V.coact w := by
      rw [FDComod.restrictCoact, LinearMap.comp_apply, ← LinearMap.lTensor_comp_apply]
      have : e ∘ₗ (Ideal.Quotient.mkₐ k (⊥ : Ideal H)).toLinearMap = LinearMap.id :=
        LinearMap.ext fun a => rfl
      rw [this, LinearMap.lTensor_id, LinearMap.id_apply]
    rw [FDComod.act_apply, ← he, ← ht]
    clear ht he
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add]; exact add_mem hx hy
    | tmul x a => simpa using W.smul_mem _ x.2
  · intro h v hv
    obtain ⟨t, ht⟩ := FDComod.coact_mem_range_rTensor_subtype V W h ⟨v, hv⟩
    refine ⟨(Ideal.Quotient.mkₐ k (⊥ : Ideal H)).toLinearMap.lTensor W t, ?_⟩
    rw [FDComod.restrictCoact, LinearMap.comp_apply, ← ht, ← LinearMap.comp_apply,
      ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]

/-- A stable line is not zero. -/
theorem isStableLine_ne_bot (J : Ideal H) (L : Submodule k V) (h : FDComod.IsStableLine J L) :
    L ≠ ⊥ := by
  rintro rfl
  simpa using h.1

/-- The whole space is a stable line exactly for representations of dimension one. -/
theorem isStableLine_top_iff (J : Ideal H) :
    FDComod.IsStableLine J (⊤ : Submodule k V) ↔ Module.finrank k V = 1 := by
  rw [FDComod.IsStableLine, finrank_top]
  exact and_iff_left (isStableUnder_bot_top V J).2

/-- The coaction on `k²` of the multiplicative group by the characters `0` and `1`. -/
def twoCoact : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) ⊗[ℚ] AddMonoidAlgebra ℚ ℤ :=
  (TensorProduct.mk ℚ (ℚ × ℚ) _).flip 1 ∘ₗ LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ +
    (TensorProduct.mk ℚ (ℚ × ℚ) _).flip (AddMonoidAlgebra.single 1 1) ∘ₗ
      LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ

/-- The representation `k₀ ⊕ k₁` of the multiplicative group. -/
def two : FDComod ℚ (AddMonoidAlgebra ℚ ℤ) where
  carrier := ℚ × ℚ
  coact := twoCoact
  coassoc := by
    ext <;> simp [twoCoact, Prod.mk_zero_zero, Algebra.TensorProduct.one_def]
  counit := by
    ext <;> simp [twoCoact, Prod.mk_zero_zero]

/-- A vector of two weights does not span a stable line of the whole group. -/
theorem not_isStableLine_two_weights (L : Submodule ℚ two) (hL : ∀ v : ℚ × ℚ, v ∈ L ↔ v.1 = v.2) :
    ¬ FDComod.IsStableUnder (⊥ : Ideal (AddMonoidAlgebra ℚ ℤ)) L := by
  intro h
  rw [isStableUnder_zero_ideal_iff] at h
  let δ : AddMonoidAlgebra ℚ ℤ →ₗ[ℚ] ℚ :=
    Finsupp.lapply 1 ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap
  have h1 := h δ ((1, 1) : ℚ × ℚ) ((hL _).2 rfl)
  change TensorProduct.rid ℚ (ℚ × ℚ) (δ.lTensor (ℚ × ℚ) (twoCoact (1, 1))) ∈ L at h1
  rw [hL] at h1
  simp [twoCoact, δ, AddMonoidAlgebra.one_def, -LaurentPolynomial.single_eq_C_mul_T] at h1

/-- A line through a vector of two weights is not a stable line of the whole group. -/
theorem not_isStableLine_two_diag (L : Submodule ℚ two) (hL : ∀ v : ℚ × ℚ, v ∈ L ↔ v.1 = v.2) :
    ¬ FDComod.IsStableLine (⊥ : Ideal (AddMonoidAlgebra ℚ ℤ)) L := fun h =>
  not_isStableLine_two_weights L hL h.2

/-- The line of weight zero in `k₀ ⊕ k₁` is a stable line of every subgroup. -/
theorem isStableLine_two_first (J : Ideal (AddMonoidAlgebra ℚ ℤ)) :
    FDComod.IsStableLine J
      (Submodule.span ℚ {((1, 0) : ℚ × ℚ)} : Submodule ℚ two) := by
  refine ⟨finrank_span_singleton (fun h => one_ne_zero (congrArg Prod.fst
    (show ((1, 0) : ℚ × ℚ) = 0 from h))), fun v hv => ?_⟩
  refine ⟨(⟨v, hv⟩ : (Submodule.span ℚ {((1, 0) : ℚ × ℚ)} : Submodule ℚ two)) ⊗ₜ
    Ideal.Quotient.mkₐ ℚ J 1, ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
  rw [LinearMap.rTensor_tmul]
  refine Eq.trans ?_ (map_smul (FDComod.restrictCoact J two) c ((1, 0) : ℚ × ℚ)).symm
  change (c • ((1, 0) : ℚ × ℚ)) ⊗ₜ[ℚ] _ = c • (Ideal.Quotient.mkₐ ℚ J).toLinearMap.lTensor (ℚ × ℚ)
    (twoCoact (1, 0))
  simp [twoCoact, TensorProduct.smul_tmul', Prod.mk_zero_zero]

/-- The span of a semi-invariant vector, `v ↦ v ⊗ χ`, is stable. -/
theorem isStableUnder_span_semiInvariant (J : Ideal H) (v : V) (χ : H ⧸ J)
    (hv : FDComod.restrictCoact J V v = v ⊗ₜ χ) :
    FDComod.IsStableUnder J (Submodule.span k {v}) := by
  intro w hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  refine ⟨(⟨c • v, hw⟩ : Submodule.span k {v}) ⊗ₜ χ, ?_⟩
  rw [LinearMap.rTensor_tmul, map_smul, hv, TensorProduct.smul_tmul']
  rfl

/-- A tensor lies in `W ⊗ Q` exactly when all its coefficients in a basis of `Q` lie in `W`. -/
theorem mem_range_rTensor_iff {Q : Type u} [AddCommGroup Q] [Module k Q] {ι : Type*}
    [DecidableEq ι]
    (b : Module.Basis ι k Q) (W : Submodule k V) (t : V ⊗[k] Q) :
    t ∈ LinearMap.range (W.subtype.rTensor Q) ↔
      ∀ i, TensorProduct.equivFinsuppOfBasisRight b t i ∈ W := by
  classical
  constructor
  · rintro ⟨s, rfl⟩ i
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simpa using add_mem hx hy
    | tmul x q => simpa using W.smul_mem _ x.2
  · intro h
    rw [← (TensorProduct.equivFinsuppOfBasisRight b).symm_apply_apply t,
      TensorProduct.equivFinsuppOfBasisRight_symm_apply]
    exact Submodule.sum_mem _ fun i _ => ⟨(⟨_, h i⟩ : W) ⊗ₜ b i, rfl⟩

/-- Stable subspaces are closed under sums and intersections. -/
theorem isStableUnder_sup_inf (J : Ideal H) (W W' : Submodule k V)
    (h : FDComod.IsStableUnder J W) (h' : FDComod.IsStableUnder J W') :
    FDComod.IsStableUnder J (W ⊔ W') ∧ FDComod.IsStableUnder J (W ⊓ W') := by
  classical
  let b := Module.Free.chooseBasis k (H ⧸ J)
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hv
    rw [mem_range_rTensor_iff V b]
    intro i
    simp only [map_add, Finsupp.add_apply]
    exact add_mem (Submodule.mem_sup_left ((mem_range_rTensor_iff V b W _).1 (h x hx) i))
      (Submodule.mem_sup_right ((mem_range_rTensor_iff V b W' _).1 (h' y hy) i))
  · rw [mem_range_rTensor_iff V b]
    exact fun i => ⟨(mem_range_rTensor_iff V b W _).1 (h v hv.1) i,
      (mem_range_rTensor_iff V b W' _).1 (h' v hv.2) i⟩

/-- A stable line is spanned by a semi-invariant vector. -/
theorem exists_semiInvariant_of_isStableLine (J : Ideal H) (L : Submodule k V)
    (h : FDComod.IsStableLine J L) :
    ∃ (v : V) (χ : H ⧸ J), v ≠ 0 ∧ L = Submodule.span k {v} ∧
      FDComod.restrictCoact J V v = v ⊗ₜ χ := by
  obtain ⟨⟨v, hvL⟩, hne, hall⟩ := finrank_eq_one_iff'.1 h.1
  obtain ⟨t, ht⟩ := h.2 v hvL
  suffices key : ∀ t : L ⊗[k] (H ⧸ J), ∃ χ, L.subtype.rTensor (H ⧸ J) t = v ⊗ₜ χ by
    obtain ⟨χ, hχ⟩ := key t
    refine ⟨v, χ, fun h0 => hne (Subtype.ext h0), le_antisymm (fun x hx => ?_)
      ((Submodule.span_singleton_le_iff_mem v L).2 hvL), ht.symm.trans hχ⟩
    obtain ⟨c, hc⟩ := hall ⟨x, hx⟩
    exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val hc⟩
  intro t
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb, TensorProduct.tmul_add]⟩
  | tmul x q =>
    obtain ⟨c, rfl⟩ := hall x
    exact ⟨c • q, by rw [LinearMap.rTensor_tmul]; simp [TensorProduct.smul_tmul]⟩

/-- The line of weight one in `k₀ ⊕ k₁` is a stable line of every subgroup, the character being
the coordinate of the multiplicative group; it is not fixed by the whole group. -/
theorem isStableLine_two_second (J : Ideal (AddMonoidAlgebra ℚ ℤ)) :
    FDComod.IsStableLine J (Submodule.span ℚ {((0, 1) : ℚ × ℚ)} : Submodule ℚ two) ∧
      FDComod.restrictCoact J two ((0, 1) : ℚ × ℚ) =
        ((0, 1) : ℚ × ℚ) ⊗ₜ Ideal.Quotient.mkₐ ℚ J (AddMonoidAlgebra.single 1 1) := by
  have hχ : FDComod.restrictCoact J two ((0, 1) : ℚ × ℚ) =
      ((0, 1) : ℚ × ℚ) ⊗ₜ Ideal.Quotient.mkₐ ℚ J (AddMonoidAlgebra.single 1 1) := by
    change (Ideal.Quotient.mkₐ ℚ J).toLinearMap.lTensor (ℚ × ℚ) (twoCoact (0, 1)) = _
    simp [twoCoact, Prod.mk_zero_zero]
    rfl
  exact ⟨⟨finrank_span_singleton (fun h => one_ne_zero (congrArg Prod.snd
    (show ((0, 1) : ℚ × ℚ) = 0 from h))),
    isStableUnder_span_semiInvariant two J _ _ hχ⟩, hχ⟩

/-- A subspace is stable exactly when every point of the closed subgroup, with values in any
`k`-algebra `R`, carries it into its extension of scalars to `R`. -/
theorem isStableUnder_iff_points (J : Ideal H) (W : Submodule k V) :
    FDComod.IsStableUnder J W ↔
      ∀ (R : Type u) [CommRing R] [Algebra k R] (g : H →ₐ[k] R), J ≤ RingHom.ker g →
        ∀ w ∈ W, g.toLinearMap.lTensor V (V.coact w) ∈ LinearMap.range (W.subtype.rTensor R) := by
  constructor
  · intro h R _ _ g hg w hw
    obtain ⟨t, ht⟩ := h w hw
    refine ⟨(Ideal.Quotient.liftₐ J g hg).toLinearMap.lTensor W t, ?_⟩
    rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
      LinearMap.comp_apply, ht, FDComod.restrictCoact, LinearMap.comp_apply,
      ← LinearMap.lTensor_comp_apply]
    exact congrArg (fun f => LinearMap.lTensor V f (V.coact w)) (LinearMap.ext fun a => rfl)
  · intro h v hv
    exact h (H ⧸ J) (Ideal.Quotient.mkₐ k J) (fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 ha) v hv

end StableSubspaceTests

end StableTests
