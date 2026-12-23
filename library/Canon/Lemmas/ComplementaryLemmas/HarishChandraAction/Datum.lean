/-
The Lie data of the multiplicative and of the additive group.
-/
import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.HarishChandraAction

/-!
# The Lie data of the multiplicative and of the additive group

Over a field `k` of characteristic `0` the Lie algebra of both groups is `k` with the zero bracket.
For the multiplicative group it is the Levi part, with the integers as weights. For the additive
group it is the unipotent part.

## Main results

All names are in `ComplementaryLemmas`.

* `discreteStructure`: the discrete topology of a finite-dimensional Lie algebra.
* `gmDatum`: the data of the multiplicative group.
* `gaDatum`: the data of the additive group.
* `isIntegrable_gmDatum_iff`, `isIntegrable_gaDatum_iff`: which actions integrate to these groups.
* `isIntegrable_of_subsingleton`: actions on a zero space integrate.
-/

noncomputable section

open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas

/-- The discrete topology of a finite-dimensional Lie algebra. -/
def discreteStructure (k h : Type*) [Field k] [LieRing h] [LieAlgebra k h]
    [FiniteDimensional k h] : ProfiniteStructure k h ℕ where
  ideal _ := ⊥
  antitone _ _ _ := le_rfl
  finiteCodim _ := inferInstance
  iInf_eq_bot := iInf_const
  complete f hf := ⟨f 0, fun i ↦ by
    rw [LieSubmodule.mem_bot, sub_eq_zero]
    exact (sub_eq_zero.1 ((LieSubmodule.mem_bot _).1 (hf 0 i i.zero_le))).symm⟩

variable (k : Type*) [Field k]

/-- The adjoint action of a commutative algebra has the weight zero alone. -/
theorem top_le_weights_zero {T : LieSubalgebra k k} (P : Submodule ℤ (Module.Dual k T)) :
    (⊤ : Submodule k k) ≤ ⨆ μ ∈ P, ⨅ x : T, (LieAlgebra.ad k k x).eigenspace (μ x) :=
  le_iSup₂_of_le 0 (zero_mem _) <| le_iInf fun x y _ ↦ by
    rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply, (Commute.all (x : k) y).lie_eq,
      LinearMap.zero_apply, zero_smul]

variable [CharZero k]

/-- The Lie data of the multiplicative group. -/
def gmDatum : ProAlgebraicDatum k k :=
  have hab : IsLieAbelian (⊤ : LieSubalgebra k k) :=
    ⟨fun x y ↦ Subtype.ext ((Commute.all (x : k) y).lie_eq)⟩
  have hbot (x : (⊥ : LieSubalgebra k k)) : x = 0 := Subtype.ext ((LieSubalgebra.mem_bot _).1 x.2)
  { charZero := inferInstance
    nil := ⊥
    levi := ⊤
    disjoint_nil_levi := disjoint_bot_left
    levi_normalizes := fun x _ y _ ↦ by rw [(Commute.all x y).lie_eq]; exact zero_mem _
    finiteDimensional_levi := inferInstance
    radical_levi_le := le_top.trans ((isLieAbelian_iff_center_eq_top k _).1 hab).ge
    torus := ⊤
    torus_le := le_rfl
    isLieAbelian_torus := hab
    isCartanSubalgebra_torus := by
      rw [show LieSubalgebra.ofLe (le_refl (⊤ : LieSubalgebra k k)) = ⊤ from
        SetLike.ext fun x ↦ by simp]
      infer_instance
    weights := Submodule.span ℤ {(⊤ : LieSubalgebra k k).incl.toLinearMap}
    exists_basis_weights := by
      refine ⟨_, ?_, ?_, rfl⟩
      · refine LinearIndepOn.singleton fun h ↦ one_ne_zero (α := k) ?_
        exact LinearMap.congr_fun h (⟨1, LieSubalgebra.mem_top 1⟩ : (⊤ : LieSubalgebra k k))
      · refine eq_top_iff.2 fun f _ ↦ Submodule.mem_span_singleton.2
          ⟨f ⟨1, LieSubalgebra.mem_top 1⟩, LinearMap.ext fun x ↦ ?_⟩
        have hx : x = (x : k) • (⟨1, LieSubalgebra.mem_top 1⟩ : (⊤ : LieSubalgebra k k)) :=
          Subtype.ext (mul_one (x : k)).symm
        conv_rhs => rw [hx, map_smul]
        exact mul_comm _ _
    coroot_integral := fun _ t _ _ _ _ ↦
      (t.h_ne_zero (t.lie_e_f.symm.trans (Commute.all _ _).lie_eq)).elim
    congruence := discreteStructure k _
    lie_mem_congruence := fun _ _ _ _ _ ↦ (LieSubmodule.mem_bot _).2 (hbot _)
    nilpotent := fun _ ↦ ⟨0, fun x _ ↦ (LieSubmodule.mem_bot _).2 (hbot x)⟩
    levi_le := le_top.trans (top_le_weights_zero k _)
    nil_le := fun _ ↦ (le_top.trans (top_le_weights_zero k _)).trans le_sup_left }

/-- The Lie data of the additive group. -/
def gaDatum : ProAlgebraicDatum k k :=
  unipotentDatum inferInstance ⊤ (discreteStructure k _) fun _ ↦
    ⟨1, ((LieModule.trivial_iff_lower_central_eq_bot k _ _).1
      (⟨fun x y ↦ Subtype.ext ((Commute.all (x : k) y).lie_eq)⟩ :
        LieModule.IsTrivial (⊤ : LieSubalgebra k k) (⊤ : LieSubalgebra k k))).le⟩

section Integrable

variable {k} {L V : Type*} [LieRing L] [LieAlgebra k L] [AddCommGroup V] [Module k V]

omit [CharZero k] in
/-- The zero algebra acts locally nilpotently. -/
theorem isLocallyNilpotentOn_bot (ρ : L →ₗ⁅k⁆ Module.End k V) :
    ProAlgebraicDatum.IsLocallyNilpotentOn ⊥ ρ :=
  fun _ ↦ ⟨1, fun x ↦ by simp [List.ofFn_succ, (LieSubalgebra.mem_bot _).1 (x 0).2]⟩

omit [CharZero k] in
/-- The zero algebra acts locally finitely. -/
theorem isLocallyFiniteOn_bot (ρ : L →ₗ⁅k⁆ Module.End k V) :
    ProAlgebraicDatum.IsLocallyFiniteOn ⊥ ρ :=
  fun v ↦ ⟨Submodule.span k {v}, Submodule.mem_span_singleton_self v, inferInstance,
    fun x hx w _ ↦ by
      rw [(LieSubalgebra.mem_bot x).1 hx, map_zero, LinearMap.zero_apply]
      exact zero_mem _⟩

omit [CharZero k] in
/-- The action of the Lie algebra of a pro-unipotent group integrates if and only if it is smooth
and locally nilpotent. -/
theorem isIntegrable_unipotentPart_iff (K : ProAlgebraicDatum k L) (ρ : L →ₗ⁅k⁆ Module.End k V) :
    K.unipotentPart.IsIntegrable ρ ↔
      K.IsSmooth ρ ∧ ProAlgebraicDatum.IsLocallyNilpotentOn K.nil ρ := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, isLocallyFiniteOn_bot ρ, ?_⟩⟩
  refine eq_top_iff.2 <| le_iSup₂_of_le 0 (zero_mem _) <| le_iInf fun x v _ ↦ ?_
  rw [Module.End.mem_eigenspace_iff, (LieSubalgebra.mem_bot _).1 x.2, map_zero,
    LinearMap.zero_apply, LinearMap.zero_apply, zero_smul]

omit [CharZero k] in
/-- Every action on a zero space integrates. -/
theorem isIntegrable_of_subsingleton [Subsingleton V] (K : ProAlgebraicDatum k L)
    (ρ : L →ₗ⁅k⁆ Module.End k V) : K.IsIntegrable ρ :=
  ⟨fun _ ↦ ⟨0, fun _ _ ↦ Subsingleton.elim _ _⟩, fun _ ↦ ⟨0, fun _ ↦ Subsingleton.elim _ _⟩,
    fun v ↦ ⟨⊥, by rw [Subsingleton.elim v 0]; exact zero_mem _, inferInstance, fun x _ w _ ↦ by
      rw [Subsingleton.elim (ρ x w) 0]; exact zero_mem _⟩,
    eq_top_iff.2 fun v _ ↦ by rw [Subsingleton.elim v 0]; exact zero_mem _⟩

/-- The integral weights of the multiplicative group. -/
theorem mem_weights_gmDatum {μ : Module.Dual k (⊤ : LieSubalgebra k k)} :
    μ ∈ (gmDatum k).weights ↔ ∃ n : ℤ, μ ⟨1, LieSubalgebra.mem_top 1⟩ = n := by
  change μ ∈ Submodule.span ℤ {(⊤ : LieSubalgebra k k).incl.toLinearMap} ↔ _
  refine Submodule.mem_span_singleton.trans (exists_congr fun n ↦ ⟨?_, fun h ↦ ?_⟩)
  · rintro rfl
    exact (zsmul_eq_mul _ _).trans (mul_one _)
  · refine LinearMap.ext fun x ↦ ?_
    have hx : x = (x : k) • (⟨1, LieSubalgebra.mem_top 1⟩ : (⊤ : LieSubalgebra k k)) :=
      Subtype.ext (mul_one (x : k)).symm
    conv_rhs => rw [hx, map_smul, h]
    exact (zsmul_eq_mul _ _).trans (mul_comm _ _)

/-- An action of the Lie algebra of the multiplicative group integrates if and only if it is
semisimple with integral eigenvalues. -/
theorem isIntegrable_gmDatum_iff (ρ : k →ₗ⁅k⁆ Module.End k V) :
    (gmDatum k).IsIntegrable ρ ↔ ⨆ n : ℤ, (ρ 1).eigenspace (n : k) = ⊤ := by
  have hρ (x : k) : ρ x = x • ρ 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  refine ⟨fun h ↦ eq_top_iff.2 (h.2.2.2.ge.trans (iSup₂_le fun μ hμ ↦ ?_)), fun h ↦ ?_⟩
  · obtain ⟨n, hn⟩ := mem_weights_gmDatum.1 hμ
    exact (iInf_le _ ⟨1, LieSubalgebra.mem_top 1⟩).trans (hn ▸ le_iSup (fun n : ℤ ↦
      (ρ 1).eigenspace (n : k)) n)
  · refine ⟨fun v ↦ ⟨0, fun x _ ↦ ?_⟩, isLocallyNilpotentOn_bot ρ, fun v ↦ ?_, ?_⟩
    · rw [(LieSubalgebra.mem_bot _).1 x.2, map_zero, LinearMap.zero_apply]
    · refine Submodule.iSup_induction _ (motive := fun v ↦ ∃ W : Submodule k V, v ∈ W ∧
        FiniteDimensional k W ∧ ∀ x ∈ (gmDatum k).levi, ∀ w ∈ W, ρ x w ∈ W)
        (h.ge (Submodule.mem_top (x := v))) (fun n v hv ↦ ?_) ?_ ?_
      · refine ⟨Submodule.span k {v}, Submodule.mem_span_singleton_self v, inferInstance,
          fun x _ w hw ↦ ?_⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
        rw [hρ, LinearMap.smul_apply, map_smul, Module.End.mem_eigenspace_iff.1 hv]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
          (Submodule.mem_span_singleton_self v)))
      · exact ⟨⊥, zero_mem _, inferInstance, fun x _ w hw ↦ by
          rw [(Submodule.mem_bot k).1 hw, map_zero]; exact zero_mem _⟩
      · rintro v v' ⟨W, hv, hW, hs⟩ ⟨W', hv', hW', hs'⟩
        refine ⟨W ⊔ W', Submodule.add_mem_sup hv hv', inferInstance, fun x hx u hu ↦ ?_⟩
        obtain ⟨w, hw, w', hw', rfl⟩ := Submodule.mem_sup.1 hu
        rw [map_add]
        exact Submodule.add_mem_sup (hs x hx _ hw) (hs' x hx _ hw')
    · refine eq_top_iff.2 (h.ge.trans (iSup_le fun n ↦ ?_))
      refine le_iSup₂_of_le (n • (⊤ : LieSubalgebra k k).incl.toLinearMap)
        (mem_weights_gmDatum.2 ⟨n, (zsmul_eq_mul _ _).trans (mul_one _)⟩) (le_iInf fun x v hv ↦ ?_)
      rw [Module.End.mem_eigenspace_iff, hρ, LinearMap.smul_apply,
        Module.End.mem_eigenspace_iff.1 hv, smul_smul]
      exact congrArg (· • v) ((mul_comm _ _).trans (zsmul_eq_mul _ _).symm)

/-- An action of the Lie algebra of the additive group integrates if and only if it is locally
nilpotent. -/
theorem isIntegrable_gaDatum_iff (ρ : k →ₗ⁅k⁆ Module.End k V) :
    (gaDatum k).IsIntegrable ρ ↔ ∀ v, ∃ N, (ρ 1 ^ N) v = 0 := by
  have hρ (x : k) : ρ x = x • ρ 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  refine (isIntegrable_unipotentPart_iff (gaDatum k) ρ).trans ⟨fun h v ↦ ?_, fun h ↦ ⟨fun v ↦
    ⟨0, fun x hx ↦ ?_⟩, fun v ↦ ?_⟩⟩
  · obtain ⟨N, hN⟩ := h.2 v
    refine ⟨N, ?_⟩
    have := hN fun _ ↦ ⟨1, LieSubalgebra.mem_top 1⟩
    rwa [List.ofFn_const, List.prod_replicate] at this
  · have hx' : (x : (⊤ : LieSubalgebra k k)) = 0 := (LieSubmodule.mem_bot (R := k)
      (L := (⊤ : LieSubalgebra k k)) (M := (⊤ : LieSubalgebra k k)) x).1 hx
    exact LinearMap.congr_fun ((congrArg (fun y : (⊤ : LieSubalgebra k k) ↦ ρ y) hx').trans
      (map_zero ρ)) v
  · obtain ⟨N, hN⟩ := h v
    refine ⟨N, fun x ↦ ?_⟩
    have hp : ∀ (N : ℕ) (x : Fin N → (gaDatum k).nil), ∃ c : k,
        (List.ofFn fun i ↦ ρ (x i)).prod = c • ρ 1 ^ N := fun N ↦ by
      induction N with
      | zero => exact fun _ ↦ ⟨1, by simp⟩
      | succ N ih =>
        intro x
        obtain ⟨c, hc⟩ := ih fun i ↦ x i.succ
        exact ⟨(x 0 : k) * c, by
          rw [List.ofFn_succ, List.prod_cons, hc, hρ, smul_mul_smul_comm, pow_succ']⟩
    obtain ⟨c, hc⟩ := hp N x
    rw [hc, LinearMap.smul_apply, hN, smul_zero]

end Integrable

end ComplementaryLemmas
