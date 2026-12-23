/-
Weights pulled back along a homomorphism and the transfer of weighted signatures.
-/
import Canon.Lemmas.CassonGordon.Signature.Cut
import Canon.Lemmas.CassonGordon.Signature.FiniteQuotient
import Canon.Lemmas.CassonGordon.Signature.FixedPart

/-!
# Pulled back weights

A weight `w` on `G` pulls back along `φ : Γ →* G` to the weight with values `w (φ h) / |ker φ|`.
It absorbs the average over the kernel, so its form only sees the classes fixed by the kernel.  If
`φ` is onto and `G` acts on a closed manifold `X` containing the quotient by `ker φ` of an
invariant free piece `W` of a closed manifold `P` with action of `Γ`, compatibly, and all classes
of `P` are supported in `W`, the signature of the weight on the classes supported in the image of
`W` is that of the pulled back weight on all classes of `P`.

## Main definitions

* `MonoidAlgebra.pullWeight φ w`: the pulled back weight.

## Main results

* `LinearMap.BilinForm.signatureOn_weighted_eq_fixedPart`.
* `CassonGordon.signatureOn_weighted_classesIn_range`: the transfer.
-/

open Set Function AlgebraicTopology LinearMap.BilinForm Pointwise

noncomputable section

namespace MonoidHom

variable {Γ G M : Type*} [Group Γ] [Group G] [Fintype Γ] [Fintype G] [AddCommMonoid M]
  (φ : Γ →* G)

/-- A sum over the source of a surjective homomorphism is the order of the kernel times that over
the target. -/
theorem sum_comp_of_surjective (hφ : Surjective φ) (F : G → M) :
    ∑ h, F (φ h) = Nat.card φ.ker • ∑ g, F g := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ φ, Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_congr rfl fun h hh => by rw [(Finset.mem_filter.1 hh).2], Finset.sum_const,
    MonoidHom.card_fiber_eq_of_mem_range φ (hφ g) ⟨1, map_one φ⟩, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  simp [MonoidHom.mem_ker]

end MonoidHom

namespace MonoidAlgebra

variable {Γ G : Type*} [CommGroup Γ] [CommGroup G] [Fintype Γ] (φ : Γ →* G)

/-- The weight pulled back along `φ`, divided by the order of the kernel. -/
def pullWeight (w : ℚ[G]) : ℚ[Γ] :=
  (Nat.card φ.ker : ℚ)⁻¹ • ∑ h, single h (w.coeff (φ h))

/-- The values of a pulled back weight. -/
theorem coeff_pullWeight (w : ℚ[G]) (h : Γ) :
    (pullWeight φ w).coeff h = (Nat.card φ.ker : ℚ)⁻¹ * w.coeff (φ h) := by
  classical
  simp [pullWeight, coeff_sum, coeff_single, Finsupp.single_apply]

/-- An even weight pulls back to an even one. -/
theorem mapDomain_inv_pullWeight {w : ℚ[G]} (hw : w.mapDomain (·⁻¹) = w) :
    (pullWeight φ w).mapDomain (·⁻¹) = pullWeight φ w := by
  ext h
  show Finsupp.mapDomain (·⁻¹) (pullWeight φ w).coeff h = _
  conv_lhs => rw [← inv_inv h, Finsupp.mapDomain_apply inv_injective, coeff_pullWeight, map_inv]
  rw [coeff_pullWeight]
  refine congrArg _ ?_
  conv_lhs => rw [← hw]
  exact Finsupp.mapDomain_apply inv_injective w.coeff (φ h)

variable [Fintype φ.ker]

/-- A pulled back weight absorbs the average over the kernel. -/
theorem pullWeight_mul_subgroupAverage (w : ℚ[G]) :
    pullWeight φ w * subgroupAverage φ.ker = pullWeight φ w := by
  have hl : ∀ l : φ.ker, pullWeight φ w * single (l : Γ) 1 = pullWeight φ w := fun l => by
    rw [pullWeight, smul_mul_assoc, Finset.sum_mul]
    refine congrArg _ (Fintype.sum_equiv (Equiv.mulRight (l : Γ)) _ _ fun h => ?_)
    rw [single_mul_single, mul_one, Equiv.coe_mulRight, map_mul, MonoidHom.mem_ker.1 l.2, mul_one]
  rw [subgroupAverage, mul_smul_comm, Finset.mul_sum, Finset.sum_congr rfl fun l _ => hl l,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    ← Nat.card_eq_fintype_card, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne'), one_smul]

/-- The unit weight pulls back to the average over the kernel. -/
theorem pullWeight_one : pullWeight φ 1 = subgroupAverage φ.ker := by
  classical
  ext h
  simp only [coeff_pullWeight, subgroupAverage, coeff_smul, coeff_sum, one_def, coeff_single,
    Finsupp.smul_apply, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply, smul_eq_mul]
  refine congrArg _ ?_
  by_cases hh : φ h = 1
  · rw [if_pos hh.symm, Finset.sum_eq_single ⟨h, hh⟩
      (fun l _ hl => if_neg fun e => hl (Subtype.ext e))
      (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]
  · rw [if_neg (Ne.symm hh), Finset.sum_eq_zero fun (l : φ.ker) _ => if_neg fun (e : (l : Γ) = h) =>
      hh (MonoidHom.mem_ker.1 (e ▸ l.2))]

end MonoidAlgebra

namespace LinearMap.BilinForm

variable {G : Type*} [CommGroup G] [Fintype G] {H : Type*} [AddCommGroup H] [Module ℚ H]
  {B : LinearMap.BilinForm ℚ H} {ρ : Representation ℚ G H}

/-- The value of a weighted form as a sum. -/
theorem weighted_eq_sum (w : MonoidAlgebra ℚ G) (x y : H) :
    B.weighted ρ w x y = ∑ g, w.coeff g * B x (ρ g y) := by
  rw [weighted_apply]
  conv_lhs => rw [← MonoidAlgebra.sum_single_eq w]
  simp [Representation.asAlgebraHom_single]

omit [Fintype G] in
/-- The weighted forms of the negative form. -/
theorem weighted_neg (w : MonoidAlgebra ℚ G) : (-B).weighted ρ w = -B.weighted ρ w :=
  LinearMap.ext fun x => LinearMap.ext fun y => by simp [weighted_apply]

variable [FiniteDimensional ℚ H] (K : Subgroup G) [Fintype K]

/-- A weight absorbing the average over a subgroup only sees the fixed classes. -/
theorem signatureOn_weighted_eq_fixedPart (hB : B.IsSymm)
    (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y) {w : MonoidAlgebra ℚ G}
    (hw : w.mapDomain (·⁻¹) = w) (hwK : w * MonoidAlgebra.subgroupAverage K = w) :
    (B.weighted ρ w).signatureOn ⊤ = (B.weighted ρ w).signatureOn (fixedPart K ρ) := by
  have hkill : ∀ x, ∀ y ∈ movingPart K ρ, B.weighted ρ w x y = 0 := fun x y hy => by
    rw [weighted_apply, ← hwK, map_mul, Module.End.mul_apply,
      show ρ.asAlgebraHom (MonoidAlgebra.subgroupAverage K) y = 0 from hy, map_zero, map_zero]
  rw [← fixedPart_sup_movingPart K (ρ := ρ),
    signatureOn_sup (weighted_isSymm hB hρ hw) fun x _ y hy => hkill x y hy,
    signatureOn_eq_zero_of_antiIsometry (B.weighted ρ w) (A := movingPart K ρ) LinearMap.id
      (Submodule.map_id _) fun x hx => by rw [LinearMap.id_apply, hkill x x hx, neg_zero],
    add_zero]

end LinearMap.BilinForm

namespace CassonGordon

variable {G Γ X P : Type} [CommGroup G] [Fintype G] [CommGroup Γ] [Fintype Γ]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [TopologicalSpace P] [T2Space P] [CompactSpace P] [MulAction Γ P] [ContinuousConstSMul Γ P]
  {n k : ℕ} {O : singularChain X n → X → Prop} {OP : singularChain P n → P → Prop}
  {W : Set P} {π : C(↥W, X)}

/-- **The transfer of a weighted signature.** -/
theorem signatureOn_weighted_classesIn_range (hO : IsOrientation O) (hOP : IsOrientation OP)
    (hk : k + k = n)
    (hρP : ∀ (h : Γ) x y, Oriented.selfPairing hOP hk (cohomologyRep Γ P k h x)
      (cohomologyRep Γ P k h y) = Oriented.selfPairing hOP hk x y)
    (hn : n ≠ 0) (he : Even k) {φ : Γ →* G} (hφ : Surjective φ)
    [Fintype φ.ker] (hπ : IsOrbitMap W π φ.ker)
    (hor : MapsOrientation (subsetInclusion W) (pullbackOrientation π O) OP)
    (hW : ∀ h : Γ, ∀ x ∈ W, h • x ∈ W)
    (hπφ : ∀ (h : Γ) (x : ↥W), π ⟨h • (x : P), hW h x x.2⟩ = φ h • π x)
    (hWtop : classesIn W k = ⊤) {w : MonoidAlgebra ℚ G} (hw : w.mapDomain (·⁻¹) = w) :
    ((Oriented.selfPairing hO hk).weighted (cohomologyRep G X k) w).signatureOn
        (classesIn (range π) k) =
      ((Oriented.selfPairing hOP hk).weighted (cohomologyRep Γ P k)
        (MonoidAlgebra.pullWeight φ w)).signatureOn ⊤ := by
  classical
  have := Oriented.finiteDimensional_middle hO hn hk
  have := Oriented.finiteDimensional_middle hOP hn hk
  have : ContinuousConstSMul φ.ker P := ⟨fun l => continuous_const_smul (l : Γ)⟩
  rw [signatureOn_weighted_eq_fixedPart φ.ker (Oriented.selfPairing_isSymm hOP hk he)
    hρP (MonoidAlgebra.mapDomain_inv_pullWeight φ hw)
    (MonoidAlgebra.pullWeight_mul_subgroupAverage φ w)]
  have hinv : ∀ g : G, g • range π = range π := fun g => by
    ext y
    rw [mem_smul_set_iff_inv_smul_mem]
    obtain ⟨h, rfl⟩ := hφ g
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨⟨h • (x : P), hW h x x.2⟩, by rw [hπφ, hx, smul_inv_smul]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨h⁻¹ • (x : P), hW h⁻¹ x x.2⟩, by rw [hπφ, map_inv]⟩
  let c : compactSupportCocycles (range π) k →ₗ[ℚ] singularCohomologyB ℚ X ℚ k :=
    ((singularCoboundariesB ℚ X ℚ k).submoduleOf (singularCocyclesB ℚ X ℚ k)).mkQ ∘ₗ
      Submodule.inclusion (fun _ hθ => hθ.2)
  have hcrange : LinearMap.range c = classesIn (range π) k := by
    refine le_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨θ, rfl⟩
      exact mk_mem_classesIn θ.2
    · obtain ⟨θ, hθ, rfl⟩ := exists_mk_eq_of_mem_classesIn hx
      exact ⟨⟨θ, hθ⟩, rfl⟩
  have hTrange : LinearMap.range (finiteTransfer hπ k) =
      fixedPart φ.ker (cohomologyRep Γ P k) := by
    rw [range_finiteTransfer, hWtop, top_inf_eq]
    ext x
    exact ⟨fun h l => h ⟨l, trivial⟩, fun h l => h l.1⟩
  -- an element of `Γ` moves a transfer to that of the translate
  have hmove : ∀ (h : Γ) (θ : compactSupportCocycles (range π) k),
      Oriented.selfPairing hOP hk (finiteTransfer hπ k θ)
          (cohomologyRep Γ P k h (finiteTransfer hπ k θ)) =
        (Nat.card φ.ker : ℚ) *
          Oriented.selfPairing hO hk (c θ) (cohomologyRep G X k (φ h) (c θ)) := by
    intro h θ
    have hm : singularCochainMap ℚ ℚ k ((Homeomorph.smul (φ h)⁻¹ : X ≃ₜ X) : C(X, X)) θ.1 ∈
        compactSupportCocycles (range π) k := by
      have h1 := singularCochainMap_mem_compactSupportCocycles
        (Homeomorph.smul (φ h)⁻¹ : X ≃ₜ X) θ.2
      rwa [show ((Homeomorph.smul (φ h)⁻¹ : X ≃ₜ X) : X → X) ⁻¹' range π = range π by
        ext y
        show (φ h)⁻¹ • y ∈ range π ↔ _
        rw [← mem_smul_set_iff_inv_smul_mem, hinv]] at h1
    have hT : cohomologyRep Γ P k h (finiteTransfer hπ k θ) = finiteTransfer hπ k ⟨_, hm⟩ :=
      (map_finiteTransfer hπ (Homeomorph.smul (φ h)⁻¹) (Homeomorph.smul h⁻¹)
        (Set.ext fun y => ⟨fun hy => by
          have := hW h _ hy
          rwa [Homeomorph.smul_apply, smul_inv_smul] at this, fun hy => hW h⁻¹ y hy⟩)
        ⟨fun x => ⟨h⁻¹ • (x : P), hW h⁻¹ x x.2⟩,
          ((continuous_const_smul h⁻¹).comp continuous_subtype_val).subtype_mk _⟩
        (fun _ => rfl) (fun x => by
          show (φ h)⁻¹ • π x = π ⟨h⁻¹ • (x : P), hW h⁻¹ x x.2⟩
          rw [hπφ, map_inv]) θ hm).symm
    rw [hT, selfPairing_finiteTransfer hπ hOP hO hor hk, Nat.card_eq_fintype_card]
    rfl
  rw [← signatureOn_smul_of_pos ((Oriented.selfPairing hO hk).weighted (cohomologyRep G X k) w) _
    (c := (Nat.card φ.ker : ℚ)) (Nat.cast_pos.2 Nat.card_pos)]
  refine signatureOn_eq_of_pullback _ _ hcrange hTrange fun θ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, weighted_eq_sum, weighted_eq_sum,
    ← nsmul_eq_mul, ← MonoidHom.sum_comp_of_surjective φ hφ]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [MonoidAlgebra.coeff_pullWeight, hmove, mul_assoc, ← mul_assoc (w.coeff (φ h)),
    mul_comm (w.coeff (φ h)) (Nat.card φ.ker : ℚ), mul_assoc,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne')]

end CassonGordon
