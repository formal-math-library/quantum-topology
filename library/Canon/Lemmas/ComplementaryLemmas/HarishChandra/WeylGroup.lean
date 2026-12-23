/-
The infinitesimal characters are invariant under the Weyl group.
-/
import Canon.Lemmas.ComplementaryLemmas.HarishChandra.Homomorphism
import Canon.Lemmas.Lie.HighestWeightCharacter.Integrable

/-!
# Infinitesimal characters and the Weyl group

The infinitesimal character of a linear form `λ` on the Cartan subalgebra depends only on the orbit
of `λ` under the Weyl group.

For the proof let `α` be a simple root and `g` a vector of highest weight `μ` with `μ (α∨) = n` in a
Verma module.  Then `f ^ (n + 1) g` is again a vector of a highest weight, so the centre of the
enveloping algebra acts on both vectors by the same character.  This gives the invariance under the
reflection for infinitely many forms on every line in the direction of `α`, and the characters are
polynomials along such a line.

## Main results

* `ComplementaryLemmas.HarishChandra.antipode_smul_highest`: the centre on a vector of highest weight.
* `ComplementaryLemmas.HarishChandra.exists_highest`: Verma modules.
* `ComplementaryLemmas.HarishChandra.infinitesimalCharacter_smul`: the invariance under the Weyl group.
-/

universe u v

open scoped TensorProduct
open LieModule Module LieAlgebra LieAlgebra.IsKilling UniversalEnvelopingAlgebra
open LieAlgebra.IsKilling.formalCharacter
open FurtherTheory.GinzburgKazhdan.Generation

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace ComplementaryLemmas.HarishChandra

variable {K : Type u} {L : Type v} [Field K]

/-- The antipode keeps the centre of an enveloping algebra. -/
theorem commute_antipode [LieRing L] [LieAlgebra K L]
    (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L))
    (a : UniversalEnvelopingAlgebra K L) : Commute (hopfAlgebra.antipode K L z) a := by
  have hz := Subalgebra.mem_center_iff.1 z.2
  induction a using induction_left with
  | one => exact Commute.one_right _
  | smul r a ha => exact ha.smul_right r
  | add a c ha hc => exact ha.add_right hc
  | ι_mul x a ha =>
    refine Commute.mul_right (neg_neg (ι K x) ▸ Commute.neg_right ?_) ha
    rw [← hopfAlgebra.antipode_ι]
    exact (hopfAlgebra.antipode_mul ..).symm.trans
      ((congrArg _ (hz (ι K x))).trans (hopfAlgebra.antipode_mul ..))

variable [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (rootSystem H).Base}

section Highest

variable {V : Type*} [AddCommGroup V] [Module K V] [Module (UniversalEnvelopingAlgebra K L) V]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) V] {g : V} {μ : Dual K H}

/-- The antipode of a central element acts on a vector of highest weight `μ` by the value of the
Harish-Chandra homomorphism at `-μ`. -/
theorem antipode_smul_highest
    (hn : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ι K x • g = 0)
    (hh : ∀ h : H, ι K (h : L) • g = μ h • g)
    (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) :
    hopfAlgebra.antipode K L z • g =
      lift K (lieCharacterEquivLinearDual.symm (-μ)) (harishChandraHom H b z) • g := by
  have hN : ∀ x ∈ positiveRootSpaces H b, ι K x • g = 0 := by
    let Φ : L →ₗ[K] V := ((Algebra.lsmul K K V).toLinearMap.flip g) ∘ₗ (ι K).toLinearMap
    have h : positiveRootSpaces H b ≤ LinearMap.ker Φ := iSup₂_le hn
    exact fun x hx ↦ h hx
  have hI : ∀ a ∈ (positiveRootSpaces H b).map (ι K).toLinearMap * ⊤,
      hopfAlgebra.antipode K L a • g = 0 := by
    intro a ha
    induction ha using Submodule.mul_induction_on' with
    | mem_mul_mem m hm c _ =>
      obtain ⟨x, hx, rfl⟩ := hm
      have h : hopfAlgebra.antipode K L (ι K x) • g = 0 := by
        rw [hopfAlgebra.antipode_ι, neg_smul, hN x hx, neg_zero]
      rw [hopfAlgebra.antipode_mul, mul_smul]
      exact (congrArg (hopfAlgebra.antipode K L c • ·) h).trans (smul_zero _)
    | add a _ c _ ha hc => rw [map_add, add_smul, ha, hc, add_zero]
  have hU (u : UniversalEnvelopingAlgebra K H) :
      hopfAlgebra.antipode K L (lift K ((ι K).comp H.incl) u) • g =
        lift K (lieCharacterEquivLinearDual.symm (-μ)) u • g := by
    induction u using induction_left with
    | one =>
      rw [map_one (lift K _), map_one (lift K _), hopfAlgebra.antipode_one, one_smul, one_smul]
    | add a c ha hc => rw [map_add, map_add, map_add, add_smul, add_smul, ha, hc]
    | smul r a ha => rw [map_smul, map_smul, map_smul, smul_assoc, smul_assoc, ha]
    | ι_mul h a ha =>
      have h1 : hopfAlgebra.antipode K L (ι K (h : L)) • g = (-μ) h • g := by
        rw [hopfAlgebra.antipode_ι, neg_smul, hh, LinearMap.neg_apply, neg_smul]
      rw [map_mul (lift K _), map_mul (lift K _), lift_ι_apply, lift_ι_apply,
        hopfAlgebra.antipode_mul, mul_smul, LieHom.comp_apply, LieSubalgebra.coe_incl, h1,
        smul_comm, ha, ← mul_smul]
      rfl
  have h := hI _ (sub_harishChandraHom_mem b z)
  rwa [map_sub, sub_smul, sub_eq_zero, hU] at h

/-- In a module with a vector `g` of highest weight `μ`, for a simple root `α` with `μ (α∨) = n` the
positive root vectors kill the vector `f ^ (n + 1) g`, where `f` is the negative root vector. -/
theorem smul_pow_smul_highest
    (hn : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ι K x • g = 0)
    (hh : ∀ h : H, ι K (h : L) • g = μ h • g) {α : H.root} (hα : α ∈ b.support) {e f : L}
    (t : IsSl2Triple ((coroot α.1 : H) : L) e f) (he : e ∈ rootSpace H (α.1 : H → K))
    (hf : f ∈ rootSpace H (((rootSystem H).reflectionPerm α α).1 : H → K)) {n : ℕ}
    (hμ : μ (coroot α.1) = n) (β : H.root) (hβ : b.IsPos β) {x : L}
    (hx : x ∈ rootSpace H (β.1 : H → K)) : ι K x • (ι K f) ^ (n + 1) • g = 0 := by
  have hα' : α.1.IsNonZero := (Finset.mem_filter.1 α.2).2
  -- the other positive root vectors kill every `f ^ k g`
  have hkill (k : ℕ) : ∀ β : H.root, b.IsPos β → β ≠ α →
      ∀ x ∈ rootSpace H (β.1 : H → K), ι K x • (ι K f) ^ k • g = 0 := by
    induction k with
    | zero => intro β hβ _ x hx; simpa using hn β hβ x hx
    | succ k ih =>
      intro β hβ hβα x hx
      have hc (c : K) (h : (β.1 : H → K) = c • (α.1 : H → K)) : False := by
        rcases eq_neg_or_eq_of_eq_smul α.1 β.1 (Finset.mem_filter.1 β.2).2 c h with h | h
        · let := (rootSystem H).indexNeg
          refine (RootPairing.Base.IsPos.neg_iff_not b α).1 ?_ (b.isPos_of_mem_support hα)
          convert hβ
          exact Subtype.ext (DFunLike.coe_injective ((coe_reflectionPerm_self α).trans
            (congrArg DFunLike.coe h).symm))
        · exact hβα (Subtype.ext h)
      have hxf := lie_mem_genWeightSpace_of_mem_genWeightSpace hx hf
      rw [coe_reflectionPerm_self] at hxf
      rw [pow_succ', mul_smul, ι_smul_ι_smul, ih β hβ hβα x hx, smul_zero, zero_add]
      by_cases hbot : rootSpace H ((β.1 : H → K) + -(α.1 : H → K)) = ⊥
      · rw [(LieSubmodule.eq_bot_iff _).1 hbot _ hxf, map_zero, zero_smul]
      let γ : Weight K H L := ⟨_, hbot⟩
      have hγ : (γ : H → K) = β.1 + -(α.1 : H → K) := rfl
      let δ : H.root := ⟨γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h ↦
        hc 1 (by rw [one_smul]; exact add_neg_eq_zero.1 (hγ.symm.trans h))⟩⟩
      refine ih δ (hβ.sub hα (LinearMap.ext fun y ↦ (sub_eq_add_neg (β.1 y) (α.1 y)).symm))
        (fun h ↦ hc 2 ?_) _ hxf
      rw [two_smul, ← add_neg_eq_iff_eq_add, ← hγ]
      exact congrArg (fun δ : H.root ↦ (δ.1 : H → K)) h
  rcases eq_or_ne β α with rfl | hβα
  · obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨e, he⟩ : rootSpace H (β.1 : H → K))
      fun h ↦ t.e_ne_zero (congrArg Subtype.val h)).1
      (finrank_rootSpace_eq_one β.1 (Finset.mem_filter.1 β.2).2) ⟨x, hx⟩
    obtain rfl : c • e = x := congrArg Subtype.val hc
    rw [map_smul, smul_assoc, ι_e_smul_pow_succ_ι_f_smul t ((hh _).trans (by rw [hμ])) n,
      hn β hβ e he, smul_zero, zero_add, sub_self, mul_zero, zero_smul, smul_zero]
  · exact hkill (n + 1) β hβ hβα x hx

end Highest

section Verma

variable (b)

/-- A Lie homomorphism from the part of negative degree to the field that does not kill a given root
vector of a negative simple root. -/
theorem exists_lieHom_apply_ne_zero {f : L} (hf0 : f ≠ 0)
    (hf : f ∈ gradedPart (K := K) (principalElement b : L) {-1}) :
    ∃ φ : oppositeRadical (K := K) (principalElement b : L) →ₗ⁅K⁆ K, ∀ h, φ ⟨f, h⟩ ≠ 0 := by
  let W := gradedPart (K := K) (principalElement b : L) {-1}ᶜ
  have hfW : f ∉ W := fun h ↦ hf0
    (Submodule.disjoint_def.1 (isCompl_gradedPart (gradedPart_univ b) {-1}).disjoint f hf h)
  obtain ⟨ζ, hζ, hW⟩ := Submodule.exists_le_ker_of_notMem hfW
  let N := oppositeRadical (K := K) (principalElement b : L)
  refine ⟨{ toLinearMap := ζ ∘ₗ N.toSubmodule.subtype, map_lie' := fun {x y} ↦ ?_ }, fun _ ↦ hζ⟩
  have h : ⁅(x : L), (y : L)⁆ ∈ W := lie_mem_gradedPart
    (fun m (hm : m < 0) n (hn : n < 0) ↦ ne_of_lt (show m + n < -1 by omega)) x.2 y.2
  exact (hW h).trans ((Ring.lie_def _ _).trans (by ring)).symm

/-- **Verma modules.**  For every linear form `μ` on the Cartan subalgebra there is a module with a
vector of highest weight `μ` that no power of a given root vector of the negative of a simple root
kills. -/
theorem exists_highest (μ : Dual K H) {f : L} (hf0 : f ≠ 0)
    (hf : f ∈ gradedPart (K := K) (principalElement b : L) {-1}) :
    ∃ (V : Type (max u v)) (_ : AddCommGroup V) (_ : Module K V)
      (_ : Module (UniversalEnvelopingAlgebra K L) V)
      (_ : IsScalarTower K (UniversalEnvelopingAlgebra K L) V) (g : V),
      (∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ι K x • g = 0) ∧
      (∀ h : H, ι K (h : L) • g = μ h • g) ∧ ∀ k : ℕ, (ι K f) ^ k • g ≠ 0 := by
  obtain ⟨π, hπ, hπ'⟩ := exists_cartanHom (gradedPart_univ b) (gradedPart_zero b)
  let τ := ((Algebra.ofId K (Module.End K K)).toLieHom.comp
    (lieCharacterEquivLinearDual.symm μ)).comp π
  obtain ⟨ρ, hρ, hρ'⟩ := exists_lieHom_induced _ _ (isCompl_oppositeRadical (gradedPart_univ b)) τ
  have hτ (z) : τ z 1 = μ (π z) := mul_one _
  let N := oppositeRadical (K := K) (principalElement b : L)
  let V := UniversalEnvelopingAlgebra K N ⊗[K] K
  let _ : Module (UniversalEnvelopingAlgebra K L) V := Module.compHom V (lift K ρ).toRingHom
  have hsmul (a : UniversalEnvelopingAlgebra K L) (t : V) : a • t = lift K ρ a t := rfl
  have hι (x : L) (t : V) : ι K x • t = ρ x t := by rw [hsmul, lift_ι_apply]
  have : IsScalarTower K (UniversalEnvelopingAlgebra K L) V :=
    ⟨fun c a t ↦ by rw [hsmul, hsmul, map_smul, LinearMap.smul_apply]⟩
  refine ⟨V, inferInstance, inferInstance, inferInstance, this, 1 ⊗ₜ 1, fun α hα x hx ↦ ?_,
    fun h ↦ ?_, fun k h ↦ ?_⟩
  · have hx1 := rootSpace_le_gradedPart b (S := {n | 0 < n}) α hα hx
    have hx2 : x ∈ parabolic (K := K) (principalElement b : L) :=
      gradedPart_mono (fun n hn ↦ le_of_lt (α := ℤ) hn) hx1
    rw [hι, hρ' ⟨x, hx2⟩, hτ, hπ' x hx1, map_zero, TensorProduct.tmul_zero]
  · have hh : (h : L) ∈ parabolic (K := K) (principalElement b : L) :=
      cartan_le_gradedPart b (S := {n | 0 ≤ n}) (le_refl (0 : ℤ)) h.2
    rw [hι, hρ' ⟨h, hh⟩, hτ, hπ, ← TensorProduct.tmul_smul, smul_eq_mul, mul_one]
  · obtain ⟨φ, hφ⟩ := exists_lieHom_apply_ne_zero b hf0 hf
    have hfN : f ∈ N := gradedPart_mono (fun n (hn : n = -1) ↦ show n < 0 by omega) hf
    have h1 (k : ℕ) : (ι K f) ^ k • (1 ⊗ₜ 1 : V) = ((ι K (⟨f, hfN⟩ : N)) ^ k) ⊗ₜ 1 := by
      induction k with
      | zero => rw [pow_zero, pow_zero, one_smul]
      | succ k ih => rw [pow_succ', pow_succ', mul_smul, ih, hι, hρ ⟨f, hfN⟩]
    rw [h1] at h
    have h2 := congrArg (fun t ↦ TensorProduct.lid K K ((lift K φ).toLinearMap.rTensor K t)) h
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_zero, map_zero,
      AlgHom.toLinearMap_apply, map_pow, lift_ι_apply, smul_eq_mul, mul_one] at h2
    exact pow_ne_zero k (hφ hfN) h2

variable {b}

/-- The value of the Harish-Chandra homomorphism on a central element is the same at a linear form
`m` with `m (α∨) = -n` for a simple root `α` and at `m + (n + 1) α`. -/
theorem lift_harishChandraHom_eq {α : H.root} (hα : α ∈ b.support) {m : Dual K H} {n : ℕ}
    (hm : m (coroot α.1) = -n) (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) :
    lift K (lieCharacterEquivLinearDual.symm (m + (n + 1) • (rootSystem H).root α))
        (harishChandraHom H b z) =
      lift K (lieCharacterEquivLinearDual.symm m) (harishChandraHom H b z) := by
  obtain ⟨e, f, t, he, hf⟩ := exists_sl2_of_root α
  have hht : b.height ((rootSystem H).reflectionPerm α α) = -1 :=
    Eq.trans (b.height_reflectionPerm_self α)
      (congrArg Neg.neg (RootPairing.Base.height_one_of_mem_support hα))
  have hf1 : f ∈ gradedPart (K := K) (principalElement b : L) {-1} :=
    rootSpace_le_gradedPart b ((rootSystem H).reflectionPerm α α) hht hf
  obtain ⟨V, _, _, _, _, g, hn, hh, hg⟩ := exists_highest b (-m) t.f_ne_zero hf1
  have h1 := antipode_smul_highest hn hh z
  have hw := mem_weightSpace_iff.1
    (pow_ι_smul_mem_weightSpace hf (mem_weightSpace_iff.2 hh) (n + 1))
  have h2 := antipode_smul_highest (b := b) (fun β hβ x hx ↦ smul_pow_smul_highest hn hh hα t he hf
    (by rw [LinearMap.neg_apply, hm, neg_neg]) β hβ hx) hw z
  rw [← mul_smul, (commute_antipode z _).eq, mul_smul, h1, smul_comm, neg_neg] at h2
  rw [smul_left_injective K (hg (n + 1)) h2, RootPairing.root_reflectionPerm,
    RootPairing.reflection_apply_self, smul_neg, neg_add, neg_neg, neg_neg]

end Verma

section Weyl

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [H.IsCartanSubalgebra]
  [IsTriangularizable K H L] in
/-- An element of the enveloping algebra of a commutative Lie algebra is a polynomial along a line
in the dual. -/
theorem exists_polynomial [IsLieAbelian H] (u : UniversalEnvelopingAlgebra K H) (l a : Dual K H) :
    ∃ p : Polynomial K, ∀ t : K,
      lift K (lieCharacterEquivLinearDual.symm (l + t • a)) u = p.eval t := by
  let φ : H →ₗ⁅K⁆ Polynomial K :=
    { toFun := fun h ↦ Polynomial.C (l h) + Polynomial.C (a h) * Polynomial.X
      map_add' := fun x y ↦ by simp only [map_add]; ring
      map_smul' := fun c x ↦ by
        simp only [map_smul, smul_eq_mul, map_mul, RingHom.id_apply, Polynomial.smul_eq_C_mul]; ring
      map_lie' := fun {x y} ↦ by
        simp only [trivial_lie_zero, map_zero, zero_mul, add_zero, Ring.lie_def]; ring }
  refine ⟨lift K φ u, fun t ↦ ?_⟩
  have h : lift K (lieCharacterEquivLinearDual.symm (l + t • a)) =
      (Polynomial.aeval t).comp (lift K φ) := hopfAlgebra.algHom_ext K H fun x ↦ by
    rw [AlgHom.comp_apply, lift_ι_apply, lift_ι_apply]
    change l x + t * a x =
      Polynomial.aeval t (Polynomial.C (l x) + Polynomial.C (a x) * Polynomial.X)
    rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X, mul_comm t]
    rfl
  rw [h, AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval]

open scoped Classical in
/-- Half the sum of the positive roots has the value `1` at the coroot of a simple root. -/
theorem rho_coroot {α : H.root} (hα : α ∈ b.support) : b.rho (coroot α.1) = 1 := by
  have hα' : b.IsPos α := b.isPos_of_mem_support hα
  have h : ∑ β with b.IsPos β, (rootSystem H).root β (coroot α.1) = 2 := by
    have hneg (β) : (rootSystem H).root ((rootSystem H).reflectionPerm α β) (coroot α.1) =
        -(rootSystem H).root β (coroot α.1) :=
      ((rootSystem H).pairing_reflectionPerm α β α).symm.trans
        ((rootSystem H).pairing_reflectionPerm_self_right β α)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hα'⟩),
      Finset.sum_involution (fun β _ ↦ (rootSystem H).reflectionPerm α β)
        (fun β _ ↦ by rw [hneg, add_neg_cancel]) (fun β _ hβ e ↦ hβ ?_) (fun β hβ ↦ ?_)
        fun β _ ↦ (rootSystem H).reflectionPerm_self α β, add_zero]
    · exact (rootSystem H).pairing_same α
    · have h := hneg β
      rw [e] at h
      exact self_eq_neg.1 h
    · obtain ⟨hβα, hβ⟩ := Finset.mem_erase.1 hβ
      have hβ' : b.IsPos β := (Finset.mem_filter.1 hβ).2
      refine Finset.mem_erase.2 ⟨fun e ↦ ?_, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        hβ'.reflectionPerm hα hβα⟩⟩
      have h : β = (rootSystem H).reflectionPerm α α :=
        ((rootSystem H).reflectionPerm_self α β).symm.trans (congrArg _ e)
      have h1 : b.IsPos ((rootSystem H).reflectionPerm α α) := h ▸ hβ'
      exact (RootPairing.Base.IsPos.neg_iff_not b α).1 h1 hα'
  have h1 : b.rho = (2 : K)⁻¹ • ∑ α with b.IsPos α, (rootSystem H).root α := rfl
  rw [h1, LinearMap.smul_apply, LinearMap.sum_apply, h, smul_eq_mul, inv_mul_cancel₀ two_ne_zero]

/-- **The infinitesimal characters are invariant under a simple reflection.** -/
theorem infinitesimalCharacter_reflection_of_mem_support {α : H.root} (hα : α ∈ b.support)
    (l : Dual K H) (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) :
    infinitesimalCharacter H b ((rootSystem H).reflection α l) z =
      infinitesimalCharacter H b l z := by
  set u := harishChandraHom H b z
  obtain ⟨p, hp⟩ := exists_polynomial u (l + b.rho) ((rootSystem H).root α)
  obtain ⟨q, hq⟩ := exists_polynomial u ((rootSystem H).reflection α l + b.rho)
    (-(rootSystem H).root α)
  have h (n : ℕ) :
      q.eval (-(n + 1 + l (coroot α.1)) / 2) = p.eval (-(n + 1 + l (coroot α.1)) / 2) := by
    set t := -(n + 1 + l (coroot α.1)) / 2 with ht
    have h2 : (rootSystem H).root α (coroot α.1) = 2 := (rootSystem H).pairing_same α
    have h3 : (rootSystem H).reflection α l = l - l (coroot α.1) • (rootSystem H).root α := rfl
    have hm : (l + b.rho + t • (rootSystem H).root α) (coroot α.1) = -n := by
      rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, rho_coroot hα, h2, ht]
      simp
      ring
    have hl : l + b.rho + t • (rootSystem H).root α + (n + 1) • (rootSystem H).root α =
        (rootSystem H).reflection α l + b.rho + t • -(rootSystem H).root α := by
      have h4 : 2 * t = -(n + 1 + l (coroot α.1)) := mul_div_cancel₀ _ two_ne_zero
      rw [h3]
      linear_combination (norm := module) h4 • (rootSystem H).root α
    rw [← hp, ← hq, ← lift_harishChandraHom_eq hα hm z, hl]
  have hpq : q = p := by
    refine Polynomial.eq_of_infinite_eval_eq q p (Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ -((n : K) + 1 + l (coroot α.1)) / 2) (fun m n hmn ↦ ?_) h)
    have hmn' : -((m : K) + 1 + l (coroot α.1)) / 2 = -((n : K) + 1 + l (coroot α.1)) / 2 := hmn
    exact Nat.cast_injective (R := K) (by linear_combination -2 * hmn')
  have h0 := (hq 0).trans ((congrArg (Polynomial.eval 0) hpq).trans (hp 0).symm)
  rwa [zero_smul, zero_smul, add_zero, add_zero] at h0

/-- **The infinitesimal characters are invariant under the Weyl group.** -/
theorem infinitesimalCharacter_smul (w : (rootSystem H).weylGroup) (l : Dual K H)
    (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) :
    infinitesimalCharacter H b (w • l) z = infinitesimalCharacter H b l z := by
  have h (α : H.root) : ∀ l : Dual K H,
      infinitesimalCharacter H b ((rootSystem H).reflection α l) z =
        infinitesimalCharacter H b l z := by
    refine b.induction_reflect α (fun α hα l ↦ ?_)
      (fun α hα l ↦ infinitesimalCharacter_reflection_of_mem_support hα l z) fun α β hα hβ l ↦ ?_
    · rw [RootPairing.reflection_reflectionPerm]
      exact (hα _).trans ((hα _).trans (hα l))
    · rw [RootPairing.reflection_reflectionPerm]
      exact (infinitesimalCharacter_reflection_of_mem_support hβ _ z).trans
        ((hα _).trans (infinitesimalCharacter_reflection_of_mem_support hβ l z))
  obtain ⟨w, hw⟩ := w
  induction hw using RootPairing.weylGroup.induction generalizing l with
  | mem α => exact h α l
  | one => exact congrArg (infinitesimalCharacter H b · z) (one_smul _ l)
  | mul x y hx hy hx' hy' =>
    exact (congrArg (infinitesimalCharacter H b · z) (mul_smul x y l)).trans ((hx' _).trans (hy' l))

end Weyl

end ComplementaryLemmas.HarishChandra
