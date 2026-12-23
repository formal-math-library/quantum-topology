import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Indecomposable
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Separation

/-!
# Positivity of the weights of the Lie algebra gives positivity of the grading

Let the torus act on a connected affine group of finite type over an algebraically closed field
of characteristic zero. If every weight of the action on the Lie algebra is positive for a
cocharacter, so is every weight on the functions vanishing at the unit: a homogeneous such
function of non-positive degree lies in every power of the augmentation ideal, so it is killed
by all distributions at the unit and vanishes.

## Main results

* `HopfAlgebra.eq_zero_of_forall_mem_pow_ker_counit`: the intersection theorem for the unit.
* `CharacterAction.isPositiveGrading_of_weights`: the criterion.
* `Generators.sum_degree_eq`: a sum over the coordinates as a sum over the weights.
-/

noncomputable section

open scoped TensorProduct

universe u

namespace HopfAlgebra

open WithConv

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]

/-- If two forms kill powers of the augmentation ideal, so does their convolution. -/
theorem convMul_eq_zero_of_mem_pow {F F' : WithConv (H →ₗ[k] k)} {a b : ℕ}
    (hF : ∀ f ∈ RingHom.ker (Bialgebra.counitAlgHom k H) ^ a, F.ofConv f = 0)
    (hF' : ∀ f ∈ RingHom.ker (Bialgebra.counitAlgHom k H) ^ b, F'.ofConv f = 0) {f : H}
    (hf : f ∈ RingHom.ker (Bialgebra.counitAlgHom k H) ^ (a + b)) :
    (F * F').ofConv f = 0 := by
  set m := RingHom.ker (Bialgebra.counitAlgHom k H)
  let L : Ideal (H ⊗[k] H) :=
    m.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
  let R : Ideal (H ⊗[k] H) :=
    m.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
  have hm : m.map (Bialgebra.comulAlgHom k H) ≤ L ⊔ R := by
    refine Ideal.map_le_iff_le_comap.mpr fun x hx => Ideal.mem_comap.mpr ?_
    have key : ∀ w : H ⊗[k] H, w - algebraMap k (H ⊗[k] H)
        (Bialgebra.counitAlgHom k H
          ((TensorProduct.lid k H) (LinearMap.rTensor H (Coalgebra.counit (R := k) (A := H)) w))) ∈
          L ⊔ R := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq =>
        have := add_mem hp hq
        rwa [sub_add_sub_comm, ← map_add, ← map_add, ← map_add, ← map_add] at this
      | tmul p q =>
        have h1 : (p - algebraMap k H (Coalgebra.counit p)) ⊗ₜ[k] q ∈ L := by
          have : (p - algebraMap k H (Coalgebra.counit p)) ⊗ₜ[k] q =
              (1 ⊗ₜ[k] q) * Algebra.TensorProduct.includeLeft (R := k) (S := k)
                (p - algebraMap k H (Coalgebra.counit p)) := by simp
          rw [this]
          exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (by simp [m]))
        have h2 : (1 : H) ⊗ₜ[k] (q - algebraMap k H (Coalgebra.counit q)) ∈ R :=
          Ideal.mem_map_of_mem _ (by simp [m])
        have := add_mem (Ideal.mem_sup_left (T := R) h1)
          (Ideal.mem_sup_right (S := L) (R.smul_of_tower_mem (Coalgebra.counit (R := k) p) h2))
        convert this using 1
        simp [Algebra.algebraMap_eq_smul_one, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
          TensorProduct.smul_tmul', smul_sub, Algebra.TensorProduct.one_def, mul_smul]
    have := key (Coalgebra.comul (R := k) x)
    rw [Coalgebra.rTensor_counit_comul] at this
    simpa [show Bialgebra.counitAlgHom k H x = 0 from hx] using this
  have h2 : Coalgebra.comul (R := k) f ∈ L ^ a ⊔ R ^ b := by
    have := Ideal.mem_map_of_mem (Bialgebra.comulAlgHom k H) hf
    rw [Ideal.map_pow] at this
    exact Ideal.sup_pow_add_le_pow_sup_pow (Ideal.pow_right_mono hm _ this)
  let P : H ⊗[k] H →ₗ[k] k := LinearMap.mul' k k ∘ₗ TensorProduct.map F.ofConv F'.ofConv
  have hP : (F * F').ofConv f = P (Coalgebra.comul f) := rfl
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h2
  rw [hP, ← huv, map_add]
  rw [← Ideal.map_pow] at hu hv
  have hL : ∀ w ∈ (m ^ a).map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H),
      ∀ z, P (z * w) = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨p, hp, rfl⟩ := hw
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add c d hc hd => rw [add_mul, map_add, hc, hd, add_zero]
      | tmul c d => simp [P, hF _ (Ideal.mul_mem_left _ c hp)]
    | zero => simp
    | add w w' _ _ hw hw' => intro z; rw [mul_add, map_add, hw, hw', add_zero]
    | smul r w _ hw => intro z; rw [smul_eq_mul, ← mul_assoc]; exact hw _
  have hR : ∀ w ∈ (m ^ b).map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H),
      ∀ z, P (z * w) = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨p, hp, rfl⟩ := hw
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add c d hc hd => rw [add_mul, map_add, hc, hd, add_zero]
      | tmul c d => simp [P, hF' _ (Ideal.mul_mem_left _ d hp)]
    | zero => simp
    | add w w' _ _ hw hw' => intro z; rw [mul_add, map_add, hw, hw', add_zero]
    | smul r w _ hw => intro z; rw [smul_eq_mul, ← mul_assoc]; exact hw _
  have h3 := hL u hu 1
  have h4 := hR v hv 1
  rw [one_mul] at h3 h4
  rw [h3, h4, add_zero]

/-- Every distribution at the unit kills some power of the augmentation ideal. -/
theorem exists_pow_distribution_eq_zero
    (u : UniversalEnvelopingAlgebra k (PointDerivation k H)) :
    ∃ n, ∀ f ∈ RingHom.ker (Bialgebra.counitAlgHom k H) ^ n,
      (distribution k H u).ofConv f = 0 := by
  induction u using UniversalEnvelopingAlgebra.hopfAlgebra.induction k (PointDerivation k H) with
  | hr r =>
    refine ⟨1, fun f hf => ?_⟩
    rw [pow_one] at hf
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, WithConv.ofConv_smul,
      LinearMap.smul_apply, ← map_one (distribution k H), distribution_one_apply]
    simp [show Coalgebra.counit (R := k) f = 0 from hf]
  | hι ξ =>
    refine ⟨2, fun f hf => ?_⟩
    rw [distribution_ι, ofConv_toConv]
    rw [pow_two] at hf
    induction hf using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      rw [PointDerivation.toForm_mul, show Coalgebra.counit (R := k) a = 0 from ha,
        show Coalgebra.counit (R := k) b = 0 from hb, zero_mul, mul_zero, add_zero]
    | add a _ b _ ha hb => rw [map_add, ha, hb, add_zero]
  | hmul x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, fun f hf => by rw [map_mul]; exact convMul_eq_zero_of_mem_pow ha hb hf⟩
  | hadd x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨max a b, fun f hf => ?_⟩
    rw [map_add, WithConv.ofConv_add, LinearMap.add_apply,
      ha f (Ideal.pow_le_pow_right (le_max_left a b) hf),
      hb f (Ideal.pow_le_pow_right (le_max_right a b) hf), add_zero]

/-- On a connected group a function in every power of the augmentation ideal is zero. -/
theorem eq_zero_of_forall_mem_pow_ker_counit [CharZero k] [IsAlgClosed k]
    [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {f : H}
    (hf : ∀ n, f ∈ RingHom.ker (Bialgebra.counitAlgHom k H) ^ n) : f = 0 :=
  eq_zero_of_forall_distribution_eq_zero fun u =>
    let ⟨n, hn⟩ := exists_pow_distribution_eq_zero (k := k) (H := H) u
    hn f (hf n)

end HopfAlgebra

namespace PositiveGradedBialgebra

open HopfAlgebra

namespace CharacterAction

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  [DecidableEq X] (T : CharacterAction k H X)

omit [DecidableEq X] in
/-- The counit kills the functions of non-zero degree. -/
theorem counit_eq_zero_of_mem
    (hsep : ∀ x y : X, (∀ s : Multiplicative X →* k,
      s (Multiplicative.ofAdd x) = s (Multiplicative.ofAdd y)) → x = y)
    {y : X} (hy : y ≠ 0) {h : H} (hh : h ∈ T.grading y) :
    Coalgebra.counit (R := k) h = 0 := by
  by_contra h0
  refine hy (hsep y 0 fun s => ?_)
  have h1 : T.act s (1 : Points k H k) = 1 := by
    have := T.act_mul s (1 : Points k H k) 1
    rw [one_mul] at this
    exact mul_eq_left.mp this.symm
  have h2 := T.pointHom_act_apply s (1 : Points k H k) h
  rw [h1, T.mem_grading.mp hh, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp),
    pointHom_one, Algebra.algebraMap_self_apply] at h2
  have h3 : Coalgebra.counit (R := k) h * 1 =
      Coalgebra.counit (R := k) h * s (Multiplicative.ofAdd y) := by rw [mul_one]; exact h2
  rw [ofAdd_zero, map_one]
  exact (mul_left_cancel₀ h0 h3).symm

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- If all weights of the Lie algebra are positive for `deg`, so are those of the functions. -/
theorem isPositiveGrading_of_weights {deg : X →+ ℤ}
    (hsep : ∀ x y : X, (∀ s : Multiplicative X →* k,
      s (Multiplicative.ofAdd x) = s (Multiplicative.ofAdd y)) → x = y)
    (hw : ∀ x, deg x ≤ 0 → degreeDerivations T.grading x = ⊥) :
    IsPositiveGrading deg T.grading := by
  classical
  set m := RingHom.ker (Bialgebra.counitAlgHom k H) with hm
  have hproj : ∀ (z : X) (a : H), a ∈ m → GradedAlgebra.proj T.grading z a ∈ m := by
    intro z a ha
    have key : ∀ b : H, Coalgebra.counit (R := k) (GradedAlgebra.proj T.grading z b) =
        if z = 0 then Coalgebra.counit b else 0 := by
      intro b
      induction b using DirectSum.Decomposition.inductionOn T.grading with
      | zero => simp
      | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]; split_ifs <;> simp
      | @homogeneous w b =>
        rw [proj_of_mem b.2]
        by_cases hw0 : w = 0
        · subst hw0; by_cases hz : z = 0 <;> simp [hz, Ne.symm]
        · simp [T.counit_eq_zero_of_mem hsep hw0 b.2, apply_ite (Coalgebra.counit (R := k))]
    rw [hm, RingHom.mem_ker, Bialgebra.counitAlgHom_apply] at ha ⊢
    rw [key, ha, ite_self]
  -- homogeneous functions of non-positive degree in `m` lie in every power of `m`
  have step : ∀ (y : X), deg y ≤ 0 → ∀ h ∈ T.grading y, h ∈ m → h ∈ m ^ 2 := by
    intro y hy h hh hhm
    by_contra h2
    obtain ⟨φ, hφ, hφ2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
      (p := (m ^ 2).restrictScalars k) (x := h) (fun h' => h2 ((Submodule.restrictScalars_mem k _ _).mp h')) inferInstance
    rw [Submodule.eq_bot_iff] at hφ2
    replace hφ2 : ∀ a ∈ m ^ 2, φ a = 0 := fun a ha =>
      hφ2 _ (Submodule.mem_map_of_mem (show a ∈ (m ^ 2).restrictScalars k from ha))
    let ψ : H →ₗ[k] k := φ ∘ₗ GradedAlgebra.proj T.grading y ∘ₗ
      (LinearMap.id - (Algebra.linearMap k H) ∘ₗ Coalgebra.counit)
    have hpow : ∀ a ∈ m ^ 2, GradedAlgebra.proj T.grading y a ∈ m ^ 2 := by
      intro a ha
      rw [pow_two] at ha
      induction ha using Submodule.mul_induction_on' with
      | mem_mul_mem a ha b hb =>
        rw [GradedAlgebra.proj_apply, DirectSum.decompose_mul,
          DirectSum.coe_mul_apply_eq_dfinsuppSum]
        refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
        dsimp only
        split_ifs
        · rw [pow_two]
          exact Ideal.mul_mem_mul (hproj i a ha) (hproj j b hb)
        · exact zero_mem _
      | add a _ b _ ha hb => rw [map_add]; exact add_mem ha hb
    have hψ2 : ∀ a b : H, Coalgebra.counit (R := k) a = 0 → Coalgebra.counit (R := k) b = 0 →
        φ (GradedAlgebra.proj T.grading y (a * b)) = 0 := fun a b ha hb =>
      hφ2 _ (hpow _ (by rw [pow_two]; exact Ideal.mul_mem_mul ha hb))
    have hder : ∀ a b : H, ψ (a * b) =
        Coalgebra.counit a * ψ b + ψ a * Coalgebra.counit b := by
      intro a b
      have e : a * b - algebraMap k H (Coalgebra.counit (R := k) (a * b)) =
          (a - algebraMap k H (Coalgebra.counit a)) * (b - algebraMap k H (Coalgebra.counit b)) +
            Coalgebra.counit (R := k) a • (b - algebraMap k H (Coalgebra.counit b)) +
            Coalgebra.counit (R := k) b • (a - algebraMap k H (Coalgebra.counit a)) := by
        simp only [Bialgebra.counit_mul, map_mul, Algebra.smul_def]
        ring
      simp only [ψ, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
        Algebra.linearMap_apply, e, map_add, map_smul, smul_eq_mul]
      rw [hψ2 _ _ (by simp) (by simp)]
      ring
    have hmem : PointDerivation.mk ψ hder ∈ degreeDerivations T.grading y := by
      intro z hz a ha
      rw [PointDerivation.toForm_mk]
      simp only [ψ, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
        Algebra.linearMap_apply, map_sub, proj_of_mem ha, hz, if_false]
      by_cases hz0 : z = 0
      · subst hz0
        rw [proj_of_mem (SetLike.algebraMap_mem_graded T.grading _), if_neg hz]
        simp
      · rw [T.counit_eq_zero_of_mem hsep hz0 ha, map_zero, map_zero]
        simp
    rw [hw y hy, Submodule.mem_bot] at hmem
    apply hφ
    have := congrArg (fun ξ => PointDerivation.toForm k H ξ h) hmem
    simpa [ψ, proj_of_mem hh, show Coalgebra.counit (R := k) h = 0 from hhm] using this
  have step' : ∀ n, ∀ (y : X), deg y ≤ 0 → ∀ h ∈ T.grading y, h ∈ m → h ∈ m ^ (n + 1) := by
    intro n
    induction n with
    | zero => intro y _ h _ hhm; rwa [zero_add, pow_one]
    | succ n ih =>
      intro y hy h hh hhm
      have key : ∀ a ∈ m ^ 2, GradedAlgebra.proj T.grading y a ∈ m ^ (n + 2) := by
        intro a ha
        rw [pow_two] at ha
        induction ha using Submodule.mul_induction_on' with
        | mem_mul_mem a ha b hb =>
          rw [GradedAlgebra.proj_apply, DirectSum.decompose_mul,
            DirectSum.coe_mul_apply_eq_dfinsuppSum]
          refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
          dsimp only
          split_ifs with hij
          · rcases le_total (deg i) 0 with hi | hi
            · rw [pow_succ]
              exact Ideal.mul_mem_mul (ih i hi _ (SetLike.coe_mem _) (hproj i a ha))
                (hproj j b hb)
            · rw [pow_succ']
              refine Ideal.mul_mem_mul (hproj i a ha)
                (ih j ?_ _ (SetLike.coe_mem _) (hproj j b hb))
              rw [← hij, map_add] at hy
              omega
          · exact zero_mem _
        | add a _ b _ ha hb => rw [map_add]; exact add_mem ha hb
      have := key h (step y hy h hh hhm)
      rwa [proj_of_mem hh, if_pos rfl] at this
  have hzero : ∀ (y : X), deg y ≤ 0 → ∀ h ∈ T.grading y, h ∈ m → h = 0 := by
    intro y hy h hh hhm
    refine eq_zero_of_forall_mem_pow_ker_counit (k := k) fun n => ?_
    cases n with
    | zero => simp
    | succ n => exact step' n y hy h hh hhm
  refine ⟨fun x h hh => T.comul_mem x hh, fun h hh => ?_, fun x hx hdeg =>
    eq_bot_iff.mpr fun h hh => hzero x hdeg h hh (T.counit_eq_zero_of_mem hsep hx hh)⟩
  have := hzero 0 (by simp) (h - algebraMap k H (Coalgebra.counit (R := k) h))
    (sub_mem hh (SetLike.algebraMap_mem_graded T.grading _)) (by simp [hm])
  exact Submodule.mem_one.mpr ⟨_, (sub_eq_zero.mp this).symm⟩

end CharacterAction

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H] {X : Type*}
  [AddCommGroup X] [DecidableEq X] {deg : X →+ ℤ} {𝒜 : X → Submodule k H} [GradedAlgebra 𝒜]
  {I : Type*} [Fintype I] (G : Generators (k := k) 𝒜 I)

include G in
/-- If the derivations of each degree are a line on `S` and vanish elsewhere, the coordinates
have the degrees of `S`, each once. -/
theorem Generators.sum_degree_eq (hA : IsPositiveGrading deg 𝒜) (S : Finset X)
    (h1 : ∀ x ∈ S, Module.finrank k (degreeDerivations 𝒜 x) = 1)
    (h0 : ∀ x ∉ S, degreeDerivations 𝒜 x = ⊥) {M : Type*} [AddCommMonoid M] (f : X → M) :
    ∑ i, f (G.degree i) = ∑ x ∈ S, f x := by
  classical
  have hcard : ∀ x, (Finset.univ.filter fun i => G.degree i = x).card =
      Module.finrank k (degreeDerivations 𝒜 x) := by
    intro x
    rw [G.finrank_degreeDerivations hA, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hmem : ∀ i, G.degree i ∈ S := by
    intro i
    by_contra hi
    have := hcard (G.degree i)
    rw [h0 _ hi, finrank_bot, Finset.card_eq_zero] at this
    exact Finset.notMem_empty i (this ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)
  rw [← Finset.sum_fiberwise_of_maps_to (t := S) (fun i _ => hmem i)]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp ((hcard x).trans (h1 x hx))
  have hi' : i ∈ Finset.univ.filter fun i => G.degree i = x := hi ▸ Finset.mem_singleton_self i
  rw [hi, Finset.sum_singleton, (Finset.mem_filter.mp hi').2]

end PositiveGradedBialgebra
