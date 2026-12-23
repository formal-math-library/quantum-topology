/-
The root datum of a torus that is its own centraliser in a reductive group.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.DecompositionOfTriples
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.RootDatum.Reflection
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.RootDatum.RootSpaces
import Mathlib.LinearAlgebra.RootSystem.Reduced

/-!
# Root data of reductive groups

Let `G = Spec H` be connected reductive and `T` a closed torus whose Lie algebra is its own
centraliser.  The weights of `T` in `Lie G` other than zero, with their coroots, are a reduced
root datum on the characters, and there is a vector in each root line so that the bracket of
opposite vectors is the coroot.

## Main results

* `HopfAlgebra.IsReductive.exists_rootDecomposition`: the root datum and the vectors.
-/

noncomputable section

universe u

open Set

namespace HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

open LieModule

/-- Two characters in a line, with coroots, none of which is twice the other up to sign, are
equal or opposite. -/
theorem eq_or_eq_neg_of_not_linearIndependent {X : Type*} [AddCommGroup X] [Module.Free ℤ X]
    {α β : X} (p q : Module.Dual ℤ X) (hp : p α = 2) (hq : q β = 2) (h2α : β ≠ α + α)
    (h2α' : β ≠ -α + -α) (h2β : α ≠ β + β) (h2β' : α ≠ -β + -β)
    (hdep : ¬LinearIndependent ℤ ![α, β]) : α = β ∨ α = -β := by
  rw [LinearIndependent.pair_iff] at hdep
  push Not at hdep
  obtain ⟨a, b, hab, h0⟩ := hdep
  have hα : α ≠ 0 := fun h => by simp [h] at hp
  have hβ : β ≠ 0 := fun h => by simp [h] at hq
  have ha : a ≠ 0 := fun ha => by
    rw [ha, zero_smul, zero_add] at hab
    exact h0 ha ((smul_eq_zero.1 hab).resolve_right hβ)
  have hb' : b ≠ 0 := fun hb' => by
    rw [hb', zero_smul, add_zero] at hab
    exact ha ((smul_eq_zero.1 hab).resolve_right hα)
  have h1 : 2 * a + b * p β = 0 := by
    simpa [hp, hq, mul_comm] using congrArg p hab
  have h2 : a * q α + 2 * b = 0 := by
    simpa [hp, hq, mul_comm] using congrArg q hab
  have h4 : p β * q α = 4 := mul_left_cancel₀ (mul_ne_zero ha hb')
    (by linear_combination (a * q α) * h1 - 2 * a * h2)
  have hdvd : p β ∣ 4 := ⟨_, h4.symm⟩
  have hle := Int.le_of_dvd (by norm_num) hdvd
  have hge := Int.le_of_dvd (by norm_num) (neg_dvd.2 hdvd)
  have key : ∀ {x : X} (r : ℤ), a = r * b → r • α + β = x → x = 0 := fun r hr hx => by
    rw [hr, mul_comm, mul_smul, ← smul_add, hx] at hab
    exact (smul_eq_zero.1 hab).resolve_left hb'
  have key' : ∀ {x : X} (r : ℤ), b = r * a → α + r • β = x → x = 0 := fun r hr hx => by
    rw [hr, mul_comm r, mul_smul, ← smul_add, hx] at hab
    exact (smul_eq_zero.1 hab).resolve_left ha
  obtain h | h | h | h | h | h | h | h | h : p β = -4 ∨ p β = -3 ∨ p β = -2 ∨
      p β = -1 ∨ p β = 0 ∨ p β = 1 ∨ p β = 2 ∨ p β = 3 ∨
      p β = 4 := by omega
  · rw [h] at h1
    have h3 := key 2 (by omega) rfl
    refine absurd ?_ h2α'
    rw [eq_neg_of_add_eq_zero_right h3, two_smul, neg_add]
  · rw [h] at h4; omega
  · rw [h] at h1
    refine .inr (eq_neg_of_add_eq_zero_left ?_)
    simpa using key 1 (by omega) rfl
  · rw [h] at h1
    have h3 := key' 2 (by omega) rfl
    refine absurd ?_ h2β'
    rw [eq_neg_of_add_eq_zero_left h3, two_smul, neg_add]
  · rw [h, zero_mul] at h4; omega
  · rw [h] at h1
    have h3 := key' (-2) (by omega) rfl
    refine absurd ?_ h2β
    rw [eq_neg_of_add_eq_zero_left h3]
    module
  · rw [h] at h1
    refine .inl (eq_of_sub_eq_zero ?_)
    have h3 := key (-1) (by omega) rfl
    rw [neg_one_smul, neg_add_eq_zero] at h3
    rw [h3, sub_self]
  · rw [h] at h4; omega
  · rw [h] at h1
    have h3 := key (-2) (by omega) rfl
    refine absurd ?_ h2α
    rw [eq_neg_of_add_eq_zero_right h3]
    module

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- **A torus that is its own centraliser in the Lie algebra of a connected reductive group has
a reduced root datum and a root decomposition.** -/
theorem IsReductive.exists_rootDecomposition (hH : IsReductive k H)
    {φ : H →ₐc[k] AddMonoidAlgebra k X} (hφ : Function.Surjective φ)
    (hcent : ∀ ξ : PointDerivation k H, (∀ l : X →+ k, ⁅torusLie φ l, ξ⁆ = 0) →
      ξ ∈ LinearMap.range (torusLieHom φ)) :
    ∃ (ι : Type u) (_ : Finite ι) (R : RootDatum ι X (Module.Dual ℤ X)),
      (∀ x l, R.toLinearMap x l = l x) ∧ R.IsReduced ∧ Nonempty (RootDecomposition φ R) := by
  classical
  obtain ⟨M, hM⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := k) (H := H)
  have hB : ∀ ξ, (∀ η, traceForm k (PointDerivation k H) M ξ η = 0) → ξ = 0 :=
    fun ξ h => hH.eq_zero_of_forall_traceForm hφ hM hcent h
  let Φ : Set X := {α | α ≠ 0 ∧
    ∃ e : PointDerivation k H, e ≠ 0 ∧ ∀ l : X →+ k, ⁅torusLie φ l, e⁆ = l α • e}
  have hfin : Φ.Finite := (FDComod.finite_setOf_weightSpace_ne_bot φ (adjointComodule k H)).subset
    fun α ⟨_, e, he0, he⟩ => (Submodule.ne_bot_iff _).2
      ⟨e, mem_weightSpace_adjointComodule_iff.2 he, he0⟩
  have : Finite Φ := hfin.to_subtype
  -- a triple and an integral coroot for every root
  have hdata : ∀ α : Φ, ∃ (e f : PointDerivation k H) (c : X →+ k), e ≠ 0 ∧
      (∀ l : X →+ k, ⁅torusLie φ l, e⁆ = l α.1 • e) ∧
      (∀ l : X →+ k, ⁅torusLie φ l, f⁆ = l (-α.1) • f) ∧
      traceForm k (PointDerivation k H) M e f ≠ 0 ∧ c α.1 = 2 ∧ ⁅e, f⁆ = torusLie φ c := by
    rintro ⟨α, hα, e, he0, he⟩
    obtain ⟨f, c, h⟩ := exists_coroot hφ hM hB hcent hα he0 he
    exact ⟨e, f, c, he0, he, h⟩
  choose e f c he0 he hf hb hcα hef using hdata
  choose z hz using fun α x => exists_int_coroot_apply hφ (he α) (hf α) (hcα α) (hef α) x
  let δ : Φ → Module.Dual ℤ X := fun α => (AddMonoidHom.mk' (z α) fun x y =>
    Int.cast_injective (α := k) (by rw [Int.cast_add, ← hz, ← hz, ← hz, map_add])).toIntLinearMap
  have hδ : ∀ α x, ((δ α x : ℤ) : k) = c α x := fun α x => (hz α x).symm
  have hδα : ∀ α : Φ, δ α α.1 = 2 := fun α =>
    Int.cast_injective (α := k) (by rw [hδ, hcα]; norm_num)
  have huniq : ∀ (α : Φ) {e' f' : PointDerivation k H} {c' : X →+ k},
      (∀ l : X →+ k, ⁅torusLie φ l, f'⁆ = l (-α.1) • f') → c' α.1 = 2 →
        ⁅e', f'⁆ = torusLie φ c' → c α = c' := fun α _ _ _ hf' hc' hef' =>
    coroot_unique hφ hM (hf α) (hcα α) (hef α) hf' hc' hef'
  -- opposite roots
  have hf0 : ∀ α, f α ≠ 0 := fun α h => hb α (by rw [h, map_zero])
  let neg : Φ → Φ := fun α => ⟨-α.1, neg_ne_zero.2 α.2.1, f α, hf0 α, hf α⟩
  have hcneg : ∀ α, c (neg α) = -c α := fun α => huniq (neg α) (e' := f α) (f' := e α)
    (fun l => by simp only [neg, neg_neg]; exact he α l)
    (by simp only [neg, AddMonoidHom.neg_apply, map_neg, hcα, neg_neg])
    (by rw [← lie_skew, hef, ← torusLieHom_apply, ← torusLieHom_apply, map_neg])
  -- reflections
  have hrefl : ∀ α β : Φ, ∃ γ : Φ, γ.1 = β.1 - δ α β.1 • α.1 ∧
      δ γ = δ β - δ β α.1 • δ α := by
    intro α β
    obtain ⟨e', f', h0, he', hf', hef'⟩ := exists_reflected_triple (he α) (hf α) (hcα α) (hef α)
      (z := δ α β.1) (hδ α β.1).symm (he0 β) (he β) (hf β) (hef β)
    have hne : β.1 - δ α β.1 • α.1 ≠ 0 := fun h => β.2.1 (by
      have h2 := congrArg (δ α) h
      rw [map_sub, map_zsmul, hδα, map_zero, smul_eq_mul] at h2
      rw [show δ α β.1 = 0 by omega, zero_smul, sub_zero] at h
      exact h)
    let γ : Φ := ⟨_, hne, e', h0, he'⟩
    have hγ : c γ = c β - c β α.1 • c α := huniq γ hf' (by
      simp only [γ, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, map_sub, map_zsmul, hcα,
        smul_eq_mul, zsmul_eq_mul, hδ]
      ring) hef'
    refine ⟨γ, rfl, LinearMap.ext fun x => Int.cast_injective (α := k) ?_⟩
    simp [hδ, hγ]
  have hinj : Function.Injective δ := fun α β h => by
    have hcc : c α = c β := AddMonoidHom.ext fun x => by rw [← hδ, h, hδ]
    have hl : ∀ l : X →+ k,
        l α.1 * traceForm k (PointDerivation k H) M (e α) (f α) =
          l β.1 * traceForm k (PointDerivation k H) M (e β) (f β) := fun l => by
      rw [← traceForm_lie_torusLie (hf α), hef, hcc, ← hef, traceForm_lie_torusLie (hf β)]
    have hbb : traceForm k (PointDerivation k H) M (e α) (f α) =
        traceForm k (PointDerivation k H) M (e β) (f β) := by
      have h2 := hl (c α)
      rw [hcα, hcc, hcα] at h2
      exact mul_left_cancel₀ two_ne_zero h2
    by_contra hne
    obtain ⟨l, hl'⟩ := FDComod.exists_apply_ne (k := k) (Subtype.coe_injective.ne hne)
    exact hl' (mul_right_cancel₀ (hb β) (hbb ▸ hl l))
  let R : RootDatum Φ X (Module.Dual ℤ X) := RootPairing.mk' (Module.Dual.eval ℤ X)
    ⟨Subtype.val, Subtype.coe_injective⟩ ⟨δ, hinj⟩ hδα
    (fun α => by
      rintro _ ⟨β, rfl⟩
      obtain ⟨γ, hγ, -⟩ := hrefl α β
      exact ⟨γ, by simp [Module.preReflection_apply, hγ]⟩)
    (fun α => by
      rintro _ ⟨β, rfl⟩
      obtain ⟨γ, -, hγ⟩ := hrefl α β
      exact ⟨γ, by simp [Module.preReflection_apply, hγ]⟩)
  have hcorootMap : ∀ α, corootMap k R α = c α := fun α => AddMonoidHom.ext fun x => hδ α x
  refine ⟨Φ, inferInstance, R, fun x l => rfl, ?_, ?_⟩
  · refine ⟨fun α β hdep => ?_⟩
    change α.1 = β.1 ∨ α.1 = -β.1
    have hdouble : ∀ α β : Φ, β.1 ≠ α.1 + α.1 := fun α β h => he0 β
      (eq_zero_of_weight_add_self hφ hM hcent (he α) (hf α) (hb α) (hcα α) (hef α)
        fun l => h ▸ he β l)
    exact eq_or_eq_neg_of_not_linearIndependent (δ α) (δ β) (hδα α) (hδα β) (hdouble α β)
      (hdouble (neg α) β) (hdouble β α) (hdouble (neg β) α) hdep
  · refine RootDecomposition.nonempty_of_triples (R := R) hφ e f he0 hf0 he hf
      (fun α => by rw [hcorootMap]; exact hef α)
      (fun α w hw => mem_span_of_weight hφ hM hcent (he α) (hf α) (hb α) (hcα α) (hef α) hw)
      (Submodule.eq_top_iff'.2 fun ξ => ?_)
    obtain ⟨w, hw, rfl⟩ := exists_finsupp_torusWeight φ ξ
    refine Submodule.sum_mem _ fun χ _ => ?_
    by_cases hχ : χ = 0
    · exact Submodule.mem_sup_left (hcent _ fun l => by rw [hw, hχ, map_zero, zero_smul])
    by_cases hw0 : w χ = 0
    · rw [hw0]
      exact zero_mem _
    let α : Φ := ⟨χ, hχ, w χ, hw0, hw χ⟩
    exact Submodule.mem_sup_right (Submodule.span_mono (singleton_subset_iff.2 (mem_range_self α))
      (mem_span_of_weight hφ hM hcent (he α) (hf α) (hb α) (hcα α) (hef α) (hw χ)))

end HopfAlgebra
