/-
The Hamiltonian cocycle of a trace function on the representations of a surface group in `SL₂(ℂ)`.
-/
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.Duality
import Canon.Lemmas.Goldman.Product.TraceBracket

/-!
# The Hamiltonian cocycle of a trace function

Let `φ` be a representation of the fundamental group of a closed oriented surface in `SL₂(ℂ)`.  The
crossing cocycle of an element `γ`, made trace-free, is dual to the derivative of the trace of the
value at `γ`, and its own pairing with the values of `φ` is Goldman's sum over the crossings.

## Main results

* `ComparisonTheorems.GoldmanBracket.exists_traceHamiltonian`: the cocycle.
-/

open Goldman Matrix groupCohomology
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.GoldmanBracket

/-- The value at a pair of classes of curves in general position of a function of free classes,
extended linearly to Goldman's bracket, is a sum over the crossings. -/
theorem linearCombination_classPairing_eq_finsum {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H} {S : Type} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold J ∞ S] [T2Space S] {x : S} (o : Manifold.Orientation J S)
    {α β : C^∞⟮𝓡 1, Circle; J, S⟯} (h : MeetsInGeneralPosition α β)
    {γα γβ : (FundamentalGroup S x)ᵐᵒᵖ}
    (hα : FundamentalGroup.RepresentsLoop γα.unop ⟨α, α.contMDiff.continuous⟩)
    (hβ : FundamentalGroup.RepresentsLoop γβ.unop ⟨β, β.contMDiff.continuous⟩)
    {e : {st : Circle × Circle // α st.1 = β st.2} → (FundamentalGroup S x)ᵐᵒᵖ}
    (he : ∀ st, FundamentalGroup.RepresentsLoop (e st).unop (productLoop α β st.1.1 st.1.2 st.2))
    (f : FreeLoopClass S → ℂ) :
    Finsupp.linearCombination ℤ f (classPairing o
        (Finsupp.single (freeClassOf (loopClassOf γα)) 1)
        (Finsupp.single (freeClassOf (loopClassOf γβ)) 1)) =
      ∑ᶠ st, (intersectionSign o α β st.1.1 st.1.2 : ℂ) * f (freeClassOf (loopClassOf (e st))) := by
  have : Finite {st : Circle × Circle // α st.1 = β st.2} := h.2.2.1.to_subtype
  rw [freeClassOf_of_representsLoop hα, freeClassOf_of_representsLoop hβ,
    show FreeLoopClass.mk (⟨α, α.contMDiff.continuous⟩ : C(Circle, S)) = curveClass α from rfl,
    show FreeLoopClass.mk (⟨β, β.contMDiff.continuous⟩ : C(Circle, S)) = curveClass β from rfl,
    ← loopBracket_eq_classPairing o h.2.1 fun s t e => (h.2.2.2 s t e).1, loopBracket,
    map_finsum _ (Set.toFinite _)]
  refine finsum_congr fun st => ?_
  rw [Finsupp.linearCombination_single, zsmul_eq_mul, freeClassOf_of_representsLoop (he st)]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {x : S} {g : ℕ}

/-- On a closed surface of positive genus an additive function of the group whose cup product with
every additive function vanishes on the fundamental class is zero. -/
theorem eq_zero_of_forall_linearCombination_mul (o : Manifold.Orientation (𝓡 2) S)
    (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g) {t : (FundamentalGroup S x)ᵐᵒᵖ → ℂ}
    (ht : ∀ a b, t (a * b) = t a + t b)
    {c : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ}
    (hc : IsFundamentalGroupCycle o x c)
    (h : ∀ v : (FundamentalGroup S x)ᵐᵒᵖ → ℂ, (∀ a b, v (a * b) = v a + v b) →
      Finsupp.linearCombination ℤ (fun ab => t ab.1 * v ab.2) c = 0)
    (γ : (FundamentalGroup S x)ᵐᵒᵖ) : t γ = 0 := by
  let ρ : Representation ℂ (FundamentalGroup S x)ᵐᵒᵖ ℂ := 1
  obtain ⟨-, Ω, -, hn, hΩ⟩ := exists_cupForm o ρ (B := LinearMap.mul ℂ ℂ) hS hg
    (fun _ _ _ => rfl) (fun X Y => mul_comm X Y)
    ⟨fun a ha => by simpa using ha 1, fun a ha => by simpa using ha 1⟩
  let u : cocycles₁ (Rep.of ρ) := ⟨t, (mem_cocycles₁_iff (A := Rep.of ρ) _).2 fun a b =>
    (ht a b).trans (add_comm _ _)⟩
  have h0 : H1π (Rep.of ρ) u = 0 := hn.1 _ fun y => by
    obtain ⟨v, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
      (inferInstance : CategoryTheory.Epi (H1π (Rep.of ρ))) y
    rw [hΩ c hc]
    exact h v fun a b => cocycle_mul v a b
  obtain ⟨X, hX⟩ := (H1π_eq_zero_iff_exists u).1 h0
  exact (hX γ).trans (sub_self X)

/-- **The Hamiltonian cocycle of a trace function.**  For a representation `φ` in `SL₂(ℂ)` and the
form `c₀ tr (X Y)` there is a trace-free cocycle whose cup product with a trace-free cocycle `v` on
the fundamental class is `tr (v γ * φ γ)`, the derivative of the trace at `γ`.  Its own value in the
derivative of the trace of a second curve is Goldman's sum over the crossings. -/
theorem exists_traceHamiltonian [T2Space S] [PathConnectedSpace S] [CompactSpace S]
    (o : Manifold.Orientation (𝓡 2) S) (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g)
    (φ : (FundamentalGroup S x)ᵐᵒᵖ →* SpecialLinearGroup (Fin 2) ℂ) {c₀ : ℂ} (h₀ : c₀ ≠ 0)
    (γ : (FundamentalGroup S x)ᵐᵒᵖ) :
    ∃ w : (FundamentalGroup S x)ᵐᵒᵖ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ a, (w a).trace = 0) ∧
      (∀ a b, w (a * b) = w a + (φ a).1 * w b * (φ a)⁻¹.1) ∧
      (∀ c, IsFundamentalGroupCycle o x c →
        ∀ v : (FundamentalGroup S x)ᵐᵒᵖ → Matrix (Fin 2) (Fin 2) ℂ, (∀ a, (v a).trace = 0) →
          (∀ a b, v (a * b) = v a + (φ a).1 * v b * (φ a)⁻¹.1) →
            Finsupp.linearCombination ℤ
                (fun ab => c₀ * (w ab.1 * ((φ ab.1).1 * v ab.2 * (φ ab.1)⁻¹.1)).trace) c =
              (v γ * (φ γ).1).trace) ∧
      ∀ α β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯, MeetsInGeneralPosition α β →
        ∀ γα : (FundamentalGroup S x)ᵐᵒᵖ,
          FundamentalGroup.RepresentsLoop γα.unop ⟨α, α.contMDiff.continuous⟩ →
          FundamentalGroup.RepresentsLoop γ.unop ⟨β, β.contMDiff.continuous⟩ →
          ∀ e : {st : Circle × Circle // α st.1 = β st.2} → (FundamentalGroup S x)ᵐᵒᵖ,
            (∀ st, FundamentalGroup.RepresentsLoop (e st).unop
              (productLoop α β st.1.1 st.1.2 st.2)) →
            (w γα * (φ γα).1).trace = c₀⁻¹ * ∑ᶠ st, (intersectionSign o α β st.1.1 st.1.2 : ℂ) *
              ((φ (e st)).1.trace - 1 / 2 * ((φ γα).1.trace * (φ γ).1.trace)) := by
  let τ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ := traceLinearMap (Fin 2) ℂ ℂ
  have hτ : ∀ a b, τ (a * b) = τ (b * a) := fun a b => trace_mul_comm a b
  obtain ⟨f, hf⟩ := exists_classTrace hτ (SpecialLinearGroup.toGL.comp φ)
  obtain ⟨w, hw, hdual, hval⟩ := exists_traceCocycle o hτ (SpecialLinearGroup.toGL.comp φ) hf γ
  -- the crossing cocycle with trivial coefficients counts crossings with sign
  obtain ⟨w₁, hw₁, hdual₁, hval₁⟩ := exists_traceCocycle o (k := ℂ) (R := ℂ) (τ := LinearMap.id)
    (fun a b => mul_comm a b) (1 : (FundamentalGroup S x)ᵐᵒᵖ →* ℂˣ) (f := fun _ => 1)
    (fun _ => rfl) γ
  replace hf : ∀ δ, f (freeClassOf (loopClassOf δ)) = (φ δ).1.trace := hf
  replace hw : ∀ a b, w (a * b) = w a + (φ a).1 * w b * (φ a)⁻¹.1 := hw
  replace hdual : ∀ c, IsFundamentalGroupCycle o x c →
      ∀ v : (FundamentalGroup S x)ᵐᵒᵖ → Matrix (Fin 2) (Fin 2) ℂ,
        (∀ a b, v (a * b) = v a + (φ a).1 * v b * (φ a)⁻¹.1) →
          Finsupp.linearCombination ℤ
            (fun ab => (w ab.1 * ((φ ab.1).1 * v ab.2 * (φ ab.1)⁻¹.1)).trace) c =
              (v γ * (φ γ).1).trace := hdual
  simp only [MonoidHom.one_apply, Units.val_one, inv_one, one_mul, mul_one,
    LinearMap.id_apply] at hw₁ hdual₁ hval₁
  obtain ⟨c, hc⟩ := exists_isFundamentalGroupCycle o (x := x) hS
  have hinv : ∀ a, (φ a)⁻¹.1 * (φ a).1 = 1 := fun a =>
    congrArg Subtype.val (inv_mul_cancel (φ a))
  have hinv' : ∀ a, (φ a).1 * (φ a)⁻¹.1 = 1 := fun a =>
    congrArg Subtype.val (mul_inv_cancel (φ a))
  have hconj : ∀ a X, ((φ a).1 * X * (φ a)⁻¹.1).trace = X.trace := fun a X => by
    rw [trace_mul_comm, ← mul_assoc, hinv, one_mul]
  have htr : ∀ a, (w a).trace = (φ γ).1.trace * w₁ a := fun a => sub_eq_zero.1 <|
    eq_zero_of_forall_linearCombination_mul o hS hg
      (t := fun a => (w a).trace - (φ γ).1.trace * w₁ a)
      (fun a b => by rw [hw, trace_add, hconj, hw₁]; ring) hc (fun v hv => by
        have h1 := hdual c hc (fun a => v a • 1) fun a b => by
          rw [hv, add_smul, mul_smul_comm, mul_one, smul_mul_assoc, hinv']
        simp only [mul_smul_comm, mul_one, smul_mul_assoc, hinv', one_mul, trace_smul,
          smul_eq_mul] at h1
        have h2 := hdual₁ c hc v hv
        simp only [Finsupp.linearCombination_apply, Finsupp.sum] at h1 h2 ⊢
        rw [mul_comm, ← h2, Finset.mul_sum] at h1
        rw [← sub_eq_zero.2 h1, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ab _ => ?_
        simp only [zsmul_eq_mul]
        ring) a
  refine ⟨fun a => c₀⁻¹ • (w a - (1 / 2 * (w a).trace) • 1), fun a => ?_, fun a b => ?_,
    fun c hc v hv0 hv => ?_, fun α β hαβ γα hα hβ e he => ?_⟩
  · rw [trace_smul, trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
    push_cast
    ring
  · beta_reduce
    rw [hw, trace_add, hconj, mul_smul_comm, smul_mul_assoc, ← smul_add, mul_sub, sub_mul,
      mul_smul_comm, mul_one, smul_mul_assoc, hinv', mul_add, add_smul]
    congr 1
    abel
  · rw [← hdual c hc v hv]
    refine congrArg (fun f => Finsupp.linearCombination ℤ f c) (funext fun ab => ?_)
    rw [smul_mul_assoc, trace_smul, sub_mul, trace_sub, smul_mul_assoc, one_mul, trace_smul, hconj,
      hv0, smul_zero, sub_zero, smul_eq_mul, mul_inv_cancel_left₀ h₀]
  · have h1 := (hval γα).symm.trans
      (linearCombination_classPairing_eq_finsum o hαβ hα hβ he f)
    have h2 := (hval₁ γα).symm.trans
      (linearCombination_classPairing_eq_finsum o hαβ hα hβ he fun _ => 1)
    replace h1 : (w γα * (φ γα).1).trace = _ := h1
    have : Finite {st : Circle × Circle // α st.1 = β st.2} := hαβ.2.2.1.to_subtype
    have := Fintype.ofFinite {st : Circle × Circle // α st.1 = β st.2}
    rw [smul_mul_assoc, trace_smul, sub_mul, trace_sub, smul_mul_assoc, one_mul, trace_smul, htr,
      h1, h2, smul_eq_mul, smul_eq_mul, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      finsum_eq_sum_of_fintype]
    congr 1
    simp only [hf, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun st _ => by ring

end ComparisonTheorems.GoldmanBracket

end
