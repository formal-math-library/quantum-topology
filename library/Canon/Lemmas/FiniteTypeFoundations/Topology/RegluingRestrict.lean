/-
Regluing solid tori in the complement of a set off them.
-/
import Canon.FiniteTypeFoundations.FiniteType.Surgery
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.Puncture

/-!
# Regluing off a set

When solid tori are reglued and a set misses them, the complement of the set is reglued along
them into the complement of its image.

## Main results

* `FiniteTypeFoundations.IsTopologicalRegluing.exists_restrict`: the regluing of the complement.
-/

open Set Metric Topology Clasper

noncomputable section

namespace FiniteTypeFoundations

variable {ι W W' : Type} [TopologicalSpace W] [TopologicalSpace W'] {κ : ι → ℝ × ℂ → W}
  {ψ : W → W'} {σ : ι → ℝ × ℂ → W'}

/-- Maps of solid tori into a set, read in it. -/
theorem IsOpenSolidTori.exists_codRestrict (hκ : IsOpenSolidTori κ) {S : Set W}
    (hS : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, κ x q ∈ S) [Nonempty S] :
    ∃ κ₀ : ι → ℝ × ℂ → S, IsOpenSolidTori κ₀ ∧
      ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, (κ₀ x q : W) = κ x q := by
  classical
  let κ₀ : ι → ℝ × ℂ → S := fun x q => Function.invFun Subtype.val (κ x q)
  have h₀ : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, (κ₀ x q : W) = κ x q := fun x q hq =>
    Function.invFun_eq (f := (Subtype.val : S → W)) ⟨⟨_, hS x q hq⟩, rfl⟩
  refine ⟨κ₀, ⟨fun x => ⟨?_, ?_⟩, fun x x' q hq q' hq' => ?_⟩, h₀⟩
  · exact continuousOn_iff_continuous_domRestrict.2 (IsEmbedding.subtypeVal.continuous_iff.2
      ((hκ.1 x).1.congr (fun q hq => h₀ x q hq)).domRestrict)
  · intro O hO
    have e : ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1).domRestrict (κ₀ x) '' O =
        Subtype.val ⁻¹' (((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1).domRestrict (κ x) '' O) := by
      ext y
      exact ⟨fun ⟨a, ha, e⟩ => ⟨a, ha, (h₀ x a a.2).symm.trans (congrArg Subtype.val e)⟩,
        fun ⟨a, ha, e⟩ => ⟨a, ha, Subtype.ext ((h₀ x a a.2).trans e)⟩⟩
    rw [e]
    exact ((hκ.1 x).2 O hO).preimage continuous_subtype_val
  · rw [Subtype.ext_iff, h₀ x q hq, h₀ x' q' hq']
    exact hκ.2 x x' q hq q' hq'

/-- **The complement of a set off the solid tori** is reglued along them into the complement of
the image of the set. -/
theorem IsTopologicalRegluing.exists_restrict (hκ : IsOpenSolidTori κ)
    (h : IsTopologicalRegluing κ ψ σ) {L : Set W}
    (hL : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, κ x q ∉ L)
    [Nonempty ↥Lᶜ] [Nonempty ↥(ψ '' L)ᶜ] :
    ∃ (κ₀ : ι → ℝ × ℂ → ↥Lᶜ) (ψ₀ : ↥Lᶜ → ↥(ψ '' L)ᶜ) (σ₀ : ι → ℝ × ℂ → ↥(ψ '' L)ᶜ),
      IsOpenSolidTori κ₀ ∧ IsTopologicalRegluing κ₀ ψ₀ σ₀ ∧
      (∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, (κ₀ x q : W) = κ x q) ∧
      GraphClasper.tubeCores κ₀ = Subtype.val ⁻¹' GraphClasper.tubeCores κ ∧
      ∀ p : ↥Lᶜ, (p : W) ∉ GraphClasper.tubeCores κ → (ψ₀ p : W') = ψ p := by
  classical
  obtain ⟨hψ, hσ, hσc, hcov, hglue⟩ := h
  set C := GraphClasper.tubeCores κ
  have hLC : ∀ p ∈ L, p ∉ C := fun p hp hm => by
    obtain ⟨x, t, rfl⟩ : ∃ x t, κ x (t, (0 : ℂ)) = p := by
      simpa [C, GraphClasper.tubeCores, -Prod.exists] using hm
    exact hL x _ ⟨trivial, mem_ball_self one_pos⟩ hp
  have hψi : InjOn ψ Cᶜ := injOn_iff_injective.2 hψ.injective
  have hσL : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, σ x q ∈ (ψ '' L)ᶜ := by
    rintro x ⟨s, w⟩ hq ⟨p, hp, e⟩
    rcases eq_or_ne w 0 with rfl | hw
    · exact hσc x s ⟨p, hLC p hp, e⟩
    · have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hq.2
      have hn : ‖(‖w‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)‖ = ‖w‖ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
      have e' := hglue x w.arg (-s) ‖w‖ ⟨norm_pos_iff.2 hw, hw1⟩
      rw [neg_neg, Complex.norm_mul_exp_arg_mul_I] at e'
      have hm := hκ.notMem_tubeCores x (q := (w.arg,
        (‖w‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)))
        (norm_pos_iff.1 (hn.symm ▸ norm_pos_iff.2 hw)) (hn.trans_lt hw1)
      exact hL x _ ⟨trivial, mem_ball_zero_iff.2 (hn.trans_lt hw1)⟩
        (hψi (hLC p hp) hm (e.trans e'.symm) ▸ hp)
  obtain ⟨κ₀, hκ₀, h₀⟩ := hκ.exists_codRestrict (S := Lᶜ) hL
  obtain ⟨σ₀, hσ₀, hs₀⟩ := IsOpenSolidTori.exists_codRestrict (κ := σ) hσ (S := (ψ '' L)ᶜ) hσL
  have hcores : GraphClasper.tubeCores κ₀ = Subtype.val ⁻¹' C := by
    ext p
    simp only [C, GraphClasper.tubeCores, mem_iUnion, mem_range, mem_preimage]
    refine exists_congr fun x => exists_congr fun t => ?_
    rw [Subtype.ext_iff, h₀ x _ ⟨trivial, mem_ball_self one_pos⟩]
  let ψ₀ : ↥Lᶜ → ↥(ψ '' L)ᶜ := fun p => Function.invFun Subtype.val (ψ p)
  have hp₀ : ∀ p : ↥Lᶜ, (p : W) ∉ C → (ψ₀ p : W') = ψ p := fun p hp =>
    Function.invFun_eq (f := (Subtype.val : ↥(ψ '' L)ᶜ → W'))
      ⟨⟨ψ p, fun ⟨p', hp', e⟩ => p.2 (hψi (hLC p' hp') hp e ▸ hp')⟩, rfl⟩
  refine ⟨κ₀, ψ₀, σ₀, hκ₀, ⟨?_, hσ₀, ?_, ?_, fun x t θ r hr => ?_⟩, h₀, hcores, hp₀⟩
  · rw [hcores]
    have hemb : IsEmbedding
        (((Subtype.val : ↥Lᶜ → W) ⁻¹' C)ᶜ.domRestrict fun p => ψ p) :=
      hψ.isEmbedding.comp ((IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict Cᶜ
        fun p : ↥((Subtype.val : ↥Lᶜ → W) ⁻¹' C)ᶜ => p.2)
    refine ⟨IsEmbedding.subtypeVal.of_comp_iff.1 ?_, ?_⟩
    · rwa [show Subtype.val ∘ ((Subtype.val : ↥Lᶜ → W) ⁻¹' C)ᶜ.domRestrict ψ₀ =
        ((Subtype.val : ↥Lᶜ → W) ⁻¹' C)ᶜ.domRestrict fun p => ψ p from
        funext fun p => hp₀ p p.2]
    · have e : range (((Subtype.val : ↥Lᶜ → W) ⁻¹' C)ᶜ.domRestrict ψ₀) =
          Subtype.val ⁻¹' (ψ '' Cᶜ) := by
        ext y
        constructor
        · rintro ⟨p, rfl⟩
          exact ⟨(p : ↥Lᶜ), p.2, (hp₀ p p.2).symm⟩
        · rintro ⟨p, hp, e⟩
          have hpL : p ∈ Lᶜ := fun hm => y.2 ⟨p, hm, e⟩
          exact ⟨⟨⟨p, hpL⟩, hp⟩, Subtype.ext ((hp₀ ⟨p, hpL⟩ hp).trans e)⟩
      rw [e, show ψ '' Cᶜ = range (Cᶜ.domRestrict ψ) from (range_domRestrict ψ _).symm]
      exact hψ.isOpen_range.preimage continuous_subtype_val
  · rintro x s ⟨p, hp, e⟩
    rw [hcores] at hp
    refine hσc x s ⟨p, hp, ?_⟩
    rw [← hp₀ p hp, e, hs₀ x _ ⟨trivial, mem_ball_self one_pos⟩]
  · refine eq_univ_of_forall fun y => ?_
    rw [hcores]
    rcases hcov.ge (mem_univ (y : W')) with ⟨p, hp, e⟩ | hy
    · have hpL : p ∈ Lᶜ := fun hm => y.2 ⟨p, hm, e⟩
      exact .inl ⟨⟨p, hpL⟩, hp, Subtype.ext ((hp₀ ⟨p, hpL⟩ hp).trans e)⟩
    · obtain ⟨x, q, hq, e⟩ := mem_iUnion.1 hy
      exact .inr (mem_iUnion.2 ⟨x, q, hq, Subtype.ext ((hs₀ x q hq).trans e)⟩)
  · have hn : ∀ φ : ℝ, ‖(r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ = r := fun φ => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr.1]
    have hd : ∀ a φ : ℝ, ((a, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) : ℝ × ℂ) ∈
        (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 := fun a φ =>
      ⟨trivial, mem_ball_zero_iff.2 ((hn φ).trans_lt hr.2)⟩
    have hm : κ x (t, (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ∉ C :=
      hκ.notMem_tubeCores x (q := (t, (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        (norm_pos_iff.1 ((hn θ).symm ▸ hr.1)) ((hn θ).trans_lt hr.2)
    have e := h₀ x _ (hd t θ)
    refine Subtype.ext ?_
    rw [hp₀ _ (by rw [e]; exact hm), e, hs₀ x _ (hd (-θ) t)]
    exact hglue x t θ r hr

end FiniteTypeFoundations

end
