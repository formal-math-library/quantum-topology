import Canon.CobordismSingularities.Structured.Proofs.Smoothing.BandedField
import Mathlib.Topology.UrysohnsLemma

/-!
# Banded fields blended over the parameters

The clauses of a banded field of projections are affine in the field and concern one parameter at
a time, so a banded field over the parameters in an open set extends, keeping it over a closed part
of that set, to all parameters: blend it with any banded field by a function of the parameters.

## Main results

* `StrataCoords.IsBanded.exists_bandedField_extend`
-/

open Set Filter HigherBord Canon.Bordism
open scoped ContDiff Topology

namespace CobordismSingularities.StrataSmoothing

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

namespace StrataCoords

variable {k : ℕ} {B : StrataCoords E k} {d : Fin (k + 1) → ℕ} {S : Fin (k + 1) → Set (E × V)}
  {D : Set V} {ε : V → ℝ} {P : Type} [TopologicalSpace P] [NormalSpace P] {p : V → P}
  {U F : Set P}

/-- **Extending banded fields.** A banded field over the parameters of an open set extends to a
banded field over all, of some width, equal to it over a closed subset. -/
theorem IsBanded.exists_bandedField_extend (hS : B.IsBanded d S D ε) (hp : Continuous p)
    (hU : IsOpen U) (hF : IsClosed F) (hFU : F ⊆ U) {w₀ : V → ℝ}
    (hw₀ : ContinuousOn w₀ (D ∩ p ⁻¹' U)) (hw₀0 : ∀ s ∈ D ∩ p ⁻¹' U, 0 < w₀ s)
    {C₀ : Fin (k + 1) → E × V → E →L[ℝ] E} {W₀ : Fin (k + 1) → Set (E × V)}
    (h₀ : B.IsBandedField ∅ (fun j ↦ S j ∩ Prod.snd ⁻¹' (D ∩ p ⁻¹' U)) (fun q ↦ w₀ q.2) C₀ W₀) :
    ∃ (w : V → ℝ) (C : Fin (k + 1) → E × V → E →L[ℝ] E) (W : Fin (k + 1) → Set (E × V)),
      ContinuousOn w D ∧ (∀ s ∈ D, 0 < w s) ∧ (∀ s ∈ D, w s ≤ ε s) ∧
      B.IsBandedField ∅ S (fun q ↦ w q.2) C W ∧
      ∀ j, ∀ q ∈ S j, p q.2 ∈ F → C j q = C₀ j q := by
  obtain ⟨O, hO, hFO, hOU⟩ := normal_exists_closure_subset hF hU hFU
  obtain ⟨O', hO', hOO', hO'U⟩ := normal_exists_closure_subset isClosed_closure hU hOU
  -- one on `F`, zero off `O`
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_continuous_zero_one_of_isClosed hO.isClosed_compl hF
    (disjoint_compl_left_iff_subset.2 hFO)
  -- one on the closure of `O`, zero off `O'`
  obtain ⟨ψ, hψ0, hψ1, hψI⟩ := exists_continuous_zero_one_of_isClosed hO'.isClosed_compl
    isClosed_closure (disjoint_compl_left_iff_subset.2 hOO')
  obtain ⟨c, W₁, C₁, hc, hc1, h₁⟩ := exists_bandedField hS.toIsBandedStrata hS.isWidthOn
    (Γ := ∅) fun _ h ↦ h.elim
  have hD := hS.isOpen_dom
  let D₀ : Set V := D ∩ p ⁻¹' U
  have hD₀ : IsOpen D₀ := hD.inter (hU.preimage hp)
  let w₁ : V → ℝ := fun s ↦ c * ε s
  have hw₁ : ContinuousOn w₁ D := continuousOn_const.mul hS.continuous_width
  let w : V → ℝ := fun s ↦ min (w₁ s) (ψ (p s) * w₀ s + (1 - ψ (p s)) * w₁ s)
  have hψp : Continuous fun s ↦ ψ (p s) := ψ.continuous.comp hp
  have hout : ∀ s, p s ∉ U → (fun x ↦ ψ (p x)) =ᶠ[𝓝 s] 0 := fun s hs ↦
    eventually_of_mem ((isClosed_closure.isOpen_compl.preimage hp).mem_nhds
      (show p s ∈ (closure O')ᶜ from fun h ↦ hs (hO'U h)))
      fun x hx ↦ hψ0 fun h ↦ hx (subset_closure h)
  have hw : ContinuousOn w D := fun s hs ↦ by
    refine ContinuousAt.continuousWithinAt ?_
    have h1 := hw₁.continuousAt (hD.mem_nhds hs)
    by_cases hsU : p s ∈ U
    · exact h1.min ((hψp.continuousAt.mul (hw₀.continuousAt (hD₀.mem_nhds ⟨hs, hsU⟩))).add
        ((continuousAt_const.sub hψp.continuousAt).mul h1))
    · refine ContinuousAt.congr_of_eventuallyEq h1 ((hout s hsU).mono fun x hx ↦ ?_)
      simp [w, show ψ (p x) = 0 from hx]
  have hw₁0 : ∀ s ∈ D, 0 < w₁ s := fun s hs ↦ mul_pos hc (hS.width_pos s hs)
  have hw0 : ∀ s ∈ D, 0 < w s := fun s hs ↦ by
    refine lt_min (hw₁0 s hs) ?_
    rcases eq_or_ne (ψ (p s)) 0 with h | h
    · simpa [h] using hw₁0 s hs
    · have hsU : p s ∈ U := hO'U (subset_closure (by_contra fun hn ↦ h (hψ0 hn)))
      exact add_pos_of_pos_of_nonneg (mul_pos ((hψI (p s)).1.lt_of_ne' h) (hw₀0 s ⟨hs, hsU⟩))
        (mul_nonneg (sub_nonneg.2 (hψI (p s)).2) (hw₁0 s hs).le)
  have hww₁ : ∀ s, w s ≤ w₁ s := fun s ↦ min_le_left _ _
  have hww₀ : ∀ s, χ (p s) ≠ 0 → w s ≤ w₀ s := fun s h ↦ by
    have hsO : p s ∈ closure O := subset_closure (by_contra fun hn ↦ h (hχ0 hn))
    refine (min_le_right _ _).trans_eq ?_
    simp [hψ1 hsO]
  have hD₀mem : ∀ s ∈ D, χ (p s) ≠ 0 → s ∈ D₀ := fun s hs h ↦
    ⟨hs, hOU (subset_closure (by_contra fun hn ↦ h (hχ0 hn)))⟩
  -- the blend
  let a : E × V → ℝ := fun q ↦ χ (p q.2)
  let C : Fin (k + 1) → E × V → E →L[ℝ] E := fun j q ↦ C₁ j q + a q • (C₀ j q - C₁ j q)
  let W : Fin (k + 1) → Set (E × V) := fun j ↦
    W₁ j ∩ (W₀ j ∪ (fun q ↦ p q.2) ⁻¹' (closure O)ᶜ)
  have hW₀ : ∀ j, ∀ q ∈ S j, a q ≠ 0 →
      q ∈ S j ∩ Prod.snd ⁻¹' (D ∩ p ⁻¹' U) := fun j q hq h ↦
    ⟨hq, hD₀mem q.2 (hS.dom j q hq) h⟩
  refine ⟨w, C, W, hw, hw0, fun s hs ↦ (hww₁ s).trans
    (mul_le_of_le_one_left (hS.width_pos s hs).le hc1), ⟨fun j ↦ ?_, fun j q hq v ↦ ?_,
    fun i j hij q hq v ↦ ?_, fun i j hij q hq hr v ↦ ?_, fun i j hij q hq hr b hb ↦ ?_,
    fun i j hij q hq hr v ↦ ?_⟩, fun j q hq hqF ↦ ?_⟩
  · have hp2 : Continuous fun q : E × V ↦ p q.2 := hp.comp continuous_snd
    have hN : IsOpen (W₁ j ∩ W₀ j) := (h₁.field j).isOpen.inter (h₀.field j).isOpen
    have hN' : IsOpen (W₁ j ∩ (fun q : E × V ↦ p q.2) ⁻¹' (closure O)ᶜ) :=
      (h₁.field j).isOpen.inter (isClosed_closure.isOpen_compl.preimage hp2)
    refine ⟨(h₁.field j).isOpen.inter ((h₀.field j).isOpen.union
      (isClosed_closure.isOpen_compl.preimage hp2)), fun q hq ↦ ⟨(h₁.field j).subset hq, ?_⟩,
      ⟨IsSmoothAlongFibres.of_local fun q hq ↦ ?_, fun _ h ↦ h.elim⟩, fun q hq ↦ ?_,
      fun q hq ↦ ?_⟩
    · by_cases h : p q.2 ∈ closure O
      · exact Or.inl ((h₀.field j).subset ⟨hq, hS.dom j q hq, hOU h⟩)
      · exact Or.inr h
    · by_cases hq₀ : q ∈ W₀ j
      · have ha : IsSmoothAlongFibres a (W₁ j ∩ W₀ j) :=
          IsSmoothAlongFibres.of_contDiff_param (g := fun x : E × ℝ ↦ x.2) contDiff_snd
            (χ.continuous.comp hp) _
        have h1 := (h₁.field j).controlled.smooth.mono (inter_subset_left :
          W₁ j ∩ W₀ j ⊆ W₁ j)
        have h0 := (h₀.field j).controlled.smooth.mono (inter_subset_right :
          W₁ j ∩ W₀ j ⊆ W₀ j)
        exact ⟨_, hN, ⟨hq.1, hq₀⟩, (h1.add (isSmoothAlongFibres_smul hN ha (h0.add
          (h1.comp_left (-ContinuousLinearMap.id ℝ (E →L[ℝ] E)))))).congr hN
            fun x _ ↦ by simp [C, sub_eq_add_neg]⟩
      · exact ⟨_, hN', ⟨hq.1, hq.2.resolve_left hq₀⟩,
          ((h₁.field j).controlled.smooth.mono inter_subset_left).congr hN' fun x hx ↦ by
            simp [C, a, show χ (p x.2) = 0 from hχ0 fun h ↦ hx.2 (subset_closure h)]⟩
    all_goals
      rcases eq_or_ne (a q) 0 with h | h
      · simp only [C, h, zero_smul, add_zero]
        first
          | exact (h₁.field j).idem q hq
          | exact (h₁.field j).ker_eq q hq
      · have hq₀ := hW₀ j q hq h
        have hspan : Submodule.span ℝ
            (tangentConeAt ℝ {e | (e, q.2) ∈ S j ∩ Prod.snd ⁻¹' (D ∩ p ⁻¹' U)} q.1) =
              StrataCoords.tangent (S j) q := by
          rw [show {e | (e, q.2) ∈ S j ∩ Prod.snd ⁻¹' (D ∩ p ⁻¹' U)} = {e | (e, q.2) ∈ S j} from
            Set.ext fun e ↦ and_iff_left hq₀.2]
        have hsum := sum_smul_projection (Finset.univ : Finset (Fin 2)) ![1 - a q, a q]
          ![C₁ j q, C₀ j q] (StrataCoords.tangent (S j) q) (by simp) fun i _ ↦ by
            fin_cases i
            · exact ⟨(h₁.field j).idem q hq, (h₁.field j).ker_eq q hq⟩
            · exact ⟨(h₀.field j).idem q hq₀, ((h₀.field j).ker_eq q hq₀).trans hspan⟩
        have he : C j q = ∑ i : Fin 2, (![1 - a q, a q] : Fin 2 → ℝ) i • (![C₁ j q, C₀ j q] :
            Fin 2 → E →L[ℝ] E) i := by
          simp only [C, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
          module
        rw [he]
        first
          | exact hsum.1
          | exact hsum.2
  · obtain ⟨h1, h2⟩ := h₁.support j q hq v
    rcases eq_or_ne (a q) 0 with h | h
    · simp [C, h, h1, h2]
    · obtain ⟨h3, h4⟩ := h₀.support j q (hW₀ j q hq h) v
      exact ⟨by
        simp only [C, add_apply, smul_apply, sub_apply, h1, h3, sub_self, smul_zero, add_zero],
        by simp only [C, add_apply, smul_apply, sub_apply, map_add, map_smul, map_sub, h2, h4]⟩
  · have h1 := h₁.flip i j hij q hq v
    have ha : a (B.flip i q.1, q.2) = a q := rfl
    rcases eq_or_ne (a q) 0 with h | h
    · simp [C, ha, h, h1]
    · simp [C, ha, h1, h₀.flip i j hij q (hW₀ j q hq h) v, map_sub]
  · have h1 := h₁.radial_eq_zero i j hij q hq (hr.trans_le (hww₁ _)) v
    rcases eq_or_ne (a q) 0 with h | h
    · simp [C, h, h1]
    · simp [C, h1, h₀.radial_eq_zero i j hij q (hW₀ j q hq h) (hr.trans_le (hww₀ _ h)) v]
  · have h1 := h₁.slide i j hij q hq (hr.trans_le (hww₁ _)) b (hb.trans_le (hww₁ _))
    have ha : a (B.slide i b q.1, q.2) = a q := rfl
    rcases eq_or_ne (a q) 0 with h | h
    · simp [C, ha, h, h1]
    · simp [C, ha, h1, h₀.slide i j hij q (hW₀ j q hq h) (hr.trans_le (hww₀ _ h)) b
        (hb.trans_le (hww₀ _ h))]
  · have h1 := h₁.proj i j hij q hq (hr.trans_le (hww₁ _)) v
    have ha : a (B.proj i.succ q.1, q.2) = a q := rfl
    rcases eq_or_ne (a q) 0 with h | h
    · simp [C, ha, h, h1]
    · simp [C, ha, h1, h₀.proj i j hij q (hW₀ j q hq h) (hr.trans_le (hww₀ _ h)) v, map_sub]
  · simp [C, a, show χ (p q.2) = 1 from hχ1 hqF]

end StrataCoords

end CobordismSingularities.StrataSmoothing
