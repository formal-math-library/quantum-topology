/-
The covering lemma of Morse, in the form of Moreira.
-/
import Canon.Lemmas.FloerAnalysis.SS.MorseSard.Hypersurface
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Bases

/-!
# Morse's lemma on functions vanishing on a set

Every subset `A` of `ℝ^d` is covered by countably many images of sets `B` under `C¹` maps
`ψ : ℝ^e → ℝ^d`, `e ≤ d`, such that for every function `f` of class `C^q` that vanishes on `A` the
composite `f ∘ ψ` is flat of order `q` at the points of `B`. The proof is by induction on `d` and
`q`: near a point where one of these functions has non-zero derivative, `A` lies on a
hypersurface, which lowers `d`; on the other points the partial derivatives of all these functions
vanish, which lowers `q`.
-/

open Set Filter Topology Function Asymptotics Metric
open scoped ContDiff

namespace FloerAnalysis.MorseSard

/-- A piece of `A` parametrised by a `C¹` map of at most `d` variables along which every `C^q`
function vanishing on `A` is flat of order `q`. -/
def IsFlatPiece {d : ℕ} (q : ℕ) (A P : Set (Fin d → ℝ)) : Prop :=
  ∃ e ≤ d, ∃ (ψ : (Fin e → ℝ) → (Fin d → ℝ)) (B : Set (Fin e → ℝ)), P ⊆ ψ '' B ∧
    ∀ x ∈ B, ContDiffAt ℝ 1 ψ x ∧ ψ x ∈ A ∧
      ∀ f : (Fin d → ℝ) → ℝ, (∀ a ∈ A, ContDiffAt ℝ q f a) → (∀ a ∈ A, f a = 0) →
        (fun y => f (ψ y)) =o[𝓝 x] fun y => ‖y - x‖ ^ q

/-- A continuous linear functional on `ℝ^d` is determined by its values on the basis vectors. -/
theorem clm_eq_sum_proj {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] ℝ) :
    L = ∑ i, L (Pi.single i 1) • ContinuousLinearMap.proj i := by
  refine ContinuousLinearMap.coe_injective ((Pi.basisFun ℝ (Fin d)).ext fun j => ?_)
  simp [Pi.single_apply]

/-- If all partial derivatives of `f` are flat of order `q` along a `C¹` map `ψ` at `x` and
`f (ψ x) = 0`, then `f ∘ ψ` is flat of order `q + 1` at `x`. -/
theorem isLittleO_comp_succ {d e q : ℕ} {f : (Fin d → ℝ) → ℝ}
    {ψ : (Fin e → ℝ) → (Fin d → ℝ)} {x : Fin e → ℝ} (hψ : ContDiffAt ℝ 1 ψ x)
    (hf : ∀ᶠ z in 𝓝 (ψ x), DifferentiableAt ℝ f z) (hf0 : f (ψ x) = 0)
    (hd : ∀ i, (fun y => fderiv ℝ f (ψ y) (Pi.single i 1)) =o[𝓝 x] fun y => ‖y - x‖ ^ q) :
    (fun y => f (ψ y)) =o[𝓝 x] fun y => ‖y - x‖ ^ (q + 1) := by
  have hgrad : (fun y => fderiv ℝ f (ψ y)) =o[𝓝 x] fun y => ‖y - x‖ ^ q := by
    have h : (fun y => ∑ i, fderiv ℝ f (ψ y) (Pi.single i 1) •
        (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ)) =o[𝓝 x] fun y => ‖y - x‖ ^ q := by
      refine IsLittleO.fun_sum fun i _ => IsLittleO.trans_le (IsBigO.trans_isLittleO ?_ (hd i))
        fun y => le_rfl
      exact IsBigO.of_bound ‖(ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ)‖
        (.of_forall fun y => by rw [norm_smul, mul_comm])
    exact h.congr_left fun y => (clm_eq_sum_proj _).symm
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ ψ y ∧ DifferentiableAt ℝ f (ψ y) := by
    filter_upwards [hψ.eventually (by simp), hψ.continuousAt.eventually hf] with y h1 h2
    exact ⟨h1.differentiableAt one_ne_zero, h2⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hbd : (fun y => fderiv ℝ ψ y) =O[𝓝 x] fun _ => (1 : ℝ) :=
    (hψ.fderiv_right (m := 0) (by simp)).continuousAt.isBigO_one ℝ
  have hder : (fun y => (fderiv ℝ f (ψ y)).comp (fderiv ℝ ψ y)) =o[𝓝 x]
      fun y => ‖y - x‖ ^ q := by
    have h : (fun y => ‖fderiv ℝ f (ψ y)‖ * ‖fderiv ℝ ψ y‖) =o[𝓝 x]
        fun y => ‖y - x‖ ^ q * (1 : ℝ) := hgrad.norm_left.mul_isBigO hbd.norm_left
    simp only [mul_one] at h
    refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 (.of_forall fun y => ?_)) h
    rw [one_mul, Real.norm_of_nonneg (by positivity)]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  have h := (convex_ball x δ).isLittleO_pow_succ (f := fun y => f (ψ y))
    (f' := fun y => (fderiv ℝ f (ψ y)).comp (fderiv ℝ ψ y)) (mem_ball_self hδ)
    (fun y hy => ((hball y hy).2.hasFDerivAt.comp y
      (hball y hy).1.hasFDerivAt).hasFDerivWithinAt)
    (hder.mono nhdsWithin_le_nhds)
  rw [nhdsWithin_eq_nhds.2 (ball_mem_nhds x hδ)] at h
  simpa [hf0] using h

/-- A set is covered by countably many of its flat pieces. -/
theorem exists_countable_isFlatPiece (d q : ℕ) (A : Set (Fin d → ℝ)) :
    ∃ C : Set (Set (Fin d → ℝ)), C.Countable ∧ A ⊆ ⋃₀ C ∧ ∀ P ∈ C, IsFlatPiece q A P := by
  induction d using Nat.strong_induction_on generalizing q with
  | _ d ihd =>
    induction q generalizing A with
    | zero =>
      refine ⟨{A}, countable_singleton A, by simp, ?_⟩
      rintro P rfl
      refine ⟨d, le_rfl, id, P, by simp, fun x hx => ⟨contDiffAt_id, hx, fun f hf hf0 => ?_⟩⟩
      simp only [pow_zero, isLittleO_one_iff, id_eq]
      simpa [hf0 x hx] using (hf x hx).continuousAt.tendsto
    | succ q ihq =>
      -- the points at which the derivatives of all the functions vanish
      set A' := {a | a ∈ A ∧ ∀ f : (Fin d → ℝ) → ℝ, (∀ b ∈ A, ContDiffAt ℝ (q + 1 : ℕ) f b) →
        (∀ b ∈ A, f b = 0) → fderiv ℝ f a = 0} with hA'
      obtain ⟨C₀, hC₀, hcov₀, hC₀'⟩ := ihq A'
      have hlow : ∀ P ∈ C₀, IsFlatPiece (q + 1) A P := by
        intro P hP
        obtain ⟨e, he, ψ, B, hPB, hB⟩ := hC₀' P hP
        refine ⟨e, he, ψ, B, hPB, fun x hx => ?_⟩
        obtain ⟨hψ, hxA, hflat⟩ := hB x hx
        refine ⟨hψ, hxA.1, fun f hf hf0 => isLittleO_comp_succ hψ ?_ (hf0 _ hxA.1) fun i => ?_⟩
        · filter_upwards [(hf _ hxA.1).eventually (by simp)] with z hz
          exact hz.differentiableAt (by exact_mod_cast Nat.succ_ne_zero q)
        · refine hflat (fun z => fderiv ℝ f z (Pi.single i 1)) (fun a ha => ?_) fun a ha => ?_
          · exact ((hf a ha.1).fderiv_right (by norm_cast)).clm_apply contDiffAt_const
          · rw [ha.2 f hf hf0, zero_apply]
      -- near the other points, the set lies on a hypersurface
      have hhyp : ∀ a ∈ A \ A', ∃ (N : Set (Fin d → ℝ)) (C : Set (Set (Fin d → ℝ))), N ∈ 𝓝 a ∧
          C.Countable ∧ N ∩ A ⊆ ⋃₀ C ∧ ∀ P ∈ C, IsFlatPiece (q + 1) A P := by
        rintro a ⟨haA, haA'⟩
        obtain ⟨f, hf, hf0, hne⟩ : ∃ f : (Fin d → ℝ) → ℝ,
            (∀ b ∈ A, ContDiffAt ℝ (q + 1 : ℕ) f b) ∧ (∀ b ∈ A, f b = 0) ∧
              fderiv ℝ f a ≠ 0 := by
          simpa [hA', haA] using haA'
        obtain ⟨i, hi⟩ : ∃ i, fderiv ℝ f a (Pi.single i 1) ≠ 0 := by
          by_contra hcon
          refine hne ?_
          rw [clm_eq_sum_proj (fderiv ℝ f a)]
          exact Finset.sum_eq_zero fun i _ => by
            rw [not_ne_iff.1 fun h => hcon ⟨i, h⟩, zero_smul]
        obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by have := i.pos; omega⟩
        obtain ⟨Ψ, V, hV, -, hΨ, -, hev, -⟩ :=
          exists_coordinate_replacement (Nat.succ_ne_zero q) (hf a haA) hi
        let ι : (Fin d → ℝ) → (Fin (d + 1) → ℝ) := fun z => i.insertNth (0 : ℝ) z
        have hι : ContDiff ℝ (q + 1 : ℕ) ι := contDiff_pi.2 fun j => by
          obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i j
          · simpa [ι] using contDiff_const
          · simpa [ι] using contDiff_apply ℝ ℝ k
        obtain ⟨C₁, hC₁, hcov₁, hC₁'⟩ :=
          ihd d (Nat.lt_succ_self d) (q + 1) {z | ι z ∈ V ∧ Ψ (ι z) ∈ A}
        refine ⟨_, (fun P => (Ψ ∘ ι) '' P) '' C₁, hev, hC₁.image _, ?_, ?_⟩
        · rintro y ⟨⟨hyV, hy⟩, hyA⟩
          have hιy : ι (i.removeNth y) = update y i (f y) := by
            rw [hf0 y hyA]
            exact Fin.insertNth_removeNth (α := fun _ => ℝ) i 0 y
          obtain ⟨P, hP, hyP⟩ := hcov₁ (show i.removeNth y ∈ {z | ι z ∈ V ∧ Ψ (ι z) ∈ A} from
            ⟨hιy ▸ hyV, by rw [hιy, hy]; exact hyA⟩)
          exact ⟨_, mem_image_of_mem _ hP, _, hyP, by simp [hιy, hy]⟩
        · rintro _ ⟨P, hP, rfl⟩
          obtain ⟨e, he, ψ, B, hPB, hB⟩ := hC₁' P hP
          refine ⟨e, he.trans (Nat.le_succ d), Ψ ∘ ι ∘ ψ, B, ?_, fun x hx => ?_⟩
          · rw [← comp_assoc, image_comp (Ψ ∘ ι) ψ]
            exact image_mono hPB
          · obtain ⟨hψ, ⟨hxV, hxA⟩, hflat⟩ := hB x hx
            refine ⟨?_, hxA, fun g hg hg0 => ?_⟩
            · exact (((hΨ _ hxV).comp (ψ x) hι.contDiffAt).of_le
                (by exact_mod_cast Nat.succ_pos q)).comp x hψ
            · exact hflat (fun z => g (Ψ (ι z)))
                (fun z hz => (hg _ hz.2).comp z ((hΨ _ hz.1).comp z hι.contDiffAt))
                fun z hz => hg0 _ hz.2
      choose! N C hN hC hcov hC' using hhyp
      obtain ⟨t, hts, ht, hcovt⟩ := TopologicalSpace.countable_cover_nhdsWithin
        (s := A \ A') (f := N) fun a ha => mem_nhdsWithin_of_mem_nhds (hN a ha)
      refine ⟨C₀ ∪ ⋃ a ∈ t, C a, hC₀.union (ht.biUnion fun a ha => hC a (hts ha)), ?_, ?_⟩
      · intro y hy
        by_cases hy' : y ∈ A'
        · obtain ⟨P, hP, hyP⟩ := hcov₀ hy'
          exact ⟨P, Or.inl hP, hyP⟩
        · obtain ⟨a, hat, hya⟩ := mem_iUnion₂.1 (hcovt ⟨hy, hy'⟩)
          obtain ⟨P, hP, hyP⟩ := hcov a (hts hat) ⟨hya, hy⟩
          exact ⟨P, Or.inr (mem_biUnion hat hP), hyP⟩
      · rintro P (hP | hP)
        · exact hlow P hP
        · obtain ⟨a, hat, hP⟩ := mem_iUnion₂.1 hP
          exact hC' a (hts hat) P hP

end FloerAnalysis.MorseSard
