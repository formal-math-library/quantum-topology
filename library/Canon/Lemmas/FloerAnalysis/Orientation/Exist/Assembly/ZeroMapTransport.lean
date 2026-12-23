/-
Transport of orientations along paths of operators that one field carries to one another.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.GluingTransport
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.FramingIndex
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Main

/-!
# Transport through a field with zeros

When one field with zeros carries a path of operators to another, framings off the zeros on the
parts of a subdivision lift to the second path with the same relative signs, so the transported
signs agree.

## Main results

* `FloerAnalysis.Orientation.Realisation.index_eq_of_continuousOn`: the index along a path.
* `FloerAnalysis.Orientation.IsZeroMap.exists_transportSign`: the transported signs agree.
-/

open Set Filter Topology HeegaardFloer SingularInstanton
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis.Orientation

namespace Realisation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {W E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] (R : Realisation U0 T0 Q0 W E)

/-- Along a norm continuous path of realised Fredholm maps the index is constant. -/
theorem index_eq_of_continuousOn {D : ℝ → U → T} {L : ℝ → W →L[ℝ] E}
    (hR : ∀ τ ∈ Icc (0 : ℝ) 1, R.Realises (D τ) (L τ))
    (hL : ∀ τ ∈ Icc (0 : ℝ) 1, IsFredholm (L τ)) (hc : ContinuousOn L (Icc 0 1)) {τ τ' : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hτ' : τ' ∈ Icc (0 : ℝ) 1) :
    (L τ).toLinearMap.index = (L τ').toLinearMap.index := by
  refine isPreconnected_Icc.constant (f := fun u => (L u).toLinearMap.index) ?_ hτ hτ'
  intro u hu
  obtain ⟨f, hf⟩ := R.exists_framing (hR u hu) (hL u hu)
  refine continuousWithinAt_const.congr_of_eventuallyEq (f := fun _ => (L u).toLinearMap.index)
    ?_ rfl
  filter_upwards [R.eventually_isFraming hR hL hc hu hf, self_mem_nhdsWithin] with v hv hvI
  rw [R.index_eq_of_isFraming (hR v hvI) (hL v hvI) hv,
    R.index_eq_of_isFraming (hR u hu) (hL u hu) hf]

end Realisation

variable {d n : ℕ}

/-- The numbers of unknowns and of equations of a sum with spheres. -/
theorem sphereSumBorder_level (b : StripBorder d) (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (Q : (ℝ × ℝ → Fin d → ℂ) → Fin b.n → ℝ) (p : Fin n → ℝ × ℝ)
    (v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ) :
    (StripRep.sphereSumBorder b M Q p v).m = b.m ∧
      (StripRep.sphereSumBorder b M Q p v).n = b.n + n * 2 :=
  ⟨show b.m + 0 * 2 = b.m by simp, rfl⟩

/-- **The transported signs agree** through a field with zeros: of a border with a lift at the
end and a framing off the zeros at the start, and of their sums with the coordinates. -/
theorem IsZeroMap.exists_transportSign
    {D D' : ℝ → (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
    {L L' : ℝ → StripW d →L[ℝ] StripE d} {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {p : Fin n → ℝ × ℝ} {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ}
    (hz : ∀ τ ∈ Icc (0 : ℝ) 1, IsZeroMap (D τ) (D' τ) M p v)
    (hR : ∀ τ ∈ Icc (0 : ℝ) 1, (realisation d).Realises (D τ) (L τ))
    (hL : ∀ τ ∈ Icc (0 : ℝ) 1, IsFredholm (L τ)) (hc : ContinuousOn L (Icc 0 1))
    (hR' : ∀ τ ∈ Icc (0 : ℝ) 1, (realisation d).Realises (D' τ) (L' τ))
    (hL' : ∀ τ ∈ Icc (0 : ℝ) 1, IsFredholm (L' τ)) (hc' : ContinuousOn L' (Icc 0 1))
    {b : StripBorder d} {Q : (ℝ × ℝ → Fin d → ℂ) → Fin b.n → ℝ}
    (hQ : ∀ ξ ∈ stripSections d, Q (fun q => M q (ξ q)) = b.Q ξ)
    (hb : b.IsFraming (D 1) (stripSections d) (stripTargets d) (stripForms d))
    (hb' : (StripRep.sphereSumBorder b M Q p v).IsFraming (D' 1) (stripSections d) (stripTargets d)
      (stripForms d)) :
    ∃ (f : StripBorder d) (Qf : (ℝ × ℝ → Fin d → ℂ) → Fin f.n → ℝ) (σ : ℤ),
      f.IsFraming (D 0) (stripSections d) (stripTargets d) (stripForms d) ∧ IsLift M f Qf ∧
      (StripRep.sphereSumBorder f M Qf p v).IsFraming (D' 0) (stripSections d) (stripTargets d)
        (stripForms d) ∧
      TransportSign D (stripSections d) (stripTargets d) (stripForms d) f b σ ∧
      TransportSign D' (stripSections d) (stripTargets d) (stripForms d)
        (StripRep.sphereSumBorder f M Qf p v) (StripRep.sphereSumBorder b M Q p v) σ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hbl := isLift_of_isFraming hQ hb'
  have hidx : ∀ τ ∈ Icc (0 : ℝ) 1,
      (L' τ).toLinearMap.index = (L τ).toLinearMap.index + 2 * n := fun τ hτ => by
    rw [(realisation d).index_eq_of_continuousOn hR' hL' hc' hτ h1,
      (realisation d).index_eq_of_continuousOn hR hL hc hτ h1,
      (realisation d).index_eq_of_isFraming (hR 1 h1) (hL 1 h1) hb,
      (realisation d).index_eq_of_isFraming (hR' 1 h1) (hL' 1 h1) hb',
      (sphereSumBorder_level b M Q p v).1, (sphereSumBorder_level b M Q p v).2]
    push_cast
    ring
  obtain ⟨N, hN⟩ := (avoidingRealisation (finite_range p)).exists_subdivision
    (fun τ hτ => realises_avoiding (finite_range p) (hR τ hτ)) hL hc
  choose g hg using hN
  have hpart : ∀ i : Fin (N + 1), uniformPart N i =
      Icc ((i : ℝ) / (N + 1)) (((i : ℝ) + 1) / (N + 1)) := fun i => by
    simp [uniformPart, uniformNode]
  have hnode : ∀ i : Fin (N + 1), uniformNode N i.castSucc ∈ uniformPart N i ∧
      uniformNode N i.succ ∈ uniformPart N i := fun i =>
    ⟨left_mem_Icc.2 ((uniformNode_spec N).2.2.1.monotone Fin.castSucc_lt_succ.le),
      right_mem_Icc.2 ((uniformNode_spec N).2.2.1.monotone Fin.castSucc_lt_succ.le)⟩
  have hfr : ∀ i, ∀ τ ∈ uniformPart N i,
      (g i).IsFraming (D τ) (stripSections d) (stripTargets d) (stripForms d) := fun i τ hτ =>
    (exists_avoids_of_isFraming (hg i τ (hpart i ▸ hτ))).1
  have hlift : ∀ i, ∃ R : (ℝ × ℝ → Fin d → ℂ) → Fin (g i).n → ℝ, IsLift M (g i) R := fun i => by
    obtain ⟨-, q, ℓ, hq⟩ := exists_avoids_of_isFraming (hg i _ (hpart i ▸ (hnode i).1))
    exact ⟨_, (hz 1 h1).isLift_liftForms hq⟩
  choose R hRl using hlift
  set G : Fin (N + 1) → StripBorder d := fun i => StripRep.sphereSumBorder (g i) M (R i) p v
  have hfr' : ∀ i, ∀ τ ∈ uniformPart N i,
      (G i).IsFraming (D' τ) (stripSections d) (stripTargets d) (stripForms d) := fun i τ hτ => by
    have hτ' := uniformPart_subset N i hτ
    exact (hz τ hτ').isFraming_sphereSumBorder (hR τ hτ') (hL τ hτ') (hR' τ hτ') (hL' τ hτ')
      (hidx τ hτ') (hfr i τ hτ) (hRl i).mem (hRl i).eq
  have hrel : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ {f f' : StripBorder d}
      {Qf : (ℝ × ℝ → Fin d → ℂ) → Fin f.n → ℝ} {Qf' : (ℝ × ℝ → Fin d → ℂ) → Fin f'.n → ℝ},
      f.IsFraming (D τ) (stripSections d) (stripTargets d) (stripForms d) →
      f'.IsFraming (D τ) (stripSections d) (stripTargets d) (stripForms d) →
      IsLift M f Qf → IsLift M f' Qf' →
      (StripRep.sphereSumBorder f M Qf p v).IsFraming (D' τ) (stripSections d) (stripTargets d)
        (stripForms d) →
      (StripRep.sphereSumBorder f' M Qf' p v).IsFraming (D' τ) (stripSections d) (stripTargets d)
        (stripForms d) →
      relSign (D' τ) (stripSections d) (stripTargets d) (stripForms d)
          (StripRep.sphereSumBorder f M Qf p v) (StripRep.sphereSumBorder f' M Qf' p v) =
        relSign (D τ) (stripSections d) (stripTargets d) (stripForms d) f f' :=
    fun τ hτ _ _ _ _ a a' l l' s s' => (hz τ hτ).relSign_sphereSumBorder (hR τ hτ).isLinearMap
      (hR' τ hτ).isLinearMap a a' l l' s s'
  have hfirst : (0 : ℝ) ∈ uniformPart N 0 := by
    have := (hnode 0).1
    rwa [Fin.castSucc_zero, (uniformNode_spec N).1] at this
  have hlast : (1 : ℝ) ∈ uniformPart N (Fin.last N) := by
    have := (hnode (Fin.last N)).2
    rwa [Fin.succ_last, (uniformNode_spec N).2.1] at this
  refine ⟨g 0, R 0, _, hfr 0 0 hfirst, hRl 0, hfr' 0 0 hfirst,
    (realisation d).transportSign_of_uniform hR hL hc hfr (g 0) b, ?_⟩
  have key := (realisation d).transportSign_of_uniform hR' hL' hc' hfr' (G 0)
    (StripRep.sphereSumBorder b M Q p v)
  refine Eq.mp (congrArg (TransportSign D' (stripSections d) (stripTargets d) (stripForms d) (G 0)
    (StripRep.sphereSumBorder b M Q p v)) ?_) key
  refine congrArg₂ (fun a c : ℤ => a * c) (congrArg₂ (fun a c : ℤ => a * c) ?_
    (Finset.prod_congr rfl fun i _ => ?_)) ?_
  · exact (hrel 0 h0 (hfr 0 0 hfirst) (hfr 0 0 hfirst) (hRl 0) (hRl 0) (hfr' 0 0 hfirst)
      (hfr' 0 0 hfirst))
  · have e1 := (hnode i.castSucc).2
    rw [Fin.succ_castSucc] at e1
    have e2 := (hnode i.succ).1
    exact (hrel _ ((uniformNode_spec N).2.2.2 _) (hfr _ _ e1) (hfr _ _ e2) (hRl _) (hRl _)
      (hfr' _ _ e1) (hfr' _ _ e2))
  · exact (hrel 1 h1 (hfr _ _ hlast) hb (hRl _) hbl (hfr' _ _ hlast) hb')

end FloerAnalysis.Orientation
