import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# The change of the logarithm along a path in the punctured plane

## Main definitions

* `ComplementaryLemmas.logChange`: the change of a continuous logarithm of a function on the unit interval.

## Main results

* `ComplementaryLemmas.logChange_square`: around a square the changes cancel.
* `ComplementaryLemmas.logChange_eq_add`: a path that runs within two arcs with a common end, from one free
  end to the other, has the change of the two arcs.
-/

open Set Topology unitInterval

noncomputable section

namespace ComplementaryLemmas

open scoped Classical in
/-- The change of a continuous logarithm along the unit interval. -/
def logChange (F : I → ℂ) : ℂ :=
  if h : ∃ L : I → ℂ, Continuous L ∧ ∀ u, Complex.exp (L u) = F u then h.choose 1 - h.choose 0
  else 0

/-- The change does not depend on the logarithm. -/
theorem logChange_eq {F L : I → ℂ} (hL : Continuous L) (h : ∀ u, Complex.exp (L u) = F u) :
    logChange F = L 1 - L 0 := by
  have hex : ∃ L : I → ℂ, Continuous L ∧ ∀ u, Complex.exp (L u) = F u := ⟨L, hL, h⟩
  rw [logChange, dif_pos hex]
  obtain ⟨hK, hK'⟩ := hex.choose_spec
  set K := hex.choose
  have e : (fun u => L u + (K 0 - L 0)) = K := by
    refine Complex.isCoveringMap_exp.eq_of_comp_eq (hL.add continuous_const) hK ?_ 0 (by ring)
    funext u
    refine Subtype.ext ?_
    have h0 : Complex.exp (K 0 - L 0) = 1 := by
      rw [Complex.exp_sub, hK', h, div_self]
      exact h 0 ▸ Complex.exp_ne_zero _
    simp only [Function.comp_apply, Complex.exp_add, h0, mul_one, h, hK']
  rw [← e]
  ring

/-- A nowhere vanishing function on a square has a logarithm. -/
theorem exists_log_square {F : I × I → ℂ} (hF : Continuous F) (h : ∀ p, F p ≠ 0) :
    ∃ L : I × I → ℂ, Continuous L ∧ ∀ p, Complex.exp (L p) = F p := by
  let r : ℝ × ℝ → I × I := Prod.map (projIcc 0 1 zero_le_one) (projIcc 0 1 zero_le_one)
  have hr : Continuous r := continuous_projIcc.prodMap continuous_projIcc
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨F ∘ r, hF.comp hr⟩ : C(ℝ × ℝ, ℂ)) (a₀ := 0) (Complex.exp_log (h _)) fun a => h _
  refine ⟨fun p => L (p.1, p.2), by fun_prop, fun p => (congrFun hL _).trans ?_⟩
  simp [r]

/-- A nowhere vanishing function on the unit interval has a logarithm. -/
theorem exists_log_interval {F : I → ℂ} (hF : Continuous F) (h : ∀ u, F u ≠ 0) :
    ∃ L : I → ℂ, Continuous L ∧ ∀ u, Complex.exp (L u) = F u := by
  obtain ⟨L, hL, hL'⟩ := exists_log_square (hF.comp continuous_snd) fun p => h p.2
  exact ⟨fun u => L (0, u), by fun_prop, fun u => hL' (0, u)⟩

/-- The logarithm of a constant does not change. -/
theorem logChange_const (c : ℂ) (hc : c ≠ 0) : logChange (fun _ => c) = 0 := by
  rw [logChange_eq (L := fun _ => Complex.log c) continuous_const fun _ => Complex.exp_log hc,
    sub_self]

/-- **Around a square the changes of the logarithm cancel.** -/
theorem logChange_square {F : I × I → ℂ} (hF : Continuous F) (h : ∀ p, F p ≠ 0) :
    logChange (fun u => F (1, u)) - logChange (fun u => F (0, u)) =
      logChange (fun s => F (s, 1)) - logChange fun s => F (s, 0) := by
  obtain ⟨L, hL, hL'⟩ := exists_log_square hF h
  rw [logChange_eq (L := fun u => L (1, u)) (by fun_prop) fun u => hL' _,
    logChange_eq (L := fun u => L (0, u)) (by fun_prop) fun u => hL' _,
    logChange_eq (L := fun s => L (s, 1)) (by fun_prop) fun u => hL' _,
    logChange_eq (L := fun s => L (s, 0)) (by fun_prop) fun u => hL' _]
  ring

/-- A path that runs within two arcs with a common end and a closed set that does not meet them,
from the free end of one arc to that of the other, has the change of the two arcs. -/
theorem logChange_eq_add {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {f : X → ℂ}
    (hf : Continuous f) (hf0 : ∀ x, f x ≠ 0) {b b' p : I → X} (hb : Continuous b)
    (hb' : Continuous b') (hp : Continuous p) (ib : Function.Injective b)
    (ib' : Function.Injective b') (hjoin : b 1 = b' 0) (hinter : ∀ u v, b u = b' v → u = 1 ∧ v = 0)
    {R : Set X} (hR : IsClosed R) (hbR : ∀ u, b u ∉ R) (hbR' : ∀ u, b' u ∉ R)
    (hsub : ∀ u, p u ∈ range b ∪ range b' ∪ R) (h0 : p 0 = b 0) (h1 : p 1 = b' 1) :
    logChange (fun u => f (p u)) =
      logChange (fun u => f (b u)) + logChange fun u => f (b' u) := by
  have cb : IsClosed (range b) := (isCompact_range hb).isClosed
  have cb' : IsClosed (range b') := (isCompact_range hb').isClosed
  -- the path stays in the two arcs
  have hK : p ⁻¹' (range b ∪ range b') = univ := by
    refine IsClopen.eq_univ ⟨(cb.union cb').preimage hp, ?_⟩ ⟨0, .inl ⟨0, h0.symm⟩⟩
    have e : p ⁻¹' (range b ∪ range b') = (p ⁻¹' R)ᶜ := by
      ext u
      refine ⟨fun h hu => ?_, fun h => (hsub u).resolve_right h⟩
      rcases h with ⟨v, hv⟩ | ⟨v, hv⟩
      exacts [hbR v (hv ▸ hu), hbR' v (hv ▸ hu)]
    exact e ▸ (hR.preimage hp).isOpen_compl
  obtain ⟨L, hL, eL⟩ := exists_log_interval (hf.comp hb) fun u => hf0 _
  obtain ⟨L', hL', eL'⟩ := exists_log_interval (hf.comp hb') fun u => hf0 _
  have hc : Complex.exp (L 1 - L' 0) = 1 := by
    rw [Complex.exp_sub, eL, eL', Function.comp_apply, Function.comp_apply, hjoin, div_self (hf0 _)]
  obtain ⟨l, hl⟩ := ContinuousMap.exists_extension' (hb.isClosedEmbedding ib) ⟨L, hL⟩
  obtain ⟨l', hl'⟩ := ContinuousMap.exists_extension' (hb'.isClosedEmbedding ib')
    ⟨fun u => L' u + (L 1 - L' 0), hL'.add continuous_const⟩
  have hl := congrFun hl
  have hl' := congrFun hl'
  simp only [Function.comp_apply, ContinuousMap.coe_mk] at hl hl' eL eL'
  classical
  rw [logChange_eq hL eL, logChange_eq hL' eL',
    logChange_eq (L := fun u => if p u ∈ range b then l (p u) else l' (p u)) ?_ fun u => ?_]
  · rw [if_neg, if_pos ⟨0, h0.symm⟩, h0, h1, hl, hl']
    · ring
    · rintro ⟨u, hu⟩
      exact one_ne_zero (hinter u 1 (hu.trans h1)).2
  · refine Continuous.if (fun u hu => ?_) (l.continuous.comp hp) (l'.continuous.comp hp)
    have h2 : u ∈ p ⁻¹' range b := (cb.preimage hp).frontier_subset hu
    have h3 : u ∈ p ⁻¹' range b' := by
      have h4 : closure (p ⁻¹' range b)ᶜ ⊆ p ⁻¹' range b' :=
        closure_minimal (fun v hv => (hK.ge (mem_univ v)).resolve_left hv) (cb'.preimage hp)
      exact h4 (frontier_eq_closure_inter_closure (s := p ⁻¹' range b) ▸ hu).2
    obtain ⟨v, hv⟩ := h2
    obtain ⟨w, hw⟩ := h3
    obtain ⟨rfl, rfl⟩ := hinter v w (hv.trans hw.symm)
    rw [← hv, hl, hv, ← hw, hl']
    ring
  · show Complex.exp (if _ then _ else _) = _
    split_ifs with h
    · obtain ⟨v, hv⟩ := h
      rw [← hv, hl, eL]
    · obtain ⟨v, hv⟩ := (hK.ge (mem_univ u)).resolve_left h
      rw [← hv, hl', Complex.exp_add, hc, mul_one, eL']

end ComplementaryLemmas
