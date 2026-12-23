/-
Čech cohomology with complex coefficients vanishes on paracompact spaces.
-/
import Canon.Lemmas.AlgebraicTopology.CechCohomology.Exponential
import Mathlib.Topology.PartitionOfUnity

/-!
# The continuous complex functions are acyclic

## Main results

* `CechCohomology.exists_coboundary_eq`: on a cover of a paracompact Hausdorff space every cocycle
  of complex functions of positive degree is a coboundary.
-/

open Set Filter TopologicalSpace Topology

namespace CechCohomology

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {n : ℕ}

theorem exists_coboundary_eq (U : (x : X) → OpenNhdsOf x) {c : (Fin (n + 2) → X) → X → ℂ}
    (hc : ∀ s x, (∀ i, x ∈ U (s i)) → ContinuousAt (c s) x)
    (hc' : ∀ s x, (∀ i, x ∈ U (s i)) → coboundary c s x = 0) :
    ∃ e : (Fin (n + 1) → X) → X → ℂ, (∀ s x, (∀ i, x ∈ U (s i)) → ContinuousAt (e s) x) ∧
      ∀ s x, (∀ i, x ∈ U (s i)) → c s x = coboundary e s x := by
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (fun x => (U x : Set X))
    (fun x => (U x).isOpen) fun x _ => mem_iUnion.2 ⟨x, (U x).mem⟩
  refine ⟨fun s x => ∑ᶠ z, ρ z x • c (Fin.cons z s) x, fun s x hx => ?_, fun s x hx => ?_⟩
  · obtain ⟨N, hN, hf⟩ := ρ.locallyFinite x
    have h : ContinuousAt (fun y => ∑ z ∈ hf.toFinset, ρ z y • c (Fin.cons z s) y) x := by
      refine tendsto_finsetSum _ fun z _ => ?_
      by_cases hz : x ∈ tsupport (ρ z)
      · exact (ρ z).continuous.continuousAt.smul (hc _ x (Fin.cases (hρ z hz) hx))
      · have h0 : ∀ᶠ y in 𝓝 x, ρ z y = 0 := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        refine ContinuousAt.congr (f := fun _ => (0 : ℂ)) continuousAt_const ?_
        filter_upwards [h0] with y hy
        rw [hy, zero_smul]
    refine h.congr ?_
    filter_upwards [hN] with y hy
    refine (finsum_eq_sum_of_support_subset _ fun z hz => ?_).symm
    exact hf.mem_toFinset.2 ⟨y, left_ne_zero_of_smul hz, hy⟩
  · have h (s : Fin (n + 1) → X) : ∑ᶠ z, ρ z x • c (Fin.cons z s) x =
        ∑ z ∈ ρ.finsupport x, ρ z x • c (Fin.cons z s) x :=
      (ρ.sum_finsupport_smul_eq_finsum (φ := fun z => c (Fin.cons z s))).symm
    have h' (z : X) (hz : z ∈ ρ.finsupport x) :
        coboundary (fun t => ρ z x • c (Fin.cons z t) x) s = ρ z x • c s x := by
      have hU : x ∈ U z := hρ z (subset_tsupport _ ((ρ.mem_finsupport x).1 hz))
      have h₀ := hc' (Fin.cons z s) x (Fin.cases hU hx)
      rw [coboundary_cons, Pi.sub_apply, sub_eq_zero, coboundary_apply_apply] at h₀
      rw [h₀]
      exact (map_coboundary (DistribSMul.toAddMonoidHom ℂ (ρ z x)) _ s).symm
    rw [coboundary_apply_apply]
    simp only [h]
    rw [show (fun t : Fin (n + 1) → X => ∑ z ∈ ρ.finsupport x, ρ z x • c (Fin.cons z t) x) =
      ∑ z ∈ ρ.finsupport x, fun t => ρ z x • c (Fin.cons z t) x from by
        funext t
        simp, map_sum, Finset.sum_apply, Finset.sum_congr rfl h', ← Finset.sum_smul,
      ρ.sum_finsupport (mem_univ x), one_smul]

/-- Every integral class of positive degree is connected to one with coefficients in `ℂˣ`. -/
theorem exists_isExpConnected_left (v : CechCohomology X ℤ (n + 1)) :
    ∃ w : CechCohomology X (Additive ℂˣ) n, IsExpConnected w v := by
  obtain ⟨m, rfl⟩ := QuotientAddGroup.mk_surjective v
  obtain ⟨U, hU⟩ := eventually_overlaps.1 m.2.1
  obtain ⟨U', hU'⟩ := eventually_overlaps.1 m.2.2
  obtain ⟨a, ha, ha'⟩ := exists_coboundary_eq (fun x => U x ⊓ U' x) (c := fun s x => (m.1 s x : ℂ))
    (fun s x hx => (continuous_of_discreteTopology (f := ((↑) : ℤ → ℂ))).continuousAt.comp
      (hU s x fun i => (hx i).1)) fun s x hx => by
      rw [coboundary_apply_apply]
      refine (map_coboundary (Int.castAddHom ℂ) (fun t => m.1 t x) s).symm.trans ?_
      rw [← coboundary_apply_apply, hU' s x fun i => (hx i).2, map_zero]
  have hc : (fun s x => expHom (a s x)) ∈ cocycles X (Additive ℂˣ) n := by
    refine ⟨eventually_overlaps.2 ⟨fun x => U x ⊓ U' x, fun s x hx =>
      continuous_expHom.continuousAt.comp (ha s x hx)⟩,
      eventually_overlaps.2 ⟨fun x => U x ⊓ U' x, fun s x hx => ?_⟩⟩
    rw [coboundary_apply_apply, ← map_coboundary expHom (fun t => a t x), ← coboundary_apply_apply,
      ← ha' s x hx]
    exact expHom_eq_zero_iff.2 ⟨_, rfl⟩
  exact ⟨(⟨_, hc⟩ : cocycles X (Additive ℂˣ) n), a, ⟨_, hc⟩, m,
    eventually_overlaps.2 ⟨fun x => U x ⊓ U' x, ha⟩,
    .of_forall fun p => expHom_eq_iff.1 rfl,
    eventually_overlaps.2 ⟨fun x => U x ⊓ U' x, fun s x hx => (ha' s x hx).symm⟩, rfl, rfl⟩

/-- In positive degrees only the zero class is connected to zero. -/
theorem IsExpConnected.eq_zero {w : CechCohomology X (Additive ℂˣ) (n + 1)}
    (h : IsExpConnected w 0) : w = 0 := by
  obtain ⟨a, c, m, ha, hac, hm, rfl, e⟩ := h
  obtain ⟨b, -, hb, hbm⟩ := (QuotientAddGroup.eq_zero_iff m).1 e.symm
  obtain ⟨U₁, hU₁⟩ := eventually_overlaps.1 ((ha.and hac).and hb)
  obtain ⟨U₂, hU₂⟩ := eventually_overlaps.1 (hm.and hbm)
  obtain ⟨d, hd, hd'⟩ := exists_coboundary_eq (fun x => U₁ x ⊓ U₂ x)
    (c := a - fun s x => (b s x : ℂ)) (fun s x hx => by
      have h := hU₁ s x fun i => (hx i).1
      exact h.1.1.sub ((continuous_of_discreteTopology (f := ((↑) : ℤ → ℂ))).continuousAt.comp h.2))
    fun s x hx => by
      have h := hU₂ s x fun i => (hx i).2
      rw [map_sub]
      refine sub_eq_zero.2 (h.1.trans ?_)
      rw [h.2, coboundary_apply_apply, coboundary_apply_apply]
      exact map_coboundary (Int.castAddHom ℂ) (fun t => b t x) s
  refine (QuotientAddGroup.eq_zero_iff c).2 ⟨fun s x => expHom (d s x),
    fun h => absurd h n.succ_ne_zero,
    eventually_overlaps.2 ⟨fun x => U₁ x ⊓ U₂ x, fun s x hx =>
      continuous_expHom.continuousAt.comp (hd s x hx)⟩,
    eventually_overlaps.2 ⟨fun x => U₁ x ⊓ U₂ x, fun s x hx => ?_⟩⟩
  rw [coboundary_apply_apply, ← map_coboundary expHom (fun t => d t x), ← coboundary_apply_apply,
    ← hd' s x hx, ← expHom_eq_iff.2 (hU₁ s x fun i => (hx i).1).1.2]
  refine (Eq.trans (map_sub expHom _ _) ?_).symm
  rw [expHom_eq_zero_iff.2 ⟨_, rfl⟩, sub_zero]

end CechCohomology
