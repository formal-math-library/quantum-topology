import Canon.Lemmas.KTheory.Monodromy
import Mathlib.Topology.Compactness.DeltaGeneratedSpace
import Mathlib.Topology.Homotopy.Equiv

/-!
# The pseudo-circle is not homotopy equivalent to a Hausdorff space

The pseudo-circle has four points. It is Delta-generated, its identity is not homotopic to a
constant map, and every continuous map from it to a Hausdorff space is constant. So no Hausdorff
space is homotopy equivalent to it, although the realisation of its singular complex is Hausdorff
and weakly equivalent to it.

## Main results

* `ComplementaryLemmas.PseudoCircle.not_homotopic_const`: the identity is not homotopic to a constant map.
* `ComplementaryLemmas.PseudoCircle.isEmpty_homotopyEquiv`: no Hausdorff space is homotopy equivalent to
  the pseudo-circle.
-/

open Topology unitInterval KTheory

namespace ComplementaryLemmas.PseudoCircle

open KTheory.PseudoCircle

/-- The specialisations between the points of the pseudo-circle. -/
theorem specializes_iff {x y : PseudoCircle} :
    x ⤳ y ↔ x = y ∨ (x = p ∨ x = q) ∧ (y = a ∨ y = b) := by
  constructor
  · intro h
    have ha : IsOpen ({a}ᶜ : Set PseudoCircle) := isOpen_star true
    have hb : IsOpen ({b}ᶜ : Set PseudoCircle) := isOpen_star false
    have hp : IsOpen ({p} : Set PseudoCircle) := fun h => by simp at h
    have hq : IsOpen ({q} : Set PseudoCircle) := fun h => by simp at h
    have h1 := h.mem_open ha
    have h2 := h.mem_open hb
    have h3 := h.mem_open hp
    have h4 := h.mem_open hq
    cases x <;> cases y <;> simp_all
  · rintro (rfl | ⟨rfl | rfl, rfl | rfl⟩)
    exacts [specializes_rfl, p_specializes_a, p_specializes_b, q_specializes_a, q_specializes_b]

/-- Every point has a smallest neighbourhood. -/
theorem eventually_specializes (y : PseudoCircle) : ∀ᶠ x in 𝓝 y, x ⤳ y := by
  have ha : IsOpen ({a}ᶜ : Set PseudoCircle) := isOpen_star true
  have hb : IsOpen ({b}ᶜ : Set PseudoCircle) := isOpen_star false
  have hp : IsOpen ({p} : Set PseudoCircle) := fun h => by simp at h
  have hq : IsOpen ({q} : Set PseudoCircle) := fun h => by simp at h
  simp only [specializes_iff]
  cases y
  · filter_upwards [hb.mem_nhds (by simp)] with x hx
    cases x <;> simp_all
  · filter_upwards [ha.mem_nhds (by simp)] with x hx
    cases x <;> simp_all
  · filter_upwards [hp.mem_nhds (by simp)] with x hx
    cases x <;> simp_all
  · filter_upwards [hq.mem_nhds (by simp)] with x hx
    cases x <;> simp_all

/-- Of two self-maps, one specialising to the other, one is the identity if the other is. -/
theorem eq_id_iff_of_specializes {f g : C(PseudoCircle, PseudoCircle)} (h : ∀ x, f x ⤳ g x) :
    (∀ x, f x = x) ↔ ∀ x, g x = x := by
  have hf1 := p_specializes_a.map f.continuous
  have hf2 := p_specializes_b.map f.continuous
  have hf3 := q_specializes_a.map f.continuous
  have hf4 := q_specializes_b.map f.continuous
  have hg1 := p_specializes_a.map g.continuous
  have hg2 := p_specializes_b.map g.continuous
  have hg3 := q_specializes_a.map g.continuous
  have hg4 := q_specializes_b.map g.continuous
  have h1 := h a
  have h2 := h b
  have h3 := h p
  have h4 := h q
  simp only [specializes_iff] at *
  constructor <;> intro hh <;> have e1 := hh a <;> have e2 := hh b <;> have e3 := hh p <;>
    have e4 := hh q <;> clear hh <;> rintro (_ | _ | _ | _) <;> grind

instance : Finite PseudoCircle := .of_surjective (![a, b, p, q] : Fin 4 → PseudoCircle) (by
  rintro (_ | _ | _ | _)
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩])

/-- The identity of the pseudo-circle is not homotopic to a constant map. -/
theorem not_homotopic_const (x : PseudoCircle) :
    ¬ ContinuousMap.Homotopic (.id PseudoCircle) (.const _ x) := by
  rintro ⟨H⟩
  have key (t : I) : ∀ᶠ s in 𝓝 t, (∀ x, H (s, x) = x) ↔ ∀ x, H (t, x) = x := by
    have h : ∀ᶠ s in 𝓝 t, ∀ x, H (s, x) ⤳ H (t, x) := Filter.eventually_all.2 fun x =>
      ((H.continuous.comp (Continuous.prodMk_left x)).tendsto t).eventually
        (eventually_specializes _)
    filter_upwards [h] with s hs
    exact eq_id_iff_of_specializes (f := H.curry s) (g := H.curry t) hs
  have hc : IsLocallyConstant fun t : I => ∀ x, H (t, x) = x :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t => (key t).mono fun s hs => propext hs
  have h1 : ∀ y, x = y := fun y => (H.apply_one y).symm.trans
    ((hc.apply_eq_of_preconnectedSpace 0 1).mp (fun z => H.apply_zero z) y)
  exact absurd ((h1 a).symm.trans (h1 b)) (by simp)

/-- Continuous maps from the pseudo-circle to Hausdorff spaces are constant. -/
theorem apply_eq {T : Type*} [TopologicalSpace T] [T1Space T] (f : C(PseudoCircle, T))
    (x y : PseudoCircle) : f x = f y := by
  have h1 := (p_specializes_a.map f.continuous).eq
  have h2 := (p_specializes_b.map f.continuous).eq
  have h3 := (q_specializes_a.map f.continuous).eq
  cases x <;> cases y <;> simp_all

/-- No Hausdorff space is homotopy equivalent to the pseudo-circle. -/
theorem isEmpty_homotopyEquiv (T : Type*) [TopologicalSpace T] [T1Space T] :
    IsEmpty (ContinuousMap.HomotopyEquiv T PseudoCircle) := by
  refine ⟨fun e => not_homotopic_const (e.toFun (e.invFun a)) ?_⟩
  have h : e.toFun.comp e.invFun = .const _ (e.toFun (e.invFun a)) :=
    ContinuousMap.ext fun x => congrArg e.toFun (apply_eq e.invFun x a)
  exact h ▸ e.right_inv.symm

/-- The path from `p` to `q` through a closed point. -/
noncomputable def path (z : PseudoCircle) (hz : z = a ∨ z = b) : C(ℝ, PseudoCircle) where
  toFun t := if t < 0 then p else if 0 < t then q else z
  continuous_toFun := by
    refine continuous_def.2 fun s hs => ?_
    by_cases h : z ∈ s
    · have hpq := hs (hz.imp (fun e : z = a => e ▸ h) fun e : z = b => e ▸ h)
      convert isOpen_univ
      refine Set.eq_univ_of_forall fun t => ?_
      simp only [Set.mem_preimage]
      split_ifs
      exacts [hpq.1, hpq.2, h]
    · have : (fun t : ℝ => if t < 0 then p else if 0 < t then q else z) ⁻¹' s =
          {t | t < 0 ∧ p ∈ s} ∪ {t | 0 < t ∧ q ∈ s} := by
        ext t
        rcases lt_trichotomy t 0 with ht | rfl | ht
        · simp [ht, not_lt_of_gt ht]
        · simp [h]
        · simp [ht, not_lt_of_gt ht]
      rw [this]
      exact ((isOpen_gt' 0).and isOpen_const).union ((isOpen_lt' 0).and isOpen_const)

instance : DeltaGeneratedSpace PseudoCircle := by
  refine ⟨continuous_def.2 fun s hs h => ?_⟩
  obtain ⟨z, hz, hzs⟩ : ∃ z, (z = a ∨ z = b) ∧ WithGeneratedByTopology.equiv.symm z ∈ s :=
    h.elim (fun h => ⟨a, .inl rfl, h⟩) fun h => ⟨b, .inr rfl, h⟩
  have ho := (WithGeneratedByTopology.isOpen_iff.1 hs (i := 1) ((path z hz).comp
    ⟨fun v => v 0, continuous_apply 0⟩)).preimage (f := fun (t : ℝ) (_ : Fin 1) => t) (by fun_prop)
  have h0 := ho.mem_nhds (x := (0 : ℝ)) (by simpa [path] using hzs)
  obtain ⟨t, ht, hts⟩ := ((frequently_lt_nhds (0 : ℝ)).and_eventually h0).exists
  obtain ⟨t', ht', hts'⟩ := ((frequently_gt_nhds (0 : ℝ)).and_eventually h0).exists
  exact ⟨by simpa [path, ht] using hts, by simpa [path, ht', not_lt_of_gt ht'] using hts'⟩

end ComplementaryLemmas.PseudoCircle
