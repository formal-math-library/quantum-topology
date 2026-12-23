/-
Two curves of the torus that cross once: their twists generate the mapping class group.
-/
import Canon.Bridge.Proofs.Topology.TorusMeridianExtension
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.MappingClass
import Canon.Other.Proofs.Lemmas.Manifold.Surface.MappingClassFamily
import Canon.Other.Proofs.Lemmas.Manifold.Surface.TorusCurve
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Sides
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# Generation by twists in genus one

A diffeomorphism of a torus acts on the classes of loops by an integer matrix, and by Baer's
theorem the matrix decides the mapping class. In coordinates in which the first curve is the
first circle factor, the twist along a band of this curve is a unipotent upper triangular matrix
with corner `±1`, and the second curve has class `(p, ±1)`, so a conjugate of its twist by a
power of the first is lower triangular. The two generate `SL(2, ℤ)`.

The class of a twist is read off without any choice of side: a band has a loop through its cross
line that stays outside the middle strip elsewhere, and for every map `g` to the circle the twist
adds to the degree of `g` on this loop the degree of `g` on the core.

## Main results

* `Canon.Band.exists_loop_degree_twist`: the effect of a twist on degrees.
* `Canon.MappingClassGroup.closure_twistClass_eq_top_of_genus_one`: generation.
-/

noncomputable section

open Set Function Filter Topology Module
open scoped Manifold ContDiff MatrixGroups

namespace Canon

/-- A continuous map of the line of period one is a loop. -/
private theorem exists_circleLoop {X : Type*} [TopologicalSpace X] {φ : ℝ → X} (hφ : Continuous φ)
    (hp : Periodic φ 1) : ∃ γ : C(Circle, X), ∀ t, γ (Circle.exp (2 * Real.pi * t)) = φ t := by
  have hq : IsQuotientMap (Circle.exp : ℝ → Circle) :=
    Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.isQuotientMap
      Circle.exp.continuous Circle.exp_surjective
  let F : C(ℝ, X) := ⟨fun s => φ (s / (2 * Real.pi)), by fun_prop⟩
  have hfac : FactorsThrough F Circle.exp := fun s t h => by
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 h
    show φ _ = φ _
    rw [add_div, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']
    simpa using hp.int_mul m (t / (2 * Real.pi))
  refine ⟨hq.lift F hfac, fun t => ?_⟩
  rw [show hq.lift F hfac (Circle.exp (2 * Real.pi * t)) = F (2 * Real.pi * t) from
    congrArg (fun k : C(ℝ, X) => k _) (hq.lift_comp F hfac)]
  exact congrArg φ (mul_div_cancel_left₀ t Real.two_pi_pos.ne')

/-- The degree, read from a lift over the period one. -/
private theorem sub_eq_degree_mul {f : C(Circle, Circle)} {F : ℝ → ℝ} (hF : Continuous F)
    (h : ∀ t, Circle.exp (F t) = f (Circle.exp (2 * Real.pi * t))) :
    F 1 - F 0 = Circle.degree f * (2 * Real.pi) := by
  have h' : ∀ s, Circle.exp (F (s / (2 * Real.pi))) = f (Circle.exp s) := fun s => by
    rw [h, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  have := Circle.lift_add_two_pi (F := fun s => F (s / (2 * Real.pi))) (by fun_prop) h' 0
  rw [zero_add, div_self Real.two_pi_pos.ne', zero_div] at this
  exact sub_eq_iff_eq_add'.2 this

/-- Two functions with one exponential on an interval change by the same amount along it. -/
private theorem sub_eq_sub_of_exp_eq {F G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Icc a b))
    (hG : ContinuousOn G (Icc a b))
    (h : ∀ t ∈ Icc a b, Circle.exp (F t) = Circle.exp (G t)) : F b - F a = G b - G a := by
  have : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.2 hab⟩⟩
  have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (F := fun t : Icc a b => F t)
    (G := fun t : Icc a b => G t) hF.domRestrict hG.domRestrict fun t => h t t.2
  have h1 := hm ⟨b, right_mem_Icc.2 hab⟩
  have h2 := hm ⟨a, left_mem_Icc.2 hab⟩
  linarith

namespace IsAnnularBand

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] {e : ℝ × ℝ → M}

omit [IsManifold (𝓡 2) ∞ M] in
/-- If the core of a band does not separate, neither does the closed middle strip. -/
theorem isPreconnected_compl_middle (he : IsAnnularBand (𝓡 2) e)
    (h : IsPreconnected (range fun x : ℝ => e (x, 0))ᶜ) [T2Space M] :
    IsOpen (e '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)))ᶜ ∧
      IsPreconnected (e '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)))ᶜ := by
  set V := (e '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)))ᶜ
  set Pp := e '' (univ ×ˢ Ioi (0 : ℝ))
  set Pn := e '' (univ ×ˢ Iio (0 : ℝ))
  set Qp := e '' (univ ×ˢ Ioi (1 / 2 : ℝ))
  set Qn := e '' (univ ×ˢ Iio (-(1 / 2) : ℝ))
  have hV : IsOpen V := by
    have : e '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) =
        e '' (Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) := by
      refine subset_antisymm ?_ (image_mono (prod_mono_left (subset_univ _)))
      rintro _ ⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩
      refine ⟨(Int.fract x, s), ⟨⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, hs⟩, ?_⟩
      conv_rhs => rw [← Int.fract_add_floor x]
      exact (he.apply_add_int _ _ _).symm
    refine isOpen_compl_iff.2 ?_
    rw [this]
    exact ((isCompact_Icc.prod isCompact_Icc).image he.contMDiff.continuous).isClosed
  have hopen : IsOpenMap e := he.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap
  have hPp : IsOpen Pp := hopen _ (isOpen_univ.prod isOpen_Ioi)
  have hPn : IsOpen Pn := hopen _ (isOpen_univ.prod isOpen_Iio)
  have hc : ∀ S : Set ℝ, IsPreconnected S → IsPreconnected (e '' (univ ×ˢ S)) := fun S hS =>
    (isPreconnected_univ.prod hS).image _ he.contMDiff.continuous.continuousOn
  have hsnd : ∀ p q, e p = e q → p.2 = q.2 := fun p q hpq => (he.injective_mod p q hpq).1
  have hQpV : Qp ⊆ V := by
    rintro _ ⟨q, ⟨-, hq : 1 / 2 < q.2⟩, rfl⟩ ⟨p, ⟨-, hp⟩, hpq⟩
    rw [hsnd p q hpq] at hp
    exact hp.2.not_gt hq
  have hQnV : Qn ⊆ V := by
    rintro _ ⟨q, ⟨-, hq : q.2 < -(1 / 2)⟩, rfl⟩ ⟨p, ⟨-, hp⟩, hpq⟩
    rw [hsnd p q hpq] at hp
    exact hp.1.not_gt hq
  have hVPp : V ∩ Pp ⊆ Qp := by
    rintro _ ⟨hx, q, ⟨-, hq : 0 < q.2⟩, rfl⟩
    refine ⟨q, ⟨trivial, lt_of_not_ge fun hle => hx ⟨q, ⟨trivial, ?_, hle⟩, rfl⟩⟩, rfl⟩
    exact le_trans (by norm_num) hq.le
  have hVPn : V ∩ Pn ⊆ Qn := by
    rintro _ ⟨hx, q, ⟨-, hq : q.2 < 0⟩, rfl⟩
    refine ⟨q, ⟨trivial, lt_of_not_ge fun hle => hx ⟨q, ⟨trivial, hle, ?_⟩, rfl⟩⟩, rfl⟩
    exact hq.le.trans (by norm_num)
  have hP : Disjoint Pp Pn := disjoint_left.2 fun x ⟨p, ⟨_, hp⟩, hpx⟩ ⟨q, ⟨_, hq⟩, hqx⟩ => by
    rw [mem_Ioi, hsnd p q (hpx.trans hqx.symm)] at hp
    exact lt_asymm hp hq
  have hcov : (range fun x : ℝ => e (x, 0))ᶜ ⊆ V ∪ (Pp ∪ Pn) := by
    intro x hx
    by_cases hxV : x ∈ V
    · exact .inl hxV
    obtain ⟨q, -, rfl⟩ := not_not.1 hxV
    rcases lt_trichotomy q.2 0 with hq | hq | hq
    · exact .inr (.inr ⟨q, ⟨trivial, hq⟩, rfl⟩)
    · exact absurd ⟨q.1, by rw [← hq]⟩ hx
    · exact .inr (.inl ⟨q, ⟨trivial, hq⟩, rfl⟩)
  have hoff : ∀ q : ℝ × ℝ, q.2 ≠ 0 → e q ∈ (range fun x : ℝ => e (x, 0))ᶜ := fun q hq ⟨x, hx⟩ =>
    hq (hsnd (x, 0) q hx).symm
  have hVU : V ⊆ (range fun x : ℝ => e (x, 0))ᶜ := fun x hx ⟨t, ht⟩ =>
    hx ⟨(t, 0), ⟨trivial, by norm_num⟩, ht⟩
  refine ⟨hV, fun u v hu hv hsub ⟨xu, hxuV, hxu⟩ ⟨xv, hxvV, hxv⟩ => ?_⟩
  by_contra hne
  have hd : ∀ x ∈ V, x ∈ u → x ∉ v := fun x hx h1 h2 => hne ⟨x, hx, h1, h2⟩
  -- the two ends of the band lie in the two parts in some way
  have hside : ∀ Q, Q ⊆ V → IsPreconnected Q → Q ⊆ u ∨ Q ⊆ v := fun Q hQ hQc =>
    hQc.subset_or_subset (u := u ∩ V) (v := v ∩ V) (hu.inter hV) (hv.inter hV)
      (disjoint_left.2 fun x h1 h2 => hd x h1.2 h1.1 h2.1)
      (fun x hx => (hsub (hQ hx)).imp (⟨·, hQ hx⟩) (⟨·, hQ hx⟩)) |>.imp
        (fun h x hx => (h hx).1) fun h x hx => (h hx).1
  have key : ∀ u v : Set M, IsOpen u → IsOpen v → V ⊆ u ∪ v → (∀ x ∈ V, x ∈ u → x ∉ v) →
      (∃ x ∈ V, x ∈ v) → Qp ⊆ u → (Qn ⊆ u ∨ Qn ⊆ v) → False := by
    intro u v hu hv hsub hd hv0 hp hn
    rcases hn with hn | hn
    · obtain ⟨x, hxV, hxv⟩ := hv0
      obtain ⟨y, -, hy, hy'⟩ := h ((u ∩ V) ∪ (Pp ∪ Pn)) (v ∩ V)
        ((hu.inter hV).union (hPp.union hPn))
        (hv.inter hV) (fun y hy => by
          rcases hcov hy with h' | h'
          · exact (hsub h').imp (fun h'' => .inl ⟨h'', h'⟩) (⟨·, h'⟩)
          · exact .inl (.inr h'))
        ⟨e (0, 1), hoff (0, 1) one_ne_zero, .inr (.inl ⟨(0, 1), ⟨trivial, by simp⟩, rfl⟩)⟩
        ⟨x, hVU hxV, hxv, hxV⟩
      rcases hy with hy | hy | hy
      exacts [hd y hy.2 hy.1 hy'.1, hd y hy'.2 (hp (hVPp ⟨hy'.2, hy⟩)) hy'.1,
        hd y hy'.2 (hn (hVPn ⟨hy'.2, hy⟩)) hy'.1]
    · obtain ⟨y, -, hy, hy'⟩ := h ((u ∩ V) ∪ Pp) ((v ∩ V) ∪ Pn) ((hu.inter hV).union hPp)
        ((hv.inter hV).union hPn) (fun y hy => by
          rcases hcov hy with h' | h' | h'
          exacts [(hsub h').imp (fun h'' => .inl ⟨h'', h'⟩) (fun h'' => .inl ⟨h'', h'⟩),
            .inl (.inr h'), .inr (.inr h')])
        ⟨e (0, 1), hoff (0, 1) one_ne_zero, .inr ⟨(0, 1), ⟨trivial, by simp⟩, rfl⟩⟩
        ⟨e (0, -1), hoff _ (by norm_num), .inr ⟨_, ⟨trivial, by norm_num⟩, rfl⟩⟩
      rcases hy with hy | hy <;> rcases hy' with hy' | hy'
      exacts [hd y hy.2 hy.1 hy'.1, hd y hy.2 hy.1 (hn (hVPn ⟨hy.2, hy'⟩)),
        hd y hy'.2 (hp (hVPp ⟨hy'.2, hy⟩)) hy'.1, disjoint_left.1 hP hy hy']
  rcases hside Qp hQpV (hc _ isPreconnected_Ioi) with hp | hp
  · exact key u v hu hv hsub hd ⟨xv, hxvV, hxv⟩ hp (hside Qn hQnV (hc _ isPreconnected_Iio))
  · exact key v u hv hu (union_comm u v ▸ hsub) (fun x hx h1 h2 => hd x hx h2 h1)
      ⟨xu, hxuV, hxu⟩ hp (hside Qn hQnV (hc _ isPreconnected_Iio)).symm

end IsAnnularBand

namespace Band

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] {e : ℝ × ℝ → M}

omit [IsManifold (𝓡 2) ∞ M] in
/-- The twist along a band does not change degrees on the core, and there is a loop on which it
adds them: the cross line, closed up outside the middle strip. -/
theorem exists_loop_degree_twist (he : IsAnnularBand (𝓡 2) e)
    (h : IsPreconnected (range fun x : ℝ => e (x, 0))ᶜ) {f : C(M, M)}
    (hf : ∀ x, f x = twist e 1 x) {c : C(Circle, M)}
    (hc : ∀ t, c (Circle.exp (2 * Real.pi * t)) = e (t, 0)) :
    ∃ γ : C(Circle, M), ∀ g : C(M, Circle),
      Circle.degree (g.comp (f.comp c)) = Circle.degree (g.comp c) ∧
      Circle.degree (g.comp (f.comp γ)) = Circle.degree (g.comp γ) + Circle.degree (g.comp c) := by
  obtain ⟨hVo, hVc⟩ := he.isPreconnected_compl_middle h
  set V := (e '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)))ᶜ
  have hmem : ∀ s : ℝ, s ∉ Icc (-(1 / 2) : ℝ) (1 / 2) → e (0, s) ∈ V := fun s hs ⟨p, hp, hpe⟩ =>
    hs (by simpa [(he.injective_mod p _ hpe).1] using hp.2)
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) M
  obtain ⟨σ, hσ⟩ := (hVo.isConnected_iff_isPathConnected.1
    ⟨⟨_, hmem 1 (fun h => by linarith [h.2])⟩, hVc⟩).joinedIn _ (hmem 1 fun h => h.2.not_gt
        (by norm_num))
    _ (hmem (-1) fun h => h.1.not_gt (by norm_num))
  have hfix : ∀ x ∈ V, f x = x := fun x hx => by
    rw [hf]
    by_cases hxr : x ∈ range e
    · obtain ⟨q, rfl⟩ := hxr
      exact twist_apply_of_notMem_Icc he 1 fun hq => hx ⟨q, ⟨trivial, hq⟩, rfl⟩
    · exact twist_of_notMem hxr 1
  -- the loop
  let φ₀ : ℝ → M := fun u => if u ≤ 1 / 2 then e (0, 4 * u - 1) else σ.extend (2 * u - 1)
  have hφ₀ : Continuous φ₀ := by
    refine (he.contMDiff.continuous.comp (by fun_prop)).if_le
      (σ.continuous_extend.comp (by fun_prop))
      continuous_id continuous_const fun u hu => ?_
    obtain rfl : u = 1 / 2 := hu
    show e (0, 4 * (1 / 2) - 1) = σ.extend (2 * (1 / 2) - 1)
    rw [show (4 * (1 / 2) - 1 : ℝ) = 1 by norm_num, show (2 * (1 / 2) - 1 : ℝ) = 0 by norm_num,
      Path.extend_zero]
  have hφper : Periodic (φ₀ ∘ Int.fract) 1 := fun u => congrArg φ₀ (Int.fract_add_one u)
  have hφc : Continuous (φ₀ ∘ Int.fract) := hφ₀.continuousOn.comp_fract'' (by
    simp only [φ₀]
    norm_num)
  obtain ⟨γ, hγ⟩ := exists_circleLoop hφc hφper
  have hγ' : ∀ u ∈ Icc (0 : ℝ) 1, γ (Circle.exp (2 * Real.pi * u)) = φ₀ u := fun u hu => by
    rw [hγ]
    rcases hu.2.lt_or_eq with h1 | rfl
    · show φ₀ (Int.fract u) = φ₀ u
      rw [Int.fract_eq_self.2 ⟨hu.1, h1⟩]
    · show φ₀ (Int.fract 1) = φ₀ 1
      simp only [φ₀, Int.fract_one]
      norm_num
  refine ⟨γ, fun g => ?_⟩
  obtain ⟨G, ⟨-, hG⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (g.comp ⟨e, he.contMDiff.continuous⟩) (0 : ℝ × ℝ)
    (Circle.exp_surjective (g (e 0))).choose (Circle.exp_surjective (g (e 0))).choose_spec
  have hG' : ∀ q, Circle.exp (G q) = g (e q) := fun q => congrFun hG q
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (F := fun q : ℝ × ℝ => G (q.1 + 1, q.2))
    (G := fun q => G q) (by fun_prop) G.continuous fun q => by rw [hG', hG', he.periodic]
  have hmc : Circle.degree (g.comp c) = m := by
    have h1 := sub_eq_degree_mul (f := g.comp c) (F := fun t => G (t, 0)) (by fun_prop)
      fun t => by simp [hG', hc]
    have h2 := hm (0, 0)
    rw [zero_add] at h2
    have h3 : (Circle.degree (g.comp c) : ℝ) * (2 * Real.pi) = m * (2 * Real.pi) := by linarith
    exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' h3
  refine ⟨?_, ?_⟩
  · have h1 := sub_eq_degree_mul (f := g.comp (f.comp c)) (F := fun t => G (t + step 0, 0))
      (by fun_prop) fun t => by simp [hG', hc, hf, twist_apply he, shear]
    have h2 := hm (step 0, 0)
    rw [zero_add, add_comm 1 (step 0)] at h1
    have h3 : (Circle.degree (g.comp (f.comp c)) : ℝ) * (2 * Real.pi) = m * (2 * Real.pi) := by
      linarith
    rw [hmc]
    exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' h3
  -- the quotient of the two loops
  let k : C(Circle, Circle) := ⟨fun z => g (f (γ z)) * (g (γ z))⁻¹, by fun_prop⟩
  have hsum : g.comp (f.comp γ) = ⟨fun z => k z ^ (1 : ℤ) * g.comp γ z ^ (1 : ℤ),
      ((continuous_zpow 1).comp k.continuous).mul
        ((continuous_zpow 1).comp (g.comp γ).continuous)⟩ := by
    ext z : 1
    simp [k]
  obtain ⟨F, hF⟩ := Circle.exists_lift k
  let F₁ : ℝ → ℝ := fun u => F (2 * Real.pi * u)
  have hF₁ : Continuous F₁ := by fun_prop
  have hlo : F₁ (1 / 2) - F₁ 0 = m * (2 * Real.pi) := by
    rw [sub_eq_sub_of_exp_eq (a := 0) (b := 1 / 2) (by norm_num) hF₁.continuousOn
      (G := fun u => G (step (4 * u - 1), 4 * u - 1) - G (0, 4 * u - 1))
      (by
        have : Continuous step := contDiff_step.continuous
        fun_prop) fun u hu => ?_]
    · have h1 : step (4 * (1 / 2) - 1) = 1 :=
        Real.smoothTransition.one_of_one_le (by norm_num)
      have h0 : step (4 * 0 - 1) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
      have h2 := hm (0, 4 * (1 / 2) - 1)
      rw [zero_add] at h2
      rw [h1, h0, sub_self, sub_zero]
      exact sub_eq_iff_eq_add'.2 h2
    · rw [Circle.exp_sub, hG', hG', div_eq_mul_inv]
      have hu' : γ (Circle.exp (2 * Real.pi * u)) = e (0, 4 * u - 1) :=
        (hγ' u ⟨hu.1, hu.2.trans (by norm_num)⟩).trans (if_pos hu.2)
      show Circle.exp (F _) = _
      rw [hF]
      simp [k, hu', hf, twist_apply he, shear]
  have hhi : F₁ 1 - F₁ (1 / 2) = (fun _ => (0 : ℝ)) (1 : ℝ) - (fun _ => (0 : ℝ)) (1 / 2 : ℝ) :=
    sub_eq_sub_of_exp_eq (by norm_num) hF₁.continuousOn continuousOn_const fun u hu => by
      show Circle.exp (F _) = _
      rw [hF, Circle.exp_zero]
      have hu' : γ (Circle.exp (2 * Real.pi * u)) ∈ V := by
        rw [hγ' u ⟨le_trans (by norm_num) hu.1, hu.2⟩]
        simp only [φ₀]
        split_ifs with hle
        · exact hmem _ fun h => by linarith [h.2, hu.1]
        · rw [Path.extend_apply _ ⟨by linarith [hu.1], by linarith [hu.2]⟩]
          exact hσ _
      simp [k, hfix _ hu']
  have hk : Circle.degree k = m := by
    have h1 := sub_eq_degree_mul (f := k) hF₁ fun t => hF _
    have h3 : (Circle.degree k : ℝ) * (2 * Real.pi) = m * (2 * Real.pi) := by
      simp only [sub_self] at hhi
      linarith
    exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' h3
  rw [hsum, Circle.degree_zpow_mul_zpow, hk, hmc]
  ring

end Band

/-- A function with nonvanishing derivative at a zero takes the sign of the derivative just after
it and the other sign just before. -/
private theorem exists_sides_of_hasDerivAt {θ : ℝ → ℝ} {t d : ℝ} (hd : HasDerivAt θ d t)
    (hd0 : d ≠ 0) (h0 : θ t = 0) {ε : ℝ} (hε : 0 < ε) :
    (∃ u ∈ Ioo t (t + ε), 0 < d * θ u) ∧ ∃ w ∈ Ioo (t - ε) t, d * θ w < 0 := by
  have hev : ∀ᶠ u in 𝓝[≠] t, 0 < d * slope θ t u :=
    ((hasDerivAt_iff_tendsto_slope.1 hd).const_mul d).eventually
      (lt_mem_nhds (mul_self_pos.2 hd0))
  constructor
  · obtain ⟨u, hu, hu'⟩ := ((hev.filter_mono (nhdsGT_le_nhdsNE _)).and
      (Ioo_mem_nhdsGT (lt_add_of_pos_right t hε))).exists
    refine ⟨u, hu', ?_⟩
    rw [slope_def_field, h0, sub_zero, ← mul_div_assoc] at hu
    exact (div_pos_iff_of_pos_right (sub_pos.2 hu'.1)).1 hu
  · obtain ⟨w, hw, hw'⟩ := ((hev.filter_mono (nhdsLT_le_nhdsNE _)).and
      (Ioo_mem_nhdsLT (sub_lt_self t hε))).exists
    refine ⟨w, hw', ?_⟩
    rw [slope_def_field, h0, sub_zero, ← mul_div_assoc] at hw
    rcases div_pos_iff.1 hw with h | h
    · linarith [h.2, hw'.2]
    · exact h.1

namespace SimpleClosedCurve

/-- A curve which crosses the first circle factor of a product once winds once around the
second. -/
theorem degree_snd_eq_one_or_neg_one
    {a b : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) (Circle × Circle)}
    (ha : ∀ t, a t = (Circle.exp (2 * Real.pi * t), 1)) (hab : a.IsTransverse b)
    (h1 : (a.range ∩ b.range).ncard = 1) {c : C(Circle, Circle × Circle)}
    (hc : ∀ t, c (Circle.exp (2 * Real.pi * t)) = b t) :
    Circle.degree (ContinuousMap.snd.comp c) = 1 ∨
      Circle.degree (ContinuousMap.snd.comp c) = -1 := by
  obtain ⟨p, hp⟩ := ncard_eq_one.1 h1
  obtain ⟨⟨s₀, hs₀⟩, t₀, ht₀⟩ : p ∈ a.range ∩ b.range := hp ▸ rfl
  let β : ℝ → Circle := fun t => (b t).2
  have hβc : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ β := contMDiff_snd.comp b.contMDiff_toFun
  have hβ1 : ∀ t, β t = 1 → ∃ n : ℤ, t = t₀ + n := fun t ht => by
    obtain ⟨s, hs⟩ := Circle.exp_surjective (b t).1
    have hmem : b t ∈ a.range := ⟨s / (2 * Real.pi), by
      show a _ = _
      rw [ha, mul_div_cancel₀ _ Real.two_pi_pos.ne', hs, ← ht]⟩
    have hbp : b t = p := hp.subset ⟨hmem, t, rfl⟩
    exact b.injective_mod t₀ t (ht₀.trans hbp.symm)
  have hβ0 : β t₀ = 1 := by
    show (b.toFun t₀).2 = 1
    rw [ht₀, ← hs₀, show a.toFun s₀ = _ from ha s₀]
  obtain ⟨θ, ⟨hθ0, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨β, hβc.continuous⟩ t₀ (0 : ℝ) (by simp [hβ0])
  have hθ' : ∀ t, Circle.exp (θ t) = β t := fun t => congrFun hθ t
  have hθd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) θ t₀ :=
    ((TQFT.isLocalDiffeomorph_circleExp (θ t₀)).contMDiffAt_of_comp_o θ.continuous.continuousAt
      ((hβc t₀).congr_of_eventuallyEq (.of_forall hθ'))).mdifferentiableAt (by simp)
  have hd : HasDerivAt θ (deriv θ t₀) t₀ :=
    (mdifferentiableAt_iff_differentiableAt.1 hθd).hasDerivAt
  have hd0 : deriv θ t₀ ≠ 0 := fun h0 => by
    have hv : (b.velocity t₀).2 = 0 := by
      have h : mfderiv 𝓘(ℝ) (𝓡 1) β t₀ (1 : ℝ) = 0 := by
        rw [show β = Circle.exp ∘ θ from funext fun t => (hθ' t).symm, mfderiv_comp t₀
          (contMDiff_circleExp.mdifferentiableAt (n := ∞) (by simp)) hθd, mfderiv_eq_fderiv]
        show mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp (θ t₀) (fderiv ℝ θ t₀ 1) = 0
        rw [fderiv_apply_one_eq_deriv, h0]
        exact map_zero _
      show (mfderiv 𝓘(ℝ) ((𝓡 1).prod (𝓡 1)) (fun t => ((b t).1, (b t).2)) t₀ (1 : ℝ) :
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)).2 = 0
      exact (congrArg (fun l : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
        (l 1).2) (MDifferentiableAt.mfderiv_prod (f := fun t => (b t).1) (g := β)
          ((contMDiff_fst.comp b.contMDiff_toFun).mdifferentiableAt (by simp))
          (hβc.mdifferentiableAt (by simp)))).trans h
    have hva : (a.velocity s₀).2 = 0 := by
      show (mfderiv 𝓘(ℝ) ((𝓡 1).prod (𝓡 1)) a.toFun s₀ (1 : ℝ) :
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)).2 = 0
      rw [show a.toFun = fun t => (Circle.exp (2 * Real.pi * t), (1 : Circle)) from funext ha]
      exact (congrArg (fun l : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
        (l 1).2) (MDifferentiableAt.mfderiv_prod
          (f := fun t => Circle.exp (2 * Real.pi * t)) (g := fun _ : ℝ => (1 : Circle))
          ((contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff).mdifferentiableAt
            (n := ∞) (by simp)) mdifferentiableAt_const)).trans
        (congrArg (fun l : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) => l 1) mfderiv_const)
    have htop := hab s₀ t₀ (hs₀.trans ht₀.symm)
    obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.1 (htop.symm ▸ Submodule.mem_top
      (x := ((0 : EuclideanSpace ℝ (Fin 1)), EuclideanSpace.single (0 : Fin 1) (1 : ℝ))))
    have := congrArg (fun w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) => w.2 0) hxy
    simp [hva, hv] at this
  obtain ⟨k, hk⟩ := Circle.exists_int_of_exp_eq (F := fun t : ℝ => θ (t + 1))
    (G := fun t => θ t) (by fun_prop) θ.continuous fun t => by
      rw [hθ', hθ']
      exact congrArg Prod.snd (b.periodic t)
  have hdeg : Circle.degree (ContinuousMap.snd.comp c) = k := by
    have h1 := sub_eq_degree_mul (f := ContinuousMap.snd.comp c) θ.continuous fun t => by
      rw [hθ']
      simp [β, hc]
    have h2 := hk 0
    rw [zero_add] at h2
    have h3 : (Circle.degree (ContinuousMap.snd.comp c) : ℝ) * (2 * Real.pi) =
        k * (2 * Real.pi) := by linarith
    exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' h3
  have havoid : ∀ t ∈ Ioo t₀ (t₀ + 1), ∀ n : ℤ, θ t ≠ n * (2 * Real.pi) := fun t ht n hn => by
    obtain ⟨j, rfl⟩ := hβ1 t (by rw [← hθ' t, hn, Circle.exp_int_mul_two_pi])
    have h1 : (0 : ℝ) < j := by linarith [ht.1]
    have h2 : (j : ℝ) < 1 := by linarith [ht.2]
    exact absurd (show (0 : ℤ) < j ∧ j < 1 from ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩)
      (by omega)
  have hend : θ (t₀ + 1) = k * (2 * Real.pi) := by rw [hk t₀, hθ0, zero_add]
  have hcont := θ.continuous.continuousOn (s := Icc t₀ (t₀ + 1))
  rw [hdeg]
  by_contra! hne
  rcases (show 2 ≤ k ∨ k = 0 ∨ k ≤ -2 by omega) with h | h | h
  · have h' : (2 : ℝ) ≤ k := by exact_mod_cast h
    obtain ⟨t, ht, htv⟩ := intermediate_value_Ioo (by linarith) hcont
      (show 2 * Real.pi ∈ Ioo (θ t₀) (θ (t₀ + 1)) by
        rw [hθ0, hend]; exact ⟨Real.two_pi_pos, by nlinarith [Real.two_pi_pos]⟩)
    exact havoid t ht 1 (by simpa using htv)
  · -- no winding would make the crossing a touching
    obtain ⟨⟨u, hu, hu'⟩, w, hw, hw'⟩ :=
      exists_sides_of_hasDerivAt hd hd0 hθ0 (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← show θ (w + 1) = θ w by simpa [h] using hk w] at hw'
    obtain ⟨t, ht, htv⟩ := intermediate_value_Ioo' (by linarith [hu.2, hw.1] : u ≤ w + 1)
      ((continuous_const.mul θ.continuous).continuousOn (s := Icc u (w + 1)))
      (show (0 : ℝ) ∈ Ioo (deriv θ t₀ * θ (w + 1)) (deriv θ t₀ * θ u) from ⟨hw', hu'⟩)
    exact havoid t ⟨hu.1.trans ht.1, ht.2.trans (add_lt_add_of_lt_of_le hw.2 (by norm_num))⟩ 0
      (by simpa using (mul_eq_zero.1 htv).resolve_left hd0)
  · have h' : (k : ℝ) ≤ -2 := by exact_mod_cast h
    obtain ⟨t, ht, htv⟩ := intermediate_value_Ioo' (le_add_of_nonneg_right zero_le_one) hcont
      (show -(2 * Real.pi) ∈ Ioo (θ (t₀ + 1)) (θ t₀) by
        rw [hθ0, hend]; exact ⟨by nlinarith [Real.two_pi_pos], neg_lt_zero.2 Real.two_pi_pos⟩)
    exact havoid t ht (-1) (by simpa using htv)

end SimpleClosedCurve

/-- The reflection of the product of two circles in the first factor reverses orientation at its
fixed point `1`. -/
private theorem det_mfderiv_prod_inv :
    LinearMap.det (M := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (differential ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1))
        (fun w : Circle × Circle => (w.1, w.2⁻¹)) (1, 1)).toLinearMap = -1 := by
  set L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0
  have hL : Surjective L :=
    ((TQFT.isLocalDiffeomorph_circleExp 0).mfderivToContinuousLinearEquiv (by simp)).surjective
  have hinv : MDifferentiable (𝓡 1) (𝓡 1) (fun w : Circle => w⁻¹) :=
    (contMDiff_inv (𝓡 1) ∞).mdifferentiable (by simp)
  set D : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mfderiv (𝓡 1) (𝓡 1) (fun w : Circle => w⁻¹) 1
  have hexp : MDifferentiable 𝓘(ℝ) (𝓡 1) Circle.exp :=
    contMDiff_circleExp.mdifferentiable (n := ∞) (by simp)
  have hD : ∀ v, D v = -v := fun v => by
    obtain ⟨t, rfl⟩ := hL v
    have h1 := mfderiv_comp (0 : ℝ) (hinv (Circle.exp 0)) (hexp 0)
    rw [show (fun w : Circle => w⁻¹) ∘ Circle.exp = Circle.exp ∘ fun s : ℝ => -s from
      funext fun s => (Circle.exp_neg s).symm, mfderiv_comp (0 : ℝ) (hexp _)
      differentiable_neg.differentiableAt.mdifferentiableAt] at h1
    have hneg : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ => -s) 0 t = -t := by
      exact congrArg (fun l : ℝ →L[ℝ] ℝ => l t)
        ((hasFDerivAt_id (0 : ℝ)).neg.hasMFDerivAt).mfderiv
    have h2 : mfderiv (𝓡 1) (𝓡 1) (fun w : Circle => w⁻¹) (Circle.exp 0) (L t) =
        mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp (-0) (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ => -s) 0 t) :=
      (congrArg (fun l => l t) h1).symm
    rw [hneg, neg_zero, Circle.exp_zero] at h2
    exact h2.trans (map_neg L t)
  have hd : differential ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1))
      (fun w : Circle × Circle => (w.1, w.2⁻¹)) (1, 1) =
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).prodMap D := by
    show mfderiv _ _ _ _ = _
    rw [show (fun w : Circle × Circle => (w.1, w.2⁻¹)) =
      Prod.map (id : Circle → Circle) (fun w : Circle => w⁻¹) from rfl,
      mfderiv_prodMap mdifferentiableAt_id (hinv _), mfderiv_id]
    rfl
  rw [hd]
  show LinearMap.det
    ((LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)).prodMap
      D.toLinearMap) = -1
  rw [LinearMap.det_prodMap, LinearMap.det_id,
    show D.toLinearMap = (-1 : ℝ) • LinearMap.id from LinearMap.ext fun v => by simp [hD v],
    LinearMap.det_smul]
  simp

/-- A diffeomorphism of a torus homotopic to the identity is smoothly isotopic to it. -/
theorem isSmoothlyIsotopicToId_of_homotopic_torus {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    (ψ : M ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle)) (f : M ≃ₜ M)
    (hf : f ∈ diffeomorphismGroup (𝓡 2) M)
    (h : ((ψ.toHomeomorph.symm.trans f).trans ψ.toHomeomorph : C(Circle × Circle,
      Circle × Circle)).Homotopic (ContinuousMap.id _)) :
    IsSmoothlyIsotopicToId (𝓡 2) ∅ f := by
  obtain ⟨e₀⟩ := exists_diffeomorph_surface_one
  let e : M ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ HandlebodyProfile.Surface 1 := ψ.trans e₀
  let f' : HandlebodyProfile.Surface 1 ≃ₜ HandlebodyProfile.Surface 1 :=
    (e.symm.toHomeomorph.trans f).trans e.toHomeomorph
  have hf' : f' ∈ diffeomorphismGroup (𝓡 2) (HandlebodyProfile.Surface 1) :=
    ⟨e.contMDiff.comp (hf.1.comp e.symm.contMDiff), e.contMDiff.comp (hf.2.comp e.symm.contMDiff)⟩
  have hom : (f' : C(HandlebodyProfile.Surface 1, HandlebodyProfile.Surface 1)).Homotopic
      (ContinuousMap.id _) := by
    have := ((ContinuousMap.Homotopic.refl
      (⟨e₀, e₀.continuous⟩ : C(Circle × Circle, HandlebodyProfile.Surface 1))).comp h).comp
      (ContinuousMap.Homotopic.refl
        (⟨e₀.symm, e₀.symm.continuous⟩ : C(HandlebodyProfile.Surface 1, Circle × Circle)))
    convert this using 1 <;> ext1 y <;> simp [f', e]
  let x : HandlebodyProfile.Surface 1 := e₀ 1
  obtain ⟨q, hq⟩ := exists_mulEquiv_of_homotopic hom (x := x) rfl rfl
  have hfix : ∀ a, FundamentalGroup.fundamentalGroupMulEquivOfPath q
      (FundamentalGroup.map (f' : C(HandlebodyProfile.Surface 1, HandlebodyProfile.Surface 1)) x
        a) = a := fun a => by
    have hm : ∀ F : C(HandlebodyProfile.Surface 1, HandlebodyProfile.Surface 1),
        FundamentalGroup.mapOfEq F (rfl : F x = F x) a = FundamentalGroup.map F x a := fun F =>
      (FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)
    have := hq a
    rw [hm, hm] at this
    exact this.trans (fundamentalGroup_map_id a)
  obtain ⟨F, G, hF, hG, hGF, hFG, -, h0, h1⟩ :=
    Baer.isSmoothlyIsotopicToId_of_inner le_rfl f' hf' q hfix
  refine ⟨fun p => e.symm (F (p.1, e p.2)), fun p => e.symm (G (p.1, e p.2)),
    e.symm.contMDiff.comp (hF.comp (contMDiff_fst.prodMk (e.contMDiff.comp contMDiff_snd))),
    e.symm.contMDiff.comp (hG.comp (contMDiff_fst.prodMk (e.contMDiff.comp contMDiff_snd))),
    fun t y => by simp [hGF], fun t y => by simp [hFG], fun t p hp => hp.elim,
    fun y => by simp [h0], fun y => by simp [h1, f']⟩

/-- An integer matrix fixing `(1, 0)` and adding it to a vector is unipotent with corner `±1`. -/
private theorem eq_upper_of_mulVec {A : Matrix (Fin 2) (Fin 2) ℤ} {c : Fin 2 → ℤ}
    (h1 : A.mulVec ![1, 0] = ![1, 0]) (h2 : A.mulVec c = c + ![1, 0]) :
    A = !![1, 1; 0, 1] ∨ A = !![1, -1; 0, 1] := by
  have e00 := congrFun h1 0
  have e10 := congrFun h1 1
  have e0 := congrFun h2 0
  have e1 := congrFun h2 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e00 e10 e0 e1
  rw [e00] at e0
  rw [e10] at e1
  have h3 : A 0 1 * c 1 = 1 := by linarith
  have h4 : A 1 1 = 1 := by
    have hc : c 1 ≠ 0 := fun h => by simp [h] at h3
    exact mul_right_cancel₀ hc (by linarith)
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h3 with h | h
  · exact .inl (by ext i j; fin_cases i <;> fin_cases j <;> simp [e00, e10, h4, h])
  · exact .inr (by ext i j; fin_cases i <;> fin_cases j <;> simp [e00, e10, h4, h])

/-- An integer matrix fixing `(0, q)`, `q = ±1`, and adding it to a vector is unipotent with lower
corner `±1`. -/
private theorem eq_lower_of_mulVec {A : Matrix (Fin 2) (Fin 2) ℤ} {c : Fin 2 → ℤ} {q : ℤ}
    (hq : q = 1 ∨ q = -1) (h1 : A.mulVec ![0, q] = ![0, q]) (h2 : A.mulVec c = c + ![0, q]) :
    A = !![1, 0; 1, 1] ∨ A = !![1, 0; -1, 1] := by
  have e01 := congrFun h1 0
  have e11 := congrFun h1 1
  have e0 := congrFun h2 0
  have e1 := congrFun h2 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e01 e11 e0 e1
  have hq0 : q ≠ 0 := by omega
  have h01 : A 0 1 = 0 := e01.resolve_right hq0
  have h11 : A 1 1 = 1 := mul_right_cancel₀ hq0 (by linarith)
  rw [h01] at e0
  rw [h11] at e1
  have h3 : A 1 0 * (c 0 * q) = 1 := by
    have : A 1 0 * c 0 = q := by linarith
    rcases hq with rfl | rfl <;> linarith
  have h00 : A 0 0 = 1 := by
    have hc : c 0 ≠ 0 := fun h => by simp [h] at h3
    exact mul_right_cancel₀ hc (by linarith)
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h3 with h | h
  · exact .inl (by ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h11, h])
  · exact .inr (by ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h11, h])

open ModularGroup in
/-- A subgroup of `SL(2, ℤ)` containing the two unipotent matrices, or their inverses, is
everything. -/
private theorem eq_top_of_unipotents {K : Subgroup SL(2, ℤ)} (hT : T ∈ K)
    (hL : S * T⁻¹ * S⁻¹ ∈ K) : K = ⊤ := by
  have hS : S ∈ K := by
    have h : S = T⁻¹ * (S * T⁻¹ * S⁻¹) * T⁻¹ := by decide
    rw [h]
    exact K.mul_mem (K.mul_mem (K.inv_mem hT) hL) (K.inv_mem hT)
  rw [eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
  rintro x (rfl | rfl)
  exacts [hS, hT]

namespace MappingClassGroup

open ModularGroup in
/-- The twists along bands of two curves of a torus which cross once generate its mapping class
group. The sense of either band does not matter. -/
theorem closure_twistClass_eq_top_of_genus_one {X : ClosedOrientedManifold 2}
    (hT : IsSurfaceOfType 1 0 X.carrier) {a b : SimpleClosedCurve (𝓡 2) X.carrier}
    (hab : a.IsTransverse b) (h1 : (a.range ∩ b.range).ncard = 1)
    {ea eb : ℝ × ℝ → X.carrier} (hea : IsAnnularBand (𝓡 2) ea) (heb : IsAnnularBand (𝓡 2) eb)
    (hca : ∀ t, ea (t, 0) = a t) (hcb : ∀ t, eb (t, 0) = b t) :
    Subgroup.closure {Band.twistClass X.orientation hea 1,
      Band.twistClass X.orientation heb 1} = ⊤ := by
  have := hT.connectedSpace
  have hconn : ∀ (x y : SimpleClosedCurve (𝓡 2) X.carrier), x.IsTransverse y →
      (x.range ∩ y.range).ncard = 1 → IsPreconnected x.rangeᶜ := fun x y hxy h => by
    have := isPreconnected_diff_of_odd X.orientation isOpen_univ isPreconnected_univ
      (subset_univ x.range) (subset_univ y.range) hxy (by rw [h]; exact odd_one)
    rwa [← compl_eq_univ_sdiff] at this
  have hac : IsPreconnected a.rangeᶜ := hconn a b hab h1
  have hbc : IsPreconnected b.rangeᶜ := hconn b a hab.symm (by rw [inter_comm]; exact h1)
  have hne : a.rangeᶜ.Nonempty := ⟨ea (0, 1), fun ⟨t, ht⟩ =>
    one_ne_zero (hea.injective_mod (0, 1) (t, 0) (by rw [hca]; exact ht.symm)).1⟩
  obtain ⟨ψ, hψ⟩ := SimpleClosedCurve.exists_diffeomorph_prod_circle hT a ⟨hne, hac⟩
  let Ψ : C(X.carrier, Circle × Circle) := ⟨ψ, ψ.continuous⟩
  obtain ⟨ca, hca'⟩ := exists_circleLoop a.contMDiff_toFun.continuous a.periodic
  obtain ⟨cb, hcb'⟩ := exists_circleLoop b.contMDiff_toFun.continuous b.periodic
  have hva : Torus.loopClass (Ψ.comp ca) = ![1, 0] := by
    rw [show Ψ.comp ca = Torus.loopFst from ContinuousMap.ext fun z => by
      obtain ⟨s, rfl⟩ := Circle.exp_surjective z
      rw [← mul_div_cancel₀ s Real.two_pi_pos.ne']
      show ψ (ca _) = _
      rw [hca', hψ]
      rfl, Torus.loopClass_loopFst]
  set p := Torus.loopClass (Ψ.comp cb) 0
  set q := Torus.loopClass (Ψ.comp cb) 1
  have hq : q = 1 ∨ q = -1 :=
    SimpleClosedCurve.degree_snd_eq_one_or_neg_one (a := a.mapDiffeomorph ψ)
      (b := b.mapDiffeomorph ψ) hψ (hab.mapDiffeomorph ψ)
      (by rw [SimpleClosedCurve.range_mapDiffeomorph, SimpleClosedCurve.range_mapDiffeomorph,
        ← image_inter (f := ⇑ψ) ψ.injective, ncard_image_of_injective (f := ⇑ψ) _ ψ.injective, h1])
      (c := Ψ.comp cb) fun t => congrArg ψ (hcb' t)
  have hvb : Torus.loopClass (Ψ.comp cb) = ![p, q] := by
    ext i; fin_cases i <;> rfl
  -- the matrices of the diffeomorphisms
  let G := markedDiffeomorphismGroup X.orientation (∅ : Set X.carrier)
  let cj : G → C(Circle × Circle, Circle × Circle) := fun f =>
    ((ψ.toHomeomorph.symm.trans (f : X.carrier ≃ₜ X.carrier)).trans ψ.toHomeomorph : _)
  have hcj : ∀ f g : G, cj (f * g) = (cj f).comp (cj g) := fun f g => by
    ext1 x
    simp [cj]
  have hcj1 : cj 1 = ContinuousMap.id _ := by
    ext1 x
    simp [cj]
  have hex : ∀ f : G, ∃ A, (cj f).Homotopic (Torus.monomialMap A) := fun f =>
    (Torus.exists_homotopic_monomialMap (cj f)).imp fun A h => h.1
  choose χ₀ hχ₀ using hex
  let χ : G →* Matrix (Fin 2) (Fin 2) ℤ :=
    { toFun := χ₀
      map_one' := Torus.monomialMap_homotopic_iff.1 <| (hχ₀ 1).symm.trans <| by
        rw [hcj1, Torus.monomialMap_one]
      map_mul' := fun f g => Torus.monomialMap_homotopic_iff.1 <| (hχ₀ (f * g)).symm.trans <| by
        rw [hcj, Torus.monomialMap_mul]
        exact (hχ₀ f).comp (hχ₀ g) }
  have hχ : ∀ f : G, (cj f).Homotopic (Torus.monomialMap (χ f)) := hχ₀
  have hact : ∀ (f : G) (γ : C(Circle, X.carrier)),
      (χ f).mulVec (Torus.loopClass (Ψ.comp γ)) =
        Torus.loopClass (Ψ.comp (ContinuousMap.comp (f : X.carrier ≃ₜ X.carrier) γ)) := by
    intro f γ
    rw [← Torus.loopClass_comp_of_homotopic (hχ f)]
    congr 1
    ext1 z
    simp [cj, Ψ]
  let K := (Subgroup.closure {Band.twistClass X.orientation hea 1,
    Band.twistClass X.orientation heb 1}).comap (MappingClassGroup.mk X.orientation ∅)
  -- the matrices of the two twists
  have htw : ∀ {e : ℝ × ℝ → X.carrier} (he : IsAnnularBand (𝓡 2) e)
      {γ₀ : SimpleClosedCurve (𝓡 2) X.carrier} (_ : IsPreconnected γ₀.rangeᶜ)
      (_ : ∀ t, e (t, 0) = γ₀ t) {c₀ : C(Circle, X.carrier)}
      (_ : ∀ t, c₀ (Circle.exp (2 * Real.pi * t)) = γ₀ t), ∃ c,
      (χ (Band.twistDiffeo X.orientation he 1)).mulVec (Torus.loopClass (Ψ.comp c₀)) =
        Torus.loopClass (Ψ.comp c₀) ∧
      (χ (Band.twistDiffeo X.orientation he 1)).mulVec c = c + Torus.loopClass (Ψ.comp c₀) := by
    intro e he γ₀ hγ₀ hcore c₀ hc₀
    obtain ⟨γ, hγ⟩ := Band.exists_loop_degree_twist he (e := e)
      (by rwa [show (fun x : ℝ => e (x, 0)) = γ₀.toFun from funext hcore])
      (f := ((Band.twistDiffeo X.orientation he 1 : X.carrier ≃ₜ X.carrier) :
        C(X.carrier, X.carrier))) (fun x => rfl) (c := c₀) fun t => (hc₀ t).trans (hcore t).symm
    refine ⟨Torus.loopClass (Ψ.comp γ), ?_, ?_⟩ <;> rw [hact] <;> ext i <;> fin_cases i
    · exact (hγ (ContinuousMap.fst.comp Ψ)).1
    · exact (hγ (ContinuousMap.snd.comp Ψ)).1
    · exact (hγ (ContinuousMap.fst.comp Ψ)).2
    · exact (hγ (ContinuousMap.snd.comp Ψ)).2
  let L : Subgroup SL(2, ℤ) := (K.map χ.toHomUnits).comap Matrix.SpecialLinearGroup.toGL
  have hmemL : ∀ (g : SL(2, ℤ)) (w : G), w ∈ K → (χ w : Matrix (Fin 2) (Fin 2) ℤ) = g → g ∈ L :=
    fun g w hw h => ⟨w, hw, Units.ext h⟩
  have hUpper : T ∈ L := by
    obtain ⟨c, he1, he2⟩ := htw hea hac hca hca'
    rw [hva] at he1 he2
    have hK : Band.twistDiffeo X.orientation hea 1 ∈ K := Subgroup.subset_closure (.inl rfl)
    rcases eq_upper_of_mulVec he1 he2 with h | h
    · exact hmemL _ _ hK (h.trans coe_T.symm)
    · exact inv_mem_iff.1 (hmemL _ _ hK (h.trans (by decide)))
  have hLower : S * T⁻¹ * S⁻¹ ∈ L := by
    obtain ⟨w, hw, hwT⟩ := Subgroup.zpow_mem L hUpper (-(p * q))
    have hw' : χ w = !![1, -(p * q); 0, 1] := (congrArg Units.val hwT).trans (coe_T_zpow _)
    obtain ⟨c, he1, he2⟩ := htw heb hbc hcb hcb'
    rw [hvb] at he1 he2
    set t := Band.twistDiffeo X.orientation heb 1
    have hK : w * t * w⁻¹ ∈ K := K.mul_mem (K.mul_mem hw (Subgroup.subset_closure (.inr rfl)))
      (K.inv_mem hw)
    have hinv : χ w⁻¹ * χ w = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have hv : (χ w).mulVec ![p, q] = ![0, q] := by
      rw [hw']
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rcases hq with h | h <;> rw [h] <;> ring
    have hconj : ∀ x y : Fin 2 → ℤ, (χ t).mulVec x = y →
        (χ (w * t * w⁻¹)).mulVec ((χ w).mulVec x) = (χ w).mulVec y := fun x y hxy => by
      rw [map_mul, map_mul, Matrix.mulVec_mulVec, mul_assoc, hinv, mul_one, ← hxy,
        Matrix.mulVec_mulVec]
    have f1 := hconj _ _ he1
    have f2 := hconj _ _ he2
    rw [Matrix.mulVec_add, hv] at f2
    rw [hv] at f1
    rcases eq_lower_of_mulVec hq f1 f2 with h | h
    · exact hmemL _ _ hK (h.trans (by decide))
    · exact inv_mem_iff.1 (hmemL _ _ hK (h.trans (by decide)))
  have hall : ∀ g : SL(2, ℤ), ∃ w ∈ K, χ w = g := fun g => by
    obtain ⟨w, hw, hwg⟩ : g ∈ L := (eq_top_of_unipotents hUpper hLower) ▸ Subgroup.mem_top g
    exact ⟨w, hw, congrArg Units.val hwg⟩
  -- an orientation preserving diffeomorphism has determinant one
  have hdet : ∀ f : G, (χ f).det = 1 := by
    intro f
    have hu : IsUnit (χ f).det := (Matrix.isUnit_iff_isUnit_det _).1
      (χ.toHomUnits f).isUnit
    refine (Int.isUnit_iff.1 hu).resolve_right fun hneg => ?_
    let J : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]
    have hJ : J * J = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
    obtain ⟨w, -, hw⟩ := hall ⟨χ f * J, by simp [hneg, J, Matrix.det_fin_two]⟩
    -- `f⁻¹ w` is homotopic to the reflection
    have hg : χ (f⁻¹ * w) = J := by
      rw [map_mul, hw, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    let R₀ : (Circle × Circle) ≃ₜ (Circle × Circle) :=
      (Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle)
    let r : X.carrier ≃ₜ X.carrier := (ψ.toHomeomorph.trans R₀).trans ψ.toHomeomorph.symm
    have hR₀ : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞
        fun w : Circle × Circle => (w.1, w.2⁻¹) :=
      contMDiff_fst.prodMk ((contMDiff_inv (𝓡 1) ∞).comp contMDiff_snd)
    have hr : r ∈ diffeomorphismGroup (𝓡 2) X.carrier :=
      ⟨ψ.symm.contMDiff.comp (hR₀.comp ψ.contMDiff),
        ψ.symm.contMDiff.comp (hR₀.comp ψ.contMDiff)⟩
    have hiso : IsSmoothlyIsotopicToId (𝓡 2) ∅
        (((f⁻¹ * w : G) : X.carrier ≃ₜ X.carrier) * r : X.carrier ≃ₜ X.carrier) := by
      refine isSmoothlyIsotopicToId_of_homotopic_torus ψ _ (mul_mem (f⁻¹ * w).2.1 hr) ?_
      have h := (hχ (f⁻¹ * w)).comp (ContinuousMap.Homotopic.refl (Torus.monomialMap J))
      rw [hg, ← Torus.monomialMap_mul, hJ, Torus.monomialMap_one] at h
      convert h using 1
      ext1 x
      simp [cj, r, R₀, J, Torus.monomialMap_apply, Prod.map]
    have h' := hiso.isOrientationPreserving X.orientation
    -- so the reflection would preserve orientation
    have hrp : IsOrientationPreserving X.orientation X.orientation r := by
      have := ((f⁻¹ * w)⁻¹).2.2.1.comp h' (((f⁻¹ * w)⁻¹).2.1.1.mdifferentiable (by simp))
        ((mul_mem (f⁻¹ * w).2.1 hr).1.mdifferentiable (by simp))
      convert this using 1
      ext y
      simp
    let x := ψ.symm (1, 1)
    have hrx : r x = x := by simp [r, R₀, x]
    have hpos := hrp x
    rw [hrx, preservesOrientation_self_iff_det_pos] at hpos
    let D : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (ψ.symm.mfderivToContinuousLinearEquiv (by simp) ((1, 1) : Circle × Circle)).toLinearEquiv
    have hconj : (differential (𝓡 2) (𝓡 2) r x).toLinearMap =
        D.toLinearMap ∘ₗ (differential ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1))
          (fun w : Circle × Circle => (w.1, w.2⁻¹)) (1, 1)).toLinearMap ∘ₗ
          D.symm.toLinearMap := by
      refine LinearMap.ext fun v => ?_
      obtain ⟨u, rfl⟩ := D.surjective v
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, D.symm_apply_apply]
      have hcomm : r ∘ ψ.symm = ψ.symm ∘ fun w : Circle × Circle => (w.1, w.2⁻¹) := by
        funext y
        simp [r, R₀, Prod.map]
      have h2 := mfderiv_comp ((1, 1) : Circle × Circle) (hr.1.mdifferentiable (by simp) _)
        (ψ.symm.contMDiff.mdifferentiable (by simp) _)
      rw [hcomm, mfderiv_comp ((1, 1) : Circle × Circle)
        (ψ.symm.contMDiff.mdifferentiable (by simp) _) (hR₀.mdifferentiable (by simp) _)] at h2
      exact (congrArg (fun l => l u) h2).symm.trans (by
        rw [show ((1 : Circle), ((1 : Circle))⁻¹) = ((1, 1) : Circle × Circle) by simp]
        )
    rw [hconj, LinearMap.det_conj, det_mfderiv_prod_inv] at hpos
    exact hpos.not_ge (by norm_num)
  refine eq_top_iff.2 fun φ _ => ?_
  obtain ⟨f, rfl⟩ := MappingClassGroup.mk_surjective X.orientation ∅ φ
  obtain ⟨w, hw, hwf⟩ := hall ⟨χ f, hdet f⟩
  have hiso : IsSmoothlyIsotopicToId (𝓡 2) ∅ ((w⁻¹ * f : G) : X.carrier ≃ₜ X.carrier) := by
    refine isSmoothlyIsotopicToId_of_homotopic_torus ψ _ (w⁻¹ * f).2.1 ?_
    have h := hχ (w⁻¹ * f)
    have h' : χ (w⁻¹ * f) = 1 := by
      rw [map_mul, show χ f = χ w from hwf.symm, ← map_mul, inv_mul_cancel, map_one]
    rwa [h', Torus.monomialMap_one] at h
  rw [show MappingClassGroup.mk X.orientation ∅ f = MappingClassGroup.mk X.orientation ∅ w by
    symm
    exact MappingClassGroup.mk_eq_mk_iff.2 hiso]
  exact hw

end MappingClassGroup

end Canon

end
