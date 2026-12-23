/-
The angular shear of a simple family of curves at a marked point of the boundary.
-/
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Regular.EndChart
import Canon.Lemmas.MarkedSurface.PlanarImplant
import Canon.Lemmas.MarkedSurface.StrandShear
import Canon.Other.Proofs.Lemmas.Topology.InverseOn

/-!
# The shear at a marked point

A finite family of simple curves, disjoint away from the marked points, is changed near one
marked point of the boundary by an isotopy of the surface which, in centred coordinates, keeps
the distance to the point and the order of the angles, and moves the ends there to distinct
directions which are not tangent to the boundary.

## Main definitions and results

* `Canon.MarkedSurface.IsSimpleFamily`: disjoint simple curves.
* `Canon.MarkedSurface.IsShearAt`: what the isotopy does.
* `Canon.MarkedSurface.exists_isShearAt`: its existence.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology Real

namespace Canon.MarkedSurface

open _root_.MarkedSurface (polarPoint upperAngle halfPlane shearCutoff)
open _root_.Skein.MullerSkein.IsQuantumBracelet (IsPositivePair)

variable {S : MarkedSurface} {k : ℕ}

variable (S) in
/-- Simple curves which are disjoint away from the marked points. -/
structure IsSimpleFamily (a : Fin k → Bool) (γ : Fin k → ℝ → S.carrier) : Prop where
  /-- Each curve is simple. -/
  curve : ∀ i, IsSimpleCurve S (a i) (γ i)
  /-- Two curves have no common inner point. -/
  disjoint : ∀ i j, ∀ s ∈ innerDomain (a i), ∀ t ∈ innerDomain (a j), γ i s = γ j t → i = j

/-- The pair of a curve and a side is an end of the family at the point `p`. -/
def IsEndAt (a : Fin k → Bool) (γ : Fin k → ℝ → S.carrier) (p : S.carrier)
    (x : Fin k × Bool) : Prop :=
  a x.1 = true ∧ γ x.1 (endParam x.2) = p

/-- The angle of an end after the time `u` of a shear towards the direction `c`. -/
def shearAngle (δ : ℝ) (u : unitInterval) (r θ c : ℝ) : ℝ :=
  (1 - u * shearCutoff δ r) * θ + u * shearCutoff δ r * c

/-- The data of the ends of a family at `p` used by a shear: windows, radii, angles and new
directions. -/
structure EndData (k : ℕ) where
  /-- The length of the window of an end. -/
  window : Fin k × Bool → ℝ
  /-- The distance to the marked point along an end. -/
  radius : Fin k × Bool → ℝ → ℝ
  /-- The angle along an end. -/
  angle : Fin k × Bool → ℝ → ℝ
  /-- The new direction of an end. -/
  dir : Fin k × Bool → ℝ
  /-- The radius of the shear. -/
  delta : ℝ

variable (S) in
/-- The isotopy `H` shears the family `γ` at the marked point `p` as the data `d` say. -/
structure IsShearAt (a : Fin k → Bool) (γ : Fin k → ℝ → S.carrier) (p : S.carrier)
    (H : unitInterval → S.carrier ≃ₜ S.carrier) (d : EndData k) : Prop where
  /-- The isotopy is continuous. -/
  continuous : Continuous fun x : unitInterval × S.carrier => H x.1 x.2
  /-- The isotopy starts at the identity. -/
  zero : H 0 = Homeomorph.refl S.carrier
  /-- The marked points do not move. -/
  fixed : ∀ u, ∀ x ∈ (S.marked : Set S.carrier), H u x = x
  /-- The radius is positive. -/
  delta_pos : 0 < d.delta
  /-- Different ends get different directions. -/
  dir_injOn : InjOn d.dir {x | IsEndAt a γ p x}
  /-- The new directions point into the surface. -/
  dir_mem : ∀ x, IsEndAt a γ p x → d.dir x ∈ Ioo 0 π
  /-- The windows are short. -/
  window_mem : ∀ x, IsEndAt a γ p x → d.window x ∈ Ioc (0 : ℝ) (1 / 4)
  /-- The radius along an end is smooth. -/
  smooth_radius : ∀ x, IsEndAt a γ p x → ContDiffOn ℝ ∞ (d.radius x) (Icc 0 (d.window x))
  /-- The angle along an end is smooth. -/
  smooth_angle : ∀ x, IsEndAt a γ p x → ContDiffOn ℝ ∞ (d.angle x) (Icc 0 (d.window x))
  /-- An end starts at the point. -/
  radius_zero : ∀ x, IsEndAt a γ p x → d.radius x 0 = 0
  /-- The radius grows along an end. -/
  radius_deriv : ∀ x, IsEndAt a γ p x → ∀ τ ∈ Icc 0 (d.window x),
    0 < derivWithin (d.radius x) (Icc 0 (d.window x)) τ
  /-- Off the point an end is above the axis. -/
  angle_mem : ∀ x, IsEndAt a γ p x → ∀ τ ∈ Ioc 0 (d.window x), d.angle x τ ∈ Ioo 0 π
  /-- The coordinates of a moved end. -/
  polar : ∀ x, IsEndAt a γ p x → ∀ u, ∀ τ ∈ Icc 0 (d.window x),
    H u (γ x.1 (endInto x.2 τ)) ∈ (chartAt (EuclideanHalfSpace 2) p).source ∧
      complexCoords p (H u (γ x.1 (endInto x.2 τ))) = polarPoint (d.radius x τ)
        (shearAngle d.delta u (d.radius x τ) (d.angle x τ) (d.dir x))
  /-- Away from the windows the curves do not move. -/
  stable : ∀ i, ∀ t ∈ paramDomain (a i),
    (∀ b, IsEndAt a γ p (i, b) → endInto b t ∉ Ico 0 (d.window (i, b))) →
    ∀ᶠ s in 𝓝[paramDomain (a i)] t, ∀ u, H u (γ i s) = γ i s
  /-- Near the point the distance to it and, for equal distances, the positive pairs are kept. -/
  positive : ∀ {n : ℕ} (w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin n)),
    ∃ N ∈ 𝓝 p, ∀ u, ∀ y ∈ N, ∀ y' ∈ N,
      ‖extChartAt (𝓡∂ 2) p (H u y) - extChartAt (𝓡∂ 2) p p‖ =
          ‖extChartAt (𝓡∂ 2) p y - extChartAt (𝓡∂ 2) p p‖ ∧
        ((𝓡∂ 2).IsInteriorPoint y → (𝓡∂ 2).IsInteriorPoint y' →
          ‖extChartAt (𝓡∂ 2) p y - extChartAt (𝓡∂ 2) p p‖ =
            ‖extChartAt (𝓡∂ 2) p y' - extChartAt (𝓡∂ 2) p p‖ →
          (IsPositivePair w (extChartAt (𝓡∂ 2) p y - extChartAt (𝓡∂ 2) p p)
              (extChartAt (𝓡∂ 2) p y' - extChartAt (𝓡∂ 2) p p) ↔
            IsPositivePair w (extChartAt (𝓡∂ 2) p (H u y) - extChartAt (𝓡∂ 2) p p)
              (extChartAt (𝓡∂ 2) p (H u y') - extChartAt (𝓡∂ 2) p p)))

/-- The parameters of the windows at the two ends of an arc are apart. -/
lemma eq_of_endInto_eq {b b' : Bool} {τ τ' : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (1 / 4))
    (hτ' : τ' ∈ Icc (0 : ℝ) (1 / 4)) (h : endInto b τ = endInto b' τ') : b = b' ∧ τ = τ' := by
  cases b <;> cases b' <;> simp only [endInto, cond_true, cond_false] at h
  · exact ⟨rfl, h⟩
  · linarith [hτ.2, hτ'.2]
  · linarith [hτ.2, hτ'.2]
  · exact ⟨rfl, by linarith⟩

/-- A small parameter at an end is an inner parameter. -/
lemma endInto_mem_Ioo {b : Bool} {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) (1 / 4)) :
    endInto b τ ∈ Ioo (0 : ℝ) 1 := by
  cases b
  · exact ⟨hτ.1, by show τ < 1; linarith [hτ.2]⟩
  · exact ⟨by show 0 < 1 - τ; linarith [hτ.2], by show 1 - τ < 1; linarith [hτ.1]⟩

/-- Two points near the ends of the arcs of a simple family are equal only at the same parameter of
the same end. -/
theorem IsSimpleFamily.eq_of_endInto_eq {a : Fin k → Bool} {γ : Fin k → ℝ → S.carrier}
    (h : IsSimpleFamily S a γ) {x y : Fin k × Bool} (hx : a x.1 = true) (hy : a y.1 = true)
    {τ τ' : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) (1 / 4)) (hτ' : τ' ∈ Ioc (0 : ℝ) (1 / 4))
    (he : γ x.1 (endInto x.2 τ) = γ y.1 (endInto y.2 τ')) : x = y ∧ τ = τ' := by
  obtain ⟨i, b⟩ := x
  obtain ⟨j, b'⟩ := y
  have i1 := endInto_mem_Ioo (b := b) hτ
  have i2 := endInto_mem_Ioo (b := b') hτ'
  have hs : endInto b τ ∈ innerDomain (a i) := by rw [hx]; exact i1
  obtain rfl : i = j := h.disjoint i j _ hs _ (by rw [hy]; exact i2) he
  obtain ⟨m, hm⟩ := (h.curve i).simple _ hs _ (by rw [hy]; exact i2) he
  have h1 : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [i1.1, i2.2]
  have h2 : ((-1 : ℤ) : ℝ) < m := by push_cast; linarith [i1.2, i2.1]
  rw [Int.cast_lt] at h1 h2
  obtain rfl : m = 0 := by omega
  rw [Int.cast_zero, add_zero] at hm
  obtain ⟨rfl, rfl⟩ := _root_.Canon.MarkedSurface.eq_of_endInto_eq (Ioc_subset_Icc_self hτ)
    (Ioc_subset_Icc_self hτ') hm.symm
  exact ⟨rfl, rfl⟩

/-- The points of a simple family outside the windows of its ends at `p` lie in a closed set which
does not contain `p`. -/
theorem IsSimpleFamily.exists_isClosed {a : Fin k → Bool} {γ : Fin k → ℝ → S.carrier}
    (h : IsSimpleFamily S a γ) {p : S.carrier} (hp : ∀ i, ∀ t ∈ innerDomain (a i), γ i t ≠ p)
    {ε : Fin k × Bool → ℝ} (hε : ∀ x, IsEndAt a γ p x → 0 < ε x) :
    ∃ K : Set S.carrier, IsClosed K ∧ p ∉ K ∧ ∀ i, ∀ t ∈ paramDomain (a i),
      (∀ b, IsEndAt a γ p (i, b) → endInto b t ∉ Ico 0 (ε (i, b))) → γ i t ∈ K := by
  let A : Fin k → Set ℝ := fun i =>
    paramDomain (a i) ∩ {t | ∀ b, IsEndAt a γ p (i, b) → ε (i, b) ≤ endInto b t}
  refine ⟨⋃ i, γ i '' A i, isClosed_iUnion_of_finite fun i => ?_, fun hK => ?_,
    fun i t ht hw => mem_iUnion.2 ⟨i, t, ⟨ht, fun b hb => not_lt.1 fun hlt => hw b hb
      ⟨(endInto_mem_Icc b (by rwa [hb.1] at ht)).1, hlt⟩⟩, rfl⟩⟩
  · have hc := (h.curve i).contMDiffOn.continuousOn
    cases hi : a i
    · have hA : γ i '' A i = γ i '' Icc 0 (0 + 1) := by
        rw [((h.curve i).periodic hi).image_Icc one_pos 0, ← image_univ]
        congr 1
        simp only [A, hi]
        exact (univ_inter _).trans (eq_univ_of_forall fun t b hb =>
          absurd (hi.symm.trans hb.1) Bool.false_ne_true)
      rw [hA]
      exact (isCompact_Icc.image_of_continuousOn (hc.mono fun t _ => by rw [hi]; trivial)).isClosed
    · have hA : IsCompact (A i) := by
        simp only [A, hi, ofPred_forall]
        exact isCompact_Icc.inter_right (isClosed_iInter fun b => isClosed_iInter fun _ =>
          isClosed_le continuous_const (contDiff_endInto b).continuous)
      exact (hA.image_of_continuousOn (hc.mono inter_subset_left)).isClosed
  · obtain ⟨i, t, ht, hte⟩ := mem_iUnion.1 hK
    by_cases hin : t ∈ innerDomain (a i)
    · exact hp i t hin hte
    · obtain ⟨hi, b, rfl⟩ := (mem_innerDomain_or_eq_endParam ht.1).resolve_left hin
      have hx : IsEndAt a γ p (i, b) := ⟨hi, hte⟩
      have := ht.2 b hx
      rw [← endInto_zero b] at this
      cases b <;> simp [endInto] at this <;> linarith [hε _ hx]

/-- The parameter of an end as a function of the radius. -/
theorem exists_inverse_radius {ρ : ℝ → ℝ} {ε δ : ℝ} (hε : 0 < ε) (hρ : ContinuousOn ρ (Icc 0 ε))
    (hm : StrictMonoOn ρ (Icc 0 ε)) (h0 : ρ 0 = 0) (hδ : δ ≤ ρ ε) :
    ∃ σ : ℝ → ℝ, ContinuousOn σ (Ioc 0 δ) ∧ (∀ r ∈ Ioc 0 δ, σ r ∈ Ioc 0 ε ∧ ρ (σ r) = r) ∧
      ∀ τ ∈ Icc 0 ε, σ (ρ τ) = τ := by
  have hmem : ∀ r ∈ Ioc 0 δ, r ∈ ρ '' Icc 0 ε := fun r hr =>
    intermediate_value_Icc hε.le hρ ⟨h0.trans_le hr.1.le, hr.2.trans hδ⟩
  refine ⟨Function.invFunOn ρ (Icc 0 ε), (Canon.continuousOn_invFunOn isCompact_Icc hρ
    hm.injOn).mono hmem, fun r hr => ?_, fun τ hτ => hm.injOn.leftInvOn_invFunOn hτ⟩
  have h1 := Function.invFunOn_mem (hmem r hr)
  have h2 := Function.invFunOn_eq (hmem r hr)
  refine ⟨⟨lt_of_le_of_ne h1.1 fun e0 => ?_, h1.2⟩, h2⟩
  rw [← e0, h0] at h2
  exact hr.1.ne h2

/-- **The shear of a simple family at a marked point of the boundary.** -/
theorem exists_isShearAt {a : Fin k → Bool} {γ : Fin k → ℝ → S.carrier}
    (h : IsSimpleFamily S a γ) {p : S.carrier} (hpi : ¬ (𝓡∂ 2).IsInteriorPoint p) :
    ∃ H d, IsShearAt S a γ p H d := by
  classical
  obtain ⟨e, hpe, he0, hes, hev⟩ := exists_halfChart hpi
  -- the ends in polar coordinates
  have hdata : ∀ x, IsEndAt a γ p x → _ := fun x hx =>
    exists_polarEnd hpi hpe hes hev (hx.1 ▸ h.curve x.1 : IsSimpleCurve S true (γ x.1)) hx.2
  choose! ε hε ρ θ hρ hθ hρ0 hρd hρm hpol hθI hθo using hdata
  -- the part of the family away from the windows
  obtain ⟨K₀, hK₀, hpK₀, hmem⟩ := h.exists_isClosed (p := p)
    (fun i t ht e => hpi (e ▸ (h.curve i).interior t ht)) fun x hx => (hε x hx).1
  let K : Set S.carrier := K₀ ∪ ((S.marked : Set S.carrier) \ {p})
  have hKc : IsClosed K := hK₀.union S.marked.finite_toSet.sdiff.isClosed
  have hpK : p ∉ K := fun hK => hK.elim hpK₀ fun hK => hK.2 rfl
  -- the radius of the shear
  obtain ⟨δ, hδ, hδtar, hδK, hδρ⟩ : ∃ δ > 0, (∀ z : halfPlane, ‖(z : ℂ)‖ ≤ δ → z ∈ e.target) ∧
      (∀ z : halfPlane, ‖(z : ℂ)‖ ≤ δ → e.symm z ∉ K) ∧
      ∀ x, IsEndAt a γ p x → δ ≤ ρ x (ε x) := by
    have hO : {z : halfPlane | z ∈ e.target ∧ e.symm z ∈ Kᶜ} ∈ 𝓝 (e p) := by
      refine Filter.Eventually.and (e.open_target.mem_nhds (e.map_source hpe)) ?_
      exact (e.symm.continuousAt (e.map_source hpe)).preimage_mem_nhds
        (hKc.isOpen_compl.mem_nhds (by rwa [e.left_inv hpe]))
    obtain ⟨d, hd, hsub⟩ := Metric.mem_nhds_iff.1 hO
    have hρpos : ∀ x, IsEndAt a γ p x → 0 < ρ x (ε x) := fun x hx => by
      rw [← hρ0 x hx]
      exact hρm x hx (left_mem_Icc.2 (hε x hx).1.le) (right_mem_Icc.2 (hε x hx).1.le) (hε x hx).1
    let F : Finset (Fin k × Bool) := Finset.univ.filter (IsEndAt a γ p)
    let D : Finset ℝ := insert (d / 2) (F.image fun x => ρ x (ε x))
    refine ⟨D.min' (Finset.insert_nonempty _ _), (Finset.lt_min'_iff _ _).2 fun y hy => ?_,
      fun z hz => (hsub ?_).1, fun z hz => (hsub ?_).2, fun x hx => ?_⟩
    · rcases Finset.mem_insert.1 hy with rfl | hy
      · exact half_pos hd
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact hρpos x (Finset.mem_filter.1 hx).2
    all_goals
      first
      | (rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, he0, sub_zero]
         linarith [hz.trans (D.min'_le _ (Finset.mem_insert_self _ _))])
      | exact D.min'_le _ (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩)))
  -- the angles as functions of the radius
  let ι := {x // IsEndAt a γ p x}
  choose inv hic hinv hleft using fun x : ι => exists_inverse_radius (hε _ x.2).1
    (hρ _ x.2).continuousOn (hρm _ x.2) (hρ0 _ x.2) (hδρ _ x.2)
  have hcont : ∀ x : ι, ContinuousOn (fun r => θ x.1 (inv x r)) (Ioc 0 δ) := fun x =>
    (hθ _ x.2).continuousOn.comp (hic x) fun r hr => Ioc_subset_Icc_self (hinv x r hr).1
  have hne : ∀ x y : ι, x ≠ y → ∀ r ∈ Ioc 0 δ, θ x.1 (inv x r) ≠ θ y.1 (inv y r) := by
    intro x y hxy r hr heq
    obtain ⟨hx1, hx2⟩ := hinv x r hr
    obtain ⟨hy1, hy2⟩ := hinv y r hr
    obtain ⟨hxs, hxp⟩ := hpol _ x.2 _ (Ioc_subset_Icc_self hx1)
    obtain ⟨hys, hyp⟩ := hpol _ y.2 _ (Ioc_subset_Icc_self hy1)
    rw [hx2, heq] at hxp
    rw [hy2] at hyp
    have hpt := e.injOn hxs hys (Subtype.ext (hxp.trans hyp.symm))
    exact hxy (Subtype.ext (h.eq_of_endInto_eq x.2.1 y.2.1 ⟨hx1.1, hx1.2.trans (hε _ x.2).2⟩
      ⟨hy1.1, hy1.2.trans (hε _ y.2).2⟩ hpt).1)
  obtain ⟨c, hcinj, hcI, G, G', hG, hG', hl, hr, hout, hG0, hnorm, hord, hnode⟩ :=
    _root_.MarkedSurface.exists_strandShear hδ (x := fun x : ι => fun r => θ x.1 (inv x r))
      hcont (fun x r hr => hθo _ x.2 _ (hinv x r hr).1) hne
  -- the isotopy of the surface
  let C : Set halfPlane := {z | ‖(z : ℂ)‖ ≤ δ}
  have hC : IsCompact C := by
    rw [Subtype.isCompact_iff]
    have he : Subtype.val '' C = Metric.closedBall (0 : ℂ) δ ∩ halfPlane := by
      ext z
      simp [C, and_comm]
    rw [he]
    exact (isCompact_closedBall (0 : ℂ) δ).inter_right
      (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨H, hH, hH0, hHout, hHon⟩ := _root_.MarkedSurface.exists_isotopy_of_chart e hC hδtar G G'
    hG hG' hl hr (fun u z hz => hout u z (not_le.1 hz).le) hG0
  have hHfix : ∀ u x, x ∈ K → H u x = x := fun u x hx => hHout u x fun ⟨z, hz, hzx⟩ =>
    hδK z hz (hzx ▸ hx)
  have hHe : ∀ u, ∀ y ∈ e.source, H u y ∈ e.source ∧ e (H u y) = G u (e y) := fun u y hy => by
    have hz : G u (e y) ∈ e.target := by
      by_cases hle : δ ≤ ‖(e y : ℂ)‖
      · rw [hout u _ hle]; exact e.map_source hy
      · exact hδtar _ (by rw [hnorm]; exact (not_le.1 hle).le)
    rw [hHon u y hy]
    exact ⟨e.map_target hz, e.right_inv hz⟩
  let d : EndData k := ⟨ε, ρ, θ, fun x => if hx : IsEndAt a γ p x then c ⟨x, hx⟩ else 0, δ⟩
  refine ⟨H, d, hH, hH0, ?_, hδ, ?_, ?_, hε, hρ, hθ, hρ0, hρd, hθo, ?_, ?_, ?_⟩
  · intro u x hx
    by_cases hxp : x = p
    · subst hxp
      obtain ⟨h1, h2⟩ := hHe u x hpe
      refine e.injOn h1 hpe ?_
      rw [h2]
      refine Subtype.ext ?_
      rw [he0]
      exact norm_eq_zero.1 (by rw [hnorm, he0, norm_zero])
    · exact hHfix u x (Or.inr ⟨hx, hxp⟩)
  · intro x hx y hy hxy
    simp only [mem_ofPred_eq] at hx hy
    simp only [d, dif_pos hx, dif_pos hy] at hxy
    exact congrArg Subtype.val (hcinj hxy)
  · intro x hx
    simp only [d, dif_pos hx]
    exact hcI _
  · intro x hx u τ hτ
    obtain ⟨hs, hpl⟩ := hpol x hx τ hτ
    obtain ⟨h1, h2⟩ := hHe u _ hs
    refine ⟨hes h1, ?_⟩
    rw [← hev _ h1, h2]
    simp only [d, dif_pos hx, shearAngle]
    rcases hτ.1.eq_or_lt with h0 | h0
    · subst h0
      rw [hρ0 x hx] at hpl ⊢
      have : ‖(G u (e (γ x.1 (endInto x.2 0))) : ℂ)‖ = 0 := by
        rw [hnorm, hpl, _root_.MarkedSurface.norm_polarPoint le_rfl]
      rw [norm_eq_zero.1 this]
      simp [polarPoint]
    · have hρpos : 0 < ρ x τ := by
        rw [← hρ0 x hx]
        exact hρm x hx (left_mem_Icc.2 (hε x hx).1.le) hτ h0
      rcases le_or_gt (ρ x τ) δ with hle | hlt
      · have hi : inv ⟨x, hx⟩ (ρ x τ) = τ := hleft ⟨x, hx⟩ τ hτ
        have := hnode u ⟨x, hx⟩ (ρ x τ) ⟨hρpos, hle⟩ _
          (by rw [hpl]; show _ = polarPoint _ (θ x _); rw [hi])
        rw [this]
        show polarPoint _ ((1 - _) * θ x (inv ⟨x, hx⟩ (ρ x τ)) + _) = _
        rw [hi]
      · rw [hout u _ (by rw [hpl, _root_.MarkedSurface.norm_polarPoint hρpos.le]; exact hlt.le),
          hpl, _root_.MarkedSurface.shearCutoff_eq_zero hδ hlt.le]
        simp
  · intro i t ht hwin
    have hcl : IsClosed (e.symm '' C) :=
      (hC.image_of_continuousOn (e.continuousOn_symm.mono hδtar)).isClosed
    have hnot : γ i t ∉ e.symm '' C := fun ⟨z, hz, hzx⟩ =>
      hδK z hz (hzx ▸ Or.inl (hmem i t ht hwin))
    filter_upwards [((h.curve i).contMDiffOn.continuousOn t ht).preimage_mem_nhdsWithin
      (hcl.isOpen_compl.mem_nhds hnot)] with s hs u
    exact hHout u _ hs
  · intro n w
    refine ⟨e.source, e.open_source.mem_nhds hpe, fun u y hy y' hy' => ?_⟩
    have hc : ∀ z ∈ e.source, planeToComplex (extChartAt (𝓡∂ 2) p z - extChartAt (𝓡∂ 2) p p) =
        (e z : ℂ) := fun z hz => by rw [hev z hz, complexCoords_eq_sub]
    obtain ⟨hy1, hy2⟩ := hHe u y hy
    obtain ⟨hy'1, hy'2⟩ := hHe u y' hy'
    have hN : ‖extChartAt (𝓡∂ 2) p (H u y) - extChartAt (𝓡∂ 2) p p‖ =
        ‖extChartAt (𝓡∂ 2) p y - extChartAt (𝓡∂ 2) p p‖ := by
      rw [← norm_planeToComplex', hc _ hy1, hy2, hnorm, ← hc _ hy, norm_planeToComplex']
    have hN' : ‖extChartAt (𝓡∂ 2) p (H u y') - extChartAt (𝓡∂ 2) p p‖ =
        ‖extChartAt (𝓡∂ 2) p y' - extChartAt (𝓡∂ 2) p p‖ := by
      rw [← norm_planeToComplex', hc _ hy'1, hy'2, hnorm, ← hc _ hy', norm_planeToComplex']
    refine ⟨hN, fun hi hi' heq => ?_⟩
    have himy : 0 < (e y : ℂ).im := by rw [hev y hy]; exact im_complexCoords_pos hpi (hes hy) hi
    have himy' : 0 < (e y' : ℂ).im := by
      rw [hev y' hy']; exact im_complexCoords_pos hpi (hes hy') hi'
    have himG : ∀ z : halfPlane, 0 < (z : ℂ).im → 0 < (G u z : ℂ).im := fun z hz => by
      have hz0 : (z : ℂ) ≠ 0 := fun e0 => by rw [e0] at hz; exact lt_irrefl _ hz
      have hr0 : 0 < ‖(z : ℂ)‖ := norm_pos_iff.2 hz0
      have hI := _root_.MarkedSurface.upperAngle_mem_Ioo hz
      let q : (φ : ℝ) → φ ∈ Icc 0 π → halfPlane := fun φ hφ =>
        ⟨polarPoint ‖(z : ℂ)‖ φ, _root_.MarkedSurface.polarPoint_mem_halfPlane hr0.le hφ⟩
      have hq : ∀ φ (hφ : φ ∈ Icc 0 π), ‖((q φ hφ : halfPlane) : ℂ)‖ = ‖(z : ℂ)‖ ∧
          upperAngle ((q φ hφ : halfPlane) : ℂ) = φ := fun φ hφ =>
        ⟨_root_.MarkedSurface.norm_polarPoint hr0.le φ,
          _root_.MarkedSurface.upperAngle_polarPoint hr0 hφ⟩
      obtain ⟨hl1, hl2⟩ := hq 0 (left_mem_Icc.2 Real.pi_pos.le)
      obtain ⟨hr1, hr2⟩ := hq π (right_mem_Icc.2 Real.pi_pos.le)
      have h1 := hord u (q 0 (left_mem_Icc.2 Real.pi_pos.le)) z
        (norm_pos_iff.1 (hl1 ▸ hr0)) hl1 (by rw [hl2]; exact hI.1)
      have h2 := hord u z (q π (right_mem_Icc.2 Real.pi_pos.le)) hz0 hr1.symm
        (by rw [hr2]; exact hI.2)
      rw [← _root_.MarkedSurface.polarPoint_upperAngle (G u z : ℂ),
        _root_.MarkedSurface.polarPoint_im, hnorm]
      exact mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi
        ((_root_.MarkedSurface.upperAngle_mem (Subtype.mem _)).1.trans_lt h1)
        (h2.trans_le (_root_.MarkedSurface.upperAngle_mem (Subtype.mem _)).2))
    have hne0 : (e y : ℂ) ≠ 0 := fun e0 => by rw [e0] at himy; exact lt_irrefl _ himy
    have hne0' : (e y' : ℂ) ≠ 0 := fun e0 => by rw [e0] at himy'; exact lt_irrefl _ himy'
    have hnn : ‖(e y : ℂ)‖ = ‖(e y' : ℂ)‖ := by
      rw [← hc _ hy, ← hc _ hy', norm_planeToComplex', norm_planeToComplex']; exact heq
    refine isPositivePair_iff_of_upperAngle ?_ ?_ ?_ ?_ heq (by rw [hN, hN', heq]) ?_ ?_ ?_
    · rw [hc _ hy]; exact himy
    · rw [hc _ hy']; exact himy'
    · rw [hc _ hy1, hy2]; exact himG _ himy
    · rw [hc _ hy'1, hy'2]; exact himG _ himy'
    · rw [hc _ hy, hc _ hy', hc _ hy1, hc _ hy'1, hy2, hy'2]
      exact hord u _ _ hne0 hnn
    · rw [hc _ hy, hc _ hy', hc _ hy1, hc _ hy'1, hy2, hy'2]
      exact hord u _ _ hne0' hnn.symm
    · intro hyy
      have : e y = e y' := Subtype.ext (by rw [← hc _ hy, ← hc _ hy', hyy])
      exact planeToComplex.injective (by rw [hc _ hy1, hc _ hy'1, hy2, hy'2, this])

end Canon.MarkedSurface

end
