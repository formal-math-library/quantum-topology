/-
Bigons and annuli seen in the developing disc.
-/
import Canon.Lemmas.BorderedFloer.CurvePosition.NoBigon
import Canon.Lemmas.BorderedFloer.CurvePosition.SelfMeeting
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Order.Compact

/-!
# Bigons and annuli in the disc

A bigon or an immersed annulus between two closed curves lifts to the disc, with its sides along
two translates of the lifts.  So two curves whose lifts meet at most once have no bigon.  An
annulus is periodic under a power of the period and open inside, so in coordinates in which one
side is the graph of a periodic function and the other is a level line it is pinched between the
two: if the two meet there is no annulus.

## Main results

* `BorderedFloer.CurvePosition.exists_eq_act_of_proj_eq`: uniqueness of lifts up to translations.
* `BorderedFloer.CurvePosition.not_isBigon_of_meet_once`: lifts meeting once give no bigon.
* `BorderedFloer.CurvePosition.exists_strip_of_boundsImmersedAnnulus`: the lift of an annulus.
* `BorderedFloer.CurvePosition.not_boundsImmersedAnnulus_of_graph`: no annulus between a graph
  and a level line that meet.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace BorderedFloer.CurvePosition

open PuncturedTorus

variable {A : Type*} [TopologicalSpace A]

/-- The projection carries the neighbourhoods of a point onto those of its image and is injective
near the point. -/
theorem exists_openPartialHomeomorph_proj {z : ℝ × ℝ} (hz : z ∈ disc) :
    ∃ P : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), z ∈ P.source ∧ ∀ w, P w = proj w := by
  obtain ⟨hs, D, hD, hpos⟩ := exists_hasFDerivAt_proj hz
  obtain ⟨E, hE⟩ := exists_equiv_of_cross_pos hpos.ne'
  exact ⟨hs.toOpenPartialHomeomorph proj (hE ▸ hD) (by simp),
    hs.mem_toOpenPartialHomeomorph_source (hE ▸ hD) (by simp), fun w => rfl⟩

/-- Two continuous maps to the disc with the same projection up to a translation differ by one
element of the free group. -/
theorem exists_eq_act_of_proj_eq [PreconnectedSpace A] [Nonempty A] {F F' : A → ℝ × ℝ}
    (hF : Continuous F) (hF' : Continuous F') (hd : ∀ a, F a ∈ disc) (hd' : ∀ a, F' a ∈ disc)
    {q : ℤ × ℤ} (h : ∀ a, proj (F a) = proj (F' a) + latticePoint q) :
    ∃ g, ∀ a, F a = act g (F' a) := by
  choose g hg hgq using fun a => (proj_eq_proj_add_iff (hd a) (hd' a) q).1 (h a)
  have hloc : IsLocallyConstant g := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
    obtain ⟨P, hP, hPe⟩ := exists_openPartialHomeomorph_proj (hd a)
    have hact : ContinuousAt (fun b => act (g a) (F' b)) a :=
      (exists_hasFDerivAt_act (g a) (hd' a)).1.continuousAt.comp hF'.continuousAt
    filter_upwards [hF.continuousAt.preimage_mem_nhds (P.open_source.mem_nhds hP),
      hact.preimage_mem_nhds (P.open_source.mem_nhds (hg a ▸ hP))] with b hb hb'
    have e : F b = act (g a) (F' b) := P.injOn hb hb' (by
      rw [hPe, hPe, h, proj_act _ (hd' b), hgq])
    exact eq_of_act_eq (hd' b) ((hg b).symm.trans e)
  exact ⟨g (Classical.arbitrary A), fun a => by
    rw [hg a, hloc.apply_eq_of_preconnectedSpace a (Classical.arbitrary A)]⟩

/-- A map of a simply connected space to the plane without the lattice lifts to the disc. -/
theorem exists_lift_map [SimplyConnectedSpace A] [LocallyPathConnectedSpace A] {G : A → ℝ × ℝ}
    (hG : Continuous G) (hoff : ∀ a, Off (G a)) :
    ∃ (F : A → ℝ × ℝ) (c : ℤ × ℤ), Continuous F ∧ (∀ a, F a ∈ disc) ∧
      ∀ a, proj (F a) = G a + latticePoint c := by
  obtain ⟨v, hv⟩ := exists_isSheet hG hoff
  have hconst : IsLocallyConstant fun a => ab (v a) - squareOf (G a) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
    filter_upwards [eventually_dev_eq_devAt hv hG hoff a] with b hb
    obtain ⟨hb1, hb2, -⟩ := hb
    have h2 := ab_transition_sub_squareOf (mem_chartAt_domain (hoff a))
    have h3 := ab_transition_sub_squareOf hb1
    rw [transition_self, ab_one, zero_sub, neg_inj] at h2
    rw [← transition_inv, ab_inv] at h3
    have h4 := congrArg ab hb2
    rw [ab_mul] at h4
    rw [h2, ← h4]
    linear_combination (norm := abel) h3
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  exact ⟨fun a => dev (v a) (G a), ab (v a₀) - squareOf (G a₀), continuous_dev_comp hv hG hoff,
    fun a => dev_mem_disc _ (hoff a), fun a => by
      rw [proj_dev _ (hoff a), hconst.apply_eq_of_preconnectedSpace a a₀]⟩

variable {γ γ' L L' : ℝ → ℝ × ℝ} {W W' : FreeGroup (Fin 2)} {c c' : ℤ × ℤ}

/-- The value of the clamp to an interval. -/
private def clampTo {a b : ℝ} (h : a ≤ b) (u : ℝ) : ℝ :=
  Set.projIcc a b h u

/-- Curves whose lifts meet each other at most once have no bigon. -/
theorem not_isBigon_of_meet_once (hγ : IsImmersedCurve γ) (hL : IsEquivariantCurve W L)
    (hL' : IsEquivariantCurve W' L') (hp : ∀ t, proj (L t) = γ t + latticePoint c)
    (hp' : ∀ t, proj (L' t) = γ' t + latticePoint c')
    (h : ∀ g s t s' t', L s = act g (L' t) → L s' = act g (L' t') → s = s') (s s' t t' : ℝ) :
    ¬ IsBigon γ γ' s s' t t' := by
  intro hb
  refine ne_of_isBigon hγ hb ?_
  obtain ⟨f, φ, ψ, p, hf, hφ, hψ, rfl, rfl, rfl, rfl, himm, hside⟩ := hb
  have h11 : (-1 : ℝ) ≤ 1 := by norm_num
  set k := clampTo h11
  have hk : Continuous k := continuous_subtype_val.comp continuous_projIcc
  have hmem : ∀ u, k u ∈ Icc (-1 : ℝ) 1 := fun u => (Set.projIcc _ _ _ u).2
  have hfix : ∀ u ∈ Icc (-1 : ℝ) 1, k u = u := fun u hu => by
    simp only [k, clampTo, Set.projIcc_of_mem _ hu]
  let G : ℝ × ℝ → ℝ × ℝ := fun z => f (k z.1, k z.2 * lensHeight (k z.1))
  have hG : Continuous G := hf.continuous.comp (by unfold lensHeight; fun_prop)
  have hlens : ∀ z : ℝ × ℝ, (k z.1, k z.2 * lensHeight (k z.1)) ∈ lens := fun z => by
    have h1 : 0 ≤ lensHeight (k z.1) := by
      rw [lensHeight]
      nlinarith [(hmem z.1).1, (hmem z.1).2]
    show |k z.2 * lensHeight (k z.1)| ≤ lensHeight (k z.1)
    rw [abs_mul, abs_of_nonneg h1]
    exact mul_le_of_le_one_left h1 (abs_le.2 (hmem z.2))
  obtain ⟨F, cF, hF, hFd, hFp⟩ := exists_lift_map hG fun z => (himm _ (hlens z)).2
  have hbot : ∀ u, G (u, -1) = γ (φ (k u)) := fun u => by
    show f _ = _
    rw [hfix (-1) (by simp), neg_one_mul, (hside _ (hmem u)).1]
  have htop : ∀ u, G (u, 1) = γ' (ψ (k u)) + latticePoint p := fun u => by
    show f _ = _
    rw [hfix 1 (by simp), one_mul, (hside _ (hmem u)).2]
  obtain ⟨a, ha⟩ := exists_eq_act_of_proj_eq (F := fun u : ℝ => F (u, -1))
    (hF.comp (continuous_id.prodMk continuous_const)) (hL.1.comp (hφ.continuous.comp hk))
    (fun u => hFd _) (fun u => hL.2.1 _) (q := cF - c) fun u => by
      rw [hFp, hbot, Function.comp_apply, Function.comp_apply, hp, sub_eq_add_neg,
        latticePoint_add, latticePoint_neg]
      abel
  obtain ⟨b, hb⟩ := exists_eq_act_of_proj_eq (F := fun u : ℝ => F (u, 1))
    (hF.comp (continuous_id.prodMk continuous_const)) (hL'.1.comp (hψ.continuous.comp hk))
    (fun u => hFd _) (fun u => hL'.2.1 _) (q := p + cF - c') fun u => by
      rw [hFp, htop, Function.comp_apply, Function.comp_apply, hp', sub_eq_add_neg,
        latticePoint_add, latticePoint_add, latticePoint_neg]
      abel
  have hcorner : ∀ u ∈ Icc (-1 : ℝ) 1, lensHeight u = 0 → L (φ u) = act (a⁻¹ * b) (L' (ψ u)) := by
    intro u hu hu0
    obtain ⟨g, hg⟩ := exists_eq_act_of_proj_eq (F := fun σ : ℝ => F (u, σ))
      (hF.comp (continuous_const.prodMk continuous_id)) (continuous_const (y := F (u, 1)))
      (fun σ => hFd _) (fun _ => hFd _) (q := 0) fun σ => by
        rw [hFp, hFp, latticePoint_zero, add_zero]
        show f _ + _ = f _ + _
        rw [hfix u hu, hu0, mul_zero, mul_zero]
    have hg1 : g = 1 := eq_one_of_act_eq (hFd _) (hg 1).symm
    have e : F (u, -1) = F (u, 1) := by rw [hg (-1), hg1, act_one]
    rw [ha u, hb u, Function.comp_apply, Function.comp_apply, Function.comp_apply,
      Function.comp_apply, hfix u hu] at e
    rw [act_mul _ _ (hL'.2.1 _), ← e, ← act_mul _ _ (hL.2.1 _), inv_mul_cancel, act_one]
  exact h (a⁻¹ * b) (φ (-1)) (ψ (-1)) (φ 1) (ψ 1)
    (hcorner (-1) (by simp) (by simp [lensHeight])) (hcorner 1 (by simp) (by simp [lensHeight]))

/-- An immersed annulus lifts to a strip in the disc that a power of the period shifts by one and
that is open inside, with one side along the lift and the other along a translate of the second
lift. -/
theorem exists_strip_of_boundsImmersedAnnulus (hL : IsEquivariantCurve W L)
    (hL' : IsEquivariantCurve W' L') (hp : ∀ t, proj (L t) = γ t + latticePoint c)
    (hp' : ∀ t, proj (L' t) = γ' t + latticePoint c') (h : BoundsImmersedAnnulus γ γ') :
    ∃ (e e' : ℤ) (g : FreeGroup (Fin 2)) (φ ψ : ℝ → ℝ) (F : ℝ × ℝ → ℝ × ℝ), e ≠ 0 ∧ e' ≠ 0 ∧
      W ^ e = g * W' ^ e' * g⁻¹ ∧ Continuous F ∧ (∀ z, F z ∈ disc) ∧
      (∀ z : ℝ × ℝ, F (z.1 + 1, z.2) = act (W ^ e) (F z)) ∧
      (∀ x, F (x, 0) = L (φ x) ∧ F (x, 1) = act g (L' (ψ x))) ∧
      ∀ z : ℝ × ℝ, z.2 ∈ Ioo (0 : ℝ) 1 → Filter.map F (𝓝 z) = 𝓝 (F z) := by
  obtain ⟨f, φ, ψ, p, q, e, e', hf, hφ, hψ, he, he', hper, himm, hside⟩ := h
  set k := clampTo (zero_le_one' ℝ)
  have hk : Continuous k := continuous_subtype_val.comp continuous_projIcc
  have hmem : ∀ u, k u ∈ Icc (0 : ℝ) 1 := fun u => (Set.projIcc _ _ _ u).2
  have hfix : ∀ u ∈ Icc (0 : ℝ) 1, k u = u := fun u hu => by
    simp only [k, clampTo, Set.projIcc_of_mem _ hu]
  let G : ℝ × ℝ → ℝ × ℝ := fun z => f (z.1, k z.2)
  have hG : Continuous G := hf.continuous.comp (continuous_fst.prodMk (hk.comp continuous_snd))
  obtain ⟨F₀, cF, hF₀, hF₀d, hF₀p⟩ := exists_lift_map hG fun z => (himm _ _ (hmem z.2)).2
  have hbot : ∀ x, G (x, 0) = γ (φ x) := fun x => by
    show f _ = _
    rw [hfix 0 (by simp), (hside x).1]
  have htop : ∀ x, G (x, 1) = γ' (ψ x) + latticePoint p := fun x => by
    show f _ = _
    rw [hfix 1 (by simp), (hside x).2]
  obtain ⟨a, ha⟩ := exists_eq_act_of_proj_eq (F := fun x : ℝ => F₀ (x, 0))
    (hF₀.comp (continuous_id.prodMk continuous_const)) (hL.1.comp hφ.continuous)
    (fun x => hF₀d _) (fun x => hL.2.1 _) (q := cF - c) fun x => by
      rw [hF₀p, hbot, Function.comp_apply, hp, sub_eq_add_neg, latticePoint_add, latticePoint_neg]
      abel
  -- move the lift so that its lower side runs along `L` itself
  set F : ℝ × ℝ → ℝ × ℝ := fun z => act a⁻¹ (F₀ z)
  have hF : Continuous F := continuous_iff_continuousAt.2 fun z =>
    (exists_hasFDerivAt_act _ (hF₀d z)).1.continuousAt.comp hF₀.continuousAt
  have hFd : ∀ z, F z ∈ disc := fun z => act_mem_disc _ (hF₀d z)
  have hFp : ∀ z, proj (F z) = G z + latticePoint (cF - ab a) := fun z => by
    rw [proj_act _ (hF₀d z), hF₀p, ab_inv, add_assoc, ← latticePoint_add, sub_eq_add_neg]
  have hF0 : ∀ x, F (x, 0) = L (φ x) := fun x => by
    show act a⁻¹ (F₀ (x, 0)) = _
    rw [ha x, Function.comp_apply, ← act_mul _ _ (hL.2.1 _), inv_mul_cancel, act_one]
  obtain ⟨g, hg⟩ := exists_eq_act_of_proj_eq (F := fun x : ℝ => F (x, 1))
    (hF.comp (continuous_id.prodMk continuous_const)) (hL'.1.comp hψ.continuous)
    (fun x => hFd _) (fun x => hL'.2.1 _) (q := p + (cF - ab a) - c') fun x => by
      rw [hFp, htop, Function.comp_apply, hp', sub_eq_add_neg (p + (cF - ab a)), latticePoint_add,
        latticePoint_add p, latticePoint_neg]
      abel
  obtain ⟨T, hT⟩ := exists_eq_act_of_proj_eq (F := fun z : ℝ × ℝ => F (z.1 + 1, z.2))
    (hF.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)) hF
    (fun z => hFd _) hFd (q := q) fun z => by
      rw [hFp, hFp]
      show f _ + _ = f _ + _ + _
      rw [(hper _ _).1]
      abel
  have hTW : T = W ^ e := eq_of_act_eq (hL.2.1 (φ 0)) (by
    have h1 := hT (0, 0)
    simp only [hF0, zero_add] at h1
    rw [← h1, ← hL.apply_add_intCast, ← (hper 0 0).2.1, zero_add])
  have hconj : W ^ e = g * W' ^ e' * g⁻¹ := eq_of_act_eq (hFd (0, 1)) (by
    have h1 := hT (0, 1)
    rw [hTW] at h1
    simp only at h1
    rw [← h1, hg (0 + 1), Function.comp_apply, (hper 0 0).2.2, hL'.apply_add_intCast,
      ← act_mul _ _ (hL'.2.1 _), hg 0, Function.comp_apply, ← act_mul _ _ (hL'.2.1 _),
      inv_mul_cancel_right])
  refine ⟨e, e', g, φ, ψ, F, he, he', hconj, hF, hFd, fun z => hTW ▸ hT z,
    fun x => ⟨hF0 x, hg x⟩, fun z hz => ?_⟩
  obtain ⟨P, hP, hPe⟩ := exists_openPartialHomeomorph_proj (hFd z)
  set g₁ : ℝ × ℝ → ℝ × ℝ := fun w => f w + latticePoint (cF - ab a)
  obtain ⟨D, hD⟩ := exists_equiv_of_cross_pos (himm z.1 z.2 (Ioo_subset_Icc_self hz)).1
  have hstrict : HasStrictFDerivAt g₁ (D : ℝ × ℝ →L[ℝ] ℝ × ℝ) z := by
    rw [hD]
    exact ((hf.contDiffAt (x := z)).hasStrictFDerivAt (by simp)).add_const _
  have hproj : ∀ᶠ w in 𝓝 z, proj (F w) = g₁ w := by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hz)] with w hw
    rw [hFp]
    show f _ + _ = f _ + _
    rw [hfix _ (Ioo_subset_Icc_self hw)]
  have hsymm : ∀ᶠ w in 𝓝 z, F w = P.symm (g₁ w) := by
    filter_upwards [hproj, hF.continuousAt.preimage_mem_nhds (P.open_source.mem_nhds hP)]
      with w hw hw'
    rw [← hw, ← hPe, P.left_inv hw']
  rw [Filter.map_congr hsymm]
  show Filter.map (P.symm ∘ g₁) _ = _
  rw [← Filter.map_map, hstrict.map_nhds_eq_of_equiv,
    ← hproj.self_of_nhds, ← hPe]
  exact P.symm_map_nhds_eq hP

/-- In coordinates `κ` in which the period shifts the first one by one, a graph over the first
coordinate and a level line that meet cobound no annulus. -/
theorem not_boundsImmersedAnnulus_of_graph (hL : IsEquivariantCurve W L)
    (hL' : IsEquivariantCurve W' L') (hp : ∀ t, proj (L t) = γ t + latticePoint c)
    (hp' : ∀ t, proj (L' t) = γ' t + latticePoint c') {Ψ κ : ℝ × ℝ → ℝ × ℝ} (hΨ : Continuous Ψ)
    (hΨd : ∀ x, Ψ x ∈ disc) (hκ : ContinuousOn κ disc) (hκΨ : ∀ x, κ (Ψ x) = x)
    (hΨκ : ∀ z ∈ disc, Ψ (κ z) = z)
    (hshift : ∀ x : ℝ × ℝ, act W (Ψ x) = Ψ (x.1 + 1, x.2)) {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hσ₁ : ∀ T, σ (T + 1) = σ T) (hline : ∀ t, L t = Ψ (t, σ t)) {c₀ T₀ : ℝ} (hT₀ : σ T₀ = c₀)
    (hlevel : ∀ g : FreeGroup (Fin 2), ∀ e e' : ℤ, e ≠ 0 → e' ≠ 0 →
      W ^ e = g * W' ^ e' * g⁻¹ → ∀ t, (κ (act g (L' t))).2 = c₀) :
    ¬ BoundsImmersedAnnulus γ γ' := by
  intro hb
  obtain ⟨e, e', g, φ, ψ, F, he, he', hconj, hF, hFd, hper, hside, hopen⟩ :=
    exists_strip_of_boundsImmersedAnnulus hL hL' hp hp' hb
  set K : ℝ × ℝ → ℝ × ℝ := fun z => κ (F z)
  have hK : Continuous K := hκ.comp_continuous hF hFd
  have hK₁ : ∀ z : ℝ × ℝ, K (z.1 + 1, z.2) = ((K z).1 + e, (K z).2) := fun z => by
    have hcurve : IsEquivariantCurve W fun T => Ψ (T, (K z).2) :=
      ⟨hΨ.comp (continuous_id.prodMk continuous_const), fun T => hΨd _, fun T => (hshift (T, (K z).2)).symm⟩
    show κ (F _) = _
    rw [hper, ← hΨκ (F z) (hFd z), ← hcurve.apply_add_intCast (K z).1 e, hκΨ]
  have hKn : ∀ (n : ℤ) (z : ℝ × ℝ), K (z.1 + n, z.2) = ((K z).1 + n * e, (K z).2) := by
    intro n z
    induction n with
    | zero => simp
    | succ k ih =>
      push_cast at ih ⊢
      rw [← add_assoc, hK₁ (z.1 + k, z.2), ih, add_mul, one_mul, add_assoc]
    | pred k ih =>
      push_cast at ih ⊢
      have h1 := hK₁ (z.1 + (-(k : ℝ) - 1), z.2)
      rw [show z.1 + (-(k : ℝ) - 1) + 1 = z.1 + -(k : ℝ) by ring, ih, Prod.mk.injEq] at h1
      exact Prod.ext (by linarith [h1.1]) h1.2.symm
  have hσn : ∀ (T : ℝ) (n : ℤ), σ (T + n) = σ T := fun T n => by
    simpa using (Function.Periodic.int_mul hσ₁ n) T
  -- a point inside with the larger second coordinate
  have hpush : ∀ z : ℝ × ℝ, z.2 ∈ Ioo (0 : ℝ) 1 → ∀ s : ℝ, ∃ w : ℝ × ℝ,
      w.2 ∈ Ioo (0 : ℝ) 1 ∧ ∃ d : ℝ, 0 < d ∧ K w = ((K z).1, (K z).2 + d * s) := by
    intro z hz s
    have hset : F '' {w | w.2 ∈ Ioo (0 : ℝ) 1} ∈ 𝓝 (F z) := by
      rw [← hopen z hz]
      exact Filter.image_mem_map ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
    have hpath : Continuous fun d : ℝ => Ψ ((K z).1, (K z).2 + d * s) := by fun_prop
    have h0 : Ψ ((K z).1, (K z).2 + 0 * s) = F z := by simp [K, hΨκ _ (hFd z)]
    have hev : ∀ᶠ d in 𝓝[>] (0 : ℝ), Ψ ((K z).1, (K z).2 + d * s) ∈
        F '' {w | w.2 ∈ Ioo (0 : ℝ) 1} :=
      nhdsWithin_le_nhds (hpath.continuousAt.preimage_mem_nhds (by rw [h0]; exact hset))
    obtain ⟨d, hd, hd0⟩ := (hev.and self_mem_nhdsWithin).exists
    obtain ⟨w, hw, hwe⟩ := hd
    exact ⟨w, hw, d, hd0, by show κ (F w) = _; rw [hwe, hκΨ]⟩
  -- the second coordinate is pinched
  have hbound : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 →
      s * (K z).2 ≤ max (s * c₀) (s * σ (K z).1) := by
    intro s hs
    set D : ℝ × ℝ → ℝ := fun z => s * (K z).2 - max (s * c₀) (s * σ (K z).1)
    have hD : Continuous D := by fun_prop
    have hDn : ∀ (n : ℤ) (z : ℝ × ℝ), D (z.1 + n, z.2) = D z := fun n z => by
      simp only [D, hKn, ← Int.cast_mul, hσn]
    obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
      (show (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).Nonempty from ⟨(0, 0), by simp⟩) hD.continuousOn
    have hle : ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → D z ≤ D z₀ := fun z hz => by
      rw [← hDn (-⌊z.1⌋) z]
      refine hmax ⟨?_, hz⟩
      push_cast
      exact ⟨by linarith [Int.floor_le z.1], by linarith [Int.lt_floor_add_one z.1]⟩
    have hD0 : D z₀ ≤ 0 := by
      rcases eq_or_lt_of_le hz₀.2.1 with h0 | h0
      · have hK0 : (K z₀).2 = σ (K z₀).1 := by
          show (κ (F z₀)).2 = σ (κ (F z₀)).1
          rw [show z₀ = (z₀.1, 0) from Prod.ext rfl h0.symm, (hside _).1, hline, hκΨ]
        simp only [D, hK0]
        linarith [le_max_right (s * c₀) (s * σ (K z₀).1)]
      rcases eq_or_lt_of_le hz₀.2.2 with h1 | h1
      · have hK1 : (K z₀).2 = c₀ := by
          show (κ (F z₀)).2 = c₀
          rw [show z₀ = (z₀.1, 1) from Prod.ext rfl h1, (hside _).2,
            hlevel g e e' he he' hconj]
        simp only [D, hK1]
        linarith [le_max_left (s * c₀) (s * σ (K z₀).1)]
      obtain ⟨w, hw, d, hd, hKw⟩ := hpush z₀ ⟨h0, h1⟩ s
      have := hle w (Ioo_subset_Icc_self hw)
      simp only [D, hKw] at this
      rcases hs with rfl | rfl <;> linarith
    intro z hz
    have := (hle z hz).trans hD0
    simp only [D] at this
    linarith
  -- the middle line of the strip meets the meeting point
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨x, hx⟩ : ∃ x, (K (x, 1 / 2)).1 = T₀ := by
    set r := ((K ((0 : ℝ), 1 / 2)).1)
    set n := ⌊(T₀ - r) / e⌋
    have hn := Int.floor_le ((T₀ - r) / e)
    have hn' := Int.lt_floor_add_one ((T₀ - r) / e)
    have hval : ∀ m : ℤ, (K ((m : ℝ), 1 / 2)).1 = r + m * e := fun m => by
      simpa [r] using congrArg Prod.fst (hKn m (0, 1 / 2))
    have hcont : Continuous fun x : ℝ => (K (x, 1 / 2)).1 := by fun_prop
    have hmem : T₀ ∈ uIcc (K ((n : ℝ), 1 / 2)).1 (K (((n + 1 : ℤ) : ℝ), 1 / 2)).1 := by
      rw [hval, hval]
      push_cast
      have he0 : (e : ℝ) ≠ 0 := Int.cast_ne_zero.2 he
      have hdiv : (T₀ - r) / e * e = T₀ - r := div_mul_cancel₀ _ he0
      rcases lt_or_gt_of_ne he0 with hneg | hpos
      · exact mem_uIcc.2 (Or.inr ⟨by nlinarith, by nlinarith⟩)
      · exact mem_uIcc.2 (Or.inl ⟨by nlinarith, by nlinarith⟩)
    obtain ⟨x, -, hx⟩ := intermediate_value_uIcc hcont.continuousOn hmem
    exact ⟨x, hx⟩
  have hu := hbound 1 (Or.inl rfl) (x, 1 / 2) (Ioo_subset_Icc_self hhalf)
  have hl := hbound (-1) (Or.inr rfl) (x, 1 / 2) (Ioo_subset_Icc_self hhalf)
  rw [hx, hT₀, max_self] at hu hl
  obtain ⟨w, hw, d, hd, hKw⟩ := hpush (x, 1 / 2) hhalf 1
  have hwu := hbound 1 (Or.inl rfl) w (Ioo_subset_Icc_self hw)
  rw [hKw] at hwu
  simp only [hx, hT₀, max_self] at hwu
  linarith

end BorderedFloer.CurvePosition
