/-
A knot of a crossingless link which bounds a disc with at most one puncture is a scalar.
-/
import Canon.Skein.RogerYang
import Canon.Skein.RogerYang.Simple
import Canon.Lemmas.Skein.RogerYang.Span.Induction
import Canon.Lemmas.Skein.RogerYang.Span.Merge.Ball
import Canon.Bridge.Proofs.RogerYang.Disc.PlaneChart
import Canon.Lemmas.Skein.RogerYang.Span.Disc.Lift
import Canon.Lemmas.Skein.RogerYang.Span.Disc.Shrink

/-!
# Removing an inessential knot

In a crossingless link a knot whose shadow bounds a disc with at most one puncture is lifted
above the rest and shrunk to a small flat annulus round the puncture, or round a point free of
punctures.  So the class of the link is a scalar multiple of the class of the link without it.

## Main statements

* `Skein.RogerYang.Disc.exists_smul_of_disc`: the knot is a scalar.
* `Skein.RogerYang.Disc.exists_fewerKnots_of_disc`: the same with the number of knots.
-/

open scoped Manifold ContDiff
open Set Metric Function Topology Skein.RogerYang.Straighten Skein.RogerYang.Span
  Skein.RogerYang.Merge

noncomputable section

namespace Skein.RogerYang.Disc

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- The image of the standard annulus under a box in a chart is a round annulus at one height. -/
theorem image_standardAnnulus {ψ : ℂ → Sbar} {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}
    {r σ T : ℝ} (hr : 0 < r) (hσ : |σ| = 1)
    (hφ : ∀ p ∈ standardBall, φ p = (ψ ⟨r * σ * p 0, r * p 1⟩, T + p 2)) :
    φ '' standardAnnulus = (fun w => (ψ w, T)) '' {w | r ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * r} := by
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self σ, hσ, one_mul]
  have hball : standardAnnulus ⊆ standardBall := fun p ⟨h2, _, h⟩ k => by
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    fin_cases k <;> dsimp at h2 h ⊢ <;>
      nlinarith [mul_self_nonneg (p.ofLp 0), mul_self_nonneg (p.ofLp 1), h2]
  have hnorm : ∀ x y : ℝ, ‖(⟨r * σ * x, r * y⟩ : ℂ)‖ = r * √(x * x + y * y) := fun x y => by
    rw [Complex.norm_def, Complex.normSq_mk, show r * σ * x * (r * σ * x) + r * y * (r * y) =
      r * r * ((σ * σ) * (x * x) + y * y) by ring, hσ2, one_mul, Real.sqrt_mul (by positivity),
      Real.sqrt_mul_self hr.le]
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [hφ p (hball hp), hp.1, add_zero]
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩ <;> rw [hnorm]
    · exact le_mul_of_one_le_right hr.le (Real.one_le_sqrt.2 hp.2.1)
    · rw [mul_comm 2 r]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨zero_le_two, by linarith [hp.2.2]⟩)
        hr.le
  · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
    have hw : (⟨r * σ * (σ * w.re / r), r * (w.im / r)⟩ : ℂ) = w :=
      Complex.ext (by field_simp; rw [sq σ, hσ2]; ring) (by field_simp)
    have hn := hnorm (σ * w.re / r) (w.im / r)
    rw [hw] at hn
    set S := σ * w.re / r * (σ * w.re / r) + w.im / r * (w.im / r) with hS
    have hS0 : 0 ≤ S := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have hp : (!₂[σ * w.re / r, w.im / r, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standardAnnulus := by
      refine ⟨by simp, ?_, ?_⟩
      · rw [hn] at h1
        simpa [hS] using Real.one_le_sqrt.1 (le_of_mul_le_mul_left (by linarith) hr)
      · rw [hn] at h2
        have := (Real.sqrt_le_iff.1
          (le_of_mul_le_mul_left (show r * √S ≤ r * 2 by linarith) hr)).2
        simp [hS] at this ⊢
        linarith
    exact ⟨_, hp, by rw [hφ _ (hball hp)]; simp [hw]⟩

variable [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar} {k m : ℕ}
  {c : Fin (k + 1) → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ} {L : Link V}

/-- A crossingless link without one of its knots is crossingless. -/
theorem IsCrossingless.comp_succAbove (h : L.IsCrossingless c a) (i : Fin (k + 1)) :
    (linkOf (IsLinkParam.comp_knots h.1
      (Fin.succAbove_right_injective (p := i)))).IsCrossingless
        (fun j => c (i.succAbove j)) a := by
  obtain ⟨hP, -, hvc, hva, hinj⟩ := h
  refine ⟨IsLinkParam.comp_knots hP Fin.succAbove_right_injective, rfl, fun j => hvc _, hva,
    fun x hx y hy => hinj x ?_ y ?_⟩
  all_goals
    first
      | exact hx.imp (fun hx => (mem_iUnion.1 hx).elim fun j hj => mem_iUnion.2 ⟨_, hj⟩) id
      | exact hy.imp (fun hy => (mem_iUnion.1 hy).elim fun j hj => mem_iUnion.2 ⟨_, hj⟩) id

variable [SecondCountableTopology Sbar] (o : Manifold.Orientation (𝓡 2) Sbar) (R : Type*)
  [CommRing R] (s : Rˣ) (u : V → Rˣ)

/-- The shadow loop of a knot bounding a disc with at most one puncture, read in a chart centred
at that puncture, or at a point free of punctures. -/
theorem exists_discChart (hV : V.Finite) {d : C(closedBall (0 : ℂ) 1, Sbar)} (hd : IsEmbedding d)
    {γ : ℝ → Sbar} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ) (hper : Periodic γ 1)
    (hinj : ∀ s t, γ s = γ t → ∃ l : ℤ, t = s + l)
    (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ) ≠ 0) (hγV : ∀ t, γ t ∉ V)
    (hrim : d '' {z | ‖(z : ℂ)‖ = 1} = range γ)
    (hsub : (d '' {z | ‖(z : ℂ)‖ < 1} ∩ V).Subsingleton) :
    ∃ (v : Sbar) (χ : OpenPartialHomeomorph Sbar ℂ) (c₀ : ℂ) (z : ℝ → ℂ),
      IsEndChart (insert v V) χ v ∧ ‖c₀‖ < 1 ∧ closedBall (-c₀) 1 ⊆ χ.target ∧
      ContDiff ℝ ∞ z ∧ Periodic z 1 ∧ (∀ x, ‖z x‖ = 1) ∧
      (∀ x y, z x = z y → ∃ l : ℤ, y = x + l) ∧ (∀ x, deriv z x ≠ 0) ∧
      (∀ w : ℂ, ‖w‖ = 1 → ∃ x, z x = w) ∧ ∀ x, χ.symm (-c₀ + z x) = γ x := by
  classical
  obtain ⟨Ψ, hΨs, hΨc, hΨi, -, hΨS, hΨB⟩ := exists_planeChart hd hγ hper hinj himm hrim
  obtain ⟨v, hv, hvV⟩ : ∃ v ∈ Ψ '' ball 0 1, ∀ y ∈ Ψ '' closedBall 0 1, y ∈ V → y = v := by
    have key : ∀ y ∈ Ψ '' closedBall 0 1, y ∈ V → y ∈ d '' {z | ‖(z : ℂ)‖ < 1} ∩ V := by
      rintro _ ⟨w, hw, rfl⟩ hwV
      rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h | h
      · exact ⟨hΨB ▸ mem_image_of_mem Ψ (mem_ball_zero_iff.2 h), hwV⟩
      · obtain ⟨t, ht⟩ : Ψ w ∈ range γ :=
          hΨS ▸ mem_image_of_mem Ψ (mem_sphere_zero_iff_norm.2 h)
        exact absurd hwV (ht ▸ hγV t)
    rcases (d '' {z | ‖(z : ℂ)‖ < 1} ∩ V).eq_empty_or_nonempty with h | ⟨v, hv⟩
    · exact ⟨Ψ 0, mem_image_of_mem Ψ (mem_ball_self one_pos),
        fun y hy hyV => absurd (key y hy hyV) (by simp [h])⟩
    · exact ⟨v, hΨB ▸ hv.1, fun y hy hyV => hsub (key y hy hyV) hv⟩
  obtain ⟨c₀, hc₀, rfl⟩ := hv
  rw [mem_ball_zero_iff] at hc₀
  have hcl : IsClosed (V \ {Ψ c₀}) := (hV.sdiff).isClosed
  let χ : OpenPartialHomeomorph Sbar ℂ :=
    ((Homeomorph.addRight c₀).toOpenPartialHomeomorph.trans Ψ).symm.restrOpen (V \ {Ψ c₀})ᶜ
      hcl.isOpen_compl
  have hχs : ∀ w, χ.symm w = Ψ (w + c₀) := fun w => rfl
  have hχf : ∀ x, χ x = Ψ.symm x - c₀ := fun x => (sub_eq_add_neg _ _).symm
  have hc₀s : c₀ ∈ Ψ.source := hΨs (mem_closedBall_zero_iff.2 hc₀.le)
  have hmem : ∀ w, w + c₀ ∈ closedBall (0 : ℂ) 1 → w ∈ χ.target := fun w hw => by
    refine ⟨⟨trivial, hΨs hw⟩, fun hc => ?_⟩
    exact hc.2 (hvV _ (mem_image_of_mem Ψ hw) hc.1)
  have hz : ∀ x, γ x ∈ Ψ '' sphere 0 1 := fun x => hΨS ▸ mem_range_self x
  have hzT : ∀ x, γ x ∈ Ψ.target := fun x =>
    (image_mono (sphere_subset_closedBall.trans hΨs) |>.trans Ψ.image_source_eq_target.subset)
      (hz x)
  have hzn : ∀ x, ‖Ψ.symm (γ x)‖ = 1 := fun x => by
    obtain ⟨w, hw, e⟩ := hz x
    rw [← e, Ψ.left_inv (hΨs (sphere_subset_closedBall hw))]
    exact mem_sphere_zero_iff_norm.1 hw
  have hzs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun x => Ψ.symm (γ x) := by
    rw [← contMDiffOn_univ]
    exact hΨi.comp hγ.contMDiffOn fun x _ => hzT x
  refine ⟨Ψ c₀, χ, c₀, fun x => Ψ.symm (γ x), ⟨⟨⟨Ψ.map_source hc₀s, trivial⟩, fun h => h.2 rfl⟩,
      ?_, ?_, ?_, ?_⟩, hc₀, fun w hw => hmem w ?_, hzs.contDiff,
    fun x => by simp only [hper x], hzn,
    fun x y h => hinj x y (Ψ.symm.injOn (hzT x) (hzT y) h), fun x h => himm x ?_, fun w hw => ?_,
    fun x => ?_⟩
  · rw [hχf, Ψ.left_inv hc₀s, sub_self]
  · exact ((contDiff_id.sub contDiff_const : ContDiff ℝ ∞ fun w : ℂ => w - c₀).contMDiff.comp_contMDiffOn
      (hΨi.mono fun x hx => hx.1.1)).congr fun x _ => hχf x
  · exact (hΨc.comp ((contDiff_id.add contDiff_const :
      ContDiff ℝ ∞ fun w : ℂ => w + c₀).contMDiff.contMDiffOn) fun w hw => hw.1.2).congr
        fun w _ => hχs w
  · rintro x ⟨hx, rfl | hxV⟩
    · rfl
    · by_contra hne
      exact hx.2 ⟨hxV, hne⟩
  · rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add] at hw
    exact mem_closedBall_zero_iff.2 hw
  · have hfun : γ = Ψ ∘ fun x => Ψ.symm (γ x) := funext fun y => (Ψ.right_inv (hzT y)).symm
    have hd0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun x => Ψ.symm (γ x)) x (1 : ℝ) = 0 := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ (fun x => Ψ.symm (γ x)) x (1 : ℝ) = 0
      exact fderiv_apply_one_eq_deriv.trans h
    rw [hfun, mfderiv_comp x ((hΨc.mdifferentiableOn (by simp)).mdifferentiableAt
      (Ψ.open_source.mem_nhds (hΨs (mem_closedBall_zero_iff.2 (hzn x).le))))
      (hzs.mdifferentiableAt (by simp))]
    exact (congrArg (fun r => mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Ψ (Ψ.symm (γ x)) r) hd0).trans (map_zero _)
  · obtain ⟨x, hx⟩ : Ψ w ∈ range γ := hΨS ▸ mem_image_of_mem Ψ (mem_sphere_zero_iff_norm.2 hw)
    exact ⟨x, by simp only [hx]; exact Ψ.left_inv (hΨs (mem_closedBall_zero_iff.2 hw.le))⟩
  · rw [hχs, add_comm (-c₀), neg_add_cancel_right]
    exact Ψ.right_inv (hzT x)

/-- **A knot bounding a disc with at most one puncture is a scalar**: the class of a crossingless
link is a multiple of that of the link without this knot. -/
theorem exists_smul_of_disc (hV : V.Finite) (h : L.IsCrossingless c a) (i : Fin (k + 1))
    {d : C(closedBall (0 : ℂ) 1, Sbar)} (hd : IsEmbedding d)
    (hrim : d '' {z | ‖(z : ℂ)‖ = 1} = range fun x => (c i (x, 0)).1)
    (hsub : (d '' {z | ‖(z : ℂ)‖ < 1} ∩ V).Subsingleton) :
    ∃ r : R, SkeinModule.mk o R s u L = r • SkeinModule.mk o R s u (linkOf
      (IsLinkParam.comp_knots h.1 (Fin.succAbove_right_injective (p := i)))) := by
  obtain ⟨hreg, -⟩ := IsCrossingless.core_regular h i
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ fun x => (c i (x, 0)).1 :=
    (contMDiff_fst.comp (h.1.1.1 i)).comp
      (contDiff_id.prodMk contDiff_const : ContDiff ℝ ∞ fun x : ℝ => (x, (0 : ℝ))).contMDiff
  obtain ⟨v, χ, c₀, z, hχ, hc₀, htgt, hz, hzp, hzn, hzi, hzd, hzr, hzγ⟩ :=
    exists_discChart (V := V) hV hd hγ (fun x => by simp only [h.1.1.2.1]) (fun x y e =>
      IsCrossingless.core_injective h i e) hreg
      (fun x => h.1.2.1 _ ⟨i, x, 0, by simp, rfl⟩) hrim hsub
  set hrest := IsLinkParam.comp_knots h.1 (Fin.succAbove_right_injective (p := i))
  -- the rest lies below
  obtain ⟨B, hB⟩ : ∃ B, ∀ p ∈ bandSystemSet (fun j => c (i.succAbove j)) a, p.2 ≤ B := by
    have hc : IsCompact (bandSystemSet (fun j => c (i.succAbove j)) a) := by
      refine (bandSet_eq_iUnion (fun j => c (i.succAbove j)) ▸
        isCompact_iUnion fun j => hrest.1.isCompact_band j).union (isCompact_iUnion fun j => ?_)
      exact (isCompact_Icc.prod isCompact_Icc : IsCompact bandRect).image_of_continuousOn
        (hrest.2.2.1 j).continuousOn
    obtain ⟨B, hB⟩ := (hc.image continuous_snd).bddAbove
    exact ⟨B, fun p hp => hB (mem_image_of_mem _ hp)⟩
  set T := B + 4
  obtain ⟨ε, hlift, hε, hcls⟩ := IsCrossingless.exists_lift h i T
  obtain ⟨σ, r₀, hσ, hr₀, hballs⟩ := exists_isPunctureBall o hχ (mem_insert v V)
  set r := min r₀ ((1 - ‖c₀‖) / 2)
  have hr : 0 < r := lt_min hr₀ (by linarith)
  obtain ⟨𝒞, hsm, h0, hband, hoff, hlast⟩ := exists_shrink hχ htgt hc₀ hz hzp hzn hzi hzd hzr hr
    (by linarith [min_le_right r₀ ((1 - ‖c₀‖) / 2)]) hε T
  obtain ⟨φ, hφ, -, hφval⟩ := hballs r ⟨hr, min_le_left _ _⟩ (fun t => T + t)
    (contDiff_const.add contDiff_id) (fun t => by simp)
  have hupd : ∀ j, update c i (fun q => ((c i (q.1, 0)).1, T + ε * q.2)) (i.succAbove j) =
      c (i.succAbove j) := fun j => update_of_ne (Fin.succAbove_ne i j) _ _
  obtain ⟨hfin, hcls'⟩ := mk_eq_of_knotFamily hlift (L := linkOf hlift) rfl i hsm
    (fun x t ht => by rw [h0 x t ht, hzγ x, update_self]) hband
    (fun w hw p hp hpV => (hoff w hw p hp).1 (mem_insert_of_mem _ hpV))
    (fun w hw => by
      simp only [hupd]
      refine disjoint_left.2 fun p hp hp' => ?_
      have h1 := (abs_le.1 (hoff w hw p hp).2).1
      linarith [hB p hp'])
  set L' := linkOf hrest
  have hset : (linkOf hfin).1 = L'.1 ∪ φ '' standardAnnulus := by
    change bandSystemSet _ a = bandSystemSet _ a ∪ _
    rw [bandSystemSet_update, union_comm, image_standardAnnulus (ψ := χ.symm) (T := T) hr hσ
      fun p hp => (hφval p hp).2, ← hlast]
    simp only [hupd]
  have hdis : Disjoint (φ '' standardBall) L'.1 := disjoint_left.2 fun q hq hq' => by
    obtain ⟨p, hp, rfl⟩ := hq
    have h1 := (abs_le.1 (hp 2)).1
    have h2 := hB _ hq'
    rw [(hφval p hp).2] at h2
    simp only at h2
    linarith
  rw [← mk_eq_of_linkClass_eq (hcls'.trans hcls)]
  by_cases hvV : v ∈ V
  · rw [insert_eq_of_mem hvV] at hφ
    refine ⟨((s ^ 2 : Rˣ) : R) + ((s⁻¹ ^ 2 : Rˣ) : R), ?_⟩
    have h0 := (Submodule.Quotient.mk_eq_zero (Submodule.span R (relators o R s u))).2
      (Submodule.subset_span (Or.inr ⟨⟨v, hvV⟩, L', linkOf hfin, ⟨φ, hφ, hdis, hset⟩, rfl⟩))
    rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, sub_eq_zero] at h0
    exact h0
  · refine ⟨-(((s ^ 4 : Rˣ) : R) + ((s⁻¹ ^ 4 : Rˣ) : R)), ?_⟩
    have hoffV : ∀ p ∈ standardBall, (φ p).1 ∉ V := fun p hp hpV => by
      obtain ⟨ψ, hψ, -, hψv, hψe, hiff⟩ := hφ.2
      obtain ⟨e0, e1⟩ := (hiff p hp).1 (mem_insert_of_mem _ hpV)
      rw [hψe p, e0, e1] at hpV
      exact hvV (hψv ▸ hpV)
    have h0 := (Submodule.Quotient.mk_eq_zero (Submodule.span R (relators o R s u))).2
      (Submodule.subset_span (Or.inl (Or.inr
        ⟨L', linkOf hfin, ⟨φ, hφ.1, hoffV, hdis, hset⟩, rfl⟩)))
    rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, add_eq_zero_iff_eq_neg] at h0
    rw [neg_smul]
    exact h0

/-- **An inessential knot can be removed** from a crossingless link with simple ends, at the cost
of a scalar. -/
theorem exists_fewerKnots_of_disc {S : Type*} {ι : S → Sbar}
    (hfin : ((range ι)ᶜ).Finite) (u : ↥(range ι)ᶜ → Rˣ) (L : Link (range ι)ᶜ) (n m : ℕ)
    (c : Fin n → ℝ × ℝ → Sbar × ℝ) (a : Fin m → ℝ × ℝ → Sbar × ℝ) (i : Fin n)
    (hL : L.IsCrossingless c a) (ha : HasSimpleEnds a)
    (hdisc : ∃ d : C(closedBall (0 : ℂ) 1, Sbar), IsEmbedding d ∧
      d '' {z | ‖(z : ℂ)‖ = 1} = range (fun x => (c i (x, 0)).1) ∧
      (d '' {z | ‖(z : ℂ)‖ < 1} \ range ι).Subsingleton) :
    ∃ (L' : Link (range ι)ᶜ) (n' m' : ℕ) (c' : Fin n' → ℝ × ℝ → Sbar × ℝ)
      (a' : Fin m' → ℝ × ℝ → Sbar × ℝ) (r : R), n' < n ∧ L'.IsCrossingless c' a' ∧
        HasSimpleEnds a' ∧ SkeinModule.mk o R s u L = r • SkeinModule.mk o R s u L' := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := i.pos; omega⟩
  obtain ⟨d, hd, hrim, hsub⟩ := hdisc
  obtain ⟨r, hr⟩ := exists_smul_of_disc o R s u hfin hL i hd hrim
    (by rwa [Set.sdiff_eq] at hsub)
  exact ⟨_, k, m, _, a, r, Nat.lt_succ_self k, IsCrossingless.comp_succAbove hL i, ha, hr⟩

end Skein.RogerYang.Disc
