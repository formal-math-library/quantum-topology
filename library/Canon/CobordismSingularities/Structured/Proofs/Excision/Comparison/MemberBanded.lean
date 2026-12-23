import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.MemberStrata
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.Banded
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.TimedCoords
import Canon.Lemmas.CobordismProgram.Fold.SmallFunction

/-!
# Structured configurations are banded in coordinates

The members of a family of structured configurations over the extended simplex have one smooth
width, of the times and the parameters, of exact collars, and in coordinates with the times their
doubled strata are strata with bands of this width.

## Main definitions

* `CobordismSingularities.Structured.Excision.configCoords n hk`: the coordinates of the doubles.
* `CobordismSingularities.Structured.Excision.HasConfigWidth v G ε`: one width for all bands.

## Main results

* `IsConfigFamily.exists_configWidth`: there is a width.
* `HasConfigWidth.isBandedStrata`, `HasConfigWidth.isWidthOn`, `HasConfigWidth.isSmoothAlong`:
  the doubles are banded, and smooth where the tuple is.
-/

open Set Filter Canon Canon.Bordism HigherBord
open CobordismLow
open CobordismSingularities.Excision (configStratum chartBox isOpen_chartBox timeBox)
open CobordismSingularities.Generic (InLevel signFlip IsRadialSigns levelProj tangentSpan
  map_mem_tangentSpan)
open CobordismSingularities.StrataSmoothing (standardCoords radialIndex StrataCoords)
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k m l M : ℕ} {X : ConfigShape n k} {K : Fin n → ℕ}

variable (n) in
/-- The coordinates of the doubles of configurations, with the times. -/
def configCoords (hk : k ≤ M) : StrataCoords ((Fin M → ℝ) × (Fin n → ℝ)) k :=
  (standardCoords hk ∅ (fun _ h ↦ h.elim)).timed n

/-- The projection to the coordinates of a stratum is the projection to its level. -/
theorem configCoords_proj (hk : k ≤ M) (j : Fin (k + 1)) (v : (Fin M → ℝ) × (Fin n → ℝ)) :
    (configCoords n hk).proj j v = levelProj k M n j v := by
  refine Prod.ext (funext fun p ↦ ?_) rfl
  show StrataSmoothing.coordinateProjections M k ∅ j v.1 p = _
  rw [StrataSmoothing.coordinateProjections_apply, Generic.levelProj_fst]
  simp only [Set.sdiff_empty, CobordismSingularities.Excision.mem_stratumCoords_iff_inLevel]

/-- The radial coordinate is a coordinate of the position. -/
theorem configCoords_radial (hk : k ≤ M) (i : Fin k) (v : (Fin M → ℝ) × (Fin n → ℝ)) :
    (configCoords n hk).radial i v = v.1 (radialIndex hk i) := by
  rw [configCoords, StrataCoords.timed_radial]
  show StrataSmoothing.dotForm M (Pi.single (radialIndex hk i) 1) v.1 = _
  simp [StrataSmoothing.dotForm_apply, Pi.single_apply]

/-- Moving a radial coordinate changes this coordinate. -/
theorem configCoords_slide (hk : k ≤ M) (i : Fin k) (a : ℝ) (v : (Fin M → ℝ) × (Fin n → ℝ)) :
    (configCoords n hk).slide i a v = (Function.update v.1 (radialIndex hk i) a, v.2) := by
  rw [StrataCoords.slide, configCoords_radial]
  refine Prod.ext (funext fun p ↦ ?_) ?_
  · show v.1 p + (a - v.1 (radialIndex hk i)) • (Pi.single (radialIndex hk i) 1 : Fin M → ℝ) p = _
    rcases eq_or_ne p (radialIndex hk i) with rfl | h <;> simp [*]
  · show v.2 + _ • (0 : Fin n → ℝ) = v.2
    rw [smul_zero, add_zero]

/-- The signs negating one coordinate. -/
theorem isRadialSigns_update_one {p : Fin M} (hp : (p : ℕ) < k) :
    IsRadialSigns k (Function.update (1 : Fin M → ℝ) p (-1)) := fun q ↦ by
  rcases eq_or_ne q p with rfl | h
  · exact ⟨by simp, fun hq ↦ absurd hp (not_lt.2 hq)⟩
  · simp [h]

/-- A reflection negates the radial coordinate. -/
theorem configCoords_flip (hk : k ≤ M) (i : Fin k) (v : (Fin M → ℝ) × (Fin n → ℝ)) :
    (configCoords n hk).flip i v =
      signFlip n (Function.update (1 : Fin M → ℝ) (radialIndex hk i) (-1)) v := by
  rw [StrataCoords.flip_apply, configCoords_radial]
  refine Prod.ext (funext fun p ↦ ?_) ?_
  · rw [Generic.signFlip_fst]
    show v.1 p - (2 * v.1 (radialIndex hk i)) • (Pi.single (radialIndex hk i) 1 : Fin M → ℝ) p = _
    rcases eq_or_ne p (radialIndex hk i) with rfl | h
    · simp only [Pi.single_eq_same, Function.update_self, smul_eq_mul]
      ring
    · simp [h]
  · show v.2 - _ • (0 : Fin n → ℝ) = v.2
    rw [smul_zero, sub_zero]

/-- **One width.** A smooth function of times and parameters, positive on the box, below which
there the collars of all parts are exact. -/
structure HasConfigWidth (v : ExtSimplex l → ConfigMember X m K)
    (G : ParamFamily n n m K (ExtSimplex l)) (ε : (Fin n → ℝ) × (Fin l → ℝ) → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ε
  pos : ∀ q ∈ chartBox G.grid, 0 < ε q
  collar : ∀ q ∈ chartBox G.grid, ∀ β i,
    IsCollarAt (v ((ExtSimplex.chart l).symm q.2)) β i q.1 (ε q)

variable {v : ExtSimplex l → ConfigMember X m K} {G : ParamFamily n n m K (ExtSimplex l)}
  {ε : (Fin n → ℝ) × (Fin l → ℝ) → ℝ}

/-- **A width exists.** -/
theorem IsConfigFamily.exists_configWidth (hv : IsConfigFamily v)
    (hG : G.member = fun s ↦ (v s).base) : ∃ ε, HasConfigWidth v G ε := by
  classical
  let Φ : (Fin n → ℝ) × (Fin l → ℝ) → ℝ → Prop := fun q c ↦
    ∀ x : Fin m × Fin k, IsCollarAt (v ((ExtSimplex.chart l).symm q.2)) x.1 x.2 q.1 c
  have hmono : ∀ q c c', c' ≤ c → Φ q c → Φ q c' := fun _ _ _ hc h x ↦ (h x).mono hc
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun q : chartBox G.grid ↦ {c : ℝ | 0 < c ∧ Φ q c})
    (fun q ↦ convex_iff_ordConnected.2 ⟨fun a ha b hb c hc ↦
      ⟨ha.1.trans_le hc.1, hmono _ b c hc.2 hb.2⟩⟩) fun q ↦ by
      have hbox : q.1.1 ∈ timeBox (v ((ExtSimplex.chart l).symm q.1.2)).base := by
        rw [← show G.member ((ExtSimplex.chart l).symm q.1.2) = _ from congrFun hG _]
        exact q.2
      let f : chartBox G.grid → (Fin n → ℝ) × ExtSimplex l :=
        fun q' ↦ (q'.1.1, (ExtSimplex.chart l).symm q'.1.2)
      have hf : Continuous f := (continuous_fst.comp continuous_subtype_val).prodMk
        ((ExtSimplex.chart l).symm.continuous.comp (continuous_snd.comp continuous_subtype_val))
      choose c hc hcev using fun x : Fin m × Fin k ↦ hv.collar x.1 x.2 (f q) hbox
      let w : Option (Fin m × Fin k) → ℝ := fun o ↦ o.elim 1 c
      have hle : ∀ o, Finset.univ.inf' Finset.univ_nonempty w ≤ w o := fun o ↦
        Finset.inf'_le w (Finset.mem_univ o)
      refine ⟨Finset.univ.inf' Finset.univ_nonempty w, ?_⟩
      filter_upwards [eventually_all.2 fun x ↦ (hf.tendsto q).eventually (hcev x)] with q' hc'
      refine ⟨(Finset.lt_inf'_iff _).2 fun o _ ↦ ?_, fun x ↦ (hc' x).mono (hle (some x))⟩
      match o with
      | none => exact one_pos
      | some x => exact hc x
  let g' : (Fin n → ℝ) × (Fin l → ℝ) → ℝ := fun q ↦
    if h : q ∈ chartBox G.grid then g ⟨q, h⟩ else 0
  have hg' : ∀ q : chartBox G.grid, g' q = g q := fun q ↦ dif_pos q.2
  obtain ⟨ε, hε, hpos, hle⟩ := CobordismProgram.Fold.exists_contDiff_small
    (isOpen_chartBox G.grid) (ε := g')
    (continuousOn_iff_continuous_domRestrict.2 (g.continuous.congr fun q ↦ (hg' q).symm))
    fun q hq ↦ (hg' ⟨q, hq⟩) ▸ (hg ⟨q, hq⟩).1
  have hΦ : ∀ q ∈ chartBox G.grid, Φ q (ε q) := fun q hq ↦
    hmono q _ _ ((hle q hq).1.trans_eq (hg' ⟨q, hq⟩)) (hg ⟨q, hq⟩).2
  exact ⟨ε, hε, hpos, fun q hq β i ↦ hΦ q hq (β, i)⟩

/-- The width in coordinates is a width of bands over the box. -/
theorem HasConfigWidth.isWidthOn (h : HasConfigWidth v G ε) (hk : k ≤ M) :
    (configCoords n hk).IsWidthOn {q | (q.1.2, q.2) ∈ chartBox G.grid}
      fun q ↦ ε (q.1.2, q.2) where
  isOpen := (isOpen_chartBox G.grid).preimage (by fun_prop)
  smooth := IsSmoothAlongFibres.of_contDiff_param
    (g := fun x : ((Fin M → ℝ) × (Fin n → ℝ)) × (Fin l → ℝ) ↦ ε (x.1.2, x.2))
    (h.smooth.comp (contDiff_fst.snd.prodMk contDiff_snd)) continuous_id _
  pos _ hq := h.pos _ hq
  proj j q hq := by
    rw [mem_ofPred_eq, configCoords_proj, Generic.levelProj_snd]
    exact ⟨hq, rfl⟩
  slide i a q hq := by
    rw [mem_ofPred_eq, configCoords_slide]
    exact ⟨hq, rfl⟩

section Banded

variable (hv : IsConfigFamily v) (hX : IsLinkData X) (hkn : k ≤ n)
  (hG : G.member = fun s ↦ (v s).base)
  (hN : ∀ β, IsParamFamilyIn n (n + 2 + M) G.grid (G.part β)) (hε : HasConfigWidth v G ε)

include hv hX hkn hG hN hε

/-- **Bands.** Where a radial coordinate is below the width, a double projects to the deeper one,
onto its tangent space, and is kept by moving the coordinate below the width. -/
theorem HasConfigWidth.band {i : Fin k} {j : ℕ} (hji : j ≤ i) {z : (Fin M → ℝ) × (Fin n → ℝ)}
    {s : Fin l → ℝ} (hz : (z, s) ∈ doubleSet v j) {ρ : Fin M}
    (hρ : (ρ : ℕ) = radialCoord k i) (hzρ : |z.1 ρ| < ε (z.2, s)) :
    (levelProj k M n ((i : ℕ) + 1) z, s) ∈ doubleSet v ((i : ℕ) + 1) ∧
      (∀ a : ℝ, |a| < ε (z.2, s) → ((Function.update z.1 ρ a, z.2), s) ∈ doubleSet v j) ∧
      (tangentSpan {y | (y, s) ∈ doubleSet v j} z).map
          (levelProj k M n ((i : ℕ) + 1)).toLinearMap =
        tangentSpan {y | (y, s) ∈ doubleSet v ((i : ℕ) + 1)} (levelProj k M n ((i : ℕ) + 1) z) := by
  set I := (i : ℕ) + 1
  obtain ⟨σ, hσ, hσv⟩ := hv.exists_member_config ((ExtSimplex.chart l).symm s)
  let t₀ : Canon.TopologicalSimplex (SimplexCategory.mk 0).len := stdSimplex.vertex 0
  have hiff : ∀ {W : Set (Fin n → ℝ)} {d : ℕ} {y : (Fin M → ℝ) × (Fin n → ℝ)},
      y ∈ configStratum (tagValues σ) W t₀ d ↔ y.2 ∈ W ∧ (y, s) ∈ doubleSet v d :=
    mem_configStratum_iff_doubleSet (hσv t₀)
  have hchart := isChartBound_member hG hN (hσv t₀) fun t ↦ (hσv t).trans (hσv t₀).symm
  -- a window on which a width beyond the point works
  have key : ∀ c, |z.1 ρ| ≤ c → c < ε (z.2, s) → ∃ W : Set (Fin n → ℝ), ∃ w,
      IsOpen W ∧ z.2 ∈ W ∧ c < w ∧ HasExactCollar σ t₀ W w := fun c hc hcε ↦ by
    obtain ⟨w, hcw, hwε⟩ := exists_between hcε
    let f : (Fin n → ℝ) → (Fin n → ℝ) × (Fin l → ℝ) := fun t ↦ (t, s)
    have hf : Continuous f := by fun_prop
    refine ⟨f ⁻¹' chartBox G.grid ∩ {t | w < ε (t, s)}, w,
      ((isOpen_chartBox G.grid).preimage hf).inter
        (isOpen_lt continuous_const (hε.smooth.continuous.comp hf)),
      ⟨coordBase_mem_chartBox hG hN hz, hwε⟩, hcw, fun i' β x hxW hxs hcd hx ↦ ?_⟩
    have h := hε.collar _ hxW.1 β i' (x.1.1, x.2) rfl hcd (hx.trans hxW.2)
    rw [mem_coneSet_iff]
    simp only [mem_strata_iff, hxs, hσv]
    exact h
  obtain ⟨W, w, hW, hzW, hzw, hcol⟩ := key _ le_rfl hzρ
  have hw : 0 < w := (abs_nonneg _).trans_lt hzw
  have hstrat := hσ.isStratified hX hkn hchart hW hw hcol (e := fun _ ↦ |z.1 ρ| ^ 2)
    fun _ _ ↦ pow_lt_pow_left₀ hzw (abs_nonneg _) two_ne_zero
  have hρI : (ρ : ℕ) = k - I := hρ
  obtain ⟨hP, hlift⟩ := hstrat.levelProj_mem j I (Nat.lt_succ_of_le hji) i.isLt z
    (hiff.2 ⟨hzW, hz⟩) ρ hρI (sq_abs _).ge
  refine ⟨(hiff.1 hP).2, fun a ha ↦ ?_, ?_⟩
  · obtain ⟨W, w, -, hzW, hzw, hcol⟩ := key (max |z.1 ρ| |a|) (le_max_left _ _) (max_lt hzρ ha)
    set sg := CobordismSingularities.Excision.foldSigns k z.1
    have hsg : IsRadialSigns k sg := CobordismSingularities.Excision.isRadialSigns_foldSigns z.1
    have hρk : (ρ : ℕ) < k := by omega
    have hρ' : (signFlip n sg z).1 ρ = |z.1 ρ| := by
      rw [Generic.signFlip_fst]
      rcases (hsg ρ).1 with h | h <;>
        have h₀ := CobordismSingularities.Excision.foldSigns_mul_nonneg z.1 hρk <;>
        change 0 ≤ sg ρ * _ at h₀ <;> rw [h] at h₀ ⊢
      · rw [one_mul] at h₀ ⊢
        exact (abs_of_nonneg h₀).symm
      · rw [neg_one_mul] at h₀ ⊢
        exact (abs_of_nonpos (neg_nonneg.1 h₀)).symm
    have hm := (hiff.1 (hσ.update_mem_configStratum hkn hcol hji
      (hiff.2 ⟨(by simpa using hzW : (signFlip n sg z).2 ∈ W),
        hv.signFlip_mem_doubleSet hkn hz hsg⟩)
      (fun p hp ↦ by
        rw [Generic.signFlip_fst]
        exact CobordismSingularities.Excision.foldSigns_mul_nonneg z.1 hp)
      hρ (hρ' ▸ (le_max_left _ _).trans_lt hzw) (abs_nonneg a)
      ((le_max_right _ _).trans_lt hzw))).2
    have hsg' : IsRadialSigns k (Function.update sg ρ (if a < 0 then -1 else 1)) := fun p ↦ by
      rcases eq_or_ne p ρ with rfl | h
      · exact ⟨by split <;> simp_all, fun hp ↦ absurd hρk (not_lt.2 hp)⟩
      · simpa [h] using hsg p
    convert hv.signFlip_mem_doubleSet hkn hm hsg' using 2
    refine Prod.ext (funext fun p ↦ ?_) (by simp)
    rw [Generic.signFlip_fst]
    rcases eq_or_ne p ρ with rfl | h
    · simp only [Function.update_self]
      split
      · next h => rw [abs_of_neg h]; ring
      · next h => rw [abs_of_nonneg (not_lt.1 h), one_mul]
    · simp only [Function.update_of_ne h, Generic.signFlip_fst]
      rcases (hsg p).1 with h' | h' <;> simp [h']
  · have hloc : ∀ d (y : (Fin M → ℝ) × (Fin n → ℝ)) (O : Set ((Fin M → ℝ) × (Fin n → ℝ))),
        IsOpen O → y ∈ O → y.2 ∈ W → tangentSpan {y' | (y', s) ∈ doubleSet v d} y =
          tangentSpan (configStratum (tagValues σ) W t₀ d ∩ O) y := by
      intro d y O hO hy hyW
      rw [tangentSpan, tangentSpan, ← tangentConeAt_inter_nhds
        (((hW.preimage continuous_snd).inter hO).mem_nhds ⟨hyW, hy⟩)]
      congr 2
      exact Set.ext fun y' ↦ ⟨fun h ↦ ⟨hiff.2 ⟨h.2.1, h.1⟩, h.2.2⟩,
        fun h ↦ ⟨(hiff.1 h.1).2, (hiff.1 h.1).1, h.2⟩⟩
    set O := {y : (Fin M → ℝ) × (Fin n → ℝ) | |y.1 ρ| < w}
    have hO : IsOpen O := isOpen_lt (by fun_prop) continuous_const
    rw [hloc j z O hO hzw hzW, hloc I (levelProj k M n I z) univ isOpen_univ trivial
      (by rwa [Generic.levelProj_snd]), inter_univ]
    apply le_antisymm
    · refine Submodule.map_le_iff_le_comap.2 fun u hu ↦ map_mem_tangentSpan _ (fun y hy ↦ ?_) hu
      exact ((hσ.isStratified hX hkn hchart hW hw hcol (e := fun _ ↦ |y.1 ρ| ^ 2)
        fun _ _ ↦ pow_lt_pow_left₀ hy.2 (abs_nonneg _) two_ne_zero).levelProj_mem j I
          (Nat.lt_succ_of_le hji) i.isLt y hy.1 ρ hρI (sq_abs _).ge).1
    · intro u hu
      obtain ⟨u', hu', huu', -⟩ := hlift u hu 0
      refine ⟨u', ?_, huu'⟩
      show u' ∈ tangentSpan _ z
      rwa [tangentSpan, tangentConeAt_inter_nhds (hO.mem_nhds hzw)]

/-- **Configurations are banded.** The doubles of the members are strata with bands of the
width. -/
theorem HasConfigWidth.isBandedStrata (hk : k ≤ M) :
    (configCoords n hk).IsBandedStrata (fun j ↦ n - (j : ℕ))
      (fun j ↦ doubleSet (M := M) v j) {q | (q.1.2, q.2) ∈ chartBox G.grid}
      fun q ↦ ε (q.1.2, q.2) where
  dom _ _ hq := coordBase_mem_chartBox hG hN hq
  submanifold j := hv.isFibrewiseSubmanifold_doubleSet hG hN
    ((Nat.lt_succ_iff.1 j.isLt).trans hkn)
  support j q hq := by
    rw [configCoords_proj]
    refine Prod.ext (funext fun p ↦ ?_) rfl
    rw [Generic.levelProj_fst]
    split
    · rfl
    · next hp => exact (hv.support_doubleSet (z := q.1) (s := q.2) hq hp).symm
  flip_mem i j _ q hq := by
    rw [configCoords_flip]
    exact hv.signFlip_mem_doubleSet hkn hq (isRadialSigns_update_one (by
      show radialCoord k (i : ℕ) < k
      unfold radialCoord
      omega))
  proj_mem i j hji q hq hlt := by
    rw [configCoords_radial] at hlt
    rw [configCoords_proj]
    exact (hε.band hv hX hkn hG hN hji (z := q.1) hq rfl hlt).1
  slide_mem i j hji q hq hlt a ha := by
    rw [configCoords_radial] at hlt
    rw [configCoords_slide]
    exact (hε.band hv hX hkn hG hN hji (z := q.1) hq rfl hlt).2.1 a ha
  submersive i j hji q hq hlt := by
    rw [configCoords_radial] at hlt
    have hproj : (configCoords n hk).proj i.succ = levelProj k M n ((i : ℕ) + 1) :=
      ContinuousLinearMap.ext fun v ↦ configCoords_proj hk i.succ v
    rw [hproj]
    exact (hε.band hv hX hkn hG hN hji (z := q.1) hq rfl hlt).2.2

omit hX in
/-- Along the maps of parameters along which the tuple is smooth the banded doubles and their
width are smooth. -/
theorem HasConfigWidth.isSmoothAlong {Γ : Set ((Fin l → ℝ) → Fin l → ℝ)}
    (hΓ : ∀ ψ ∈ Γ, ContDiff ℝ ∞ ψ ∧
      IsSmoothFamilyOn n ((fun x : ((Fin (n + 2 + M) → ℝ) × (Fin n → ℝ)) × (Fin l → ℝ) ↦
        paramIncl (n + 2 + M) (x.1, (ExtSimplex.chart l).symm (ψ x.2))) ⁻¹' G.total) univ) :
    StrataCoords.IsSmoothAlong (fun j : Fin (k + 1) ↦ n - (j : ℕ))
      (fun j : Fin (k + 1) ↦ doubleSet (M := M) v (j : ℕ))
      {q | (q.1.2, q.2) ∈ chartBox G.grid} (fun q ↦ ε (q.1.2, q.2)) Γ := fun ψ hψ ↦
  ⟨(hΓ ψ hψ).1,
    (hε.smooth.comp (contDiff_fst.snd.prodMk ((hΓ ψ hψ).1.comp contDiff_snd))).contDiffOn,
    fun j ↦ hv.isSmoothFamilyOn_doubleSet hG hN ((Nat.lt_succ_iff.1 j.isLt).trans hkn)
      (hΓ ψ hψ).1.continuous (hΓ ψ hψ).2⟩

omit hX in
/-- Along maps of parameters into faces over which the tuple is smooth the banded doubles and
their width are smooth. -/
theorem HasConfigWidth.isSmoothAlong_of_faces {F : Finset (Fin (l + 1))}
    (hsm : ∀ j ∈ F, ∀ γ : (Fin l → ℝ) → ExtSimplex l, ContDiff ℝ ∞ (fun v ↦ (γ v).1) →
      (∀ v, (γ v).1 j = 0) → IsSmoothFamilyOn n
        {x : ((Fin (n + 2 + M) → ℝ) × (Fin n → ℝ)) × (Fin l → ℝ) |
          paramIncl (n + 2 + M) (x.1, γ x.2) ∈ G.total} univ)
    {Γ : Set ((Fin l → ℝ) → Fin l → ℝ)}
    (hΓ : ∀ ψ ∈ Γ, ∃ j ∈ F, ∃ γ : (Fin l → ℝ) → ExtSimplex l,
      ContDiff ℝ ∞ (fun v ↦ (γ v).1) ∧ (∀ v, (γ v).1 j = 0) ∧ ψ = ExtSimplex.chart l ∘ γ) :
    StrataCoords.IsSmoothAlong (fun j : Fin (k + 1) ↦ n - (j : ℕ))
      (fun j : Fin (k + 1) ↦ doubleSet (M := M) v (j : ℕ))
      {q | (q.1.2, q.2) ∈ chartBox G.grid} (fun q ↦ ε (q.1.2, q.2)) Γ := by
  refine hε.isSmoothAlong hv hkn hG hN fun ψ hψ ↦ ?_
  obtain ⟨j, hj, γ, hγ, hγj, rfl⟩ := hΓ ψ hψ
  refine ⟨contDiff_pi.2 fun i ↦ (contDiff_apply ℝ ℝ i.succ).comp hγ, ?_⟩
  convert hsm j hj γ hγ hγj using 1
  ext x
  simp only [mem_preimage, Function.comp_apply, Homeomorph.symm_apply_apply]
  rfl

end Banded

end CobordismSingularities.Structured.Excision
