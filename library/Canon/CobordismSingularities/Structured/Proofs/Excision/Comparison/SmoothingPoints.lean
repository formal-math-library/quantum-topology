import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.SmoothingBand
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SmoothFamilies
import Canon.Lemmas.Manifold.GermExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold

/-!
# The points of the strata along a smoothing of doubles

The inverse of the foot takes the folded points of a member to the folded points of the member
along the smoothing, with all stand-ins and signs, and over compact sets of times and parameters
it is cut off to a continuous family of smooth maps of the space of coordinates.

## Main results

* `IsDoubleSmoothing.standIn_and_foldedCoord`: the folded point is that of the foot moved.
* `IsDoubleSmoothing.overStandIn_mem_part`: moved folded points are in the members.
* `IsDoubleSmoothing.continuous_smoothingFoot`
* `IsDoubleSmoothing.exists_isSmoothFamily`: the inverses as smooth families.
-/

open Set Filter Canon Canon.Bordism HigherBord CobordismLow
open CobordismSingularities.Excision (coordPart IsStandIn chartBox isOpen_chartBox foldSigns fold
  placeCoord isRadialSigns_foldSigns foldSigns_mul_nonneg isStandIn_placeCoord coordPart_placeCoord)
open CobordismSingularities.Generic (InLevel signFlip IsRadialSigns)
open CobordismSingularities.StrataSmoothing (StrataCoords foot IsFootFamily IsFootInverse overBase
  radialIndex)
open scoped Topology unitInterval

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k m l M : ℕ}

/-- Folding is a change of the signs which make the first coordinates nonnegative, where the other
radial coordinates vanish. -/
theorem fold_extendZero_eq_signFlip {c : ℕ} {x : (Fin M → ℝ) × (Fin n → ℝ)}
    {sg : Fin M → ℝ} (hsg : IsRadialSigns k sg)
    (hpos : ∀ p : Fin M, (p : ℕ) < c → 0 ≤ sg p * x.1 p)
    (hzero : ∀ p : Fin M, c ≤ (p : ℕ) → (p : ℕ) < k → x.1 p = 0) :
    fold c (extendZero M x.1) = extendZero M (signFlip n sg x).1 := by
  funext p
  unfold fold
  by_cases hp : p < M
  · rw [show p = ((⟨p, hp⟩ : Fin M) : ℕ) from rfl, Generic.extendZero_val, Generic.extendZero_val,
      Generic.signFlip_fst]
    by_cases hpc : p < c
    · rw [if_pos hpc]
      have := hpos ⟨p, hp⟩ hpc
      rcases (hsg ⟨p, hp⟩).1 with h | h <;> rw [h] at this ⊢
      · rw [one_mul] at this ⊢
        exact abs_of_nonneg this
      · rw [neg_one_mul] at this ⊢
        exact abs_of_nonpos (neg_nonneg.1 this)
    · rw [if_neg hpc]
      by_cases hpk : p < k
      · simp [hzero ⟨p, hp⟩ (not_lt.1 hpc) hpk]
      · rw [(hsg ⟨p, hp⟩).2 (not_lt.1 hpk), one_mul]
  · simp [extendZero, hp]

/-- The radial coordinates beyond those of a stratum are not in its level. -/
theorem not_inLevel_of_le {j p : ℕ} (h₁ : k - j ≤ p) (h₂ : p < k) : ¬ InLevel k j p := by
  rintro (h | h) <;> omega

/-- The tags of two points less than one apart agree. -/
theorem tag_eq_of_abs_lt {j j' : ℕ} {y : ℕ → ℝ} (h : IsStandIn n j y)
    (hlt : |y 0 - (j' : ℝ)| < 1) : j = j' := by
  rw [h.tag, abs_lt] at hlt
  have h₁ : j < j' + 1 := by exact_mod_cast (show (j : ℝ) < j' + 1 by linarith)
  have h₂ : j' < j + 1 := by exact_mod_cast (show (j' : ℝ) < j + 1 by linarith)
  omega

/-- Putting coordinates over a stand-in is continuous. -/
theorem continuous_overStandIn :
    Continuous fun p : Ambient n × ((Fin M → ℝ) × (Fin n → ℝ)) ↦ overStandIn p.1 p.2 := by
  refine Continuous.prodMk (continuous_pi fun r ↦ ?_) continuous_snd.snd
  by_cases hr : r < n + 2
  · simp only [if_pos hr]
    exact (continuous_apply r).comp continuous_fst.fst
  · simp only [if_neg hr, extendZero]
    by_cases hr' : r - (n + 2) < M
    · simp only [dif_pos hr']
      exact (continuous_apply _).comp continuous_snd.fst
    · simpa [hr'] using continuous_const

namespace IsDoubleSmoothing

variable {X : ConfigShape n k} {K : Fin n → ℕ}
  {hk : k ≤ M} {v : ExtSimplex l → ConfigMember X m K}
  {G : ParamFamily n n m K (ExtSimplex l)} {H : Set (Fin l → ℝ)} {δ : C((Fin l → ℝ), ℝ)}
  {ω : (Fin n → ℝ) × (Fin l → ℝ) → ℝ} {Γ : Set ((Fin l → ℝ) → Fin l → ℝ)}
  {g : Fin (k + 1) → ((Fin M → ℝ) × (Fin n → ℝ)) × (Fin l → ℝ) → (Fin M → ℝ) × (Fin n → ℝ)}
  {W : Fin (k + 1) → Set (((Fin M → ℝ) × (Fin n → ℝ)) × (Fin l → ℝ))}
  {Z : Fin (k + 1) → Set (((Fin M → ℝ) × (Fin n → ℝ)) × ((Fin l → ℝ) × I))}
  (h : IsDoubleSmoothing hk v G H δ ω Γ g W Z)
  {F : Fin (k + 1) → ((Fin M → ℝ) × (Fin n → ℝ)) × ((Fin l → ℝ) × I) →
    (Fin M → ℝ) × (Fin n → ℝ)}
  (hF : ∀ j, IsFootInverse (g j) (W j) (Z j) (F j))
  (hv : IsConfigFamily v) (hkn : k ≤ n)
include h hF hv hkn

/-- Over nonnegative radial coordinates the signs of the foot make those of the point
nonnegative. -/
theorem signFlip_footInverse_nonneg {j : Fin (k + 1)} {a : Fin l → ℝ} {t : I}
    {y : (Fin M → ℝ) × (Fin n → ℝ)} (hy : (y, a) ∈ doubleSet (M := M) v (j : ℕ))
    {sg : Fin M → ℝ} (hsg : IsRadialSigns k sg) {p : Fin M} (hp : (p : ℕ) < k - j)
    (hpos : 0 ≤ sg p * y.1 p) : 0 ≤ sg p * (F j (y, (a, t))).1 p := by
  let i : Fin k := ⟨k - 1 - p, by omega⟩
  have hidx : radialIndex hk i = p := Fin.ext (show k - (k - 1 - (p : ℕ) + 1) = p by omega)
  have hij : j ≤ i.castSucc := Fin.le_def.2 (show (j : ℕ) ≤ k - 1 - (p : ℕ) by omega)
  have h₁ := (h.footInverse_radial_nonneg hF hij (hv.signFlip_mem_doubleSet hkn hy hsg)
    (by rw [configCoords_radial, Generic.signFlip_fst, hidx]; exact hpos) (t := t)).1
  rwa [h.footInverse_signFlip hF hv hkn hsg hy, configCoords_radial, Generic.signFlip_fst,
    hidx] at h₁

omit hkn hv in
/-- The radial coordinates beyond those of a stratum vanish on its smoothed double. -/
theorem footInverse_eq_zero {j : Fin (k + 1)} {a : Fin l → ℝ} {t : I}
    {y : (Fin M → ℝ) × (Fin n → ℝ)} (hy : (y, a) ∈ doubleSet (M := M) v (j : ℕ)) {p : Fin M}
    (hp : ¬ InLevel k j p) : (F j (y, (a, t))).1 p = 0 := by
  rw [← (h.footInverse_support hF (h.mem_overBase (t := t) hy)).1, configCoords_proj,
    Generic.levelProj_fst, if_neg hp]

/-- A point of a member along the smoothing has the stand-in of its foot, and its folded point is
that of the foot moved. -/
theorem standIn_and_foldedCoord {q : ExtSimplex l × I} {β : Fin m} {e : Ambient n}
    (he : e ∈ (smoothingMember g v Z q).part β) {u : ConfigValue X}
    (hu : (v q.1).value (smoothingFoot g e q) = some u) :
    IsStandIn n (codim u) e.1 ∧ (foldedCoord e.1 u, e.2) = smoothingMove F q (codim u)
      (foldedCoord (smoothingFoot g e q).1 u, (smoothingFoot g e q).2) := by
  obtain ⟨h0, ⟨j, hst, hZ⟩, hf⟩ := id he
  set r := (ExtSimplex.chart l q.1, q.2)
  set y := foot (g j) (doubleCoords M e, r)
  have hfoot : smoothingFoot g e q = overStandIn e y := smoothingFoot_of_standIn g hst q
  rw [hfoot] at hf hu ⊢
  have hst' := isStandIn_overStandIn ((Fin.is_le j).trans hkn) hst y
  have hj : codim u = (j : ℕ) := Nat.cast_injective (R := ℝ)
    (((hv.member q.1).standIn β _ hf u hu).tag.symm.trans hst'.tag)
  have hy : (y, ExtSimplex.chart l q.1) ∈ doubleSet (M := M) v (j : ℕ) :=
    (h.feet j).foot_mem (doubleCoords M e, ExtSimplex.chart l q.1) ((h.feet j).mem _ hZ)
  have hFy : F j (y, r) = doubleCoords M e :=
    (hF j).eq_of_foot (q := (y, r)) (z := (doubleCoords M e, r)) (h.mem_overBase hy) hZ rfl
      ((h.feet j).foot_eq_self (q := (y, r)) hy).symm
  set sg := foldSigns k y.1
  have hsg : IsRadialSigns k sg := isRadialSigns_foldSigns y.1
  have hfy : foldedCoord (overStandIn e y).1 u = extendZero M (signFlip n sg y).1 := by
    rw [foldedCoord, coordPart_overStandIn, hj]
    exact fold_extendZero_eq_signFlip hsg
      (fun p hp ↦ foldSigns_mul_nonneg y.1 (hp.trans_le (Nat.sub_le k j)))
      fun p h₁ h₂ ↦ hv.support_doubleSet hy (not_inLevel_of_le h₁ h₂)
  have hfe : foldedCoord e.1 u = extendZero M (signFlip n sg (doubleCoords M e)).1 := by
    rw [foldedCoord, ← extendZero_doubleCoords h0, hj]
    refine fold_extendZero_eq_signFlip hsg (fun p hp ↦ ?_)
      fun p h₁ h₂ ↦ ?_ <;> rw [← hFy]
    · exact h.signFlip_footInverse_nonneg hF hv hkn hy hsg hp
        (foldSigns_mul_nonneg y.1 (hp.trans_le (Nat.sub_le k j)))
    · exact h.footInverse_eq_zero hF hy (not_inLevel_of_le h₁ h₂)
  refine ⟨hj ▸ hst, ?_⟩
  rw [hfy, hfe, hj, smoothingMove_coe]
  have hproj : projLinear n M ((extendZero M (signFlip n sg y).1, (overStandIn e y).2) :
      Ambient n) = signFlip n sg y :=
    Prod.ext (funext fun p ↦ by simp [projLinear, extendZero]) rfl
  rw [hproj, h.footInverse_signFlip hF hv hkn hsg hy, hFy, inclLinear_eq]
  rfl

/-- Moved folded points are in the members, with all stand-ins and signs. -/
theorem overStandIn_mem_part (hG : G.member = fun s ↦ (v s).base)
    (hN : ∀ β, IsParamFamilyIn n (n + 2 + M) G.grid (G.part β)) {q : ExtSimplex l × I} {β : Fin m}
    {z : Ambient n × ConfigValue X} (hz : z ∈ memberStrata (v q.1) β) {y : ℕ → ℝ}
    (hy : IsStandIn n (codim z.2) y)
    (hfold : foldedCoord y z.2 = (smoothingMove F q (codim z.2) z.1).1) :
    (y, (smoothingMove F q (codim z.2) z.1).2) ∈ (smoothingMember g v Z q).part β := by
  obtain ⟨hincl, hpart, hS⟩ := hv.projLinear_mem_doubleSet hkn hG hN hz
  set x := projLinear n M z.1
  set r := (ExtSimplex.chart l q.1, q.2)
  set X' := F z.2.1 (x, r)
  have hψ : smoothingMove F q (codim z.2) z.1 = inclLinear n M X' := smoothingMove_coe F q z.2.1 z.1
  rw [hψ, inclLinear_eq] at hfold ⊢
  -- the signs of the radial coordinates of the point
  let sg : Fin M → ℝ := fun p ↦ if (p : ℕ) < k - codim z.2 ∧ y (n + 2 + p) < 0 then -1 else 1
  have hsg : IsRadialSigns k sg := fun p ↦ by
    refine ⟨?_, fun hp ↦ if_neg fun h' ↦ ?_⟩
    · simp only [sg]
      split <;> simp
    · omega
  have hco : ∀ p, coordPart n y p = extendZero M (signFlip n sg X').1 p := fun p ↦ by
    have hp' := congrFun hfold p
    simp only [foldedCoord, fold, coordPart] at hp' ⊢
    by_cases hpM : p < M
    · rw [show extendZero M (signFlip n sg X').1 p = sg ⟨p, hpM⟩ * X'.1 ⟨p, hpM⟩ by
        simp [extendZero, hpM]]
      rw [show extendZero M X'.1 p = X'.1 ⟨p, hpM⟩ by simp [extendZero, hpM]] at hp'
      by_cases hpc : p < k - codim z.2
      · rw [if_pos hpc] at hp'
        rw [← hp']
        by_cases hneg : y (n + 2 + p) < 0
        · simp [sg, hpc, hneg, abs_of_neg hneg]
        · simp [sg, hneg, abs_of_nonneg (not_lt.1 hneg)]
      · rw [if_neg hpc] at hp'
        simp [sg, hpc, hp']
    · rw [show extendZero M (signFlip n sg X').1 p = 0 by simp [extendZero, hpM]]
      rw [show extendZero M X'.1 p = 0 by simp [extendZero, hpM]] at hp'
      split at hp'
      · exact abs_eq_zero.1 hp'
      · exact hp'
  have hx : doubleCoords M ((y, X'.2) : Ambient n) = signFlip n sg X' :=
    Prod.ext (funext fun p ↦ (hco p).trans (Generic.extendZero_val _ p)) rfl
  have h0 : ∀ p, n + 2 + M ≤ p → y p = 0 := fun p hp ↦ by
    have := hco (p - (n + 2))
    rwa [coordPart, Nat.add_sub_cancel' (by omega), extendZero, dif_neg (by omega)] at this
  have hxs := hv.signFlip_mem_doubleSet hkn hS hsg
  refine (mem_smoothingMember_iff g v Z (j := z.2.1) (e := ((y, X'.2) : Ambient n)) hy h0).2
    ⟨?_, ?_⟩
  · rw [hx, ← h.footInverse_signFlip hF hv hkn hsg hS]
    exact (hF z.2.1).mem _ (h.mem_overBase hxs)
  · rw [smoothingFoot_of_standIn g (j := z.2.1) (e := ((y, X'.2) : Ambient n)) hy, hx,
      ← h.footInverse_signFlip hF hv hkn hsg hS, h.foot_footInverse hF hxs]
    have hj : (z.2.1 : ℕ) ≤ n := (Fin.is_le _).trans hkn
    refine (hv.mem_part_of_fold (e' := overStandIn ((y, X'.2) : Ambient n) (signFlip n sg x))
      hpart (isStandIn_placeCoord hj _)
      (isStandIn_overStandIn (e := ((y, X'.2) : Ambient n)) hj hy _) rfl ?_).1
    rw [coordPart_overStandIn, coordPart_placeCoord]
    exact CobordismSingularities.Excision.fold_signFlip hsg fun p hp ↦ hv.support_doubleSet hS hp

omit hv hkn hF in
/-- The foot is continuous on the members along the smoothing. -/
theorem continuous_smoothingFoot : Continuous fun p : totalSet (smoothingMember g v Z) ↦
    smoothingFoot g p.1.1 p.1.2 := by
  refine continuous_iff_continuousAt.2 fun p₀ ↦ ?_
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p₀.2
  obtain ⟨-, ⟨j, hst, hZ⟩, -⟩ := hβ
  let c : Ambient n × (ExtSimplex l × I) →
      ((Fin M → ℝ) × (Fin n → ℝ)) × ((Fin l → ℝ) × I) :=
    fun p ↦ (doubleCoords M p.1, (ExtSimplex.chart l p.2.1, p.2.2))
  have hc : Continuous c := by
    refine Continuous.prodMk (Continuous.prodMk (continuous_pi fun a ↦ ?_) continuous_fst.snd) ?_
    · exact (continuous_apply (n + 2 + (a : ℕ))).comp continuous_fst.fst
    · exact ((ExtSimplex.chart l).continuous.comp continuous_snd.fst).prodMk continuous_snd.snd
  have hfc : ContinuousAt (foot (g j)) (c p₀.1) :=
    (h.feet j).isSmoothAlongFibres_foot.continuousOn.continuousAt
      ((StrataSmoothing.isOpen_overBase (h.feet j).isOpen).mem_nhds ((h.feet j).mem _ hZ))
  have h₁ : ContinuousAt (fun p : totalSet (smoothingMember g v Z) ↦
      overStandIn p.1.1 (foot (g j) (c p.1))) p₀ :=
    (continuous_overStandIn (n := n) (M := M)).continuousAt.comp
      (f := fun p : totalSet (smoothingMember g v Z) ↦ (p.1.1, foot (g j) (c p.1)))
      ((continuous_subtype_val.fst).continuousAt.prodMk
        (ContinuousAt.comp (f := fun p : totalSet (smoothingMember g v Z) ↦ c p.1) hfc
          (hc.comp continuous_subtype_val).continuousAt))
  refine h₁.congr ?_
  have htag : ∀ᶠ p : totalSet (smoothingMember g v Z) in 𝓝 p₀, |p.1.1.1 0 - (j : ℕ)| < 1 :=
    ((((continuous_apply 0).comp continuous_subtype_val.fst.fst).sub
      continuous_const).abs.continuousAt).eventually_lt continuousAt_const (by
        show |p₀.1.1.1 0 - (j : ℕ)| < 1
        rw [hst.tag]
        simp)
  filter_upwards [htag] with p hp
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 p.2
  obtain ⟨j', hst', -⟩ := hγ.2.1
  obtain rfl : j = j' := (Fin.ext (tag_eq_of_abs_lt hst' hp)).symm
  exact (smoothingFoot_of_standIn g hst' p.1.2).symm

omit hkn hv in
/-- **Smooth families.** Near a time and parameter of the box the inverse at the points of the
double agrees with a continuous family of smooth maps of the coordinates, and so do its
derivatives on the vectors without times. -/
theorem exists_isSmoothFamily (hG : G.member = fun s ↦ (v s).base)
    (hN : ∀ β, IsParamFamilyIn n (n + 2 + M) G.grid (G.part β)) (j : Fin (k + 1))
    (q₀ : (Fin n → ℝ) × (ExtSimplex l × I))
    (hq₀ : (q₀.1, ExtSimplex.chart l q₀.2.1) ∈ chartBox G.grid) :
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ Φ : (Fin n → ℝ) × (ExtSimplex l × I) → (Fin M → ℝ) → (Fin M → ℝ),
      IsSmoothFamily O Φ ∧ ∀ (x : (Fin M → ℝ) × (Fin n → ℝ)) (q : ExtSimplex l × I),
        (x.2, q) ∈ O → (x, ExtSimplex.chart l q.1) ∈ doubleSet (M := M) v (j : ℕ) →
          (F j (x, (ExtSimplex.chart l q.1, q.2))).1 = Φ (x.2, q) x.1 ∧
          ∀ w, (fibreDeriv (F j) (x, (ExtSimplex.chart l q.1, q.2)) (w, 0)).1 =
            fderiv ℝ (Φ (x.2, q)) x.1 w := by
  obtain ⟨C, hC, hqC, hCB⟩ := exists_compact_subset (isOpen_chartBox G.grid) hq₀
  have hS := isCompact_doubleSet hG hN (j := (j : ℕ)) hCB hC
  obtain ⟨χ, hχ, -, hχ1, C', hC', hC'W, hχ0⟩ := Manifold.exists_contDiff_eq_one_near hS
    (h.feet j).isOpen
    fun q hq ↦ (h.feet j).subset hq.1
  let Φ' : ((Fin M → ℝ) × (Fin n → ℝ)) × ((Fin l → ℝ) × I) → (Fin M → ℝ) × (Fin n → ℝ) :=
    fun q ↦ χ (q.1, q.2.1) • F j q
  have hWo : IsOpen (overBase (W j)) := StrataSmoothing.isOpen_overBase (h.feet j).isOpen
  have hproj : Continuous fun q : ((Fin M → ℝ) × (Fin n → ℝ)) × ((Fin l → ℝ) × I) ↦
      (q.1, q.2.1) := continuous_fst.prodMk continuous_snd.fst
  have hΦ' : IsSmoothAlongFibres Φ' univ := by
    refine .of_local fun q _ ↦ ?_
    by_cases hq : (q.1, q.2.1) ∈ C'
    · refine ⟨overBase (W j), hWo, hC'W hq, ?_⟩
      exact IsSmoothAlongFibres.comp_contDiff
        (g := fun x : ℝ × ((Fin M → ℝ) × (Fin n → ℝ)) ↦ x.1 • x.2)
        (contDiff_fst.smul contDiff_snd)
        ((IsSmoothAlongFibres.of_contDiff_param
          (g := fun x : ((Fin M → ℝ) × (Fin n → ℝ)) × (Fin l → ℝ) ↦ χ x) hχ continuous_fst _).prodMk
          (hF j).smooth) hWo
    · have ho : IsOpen {q : ((Fin M → ℝ) × (Fin n → ℝ)) × ((Fin l → ℝ) × I) |
          (q.1, q.2.1) ∉ C'} := hC'.isClosed.isOpen_compl.preimage hproj
      refine ⟨_, ho, hq, ?_⟩
      refine (IsSmoothAlongFibres.of_contDiff (P := (Fin l → ℝ) × I)
        (g := fun _ : (Fin M → ℝ) × (Fin n → ℝ) ↦ (0 : (Fin M → ℝ) × (Fin n → ℝ)))
        contDiff_const).congr ho fun y hy ↦ ?_
      show χ _ • _ = _
      rw [hχ0 _ hy, zero_smul]
  let O : Set ((Fin n → ℝ) × (ExtSimplex l × I)) :=
    (fun q ↦ (q.1, ExtSimplex.chart l q.2.1)) ⁻¹' interior C
  refine ⟨O, isOpen_interior.preimage (by fun_prop), hqC, fun a y ↦
    (Φ' ((y, a.1), (ExtSimplex.chart l a.2.1, a.2.2))).1, ?_, fun x q hxO hx ↦ ?_⟩
  · refine isSmoothFamily_iff_subtype.2 ?_
    have hr : Continuous fun a : O ↦ ((ExtSimplex.chart l a.1.2.1, a.1.2.2) : (Fin l → ℝ) × I) :=
      by fun_prop
    have hinner : IsSmoothAlongFibres
        (fun q : (Fin M → ℝ) × O ↦ ((q.1, q.2.1.1) : (Fin M → ℝ) × (Fin n → ℝ))) univ :=
      IsSmoothAlongFibres.of_contDiff_param
        (g := fun x : (Fin M → ℝ) × (Fin n → ℝ) ↦ x) contDiff_id
        (continuous_subtype_val.fst : Continuous fun a : O ↦ a.1.1) _
    exact ((hΦ'.pullback hr).comp hinner isOpen_univ isOpen_univ
      (mapsTo_univ _ _)).comp_left (ContinuousLinearMap.fst ℝ (Fin M → ℝ) (Fin n → ℝ))
  · set r := (ExtSimplex.chart l q.1, q.2)
    have hxK : (x, ExtSimplex.chart l q.1) ∈ doubleSet (M := M) v (j : ℕ) ∩
        (fun q ↦ (q.1.2, q.2)) ⁻¹' C :=
      ⟨hx, interior_subset (s := C) hxO⟩
    have h1 : ∀ᶠ y in 𝓝 x, χ (y, ExtSimplex.chart l q.1) = 1 :=
      ((Continuous.prodMk_left (ExtSimplex.chart l q.1)).tendsto x).eventually
        (hχ1.filter_mono (nhds_le_nhdsSet hxK))
    refine ⟨?_, fun w ↦ ?_⟩
    · show _ = (χ (x, _) • F j (x, r)).1
      rw [h1.self_of_nhds, one_smul]
    have hd : HasFDerivAt (fun y ↦ F j (y, r)) (fibreDeriv (F j) (x, r)) x :=
      (hF j).smooth.hasFDerivAt (q := (x, r)) (h.mem_overBase hx)
    have hin : HasFDerivAt (fun y : Fin M → ℝ ↦ ((y, x.2) : (Fin M → ℝ) × (Fin n → ℝ)))
        (ContinuousLinearMap.inl ℝ (Fin M → ℝ) (Fin n → ℝ)) x.1 := hasFDerivAt_prodMk_left x.1 x.2
    have h2 : HasFDerivAt (fun y : Fin M → ℝ ↦ (F j ((y, x.2), r)).1)
        ((ContinuousLinearMap.fst ℝ (Fin M → ℝ) (Fin n → ℝ)).comp
          ((fibreDeriv (F j) (x, r)).comp (ContinuousLinearMap.inl ℝ _ _))) x.1 :=
      hasFDerivAt_fst.comp x.1 (HasFDerivAt.comp (g := fun y ↦ F j (y, r)) x.1 hd hin)
    have he : (fun y : Fin M → ℝ ↦ (Φ' ((y, x.2), r)).1) =ᶠ[𝓝 x.1]
        fun y ↦ (F j ((y, x.2), r)).1 := by
      filter_upwards [((Continuous.prodMk_left x.2).tendsto x.1).eventually h1] with y hy
      show (χ ((y, x.2), _) • F j ((y, x.2), r)).1 = _
      rw [hy, one_smul]
    rw [(h2.congr_of_eventuallyEq he).fderiv]
    rfl

end IsDoubleSmoothing

end CobordismSingularities.Structured.Excision
