import Canon.CobordismSingularities.Proofs.Excision.ConfigModels
import Canon.CobordismSingularities.Proofs.Excision.Locality
import Canon.CobordismSingularities.Structured.Proofs.Excision.ConfigStrata
import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkData
import Canon.CobordismSingularities.Structured.Proofs.Excision.Walls

/-!
# Stratified members of structured configurations

Over a window of times where the collars are exact below one width the doubled strata of a member
of a structured configuration are stratified.  The links vary with the deeper point, so the
translates of a deeper stratum are not in the stratum; the lifts of tangent vectors are read from
the values: the vectors at a point of a cone are the offsets along the link plus combinations of
the vectors of the point below and of the radial vector, and all these combinations occur.

## Main results

* `CobordismSingularities.Structured.Excision.exists_boxComb_eq`: combinations in a box give all
  combinations of the vectors.
* `CobordismSingularities.Structured.Excision.IsConfig.isStratified`: the strata are stratified.
-/

open Set Filter Module Canon Canon.Bordism
open HigherBord (extendZero)
open CobordismLow.Opens (fieldBord value)
open CobordismSingularities.Excision (coordPart fold chartBase chartIncl configStratum foldSigns
  isRadialSigns_foldSigns foldSigns_mul_nonneg signFlip_signFlip levelProj_signFlip
  mem_stratumCoords_iff_inLevel)
open CobordismSingularities.Generic
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow CobordismLow.Generic

variable {n k M : ℕ} {c : ℕ}

/-- The combinations in the box of codimension `c` give all combinations of the vectors that it
sees: those of a frame with the radial one. -/
theorem exists_boxComb_eq (hc : 1 ≤ c) (hcn : c ≤ n) {v : Fin n → Ambient n}
    (hv : ∀ d : Fin n, n - c < (d : ℕ) → v d = 0) (g : Fin n → ℝ) :
    ∃ a : Fin n → ℝ, (∀ d : Fin n, (d : ℕ) + 1 < c → a d = 0) ∧
      boxComb c v a = ∑ d, g d • v d := by
  let a : Fin n → ℝ := fun d ↦ if c ≤ (d : ℕ) then g ⟨d - c, by omega⟩
    else if (d : ℕ) + 1 = c then g ⟨n - c, by omega⟩ else 0
  refine ⟨a, fun d hd ↦ ?_, ?_⟩
  · simp only [a, if_neg (show ¬ c ≤ (d : ℕ) by omega), if_neg (show (d : ℕ) + 1 ≠ c by omega)]
  let e₁ : Fin (n - c + 1) → Fin n := fun q ↦ ⟨q, by omega⟩
  let e₂ : Fin (n - c + 1) → Fin n := fun q ↦
    if h : (q : ℕ) < n - c then ⟨q + c, by omega⟩ else ⟨c - 1, by omega⟩
  have h₂ : ∀ q : Fin (n - c + 1),
      (e₂ q : ℕ) = if (q : ℕ) < n - c then (q : ℕ) + c else c - 1 := fun q ↦ by
    simp only [e₂]
    split <;> rfl
  have h₁ := Fintype.sum_of_injective e₁ (fun q q' h ↦ Fin.ext (congrArg Fin.val h :))
    (fun q ↦ g (e₁ q) • v (e₁ q)) (fun d ↦ g d • v d) (fun d hd ↦ by
      rw [hv d (not_le.1 fun h ↦ hd ⟨⟨d, Nat.lt_succ_of_le h⟩, rfl⟩), smul_zero])
    fun q ↦ rfl
  rw [boxComb, ← h₁]
  refine (Fintype.sum_of_injective e₂ (fun q q' h ↦ Fin.ext ?_) _ _ (fun d hd ↦ ?_)
    fun q ↦ ?_).symm
  · have h' : (e₂ q : ℕ) = e₂ q' := congrArg Fin.val h
    rw [h₂, h₂] at h'
    have := q.isLt
    have := q'.isLt
    split_ifs at h' <;> omega
  · have hne : ¬ c ≤ (d : ℕ) := fun h ↦
      hd ⟨⟨d - c, by omega⟩, Fin.ext (by rw [h₂, if_pos (by simp; omega)]; simp; omega)⟩
    have hne' : (d : ℕ) + 1 ≠ c := fun h ↦
      hd ⟨Fin.last _, Fin.ext (by rw [h₂, if_neg (by simp)]; omega)⟩
    simp [boxFrame, hne, hne']
  · by_cases hq : (q : ℕ) < n - c
    · simp [e₁, e₂, a, boxFrame, hq]
    · have hlast : (q : ℕ) = n - c := by omega
      simp [e₁, e₂, a, boxFrame, hlast, show ¬ c ≤ c - 1 by omega,
        show c - 1 + 1 = c by omega]

variable {X : ConfigShape n k} {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (configType X)) m K a}
  {s : Canon.TopologicalSimplex a.len} {W : Set (Fin n → ℝ)} {w : ℝ}

/-- Within a collar the projection of a point lies in the deeper stratum, and tangent vectors
there lift to the point with any radial part. -/
theorem IsConfig.exists_lift (hσ : IsConfig σ) (hX : IsLinkData X) (hkn : k ≤ n)
    (hN : IsChartBound σ.family (n + 2 + M)) (hW : IsOpen W) (hcol : HasExactCollar σ s W w)
    {j : ℕ} {i : Fin k} (hji : j ≤ i) {x : (Fin M → ℝ) × (Fin n → ℝ)}
    (hx : x ∈ configStratum (tagValues σ) W s j) (hpos : ∀ p : Fin M, (p : ℕ) < k → 0 ≤ x.1 p)
    {ρ : Fin M} (hρ : (ρ : ℕ) = radialCoord k i) (hxw : x.1 ρ < w) :
    levelProj k M n ((i : ℕ) + 1) x ∈ configStratum (tagValues σ) W s ((i : ℕ) + 1) ∧
      ∀ u ∈ tangentSpan (configStratum (tagValues σ) W s ((i : ℕ) + 1))
        (levelProj k M n ((i : ℕ) + 1) x), ∀ b : ℝ,
          ∃ v ∈ tangentSpan (configStratum (tagValues σ) W s j) x,
            levelProj k M n ((i : ℕ) + 1) v = u ∧ v.1 ρ = b := by
  set I := (i : ℕ) + 1
  set P := levelProj k M n I x
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hx.2
  have hcj := hσ.codim_stratumPoint (h := hx.2)
  obtain ⟨_, ⟨zS, hS, β₀, hβ₀, r₀, hr₀, rfl⟩, j', e, r, hE, pt, r', hover, hz₁, hz₂⟩ :=
    (hcol i β _ hx.1 rfl (hcj.le.trans hji)
      (by
        show extendZero M x.1 (radialCoord k i) < w
        rw [← hρ, Generic.extendZero_val]
        exact hxw)).1
      (mem_strata_of_nonneg hβ hpos)
  obtain rfl : (j' : ℕ) = j := (congrArg codim hz₂).symm.trans hcj
  obtain ⟨⟨⟨xS, tS⟩, sS⟩, vS⟩ := zS
  simp only [Prod.ext_iff] at hz₁
  obtain ⟨⟨hz₁, rfl⟩, rfl⟩ := hz₁
  obtain rfl : vS = mkValue i.succ β₀ := hβ₀
  -- the deeper point
  obtain ⟨p₀, hp₀, he₀⟩ := hS
  have hv₀ : value σ ⟨p₀, σ.family.mem_total_of_mem_part hp₀⟩ = mkValue i.succ β₀ :=
    (congrArg Prod.snd he₀).symm
  have hwalls := (hσ β).walls ⟨p₀, σ.family.mem_total_of_mem_part hp₀⟩ hp₀ i β₀ hv₀
  have hrange : ∀ {q : ℕ}, InLevel k I q ∨ q = radialCoord k i → q ∉ range (linkCoord k i) := by
    rintro q hq ⟨t, rfl⟩
    rcases hq with hq | hq
    · have h := CobordismSingularities.Excision.linkEmb_eq_zero i (fun _ ↦ 1)
        (mem_stratumCoords_iff_inLevel.2 hq)
      rw [linkEmb_apply_linkCoord i.isLt.le] at h
      exact one_ne_zero h
    · exact linkCoord_ne_radialCoord i.isLt t hq
  have hpt : ∀ {q : ℕ}, InLevel k I q ∨ q = radialCoord k i → pt q = 0 := fun hq ↦
    hwalls.1.offset_eq_zero (b' := β₀.addRadial k) rfl hover (hrange hq)
  have hne : ∀ q, InLevel k I q → q ≠ radialCoord k i := fun q hq e ↦ by
    rw [e] at hq
    unfold radialCoord at hq
    rcases hq with ⟨h, h'⟩ | ⟨h, -⟩ <;> omega
  have hxS : xS = extendZero M P.1 := by
    funext q
    by_cases hq : InLevel k I q
    · have h := congrFun hz₁ q
      simp only [Pi.add_apply, hpt (Or.inl hq), Pi.single_eq_of_ne (hne q hq), zero_add] at h
      rw [← h]
      unfold extendZero
      split
      · simp [P, hq]
      · rfl
    · have hsupp := (hσ β).support ⟨p₀, σ.family.mem_total_of_mem_part hp₀⟩ hp₀ q
      rw [hv₀] at hsupp
      have h0 := hsupp fun hmem ↦ hq (mem_stratumCoords_iff_inLevel.1 hmem)
      have hq' : xS q = foldedCoord p₀.1.1 (value σ ⟨p₀, σ.family.mem_total_of_mem_part hp₀⟩) q :=
        congrFun (congrArg (fun z ↦ z.1.1.1) he₀) q
      rw [hq']
      show fold _ _ q = extendZero M P.1 q
      have hP : extendZero M P.1 q = 0 := by
        unfold extendZero
        split
        · simp [P, hq]
        · rfl
      rw [hP]
      unfold fold
      split <;> simp [h0]
  subst hxS
  obtain ⟨hPmem, hPval⟩ : ∃ h : stratumPoint s I P ∈ σ.family.part β,
      value σ ⟨_, σ.family.mem_total_of_mem_part h⟩ = mkValue i.succ β₀ :=
    hσ.exists_of_mem_strata hkn (val := mkValue i.succ β₀) (z := P) ⟨p₀, hp₀, he₀⟩
  have hP : P ∈ configStratum (tagValues σ) W s I :=
    ⟨hx.1, σ.family.mem_total_of_mem_part hPmem⟩
  refine ⟨hP, fun u hu b ↦ ?_⟩
  -- its tangent vectors and those of the point
  have hPpos : ∀ p : Fin M, (p : ℕ) < k → 0 ≤ P.1 p := fun p hp ↦ by
    simp only [P, levelProj_fst]
    split
    exacts [hpos p hp, le_rfl]
  obtain ⟨-, hTP⟩ := hσ.map_tangentSpan_eq hkn hN hW (j := i.succ) hP hPpos hPval
  have hval : value σ ⟨stratumPoint s j' x, hx.2⟩ =
      mkValue (j'.castLE (Nat.succ_le_succ i.isLt.le)) r' := hz₂
  obtain ⟨-, hTx⟩ := hσ.map_tangentSpan_eq hkn hN hW
    (j := j'.castLE (Nat.succ_le_succ i.isLt.le)) hx hpos hval
  -- the combination with the components of `u` and `b`
  have huI : inclLinear n M u ∈ Submodule.span ℝ (range β₀.vec) :=
    hTP ▸ Submodule.mem_map_of_mem hu
  obtain ⟨g, hg⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1 huI
  obtain ⟨-, hd₀, -⟩ := (hσ β).frame ⟨_, σ.family.mem_total_of_mem_part hPmem⟩ hPmem (by
      show ∀ q < k - codim (value σ ⟨stratumPoint s I P, _⟩),
        0 ≤ coordPart n (stratumPoint s I P).1.1 q
      intro q hq
      rw [coordPart_stratumPoint]
      unfold extendZero
      split
      · exact hPpos _ (show q < k by omega)
      · exact le_rfl) i.succ β₀ hPval
  have hIn : I ≤ n := (Nat.succ_le_of_lt i.isLt).trans hkn
  let g' : Fin n → ℝ := fun q ↦ if (q : ℕ) = n - I then b else g q
  have hI0 : (i.succ : ℕ) = I := Fin.val_succ i
  obtain ⟨co, hco, hcomb⟩ := exists_boxComb_eq (c := I) (Nat.le_add_left 1 _) hIn
    (v := withRadial k I β₀.vec) (fun q hq ↦ by
      rw [withRadial, if_neg hq.ne']
      exact (hd₀ q).2 (by rw [hI0]; exact hq.le)) g'
  have hbox : ((0, co) : Ambient n) ∈ Submodule.span ℝ (range r.vec) :=
    hX.exists_mem_span hE co fun q hq ↦ hco q (Nat.succ_lt_succ hq)
  obtain ⟨h, hh⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1 hbox
  obtain ⟨V, hV, hsum⟩ := (hwalls.1.congr (β' := β₀.addRadial k) rfl rfl).exists_sum hover.offset
    Finset.univ h (U := r.vec) (E := r'.vec) fun q _ ↦ hover.vec q
  rw [hh] at hV hsum
  obtain ⟨v, hv, hve⟩ : ∑ q, h q • r'.vec q ∈
      (tangentSpan (configStratum (tagValues σ) W s j') x).map (inclLinear n M).toLinearMap :=
    hTx ▸ Submodule.sum_mem _ fun q _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self q))
  have hw : inclLinear n M v = ((V, 0) : Ambient n) +
      (b • (Pi.single (radialCoord k i) 1, 0) + inclLinear n M u) := by
    refine hve.trans (hsum.trans (congrArg (((V, 0) : Ambient n) + ·) ?_))
    show boxComb I (withRadial k I β₀.vec) co = _
    rw [hcomb, ← hg, ← sub_eq_iff_eq_add, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single (⟨n - I, by omega⟩ : Fin n) (fun q _ hq ↦ ?_)
        fun hq ↦ absurd (Finset.mem_univ _) hq]
    · have h0 : β₀.vec ⟨n - I, by omega⟩ = 0 := (hd₀ _).2 (by
        show n - (i.succ : ℕ) ≤ n - I
        rw [hI0])
      simp [g', withRadial, h0, I, radialCoord]
    · have hq' : (q : ℕ) ≠ n - I := fun e ↦ hq (Fin.ext e)
      simp [g', withRadial, hq']
  have hsupp : ∀ q, InLevel k I q ∨ q = radialCoord k i → V q = 0 := fun q hq ↦
    (hwalls.1.support _ _ hV q (hrange hq)).2
  have hu0 : ∀ p : Fin M, ¬ InLevel k I p → u.1 p = 0 := fun p hp ↦
    eq_zero_of_mem_tangentSpan hP
      ((ContinuousLinearMap.proj p).comp (ContinuousLinearMap.fst ℝ _ _))
      (fun z hz ↦ CobordismSingularities.Excision.support_configStratum hσ.hasStrata_tagValues
        hz hp) hu
  have hcoord : ∀ p : Fin M,
      v.1 p = V p + (b * (Pi.single (radialCoord k i) 1 : ℕ → ℝ) p + u.1 p) := fun p ↦ by
    simpa [inclLinear] using congrFun (congrArg Prod.fst hw :) (p : ℕ)
  refine ⟨v, hv, Prod.ext (funext fun p ↦ ?_) ?_, ?_⟩
  · rw [levelProj_fst]
    split
    · next hp => simp [hcoord p, hsupp _ (Or.inl hp), hne _ hp]
    · next hp => exact (hu0 p hp).symm
  · simpa [inclLinear] using congrArg Prod.snd hw
  · have hn : ¬ InLevel k I (ρ : ℕ) := fun h ↦ hne _ h hρ
    simp [hcoord ρ, hu0 ρ hn, hρ, hsupp _ (Or.inr rfl)]

/-- **The doubled strata are stratified.** Over a window with collars of one width they form a
stratified set for bands within the width. -/
theorem IsConfig.isStratified (hσ : IsConfig σ) (hX : IsLinkData X) (hkn : k ≤ n)
    (hN : IsChartBound σ.family (n + 2 + M)) (hW : IsOpen W) (hw : 0 < w)
    (hcol : HasExactCollar σ s W w) {e : ℕ → ℝ} (he : ∀ i ∈ Finset.Icc 1 k, e i < w ^ 2) :
    IsStratified k e (configStratum (M := M) (tagValues σ) W s) where
  isSubmanifold _ hj :=
    CobordismSingularities.Excision.isSubmanifold_configStratum hσ.hasStrata_tagValues hkn hN hW hj
  support _ _ _ hx _ hp :=
    CobordismSingularities.Excision.support_configStratum hσ.hasStrata_tagValues hx hp
  signFlip_mem _ _ x hx sg hsg := by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hx.2
    exact ⟨by simpa using hx.1,
      σ.family.mem_total_of_mem_part (hσ.exists_stratumPoint_signFlip hkn hsg hβ).choose⟩
  levelProj_mem := by
    intro j i hji hik x hx ρ hρ hxe
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    set sg := foldSigns k x.1
    have hsg : IsRadialSigns k sg := isRadialSigns_foldSigns x.1
    have hinv := signFlip_signFlip (n := n) hsg
    have hflip : ∀ {q} {z : (Fin M → ℝ) × (Fin n → ℝ)}, z ∈ configStratum (tagValues σ) W s q →
        signFlip n sg z ∈ configStratum (tagValues σ) W s q := fun {q z} hz ↦ by
      obtain ⟨β, hβ⟩ := mem_iUnion.1 hz.2
      exact ⟨by simpa using hz.1,
        σ.family.mem_total_of_mem_part (hσ.exists_stratumPoint_signFlip hkn hsg hβ).choose⟩
    have hρk : (ρ : ℕ) < k := by omega
    set x' := signFlip n sg x
    have hρ0 : 0 ≤ x'.1 ρ := by simpa [x'] using foldSigns_mul_nonneg x.1 hρk
    have hsq : x'.1 ρ ^ 2 ≤ e (i' + 1) := by
      rcases (hsg ρ).1 with h | h <;> simpa [x', h] using hxe
    have hρw : x'.1 ρ < w := (sq_lt_sq₀ hρ0 hw.le).1
      (hsq.trans_lt (he _ (Finset.mem_Icc.2 ⟨by omega, hik⟩)))
    obtain ⟨hP, hlift⟩ := hσ.exists_lift hX hkn hN hW hcol (i := ⟨i', by omega⟩)
      (Nat.lt_succ_iff.1 hji) (hflip hx)
      (fun p hp ↦ by simpa [x'] using foldSigns_mul_nonneg x.1 hp) hρ hρw
    have hproj : levelProj k M n (i' + 1) x = signFlip n sg (levelProj k M n (i' + 1) x') := by
      rw [← levelProj_signFlip, hinv x]
    refine ⟨hproj ▸ hflip hP, fun u hu b ↦ ?_⟩
    have hu' : signFlip n sg u ∈ tangentSpan (configStratum (tagValues σ) W s (i' + 1))
        (levelProj k M n (i' + 1) x') := by
      have h := map_mem_tangentSpan (signFlip n sg) (fun z hz ↦ hflip hz) hu
      rwa [hproj, hinv] at h
    obtain ⟨v, hv, hv₁, hv₂⟩ := hlift _ hu' (sg ρ * b)
    refine ⟨signFlip n sg v, ?_, ?_, ?_⟩
    · have h := map_mem_tangentSpan (signFlip n sg) (fun z hz ↦ hflip hz) hv
      rwa [hinv x] at h
    · rw [levelProj_signFlip, hv₁, hinv]
    · rcases (hsg ρ).1 with h | h <;> simp [hv₂, h]

end CobordismSingularities.Structured.Excision
