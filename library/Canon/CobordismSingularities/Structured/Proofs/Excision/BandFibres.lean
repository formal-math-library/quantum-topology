import Canon.CobordismSingularities.Proofs.Excision.BandFibres
import Canon.CobordismSingularities.Structured.Proofs.Excision.Band
import Canon.CobordismSingularities.Structured.Proofs.Excision.ConfigModels

/-!
# The fibres of a structured band over its collar

In a band the points of the stratum `j` of a member over one point of the collar are the offsets
of the stratum `j` of one link.  At all of them the projection to the collar takes the tangent
space onto the span of the vectors of one representative, of dimension `n - k`, and where the
point of the link has positive radials the offsets form a manifold of dimension `k - j`, since
they depend smoothly on it and injectively with their vectors.

## Main results

* `CobordismSingularities.Structured.Excision.IsBand.exists_collar_tangents`: the image of the
  tangent spaces.
* `CobordismSingularities.Structured.Excision.IsBand.exists_bandFibre`: a manifold in each fibre.
-/

open Set Filter Module Canon Canon.Bordism
open HigherBord (extendZero)
open CobordismLow.Opens (fieldBord value)
open CobordismSingularities.Excision (coordPart fold collarCoords collarPoint collarKeep
  collarKeep_fst collarKeep_collarKeep collarKeep_signFlip mem_collarCoords_iff
  signFlip_foldSigns_eq collarPoint_stratumPoint collarPoint_stratumPoint_congr
  collarPoint_stratumPoint_signFlip foldSigns isRadialSigns_foldSigns foldSigns_mul_nonneg
  signFlip_signFlip configStratum linkEmb_apply_of_mem_collarCoords exists_strictParam)
open CobordismSingularities.Generic
open scoped Topology ContDiff

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow CobordismLow.Generic

variable {n k M : ℕ}

variable {X : ConfigShape n (k + 1)} {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (bandType X)) m K a}
  {s : Canon.TopologicalSimplex a.len} {W : Set (Fin n → ℝ)} {z : (Fin M → ℝ) × (Fin n → ℝ)}

variable (hb : IsBand σ) (hc : IsConfig (forgetBand σ)) (hkn : k + 1 ≤ n)
  (hN : IsChartBound σ.family (n + 2 + M))

include hc hkn

omit hkn in
/-- A point over the point `P` of the collar with the product at the representative `β` has the
folded coordinates of an offset and its value. -/
theorem exists_offset_of_mem_band {P : Point n a.len}
    {β : StratumRep X (Fin.last k).succ} {j : Fin (k + 1)}
    (hall : ∀ q : (forgetBand σ).family.total, collarPoint k q.1 = P →
      codim (value (forgetBand σ) q) ≤ k →
        foldedPoint q.1 (value (forgetBand σ) q) ∈ productSet (Fin.last k) {(P, β)})
    (hz : z ∈ configStratum (tagValues (forgetBand σ)) W s j)
    (hP : collarPoint k (stratumPoint s j z) = P) :
    ∃ e r pt r', (e, r) ∈ X.link (Fin.last k) β.frame j ∧ IsOver β e r pt r' ∧
      fold (k + 1 - j) (extendZero M z.1) = pt + P.1.1 ∧
      value (forgetBand σ) ⟨stratumPoint s j z, hz.2⟩ =
        mkValue (j.castLE (Nat.succ_le_succ (Fin.last k).isLt.le)) r' := by
  have hcod := hc.codim_stratumPoint (h := hz.2)
  obtain ⟨_, rfl, j₁, e, r, pt, r', h⟩ :
      ∃ w ∈ ({(P, β)} : Set (Point n a.len × StratumRep X (Fin.last k).succ)),
        ∃ (j₁ : Fin (k + 1)) (e : _) (r : _) (pt : _) (r' : _),
          (e, r) ∈ X.link (Fin.last k) w.2.frame j₁ ∧ IsOver w.2 e r pt r' ∧
            (foldedPoint (stratumPoint s j z) (value (forgetBand σ) ⟨_, hz.2⟩)).1 =
              ((pt + w.1.1.1, w.1.1.2), w.1.2) ∧
            value (forgetBand σ) ⟨_, hz.2⟩ =
              mkValue (j₁.castLE (Nat.succ_le_succ (Fin.last k).isLt.le)) r' := by
    obtain ⟨w, hw, j₁, e, r, hr, pt, r', ho, h₁, h₂⟩ :=
      hall ⟨stratumPoint s j z, hz.2⟩ hP (hcod.trans_le (Nat.lt_succ_iff.1 j.isLt))
    exact ⟨w, hw, j₁, e, r, pt, r', hr, ho, h₁, h₂⟩
  obtain ⟨hr, ho, h₁, h₂⟩ := h
  obtain rfl : j₁ = j := Fin.ext ((congrArg codim h₂).symm.trans hcod)
  refine ⟨e, r, pt, r', hr, ho, ?_, h₂⟩
  have h := congrArg (fun q : Point n a.len ↦ q.1.1) h₁
  simpa [foldedPoint, foldedCoord, coordPart_stratumPoint, hcod] using h

/-- Negating radials keeps a stratum. -/
theorem signFlip_mem_stratum {j : ℕ} {sg : Fin M → ℝ} (hsg : IsRadialSigns (k + 1) sg)
    (hz : z ∈ configStratum (tagValues (forgetBand σ)) W s j) :
    signFlip n sg z ∈ configStratum (tagValues (forgetBand σ)) W s j := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hz.2
  exact ⟨by simpa using hz.1, (forgetBand σ).family.mem_total_of_mem_part
    (hc.exists_stratumPoint_signFlip hkn hsg hβ).choose⟩

include hN

/-- In the orthant the projection to the collar takes the tangent space onto the span of the
vectors of the representative. -/
theorem map_collarKeep_of_nonneg (hX : IsLinkData X) (hW : IsOpen W) {P : Point n a.len}
    {β : StratumRep X (Fin.last k).succ} (hβ : IsCollarRep β) (hβw : IsWalls (Fin.last k) β)
    {j : Fin (k + 1)}
    (hall : ∀ q : (forgetBand σ).family.total, collarPoint k q.1 = P →
      codim (value (forgetBand σ) q) ≤ k →
        foldedPoint q.1 (value (forgetBand σ) q) ∈ productSet (Fin.last k) {(P, β)})
    (hz : z ∈ configStratum (tagValues (forgetBand σ)) W s j)
    (hpos : ∀ p : Fin M, (p : ℕ) < k + 1 → 0 ≤ z.1 p)
    (hP : collarPoint k (stratumPoint s j z) = P) :
    ((tangentSpan (configStratum (tagValues (forgetBand σ)) W s j) z).map
        (collarKeep k M n).toLinearMap).map (inclLinear n M).toLinearMap =
      Submodule.span ℝ (range β.vec) := by
  obtain ⟨e, r, pt, r', hr, ho, -, hval⟩ := exists_offset_of_mem_band hc hall hz hP
  obtain ⟨-, hT⟩ := hc.map_tangentSpan_eq hkn hN hW
    (j := j.castLE (Nat.succ_le_succ (Fin.last k).isLt.le)) hz hpos hval
  have hzero : ∀ {q : ℕ}, q ∈ collarCoords k → ∀ {w}, w ∈ β.walls j → w.2.2 q = 0 := fun hq w hw ↦
    (hβw.support _ w hw _ (notMem_range_linkCoord_of_collar hq)).2
  have hout : ∀ (co : Fin n → ℝ) {q : ℕ}, q ∉ collarCoords k →
      (boxComb (k + 1) β.vec co).1 q = 0 := fun co q hq ↦ by
    rw [boxComb, Prod.fst_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    unfold boxFrame
    split_ifs <;> simp [(hβ.2.1 _).1 q hq]
  -- a tangent vector and its combination in the box
  have key : ∀ (v : (Fin M → ℝ) × (Fin n → ℝ)) (h : Fin n → ℝ),
      inclLinear n M v = ∑ q, h q • r'.vec q →
      inclLinear n M (collarKeep k M n v) =
        boxComb (k + 1) β.vec (∑ q, h q • r.vec q).2 := fun v h hv ↦ by
    obtain ⟨V, hV, hsum⟩ := hβw.exists_sum ho.offset Finset.univ h (U := r.vec) (E := r'.vec)
      fun q _ ↦ ho.vec q
    rw [hsum] at hv
    refine Prod.ext (funext fun q ↦ ?_) ?_
    · have hq : (inclLinear n M v).1 q = V q + (boxComb (k + 1) β.vec (∑ q, h q • r.vec q).2).1 q :=
        congrFun (congrArg Prod.fst hv :) q
      by_cases hqc : q ∈ collarCoords k
      · rw [show V q = 0 from hzero hqc hV, zero_add] at hq
        rw [← hq]
        by_cases hqM : q < M <;> simp [inclLinear, hqM, mem_collarCoords_iff.1 hqc]
      · rw [hout _ hqc]
        by_cases hqM : q < M <;> simp [inclLinear, hqM, mem_collarCoords_iff.not.1 hqc]
    · have hq := congrArg Prod.snd hv
      simpa [inclLinear] using hq
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    obtain ⟨h, hh⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1
      (hT ▸ Submodule.mem_map_of_mem hv : (inclLinear n M).toLinearMap v ∈ _)
    show inclLinear n M (collarKeep k M n v) ∈ _
    rw [key v h hh.symm, boxComb]
    refine Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ ?_
    unfold boxFrame
    split_ifs
    exacts [Submodule.subset_span (mem_range_self _), Submodule.subset_span (mem_range_self _),
      Submodule.zero_mem _]
  · intro u hu
    obtain ⟨g, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1 hu
    obtain ⟨co, hco, hcomb⟩ := exists_boxComb_eq (c := k + 1) (Nat.le_add_left 1 k) hkn
      (v := β.vec) (fun d hd ↦ (hβ.2.1 d).2 (by omega)) g
    obtain ⟨h, hh⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1
      (hX.exists_mem_span hr co fun d hd ↦ hco d (Nat.succ_lt_succ hd))
    obtain ⟨v, hv, hve⟩ : ∑ q, h q • r'.vec q ∈
        (tangentSpan (configStratum (tagValues (forgetBand σ)) W s j) z).map
          (inclLinear n M).toLinearMap :=
      hT ▸ Submodule.sum_mem _ fun q _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self q))
    refine ⟨_, ⟨v, hv, rfl⟩, ?_⟩
    show inclLinear n M (collarKeep k M n v) = _
    rw [key v h hve, hh, hcomb]

include hb

omit hN hkn in
/-- At a point of the band there is a product. -/
theorem IsBand.exists_product {j : Fin (k + 1)} (h0 : 0 < M)
    (hz : z ∈ configStratum (tagValues (forgetBand σ)) W s j) (hr : z.1 ⟨0, h0⟩ ^ 2 ≤ 1) :
    ∃ β : StratumRep X (Fin.last k).succ, IsCollarRep β ∧ IsWalls (Fin.last k) β ∧
      (∀ q : (forgetBand σ).family.total, collarPoint k q.1 = collarPoint k (stratumPoint s j z) →
        codim (value (forgetBand σ) q) ≤ k → foldedPoint q.1 (value (forgetBand σ) q) ∈
          productSet (Fin.last k) {(collarPoint k (stratumPoint s j z), β)}) ∧
      ∀ w ∈ productSet (Fin.last k) {(collarPoint k (stratumPoint s j z), β)},
        ∃ q : (forgetBand σ).family.total,
          collarPoint k q.1 = collarPoint k (stratumPoint s j z) ∧
            foldedPoint q.1 (value (forgetBand σ) q) = w := by
  obtain ⟨β, hβ, hw, hall, hex⟩ := hb.collared.product ⟨stratumPoint s j z, hz.2⟩
    (hc.codim_stratumPoint.trans_le (Nat.lt_succ_iff.1 j.isLt)) (by
      show |coordPart n (stratumPoint s j z).1.1 0| ≤ 1
      rw [← sq_le_one_iff_abs_le_one, coordPart_stratumPoint]
      simpa [extendZero, h0] using hr)
  exact ⟨β, hβ, hw, fun q hq hle ↦ (hall q hq hle).1, hex⟩

/-- **The image of the tangent spaces.** At all points of a stratum over one point of the collar
in the band the projection to the collar takes the tangent space onto one space of dimension
`n - k`. -/
theorem IsBand.exists_collar_tangents (hX : IsLinkData X) (hW : IsOpen W) {j : Fin (k + 1)}
    (h0 : 0 < M) (hz : z ∈ configStratum (tagValues (forgetBand σ)) W s j)
    (hr : z.1 ⟨0, h0⟩ ^ 2 ≤ 1) :
    ∃ Q : Submodule ℝ ((Fin M → ℝ) × (Fin n → ℝ)), finrank ℝ Q = n - k ∧
      ∀ y ∈ configStratum (tagValues (forgetBand σ)) W s j,
        collarKeep k M n y = collarKeep k M n z →
          (tangentSpan (configStratum (tagValues (forgetBand σ)) W s j) y).map
            (collarKeep k M n).toLinearMap = Q := by
  obtain ⟨β, hβ, hw, hall, -⟩ := hb.exists_product hc h0 hz hr
  have hfold : ∀ {y}, y ∈ configStratum (tagValues (forgetBand σ)) W s j →
      collarKeep k M n y = collarKeep k M n z →
      ((tangentSpan (configStratum (tagValues (forgetBand σ)) W s j)
          (signFlip n (foldSigns (k + 1) y.1) y)).map (collarKeep k M n).toLinearMap).map
          (inclLinear n M).toLinearMap = Submodule.span ℝ (range β.vec) := fun {y} hy hyz ↦
    map_collarKeep_of_nonneg hc hkn hN hX hW hβ hw hall
      (signFlip_mem_stratum hc hkn (isRadialSigns_foldSigns y.1) hy)
      (fun p hp ↦ by simpa using foldSigns_mul_nonneg y.1 hp)
      ((collarPoint_stratumPoint_signFlip (isRadialSigns_foldSigns y.1) _).trans
        (collarPoint_stratumPoint_congr _ hyz))
  have hinj : Function.Injective (inclLinear n M).toLinearMap :=
    Function.LeftInverse.injective projLinear_inclLinear
  set sg := foldSigns (k + 1) z.1
  have hflip : Function.Injective (signFlip n sg).toLinearMap :=
    Function.LeftInverse.injective (signFlip_signFlip (n := n) (isRadialSigns_foldSigns z.1))
  refine ⟨((tangentSpan (configStratum (tagValues (forgetBand σ)) W s j)
    (signFlip n sg z)).map (collarKeep k M n).toLinearMap).map (signFlip n sg).toLinearMap, ?_,
    fun y hy hyz ↦ ?_⟩
  · rw [← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hflip _),
      LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _), hfold hz rfl,
      ← span_range_vec (c := k) fun d ↦ (hβ.2.1 d).2, finrank_span_eq_card hβ.1, Fintype.card_fin]
  · set sy := foldSigns (k + 1) y.1
    have hsy := isRadialSigns_foldSigns (k := k + 1) y.1
    have hT : tangentSpan (configStratum (tagValues (forgetBand σ)) W s j) y =
        (tangentSpan (configStratum (tagValues (forgetBand σ)) W s j) (signFlip n sy y)).map
          (signFlip n sy).toLinearMap := by
      refine le_antisymm (fun u hu ↦ Submodule.mem_map.2
        ⟨signFlip n sy u, ?_, signFlip_signFlip hsy u⟩) ?_
      · exact map_mem_tangentSpan _ (fun v hv ↦ signFlip_mem_stratum hc hkn hsy hv) hu
      · rintro _ ⟨u, hu, rfl⟩
        have h := map_mem_tangentSpan _ (fun v hv ↦ signFlip_mem_stratum hc hkn hsy hv) hu
        rwa [signFlip_signFlip hsy] at h
    have heq := Submodule.map_injective_of_injective hinj ((hfold hy hyz).trans (hfold hz rfl).symm)
    rw [hT, ← heq]
    refine Submodule.ext fun u ↦ ⟨?_, ?_⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨collarKeep k M n v, ⟨v, hv, rfl⟩, (signFlip_foldSigns_eq hyz v).symm.trans
        (collarKeep_signFlip _ v).symm⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨signFlip n sy v, ⟨v, hv, rfl⟩,
        (collarKeep_signFlip _ v).trans (signFlip_foldSigns_eq hyz v)⟩

/-- **The fibres of a band.** Over the point of the collar of each point of a stratum within the
band lies a manifold of dimension `k - j` in the stratum. -/
theorem IsBand.exists_bandFibre (hX : IsLinkData X) {j : Fin (k + 1)} (h0 : 0 < M)
    (hz : z ∈ configStratum (tagValues (forgetBand σ)) W s j) (hr : z.1 ⟨0, h0⟩ ^ 2 ≤ 1) :
    ∃ (γ : (Fin (k - j) → ℝ) → (Fin M → ℝ) × (Fin n → ℝ))
      (γ' : (Fin (k - j) → ℝ) →L[ℝ] (Fin M → ℝ) × (Fin n → ℝ)), Function.Injective γ' ∧
        HasStrictFDerivAt γ γ' 0 ∧ ∀ᶠ u in 𝓝 0,
          γ u ∈ configStratum (tagValues (forgetBand σ)) W s j ∧
            collarKeep k M n (γ u) = collarKeep k M n z := by
  set sg := foldSigns (k + 1) z.1
  have hsg : IsRadialSigns (k + 1) sg := isRadialSigns_foldSigns z.1
  set z' := signFlip n sg z
  have hz' : z' ∈ configStratum (tagValues (forgetBand σ)) W s j :=
    signFlip_mem_stratum hc hkn hsg hz
  have h0' : 0 ≤ z'.1 ⟨0, h0⟩ :=
    by simpa [z', sg] using foldSigns_mul_nonneg z.1 (p := ⟨0, h0⟩) (Nat.succ_pos k)
  have hr' : z'.1 ⟨0, h0⟩ ^ 2 ≤ 1 := by
    rcases (hsg ⟨0, h0⟩).1 with h | h <;> simpa [z', h] using hr
  obtain ⟨β, hβ, hβw, hall, hex⟩ := hb.exists_product hc h0 hz' hr'
  set P := collarPoint k (stratumPoint s j z') with hP
  -- a point of the link with positive radials and a chart of the double there
  obtain ⟨e₀, r₀, -, -, hr₀, -, -, -⟩ := exists_offset_of_mem_band hc hall hz' rfl
  obtain ⟨e₁, r₁, hr₁, hpos⟩ := hX.exists_pos (Fin.last k) β.frame j ⟨_, hr₀⟩
  obtain ⟨R, D, hD⟩ := hX.exists_double (Fin.last k) β.frame j
  obtain ⟨x, hx, -, rfl⟩ := (hD.exists_link_iff e₁).1 ⟨r₁, hr₁⟩
  obtain ⟨φ, φ', hφ₀, hφ'inj, hφ, hφD⟩ := exists_strictParam hD.isSubmanifold hx
  have hlink : ∀ᶠ u in 𝓝 0, ∃ r, (extendZero R (φ u), r) ∈ X.link (Fin.last k) β.frame j := by
    have hc' : ∀ᶠ u in 𝓝 0, ∀ p : Fin R, (p : ℕ) < k - j → 0 < φ u p :=
      eventually_all.2 fun p ↦ by
        by_cases hp : (p : ℕ) < k - j
        · have h : 0 < φ 0 p := by
            have := hpos p hp
            rw [Generic.extendZero_val] at this
            rwa [hφ₀]
          exact (((continuous_apply p).continuousAt.comp hφ.continuousAt).eventually
            (eventually_gt_nhds h)).mono fun u hu _ ↦ hu
        · exact Eventually.of_forall fun u h ↦ absurd h hp
    filter_upwards [hφD, hc'] with u hu hup
    exact (hD.exists_link_iff _).2 ⟨_, hu, fun p hp ↦ (hup p hp).le, rfl⟩
  -- the offsets depend smoothly on the point
  obtain ⟨⟨pt₁, V₁⟩, hw₁⟩ := (hβw.domain j _ 0).2 ⟨r₁, hr₁, Submodule.zero_mem _⟩
  have hzero : ∀ {e pt V}, ((e, (0 : Ambient n)), (pt, V)) ∈ β.walls j →
      ((e, (0 : Ambient n)), (pt, 0)) ∈ β.walls j := fun h ↦ by
    simpa using hβw.smul_mem _ _ _ _ _ 0 h
  obtain ⟨U, -, hU, r, r', Ψ, hΨ, hΨw⟩ :=
    (hβ.2.2 j).2 ((((), β.frame), (_, 0)), (pt₁, 0)) ⟨rfl, hzero hw₁⟩
  have hΨd : ContDiff ℝ ∞ (Ψ ()) := hΨ.1 () hU
  let L : (Fin R → ℝ) →L[ℝ] Fin r → ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun y i ↦ extendZero R y i
      map_add' := fun y y' ↦ funext fun i ↦ by simp [extendZero]; split <;> simp
      map_smul' := fun b y ↦ funext fun i ↦ by simp [extendZero] }
  have hread : ∀ {e : ℕ → ℝ} {U' : Ambient n} {o}, ((e, U'), o) ∈ β.walls j → U'.2 = 0 →
      ∀ y : Fin R → ℝ, e = extendZero R y → ∀ u : Fin R → ℝ, U'.1 = extendZero R u →
        o = (extendZero r' (Ψ () (L y)), extendZero r' (fderiv ℝ (Ψ ()) (L y) (L u))) :=
      fun {e U' o} h h₂ y hy u hu ↦ by
    obtain ⟨ee, uu, he, hue, ho⟩ := hΨw ((((), β.frame), (e, U')), o) ⟨rfl, h⟩ hU h₂
    have hL : ∀ (f : Fin r → ℝ) (g : Fin R → ℝ), extendZero r f = extendZero R g → f = L g :=
      fun f g hfg ↦ funext fun i ↦ by
        have := congrFun hfg i
        rwa [Generic.extendZero_val] at this
    rw [hL ee y (he.symm.trans hy), hL uu u (hue.symm.trans hu)] at ho
    exact ho
  let place : (Fin r' → ℝ) →L[ℝ] (Fin M → ℝ) × (Fin n → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (fun p ↦ extendZero r' v p, 0)
      map_add' := fun v w ↦ by
        refine Prod.ext (funext fun p ↦ ?_) (add_zero _).symm
        simp [extendZero]
        split <;> simp
      map_smul' := fun b v ↦ by
        refine Prod.ext (funext fun p ↦ ?_) (smul_zero _).symm
        simp [extendZero] }
  let γ : (Fin (k - j) → ℝ) → (Fin M → ℝ) × (Fin n → ℝ) := fun u ↦
    collarKeep k M n z' + place (Ψ () (L (φ u)))
  have hP1 : ∀ q, P.1.1 q = (collarCoords k).indicator (fold 1 (extendZero M z'.1)) q :=
    fun q ↦ congrFun (congrArg (fun w : Point n a.len ↦ w.1.1) (collarPoint_stratumPoint _)) q
  have hPout : ∀ q, M ≤ q → P.1.1 q = 0 := fun q hq ↦ by
    rw [hP1]
    simp [Set.indicator, fold, extendZero, not_lt.2 hq]
  have hmain : ∀ᶠ u in 𝓝 0, γ u ∈ configStratum (tagValues (forgetBand σ)) W s j ∧
      collarKeep k M n (γ u) = collarKeep k M n z' ∧
        ∀ q, M ≤ q → extendZero r' (Ψ () (L (φ u))) q = 0 := by
    filter_upwards [hlink] with u hu
    obtain ⟨ru, hru⟩ := hu
    have hdom : ∀ U', U' ∈ Submodule.span ℝ (range ru.vec) →
        ∃ o, ((extendZero R (φ u), U'), o) ∈ β.walls j := fun U' hU' ↦
      (hβw.domain j _ _).2 ⟨ru, hru, hU'⟩
    obtain ⟨⟨pu, Vu⟩, hpu⟩ := hdom 0 (Submodule.zero_mem _)
    choose ov hov using fun d ↦ hdom _ (Submodule.subset_span (mem_range_self (f := ru.vec) d))
    have hpt : pu = extendZero r' (Ψ () (L (φ u))) :=
      congrArg Prod.fst (hread hpu rfl (φ u) rfl 0 (funext fun q ↦ by simp [extendZero]))
    have hptc : ∀ {q}, q ∈ collarCoords k → pu q = 0 := fun hq ↦
      (hβw.support _ _ hpu _ (notMem_range_linkCoord_of_collar hq)).1
    -- the point of the product
    let rep : StratumRep X (j.castLE (Nat.succ_le_succ (Fin.last k).isLt.le)) :=
      ⟨ru.frame, fun d ↦ ((ov d).2, 0) + boxComb (k + 1) β.vec (ru.vec d).2,
        compWalls β.walls (extendZero R (φ u)) ru⟩
    have hover : IsOver β (extendZero R (φ u)) ru pu rep :=
      ⟨hzero hpu, rfl, fun d ↦ ⟨(ov d).2, by
        rw [hβw.point_eq _ _ _ _ _ _ _ _ hpu (hov d)]
        exact hov d, rfl⟩, rfl⟩
    obtain ⟨q, -, hq⟩ := hex (((pu + P.1.1, P.1.2), P.2),
      mkValue (j.castLE (Nat.succ_le_succ (Fin.last k).isLt.le)) rep)
      ⟨(P, β), rfl, j, _, ru, hru, pu, rep, hover, rfl, rfl⟩
    obtain ⟨γq, hγq⟩ := mem_iUnion.1 q.2
    have hout : ∀ p, M ≤ p → pu p = 0 := fun p hp ↦ by
      have h := congrFun (congrArg (fun w : Point n a.len × ConfigValue X ↦ w.1.1.1) hq) p
      simp only [foldedPoint, foldedCoord, fold, coordPart, Pi.add_apply, hPout p hp,
        add_zero] at h
      rw [← h, hN.zero q.1 q.2 (n + 2 + p) (by omega)]
      simp
    have hcoord : extendZero M (γ u).1 = pu + P.1.1 := funext fun p ↦ by
      by_cases hp : p < M
      · simp only [extendZero, dif_pos hp, Pi.add_apply, hP1]
        show (if p = 0 ∨ InLevel (k + 1) (k + 1) p then z'.1 ⟨p, hp⟩ else 0) +
          extendZero r' (Ψ () (L (φ u))) p = _
        rw [← hpt, add_comm]
        congr 1
        by_cases hpc : p ∈ collarCoords k
        · rw [indicator_of_mem hpc, if_pos (mem_collarCoords_iff.1 hpc)]
          simp only [fold, extendZero, dif_pos hp]
          split
          · next h1 =>
            obtain rfl : p = 0 := Nat.lt_one_iff.1 h1
            exact (abs_of_nonneg h0').symm
          · rfl
        · rw [indicator_of_notMem hpc, if_neg (mem_collarCoords_iff.not.1 hpc)]
      · simp [extendZero, hp, hout p (not_lt.1 hp), hPout p (not_lt.1 hp)]
    have hstrata : (((extendZero M (γ u).1, (γ u).2), s),
        mkValue (j.castLE (Nat.succ_le_succ (Fin.last k).isLt.le)) rep) ∈
        strata (forgetBand σ) γq := by
      refine ⟨q.1, hγq, ?_⟩
      have h : foldedPoint q.1 (value (forgetBand σ) q) =
          (((extendZero M (γ u).1, (γ u).2), s),
            mkValue (j.castLE (Nat.succ_le_succ (Fin.last k).isLt.le)) rep) := by
        rw [hq, hcoord]
        refine Prod.ext (Prod.ext (Prod.ext rfl ?_) ?_) rfl
        · show P.1.2 = z'.2 + 0
          rw [add_zero]
          exact congrArg (fun w : Point n a.len ↦ w.1.2) (collarPoint_stratumPoint _)
        · show P.2 = s
          exact congrArg (fun w : Point n a.len ↦ w.2) (collarPoint_stratumPoint _)
      exact h.symm
    obtain ⟨hmem, -⟩ := hc.exists_of_mem_strata hkn hstrata
    refine ⟨⟨?_, (forgetBand σ).family.mem_total_of_mem_part hmem⟩, ?_,
      fun p hp ↦ hpt ▸ hout p hp⟩
    · show z'.2 + 0 ∈ W
      rw [add_zero]
      exact hz'.1
    · have hkeep : collarKeep k M n (place (Ψ () (L (φ u)))) = 0 := by
        refine Prod.ext (funext fun p ↦ ?_) rfl
        rw [collarKeep_fst]
        split
        · next hp =>
          show extendZero r' (Ψ () (L (φ u))) p = 0
          rw [← hpt]
          exact hptc (mem_collarCoords_iff.2 hp)
        · rfl
      simp [γ, hkeep, collarKeep_collarKeep]
  -- the derivative is injective, as the walls are
  have hψ : HasStrictFDerivAt (fun u ↦ Ψ () (L (φ u)))
      ((fderiv ℝ (Ψ ()) (L x)).comp (L.comp φ')) 0 := by
    have h : HasStrictFDerivAt (Ψ ()) (fderiv ℝ (Ψ ()) (L x)) (L (φ 0)) := by
      rw [hφ₀]
      exact hΨd.contDiffAt.hasStrictFDerivAt (by simp)
    exact h.comp 0 (L.hasStrictFDerivAt.comp 0 hφ)
  have hγ : HasStrictFDerivAt γ (place.comp ((fderiv ℝ (Ψ ()) (L x)).comp (L.comp φ'))) 0 :=
    ((place.hasStrictFDerivAt.comp 0 hψ).const_add (collarKeep k M n z') :)
  have hinj : Function.Injective (place.comp ((fderiv ℝ (Ψ ()) (L x)).comp (L.comp φ'))) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu ↦ hφ'inj ?_
    have htan : φ' u ∈ Submodule.span ℝ (tangentConeAt ℝ D x) := by
      obtain ⟨O, hO, hOo, hO₀⟩ := eventually_nhds_iff.1 hφD
      have h := hφ.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone (s := O)
        (show u ∈ tangentConeAt ℝ O 0 by rw [tangentConeAt_of_mem_nhds (hOo.mem_nhds hO₀)]
                                         trivial)
      rw [hφ₀] at h
      exact Submodule.subset_span (tangentConeAt_mono (image_subset_iff.2 hO) h)
    obtain ⟨⟨pt₂, V₂⟩, hw₂⟩ := (hβw.domain j (extendZero R x) (extendZero R (φ' u), 0)).2
      ⟨r₁, hr₁, (hD.mem_span_iff _ _ hr₁ x hx rfl _).2 ⟨⟨φ' u, htan, rfl⟩, fun _ _ ↦ rfl⟩⟩
    have hV : V₂ = extendZero r' (fderiv ℝ (Ψ ()) (L x) (L (φ' u))) :=
      congrArg Prod.snd (hread hw₂ rfl x rfl (φ' u) rfl)
    have hV0 : V₂ = 0 := funext fun q ↦ by
      rw [hV]
      by_cases hqr : q < r'
      · by_cases hqM : q < M
        · have := congrFun (congrArg Prod.fst hu :) ⟨q, hqM⟩
          exact this
        · have h : HasFDerivAt (fun v ↦ Ψ () (L (φ v)) ⟨q, hqr⟩)
              (0 : (Fin (k - j) → ℝ) →L[ℝ] ℝ) 0 :=
            (hasFDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq (hmain.mono fun v hv ↦ by
              have := hv.2.2 q (not_lt.1 hqM)
              rwa [extendZero, dif_pos hqr] at this)
          have h' := DFunLike.congr_fun
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r' ↦ ℝ)
              ⟨q, hqr⟩).hasFDerivAt.comp 0 hψ.hasFDerivAt).unique h) u
          simpa [extendZero, hqr] using h'
      · simp [extendZero, hqr]
    have hpe : pt₂ = pt₁ := hβw.point_eq _ _ _ _ _ _ _ _ hw₂ hw₁
    subst hV0 hpe
    have h := congrArg (fun w : (ℕ → ℝ) × Ambient n ↦ w.2.1)
      (hβw.injective _ _ hw₂ _ (hzero hw₁) rfl rfl)
    rw [map_zero]
    exact funext fun p ↦ by
      have hp : extendZero R (φ' u) (p : ℕ) = 0 := congrFun h p
      rwa [Generic.extendZero_val] at hp
  refine ⟨fun u ↦ signFlip n sg (γ u), (signFlip n sg).comp _, ?_,
    (signFlip n sg).hasStrictFDerivAt.comp 0 hγ, hmain.mono fun u hu ↦ ⟨?_, ?_⟩⟩
  · exact (Function.LeftInverse.injective (signFlip_signFlip (n := n) hsg)).comp hinj
  · exact signFlip_mem_stratum hc hkn hsg hu.1
  · rw [collarKeep_signFlip, hu.2.1, ← collarKeep_signFlip, signFlip_signFlip hsg]

end CobordismSingularities.Structured.Excision
