import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Doubles
import Canon.CobordismSingularities.Structured.Proofs.Extend.Reidentify.Band

/-!
# Maps that agree on the orthant of a double

Over a flat bordism a vector of a stratum at a corner slides into the interior of the orthant, its
zero radial coordinates becoming a small number.  So smooth maps of positions that agree on the
points of the double in the orthant near such a point have one derivative on its vertical vectors.

## Main results

* `CobordismSingularities.Extend.IsFlat.setCoord_mem_fst`: sliding a vector.
* `CobordismSingularities.Extend.IsFlat.fderiv_apply_eq_of_orthant`: one derivative.
-/

open Filter HigherBord Set Topology
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l r : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k}
  {p : X.toStructured.Tuple m K l} {W : ℝ} {i : Fin k} {j : Fin ((i : ℕ) + 1)} {β : Fin m}

/-- The zero coordinates among those in `S` set to `ε`. -/
def raiseZeros (S : Finset ℕ) (ε : ℝ) (x : ℕ → ℝ) : ℕ → ℝ :=
  fun q => if q ∈ S ∧ x q = 0 then ε else x q

/-- **A vector of a stratum slides along the radial coordinates that are below the width.** -/
theorem IsFlat.setCoord_mem_fst (hflat : IsFlat W p) (hX : ∀ i x, X.IsLink i x) (hk : k ≤ n)
    {c : ℕ} (hc : c < k - (j : ℕ)) {z : FamilyVector n l}
    (hz : z ∈ Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β)
    (hlt : z.1.1 c < W) {ε : ℝ} (hε : 0 ≤ ε) (hεW : ε < W) :
    setCoord c ε (z.2.1 c) z ∈
      Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β := by
  let i' : Fin k := ⟨k - 1 - c, by omega⟩
  let j' : Fin ((i' : ℕ) + 1) := ⟨j, show (j : ℕ) < k - 1 - c + 1 by omega⟩
  have hr : radialCoord k i' = c := by
    show k - (k - 1 - c + 1) = c
    omega
  have hcast : j'.castLE (Nat.succ_le_succ i'.isLt.le) = j.castLE (Nat.succ_le_succ i.isLt.le) :=
    rfl
  obtain ⟨q, hq, -, he⟩ := exists_eq_bandVector (i := i') (j := j') hflat (hcast ▸ hz)
    (by rw [hr]; exact hlt)
  have hmem := bandVector_mem hflat (isRegularLink_toStructured hk hX i' j') hq hε hεW
    (z.2.1 (radialCoord k i'))
  rw [hcast, ← setCoord_bandVector q (z.1.1 (radialCoord k i')) (z.2.1 (radialCoord k i')),
    ← he, hr] at hmem
  exact hmem

/-- **Raising the zero radial coordinates keeps the vectors of a stratum.** -/
theorem IsFlat.raiseZeros_mem_fst (hflat : IsFlat W p) (hX : ∀ i x, X.IsLink i x) (hk : k ≤ n)
    {ε : ℝ} (hε : 0 ≤ ε) (hεW : ε < W) (S : Finset ℕ) (hS : ∀ c ∈ S, c < k - (j : ℕ))
    {z : FamilyVector n l}
    (hz : z ∈ Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β) :
    (((raiseZeros S ε z.1.1, z.1.2), z.2) : FamilyVector n l) ∈
      Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β := by
  induction S using Finset.induction_on with
  | empty =>
    rw [show raiseZeros ∅ ε z.1.1 = z.1.1 from funext fun q => by simp [raiseZeros]]
    exact hz
  | @insert c S hcS ih =>
    have h := ih fun c' hc' => hS c' (Finset.mem_insert_of_mem hc')
    by_cases h0 : z.1.1 c = 0
    · have h' := hflat.setCoord_mem_fst hX hk (hS c (Finset.mem_insert_self c S)) h
        (by simp [raiseZeros, hcS, h0]; linarith) hε hεW
      convert h' using 1
      refine Prod.ext (Prod.ext (funext fun q => ?_) rfl) (Prod.ext ?_ rfl)
      · rcases eq_or_ne q c with rfl | hq
        · simp [raiseZeros, setCoord, h0]
        · simp [raiseZeros, setCoord, hq]
      · simp [setCoord]
    · convert h using 1
      refine Prod.ext (Prod.ext (funext fun q => ?_) rfl) rfl
      rcases eq_or_ne q c with rfl | hq
      · simp [raiseZeros, h0]
      · simp [raiseZeros, hq]

/-- **Smooth maps that agree on the orthant of a double near a point have one derivative on its
vertical vectors**, at corners too. -/
theorem IsFlat.fderiv_apply_eq_of_orthant (hflat : IsFlat W p) (hW : 0 < W)
    (hX : ∀ i x, X.IsLink i x) (hk : k ≤ n) {σ : PBordSimplex r (n - (j : ℕ)) n K l}
    (hV : Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β =
      vecToInf r '' cornerBundle σ.M (k - (j : ℕ)))
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f g : Ambient r n l → G}
    {V : Set (Ambient r n l)} (hVo : IsOpen V) (hf : ContDiffOn ℝ ∞ f V) (hg : ContDiffOn ℝ ∞ g V)
    (h : ∀ y ∈ σ.M, y.toAmbient ∈ V →
      (∀ c : Fin r, (c : ℕ) < k - (j : ℕ) → 0 ≤ y.1 c) → f y.toAmbient = g y.toAmbient)
    {x : Total r n l} (hx : x ∈ σ.M) (hpos : ∀ c : Fin r, (c : ℕ) < k - (j : ℕ) → 0 ≤ x.1 c)
    (hxV : x.toAmbient ∈ V) {v : (Fin r → ℝ) × (Fin n → ℝ)} (hv : v ∈ verticalSpace σ.M x) :
    fderiv ℝ f x.toAmbient (v.1, v.2, 0) = fderiv ℝ g x.toAmbient (v.1, v.2, 0) := by
  classical
  let xe : ℝ → Total r n l := fun ε =>
    (fun c => if (c : ℕ) < k - (j : ℕ) ∧ x.1 c = 0 then ε else x.1 c, x.2)
  let w : Ambient r n l := (v.1, v.2, 0)
  have hxe : Continuous fun ε => (xe ε).toAmbient := by
    refine (continuous_pi fun c => ?_).prodMk
      (continuous_const : Continuous fun _ : ℝ =>
        ((x.2.1, x.2.2.1) : (Fin n → ℝ) × (Fin (l + 1) → ℝ)))
    show Continuous fun ε : ℝ => if (c : ℕ) < k - (j : ℕ) ∧ x.1 c = 0 then ε else x.1 c
    split_ifs <;> fun_prop
  have hxe0 : xe 0 = x := Prod.ext (funext fun c => by
    show (if _ ∧ _ then (0 : ℝ) else _) = _
    split_ifs with hc
    · exact hc.2.symm
    · rfl) rfl
  have hpose : ∀ ε, 0 < ε → ∀ c : Fin r, (c : ℕ) < k - (j : ℕ) → 0 < (xe ε).1 c :=
    fun ε hε c hc => by
      show 0 < if _ ∧ _ then ε else x.1 c
      split_ifs with h0
      · exact hε
      · exact (hpos c hc).lt_of_ne fun he => h0 ⟨hc, he.symm⟩
  have hzero : ∀ q, r ≤ q → extendZero r x.1 q = 0 := fun q hq => dif_neg (not_lt.2 hq)
  have hmem : ∀ ε, 0 < ε → ε < W → xe ε ∈ σ.M ∧ v ∈ verticalSpace σ.M (xe ε) := by
    intro ε hε hεW
    have hin : vecToInf r (x, v) ∈
        Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β := by
      rw [hV]
      exact mem_image_of_mem _ (show (x, v) ∈ cornerBundle σ.M (k - (j : ℕ)) from ⟨⟨hx, hv⟩, hpos⟩)
    have h' := hflat.raiseZeros_mem_fst hX hk hε.le hεW
      ((Finset.range (k - (j : ℕ))).filter fun c => c < r) (fun c hc =>
        Finset.mem_range.1 (Finset.mem_filter.1 hc).1) hin
    rw [hV] at h'
    obtain ⟨qq, ⟨⟨hqM, hqv⟩, -⟩, hqe⟩ := h'
    have he : qq = (xe ε, v) := by
      have hqq := congrArg (vecRestrict r) hqe
      rw [vecRestrict_vecToInf] at hqq
      rw [hqq]
      refine Prod.ext (Prod.ext (funext fun c => ?_) rfl) (Prod.ext (funext fun c => ?_) rfl)
      · show raiseZeros _ ε (extendZero r x.1) c = if _ ∧ _ then ε else x.1 c
        simp [raiseZeros, extendZero, c.isLt]
      · exact dif_pos c.isLt
    subst he
    exact ⟨hqM, hqv⟩
  let D : ℝ → G := fun ε => fderiv ℝ f (xe ε).toAmbient w - fderiv ℝ g (xe ε).toAmbient w
  have hxV' : (xe 0).toAmbient ∈ V := hxe0.symm ▸ hxV
  have hD : ContinuousAt D 0 := by
    refine ContinuousAt.sub ?_ ?_
    · exact (ContinuousAt.comp (g := fderiv ℝ f) (f := fun ε => (xe ε).toAmbient)
        ((hf.continuousOn_fderiv_of_isOpen hVo (by simp)).continuousAt (hVo.mem_nhds hxV'))
        hxe.continuousAt).clm_apply continuousAt_const
    · exact (ContinuousAt.comp (g := fderiv ℝ g) (f := fun ε => (xe ε).toAmbient)
        ((hg.continuousOn_fderiv_of_isOpen hVo (by simp)).continuousAt (hVo.mem_nhds hxV'))
        hxe.continuousAt).clm_apply continuousAt_const
  have hD0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), D ε = 0 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hW),
      nhdsWithin_le_nhds (hxe.continuousAt.preimage_mem_nhds (hVo.mem_nhds hxV'))]
      with ε hε hεW hεV
    obtain ⟨hM, hw⟩ := hmem ε hε hεW
    refine sub_eq_zero.2 (fderiv_apply_eq_of_eventually_eq σ hM
      ((hf.differentiableOn (by simp)).differentiableAt (hVo.mem_nhds hεV))
      ((hg.differentiableOn (by simp)).differentiableAt (hVo.mem_nhds hεV)) ?_ hw)
    have hnear : ∀ᶠ y in 𝓝 (xe ε), y.toAmbient ∈ V ∧
        ∀ c : Fin r, (c : ℕ) < k - (j : ℕ) → 0 ≤ y.1 c := by
      refine Filter.Eventually.and (show ∀ᶠ y in 𝓝 (xe ε), y.toAmbient ∈ V from
        Total.isInducing_toAmbient.continuous.continuousAt.preimage_mem_nhds
          (hVo.mem_nhds hεV)) ?_
      refine eventually_all.2 fun c => ?_
      by_cases hc : (c : ℕ) < k - (j : ℕ)
      · filter_upwards [((continuous_apply c).comp continuous_fst).continuousAt.preimage_mem_nhds
          (lt_mem_nhds (hpose ε hε c hc))] with y hy _ using le_of_lt hy
      · exact Eventually.of_forall fun y h => absurd h hc
    exact hnear.mono fun y hy hyM => h y hyM hy.1 hy.2
  have hlim : D 0 = 0 := tendsto_nhds_unique (hD.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hD0.mono fun _ h => h.symm))
  have := sub_eq_zero.1 hlim
  rwa [hxe0] at this

end CobordismSingularities.Extend
