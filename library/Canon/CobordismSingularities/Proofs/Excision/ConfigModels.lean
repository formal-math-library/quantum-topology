import Canon.CobordismSingularities.Proofs.Excision.ConfigMove
import Canon.CobordismSingularities.Proofs.Excision.ConfigSplit
import Canon.CobordismSingularities.Proofs.Excision.ConfigStrata
import Canon.Lemmas.CobordismSingularities.Coordinates
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Immersed pieces of members of configurations

Over a window of times where the collars are exact below one width the doubled strata of a member
of a configuration are stratified: a point within the band of a deeper stratum projects to a point
of it, and the affine translates of the deeper stratum give all tangent lifts.  Tangent vectors of
the strata are tangent to the member, so immersed pieces over the strata are models of it.

## Main results

* `CobordismSingularities.Excision.isStratified_configStratum`: it only asks that over the window
  the deeper strata below points in a collar be translated into their strata (`HasShiftedCollar`).
* `CobordismSingularities.Excision.isConfigFeature_configFeature`: the feature is a feature of
  configurations.
* `CobordismSingularities.Excision.hasImmersedModels_of_cover`: a member has immersed models when
  its strata over the window are covered by immersed pieces.
-/

open Set Filter Canon Canon.Bordism
open HigherBord (extendZero)
open CobordismLow.Opens (fieldBord value)
open CobordismSingularities.Generic
open scoped Topology ContDiff

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow CobordismLow.Generic

attribute [local simp] chartDrop_chartIncl

variable {n k M : ℕ} {X : SingularityShape n k} {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (configType X)) m K a} {β : Fin m}
  {s : Canon.TopologicalSimplex a.len} {W : Set (Fin n → ℝ)} {d e : ℕ → ℝ} {c : ℝ}

variable (σ) in
/-- The strata are the cones on the deeper ones below the width over the times. -/
def HasExactCollar (s : Canon.TopologicalSimplex a.len) (W : Set (Fin n → ℝ)) (c : ℝ) : Prop :=
  ∀ (i : Fin k) (β : Fin m) (z : Point n a.len × ConfigValue X),
    z.1.1.2 ∈ W → z.1.2 = s → codim z.2 ≤ i → z.1.1.1 (radialCoord k i) < c →
      (z ∈ strata σ β ↔ z ∈ coneSet i (strata σ β))

variable (σ) in
/-- Below a width over the times a point is a radial and a link point added to a point of the
deeper stratum, and so are its translates along the stratum with that label, at any radial below
the width. -/
def HasShiftedCollar (s : Canon.TopologicalSimplex a.len) (W : Set (Fin n → ℝ)) (c : ℝ) : Prop :=
  ∀ (i : Fin k) (β : Fin m) (z : Point n a.len × ConfigValue X),
    z.1.1.2 ∈ W → z.1.2 = s → codim z.2 ≤ i → z.1.1.1 (radialCoord k i) < c → z ∈ strata σ β →
      ∃ (x : X.Label i.succ) (xE xS : ℕ → ℝ) (r₀ : ℝ) (vS : ConfigValue X), 0 ≤ r₀ ∧
        vS.1.ofTopology = ⟨i.succ, x⟩ ∧ (((xS, z.1.1.2), s), vS) ∈ strata σ β ∧
        z.1.1.1 = Pi.single (radialCoord k i) r₀ + linkEmb k i xE + xS ∧
        ∀ (y : ℕ → ℝ) (t : Fin n → ℝ) (vy : ConfigValue X), t ∈ W →
          (((y, t), s), vy) ∈ strata σ β → vy.1.ofTopology = ⟨i.succ, x⟩ →
          ∀ r, 0 ≤ r → r < c → ∃ val, codim val = codim z.2 ∧
            (((Pi.single (radialCoord k i) r + linkEmb k i xE + y, t), s), val) ∈ strata σ β

/-- A point of a cone splits as a radial and a link point added to a point of the set coned, and
over any point with the same label of any set, at any radial, there is a point of the cone with
the same link point and codimension. -/
theorem exists_shifted_coneSet {l : ℕ} {i : Fin k} {S : Set (Point n l × ConfigValue X)}
    {z : Point n l × ConfigValue X} (hz : z ∈ coneSet i S) :
    ∃ (x : X.Label i.succ) (xE : ℕ → ℝ) (r₀ : ℝ), ∃ zS ∈ S, 0 ≤ r₀ ∧
      zS.2.1.ofTopology = ⟨i.succ, x⟩ ∧
      z.1 = ((Pi.single (radialCoord k i) r₀ + linkEmb k i xE + zS.1.1.1, zS.1.1.2), zS.1.2) ∧
      ∀ (T : Set (Point n l × ConfigValue X)), ∀ zT ∈ T, zT.2.1.ofTopology = ⟨i.succ, x⟩ →
        ∀ r, 0 ≤ r → ∃ val, codim val = codim z.2 ∧
          (((Pi.single (radialCoord k i) r + linkEmb k i xE + zT.1.1.1, zT.1.1.2), zT.1.2), val) ∈
            coneSet i T := by
  obtain ⟨zS, hS, x, hx, j, zE, hE, r₀, hr₀, h₁, h₂, h₃⟩ := hz
  refine ⟨x, zE.1.1.1, r₀, zS, hS, hr₀, hx, h₁, fun T zT hT hxT r hr ↦ ?_⟩
  choose zE' hE' hzE' hdir b w hw hvec using fun dd : Fin (n - (j : ℕ)) ↦ by
    have h := h₃ (dd.castLE (Nat.sub_le _ _))
    rw [dif_pos (show ((dd.castLE (Nat.sub_le _ _) : Fin n) : ℕ) < n - (j : ℕ) from dd.isLt)]
      at h
    exact h
  let val : ConfigValue X :=
    (z.2.1, fun q ↦ if hq : (q : ℕ) < n - (j : ℕ) then
      (Pi.single (radialCoord k i) (b ⟨q, hq⟩) + linkEmb k i (zE' ⟨q, hq⟩).1.2.1 +
          ∑ l, (w ⟨q, hq⟩) l • (zT.2.2 (l.castLE (Nat.sub_le _ _))).1,
        ∑ l, (w ⟨q, hq⟩) l • (zT.2.2 (l.castLE (Nat.sub_le _ _))).2) else 0)
  refine ⟨val, rfl, zT, hT, x, hxT, j, zE, hE, r, hr, rfl, h₂, fun q ↦ ?_⟩
  split
  · next hq =>
    exact ⟨zE' ⟨q, hq⟩, hE' _, hzE' _, hdir _, b ⟨q, hq⟩, w ⟨q, hq⟩, hw _, dif_pos hq⟩
  · next hq => exact dif_neg hq

/-- A point of the strata has no radial of its own codimension. -/
theorem HasStrata.strata_radialCoord (hσ : HasStrata σ β) {i : Fin k}
    {z : Point n a.len × ConfigValue X} (hz : z ∈ strata σ β) (hi : codim z.2 = (i : ℕ) + 1) :
    z.1.1.1 (radialCoord k i) = 0 := by
  obtain ⟨p, hp, rfl⟩ := hz
  have h := hσ.support ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp (radialCoord k i)
    (by rw [show codim _ = _ from hi]; exact radialCoord_notMem i)
  simp [foldedCoord, fold, h]

/-- Exact collars are shifted collars. -/
theorem HasExactCollar.shifted (hσ : ∀ β, HasStrata σ β) (hcol : HasExactCollar σ s W c) :
    HasShiftedCollar σ s W c := by
  intro i β z hzW hzs hzi hzc hz
  obtain ⟨x, xE, r₀, ⟨⟨⟨xS, tS⟩, sS⟩, vS⟩, hS, hr₀, hx, h₁, hup⟩ :=
    exists_shifted_coneSet ((hcol i β z hzW hzs hzi hzc).1 hz)
  simp only [Prod.ext_iff] at h₁
  obtain ⟨⟨hpos, ht⟩, hs⟩ := h₁
  subst hzs
  refine ⟨x, xE, xS, r₀, vS, hr₀, hx, ?_, hpos, fun y t vy htW hy hyx r hr hrc ↦ ?_⟩
  · rw [ht, hs]
    exact hS
  obtain ⟨val, hval, hmem⟩ := hup _ _ hy hyx r hr
  refine ⟨val, hval, (hcol i β
    (((Pi.single (radialCoord k i) r + linkEmb k i xE + y, t), z.1.2), val) htW rfl
    (hval.trans_le hzi) ?_).2 hmem⟩
  have hy0 := (hσ β).strata_radialCoord hy
    (show ((vy.1.ofTopology.1 : Fin (k + 1)) : ℕ) = _ by rw [hyx]; rfl)
  simpa [linkEmb_radialCoord, show y (radialCoord k i) = 0 from hy0] using hrc

/-- The signs folding the radials of a point. -/
def foldSigns (k : ℕ) (z : Fin M → ℝ) (p : Fin M) : ℝ :=
  if (p : ℕ) < k ∧ z p < 0 then -1 else 1

/-- The folding signs change only radials. -/
theorem isRadialSigns_foldSigns (z : Fin M → ℝ) : IsRadialSigns k (foldSigns k z) := fun p ↦ by
  refine ⟨?_, fun hp ↦ if_neg fun hc ↦ absurd hc.1 (not_lt.2 hp)⟩
  unfold foldSigns
  split <;> simp

/-- The folding signs make the radials non-negative. -/
theorem foldSigns_mul_nonneg (z : Fin M → ℝ) {p : Fin M} (hp : (p : ℕ) < k) :
    0 ≤ foldSigns k z p * z p := by
  unfold foldSigns
  by_cases hc : z p < 0
  · rw [if_pos ⟨hp, hc⟩]
    linarith
  · rw [if_neg fun h ↦ hc h.2, one_mul]
    exact not_lt.1 hc

/-- Negating twice changes nothing. -/
theorem signFlip_signFlip {sg : Fin M → ℝ} (hsg : IsRadialSigns k sg)
    (z : (Fin M → ℝ) × (Fin n → ℝ)) : signFlip n sg (signFlip n sg z) = z := by
  refine Prod.ext (funext fun p ↦ ?_) rfl
  rcases (hsg p).1 with h | h <;> simp [h]

/-- Negating commutes with projecting to a level. -/
theorem levelProj_signFlip (i : ℕ) (sg : Fin M → ℝ) (z : (Fin M → ℝ) × (Fin n → ℝ)) :
    levelProj k M n i (signFlip n sg z) = signFlip n sg (levelProj k M n i z) := by
  refine Prod.ext (funext fun p ↦ ?_) rfl
  by_cases h : InLevel k i p <;> simp [h]

/-- A deeper stratum near the projection of a point within the collar, translated, and the radial
line give points of the stratum of the point. -/
theorem eventually_add_mem (hσ : ∀ β, HasStrata σ β) (hkn : k ≤ n)
    (hN : IsChartBound σ.family (n + 2 + M)) (hcol : HasShiftedCollar σ s W c) {j : ℕ} {i : Fin k}
    (hji : j ≤ i) {x : (Fin M → ℝ) × (Fin n → ℝ)} (hx : x ∈ configStratum σ W s j)
    (hpos : ∀ p : Fin M, (p : ℕ) < k → 0 ≤ x.1 p) {ρ : Fin M} (hρ : (ρ : ℕ) = radialCoord k i)
    (hxc : x.1 ρ < c) :
    levelProj k M n ((i : ℕ) + 1) x ∈ configStratum σ W s ((i : ℕ) + 1) ∧
      ∀ᶠ y in 𝓝[configStratum σ W s ((i : ℕ) + 1)] levelProj k M n ((i : ℕ) + 1) x,
        ∀ r, 0 ≤ r → r < c →
          y + (x - levelProj k M n ((i : ℕ) + 1) x) + (r - x.1 ρ) • (Pi.single ρ 1, 0) ∈
            configStratum σ W s j := by
  set I := (i : ℕ) + 1 with hI
  set P := levelProj k M n I x
  have hρI : (ρ : ℕ) = k - I := hρ
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hx.2
  have hcj := codim_eq_of_mem (hσ β) hβ
  have hz := mem_strata_of_nonneg hβ hpos
  obtain ⟨lab, xE, xS, r₀, vS, hr₀, hlab, hS, hz₁, hup⟩ :=
    hcol i β _ hx.1 rfl (hcj.le.trans hji)
      (by show extendZero M x.1 (radialCoord k i) < c; rw [← hρ, extendZero_val]; exact hxc) hz
  have hcS : codim vS = I := by
    show ((vS.1.ofTopology.1 : Fin (k + 1)) : ℕ) = I
    rw [hlab]
    simp [hI]
  -- the link and the radial at a coordinate
  have hlink : ∀ q, InLevel k I q → linkEmb k i xE q = 0 := fun q hq ↦ by
    refine CobordismSingularities.linkEmb_eq_zero (fun t ht ↦ ?_) _
    by_cases hti : t < (i : ℕ)
    · rw [linkCoord_of_lt hti] at ht
      rcases hq with ⟨h, h'⟩ | ⟨h, -⟩ <;> omega
    · rw [linkCoord_of_le (not_lt.1 hti)] at ht
      rcases hq with ⟨h, h'⟩ | ⟨-, h⟩
      · omega
      · refine not_dvd_linkBody i (t - i) ?_
        rwa [show linkBody i (t - i) + 1 = q - k + 1 by omega, ← hI]
  have hne : ∀ q, InLevel k I q → q ≠ radialCoord k i := fun q hq hqe ↦ by
    rw [hqe] at hq
    unfold radialCoord at hq
    rcases hq with ⟨h, h'⟩ | ⟨h, -⟩ <;> omega
  have hxS : xS = extendZero M P.1 := by
    funext q
    by_cases hq : InLevel k I q
    · have h := congrFun hz₁ q
      simp only [Pi.add_apply, Pi.single_eq_of_ne (hne q hq), hlink q hq, zero_add] at h
      rw [← h]
      unfold extendZero
      split
      · simp [P, hq]
      · rfl
    · obtain ⟨p, hp, he⟩ := hS
      have hsupp := (hσ β).support ⟨_, σ.family.mem_total_of_mem_part hp⟩ hp q
      have hval : vS = value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩ := congrArg Prod.snd he
      rw [← hval, hcS] at hsupp
      have h0 := hsupp fun hmem ↦ hq (hmem.imp (fun hlt ↦ ⟨by omega, by omega⟩) id)
      have hq' : xS q = foldedCoord p.1.1 (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩) q :=
        congrFun (congrArg (fun w ↦ w.1.1.1) he) q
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
  have hxP : ∀ q, extendZero M x.1 q = (Pi.single (radialCoord k i) r₀ : ℕ → ℝ) q +
      linkEmb k i xE q + extendZero M P.1 q := fun q ↦ by
    rw [← hxS]
    exact congrFun hz₁ q
  have hρn : ¬ InLevel k I (ρ : ℕ) := by
    rintro (⟨_, h⟩ | ⟨h, -⟩) <;> omega
  have hr₀ρ : x.1 ρ = r₀ := by
    have h := hxP ρ
    rw [extendZero_val, extendZero_val, hρ, Pi.single_eq_same,
      CobordismSingularities.linkEmb_eq_zero
      (fun t ↦ linkCoord_ne_radialCoord i.isLt t)] at h
    simpa [P, hρn] using h
  -- the deeper point
  rw [hxS] at hS
  obtain ⟨hPmem, hPval⟩ :
      ∃ h : inclPoint (n + 2 + M) (chartBase n I M + chartIncl n M P, s) ∈ σ.family.part β,
        value σ ⟨_, σ.family.mem_total_of_mem_part h⟩ = vS := by
    have h := exists_of_mem_strata hσ hkn hN (z := P) hS
    rw [show codim vS = I from hcS] at h
    exact h
  refine ⟨⟨hx.1, σ.family.mem_total_of_mem_part hPmem⟩, ?_⟩
  have hcont : Continuous fun y : (Fin M → ℝ) × (Fin n → ℝ) ↦
      inclPoint (n + 2 + M) (chartBase n I M + chartIncl n M y, s) :=
    (continuous_inclPoint _).comp
      ((continuous_const.add (chartIncl n M).continuous).prodMk continuous_const)
  filter_upwards [(hcont.tendsto P).mono_left nhdsWithin_le_nhds
      (eventually_same_label σ hPmem), self_mem_nhdsWithin] with y hy hyA r hr hrc
  obtain ⟨hyβ, hylab⟩ := hy hyA.2
  let sg := foldSigns k y.1
  have hsg : IsRadialSigns k sg := isRadialSigns_foldSigns y.1
  obtain ⟨hfy, hfval⟩ := exists_signFlip hσ hkn hsg hyβ
  let vy := value σ ⟨_, σ.family.mem_total_of_mem_part hfy⟩
  have hylab' : vy.1.ofTopology = ⟨i.succ, lab⟩ := by
    show (value σ ⟨_, σ.family.mem_total_of_mem_part hfy⟩).1.ofTopology = _
    rw [hfval, hylab, hPval]
    exact hlab
  have hstr := mem_strata_of_nonneg hfy fun p hp ↦ by
    simpa [sg] using foldSigns_mul_nonneg y.1 hp
  let D := x - P + (r - x.1 ρ) • ((Pi.single ρ 1, 0) : (Fin M → ℝ) × (Fin n → ℝ))
  let z := signFlip n sg y + D
  have hzcoord : extendZero M z.1 = Pi.single (radialCoord k i) r + linkEmb k i xE +
      extendZero M (signFlip n sg y).1 := by
    funext q
    have h := hxP q
    simp only [Pi.add_apply]
    by_cases hq : q < M
    · simp only [extendZero, dif_pos hq] at h ⊢
      by_cases hqρ : q = radialCoord k i
      · obtain rfl : (⟨q, hq⟩ : Fin M) = ρ := Fin.ext (hqρ.trans hρ.symm)
        subst hqρ
        rw [Pi.single_eq_same] at h ⊢
        simp only [z, D, Prod.fst_add, Prod.fst_sub, Prod.smul_fst, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        linarith
      · have hqρ' : (⟨q, hq⟩ : Fin M) ≠ ρ := fun e' ↦ hqρ (by rw [← hρ, ← e'])
        rw [Pi.single_eq_of_ne hqρ] at h ⊢
        simp only [z, D, Prod.fst_add, Prod.fst_sub, Prod.smul_fst, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, Pi.single_eq_of_ne hqρ', smul_zero, add_zero]
        linarith
    · simp only [extendZero, dif_neg hq] at h ⊢
      have hqρ : q ≠ radialCoord k i := fun e' ↦ hq (by rw [e', ← hρ]; exact ρ.isLt)
      rw [Pi.single_eq_of_ne hqρ] at h ⊢
      linarith
  have hD₂ : D.2 = 0 := by simp [D, P]
  -- the translate is in the strata
  have hsnd : (signFlip n sg y).2 = y.2 := signFlip_snd ..
  obtain ⟨val, hcval, hzstr⟩ := hup _ _ _ (by rw [hsnd]; exact hyA.1) hstr hylab' r hr hrc
  rw [← hzcoord] at hzstr
  have hz₂ : z.2 = (signFlip n sg y).2 := by simp [z, hD₂]
  rw [← hz₂] at hzstr
  obtain ⟨hzβ, -⟩ := exists_of_mem_strata hσ hkn hN hzstr
  rw [hcval.trans hcj] at hzβ
  obtain ⟨hzβ', -⟩ := exists_signFlip hσ hkn hsg hzβ
  have hfix : signFlip n sg z = y + (x - P) + (r - x.1 ρ) • (Pi.single ρ 1, 0) := by
    have hD : signFlip n sg D = D := by
      refine Prod.ext (funext fun p ↦ ?_) rfl
      by_cases hp : InLevel k I p
      · have hpρ : p ≠ ρ := fun e' ↦ hρn (e' ▸ hp)
        simp [D, P, hp, hpρ]
      · have : sg p = 1 := by
          show foldSigns k y.1 p = 1
          rw [foldSigns, if_neg]
          rintro ⟨-, hneg⟩
          exact absurd (support_configStratum hσ hyA hp) hneg.ne
        simp [this]
    rw [show z = signFlip n sg y + D from rfl, map_add, signFlip_signFlip hsg, hD, add_assoc]
  refine ⟨?_, ?_⟩
  · simp only [Prod.snd_add, Prod.snd_sub, P, levelProj_snd, sub_self, Prod.smul_snd, smul_zero,
      add_zero]
    exact hyA.1
  · rw [← hfix]
    exact σ.family.mem_total_of_mem_part hzβ'

/-- **The doubled strata are stratified.** Over a window with collars of one width they form a
stratified set for bands within the width. -/
theorem isStratified_configStratum (hσ : ∀ β, HasStrata σ β) (hkn : k ≤ n)
    (hN : IsChartBound σ.family (n + 2 + M)) (hW : IsOpen W) (hc : 0 < c)
    (hcol : HasShiftedCollar σ s W c) (he : ∀ i ∈ Finset.Icc 1 k, e i < c ^ 2) :
    IsStratified k e (configStratum (M := M) σ W s) where
  isSubmanifold _ hj := isSubmanifold_configStratum hσ hkn hN hW hj
  support _ _ _ hx _ hp := support_configStratum hσ hx hp
  signFlip_mem _ _ x hx sg hsg := by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hx.2
    exact ⟨by simpa using hx.1,
      σ.family.mem_total_of_mem_part (exists_signFlip hσ hkn hsg hβ).choose⟩
  levelProj_mem := by
    intro j i hji hik x hx ρ hρ hxe
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    set sg := foldSigns k x.1
    have hsg : IsRadialSigns k sg := isRadialSigns_foldSigns x.1
    set x' := signFlip n sg x
    have hflip : ∀ {q} {z : (Fin M → ℝ) × (Fin n → ℝ)}, z ∈ configStratum σ W s q →
        signFlip n sg z ∈ configStratum σ W s q := fun {q z} hz ↦ by
      obtain ⟨β, hβ⟩ := mem_iUnion.1 hz.2
      exact ⟨by simpa using hz.1,
        σ.family.mem_total_of_mem_part (exists_signFlip hσ hkn hsg hβ).choose⟩
    have hsq : x'.1 ρ ^ 2 ≤ e (i' + 1) := by
      rcases (hsg ρ).1 with h | h <;> simpa [x', h] using hxe
    have hρk : (ρ : ℕ) < k := by omega
    have hρ0 : 0 ≤ x'.1 ρ := by simpa [x'] using foldSigns_mul_nonneg x.1 hρk
    have hρc : x'.1 ρ < c := (sq_lt_sq₀ hρ0 hc.le).1
      (hsq.trans_lt (he _ (Finset.mem_Icc.2 ⟨by omega, hik⟩)))
    obtain ⟨hP, hnear⟩ := eventually_add_mem hσ hkn hN hcol (i := ⟨i', by omega⟩)
      (Nat.lt_succ_iff.1 hji) (hflip hx)
      (fun p hp ↦ by simpa [x'] using foldSigns_mul_nonneg x.1 hp) hρ hρc
    have hinv := signFlip_signFlip (n := n) hsg
    have hxx : signFlip n sg x' = x := hinv x
    have hproj : levelProj k M n (i' + 1) x = signFlip n sg (levelProj k M n (i' + 1) x') := by
      rw [← levelProj_signFlip, hxx]
    refine ⟨hproj ▸ hflip hP, fun u hu r ↦ ?_⟩
    set P := levelProj k M n (i' + 1) x'
    set v : (Fin M → ℝ) × (Fin n → ℝ) := (Pi.single ρ 1, 0)
    have hu' : signFlip n sg u ∈ tangentSpan (configStratum σ W s (i' + 1)) P := by
      have h := map_mem_tangentSpan (signFlip n sg) (fun z hz ↦ hflip hz) hu
      rwa [hproj, hinv] at h
    -- the translates
    have hshift : signFlip n sg u ∈ tangentSpan (configStratum σ W s j) x' := by
      refine Submodule.span_mono ?_ hu'
      intro w hw
      have hset : 𝓝[configStratum σ W s (i' + 1)] P ≤
          𝓝[{y | y + (x' - P) ∈ configStratum σ W s j}] P :=
        le_inf inf_le_left (le_principal_iff.2 (hnear.mono fun y hy ↦ by
          have h := hy (x'.1 ρ) hρ0 hρc
          rwa [sub_self, zero_smul, add_zero] at h))
      have h := ((hasFDerivAt_id P).add_const (x' - P)).hasFDerivWithinAt
        (s := {y | y + (x' - P) ∈ configStratum σ W s j}) |>.mapsTo_tangent_cone
          (tangentConeAt_mono_nhds hset hw)
      refine tangentConeAt_mono (image_subset_iff.2
        (show {y | y + (x' - P) ∈ configStratum σ W s j} ⊆
        (fun y ↦ y + (x' - P)) ⁻¹' configStratum σ W s j from fun y hy ↦ hy)) ?_
      simpa using h
    have hline : v ∈ tangentSpan (configStratum σ W s j) x' := by
      obtain ⟨ε, hε, hεc⟩ : ∃ ε, 0 < ε ∧ x'.1 ρ + ε < c :=
        ⟨(c - x'.1 ρ) / 2, by linarith, by linarith⟩
      have hseg : segment ℝ x' (x' + ε • v) ⊆ configStratum σ W s j := by
        rw [segment_eq_image']
        rintro _ ⟨θ, ⟨hθ₀, hθ₁⟩, rfl⟩
        have h := (hnear.self_of_nhdsWithin hP) (x'.1 ρ + θ * ε) (by positivity)
          (by nlinarith)
        rw [add_sub_cancel_left, add_sub_cancel] at h
        simpa [smul_smul] using h
      have h := Submodule.smul_mem _ ε⁻¹
        (Submodule.subset_span (mem_tangentConeAt_of_segment_subset hseg) :
          x' + ε • v - x' ∈ Submodule.span ℝ (tangentConeAt ℝ (configStratum σ W s j) x'))
      rwa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hε.ne', one_smul] at h
    have hlift := map_mem_tangentSpan (signFlip n sg) (fun z hz ↦ hflip hz)
      (Submodule.add_mem _ hshift (Submodule.smul_mem _ (sg ρ * r) hline))
    rw [hxx] at hlift
    refine ⟨_, hlift, ?_, ?_⟩
    · have hvP : levelProj k M n (i' + 1) v = 0 := by
        refine Prod.ext (funext fun p ↦ ?_) rfl
        rw [levelProj_fst]
        split
        · next hp =>
          have hne : p ≠ ρ := by
            rintro rfl
            rcases hp with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          simp [v, hne]
        · rfl
      have huP : levelProj k M n (i' + 1) u = u := by
        refine Prod.ext (funext fun p ↦ ?_) rfl
        rw [levelProj_fst]
        split
        · rfl
        · next hp =>
          exact (eq_zero_of_mem_tangentSpan (hproj ▸ hflip hP)
            ((ContinuousLinearMap.proj p).comp (ContinuousLinearMap.fst ℝ _ _))
            (fun z hz ↦ support_configStratum hσ hz hp) hu).symm
      rw [levelProj_signFlip, map_add, map_smul, hvP, smul_zero, add_zero, levelProj_signFlip,
        huP, hinv]
    · have hu0 : u.1 ρ = 0 := eq_zero_of_mem_tangentSpan (hproj ▸ hflip hP)
        ((ContinuousLinearMap.proj ρ).comp (ContinuousLinearMap.fst ℝ _ _))
        (fun z hz ↦ support_configStratum hσ hz (by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega)) hu
      rcases (hsg ρ).1 with h | h <;> simp [v, h, hu0]

/-- The derivative of the feature of configurations. -/
theorem fderiv_configFeature (hd : ∀ i ∈ Finset.Icc 1 k, 0 < d i)
    (he : ∀ i ∈ Finset.Icc 1 k, 0 < e i) (v w : ConfigCoords n M) :
    fderiv ℝ (configFeature k d e n M) v.1 w.1 =
      fderiv ℝ (evenCoords k d e M) (chartDrop n M v).1 (chartDrop n M w).1 := by
  let L : (Fin (n + 2 + M) → ℝ) →L[ℝ] Fin M → ℝ :=
    ContinuousLinearMap.pi fun p ↦ ContinuousLinearMap.proj (Fin.natAdd (n + 2) p)
  have h : HasFDerivAt (configFeature k d e n M)
      ((fderiv ℝ (evenCoords k d e M) (chartDrop n M v).1).comp L) v.1 :=
    ((contDiff_evenCoords hd he).differentiable (by simp)
      (chartDrop n M v).1).hasFDerivAt.comp v.1 L.hasFDerivAt
  rw [h.fderiv]
  rfl

/-- The tangent vectors of the stratum at the coordinates of a point of a member, moved to the
point, are tangent to the member. -/
theorem chartIncl_mem_tangentSpan (hσ : ∀ β, HasStrata σ β) (hkn : k ≤ n) {v : ConfigCoords n M}
    {β : Fin m} (hβ : inclPoint (n + 2 + M) (v, s) ∈ σ.family.part β)
    {w : (Fin M → ℝ) × (Fin n → ℝ)}
    (hw : w ∈ tangentSpan (configStratum σ W s
      (codim (value σ ⟨_, σ.family.mem_total_of_mem_part hβ⟩))) (chartDrop n M v)) :
    chartIncl n M w ∈
      tangentSpan {v | inclPoint (n + 2 + M) (v, s) ∈ σ.family.total ∧ v.2 ∈ W} v := by
  have hst := (hσ β).standIn ⟨_, σ.family.mem_total_of_mem_part hβ⟩ hβ
  set j := codim (value σ ⟨_, σ.family.mem_total_of_mem_part hβ⟩)
  set z := chartDrop n M v
  -- the stratum moved to the stand-in of the point
  have hmaps : ∀ y ∈ configStratum σ W s j, v + chartIncl n M (y - z) ∈
      {v | inclPoint (n + 2 + M) (v, s) ∈ σ.family.total ∧ v.2 ∈ W} := fun y hyA ↦ by
    obtain ⟨β', hβ'⟩ := mem_iUnion.1 hyA.2
    refine ⟨σ.family.mem_total_of_mem_part ((hσ β').exists_of_fold hβ' ?_ ?_ ?_).choose,
      by simpa [z] using hyA.1⟩
    · simp [z]
    · rw [codim_eq_of_mem (hσ β') hβ']
      have hq : ∀ q, q < n + 2 → (inclPoint (n + 2 + M) (v + chartIncl n M (y - z), s)).1.1 q =
          (inclPoint (n + 2 + M) (v, s)).1.1 q := fun q hq ↦ by
        rw [inclPoint_apply_of_lt _ (by omega : q < n + 2 + M),
          inclPoint_apply_of_lt _ (by omega : q < n + 2 + M), Prod.fst_add, Pi.add_apply,
          chartIncl_fst_of_lt _ hq, add_zero]
      have hjn : j ≤ n := (codim_le _).trans hkn
      refine ⟨(hq 0 (by omega)).trans hst.tag,
        (Finset.sum_congr rfl fun q hqr ↦ ?_).trans hst.sphere,
        fun q h₁ h₂ ↦ (hq q h₂).trans (hst.rest q h₁ h₂)⟩
      rw [hq (q + 1) (by simp only [Finset.mem_range] at hqr; omega)]
    · simp [z, map_add, map_sub]
  let T : ((Fin M → ℝ) × (Fin n → ℝ)) → ConfigCoords n M := fun y ↦ v + chartIncl n M (y - z)
  have hT : HasFDerivAt T (chartIncl n M) z :=
    (((chartIncl n M).hasFDerivAt).comp z ((hasFDerivAt_id z).sub_const z)).const_add v
  have hTz : T z = v := by simp [T]
  have hm : chartIncl n M w ∈ (Submodule.span ℝ
      (tangentConeAt ℝ (configStratum σ W s j) z)).map (chartIncl n M).toLinearMap :=
    Submodule.mem_map_of_mem hw
  rw [Submodule.map_span] at hm
  refine Submodule.span_mono ?_ hm
  rintro _ ⟨u', hu', rfl⟩
  rw [← hTz]
  exact tangentConeAt_mono
    (show T '' configStratum σ W s j ⊆
        {v | inclPoint (n + 2 + M) (v, s) ∈ σ.family.total ∧ v.2 ∈ W} from
      image_subset_iff.2 fun y hy ↦ hmaps y hy)
    (hT.hasFDerivWithinAt.mapsTo_tangent_cone hu')

/-- The image of a submanifold of coordinates of the double is a submanifold. -/
theorem isSubmanifold_chartIncl_image {q : ℕ} {S : Set ((Fin M → ℝ) × (Fin n → ℝ))}
    (hS : IsSubmanifold q S) : IsSubmanifold q (chartIncl n M '' S) := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨c, hc⟩ := hS y hy
  refine ⟨
    { domain := c.domain
      source := chartDrop n M ⁻¹' c.source
      param := fun x ↦ chartIncl n M (c.param x)
      coord := fun v ↦ c.coord (chartDrop n M v)
      isOpen_domain := c.isOpen_domain
      isOpen_source := c.isOpen_source.preimage (chartDrop n M).continuous
      contDiffOn_param := (chartIncl n M).contDiff.comp_contDiffOn c.contDiffOn_param
      contDiffOn_coord :=
        c.contDiffOn_coord.comp (chartDrop n M).contDiff.contDiffOn fun _ hv ↦ hv
      param_mem := fun x hx ↦ ⟨mem_image_of_mem _ (c.param_mem x hx).1,
        by simpa using (c.param_mem x hx).2⟩
      coord_mem := fun v hv ↦ c.coord_mem _ hv
      coord_param := fun x hx ↦ by simpa using c.coord_param x hx
      param_coord := ?_ }, by simpa using hc⟩
  rintro _ ⟨⟨z, hz, rfl⟩, hzs⟩
  rw [mem_preimage, chartDrop_chartIncl] at hzs
  rw [chartDrop_chartIncl, c.param_coord z ⟨hz, hzs⟩]

/-- The feature at included coordinates of the double. -/
theorem configFeature_chartIncl (z : (Fin M → ℝ) × (Fin n → ℝ)) :
    configFeature k d e n M (chartIncl n M z).1 = evenCoords k d e M z.1 :=
  congrArg (evenCoords k d e M) (congrArg Prod.fst (chartDrop_chartIncl z) :)

/-- The feature of configurations ignores stand-ins and signs of radials, and within the narrow
width of a wall sees only the stratum. -/
theorem isConfigFeature_configFeature (hd : ∀ i ∈ Finset.Icc 1 k, 0 < d i)
    (hde : ∀ i ∈ Finset.Icc 1 k, d i ≤ e i) :
    IsConfigFeature n k (configFeature k d e n M) where
  eq_of_fold y y' h := evenCoords_eq_of_sq fun p ↦ by
    have hp : fold k (coordPart n y) p = fold k (coordPart n y') p := congrFun h p
    by_cases hpk : (p : ℕ) < k
    · simp only [fold, if_pos hpk] at hp
      rw [if_pos hpk]
      exact (sq_eq_sq_iff_abs_eq_abs _ _).2 hp
    · simp only [fold, if_neg hpk] at hp
      rw [if_neg hpk]
      exact hp
  eq_of_collar i := by
    have hi : (i : ℕ) + 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.2 ⟨Nat.le_add_left 1 _, i.isLt⟩
    refine ⟨Real.sqrt (d ((i : ℕ) + 1)), Real.sqrt_pos.2 (hd _ hi), fun y y' h hy hy' ↦ ?_⟩
    have hr : ∀ z : ℕ → ℝ, |coordPart n z (radialCoord k i)| < Real.sqrt (d ((i : ℕ) + 1)) →
        extendZero M (squareFin k M fun p : Fin M ↦ z (n + 2 + p)) (k - ((i : ℕ) + 1)) ≤
          d ((i : ℕ) + 1) := fun z hz ↦ by
      unfold extendZero
      split
      · rw [squareFin, if_pos (show k - ((i : ℕ) + 1) < k by omega)]
        have hsq : coordPart n z (radialCoord k i) ^ 2 < d ((i : ℕ) + 1) := by
          rw [← sq_abs]
          exact (Real.lt_sqrt (abs_nonneg _)).1 hz
        exact hsq.le
      · exact (hd _ hi).le
    refine evenCoords_eq_of_collar hi ((hd _ hi).trans_le (hde _ hi)) (fun p hp ↦ ?_)
      ((hr y hy).trans (hde _ hi)) ((hr y' hy').trans (hde _ hi)) ?_
    · exact h p (hp.imp (fun h' ↦ by omega) id)
    · have e₁ := switch_of_le (hd _ hi) (hr y hy)
      have e₂ := switch_of_le (hd _ hi) (hr y' hy')
      simp only [Fin.val_natAdd] at e₁ e₂ ⊢
      rw [e₁, e₂, mul_zero, mul_zero]

/-- **Models from pieces of the strata.** When each point of the strata over the window is over
an immersed piece of countably many, with lifts to its stratum, the member has immersed models. -/
theorem hasImmersedModels_of_cover (hσ : ∀ β, HasStrata σ β) (hkn : k ≤ n)
    (hd : ∀ i ∈ Finset.Icc 1 k, 0 < d i) (he : ∀ i ∈ Finset.Icc 1 k, 0 < e i)
    {ι : Type} [Countable ι] (dim : ι → ℕ) (S : ι → Set ((Fin M → ℝ) × (Fin n → ℝ)))
    (hdim : ∀ i, dim i ≤ n) (hS : ∀ i, IsSubmanifold (dim i) (S i))
    (hcover : ∀ j ≤ k, ∀ z ∈ configStratum σ W s j, ∃ i, ∃ y ∈ S i,
      (∀ u ∈ tangentSpan (S i) y, fderiv ℝ (timedFeature k d e M n) y u = 0 → u = 0) ∧
      timedFeature k d e M n y = timedFeature k d e M n z ∧
      ∀ u ∈ tangentSpan (S i) y, ∃ w ∈ tangentSpan (configStratum σ W s j) z, w.2 = u.2 ∧
        fderiv ℝ (timedFeature k d e M n) z w = fderiv ℝ (timedFeature k d e M n) y u) :
    HasImmersedModels (configFeature k d e n M)
      {v | inclPoint (n + 2 + M) (v, s) ∈ σ.family.total ∧ v.2 ∈ W} := by
  refine ⟨ι, inferInstance, dim, fun i ↦ chartIncl n M '' S i, hdim,
    fun i ↦ isSubmanifold_chartIncl_image (hS i), fun v hv ↦ ?_⟩
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hv.1
  obtain ⟨hz, -⟩ := exists_mem_configStratum hσ hkn hβ
  obtain ⟨i, y, hy, himm, heq, hlift⟩ :=
    hcover _ (codim_le _) (chartDrop n M v) ⟨hv.2, σ.family.mem_total_of_mem_part hz⟩
  have hmap : tangentSpan (chartIncl n M '' S i) (chartIncl n M y) =
      (tangentSpan (S i) y).map (chartIncl n M).toLinearMap := by
    rw [tangentSpan, tangentSpan, tangentConeAt_image _ _ chartDrop_chartIncl, Submodule.map_span]
    rfl
  refine ⟨i, chartIncl n M y, mem_image_of_mem _ hy, fun u hu hu₂ hu₁ ↦ ?_,
    (congrArg Prod.snd heq :), (configFeature_chartIncl y).trans (congrArg Prod.fst heq :),
    fun u hu ↦ ?_⟩
  · rw [hmap] at hu
    obtain ⟨u', hu', rfl⟩ := hu
    change fderiv ℝ (configFeature k d e n M) (chartIncl n M y).1 (chartIncl n M u').1 = 0 at hu₁
    rw [fderiv_configFeature hd he, chartDrop_chartIncl, chartDrop_chartIncl] at hu₁
    show chartIncl n M u' = 0
    rw [himm u' hu' (by rw [fderiv_timedFeature hd he, hu₁, show u'.2 = 0 from hu₂]; rfl),
      map_zero]
  · rw [hmap] at hu
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨w, hw, hw₂, hwd⟩ := hlift u' hu'
    refine ⟨chartIncl n M w, chartIncl_mem_tangentSpan hσ hkn hβ hw, hw₂, ?_⟩
    show fderiv ℝ (configFeature k d e n M) v.1 (chartIncl n M w).1 =
      fderiv ℝ (configFeature k d e n M) (chartIncl n M y).1 (chartIncl n M u').1
    rw [fderiv_timedFeature hd he, fderiv_timedFeature hd he] at hwd
    rw [fderiv_configFeature hd he, fderiv_configFeature hd he]
    simp only [chartDrop_chartIncl]
    exact congrArg Prod.fst hwd

end CobordismSingularities.Excision
