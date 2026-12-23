/-
A punctured torus about two curves of a surface which cross once.
-/
import Canon.Lemmas.Skein.Punctured.CrossSqueeze
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingDescent
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.FibredBands

/-!
# A punctured torus about two curves crossing once

Let `a` and `b` be simple closed curves of a surface `S`, each the fibre of a band about the
other, the two bands agreeing near the crossing with the coordinates exchanged.  Thin such bands
form a cross: the image of the neighbourhood of the lines `x ∈ ℤ + 1/2`, `y ∈ ℤ + 1/2` of the
plane, injective modulo the integer lattice.  After the squeeze of the plane without the lattice
onto this neighbourhood it is a smooth embedding of the once-punctured torus in `S` which takes
the two standard curves to `b` and `a`.

No orientation enters: the punctured torus is later given the orientation pulled back from `S`.

## Main results

* `Skein.Punctured.exists_map_of_planeData`: a map of the plane without the lattice which is a
  local diffeomorphism and injective modulo the lattice descends to the punctured torus.
* `Skein.Punctured.exists_map_of_fibredBands`: the punctured torus about `a` and `b`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein.Punctured

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-! ### Descent to the punctured torus -/

/-- The covering of the punctured torus is smooth at the points off the lattice. -/
theorem contMDiffAt_proj {q : ℝ × ℝ} (hq : q ∉ lattice) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ proj q := by
  refine (ContMDiffAt.subtypeVal_comp_iff Surface.puncturedTorus proj q).1 ?_
  refine Cover.contMDiff_pexp.contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [StraightMove.isClosed_lattice.isOpen_compl.mem_nhds hq] with p hp
  exact coe_proj_of_notMem hp

/-- A section of the covering, smooth at a point, has bijective differential there. -/
theorem bijective_mfderiv_section {σ : Surface.puncturedTorus → ℝ × ℝ}
    (hσ : ∀ x, σ x ∉ lattice ∧ proj (σ x) = x) {x₀ : Surface.puncturedTorus}
    (hσx : ContMDiffAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ × ℝ) ∞ σ x₀) :
    Bijective (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ × ℝ) σ x₀) := by
  have hid : proj ∘ σ = id := funext fun x => (hσ x).2
  have h := mfderiv_comp x₀ ((contMDiffAt_proj (hσ x₀).1).mdifferentiableAt (by simp))
    (hσx.mdifferentiableAt (by simp))
  rw [hid, mfderiv_id] at h
  have hinj : Injective (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ × ℝ) σ x₀) := fun v v' e => by
    have := congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) proj (σ x₀)) e
    exact (congrArg (fun L => L v) h).trans (this.trans (congrArg (fun L => L v') h).symm)
  let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ × ℝ :=
    (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ × ℝ) σ x₀).toLinearMap
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D)
    (by simp)).1 hinj⟩

/-- A map of the plane without the lattice which is invariant under the lattice, injective
modulo it and a local diffeomorphism descends to a smooth injective map of the punctured torus
with bijective differentials. -/
theorem exists_map_of_planeData {G : ℝ × ℝ → S}
    (hs : ∀ q, q ∉ lattice → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ G q)
    (hd : ∀ q, q ∉ lattice → Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) G q))
    (hinv : ∀ q q', q' ∉ lattice → q - q' ∈ lattice → G q = G q')
    (hinj : ∀ q q', q ∉ lattice → q' ∉ lattice → G q = G q' → q - q' ∈ lattice) :
    ∃ f : Surface.puncturedTorus → S, ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ f ∧ Injective f ∧
      (∀ x, Bijective (mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 2) f x)) ∧
      ∀ q, q ∉ lattice → f (proj q) = G q := by
  open TwicePuncturedDisc in
  have hval : ∀ q, q ∉ lattice → G (planeLift (proj q)) = G q := fun q hq =>
    hinv _ _ hq ((proj_eq_proj_iff (planeLift_notMem _) hq).1 (proj_planeLift _))
  open TwicePuncturedDisc in
  have heq : ∀ σ : Surface.puncturedTorus → ℝ × ℝ, (∀ x, σ x ∉ lattice ∧ proj (σ x) = x) →
      (fun x => G (planeLift x)) = G ∘ σ := fun σ hσ => funext fun x => by
    rw [comp_apply, ← hval _ (hσ x).1, (hσ x).2]
  open TwicePuncturedDisc in
  refine ⟨fun x => G (planeLift x), fun x₀ => ?_, fun x x' h => ?_, fun x₀ => ?_, hval⟩
  · obtain ⟨σ, hσ, hσx⟩ := exists_section_proj x₀
    rw [heq σ hσ]
    exact (hs _ (hσ x₀).1).comp x₀ hσx
  · rw [← proj_planeLift x, ← proj_planeLift x']
    exact (proj_eq_proj_iff (planeLift_notMem x) (planeLift_notMem x')).2
      (hinj _ _ (planeLift_notMem x) (planeLift_notMem x') h)
  · obtain ⟨σ, hσ, hσx⟩ := exists_section_proj x₀
    rw [heq σ hσ, mfderiv_comp x₀ ((hs _ (hσ x₀).1).mdifferentiableAt (by simp))
      (hσx.mdifferentiableAt (by simp))]
    exact (hd _ (hσ x₀).1).comp (bijective_mfderiv_section hσ hσx)

/-! ### The position relative to the half-integers -/

/-- The signed distance to the middle of the unit interval between consecutive integers. -/
private def offset (x : ℝ) : ℝ := x - ⌊x⌋ - 1 / 2

private theorem offset_add_intCast (x : ℝ) (m : ℤ) : offset (x + m) = offset x := by
  simp only [offset, Int.floor_add_intCast, Int.cast_add]
  ring

private theorem eq_offset (x : ℝ) : x = (⌊x⌋ : ℝ) + 1 / 2 + offset x := by
  simp only [offset]
  ring

private theorem offset_eventuallyEq {x w : ℝ} (hw : w ≤ 1 / 2) (h : |offset x| < w) :
    ∀ᶠ y in 𝓝 x, offset y = y - ⌊x⌋ - 1 / 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rw [offset] at h1 h2
  filter_upwards [Ioo_mem_nhds (show (⌊x⌋ : ℝ) < x by linarith)
    (show x < (⌊x⌋ : ℝ) + 1 by linarith)] with y hy
  rw [offset, Int.floor_eq_iff.2 (⟨hy.1.le, hy.2⟩ : (⌊x⌋ : ℝ) ≤ y ∧ y < (⌊x⌋ : ℝ) + 1)]

private theorem mem_cross_iff_offset {w : ℝ} (hw : w ≤ 1 / 2) {q : ℝ × ℝ} :
    q ∈ cross w ↔ |offset q.1| < w ∨ |offset q.2| < w := by
  have h : ∀ x : ℝ, (∃ k : ℤ, |x - (k + 1 / 2)| < w) ↔ |offset x| < w := fun x =>
    ⟨fun ⟨k, hk⟩ => by
      obtain ⟨h1, h2⟩ := abs_lt.1 hk
      have hfl : ⌊x⌋ = k := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
      rwa [offset, hfl, sub_sub],
    fun hk => ⟨⌊x⌋, by rwa [← sub_sub]⟩⟩
  rw [mem_cross_iff_exists, h, h]

private theorem mem_lattice_of_eq {p : ℝ × ℝ} (m n : ℤ) (h1 : p.1 = m) (h2 : p.2 = n) :
    p ∈ lattice :=
  ⟨(m, n), Prod.ext h1.symm h2.symm⟩

/-! ### The cross -/

/-- The map of the cross given by two bands. -/
private def crossMap (e e' : ℝ × ℝ → S) (w : ℝ) (q : ℝ × ℝ) : S :=
  if |offset q.2| < w then e (q.1 - 1 / 2, offset q.2) else e' (q.2 - 1 / 2, offset q.1)

open Canon in
/-- **The punctured torus about two curves crossing once.**  If each of the curves `a`, `b` is
the fibre of a band about the other, the bands agree near the crossing with the coordinates
exchanged, and the curves meet only there, then some smooth injective map of the punctured torus
into the surface with bijective differentials takes the two standard curves to `b` and `a`. -/
theorem exists_map_of_fibredBands [T2Space S] [IsManifold (𝓡 2) ∞ S]
    {a b : SimpleClosedCurve (𝓡 2) S} {e e' : ℝ × ℝ → S} {w w' δ : ℝ} (hδ : 0 < δ)
    (hb : IsFibredBand e a w) (hb' : IsFibredBand e' b w')
    (hcore : ∀ x, e (x, 0) = b x) (hcore' : ∀ x, e' (x, 0) = a x)
    (hswap : ∀ x y, |x| < δ → |y| < δ → e' (x, y) = e (y, x))
    (h1 : ∀ s t, a s = b t → (∃ m : ℤ, s = m) ∧ ∃ m : ℤ, t = m) :
    ∃ f : Surface.puncturedTorus → S, ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ f ∧ Injective f ∧
      (∀ x, Bijective (mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 2) f x)) ∧
      f '' pSet ![slopeLoop (1, 0)] = b.range ∧ f '' pSet ![slopeLoop (0, 1)] = a.range := by
  have hw := hb.band.pos
  have hw' := hb'.band.pos
  -- the size of the corner
  obtain ⟨η, hη, hηδ, hηw, hη4⟩ : ∃ η, 0 < η ∧ η < δ ∧ η < w ∧ η < 1 / 4 :=
    ⟨min (min δ w) (1 / 4) / 2, by positivity,
      (half_lt_self (by positivity)).trans_le ((min_le_left _ _).trans (min_le_left _ _)),
      (half_lt_self (by positivity)).trans_le ((min_le_left _ _).trans (min_le_right _ _)),
      (half_lt_self (by positivity)).trans_le (min_le_right _ _)⟩
  -- off the corners the bands are apart
  have hsep : ∀ᶠ z : ℝ × ℝ in 𝓝 0,
      ∀ p ∈ Icc η (1 - η) ×ˢ Icc (0 : ℝ) 1 ∪ Icc (0 : ℝ) 1 ×ˢ Icc η (1 - η),
        e (p.1, z.1) ≠ e' (p.2, z.2) := by
    refine ((isCompact_Icc.prod isCompact_Icc).union
      (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually fun p hp => ?_
    have hne : e (p.1, 0) ≠ e' (p.2, 0) := fun h => by
      rw [hcore, hcore'] at h
      obtain ⟨⟨m, hm⟩, n, hn⟩ := h1 p.2 p.1 h.symm
      have key : ∀ k : ℤ, (k : ℝ) ∈ Icc η (1 - η) → False := fun k hk => by
        have h0 : ((0 : ℤ) : ℝ) < k := by push_cast; linarith [hk.1]
        have h0' : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hk.2]
        have := Int.cast_lt.1 h0
        have := Int.cast_lt.1 h0'
        omega
      rcases hp with hp | hp
      · exact key n (hn ▸ hp.1)
      · exact key m (hm ▸ hp.2)
    have hc : ContinuousAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (e (z.2.1, z.1.1), e' (z.2.2, z.1.2)))
        (0, p) :=
      ContinuousAt.prodMk
        (ContinuousAt.comp (x := ((0 : ℝ × ℝ), p))
          (f := fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.2.1, z.1.1))
          (hb.band.contMDiffAt _ (mk_zero_mem_strip hw _)).continuousAt
          (by fun_prop))
        (ContinuousAt.comp (x := ((0 : ℝ × ℝ), p))
          (f := fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.2.2, z.1.2))
          (hb'.band.contMDiffAt _ (mk_zero_mem_strip hw' _)).continuousAt
          (by fun_prop))
    exact hc.eventually (isClosed_diagonal.isOpen_compl.mem_nhds hne)
  obtain ⟨ε, hε, hεsep⟩ := Metric.eventually_nhds_iff.1 hsep
  obtain ⟨r, hr, hrw, hrw', hrδ, hrε, hr2⟩ :
      ∃ r, 0 < r ∧ r ≤ w ∧ r ≤ w' ∧ r ≤ δ ∧ r ≤ ε ∧ r ≤ 1 / 4 :=
    ⟨min (min w w') (min (min δ ε) (1 / 4)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hcorner : ∀ x y s t, |s| < r → |t| < r → e (x, s) = e' (y, t) →
      (∃ m : ℤ, |x - m| < η) ∧ ∃ m : ℤ, |y - m| < η := by
    intro x y s t hs ht heq
    have hout : ∀ p ∈ Icc η (1 - η) ×ˢ Icc (0 : ℝ) 1 ∪ Icc (0 : ℝ) 1 ×ˢ Icc η (1 - η),
        e (p.1, s) ≠ e' (p.2, t) :=
      hεsep (y := (s, t)) (by
        rw [Prod.dist_eq]
        simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero]
        exact max_lt (hs.trans_le hrε) (ht.trans_le hrε))
    have hfr : e (Int.fract x, s) = e' (Int.fract y, t) := by
      have hx := hb.band.apply_add_int (Int.fract x) s ⌊x⌋
      have hy := hb'.band.apply_add_int (Int.fract y) t ⌊y⌋
      rw [Int.fract_add_floor] at hx hy
      rw [← hx, ← hy, heq]
    have hnear : ∀ z : ℝ, Int.fract z ∉ Icc η (1 - η) → ∃ m : ℤ, |z - m| < η := fun z hz => by
      have h0 := Int.fract_nonneg z
      have h1 := Int.fract_lt_one z
      have hz' := Int.fract_add_floor z
      rcases not_and_or.1 hz with h | h
      · exact ⟨⌊z⌋, abs_lt.2 ⟨by linarith [not_le.1 h], by linarith [not_le.1 h]⟩⟩
      · exact ⟨⌊z⌋ + 1, abs_lt.2 ⟨by push_cast; linarith [not_le.1 h],
          by push_cast; linarith [not_le.1 h]⟩⟩
    have hI : ∀ z : ℝ, Int.fract z ∈ Icc (0 : ℝ) 1 := fun z =>
      ⟨Int.fract_nonneg z, (Int.fract_lt_one z).le⟩
    exact ⟨hnear x fun h => hout (_, _) (.inl ⟨h, hI y⟩) hfr,
      hnear y fun h => hout (_, _) (.inr ⟨hI x, h⟩) hfr⟩
  -- the two formulas of the map of the cross
  have hA : ∀ q : ℝ × ℝ, |offset q.2| < r →
      crossMap e e' r q = e (q.1 - 1 / 2, offset q.2) := fun q h => by rw [crossMap, if_pos h]
  have hB : ∀ q : ℝ × ℝ, |offset q.1| < r →
      crossMap e e' r q = e' (q.2 - 1 / 2, offset q.1) := fun q h => by
    by_cases h2 : |offset q.2| < r
    · rw [hA q h2, show q.1 - 1 / 2 = offset q.1 + ⌊q.1⌋ by simp only [offset]; ring,
        show q.2 - 1 / 2 = offset q.2 + ⌊q.2⌋ by simp only [offset]; ring,
        hb.band.apply_add_int, hb'.band.apply_add_int,
        hswap _ _ (h2.trans_le hrδ) (h.trans_le hrδ)]
    · rw [crossMap, if_neg h2]
  have hhalf : r ≤ 1 / 2 := by linarith
  -- the map of the cross is a local diffeomorphism
  have hloc : ∀ q ∈ cross r, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (crossMap e e' r) q ∧
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (crossMap e e' r) q) := by
    intro q hq
    have hopen : ∀ {g : ℝ × ℝ → ℝ}, Continuous g → |offset (g q)| < r →
        ∀ᶠ p in 𝓝 q, offset (g p) = g p - ⌊g q⌋ - 1 / 2 ∧ |offset (g p)| < r := fun {g} hg h => by
      have h1 := hg.continuousAt.eventually (offset_eventuallyEq hhalf h)
      have h2 : ∀ᶠ p in 𝓝 q, |g p - ⌊g q⌋ - 1 / 2| < r :=
        (((hg.sub continuous_const).sub continuous_const).abs.continuousAt).eventually_lt
          continuousAt_const h
      filter_upwards [h1, h2] with p hp hp'
      exact ⟨hp, by rwa [hp]⟩
    have hband : ∀ {d : ℝ × ℝ → S} {v : ℝ} (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (c : ℝ × ℝ),
        IsBandOn (EuclideanSpace ℝ (Fin 2)) d v → Bijective L → L q + c ∈ Canon.strip v →
        crossMap e e' r =ᶠ[𝓝 q] (fun p => d (L p + c)) →
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (crossMap e e' r) q ∧
          Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (crossMap e e' r) q) := by
      intro d v L c hd hL hmem hev
      have hA : HasFDerivAt (fun p => L p + c) L q := L.hasFDerivAt.add_const c
      refine ⟨(ContMDiffAt.comp q (f := fun p => L p + c) (hd.contMDiffAt _ hmem)
        (L.contDiff.add contDiff_const).contMDiff.contMDiffAt).congr_of_eventuallyEq hev, ?_⟩
      rw [hev.mfderiv_eq, show (fun p => d (L p + c)) = d ∘ fun p => L p + c from rfl,
        mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) q
          ((hd.contMDiffAt _ hmem).mdifferentiableAt (by simp))
          hA.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hA.fderiv]
      exact (hd.bijective_mfderiv _ hmem).comp hL
    rcases (mem_cross_iff_offset hhalf).1 hq with h | h
    · refine hband ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))
        (-(1 / 2), -(⌊q.1⌋ : ℝ) - 1 / 2) hb'.band
        ⟨fun u v huv => Prod.ext (Prod.mk.inj huv).2 (Prod.mk.inj huv).1,
          fun u => ⟨(u.2, u.1), rfl⟩⟩ ?_ ?_
      · change |q.1 + (-(⌊q.1⌋ : ℝ) - 1 / 2)| < w'
        rw [show q.1 + (-(⌊q.1⌋ : ℝ) - 1 / 2) = offset q.1 by simp only [offset]; ring]
        exact h.trans_le hrw'
      · filter_upwards [hopen continuous_fst h] with p hp
        rw [hB p hp.2, hp.1]
        exact congrArg e' (Prod.ext (by simp; ring) (by simp; ring))
    · refine hband (ContinuousLinearMap.id ℝ (ℝ × ℝ))
        (-(1 / 2), -(⌊q.2⌋ : ℝ) - 1 / 2) hb.band bijective_id ?_ ?_
      · change |q.2 + (-(⌊q.2⌋ : ℝ) - 1 / 2)| < w
        rw [show q.2 + (-(⌊q.2⌋ : ℝ) - 1 / 2) = offset q.2 by simp only [offset]; ring]
        exact h.trans_le hrw
      · filter_upwards [hopen continuous_snd h] with p hp
        rw [hA p hp.2, hp.1]
        exact congrArg e (Prod.ext (by simp; ring) (by simp; ring))
  -- it is invariant under the lattice
  have hinv : ∀ q q', q' ∈ cross r → q - q' ∈ lattice →
      crossMap e e' r q = crossMap e e' r q' := by
    rintro q q' - ⟨⟨m, n⟩, hmn⟩
    have hq : q = q' + ((m : ℝ), (n : ℝ)) := eq_add_of_sub_eq' hmn.symm
    subst hq
    simp only [crossMap, Prod.fst_add, Prod.snd_add, offset_add_intCast]
    split_ifs
    · rw [show q'.1 + (m : ℝ) - 1 / 2 = q'.1 - 1 / 2 + m by ring, hb.band.apply_add_int]
    · rw [show q'.2 + (n : ℝ) - 1 / 2 = q'.2 - 1 / 2 + n by ring, hb'.band.apply_add_int]
  -- it is injective modulo the lattice
  have hmixed : ∀ q q' : ℝ × ℝ, |offset q.2| < r → |offset q'.1| < r →
      e (q.1 - 1 / 2, offset q.2) = e' (q'.2 - 1 / 2, offset q'.1) → q - q' ∈ lattice := by
    intro q q' hs ht heq
    obtain ⟨⟨m, hm⟩, n, hn⟩ := hcorner _ _ _ _ hs ht heq
    set x := q.1 - 1 / 2 - m with hx
    set y := q'.2 - 1 / 2 - n with hy
    rw [show q.1 - 1 / 2 = x + m by rw [hx]; ring, hb.band.apply_add_int,
      show q'.2 - 1 / 2 = y + n by rw [hy]; ring, hb'.band.apply_add_int,
      hswap _ _ (hn.trans hηδ) (ht.trans_le hrδ)] at heq
    obtain ⟨hsy, k, hk⟩ := hb.band.injective_mod _ (hs.trans_le hrw) _
      (hn.trans hηw) heq
    obtain rfl : k = 0 := int_eq_zero_of_abs_lt (by
      have h2 := abs_lt.1 ht
      have h3 := abs_lt.1 hm
      dsimp only at hk
      rw [abs_lt]
      constructor <;> linarith)
    dsimp only at hsy hk
    refine mem_lattice_of_eq (m - ⌊q'.1⌋) (⌊q.2⌋ - n) ?_ ?_
    · have := eq_offset q'.1
      push_cast at hk ⊢
      simp only [Prod.fst_sub]
      rw [hx] at hk
      linarith
    · have := eq_offset q.2
      push_cast
      simp only [Prod.snd_sub]
      rw [hy] at hsy
      linarith
  have hinj : ∀ q q', q ∈ cross r → q' ∈ cross r → crossMap e e' r q = crossMap e e' r q' →
      q - q' ∈ lattice := by
    intro q q' hq hq' heq
    rcases (mem_cross_iff_offset hhalf).1 hq with h | h <;>
      rcases (mem_cross_iff_offset hhalf).1 hq' with h' | h'
    · rw [hB q h, hB q' h'] at heq
      obtain ⟨hs, k, hk⟩ := hb'.band.injective_mod _ (h.trans_le hrw') _ (h'.trans_le hrw') heq
      dsimp only at hs hk
      refine mem_lattice_of_eq (⌊q.1⌋ - ⌊q'.1⌋) (-k) ?_ ?_
      · have := eq_offset q.1
        have := eq_offset q'.1
        push_cast
        simp only [Prod.fst_sub]
        linarith
      · push_cast
        simp only [Prod.snd_sub]
        linarith
    · rw [hB q h, hA q' h'] at heq
      simpa using neg_mem (hmixed q' q h' h heq.symm)
    · rw [hA q h, hB q' h'] at heq
      exact hmixed q q' h h' heq
    · rw [hA q h, hA q' h'] at heq
      obtain ⟨hs, k, hk⟩ := hb.band.injective_mod _ (h.trans_le hrw) _ (h'.trans_le hrw) heq
      dsimp only at hs hk
      refine mem_lattice_of_eq (-k) (⌊q.2⌋ - ⌊q'.2⌋) ?_ ?_
      · push_cast
        simp only [Prod.fst_sub]
        linarith
      · have := eq_offset q.2
        have := eq_offset q'.2
        push_cast
        simp only [Prod.snd_sub]
        linarith
  -- squeeze and descend
  have hsq : ∀ q, q ∉ lattice → squeeze r q ∈ cross r := fun q hq => squeeze_mem_cross hr hq
  obtain ⟨f, hf, hfinj, hfd, hfp⟩ := exists_map_of_planeData
    (G := fun q => crossMap e e' r (squeeze r q))
    (fun q hq => (hloc _ (hsq q hq)).1.comp q (contDiffAt_squeeze hr hhalf hq).contMDiffAt)
    (fun q hq => by
      obtain ⟨D, hD, hdet⟩ := exists_hasFDerivAt_squeeze hr hhalf hq
      rw [show (fun q => crossMap e e' r (squeeze r q)) = crossMap e e' r ∘ squeeze r from rfl,
        mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) q ((hloc _ (hsq q hq)).1.mdifferentiableAt (by simp))
          hD.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hD.fderiv]
      exact (hloc _ (hsq q hq)).2.comp
        (LinearMap.equivOfDetNeZero (D : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) hdet.ne').bijective)
    (fun q q' hq' hqq => hinv _ _ (hsq q' hq') (by
      obtain ⟨⟨m, n⟩, hmn⟩ := hqq
      have hq : q = q' + ((m : ℝ), (n : ℝ)) := eq_add_of_sub_eq' hmn.symm
      rw [hq, squeeze_add, add_sub_cancel_left]
      exact ⟨(m, n), rfl⟩))
    (fun q q' hq hq' h => sub_mem_lattice_of_squeeze_sub_mem hr hq hq'
      (hinj _ _ (hsq q hq) (hsq q' hq') h))
  -- the two standard curves
  have hline : ∀ (u : ℤ × ℤ) (C : SimpleClosedCurve (𝓡 2) S),
      (∀ s, slopeLoop u s ∈ cross (r / 5)) →
      (∀ s, crossMap e e' r (slopeLoop u s) = C (s - 1 / 2)) →
      f '' pSet ![slopeLoop u] = C.range := by
    intro u C hu hC
    have hfix : ∀ s, f (proj (slopeLoop u s)) = C (s - 1 / 2) := fun s => by
      rw [hfp _ (not_mem_lattice_of_mem_cross (w := r / 5) (by linarith) (hu s)),
        squeeze_eq_self hr hhalf (hu s), hC]
    ext y
    simp only [pSet, mem_image, mem_iUnion, mem_range, Matrix.cons_val_fin_one, exists_const,
      SimpleClosedCurve.range]
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨_, (hfix s).symm⟩
    · rintro ⟨s, rfl⟩
      exact ⟨_, ⟨s + 1 / 2, rfl⟩, by rw [hfix, add_sub_cancel_right]⟩
  refine ⟨f, hf, hfinj, hfd, hline (1, 0) b (fun s => ?_) (fun s => ?_),
    hline (0, 1) a (fun s => ?_) (fun s => ?_)⟩
  · refine (mem_cross_iff_offset (by linarith)).2 (.inr ?_)
    simp [slopeLoop, offset]
    linarith
  · have h0 : offset (slopeLoop (1, 0) s).2 = 0 := by simp [slopeLoop, offset]; norm_num
    rw [hA _ (by rw [h0, abs_zero]; exact hr), h0, hcore]
    congr 1
    simp [slopeLoop]
  · refine (mem_cross_iff_offset (by linarith)).2 (.inl ?_)
    simp [slopeLoop, offset]
    norm_num
    linarith
  · have h0 : offset (slopeLoop (0, 1) s).1 = 0 := by simp [slopeLoop, offset]; norm_num
    rw [hB _ (by rw [h0, abs_zero]; exact hr), h0, hcore']
    congr 1
    simp [slopeLoop]

end Skein.Punctured
