/-
A collar of the boundary of the region below a regular equation of the boundary.
-/
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.DefectTQFT.Manifold.BoundaryRate
import Canon.Lemmas.DefectTQFT.Manifold.HalfLineRate
import Canon.Lemmas.Manifold.EmbeddedCollar
import Canon.Lemmas.Manifold.ImmersionInjOn
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.SubmersiveLevelSet
import Canon.Lemmas.Manifold.SubmersiveLevelSet.Basic
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# A collar of the boundary of `t² ≤ h`

For a regular equation `h` of the boundary of the compact surface `X` and a closed surface
immersed injectively onto `t² = h` in `X × ℝ`, an inward push of `X` together with a shrinking
of `t` gives a collar of the level in the region `t² ≤ h`.

## Main results

* `Manifold.exists_regionCollar`: the collar.
* `Manifold.exists_regionCollarGerm_of_push`, `Manifold.exists_regionCollar_of_germ`: the germ of
  a given inward push, and the collar which agrees with a given germ near the bottom.
* `Manifold.image_mem_nhdsWithin_region`: it covers a neighbourhood of the level in the region.
-/

open Set Function Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- The function `h - t²`, whose region `0 ≤ h - t²` is bordered by `t² = h`. -/
def regionFun {X : Type*} (h : X → ℝ) (q : X × ℝ) : ℝ :=
  h q.1 - q.2 ^ 2

/-- A map into the half-space is smooth as soon as it is as a map into the Euclidean space. -/
theorem contMDiff_halfSpace_of_val {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {n : ℕ} [NeZero n] {f : M → EuclideanHalfSpace n}
    (hf : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ fun z => (f z).1) :
    ContMDiff I (𝓡∂ n) ∞ f := fun z => by
  rw [contMDiffAt_iff_target]
  refine ⟨(hf.continuous.subtype_mk fun w => (f w).2).continuousAt, ?_⟩
  refine (hf z).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  simp only [mfld_simps, chartAt_self_eq]
  rfl

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X]
  {S : Type*} [TopologicalSpace S] [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {h : X → ℝ} {i : S → X × ℝ}

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ 2) ∞ X] in
/-- The function `h - t²` is smooth. -/
theorem contMDiff_regionFun (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (regionFun h) :=
  (hs.comp contMDiff_fst).sub (contMDiff_snd.pow 2)

omit [T2Space X] [CompactSpace S] [IsManifold (𝓡 2) ∞ S] in
/-- Germs of collar from an inward push `Ψ` of the base: the points are pushed at any small
enough speed, the fibres shrunk. -/
theorem exists_regionCollarGerm_of_push (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h)
    (hnn : ∀ x, 0 ≤ h x) (hzero : ∀ x, h x = 0 ↔ x ∈ (𝓡∂ 2).boundary X)
    (hi : ContMDiff (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ i) (hlevel : ∀ y, (i y).2 ^ 2 = h (i y).1)
    {Ψ : EuclideanHalfSpace 1 × X → X} (hΨ : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ Ψ)
    (hΨ0 : ∀ x, Ψ (halfLineMk 0, x) = x)
    (hRb : ∀ x ∈ (𝓡∂ 2).boundary X,
      0 < halfLineRate (I := 𝓡∂ 2) (h ∘ Ψ) (halfLineMk 0, x)) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ c : EuclideanHalfSpace 1 × S → X × ℝ,
      (∀ p, c p = (Ψ (halfLineMap (fun t => ε * t) p.1, (i p.2).1),
        (1 - halfLineCoord p.1) * (i p.2).2)) →
      ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ c ∧
      (∀ y, c (halfLineMk 0, y) = i y) ∧
      ∀ y, 0 < halfLineRate (I := 𝓡 2) (regionFun h ∘ c) (halfLineMk 0, y) := by
  set φ : EuclideanHalfSpace 1 × X → ℝ := h ∘ Ψ with hφdef
  have hφ : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ) ∞ φ := hs.comp hΨ
  set R : X → ℝ := fun x => halfLineRate (I := 𝓡∂ 2) φ (halfLineMk 0, x) with hR
  have hRc : Continuous R :=
    (continuous_halfLineRate hφ).comp (continuous_const.prodMk continuous_id)
  -- away from `0 < R` the function `h` is bounded below
  obtain ⟨ε₀, hε₀, hεR⟩ : ∃ ε > (0 : ℝ), ∀ x, 0 < ε * R x + 2 * h x := by
    obtain ⟨C, hC⟩ := (isCompact_univ.image hRc).bddBelow
    set O : Set X := {x | 0 < R x} with hO
    rcases (Oᶜ).eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun x => ?_⟩
      have : 0 < R x := by
        by_contra hx
        exact (he ▸ (hx : x ∈ Oᶜ) : x ∈ (∅ : Set X))
      linarith [hnn x]
    · have hcl : IsCompact (Oᶜ) := (isOpen_lt continuous_const hRc).isClosed_compl.isCompact
      obtain ⟨x₀, hx₀, hmin⟩ := hcl.exists_isMinOn hne hs.continuous.continuousOn
      have hm : 0 < h x₀ := (hnn x₀).lt_of_ne fun h0 => hx₀ (hRb x₀ ((hzero x₀).1 h0.symm))
      refine ⟨h x₀ / (|C| + 1), by positivity, fun x => ?_⟩
      by_cases hx : 0 < R x
      · have : 0 < h x₀ / (|C| + 1) * R x := by positivity
        linarith [hnn x]
      · have h1 : h x₀ ≤ h x := hmin hx
        have h2 : -(|C| + 1) ≤ R x := by
          linarith [hC (mem_image_of_mem R (mem_univ x)), neg_abs_le C]
        have h3 : -h x₀ ≤ h x₀ / (|C| + 1) * R x := by
          calc -h x₀ = h x₀ / (|C| + 1) * -(|C| + 1) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
        linarith
  refine ⟨ε₀, hε₀, fun ε hεmem c hc => ?_⟩
  replace hεR : ∀ x, 0 < ε * R x + 2 * h x := fun x => by
    have h0 := hεR x
    rcases le_or_gt (R x) 0 with hR0 | hR0
    · linarith [mul_le_mul_of_nonpos_right hεmem.2 hR0]
    · have := mul_pos hεmem.1 hR0
      linarith [hnn x]
  have hε : 0 < ε := hεmem.1
  obtain rfl : c = fun p => (Ψ (halfLineMap (fun t => ε * t) p.1, (i p.2).1),
      (1 - halfLineCoord p.1) * (i p.2).2) := funext hc
  have hsc : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (halfLineMap fun t => ε * t) :=
    contMDiff_halfLineMap (contDiff_const.mul contDiff_id) fun t ht => mul_nonneg hε.le ht
  set c : EuclideanHalfSpace 1 × S → X × ℝ := fun p =>
    (Ψ (halfLineMap (fun t => ε * t) p.1, (i p.2).1), (1 - halfLineCoord p.1) * (i p.2).2)
  have hi1 : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 2) ∞
      (fun p : EuclideanHalfSpace 1 × S => (i p.2).1) :=
    contMDiff_fst.comp (hi.comp contMDiff_snd)
  have hcs : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ c :=
    (hΨ.comp ((hsc.comp contMDiff_fst).prodMk hi1)).prodMk
      (ContMDiff.mul (contMDiff_const.sub (contMDiff_halfLineCoord.comp contMDiff_fst))
        (contMDiff_snd.comp (hi.comp contMDiff_snd)))
  have hc0 : ∀ y, c (halfLineMk 0, y) = i y := fun y => by
    refine Prod.ext ?_ ?_
    · show Ψ (halfLineMap (fun t => ε * t) (halfLineMk 0), (i y).1) = (i y).1
      rw [halfLineMap_mk _ le_rfl, mul_zero, hΨ0]
    · show (1 - halfLineCoord (halfLineMk 0)) * (i y).2 = (i y).2
      rw [halfLineCoord_mk_of_nonneg le_rfl, sub_zero, one_mul]
  refine ⟨hcs, hc0, fun y => ?_⟩
  set x : X := (i y).1
  set t : ℝ := (i y).2
  have hval : EqOn (fun s => (regionFun h ∘ c) (halfLineMk s, y))
      (fun s => φ (halfLineMk (ε * s), x) - ((1 - s) * t) ^ 2) (Ici 0) := fun s hs => by
    show h (Ψ (halfLineMap (fun t => ε * t) (halfLineMk s), x)) -
      ((1 - halfLineCoord (halfLineMk s)) * t) ^ 2 = _
    rw [halfLineMap_mk _ hs, halfLineCoord_mk_of_nonneg hs]
    rfl
  have h1 : HasDerivWithinAt (fun s : ℝ => φ (halfLineMk (ε * s), x)) (R x * ε) (Ici 0) 0 := by
    have h0 : HasDerivWithinAt (fun s => φ (halfLineMk s, x)) (R x) (Ici 0) (ε * 0) := by
      rw [mul_zero]
      exact hasDerivWithinAt_halfLine hφ le_rfl x
    exact h0.comp 0 (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ε).hasDerivWithinAt)
      fun s hs => mul_nonneg hε.le hs
  have h2 : HasDerivWithinAt (fun s : ℝ => ((1 - s) * t) ^ 2) (-(2 * t ^ 2)) (Ici 0) 0 := by
    have h0 := (((hasDerivAt_id (0 : ℝ)).const_sub 1).mul_const t).pow 2
    refine h0.hasDerivWithinAt.congr_deriv ?_
    simp
    ring
  have h3 := (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _
    ((h1.sub h2).congr hval (hval self_mem_Ici))
    (hasDerivWithinAt_halfLine ((contMDiff_regionFun hs).comp hcs) le_rfl y)
  rw [← h3]
  have := hεR x
  have ht : t ^ 2 = h x := hlevel y
  linarith [mul_comm ε (R x)]

omit [CompactSpace S] [IsManifold (𝓡 2) ∞ S] in
/-- A germ of collar: an inward push of the base, the fibres shrunk. -/
theorem exists_regionCollarGerm (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h) (hnn : ∀ x, 0 ≤ h x)
    (hzero : ∀ x, h x = 0 ↔ x ∈ (𝓡∂ 2).boundary X)
    (hreg : ∀ x ∈ (𝓡∂ 2).boundary X, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hi : ContMDiff (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ i) (hlevel : ∀ y, (i y).2 ^ 2 = h (i y).1) :
    ∃ c : EuclideanHalfSpace 1 × S → X × ℝ,
      ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ c ∧
      (∀ y, c (halfLineMk 0, y) = i y) ∧
      ∀ y, 0 < halfLineRate (I := 𝓡 2) (regionFun h ∘ c) (halfLineMk 0, y) := by
  obtain ⟨Ψ, hΨ, hΨ0, hΨv⟩ := exists_inwardPush (n := 2) (F := X)
  obtain ⟨ε, hε, hgerm⟩ :=
    exists_regionCollarGerm_of_push hs hnn hzero hi hlevel hΨ hΨ0 fun x hx => by
      have := HalfSpace.mfderiv_pos_of_coord_pos hs hnn (fun y hy => (hzero y).2 hy) hx (hreg x hx)
        _ (hΨv x hx)
      show (0 : ℝ) < mfderiv ((𝓡∂ 1).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ) (h ∘ Ψ) (halfLineMk 0, x) _
      rw [mfderiv_comp _ (hs.mdifferentiableAt (by simp)) (hΨ.mdifferentiableAt (by simp)),
        hΨ0 x]
      exact this
  exact ⟨_, hgerm ε (right_mem_Ioc.2 hε) _ fun _ => rfl⟩

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ 2) ∞ X] [CompactSpace S]
  [IsManifold (𝓡 2) ∞ S] in
/-- Along the bottom the differential of a germ of collar is bijective. -/
theorem bijective_mfderiv_regionCollar (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h)
    (hd : ∀ y, Injective (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) i y))
    (hlevel : ∀ y, (i y).2 ^ 2 = h (i y).1)
    {c : EuclideanHalfSpace 1 × S → X × ℝ}
    (hc : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ c)
    (hc0 : ∀ y, c (halfLineMk 0, y) = i y)
    (hrate : ∀ y, 0 < halfLineRate (I := 𝓡 2) (regionFun h ∘ c) (halfLineMk 0, y)) (y : S) :
    Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c (halfLineMk 0, y)) := by
  set g : EuclideanHalfSpace 1 × S → ℝ := regionFun h ∘ c
  have hg : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ g := (contMDiff_regionFun hs).comp hc
  let L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c (halfLineMk 0, y)
  let Lg : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    mfderiv ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) g (halfLineMk 0, y)
  let LF : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ :=
    mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (regionFun h) (c (halfLineMk 0, y))
  have hchain : ∀ v, Lg v = LF (L v) := fun v =>
    congrArg (fun T => T v) (mfderiv_comp (halfLineMk 0, y)
      ((contMDiff_regionFun hs).mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp)))
  -- along the level the function vanishes, and `c` is the immersion
  have hLw : ∀ w, L (0, w) = mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) i y w := fun w => by
    have h1 := mfderiv_prod_eq_add_apply (p := (halfLineMk 0, y))
      (v := ((0, w) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)))
      (hc.mdifferentiableAt (by simp))
    refine h1.trans ?_
    rw [show (fun z : S => c (halfLineMk 0, z)) = i from funext hc0]
    exact (congrArg (· + _) (map_zero _)).trans (zero_add _)
  have hgw : ∀ w, Lg (0, w) = 0 := fun w => by
    have h1 := mfderiv_prod_eq_add_apply (p := (halfLineMk 0, y))
      (v := ((0, w) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)))
      (hg.mdifferentiableAt (by simp))
    refine h1.trans ?_
    rw [show (fun z : S => g (halfLineMk 0, z)) = fun _ => (0 : ℝ) from funext fun z => by
      show regionFun h (c (halfLineMk 0, z)) = 0
      rw [hc0, regionFun, hlevel, sub_self]]
    rw [mfderiv_const]
    exact (congrArg (· + _) (map_zero _)).trans (zero_add _)
  have hinj : Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun ⟨a, w⟩ hv => ?_
    have hsplit : ((a, w) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) =
        a 0 • ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)), 0) + (0, w) := by
      refine Prod.ext ?_ (by simp)
      ext j
      rw [Subsingleton.elim j 0]
      simp
    have ha : a 0 = 0 := by
      have h1 : Lg (a, w) = 0 := by rw [hchain, hv, map_zero]
      rw [hsplit, map_add, map_smul, hgw, add_zero, smul_eq_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_right (hrate y).ne'
    rw [ha, zero_smul, zero_add] at hsplit
    rw [hsplit, hLw] at hv
    rw [hsplit, (hd y) (hv.trans (map_zero _).symm)]
    rfl
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) (by simp)).1 hinj⟩

omit [CompactSpace X] in
/-- A germ of collar, squeezed, is a collar which agrees with it near the bottom. -/
theorem exists_regionCollar_of_germ (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h) (hinj : Injective i)
    (hd : ∀ y, Injective (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) i y))
    (hlevel : ∀ y, (i y).2 ^ 2 = h (i y).1) {c : EuclideanHalfSpace 1 × S → X × ℝ}
    (hc : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ c)
    (hc0 : ∀ y, c (halfLineMk 0, y) = i y)
    (hrate : ∀ y, 0 < halfLineRate (I := 𝓡 2) (regionFun h ∘ c) (halfLineMk 0, y)) :
    ∃ (c' : EuclideanHalfSpace 1 × S → X × ℝ) (δ : ℝ), 0 < δ ∧
      ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ c' ∧ Injective c' ∧
      (∀ p, Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c' p)) ∧
      (∀ y, c' (halfLineMk 0, y) = i y) ∧
      (∀ p, 0 < halfLineCoord p.1 → 0 < regionFun h (c' p)) ∧
      (∀ y, 0 < halfLineRate (I := 𝓡 2) (regionFun h ∘ c') (halfLineMk 0, y)) ∧
      ∀ p, halfLineCoord p.1 ≤ δ → c' p = c p := by
  obtain ⟨η, hη, hmono⟩ := exists_strictMonoOn_halfLine ((contMDiff_regionFun hs).comp hc) hrate
  have hbij := bijective_mfderiv_regionCollar hs hd hlevel hc hc0 hrate
  set B : Set (EuclideanHalfSpace 1 × S) := {halfLineMk 0} ×ˢ univ with hB
  have hBeq : ∀ p ∈ B, p = (halfLineMk 0, p.2) := fun p hp => Prod.ext hp.1 rfl
  have hinjB : InjOn c B := fun p hp q hq hpq => by
    rw [hBeq p hp, hBeq q hq, hc0, hc0] at hpq
    rw [hBeq p hp, hBeq q hq, hinj hpq]
  obtain ⟨T, hT, hinjT⟩ := hinjB.exists_mem_nhdsSet (isCompact_singleton.prod isCompact_univ)
    (fun _ _ => hc.continuous.continuousAt) fun p hp => exists_mem_nhds_injOn_of_injective_mfderiv
      ((hc p).of_le (by simp)) (by rw [hBeq p hp]; exact (hbij p.2).1)
  have hBmem : B ⊆ {p | Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c p)} := by
    intro p hp
    rw [hBeq p hp]
    exact hbij p.2
  have hOo : IsOpen {p | Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 2))
      ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c p)} :=
    isOpen_iff_mem_nhds.2 fun p hp => eventually_bijective_mfderiv ((hc p).of_le (by simp)) hp
  obtain ⟨u, v, hu, -, hBu, hBv, huv⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (hOo.inter isOpen_interior)
    (subset_inter hBmem (subset_interior_iff_mem_nhdsSet.2 hT))
  obtain ⟨δ, hδ, hδu⟩ := exists_halfLineCoord_lt_subset hu (hBu rfl)
  obtain ⟨κ, hκ, hκd, hκid, hκlt⟩ := exists_contDiff_squeeze (lt_min hδ hη)
  have hκ0 : κ 0 = 0 := hκid 0 (by positivity)
  have hκmono : StrictMono κ := strictMono_of_deriv_pos hκd
  have hκnn : ∀ t, 0 ≤ t → 0 ≤ κ t := fun t ht => hκ0 ▸ hκmono.monotone ht
  set sq : EuclideanHalfSpace 1 × S → EuclideanHalfSpace 1 × S :=
    Prod.map (halfLineMap κ) id with hsq
  have hcoord : ∀ t : EuclideanHalfSpace 1,
      halfLineCoord (halfLineMap κ t) = κ (halfLineCoord t) :=
    fun t => halfLineCoord_map (hκnn _ (halfLineCoord_nonneg t))
  have hmem : ∀ p, sq p ∈ {p | Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 2))
      ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c p)} ∩ interior T := fun p =>
    huv ⟨hδu _ (by
      show halfLineCoord (halfLineMap κ p.1) < δ
      rw [hcoord]
      exact (hκlt _).trans_le (min_le_left _ _)), hBv (mem_univ _)⟩
  have hloc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ sq :=
    (isLocalDiffeomorph_halfLineMap_of_deriv_pos hκ hκd hκ0).prodMap
      (Diffeomorph.refl (𝓡 2) S ∞).isLocalDiffeomorph
  have hsq0 : ∀ y, sq (halfLineMk 0, y) = (halfLineMk 0, y) := fun y => by
    show (halfLineMap κ (halfLineMk 0), y) = _
    rw [halfLineMap_mk _ le_rfl, hκ0]
  have hF0 : ∀ y, regionFun h (c (halfLineMk 0, y)) = 0 := fun y => by
    rw [hc0, regionFun, hlevel, sub_self]
  have hgs : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (c ∘ sq) :=
    hc.comp hloc.contMDiff
  refine ⟨c ∘ sq, min δ η / 4, by positivity, hgs, fun p q hpq =>
    injective_prodMap_halfLineMap hκmono hκ0
      (hinjT (interior_subset (hmem p).2) (interior_subset (hmem q).2) hpq),
    fun p => ?_, fun y => by rw [Function.comp_apply, hsq0, hc0], fun p hp => ?_, fun y => ?_,
    fun p hp => congrArg c (Prod.ext (halfLine_ext ((hcoord p.1).trans (hκid _ hp))) rfl)⟩
  · rw [mfderiv_comp p (hc.mdifferentiableAt (by simp)) (hloc.mdifferentiable (by simp) p),
      ContinuousLinearMap.coe_comp]
    exact (hmem p).1.comp ((hloc p).mfderivToContinuousLinearEquiv (by simp)).bijective
  · have hk : κ (halfLineCoord p.1) ∈ Icc 0 η :=
      ⟨hκnn _ hp.le, ((hκlt _).trans_le (min_le_right _ _)).le⟩
    have := hmono p.2 ⟨le_rfl, hη.le⟩ hk (hκ0 ▸ hκmono hp)
    simp only [Function.comp_apply, hF0] at this
    exact this
  · have h1 : EqOn (fun s => (regionFun h ∘ (c ∘ sq)) (halfLineMk s, y))
        (fun s => (regionFun h ∘ c) (halfLineMk (κ s), y)) (Ici 0) := fun s hs => by
      show regionFun h (c (halfLineMap κ (halfLineMk s), y)) = _
      rw [halfLineMap_mk _ hs]
      rfl
    have h0 : HasDerivWithinAt (fun s => (regionFun h ∘ c) (halfLineMk s, y))
        (halfLineRate (I := 𝓡 2) (regionFun h ∘ c) (halfLineMk 0, y)) (Ici 0) (κ 0) := by
      rw [hκ0]
      exact hasDerivWithinAt_halfLine ((contMDiff_regionFun hs).comp hc) le_rfl y
    have h2 := h0.comp 0 ((hκ.differentiable (by simp) 0).hasDerivAt.hasDerivWithinAt)
      fun s hs => hκnn s hs
    rw [← (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _
      (h2.congr h1 (h1 self_mem_Ici))
      (hasDerivWithinAt_halfLine ((contMDiff_regionFun hs).comp hgs) le_rfl y)]
    exact mul_pos (hrate y) (hκd 0)

/-- **The collar of the level in the region.** -/
theorem exists_regionCollar (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h) (hnn : ∀ x, 0 ≤ h x)
    (hzero : ∀ x, h x = 0 ↔ x ∈ (𝓡∂ 2).boundary X)
    (hreg : ∀ x ∈ (𝓡∂ 2).boundary X, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hi : ContMDiff (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ i) (hinj : Injective i)
    (hd : ∀ y, Injective (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) i y))
    (hlevel : ∀ y, (i y).2 ^ 2 = h (i y).1) :
    ∃ c : EuclideanHalfSpace 1 × S → X × ℝ,
      ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ c ∧ Injective c ∧
      (∀ p, Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c p)) ∧
      (∀ y, c (halfLineMk 0, y) = i y) ∧
      (∀ p, 0 < halfLineCoord p.1 → 0 < regionFun h (c p)) ∧
      ∀ y, 0 < halfLineRate (I := 𝓡 2) (regionFun h ∘ c) (halfLineMk 0, y) := by
  obtain ⟨c, hc, hc0, hrate⟩ := exists_regionCollarGerm hs hnn hzero hreg hi hlevel
  obtain ⟨c', -, -, h1, h2, h3, h4, h5, h6, -⟩ :=
    exists_regionCollar_of_germ hs hinj hd hlevel hc hc0 hrate
  exact ⟨c', h1, h2, h3, h4, h5, h6⟩

omit [CompactSpace X] [CompactSpace S] in
/-- A collar of the level covers a neighbourhood of it in the region: in the coordinates
`h - t²` and two further ones it is a local diffeomorphism of half-spaces. -/
theorem image_mem_nhdsWithin_region (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h)
    {c : EuclideanHalfSpace 1 × S → X × ℝ}
    (hc : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ c)
    (hbottom : ∀ y, regionFun h (c (halfLineMk 0, y)) = 0)
    (hpos : ∀ p, 0 ≤ regionFun h (c p))
    (hrate : ∀ y, 0 < halfLineRate (I := 𝓡 2) (regionFun h ∘ c) (halfLineMk 0, y)) (y : S)
    (hbij : Bijective
      (mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c (halfLineMk 0, y)))
    {V : Set (EuclideanHalfSpace 1 × S)} (hV : V ∈ 𝓝 (halfLineMk 0, y)) :
    c '' V ∈ 𝓝[{q | 0 ≤ regionFun h q}] c (halfLineMk 0, y) := by
  set J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ) with hJ
  set q₀ : X × ℝ := c (halfLineMk 0, y) with hq₀
  have hF := contMDiff_regionFun hs
  -- coordinates whose first one is `h - t²`
  let LF : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ := mfderiv J 𝓘(ℝ, ℝ) (regionFun h) q₀
  have hLF : Surjective LF := by
    refine LinearMap.surjective (f := LF.toLinearMap) fun h0 => (hrate y).ne' ?_
    show (mfderiv ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) (regionFun h ∘ c) (halfLineMk 0, y) _ : ℝ) = 0
    rw [mfderiv_comp _ (hF.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))]
    exact LinearMap.congr_fun h0 _
  obtain ⟨π, T, hT⟩ := exists_continuousLinearEquiv_prod_of_surjective (n := 2) (by simp) hLF
  let Q : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    ((ContinuousLinearEquiv.prodComm ℝ _ ℝ).trans
      ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (EuclideanSpace.equiv (Fin 2) ℝ))).trans
      ((Fin.consEquivL ℝ fun _ : Fin (2 + 1) => ℝ).trans
        (EuclideanSpace.equiv (Fin (2 + 1)) ℝ).symm)
  have hQ : ∀ p, Q p 0 = p.2 := fun p => rfl
  obtain ⟨b⟩ : Nonempty (SmoothBumpFunction J q₀) := inferInstance
  set ρ : X × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun q => b q • extChartAt J q₀ q with hρ
  have hρs : ContMDiff J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ ρ :=
    b.contMDiff_smul contMDiffOn_extChartAt
  set G : X × ℝ → EuclideanSpace ℝ (Fin (2 + 1)) := fun q => Q (π (ρ q), regionFun h q) with hG
  have hGs : ContMDiff J 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) ∞ G :=
    Q.contDiff.contMDiff.comp ((π.contDiff.contMDiff.comp hρs).prodMk_space hF)
  have hGd : ∀ v, (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) G q₀ v) = Q (T v) := by
    intro v
    have h1 : HasMFDerivAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ρ q₀
        (ContinuousLinearMap.id ℝ _) := by
      have h2 : ρ =ᶠ[𝓝 q₀] extChartAt J q₀ :=
        b.eventuallyEq_one.mono fun q hq => by simp [hρ, hq]
      have h3 := (hasMFDerivAt_extChartAt (I := J) (mem_chart_source _ q₀)).congr_of_eventuallyEq h2
      rwa [mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source _ q₀),
        show tangentCoordChange J q₀ q₀ q₀ = ContinuousLinearMap.id ℝ _ from
          ContinuousLinearMap.ext fun w => tangentCoordChange_self (mem_extChartAt_source q₀)]
        at h3
    have hπ := π.hasFDerivAt.hasMFDerivAt.comp q₀ h1
    have hF' := (hF.mdifferentiableAt (x := q₀) (by simp)).hasMFDerivAt
    have hpair : HasMFDerivAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)
        (fun q => (π (ρ q), regionFun h q)) q₀ (π.prod LF) :=
      ⟨hπ.1.prodMk hF'.1, hπ.2.prodMk hF'.2⟩
    have h4 := Q.hasFDerivAt.hasMFDerivAt.comp q₀ hpair
    rw [show mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) G q₀ = _ from h4.mfderiv]
    show Q (π v, LF v) = Q (T v)
    rw [← ContinuousLinearEquiv.coe_coe, ← ContinuousLinearEquiv.coe_coe, hT]
    rfl
  have hGb : Bijective (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) G q₀) := by
    rw [show ⇑(mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) G q₀) = ⇑Q ∘ ⇑T from funext hGd]
    exact Q.bijective.comp T.bijective
  obtain ⟨U, hU, hGinj⟩ := exists_mem_nhds_injOn_of_injective_mfderiv
    ((hGs q₀).of_le (by simp)) hGb.1
  have hG0 : ∀ q, G q 0 = regionFun h q := fun q => hQ _
  let f : EuclideanHalfSpace 1 × S → EuclideanHalfSpace (2 + 1) := fun p =>
    ⟨G (c p), by rw [hG0]; exact hpos p⟩
  have hfs : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ f :=
    contMDiff_halfSpace_of_val (hGs.comp hc)
  have hfd : Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) f (halfLineMk 0, y)) := by
    have hval : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) ∞
        (fun z : EuclideanHalfSpace (2 + 1) => z.1) := (𝓡∂ (2 + 1)).contMDiff
    have h1 : mfderiv ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1)))
        ((fun z : EuclideanHalfSpace (2 + 1) => z.1) ∘ f) (halfLineMk 0, y) =
        (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) G q₀).comp
          (mfderiv ((𝓡∂ 1).prod (𝓡 2)) J c (halfLineMk 0, y)) :=
      mfderiv_comp (halfLineMk 0, y) (hGs.mdifferentiableAt (by simp))
        (hc.mdifferentiableAt (by simp))
    rw [mfderiv_comp (halfLineMk 0, y) (hval.mdifferentiableAt (by simp))
      (hfs.mdifferentiableAt (by simp))] at h1
    have h2 : mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1)))
        (fun z : EuclideanHalfSpace (2 + 1) => z.1) (f (halfLineMk 0, y)) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (2 + 1))) :=
      (𝓡∂ (2 + 1)).hasMFDerivAt.mfderiv
    rw [h2] at h1
    rw [show ⇑(mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) f (halfLineMk 0, y)) =
      ⇑((mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) G q₀).comp
        (mfderiv ((𝓡∂ 1).prod (𝓡 2)) J c (halfLineMk 0, y))) from
      funext fun v => congrArg (fun L => L v) h1]
    exact hGb.comp hbij
  have hloc := isLocalDiffeomorphAt_halfLine_prod_of_bijective_mfderiv_of_boundary hfs y hfd
    (Eventually.of_forall fun y' => (mem_boundary_euclideanHalfSpace_iff _).2 (by
      show G (c (halfLineMk 0, y')) 0 = 0
      rw [hG0, hbottom]))
  set V' := V ∩ c ⁻¹' U with hV'
  have hV'n : V' ∈ 𝓝 (halfLineMk 0, y) :=
    inter_mem hV (hc.continuous.continuousAt.preimage_mem_nhds hU)
  have himg : f '' V' ∈ 𝓝 (f (halfLineMk 0, y)) := by
    obtain ⟨Φ, hΦ, heq⟩ := hloc
    have h1 : f '' (V' ∩ Φ.source) ∈ 𝓝 (f (halfLineMk 0, y)) := by
      rw [(heq.mono inter_subset_right).image_eq, heq hΦ]
      exact Φ.toOpenPartialHomeomorph.image_mem_nhds hΦ
        (inter_mem hV'n (Φ.open_source.mem_nhds hΦ))
    exact mem_of_superset h1 (image_mono inter_subset_left)
  obtain ⟨W, hW, hWsub⟩ := (mem_nhds_induced Subtype.val (f (halfLineMk 0, y)) _).1 himg
  refine mem_of_superset (inter_mem_nhdsWithin _ (inter_mem hU
    ((hGs.continuous.continuousAt (x := q₀)).preimage_mem_nhds hW))) ?_
  rintro q ⟨hqF, hqU, hqW⟩
  obtain ⟨p, hp, hpq⟩ := hWsub (a := ⟨G q, by rw [hG0]; exact hqF⟩) hqW
  exact ⟨p, hp.1, hGinj hp.2 hqU (congrArg Subtype.val hpq)⟩

end Manifold

end
