/-
Two bands over crossing semicircles in the twice punctured half-plane.
-/
import Canon.Lemmas.Export.Skein.HalfPlaneTriangle
import Canon.Lemmas.Manifold3.Pattern.LevelLines

/-!
# Crossed bands in the twice punctured half-plane

The band `crossBand j`, for `j = 0` or `1`, lies flat at height `j` over the semicircle of radius
one centred at the point `(0, -j)` of the edge line. The two semicircles have interleaved ends
`-1`, `1` and `-2`, `0`, each runs between two different sides of the ideal triangle, and they
cross at the point `(√3/2, -1/2)`.

## Main definitions and results

* `Export.HalfPlaneTriangle.crossLink`: the link of the two bands, with the four ends marked.
* `Export.HalfPlaneTriangle.exists_crossing`: in every parametrisation of this link two middle
  curves meet over a point which is not marked.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Export.HalfPlaneTriangle

open Skein Skein.HalfPlaneBand

/-- The coordinates of the band round `(0, -j)` lie on the surface. -/
theorem crossPt_mem (j : Fin 2) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    pt (arcX 1 p) (arcY 1 p - (j : ℕ)) ∈ surface := by
  rw [mem_surface_iff, pt_val_zero, pt_val_one, max_eq_left (arcX_nonneg_of_mem one_pos hp)]
  rintro ⟨hx, hy⟩
  have h1 := rho_ge (bandRect_snd hp).1
  have h2 := rho_le (bandRect_snd hp).2
  rcases (abs_eq zero_le_one).1 hy with hy | hy <;>
    rcases (arcX_eq_zero_iff one_ne_zero (bandRect_fst hp) (bandRect_snd hp).1).1 hx with h | h <;>
    fin_cases j <;> simp [arcY, h] at hy <;> linarith

open Classical in
/-- The point under a parameter of the band round `(0, -j)`. -/
def crossPoint (j : Fin 2) (p : ℝ × ℝ) : surface :=
  if h : p ∈ bandRect then ⟨pt (arcX 1 p) (arcY 1 p - (j : ℕ)), crossPt_mem j h⟩
  else ⟨pt 0 0, centre_mem⟩

/-- The coordinates of the point under a parameter. -/
theorem crossPoint_coe (j : Fin 2) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    (crossPoint j p).1 = pt (arcX 1 p) (arcY 1 p - (j : ℕ)) := by
  rw [crossPoint, dif_pos hp]

/-- The band round `(0, -j)`, at height `j`. -/
def crossBand (j : Fin 2) (p : ℝ × ℝ) : surface × ℝ := (crossPoint j p, (j : ℕ))

/-- The middles of the four ends. -/
def crossMarks : Set surface :=
  {u | ∃ j, u = crossPoint j (0, 1 / 2) ∨ u = crossPoint j (1, 1 / 2)}

/-- The bands are smooth. -/
theorem contMDiffOn_crossPoint (j : Fin 2) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (crossPoint j) bandRect := by
  intro p hp
  rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
  exact ((contMDiffOn_pt (T := bandRect) (fun q _ => (contDiff_arcX _).contDiffWithinAt)
    (fun q _ => ((contDiff_arcY _).sub contDiff_const).contDiffWithinAt)
    fun q hq => arcX_nonneg_of_mem one_pos hq) p hp).congr (fun q hq => crossPoint_coe j hq)
      (crossPoint_coe j hp)

/-- The projections of the bands are immersions. -/
theorem injective_mfderivWithin_crossPoint (j : Fin 2) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (crossPoint j) bandRect p) := by
  have hc : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Subtype.val ∘ crossPoint j) bandRect p =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : surface → EuclideanHalfSpace 2)
        (crossPoint j p)).comp
          (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (crossPoint j) bandRect p) :=
    mfderiv_comp_mfderivWithin p ((contMDiff_subtype_val (n := 1) _).mdifferentiableAt one_ne_zero)
      ((contMDiffOn_crossPoint j p hp).mdifferentiableWithinAt (by simp))
      (uniqueMDiffOn_bandRect p hp)
  have hinj : Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Subtype.val ∘ crossPoint j) bandRect p) := by
    rw [mfderivWithin_congr (f := fun q => pt (arcX 1 q) (arcY 1 q - (j : ℕ)))
      (f₁ := Subtype.val ∘ crossPoint j) (fun q hq => crossPoint_coe j hq) (crossPoint_coe j hp)]
    exact injective_mfderivWithin_pt hp (uniqueMDiffOn_bandRect p hp)
      (hasFDerivAt_arcX _ p).hasFDerivWithinAt
      ((hasFDerivAt_arcY _ p).sub_const _).hasFDerivWithinAt
      (fun _ hq => arcX_nonneg_of_mem one_pos hq)
      fun v h1 h2 => arc_deriv_injective one_ne_zero (rho_pos (bandRect_snd hp).1).ne' v h1 h2
  intro v w hvw
  refine hinj ?_
  rw [hc]
  exact congrArg
    (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : surface → EuclideanHalfSpace 2) (crossPoint j p)) hvw

/-- A band is injective on its rectangle. -/
theorem injOn_crossPoint (j : Fin 2) : InjOn (crossPoint j) bandRect := fun p hp q hq h => by
  have h' := congrArg (fun z : surface => z.1) h
  simp only [crossPoint_coe j hp, crossPoint_coe j hq, pt_eq_iff,
    max_eq_left (arcX_nonneg_of_mem one_pos hp),
    max_eq_left (arcX_nonneg_of_mem one_pos hq), sub_left_inj] at h'
  exact arc_injective one_ne_zero (bandRect_fst hp) (bandRect_snd hp).1 (bandRect_fst hq)
    (bandRect_snd hq).1 h'.1 h'.2

/-- The two bands are a system with their ends on the edge line. -/
theorem isBandSystem_crossBand :
    IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Fin.elim0 : Fin 0 → ℝ × ℝ → surface × ℝ) crossBand := by
  refine ⟨isBandFamily_elim0, fun j => (contMDiffOn_crossPoint j).prodMk contMDiffOn_const,
    fun j p hp => ?_, fun j j' p hp q hq h => ?_, fun j p hp => ?_, ?_⟩
  · have h1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (crossPoint j) bandRect p :=
      (contMDiffOn_crossPoint j p hp).mdifferentiableWithinAt (by simp)
    have h2 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (crossBand j) bandRect p = _ :=
      (h1.hasMFDerivWithinAt.prodMk
        (hasMFDerivWithinAt_const (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ)) ((j : ℕ) : ℝ) bandRect
          p)).mfderivWithin (uniqueMDiffOn_bandRect p hp)
    rw [h2]
    exact fun v w hvw => injective_mfderivWithin_crossPoint j hp (congrArg Prod.fst hvw)
  · obtain rfl : j = j' :=
      Fin.ext (Nat.cast_injective (congrArg Prod.snd h : ((j : ℕ) : ℝ) = (j' : ℕ)))
    exact ⟨rfl, injOn_crossPoint j hp hq (congrArg Prod.fst h)⟩
  · rw [ModelWithCorners.boundary_of_boundaryless_right]
    show (crossPoint j p ∈ (𝓡∂ 2).boundary surface ∧ (crossBand j p).2 ∈ univ) ↔ _
    have hb : crossPoint j p ∈ (𝓡∂ 2).boundary surface ↔
        (crossPoint j p).1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by rfl
    rw [and_iff_left (mem_univ _), hb, crossPoint_coe j hp, pt_mem_boundary_iff,
      ← arcX_eq_zero_iff one_ne_zero (bandRect_fst hp) (bandRect_snd hp).1]
    exact ⟨fun h => le_antisymm h (arcX_nonneg_of_mem one_pos hp), fun h => h.le⟩
  · rw [bandSet_elim0]
    exact empty_disjoint _

/-- The squared distance of a point of the band from its centre lies between `(5/8)²` and
`(9/8)²`. -/
theorem crossPoint_dist {j : Fin 2} {p : ℝ × ℝ} (hp : p ∈ bandRect) {u : surface}
    (hu : crossPoint j p = u) :
    25 / 64 ≤ u.1.val 0 ^ 2 + (u.1.val 1 + (j : ℕ)) ^ 2 ∧
      u.1.val 0 ^ 2 + (u.1.val 1 + (j : ℕ)) ^ 2 ≤ 81 / 64 := by
  rw [← hu, crossPoint_coe j hp, pt_val_zero, pt_val_one,
    max_eq_left (arcX_nonneg_of_mem one_pos hp)]
  have e : arcX 1 p ^ 2 + (arcY 1 p - (j : ℕ) + (j : ℕ)) ^ 2 = rho p.2 ^ 2 := by
    have := Real.sin_sq_add_cos_sq (Real.pi * p.1)
    unfold arcX arcY
    linear_combination rho p.2 ^ 2 * this
  rw [e]
  have h1 := rho_ge (bandRect_snd hp).1
  have h2 := rho_le (bandRect_snd hp).2
  constructor <;> nlinarith

/-- The marked points lie on the edge line at `-1`, `1`, `-2` and `0`. -/
theorem coord_of_mem_crossMarks {u : surface} (hu : u ∈ crossMarks) :
    u.1.val 0 = 0 ∧
      (u.1.val 1 = -1 ∨ u.1.val 1 = 1 ∨ u.1.val 1 = -2 ∨ u.1.val 1 = 0) := by
  obtain ⟨j, rfl | rfl⟩ := hu <;>
    rw [crossPoint_coe j (mk_half_mem_bandRect (by simp)), pt_val_zero, pt_val_one] <;>
    fin_cases j <;> norm_num [arcX, arcY, rho_half]

/-- Over each end a band has one marked point, its middle. -/
theorem crossPoint_mem_crossMarks_iff (j : Fin 2) {t s : ℝ} (hp : (t, s) ∈ bandRect)
    (ht : t = 0 ∨ t = 1) : crossPoint j (t, s) ∈ crossMarks ↔ s = 1 / 2 := by
  constructor
  · intro h
    obtain ⟨-, hy⟩ := coord_of_mem_crossMarks h
    rw [crossPoint_coe j hp, pt_val_one] at hy
    have h1 := rho_ge (bandRect_snd hp).1
    have h2 := rho_le (bandRect_snd hp).2
    have : rho s = 1 := by
      rcases ht with rfl | rfl <;> fin_cases j <;> simp [arcY] at hy h1 h2 ⊢ <;>
        rcases hy with hy | hy | hy | hy <;> linarith
    exact rho_eq_one_iff.1 this
  · rintro rfl
    rcases ht with rfl | rfl
    exacts [⟨j, Or.inl rfl⟩, ⟨j, Or.inr rfl⟩]

/-- The two bands parametrise a marked link. -/
theorem isMarkedLinkParam_crossBand :
    IsMarkedLinkParam (𝓡∂ 2) crossMarks (Fin.elim0 : Fin 0 → ℝ × ℝ → surface × ℝ) crossBand := by
  refine ⟨isBandSystem_crossBand, fun _ _ _ _ _ _ _ => rfl, fun j t ht => ?_, fun j => ?_⟩
  · have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    refine ⟨(t, 1 / 2), ⟨mk_half_mem_bandRect htI, rfl,
      (crossPoint_mem_crossMarks_iff j (mk_half_mem_bandRect htI) ht).2 rfl⟩, ?_⟩
    rintro ⟨t', s⟩ ⟨hp, rfl, hB⟩
    exact Prod.ext rfl ((crossPoint_mem_crossMarks_iff j hp ht).1 hB)
  · refine ⟨fun _ _ => crossBand j, isSmoothBandDeformation_const (fun i => i.elim0)
      (fun _ => (contMDiffOn_crossPoint j).prodMk contMDiffOn_const), fun _ _ => ?_,
      fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun p hp => injective_mfderivWithin_crossPoint j hp⟩
    exact isBandSystem_single ((contMDiffOn_crossPoint j).prodMk contMDiffOn_const)
      (isBandSystem_crossBand.2.2.1 j)
      (fun p hp q hq h => (isBandSystem_crossBand.2.2.2.1 j j p hp q hq h).2)
      (isBandSystem_crossBand.2.2.2.2.1 j)

/-- The link of the two bands. -/
def crossLink : MarkedLink (𝓡∂ 2) crossMarks :=
  ⟨bandSystemSet Fin.elim0 crossBand, 0, 2, _, _, isMarkedLinkParam_crossBand, rfl⟩

/-- A point of the link at height `j` lies under the band round `(0, -j)`. -/
theorem exists_crossBand_eq {z : surface × ℝ} (hz : z ∈ crossLink.1) :
    ∃ j : Fin 2, z.2 = (j : ℕ) ∧ ∃ r ∈ bandRect, crossPoint j r = z.1 := by
  rcases hz with ⟨i, -⟩ | hz
  · exact i.elim0
  · obtain ⟨j, r, hr, rfl⟩ := mem_iUnion.1 hz
    exact ⟨j, rfl, r, hr, rfl⟩

/-- In every parametrisation of the link the middle curves of two rectangles, running between
marked points, meet over a point which is not marked. -/
theorem exists_crossing {p q : ℕ} {c : Fin p → ℝ × ℝ → surface × ℝ}
    {a : Fin q → ℝ × ℝ → surface × ℝ} (h : IsMarkedLinkParam (𝓡∂ 2) crossMarks c a)
    (hL : crossLink.1 = bandSystemSet c a) (σ : Fin q → ℝ × ℝ)
    (hσ : ∀ k, |(σ k).1| ≤ 1 ∧ |(σ k).2| ≤ 1 ∧ (a k (0, (σ k).1)).1 ∈ crossMarks ∧
      (a k (1, (σ k).2)).1 ∈ crossMarks) :
    ∃ k k', k ≠ k' ∧ ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
      (a k (s, (1 - s) * (σ k).1 + s * (σ k).2)).1 =
          (a k' (t, (1 - t) * (σ k').1 + t * (σ k').2)).1 ∧
        (a k (s, (1 - s) * (σ k).1 + s * (σ k).2)).1 ∉ crossMarks := by
  have hline : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, (t, (1 - t) * (σ k).1 + t * (σ k).2) ∈ bandRect := by
    intro k t ht
    obtain ⟨b0, b1⟩ := abs_le.1 (hσ k).1
    obtain ⟨c0, c1⟩ := abs_le.1 (hσ k).2.1
    exact ⟨ht, by show -1 ≤ _; nlinarith [ht.1, ht.2], by show _ ≤ (1 : ℝ); nlinarith [ht.1, ht.2]⟩
  have harc : ∀ j : Fin 2, ∃ k, ∀ r ∈ bandRect,
      (a k r).2 = (j : ℕ) ∧ ∃ r' ∈ bandRect, crossPoint j r' = (a k r).1 := by
    intro j
    have hm := mk_half_mem_bandRect (t := 0) (by simp)
    have hz : crossBand j (0, 1 / 2) ∈ bandSystemSet c a :=
      hL ▸ arc_mem_bandSystemSet (Fin.elim0 : Fin 0 → ℝ × ℝ → surface × ℝ) crossBand j hm
    rcases hz with hz | hz
    · exact absurd ((isBandSystem_crossBand.2.2.2.2.1 j _ hm).2 (Or.inl rfl))
        ((((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint _).1
          (bandSet_subset_interior h.1.1 hz))
    obtain ⟨k, r₀, hr₀, he⟩ := mem_iUnion.1 hz
    refine ⟨k, fun r hr => ?_⟩
    have hval : ∀ r ∈ bandRect, ∃ i : Fin 2, (a k r).2 = (i : ℕ) ∧
        ∃ r' ∈ bandRect, crossPoint i r' = (a k r).1 :=
      fun r hr => exists_crossBand_eq (hL ▸ arc_mem_bandSystemSet c a k hr)
    obtain ⟨i, hi, hi'⟩ := hval r hr
    suffices i = j by subst this; exact ⟨hi, hi'⟩
    have hconn : IsPreconnected bandRect :=
      ((convex_Icc _ _).prod (convex_Icc _ _)).isPreconnected
    have him := hconn.image (fun r => (a k r).2) (h.1.2.1 k).continuousOn.snd
    by_contra hne
    have hu : (1 / 2 : ℝ) ∈ (fun r => (a k r).2) '' bandRect := by
      have h0 : (a k r₀).2 = (j : ℕ) := congrArg Prod.snd he
      refine him.ordConnected.uIcc_subset (mem_image_of_mem _ hr) (mem_image_of_mem _ hr₀) ?_
      rw [hi, h0, mem_uIcc]
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | norm_num
    obtain ⟨r₁, hr₁, h₁⟩ := hu
    obtain ⟨i₁, hi₁, -⟩ := hval r₁ hr₁
    beta_reduce at h₁
    rw [h₁] at hi₁
    fin_cases i₁ <;> norm_num at hi₁
  choose k hk using harc
  set γ : Fin 2 → ℝ → surface := fun j t =>
    (a (k j) (t, (1 - t) * (σ (k j)).1 + t * (σ (k j)).2)).1
  have hband : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∃ r ∈ bandRect, crossPoint j r = γ j t :=
    fun j t ht => (hk j _ (hline _ t ht)).2
  -- the ends are the two marked points under the band, in one of the two orders
  have hend : ∀ j : Fin 2, ∀ t ∈ ({0, 1} : Set ℝ), (γ j t).1.val 0 = 0 ∧
      ((γ j t).1.val 1 = -1 - (j : ℕ) ∨ (γ j t).1.val 1 = 1 - (j : ℕ)) := by
    intro j t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    have hm : γ j t ∈ crossMarks := by
      rcases ht with rfl | rfl
      · simpa [γ] using (hσ (k j)).2.2.1
      · simpa [γ] using (hσ (k j)).2.2.2
    obtain ⟨h0, hy⟩ := coord_of_mem_crossMarks hm
    obtain ⟨r, hr, hr'⟩ := hband j t htI
    obtain ⟨d1, d2⟩ := crossPoint_dist hr hr'
    rw [h0] at d1 d2
    refine ⟨h0, ?_⟩
    fin_cases j <;> rcases hy with hy | hy | hy | hy <;> rw [hy] at d1 d2 ⊢ <;>
      first | linarith | norm_num
  have hne : ∀ j : Fin 2, γ j 0 ≠ γ j 1 := fun j he => by
    have r0 := hline (k j) 0 (by simp)
    have r1 := hline (k j) 1 (by simp)
    have := (h.1.2.2.2.1 _ _ _ r0 _ r1
      (Prod.ext he ((hk j _ r0).1.trans (hk j _ r1).1.symm))).2
    simpa using congrArg Prod.fst this
  have hor : ∀ j : Fin 2, ∃ rev : ℝ → ℝ, Continuous rev ∧ MapsTo rev (Icc 0 1) (Icc 0 1) ∧
      (γ j (rev 0)).1.val 0 = 0 ∧ (γ j (rev 1)).1.val 0 = 0 ∧
      (γ j (rev 0)).1.val 1 = -1 - (j : ℕ) ∧ (γ j (rev 1)).1.val 1 = 1 - (j : ℕ) := by
    intro j
    obtain ⟨a0, b0⟩ := hend j 0 (by simp)
    obtain ⟨a1, b1⟩ := hend j 1 (by simp)
    have hd : (γ j 0).1.val 1 ≠ (γ j 1).1.val 1 := fun e => hne j <| Subtype.ext <| by
      apply EuclideanHalfSpace.ext
      ext i
      fin_cases i
      exacts [a0.trans a1.symm, e]
    rcases b0 with b0 | b0
    · refine ⟨id, continuous_id, mapsTo_id _, a0, a1, b0, ?_⟩
      exact b1.resolve_left fun b1 => hd (b0.trans b1.symm)
    · refine ⟨fun t => 1 - t, by fun_prop, fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        by simpa using a1, by simpa using a0, ?_, by simpa using b0⟩
      simpa using b1.resolve_right fun b1 => hd (b0.trans b1.symm)
  choose rev hrc hrm hx0 hx1 hy0 hy1 using hor
  -- in these coordinates the first curve runs from left to right and the second upwards
  let φ : surface → ℝ × ℝ := fun u =>
    (u.1.val 0 ^ 2 + (u.1.val 1 + 1) ^ 2, -(u.1.val 0 ^ 2 + u.1.val 1 ^ 2))
  have hφ : Continuous φ := by
    have hv : ∀ i : Fin 2, Continuous fun u : surface => u.1.val i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)
    exact (((hv 0).pow 2).add (((hv 1).add continuous_const).pow 2)).prodMk
      (((hv 0).pow 2).add ((hv 1).pow 2)).neg
  have hγc : ∀ j, ContinuousOn (fun t => φ (γ j (rev j t))) (Icc 0 1) := fun j =>
    hφ.comp_continuousOn ((((h.1.2.1 (k j)).continuousOn.fst).comp (f := fun t =>
      (t, (1 - t) * (σ (k j)).1 + t * (σ (k j)).2)) (by fun_prop) fun t ht => hline _ t ht).comp
        (hrc j).continuousOn (hrm j))
  have hd : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      25 / 64 ≤ (γ j (rev j t)).1.val 0 ^ 2 + ((γ j (rev j t)).1.val 1 + (j : ℕ)) ^ 2 ∧
        (γ j (rev j t)).1.val 0 ^ 2 + ((γ j (rev j t)).1.val 1 + (j : ℕ)) ^ 2 ≤ 81 / 64 :=
    fun j t ht => by
      obtain ⟨r, hr, hr'⟩ := hband j _ (hrm j ht)
      exact crossPoint_dist hr hr'
  obtain ⟨s, hs, t, ht, he⟩ := Manifold3.Pattern.exists_eq_of_crossing (hγc 0) (hγc 1)
    (fun t ht => by simp [φ, hx0 0, hy0 0]; positivity)
    (fun t ht => by
      have := (hd 1 t ht).2
      simp [φ, hx1 0, hy1 0] at this ⊢
      linarith)
    (fun s hs => by
      have := (hd 0 s hs).2
      simp [φ, hx0 1, hy0 1] at this ⊢
      linarith)
    (fun s hs => by
      simp [φ, hx1 1, hy1 1]
      nlinarith [sq_nonneg ((γ 0 (rev 0 s)).1.val 0), sq_nonneg ((γ 0 (rev 0 s)).1.val 1)])
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 he
  simp only [φ] at e1 e2
  have ey : (γ 0 (rev 0 s)).1.val 1 = (γ 1 (rev 1 t)).1.val 1 := by linarith
  have ex : (γ 0 (rev 0 s)).1.val 0 = (γ 1 (rev 1 t)).1.val 0 := by
    rw [ey, add_left_inj] at e1
    exact (pow_left_inj₀ (γ 0 _).1.2 (γ 1 _).1.2 two_ne_zero).1 e1
  have hpt : γ 0 (rev 0 s) = γ 1 (rev 1 t) := Subtype.ext <| by
    apply EuclideanHalfSpace.ext
    ext i
    fin_cases i
    exacts [ex, ey]
  refine ⟨k 0, k 1, fun hk01 => ?_, _, hrm 0 hs, _, hrm 1 ht, hpt, fun hm => ?_⟩
  · have r0 := hline (k 0) 0 (by simp)
    have e0 := (hk 0 _ r0).1
    rw [hk01] at r0 e0
    rw [(hk 1 _ r0).1] at e0
    norm_num at e0
  · obtain ⟨h0, hy⟩ := coord_of_mem_crossMarks hm
    obtain ⟨a1, a2⟩ := hd 0 s hs
    obtain ⟨b1, b2⟩ := hd 1 t ht
    rw [← hpt] at b1 b2
    change (γ 0 (rev 0 s)).1.val 0 = 0 at h0
    rw [h0] at a1 a2 b1 b2
    rcases hy with hy | hy | hy | hy <;> simp [γ] at hy a1 a2 b1 b2 <;> rw [hy] at a1 a2 b1 b2 <;>
      linarith

/-- The side on which the middle curve of a band ends: `1` for the first band and `0` for the
second. Both start on the side `2`. -/
def lastSide : Fin 2 → Fin 3 := ![1, 0]

/-- The coordinates of the middle curve. -/
theorem crossCore_coe (j : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (crossPoint j (t, 1 / 2)).1 =
      pt (Real.sin (Real.pi * t)) (-Real.cos (Real.pi * t) - (j : ℕ)) := by
  rw [crossPoint_coe j (mk_half_mem_bandRect ht), arcX, arcY, rho_half]
  simp

/-- The middle curves meet the edges at their ends only. -/
theorem crossCore_mem_edgeSet_iff (j : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (e : Fin 3) :
    crossPoint j (t, 1 / 2) ∈ triangulation.edgeSet e ↔
      t = 0 ∧ e = 2 ∨ t = 1 ∧ e = lastSide j := by
  have h2 : ∀ y : ℝ, |y| = 2 → scale 0 y = 2 := fun y hy => by
    rw [scale, hy]; norm_num
  have h4 : scale 0 (-4) = 4 := by norm_num [scale]
  have h0 : scale 0 0 = 1 := by norm_num [scale]
  have i0 : (0 : Fin 3) + 2 = 2 := rfl
  have i1 : (1 : Fin 3) + 2 = 0 := rfl
  have i2 : (2 : Fin 3) + 2 = 1 := rfl
  constructor
  · intro h
    have hend : t = 0 ∨ t = 1 := by
      have hx := coord_zero_of_mem_edgeSet h
      rw [crossPoint_coe j (mk_half_mem_bandRect ht), pt_val_zero,
        max_eq_left (arcX_nonneg_of_mem one_pos (mk_half_mem_bandRect ht))] at hx
      exact (arcX_eq_zero_iff one_ne_zero ht (by norm_num)).1 hx
    rw [mem_edgeSet_iff, crossCore_coe j ht, pt_val_zero, pt_val_one] at h
    obtain rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 := by fin_cases e <;> simp
    all_goals
      rcases hend with rfl | rfl <;> fin_cases j <;>
        norm_num [baryFun, h2, h4, h0, i0, i1, i2, Matrix.cons_val_two] at h <;> simp [lastSide]
  · rw [mem_edgeSet_iff, crossCore_coe j ht, pt_val_zero, pt_val_one]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> fin_cases j <;>
      norm_num [baryFun, h2, h4, h0, i0, i1, i2, Matrix.cons_val_two, lastSide]

end Export.HalfPlaneTriangle

end
