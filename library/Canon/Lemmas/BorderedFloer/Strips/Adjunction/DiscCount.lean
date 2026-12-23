/-
A winding is kept by a factor that is continuous and without zeros on the disc.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.Basic
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.DiscWinding
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.LocalIndices
import Canon.Lemmas.BorderedFloer.Strips.Ramification.Basic
import Canon.Lemmas.FloerAnalysis.IND.Split
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip

/-!
# Counts over discs

The missing preimages and the defects of embeddedness and immersion over a disc inside are read
from windings along its circle: of the self-incidence in one chart that holds all the tuples over
the disc, less those of the resultants with the zeros of the field.  These windings are kept by
uniform convergence, and so the counts are too.

## Main results

* `BorderedFloer.Strips.Adjunction.HasLocalCounts`: missing preimages and defects read on discs.
* `BorderedFloer.Strips.Adjunction.hasLocalCounts_of_orders`: local counts from orders.
* `BorderedFloer.Strips.Adjunction.HasLocalCounts.ramification_eq`: the ramification.
-/

open Set Filter Metric HeegaardFloer HeegaardFloer.ModelDisk SymmetricProductSpace FloerAnalysis
  FloerAnalysis.IND
open scoped Topology Manifold ContDiff

noncomputable section

namespace BorderedFloer.Strips.Adjunction

/-- A winding is kept by a factor that is continuous and without zeros on the disc. -/
theorem hasWinding_of_factor {F g u : ℂ → ℂ} {m : ℤ} (hF : HasWinding F m)
    (hu : ContinuousOn u (closedBall 0 1)) (hu0 : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0)
    (he : ∀ z : ℂ, ‖z‖ = 1 → F z = u z * g z) : HasWinding g m := by
  have h := hF.mul (hasWinding_zero_of_forall_ne_zero (g := fun z => (u z)⁻¹) (hu.inv₀ hu0)
    fun z hz => inv_ne_zero (hu0 z hz))
  rw [add_zero] at h
  refine h.congr fun z hz => ?_
  rw [he z hz, mul_comm (u z) (g z), mul_assoc,
    mul_inv_cancel₀ (hu0 z (mem_closedBall_zero_iff.2 hz.le)), mul_one]

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)
  {X : Type} (V : H.Surface → ℂ) (Pm Pp : Set X) (v : X → ℂ)
  (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))

open Classical in
/-- Over every disc inside, along the circle of which the local functions of the map have no zero,
these wind as the missing preimages over the points of `C` in the disc, twice their defects and
the degrees of the field times the windings of the resultants say; off `C` nothing is missing. -/
structure HasLocalCounts (C : Finset ℂ) (δ : ℂ → ℕ) : Prop where
  /-- The points lie inside. -/
  inside : ∀ c ∈ C, c.re ∈ Ioo (0 : ℝ) 1
  /-- Off them no preimage is missing. -/
  fibre : ∀ c : ℂ, c.re ∈ Ioo (0 : ℝ) 1 → c ∉ C →
    {p | p ∉ Pm ∪ Pp ∧ v p = c}.ncard = H.genus
  /-- Off them the local functions have no zero. -/
  ne_zero : ∀ (z : ℂ) (φ : IsManifold.maximalAtlas 𝓘(ℂ) ω H.Surface), ‖z‖ < 1 →
    z ∉ C.image stripMap → (∀ p ∈ points (diskExtension w z), p ∈ φ.1.source) →
    selfIncidence V φ.1 (diskExtension w z) ≠ 0 ∧
      ∀ b, V b = 0 → b ≠ H.puncture → b ∈ φ.1.source →
        resultant φ.1 (diskExtension w z) (mk fun _ : Fin 1 => b) ≠ 0
  /-- The windings along a circle. -/
  winding : ∀ (a : ℂ) (r : ℝ) (φ : IsManifold.maximalAtlas 𝓘(ℂ) ω H.Surface), 0 < r →
    closedBall a r ⊆ ball 0 1 →
    (∀ z ∈ closedBall a r, ∀ p ∈ points (diskExtension w z), p ∈ φ.1.source) →
    (∀ b, V b = 0 → b ≠ H.puncture → b ∈ φ.1.source) →
    (∀ z ∈ sphere a r, selfIncidence V φ.1 (diskExtension w z) ≠ 0 ∧
      ∀ b, V b = 0 → b ≠ H.puncture →
        resultant φ.1 (diskExtension w z) (mk fun _ : Fin 1 => b) ≠ 0) →
    ∃ P : H.Surface → ℤ,
      (∀ b, V b = 0 → b ≠ H.puncture → HasWinding (fun z =>
        resultant φ.1 (diskExtension w (a + r * z)) (mk fun _ : Fin 1 => b)) (P b)) ∧
      HasWinding (fun z => selfIncidence V φ.1 (diskExtension w (a + r * z)))
        ((∑ c ∈ C with stripMap c ∈ ball a r,
            ((H.genus - {p | p ∉ Pm ∪ Pp ∧ v p = c}.ncard + 2 * δ c : ℕ) : ℤ)) +
          ∑ᶠ b ∈ {b | V b = 0 ∧ b ≠ H.puncture}, fieldDegree V b * P b)

variable {H V Pm Pp v w}

/-- **Local counts from orders.** -/
theorem hasLocalCounts_of_orders {FR : ℂ → ℂ}
    (hFRc : ContinuousOn FR (closedBall 0 1))
    (hFR : IsGlued (closedBall 0 1) (diskExtension w) (diskExtension w)
      (fun φ z => selfIncidence V φ.1 (diskExtension w z)) FR)
    {Zs : Finset H.Surface} (hZs : ∀ b, b ∈ Zs ↔ V b = 0 ∧ b ≠ H.puncture)
    {Fb : H.Surface → ℂ → ℂ} (hFbc : ∀ b ∈ Zs, ContinuousOn (Fb b) (closedBall 0 1))
    (hFb : ∀ b ∈ Zs, IsGlued (closedBall 0 1) (diskExtension w)
      (fun _ => mk fun _ : Fin 1 => b)
      (fun φ z => resultant φ.1 (diskExtension w z) (mk fun _ : Fin 1 => b)) (Fb b))
    {C : Finset ℂ} {δ : ℂ → ℕ} {P : ℂ → H.Surface → ℤ} (hC : ∀ c ∈ C, c.re ∈ Ioo (0 : ℝ) 1)
    (hfib : ∀ c : ℂ, c.re ∈ Ioo (0 : ℝ) 1 → c ∉ C →
      {p | p ∉ Pm ∪ Pp ∧ v p = c}.ncard = H.genus)
    (hgood : ∀ z : ℂ, ‖z‖ < 1 → z ∉ C.image stripMap → FR z ≠ 0 ∧ ∀ b ∈ Zs, Fb b z ≠ 0)
    (hP : ∀ c ∈ C, ∀ b ∈ Zs, HasOrder (Fb b) (stripMap c) (P c b))
    (hF : ∀ c ∈ C, HasOrder FR (stripMap c)
      (((H.genus - {p | p ∉ Pm ∪ Pp ∧ v p = c}.ncard + 2 * δ c : ℕ) : ℤ) +
        ∑ b ∈ Zs, fieldDegree V b * P c b)) :
    HasLocalCounts H V Pm Pp v w C δ := by
  classical
  refine ⟨hC, hfib, fun z φ hz hzC hsrc => ?_, fun a r φ hr hsub hsrc hzero hne => ?_⟩
  · have hz' := mem_closedBall_zero_iff.2 hz.le
    refine ⟨fun h0 => (hgood z hz hzC).1 ((hFR.eq_zero_iff hz' ⟨hsrc, hsrc⟩).2 h0),
      fun b hb hb' hbs h0 => (hgood z hz hzC).2 b ((hZs b).2 ⟨hb, hb'⟩)
        (((hFb b ((hZs b).2 ⟨hb, hb'⟩)).eq_zero_iff hz' ⟨hsrc, fun p hp => ?_⟩).2 h0)⟩
    obtain ⟨i, rfl⟩ := mem_points_mk.1 hp
    exact hbs
  set D := C.filter fun c => stripMap c ∈ ball a r
  have hinj : ∀ c ∈ C, ∀ c' ∈ C, stripMap c = stripMap c' → c = c' := fun c hc c' hc' e => by
    rw [← stripInv_stripMap (Ioo_subset_Icc_self (hC c hc)), e,
      stripInv_stripMap (Ioo_subset_Icc_self (hC c' hc'))]
  have hin : ∀ z ∈ closedBall a r, z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    ball_subset_closedBall (hsub hz)
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, a + r * z ∈ closedBall a r := fun z hz => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hz)
  -- one glued function
  have key : ∀ {e : ℕ} {g : ℂ → SymmetricProductSpace H.Surface e}
      {loc : IsManifold.maximalAtlas 𝓘(ℂ) ω H.Surface → ℂ → ℂ} {G : ℂ → ℂ} (m : ℂ → ℤ),
      IsGlued (closedBall 0 1) (diskExtension w) g loc G → ContinuousOn G (closedBall 0 1) →
      (∀ z ∈ closedBall a r, z ∈ chartDomain (diskExtension w) g φ) →
      (∀ z ∈ sphere a r, loc φ z ≠ 0) →
      (∀ z ∈ ball a r, z ∉ C.image stripMap → G z ≠ 0) →
      (∀ c ∈ D, HasOrder G (stripMap c) (m c)) →
      HasWinding (fun z => loc φ (a + r * z)) (∑ c ∈ D, m c) := by
    intro e g loc G m hG hGc hdom hsph hball hord
    obtain ⟨s, hs, -, hGs⟩ := hG
    have hsum : HasWinding (fun z => G (a + r * z)) (∑ c ∈ D, m c) := by
      have h := hasWinding_sum_order_disc hr (D.image stripMap) (fun z => m (stripInv z))
        (G := G) (a := a) (fun b hb => ?_) (fun z hz hzD => ?_) fun b hb => ?_
      · rw [Finset.sum_image fun c hc c' hc' => hinj c (Finset.mem_filter.1 hc).1 c'
          (Finset.mem_filter.1 hc').1] at h
        rwa [Finset.sum_congr rfl fun c hc => congrArg m
          (stripInv_stripMap (Ioo_subset_Icc_self (hC c (Finset.mem_filter.1 hc).1)))] at h
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hb
        exact (Finset.mem_filter.1 hc).2
      · refine ⟨(hGc z (hin z hz)).mono hin, ?_⟩
        rcases (mem_closedBall.1 hz).lt_or_eq with hlt | heq
        · refine hball z hlt fun hzC => hzD ?_
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hzC
          exact Finset.mem_image.2 ⟨c, Finset.mem_filter.2 ⟨hc, hlt⟩, rfl⟩
        · rw [hGs φ z (hin z hz) (hdom z hz)]
          exact mul_ne_zero (hs φ z (hin z hz) (hdom z hz)).2 (hsph z heq)
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hb
        rw [stripInv_stripMap (Ioo_subset_Icc_self (hC c (Finset.mem_filter.1 hc).1))]
        exact hord c hc
    refine hasWinding_of_factor hsum (u := fun z => s φ (a + r * z)) (fun z hz => ?_)
      (fun z hz => (hs φ _ (hin _ (hmem z hz)) (hdom _ (hmem z hz))).2) fun z hz => ?_
    · exact (hs φ _ (hin _ (hmem z hz)) (hdom _ (hmem z hz))).1.comp
        (f := fun z : ℂ => a + r * z) (by fun_prop) fun y hy => hin _ (hmem y hy)
    · exact hGs φ _ (hin _ (hmem z (mem_closedBall_zero_iff.2 hz.le)))
        (hdom _ (hmem z (mem_closedBall_zero_iff.2 hz.le)))
  refine ⟨fun b => ∑ c ∈ D, P c b, fun b hb hb' => ?_, ?_⟩
  · have hbZ := (hZs b).2 ⟨hb, hb'⟩
    refine key (loc := fun φ z => resultant φ.1 (diskExtension w z) (mk fun _ : Fin 1 => b))
      (fun c => P c b) (hFb b hbZ) (hFbc b hbZ) (fun z hz => ⟨hsrc z hz, fun p hp => ?_⟩)
      (fun z hz => (hne z hz).2 b hb hb')
      (fun z hz hzC => (hgood z (mem_ball_zero_iff.1 (hsub (ball_subset_closedBall hz))) hzC).2 b
        hbZ) fun c hc => hP c (Finset.mem_filter.1 hc).1 b hbZ
    obtain ⟨i, rfl⟩ := mem_points_mk.1 hp
    exact hzero b hb hb'
  · have h := key (loc := fun φ z => selfIncidence V φ.1 (diskExtension w z)) _ hFR hFRc
      (fun z hz => ⟨hsrc z hz, hsrc z hz⟩) (fun z hz => (hne z hz).1)
      (fun z hz hzC => (hgood z (mem_ball_zero_iff.1 (hsub (ball_subset_closedBall hz))) hzC).1)
      fun c hc => hF c (Finset.mem_filter.1 hc).1
    have hset : {b | V b = 0 ∧ b ≠ H.puncture} = (Zs : Set H.Surface) :=
      Set.ext fun b => (hZs b).symm
    rw [hset, finsum_mem_coe_finset,
      Finset.sum_congr rfl fun b _ => Finset.mul_sum D (fun c => P c b) (fieldDegree V b),
      Finset.sum_comm, ← Finset.sum_add_distrib]
    exact h

/-- The ramification over points of the open strip is the number of preimages missing over those
among the points of `C`. -/
theorem HasLocalCounts.ramification_eq {C : Finset ℂ} {δ : ℂ → ℕ}
    (h : HasLocalCounts H V Pm Pp v w C δ) {S : Set ℂ} (hS : S ⊆ {c | c.re ∈ Ioo (0 : ℝ) 1})
    [DecidablePred (· ∈ S)] :
    ramification H Pm Pp v S =
      ∑ c ∈ C with c ∈ S, (H.genus - {p | p ∉ Pm ∪ Pp ∧ v p = c}.ncard) := by
  refine finsum_mem_eq_sum_of_subset _ ?_ fun c hc => (Finset.mem_filter.1 hc).2
  rintro c ⟨hc, hne⟩
  refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨?_, hc⟩)
  by_contra hcC
  exact hne (Nat.sub_eq_zero_of_le (h.fibre c (hS hc) hcC).ge)

end BorderedFloer.Strips.Adjunction
