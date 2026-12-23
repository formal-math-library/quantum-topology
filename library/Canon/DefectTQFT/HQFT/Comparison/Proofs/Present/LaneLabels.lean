/-
The labels of the lanes of a drawn closed braid.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.FreePlaces
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.PathClasses
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.Presentation.Gauge

/-!
# Labels along lanes

A degree of paths of the free points of a drawing, blind to the viewer's side and to full turns,
has potentials below the slots about the angle `0` and along the lane just below each strand.
Their quotient labels the turns of a strand; these labels follow the word and give the degrees of
the meridians of the slots.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.lowPotential`, `lanePotential`: the two potentials.
* `FieldTheoryResults.SurgeryHQFT.laneJoint`: their quotient on a turn.
* `FieldTheoryResults.SurgeryHQFT.ringValue`: the degree of the ring about a strand, moved along its lane.

## Main results

* `FieldTheoryResults.SurgeryHQFT.ringValue_eq`: the rings of a clear stretch of a lane.
* `FieldTheoryResults.SurgeryHQFT.wordRow_lanes`: the labels follow the word.
* `FieldTheoryResults.SurgeryHQFT.deg_slotPath_lanes`: they are read on the meridians.
-/

open Set Braid
open DefectTQFT (wordRow strandDegree)
open DefectTQFT.SurgeryHQFT (PathDegree)
open DefectTQFT.SurgeryHQFT.OpenBook (page punctured toPage toPage_of_mem monodromyMap leg arcLeft
  arcRight arcOffset basePt overSlot turn monodromy_mem_page_iff legRow wordRow_legRow wordRow_map
  slotPath deg_slotPath leg_mem_page neg_I_mem_page)
open Complex (I)

universe w'

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {n : ℕ}

/-- The region below the slots about the angle `0`. -/
def lowDomain (n : ℕ) : Set (ℂ × ℝ) :=
  {v | v.1.re ≤ n ∧ v.1.im < 0 ∧ |v.2| ≤ Real.pi / 2}

/-- The region below the slots is convex. -/
theorem convex_lowDomain (n : ℕ) : Convex ℝ (lowDomain n) := by
  rintro u ⟨h₁, h₂, h₃⟩ v ⟨h₁', h₂', h₃'⟩ s t hs ht hst
  rw [abs_le] at h₃ h₃'
  refine ⟨?_, ?_, abs_le.2 ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Complex.add_re, Complex.smul_re, smul_eq_mul]
    calc s * u.1.re + t * v.1.re ≤ s * n + t * n := by gcongr
      _ = n := by rw [← add_mul, hst, one_mul]
  · simp only [Prod.fst_add, Prod.smul_fst, Complex.add_im, Complex.smul_im, smul_eq_mul]
    rcases hs.eq_or_lt with rfl | hs'
    · simp at hst; simp [hst, h₂']
    · nlinarith
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    obtain rfl : t = 1 - s := by linarith
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left h₃.1 hs, mul_le_mul_of_nonneg_left h₃'.1 ht]
    · nlinarith [mul_le_mul_of_nonneg_left h₃.2 hs, mul_le_mul_of_nonneg_left h₃'.2 ht]

/-- The base point of the region below the slots. -/
def lowBase (n : ℕ) : lowDomain n :=
  ⟨(-I, 0), by simp, by simp, by rw [abs_zero]; positivity⟩

/-- The region below the slots is contractible. -/
theorem contractibleSpace_lowDomain (n : ℕ) : ContractibleSpace (lowDomain n) :=
  (convex_lowDomain n).contractibleSpace ⟨_, (lowBase n).2⟩

/-- The coordinates of a lane: the angle and the distance below the strand. -/
def laneDomain : Set (ℝ × ℝ) :=
  univ ×ˢ Icc (1 / 20) (1 / 2)

/-- A lane is contractible. -/
theorem contractibleSpace_laneDomain : ContractibleSpace laneDomain :=
  (convex_univ.prod (convex_Icc _ _)).contractibleSpace
    ⟨(0, 1 / 4), mem_univ _, by norm_num, by norm_num⟩

attribute [local instance] contractibleSpace_lowDomain contractibleSpace_laneDomain

variable {G : Type w'} [Group G] (w : List (Fin (n - 1) × Bool)) (a b : ℕ)

/-- The map of the region below the slots to the free points. -/
def lowMap : C(lowDomain n, drawnFree w a b) :=
  ⟨fun v => ⟨v, mem_drawnFree_of_im_ne v.2.1 v.2.2.1.ne
    (Real.cos_nonneg_of_mem_Icc (abs_le.1 v.2.2.2))⟩, by fun_prop⟩

/-- The point below a drawn strand. -/
theorem under_mem_drawnFree (k : Fin n) {y : ℝ} (hy : y ∈ Icc (1 / 20 : ℝ) (1 / 2)) (θ : ℝ) :
    (drawnPoint w k θ + ((-y : ℝ) : ℂ) * I, θ) ∈ drawnFree w a b := by
  have hy0 : (0 : ℝ) < y := lt_of_lt_of_le (by norm_num) hy.1
  refine add_mem_drawnFree (mul_ne_zero (Complex.ofReal_ne_zero.2 (by linarith)) Complex.I_ne_zero)
    ?_ (Or.inr (Or.inl (by simpa using hy0.ne')))
  rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, norm_neg,
    Real.norm_of_nonneg hy0.le]
  linarith [hy.2]

/-- The lane of a strand. -/
def laneMap (k : Fin n) : C(laneDomain, drawnFree w a b) :=
  ⟨fun v => ⟨(drawnPoint w k (v : ℝ × ℝ).1 + ((-(v : ℝ × ℝ).2 : ℝ) : ℂ) * I, (v : ℝ × ℝ).1),
    under_mem_drawnFree w a b k v.2.2 _⟩, by
    have := continuous_drawnPoint w k
    fun_prop⟩

variable (ρ : PathDegree (drawnFree w a b) G)

/-- The potential below the slots, normalised at the viewer. -/
def lowPotential : lowDomain n → G :=
  potential ρ (lowMap w a b) (lowBase n)

/-- The potential of a lane. -/
def lanePotential (k : Fin n) : laneDomain → G :=
  potential ρ (laneMap w a b k) ⟨(0, 1 / 4), mem_univ _, by norm_num, by norm_num⟩

/-- The point of a lane. -/
def lanePt (θ y : ℝ) (hy : y ∈ Icc (1 / 20 : ℝ) (1 / 2)) : laneDomain :=
  ⟨(θ, y), mem_univ _, hy⟩

/-- The point below a slot about the angle `0`. -/
def lowPt (i : Fin n) (θ y : ℝ) (hθ : |θ| ≤ Real.pi / 2) (hy : y ∈ Icc (1 / 20 : ℝ) (1 / 2)) :
    lowDomain n :=
  ⟨((i.val : ℂ) + ((-y : ℝ) : ℂ) * I, θ), by
    have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    refine ⟨by simp, by simp; linarith [hy.1], hθ⟩⟩

/-- The quotient of the potentials on the turn `j` of the strand `k`. -/
def laneJoint (k : Fin n) (j : ℕ) : G :=
  lowPotential w a b ρ (lowPt ((strandPerm w ^ j) k) 0 (1 / 4)
      (by rw [abs_zero]; positivity) ⟨by norm_num, by norm_num⟩) *
    (lanePotential w a b ρ k (lanePt (j * (2 * Real.pi)) (1 / 4) ⟨by norm_num, by norm_num⟩))⁻¹

variable (hview : ∀ {u v : drawnFree w a b} (q : Path u v),
    (∀ t, (q t : ℂ × ℝ).1.im ≤ -1) → ρ.deg q = 1)
  (hper : ∀ (j : ℤ) {u v : drawnFree w a b} (q : Path u v),
    ρ.deg (q.map (drawnShift w a b j).continuous) = ρ.deg q)

include hview in
/-- The potential below the slots is one on the viewer's side. -/
theorem lowPotential_of_im_le (v : lowDomain n) (h : (v : ℂ × ℝ).1.im ≤ -1) :
    lowPotential w a b ρ v = 1 := by
  let seg : Path (lowBase n) v :=
    ⟨⟨fun t => ⟨(1 - (t : ℝ)) • (lowBase n : ℂ × ℝ) + (t : ℝ) • (v : ℂ × ℝ),
      convex_lowDomain n (lowBase n).2 v.2 (by linarith [t.2.2]) t.2.1 (by ring)⟩, by fun_prop⟩,
      by simp, by simp⟩
  have e := deg_comap_eq_potential ρ (lowMap w a b) (lowBase n) seg
  rw [potential_self, inv_one, one_mul] at e
  rw [lowPotential, ← e]
  refine hview _ fun t => ?_
  show ((1 - (t : ℝ)) • (lowBase n : ℂ × ℝ) + (t : ℝ) • (v : ℂ × ℝ)).1.im ≤ -1
  simp [lowBase]
  nlinarith [t.2.1, t.2.2]

include hper in
/-- **The quotient of the potentials is constant on a turn.** -/
theorem lowPotential_mul_inv_lanePotential (k i : Fin n) (j : ℕ)
    (hi : (strandPerm w ^ j) k = i) {θ y : ℝ} (hθ : |θ| ≤ Real.pi / 2)
    (hy : y ∈ Icc (1 / 20 : ℝ) (1 / 2)) :
    lowPotential w a b ρ (lowPt i θ y hθ hy) *
        (lanePotential w a b ρ k (lanePt (θ + j * (2 * Real.pi)) y hy))⁻¹ =
      laneJoint w a b ρ k j := by
  subst hi
  rw [laneJoint]
  set i := (strandPerm w ^ j) k with hi
  have hs : ∀ t : unitInterval, |(t : ℝ) * θ| ≤ Real.pi / 2 := fun t => by
    rw [abs_mul, abs_of_nonneg t.2.1]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) t.2.2) hθ
  have hyt : ∀ t : unitInterval,
      1 / 4 + (t : ℝ) * (y - 1 / 4) ∈ Icc (1 / 20 : ℝ) (1 / 2) := fun t =>
    ⟨by nlinarith [t.2.1, t.2.2, hy.1], by nlinarith [t.2.1, t.2.2, hy.2]⟩
  let p : Path (lowPt i 0 (1 / 4) (by rw [abs_zero]; positivity) ⟨by norm_num, by norm_num⟩)
      (lowPt i θ y hθ hy) :=
    ⟨⟨fun t => lowPt i ((t : ℝ) * θ) (1 / 4 + (t : ℝ) * (y - 1 / 4)) (hs t) (hyt t), by
      unfold lowPt; fun_prop⟩, by simp [lowPt], by simp [lowPt]⟩
  let q : Path (lanePt (j * (2 * Real.pi)) (1 / 4) ⟨by norm_num, by norm_num⟩)
      (lanePt (θ + j * (2 * Real.pi)) y hy) :=
    ⟨⟨fun t => lanePt ((t : ℝ) * θ + j * (2 * Real.pi)) (1 / 4 + (t : ℝ) * (y - 1 / 4)) (hyt t), by
      unfold lanePt; fun_prop⟩, by simp [lanePt], by simp [lanePt]⟩
  have key : (ρ.comap (laneMap w a b k)).deg q = (ρ.comap (lowMap w a b)).deg p := by
    rw [PathDegree.comap_deg, PathDegree.comap_deg,
      ← hper j (p.map (lowMap w a b).continuous)]
    refine ρ.deg_eq_of_apply_eq _ _ fun t => Subtype.ext (Prod.ext ?_ rfl)
    show drawnPoint w k ((t : ℝ) * θ + j * (2 * Real.pi)) + _ = (i.val : ℂ) + _
    have e := Exact.drawnPoint_add_int_mul w k ((t : ℝ) * θ) (j : ℤ)
    rw [Int.cast_natCast, zpow_natCast] at e
    rw [e, Exact.drawnPoint_of_abs_le w _ (hs t)]
    rfl
  rw [deg_comap_eq_potential ρ (laneMap w a b k) ⟨(0, 1 / 4), mem_univ _, by norm_num, by norm_num⟩,
    deg_comap_eq_potential ρ (lowMap w a b) (lowBase n)] at key
  simp only [lowPotential, lanePotential]
  rw [eq_inv_mul_iff_mul_eq] at key
  rw [← key]
  group

include hper in
/-- The quotient comes back after a period whose push-off loop has the degree one. -/
theorem laneJoint_period (k : Fin n) (N : ℕ) (hN : (strandPerm w ^ N) k = k)
    (hloop : ∀ {u v : drawnFree w a b} (q : Path u v), (∀ t : unitInterval, (q t : ℂ × ℝ) =
      (drawnPoint w k ((N : ℝ) * (2 * Real.pi * t)) + ((-(1 / 20) : ℝ) : ℂ) * I,
        (N : ℝ) * (2 * Real.pi * t))) → ρ.deg q = 1) :
    laneJoint w a b ρ k N = laneJoint w a b ρ k 0 := by
  have hy : (1 / 20 : ℝ) ∈ Icc (1 / 20 : ℝ) (1 / 2) := by norm_num
  have h0 : |(0 : ℝ)| ≤ Real.pi / 2 := by rw [abs_zero]; positivity
  rw [← lowPotential_mul_inv_lanePotential w a b ρ hper k k N hN h0 hy,
    ← lowPotential_mul_inv_lanePotential w a b ρ hper k k 0 (by simp) h0 hy]
  let q : Path (lanePt (0 + ((0 : ℕ) : ℝ) * (2 * Real.pi)) (1 / 20) hy)
      (lanePt (0 + (N : ℝ) * (2 * Real.pi)) (1 / 20) hy) :=
    ⟨⟨fun t => lanePt ((N : ℝ) * (2 * Real.pi * t)) (1 / 20) hy, by unfold lanePt; fun_prop⟩,
      by simp [lanePt], by simp [lanePt]⟩
  have key := deg_comap_eq_potential ρ (laneMap w a b k)
    ⟨(0, 1 / 4), mem_univ _, by norm_num, by norm_num⟩ q
  rw [PathDegree.comap_deg, hloop _ fun t => rfl] at key
  rw [show lanePotential w a b ρ k (lanePt (0 + (N : ℝ) * (2 * Real.pi)) (1 / 20) hy) =
    lanePotential w a b ρ k (lanePt (0 + ((0 : ℕ) : ℝ) * (2 * Real.pi)) (1 / 20) hy) from
      (inv_mul_eq_one.1 key.symm).symm]

/-! ### Rings -/

/-- The place on a ring, clockwise from its bottom. -/
def ringOffset (s : ℝ) : ℂ :=
  ((-Real.sin (2 * Real.pi * s) : ℝ) : ℂ) + ((-Real.cos (2 * Real.pi * s) : ℝ) : ℂ) * I

/-- A ring has the radius one. -/
theorem norm_ringOffset (s : ℝ) : ‖ringOffset s‖ = 1 := by
  rw [ringOffset, Complex.norm_add_mul_I, neg_sq, neg_sq, Real.sin_sq_add_cos_sq, Real.sqrt_one]

/-- The strand `k` at the angle `θ` is away from the band or from its level. -/
def IsClearAt (k : Fin n) (θ : ℝ) : Prop :=
  Real.cos θ < √2 / 2 ∨ (drawnPoint w k θ).re + 1 ≤ a ∨ (b : ℝ) ≤ (drawnPoint w k θ).re

/-- A ring about a clear strand is free. -/
theorem ring_mem_drawnFree {k : Fin n} {θ : ℝ} (h : IsClearAt w a b k θ) {y : ℝ}
    (hy : y ∈ Icc (1 / 20 : ℝ) (1 / 4)) (s : ℝ) :
    (drawnPoint w k θ + (y : ℂ) * ringOffset s, θ) ∈ drawnFree w a b := by
  have hy0 : (0 : ℝ) < y := lt_of_lt_of_le (by norm_num) hy.1
  have hn : ‖(y : ℂ) * ringOffset s‖ = y := by
    rw [norm_mul, Complex.norm_real, norm_ringOffset, mul_one, Real.norm_of_nonneg hy0.le]
  refine add_mem_drawnFree (fun e => by rw [e, norm_zero] at hn; linarith) (by linarith [hy.2]) ?_
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl (by linarith [hy.2])))
  · exact Or.inr (Or.inr (Or.inr (by linarith [hy.2])))

/-- A lane reaches the rings. -/
theorem Icc_ring_subset : Icc (1 / 20 : ℝ) (1 / 4) ⊆ Icc (1 / 20) (1 / 2) :=
  Icc_subset_Icc_right (by norm_num)

/-- The ring about a clear strand, based on its lane. -/
def ringPath {k : Fin n} {θ : ℝ} (h : IsClearAt w a b k θ) {y : ℝ}
    (hy : y ∈ Icc (1 / 20 : ℝ) (1 / 4)) :
    Path (laneMap w a b k (lanePt θ y (Icc_ring_subset hy)))
      (laneMap w a b k (lanePt θ y (Icc_ring_subset hy))) where
  toFun s := ⟨_, ring_mem_drawnFree w a b h hy s⟩
  continuous_toFun := by unfold ringOffset; fun_prop
  source' := Subtype.ext (Prod.ext (by simp [laneMap, lanePt, ringOffset]) rfl)
  target' := Subtype.ext (Prod.ext (by
    show drawnPoint w k θ + (y : ℂ) * ringOffset 1 = _
    simp [laneMap, lanePt, ringOffset, Real.sin_two_pi, Real.cos_two_pi]) rfl)

/-- The degree of a ring moved to the base of its lane. -/
def ringValue {k : Fin n} {θ : ℝ} (h : IsClearAt w a b k θ) {y : ℝ}
    (hy : y ∈ Icc (1 / 20 : ℝ) (1 / 4)) : G :=
  lanePotential w a b ρ k (lanePt θ y (Icc_ring_subset hy)) *
    ρ.deg (ringPath w a b h hy) *
    (lanePotential w a b ρ k (lanePt θ y (Icc_ring_subset hy)))⁻¹

/-- **The rings of a clear stretch of a lane.** -/
theorem ringValue_eq {k : Fin n} {Θ : Set ℝ} (hΘ : Convex ℝ Θ)
    (hclear : ∀ θ ∈ Θ, IsClearAt w a b k θ) {θ θ' y y' : ℝ} (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ)
    (hy : y ∈ Icc (1 / 20 : ℝ) (1 / 4)) (hy' : y' ∈ Icc (1 / 20 : ℝ) (1 / 4)) :
    ringValue w a b ρ (hclear θ hθ) hy = ringValue w a b ρ (hclear θ' hθ') hy' := by
  have : ContractibleSpace (Θ ×ˢ Icc (1 / 20 : ℝ) (1 / 4) : Set (ℝ × ℝ)) :=
    (hΘ.prod (convex_Icc _ _)).contractibleSpace ⟨(θ, y), hθ, hy⟩
  let inc : C((Θ ×ˢ Icc (1 / 20 : ℝ) (1 / 4) : Set (ℝ × ℝ)), laneDomain) :=
    ⟨fun v => lanePt (v : ℝ × ℝ).1 (v : ℝ × ℝ).2 (Icc_ring_subset v.2.2), by
      unfold lanePt; fun_prop⟩
  let v₀ : (Θ ×ˢ Icc (1 / 20 : ℝ) (1 / 4) : Set (ℝ × ℝ)) := ⟨(θ, y), hθ, hy⟩
  let v₁ : (Θ ×ˢ Icc (1 / 20 : ℝ) (1 / 4) : Set (ℝ × ℝ)) := ⟨(θ', y'), hθ', hy'⟩
  have hpot : ∀ v, potential ρ ((laneMap w a b k).comp inc) v₀ v =
      (lanePotential w a b ρ k (inc v₀))⁻¹ * lanePotential w a b ρ k (inc v) := fun v =>
    deg_eq_potential ρ (laneMap w a b k) _ _
      ((PathConnectedSpace.somePath v₀ v).map inc.continuous) fun _ => rfl
  have key := conj_potential_eq ρ ((laneMap w a b k).comp inc) v₀
    ⟨fun v => ⟨_, ring_mem_drawnFree w a b (hclear _ v.1.2.1) v.1.2.2 (v.2 : ℝ)⟩, by
      have := continuous_drawnPoint w k
      unfold ringOffset
      fun_prop⟩
    (fun v => ringPath w a b (hclear _ v.2.1) v.2.2) (fun v t => rfl) v₀ v₁
  simp only [hpot] at key
  simp only [ringValue]
  calc _ = lanePotential w a b ρ k (inc v₀) *
        ((lanePotential w a b ρ k (inc v₀))⁻¹ * lanePotential w a b ρ k (inc v₀) *
          ρ.deg (ringPath w a b (hclear _ v₀.2.1) v₀.2.2) *
          ((lanePotential w a b ρ k (inc v₀))⁻¹ * lanePotential w a b ρ k (inc v₀))⁻¹) *
        (lanePotential w a b ρ k (inc v₀))⁻¹ := by
        simp only [inv_mul_cancel, inv_one, one_mul, mul_one]
        rfl
    _ = _ := by
        rw [key]
        simp only [mul_inv_rev, inv_inv]
        group
        rfl

/-! ### The pages beside the word -/

/-- The page at an angle where the cosine vanishes. -/
def pageAt {θ : ℝ} (h : Real.cos θ = 0) : C(page n, drawnFree w a b) :=
  ⟨fun p => ⟨((p : ℂ), θ), by
    refine ⟨?_, fun i e => ?_, Or.inl (by rw [h]; positivity)⟩
    · have h1 := Complex.re_le_norm ((p : ℂ) + 9)
      simp at h1
      linarith [p.2.1]
    · obtain ⟨l, hl⟩ := exists_drawnPoint_eq_natCast w i (θ := θ) h.ge
      have := p.2.2 l
      rw [show (p : ℂ) = (l.val : ℂ) from (show (p : ℂ) = drawnPoint w i θ from e).trans hl,
        sub_self, norm_zero] at this
      norm_num at this⟩, by fun_prop⟩

/-- The degrees on the page at an angle. -/
def pageDegree {θ : ℝ} (h : Real.cos θ = 0) : PathDegree (punctured n) G :=
  (ρ.comap (pageAt w a b h)).comap (toPage n)

/-- A path of the page has the degree of its place at the angle. -/
theorem pageDegree_deg {θ : ℝ} (h : Real.cos θ = 0) {u v : punctured n} (q : Path u v)
    (hq : ∀ t, (q t : ℂ) ∈ page n) {u' v' : drawnFree w a b} (q' : Path u' v')
    (he : ∀ t, (q' t : ℂ × ℝ) = ((q t : ℂ), θ)) :
    (pageDegree w a b ρ h).deg q = ρ.deg q' :=
  ρ.deg_eq_of_apply_eq _ q' fun t => Subtype.ext
    ((congrArg (fun p => (p, θ)) (toPage_of_mem (hq t))).trans (he t).symm)

include hview in
/-- The legs of a page. -/
theorem pageDegree_leg {θ : ℝ} (h : Real.cos θ = 0) (hθ : |θ| ≤ Real.pi / 2) (i : Fin n) :
    (pageDegree w a b ρ h).deg (leg i) =
      lowPotential w a b ρ (lowPt i θ (1 / 20) hθ ⟨le_rfl, by norm_num⟩) := by
  let p : Path (⟨(-I, θ), by simp [lowDomain, hθ]⟩ : lowDomain n)
      (lowPt i θ (1 / 20) hθ ⟨le_rfl, by norm_num⟩) :=
    ⟨⟨fun t => ⟨((leg i t : ℂ), θ), by
      have hm := leg_mem_page i t
      refine ⟨?_, ?_, hθ⟩
      · have h1 := Complex.re_le_norm ((leg i t : ℂ) + 9)
        simp at h1
        linarith [hm.1]
      · simp only [DefectTQFT.SurgeryHQFT.OpenBook.leg_apply]
        simp
        nlinarith [t.2.1, t.2.2]⟩, by fun_prop⟩,
      Subtype.ext (Prod.ext (congrArg Subtype.val (leg i).source) rfl),
      Subtype.ext (Prod.ext ((congrArg Subtype.val (leg i).target).trans
        (by simp [lowPt, overSlot]; ring)) rfl)⟩
  rw [pageDegree_deg w a b ρ h (leg i) (leg_mem_page i) (p.map (lowMap w a b).continuous)
      fun t => rfl, ← PathDegree.comap_deg, deg_comap_eq_potential ρ (lowMap w a b) (lowBase n),
    ← lowPotential, lowPotential_of_im_le w a b ρ hview _ (by simp), inv_one, one_mul]

include hper in
/-- The circles of a page are rings. -/
theorem pageDegree_circle {θ : ℝ} (h : Real.cos θ = 0) (hθ : |θ| ≤ Real.pi / 2) (k i : Fin n)
    (j : ℕ) (hi : (strandPerm w ^ j) k = i) (hc : IsClearAt w a b k (θ + j * (2 * Real.pi))) :
    (pageDegree w a b ρ h).deg (arcLeft i) * (pageDegree w a b ρ h).deg (arcRight i) =
      ρ.deg (ringPath w a b hc (y := 1 / 20) ⟨le_rfl, by norm_num⟩) := by
  set q := ringPath w a b hc (y := 1 / 20) ⟨le_rfl, by norm_num⟩ with hq
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  rw [← ρ.deg_subpath_zero_one q, ρ.deg_subpath q 0 half 1]
  have hstep : ∀ {u v : punctured n} (r : Path u v) (t₀ t₁ : unitInterval),
      (∀ t, (r t : ℂ) ∈ page n) →
      (∀ t : unitInterval, (r t : ℂ) = (i.val : ℂ) +
        ((1 / 20 : ℝ) : ℂ) * ringOffset ((1 - (t : ℝ)) * t₀ + (t : ℝ) * t₁)) →
      (pageDegree w a b ρ h).deg r = ρ.deg (q.subpath t₀ t₁) := by
    intro u v r t₀ t₁ hr he
    rw [show (pageDegree w a b ρ h).deg r =
      ρ.deg ((r.map (toPage n).continuous).map (pageAt w a b h).continuous) from rfl, ← hper j]
    refine ρ.deg_eq_of_apply_eq _ _ fun t => Subtype.ext ?_
    show ((toPage n (r t) : ℂ), θ + (j : ℤ) * (2 * Real.pi)) = _
    rw [toPage_of_mem (hr t), he t]
    refine Prod.ext ?_ (by simp [hq, Path.subpath, ringPath])
    simp only [hq, Path.subpath, ringPath]
    show _ = drawnPoint w k (θ + (j : ℝ) * (2 * Real.pi)) + _
    rw [← Int.cast_natCast j, Exact.drawnPoint_add_int_mul, zpow_natCast, hi,
      Exact.drawnPoint_of_abs_le w i hθ]
    rfl
  have hpage : ∀ o : ℂ, ‖o‖ = 1 / 20 → (i.val : ℂ) + o ∈ page n := fun o ho =>
    DefectTQFT.SurgeryHQFT.OpenBook.slot_add_mem_page i ho.ge (by linarith)
  have hoff : ∀ s : ℝ, arcOffset s = ((1 / 20 : ℝ) : ℂ) * ringOffset (s / 2) := fun s => by
    rw [arcOffset, ringOffset, show 2 * Real.pi * (s / 2) = Real.pi * s by ring]
    push_cast
    ring
  rw [hstep (arcLeft i) 0 half (fun t => hpage _ (DefectTQFT.SurgeryHQFT.OpenBook.norm_arcOffset t))
      fun t => ?_,
    hstep (arcRight i) half 1
      (fun t => hpage _ (DefectTQFT.SurgeryHQFT.OpenBook.norm_arcOffset _)) fun t => ?_]
  · show (i.val : ℂ) + arcOffset ((t : ℝ) + 1) = _
    rw [hoff, show
      (1 - (t : ℝ)) * (half : ℝ) + (t : ℝ) * ((1 : unitInterval) : ℝ) = ((t : ℝ) + 1) / 2 by
      simp [half]; ring]
  · show (i.val : ℂ) + arcOffset t = _
    rw [hoff, show (1 - (t : ℝ)) * ((0 : unitInterval) : ℝ) + (t : ℝ) * (half : ℝ) = (t : ℝ) / 2 by
      simp [half]; ring]

/-- The middle of a turn. -/
def slabMap : C(page n × unitInterval, drawnFree w a b) :=
  ⟨fun v => ⟨(turn w (w.length * (v.2 : ℝ)) (v.1 : ℂ), Real.pi / 2 + Real.pi * (v.2 : ℝ)), by
    refine ⟨?_, fun i e => ?_, Or.inl ?_⟩
    · show (turn w (w.length * (v.2 : ℝ)) (v.1 : ℂ)).re ≤ n
      have h1 := Complex.re_le_norm ((v.1 : ℂ) + 9)
      simp at h1
      have hre : (v.1 : ℂ).re ≤ n := by linarith [v.1.2.1]
      by_cases hb : (v.1 : ℂ) ∈ DefectTQFT.SurgeryHQFT.OpenBook.box n
      · linarith [((DefectTQFT.SurgeryHQFT.OpenBook.turn_mem_box_iff w
          (w.length * (v.2 : ℝ)) (v.1 : ℂ)).2 hb).2.1]
      · rwa [DefectTQFT.SurgeryHQFT.OpenBook.turn_of_notMem_box w _ hb]
    · have e' : turn w (w.length * (v.2 : ℝ)) (v.1 : ℂ) =
          drawnPoint w i (Real.pi / 2 + Real.pi * (v.2 : ℝ)) := e
      rw [drawnPoint_middle w i v.2.2, ← DefectTQFT.SurgeryHQFT.OpenBook.turn_natCast] at e'
      have := v.1.2.2 i
      rw [DefectTQFT.SurgeryHQFT.OpenBook.turn_injective w _ e', sub_self, norm_zero] at this
      norm_num at this
    · show Real.cos (Real.pi / 2 + Real.pi * (v.2 : ℝ)) < √2 / 2
      rw [add_comm, Real.cos_add_pi_div_two]
      have := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le v.2.2.1)
        (mul_le_of_le_one_right Real.pi_pos.le v.2.2.2)
      have h2 : (0 : ℝ) < √2 / 2 := by positivity
      linarith⟩, by
    have := DefectTQFT.SurgeryHQFT.OpenBook.continuous_turn w
    exact (((this.comp
      (f := fun v : page n × unitInterval => ((v.1 : ℂ), (w.length : ℝ) * (v.2 : ℝ)))
      (by fun_prop))).prodMk (by fun_prop)).subtype_mk _⟩

/-- The cosine vanishes a quarter turn on either side. -/
theorem cos_neg_pi_div_two : Real.cos (-(Real.pi / 2)) = 0 := by simp

include hview hper in
/-- The legs carried through the word. -/
theorem pageDegree_monodromy_leg (k i : Fin n) (j : ℕ) (hi : (strandPerm w ^ j) k = i) :
    ((pageDegree w a b ρ cos_neg_pi_div_two).comap (monodromyMap w)).deg (leg i) =
      laneJoint w a b ρ k j * lanePotential w a b ρ k
        (lanePt (-(Real.pi / 2) + (j + 1 : ℕ) * (2 * Real.pi)) (1 / 20) ⟨le_rfl, by norm_num⟩) := by
  have hy : (1 / 20 : ℝ) ∈ Icc (1 / 20 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  have hhalf : |Real.pi / 2| ≤ Real.pi / 2 := by rw [abs_of_pos (by positivity)]
  let pt : ∀ t : unitInterval, page n := fun t => ⟨leg i t, leg_mem_page i t⟩
  let bot : Path (slabMap w a b (pt 0, 0)) (slabMap w a b (pt 1, 0)) :=
    ⟨⟨fun t => slabMap w a b (pt t, 0), by fun_prop⟩, rfl, rfl⟩
  let col : ∀ t : unitInterval, Path (slabMap w a b (pt t, 0)) (slabMap w a b (pt t, 1)) := fun t =>
    ⟨⟨fun s => slabMap w a b (pt t, s), by fun_prop⟩, rfl, rfl⟩
  let top : Path (slabMap w a b (pt 0, 1)) (slabMap w a b (pt 1, 1)) :=
    ⟨⟨fun t => slabMap w a b (pt t, 1), by fun_prop⟩, rfl, rfl⟩
  have key := ρ.deg_square ((slabMap w a b).comp ⟨fun v => (pt v.1, v.2), by fun_prop⟩) bot (col 1)
    (col 0) top (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  have hbot : ρ.deg bot =
      lowPotential w a b ρ (lowPt i (Real.pi / 2) (1 / 20) hhalf hy) := by
    rw [← pageDegree_leg w a b ρ hview Real.cos_pi_div_two hhalf i]
    refine (pageDegree_deg w a b ρ Real.cos_pi_div_two (leg i) (leg_mem_page i) bot
      fun t => ?_).symm
    show (turn w (w.length * ((0 : unitInterval) : ℝ)) (leg i t : ℂ),
      Real.pi / 2 + Real.pi * ((0 : unitInterval) : ℝ)) = _
    simp [DefectTQFT.SurgeryHQFT.OpenBook.turn_zero]
  have hcol0 : ρ.deg (col 0) = 1 := hview _ fun s => by
    show (turn w (w.length * (s : ℝ)) (leg i 0 : ℂ)).im ≤ -1
    rw [show (leg i 0 : ℂ) = -I from congrArg Subtype.val (leg i).source,
      DefectTQFT.SurgeryHQFT.OpenBook.turn_of_notMem_box w _ fun hb => by
        have := hb.2.2
        simp at this]
    simp
  have hcol1 : ρ.deg (col 1) =
      (lanePotential w a b ρ k (lanePt (Real.pi / 2 + j * (2 * Real.pi)) (1 / 20) hy))⁻¹ *
        lanePotential w a b ρ k
          (lanePt (-(Real.pi / 2) + (j + 1 : ℕ) * (2 * Real.pi)) (1 / 20) hy) := by
    let p : Path (lanePt (Real.pi / 2 + j * (2 * Real.pi)) (1 / 20) hy)
        (lanePt (-(Real.pi / 2) + (j + 1 : ℕ) * (2 * Real.pi)) (1 / 20) hy) :=
      ⟨⟨fun s => lanePt (Real.pi / 2 + Real.pi * (s : ℝ) + j * (2 * Real.pi)) (1 / 20) hy, by
        unfold lanePt; fun_prop⟩, by simp [lanePt], by simp [lanePt]; ring⟩
    rw [← hper j (col 1), lanePotential, ← deg_comap_eq_potential ρ (laneMap w a b k) _ p,
      PathDegree.comap_deg]
    refine ρ.deg_eq_of_apply_eq _ _ fun s => Subtype.ext ?_
    show (turn w (w.length * (s : ℝ)) (leg i 1 : ℂ),
      Real.pi / 2 + Real.pi * (s : ℝ) + (j : ℤ) * (2 * Real.pi)) = _
    refine Prod.ext ?_ rfl
    show _ = drawnPoint w k (Real.pi / 2 + Real.pi * (s : ℝ) + (j : ℝ) * (2 * Real.pi)) + _
    have e := Exact.drawnPoint_add_int_mul w k (Real.pi / 2 + Real.pi * (s : ℝ)) (j : ℤ)
    rw [Int.cast_natCast, zpow_natCast, hi] at e
    rw [e, drawnPoint_middle w i s.2, Path.target]
    show turn w _ ((i.val : ℂ) + ((-1 / 20 : ℝ) : ℂ) * I) = _
    rw [DefectTQFT.SurgeryHQFT.OpenBook.turn_near w i _ (by
      rw [norm_mul, Complex.norm_real, Complex.norm_I]; norm_num),
      show (-1 / 20 : ℝ) = -(1 / 20) by ring]
    rfl
  have htop : ((pageDegree w a b ρ cos_neg_pi_div_two).comap (monodromyMap w)).deg (leg i) =
      ρ.deg top := by
    rw [PathDegree.comap_deg, show (pageDegree w a b ρ cos_neg_pi_div_two).deg
        ((leg i).map (monodromyMap w).continuous) =
      ρ.deg ((((leg i).map (monodromyMap w).continuous).map (toPage n).continuous).map
        (pageAt w a b cos_neg_pi_div_two).continuous) from rfl, ← hper 1]
    refine ρ.deg_eq_of_apply_eq _ _ fun t => Subtype.ext ?_
    show ((toPage n (monodromyMap w (leg i t)) : ℂ), 
      -(Real.pi / 2) + ((1 : ℤ) : ℝ) * (2 * Real.pi)) =
      (turn w (w.length * ((1 : unitInterval) : ℝ)) (leg i t : ℂ),
        Real.pi / 2 + Real.pi * ((1 : unitInterval) : ℝ))
    rw [toPage_of_mem (monodromy_mem_page_iff.2 (leg_mem_page i t) :
      (monodromyMap w (leg i t) : ℂ) ∈ page n)]
    refine Prod.ext ?_ (by simp; ring)
    simp [DefectTQFT.SurgeryHQFT.OpenBook.coe_monodromyMap]
  rw [hbot, hcol0, one_mul, hcol1] at key
  rw [htop, ← key, ← lowPotential_mul_inv_lanePotential w a b ρ hper k i j hi hhalf hy]
  group

/-- One more turn of a strand. -/
theorem strandPerm_pow_succ_apply {k i : Fin n} {j : ℕ} (h : (strandPerm w ^ j) k = i) :
    (strandPerm w ^ (j + 1)) k = strandPerm w i := by
  rw [pow_succ', Equiv.Perm.mul_apply, h]

include hview hper in
/-- **The labels follow the word.** -/
theorem wordRow_lanes {ι : Type} (d : ι → G) (root : Fin n → Fin n) (idx : Fin n → ℕ)
    (hroot : ∀ i, (strandPerm w ^ idx i) (root i) = i) (cst : Fin n → G) (lab : Fin n → ι)
    (hclear : ∀ i, IsClearAt w a b (root i) (-(Real.pi / 2) + (idx i + 1 : ℕ) * (2 * Real.pi)))
    (hring : ∀ i, ringValue w a b ρ (hclear i) (y := 1 / 20) ⟨le_rfl, by norm_num⟩ =
      cst i * d (lab i) * (cst i)⁻¹) :
    wordRow d w (List.ofFn fun i =>
        (laneJoint w a b ρ (root ((strandPerm w).symm i)) (idx ((strandPerm w).symm i) + 1) *
          cst ((strandPerm w).symm i), lab ((strandPerm w).symm i))) =
      List.ofFn fun i => (laneJoint w a b ρ (root i) (idx i) * cst i, lab i) := by
  set π := strandPerm w
  set β := pageDegree w a b ρ cos_neg_pi_div_two
  have hy : (1 / 20 : ℝ) ∈ Icc (1 / 20 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  have hhalf : |(-(Real.pi / 2))| ≤ Real.pi / 2 := by rw [abs_neg, abs_of_pos (by positivity)]
  let L : Fin n → G := fun i => lanePotential w a b ρ (root i)
    (lanePt (-(Real.pi / 2) + (idx i + 1 : ℕ) * (2 * Real.pi)) (1 / 20) hy)
  let z : Fin n → G := fun i => (L (π.symm i))⁻¹ * cst (π.symm i)
  have hsucc : ∀ i, (π ^ (idx (π.symm i) + 1)) (root (π.symm i)) = i := fun i => by
    rw [strandPerm_pow_succ_apply w (hroot _), Equiv.apply_symm_apply]
  have hz : ∀ i, z i * d (lab (π.symm i)) * (z i)⁻¹ =
      β.deg (arcLeft i) * β.deg (arcRight i) := fun i => by
    rw [pageDegree_circle w a b ρ hper cos_neg_pi_div_two hhalf (root (π.symm i)) i _ (hsucc i)
      (hclear _)]
    have e : L (π.symm i) * ρ.deg _ * (L (π.symm i))⁻¹ = _ := hring (π.symm i)
    calc z i * d (lab (π.symm i)) * (z i)⁻¹ = (L (π.symm i))⁻¹ *
          (cst (π.symm i) * d (lab (π.symm i)) * (cst (π.symm i))⁻¹) * L (π.symm i) := by
          simp only [z]; group
      _ = _ := by rw [← e]; group
  have hrow := wordRow_legRow β (fun i => β.deg (arcLeft i) * β.deg (arcRight i)) id w fun _ => rfl
  have hmap := wordRow_map d (fun i => β.deg (arcLeft i) * β.deg (arcRight i)) z
    (fun i => lab (π.symm i)) hz w (legRow β id)
  rw [hrow, legRow, legRow, List.map_ofFn, List.map_ofFn] at hmap
  refine ((congrArg (wordRow d w) ?_).trans hmap).trans ?_
  · refine congrArg List.ofFn (funext fun i => Prod.ext ?_ rfl)
    show _ = β.deg (leg i) * z i
    rw [pageDegree_leg w a b ρ hview cos_neg_pi_div_two hhalf i,
      ← lowPotential_mul_inv_lanePotential w a b ρ hper (root (π.symm i)) i _ (hsucc i) hhalf hy]
    simp only [z, L]
    group
  · refine congrArg List.ofFn (funext fun i => Prod.ext ?_ ?_)
    · show ((β.comap (monodromyMap w)).deg (leg i)) * z (π i) = _
      rw [pageDegree_monodromy_leg w a b ρ hview hper (root i) i (idx i) (hroot i)]
      simp only [z, L, Equiv.symm_apply_apply]
      group
    · simp [π]

include hview hper in
/-- **The labels are read on the meridians.** -/
theorem deg_slotPath_lanes {ι : Type} (d : ι → G) (k i : Fin n) (j : ℕ)
    (hi : (strandPerm w ^ j) k = i) (c : G) (l : ι)
    (hclear : IsClearAt w a b k (Real.pi / 2 + j * (2 * Real.pi)))
    (hring : ringValue w a b ρ hclear (y := 1 / 20) ⟨le_rfl, by norm_num⟩ = c * d l * c⁻¹) :
    (pageDegree w a b ρ Real.cos_pi_div_two).deg (slotPath i (1 / 4) (by norm_num) le_rfl) =
      strandDegree d (laneJoint w a b ρ k j * c, l) := by
  have hy : (1 / 20 : ℝ) ∈ Icc (1 / 20 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  have hhalf : |Real.pi / 2| ≤ Real.pi / 2 := by rw [abs_of_pos (by positivity)]
  rw [deg_slotPath, pageDegree_circle w a b ρ hper Real.cos_pi_div_two hhalf k i j hi hclear,
    pageDegree_leg w a b ρ hview Real.cos_pi_div_two hhalf i,
    ← lowPotential_mul_inv_lanePotential w a b ρ hper k i j hi hhalf hy]
  have e : lanePotential w a b ρ k (lanePt (Real.pi / 2 + j * (2 * Real.pi)) (1 / 20) hy) *
      ρ.deg _ * (lanePotential w a b ρ k (lanePt (Real.pi / 2 + j * (2 * Real.pi)) (1 / 20) hy))⁻¹ =
      c * d l * c⁻¹ := hring
  simp only [strandDegree]
  set P := lowPotential w a b ρ (lowPt i (Real.pi / 2) (1 / 20) hhalf hy)
  set S := lanePotential w a b ρ k (lanePt (Real.pi / 2 + j * (2 * Real.pi)) (1 / 20) hy)
  set R := ρ.deg (ringPath w a b hclear (y := 1 / 20) ⟨le_rfl, by norm_num⟩)
  calc P * R * P⁻¹ = P * S⁻¹ * (S * R * S⁻¹) * (P * S⁻¹)⁻¹ := by group
    _ = _ := by rw [e]; group

end FieldTheoryResults.SurgeryHQFT

end
