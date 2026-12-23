import Canon.Lemmas.BordismPresentation.StringNet.Cells.RimPath
import Canon.Lemmas.BordismPresentation.StringNet.Cells.RimOrder
import Canon.Lemmas.BordismPresentation.StringNet.Closed.LoopUniqueShift

/-!
# Polygonal loops that are radial about the centre

A polygon with corners on given rays from the centre of the square, the rim straight between
consecutive rays, is radial about the centre.

## Main definitions and results

* `BordismPresentation.StringNets.nodePath`: the path through given points at given times.
* `BordismPresentation.StringNets.IsRimTimes`: times between which the rim is straight.
* `BordismPresentation.StringNets.radialNode`: a point on the ray at a time.
* `BordismPresentation.StringNets.injOn_radialPath`: the radial polygon is simple.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s

section Path

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The function which rises straight from `0` to `1` between two times. -/
noncomputable def ramp (a b x : ℝ) : ℝ :=
  max 0 (min 1 ((x - a) / (b - a)))

theorem ramp_of_le {a b x : ℝ} (hab : a < b) (hx : x ≤ a) : ramp a b x = 0 := by
  have : (x - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [ramp, min_eq_right (by linarith), max_eq_left this]

theorem ramp_of_ge {a b x : ℝ} (hab : a < b) (hx : b ≤ x) : ramp a b x = 1 := by
  have : 1 ≤ (x - a) / (b - a) := (one_le_div (by linarith)).2 (by linarith)
  rw [ramp, min_eq_left this, max_eq_right zero_le_one]

theorem ramp_of_mem {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) :
    ramp a b x = (x - a) / (b - a) := by
  rw [ramp, min_eq_right ((div_le_one (by linarith)).2 (by linarith [hx.2])),
    max_eq_right (div_nonneg (by linarith [hx.1]) (by linarith))]

/-- The path through the points `q i` at the times `t i`, straight in between. -/
noncomputable def nodePath (N : ℕ) (t : ℕ → ℝ) (q : ℕ → E) (x : ℝ) : E :=
  q 0 + ∑ i ∈ Finset.range N, ramp (t i) (t (i + 1)) x • (q (i + 1) - q i)

/-- Increasing times from `0` to `1`. -/
structure IsNodeTimes (N : ℕ) (t : ℕ → ℝ) : Prop where
  zero : t 0 = 0
  last : t N = 1
  lt : ∀ i < N, t i < t (i + 1)

variable {N : ℕ} {t : ℕ → ℝ}

theorem IsNodeTimes.mono (h : IsNodeTimes N t) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    t i ≤ t j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h.lt j (by omega)).le

theorem IsNodeTimes.mem_Icc (h : IsNodeTimes N t) {i : ℕ} (hi : i ≤ N) : t i ∈ Icc (0 : ℝ) 1 :=
  ⟨h.zero ▸ h.mono (Nat.zero_le i) hi, h.last ▸ h.mono hi le_rfl⟩

theorem IsNodeTimes.pos (h : IsNodeTimes N t) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact absurd (h.zero.symm.trans h.last) zero_ne_one
  · exact hN

/-- Every time is in an interval, before its end unless it is the last time. -/
theorem IsNodeTimes.exists_interval (h : IsNodeTimes N t) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ k < N, x ∈ Icc (t k) (t (k + 1)) ∧ (x < 1 → x < t (k + 1)) := by
  rcases hx.2.eq_or_lt with rfl | hlt
  · have hN := h.pos
    refine ⟨N - 1, by omega, ?_, fun h => absurd h (lt_irrefl _)⟩
    rw [show N - 1 + 1 = N by omega, h.last]
    exact ⟨(h.mem_Icc (by omega)).2, le_rfl⟩
  classical
  have hex : ∃ i, N ≤ i ∨ x < t i := ⟨N, .inl le_rfl⟩
  have hspec := Nat.find_spec hex
  have hle : Nat.find hex ≤ N := Nat.find_min' hex (.inl le_rfl)
  have hxlt : x < t (Nat.find hex) := by
    rcases hspec with hN | hlt'
    · rw [le_antisymm hle hN, h.last]
      exact hlt
    · exact hlt'
  have hpos : Nat.find hex ≠ 0 := fun e => by
    rw [e, h.zero] at hxlt
    exact absurd hxlt hx.1.not_gt
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  rw [hk] at hle hxlt
  have hmin := Nat.find_min hex (show k < Nat.find hex by omega)
  push Not at hmin
  exact ⟨k, by omega, ⟨hmin.2, hxlt.le⟩, fun _ => hxlt⟩

/-- Between two of the times the path is straight. -/
theorem nodePath_eq (h : IsNodeTimes N t) (q : ℕ → E) {k : ℕ} (hk : k < N) {x : ℝ}
    (hx : x ∈ Icc (t k) (t (k + 1))) :
    nodePath N t q x = q k + ((x - t k) / (t (k + 1) - t k)) • (q (k + 1) - q k) := by
  have h1 : ∀ i ∈ Finset.range k, ramp (t i) (t (i + 1)) x • (q (i + 1) - q i) = q (i + 1) - q i :=
    fun i hi => by
      rw [Finset.mem_range] at hi
      rw [ramp_of_ge (h.lt i (by omega)) ((h.mono hi hk.le).trans hx.1), one_smul]
  have h2 : ∀ i ∈ Finset.range N, i ∉ Finset.range (k + 1) →
      ramp (t i) (t (i + 1)) x • (q (i + 1) - q i) = 0 := fun i hi hi' => by
    rw [Finset.mem_range] at hi hi'
    rw [ramp_of_le (h.lt i hi) (hx.2.trans (h.mono (by omega) hi.le)), zero_smul]
  rw [nodePath, ← Finset.sum_subset (Finset.range_mono (show k + 1 ≤ N by omega)) h2,
    Finset.sum_range_succ, Finset.sum_congr rfl h1, Finset.sum_range_sub,
    ramp_of_mem (h.lt k hk) hx]
  abel

/-- The path is at each point at its time. -/
theorem nodePath_node (h : IsNodeTimes N t) (q : ℕ → E) {i : ℕ} (hi : i ≤ N) :
    nodePath N t q (t i) = q i := by
  rcases hi.eq_or_lt with rfl | hlt
  · have hN := h.pos
    have := h.lt (i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at this
    rw [nodePath_eq h q (k := i - 1) (by omega)
      (by rw [show i - 1 + 1 = i by omega]; exact right_mem_Icc.2 (h.mono (by omega) le_rfl)),
      show i - 1 + 1 = i by omega, div_self (sub_ne_zero.2 this.ne'), one_smul, add_sub_cancel]
  · rw [nodePath_eq h q hlt (left_mem_Icc.2 (h.lt i hlt).le), sub_self, zero_div, zero_smul,
      add_zero]

theorem continuous_nodePath (q : ℕ → E) : Continuous (nodePath N t q) := by
  unfold nodePath ramp
  fun_prop

end Path

section Disc

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}
  {N : ℕ} {t : ℕ → ℝ}

/-- A polygon in a disc is a piecewise-linear path. -/
theorem isPLPath_nodePath (hd : IsEmbeddedDisc σ U h) (ht : IsNodeTimes N t) {q : ℕ → ℂ}
    (hq : ∀ i ≤ N, q i ∈ unitSquare) : IsPLPath (h ∘ nodePath N t q) := by
  have piece : ∀ k < N, PL.IsPLMap 𝓘(ℝ, ℂ)
      ((Icc (t k) (t (k + 1))).domRestrict (h ∘ nodePath N t q)) := fun k hk => by
    have hΔ : 0 < t (k + 1) - t k := sub_pos.2 (ht.lt k hk)
    have hA : MapsTo (lineAffine (t (k + 1) - t k)⁻¹ (-(t k / (t (k + 1) - t k))))
        (Icc (t k) (t (k + 1))) (Icc 0 1) := fun x hx => by
      rw [lineAffine_apply, show (t (k + 1) - t k)⁻¹ * x + -(t k / (t (k + 1) - t k)) =
        (x - t k) / (t (k + 1) - t k) by field_simp; ring]
      exact ⟨div_nonneg (by linarith [hx.1]) hΔ.le, (div_le_one hΔ).2 (by linarith [hx.2])⟩
    refine isPLMap_congr (isPLMap_segment hd (isPiece_unitSquare.convex.segment_subset
      (hq k hk.le) (hq (k + 1) hk)) _ hA) fun x hx => ?_
    simp only [comp_apply, nodePath_eq ht q hk hx, lineAffine_apply, Complex.real_smul]
    congr 1
    push_cast
    have : ((t (k + 1) : ℂ) - t k) ≠ 0 := by exact_mod_cast hΔ.ne'
    field_simp
    ring
  have main : ∀ k, 1 ≤ k → k ≤ N →
      PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc 0 (t k)).domRestrict (h ∘ nodePath N t q)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro h1
      have := piece 0 (by omega)
      rwa [ht.zero] at this
    | succ k hk ih =>
      intro h1
      rw [← Icc_union_Icc_eq_Icc (ht.mem_Icc (show k ≤ N by omega)).1
        (ht.lt k (by omega)).le]
      exact isPLMap_union isClosed_Icc isClosed_Icc (ih (by omega)) (piece k (by omega))
  have := main N ht.pos le_rfl
  rwa [ht.last] at this

end Disc

section Rim

/-- The rim on the quarters. -/
theorem rim_quarters (x : ℝ) : (x ≤ 1 / 4 → rim x = ⟨4 * x, 0⟩) ∧
    (1 / 4 ≤ x → x ≤ 1 / 2 → rim x = ⟨1, 4 * x - 1⟩) ∧
    (1 / 2 ≤ x → x ≤ 3 / 4 → rim x = ⟨3 - 4 * x, 1⟩) ∧
    (3 / 4 ≤ x → rim x = ⟨0, 4 - 4 * x⟩) := by
  refine ⟨fun h => by rw [rim, if_pos h], fun h h' => ?_, fun h h' => ?_, fun h => ?_⟩ <;>
    simp only [rim] <;> split_ifs <;> apply Complex.ext <;> simp <;> linarith

/-- The rim is straight between times with no corner strictly between them. -/
theorem rim_combination {a b : ℝ} (hab : a ≤ b)
    (hno : ∀ q ∈ ({1 / 4, 1 / 2, 3 / 4} : Set ℝ), q ∉ Ioo a b) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    rim ((1 - u) * a + u * b) = (1 - u) • rim a + u • rim b := by
  have hx : (1 - u) * a + u * b ∈ Icc a b := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have key : ∀ q ∈ ({1 / 4, 1 / 2, 3 / 4} : Set ℝ), b ≤ q ∨ q ≤ a := fun q hq =>
    (le_or_gt b q).imp_right fun h => not_lt.1 fun h' => hno q hq ⟨h', h⟩
  obtain ⟨f₁, f₂, f₃, f₄⟩ := rim_quarters ((1 - u) * a + u * b)
  obtain ⟨a₁, a₂, a₃, a₄⟩ := rim_quarters a
  obtain ⟨b₁, b₂, b₃, b₄⟩ := rim_quarters b
  rcases key (1 / 4) (by simp) with h1 | h1
  · rw [f₁ (by linarith [hx.2]), a₁ (by linarith), b₁ (by linarith)]
    apply Complex.ext <;> simp; ring
  rcases key (1 / 2) (by simp) with h2 | h2
  · rw [f₂ (by linarith [hx.1]) (by linarith [hx.2]), a₂ h1 (by linarith),
      b₂ (by linarith) (by linarith)]
    apply Complex.ext <;> simp; ring
  rcases key (3 / 4) (by simp) with h3 | h3
  · rw [f₃ (by linarith [hx.1]) (by linarith [hx.2]), a₃ h2 (by linarith),
      b₃ (by linarith) (by linarith)]
    apply Complex.ext <;> simp; ring
  · rw [f₄ (by linarith [hx.1]), a₄ h3, b₄ (by linarith)]
    apply Complex.ext <;> simp; ring

/-- The rim keeps half a side away from the centre and is within one side of it. -/
theorem norm_rim_sub_centre {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 / 2 ≤ ‖rim t - squareCentre‖ ∧ ‖rim t - squareCentre‖ ≤ 1 := by
  obtain ⟨⟨⟨a1, a2⟩, b1, b2⟩, hno⟩ := rim_mem ht
  have hre : (rim t - squareCentre).re = (rim t).re - 1 / 2 := by simp [squareCentre]
  have him : (rim t - squareCentre).im = (rim t).im - 1 / 2 := by simp [squareCentre]
  constructor
  · have hside : (rim t).re = 0 ∨ (rim t).re = 1 ∨ (rim t).im = 0 ∨ (rim t).im = 1 := by
      by_contra hc
      simp only [not_or] at hc
      exact hno ⟨⟨a1.lt_of_ne' hc.1, a2.lt_of_ne hc.2.1⟩,
        b1.lt_of_ne' hc.2.2.1, b2.lt_of_ne hc.2.2.2⟩
    rcases hside with e | e | e | e
    · exact le_trans (by rw [hre, e]; norm_num) (Complex.abs_re_le_norm _)
    · exact le_trans (by rw [hre, e]; norm_num) (Complex.abs_re_le_norm _)
    · exact le_trans (by rw [him, e]; norm_num) (Complex.abs_im_le_norm _)
    · exact le_trans (by rw [him, e]; norm_num) (Complex.abs_im_le_norm _)
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [hre, him]
    have h1 : |(rim t).re - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : |(rim t).im - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith

/-- A point is on one ray of the rim only, at one distance. -/
theorem rim_ray_inj {ρ ρ' θ θ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') (hθ : θ ∈ Ico (0 : ℝ) 1)
    (hθ' : θ' ∈ Ico (0 : ℝ) 1)
    (h : ρ • (rim θ - squareCentre) = ρ' • (rim θ' - squareCentre)) : θ = θ' ∧ ρ = ρ' := by
  have hray : SameRay ℝ (rim θ - squareCentre) (rim θ' - squareCentre) :=
    (SameRay.sameRay_pos_smul_right _ hρ).trans
      (h ▸ SameRay.sameRay_pos_smul_left _ hρ') fun e =>
        .inl ((smul_eq_zero.1 e).resolve_left hρ.ne')
  have e := rim_injOn hθ hθ' (eq_of_sameRay isPiece_unitSquare.convex squareCentre_mem_interior
    (rim_mem_frontier (Ico_subset_Icc_self hθ)) (rim_mem_frontier (Ico_subset_Icc_self hθ')) hray)
  subst e
  refine ⟨rfl, smul_left_injective ℝ (fun e => ?_) h⟩
  have := (norm_rim_sub_centre (Ico_subset_Icc_self hθ)).1
  rw [e, norm_zero] at this
  linarith

/-- The point on the ray to the rim at the time `t i`, at the distance `r i`. -/
noncomputable def radialNode (t r : ℕ → ℝ) (i : ℕ) : ℂ :=
  squareCentre + r i • (rim (t i) - squareCentre)

/-- Times from `0` to `1` with the middle among them between which the rim is straight. -/
structure IsRimTimes (N : ℕ) (t : ℕ → ℝ) : Prop extends IsNodeTimes N t where
  straight : ∀ k < N, ∀ u ∈ Icc (0 : ℝ) 1,
    rim ((1 - u) * t k + u * t (k + 1)) = (1 - u) • rim (t k) + u • rim (t (k + 1))
  half : ∃ i ≤ N, t i = 1 / 2

variable {N : ℕ} {t r : ℕ → ℝ}

theorem radialNode_mem (ht : IsNodeTimes N t) {i : ℕ} (hi : i ≤ N) (hr : r i ∈ Icc (0 : ℝ) 1) :
    radialNode t r i ∈ unitSquare :=
  isPiece_unitSquare.convex.add_smul_sub_mem (interior_subset squareCentre_mem_interior)
    (rim_mem (ht.mem_Icc hi)).1 hr

/-- A radial polygon at a time: the ray and the distance. -/
theorem radialPath_eq (ht : IsRimTimes N t) (r : ℕ → ℝ) {k : ℕ} (hk : k < N) {x : ℝ}
    (hx : x ∈ Icc (t k) (t (k + 1))) (hr : 0 < r k) (hr' : 0 < r (k + 1)) :
    ∃ u ρ w : ℝ, u = (x - t k) / (t (k + 1) - t k) ∧ u ∈ Icc (0 : ℝ) 1 ∧
      ρ = (1 - u) * r k + u * r (k + 1) ∧ 0 < ρ ∧ w = u * r (k + 1) / ρ ∧ w ∈ Icc (0 : ℝ) 1 ∧
      nodePath N t (radialNode t r) x =
        squareCentre + ρ • (rim ((1 - w) * t k + w * t (k + 1)) - squareCentre) := by
  set u := (x - t k) / (t (k + 1) - t k) with hu
  have hΔ : 0 < t (k + 1) - t k := sub_pos.2 (ht.lt k hk)
  have huI : u ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hx.1]) hΔ.le, (div_le_one hΔ).2 (by linarith [hx.2])⟩
  set ρ := (1 - u) * r k + u * r (k + 1) with hρdef
  have hρ : 0 < ρ := by
    rcases huI.1.eq_or_lt with e | e
    · rw [hρdef, ← e]; linarith
    · nlinarith [mul_pos e hr', mul_nonneg (sub_nonneg.2 huI.2) hr.le]
  have hw : u * r (k + 1) / ρ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (mul_nonneg huI.1 hr'.le) hρ.le, (div_le_one hρ).2
      (by nlinarith [mul_nonneg (sub_nonneg.2 huI.2) hr.le])⟩
  refine ⟨u, ρ, _, rfl, huI, rfl, hρ, rfl, hw, ?_⟩
  rw [nodePath_eq ht.toIsNodeTimes _ hk hx, ← hu, ht.straight k hk _ hw]
  set w := u * r (k + 1) / ρ with hwdef
  have hwρ : ρ * w = u * r (k + 1) := by rw [hwdef]; field_simp
  have hwρ' : ρ * (1 - w) = (1 - u) * r k := by rw [mul_sub, mul_one, hwρ, hρdef]; ring
  simp only [radialNode]
  calc _ = squareCentre + ((1 - u) * r k) • (rim (t k) - squareCentre) +
        (u * r (k + 1)) • (rim (t (k + 1)) - squareCentre) := by module
    _ = squareCentre + (ρ * (1 - w)) • (rim (t k) - squareCentre) +
        (ρ * w) • (rim (t (k + 1)) - squareCentre) := by rw [hwρ, hwρ']
    _ = _ := by module

/-- With one distance the radial polygon is the rim shrunk. -/
theorem radialPath_const (ht : IsRimTimes N t) {R : ℝ} (hR : 0 < R) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    nodePath N t (radialNode t fun _ => R) x = squareCentre + R • (rim x - squareCentre) := by
  obtain ⟨k, hk, hxk, -⟩ := ht.exists_interval hx
  obtain ⟨u, ρ, w, hu, -, hρ, -, hw, -, e⟩ := radialPath_eq ht (fun _ => R) hk hxk hR hR
  have hρR : ρ = R := by rw [hρ]; ring
  rw [e, hρR, hw, hρR, mul_div_assoc, div_self hR.ne', mul_one, hu]
  have hΔ : 0 < t (k + 1) - t k := sub_pos.2 (ht.lt k hk)
  congr 4
  field_simp
  ring

/-- **A radial polygon is simple.** -/
theorem injOn_radialPath (ht : IsRimTimes N t) (hr : ∀ i ≤ N, 0 < r i) :
    InjOn (nodePath N t (radialNode t r)) (Ico 0 1) := by
  have key : ∀ x ∈ Ico (0 : ℝ) 1, ∃ k < N, ∃ u ρ w : ℝ, x = (1 - u) * t k + u * t (k + 1) ∧
      ρ = (1 - u) * r k + u * r (k + 1) ∧ 0 < ρ ∧ w = u * r (k + 1) / ρ ∧
      (1 - w) * t k + w * t (k + 1) ∈ Ico (t k) (t (k + 1)) ∧
      nodePath N t (radialNode t r) x =
        squareCentre + ρ • (rim ((1 - w) * t k + w * t (k + 1)) - squareCentre) := by
    intro x hx
    obtain ⟨k, hk, hxk, hlt⟩ := ht.exists_interval (Ico_subset_Icc_self hx)
    obtain ⟨u, ρ, w, hu, huI, hρ, hρ0, hw, hwI, e⟩ :=
      radialPath_eq ht r hk hxk (hr k hk.le) (hr (k + 1) hk)
    have hΔ : 0 < t (k + 1) - t k := sub_pos.2 (ht.lt k hk)
    have hu1 : u < 1 := by
      rw [hu, div_lt_one hΔ]
      linarith [hlt hx.2]
    have hw1 : w < 1 := by
      rw [hw, div_lt_one hρ0, hρ]
      nlinarith [mul_pos (sub_pos.2 hu1) (hr k hk.le)]
    refine ⟨k, hk, u, ρ, w, ?_, hρ, hρ0, hw, ⟨?_, ?_⟩, e⟩
    · rw [hu]; field_simp; ring
    · nlinarith [hwI.1]
    · nlinarith
  intro x hx y hy hxy
  obtain ⟨k, hk, u, ρ, w, ex, hρ, hρ0, hw, hθ, e⟩ := key x hx
  obtain ⟨k', hk', u', ρ', w', ey, hρ', hρ0', hw', hθ', e'⟩ := key y hy
  rw [e, e', add_right_inj] at hxy
  obtain ⟨eθ, eρ⟩ := rim_ray_inj hρ0 hρ0'
    ⟨(ht.mem_Icc hk.le).1.trans hθ.1, hθ.2.trans_le (ht.mem_Icc hk).2⟩
    ⟨(ht.mem_Icc hk'.le).1.trans hθ'.1, hθ'.2.trans_le (ht.mem_Icc hk').2⟩ hxy
  have hkk : k = k' := by
    rcases lt_trichotomy k k' with h | h | h
    · exact absurd eθ (hθ.2.trans_le ((ht.mono h hk'.le).trans hθ'.1)).ne
    · exact h
    · exact absurd eθ (hθ'.2.trans_le ((ht.mono h hk.le).trans hθ.1)).ne'
  subst hkk
  have hΔ : 0 < t (k + 1) - t k := sub_pos.2 (ht.lt k hk)
  have hwe : w = w' := mul_right_cancel₀ hΔ.ne' (by linarith : w * (t (k + 1) - t k) =
    w' * (t (k + 1) - t k))
  rw [hw, hw', ← eρ, div_left_inj' hρ0.ne'] at hwe
  rw [ex, ey, mul_right_cancel₀ (hr (k + 1) hk).ne' hwe]

end Rim

end BordismPresentation.StringNets
