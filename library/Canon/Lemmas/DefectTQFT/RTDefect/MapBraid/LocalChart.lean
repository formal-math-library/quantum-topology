/-
Plane charts at the punctures of drawn spheres.
-/
import Canon.Lemmas.Braid.DiscTurn
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.PunctureStar
import Canon.Lemmas.DefectTQFT.RTDefect.StarOrder

/-!
# Charts at punctures

Near a puncture of a drawn sphere there is a chart in the plane in which the equator is the real
line and the walls are rays.

## Main definition and results

* `DefectTQFT.RTDefect.IsLocalChart`
* `DefectTQFT.RTDefect.exists_isLocalChart`
-/

open CategoryTheory Set FurtherTheory.RTDefect FurtherNotions.RTDefect DefectTQFT.StratifiedComplex

noncomputable section

universe v

namespace DefectTQFT.RTDefect

/-- Angles at the upper punctures are counted counterclockwise from the right, at the lower ones
clockwise from the left. -/
def sideAngle (b : Bool) (θ : ℝ) : ℝ :=
  if b then θ else Real.pi - θ

/-- A homeomorphism of the plane that turns two given rays into the two halves of the real line. -/
theorem exists_straighten (b : Bool) {α : ℝ} (hα : α ∈ Ioo 0 (2 * Real.pi)) :
    ∃ (H : ℂ ≃ₜ ℂ) (τ : ℝ ≃o ℝ), τ 0 = 0 ∧ τ α = Real.pi ∧
      (∀ x, τ (x + 2 * Real.pi) = τ x + 2 * Real.pi) ∧ (∀ z, ‖H z‖ = ‖z‖) ∧
      ∀ ρ x : ℝ, 0 ≤ ρ → ρ ≤ 1 / 2 → H (ρ * Complex.exp (x * Complex.I)) =
        ρ * Complex.exp (sideAngle b (τ x) * Complex.I) := by
  have hπ := Real.pi_pos
  obtain ⟨t, htm⟩ : ∃ t : ℤ → ℝ, ∀ m, t m = (m / 2 : ℤ) * (2 * Real.pi) +
    if m % 2 = 0 then 0 else α := ⟨_, fun _ => rfl⟩
  have ht : StrictMono t := strictMono_int_of_lt_succ fun m => by
    rw [htm, htm]
    rcases Int.emod_two_eq_zero_or_one m with h | h
    · rw [show (m + 1) / 2 = m / 2 by omega, show (m + 1) % 2 = 1 by omega, h]
      simpa using hα.1
    · rw [show (m + 1) / 2 = m / 2 + 1 by omega, show (m + 1) % 2 = 0 by omega, h]
      push_cast
      linarith [hα.2]
  have hs : StrictMono fun m : ℤ => m * Real.pi := fun m n h =>
    mul_lt_mul_of_pos_right (Int.cast_lt.2 h) hπ
  obtain ⟨τ, hτ, hper⟩ := Planar.exists_orderIso_of_angles ht hs (k := 2) (a := 2 * Real.pi)
    (by norm_num) (fun m => by
      rw [htm, htm, show (m + (2 : ℕ) : ℤ) / 2 = m / 2 + 1 by omega,
        show (m + (2 : ℕ) : ℤ) % 2 = m % 2 by omega]
      push_cast
      ring) fun m => by push_cast; ring
  obtain ⟨H, -, -, hH⟩ := Planar.exists_isotopy_of_orderIso τ hper
  have hH' (ρ x : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1 / 2) : H 1 (ρ * Complex.exp (x * Complex.I)) =
      ρ * Complex.exp (τ x * Complex.I) := by
    rw [hH 1 ρ x h0, min_eq_left (by linarith), max_eq_right zero_le_one]
    simp
  have hn (z : ℂ) : ‖H 1 z‖ = ‖z‖ := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z, hH 1 ‖z‖ z.arg (norm_nonneg z)]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
  have h0 := hτ 0
  have h1 := hτ 1
  rw [htm] at h0 h1
  cases b
  · refine ⟨(H 1).trans (Complex.conjCLE.toHomeomorph.trans (Homeomorph.neg ℂ)), τ,
      by simpa using h0, by simpa using h1, hper, fun z => ?_, fun ρ x h0 h1 => ?_⟩
    · change ‖-(starRingEnd ℂ) (H 1 z)‖ = _
      rw [norm_neg, RCLike.norm_conj, hn]
    rw [Homeomorph.trans_apply, hH' ρ x h0 h1]
    generalize τ x = y
    change -(starRingEnd ℂ) _ = _
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, sideAngle, if_neg Bool.false_ne_true]
    push_cast
    rw [sub_mul, sub_eq_add_neg, Complex.exp_add, Complex.exp_pi_mul_I]
    ring_nf
  · exact ⟨H 1, τ, by simpa using h0, by simpa using h1, hper, hn, hH'⟩

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}

/-- After all walls at a strand the first region is met again. -/
theorem strandRegion_length {R : Finset ι} (X : StrandLabel P E R) :
    strandRegion X X.walls.length = strandRegion X 0 := by
  match X with
  | .inl x =>
    have h1 : (Fin.ofNat _ x.1.size : Fin (x.1.size + 1)) = Fin.last x.1.size :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    simp only [strandRegion, StrandLabel.walls, List.length_ofFn, h1]
    exact x.1.region_last
  | .inr w => simp [strandRegion, StrandLabel.walls]

variable (back) in
/-- The walls at the puncture `q` are met at the angles `t`, from the tangent vector on: the first
ones behind the equator and the others in front of it. -/
structure IsWallAngles (q : Puncture d.marks) (t : ℤ → ℝ) : Prop where
  strictMono : StrictMono t
  add : ∀ m, t (m + (d.around q.1 q.2).length) = t m + 2 * Real.pi
  side : ∀ m : ℕ, m < (d.around q.1 q.2).length →
    t m ∈ if m < back q.1 q.2 then Ioo 0 Real.pi else Ioo Real.pi (2 * Real.pi)

variable (back) in
/-- A chart `A` at the puncture `q` in which the walls are rays at the angles `t` and the equator is
the real line. -/
structure IsLocalChart (q : Puncture d.marks) (t : ℤ → ℝ) (e : ℕ) (A : d.sphere.Space → ℂ) :
    Prop where
  continuous : Continuous A
  injOn : InjOn A {x | 0 < x.1 (d.marks q.1)[q.2]}
  angles : 0 < (d.around q.1 q.2).length → IsWallAngles back q t
  wall : ∀ (m : ℤ) u x, (d.around q.1 q.2)[(m % (d.around q.1 q.2).length).toNat]? = some u →
    d.sphere.support x.1 ⊆ {(d.marks q.1)[q.2], u} → x.1 u ≤ 1 / 2 →
      A x = x.1 u * Complex.exp (sideAngle q.1 (t m) * Complex.I)
  tangent : ∀ x, d.sphere.support x.1 ⊆ {(d.marks q.1)[q.2], d.tangent q.1 q.2} →
    x.1 (d.tangent q.1 q.2) ≤ 1 / 2 →
      A x = x.1 (d.tangent q.1 q.2) * Complex.exp (sideAngle q.1 0 * Complex.I)
  equator : ∀ x, d.sphere.support x.1 ⊆ {(d.marks q.1)[q.2], e} → x.1 e ≤ 1 / 2 →
    A x = x.1 e * Complex.exp (sideAngle q.1 Real.pi * Complex.I)
  above : ∃ w, IsTri d.sphere (if q.1 then 1 else -1) (d.marks q.1)[q.2] (d.tangent q.1 q.2) w ∧
    ∀ x, d.sphere.support x.1 = {(d.marks q.1)[q.2], d.tangent q.1 q.2, w} → ‖A x‖ ≤ 1 / 2 →
      0 < (A x).im
  region : ∀ x c, 0 < x.1 (d.marks q.1)[q.2] → A x ≠ 0 → ‖A x‖ ≤ 1 / 2 →
    d.sphere.labelAt x = some ⟨3, c⟩ → ∃ (m : ℤ) (θ : ℝ),
      A x = ‖A x‖ * Complex.exp (sideAngle q.1 θ * Complex.I) ∧
      (0 < (d.around q.1 q.2).length → t (m - 1) < θ ∧ θ < t m) ∧
      c = strandRegion (d.strand q.1 q.2) (m % (d.around q.1 q.2).length).toNat

/-- **Local charts.**  Every puncture has such a chart. -/
theorem exists_isLocalChart (h : IsEquator d left right back) (q : Puncture d.marks) :
    ∃ t e A, IsLocalChart back q t e A ∧
      [e, (d.marks q.1)[q.2], d.tangent q.1 q.2] <:+: left :: d.marks q.1 ++ [right] := by
  obtain ⟨s, n, e, p, hs, he⟩ := exists_isPunctureStar h q.1 q.2
  set v := (d.marks q.1)[q.2] with hv
  have hn : 0 < n := hs.pos.trans hs.lt
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hπ := Real.pi_pos
  obtain ⟨T', hT, hT'⟩ := d.mem_defectSpheres
  obtain ⟨C'⟩ := nonempty_cyclicOrder (FurtherNotions.DefectData.isDefectSphere_of_equivalent
    (D := higherData P E) (class_mk_eq_mk_iff.1 hT) hT')
      (mem_vertices_of_mem (hs.isTri 0).2.1 (Finset.mem_insert_self v _))
  obtain ⟨A, hA⟩ := exists_isStarChart C' hn hs.periodic hs.injOn hs.isTri
  obtain ⟨H, τ, h0, hα, hper, hHn, hH⟩ := exists_straighten q.1 (α := 2 * Real.pi * e / n)
    ⟨by have := hs.pos; positivity, by
      rw [mul_div_assoc]
      exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one hn').2 (Nat.cast_lt.2 hs.lt))⟩
  -- angles that differ by full turns give the same point
  have hadd (x : ℝ) (m : ℤ) : τ (x + m * (2 * Real.pi)) = τ x + m * (2 * Real.pi) := by
    have : Function.Periodic (fun x => τ x - x) (2 * Real.pi) := fun x => by
      change τ (x + 2 * Real.pi) - (x + 2 * Real.pi) = τ x - x
      rw [hper]
      ring
    have h1 : τ (x + m * (2 * Real.pi)) - (x + m * (2 * Real.pi)) = τ x - x := this.int_mul m x
    linarith
  have hexp (θ : ℝ) (m : ℤ) : Complex.exp (sideAngle q.1 (θ + m * (2 * Real.pi)) * Complex.I) =
      Complex.exp (sideAngle q.1 θ * Complex.I) := by
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨if q.1 then m else -m, ?_⟩
    cases q.1 <;> simp [sideAngle] <;> ring
  -- the places of the walls, with full turns
  set T := (d.around q.1 q.2).length with hTd
  let P' (m : ℤ) : ℤ := p (m % T).toNat + n * (m / T)
  let t (m : ℤ) : ℝ := τ (2 * Real.pi * P' m / n)
  have hP (m : ℤ) : t m = τ (2 * Real.pi * p (m % T).toNat / n) + (m / T : ℤ) * (2 * Real.pi) := by
    rw [← hadd]
    simp only [t, P']
    congr 1
    push_cast
    field_simp
  have hmono {x y : ℝ} (hxy : x < y) : τ (2 * Real.pi * x / n) < τ (2 * Real.pi * y / n) :=
    τ.strictMono (by gcongr)
  have hwall {m : ℤ} (hT0 : 0 < T) : 0 < p (m % T).toNat ∧ p (m % T).toNat < n := by
    have h1 := Int.emod_nonneg m (by omega : (T : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < T)
    have h3 := hs.wall (m % T).toNat _ (List.getElem?_eq_getElem (by omega))
    exact ⟨h3.2.1, h3.2.2.1⟩
  have hP' (hT0 : 0 < T) : StrictMono P' := strictMono_int_of_lt_succ fun m => by
    have hT1 : (0 : ℤ) < T := by omega
    have h1 := Int.emod_nonneg m hT1.ne'
    have h2 := Int.emod_lt_of_pos m hT1
    have h3 := Int.emod_add_mul_ediv m T
    simp only [P']
    rcases (by omega : m % T + 1 < T ∨ m % T + 1 = T) with h4 | h4
    · obtain ⟨h5, h6⟩ := (Int.ediv_emod_unique (a := m + 1) (r := m % T + 1) (q := m / T) hT1).2
        ⟨by linarith, by omega, h4⟩
      rw [h5, h6]
      have := hs.strictMono (show (m % T).toNat < (m % T + 1).toNat by omega)
      omega
    · obtain ⟨h5, h6⟩ := (Int.ediv_emod_unique (a := m + 1) (r := 0) (q := m / T + 1) hT1).2
        ⟨by linarith, le_rfl, hT1⟩
      rw [h5, h6]
      have h7 := (hwall (m := m) hT0).2
      have h8 := (hwall (m := m + 1) hT0).1
      rw [h6] at h8
      rw [mul_add, mul_one]
      omega
  have hPn {m : ℕ} (hm : m < T) : P' m = p m := by
    have h1 : (m : ℤ) % T = m := Int.emod_eq_of_lt (by omega) (by omega)
    have h2 : (m : ℤ) / T = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    simp [P', h1, h2]
  have h2π : τ (2 * Real.pi) = 2 * Real.pi := by simpa [h0] using hper 0
  have hsmall {x : d.sphere.Space} {ρ θ : ℝ} (hρ : 0 ≤ ρ) (hx : ‖H (A x)‖ ≤ 1 / 2)
      (h : A x = ρ * Complex.exp (θ * Complex.I)) :
      H (A x) = ρ * Complex.exp (sideAngle q.1 (τ θ) * Complex.I) ∧ ‖H (A x)‖ = ρ := by
    have h1 : ‖A x‖ = ρ := by
      rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hρ]
    rw [hHn, h1] at hx ⊢
    exact ⟨by rw [h, hH ρ θ hρ hx], rfl⟩
  refine ⟨t, s e, H ∘ A, ⟨H.continuous.comp hA.continuous, fun x hx y hy hxy =>
    hA.injOn hx hy (H.injective hxy), fun hT0 => ⟨fun m m' hm => ?_, fun m => ?_, fun m hm => ?_⟩,
    fun m u x hu hx hx' => ?_, fun x hx hx' => ?_, fun x hx hx' => ?_,
    ⟨s 1, ?_, fun x hx hx' => ?_⟩, fun x c hx hx0 hx' hc => ?_⟩, he⟩
  · exact hmono (Int.cast_lt.2 (hP' hT0 hm))
  · have hT1 : (0 : ℤ) < T := by omega
    obtain ⟨h5, h6⟩ := (Int.ediv_emod_unique (a := m + T) (r := m % T) (q := m / T + 1) hT1).2
      ⟨by linarith [Int.emod_add_mul_ediv m T], Int.emod_nonneg m hT1.ne',
        Int.emod_lt_of_pos m hT1⟩
    rw [hP, hP, h5, h6]
    push_cast
    ring
  · obtain ⟨-, h3, h4, h5, h6⟩ := hs.wall m _ (List.getElem?_eq_getElem hm)
    have h7 : ((m : ℤ) % T).toNat = m := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; rfl
    have h8 : (m : ℤ) / T = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    have h9 : t m = τ (2 * Real.pi * p m / n) := by simp [hP, h7, h8]
    rw [h9]
    split_ifs with h
    · have h10 := hmono (x := 0) (y := p m) (by exact_mod_cast h3)
      have h11 := hmono (x := p m) (y := e) (by exact_mod_cast h6.2 h)
      rw [mul_zero, zero_div, h0] at h10
      exact ⟨h10, h11.trans_eq hα⟩
    · have h10 := hmono (x := e) (y := p m) (by
        have := h6.not.2 h
        exact_mod_cast (by omega : e < p m))
      have h11 := hmono (x := p m) (y := n) (by exact_mod_cast h4)
      rw [mul_div_assoc _ (n : ℝ), div_self hn'.ne', mul_one, h2π] at h11
      exact ⟨hα.symm.trans_lt h10, h11⟩
  · obtain ⟨h3, -⟩ := hs.wall _ u hu
    have h4 := hA.edge (p (m % T).toNat) x (by rwa [h3])
    rw [h3] at h4
    change H (A x) = _
    rw [h4, hH _ _ (x.2.1 u) hx', hP, hexp]
  · have h4 := hA.edge 0 x (by rwa [hs.zero])
    rw [hs.zero] at h4
    change H (A x) = _
    rw [h4, hH _ _ (x.2.1 _) hx']
    simp [h0]
  · change H (A x) = _
    rw [hA.edge e x hx, hH _ _ (x.2.1 _) hx', hα]
  · exact hs.zero ▸ hs.isTri 0
  · obtain ⟨ρ, hρ, t', ht', h4⟩ := hA.triangle 0 x (by rwa [hs.zero])
    obtain ⟨h5, -⟩ := hsmall hρ.le hx' h4
    change 0 < (H (A x)).im
    rw [h5]
    have h6 (y : ℝ) : Real.sin (sideAngle q.1 y) = Real.sin y := by
      cases q.1 <;> simp [sideAngle]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im, h6]
    refine mul_pos hρ (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
    · have := hmono (x := 0) (y := t') (by simpa using ht'.1)
      rwa [mul_zero, zero_div, h0] at this
    · refine (hmono (y := e) (ht'.2.trans_le ?_)).trans_eq hα
      have := hs.pos
      norm_num
      exact_mod_cast this
  · have hwl : (d.strand q.1 q.2).walls.length = T :=
      (d.isPuncture q.1 q.2).label_ends.length_eq.symm
    have hX {j : ℕ} (hj : j < n) : ∃ m₀ ≤ T, ∀ m' < T, p m' ≤ j ↔ m' < m₀ := by
      classical
      have hex : ∃ m, m = T ∨ j < p m := ⟨T, .inl rfl⟩
      refine ⟨Nat.find hex, Nat.find_min' hex (.inl rfl), fun m' hm' => ⟨fun h => ?_, fun h => ?_⟩⟩
      · by_contra h1
        rcases Nat.find_spec hex with h2 | h2
        · omega
        · have := hs.strictMono.monotone (not_lt.1 h1)
          omega
      · have := Nat.find_min hex h
        omega
    have key {j m₀ : ℕ} {ρ φ : ℝ} (hj : j < n) (hm₀ : m₀ ≤ T)
        (hm : ∀ m' < T, p m' ≤ j ↔ m' < m₀) (hρ : 0 < ρ) (hjφ : (j : ℝ) ≤ φ) (hφj : φ < j + 1)
        (hφ : ∀ m' < m₀, (p m' : ℝ) < φ)
        (h1 : A x = ρ * Complex.exp ((2 * Real.pi * φ / n : ℝ) * Complex.I))
        (h2 : c = strandRegion (d.strand q.1 q.2) m₀) : ∃ (m : ℤ) (θ : ℝ),
          H (A x) = ‖H (A x)‖ * Complex.exp (sideAngle q.1 θ * Complex.I) ∧
          (0 < T → t (m - 1) < θ ∧ θ < t m) ∧
          c = strandRegion (d.strand q.1 q.2) (m % T).toNat := by
      obtain ⟨h3, h4⟩ := hsmall hρ.le hx' h1
      refine ⟨m₀, _, h4.symm ▸ h3, fun hT0 => ⟨hmono ?_, hmono ?_⟩, ?_⟩
      · have hT1 : (0 : ℤ) < T := by omega
        rcases Nat.eq_zero_or_pos m₀ with rfl | h5
        · obtain ⟨h6, h7⟩ := (Int.ediv_emod_unique (a := (0 : ℕ) - 1) (r := T - 1) (q := -1) hT1).2
            ⟨by push_cast; ring, by omega, by omega⟩
          have h8 := (hwall (m := (0 : ℕ) - 1) hT0).2
          have h9 : P' ((0 : ℕ) - 1) < 0 := by
            simp only [P']
            rw [h6]
            omega
          exact (Int.cast_lt_zero.2 h9).trans_le ((Nat.cast_nonneg j).trans hjφ)
        · have h6 : (m₀ : ℤ) - 1 = (m₀ - 1 : ℕ) := by omega
          rw [h6, hPn (by omega)]
          exact_mod_cast hφ (m₀ - 1) (by omega)
      · have hT1 : (0 : ℤ) < T := by omega
        refine hφj.trans_le ?_
        rcases hm₀.eq_or_lt with rfl | h5
        · have h6 : P' T = p 0 + n := by simp [P', Int.ediv_self hT1.ne', add_comm]
          rw [h6]
          exact_mod_cast (by omega : j + 1 ≤ p 0 + n)
        · rw [hPn h5]
          exact_mod_cast not_le.1 fun h => (lt_irrefl m₀) ((hm m₀ h5).1 h)
      · rcases hm₀.eq_or_lt with h5 | h5
        · rw [h2, h5, Int.emod_self, Int.toNat_zero, ← hwl, strandRegion_length]
        · rw [h2, Int.emod_eq_of_lt (by omega) (by omega)]
          rfl
    rcases hs.exists_support hx with h1 | ⟨j, hj, h1 | h1⟩
    · refine absurd ?_ hx0
      have h2 := hA.edge 0 x 
        (h1.subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)))
      have h3 : x.1 (s 0) = 0 := eq_zero_of_support_subset x h1.subset (by
        have := (hs.isTri 0).1
        simp only [List.nodup_cons, List.mem_cons, not_or] at this
        simpa using Ne.symm this.1.1)
      rw [h3, Complex.ofReal_zero, zero_mul] at h2
      change H (A x) = 0
      rw [h2, ← norm_eq_zero, hHn, norm_zero]
    · obtain ⟨m₀, hm₀, hm⟩ := hX hj
      have hsj : 0 < x.1 (s j) := (x.2.1 _).lt_of_ne ((ne_zero_iff_mem_support x _).2
        (by simp [h1])).symm
      have hc' : d.sphere.label {v, s j} = some ⟨3, c⟩ := h1 ▸ hc
      refine key hj hm₀ hm hsj le_rfl (by linarith) (fun m' hm' => ?_) (hA.edge j x h1.subset)
        (hs.region j hj m₀ hm₀ hm c (.inl hc'))
      refine lt_of_le_of_ne (by exact_mod_cast (hm m' (by omega)).2 hm') fun h2 => ?_
      have h3 : p m' = j := by exact_mod_cast h2
      have h4 := (hs.wall m' _ (List.getElem?_eq_getElem (by omega))).1
      obtain ⟨-, w, hw⟩ := (mem_ends_iff (d.isPuncture q.1 q.2) _).1
        (List.getElem_mem (show m' < (d.around q.1 q.2).length by omega))
      rw [← h4, h3] at hw
      have := congrArg (fun z : Σ i, HigherLabel P E i => (z.1 : ℕ))
        (Option.some.inj (hc'.symm.trans hw))
      norm_num at this
    · obtain ⟨m₀, hm₀, hm⟩ := hX hj
      obtain ⟨ρ, hρ, φ, hφ, h2⟩ := hA.triangle j x h1
      refine key hj hm₀ hm hρ hφ.1.le hφ.2 (fun m' hm' => ?_) h2
        (hs.region j hj m₀ hm₀ hm c (.inr (h1 ▸ hc)))
      exact lt_of_le_of_lt (by exact_mod_cast (hm m' (by omega)).2 hm') hφ.1

end DefectTQFT.RTDefect

end
