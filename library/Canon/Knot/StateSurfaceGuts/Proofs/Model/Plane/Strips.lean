/-
The strips cut out of the tubes by the tunnels.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Pockets.Section
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Pockets.Label
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Slabs
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.System

/-!
# The strips of the tunnels

The leaves `|t| ≤ 2 + s` of a crossing meet the round tube about the undercrossing arc in a strip,
the leaf `t` at the angle `τ` in the plane `tubePlane τ t`.  The circles of the tube meet the
surface on the band only, the short sides of a strip are on the levels, and the strips are all
that the body has of the boundary of an exterior with round middles.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.injOn_tubePoint`
* `SkeinStructure.StateSurface.BoxSystem.exists_tubePoint_of_mem_frontier`
-/

open Real Set Metric Filter Topology

noncomputable section

namespace SkeinStructure.Guts.BoxLeaf

open SkeinStructure.StateSurface

variable {r τ t p l : ℝ}

/-- The plane in which the leaf `t` meets the tube at the angle `τ`. -/
def tubePlane (τ t : ℝ) : ℝ :=
  crossingWidth / (4 * π) * (τ - π - t)

/-- The crossing parameter of the leaf in that plane is the angle. -/
theorem innerParam_tubePlane (τ t : ℝ) : innerParam crossingWidth (tubePlane τ t) t = τ := by
  have := isHeight_bandProfile.pos
  have := pi_pos
  simp only [innerParam, tubePlane]
  field_simp
  ring

/-- The plane of the parameter is that plane. -/
theorem tubePlane_innerParam (p t : ℝ) : tubePlane (innerParam crossingWidth p t) t = p := by
  have := isHeight_bandProfile.pos
  have := pi_pos
  simp only [innerParam, tubePlane]
  field_simp
  ring

/-- The planes are in the crossing interval, near the middle. -/
theorem abs_tubePlane_le (hτ : τ ∈ Icc 0 (2 * π)) (ht : t ∈ Icc (-width) width) :
    |tubePlane τ t| ≤ crossingWidth / 2 := by
  have hc := isHeight_bandProfile.pos
  have h3 := pi_gt_three
  simp only [width, mem_Icc] at ht
  have h1 : |τ - π - t| ≤ 2 * π := abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  rw [tubePlane, abs_mul, abs_of_pos (by positivity)]
  calc crossingWidth / (4 * π) * |τ - π - t| ≤ crossingWidth / (4 * π) * (2 * π) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = crossingWidth / 2 := by field_simp; ring

/-- The planes are within an eighth of the middle. -/
theorem abs_tubePlane_le_eighth (hτ : τ ∈ Icc 0 (2 * π)) (ht : t ∈ Icc (-width) width) :
    |tubePlane τ t| ≤ 1 / 8 :=
  (abs_tubePlane_le hτ ht).trans (by linarith [isHeight_bandProfile.le_quarter_self])

/-- The planes are among those of the leaves. -/
theorem tubePlane_mem (hτ : τ ∈ Icc 0 (2 * π)) (ht : t ∈ Icc (-width) width) :
    tubePlane τ t ∈ Icc (-1 : ℝ) 1 :=
  abs_le.1 ((abs_tubePlane_le_eighth hτ ht).trans (by norm_num))

/-- The inner end of a leaf in that plane is the point of the tube at the angle. -/
theorem point_tubePlane (hτ : τ ∈ Icc 0 (2 * π)) (t : ℝ) :
    point bandProfile r crossingWidth (tubePlane τ t) t 0 =
      sectionPoint (bandProfile (tubePlane τ t)) (tubePlane τ t) r τ := by
  rw [point_of_le_one zero_le_one, bend, innerParam_tubePlane, innerRadius_of_mem hτ,
    innerAngle_of_mem hτ]
  simp

/-- A leaf keeps near the lower end of the band sideways, not far down, and away from that end
outside the middle quarter. -/
theorem point_near (hh : IsHeight bandProfile crossingWidth) (hr : r ∈ Ioo 0 outer)
    (hp : p ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Icc (-width) width) (hl : l ∈ Icc (0 : ℝ) 2) :
    |(point bandProfile r crossingWidth p t l).2.1 + p| ≤ 5 / 16 ∧
      -2 ≤ (point bandProfile r crossingWidth p t l).2.2 ∧
      (1 / 4 < |p| → (outer / 16) ^ 2 ≤
        ((point bandProfile r crossingWidth p t l).2.1 + p) ^ 2 +
          ((point bandProfile r crossingWidth p t l).2.2 + bandProfile p) ^ 2) := by
  have hL := hh.halfLength_le hp
  have hL0 := halfLength_pos (hh.ne_zero p)
  have h4 := hh.le_quarter p
  set L := halfLength (bandProfile p) p with hLdef
  have hpL : |p| ≤ L := by
    rw [hLdef, halfLength, ← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (by nlinarith [sq_nonneg (bandProfile p)])
  have hsmall : ∀ {ρ a b : ℝ}, 0 ≤ ρ → ρ ≤ outer → a ^ 2 + b ^ 2 = (ρ * L) ^ 2 →
      |a| ≤ 5 / 16 ∧ |b| ≤ 5 / 16 := fun {ρ a b} h0 h1 e => by
    have h5 : (ρ * L) ^ 2 ≤ (5 / 16) ^ 2 := pow_le_pow_left₀ (mul_nonneg h0 hL0.le)
      ((mul_le_mul h1 hL hL0.le (by norm_num [outer])).trans (by norm_num [outer])) 2
    exact ⟨abs_le_of_sq_le_sq (by nlinarith) (by norm_num),
      abs_le_of_sq_le_sq (by nlinarith) (by norm_num)⟩
  rcases le_or_gt l 1 with h1 | h1
  · set τ := innerParam crossingWidth p t with hτ
    set ρ := (1 - l) * innerRadius r τ + l * outer with hρdef
    obtain ⟨e1, e2⟩ := innerRadius_mem hr.2 τ
    have hρ : innerRadius r τ ≤ ρ ∧ ρ ≤ outer := by
      constructor <;> simp only [hρdef] <;> nlinarith [hl.1]
    have hρ0 : 0 ≤ ρ := (hr.1.le.trans e1).trans hρ.1
    rw [point_of_le_one h1]
    have hd : ((bend bandProfile r crossingWidth p t l).2.1 + p) ^ 2 +
        ((bend bandProfile r crossingWidth p t l).2.2 + bandProfile p) ^ 2 = (ρ * L) ^ 2 :=
      sectionPoint_dist_sq _ _ _ _
    obtain ⟨a, b⟩ := hsmall hρ0 hρ.2 hd
    refine ⟨a, by linarith [(abs_le.1 b).1], fun hp4 => ?_⟩
    rw [hd]
    have hk : 4 * π ≤ 4 * π / crossingWidth * |p| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hh.pos]
      nlinarith [hh.le_quarter_self, pi_pos]
    obtain ⟨t1, t2⟩ := ht
    simp only [width] at t1 t2
    have hex : 1 ≤ excess τ := by
      rcases lt_abs.1 hp4 with h' | h'
      · rw [abs_of_pos (show (0 : ℝ) < p by linarith)] at hk
        rw [excess_of_ge] <;> simp only [hτ, innerParam] <;> linarith [pi_gt_three]
      · rw [abs_of_neg (show p < 0 by linarith)] at hk
        rw [excess_of_nonpos] <;> simp only [hτ, innerParam] <;> linarith [pi_gt_three]
    have hq : 1 / 2 ≤ excess τ / (1 + excess τ) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hi : outer / 4 ≤ innerRadius r τ := by
      simp only [innerRadius]
      nlinarith [hr.1, hr.2]
    refine pow_le_pow_left₀ (by norm_num [outer]) ?_ 2
    calc outer / 16 = outer / 4 * (1 / 4) := by ring
      _ ≤ ρ * L := mul_le_mul (hi.trans hρ.1) (by linarith) (by norm_num) hρ0
  · have hk := sectionPoint_dist_sq (bandProfile p) p outer (outerAngle (bandProfile p) p t)
    rw [← knee.eq_def, ← hLdef] at hk
    obtain ⟨a, -⟩ := hsmall (by norm_num [outer]) le_rfl hk
    obtain ⟨hz1, hz2⟩ := knee_height_mem hh hp ht
    have hf : -2 ≤ floor t := by
      simp only [floor, speed]
      linarith [abs_nonneg t]
    rw [point_of_one_lt h1]
    refine ⟨a, by simp only; nlinarith [hl.2], fun hp4 => ?_⟩
    simp only
    have hz : (knee bandProfile p t).2.2 + bandProfile p ≤ 0 := by linarith
    have : ((knee bandProfile p t).2.2 + bandProfile p) ^ 2 ≤
        ((2 - l) * (knee bandProfile p t).2.2 + (l - 1) * floor t + bandProfile p) ^ 2 := by
      rw [← neg_sq, ← neg_sq (_ * _ + _ + _)]
      exact pow_le_pow_left₀ (by linarith) (by nlinarith [hl.2]) 2
    have h16 : (outer / 16) ^ 2 ≤ (outer * L) ^ 2 :=
      pow_le_pow_left₀ (by norm_num [outer]) (by simp only [outer]; linarith) 2
    linarith

end SkeinStructure.Guts.BoxLeaf

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} (X : BoxSystem D)

/-- The point at the angle `τ` of the tube on the leaf `t` of a crossing. -/
def tubePoint (r : ℝ) (x : D.crossings) (τ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  X.boxSpace x (SkeinStructure.Guts.BoxLeaf.sectionPoint (bandProfile (tubePlane τ t))
    (tubePlane τ t) r τ)

variable {r s τ t : ℝ} {x : D.crossings}

/-- Near the tubes the coordinates are within the box. -/
theorem abs_sectionPoint_le {p : ℝ} (hr : r ∈ Ioo 0 outer) (hp : |p| ≤ 1) (α : ℝ) :
    |(SkeinStructure.Guts.BoxLeaf.sectionPoint (bandProfile p) p r α).2.1| ≤ 2 ∧
      -1 ≤ (SkeinStructure.Guts.BoxLeaf.sectionPoint (bandProfile p) p r α).2.2 := by
  have hd := sectionPoint_dist_sq (bandProfile p) p r α
  have hL := isHeight_bandProfile.halfLength_le (abs_le.1 hp)
  have hL0 := halfLength_pos (isHeight_bandProfile.ne_zero p)
  have h5 : (r * halfLength (bandProfile p) p) ^ 2 ≤ (5 / 16) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hr.1.le hL0.le)
      ((mul_le_mul hr.2.le hL hL0.le (by norm_num [outer])).trans (by norm_num [outer])) 2
  obtain ⟨q1, q2⟩ := abs_le.1 (abs_le_of_sq_le_sq (le_of_add_le_of_nonneg_left (hd.trans_le h5)
    (sq_nonneg _)) (by norm_num))
  obtain ⟨z1, -⟩ := abs_le.1 (abs_le_of_sq_le_sq (le_of_add_le_of_nonneg_right (hd.trans_le h5)
    (sq_nonneg _)) (by norm_num))
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith [isHeight_bandProfile.le_quarter p]⟩

/-- **The strips of two crossings are apart, and each is embedded.** -/
theorem injOn_tubePoint (hr : r ∈ Ioo 0 outer) :
    InjOn (fun w : D.crossings × ℝ × ℝ => X.tubePoint r w.1 w.2.1 w.2.2)
      (univ ×ˢ Icc 0 (2 * π) ×ˢ Icc (-width) width) := by
  rintro ⟨x, τ, t⟩ ⟨-, hτ, ht⟩ ⟨y, τ', t'⟩ ⟨-, hτ', ht'⟩ e
  simp only at hτ ht hτ' ht' e
  have hb : ∀ {τ t : ℝ}, τ ∈ Icc 0 (2 * π) → t ∈ Icc (-width) width →
      |tubePlane τ t| ≤ 2 ∧ |(SkeinStructure.Guts.BoxLeaf.sectionPoint
        (bandProfile (tubePlane τ t)) (tubePlane τ t) r τ).2.1| ≤ 2 := fun hτ ht =>
    ⟨(abs_tubePlane_le_eighth hτ ht).trans (by norm_num),
      (abs_sectionPoint_le hr ((abs_tubePlane_le_eighth hτ ht).trans (by norm_num)) _).1⟩
  obtain ⟨rfl, -⟩ := X.boxPlane_inj (hb hτ ht) (hb hτ' ht') (lift_inj.1 e).1
  have e' := X.boxSpace_inj (hb hτ ht) (hb hτ' ht') e
  obtain ⟨hp, -⟩ := Prod.ext_iff.1 e'
  simp only [SkeinStructure.Guts.BoxLeaf.sectionPoint] at hp
  rw [← point_tubePlane hτ, ← point_tubePlane hτ', ← hp] at e'
  have := injOn_point isHeight_bandProfile hr
    (show (tubePlane τ t, t, (0 : ℝ)) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-width) width ×ˢ Icc (0 : ℝ) 2 from
      ⟨tubePlane_mem hτ ht, ht, le_rfl, zero_le_two⟩)
    (show (tubePlane τ t, t', (0 : ℝ)) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-width) width ×ˢ Icc (0 : ℝ) 2 from
      ⟨tubePlane_mem hτ ht, ht', le_rfl, zero_le_two⟩) e'
  simp only [Prod.mk.injEq, true_and, and_true] at this
  subst this
  have := congrArg (innerParam crossingWidth · t) hp
  simp only [innerParam_tubePlane] at this
  rw [this]

/-- The circles of the tube in the crossing interval meet the surface on the band only. -/
theorem sectionCircle_mem_canSurface_iff (S : X.StateDiscs) (hr : r ∈ Ioo 0 outer) {p : ℝ}
    (hp : |p| < crossingWidth) (hτ : τ ∈ Icc 0 (2 * π)) :
    X.boxSpace x (SkeinStructure.Guts.BoxLeaf.sectionPoint (bandProfile p) p r τ) ∈
      S.canSurface (1 / 4) one_pos ↔ τ = 0 ∨ τ = 2 * π := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hn
    push Not at hn
    exact tubePoint_notMem_canSurface S hr x hp
      ⟨hτ.1.lt_of_ne' hn.1, hτ.2.lt_of_ne hn.2⟩ h
  have hp1 : |p| ≤ 1 := hp.le.trans (isHeight_bandProfile.le_quarter_self.trans (by norm_num))
  have ho : r < 1 / 4 := hr.2
  have e : SkeinStructure.Guts.BoxLeaf.sectionPoint (bandProfile p) p r τ =
      (p, (r - 1) * p, (r - 1) * bandProfile p) := by
    rcases h with rfl | rfl <;>
      simp [SkeinStructure.Guts.BoxLeaf.sectionPoint] <;> constructor <;> ring
  refine (S.mem_canSurface_iff one_pos).2 (Or.inr (Or.inr ⟨x, ?_⟩))
  rw [e]
  exact X.boxSpace_mem_band x (abs_le.1 hp1) ⟨by linarith [hr.1], by linarith⟩

/-- A short side of a strip is on the level of the face that enters there. -/
theorem tubePoint_mem_levelSet {K : Set (EuclideanSpace ℝ (Fin 2))} {R : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) (hR : X.box x '' wide ⊆ closedBall 0 (R + s))
    (hτ : τ ∈ Icc 0 (2 * π)) (ht : |t| = 2 + s) (hK : X.Enters K x)
    (hc : X.stripPlane x (tubePlane τ t, if 0 ≤ t then 3 / 2 else -(3 / 2)) ∈ closure K) :
    X.tubePoint r x τ t ∈ X.levelSet K r R s := by
  set t' : ℝ := if 0 ≤ t then 3 / 2 else -(3 / 2) with ht'
  have habs : |t'| = 3 / 2 := by rw [ht']; split_ifs <;> norm_num
  have hleaf : leafOf s t' = t := by
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h] at ht
      rw [ht', if_pos h, leafOf, if_pos (by norm_num), ht]
    · rw [abs_of_neg h] at ht
      rw [ht', if_neg h.not_ge, leafOf, if_neg (by norm_num)]
      linarith
  have htw : t ∈ Icc (-width) width := hleaf ▸ leafOf_mem_width hs t'
  have hp := tubePlane_mem hτ htw
  refine Or.inl ⟨X.stripPlane x (tubePlane τ t, t'), ⟨hc, hR (X.stripPlane_mem_box x
    ((abs_le.2 hp).trans (by norm_num)))⟩, ?_⟩
  rw [X.levelMap_of_isCollar (show X.IsCollar K _ (x, tubePlane τ t, t') from
      ⟨hK, hp, ⟨habs.ge, habs.le.trans (by norm_num [SkeinStructure.Guts.BoxLeaf.reach])⟩, rfl⟩),
    levelPoint_of_le (by rw [habs]; norm_num), leafParam_of_le (by rw [habs]; norm_num), habs,
    show (4 : ℝ) * (3 / 2 - 3 / 2) = 0 by norm_num, hleaf, point_tubePlane hτ]
  rfl

/-- A strip meets a level at the leaf of that level only. -/
theorem abs_eq_of_tubePoint_mem_levelSet {K : Set (EuclideanSpace ℝ (Fin 2))} {R : ℝ}
    (hr : r ∈ Ioo 0 outer) (hs : s ∈ Ioo (-1 : ℝ) 1) (hR : 1 ≤ R + s) (hτ : τ ∈ Icc 0 (2 * π))
    (ht : t ∈ Icc (-width) width) (h : X.tubePoint r x τ t ∈ X.levelSet K r R s) :
    |t| = 2 + s := by
  have hp := abs_tubePlane_le_eighth hτ ht
  set p := tubePlane τ t with hpdef
  have hp1 : |p| ≤ 1 := hp.trans (by norm_num)
  obtain ⟨hq, hz⟩ := abs_sectionPoint_le hr hp1 τ
  have hz4 : -(3 / 4) < X.tubePoint r x τ t 2 := by
    have hd := sectionPoint_dist_sq (bandProfile p) p r τ
    have hL := isHeight_bandProfile.halfLength_le (abs_le.1 hp1)
    have hL0 := halfLength_pos (isHeight_bandProfile.ne_zero p)
    have h5 : (r * halfLength (bandProfile p) p) ^ 2 ≤ (5 / 16) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hr.1.le hL0.le)
        ((mul_le_mul hr.2.le hL hL0.le (by norm_num [outer])).trans (by norm_num [outer])) 2
    obtain ⟨z1, -⟩ := abs_le.1 (abs_le_of_sq_le_sq (le_of_add_le_of_nonneg_right
      (hd.trans_le h5) (sq_nonneg _)) (by norm_num))
    simp only [tubePoint, boxSpace, ← hpdef]
    simp [lift]
    linarith [isHeight_bandProfile.le_quarter p]
  rcases h with ⟨q, -, e⟩ | ⟨-, q, z, e, hz'⟩
  swap
  · exfalso
    rw [e] at hz4
    simp [lift] at hz4
    have hf := floor_lt hs
    rcases hz' with ⟨-, h⟩ | ⟨-, h⟩
    · linarith [h.2]
    · linarith
  by_cases hcol : ∃ P, X.IsCollar K q P
  swap
  · exfalso
    push Not at hcol
    rw [X.levelMap_of_forall_not hcol] at e
    rw [← e] at hz4
    simp [lift] at hz4
    linarith [floor_lt hs]
  obtain ⟨⟨y, p', t'⟩, hP⟩ := hcol
  rw [X.levelMap_of_isCollar hP] at e
  obtain ⟨-, hp', ht', -⟩ := hP
  simp only at hp' ht'
  have hb : |(levelPoint bandProfile r crossingWidth s p' t').1| ≤ 2 ∧
      |(levelPoint bandProfile r crossingWidth s p' t').2.1| ≤ 2 :=
    ⟨by rw [levelPoint_fst]; exact (abs_le.2 hp').trans one_le_two,
      abs_levelPoint_snd_le hr hs hp' ht'⟩
  obtain ⟨rfl, -⟩ := X.boxPlane_inj hb
    (show |p| ≤ 2 ∧ _ from ⟨hp1.trans one_le_two, hq⟩) (lift_inj.1 e).1
  have e' := X.boxSpace_inj hb (show |p| ≤ 2 ∧ _ from ⟨hp1.trans one_le_two, hq⟩) e
  rcases le_or_gt |t'| 2 with h2 | h2
  · rw [levelPoint_of_le h2, ← point_tubePlane hτ] at e'
    have hl : leafParam t' ∈ Icc (0 : ℝ) 2 := by
      rw [leafParam_of_le h2]
      constructor <;> linarith [ht'.1]
    have := injOn_point isHeight_bandProfile hr
      (show (p', leafOf s t', leafParam t') ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-width) width ×ˢ
        Icc (0 : ℝ) 2 from ⟨hp', leafOf_mem_width hs t', hl⟩)
      (show (p, t, (0 : ℝ)) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-width) width ×ˢ Icc (0 : ℝ) 2 from
        ⟨abs_le.1 hp1, ht, le_rfl, zero_le_two⟩) e'
    simp only [Prod.mk.injEq] at this
    rw [← this.2.1, (leafOf_mem hs t').1]
  · exfalso
    rw [levelPoint_of_lt h2] at e
    rw [← e] at hz4
    simp [boxSpace, lift] at hz4
    linarith [floor_lt hs]

variable {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- The circles of the tube in the middle planes are on the boundary of an exterior with round
middles. -/
theorem sectionCircle_mem_frontier (hr : r ∈ Ioo 0 outer)
    (hround : ∀ (x : D.crossings) (p : ℝ) (ζ : ℂ), |p| ≤ 1 / 2 → ‖ζ + 1‖ ≤ 1 / 2 →
      (Knot.stereoInv (X.sectionPoint (1 / 4) x p ζ) ∈ E ↔ r ≤ ‖ζ + 1‖))
    {p : ℝ} (hp : |p| ≤ 1 / 2) (τ : ℝ) :
    Knot.stereoInv (X.boxSpace x (SkeinStructure.Guts.BoxLeaf.sectionPoint (bandProfile p) p r τ)) ∈
      frontier E := by
  let g : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun ρ =>
    Knot.stereoInv (X.boxSpace x (SkeinStructure.Guts.BoxLeaf.sectionPoint (bandProfile p) p ρ τ))
  have hg : Continuous g := Knot.isOpenEmbedding_stereoInv.continuous.comp
    ((X.continuous_boxSpace x).comp
      (by simp only [SkeinStructure.Guts.BoxLeaf.sectionPoint]; fun_prop))
  have hmem : ∀ ρ ∈ Icc (0 : ℝ) (1 / 2), (g ρ ∈ E ↔ r ≤ ρ) := fun ρ hρ => by
    have hn : ‖(ρ : ℂ) * Complex.exp (τ * Complex.I) - 1 + 1‖ = ρ := by
      rw [sub_add_cancel, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hρ.1]
    have := hround x p ((ρ : ℂ) * Complex.exp (τ * Complex.I) - 1) hp (hn.trans_le hρ.2)
    rw [hn, ← neg_add_eq_sub, ← X.boxSpace_polar] at this
    exact this
  have ho : r < 1 / 4 := hr.2
  refine ⟨subset_closure ((hmem r ⟨hr.1.le, by linarith⟩).2 le_rfl), fun hint => ?_⟩
  have hnear : ∀ᶠ ρ in 𝓝[<] r, g ρ ∈ interior E :=
    nhdsWithin_le_nhds (hg.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hint))
  obtain ⟨ρ, h1, h2, h3⟩ := (hnear.and (Ioo_mem_nhdsLT hr.1)).exists
  exact h3.not_ge ((hmem ρ ⟨h2.le, by linarith⟩).1 (interior_subset h1))

/-- **The body has no other boundary points of such an exterior.** -/
theorem exists_tubePoint_of_mem_frontier {R : ℝ} (hr : r ∈ Ioo 0 outer) (hs : s ∈ Ioo (-1 : ℝ) 1)
    (hclear : Disjoint (frontier E) (Knot.stereoInv '' X.clearSet))
    (hround : ∀ (x : D.crossings) (p : ℝ) (ζ : ℂ), |p| ≤ 1 / 2 → ‖ζ + 1‖ ≤ 1 / 2 →
      (Knot.stereoInv (X.sectionPoint (1 / 4) x p ζ) ∈ E ↔ r ≤ ‖ζ + 1‖))
    {P : EuclideanSpace ℝ (Fin 3)} (hP : P ∈ X.underBody r R s)
    (hPE : Knot.stereoInv P ∈ frontier E) :
    ∃ x, ∃ τ ∈ Icc 0 (2 * π), ∃ t ∈ Icc (-(2 + s)) (2 + s), P = X.tubePoint r x τ t := by
  have hnot : P ∉ X.clearSet := fun h =>
    disjoint_left.1 hclear hPE (mem_image_of_mem _ h)
  rcases hP with ⟨q, z, rfl, -, -, hz⟩ | hP
  · refine absurd (Or.inl ?_) hnot
    rw [mem_ofPred]
    simpa [lift] using hz.trans (floor_lt hs).le
  obtain ⟨x, Q, ⟨p, hp, t, ht, l, hl, rfl⟩, rfl⟩ := mem_iUnion.1 hP
  have hh := isHeight_bandProfile
  have htw : t ∈ Icc (-width) width := by
    simp only [width]
    exact ⟨by linarith [hs.2, ht.1], by linarith [hs.2, ht.2]⟩
  obtain ⟨hqp, hzlow, hfar⟩ := point_near hh hr hp htw hl
  have hz0 := point_height_nonpos hh hr hp htw hl
  have htube : 0 < l → (r * halfLength (bandProfile p) p) ^ 2 <
      ((point bandProfile r crossingWidth p t l).2.1 + p) ^ 2 +
        ((point bandProfile r crossingWidth p t l).2.2 + bandProfile p) ^ 2 := fun h =>
    tube_lt_point hh hr hp htw ⟨h, hl.2⟩
  have hl0 : l = 0 → point bandProfile r crossingWidth p t l =
      SkeinStructure.Guts.BoxLeaf.sectionPoint (bandProfile p) p
        (innerRadius r (innerParam crossingWidth p t))
        (innerAngle (innerParam crossingWidth p t)) := by
    rintro rfl
    rw [point_of_le_one zero_le_one, bend]
    simp
  set P := point bandProfile r crossingWidth p t l with hPdef
  have hP1 : P.1 = p := rfl
  obtain ⟨q1, q2⟩ := abs_le.1 hqp
  have hq2 : |P.2.1| ≤ 2 := abs_le.2 ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hc0 : 0 < crossingWidth := hh.pos
  have hc4 := hh.le_quarter_self
  have hsmall : clearance ≤ (outer / 16) ^ 2 ∧ clearance ≤ crossingWidth ^ 2 := by
    constructor <;> refine pow_le_pow_left₀ (by simp only [outer]; positivity) ?_ 2 <;>
      simp only [outer] <;> nlinarith
  have hwidth : |p| ≤ 1 / 2 → crossingWidth ≤ bandProfile p := fun hp2 =>
    mul_le_mul_of_nonneg_left (profile_le_of_abs_le
      (hp2.trans (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]))) (by norm_num)
  have hfirst : ¬ clearance ≤ (P.2.1 + p) ^ 2 + (P.2.2 + bandProfile p) ^ 2 := fun h => by
    have hupper : clearance ≤ (P.2.1 - p) ^ 2 + (P.2.2 - bandProfile p) ^ 2 := by
      rcases le_or_gt |p| (1 / 2) with hp2 | hp2
      · refine hsmall.2.trans ((pow_le_pow_left₀ hc0.le (hwidth hp2) 2).trans ?_)
        nlinarith [sq_nonneg (P.2.1 - p), hh.nonneg p]
      · refine hsmall.1.trans (le_add_of_le_of_nonneg ?_ (sq_nonneg _))
        rw [← sq_abs (P.2.1 - p)]
        refine pow_le_pow_left₀ (by norm_num [outer]) ?_ 2
        have h1 := abs_sub_abs_le_abs_sub (2 * p) (P.2.1 + p)
        rw [abs_mul, show 2 * p - (P.2.1 + p) = -(P.2.1 - p) by ring, abs_neg, abs_two] at h1
        simp only [outer]
        linarith
    exact hnot (Or.inr (mem_iUnion.2 ⟨x, P, ⟨⟨hP1 ▸ hp, abs_le.1 hq2, hzlow, hz0⟩,
      hP1 ▸ h, hP1 ▸ hupper⟩, rfl⟩))
  push Not at hfirst
  have hp4 : |p| ≤ 1 / 4 := not_lt.1 fun h2 => (hfirst.trans_le hsmall.1).not_ge (hfar h2)
  -- the point is in the closed tube
  set L := halfLength (bandProfile p) p with hLdef
  have hL0 : 0 < L := halfLength_pos (hh.ne_zero p)
  have hPs : SkeinStructure.Guts.BoxLeaf.sectionPoint (bandProfile p) p
      ‖sectionCoord bandProfile P‖ (sectionAngle bandProfile P) = P :=
    sectionPoint_sectionCoord hh P
  have hdist : (‖sectionCoord bandProfile P‖ * L) ^ 2 =
      (P.2.1 + p) ^ 2 + (P.2.2 + bandProfile p) ^ 2 := by
    have := sectionPoint_dist_sq (bandProfile p) p ‖sectionCoord bandProfile P‖
      (sectionAngle bandProfile P)
    rw [hPs] at this
    exact this.symm
  have hle : (P.2.1 + p) ^ 2 + (P.2.2 + bandProfile p) ^ 2 ≤ (r * L) ^ 2 := by
    by_contra hlt
    push Not at hlt
    rw [← hdist] at hlt hfirst
    have hρr : r < ‖sectionCoord bandProfile P‖ :=
      lt_of_mul_lt_mul_right (lt_of_pow_lt_pow_left₀ 2 (by positivity) hlt) hL0.le
    have hρh : ‖sectionCoord bandProfile P‖ < 1 / 2 := by
      have h1 : ‖sectionCoord bandProfile P‖ * L < crossingWidth * outer / 16 :=
        lt_of_pow_lt_pow_left₀ 2 (by simp only [outer]; positivity) hfirst
      have hcL : crossingWidth ≤ L := (hwidth (by linarith)).trans (by
        rw [hLdef, halfLength]
        exact le_sqrt_of_sq_le (by nlinarith [sq_nonneg p]))
      simp only [outer] at h1
      nlinarith [norm_nonneg (sectionCoord bandProfile P)]
    have hsc : Continuous fun Q => ‖sectionCoord bandProfile Q‖ := by
      have hb := hh.continuous
      have hmk : ∀ {f g : ℝ × ℝ × ℝ → ℝ}, Continuous f → Continuous g →
          Continuous fun Q => (⟨f Q, g Q⟩ : ℂ) := fun hf hg =>
        Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)
      exact ((hmk (by fun_prop) (by fun_prop)).div (hmk (by fun_prop) (by fun_prop))
        fun Q => hh.mk_ne_zero Q.1).norm
    have hev : ∀ᶠ Q : ℝ × ℝ × ℝ in 𝓝 P, Knot.stereoInv (X.boxSpace x Q) ∈ E := by
      filter_upwards [(continuous_fst.abs.continuousAt (x := P)).eventually
          (eventually_lt_nhds (show |P.1| < 1 / 2 by rw [hP1]; linarith)),
        hsc.continuousAt.eventually (Ioo_mem_nhds hρr hρh)] with Q hQ1 hQ2
      have e := sectionPoint_sectionCoord hh Q
      have hn : ‖(‖sectionCoord bandProfile Q‖ : ℂ) *
          Complex.exp (sectionAngle bandProfile Q * Complex.I) - 1 + 1‖ =
            ‖sectionCoord bandProfile Q‖ := by
        rw [sub_add_cancel, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          norm_norm]
      have := (hround x Q.1 _ hQ1.le (hn.trans_le hQ2.2.le)).2 (hQ2.1.le.trans hn.ge)
      rwa [← neg_add_eq_sub, ← X.boxSpace_polar, e] at this
    refine hPE.2 (mem_interior_iff_mem_nhds.2 ?_)
    rw [← Knot.isOpenEmbedding_stereoInv.map_nhds_eq, Filter.mem_map]
    exact X.nhds_le_map_boxSpace x (show |P.1| < 2 by rw [hP1]; linarith)
      (show |P.2.1| < 2 from abs_lt.2 ⟨by linarith [hp.2], by linarith [hp.1]⟩)
      (Filter.mem_map.2 hev)
  have hl' : l = 0 := le_antisymm (not_lt.1 fun h => (htube h).not_ge hle) hl.1
  rw [hl0 hl'] at hle ⊢
  rw [sectionPoint_dist_sq] at hle
  set τ := innerParam crossingWidth p t with hτ
  obtain ⟨e1, -⟩ := innerRadius_mem hr.2 τ
  have hτr : innerRadius r τ = r := le_antisymm (le_of_mul_le_mul_right
    (le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hr.1.le hL0.le) hle) hL0) e1
  have hτm : τ ∈ Icc 0 (2 * π) := by
    by_contra hn
    have : 0 < excess τ := by
      rcases not_and_or.1 hn with h | h
      · rw [excess_of_nonpos (le_of_not_ge h)]
        linarith [not_le.1 h]
      · rw [excess_of_ge (not_le.1 h).le]
        linarith [not_le.1 h]
    have h2 : innerRadius r π < innerRadius r τ := innerRadius_lt hr.2 (by
      rwa [excess_of_mem ⟨pi_pos.le, by linarith [pi_pos]⟩])
    rw [innerRadius_of_mem ⟨pi_pos.le, by linarith [pi_pos]⟩, hτr] at h2
    exact lt_irrefl r h2
  refine ⟨x, τ, hτm, t, ht, ?_⟩
  rw [hτr, innerAngle_of_mem hτm, tubePoint, hτ, tubePlane_innerParam]

end SkeinStructure.StateSurface.BoxSystem

end
