/-
The sphere with solid tori over a plane set, and its projection to the second coordinate.
-/
import Canon.Bridge.Proofs.Kirby.DottedStraighten.Coordinates
import Canon.Lemmas.FundamentalGroup.ConjLoop
import Canon.Lemmas.Kirby.DottedBasic
import Canon.Lemmas.FundamentalGroup.FibrewiseRetraction

/-!
# Sphere pieces fibred over the disc

For a subset `P` of the closed unit disc and a part `B` of it away from the circle consider the
points of the closed 4-ball over `P` that are on the sphere or over `B`: a circle over each
interior point of `P`, a disc over the points of `B`, and a point over each point of the circle.
When `P` is path connected and contains a neighbourhood of the circle in the closed disc, the
projection to `P` is bijective on fundamental groups, because the circle over an interior point
shrinks along a path to the circle of the disc.

## Main results

* `Kirby.bijective_map_discFibredProj`: the projection is bijective on fundamental groups.
* `Kirby.pathConnectedSpace_discFibred`: the space over `P` is path connected.
-/

open Set Metric Topology Kirby.Straightening
open scoped unitInterval ComplexConjugate

noncomputable section

namespace Kirby

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The points of the closed ball over `P` that are on the sphere or over `B`. -/
def discFibred (P B : Set ℂ) : Set E4 :=
  {p | ‖p‖ ≤ 1 ∧ secondCoord p ∈ P ∧ (‖p‖ = 1 ∨ secondCoord p ∈ B)}

/-- The radius of the fibre of the ball over `w`. -/
def fibreRadius (w : ℂ) : ℝ := √(1 - ‖w‖ ^ 2)

/-- The point of the sphere over `w` with positive real first coordinate. -/
def rimSection (w : ℂ) : E4 := join (fibreRadius w) w

/-- The Cayley transform of the scaling of a half plane: a push of the disc without `-1` to `1`
that keeps the circle. -/
def cayleyPush (s : ℝ) (u : ℂ) : ℂ :=
  ((1 + u) - (1 - s : ℝ) * (1 - u)) / ((1 + u) + (1 - s : ℝ) * (1 - u))

/-- The radius of a fibre is continuous. -/
theorem continuous_fibreRadius : Continuous fibreRadius :=
  Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))

/-- The section is continuous. -/
theorem continuous_rimSection : Continuous rimSection :=
  continuous_join.comp ((Complex.continuous_ofReal.comp continuous_fibreRadius).prodMk
    continuous_id)

/-- A point of the ball over an interior point of the disc has radius at most that of the fibre,
with equality on the sphere. -/
theorem norm_firstCoord_le {p : E4} (hp : ‖p‖ ≤ 1) :
    ‖firstCoord p‖ ≤ fibreRadius (secondCoord p) ∧
      (‖p‖ = 1 → ‖firstCoord p‖ = fibreRadius (secondCoord p)) := by
  have h := norm_sq_eq p
  refine ⟨Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg p]), fun h1 => ?_⟩
  rw [h1] at h
  rw [fibreRadius, show 1 - ‖secondCoord p‖ ^ 2 = ‖firstCoord p‖ ^ 2 by linarith,
    Real.sqrt_sq (norm_nonneg _)]

/-- A point with first coordinate `R v`, `R` the radius of the fibre over `w` and `‖v‖ ≤ 1`,
is in the ball, and on the sphere when `‖v‖ = 1`. -/
theorem norm_join_le_one {w v : ℂ} (hw : ‖w‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖join (fibreRadius w * v) w‖ ≤ 1 ∧
      (‖v‖ = 1 → ‖join (fibreRadius w * v) w‖ = 1) := by
  have h0 : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have h := norm_sq_join (fibreRadius w * v) w
  rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, fibreRadius,
    Real.sq_sqrt h0] at h
  rw [fibreRadius]
  refine ⟨?_, fun h1 => ?_⟩
  · nlinarith [norm_nonneg (join (fibreRadius w * v) w),
      mul_le_of_le_one_right h0 (pow_le_one₀ (norm_nonneg v) hv (n := 2))]
  · rw [h1, one_pow, mul_one, sub_add_cancel] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- The section lies on the sphere. -/
theorem norm_rimSection {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖rimSection w‖ = 1 := by
  simpa [rimSection] using (norm_join_le_one (v := 1) hw (by simp)).2 norm_one

/-- At the start the push is the identity. -/
theorem cayleyPush_zero (u : ℂ) : cayleyPush 0 u = u := by
  simp [cayleyPush, show (1 + u) + (1 - u) = (2 : ℂ) by ring,
    show (1 + u) - (1 - u) = u * 2 by ring]

/-- At the end the push is `1`. -/
theorem cayleyPush_one {u : ℂ} (hu : u ≠ -1) : cayleyPush 1 u = 1 := by
  simp [cayleyPush, div_self (fun h => hu (by linear_combination h) : (1 + u : ℂ) ≠ 0)]

/-- The denominator of the push does not vanish. -/
theorem cayleyPush_den_ne_zero {s : ℝ} (hs : s ≤ 1) {u : ℂ} (hu : ‖u‖ ≤ 1) (hne : u ≠ -1) :
    (1 + u) + (1 - s : ℝ) * (1 - u) ≠ 0 := by
  intro h
  set k := 1 - s with hk
  have he : (((1 + k : ℝ)) : ℂ) = u * (((k - 1 : ℝ)) : ℂ) := by
    push_cast
    linear_combination h
  have hn := congrArg norm he
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (show (0 : ℝ) ≤ 1 + k by linarith)] at hn
  have hle : 1 + k ≤ |k - 1| := hn.le.trans (mul_le_of_le_one_left (abs_nonneg _) hu)
  have hk0 : k = 0 := by
    rcases abs_cases (k - 1) with h' | h' <;> linarith
  rw [hk0] at h
  exact hne (by linear_combination (norm := (push_cast; ring_nf)) h)

/-- The push keeps the closed disc and its circle. -/
theorem norm_cayleyPush {s : ℝ} (hs : s ≤ 1) {u : ℂ} (hu : ‖u‖ ≤ 1) (hne : u ≠ -1) :
    ‖cayleyPush s u‖ ≤ 1 ∧ (‖u‖ = 1 → ‖cayleyPush s u‖ = 1) := by
  have hden := norm_pos_iff.2 (cayleyPush_den_ne_zero hs hu hne)
  set a := (1 + u) - (1 - s : ℝ) * (1 - u)
  set b := (1 + u) + (1 - s : ℝ) * (1 - u)
  have key : ‖b‖ ^ 2 - ‖a‖ ^ 2 = 4 * (1 - s) * (1 - ‖u‖ ^ 2) := by
    simp only [a, b, Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  rw [cayleyPush, norm_div, div_le_one hden]
  refine ⟨?_, fun h1 => ?_⟩
  · nlinarith [norm_nonneg a, mul_nonneg (show 0 ≤ 4 * (1 - s) by linarith)
      (show 0 ≤ 1 - ‖u‖ ^ 2 by nlinarith [norm_nonneg u])]
  · rw [h1, one_pow, sub_self, mul_zero, sub_eq_zero] at key
    rw [(pow_left_inj₀ (norm_nonneg a) (norm_nonneg b) two_ne_zero).1 key.symm, div_self hden.ne']

variable {P B : Set ℂ} (hP : P ⊆ closedBall 0 1)
include hP

/-- A point of the ball over `P` with first coordinate `R v`, `‖v‖ ≤ 1`, is in the fibred set
when `‖v‖ = 1` or the point is over `B`. -/
theorem join_mem_discFibred {w v : ℂ} (hw : w ∈ P) (hv : ‖v‖ ≤ 1) (h : ‖v‖ = 1 ∨ w ∈ B) :
    join (fibreRadius w * v) w ∈ discFibred P B := by
  obtain ⟨h1, h2⟩ := norm_join_le_one (mem_closedBall_zero_iff.1 (hP hw)) hv
  exact ⟨h1, by rwa [secondCoord_join], h.imp h2 fun h => by rwa [secondCoord_join]⟩

omit hP in
/-- The projection of the fibred set. -/
def discFibredProj (P B : Set ℂ) : C(discFibred P B, P) :=
  ⟨fun p => ⟨secondCoord p.1, p.2.2.1⟩,
    (continuous_secondCoord'.comp continuous_subtype_val).subtype_mk _⟩

/-- The section of the fibred set. -/
def discFibredSection : C(P, discFibred P B) :=
  ⟨fun w => ⟨rimSection w, (norm_rimSection (mem_closedBall_zero_iff.1 (hP w.2))).le, by
    rw [rimSection, secondCoord_join]; exact w.2,
    Or.inl (norm_rimSection (mem_closedBall_zero_iff.1 (hP w.2)))⟩,
    (continuous_rimSection.comp continuous_subtype_val).subtype_mk _⟩

/-- Over the open disc and away from a direction, the points of the fibred set are pushed to the
section inside their fibres. -/
theorem exists_fibrePush (α : ℝ) :
    let U : Set (discFibred P B) := {p | ‖secondCoord p.1‖ < 1 ∧
      firstCoord p.1 / fibreRadius (secondCoord p.1) * Complex.exp (-(α : ℂ) * Complex.I) ≠ -1}
    IsOpen U ∧ ∃ G : C(U × I, discFibred P B),
      (∀ p, G (p, 0) = p.1) ∧
      (∀ p, G (p, 1) = discFibredSection hP (discFibredProj P B p.1)) ∧
      ∀ p s, discFibredProj P B (G (p, s)) = discFibredProj P B p.1 := by
  intro U
  set u : discFibred P B → ℂ := fun p => firstCoord p.1 / fibreRadius (secondCoord p.1)
  have hR : ∀ p : discFibred P B, ‖secondCoord p.1‖ < 1 → 0 < fibreRadius (secondCoord p.1) :=
    fun p hp => Real.sqrt_pos.2 (by nlinarith [norm_nonneg (secondCoord p.1)])
  have hu : ∀ p : discFibred P B, ‖secondCoord p.1‖ < 1 →
      ‖u p‖ ≤ 1 ∧ (‖p.1‖ = 1 → ‖u p‖ = 1) := fun p hp => by
    obtain ⟨h1, h2⟩ := norm_firstCoord_le p.2.1
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hR p hp).le, div_le_one (hR p hp)]
    exact ⟨h1, fun h => by rw [h2 h, div_self (hR p hp).ne']⟩
  have hopen : IsOpen {p : discFibred P B | ‖secondCoord p.1‖ < 1} :=
    isOpen_lt (continuous_secondCoord'.comp continuous_subtype_val).norm continuous_const
  have hcu : ContinuousOn u {p | ‖secondCoord p.1‖ < 1} :=
    (continuous_firstCoord.comp continuous_subtype_val).continuousOn.div
      (Complex.continuous_ofReal.comp (continuous_fibreRadius.comp
        (continuous_secondCoord'.comp continuous_subtype_val))).continuousOn
      fun p hp => Complex.ofReal_ne_zero.2 (hR p hp).ne'
  have he : ∀ β : ℝ, ‖Complex.exp ((β : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  have he' : ‖Complex.exp (-(α : ℂ) * Complex.I)‖ = 1 := by simpa using he (-α)
  refine ⟨(hcu.mul continuousOn_const).isOpen_inter_preimage hopen isOpen_compl_singleton, ?_⟩
  let H : U × I → ℂ := fun q => Complex.exp (((α * (1 - q.2) : ℝ) : ℂ) * Complex.I) *
    cayleyPush q.2 (u q.1.1 * Complex.exp (-(α : ℂ) * Complex.I))
  have hn : ∀ q : U × I, ‖H q‖ ≤ 1 ∧ (‖q.1.1.1‖ = 1 → ‖H q‖ = 1) := fun q => by
    obtain ⟨h1, h2⟩ := hu q.1.1 q.1.2.1
    have hb : ‖u q.1.1 * Complex.exp (-(α : ℂ) * Complex.I)‖ = ‖u q.1.1‖ := by
      rw [norm_mul, he', mul_one]
    obtain ⟨h3, h4⟩ := norm_cayleyPush q.2.2.2 (hb.symm ▸ h1) q.1.2.2
    simp only [H, norm_mul, he, one_mul]
    exact ⟨h3, fun h => h4 (hb.trans (h2 h))⟩
  have hcU : Continuous fun q : U × I => u q.1.1 :=
    hcu.comp_continuous (continuous_subtype_val.comp continuous_fst) fun q => q.1.2.1
  have hH : Continuous H := by
    have hb : Continuous fun q : U × I => u q.1.1 * Complex.exp (-(α : ℂ) * Complex.I) :=
      hcU.mul continuous_const
    refine (by fun_prop : Continuous fun q : U × I =>
      Complex.exp (((α * (1 - q.2) : ℝ) : ℂ) * Complex.I)).mul ?_
    exact ((continuous_const.add hb).sub ((Complex.continuous_ofReal.comp (by fun_prop)).mul
      (continuous_const.sub hb))).div
      ((continuous_const.add hb).add ((Complex.continuous_ofReal.comp (by fun_prop)).mul
        (continuous_const.sub hb)))
      fun q => cayleyPush_den_ne_zero q.2.2.2
        (by rw [norm_mul, he', mul_one]; exact (hu q.1.1 q.1.2.1).1) q.1.2.2
  refine ⟨⟨fun q => ⟨join (fibreRadius (secondCoord q.1.1.1) * H q) (secondCoord q.1.1.1),
    join_mem_discFibred hP q.1.1.2.2.1 (hn q).1 (q.1.1.2.2.2.imp (hn q).2 id)⟩,
    (continuous_join.comp (((Complex.continuous_ofReal.comp (continuous_fibreRadius.comp
      (continuous_secondCoord'.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_fst))))).mul hH).prodMk
      (continuous_secondCoord'.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_fst))))).subtype_mk _⟩, fun p => ?_, fun p => ?_,
    fun p s => Subtype.ext (secondCoord_join _ _)⟩
  · refine Subtype.ext (ext_coords ?_ (by simp))
    have hne : (fibreRadius (secondCoord p.1.1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (hR p.1 p.2.1).ne'
    simp only [ContinuousMap.coe_mk, firstCoord_join, H, cayleyPush_zero, u, Set.Icc.coe_zero,
      sub_zero, mul_one, neg_mul, Complex.exp_neg]
    field_simp
  · refine Subtype.ext ?_
    have hc := cayleyPush_one p.2.2
    rw [neg_mul] at hc
    simp [H, hc, discFibredSection, discFibredProj, rimSection, u]

omit hP in
/-- Turned back by its argument a number is not `-1`. -/
theorem mul_exp_neg_arg_ne (v : ℂ) :
    v * Complex.exp (-(Complex.arg v : ℂ) * Complex.I) ≠ -1 := fun h => by
  have hx : v * Complex.exp (-(Complex.arg v : ℂ) * Complex.I) = (‖v‖ : ℂ) := by
    nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I v]
    rw [mul_assoc, ← Complex.exp_add]
    simp
  have := congrArg Complex.re (hx.symm.trans h)
  simp at this
  linarith [norm_nonneg v]

/-- Every point is joined to the section inside its fibre. -/
theorem exists_fibrePath (x : discFibred P B) :
    ∃ a : Path x (discFibredSection hP (discFibredProj P B x)),
      ∀ t, discFibredProj P B (a t) = discFibredProj P B x := by
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 (hP x.2.2.1)) with hw | hw
  · set v := firstCoord x.1 / fibreRadius (secondCoord x.1)
    obtain ⟨-, G, h0, h1, hG⟩ := exists_fibrePush hP (B := B) (Complex.arg v)
    have hxU : x ∈ {p : discFibred P B | ‖secondCoord p.1‖ < 1 ∧
        firstCoord p.1 / fibreRadius (secondCoord p.1) *
          Complex.exp (-(Complex.arg v : ℂ) * Complex.I) ≠ -1} := ⟨hw, mul_exp_neg_arg_ne v⟩
    exact ⟨⟨⟨fun t => G (⟨x, hxU⟩, t), G.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      h0 _, h1 _⟩, fun t => hG _ t⟩
  · have hR : fibreRadius (secondCoord x.1) = 0 := by simp [fibreRadius, hw]
    have he : discFibredSection hP (discFibredProj P B x) = x := by
      refine Subtype.ext (ext_coords ?_ (by simp [discFibredSection, discFibredProj, rimSection]))
      have := (norm_firstCoord_le x.2.1).1
      rw [hR, norm_le_zero_iff] at this
      simp [discFibredSection, discFibredProj, rimSection, hR, this]
    exact ⟨(Path.refl x).cast rfl he, fun t => rfl⟩

/-- Two paths in one fibre with common ends are homotopic: over `B` the fibre is convex, and the
circle over another point shrinks along a path to the circle of the disc. -/
theorem homotopic_of_fibre [PathConnectedSpace P] (h1 : (1 : ℂ) ∈ P) {x y : discFibred P B}
    (a b : Path x y) (ha : ∀ t, discFibredProj P B (a t) = discFibredProj P B x)
    (hb : ∀ t, discFibredProj P B (b t) = discFibredProj P B x) : a.Homotopic b := by
  set w := secondCoord x.1
  have hwa : ∀ t, secondCoord (a t).1 = w := fun t => congrArg Subtype.val (ha t)
  have hwb : ∀ t, secondCoord (b t).1 = w := fun t => congrArg Subtype.val (hb t)
  by_cases hB : w ∈ B
  · have hmem : ∀ q : I × I,
        (1 - (q.1 : ℝ)) • (a q.2).1 + (q.1 : ℝ) • (b q.2).1 ∈ discFibred P B := fun q => by
      have hs : secondCoord ((1 - (q.1 : ℝ)) • (a q.2).1 + (q.1 : ℝ) • (b q.2).1) = w := by
        have ha' := hwa q.2
        have hb' := hwb q.2
        simp only [secondCoord, Complex.ext_iff] at ha' hb' ⊢
        simp [ha'.1, ha'.2, hb'.1, hb'.2, w, secondCoord]
        constructor <;> ring
      refine ⟨?_, by rw [hs]; exact x.2.2.1, Or.inr (by rwa [hs])⟩
      exact mem_closedBall_zero_iff.1 (convex_closedBall (0 : E4) 1
        (mem_closedBall_zero_iff.2 (a q.2).2.1) (mem_closedBall_zero_iff.2 (b q.2).2.1)
        (by linarith [q.1.2.2]) q.1.2.1 (by ring))
    refine ⟨{
      toFun := fun q => ⟨_, hmem q⟩
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      map_zero_left := fun t => Subtype.ext (by simp)
      map_one_left := fun t => Subtype.ext (by simp)
      prop' := fun s t ht => Subtype.ext ?_ }⟩
    rcases ht with rfl | ht
    · simp [← add_smul]
    · rw [Set.mem_singleton_iff] at ht
      simp [ht, ← add_smul]
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 (hP x.2.2.1)) with hw | hw
  swap
  · suffices h : a = b by rw [h]
    ext1
    funext t
    have key : ∀ p : discFibred P B, secondCoord p.1 = w → firstCoord p.1 = 0 := fun p hp => by
      have h := (norm_firstCoord_le p.2.1).1
      rw [hp, show fibreRadius w = 0 by simp [fibreRadius, w, hw], norm_le_zero_iff] at h
      exact h
    exact Subtype.ext (ext_coords (by rw [key _ (hwa t), key _ (hwb t)])
      ((hwa t).trans (hwb t).symm))
  let c : Path (⟨w, x.2.2.1⟩ : P) ⟨1, h1⟩ := PathConnectedSpace.somePath _ _
  have hR : 0 < fibreRadius w := Real.sqrt_pos.2 (by nlinarith [norm_nonneg w])
  have hu : ∀ p : discFibred P B, secondCoord p.1 = w →
      ‖firstCoord p.1 / fibreRadius w‖ = 1 := fun p hp => by
    have h := (norm_firstCoord_le p.2.1).2 (p.2.2.2.resolve_right (hp ▸ hB))
    rw [hp] at h
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, h, div_self hR.ne']
  let K : {p : discFibred P B // secondCoord p.1 = w} × I → discFibred P B := fun q =>
    ⟨join (fibreRadius (c q.2 : ℂ) * (firstCoord q.1.1.1 / fibreRadius w)) (c q.2 : ℂ),
      join_mem_discFibred hP (c q.2).2 (hu _ q.1.2).le (Or.inl (hu _ q.1.2))⟩
  have hK : Continuous K := (continuous_join.comp (((Complex.continuous_ofReal.comp
    (continuous_fibreRadius.comp (continuous_subtype_val.comp
      (c.continuous.comp continuous_snd)))).mul ((continuous_firstCoord.comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))).div_const
          _)).prodMk (continuous_subtype_val.comp (c.continuous.comp continuous_snd)))).subtype_mk _
  have hK0 : ∀ p, K (p, 0) = p.1 := fun p => Subtype.ext (ext_coords
    (by simp [K, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hR.ne')])
    (by simp [K, p.2]))
  let pole : discFibred P B := discFibredSection hP ⟨1, h1⟩
  have hK1 : ∀ p, K (p, 1) = pole := fun p => Subtype.ext (by
    simp [K, pole, discFibredSection, rimSection, fibreRadius])
  have hy : secondCoord y.1 = w := by simpa using hwa 1
  let A : ∀ p : {p : discFibred P B // secondCoord p.1 = w}, Path p.1 pole := fun p =>
    ⟨⟨fun t => K (p, t), hK.comp (continuous_const.prodMk continuous_id)⟩, hK0 p, hK1 p⟩
  have key : ∀ (f : Path x y) (hf : ∀ t, secondCoord (f t).1 = w),
      (f.trans (A ⟨y, hy⟩)).Homotopic ((A ⟨x, rfl⟩).trans (Path.refl pole)) := fun f hf =>
    Path.Homotopic.of_square ⟨fun q => K (⟨f q.1, hf q.1⟩, q.2),
      hK.comp (((f.continuous.comp continuous_fst).subtype_mk _).prodMk continuous_snd)⟩
      f (A ⟨y, hy⟩) (A ⟨x, rfl⟩) (Path.refl pole) (fun s => (hK0 ⟨f s, hf s⟩).symm)
      (fun s => congrArg (fun p => K (p, s)) (Subtype.ext f.target.symm))
      (fun s => congrArg (fun p => K (p, s)) (Subtype.ext f.source.symm))
      (fun s => (hK1 _).symm)
  have h := Path.Homotopic.Quotient.eq.2 ((key a hwa).trans (key b hwb).symm)
  simp only [Path.Homotopic.Quotient.mk_trans] at h
  have h' := congrArg
    (fun q => q.trans (Path.Homotopic.Quotient.mk (A ⟨y, hy⟩)).symm) h
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] at h'
  exact Path.Homotopic.Quotient.eq.1 h'

omit hP in
/-- The second coordinate is 1-Lipschitz. -/
theorem norm_secondCoord_sub_le (p q : E4) : ‖secondCoord p - secondCoord q‖ ≤ ‖p - q‖ := by
  rw [← show secondCoord (p - q) = secondCoord p - secondCoord q by
    apply Complex.ext <;> simp [secondCoord]]
  nlinarith [norm_sq_eq (p - q), norm_nonneg (p - q), norm_nonneg (secondCoord (p - q)),
    sq_nonneg ‖firstCoord (p - q)‖]

omit hP in
/-- Two paths near a point of the sphere with common ends are homotopic, along great arcs, if
the points of the sphere near it lie in the fibred set. -/
theorem homotopic_of_cap {x : discFibred P B} {r : ℝ} (hxn : ‖x.1‖ = 1) (hr : r ≤ 1 / 4)
    (hP' : ∀ v : ℂ, ‖v‖ ≤ 1 → ‖v - secondCoord x.1‖ < 2 * r → v ∈ P)
    (hnear : ∀ p : discFibred P B, ‖p.1 - x.1‖ < r → ‖p.1‖ = 1)
    {y z : discFibred P B} (a b : Path y z) (ha : ∀ t, ‖(a t).1 - x.1‖ < r)
    (hb : ∀ t, ‖(b t).1 - x.1‖ < r) : a.Homotopic b := by
  set L : I × I → E4 := fun q => (1 - (q.1 : ℝ)) • (a q.2).1 + (q.1 : ℝ) • (b q.2).1 with hLdef
  have hL : ∀ q, ‖L q - x.1‖ < r := fun q => mem_ball_iff_norm.1 (convex_ball x.1 r
    (mem_ball_iff_norm.2 (ha q.2)) (mem_ball_iff_norm.2 (hb q.2))
    (by linarith [q.1.2.2]) q.1.2.1 (by ring))
  have hdist : ∀ q, |1 - ‖L q‖| < r := fun q => by
    rw [← hxn]
    exact (abs_norm_sub_norm_le _ _).trans_lt (norm_sub_rev x.1 (L q) ▸ hL q)
  have hL0 : ∀ q, ‖L q‖ ≠ 0 := fun q => by
    linarith [(abs_lt.1 (hdist q)).2]
  have hN : ∀ q, ‖‖L q‖⁻¹ • L q‖ = 1 := fun q => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hL0 q)]
  have hd : ∀ q, ‖‖L q‖⁻¹ • L q - x.1‖ < 2 * r := fun q => by
    have h1 : ‖‖L q‖⁻¹ • L q - L q‖ = |1 - ‖L q‖| := by
      rw [show ‖L q‖⁻¹ • L q - L q = (‖L q‖⁻¹ - 1) • L q by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs]
      conv_lhs => arg 2; rw [← abs_of_nonneg (norm_nonneg (L q))]
      rw [← abs_mul, sub_mul, inv_mul_cancel₀ (hL0 q), one_mul]
    calc _ ≤ ‖‖L q‖⁻¹ • L q - L q‖ + ‖L q - x.1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < 2 * r := by linarith [hL q, hdist q]
  have hmem : ∀ q, ‖L q‖⁻¹ • L q ∈ discFibred P B := fun q =>
    ⟨(hN q).le, hP' _ ((norm_secondCoord_le _).trans (hN q).le)
      ((norm_secondCoord_sub_le _ _).trans_lt (hd q)), Or.inl (hN q)⟩
  have hc : Continuous L := by fun_prop
  refine ⟨{
    toFun := fun q => ⟨_, hmem q⟩
    continuous_toFun := ((hc.norm.inv₀ hL0).smul hc).subtype_mk _
    map_zero_left := fun t => Subtype.ext (by simp [hLdef, hnear _ (ha t)])
    map_one_left := fun t => Subtype.ext (by simp [hLdef, hnear _ (hb t)])
    prop' := fun s t ht => Subtype.ext ?_ }⟩
  have hab : (b t).1 = (a t).1 := by
    rcases ht with rfl | ht
    · simp
    · rw [Set.mem_singleton_iff] at ht
      simp [ht]
  simp [hLdef, hab, ← add_smul, hnear _ (ha t)]

/-- Near every point the paths are pushed to the section inside fibres. -/
theorem exists_local_push
    (hrim : ∀ w : ℂ, ‖w‖ = 1 → ∃ δ > 0, ∀ v, ‖v‖ ≤ 1 → ‖v - w‖ < δ → v ∈ P ∧ v ∉ B)
    (x : discFibred P B) :
    ∃ W ∈ 𝓝 x, ∀ {y z : discFibred P B} (γ : Path y z), (∀ t, γ t ∈ W) →
      ∃ (a : Path y (discFibredSection hP (discFibredProj P B y)))
        (b : Path z (discFibredSection hP (discFibredProj P B z))),
        (∀ t, discFibredProj P B (a t) = discFibredProj P B y) ∧
        (∀ t, discFibredProj P B (b t) = discFibredProj P B z) ∧
        (γ.trans b).Homotopic
          (a.trans (γ.map ((discFibredSection hP).comp (discFibredProj P B)).continuous)) := by
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 (hP x.2.2.1)) with hw | hw
  · set v := firstCoord x.1 / fibreRadius (secondCoord x.1)
    obtain ⟨hU, G, h0, h1', hG⟩ := exists_fibrePush hP (B := B) (Complex.arg v)
    have hxU : ‖secondCoord x.1‖ < 1 ∧
        v * Complex.exp (-(Complex.arg v : ℂ) * Complex.I) ≠ -1 := ⟨hw, mul_exp_neg_arg_ne v⟩
    refine ⟨_, hU.mem_nhds hxU, fun {y z} γ hγ => ?_⟩
    have hy := hγ 0
    rw [γ.source] at hy
    have hz := hγ 1
    rw [γ.target] at hz
    let a : Path y (discFibredSection hP (discFibredProj P B y)) :=
      ⟨⟨fun t => G (⟨y, hy⟩, t), G.continuous.comp (continuous_const.prodMk continuous_id)⟩,
        h0 _, h1' _⟩
    let b : Path z (discFibredSection hP (discFibredProj P B z)) :=
      ⟨⟨fun t => G (⟨z, hz⟩, t), G.continuous.comp (continuous_const.prodMk continuous_id)⟩,
        h0 _, h1' _⟩
    refine ⟨a, b, fun t => hG _ t, fun t => hG _ t, ?_⟩
    exact Path.Homotopic.of_square ⟨fun q => G (⟨γ q.1, hγ q.1⟩, q.2),
      G.continuous.comp (((γ.continuous.comp continuous_fst).subtype_mk _).prodMk continuous_snd)⟩
      γ b a (γ.map ((discFibredSection hP).comp (discFibredProj P B)).continuous)
      (fun s => (h0 ⟨γ s, hγ s⟩).symm)
      (fun s => congrArg (fun p => G (p, s))
        (Subtype.ext (a1 := ⟨z, hz⟩) (a2 := ⟨γ 1, hγ 1⟩) γ.target.symm))
      (fun s => congrArg (fun p => G (p, s))
        (Subtype.ext (a1 := ⟨y, hy⟩) (a2 := ⟨γ 0, hγ 0⟩) γ.source.symm))
      (fun s => (h1' ⟨γ s, hγ s⟩).symm)
  · obtain ⟨δ, hδ, hδP⟩ := hrim _ hw
    set r := min (δ / 2) (1 / 4)
    have hr : 0 < r := lt_min (by linarith) (by norm_num)
    have hrδ : 2 * r ≤ δ := by linarith [min_le_left (δ / 2) (1 / 4)]
    have hr4 : r ≤ 1 / 4 := min_le_right _ _
    have hx1 : firstCoord x.1 = 0 := by
      have h := (norm_firstCoord_le x.2.1).1
      rwa [show fibreRadius (secondCoord x.1) = 0 by simp [fibreRadius, hw],
        norm_le_zero_iff] at h
    have hxn : ‖x.1‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by
      rw [norm_sq_eq, hx1, hw]; simp)
    have hsc := norm_secondCoord_sub_le
    -- the points near `x` are on the sphere
    have hnear : ∀ p : discFibred P B, ‖p.1 - x.1‖ < r → ‖p.1‖ = 1 := fun p hp =>
      p.2.2.2.resolve_right (hδP _ (mem_closedBall_zero_iff.1 (hP p.2.2.1))
        (((hsc _ _).trans_lt hp).trans_le (by linarith))).2
    have hcap : ∀ {y z : discFibred P B} (a b : Path y z), (∀ t, ‖(a t).1 - x.1‖ < r) →
        (∀ t, ‖(b t).1 - x.1‖ < r) → a.Homotopic b := fun a b ha hb =>
      homotopic_of_cap hxn hr4 (fun v hv hd => (hδP v hv (hd.trans_le hrδ)).1) hnear a b ha hb
    refine ⟨{p | ‖p.1 - x.1‖ < r}, (isOpen_lt (continuous_subtype_val.sub
      continuous_const).norm continuous_const).mem_nhds (by simpa using hr),
      fun {y z} γ hγ => ?_⟩
    -- fibres through points near `x` stay near `x`
    have hfib : ∀ p q : discFibred P B, ‖p.1 - x.1‖ < r → secondCoord q.1 = secondCoord p.1 →
        ‖q.1 - x.1‖ < r := fun p q hp hq => by
      have hd : ∀ e : E4, ‖e - x.1‖ ^ 2 =
          ‖firstCoord e‖ ^ 2 + ‖secondCoord e - secondCoord x.1‖ ^ 2 := fun e => by
        rw [norm_sq_eq]
        congr 3
        · have h := hx1
          simp only [firstCoord, Complex.ext_iff] at h ⊢
          simp_all
      have h1 := (norm_firstCoord_le q.2.1).1
      rw [hq, ← (norm_firstCoord_le p.2.1).2 (hnear p hp)] at h1
      have h2 := hd q.1
      rw [hq] at h2
      nlinarith [hd p.1, norm_nonneg (q.1 - x.1), norm_nonneg (p.1 - x.1),
        norm_nonneg (firstCoord q.1)]
    obtain ⟨a, ha⟩ := exists_fibrePath hP y
    obtain ⟨b, hb⟩ := exists_fibrePath hP z
    have hy : ‖y.1 - x.1‖ < r := by simpa using hγ 0
    have hz : ‖z.1 - x.1‖ < r := by simpa using hγ 1
    refine ⟨a, b, ha, hb, hcap _ _ (fun t => ?_) fun t => ?_⟩
    · simp only [Path.trans_apply]
      split_ifs
      exacts [hγ _, hfib z _ hz (congrArg Subtype.val (hb _))]
    · simp only [Path.trans_apply]
      split_ifs
      exacts [hfib y _ hy (congrArg Subtype.val (ha _)),
        hfib _ _ (hγ _) (secondCoord_join _ _)]

/-- **Projection to the disc.**  The projection of the points of the ball over `P` that are on
the sphere or over `B` is bijective on fundamental groups. -/
theorem bijective_map_discFibredProj [PathConnectedSpace P] (h1 : (1 : ℂ) ∈ P)
    (hrim : ∀ w : ℂ, ‖w‖ = 1 → ∃ δ > 0, ∀ v, ‖v‖ ≤ 1 → ‖v - w‖ < δ → v ∈ P ∧ v ∉ B)
    (x : discFibred P B) :
    Function.Bijective (FundamentalGroup.map (discFibredProj P B) x) :=
  FundamentalGroup.bijective_map_of_fibrewise (s := discFibredSection hP)
    (fun _ => Subtype.ext (secondCoord_join _ _)) (exists_fibrePath hP)
    (fun a b => homotopic_of_fibre hP h1 a b) (exists_local_push hP hrim) x

/-- The fibred set over a path connected set is path connected. -/
theorem pathConnectedSpace_discFibred [PathConnectedSpace P] :
    PathConnectedSpace (discFibred P B) :=
  pathConnectedSpace_of_fibrewise (s := discFibredSection hP) fun x =>
    ⟨(exists_fibrePath hP x).choose⟩

end Kirby

end
