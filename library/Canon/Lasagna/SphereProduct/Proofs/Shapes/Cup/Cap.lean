/-
The cup of a further pair is injective beside an old strand.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Cup.Zigzag

/-!
# The cup and the cap

The zigzag crosses the radius `1/2` at three parameters.  Below that radius it is the old strand
and the cup of the further pair, above it a cap with the return of the old strand.  So the cup,
followed by the cap, has an injective map, and so has the cup.

## Main definitions and results

* `Lasagna.Cup.cupShape P β`: the shape of the cup beside the old strands.
* `Lasagna.Cup.exists_cupDiagram`: its diagram.
* `Lasagna.Cup.injective_totalMap_cup`: its map is injective.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Filter

noncomputable section

namespace Lasagna.Cup

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} (P : Strand k)

/-- The valley of the zigzag, scaled to end on the unit sphere. -/
def cupCurve (β u : ℝ) : ℝ × ℂ := (2 * (zigCurve P β u).1, (zigCurve P β u).2)

/-- The shape of the cup beside the old strands. -/
def cupShape (β : ℝ) : Shape m :=
  Shape.strands k (Shape.constPath k) (Icc (2 / 3) 1) ∪
    Shape.arc P.1 (cupCurve P β) (signedIcc P.direction 0 Real.pi)

theorem direction_mul_cancel (x : ℝ) : P.direction * (P.direction * x) = x := by
  rcases P.direction_eq with h | h <;> simp [h]

theorem contDiff_cupCurve (β : ℝ) : ContDiff ℝ ∞ (cupCurve P β) :=
  (contDiff_const.mul (contDiff_zigCurve P β).fst).prodMk (contDiff_zigCurve P β).snd

theorem deriv_cupCurve (β u : ℝ) : deriv (cupCurve P β) u =
    (2 * (deriv (zigCurve P β) u).1, (deriv (zigCurve P β) u).2) := by
  have h := ((contDiff_zigCurve P β).differentiable (by simp) u).hasDerivAt
  exact (((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt u h).const_mul 2 |>.prodMk
    ((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt u h)).deriv

variable {β : ℝ} (hβ : β ∈ Ioc (0 : ℝ) (1 / 16))
  (hre : ∀ t, |t| ≤ β → (deriv (strandPoint P) t).re ≠ 0)

include hβ in
/-- The slopes of the height at its zeros and at the end. -/
theorem deriv_height_ends : deriv (height β) (-Real.pi) = 1 ∧ deriv (height β) 0 < 0 ∧
    deriv (height β) Real.pi = 1 ∧ deriv (height β) (2 * Real.pi) = 1 := by
  obtain ⟨hβ0, hβ'⟩ := hβ
  have hπ := Real.pi_gt_three
  have hone : ∀ c t : ℝ, (height β =ᶠ[𝓝 t] fun x => x + c) → deriv (height β) t = 1 :=
    fun c t h => by rw [h.deriv_eq]; simp
  refine ⟨hone Real.pi _ ?_, ?_, hone (-Real.pi) _ ?_, hone Real.pi _ ?_⟩
  · filter_upwards [Iio_mem_nhds (show -Real.pi < -β by linarith)] with x hx
    rw [height, step_of_le hβ0 (le_of_lt hx)]; ring
  · have e : height β =ᶠ[𝓝 0] fun x => (1 - Real.pi / β) * x := by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (show 0 < β / 4 by linarith)] with x hx
      exact (height_linear hβ0 hβ').1 (by simpa [Real.dist_eq] using hx)
    rw [e.deriv_eq, ((hasDerivAt_id' (0 : ℝ)).const_mul _).deriv, mul_one, sub_neg, lt_div_iff₀ hβ0]
    linarith
  · filter_upwards [Metric.closedBall_mem_nhds Real.pi hβ0] with x hx
    rw [(height_linear hβ0 hβ').2 (by simpa [Real.dist_eq] using hx)]; ring
  · filter_upwards [Ioi_mem_nhds (show Real.pi + 2 * β < 2 * Real.pi by linarith)] with x hx
    rw [height, step_of_ge hβ0 (le_of_lt hx)]; ring

include hβ in
/-- The places of the zigzag over the radius `1/2` and its end. -/
theorem zigCurve_ends :
    zigCurve P β (P.direction * -Real.pi) = (1 / 2, P.point) ∧
    zigCurve P β (P.direction * 0) = (1 / 2, (startEnd P).point) ∧
    zigCurve P β (P.direction * Real.pi) = (1 / 2, (lastEnd P).point) ∧
    zigCurve P β (P.direction * (2 * Real.pi)) = (1, P.point) := by
  obtain ⟨hβ0, hβ'⟩ := hβ
  have hπ := Real.pi_gt_three
  obtain ⟨z1, z2, z3⟩ := height_zeros hβ0 hβ'
  obtain ⟨e1, e2⟩ := strandPoint_ends P
  simp only [zigCurve, direction_mul_cancel]
  refine ⟨Prod.ext (by rw [z1]; simp) (strandPlace_of_outside P (.inl (by linarith))),
    Prod.ext (by rw [z2]; simp) ?_, Prod.ext (by rw [z3]; simp) ?_, Prod.ext ?_
      (strandPlace_of_outside P (.inr (by linarith)))⟩
  · rw [strandPlace_of_mem P ⟨by linarith, by linarith⟩, e1]
  · rw [strandPlace_of_mem P ⟨by linarith, by linarith⟩, e2]
  · rw [height, step_of_ge hβ0 (by linarith)]
    field_simp
    ring

include hβ in
/-- The velocity of the zigzag in the radius at those places is directed like the strands. -/
theorem deriv_zigCurve_ends :
    0 < P.direction * (deriv (zigCurve P β) (P.direction * -Real.pi)).1 ∧
    0 < -P.direction * (deriv (zigCurve P β) (P.direction * 0)).1 ∧
    0 < P.direction * (deriv (zigCurve P β) (P.direction * Real.pi)).1 ∧
    0 < P.direction * (deriv (zigCurve P β) (P.direction * (2 * Real.pi))).1 := by
  obtain ⟨h1, h2, h3, h4⟩ := deriv_height_ends hβ
  have key : ∀ t, P.direction * (deriv (zigCurve P β) (P.direction * t)).1 =
      deriv (height β) t / (6 * Real.pi) := fun t => by
    rw [(hasDerivAt_zigCurve P β _).deriv, direction_mul_cancel]
    show P.direction * (P.direction * deriv (height β) t / (6 * Real.pi)) = _
    rw [mul_div_assoc, direction_mul_cancel]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [key, h1]; positivity
  · rw [neg_mul, key, neg_pos]
    exact div_neg_of_neg_of_pos h2 (by positivity)
  · rw [key, h3]; positivity
  · rw [key, h4]; positivity

include hβ hre in
/-- **The cup has a diagram.** -/
theorem exists_cupDiagram (T : Knot.Tube L) :
    ∃ D : Diagram (fun _ : Unit => cable T k) (cable T (addPair k P.1)),
      (∀ x, (D.ball ()).toFun x = (2 / 3 : ℝ) • x) ∧ D.surface.HasShape T (cupShape P β) := by
  obtain ⟨hβ0, hβ'⟩ := id hβ
  have hπ := Real.pi_gt_three
  have h6 : (0 : ℝ) < 6 * Real.pi := by positivity
  obtain ⟨lo, hi, hlt, e, hends⟩ := exists_signedIcc_eq P.direction_eq Real.pi_pos
  have hmem : ∀ u ∈ Icc lo hi, P.direction * u ∈ Icc (0 : ℝ) Real.pi := fun u hu =>
    (mem_signedIcc P.direction_eq).1 (e ▸ hu)
  have hplace : ∀ u ∈ Icc lo hi,
      (zigCurve P β u).2 = strandPoint P (P.direction * u) := fun u hu =>
    strandPlace_of_mem P ⟨by linarith [(hmem u hu).1], by linarith [(hmem u hu).2]⟩
  have hnonpos : ∀ t ∈ Icc (0 : ℝ) Real.pi, height β t ≤ 0 := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, (height_zeros hβ0 hβ').2.1]
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · rw [h', (height_zeros hβ0 hβ').2.2]
    exact ((height_sign hβ0 hβ' t).1 ⟨h, h'⟩).le
  obtain ⟨-, z0, zπ, -⟩ := zigCurve_ends P hβ
  obtain ⟨-, d0, dπ, -⟩ := deriv_zigCurve_ends P hβ
  have hend0 : cupCurve P β (P.direction * 0) = (1, (startEnd P).point) ∧
      0 < (startEnd P).direction * (deriv (cupCurve P β) (P.direction * 0)).1 := by
    rw [deriv_cupCurve, (startEnd_spec P).2, cupCurve, z0]
    exact ⟨by norm_num, by nlinarith⟩
  have hendπ : cupCurve P β (P.direction * Real.pi) = (1, (lastEnd P).point) ∧
      0 < (lastEnd P).direction * (deriv (cupCurve P β) (P.direction * Real.pi)).1 := by
    rw [deriv_cupCurve, (lastEnd_spec P).2, cupCurve, zπ]
    exact ⟨by norm_num, by nlinarith⟩
  have hprof := Shape.isProfile_layers (k := k) (l := addPair k P.1) (β := Unit) (r := 2 / 3)
    (by norm_num) (Shape.constPath k) (fun _ => contDiff_const) (Strand.old P.1)
    (fun a => ⟨(Strand.old_spec k _ a).1, (Strand.old_spec k _ a).2.2⟩) (fun _ => rfl)
    (fun a => (Strand.old_spec k _ a).2.1.symm)
    (fun a b _ _ hab h => Strand.point_injective hab h) (fun _ => P.1) (fun _ => cupCurve P β)
    (fun _ => contDiff_cupCurve P β) (fun _ => lo) (fun _ => hi) (fun _ => hlt)
    (fun _ u hu => by
      obtain ⟨g1, -⟩ := height_mem hβ0 hβ'
        (t := P.direction * u) ⟨by linarith [(hmem u hu).1], by linarith [(hmem u hu).2]⟩
      have g2 := hnonpos _ (hmem u hu)
      refine ⟨?_, ?_⟩ <;> simp only [cupCurve, zigCurve]
      · have := (lt_div_iff₀ h6).2 (show -(1 / 6 : ℝ) * (6 * Real.pi) <
          height β (P.direction * u) by linarith)
        linarith
      · have := div_nonpos_of_nonpos_of_nonneg g2 h6.le
        linarith)
    (fun _ u hu => by
      have ht := hmem u (Ioo_subset_Icc_self hu)
      have hne : ∀ x, P.direction * u = x → u = P.direction * x := fun x hx => by
        rw [← hx, direction_mul_cancel]
      have ht' : P.direction * u ∈ Ioo (0 : ℝ) Real.pi := by
        refine ⟨lt_of_le_of_ne ht.1 fun h => ?_, lt_of_le_of_ne ht.2 fun h => ?_⟩
        · rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            linarith [hne 0 h.symm, hu.1, hu.2]
        · rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            linarith [hne Real.pi h, hu.1, hu.2]
      have := div_neg_of_neg_of_pos ((height_sign hβ0 hβ' _).1 ht') h6
      simp only [cupCurve, zigCurve]
      linarith)
    (fun _ u _ h => by
      rw [deriv_cupCurve] at h ⊢
      exact zigCurve_re_ne_zero P hβ hre (by simpa using h))
    (fun _ _ u hu v hv _ h => by
      have h2 := congrArg Prod.snd h
      simp only [cupCurve, hplace u hu, hplace v hv] at h2
      have := point_injective (startRadius_mem P) (endRadius_mem P) P.direction_eq
        ⟨by linarith [(hmem u hu).1], by linarith [(hmem u hu).2]⟩
        ⟨by linarith [(hmem v hv).1], by linarith [(hmem v hv).2]⟩ h2
      exact ⟨rfl, mul_left_cancel₀ P.direction_ne_zero this⟩)
    (fun a _ u hu ha h => point_notMem_arc a ha (by
      rw [← strandPoint_image]
      exact ⟨_, hmem u hu, (hplace u hu).symm.trans h⟩))
    (fun _ u hu => by
      rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hu with rfl | rfl
      exacts [⟨startEnd P, (startEnd_spec P).1.symm, hend0⟩,
        ⟨lastEnd P, (lastEnd_spec P).1.symm, hendπ⟩,
        ⟨lastEnd P, (lastEnd_spec P).1.symm, hendπ⟩,
        ⟨startEnd P, (startEnd_spec P).1.symm, hend0⟩])
    (fun a => by
      rcases Strand.old_or_new k P.1 a with h | h
      · exact .inl h
      refine .inr ⟨(), ?_⟩
      rcases (ends_new P a).2 h with rfl | rfl
      · refine ⟨P.direction * 0, ?_, (startEnd_spec P).1.symm, hend0.1⟩
        rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [.inl rfl, .inr rfl]
      · refine ⟨P.direction * Real.pi, ?_, (lastEnd_spec P).1.symm, hendπ.1⟩
        rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [.inr rfl, .inl rfl])
  obtain ⟨D, hDb, hD⟩ := hprof.exists_diagram T ⟨by norm_num, by norm_num⟩
  rw [Shape.ofCurves_layers (w := Shape.constPath k) (by norm_num) (fun _ => hlt)
    (fun _ => differentiable_const _)
    (fun _ => (contDiff_cupCurve P β).differentiable (by simp)), iUnion_const, ← e] at hD
  exact ⟨D, hDb, hD⟩

/-- An arc run at an affine speed. -/
theorem arc_comp_affine (i : Fin m) {M : ℝ → ℝ × ℂ} (hM : Differentiable ℝ M) {lo hi : ℝ}
    (h : lo < hi) :
    Shape.arc i (fun u => M (lo + (hi - lo) * u)) (Icc 0 1) = Shape.arc i M (Icc lo hi) := by
  have hd : ∀ u, deriv (fun u => M (lo + (hi - lo) * u)) u =
      (hi - lo) • deriv M (lo + (hi - lo) * u) := fun u => by
    have h : HasDerivAt (fun u => lo + (hi - lo) * u) (hi - lo) u := by
      simpa using ((hasDerivAt_id u).const_mul (hi - lo)).const_add lo
    exact ((hM _).hasDerivAt.scomp u h).deriv
  have h0 : 0 < hi - lo := sub_pos.2 h
  ext q
  constructor
  · rintro ⟨u, hu, c, hc, rfl⟩
    exact ⟨lo + (hi - lo) * u, ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩, c * (hi - lo),
      mul_pos hc h0,
      by rw [hd, smul_smul]⟩
  · rintro ⟨v, hv, c, hc, rfl⟩
    have e : lo + (hi - lo) * ((v - lo) / (hi - lo)) = v := by field_simp; ring
    refine ⟨(v - lo) / (hi - lo), ⟨div_nonneg (by linarith [hv.1]) h0.le,
      (div_le_one h0).2 (by linarith [hv.2])⟩, c / (hi - lo), div_pos hc h0, ?_⟩
    dsimp only
    rw [hd, e, smul_smul, div_mul_cancel₀ c h0.ne']

include hβ hre in
/-- The cap with the return of the old strand, over the radii from `1/2`. -/
theorem exists_capDiagram (T : Knot.Tube L)
    (hinj : InjOn (zigCurve P β) (signedIcc P.direction (-(2 * Real.pi)) (2 * Real.pi))) :
    ∃ D : Diagram (fun _ : Unit => cable T (addPair k P.1)) (cable T k),
      (∀ x, (D.ball ()).toFun x = (1 / 2 : ℝ) • x) ∧ D.surface.HasShape T
        (otherShape P (Icc (1 / 2) 1) ∪
          (Shape.arc P.1 (zigCurve P β) (signedIcc P.direction (-Real.pi) 0) ∪
            Shape.arc P.1 (zigCurve P β) (signedIcc P.direction Real.pi (2 * Real.pi)))) := by
  obtain ⟨hβ0, hβ'⟩ := id hβ
  have hπ := Real.pi_gt_three
  have h6 : (0 : ℝ) < 6 * Real.pi := by positivity
  let ta : Bool → ℝ := fun b => cond b Real.pi (-Real.pi)
  let tb : Bool → ℝ := fun b => cond b (2 * Real.pi) 0
  have hab : ∀ b, ta b < tb b := fun b => by cases b <;> simp [ta, tb] <;> linarith
  choose lo hi hlt he hends using fun b => exists_signedIcc_eq P.direction_eq (hab b)
  let comp : {a : Strand k // a ≠ P} ⊕ Bool → Fin m := Sum.elim (fun a => a.1.1) fun _ => P.1
  let curve : {a : Strand k // a ≠ P} ⊕ Bool → ℝ → ℝ × ℂ :=
    Sum.elim (fun a u => (Shape.strandRadius (1 / 2) a.1 u, a.1.point))
      fun b u => zigCurve P β (lo b + (hi b - lo b) * u)
  have hpar : ∀ b, ∀ u ∈ Icc (0 : ℝ) 1,
      P.direction * (lo b + (hi b - lo b) * u) ∈ Icc (ta b) (tb b) := fun b u hu =>
    (mem_signedIcc P.direction_eq).1 (he b ▸
      ⟨by nlinarith [hu.1, hlt b], by nlinarith [hu.2, hlt b]⟩)
  have hpar' : ∀ b, ∀ u ∈ Ioo (0 : ℝ) 1,
      P.direction * (lo b + (hi b - lo b) * u) ∈ Ioo (ta b) (tb b) := fun b u hu => by
    obtain ⟨h1, h2⟩ := hpar b u (Ioo_subset_Icc_self hu)
    have hne : ∀ x, P.direction * (lo b + (hi b - lo b) * u) = x →
        lo b + (hi b - lo b) * u = P.direction * x := fun x hx => by
      rw [← hx, direction_mul_cancel]
    have hd := sub_pos.2 (hlt b)
    have := mul_pos hd hu.1
    have := mul_pos hd (sub_pos.2 hu.2)
    refine ⟨lt_of_le_of_ne h1 fun h => ?_, lt_of_le_of_ne h2 fun h => ?_⟩
    · rcases hends b with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith [hne _ h.symm]
    · rcases hends b with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith [hne _ h]
  have hder : ∀ b u, deriv (curve (.inr b)) u =
      (hi b - lo b) • deriv (zigCurve P β) (lo b + (hi b - lo b) * u) := fun b u => by
    have h : HasDerivAt (fun u => lo b + (hi b - lo b) * u) (hi b - lo b) u := by
      simpa using ((hasDerivAt_id u).const_mul (hi b - lo b)).const_add (lo b)
    exact (((contDiff_zigCurve P β).differentiable (by simp) _).hasDerivAt.scomp u h).deriv
  have hder' : ∀ (a : {a : Strand k // a ≠ P}) u, deriv (curve (.inl a)) u =
      (a.1.direction * (1 / 2), 0) := fun a u => by
    have h : HasDerivAt (Shape.strandRadius (1 / 2) a.1) (a.1.direction * (1 / 2)) u := by
      have := (((hasDerivAt_id u).sub_const (1 / 2 : ℝ)).const_mul
        (a.1.direction * (1 - 1 / 2))).const_add ((1 / 2 + 1) / 2)
      exact this.congr_deriv (by norm_num)
    exact (h.prodMk (hasDerivAt_const u _)).deriv
  have hsr : ∀ (a : Strand k) u, u ∈ Icc (0 : ℝ) 1 →
      Shape.strandRadius (1 / 2) a u ∈ Icc (1 / 2 : ℝ) 1 ∧
      (u ∈ Ioo (0 : ℝ) 1 → Shape.strandRadius (1 / 2) a u ∈ Ioo (1 / 2 : ℝ) 1) := fun a u hu => by
    rcases a.direction_eq with h | h <;> simp only [Shape.strandRadius, h] <;>
      refine ⟨⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩, fun h' => ?_⟩ <;>
        constructor <;> linarith [h'.1, h'.2]
  have hrad : ∀ b, ∀ t ∈ Icc (ta b) (tb b), 1 / 2 + height β t / (6 * Real.pi) ∈ Icc (1 / 2 : ℝ) 1 ∧
      (t ∈ Ioo (ta b) (tb b) → 1 / 2 + height β t / (6 * Real.pi) ∈ Ioo (1 / 2 : ℝ) 1) := by
    intro b t ht
    have hin : t ∈ Ioo (ta b) (tb b) → 0 < height β t ∧ height β t < 3 * Real.pi := fun h => by
      cases b <;> simp only [ta, tb, cond] at h
      · exact ⟨(height_sign hβ0 hβ' t).2.2.1 h,
          (height_mem hβ0 hβ' ⟨by linarith [h.1], by linarith [h.2]⟩).2⟩
      · exact ⟨(height_sign hβ0 hβ' t).2.1 h.1,
          (height_mem hβ0 hβ' ⟨by linarith [h.1], h.2⟩).2⟩
    have hio : t ∈ Ioo (ta b) (tb b) → 1 / 2 + height β t / (6 * Real.pi) ∈ Ioo (1 / 2 : ℝ) 1 :=
      fun h => by
        obtain ⟨g1, g2⟩ := hin h
        have := div_pos g1 h6
        have := (div_lt_iff₀ h6).2 (show height β t < 1 / 2 * (6 * Real.pi) by linarith)
        constructor <;> linarith
    refine ⟨?_, hio⟩
    rcases eq_or_lt_of_le ht.1 with h | h
    · cases b <;> simp only [ta, cond] at h <;> subst h
      · rw [(height_zeros hβ0 hβ').1]; norm_num
      · rw [(height_zeros hβ0 hβ').2.2]; norm_num
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · cases b <;> simp only [tb, cond] at h' <;> subst h'
      · rw [(height_zeros hβ0 hβ').2.1]; norm_num
      · rw [height, step_of_ge hβ0 (by linarith)]
        field_simp
        constructor <;> linarith
    exact Ioo_subset_Icc_self (hio ⟨h, h'⟩)
  obtain ⟨z1, z2, z3, z4⟩ := zigCurve_ends P hβ
  obtain ⟨d1, d2, d3, d4⟩ := deriv_zigCurve_ends P hβ
  have hboth : ∀ b, ∀ x, x = ta b ∨ x = tb b →
      ∃ u : ℝ, (u = 0 ∨ u = 1) ∧ lo b + (hi b - lo b) * u = P.direction * x := by
    intro b x hx
    rcases hends b with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases hx with rfl | rfl
    exacts [⟨0, .inl rfl, by linarith⟩, ⟨1, .inr rfl, by linarith⟩,
      ⟨1, .inr rfl, by linarith⟩, ⟨0, .inl rfl, by linarith⟩]
  have hprof : Shape.IsProfile (1 / 2) (addPair k P.1) k comp curve := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (a | b)
      · exact (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).prodMk
          contDiff_const
      · exact (contDiff_zigCurve P β).comp (contDiff_const.add (contDiff_const.mul contDiff_id))
    · rintro (a | b) u hu
      · exact (hsr a.1 u hu).1
      · exact (hrad b _ (hpar b u hu)).1
    · rintro (a | b) u hu
      · exact (hsr a.1 u (Ioo_subset_Icc_self hu)).2 hu
      · exact (hrad b _ (hpar b u (Ioo_subset_Icc_self hu))).2 (hpar' b u hu)
    · rintro (a | b) u hu h
      · rw [hder'] at h
        simp [a.1.direction_ne_zero] at h
      · rw [hder] at h ⊢
        simp only [Prod.smul_fst, smul_eq_mul, mul_eq_zero, sub_ne_zero.2 (hlt b).ne',
          false_or] at h
        simp only [Prod.smul_snd, Complex.smul_re, smul_eq_mul]
        exact mul_ne_zero (sub_ne_zero.2 (hlt b).ne') (zigCurve_re_ne_zero P hβ hre h)
    · rintro (a | b) (a' | b') u hu v hv hc e
      · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
        have := Strand.point_injective (show a.1.1 = a'.1.1 from hc) e2
        obtain rfl := Subtype.ext this
        refine ⟨rfl, ?_⟩
        simp only [curve, Sum.elim_inl, Shape.strandRadius, add_right_inj, mul_eq_mul_left_iff,
          sub_left_inj] at e1
        exact e1.resolve_right (mul_ne_zero a.1.direction_ne_zero (by norm_num))
      · exact absurd (congrArg Prod.snd e).symm (strandPlace_ne P hc a.2 _)
      · exact absurd (congrArg Prod.snd e) (strandPlace_ne P hc.symm a'.2 _)
      · have hmem : ∀ b, ∀ u ∈ Icc (0 : ℝ) 1, lo b + (hi b - lo b) * u ∈
            signedIcc P.direction (-(2 * Real.pi)) (2 * Real.pi) := fun b u hu => by
          have := hpar b u hu
          refine (mem_signedIcc P.direction_eq).2 ?_
          cases b <;> simp only [ta, tb, cond] at this <;>
            exact ⟨by linarith [this.1], by linarith [this.2]⟩
        have e' := hinj (hmem b u hu) (hmem b' v hv) e
        have hbb : b = b' := by
          have h1 := hpar b u hu
          have h2 := hpar b' v hv
          rw [e'] at h1
          cases b <;> cases b' <;> simp only [ta, tb, cond] at h1 h2 ⊢ <;>
            linarith [h1.1, h1.2, h2.1, h2.2]
        subst hbb
        exact ⟨rfl, mul_left_cancel₀ (sub_ne_zero.2 (hlt b).ne') (add_left_cancel e')⟩
    · rintro (a | b) u hu
      · have hs : Shape.strandRadius (1 / 2) a.1 u = 1 / 2 ∨
            Shape.strandRadius (1 / 2) a.1 u = 1 := by
          rcases hu with rfl | rfl <;> rcases a.1.direction_eq with h | h <;>
            simp only [Shape.strandRadius, h] <;>
            solve | (left; norm_num) | (right; norm_num)
        have hd : 0 < a.1.direction * (deriv (curve (.inl a)) u).1 := by
          rw [hder']
          rcases a.1.direction_eq with h | h <;> simp [h]
        obtain ⟨o1, o2, o3⟩ := Strand.old_spec k P.1 a.1
        rcases hs with hs | hs
        · exact .inl ⟨Strand.old P.1 a.1, o1.symm, Prod.ext hs o2.symm, by rw [o3]; exact hd⟩
        · exact .inr ⟨a.1, rfl, Prod.ext hs rfl, hd⟩
      · have hx : ∃ x, (x = ta b ∨ x = tb b) ∧ lo b + (hi b - lo b) * u = P.direction * x := by
          rcases hends b with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases hu with rfl | rfl
          exacts [⟨_, .inl rfl, by linarith⟩, ⟨_, .inr rfl, by linarith⟩,
            ⟨_, .inr rfl, by linarith⟩, ⟨_, .inl rfl, by linarith⟩]
        obtain ⟨x, hx, hux⟩ := hx
        rw [hder, hux, Prod.smul_fst, smul_eq_mul]
        have hcur : curve (.inr b) u = zigCurve P β (P.direction * x) := by
          show zigCurve P β _ = _
          rw [hux]
        rw [hcur]
        have hd := sub_pos.2 (hlt b)
        cases b <;> simp only [ta, tb, cond] at hx <;> rcases hx with rfl | rfl
        · obtain ⟨o1, o2, o3⟩ := Strand.old_spec k P.1 P
          exact .inl ⟨Strand.old P.1 P, o1.symm, by rw [z1, o2], by rw [o3]; nlinarith [d1]⟩
        · exact .inl ⟨startEnd P, (startEnd_spec P).1.symm, z2, by
            rw [(startEnd_spec P).2]; nlinarith [d2]⟩
        · exact .inl ⟨lastEnd P, (lastEnd_spec P).1.symm, z3, by
            rw [(lastEnd_spec P).2]; nlinarith [d3]⟩
        · exact .inr ⟨P, rfl, z4, by nlinarith [d4]⟩
    · intro a
      rcases Strand.old_or_new k P.1 a with ⟨a', rfl⟩ | h
      · obtain ⟨o1, o2, -⟩ := Strand.old_spec k P.1 a'
        rcases eq_or_ne a' P with rfl | hne
        · obtain ⟨u, hu, e⟩ := hboth false _ (.inl rfl)
          exact ⟨.inr false, u, hu, o1.symm, by rw [o2]; exact (congrArg _ e).trans z1⟩
        · obtain ⟨u, hu, e⟩ : ∃ u : ℝ, (u = 0 ∨ u = 1) ∧
              Shape.strandRadius (1 / 2) a' u = 1 / 2 := by
            rcases a'.direction_eq with h | h
            · exact ⟨0, .inl rfl, by simp only [Shape.strandRadius, h]; norm_num⟩
            · exact ⟨1, .inr rfl, by simp only [Shape.strandRadius, h]; norm_num⟩
          exact ⟨.inl ⟨a', hne⟩, u, hu, o1.symm, Prod.ext e o2.symm⟩
      · rcases (ends_new P a).2 h with rfl | rfl
        · obtain ⟨u, hu, e⟩ := hboth false _ (.inr rfl)
          exact ⟨.inr false, u, hu, (startEnd_spec P).1.symm, (congrArg _ e).trans z2⟩
        · obtain ⟨u, hu, e⟩ := hboth true _ (.inl rfl)
          exact ⟨.inr true, u, hu, (lastEnd_spec P).1.symm, (congrArg _ e).trans z3⟩
    · intro a
      rcases eq_or_ne a P with rfl | hne
      · obtain ⟨u, hu, e⟩ := hboth true _ (.inr rfl)
        exact ⟨.inr true, u, hu, rfl, (congrArg _ e).trans z4⟩
      · obtain ⟨u, hu, e⟩ : ∃ u : ℝ, (u = 0 ∨ u = 1) ∧
            Shape.strandRadius (1 / 2) a u = 1 := by
          rcases a.direction_eq with h | h
          · exact ⟨1, .inr rfl, by simp only [Shape.strandRadius, h]; norm_num⟩
          · exact ⟨0, .inl rfl, by simp only [Shape.strandRadius, h]; norm_num⟩
        exact ⟨.inl ⟨a, hne⟩, u, hu, rfl, Prod.ext e rfl⟩
  obtain ⟨D, hDb, hD⟩ := hprof.exists_diagram T ⟨by norm_num, by norm_num⟩
  refine ⟨D, hDb, ?_⟩
  suffices e : Shape.ofCurves comp curve = _ by rwa [e] at hD
  have hofc : Shape.ofCurves comp curve = ⋃ α, Shape.arc (comp α) (curve α) (Icc 0 1) := by
    ext q
    simp only [Shape.ofCurves, Shape.arc, mem_iUnion, mem_ofPred_eq]
  have hline : ∀ a : {a : Strand k // a ≠ P}, Shape.arc a.1.1 (curve (.inl a)) (Icc 0 1) =
      Shape.graph a.1.1 (Shape.constPath k a.1) a.1.direction (Icc (1 / 2) 1) := fun a => by
    have hd : ∀ u, HasDerivAt (Shape.strandRadius (1 / 2) a.1) (a.1.direction * (1 / 2)) u :=
      fun u => by
        have := (((hasDerivAt_id u).sub_const (1 / 2 : ℝ)).const_mul
          (a.1.direction * (1 - 1 / 2))).const_add ((1 / 2 + 1) / 2)
        exact this.congr_deriv (by norm_num)
    show Shape.arc a.1.1 (fun u => (Shape.strandRadius (1 / 2) a.1 u, a.1.point)) _ = _
    rw [Shape.arc_eq_graph a.1.1 (fun u => ((hd u).prodMk (hasDerivAt_const u _)).differentiableAt)
      (H := Shape.strandRadius (1 / 2) a.1) (fun u => (hd u).differentiableAt)
      (differentiable_const a.1.point) zero_lt_one (fun u _ => rfl) a.1.direction_eq fun u _ => by
        rw [(hd u).deriv]
        rcases a.1.direction_eq with h | h <;> simp [h]]
    congr 1
    rcases a.1.direction_eq with h | h <;> simp [Shape.strandRadius, h] <;> norm_num
  rw [hofc]
  ext q
  simp only [mem_iUnion, Sum.exists, Bool.exists_bool, mem_union, otherShape]
  refine or_congr ⟨?_, ?_⟩ (or_congr ?_ ?_)
  · rintro ⟨a, ha⟩
    exact ⟨a.1, a.2, hline a ▸ ha⟩
  · rintro ⟨a, hne, ha⟩
    exact ⟨⟨a, hne⟩, (hline ⟨a, hne⟩).symm ▸ ha⟩
  all_goals
    show q ∈ Shape.arc P.1 _ _ ↔ _
    simp only [curve, Sum.elim_inr]
    rw [arc_comp_affine P.1 ((contDiff_zigCurve P β).differentiable (by simp)) (hlt _), ← he]
    rfl

include hβ hre in
/-- **The cup is injective.** -/
theorem injective_totalMap_cup (A : Theory.{v} R N) {h : ℂ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hstep : ∀ t, h (strandPlace P t) = step β t)
    (hzero : ∀ a : Strand k, a.1 = P.1 → ∀ᶠ z in 𝓝 a.point, h z = 0)
    {D : Diagram (fun _ : Unit => cable T k) (cable T (addPair k P.1))}
    (hDb : ∀ x, (D.ball ()).toFun x = (2 / 3 : ℝ) • x)
    (hD : D.surface.HasShape T (cupShape P β)) : Function.Injective (A.totalMap D) := by
  obtain ⟨hinj, Z, hZb, hZ, hZinj⟩ := exists_zigzagDiagram P hβ hre A T hh hstep hzero
  obtain ⟨C, hCb, hC⟩ := exists_capDiagram P hβ hre T hinj
  obtain ⟨hβ0, hβ'⟩ := id hβ
  have hπ := Real.pi_gt_three
  suffices e : A.totalMap Z = A.totalMap C ∘ₗ A.totalMap D by
    rw [e, LinearMap.coe_comp] at hZinj
    exact hZinj.of_comp
  refine A.totalMap_comp D C Z hDb hCb (fun x => by rw [hZb]; norm_num) hD hC hZ ?_
  have hconst : Shape.strands k (Shape.constPath k) (Icc (1 / 3) (1 / 2)) =
      otherShape P (Icc (1 / 3) (1 / 2)) ∪
        Shape.arc P.1 (zigCurve P β) (signedIcc P.direction (-(2 * Real.pi)) (-Real.pi)) := by
    rw [strands_eq_other P (Shape.constPath k) fun _ _ => rfl,
      arc_zigCurve_of_const P (by linarith) (fun t ht => strandPlace_of_outside P
        (.inl (by linarith [ht.2]))) fun t ht => by
        by_contra hle
        have := abs_le_of_deriv_height_nonpos hβ0 (not_lt.1 hle)
        linarith [(abs_le.1 this).1, ht.2]]
    rw [height, step_of_le hβ0 (by linarith), height, step_of_le hβ0 (by linarith)]
    rw [show 1 / 2 + (-(2 * Real.pi) + Real.pi - 2 * Real.pi * 0) / (6 * Real.pi) = 1 / 3 by
      field_simp; ring, show -Real.pi + Real.pi - 2 * Real.pi * 0 = 0 by ring, zero_div, add_zero]
    rfl
  have hother : otherShape P (Icc (1 / 3 : ℝ) 1) =
      otherShape P (Icc (1 / 3) (1 / 2)) ∪ otherShape P (Icc (1 / 2) 1) := by
    rw [otherShape, otherShape, otherShape, ← iUnion_union_distrib]
    refine iUnion_congr fun a => ?_
    rw [← iUnion_union_distrib]
    refine iUnion_congr fun _ => ?_
    rw [← Shape.graph_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  have hfun : (fun u => ((1 / 2 : ℝ) * (cupCurve P β u).1, (cupCurve P β u).2)) = zigCurve P β :=
    funext fun u => Prod.ext (by simp [cupCurve]) rfl
  rw [cupShape, Shape.scale_union, Shape.scale_strands_const k (by norm_num),
    Shape.scale_arc _ _ _ _ ((contDiff_cupCurve P β).differentiable (by simp)), hfun, mul_one,
    show (1 / 2 : ℝ) * (2 / 3) = 1 / 3 by norm_num, hconst, hother]
  simp only [← signedIcc_union (σ := P.direction) (show -(2 * Real.pi) ≤ -Real.pi by linarith)
    (show -Real.pi ≤ 2 * Real.pi by linarith),
    ← signedIcc_union (σ := P.direction) (show -Real.pi ≤ (0 : ℝ) by linarith)
      (show (0 : ℝ) ≤ 2 * Real.pi by linarith),
    ← signedIcc_union (σ := P.direction) (show (0 : ℝ) ≤ Real.pi by linarith)
      (show Real.pi ≤ 2 * Real.pi by linarith), Shape.arc_union]
  ac_rfl

end Lasagna.Cup

end
