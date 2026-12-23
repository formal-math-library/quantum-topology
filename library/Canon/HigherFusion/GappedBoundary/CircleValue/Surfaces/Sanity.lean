/-
Tests of planar surfaces.
-/
import Canon.HigherFusion.GappedBoundary.CircleValue.Surfaces
import Canon.Lemmas.CircleCore.Geometry.Nested
import Canon.Lemmas.HigherFusion.GappedBoundary.PlanarSurfaces

/-!
# Tests of planar surfaces

* Examples: the disc that fills the bounding circle, the identity of this circle, a pair of pants,
  and discs with any number of holes.
* A surface lies over the bounding disc with the small discs removed. These are finitely many
  disjoint ellipses in the bounding disc. Near its ends the surface consists of the circles round
  them, respectively of the bounding circle.
* No surface has small discs that overlap, or that lie outside the bounding disc.
* Surfaces with the same small discs are joined by a path, and the vertices of a simplex of surfaces
  are surfaces.
-/

noncomputable section

namespace AdditionalLemmas.Discs.SurfaceTests

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion CircleCore Set
open scoped ContDiff

variable {l : ℕ}

/-! ### The points of a surface -/

/-- The box of the surfaces. -/
theorem mem_box_iff (Z : SurfaceFamily l) {t : Fin 3 → ℝ} {p : ExtSimplex l} :
    (t, p) ∈ boxFamily Z.bordism.1.1 ↔
      (0 < t 0 ∧ t 0 < 1) ∧ (Z.level < t 1 ∧ t 1 < 1) ∧ 0 < t 2 ∧ t 2 < 1 := by
  have h₀ : (Z.bordism.1.1 0).a 0 p = 0 := (Z.cut_zero (0 : Fin 2) p).1
  have h₀' : (Z.bordism.1.1 0).b (Fin.last _) p = 1 := (Z.cut_zero (1 : Fin 2) p).2
  have h₁ : (Z.bordism.1.1 1).a 0 p = Z.level := (Z.cut_one (0 : Fin 2) p).1
  have h₁' : (Z.bordism.1.1 1).b (Fin.last _) p = 1 :=
    (Z.cut_one (1 : Fin 2) p).2.trans (zero_add 1)
  have h₂ : (Z.bordism.1.1 2).a 0 p = 0 := (Z.cut_two (0 : Fin 1) p).1
  have h₂' : (Z.bordism.1.1 2).b (Fin.last _) p = 1 := (Z.cut_two (0 : Fin 1) p).2
  refine ⟨fun h => ⟨?_, ?_, ?_⟩, fun h i => ?_⟩
  · exact ⟨h₀.symm.trans_lt (h 0).1, (h 0).2.trans_eq h₀'⟩
  · exact ⟨h₁.symm.trans_lt (h 1).1, (h 1).2.trans_eq h₁'⟩
  · exact ⟨h₂.symm.trans_lt (h 2).1, (h 2).2.trans_eq h₂'⟩
  · match i with
    | 0 => exact ⟨h₀.trans_lt h.1.1, h.1.2.trans_eq h₀'.symm⟩
    | 1 => exact ⟨h₁.trans_lt h.2.1.1, h.2.1.2.trans_eq h₁'.symm⟩
    | 2 => exact ⟨h₂.trans_lt h.2.2.1, h.2.2.2.trans_eq h₂'.symm⟩

/-- The points and tangent vectors of a surface: over its box the graph of the height, and a tangent
vector has the components along `x`, `t₀` and `t₂` as its coordinates in the framing. -/
theorem mem_bordism_iff (Z : SurfaceFamily 0) (z) : z ∈ Z.bordism.1.2 0 ↔
    ∃ (x : Total 1 3 0) (u : (Fin 1 → ℝ) × (Fin 3 → ℝ)),
      ((0 < x.2.1 0 ∧ x.2.1 0 < 1) ∧ (Z.level < x.2.1 1 ∧ x.2.1 1 < 1) ∧
        0 < x.2.1 2 ∧ x.2.1 2 < 1) ∧ Z.height 0 (x.1 0, x.2.1 0) = x.2.1 1 ∧
          fderiv ℝ (Z.height 0) (x.1 0, x.2.1 0) (u.1 0, u.2 0) = u.2 1 ∧
            ((x.toInf, extendZero 1 u.1, u.2),
              ⟨PUnit.unit, WithLp.toLp 2 ![u.1 0, u.2 0, u.2 2]⟩) = z := by
  have e (x : Total 1 3 0) : (fun q => ∑ i, ExtSimplex.mixWeight i x.2.2.1 * Z.height i q) =
      Z.height 0 := funext fun q => by
    have hs := ExtSimplex.sum_mixWeight x.2.2
    rw [Fin.sum_univ_one] at hs ⊢
    rw [hs, one_mul]
  rw [Z.graph]
  exact exists_congr fun x => exists_congr fun u => and_congr (mem_box_iff Z)
    (and_congr (Eq.congr_left (congrFun (e x) _))
      (and_congr (Eq.congr_left (congrArg (fun h => fderiv ℝ h _ _) (e x))) Iff.rfl))

/-! ### The ends -/

section Ends

/-- **At each height near the lower end there are the ellipses round the small discs**, and nothing
else. -/
theorem level_set_of_hasCircles {D : Set ((ℝ × ℝ) × ℝ × ℝ)} {c : ℝ} {h : ℝ × ℝ → ℝ}
    (H : HasCircles D c h) {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 1) :
    {q | h q = c + s} = ⋃ d ∈ D, {q | discHeight d q = s} := by
  ext q
  refine ((hasCircles_iff.1 H).eq_iff (by linarith) (by linarith)).trans ?_
  simp only [mem_iUnion₂, mem_ofPred_eq, Subtype.exists, exists_prop]
  exact exists_congr fun d => and_congr_right' ⟨fun h => by linarith, fun h => by linarith⟩

/-- At each height near the upper end a surface is a single round circle. -/
theorem level_set_upper (Z : SurfaceFamily l) (i : Fin (l + 1)) {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 1) :
    {q | Z.height i q = s} = {q | 64 * (q.1 ^ 2 + (q.2 - 1 / 2) ^ 2) = s + 1 / 2} := by
  ext q
  refine ((Z.isCut_zero i).eq_iff h₀ (by linarith)).trans ?_
  change (∃ _ : Unit, 64 * (q.1 ^ 2 + (q.2 - 1 / 2) ^ 2) - 1 / 2 + 0 = s) ↔ _
  exact ⟨fun ⟨_, h⟩ => by simp only [mem_ofPred_eq]; linarith,
    fun h => ⟨(), by simp only [mem_ofPred_eq] at h; linarith⟩⟩

/-- A point above a cut. -/
theorem le_height_iff {ι : Type*} {g : ι → ℝ × ℝ → ℝ} {c : ℝ} {h : ℝ × ℝ → ℝ} (H : IsCut g c h)
    {q : ℝ × ℝ} : c ≤ h q ↔ ∀ i, 0 ≤ g i q := by
  refine ⟨fun h₀ i => ?_, fun h₀ => ?_⟩
  · by_contra! hi
    obtain hi' | hi' := le_or_gt (g i q) (-1 / 8)
    · exact (H.below hi').not_ge h₀
    · linarith [H.near hi' (by linarith)]
  · by_cases h₁ : ∀ i, 9 / 8 ≤ g i q
    · linarith [H.above h₁]
    · push Not at h₁
      obtain ⟨i, hi⟩ := h₁
      linarith [H.near (by linarith [h₀ i]) hi, h₀ i]

/-- A point below a cut. -/
theorem height_le_iff {ι : Type*} {g : ι → ℝ × ℝ → ℝ} {c : ℝ} {h : ℝ × ℝ → ℝ} (H : IsCut g c h)
    {q : ℝ × ℝ} : h q ≤ c ↔ ∃ i, g i q ≤ 0 := by
  refine ⟨fun h₀ => ?_, fun ⟨i, hi⟩ => ?_⟩
  · by_contra! h₂
    obtain ⟨i, hi⟩ := H.exists_mem ((le_height_iff H).2 fun i => (h₂ i).le) (by linarith)
    linarith [H.near (i := i) (q := q) (by linarith [hi.1]) (by linarith [hi.2]), h₂ i]
  · obtain hi' | hi' := le_or_gt (g i q) (-1 / 8)
    · exact (H.below hi').le
    · linarith [H.near hi' (by linarith)]

/-- **Between its ends a surface lies over the bounding disc with the small discs removed.** -/
theorem image_bordism (Z : SurfaceFamily 0) :
    {q | ∃ z ∈ Z.bordism.1.2 0, z.1.1.1 0 = q.1 ∧ z.1.1.2.1 0 = q.2 ∧ z.1.1.2.1 1 ≤ 0} =
      {q | circleHeight q ≤ 0} \ ⋃ d ∈ Z.discs, {q | discHeight d q ≤ 0} := by
  have key (q : ℝ × ℝ) : Z.level < Z.height 0 q ∧ Z.height 0 q ≤ 0 ↔
      circleHeight q ≤ 0 ∧ ∀ d ∈ Z.discs, ¬ discHeight d q ≤ 0 := by
    refine and_comm.trans (and_congr ((height_le_iff (Z.isCut_zero 0)).trans (by simp)) ?_)
    exact not_le.symm.trans ((not_congr (height_le_iff (Z.isCut 0))).trans (by simp))
  ext q
  simp only [mem_sdiff, mem_iUnion₂, not_exists]
  refine Iff.trans ⟨?_, ?_⟩ (key q)
  · rintro ⟨_, hz, h₁, h₂, h₃⟩
    obtain ⟨x, u, ⟨-, h₄, -⟩, h₅, -, rfl⟩ := (mem_bordism_iff Z _).1 hz
    obtain rfl : (x.1 0, x.2.1 0) = q := Prod.ext h₁ h₂
    exact h₅ ▸ ⟨h₄.1, h₃⟩
  · intro h
    have hq := ((key q).1 h).1
    unfold circleHeight at hq
    exact ⟨_, (mem_bordism_iff Z _).2 ⟨(fun _ => q.1, ![q.2, Z.height 0 q, 1 / 2],
      ExtSimplex.vertex 0), 0, ⟨⟨(by nlinarith : 0 < q.2), (by nlinarith : q.2 < 1)⟩,
        ⟨h.1, (by linarith [h.2] : Z.height 0 q < 1)⟩, (by norm_num : (0 : ℝ) < 1 / 2),
          (by norm_num : (1 / 2 : ℝ) < 1)⟩, rfl, map_zero _, rfl⟩, rfl, rfl, h.2⟩

end Ends

/-! ### The small discs -/

section Discs

variable (Z : SurfaceFamily l) {d d' : (ℝ × ℝ) × ℝ × ℝ}

/-- The small discs do not lie further up than the bounding circle. -/
theorem level_nonpos : Z.level ≤ 0 := Z.level_nonpos

variable {Z}

/-- **The small discs are ellipses**, not strips or unbounded regions. -/
theorem pos_of_mem (hd : d ∈ Z.discs) : 0 < d.1.1 ∧ 0 < d.1.2 := by
  have key (q : ℝ × ℝ) (hq : 9 / 8 ≤ circleHeight q) : -1 / 8 < discHeight d q := by
    by_contra! h
    linarith [(Z.isCut 0).below (i := ⟨d, hd⟩) h, (Z.isCut_zero 0).above fun _ => hq,
      level_nonpos Z]
  constructor
  · by_contra! h
    have := key (1, d.2.2) (by unfold circleHeight; nlinarith [sq_nonneg (d.2.2 - 1 / 2)])
    unfold discHeight at this
    nlinarith [sq_nonneg (1 - d.2.1)]
  · by_contra! h
    have := key (d.2.1, 2) (by unfold circleHeight; nlinarith [sq_nonneg d.2.1])
    unfold discHeight at this
    nlinarith [sq_nonneg (2 - d.2.2)]

/-- In a small disc the surface lies below the lower end. -/
theorem height_le_of_discHeight_le (hd : d ∈ Z.discs) {q : ℝ × ℝ} (hq : discHeight d q ≤ 0)
    (i : Fin (l + 1)) : Z.height i q ≤ Z.level :=
  (height_le_iff (Z.isCut i)).2 ⟨⟨d, hd⟩, hq⟩

/-- **The small discs lie in the bounding disc.** -/
theorem subset_of_mem (hd : d ∈ Z.discs) :
    {q | discHeight d q ≤ 0} ⊆ {q | circleHeight q ≤ 0} := fun _ hq =>
  ((height_le_iff (Z.isCut_zero 0)).1 ((height_le_of_discHeight_le hd hq 0).trans
    (level_nonpos Z))).elim fun _ h => h

/-- An ellipse in another one. -/
theorem eq_of_subset (hd : 0 < d.1.1 ∧ 0 < d.1.2) (hd' : 0 < d'.1.1 ∧ 0 < d'.1.2)
    (h : {q | discHeight d q ≤ 0} ⊆ {q | discHeight d' q ≤ 0}) :
    (d'.1.1 ≤ d.1.1 ∧ d'.1.2 ≤ d.1.2) ∧ (d'.1.1 = d.1.1 → d'.2 = d.2) := by
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, 0 < r ^ 2 ∧ d.1.1 * r ^ 2 = 1 / 2 :=
    ⟨√(1 / (2 * d.1.1)), by have := hd.1; positivity, by
      rw [Real.sq_sqrt (by have := hd.1; positivity)]; have := hd.1.ne'; field_simp⟩
  obtain ⟨s, hs, hs'⟩ : ∃ s : ℝ, 0 < s ^ 2 ∧ d.1.2 * s ^ 2 = 1 / 2 :=
    ⟨√(1 / (2 * d.1.2)), by have := hd.2; positivity, by
      rw [Real.sq_sqrt (by have := hd.2; positivity)]; have := hd.2.ne'; field_simp⟩
  have key (v : ℝ × ℝ) (hv : d.1.1 * v.1 ^ 2 + d.1.2 * v.2 ^ 2 = 1 / 2) :
      d'.1.1 * v.1 ^ 2 + d'.1.2 * v.2 ^ 2 + (d'.1.1 * (d.2.1 - d'.2.1) ^ 2 +
        d'.1.2 * (d.2.2 - d'.2.2) ^ 2) ≤ 1 / 2 := by
    have h₁ : discHeight d' (d.2.1 + v.1, d.2.2 + v.2) ≤ 0 := h (by
      change discHeight d _ ≤ 0
      unfold discHeight
      linarith)
    have h₂ : discHeight d' (d.2.1 - v.1, d.2.2 - v.2) ≤ 0 := h (by
      change discHeight d _ ≤ 0
      unfold discHeight
      linarith)
    unfold discHeight at h₁ h₂
    linarith
  have h₁ := key (r, 0) (by linarith)
  have h₂ := key (0, s) (by linarith)
  have h₃ : 0 ≤ d'.1.1 * (d.2.1 - d'.2.1) ^ 2 := mul_nonneg hd'.1.le (sq_nonneg _)
  have h₄ : 0 ≤ d'.1.2 * (d.2.2 - d'.2.2) ^ 2 := mul_nonneg hd'.2.le (sq_nonneg _)
  refine ⟨⟨?_, ?_⟩, fun e => ?_⟩
  · by_contra! H
    nlinarith [mul_lt_mul_of_pos_right H hr]
  · by_contra! H
    nlinarith [mul_lt_mul_of_pos_right H hs]
  · rw [e] at h₁ h₃
    have h₅ : d.1.1 * (d.2.1 - d'.2.1) ^ 2 = 0 := by linarith
    have h₆ : d'.1.2 * (d.2.2 - d'.2.2) ^ 2 = 0 := by linarith
    have h₇ := pow_eq_zero_iff (two_ne_zero) |>.1 ((mul_eq_zero.1 h₅).resolve_left hd.1.ne')
    have h₈ := pow_eq_zero_iff (two_ne_zero) |>.1 ((mul_eq_zero.1 h₆).resolve_left hd'.2.ne')
    exact Prod.ext (by linarith) (by linarith)

/-- A small disc that meets another one lies in it. -/
theorem subset_of_mem_inter (hd : d ∈ Z.discs) (hd' : d' ∈ Z.discs) {q : ℝ × ℝ}
    (hq : discHeight d q ≤ 0) (hq' : discHeight d' q ≤ 0) :
    {q | discHeight d' q ≤ 0} ⊆ {q | discHeight d q ≤ 0} := by
  have hc : Convex ℝ {q | discHeight d' q ≤ 0} := by
    obtain ⟨h₁, h₂⟩ := pos_of_mem hd'
    rintro q hq q' hq' a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    change discHeight d' (a * q.1 + (1 - a) * q'.1, a * q.2 + (1 - a) * q'.2) ≤ 0
    change discHeight d' q ≤ 0 at hq
    change discHeight d' q' ≤ 0 at hq'
    unfold discHeight at hq hq' ⊢
    nlinarith [mul_le_mul_of_nonneg_left hq ha, mul_le_mul_of_nonneg_left hq' hb,
      mul_nonneg (mul_nonneg ha hb) (mul_nonneg h₁.le (sq_nonneg (q.1 - q'.1))),
      mul_nonneg (mul_nonneg ha hb) (mul_nonneg h₂.le (sq_nonneg (q.2 - q'.2)))]
  intro q' hq''
  by_contra H
  replace H : 0 < discHeight d q' := not_le.1 H
  obtain ⟨p, hp, hp'⟩ := hc.isPreconnected.intermediate_value hq' hq''
    (contDiff_discHeight d).continuous.continuousOn
    (⟨by linarith [le_min H.le (zero_le_one' ℝ)], by linarith [min_le_left (discHeight d q') 1]⟩ :
      min (discHeight d q') 1 / 2 ∈ Icc (discHeight d q) (discHeight d q'))
  have h₁ := lt_min H one_pos
  have h₂ := min_le_right (discHeight d q') 1
  linarith [(Z.isCut 0).near (i := ⟨d, hd⟩) (q := p) (by linarith) (by linarith),
    height_le_of_discHeight_le hd' hp 0]

/-- Small discs that meet are the same. -/
theorem eq_of_mem_inter (hd : d ∈ Z.discs) (hd' : d' ∈ Z.discs) {q : ℝ × ℝ}
    (hq : discHeight d q ≤ 0) (hq' : discHeight d' q ≤ 0) : d = d' := by
  have h₁ := eq_of_subset (pos_of_mem hd') (pos_of_mem hd) (subset_of_mem_inter hd hd' hq hq')
  have h₂ := eq_of_subset (pos_of_mem hd) (pos_of_mem hd') (subset_of_mem_inter hd' hd hq' hq)
  have e := h₁.1.1.antisymm h₂.1.1
  exact Prod.ext (Prod.ext e (h₁.1.2.antisymm h₂.1.2)) (h₁.2 e)

/-- **The small discs are disjoint.** -/
theorem disjoint_of_ne (hd : d ∈ Z.discs) (hd' : d' ∈ Z.discs) (h : d ≠ d') :
    Disjoint {q | discHeight d q ≤ 0} {q | discHeight d' q ≤ 0} :=
  disjoint_left.2 fun _ hq hq' => h (eq_of_mem_inter hd hd' hq hq')

/-- **There are finitely many small discs.** -/
theorem finite_discs (Z : SurfaceFamily l) : Z.discs.Finite := by
  have hmem (d : (ℝ × ℝ) × ℝ × ℝ) : discHeight d d.2 = -1 / 2 := by
    unfold discHeight
    ring
  have hinj : InjOn Prod.snd Z.discs := fun d hd d' hd' e =>
    eq_of_mem_inter hd hd' (q := d.2) (by linarith [hmem d]) (by rw [e]; linarith [hmem d'])
  by_contra hinf
  have hK : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 2) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨p, -, hp⟩ := (Infinite.image hinj hinf).exists_accPt_of_subset_isCompact hK (by
    rintro _ ⟨d, hd, rfl⟩
    have h := subset_of_mem hd (show discHeight d d.2 ≤ 0 by linarith [hmem d])
    change circleHeight d.2 ≤ 0 at h
    unfold circleHeight at h
    exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩)
  rw [accPt_iff_nhds] at hp
  have hc := (Z.contDiff 0).continuous
  -- the limit lies in one of the discs
  have h₁ : Z.height 0 p ≤ Z.level := by
    by_contra! h
    obtain ⟨_, ⟨hq, d, hd, rfl⟩, -⟩ := hp _ (hc.continuousAt.eventually (lt_mem_nhds h))
    exact (height_le_of_discHeight_le hd (by linarith [hmem d]) 0).not_gt hq
  obtain ⟨⟨d, hd⟩, h₂⟩ := (height_le_iff (Z.isCut 0)).1 h₁
  change discHeight d p ≤ 0 at h₂
  have h₃ : ∀ᶠ q in nhds p, discHeight d q < 9 / 8 ∧ (q = d.2 → q = p) := by
    refine ((contDiff_discHeight d).continuous.continuousAt.eventually
      (gt_mem_nhds (by linarith))).and ?_
    by_cases h : p = d.2
    · exact Filter.Eventually.of_forall fun q hq => hq.trans h.symm
    · exact Filter.mem_of_superset (isOpen_ne.mem_nhds h) fun q hq hq' => (hq hq').elim
  obtain ⟨_, ⟨⟨hq, hq'⟩, d', hd', rfl⟩, h₄⟩ := hp _ h₃
  refine h₄ (hq' ?_)
  rw [eq_of_mem_inter hd hd' (q := d'.2) ?_ (by linarith [hmem d'])]
  by_contra! h
  linarith [(Z.isCut 0).near (i := ⟨d, hd⟩) (q := d'.2) (by linarith) hq,
    (Z.isCut 0).below (i := ⟨d', hd'⟩) (q := d'.2) (by linarith [hmem d'])]

end Discs

/-! ### Examples -/

/-- **Discs with any number of holes**: any finitely many ellipses in the bounding disc, with some
distance from each other, are the small discs of a surface. -/
theorem exists_of_discs {D : Finset ((ℝ × ℝ) × ℝ × ℝ)} (h₀ : ∀ d ∈ D, 0 < d.1.1 ∧ 0 < d.1.2)
    (h₁ : ∀ d ∈ D, ∀ d' ∈ D, d ≠ d' → ∀ q, discHeight d q < 7 / 4 → 7 / 4 ≤ discHeight d' q)
    (h₂ : ∀ d ∈ D, ∀ q, discHeight d q < 7 / 4 → circleHeight q < -1 / 8) :
    ∃ Z : SurfaceFamily 0, Z.discs = D ∧ Z.level = -2 := by
  let F : DiscFamily 1 :=
    { discs := fun _ => D
      pos := h₀ _
      apart := fun {β β' d d'} hd hd' h => h₁ d hd d' hd' (h (Subsingleton.elim β β'))
      inside := h₂ _ }
  obtain ⟨Z, hZ, hl, -⟩ := F.exists_isOver (a := -2) (by norm_num)
  exact ⟨Z, hZ, hl⟩

/-- A surface with a given height is the framed bordism of this height over the same box. -/
theorem bordism_eq_graphInf (Z : SurfaceFamily 0) {k : Fin 3 → ℕ} {I : ∀ i, IntSimplex (k i) 0}
    {h : ℝ × ℝ → ℝ} (hh : Z.height 0 = h) (P : IsGraphBordism I h) (hL) (hc)
    (hI : ∀ t p, (t, p) ∈ boxFamily I ↔
      (0 < t 0 ∧ t 0 < 1) ∧ (Z.level < t 1 ∧ t 1 < 1) ∧ 0 < t 2 ∧ t 2 < 1) :
    Z.bordism.1.2 0 = (planarStrSimplex I h P (fun _ => boundingForm) hL hc).graphInf := by
  subst hh
  ext z
  refine (mem_bordism_iff Z z).trans (Iff.trans ?_ (mem_graphInf_planarStrSimplex _ _ _ _ z).symm)
  exact exists_congr fun x => exists_congr fun u => 
    ⟨fun h => ⟨⟨h.2.1, (hI _ _).2 h.1⟩, h.2.2.1, h.2.2.2.symm⟩,
      fun ⟨h, h'⟩ => ⟨(hI _ _).1 h.2, h.1, h'.1, h'.2.symm⟩⟩

/-- **The disc**: without small discs there is the disc that fills the bounding circle. -/
theorem exists_disc : ∃ Z : SurfaceFamily 0, Z.discs = ∅ ∧ Z.level = -2 ∧
    Z.bordism.1.2 0 = boundingDisc.1.2 0 := by
  have h₀ (q) : -2 + 1 < circleHeight q := by
    unfold circleHeight
    nlinarith [sq_nonneg q.1, sq_nonneg (q.2 - 1 / 2)]
  let Z : SurfaceFamily 0 := .ofHeights (D := ∅) (a := -2) (fun _ => contDiff_circleHeight)
    (fun _ => ⟨fun {d} => d.2.elim, fun {d} => d.2.elim, fun _ => h₀ _⟩)
    (fun _ => by simpa using isCut_self circleHeight 0) (by norm_num)
  refine ⟨Z, rfl, rfl, bordism_eq_graphInf Z rfl isGraphBordism_disc _ _ fun t p =>
    ⟨fun h => mem_boxFamily_discIntervals h, fun h i => ?_⟩⟩
  match i with
  | 0 => exact h.1
  | 1 => exact h.2.1
  | 2 => exact h.2.2

/-- **The cylinder**: for the bounding circle itself there is its identity. -/
theorem exists_cylinder : ∃ Z : SurfaceFamily 0, Z.discs = {((64, 64), 0, 1 / 2)} ∧ Z.level = 0 ∧
    Z.bordism.1.2 0 = boundingCircle.1.2 0 := by
  have h₀ : IsCut (fun _ : Unit => circleHeight) 0 circleHeight := by
    simpa using isCut_self circleHeight 0
  let D : Set ((ℝ × ℝ) × ℝ × ℝ) := {((64, 64), 0, 1 / 2)}
  let Z : SurfaceFamily 0 := .ofHeights (D := D) (a := 0) (fun _ => contDiff_circleHeight)
    (fun _ => hasCircles_iff.1 (hasCircles_boundingDisc_iff.2 h₀)) (fun _ => h₀) le_rfl
  refine ⟨Z, rfl, rfl, bordism_eq_graphInf Z rfl isGraphBordism_circle _ _ fun t p =>
    ⟨fun h => mem_boxFamily_circleIntervals h, fun h i => ?_⟩⟩
  match i with
  | 0 => exact h.1
  | 1 => exact h.2.1
  | 2 => exact h.2.2

/-- **A pair of pants**: a surface with two round holes. -/
theorem exists_pairOfPants : ∃ Z : SurfaceFamily 0,
    Z.discs = {((2500, 2500), -1 / 25, 1 / 2), ((2500, 2500), 1 / 25, 1 / 2)} := by
  have key {d : (ℝ × ℝ) × ℝ × ℝ}
      (hd : d ∈ ({((2500, 2500), -1 / 25, 1 / 2), ((2500, 2500), 1 / 25, 1 / 2)} :
        Finset ((ℝ × ℝ) × ℝ × ℝ))) : ∃ s : ℝ, (s = -1 ∨ s = 1) ∧ d = ((2500, 2500), s / 25, 1 / 2) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    exact hd.elim (fun h => ⟨-1, .inl rfl, h⟩) fun h => ⟨1, .inr rfl, h⟩
  obtain ⟨Z, hZ, -⟩ := exists_of_discs
    (D := {((2500, 2500), -1 / 25, 1 / 2), ((2500, 2500), 1 / 25, 1 / 2)}) (fun d hd => by
      obtain ⟨s, -, rfl⟩ := key hd
      norm_num) (fun d hd d' hd' h q hq => by
      obtain ⟨s, hs, rfl⟩ := key hd
      obtain ⟨s', hs', rfl⟩ := key hd'
      have hss : s ≠ s' := fun e => h (by rw [e])
      unfold discHeight at hq ⊢
      by_contra! h
      have h₁ : (q.1 - s / 25) ^ 2 ≤ (3 / 100) ^ 2 := by nlinarith [sq_nonneg (q.2 - 1 / 2)]
      have h₂ : (q.1 - s' / 25) ^ 2 ≤ (3 / 100) ^ 2 := by nlinarith [sq_nonneg (q.2 - 1 / 2)]
      have h₃ := abs_le_of_sq_le_sq' h₁ (by norm_num)
      have h₄ := abs_le_of_sq_le_sq' h₂ (by norm_num)
      obtain rfl | rfl := hs <;> obtain rfl | rfl := hs' <;> first | exact hss rfl | linarith)
    fun d hd q hq => by
      obtain ⟨s, hs, rfl⟩ := key hd
      unfold discHeight at hq
      unfold circleHeight
      have h₁ : (q.1 - s / 25) ^ 2 ≤ (3 / 100) ^ 2 := by nlinarith [sq_nonneg (q.2 - 1 / 2)]
      have h₂ := abs_le_of_sq_le_sq' h₁ (by norm_num)
      obtain rfl | rfl := hs <;> nlinarith
  exact ⟨Z, by rw [hZ]; simp⟩

/-! ### Overlapping discs, and discs outside -/

/-- Two discs that overlap are not removed from one surface. -/
theorem not_exists_overlap : ¬ ∃ Z : SurfaceFamily 0,
    Z.discs = {((2500, 2500), 0, 1 / 2), ((2500, 2500), 1 / 100, 1 / 2)} := by
  rintro ⟨Z, hZ⟩
  have h₁ : ((2500, 2500), 0, 1 / 2) ∈ Z.discs := hZ ▸ mem_insert _ _
  have h₂ : ((2500, 2500), 1 / 100, 1 / 2) ∈ Z.discs := hZ ▸ mem_insert_of_mem _ rfl
  have h := eq_of_mem_inter h₁ h₂ (q := (0, 1 / 2)) (by unfold discHeight; norm_num)
    (by unfold discHeight; norm_num)
  norm_num at h

/-- A disc outside the bounding disc is not removed. -/
theorem not_exists_outside : ¬ ∃ Z : SurfaceFamily 0, ((64, 64), 1, 1 / 2) ∈ Z.discs := by
  rintro ⟨Z, hZ⟩
  have h := subset_of_mem hZ (show discHeight _ (1, 1 / 2) ≤ 0 by unfold discHeight; norm_num)
  change circleHeight _ ≤ 0 at h
  unfold circleHeight at h
  norm_num at h

/-! ### Families -/

/-- **The surface is determined by its height.** -/
theorem bordism_unique {Z Z' : SurfaceFamily l} (hl : Z.level = Z'.level)
    (hh : Z.height = Z'.height) : Z.bordism = Z'.bordism :=
  SurfaceFamily.bordism_ext hl hh

/-- The vertices of a simplex of surfaces are surfaces with the same small discs. -/
theorem exists_vertex (Z : SurfaceFamily l) (i : Fin (l + 1)) : ∃ Z' : SurfaceFamily 0,
    Z'.discs = Z.discs ∧ Z'.level = Z.level ∧ Z'.height 0 = Z.height i ∧
      Z'.bordism = ((Bord 1 1).obj _).map (SimplexCategory.const ⦋0⦌ ⦋l⦌ i).op Z.bordism :=
  have : Mono (SimplexCategory.const ⦋0⦌ ⦋l⦌ i) :=
    SimplexCategory.mono_iff_injective.2 fun a b _ => Subsingleton.elim (α := Fin 1) a b
  ⟨Z.restrict (SimplexCategory.const ⦋0⦌ ⦋l⦌ i), rfl, rfl, rfl, rfl⟩

/-- **Surfaces with the same small discs are joined by a path**, and so how a surface runs between
its ends does not matter. -/
theorem exists_path {Z Z' : SurfaceFamily 0} (hd : Z'.discs = Z.discs) (hl : Z'.level = Z.level) :
    ∃ P : SurfaceFamily 1, P.discs = Z.discs ∧ P.level = Z.level ∧
      ((Bord 1 1).obj _).map (SimplexCategory.δ 1).op P.bordism = Z.bordism ∧
      ((Bord 1 1).obj _).map (SimplexCategory.δ 0).op P.bordism = Z'.bordism := by
  have h₁ : HasCircles Z.discs Z.level (Z'.height 0) := hd ▸ hl ▸ Z'.lower 0
  let P : SurfaceFamily 1 := .ofHeights (D := Z.discs) (h := ![Z.height 0, Z'.height 0])
    (Fin.forall_fin_two.2 ⟨Z.contDiff 0, Z'.contDiff 0⟩)
    (Fin.forall_fin_two.2 ⟨Z.isCut 0, hasCircles_iff.1 h₁⟩)
    (Fin.forall_fin_two.2 ⟨Z.isCut_zero 0, Z'.isCut_zero 0⟩) Z.level_nonpos
  refine ⟨P, rfl, rfl, ?_, ?_⟩
  · exact SurfaceFamily.bordism_ext (Z := P.restrict (SimplexCategory.δ 1)) rfl
      (funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl)
  · exact SurfaceFamily.bordism_ext (Z := P.restrict (SimplexCategory.δ 0)) hl.symm
      (funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl)

end AdditionalLemmas.Discs.SurfaceTests

end
