import Canon.Lemmas.DefectTQFT.AGS.BandPush
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.FundamentalGroup.UnionGeneration
import Canon.Lemmas.Surface.EulerType
import Canon.Lemmas.Surface.FiniteOrderSimple.SeparatingSides
import Canon.Lemmas.Surface.OneBoundaryType
import Mathlib.Analysis.Convex.PathConnected

/-!
# The group of a surface less a point, cut along a separating band

A band that separates a closed surface of genus `g` and carries the removed point at height one.
The two sides have genera `m + k = g`; their groups generate the group of the surface less the
point, the core is the relator of the first side, a parallel of the core above the point is the
relator of the second, and the rim of the point is the product of the two.

## Main results

* `DefectTQFT.AGS.bandRimLoop_eq_core_mul`: the relation in the band.
* `DefectTQFT.AGS.exists_generators_of_separating`
-/

open Function Set Topology Surface
open Surface.FiniteOrderSimple (annulusMap core)
open scoped Manifold ContDiff unitInterval Real

noncomputable section

namespace DefectTQFT.AGS

/-! ### Lifts -/

/-- A half circle in the plane from `(a, 0)` to `(a, 2)`, passing `(a + d, 1)`. -/
def arcLift (a d : ℝ) : Path ((a, 0) : ℝ × ℝ) (a, 2) where
  toFun u := (a + d * Real.sin (π * u), 1 - Real.cos (π * u))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp; norm_num

/-- The half circle, pointwise. -/
theorem arcLift_apply (a d : ℝ) (u : I) :
    arcLift a d u = (a + d * Real.sin (π * u), 1 - Real.cos (π * u)) :=
  rfl

/-- The sine on the half turn is between zero and one. -/
theorem sin_pi_mul_mem (u : I) : Real.sin (π * u) ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_nonneg u.2.1)
    (mul_le_of_le_one_right Real.pi_nonneg u.2.2), Real.sin_le_one _⟩

/-- A segment in the plane, pointwise. -/
theorem segment_apply_prod (u v : ℝ × ℝ) (t : I) :
    Path.segment u v t = (u.1 + (t : ℝ) * (v.1 - u.1), u.2 + (t : ℝ) * (v.2 - u.2)) := by
  show AffineMap.lineMap u v (t : ℝ) = _
  ext <;> simp [AffineMap.lineMap_apply_module] <;> ring

section Band

variable {M : Type*} [TopologicalSpace M] {Φ : Circle × ℝ → M} (hc : Continuous Φ)
  (hi : Injective Φ)

/-- The half circle to the right of the point, from the base point to a point at height two. -/
def bandArc (d : ℝ) (hd : d = 1 ∨ d = -1) {x : ↥({Φ (1, 1)}ᶜ : Set M)}
    (hx : (x : M) = Φ (1, 2)) : Path (bandBase hi) x where
  toFun u := ⟨Φ (Circle.exp (d * Real.sin (π * u)), 1 - Real.cos (π * u)), fun h => by
    obtain ⟨he, hu⟩ := Prod.mk.injEq .. ▸ hi h
    rw [sub_eq_self] at hu
    have hs : Real.sin (π * u) ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq (π * u)]
    have hs1 : Real.sin (π * u) = 1 := by nlinarith [(sin_pi_mul_mem u).1, (sin_pi_mul_mem u).2]
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 he
    have h2 : (1 : ℝ) < (2 * π) ^ 2 := by nlinarith [Real.two_le_pi]
    have h1 : (m : ℝ) ^ 2 * (2 * π) ^ 2 = 1 := by
      rw [← mul_pow, ← hm, hs1]; rcases hd with rfl | rfl <;> norm_num
    rcases eq_or_ne m 0 with rfl | hm0
    · simp at h1
    · have : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast (sq_pos_of_ne_zero hm0 : 0 < m ^ 2)
      nlinarith⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp [bandBase])
  target' := Subtype.ext (by simp [hx]; norm_num)

/-- The half circle, in the annulus. -/
theorem coe_bandArc (d : ℝ) (hd : d = 1 ∨ d = -1) {x : ↥({Φ (1, 1)}ᶜ : Set M)}
    (hx : (x : M) = Φ (1, 2)) (u : I) :
    (bandArc hc hi d hd hx u : M) =
      Φ (Circle.exp (d * Real.sin (π * u)), 1 - Real.cos (π * u)) :=
  rfl

/-- **The relation in the band.**  The rim is the core times the inverse of the upper circle,
the latter carried to the base point along the half circle. -/
theorem bandRimLoop_eq_core_mul {x : ↥({Φ (1, 1)}ᶜ : Set M)} (hx : (x : M) = Φ (1, 2))
    (top : Path x x) (htop : ∀ t, (top t : M) = Φ (Circle.exp (2 * π * t), 2)) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (bandRimLoop hc hi)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (bandCoreLoop hc hi)) *
        (FundamentalGroup.fundamentalGroupMulEquivOfPath (bandArc hc hi 1 (Or.inl rfl) hx).symm
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk top)))⁻¹ := by
  set β := bandArc hc hi 1 (Or.inl rfl) hx with hβ
  set γ := bandArc hc hi (-1) (Or.inr rfl) hx with hγ
  have h1 : bandRimLoop hc hi = β.trans γ.symm := by
    refine Path.ext (funext fun t => Subtype.ext ?_)
    rw [coe_bandRimLoop, Path.trans_apply]
    split_ifs with h
    · rw [hβ, coe_bandArc]
      ring_nf
    · simp only [Path.symm_apply, Function.comp_apply, hγ, coe_bandArc, unitInterval.coe_symm_eq]
      have e : π * (1 - (2 * (t : ℝ) - 1)) = 2 * π - 2 * π * t := by ring
      simp only [e, Real.sin_two_pi_sub, Real.cos_two_pi_sub, neg_mul, one_mul, neg_neg]
  have h2 : (β.trans top).Homotopic ((bandCoreLoop hc hi).trans γ) := by
    refine homotopic_bandPlane_of_strip hc hi
      (((arcLift 0 1).trans (Path.segment _ ((2 * π, 2) : ℝ × ℝ))))
      ((Path.segment ((0, 0) : ℝ × ℝ) (2 * π, 0)).trans (arcLift (2 * π) (-1)))
      (trans_apply_lift Subtype.val (fun u : ℝ × ℝ => Φ (Circle.exp u.1, u.2)) (fun u => ?_)
        fun u => ?_)
      (trans_apply_lift Subtype.val (fun u : ℝ × ℝ => Φ (Circle.exp u.1, u.2)) (fun u => ?_)
        fun u => ?_)
      (fun t => ?_) (fun t => ?_) fun t => ?_
    · simp [hβ, coe_bandArc, arcLift_apply]
    · rw [htop, segment_apply_prod]
      ring_nf
    · rw [coe_bandCoreLoop, segment_apply_prod]
      ring_nf
    · simp [hγ, coe_bandArc, arcLift_apply, Circle.exp_sub, Circle.exp_neg, ← sub_eq_add_neg]
    all_goals simp only [Path.trans_apply]
    all_goals split_ifs with h
    all_goals generalize (⟨_, _⟩ : I) = u
    all_goals simp only [arcLift_apply, segment_apply_prod]
    all_goals have hs := sin_pi_mul_mem u
    all_goals have hpi := Real.two_le_pi
    · exact ⟨by simpa using hs.1, by linarith [hs.2]⟩
    · exact ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
    · exact ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
    · exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    · rintro (⟨-, h0⟩ | ⟨h0, -⟩)
      · have : (u : ℝ) = 0 := by
          simpa [Real.pi_ne_zero] using h0
        simp [this]
      · linarith [hs.2]
    · rintro (⟨-, h0⟩ | ⟨h0, -⟩)
      · linarith [hs.2]
      · have : (u : ℝ) = 1 := by
          have : (2 * π) * ((u : ℝ) - 1) = 0 := by linarith
          linarith [(mul_eq_zero.1 this).resolve_left (by positivity)]
        simp [this]; norm_num
  have e2 := Path.Homotopic.Quotient.eq.2 h2
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at e2
  rw [h1, FundamentalGroup.fundamentalGroupMulEquivOfPath_apply, Path.symm_symm,
    FundamentalGroup.inv_def, FundamentalGroup.mul_def]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  generalize Path.Homotopic.Quotient.mk β = B at e2 ⊢
  generalize Path.Homotopic.Quotient.mk γ = G at e2 ⊢
  generalize Path.Homotopic.Quotient.mk top = T at e2 ⊢
  generalize Path.Homotopic.Quotient.mk (bandCoreLoop hc hi) = C at e2 ⊢
  obtain rfl : G = C.symm.trans (B.trans T) := by
    rw [e2, ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  have hrev : ∀ {a b c : ↥({Φ (1, 1)}ᶜ : Set M)} (p : Path.Homotopic.Quotient a b)
      (q : Path.Homotopic.Quotient b c), (p.trans q).symm = q.symm.trans p.symm := by
    intro a b c p q
    induction p using Path.Homotopic.Quotient.ind with | _ p =>
    induction q using Path.Homotopic.Quotient.ind with | _ q =>
    simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
      Path.trans_symm]
  have hsymm : ∀ {a b : ↥({Φ (1, 1)}ᶜ : Set M)} (p : Path.Homotopic.Quotient a b),
      p.symm.symm = p := by
    intro a b p
    induction p using Path.Homotopic.Quotient.ind with | _ p =>
    simp only [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]
  show B.trans (C.symm.trans (B.trans T)).symm = (B.trans (T.trans B.symm)).symm.trans C
  simp [hrev, hsymm, Path.Homotopic.Quotient.trans_assoc]

end Band

/-! ### The two sides -/

section Sides

variable {M : Type} [TopologicalSpace M] {Φ : Circle × ℝ → M}

/-- The function of the height that pushes the heights below one to zero. -/
def pushDown (h : ℝ) : ℝ := -max 0 (min h (2 - h))

/-- The function of the height that pushes the heights between zero and two to two. -/
def pushUp (h : ℝ) : ℝ := max 0 (min (2 - h) (h + 2))

/-- Between zero and two the push upwards ends at two, above it changes nothing. -/
theorem pushUp_spec {h : ℝ} (h0 : 0 ≤ h) :
    0 ≤ pushUp h ∧ (h ≤ 2 → h + pushUp h = 2) ∧ (2 ≤ h → pushUp h = 0) := by
  refine ⟨le_max_left _ _, fun h2 => ?_, fun h2 => ?_⟩
  · rw [pushUp, min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [pushUp, min_eq_left (by linarith), max_eq_left (by linarith)]

/-- The push downwards keeps heights below one there and moves them to heights at most zero. -/
theorem pushDown_spec {h : ℝ} (h1 : h < 1) {s : ℝ} (hs : s ∈ Icc 0 1) :
    h + s * pushDown h < 1 ∧ h + 1 * pushDown h ≤ 0 := by
  rcases le_total h 0 with h0 | h0
  · rw [pushDown, min_eq_left (by linarith), max_eq_left h0]
    constructor <;> linarith
  · rw [pushDown, min_eq_left (by linarith), max_eq_right h0]
    constructor <;> nlinarith [hs.1, hs.2]

variable [T2Space M]

/-- The push downwards is continuous. -/
theorem continuous_bandPush_pushDown (hΦ : IsOpenEmbedding Φ) :
    Continuous fun p : ℝ × M => bandPush Φ pushDown p.1 p.2 :=
  continuous_bandPush hΦ (by unfold pushDown; fun_prop) (a := 0) (b := 2) fun t ht => by
    rcases not_and_or.1 ht with h | h <;> rw [not_le] at h
    · rw [pushDown, max_eq_left (le_trans (min_le_left _ _) h.le), neg_zero]
    · rw [pushDown, max_eq_left (le_trans (min_le_right _ _) (by linarith)), neg_zero]

/-- The push upwards is continuous. -/
theorem continuous_bandPush_pushUp (hΦ : IsOpenEmbedding Φ) :
    Continuous fun p : ℝ × M => bandPush Φ pushUp p.1 p.2 :=
  continuous_bandPush hΦ (by unfold pushUp; fun_prop) (a := -2) (b := 2) fun t ht => by
    rcases not_and_or.1 ht with h | h <;> rw [not_le] at h
    · rw [pushUp, max_eq_left (le_trans (min_le_right _ _) (by linarith))]
    · rw [pushUp, max_eq_left (le_trans (min_le_left _ _) (by linarith))]

/-- **Generation.**  If two closed connected sets cover the space and meet in the core, one
containing the lower and the other the upper half of the annulus, the group of the space less
`Φ (1, 1)` is generated by the loops of the lower side and by those of the upper side pushed
above height two and carried back along the half circle. -/
theorem eq_top_of_sides (hΦ : IsOpenEmbedding Φ) [LocallyPathConnectedSpace M] {A B : Set M}
    (hA : IsClosed A) (hB : IsClosed B) (hAc : IsConnected A) (hBc : IsConnected B)
    (hcov : A ∪ B = univ) (hAB : A ∩ B ⊆ Φ '' {p | p.2 = 0})
    (hAU : ∀ p, Φ p ∈ A ↔ p.2 ≤ 0) (hBU : ∀ p, Φ p ∈ B ↔ 0 ≤ p.2)
    (iA : C(A, ↥({Φ (1, 1)}ᶜ : Set M))) (hiA : ∀ a, (iA a : M) = a)
    (jB : C(B, ↥({Φ (1, 1)}ᶜ : Set M))) (hjB : ∀ a, (jB a : M) = bandPush Φ pushUp 1 a)
    (a₀ : A) (ha : iA a₀ = bandBase hΦ.injective) (b₀ : B) (hb : (b₀ : M) = Φ (1, 0))
    (hb2 : (jB b₀ : M) = Φ (1, 2))
    (S : Subgroup (FundamentalGroup _ (bandBase hΦ.injective)))
    (hSA : ∀ g, FundamentalGroup.mapOfEq iA ha g ∈ S)
    (hSB : ∀ g, FundamentalGroup.fundamentalGroupMulEquivOfPath
      (bandArc hΦ.continuous hΦ.injective 1 (Or.inl rfl) hb2).symm
      (FundamentalGroup.map jB b₀ g) ∈ S) :
    S = ⊤ := by
  have hc := hΦ.continuous
  have hi := hΦ.injective
  set β := bandArc hc hi 1 (Or.inl rfl) hb2 with hβ
  have hK : IsClosed (Φ '' ({1} ×ˢ Icc (0 : ℝ) 1)) :=
    ((isCompact_singleton.prod isCompact_Icc).image hc).isClosed
  set OA : Set M := A ∪ Φ '' {p | p.2 < 1} with hOA
  set OB : Set M := (A ∪ Φ '' ({1} ×ˢ Icc (0 : ℝ) 1))ᶜ with hOB
  have hcase : ∀ x, x ∉ A → x ∈ B := fun x hx => ((eq_univ_iff_forall.1 hcov) x).resolve_left hx
  have hAout : ∀ x, x ∈ A → x ∉ range Φ → x ∉ B := fun x hxA hx hxB =>
    hx (image_subset_range _ _ (hAB ⟨hxA, hxB⟩))
  have hOAeq : OA = Bᶜ ∪ Φ '' {p | p.2 < 1} := by
    refine Subset.antisymm ?_ (union_subset_union_left _ fun x hx =>
      ((eq_univ_iff_forall.1 hcov) x).resolve_right hx)
    rintro x (hx | hx)
    · by_cases h : x ∈ B
      · obtain ⟨p, hp, rfl⟩ := hAB ⟨hx, h⟩
        exact Or.inr ⟨p, by simp [show p.2 = 0 from hp], rfl⟩
      · exact Or.inl h
    · exact Or.inr hx
  have hOAo : IsOpen OA := hOAeq ▸ hB.isOpen_compl.union
    (hΦ.isOpenMap _ (isOpen_lt continuous_snd continuous_const))
  have hOBo : IsOpen OB := (hA.union hK).isOpen_compl
  have hOBB : OB ⊆ B := fun x hx => hcase x fun h => hx (Or.inl h)
  -- the pushes stay in their sets and avoid the point
  have hdown : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ OA,
      bandPush Φ pushDown s x ∈ OA ∧ bandPush Φ pushDown s x ≠ Φ (1, 1) ∧
        bandPush Φ pushDown 1 x ∈ A := by
    intro s hs x hx
    by_cases h : x ∈ range Φ
    · obtain ⟨p, rfl⟩ := h
      have hp : p.2 < 1 := by
        rcases hx with hx | ⟨q, hq, hqp⟩
        · linarith [(hAU p).1 hx]
        · exact hi hqp ▸ hq
      obtain ⟨h1, h2⟩ := pushDown_spec hp hs
      rw [bandPush_apply hi, bandPush_apply hi]
      exact ⟨Or.inr ⟨_, h1, rfl⟩, fun h => h1.ne (congrArg Prod.snd (hi h)), (hAU _).2 h2⟩
    · rw [bandPush_of_notMem _ _ h, bandPush_of_notMem _ _ h]
      refine ⟨hx, fun e => h (e ▸ mem_range_self _), ?_⟩
      exact hx.resolve_right fun ⟨q, _, hq⟩ => h ⟨q, hq⟩
  have hup : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ OB,
      bandPush Φ pushUp s x ∈ OB ∧ bandPush Φ pushUp s x ≠ Φ (1, 1) := by
    intro s hs x hx
    by_cases h : x ∈ range Φ
    · obtain ⟨p, rfl⟩ := h
      have hp : 0 < p.2 := not_le.1 fun h => hx (Or.inl ((hAU p).2 h))
      have hp1 : p.1 = 1 → 1 < p.2 := fun h1 => not_le.1 fun h2 =>
        hx (Or.inr ⟨p, ⟨h1, hp.le, h2⟩, rfl⟩)
      have hge : p.2 ≤ p.2 + s * pushUp p.2 :=
        le_add_of_nonneg_right (mul_nonneg hs.1 (pushUp_spec hp.le).1)
      rw [bandPush_apply hi]
      constructor
      · rintro (h' | ⟨q, ⟨hq1, -, hq2⟩, hq⟩)
        · have := (hAU _).1 h'
          linarith
        · obtain rfl := hi hq
          linarith [hp1 hq1]
      · intro h'
        obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ hi h'
        linarith [hp1 e1]
    · rw [bandPush_of_notMem _ _ h]
      exact ⟨hx, fun e => h (e ▸ mem_range_self _)⟩
  -- path-connectedness
  have hOAc : IsPathConnected OA := hOAo.isConnected_iff_isPathConnected.1
    (hAc.union ⟨Φ (1, 0), (hAU _).2 le_rfl, ⟨(1, 0), show (0 : ℝ) < 1 from zero_lt_one, rfl⟩⟩ (by
      rw [show {p : Circle × ℝ | p.2 < 1} = univ ×ˢ Iio 1 by ext; simp]
      exact (isConnected_univ.prod isConnected_Iio).image _ hc.continuousOn))
  have hOBc : IsPathConnected OB := by
    refine hOBo.isConnected_iff_isPathConnected.1 ?_
    set K : Set M := bandPush Φ pushUp 1 '' B
    have hKB : K ⊆ OB := by
      rintro _ ⟨x, hx, rfl⟩
      by_cases h : x ∈ range Φ
      · obtain ⟨p, rfl⟩ := h
        have hp : 0 ≤ p.2 := (hBU p).1 hx
        have h2 : 2 ≤ p.2 + 1 * pushUp p.2 := by
          rcases le_total p.2 2 with h | h
          · linarith [(pushUp_spec hp).2.1 h]
          · linarith [(pushUp_spec hp).1]
        rw [bandPush_apply hi]
        rintro (h' | ⟨q, ⟨-, -, hq2⟩, hq⟩)
        · linarith [(hAU _).1 h']
        · obtain rfl := hi hq
          linarith
      · rw [bandPush_of_notMem _ _ h]
        rintro (h' | ⟨q, -, hq⟩)
        · exact hAout x h' h hx
        · exact h ⟨q, hq⟩
    have hx₀ : Φ (1, 2) ∈ K := ⟨b₀, b₀.2, (hjB b₀).symm.trans hb2⟩
    have hKc : IsConnected K :=
      hBc.image _ ((continuous_bandPush_pushUp hΦ).comp
        (continuous_const.prodMk continuous_id)).continuousOn
    refine ⟨⟨_, hKB hx₀⟩, isPreconnected_of_forall (Φ (1, 2)) fun y hy => ?_⟩
    refine ⟨K ∪ (fun s => bandPush Φ pushUp s y) '' Icc 0 1, ?_, Or.inl hx₀,
      Or.inr ⟨0, left_mem_Icc.2 zero_le_one, bandPush_zero hi _ y⟩, ?_⟩
    · rintro z (hz | ⟨s, hs, rfl⟩)
      · exact hKB hz
      · exact (hup s hs y hy).1
    · refine IsPreconnected.union (bandPush Φ pushUp 1 y) ⟨y, hOBB hy, rfl⟩
        ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩ hKc.isPreconnected ?_
      exact isPreconnected_Icc.image _ ((continuous_bandPush_pushUp hΦ).comp
        (continuous_id.prodMk continuous_const)).continuousOn
  have hint : IsPathConnected (OA ∩ OB) := by
    have e : OA ∩ OB =
        (fun u : ℝ × ℝ => Φ (Circle.exp u.1, u.2)) '' (Ioo 0 (2 * π) ×ˢ Ioo 0 1) := by
      ext x
      constructor
      · rintro ⟨hxA, hxB⟩
        obtain ⟨⟨z, t⟩, ht, rfl⟩ := hxA.resolve_left fun h => hxB (Or.inl h)
        have h0 : 0 < t := not_le.1 fun h => hxB (Or.inl ((hAU _).2 h))
        have hz : z ≠ 1 := fun h => hxB (Or.inr ⟨(z, t), ⟨h, h0.le, le_of_lt ht⟩, rfl⟩)
        obtain ⟨r, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
        refine ⟨(2 * π * r, t), ⟨⟨?_, ?_⟩, h0, ht⟩, rfl⟩
        · refine lt_of_le_of_ne (mul_nonneg (by positivity) r.2.1) fun h => hz ?_
          rw [show 2 * π * (r : ℝ) = 0 from h.symm, Circle.exp_zero]
        · refine lt_of_le_of_ne (mul_le_of_le_one_right (by positivity) r.2.2) fun h => hz ?_
          rw [show 2 * π * (r : ℝ) = 2 * π from h, Circle.exp_two_pi]
      · rintro ⟨⟨r, t⟩, ⟨hr, h0, h1⟩, rfl⟩
        refine ⟨Or.inr ⟨_, h1, rfl⟩, ?_⟩
        rintro (h | ⟨q, ⟨hq, -⟩, hqe⟩)
        · exact h0.not_ge ((hAU _).1 h)
        · obtain rfl := hi hqe
          have hover : IsOverPuncture (r, 1) := Prod.ext hq rfl
          rcases hover.fst_eq (Ioo_subset_Icc_self hr) with h | h
          · exact hr.1.ne' h
          · exact hr.2.ne h
    rw [e]
    have hne : (Ioo (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) 1).Nonempty :=
      ⟨(π, 1 / 2), ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, by norm_num, by norm_num⟩
    exact (((convex_Ioo _ _).prod (convex_Ioo _ _)).isPathConnected hne).image' (by fun_prop)
  -- the base point of the intersection and the paths to it
  have hwm : Φ (Circle.exp π, 1 / 2) ∈ OA ∩ OB := by
    refine ⟨Or.inr ⟨(Circle.exp π, 1 / 2), show (1 / 2 : ℝ) < 1 by norm_num, rfl⟩, ?_⟩
    rintro (h | ⟨q, ⟨hq, -⟩, hqe⟩)
    · have := (hAU _).1 h
      norm_num at this
    · obtain rfl := hi hqe
      have hover : IsOverPuncture (π, 1) := Prod.ext hq rfl
      rcases hover.fst_eq ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩ with h | h <;>
        linarith [Real.pi_pos]
  let w : ↥({Φ (1, 1)}ᶜ : Set M) := ⟨Φ (Circle.exp π, 1 / 2), fun h => by
    have e : (1 / 2 : ℝ) = 1 := congrArg Prod.snd (hi h)
    norm_num at e⟩
  -- the two retractions
  let fA : C(↥(Subtype.val ⁻¹' OA : Set ↥({Φ (1, 1)}ᶜ : Set M)), ↥({Φ (1, 1)}ᶜ : Set M)) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let fB : C(↥(Subtype.val ⁻¹' OB : Set ↥({Φ (1, 1)}ᶜ : Set M)), ↥({Φ (1, 1)}ᶜ : Set M)) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let rA : C(↥(Subtype.val ⁻¹' OA : Set ↥({Φ (1, 1)}ᶜ : Set M)), A) :=
    ⟨fun x => ⟨_, (hdown 1 (right_mem_Icc.2 zero_le_one) _ x.2).2.2⟩,
      ((continuous_bandPush_pushDown hΦ).comp (continuous_const.prodMk
        (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _⟩
  let rB : C(↥(Subtype.val ⁻¹' OB : Set ↥({Φ (1, 1)}ᶜ : Set M)), B) :=
    ⟨fun x => ⟨_, hOBB x.2⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let HA : fA.Homotopy (iA.comp rA) :=
    { toFun := fun q => ⟨bandPush Φ pushDown q.1 q.2.1.1, (hdown q.1 q.1.2 _ q.2.2).2.1⟩
      continuous_toFun := ((continuous_bandPush_pushDown hΦ).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _
      map_zero_left := fun x => Subtype.ext (bandPush_zero hi _ _)
      map_one_left := fun x => Subtype.ext (((hiA (rA x)).trans (by simp [rA])).symm) }
  let HB : fB.Homotopy (jB.comp rB) :=
    { toFun := fun q => ⟨bandPush Φ pushUp q.1 q.2.1.1, (hup q.1 q.1.2 _ q.2.2).2⟩
      continuous_toFun := ((continuous_bandPush_pushUp hΦ).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _
      map_zero_left := fun x => Subtype.ext (bandPush_zero hi _ _)
      map_one_left := fun x => Subtype.ext (((hjB (rB x)).trans (by simp [rB])).symm) }
  let wA : ↥(Subtype.val ⁻¹' OA : Set ↥({Φ (1, 1)}ᶜ : Set M)) := ⟨w, hwm.1⟩
  let wB : ↥(Subtype.val ⁻¹' OB : Set ↥({Φ (1, 1)}ᶜ : Set M)) := ⟨w, hwm.2⟩
  have ha' : (a₀ : M) = Φ (1, 0) := (hiA a₀).symm.trans (congrArg Subtype.val ha)
  let pA : Path a₀ (rA wA) :=
    { toFun := fun t => ⟨Φ (Circle.exp (π * t), 0), (hAU _).2 le_rfl⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp [ha'])
      target' := Subtype.ext (by
        show _ = bandPush Φ pushDown 1 (Φ (Circle.exp π, 1 / 2))
        rw [bandPush_apply hi]
        norm_num [pushDown]) }
  let pB : Path b₀ (rB wB) :=
    { toFun := fun t => ⟨Φ (Circle.exp (π * t), t / 2), (hBU _).2 (div_nonneg t.2.1 zero_le_two)⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp [hb])
      target' := Subtype.ext (by simp [rB, wB, w]) }
  let τA := (pA.map iA.continuous).trans (HA.evalAt wA).symm
  let τB := (pB.map jB.continuous).trans (HB.evalAt wB).symm
  -- the two changes of base point agree
  have hτ : (τA.cast ha.symm rfl).Homotopic (β.trans τB) := by
    refine homotopic_bandPlane_of_strip hc hi
      ((Path.segment ((0, 0) : ℝ × ℝ) (π, 0)).trans (Path.segment _ ((π, 1 / 2) : ℝ × ℝ)))
      ((arcLift 0 1).trans
        ((Path.segment _ ((π, 2) : ℝ × ℝ)).trans (Path.segment _ ((π, 1 / 2) : ℝ × ℝ))))
      (trans_apply_lift Subtype.val (fun u : ℝ × ℝ => Φ (Circle.exp u.1, u.2))
        (fun u => ?_) fun u => ?_)
      (trans_apply_lift Subtype.val (fun u : ℝ × ℝ => Φ (Circle.exp u.1, u.2)) (fun u => ?_)
        (trans_apply_lift Subtype.val (fun u : ℝ × ℝ => Φ (Circle.exp u.1, u.2))
          (fun u => ?_) fun u => ?_))
      (fun t => ?_) (fun t => ?_) fun t ht => ?_
    · show (iA (pA u) : M) = _
      rw [hiA, segment_apply_prod]
      show Φ _ = Φ _
      ring_nf
    · show bandPush Φ pushDown (unitInterval.symm u : ℝ) (Φ (Circle.exp π, 1 / 2)) = _
      rw [bandPush_apply hi, segment_apply_prod, unitInterval.coe_symm_eq]
      norm_num [pushDown]
      ring_nf
    · simp [hβ, coe_bandArc, arcLift_apply]
    · show (jB (pB u) : M) = _
      have hu : 0 ≤ (u : ℝ) / 2 := div_nonneg u.2.1 zero_le_two
      rw [hjB, show ((pB u : B) : M) = Φ (Circle.exp (π * u), u / 2) from rfl, bandPush_apply hi,
        one_mul, (pushUp_spec hu).2.1 (by linarith [u.2.2]), segment_apply_prod]
      ring_nf
    · show bandPush Φ pushUp (unitInterval.symm u : ℝ) (Φ (Circle.exp π, 1 / 2)) = _
      rw [bandPush_apply hi, segment_apply_prod, unitInterval.coe_symm_eq]
      norm_num [pushUp]
      ring_nf
    · simp only [Path.trans_apply]
      split_ifs
      all_goals generalize (⟨_, _⟩ : I) = u
      all_goals simp only [segment_apply_prod]
      all_goals constructor <;> nlinarith [u.2.1, u.2.2, Real.pi_pos]
    · simp only [Path.trans_apply]
      split_ifs
      all_goals generalize (⟨_, _⟩ : I) = u
      all_goals simp only [arcLift_apply, segment_apply_prod]
      all_goals have hs := sin_pi_mul_mem u
      all_goals
        constructor <;> nlinarith [u.2.1, u.2.2, hs.1, hs.2, Real.pi_pos, Real.two_le_pi]
    · have h0 : ∀ u : I, ((Path.segment ((0, 0) : ℝ × ℝ) (π, 0)).trans
          (Path.segment _ ((π, 1 / 2) : ℝ × ℝ)) u).1 =
            if (u : ℝ) ≤ 1 / 2 then 2 * π * u else π := by
        intro u
        simp only [Path.trans_apply]
        split_ifs <;> simp only [segment_apply_prod] <;> ring
      rw [h0] at ht
      have htπ := Real.pi_pos
      have ht0 : (t : ℝ) = 0 := by
        split_ifs at ht with h <;> rcases ht with ⟨h', -⟩ | ⟨h', -⟩
        · simpa [Real.pi_ne_zero] using h'
        · nlinarith [t.2.2]
        · linarith
        · linarith
      obtain rfl : t = 0 := Subtype.ext ht0
      simp
  -- loops of the two sets
  let τ := τA.cast ha.symm (rfl : w = fA wA)
  have key : (S.map (FundamentalGroup.fundamentalGroupMulEquivOfPath τ).toMonoidHom) = ⊤ := by
    have hind : IsInducing (Subtype.val : ↥({Φ (1, 1)}ᶜ : Set M) → M) := IsInducing.subtypeVal
    have himg : ∀ O : Set M, (∀ x ∈ O, x ≠ Φ (1, 1)) → IsPathConnected O →
        IsPathConnected (Subtype.val ⁻¹' O : Set ↥({Φ (1, 1)}ᶜ : Set M)) := fun O hO hOc => by
      rw [hind.isPathConnected_iff, image_preimage_eq_inter_range, Subtype.range_coe,
        show O ∩ ({Φ (1, 1)}ᶜ : Set M) = O from inter_eq_left.2 hO]
      exact hOc
    refine FundamentalGroup.eq_top_of_isOpen_union (hOAo.preimage continuous_subtype_val)
      (hOBo.preimage continuous_subtype_val) (eq_univ_of_forall fun x => ?_)
      (himg OA (fun x hx => ?_) hOAc) (himg OB (fun x hx => ?_) hOBc)
      (himg _ (fun x hx => ?_) hint) (w := w) ⟨hwm.1, hwm.2⟩ _ (fun q hq => ?_) fun q hq => ?_
    · show (x : M) ∈ OA ∨ (x : M) ∈ OB
      by_contra h
      rw [not_or] at h
      rcases not_not.1 h.2 with h' | ⟨q, ⟨hq1, -, hq2⟩, hq⟩
      · exact h.1 (Or.inl h')
      · refine h.1 (Or.inr ⟨q, lt_of_le_of_ne hq2 fun e => x.2 ?_, hq⟩)
        rw [← hq]
        exact congrArg Φ (Prod.ext hq1 e)
    · rintro rfl
      rcases hx with hx | ⟨p, hp, hpe⟩
      · have := (hAU _).1 hx
        norm_num at this
      · obtain rfl := hi hpe
        exact lt_irrefl (1 : ℝ) hp
    · rintro rfl
      exact hx (Or.inr ⟨(1, 1), ⟨rfl, zero_le_one, le_rfl⟩, rfl⟩)
    · rintro rfl
      exact hx.2 (Or.inr ⟨(1, 1), ⟨rfl, zero_le_one, le_rfl⟩, rfl⟩)
    · obtain ⟨g', hg'⟩ := exists_map_eq_of_homotopy HA pA
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q.subtypeMk hq)))
      refine ⟨FundamentalGroup.mapOfEq iA ha g', hSA g', Eq.trans ?_ hg'.symm⟩
      have hcast : ∀ (b : ↥({Φ (1, 1)}ᶜ : Set M)) (hb : iA a₀ = b),
          FundamentalGroup.fundamentalGroupMulEquivOfPath (τA.cast hb.symm (rfl : w = fA wA))
            (FundamentalGroup.mapOfEq iA hb g') =
          FundamentalGroup.fundamentalGroupMulEquivOfPath τA (FundamentalGroup.map iA a₀ g') := by
        rintro _ rfl
        rw [FundamentalGroup.mapOfEq_rfl_apply]
        rfl
      exact hcast _ ha
    · obtain ⟨g', hg'⟩ := exists_map_eq_of_homotopy HB pB
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q.subtypeMk hq)))
      refine ⟨_, hSB g', Eq.trans ?_ hg'.symm⟩
      show FundamentalGroup.fundamentalGroupMulEquivOfPath τ _ = _
      rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_congr hτ,
        FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
      refine congrArg _ ?_
      simpa using FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply β.symm
        (FundamentalGroup.map jB b₀ g')
  exact Subgroup.map_injective (MulEquiv.injective _) (key.trans
    (Subgroup.map_top_of_surjective _ (MulEquiv.surjective _)).symm)

end Sides

/-! ### The theorem -/

variable {g : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [BoundarylessManifold (𝓡∂ 2) M] {U : TopologicalSpace.Opens M}
  (Ψ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ U)
  (hc : Continuous (annulusMap Ψ)) (hi : Injective (annulusMap Ψ))

/-- **Generators along a separating band.**  The group of a closed surface of genus `g` less the
point of a separating band is generated by the groups of the two sides; the core is the relator
of one, and the rim is the product of the two relators. -/
theorem exists_generators_of_separating (o : Manifold.Orientation (𝓡∂ 2) M)
    (hM : IsOfType M g 0 0) (hsep : ¬ IsPreconnected (core Ψ)ᶜ) :
    let c := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (bandCoreLoop hc hi))
    let r := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (bandRimLoop hc hi))
    ∃ (m k : ℕ) (X : FreeGroup (Fin m ⊕ Fin m) →* FundamentalGroup _ (bandBase hi))
      (Y : FreeGroup (Fin k ⊕ Fin k) →* FundamentalGroup _ (bandBase hi))
      (x y : FundamentalGroup _ (bandBase hi)),
      m + k = g ∧ X.range ⊔ Y.range = ⊤ ∧ (c = x ∨ c = x⁻¹) ∧
      (X (surfaceRelator m) = x ∨ X (surfaceRelator m) = x⁻¹) ∧
      (Y (surfaceRelator k) = y ∨ Y (surfaceRelator k) = y⁻¹) ∧
      (r = x * y ∨ r = y * x ∨ r⁻¹ = x * y ∨ r⁻¹ = y * x) := by
  intro c r
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) M
  obtain ⟨m, k, A, B, hA, hB, hcov, hAB, hAU, hBU, htA, htB, hpA, hpB, htM⟩ :=
    Surface.FiniteOrderSimple.exists_sides Ψ o hsep
  have hΦ := Surface.FiniteOrderSimple.isOpenEmbedding_annulusMap Ψ
  have hgenus : m + k = g := htM.genus_eq_of_punctured hM rfl
  have hAne : ∀ a : A, (a : M) ≠ annulusMap Ψ (1, 1) := fun a h => by
    have := (hAU (1, 1)).1 (h ▸ a.2)
    norm_num at this
  let iA : C(A, ↥({annulusMap Ψ (1, 1)}ᶜ : Set M)) := ⟨fun a => ⟨a, hAne a⟩, by fun_prop⟩
  have hBne : ∀ a : B, bandPush (annulusMap Ψ) pushUp 1 a ≠ annulusMap Ψ (1, 1) := by
    intro a
    by_cases h : (a : M) ∈ range (annulusMap Ψ)
    · obtain ⟨p, hp⟩ := h
      rw [← hp, bandPush_apply hΦ.injective]
      have h0 : 0 ≤ p.2 := (hBU p).1 (hp ▸ a.2)
      intro h
      have e : p.2 + 1 * pushUp p.2 = 1 := congrArg Prod.snd (hΦ.injective h)
      rcases le_total p.2 2 with h2 | h2
      · linarith [(pushUp_spec h0).2.1 h2]
      · linarith [(pushUp_spec h0).1]
    · rw [bandPush_of_notMem _ _ h]
      exact fun e => h (e ▸ mem_range_self _)
  let jB : C(B, ↥({annulusMap Ψ (1, 1)}ᶜ : Set M)) :=
    ⟨fun a => ⟨_, hBne a⟩, ((continuous_bandPush_pushUp hΦ).comp
      (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  let γA : C(Circle, A) := ⟨fun z => ⟨annulusMap Ψ (z, 0), (hAU _).2 le_rfl⟩, by fun_prop⟩
  let γB : C(Circle, B) := ⟨fun z => ⟨annulusMap Ψ (z, 0), (hBU _).2 le_rfl⟩, by fun_prop⟩
  have hcore : ∀ z, annulusMap Ψ (z, 0) ∈ core Ψ := fun z => ⟨(z, 0), rfl, rfl⟩
  obtain ⟨eA, heA⟩ := htA.exists_mulEquiv_circleClass γA
    (fun z z' h =>
      have e : annulusMap Ψ (z, 0) = annulusMap Ψ (z', 0) := congrArg (fun a : A => (a : M)) h
      (Prod.mk.inj (hi e)).1) fun z => hpA _ (hcore z)
  obtain ⟨eB, heB⟩ := htB.exists_mulEquiv_circleClass γB
    (fun z z' h =>
      have e : annulusMap Ψ (z, 0) = annulusMap Ψ (z', 0) := congrArg (fun a : B => (a : M)) h
      (Prod.mk.inj (hi e)).1) fun z => hpB _ (hcore z)
  have htop : ∀ t, (((FundamentalGroup.circleLoop γB).map jB.continuous) t : M) =
      annulusMap Ψ (Circle.exp (2 * π * t), 2) := by
    intro t
    show bandPush _ pushUp 1 (annulusMap Ψ (Circle.exp (2 * π * t), 0)) = _
    rw [bandPush_apply hΦ.injective]
    norm_num [pushUp]
  have hb2 : (jB (γB 1) : M) = annulusMap Ψ (1, 2) := by
    show bandPush _ pushUp 1 (annulusMap Ψ (1, 0)) = _
    rw [bandPush_apply hΦ.injective]
    norm_num [pushUp]
  let β := bandArc hc hi 1 (Or.inl rfl) hb2
  let X : FreeGroup (Fin m ⊕ Fin m) →* FundamentalGroup _ (bandBase hi) :=
    (FundamentalGroup.map iA (γA 1)).comp eA.symm.toMonoidHom
  let Y : FreeGroup (Fin k ⊕ Fin k) →* FundamentalGroup _ (bandBase hi) :=
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath β.symm).toMonoidHom.comp
      (FundamentalGroup.map jB (γB 1))).comp eB.symm.toMonoidHom
  refine ⟨m, k, X, Y, c, (Y (surfaceRelator k))⁻¹, hgenus, ?_, Or.inl rfl, Or.inl ?_,
    Or.inr (inv_inv _).symm, Or.inl ?_⟩
  · refine eq_top_of_sides hΦ hA hB (isConnected_iff_connectedSpace.2 htA.connectedSpace)
      (isConnected_iff_connectedSpace.2 htB.connectedSpace) hcov hAB.subset hAU hBU
      iA (fun _ => rfl) jB (fun _ => rfl) (γA 1) rfl (γB 1) rfl hb2 _ (fun x => ?_) fun x => ?_
    · refine Subgroup.mem_sup_left ⟨eA x, ?_⟩
      show FundamentalGroup.map iA (γA 1) (eA.symm (eA x)) = _
      rw [MulEquiv.symm_apply_apply]
      exact (FundamentalGroup.mapOfEq_rfl_apply iA x).symm
    · refine Subgroup.mem_sup_right ⟨eB x, ?_⟩
      simp [Y, β]
  · show FundamentalGroup.map iA (γA 1) (eA.symm (surfaceRelator m)) = c
    rw [← heA, MulEquiv.symm_apply_apply]
    rfl
  · show r = c * _
    have hY : Y (surfaceRelator k) = FundamentalGroup.fundamentalGroupMulEquivOfPath β.symm
        (FundamentalGroup.map jB (γB 1) (FundamentalGroup.circleClass γB)) := by
      simp [Y, ← heB]
    rw [hY]
    exact bandRimLoop_eq_core_mul hc hi hb2 _ htop

end DefectTQFT.AGS
