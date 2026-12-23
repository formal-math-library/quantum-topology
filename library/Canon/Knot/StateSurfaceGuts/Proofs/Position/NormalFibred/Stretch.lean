/-
Stretching thin slabs of a disc system to the whole slabs.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.CrossingWord
import Canon.Knot.StateSurfaceGuts.Proofs.Interface

/-!
# Stretching the slabs

A set that is a product in thin slabs about the middle discs is carried to one that is a product
in the closed slabs by an isotopy which moves points along the lines of the slabs only and is
the identity very near the middles.  So it keeps crossings straight and words unchanged.

## Main definitions

* `SkeinStructure.Guts.stretch`: the motions of the lines.

## Main results

* `SkeinStructure.Guts.DiscSystem.exists_stretch`: the isotopy.
* `SkeinStructure.Guts.DiscSystem.word_map`: it keeps words.
-/

open Set Topology Metric Filter
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- A tent over `[ε / 2, 2]` with top `1` at `ε`. -/
def tent (ε u : ℝ) : ℝ :=
  max 0 (min ((u - ε / 2) / (ε / 2)) ((2 - u) / (2 - ε)))

/-- The motion at stage `s` of a line: at stage `1` it carries `[-ε, ε]` onto `[-1, 1]`, and it
fixes `[-ε / 2, ε / 2]` and the outside of `[-2, 2]` throughout. -/
def stretch (ε s t : ℝ) : ℝ :=
  t + s * (1 - ε) * (tent ε t - tent ε (-t))

variable {ε s t : ℝ}

/-- The stretch is continuous in stage and point. -/
theorem continuous_stretch (ε : ℝ) : Continuous fun p : ℝ × ℝ => stretch ε p.1 p.2 := by
  unfold stretch tent
  fun_prop

/-- The tent vanishes below half of `ε`. -/
theorem tent_eq_zero (hε : 0 < ε) (h : t ≤ ε / 2) : tent ε t = 0 :=
  max_eq_left ((min_le_left _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))

/-- The tent vanishes beyond `2`. -/
theorem tent_eq_zero_of_two_le (hε : ε < 2) (h : 2 ≤ t) : tent ε t = 0 :=
  max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))

/-- Very near the middle nothing moves. -/
theorem stretch_eq_self (hε : 0 < ε) (h : |t| ≤ ε / 2) : stretch ε s t = t := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  simp [stretch, tent_eq_zero hε h2, tent_eq_zero hε (show -t ≤ ε / 2 by linarith)]

/-- Beyond height `2` nothing moves. -/
theorem stretch_eq_self_of_two_le (hε : 0 < ε) (hε1 : ε < 1) (h : 2 ≤ |t|) :
    stretch ε s t = t := by
  rcases le_abs'.1 h with h | h
  · simp [stretch, tent_eq_zero hε (show t ≤ ε / 2 by linarith),
      tent_eq_zero_of_two_le (show ε < 2 by linarith) (show 2 ≤ -t by linarith)]
  · simp [stretch, tent_eq_zero hε (show -t ≤ ε / 2 by linarith),
      tent_eq_zero_of_two_le (show ε < 2 by linarith) h]

/-- Stage zero moves nothing. -/
theorem stretch_zero (ε t : ℝ) : stretch ε 0 t = t := by
  simp [stretch]

/-- The tent descends at most at the rate `1 / (2 - ε)`. -/
theorem tent_le_add (hε : 0 < ε) (hε1 : ε < 1) {u v : ℝ} (huv : u ≤ v) :
    tent ε u ≤ tent ε v + (v - u) / (2 - ε) := by
  have hd : 0 ≤ (v - u) / (2 - ε) := div_nonneg (by linarith) (by linarith)
  have hB : (2 - u) / (2 - ε) = (2 - v) / (2 - ε) + (v - u) / (2 - ε) := by ring
  have hA : (u - ε / 2) / (ε / 2) ≤ (v - ε / 2) / (ε / 2) := by gcongr
  refine max_le (add_nonneg (le_max_left _ _) hd) ?_
  have h := le_max_right (0 : ℝ) (min ((v - ε / 2) / (ε / 2)) ((2 - v) / (2 - ε)))
  rcases min_choice ((v - ε / 2) / (ε / 2)) ((2 - v) / (2 - ε)) with e | e <;>
    simp only [tent] <;> rw [e] at h ⊢ <;>
    linarith [min_le_left ((u - ε / 2) / (ε / 2)) ((2 - u) / (2 - ε)),
      min_le_right ((u - ε / 2) / (ε / 2)) ((2 - u) / (2 - ε))]

/-- Each stage is increasing. -/
theorem strictMono_stretch (hε : 0 < ε) (hε1 : ε < 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    StrictMono (stretch ε s) := by
  intro u v huv
  have h1 := tent_le_add hε hε1 huv.le
  have h2 := tent_le_add hε hε1 (u := -v) (v := -u) (by linarith)
  set d := (v - u) / (2 - ε) with hd
  have hd' : (-u - -v) / (2 - ε) = d := by rw [hd]; ring
  rw [hd'] at h2
  have hd0 : 0 ≤ d := div_nonneg (by linarith) (by linarith)
  have hc0 : 0 ≤ s * (1 - ε) := mul_nonneg hs.1 (by linarith)
  have hc1 : s * (1 - ε) ≤ 1 - ε := mul_le_of_le_one_left (by linarith) hs.2
  have hkey : (1 - ε) * (2 * d) < v - u := by
    rw [hd, show (1 - ε) * (2 * ((v - u) / (2 - ε))) = (2 - 2 * ε) * (v - u) / (2 - ε) by ring,
      div_lt_iff₀ (by linarith)]
    nlinarith
  simp only [stretch]
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hc0,
    mul_le_mul_of_nonneg_right hc1 (mul_nonneg two_pos.le hd0)]

/-- Each stage is onto. -/
theorem surjective_stretch (hε : 0 < ε) (hε1 : ε < 1) (s : ℝ) :
    Function.Surjective (stretch ε s) := by
  intro y
  have hR : (2 : ℝ) ≤ |y| + 2 := by linarith [abs_nonneg y]
  have h1 : stretch ε s (|y| + 2) = |y| + 2 :=
    stretch_eq_self_of_two_le hε hε1 (by rwa [abs_of_nonneg (by linarith)])
  have h2 : stretch ε s (-(|y| + 2)) = -(|y| + 2) :=
    stretch_eq_self_of_two_le hε hε1 (by rwa [abs_neg, abs_of_nonneg (by linarith)])
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show -(|y| + 2) ≤ |y| + 2 by linarith)
    (f := stretch ε s) ((continuous_stretch ε).comp (Continuous.prodMk_right s)).continuousOn
    (show y ∈ Icc (stretch ε s (-(|y| + 2))) (stretch ε s (|y| + 2)) by
      rw [h1, h2]
      constructor <;> linarith [le_abs_self y, neg_abs_le y])
  exact ⟨x, hx⟩

/-- The last stage carries the ends of `[-ε, ε]` to those of `[-1, 1]`. -/
theorem stretch_width (hε : 0 < ε) (hε1 : ε < 1) :
    stretch ε 1 ε = 1 ∧ stretch ε 1 (-ε) = -1 := by
  have h1 : (ε - ε / 2) / (ε / 2) = 1 := by field_simp; ring
  have h2 : (2 - ε) / (2 - ε) = 1 := div_self (by linarith)
  have e : tent ε ε = 1 := by simp [tent, h1, h2]
  constructor <;> simp [stretch, e, tent_eq_zero hε (show -ε ≤ ε / 2 by linarith)]
  ring

/-- The last stage carries `[-ε, ε]` onto `[-1, 1]`. -/
theorem abs_stretch_le_one_iff (hε : 0 < ε) (hε1 : ε < 1) :
    |stretch ε 1 t| ≤ 1 ↔ |t| ≤ ε := by
  obtain ⟨hp, hn⟩ := stretch_width hε hε1
  have hm := strictMono_stretch hε hε1 (s := 1) (by simp)
  rw [abs_le, abs_le, ← hm.le_iff_le (a := -ε), ← hm.le_iff_le (b := ε), hn, hp]

/-- The last stage carries `(-ε, ε)` onto `(-1, 1)`. -/
theorem abs_stretch_lt_one_iff (hε : 0 < ε) (hε1 : ε < 1) :
    |stretch ε 1 t| < 1 ↔ |t| < ε := by
  obtain ⟨hp, hn⟩ := stretch_width hε hε1
  have hm := strictMono_stretch hε hε1 (s := 1) (by simp)
  rw [abs_lt, abs_lt, ← hm.lt_iff_lt (a := -ε), ← hm.lt_iff_lt (b := ε), hn, hp]

namespace DiscSystem

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P : Set X} {m : ℕ} (D : DiscSystem P m)

/-- **The stretch of the slabs**: an isotopy keeping `P` that moves the point at height `t` of a
slab to the stretched height and fixes every point outside the slabs. -/
theorem exists_stretch [CompactSpace X] {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ h : I → X ≃ₜ X, KeepsSet P h ∧
      (∀ i z t, h 1 (D.slab i (z, t)) = D.slab i (z, stretch ε 1 t)) ∧
      ∀ x, (∀ i, x ∉ range (D.slab i)) → h 1 x = x := by
  classical
  let F : I → X → X := fun s x =>
    if hx : ∃ i, x ∈ range (D.slab i) then
      D.slab hx.choose (hx.choose_spec.choose.1, stretch ε s hx.choose_spec.choose.2)
    else x
  have hspec : ∀ s i p, F s (D.slab i p) = D.slab i (p.1, stretch ε s p.2) := by
    intro s i p
    have hx : ∃ j, D.slab i p ∈ range (D.slab j) := ⟨i, p, rfl⟩
    have e : hx.choose = i := by
      by_contra h
      exact disjoint_left.1 (D.disjoint_range h) hx.choose_spec ⟨p, rfl⟩
    have hkey : ∀ j q, j = i → D.slab j q = D.slab i p →
        D.slab j (q.1, stretch ε s q.2) = D.slab i (p.1, stretch ε s p.2) := by
      rintro j q rfl h
      rw [(D.isOpenEmbedding_slab j).injective h]
    rw [show F s (D.slab i p) = _ from dif_pos hx]
    exact hkey _ _ e hx.choose_spec.choose_spec
  have hout : ∀ s x, (∀ i, x ∉ range (D.slab i)) → F s x = x := fun s x hx =>
    dif_neg fun ⟨i, hi⟩ => hx i hi
  have hcont : Continuous fun p : I × X => F p.1 p.2 := by
    refine continuous_iff_continuousAt.2 fun ⟨s, x⟩ => ?_
    by_cases hx : ∃ i, x ∈ range (D.slab i)
    · obtain ⟨i, p, rfl⟩ := hx
      refine ((IsOpenEmbedding.id.prodMap (D.isOpenEmbedding_slab i)).continuousAt_iff
        (x := (s, p))).1 ?_
      have : Continuous fun q : I × (closedBall (0 : ℂ) 1 × ℝ) =>
          D.slab i (q.2.1, stretch ε q.1 q.2.2) :=
        (D.isOpenEmbedding_slab i).continuous.comp ((continuous_fst.comp continuous_snd).prodMk
          ((continuous_stretch ε).comp
            (((continuous_subtype_val.comp continuous_fst)).prodMk
              (continuous_snd.comp continuous_snd))))
      exact this.continuousAt.congr (Eventually.of_forall fun q => (hspec q.1 i q.2).symm)
    · simp only [not_exists] at hx
      have hK : IsClosed (⋃ i, D.slab i '' (univ ×ˢ Icc (-2 : ℝ) 2)) :=
        isClosed_iUnion_of_finite fun i => (((isCompact_univ).prod isCompact_Icc).image
          (D.isOpenEmbedding_slab i).continuous).isClosed
      refine continuousAt_snd.congr ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (hK.isOpen_compl.mem_nhds
        (show x ∉ ⋃ i, _ by
          simp only [mem_iUnion, not_exists]
          exact fun i h => hx i (image_subset_range _ _ h)))] with q hq
      by_cases hq' : ∃ i, q.2 ∈ range (D.slab i)
      · obtain ⟨i, ⟨z, t⟩, e⟩ := hq'
        have ht : 2 ≤ |t| := by
          by_contra! h
          exact hq (mem_iUnion.2 ⟨i, (z, t), ⟨mem_univ _, abs_le.1 h.le⟩, e⟩)
        rw [← e, hspec, stretch_eq_self_of_two_le hε hε1 ht]
      · exact (hout _ _ fun i hi => hq' ⟨i, hi⟩).symm
  have hbij : ∀ s : I, Function.Bijective (F s) := by
    intro s
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · have hr : ∀ x i, F s x ∈ range (D.slab i) → x ∈ range (D.slab i) := fun x i hi => by
        by_cases hx : ∃ j, x ∈ range (D.slab j)
        · obtain ⟨j, p, rfl⟩ := hx
          rw [hspec] at hi
          obtain rfl : j = i := by
            by_contra h'
            exact disjoint_left.1 (D.disjoint_range h') ⟨_, rfl⟩ hi
          exact ⟨p, rfl⟩
        · exact absurd (hout s x (fun j hj => hx ⟨j, hj⟩) ▸ hi) fun hi' => hx ⟨i, hi'⟩
      by_cases hx : ∃ i, x ∈ range (D.slab i)
      · obtain ⟨i, p, rfl⟩ := hx
        obtain ⟨q, rfl⟩ := hr y i (h ▸ by rw [hspec]; exact mem_range_self _)
        rw [hspec, hspec] at h
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((D.isOpenEmbedding_slab i).injective h)
        exact congrArg _ (Prod.ext h1 ((strictMono_stretch hε hε1 s.2).injective h2))
      · rw [hout s x fun i hi => hx ⟨i, hi⟩] at h
        by_cases hy : ∃ i, y ∈ range (D.slab i)
        · obtain ⟨i, q, rfl⟩ := hy
          exact absurd ⟨i, ⟨_, ((hspec s i q).symm.trans h.symm)⟩⟩ hx
        · rwa [hout s y fun i hi => hy ⟨i, hi⟩] at h
    · by_cases hy : ∃ i, y ∈ range (D.slab i)
      · obtain ⟨i, ⟨z, t⟩, rfl⟩ := hy
        obtain ⟨u, hu⟩ := surjective_stretch hε hε1 (s : ℝ) t
        exact ⟨D.slab i (z, u), by rw [hspec, hu]⟩
      · exact ⟨y, hout _ _ fun i hi => hy ⟨i, hi⟩⟩
  have hFs : ∀ s, Continuous (F s) := fun s => hcont.comp (Continuous.prodMk_right s)
  let h : I → X ≃ₜ X := fun s =>
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (F s) (hbij s)) (hFs s)
  refine ⟨h, ⟨hcont, Homeomorph.ext fun x => ?_, fun s => ?_⟩, fun i z t => hspec 1 i (z, t),
    hout 1⟩
  · show F 0 x = x
    by_cases hx : ∃ i, x ∈ range (D.slab i)
    · obtain ⟨i, p, rfl⟩ := hx
      rw [hspec, Icc.coe_zero, stretch_zero]
    · exact hout _ _ fun i hi => hx ⟨i, hi⟩
  · show F s '' P = P
    have key : ∀ x, F s x ∈ P ↔ x ∈ P := fun x => by
      by_cases hx : ∃ i, x ∈ range (D.slab i)
      · obtain ⟨i, p, rfl⟩ := hx
        rw [hspec, D.slab_mem_iff, D.slab_mem_iff]
      · rw [hout _ _ fun i hi => hx ⟨i, hi⟩]
    refine Subset.antisymm (image_subset_iff.2 fun x hx => (key x).2 hx) fun y hy => ?_
    obtain ⟨x, rfl⟩ := (hbij s).2 y
    exact mem_image_of_mem _ ((key x).1 hy)

variable {D}

/-- A homeomorphism that keeps each slab and both of its closed halves keeps words. -/
theorem word_map (e : X ≃ₜ X) (hr : ∀ i x, e x ∈ range (D.slab i) ↔ x ∈ range (D.slab i))
    (hm : ∀ x, e x ∈ D.middle ↔ x ∈ D.middle)
    (hh : ∀ i x, e x ∈ D.slab i '' {p | 0 ≤ p.2} ↔ x ∈ D.slab i '' {p | 0 ≤ p.2})
    {x y : X} (γ : Path x y) : D.word (γ.map e.continuous) = D.word γ := by
  have hU : ∀ a x, e x ∈ D.crossings.U a ↔ x ∈ D.crossings.U a := by
    rintro (_ | i) x
    · exact not_congr (hm x)
    · exact hr i x
  have hg : ∀ a x, D.crossings.g a (e x) = D.crossings.g a x := by
    rintro (_ | i) x
    · rfl
    · simp only [crossings, Option.elim_some]
      by_cases h : x ∈ D.slab i '' {p | 0 ≤ p.2}
      · rw [if_pos h, if_pos ((hh i x).2 h)]
      · rw [if_neg h, if_neg fun h' => h ((hh i x).1 h')]
  let Φ : D.crossings.Total → D.crossings.Total := fun q => ⟨e q.pt, q.val⟩
  have hΦ : Continuous Φ := by
    refine continuous_def.2 fun W hW => D.crossings.isOpen_total_iff.2 fun a g => ?_
    have := (D.crossings.isOpen_total_iff.1 hW a g).preimage e.continuous
    convert this using 1
    ext z
    simp [Φ, hU, hg]
  have hlift : (fun t => Φ (D.crossings.lift γ t)) = D.crossings.lift (γ.map e.continuous) := by
    refine (D.crossings.isCoveringMap_pt.eq_liftPath_iff _).2
      ⟨hΦ.comp (D.crossings.lift γ).continuous,
        funext fun t => congrArg e (D.crossings.pt_lift γ t), ?_⟩
    simp only [Φ, D.crossings.lift_zero]
  exact (congrArg LocalPrimitives.Total.val (congrFun hlift 1).symm :)

omit [T2Space X] in
/-- The stretch keeps slabs, middles and halves. -/
theorem mem_iff_of_stretch {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (e : X ≃ₜ X)
    (he : ∀ i z t, e (D.slab i (z, t)) = D.slab i (z, stretch ε 1 t))
    (hout : ∀ x, (∀ i, x ∉ range (D.slab i)) → e x = x) :
    (∀ i x, e x ∈ range (D.slab i) ↔ x ∈ range (D.slab i)) ∧
      (∀ x, e x ∈ D.middle ↔ x ∈ D.middle) ∧
      ∀ i x, e x ∈ D.slab i '' {p | 0 ≤ p.2} ↔ x ∈ D.slab i '' {p | 0 ≤ p.2} := by
  have hm := strictMono_stretch hε hε1 (s := 1) (by simp)
  have h0 : stretch ε 1 0 = 0 := stretch_eq_self hε (by simp; linarith)
  have key : ∀ i x, ∀ S : Set ℝ, (∀ t, stretch ε 1 t ∈ S ↔ t ∈ S) →
      (e x ∈ D.slab i '' {p | p.2 ∈ S} ↔ x ∈ D.slab i '' {p | p.2 ∈ S}) := by
    intro i x S hS
    by_cases hx : ∃ j, x ∈ range (D.slab j)
    · obtain ⟨j, ⟨z, t⟩, rfl⟩ := hx
      rw [he]
      by_cases hij : j = i
      · subst hij
        simp [(D.isOpenEmbedding_slab j).injective.mem_set_image, hS]
      · exact iff_of_false
          (fun h => disjoint_left.1 (D.disjoint_range hij) ⟨_, rfl⟩ (image_subset_range _ _ h))
          (fun h => disjoint_left.1 (D.disjoint_range hij) ⟨_, rfl⟩ (image_subset_range _ _ h))
    · rw [hout x fun j hj => hx ⟨j, hj⟩]
  have hle : ∀ t, 0 ≤ stretch ε 1 t ↔ 0 ≤ t := fun t => by
    conv_lhs => rw [← h0]
    exact hm.le_iff_le
  refine ⟨fun i x => ?_, fun x => ?_, fun i x => key i x (Ici 0) hle⟩
  · simpa using key i x univ fun t => Iff.rfl
  · simp only [middle, mem_iUnion]
    exact exists_congr fun i => key i x {0} fun t => by
      show stretch ε 1 t = 0 ↔ t = 0
      conv_lhs => rw [← h0]
      exact hm.injective.eq_iff

end DiscSystem

end SkeinStructure.Guts

end
