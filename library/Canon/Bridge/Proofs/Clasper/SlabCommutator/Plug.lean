/-
Tangles plugged into boxes, towards Habiro's Theorem 5.12 on pure braid commutators.
-/
import Canon.Bridge.Proofs.Clasper.SlabCommutator.Stack
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.SubBox
import Canon.Other.Proofs.Lemmas.Analysis.IncreasingSqueeze

/-!
# Plugging a tangle into a box

A tangle of `m` strands in a slab, squeezed sideways into a column, is plugged into a box that
another tangle crosses in `m` straight slots. Isotopic tangles give isotopic tangles, and congruent
ones give tangles congruent modulo moves of the same weight.

## Main definitions

* `Canon.SlabTangle.columnMap`: three-space squeezed onto a column of a box;
* `Canon.SlabTangle.Crosses.plug`: the tangle with another plugged into a box.

## Main results

* `Canon.SlabTangle.Crosses.plug_straight`
* `Canon.SlabTangle.Crosses.plug_isIsotopic`, `Canon.SlabTangle.Crosses.plug_joined_family`
* `Canon.SlabTangle.Crosses.plug_isCongruent`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Function Filter
open Canon.BraidWord (strand)

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {m n h : ℕ}

/-- Tangles with the same arcs as functions are equal. -/
theorem eq_of_toFun {γ γ' : SlabTangle n h} (he : ∀ i t, γ.toFun i t = γ'.toFun i t) :
    γ = γ' := by
  cases γ
  cases γ'
  congr
  exact funext fun i => funext (he i)

/-! ### The column -/

/-- For `a < b` in an interval `(l, r)` there is an increasing smooth map of the line into the
interval that fixes `[a, b]`. -/
theorem exists_interval_squeeze {l a b r : ℝ} (hla : l < a) (hab : a ≤ b) (hbr : b < r) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧ (∀ t, f t ∈ Ioo l r) ∧
      ∀ t ∈ Icc a b, f t = t := by
  obtain ⟨u, hu, hud, huf, hub⟩ := exists_bounded_squeeze hbr
  obtain ⟨v, hv, hvd, hvf, hvb⟩ := exists_bounded_squeeze (neg_lt_neg hla)
  have hvm : StrictMono v := strictMono_of_deriv_pos hvd
  have hd : ∀ t, HasDerivAt (fun t => -v (-u t)) (deriv v (-u t) * deriv u t) t := fun t => by
    simpa [Function.comp_def, Pi.neg_def] using
      ((hv.differentiable (by simp) (-u t)).hasDerivAt.comp t
        (hu.differentiable (by simp) t).hasDerivAt.neg).neg
  refine ⟨fun t => -v (-u t), (hv.comp hu.neg).neg, fun t => ?_, fun t => ⟨?_, ?_⟩, fun t ht => ?_⟩
  · rw [(hd t).deriv]
    exact mul_pos (hvd _) (hud t)
  · linarith [hvb (-u t)]
  · have h1 := hvm (neg_lt_neg (hub t))
    rw [hvf (-r) (by linarith)] at h1
    linarith
  · beta_reduce
    rw [huf t ht.2, hvf _ (neg_le_neg ht.1), neg_neg]

/-- The squeezes of the two horizontal coordinates into a box of `m` slots. -/
theorem exists_column_squeeze (m : ℕ) : ∃ g q : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ q ∧
    (∀ t, 0 < deriv g t) ∧ (∀ t, 0 < deriv q t) ∧ (∀ t, g t ∈ Ioo (0 : ℝ) (m + 1)) ∧
    (∀ t, q t ∈ Ioo (-1 : ℝ) 1) ∧ (∀ p : Fin m, g ((p : ℝ) + 1) = (p : ℝ) + 1) ∧ q 0 = 0 := by
  obtain ⟨g, hg, hgd, hgr, hgf⟩ := exists_interval_squeeze (l := 0) (a := 1 / 2)
    (b := (m : ℝ) + 1 / 2) (r := m + 1) (by norm_num) (by simp) (by linarith)
  obtain ⟨q, hq, hqd, hqr, hqf⟩ := exists_interval_squeeze (l := -1) (a := -(1 / 2))
    (b := 1 / 2) (r := 1) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨g, q, hg, hq, hgd, hqd, hgr, hqr, fun p => hgf _ ⟨?_, ?_⟩, hqf 0 (by norm_num)⟩
  · linarith [(Nat.cast_nonneg (α := ℝ) (p : ℕ))]
  · have hp : ((p : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast p.isLt
    linarith

/-- The squeeze of the first coordinate into a box of `m` slots, fixing the slots. -/
def columnX (m : ℕ) : ℝ → ℝ := (exists_column_squeeze m).choose

/-- The squeeze of the second coordinate into the box, fixing the slots. -/
def columnY (m : ℕ) : ℝ → ℝ := (exists_column_squeeze m).choose_spec.choose

theorem column_spec (m : ℕ) : ContDiff ℝ ∞ (columnX m) ∧ ContDiff ℝ ∞ (columnY m) ∧
    (∀ t, 0 < deriv (columnX m) t) ∧ (∀ t, 0 < deriv (columnY m) t) ∧
    (∀ t, columnX m t ∈ Ioo (0 : ℝ) (m + 1)) ∧ (∀ t, columnY m t ∈ Ioo (-1 : ℝ) 1) ∧
    (∀ p : Fin m, columnX m ((p : ℝ) + 1) = (p : ℝ) + 1) ∧ columnY m 0 = 0 :=
  (exists_column_squeeze m).choose_spec.choose_spec

/-- Space squeezed sideways onto a column of a box of `m` slots, the slab onto the heights of
the box. -/
def columnMap (m : ℕ) (x : V) : V := !₂[columnX m (x 0), columnY m (x 1), 3 * x 2 - 1]

theorem columnMap_two (x : V) : columnMap m x 2 = 3 * x 2 - 1 := by simp [columnMap]

theorem contDiff_columnMap : ContDiff ℝ ∞ (columnMap m) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : V => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [columnMap]
  exacts [(column_spec m).1.comp (hc 0), (column_spec m).2.1.comp (hc 1),
    (contDiff_const.mul (hc 2)).sub contDiff_const]

theorem columnMap_injective : Injective (columnMap m) := fun x y e => by
  have h0 := congrArg (fun v : V => v 0) e
  have h1 := congrArg (fun v : V => v 1) e
  have h2 := congrArg (fun v : V => v 2) e
  simp [columnMap] at h0 h1 h2
  ext i
  fin_cases i
  exacts [(strictMono_of_deriv_pos (column_spec m).2.2.1).injective h0,
    (strictMono_of_deriv_pos (column_spec m).2.2.2.1).injective h1, h2]

theorem fderiv_columnMap_apply (x v : V) (i : Fin 3) :
    fderiv ℝ (columnMap m) x v i =
      ![deriv (columnX m) (x 0), deriv (columnY m) (x 1), 3] i * v i := by
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
    (contDiff_columnMap.differentiable (by simp) x).hasFDerivAt (f := columnMap m)
  have hp : ∀ k : Fin 3, HasFDerivAt (fun v : V => v k) (EuclideanSpace.proj (𝕜 := ℝ) k) x :=
    fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  have h2 : HasFDerivAt (fun y => columnMap m y i)
      (![deriv (columnX m) (x 0), deriv (columnY m) (x 1), 3] i •
        EuclideanSpace.proj (𝕜 := ℝ) i) x := by
    fin_cases i
    · simpa [columnMap, Function.comp_def] using
        ((column_spec m).1.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x (hp 0)
    · simpa [columnMap, Function.comp_def] using
        ((column_spec m).2.1.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x (hp 1)
    · simpa [columnMap] using ((hp 2).const_mul 3).sub_const 1
  simpa using congrArg (fun L : V →L[ℝ] ℝ => L v) (h1.unique h2)

theorem fderiv_columnMap_injective (x : V) : Injective (fderiv ℝ (columnMap m) x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => PiLp.ext fun i => ?_
  have e := fderiv_columnMap_apply (m := m) x v i
  rw [hv] at e
  have hne : ![deriv (columnX m) (x 0), deriv (columnY m) (x 1), 3] i ≠ 0 := by
    fin_cases i <;> simp [((column_spec m).2.2.1 _).ne', ((column_spec m).2.2.2.1 _).ne']
  simpa [hne] using e.symm

theorem isOrientationPreserving_columnMap :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) (columnMap m) :=
  fun x => by
    show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
    rw [preservesOrientation_self_iff_det_pos, Skein.Closure.differential_eq_fderiv,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, fderiv_columnMap_apply]
    exact mul_pos ((column_spec m).2.2.1 _) ((column_spec m).2.2.2.1 _)

/-- The slab goes into the box. -/
theorem columnMap_mem_slotBox {x : V} (hx : x 2 ∈ Icc (0 : ℝ) 1) :
    columnMap m x ∈ slotBox m := by
  obtain ⟨hx0, hx1⟩ := (column_spec m).2.2.2.2.1 (x 0)
  obtain ⟨hy0, hy1⟩ := (column_spec m).2.2.2.2.2.1 (x 1)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [columnMap] <;> linarith [hx.1, hx.2]

/-- A vertical line goes to the slot over it. -/
theorem columnMap_vertical (p : Fin m) (t : ℝ) :
    columnMap m !₂[(p : ℝ) + 1, 0, t] = slotLine p (3 * t - 1) := by
  rw [slotLine_eq]
  ext i
  fin_cases i <;>
    simp [columnMap, (column_spec m).2.2.2.2.2.2.1, (column_spec m).2.2.2.2.2.2.2]

/-! ### The arcs of a plugged tangle -/

/-- At all parameters in the unit interval an arc is in the closed slab. -/
theorem toFun_two_mem_Icc (γ : SlabTangle n h) (i : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    γ.toFun i t 2 ∈ Icc (0 : ℝ) 1 := by
  by_cases h0 : t ∈ Ioo (0 : ℝ) 1
  · exact Ioo_subset_Icc_self (γ.mem_slab i t h0)
  · simpa [γ.toFun_of_notMem_Ioo i h0] using ht

/-- The heights of a box and the parameters of a slab. -/
theorem div_three_mem_Icc {z : ℝ} : (z + 1) / 3 ∈ Icc (0 : ℝ) 1 ↔ z ∈ Icc (-1 : ℝ) 2 := by
  constructor <;> intro hz <;> constructor <;> linarith [hz.1, hz.2]

/-- The arcs of `X` in the column of a box, parametrised by the heights of the box. -/
def plugArcs (X : SlabTangle m 0) (p : Fin m) (z : ℝ) : V :=
  columnMap m (X.toFun p ((z + 1) / 3))

theorem isSlotArcs_plugArcs (X : SlabTangle m 0) :
    IsSlotArcs (∅ : Finset (Fin m)) (plugArcs X) where
  contDiff p := contDiff_columnMap.comp
    ((X.smooth p).comp ((contDiff_id.add contDiff_const).div_const 3))
  deriv_ne_zero p z h0 := by
    have hX := ((X.smooth p).differentiable (by simp) ((z + 1) / 3)).hasDerivAt
    have hd : HasDerivAt (plugArcs X p) (fderiv ℝ (columnMap m) (X.toFun p ((z + 1) / 3))
        ((1 / 3 : ℝ) • deriv (X.toFun p) ((z + 1) / 3))) z :=
      (contDiff_columnMap.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z
        (hX.scomp z (((hasDerivAt_id' z).add_const 1).div_const 3))
    rw [hd.deriv, map_eq_zero_iff _ (fderiv_columnMap_injective _), smul_eq_zero] at h0
    exact X.deriv_ne_zero' p _ (h0.resolve_left (by norm_num))
  straight p z hz := by
    rw [plugArcs, X.toFun_of_notMem_Ioo p, columnMap_vertical]
    · ring_nf
    · exact fun h => hz ⟨by linarith [h.1], by linarith [h.2]⟩
  mem p z hz := columnMap_mem_slotBox (X.toFun_two_mem_Icc p (div_three_mem_Icc.2 hz))
  injective p q z _ z' _ e := by
    obtain ⟨hpq, hzz⟩ := X.eq_of_toFun_eq (columnMap_injective e)
    exact ⟨hpq, by linarith⟩
  avoids p _ q hq := by simp at hq

theorem plugArcs_straight : plugArcs (straight m 0) = slotLine (N := m) := by
  funext p z
  rw [plugArcs, straight_toFun, columnMap_vertical]
  ring_nf

/-- The arcs of `X` in a box are its image under the column map. -/
theorem iUnion_plugArcs (X : SlabTangle m 0) :
    ⋃ p, plugArcs X p '' Icc (-1 : ℝ) 2 = columnMap m '' X.image := by
  rw [SlabTangle.image, image_iUnion]
  refine iUnion_congr fun p => ?_
  rw [image_image]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, div_three_mem_Icc.2 hz, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨3 * t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    simp [plugArcs]

/-- Before the top of the box the arcs are below it, after the bottom above it. -/
theorem plugArcs_two_bounds (X : SlabTangle m 0) (p : Fin m) (z : ℝ) :
    (z < 2 → plugArcs X p z 2 < 2) ∧ (-1 < z → -1 < plugArcs X p z 2) := by
  rw [plugArcs, columnMap_two]
  by_cases hz : (z + 1) / 3 ∈ Ioo (0 : ℝ) 1
  · have h := X.mem_slab p _ hz
    exact ⟨fun _ => by linarith [h.2], fun _ => by linarith [h.1]⟩
  · rw [X.toFun_of_notMem_Ioo p hz]
    simp only [mem_Ioo, not_and_or, not_lt] at hz
    refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp <;> linarith

/-- The arcs of a stack in the lower half of the box. -/
theorem plugArcs_stackOn_of_le (X Y : SlabTangle m 0) (p : Fin m) {z : ℝ} (hz : z ≤ 1 / 2) :
    plugArcs (X.stackOn Y) p z = lowerHalf (plugArcs Y p (2 * z + 1)) := by
  simp only [plugArcs, stackOn, stackAt_toFun, stackAtArc]
  rcases hz.lt_or_eq with hz | rfl
  · rw [if_pos (by linarith)]
    ext i
    fin_cases i <;> simp [squeezeArc, columnMap, lowerHalf_apply] <;> ring_nf
  · rw [if_neg (by norm_num), squeezeArc_of_notMem X (by norm_num) p (by norm_num),
      Y.toFun_of_notMem_Ioo p (by norm_num), columnMap_vertical, columnMap_vertical]
    ext i
    fin_cases i <;> simp [lowerHalf_apply, slotLine_eq]
    norm_num

/-- The arcs of a stack in the upper half of the box. -/
theorem plugArcs_stackOn_of_ge (X Y : SlabTangle m 0) (p : Fin m) {z : ℝ} (hz : 1 / 2 ≤ z) :
    plugArcs (X.stackOn Y) p z = upperHalf (plugArcs X p (2 * z - 2)) := by
  simp only [plugArcs, stackOn, stackAt_toFun, stackAtArc]
  rw [if_neg (by linarith)]
  ext i
  fin_cases i <;> simp [squeezeArc, columnMap, upperHalf_apply] <;> ring_nf

/-! ### Plugging -/

namespace Crosses

variable {e : V → V} {Γ : SlabTangle n h} {X X' Y : SlabTangle m 0}

/-- The tangle `Γ` with `X` plugged into the box that it crosses in straight slots. -/
def plug (hc : Crosses e (∅ : Finset (Fin m)) Γ) (X : SlabTangle m 0) : SlabTangle n h :=
  hc.insertArcs (isSlotArcs_plugArcs X)

variable (hc : Crosses e (∅ : Finset (Fin m)) Γ)

include hc

theorem plug_toFun (i : Fin n) (t : ℝ) :
    (hc.plug X).toFun i t = replaceSlots e (plugArcs X) (Γ.toFun i t) := rfl

/-- A plugged tangle is inserted. -/
theorem isInserted_plug :
    IsInserted e ∅ (fun p => plugArcs X p '' Icc (-1 : ℝ) 2) Γ (hc.plug X) :=
  hc.isInserted_insertArcs _

/-- The straight tangle plugged in changes nothing. -/
theorem plug_straight : hc.plug (SlabTangle.straight m 0) = Γ := eq_of_toFun fun i t => by
  rw [plug_toFun, plugArcs_straight]
  exact hc.insertArcs_slotLine i t

/-- Tangles joined by a family are plugged to joined tangles. -/
theorem plug_joined (hj : Joined X X') : Joined (hc.plug X) (hc.plug X') := by
  obtain ⟨Ψ, hs, -, he⟩ := hj
  have h0 : Ψ 0 = X := eq_of_toFun (toFun_eq_of_eqOn fun i t ht => (he i t ht).1)
  have h1 : Ψ 1 = X' := eq_of_toFun (toFun_eq_of_eqOn fun i t ht => (he i t ht).2)
  have key : Joined (hc.plug (Ψ 0)) (hc.plug (Ψ 1)) :=
    hc.joined_insertArcs (A := fun u => plugArcs (Ψ u))
    (fun p => contDiff_columnMap.comp ((hs p).comp (f := fun q : ℝ × ℝ => (q.1, (q.2 + 1) / 3))
      (contDiff_fst.prodMk ((contDiff_snd.add contDiff_const).div_const 3))))
    (fun u => isSlotArcs_plugArcs (Ψ u))
  rwa [h0, h1] at key

/-- Isotopic tangles are plugged to isotopic tangles. -/
theorem plug_isIsotopic (hi : X.IsIsotopic X') : (hc.plug X).IsIsotopic (hc.plug X') :=
  .rel _ _ (hc.plug_joined hi.joined)

omit hc in
/-- Along a smooth family of tangles and boxes, uniformly away from the ends, one tangle plugged
in gives joined tangles. -/
theorem plug_joined_family {e : ℝ → V → V} {Ψ : ℝ → SlabTangle n h}
    (he : ContDiff ℝ ∞ fun q : ℝ × V => e q.1 q.2)
    (hΨ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => (Ψ q.1).toFun i q.2)
    (hc : ∀ s, Crosses (e s) (∅ : Finset (Fin m)) (Ψ s)) {δ : ℝ} (hδ : 0 < δ)
    (hends : ∀ s i t, t < δ ∨ 1 - δ < t →
      (Ψ s).toFun i t = !₂[(i : ℝ) + 1, 0, t] ∧ (Ψ s).toFun i t ∉ e s '' slotBox m) :
    Joined ((hc 0).plug X) ((hc 1).plug X) :=
  ⟨fun s => (hc s).plug X,
    contDiff_replace he hΨ hc (A := fun _ => plugArcs X)
      (fun p => ((isSlotArcs_plugArcs X).contDiff p).comp contDiff_snd)
      (fun _ => isSlotArcs_plugArcs X),
    ⟨δ, hδ, fun s i t ht =>
      (replaceSlots_of_notMem _ (hends s i t ht).2).trans (hends s i t ht).1⟩,
    fun _ _ _ => ⟨rfl, rfl⟩⟩

/-- A slot of the box lies on one component. -/
theorem mem_of_slot_mem {i : Fin n} {p : Fin m} {z z' : ℝ} (hz : z ∈ Icc (-1 : ℝ) 2)
    (hz' : z' ∈ Icc (-1 : ℝ) 2) (hi : e (slotLine p z) ∈ Γ.toFun i '' Icc 0 1) :
    e (slotLine p z') ∈ Γ.toFun i '' Icc 0 1 := by
  have key := hc.isInserted_self.arc_eq (map_one _) (isInsertion_slot (∅ : Finset (Fin m))) i
  rw [key] at hi ⊢
  rcases hi with ⟨-, hb⟩ | ⟨v, hv, hve⟩
  · exact absurd (mem_image_of_mem e (slotLine_mem_slotBox p hz)) hb
  · obtain ⟨q, hq, zq, -, rfl⟩ := mem_iUnion₂.1 hv
    obtain ⟨rfl, -⟩ := BraidWord.strand_injective _ (hc.injective hve)
    exact .inr ⟨_, mem_iUnion₂.2 ⟨q, hq, z', hz', rfl⟩, rfl⟩

/-- In the box a plugged tangle is the squeezed tangle. -/
theorem image_plug_inter {S : Set V} (hS : S ⊆ {x | x 2 ∈ Icc (0 : ℝ) 1}) :
    (hc.plug X).image ∩ (e ∘ columnMap m) '' S = (e ∘ columnMap m) '' (X.image ∩ S) := by
  have hsub : (e ∘ columnMap m) '' S ⊆ e '' slotBox m := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_image_of_mem e (columnMap_mem_slotBox (hS hx))
  have h1 : (hc.plug X).image ∩ e '' slotBox m = (e ∘ columnMap m) '' X.image := by
    rw [(hc.isInserted_plug (X := X)).2.2.2.2.1, image_comp, ← iUnion_plugArcs]
    simp
  rw [← inter_eq_right.2 hsub, ← inter_assoc, h1,
    image_inter (hc.injective.comp columnMap_injective)]

/-- Outside the image of a set on which two tangles differ the plugged tangles agree. -/
theorem arc_plug_diff_subset {S : Set V}
    (hXX' : ∀ p, X.toFun p '' Icc 0 1 \ S ⊆ X'.toFun p '' Icc 0 1) (i : Fin n) :
    (hc.plug X).toFun i '' Icc 0 1 \ (e ∘ columnMap m) '' S ⊆
      (hc.plug X').toFun i '' Icc 0 1 := by
  rintro _ ⟨⟨t, ht, rfl⟩, hout⟩
  rcases hc.replace_cases (plugArcs X) (i := i) ht with ⟨p, -, z, hz, hΓ, hy⟩ | ⟨hb, hy⟩
  · rw [plug_toFun, hy] at hout ⊢
    have hz3 : (z + 1) / 3 ∈ Icc (0 : ℝ) 1 := div_three_mem_Icc.2 hz
    obtain ⟨s, hs, hse⟩ := hXX' p
      ⟨mem_image_of_mem _ hz3, fun hm => hout ⟨_, hm, rfl⟩⟩
    have hs' : 3 * s - 1 ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨t', ht', hte⟩ := hc.mem_of_slot_mem hz hs' ⟨t, ht, hΓ⟩
    refine ⟨t', ht', ?_⟩
    rw [plug_toFun, hte, hc.replaceSlots_slot _ p hs']
    simp [plugArcs, hse]
  · rw [plug_toFun, hy]
    exact ⟨t, ht, by rw [plug_toFun, replaceSlots_of_notMem _ hb]⟩

/-- A box move of the plugged tangle is a box move of the whole. -/
theorem plug_isBoxMove {w : ℕ} (hm : IsBoxMove w X X') :
    IsBoxMove w (hc.plug X) (hc.plug X') := by
  obtain ⟨N, t, obst, Z, f, ht, ho, hw, hZ, hf, hslab, hfix, himg, himg', hag⟩ := hm
  have hS : f '' slotBox (N + 2) ⊆ {x | x 2 ∈ Icc (0 : ℝ) 1} := by
    rintro _ ⟨x, hx, rfl⟩
    exact Ioo_subset_Icc_self (hslab x hx)
  have hbox : ∀ x ∈ slotBox (N + 2), columnMap m (f x) ∈ slotBox m := fun x hx =>
    columnMap_mem_slotBox (hS (mem_image_of_mem f hx))
  have hcol : ∀ (U : Set V), (e ∘ columnMap m ∘ f) '' U = (e ∘ columnMap m) '' (f '' U) :=
    fun U => by rw [← image_comp]; rfl
  refine ⟨N, t, obst, Z, e ∘ columnMap m ∘ f, ht, ho, hw, hZ, ?_,
    fun x hx => hc.height _ (hbox x hx), ?_, ?_, ?_, fun i => ?_⟩
  · exact Skein.isPositiveEmbedding_of_isOrientationPreserving
      (hc.isPositiveEmbedding.2.1.comp (contDiff_columnMap.contMDiff.comp hf.2.1))
      (hc.injective.comp (columnMap_injective.comp hf.1.injective))
      (hc.isPositiveEmbedding.isOrientationPreserving.comp
        (isOrientationPreserving_columnMap.comp hf.isOrientationPreserving
          (contDiff_columnMap.contMDiff.mdifferentiable (by simp))
          (hf.2.1.mdifferentiable (by simp)))
        (hc.isPositiveEmbedding.2.1.mdifferentiable (by simp))
        ((contDiff_columnMap.contMDiff.comp hf.2.1).mdifferentiable (by simp)))
  · have h0 : fixedLines m 0 = ∅ := by simp [fixedLines]
    rw [h0, empty_inter, eq_comm, image_eq_empty] at hfix
    rw [hfix, image_empty, ← subset_empty_iff]
    refine (inter_subset_inter_right _ ?_).trans (subset_of_eq (by simpa using hc.fixed))
    rintro _ ⟨x, hx, rfl⟩
    exact mem_image_of_mem e (hbox x hx)
  · rw [hcol, hc.image_plug_inter hS, himg, hcol]
  · rw [hcol, hc.image_plug_inter hS, himg', hcol]
  · rw [hcol]
    refine Subset.antisymm (fun y hy => ⟨hc.arc_plug_diff_subset (fun p => ?_) i hy, hy.2⟩)
      (fun y hy => ⟨hc.arc_plug_diff_subset (fun p => ?_) i hy, hy.2⟩)
    · exact (hag p).subset.trans sdiff_subset
    · exact (hag p).symm.subset.trans sdiff_subset

/-- Congruent tangles are plugged to congruent tangles. -/
theorem plug_isCongruent {w : ℕ} (hX : IsCongruent w X X') :
    IsCongruent w (hc.plug X) (hc.plug X') := by
  induction hX with
  | rel a b hab => exact .rel _ _ (hab.imp hc.plug_isBoxMove hc.plug_joined)
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b d _ _ ih ih' => exact .trans _ _ _ ih ih'

/-! ### Plugging a stack -/

end Crosses

end Canon.SlabTangle

end
