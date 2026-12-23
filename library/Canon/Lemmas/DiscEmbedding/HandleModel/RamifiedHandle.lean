/-
The handle of a stage of any genus.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.RadialLevels
import Canon.Lemmas.DiscEmbedding.HandleModel.StageHandle
import Canon.Lemmas.DecompositionSpace.BingWhitehead.Patterns

/-!
# The handle of a stage

A stage of genus `n` over a circle is a disc less `n` parallel subdiscs with a punctured torus in
each. Its model fills the handle `D × D`: over each subdisc the model of a punctured torus with
two child handles, and over the rest the product. Near the back each piece is a product with the
radial levels, so the children give nested tori at all levels `1 / 2 ≤ ‖b‖ ≤ 1`.
-/

open Set Metric Topology

namespace DiscEmbedding

namespace StageHandle

open SaddleBlock BingWhitehead

noncomputable section

variable {n : ℕ}

/-- The `j`-th of `n` parallel subdiscs. -/
def parallelDisc (n : ℕ) (j : Fin n) (a : ℂ) : ℂ :=
  (((2 * (j : ℝ) + 1) / n - 1 : ℝ) : ℂ) + a / ((2 * n : ℝ) : ℂ)

theorem continuous_parallelDisc (j : Fin n) : Continuous (parallelDisc n j) := by
  unfold parallelDisc
  fun_prop

theorem parallelDisc_injective (j : Fin n) : Function.Injective (parallelDisc n j) :=
  fun _ _ h => (div_left_inj' (Complex.ofReal_ne_zero.2
    (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 j.pos.ne')))).1 (add_left_cancel h)

theorem norm_parallelDisc_lt (j : Fin n) {a : ℂ} (ha : ‖a‖ ≤ 1) : ‖parallelDisc n j a‖ < 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast j.pos
  have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.2
  refine (norm_add_le _ _).trans_lt ?_
  rw [Complex.norm_real, norm_div, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * n)]
  have h1 : ‖a‖ / (2 * (n : ℝ)) ≤ 1 / (2 * n) := by gcongr
  have h2 : |(2 * (j : ℝ) + 1) / n - 1| ≤ 1 - 1 / n := by
    rw [abs_le, div_sub_one hn.ne', le_div_iff₀ hn, div_le_iff₀ hn]
    constructor <;> field_simp <;> linarith [(j : ℕ).cast_nonneg (α := ℝ)]
  have h3 : 1 / (2 * (n : ℝ)) < 1 / n := one_div_lt_one_div_of_lt hn (by linarith)
  linarith

theorem parallelDisc_ne {i j : Fin n} (hij : i ≠ j) {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    parallelDisc n i a ≠ parallelDisc n j b := by
  intro h
  let pa : SolidTorus ℂ := (⟨a, mem_closedBall_zero_iff.2 ha⟩, 0)
  let pb : SolidTorus ℂ := (⟨b, mem_closedBall_zero_iff.2 hb⟩, 0)
  exact disjoint_left.1 (disjoint_parallel hij) ⟨pa, rfl⟩
    ⟨pb, Prod.ext (Subtype.ext h.symm) rfl⟩

/-- The `j`-th parallel copy of the handle. -/
def parallelHandle (n : ℕ) (j : Fin n) (w : ℂ × ℂ) : ℂ × ℂ := (parallelDisc n j w.1, w.2)

theorem parallelHandle_injective (j : Fin n) : Function.Injective (parallelHandle n j) :=
  fun _ _ h => Prod.ext (parallelDisc_injective j (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2

theorem continuous_parallelHandle (j : Fin n) : Continuous (parallelHandle n j) :=
  ((continuous_parallelDisc j).comp continuous_fst).prodMk continuous_snd

theorem disjoint_parallelHandle {i j : Fin n} (hij : i ≠ j) :
    Disjoint (parallelHandle n i '' closedBall 0 1) (parallelHandle n j '' closedBall 0 1) := by
  rw [disjoint_left]
  rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, h⟩
  rw [mem_closedBall_zero_iff] at hv hw
  exact parallelDisc_ne hij ((norm_fst_le v).trans hv) ((norm_fst_le w).trans hw)
    (Prod.ext_iff.1 h).1.symm

/-- The child handles. -/
def child (n : ℕ) (i : Fin n × Bool) (z : ℂ × ℂ) : ℂ × ℂ :=
  parallelHandle n i.1 (levels (childCore i.2) z)

/-- The punctured tori of the stage, thickened. -/
def stage (n : ℕ) (j : Fin n) (z : (ℝ × ℝ × ℝ) × ℂ) : ℂ × ℂ :=
  parallelHandle n j (levels stageCore z)

/-- The points of a punctured torus times the disc used in the stage. -/
def stageDomain : Set ((ℝ × ℝ × ℝ) × ℂ) := levelsDomain stageCore surface

/-- The stage outside the subdiscs. -/
def planar (n : ℕ) : Set (ℂ × ℂ) :=
  closedBall 0 1 ∩ {w | ∀ j, w.1 ∉ parallelDisc n j '' ball 0 1}

theorem mapsTo_childCore (ε : Bool) :
    MapsTo (childCore ε) (closedBall 0 1 ×ˢ closedBall 0 1) (closedBall 0 1) :=
  fun _ hz => childCore_mem ε (mem_closedBall_zero_iff.1 hz.1) (mem_closedBall_zero_iff.1 hz.2)

theorem mapsTo_stageCore :
    MapsTo stageCore (surface ×ˢ closedBall 0 1) (closedBall 0 1) :=
  fun _ hz => stageCore_mem hz.1 (mem_closedBall_zero_iff.1 hz.2)

theorem mem_childDomain (ε : Bool) {z : ℂ × ℂ} (hc : ‖z.1‖ ≤ 1) (hb : ‖z.2‖ ≤ 1) :
    z ∈ levelsDomain (childCore ε) (closedBall 0 1) := by
  refine ⟨mem_closedBall_zero_iff.2 hc, hb, fun h => ?_⟩
  refine (norm_childCore_snd_eq_one_iff ε (z := (z.1, levelBase z.2)) hc (norm_levelBase_le _)).2 ?_
  show ‖levelBase z.2‖ = 1
  rw [levelBase, show levelRadius z.2 = ‖z.2‖ from max_eq_right h.le, norm_smul, norm_inv,
    norm_norm, inv_mul_cancel₀ (by linarith)]

theorem continuous_child (i : Fin n × Bool) : Continuous (child n i) :=
  (continuous_parallelHandle i.1).comp (continuous_levels (continuous_childCore i.2))

theorem continuous_stage (j : Fin n) : Continuous (stage n j) :=
  (continuous_parallelHandle j).comp (continuous_levels continuous_stageCore)

theorem injOn_child (i : Fin n × Bool) : InjOn (child n i) (closedBall 0 1 ×ˢ closedBall 0 1) :=
  fun _ hz _ hw h => injOn_levels (mapsTo_childCore i.2) (injOn_childCore i.2)
    (mem_childDomain i.2 (mem_closedBall_zero_iff.1 hz.1) (mem_closedBall_zero_iff.1 hz.2))
    (mem_childDomain i.2 (mem_closedBall_zero_iff.1 hw.1) (mem_closedBall_zero_iff.1 hw.2))
    (parallelHandle_injective i.1 h)

theorem injOn_stage (j : Fin n) : InjOn (stage n j) stageDomain :=
  fun _ hz _ hw h => injOn_levels mapsTo_stageCore injOn_stageCore hz hw
    (parallelHandle_injective j h)

theorem levels_childCore_mem (ε : Bool) {z : ℂ × ℂ} (hz : z ∈ closedBall 0 1 ×ˢ closedBall 0 1) :
    levels (childCore ε) z ∈ closedBall (0 : ℂ × ℂ) 1 :=
  levels_mem (mapsTo_childCore ε)
    (mem_childDomain ε (mem_closedBall_zero_iff.1 hz.1) (mem_closedBall_zero_iff.1 hz.2))

/-- The children lie over the open disc. -/
theorem norm_child_fst_lt (i : Fin n × Bool) {z : ℂ × ℂ} (hc : ‖z.1‖ ≤ 1) (hb : ‖z.2‖ ≤ 1) :
    ‖(child n i z).1‖ < 1 :=
  norm_parallelDisc_lt i.1 ((norm_fst_le (levels (childCore i.2) z)).trans
    (mem_closedBall_zero_iff.1 (levels_childCore_mem i.2
      ⟨mem_closedBall_zero_iff.2 hc, mem_closedBall_zero_iff.2 hb⟩)))

theorem child_mem (i : Fin n × Bool) {z : ℂ × ℂ} (hc : ‖z.1‖ ≤ 1) (hb : ‖z.2‖ ≤ 1) :
    child n i z ∈ closedBall (0 : ℂ × ℂ) 1 := by
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le (norm_child_fst_lt i hc hb).le ((norm_snd_le (levels (childCore i.2) z)).trans
    (mem_closedBall_zero_iff.1 (levels_childCore_mem i.2
      ⟨mem_closedBall_zero_iff.2 hc, mem_closedBall_zero_iff.2 hb⟩)))

theorem disjoint_child {i i' : Fin n × Bool} (h : i ≠ i') :
    Disjoint (child n i '' (closedBall 0 1 ×ˢ closedBall 0 1))
      (child n i' '' (closedBall 0 1 ×ˢ closedBall 0 1)) := by
  obtain ⟨j, ε⟩ := i
  obtain ⟨j', ε'⟩ := i'
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
  rcases eq_or_ne j' j with rfl | hj
  · obtain ⟨-, hcore⟩ := eq_of_levels_eq (mapsTo_childCore ε') (mapsTo_childCore ε)
      (mem_childDomain ε' (mem_closedBall_zero_iff.1 hz'.1) (mem_closedBall_zero_iff.1 hz'.2))
      (mem_childDomain ε (mem_closedBall_zero_iff.1 hz.1) (mem_closedBall_zero_iff.1 hz.2))
      (parallelHandle_injective j' he)
    have h1 : (z'.1, levelBase z'.2) ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
      ⟨hz'.1, mem_closedBall_zero_iff.2 (norm_levelBase_le _)⟩
    have h2 : (z.1, levelBase z.2) ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
      ⟨hz.1, mem_closedBall_zero_iff.2 (norm_levelBase_le _)⟩
    cases ε <;> cases ε'
    · exact h rfl
    · exact disjoint_left.1 disjoint_childCore ⟨_, h2, rfl⟩ ⟨_, h1, hcore⟩
    · exact disjoint_left.1 disjoint_childCore ⟨_, h1, rfl⟩ ⟨_, h2, hcore.symm⟩
    · exact h rfl
  · exact disjoint_left.1 (disjoint_parallelHandle hj) ⟨_, levels_childCore_mem ε' hz', rfl⟩
      ⟨_, levels_childCore_mem ε hz, he.symm⟩

/-- Near the back a child is its back times the levels. -/
theorem child_smul (i : Fin n × Bool) (c : ℂ) {e : ℂ} (he : ‖e‖ = 1) {r : ℝ} (hr : 1 / 2 ≤ r) :
    child n i (c, r • e) =
      (parallelDisc n i.1 (childCore i.2 (c, e)).1, r • (childCore i.2 (c, e)).2) := by
  rw [child, levels_smul _ c he hr]
  rfl

/-- The fibre coordinate of a child at a level is at the same level. -/
theorem levelRadius_child (i : Fin n × Bool) {z : ℂ × ℂ} (hc : ‖z.1‖ ≤ 1) (hb : ‖z.2‖ ≤ 1) :
    levelRadius (child n i z).2 = levelRadius z.2 :=
  levelRadius_levels (mapsTo_childCore i.2) (mem_childDomain i.2 hc hb)

/-- The attaching region of the stage is that of the handle. -/
theorem stage_edge (j : Fin n) {p : ℝ × ℝ × ℝ} (hp : p ∈ edge) {b : ℂ} (hb : ‖b‖ ≤ 1) :
    (p, b) ∈ stageDomain ∧ stage n j (p, b) = (parallelDisc n j (edgeMap p), b) := by
  refine ⟨⟨edge_subset_surface hp, hb, fun h => ?_⟩, ?_⟩
  · rw [stageCore_edge hp (norm_levelBase_le _)]
    show ‖levelBase b‖ = 1
    rw [levelBase, show levelRadius b = ‖b‖ from max_eq_right h.le, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (by linarith : ‖b‖ ≠ 0)]
  · simp only [stage, levels, parallelHandle, stageCore_edge hp (norm_levelBase_le _),
      smul_levelBase]

/-- The pieces fill the handle. -/
theorem handle_subset_pieces (n : ℕ) : closedBall (0 : ℂ × ℂ) 1 ⊆
    planar n ∪ (⋃ j, stage n j '' stageDomain) ∪
      ⋃ i, child n i '' (closedBall 0 1 ×ˢ closedBall 0 1) := by
  intro w hw
  have hw1 := hw
  rw [mem_closedBall_zero_iff] at hw1
  by_cases h : ∀ j, w.1 ∉ parallelDisc n j '' ball 0 1
  · exact Or.inl (Or.inl ⟨hw, h⟩)
  push Not at h
  obtain ⟨j, a, ha, hja⟩ := h
  have hb : ‖w.2‖ ≤ 1 := (norm_snd_le w).trans hw1
  have hav : (a, levelBase w.2) ∈ closedBall (0 : ℂ × ℂ) 1 := by
    rw [mem_closedBall_zero_iff, Prod.norm_mk]
    exact max_le (mem_ball_zero_iff.1 ha).le (norm_levelBase_le _)
  rcases handle_subset hav with h | h
  · obtain ⟨z, hz, he⟩ := mem_image_levels (w := (a, w.2))
      (fun p hp e he h => norm_eq_one_of_norm_stageCore_snd hp he h) hb h
    exact Or.inl (Or.inr (mem_iUnion.2 ⟨j, z, hz, by
      rw [stage, he]; exact Prod.ext hja rfl⟩))
  · obtain ⟨ε, hε⟩ := mem_iUnion.1 h
    obtain ⟨z, hz, he⟩ := mem_image_levels (w := (a, w.2))
      (fun c hc e he h =>
        (norm_childCore_snd_eq_one_iff ε (z := (c, e)) (mem_closedBall_zero_iff.1 hc) he).1 h)
      hb hε
    exact Or.inr (mem_iUnion.2 ⟨(j, ε), z, ⟨hz.1, mem_closedBall_zero_iff.2 hz.2.1⟩, by
      rw [child, he]; exact Prod.ext hja rfl⟩)

/-- A child meets the stage only in its attaching region. -/
theorem norm_fst_eq_one_of_mem_stage (i : Fin n × Bool) {z : ℂ × ℂ} (hc : ‖z.1‖ ≤ 1)
    (hb : ‖z.2‖ ≤ 1) {j : Fin n} {w : (ℝ × ℝ × ℝ) × ℂ} (hw : w ∈ stageDomain)
    (h : child n i z = stage n j w) : ‖z.1‖ = 1 := by
  have hj : i.1 = j := by
    by_contra hj
    exact disjoint_left.1 (disjoint_parallelHandle hj)
      ⟨_, levels_childCore_mem i.2 ⟨mem_closedBall_zero_iff.2 hc, mem_closedBall_zero_iff.2 hb⟩,
        rfl⟩ ⟨_, levels_mem mapsTo_stageCore hw, h.symm⟩
  subst hj
  obtain ⟨-, he⟩ := eq_of_levels_eq (mapsTo_childCore i.2) mapsTo_stageCore
    (mem_childDomain i.2 hc hb) hw (parallelHandle_injective i.1 h)
  exact (norm_fst_eq_one_of_mem_stageCore i.2 (p := w.1) (e := levelBase w.2)
    (z := (z.1, levelBase z.2)) hw.1 (norm_levelBase_le _) hc (norm_levelBase_le _) he).1

/-- A child meets the planar part only in its attaching region. -/
theorem norm_fst_eq_one_of_mem_planar (i : Fin n × Bool) {z : ℂ × ℂ} (hc : ‖z.1‖ ≤ 1)
    (hb : ‖z.2‖ ≤ 1) (h : child n i z ∈ planar n) : ‖z.1‖ = 1 := by
  set v := levels (childCore i.2) z
  have hmem := mem_closedBall_zero_iff.1 (levels_childCore_mem i.2
    ⟨mem_closedBall_zero_iff.2 hc, mem_closedBall_zero_iff.2 hb⟩)
  have h1 : ‖v.1‖ = 1 := by
    refine le_antisymm ((norm_fst_le v).trans hmem) (le_of_not_gt fun hlt => ?_)
    exact h.2 i.1 ⟨v.1, mem_ball_zero_iff.2 hlt, rfl⟩
  obtain ⟨p, hp, hpv⟩ := bijOn_edgeMap.surjOn (mem_sphere_zero_iff_norm.2 h1)
  have hcore := mem_closedBall_zero_iff.1 (childCore_mem i.2 (z := (z.1, levelBase z.2)) hc
    (norm_levelBase_le _))
  have he : childCore i.2 (z.1, levelBase z.2) =
      stageCore (p, (childCore i.2 (z.1, levelBase z.2)).2) := by
    rw [stageCore_edge hp ((norm_snd_le _).trans hcore)]
    exact Prod.ext hpv.symm rfl
  exact (norm_fst_eq_one_of_mem_stageCore i.2 (z := (z.1, levelBase z.2))
    (edge_subset_surface hp) ((norm_snd_le _).trans hcore) hc (norm_levelBase_le _) he).1

/-- The attaching region of a child lies in the stage. -/
theorem exists_stage_eq (i : Fin n × Bool) {z : ℂ × ℂ} (hc : ‖z.1‖ = 1) (hb : ‖z.2‖ ≤ 1) :
    ∃ w ∈ stageDomain, stage n i.1 w = child n i z := by
  have hz := mem_childDomain i.2 hc.le hb
  set v := levels (childCore i.2) z with hv
  have hv1 := mem_closedBall_zero_iff.1 (levels_mem (mapsTo_childCore i.2) hz)
  have hbase : (v.1, levelBase v.2) = childCore i.2 (z.1, levelBase z.2) := by
    refine Prod.ext rfl ?_
    show levelBase v.2 = _
    rw [levelBase, hv, levelRadius_levels (mapsTo_childCore i.2) hz]
    exact inv_smul_smul₀ (levelRadius_pos _).ne' _
  obtain ⟨p, hp, e, he, hpe⟩ := exists_stageCore_eq i.2 (z := (z.1, levelBase z.2)) hc
    (norm_levelBase_le _)
  obtain ⟨w, hw, hwv⟩ := mem_image_levels (w := v)
    (fun q hq f hf h => norm_eq_one_of_norm_stageCore_snd hq hf h) ((norm_snd_le v).trans hv1)
    ⟨(p, e), ⟨hp, mem_closedBall_zero_iff.2 he⟩, by rw [hpe, hbase]⟩
  exact ⟨w, hw, by rw [stage, hwv]; rfl⟩

theorem isCompact_stageDomain : IsCompact stageDomain := by
  have hc : Continuous fun z : (ℝ × ℝ × ℝ) × ℂ => (stageCore (z.1, levelBase z.2)).2 :=
    (continuous_stageCore.comp (continuous_fst.prodMk
      (((continuous_levelRadius.comp continuous_snd).inv₀
        fun z => (levelRadius_pos z.2).ne').smul continuous_snd))).snd
  refine (isCompact_surface.prod (isCompact_closedBall (0 : ℂ) 1)).of_isClosed_subset ?_
    fun z hz => ⟨hz.1, mem_closedBall_zero_iff.2 hz.2.1⟩
  have heq : stageDomain = (surface ×ˢ univ) ∩ ({z | ‖z.2‖ ≤ 1} ∩
      ({z | ‖z.2‖ ≤ 1 / 2} ∪ {z | ‖(stageCore (z.1, levelBase z.2)).2‖ = 1})) := by
    ext z
    simp only [stageDomain, levelsDomain, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ,
      and_true, mem_union]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [imp_iff_not_or, not_lt]
  rw [heq]
  exact (isCompact_surface.isClosed.prod isClosed_univ).inter
    ((isClosed_le continuous_snd.norm continuous_const).inter
      ((isClosed_le continuous_snd.norm continuous_const).union
        (isClosed_eq hc.norm continuous_const)))

/-- A child less its attaching region is open in the handle. -/
theorem exists_isOpen_child (i : Fin n × Bool) : ∃ O : Set (ℂ × ℂ), IsOpen O ∧
    O ∩ closedBall 0 1 = child n i '' (ball 0 1 ×ˢ closedBall 0 1) := by
  have hsub : planar n ⊆ closedBall (0 : ℂ × ℂ) 1 := inter_subset_left
  have hpl : IsClosed (planar n) := by
    refine isClosed_closedBall.inter ?_
    simp only [ofPred_forall]
    refine isClosed_iInter fun j => ?_
    have hopen : IsOpen (parallelDisc n j '' ball 0 1) := by
      have hn : ((2 * n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
        (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 j.pos.ne'))
      exact (((Homeomorph.mulRight₀ ((2 * n : ℝ) : ℂ)⁻¹ (inv_ne_zero hn)).trans
        (Homeomorph.addLeft (((2 * (j : ℝ) + 1) / n - 1 : ℝ) : ℂ))).isOpenMap _ isOpen_ball)
    exact hopen.isClosed_compl.preimage continuous_fst
  refine ⟨(planar n ∪ (⋃ j, stage n j '' stageDomain) ∪
    (⋃ i' ∈ ({i}ᶜ : Set (Fin n × Bool)), child n i' '' (closedBall 0 1 ×ˢ closedBall 0 1)) ∪
      child n i '' (sphere 0 1 ×ˢ closedBall 0 1))ᶜ, ?_, ?_⟩
  · rw [isOpen_compl_iff]
    refine ((hpl.union (isClosed_iUnion_of_finite fun j =>
      (isCompact_stageDomain.image (continuous_stage j)).isClosed)).union
      ((toFinite _).isClosed_biUnion fun i' _ => (((isCompact_closedBall _ _).prod
        (isCompact_closedBall _ _)).image (continuous_child i')).isClosed)).union
      (((isCompact_sphere _ _).prod (isCompact_closedBall _ _)).image
        (continuous_child i)).isClosed
  · ext w
    refine ⟨fun ⟨hw, hwb⟩ => ?_, ?_⟩
    · simp only [mem_compl_iff, mem_union, not_or] at hw
      rcases handle_subset_pieces n hwb with (h | h) | h
      · exact absurd h hw.1.1.1
      · exact absurd h hw.1.1.2
      · obtain ⟨i', hi'⟩ := mem_iUnion.1 h
        obtain rfl : i' = i := by_contra fun hne => hw.1.2 (mem_iUnion₂.2 ⟨i', hne, hi'⟩)
        obtain ⟨z, hz, rfl⟩ := hi'
        refine ⟨z, ⟨mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz.1) ?_),
          hz.2⟩, rfl⟩
        exact fun h1 => hw.2 ⟨z, ⟨mem_sphere_zero_iff_norm.2 h1, hz.2⟩, rfl⟩
    · rintro ⟨z, ⟨hc, hb⟩, rfl⟩
      rw [mem_ball_zero_iff] at hc
      rw [mem_closedBall_zero_iff] at hb
      refine ⟨?_, child_mem i hc.le hb⟩
      have hz : z ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
        ⟨mem_closedBall_zero_iff.2 hc.le, mem_closedBall_zero_iff.2 hb⟩
      simp only [mem_compl_iff, mem_union, not_or, mem_iUnion, not_exists]
      refine ⟨⟨⟨fun h => hc.ne (norm_fst_eq_one_of_mem_planar i hc.le hb h), ?_⟩, ?_⟩, ?_⟩
      · rintro j ⟨v, hv, hvz⟩
        exact hc.ne (norm_fst_eq_one_of_mem_stage i hc.le hb hv hvz.symm)
      · rintro i' hi' ⟨v, hv, hvz⟩
        exact disjoint_left.1 (disjoint_child (Ne.symm hi')) ⟨z, hz, rfl⟩ ⟨v, hv, hvz⟩
      · rintro ⟨v, hv, hvz⟩
        obtain rfl := injOn_child i ⟨sphere_subset_closedBall hv.1, hv.2⟩ hz hvz
        exact hc.ne (mem_sphere_zero_iff_norm.1 hv.1)

end

end StageHandle

end DiscEmbedding
