/-
Cobordisms made of discs exist.
-/
import Canon.Lemmas.BarNatan.DiskCob3.RadialStretch
import Canon.Lemmas.BarNatan.Proofs.Rim
import Canon.Lemmas.Manifold3.SeifertIsotopy.PlaneCharts
import Canon.Lemmas.Topology.FiniteUnionComponents
import Canon.Lemmas.TopologicalFour.Decomposition.Cone

/-!
# Discs with given boundary in the cylinder

## Main results

* `BarNatan.DiskCob3.exists_discs`: between any two smoothings there is a cobordism all of whose
  components are discs.
-/

open Set Metric Topology
open FurtherTheory.TameDisc Jordan
open TopManifold (HasFlatChartAt coordPlane)

noncomputable section

namespace BarNatan

namespace DiscSystem

theorem closedBall_union_setOf_le (E : Type*) [NormedAddCommGroup E] :
    closedBall (0 : E) 1 ∪ {x | 1 ≤ ‖x‖} = univ :=
  eq_univ_of_forall fun x => (le_total ‖x‖ 1).imp mem_closedBall_zero_iff.2 id

/-- A homeomorphism of closed unit balls that carries the sphere to the sphere extends to the
spaces, radially outside the balls. -/
theorem exists_radial_extension {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : closedBall (0 : E) 1 ≃ₜ closedBall (0 : F) 1)
    (hk : ∀ x, ‖(k x : F)‖ = 1 ↔ ‖(x : E)‖ = 1) :
    ∃ H : E ≃ₜ F, (∀ x : closedBall (0 : E) 1, H x = k x) ∧
      ∀ x, 1 ≤ ‖x‖ → ‖H x‖ = ‖x‖ ∧ H (‖x‖⁻¹ • x) = ‖x‖⁻¹ • H x := by
  let h : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1 :=
    { toFun := fun x => ⟨k ⟨x, sphere_subset_closedBall x.2⟩,
        mem_sphere_zero_iff_norm.2 ((hk _).2 (mem_sphere_zero_iff_norm.1 x.2))⟩
      invFun := fun y => ⟨k.symm ⟨y, sphere_subset_closedBall y.2⟩,
        mem_sphere_zero_iff_norm.2 ((hk _).1 (by
          rw [k.apply_symm_apply]
          exact mem_sphere_zero_iff_norm.1 y.2))⟩
      left_inv := fun x => by simp
      right_inv := fun y => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let c : E ≃ₜ F :=
    { toFun := TopologicalFour.coneMap h
      invFun := TopologicalFour.coneMap h.symm
      left_inv := TopologicalFour.coneMap_leftInverse h.left_inv
      right_inv := TopologicalFour.coneMap_leftInverse h.right_inv
      continuous_toFun := TopologicalFour.continuous_coneMap h.continuous
      continuous_invFun := TopologicalFour.continuous_coneMap h.symm.continuous }
  have hc : ∀ x, ‖c x‖ = ‖x‖ := TopologicalFour.norm_coneMap h
  have hcs : ∀ x : sphere (0 : E) 1, c x = h x := TopologicalFour.coneMap_coe h
  obtain ⟨H, hH, hH'⟩ := exists_homeomorph_of_closedCover (A₁ := closedBall (0 : E) 1)
    (A₂ := {x | 1 ≤ ‖x‖}) (B₁ := closedBall (0 : F) 1) (B₂ := {x | 1 ≤ ‖x‖}) isClosed_closedBall
    (isClosed_le continuous_const continuous_norm) (closedBall_union_setOf_le E) isClosed_closedBall
    (isClosed_le continuous_const continuous_norm) (closedBall_union_setOf_le F) k
    (c.subtype fun x => by rw [mem_ofPred_eq, mem_ofPred_eq, hc])
    (fun x =>
      ⟨fun h => ((hk x).2 ((mem_closedBall_zero_iff.1 x.2).antisymm h)).ge,
        fun h => ((hk x).1 ((mem_closedBall_zero_iff.1 (k x).2).antisymm h)).ge⟩) fun x h1 h2 => by
      have h3 : ‖x‖ = 1 := (mem_closedBall_zero_iff.1 h1).antisymm h2
      exact (hcs ⟨x, mem_sphere_zero_iff_norm.2 h3⟩).symm
  have h1 : ∀ x, 1 ≤ ‖x‖ → H x = c x := fun x hx => hH' ⟨x, hx⟩
  refine ⟨H, hH, fun x hx => ?_⟩
  have hx0 : x ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hx)
  have h2 : ‖‖x‖⁻¹ • x‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hx0
  refine ⟨by rw [h1 x hx, hc], ?_⟩
  rw [h1 x hx, h1 _ h2.ge]
  have h3 := hcs ⟨_, mem_sphere_zero_iff_norm.2 h2⟩
  have h4 : c x = ‖x‖ • (h ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 h2⟩ : F) := dif_neg hx0
  rw [h3, h4, inv_smul_smul₀ (norm_ne_zero_iff.2 hx0)]

/-- Disjoint Jordan curves on the unit sphere of `ℂ × ℝ` bound disjoint discs, and these are
continued radially to properly embedded planes. -/
theorem exists_planes {ι : Type*} [Finite ι] {J : ι → Set (ℂ × ℝ)} (hJ : ∀ i, IsJordanCurve (J i))
    (hJ1 : ∀ i, ∀ x ∈ J i, ‖x‖ = 1) (hd : Pairwise fun i j => Disjoint (J i) (J j)) :
    ∃ H : ι → EuclideanSpace ℝ (Fin 3) ≃ₜ ℂ × ℝ,
      (Pairwise fun i j => Disjoint (H i '' {y | y 2 = 0}) (H j '' {y | y 2 = 0})) ∧
      (∀ i x, 1 ≤ ‖x‖ → (x ∈ H i '' {y | y 2 = 0} ↔ ‖x‖⁻¹ • x ∈ J i)) ∧
      ∀ i y, max 1 ‖H i y‖ = max 1 ‖y‖ := by
  obtain ⟨Q, hQ⟩ := Manifold3.SeifertIsotopy.exists_normHomeomorph
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3)) (F := ℂ × ℝ)
      (by simp [Complex.finrank_real_complex]))
  let c : ι → Set Sphere := fun i => {y | Q y ∈ J i}
  obtain ⟨D, hD, hDc, hDD⟩ := exists_isTame_family c (fun i => by
      obtain ⟨γ, hγ, hi, hr⟩ := hJ i
      have hn : ∀ u, ‖Q.symm (γ u)‖ = 1 := fun u => by
        rw [← hQ, Q.apply_symm_apply, hJ1 i _ (hr ▸ mem_range_self u)]
      refine ⟨fun u => ⟨Q.symm (γ u), mem_sphere_zero_iff_norm.2 (hn u)⟩, by fun_prop,
        fun u v h => hi (Q.symm.injective (congrArg Subtype.val h)), ?_⟩
      ext y
      constructor
      · rintro ⟨u, rfl⟩
        change Q (Q.symm (γ u)) ∈ J i
        rw [Q.apply_symm_apply, ← hr]
        exact mem_range_self u
      · intro hy
        obtain ⟨u, hu⟩ := (Set.ext_iff.1 hr _).2 hy
        exact ⟨u, Subtype.ext (Q.symm_apply_eq.2 hu)⟩)
    fun i j hij => by
      have : c i ∩ c j = ∅ := disjoint_iff_inter_eq_empty.1
        (disjoint_left.2 fun y hi hj => disjoint_left.1 (hd hij) hi hj)
      rw [this]
      exact subsingleton_empty
  choose h hh using hD
  let k : ι → Ball ≃ₜ closedBall (0 : ℂ × ℝ) 1 := fun i => (h i).trans (Q.subtype fun x => by
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, hQ])
  have hkn : ∀ i x, ‖(k i x : ℂ × ℝ)‖ = 1 ↔ ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := fun i x =>
    (Eq.congr_left (hQ _)).trans (norm_apply_eq_one_iff (h i))
  choose H hHk hH using fun i => exists_radial_extension (k i) (hkn i)
  have hle : ∀ i y, ‖H i y‖ ≤ 1 → ‖y‖ ≤ 1 := fun i y hy => by
    by_contra! h1
    exact ((hH i y h1.le).1 ▸ hy).not_gt h1
  -- inside the ball
  have hin : ∀ i x, ‖x‖ ≤ 1 → (x ∈ H i '' {y | y 2 = 0} ↔ ∃ b ∈ D i, Q b = x) := fun i x hx => by
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy1 := mem_closedBall_zero_iff.2 (hle i y hx)
      refine ⟨h i ⟨y, hy1⟩, hh i ▸ mem_image_of_mem _ hy, (hHk i ⟨y, hy1⟩).symm⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨y, hy, rfl⟩ := (hh i).symm ▸ hb
      exact ⟨y, hy, hHk i y⟩
  -- on the sphere
  have hon : ∀ i x, ‖x‖ = 1 → (x ∈ H i '' {y | y 2 = 0} ↔ x ∈ J i) := fun i x hx => by
    rw [hin i x hx.le]
    have hb : ∀ b : Ball, Q b = x → ‖(b : EuclideanSpace ℝ (Fin 3))‖ = 1 := fun b hb => by
      rw [← hQ, hb, hx]
    constructor
    · rintro ⟨b, hbD, rfl⟩
      exact (Set.ext_iff.1 (hDc i) ⟨b, mem_sphere_zero_iff_norm.2 (hb b rfl)⟩).1 hbD
    · intro hxJ
      have h1 : ‖Q.symm x‖ = 1 := by rw [← hQ, Q.apply_symm_apply, hx]
      refine ⟨ofSphere ⟨Q.symm x, mem_sphere_zero_iff_norm.2 h1⟩,
        (Set.ext_iff.1 (hDc i) _).2 ?_, Q.apply_symm_apply x⟩
      change Q (Q.symm x) ∈ J i
      rwa [Q.apply_symm_apply]
  have hout : ∀ i x, 1 ≤ ‖x‖ → (x ∈ H i '' {y | y 2 = 0} ↔ ‖x‖⁻¹ • x ∈ J i) := fun i x hx => by
    obtain ⟨y, rfl⟩ := (H i).surjective x
    have hy : 1 ≤ ‖y‖ := by
      by_contra! h1
      have h2 := hHk i ⟨y, mem_closedBall_zero_iff.2 h1.le⟩
      have h3 := mem_closedBall_zero_iff.1 (k i ⟨y, mem_closedBall_zero_iff.2 h1.le⟩).2
      rw [← h2] at h3
      have h4 := (hkn i ⟨y, mem_closedBall_zero_iff.2 h1.le⟩).1 (by
        rw [← h2]
        exact h3.antisymm hx)
      exact h1.ne h4
    have hy0 : y ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hy)
    have h1 : ‖‖y‖⁻¹ • y‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hy0
    have h2 : ‖H i (‖y‖⁻¹ • y)‖ = 1 := by rw [(hH i _ h1.ge).1, h1]
    rw [(hH i y hy).1, ← (hH i y hy).2, ← hon i _ h2, (H i).injective.mem_set_image,
      (H i).injective.mem_set_image]
    simp [hy0]
  refine ⟨H, fun i j hij => disjoint_left.2 fun x hi hj => ?_, hout, fun i y => ?_⟩
  swap
  · rcases le_total ‖y‖ 1 with hy | hy
    · have h1 := mem_closedBall_zero_iff.1 (k i ⟨y, mem_closedBall_zero_iff.2 hy⟩).2
      rw [← hHk i] at h1
      rw [max_eq_left h1, max_eq_left hy]
    · rw [(hH i y hy).1]
  rcases le_total ‖x‖ 1 with hx | hx
  · obtain ⟨b, hb, rfl⟩ := (hin i x hx).1 hi
    obtain ⟨b', hb', h1⟩ := (hin j _ hx).1 hj
    obtain rfl : b' = b := Subtype.ext (Q.injective h1)
    obtain ⟨y, hy, -⟩ := hDD i j hij ⟨hb, hb'⟩
    exact disjoint_left.1 (hd hij) hy.1 hy.2
  · exact disjoint_left.1 (hd hij) ((hout i x hx).1 hi) ((hout j x hx).1 hj)

end DiscSystem

/-- Stretching radii, by a factor that depends on the level. -/
theorem exists_stretch_levels {r : ℝ} (hr : r < 1) {l : ℝ → ℝ} (hl : Continuous l)
    (hl0 : ∀ t, 0 < l t) (hl1 : ∀ t, l t ≤ 1) : ∃ h : (ℂ × ℝ) ≃ₜ (ℂ × ℝ),
      ∀ w t, h (w, t) = ((stretchFactor r (l t) ‖w‖ : ℂ) * w, t) :=
  exists_homeomorph_of_family (O := ball 0 1) (K := closedBall 0 1) isOpen_ball
    (isCompact_closedBall _ _) ball_subset_closedBall
    (f := fun w t => (stretchFactor r (l t) ‖w‖ : ℂ) * w)
    ((Complex.continuous_ofReal.comp (continuous_stretchFactor.comp
      ((hl.comp continuous_snd).prodMk continuous_fst.norm))).mul continuous_fst)
    (fun t => bijective_stretch
      (continuous_stretchFactor.comp (continuous_const.prodMk continuous_id))
      (monotone_stretchFactor hr) (hl0 t) fun _ => le_stretchFactor)
    fun t w hw => by
      rw [stretchFactor_of_ge hr (hl1 t), Complex.ofReal_one, one_mul]
      rw [mem_ball_zero_iff, not_lt] at hw
      linarith

namespace DiskCob3

open CylinderCobordism (solidCylinder)
open DiscSystem

variable {B : Set ℂ} {S S' : DiskCob3 B}

/-- The closed cylinder as the unit ball of `ℂ × ℝ`. -/
def centred : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) :=
  (Homeomorph.refl ℂ).prodCongr ((Homeomorph.mulLeft₀ 2 two_ne_zero).trans (Homeomorph.subRight 1))

theorem centred_apply (z : ℂ) (t : ℝ) : centred (z, t) = (z, 2 * t - 1) := rfl

theorem norm_centred_le_one_iff {p : ℂ × ℝ} : ‖centred p‖ ≤ 1 ↔ p ∈ solidCylinder := by
  obtain ⟨z, t⟩ := p
  rw [centred_apply, Prod.norm_mk, max_le_iff, Real.norm_eq_abs, abs_le,
    EmbeddedCob3.mem_solidCylinder]
  refine and_congr_right fun _ => ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩ <;> linarith [h.1, h.2]

theorem norm_centred_lt_one_iff {p : ℂ × ℝ} : ‖centred p‖ < 1 ↔ p ∈ openCylinder := by
  obtain ⟨z, t⟩ := p
  rw [centred_apply, Prod.norm_mk, max_lt_iff, Real.norm_eq_abs, abs_lt, mem_openCylinder]
  refine and_congr_right fun _ => ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩ <;> linarith [h.1, h.2]

theorem mem_image_centred {R : Set (ℂ × ℝ)} {z : ℂ} {s : ℝ} :
    (z, s) ∈ centred '' R ↔ (z, (s + 1) / 2) ∈ R := by
  have : centred (z, (s + 1) / 2) = (z, s) := by
    rw [centred_apply]
    ring_nf
  rw [← this, centred.injective.mem_set_image]

/-- The cone over the rim, at the points over the wall. -/
theorem mem_cone_wall {w : ℂ} (hw : w ≠ 0) {s : ℝ} (h : |s| ≤ ‖w‖) :
    ‖(w, s)‖⁻¹ • (w, s) ∈ centred '' rim S S' ↔ w ∈ rays B := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h1 : ‖(w, s)‖ = ‖w‖ := by
    rw [Prod.norm_mk]
    exact max_eq_left h
  have h2 : |‖w‖⁻¹ • s| ≤ 1 := by
    rwa [smul_eq_mul, abs_mul, abs_inv, abs_norm, inv_mul_le_one₀ hn]
  have h3 : ‖‖w‖⁻¹ • w‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hw
  rw [abs_le] at h2
  rw [h1, Prod.smul_mk, mem_image_centred, mem_rim_of_norm_eq_one h3 (by linarith) (by linarith),
    mem_rays_iff hw, Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]

/-- The cone over the rim, at the points over the top. -/
theorem mem_cone_top {w : ℂ} {s : ℝ} (hs : 0 < s) (h : ‖w‖ ≤ s) :
    ‖(w, s)‖⁻¹ • (w, s) ∈ centred '' rim S S' ↔ ((s⁻¹ : ℝ) : ℂ) * w ∈ S.curve := by
  have h1 : ‖(w, s)‖ = s := by
    rw [Prod.norm_mk, Real.norm_of_nonneg hs.le]
    exact max_eq_right h
  rw [h1, Prod.smul_mk, mem_image_centred, smul_eq_mul, inv_mul_cancel₀ hs.ne',
    ← mem_rim_one (S' := S'), Complex.real_smul]
  norm_num

/-- The cone over the rim, at the points below the bottom. -/
theorem mem_cone_bottom {w : ℂ} {s : ℝ} (hs : 0 < s) (h : ‖w‖ ≤ s) :
    ‖(w, -s)‖⁻¹ • (w, -s) ∈ centred '' rim S S' ↔ ((s⁻¹ : ℝ) : ℂ) * w ∈ S'.curve := by
  have h1 : ‖(w, -s)‖ = s := by
    rw [Prod.norm_mk, norm_neg, Real.norm_of_nonneg hs.le]
    exact max_eq_right h
  rw [h1, Prod.smul_mk, mem_image_centred, smul_eq_mul, mul_neg, inv_mul_cancel₀ hs.ne',
    ← mem_rim_zero (S := S), Complex.real_smul]
  norm_num

theorem mem_cone_iff_mem_taper {w : ℂ} {s : ℝ} (hs : 0 < s) (hw : ‖w‖ ≤ 1) :
    ‖(w, s)‖⁻¹ • (w, s) ∈ centred '' rim S S' ↔ w ∈ taper B s S.curve := by
  rcases le_or_gt ‖w‖ s with h | h
  · rw [mem_cone_top hs h, taper, mem_ofPred_eq, and_iff_right h,
      or_iff_left fun h' => h'.1.not_ge h]
  · rw [mem_cone_wall (norm_pos_iff.1 (hs.trans h)) (by rw [abs_of_pos hs]; exact h.le), taper,
      mem_ofPred_eq, or_iff_right fun h' => h'.1.not_gt h, and_iff_right h, and_iff_right hw]

theorem mem_cone_iff_mem_taper' {w : ℂ} {s : ℝ} (hs : 0 < s) (hw : ‖w‖ ≤ 1) :
    ‖(w, -s)‖⁻¹ • (w, -s) ∈ centred '' rim S S' ↔ w ∈ taper B s S'.curve := by
  rcases le_or_gt ‖w‖ s with h | h
  · rw [mem_cone_bottom hs h, taper, mem_ofPred_eq, and_iff_right h,
      or_iff_left fun h' => h'.1.not_ge h]
  · rw [mem_cone_wall (norm_pos_iff.1 (hs.trans h)) (by rw [abs_neg, abs_of_pos hs]; exact h.le),
      taper, mem_ofPred_eq, or_iff_right fun h' => h'.1.not_gt h, and_iff_right h, and_iff_right hw]

/-- A set of space that is the cone over the rim outside the unit ball becomes a cobordism if it is
stretched at each level. -/
theorem exists_isCobordism {P : Set (ℂ × ℝ)} (hP : IsClosed P)
    (hf : ∀ x ∈ P, HasFlatChartAt 3 2 P x)
    (h : ∀ x, 1 ≤ ‖x‖ → (x ∈ P ↔ ‖x‖⁻¹ • x ∈ centred '' rim S S')) :
    ∃ A : (ℂ × ℝ) ≃ₜ (ℂ × ℝ), (∀ p, ‖A p‖ ≤ 2 ↔ p ∈ solidCylinder) ∧
      IsCobordism S S' (solidCylinder ∩ A ⁻¹' P) := by
  obtain ⟨r₁, hr₁, h₁⟩ := (exists_radial S)
  obtain ⟨r₂, hr₂, h₂⟩ := (exists_radial S')
  obtain ⟨r, hr, hr1, hr2⟩ : ∃ r < 1, r₁ ≤ r ∧ r₂ ≤ r :=
    ⟨max r₁ r₂, max_lt hr₁ hr₂, le_max_left _ _, le_max_right _ _⟩
  let l : ℝ → ℝ := fun t => max 2⁻¹ (min 1 |2 * t - 1|)
  obtain ⟨G, hG⟩ := exists_stretch_levels hr (l := l) (by fun_prop)
    (fun t => (by norm_num : (0 : ℝ) < 2⁻¹).trans_le (le_max_left _ _))
    fun t => max_le (by norm_num) (min_le_left _ _)
  let A : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) :=
    (G.trans centred).trans (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero)
  have hA : ∀ w t, A (w, t) = (2 : ℝ) • ((stretchFactor r (l t) ‖w‖ : ℂ) * w, 2 * t - 1) :=
    fun w t => by
      change (2 : ℝ) • centred (G (w, t)) = _
      rw [hG, centred_apply]
  have hl0 : ∀ t, 0 < l t := fun t => (by norm_num : (0 : ℝ) < 2⁻¹).trans_le (le_max_left _ _)
  have hl1 : ∀ t, l t ≤ 1 := fun t => max_le (by norm_num) (min_le_left _ _)
  have hfn : ∀ w t, ‖(stretchFactor r (l t) ‖w‖ : ℂ) * w‖ = stretchFactor r (l t) ‖w‖ * ‖w‖ :=
    fun w t => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ((hl0 t).le.trans le_stretchFactor)]
  have hfle : ∀ w t, ‖(stretchFactor r (l t) ‖w‖ : ℂ) * w‖ ≤ 1 ↔ ‖w‖ ≤ 1 := fun w t => by
    rw [hfn]
    constructor
    · intro h1
      by_contra! h2
      rw [stretchFactor_of_ge hr (hl1 t) (by linarith), one_mul] at h1
      exact h1.not_gt h2
    · exact fun h1 => mul_le_one₀ (stretchFactor_le_one (hl1 t)) (norm_nonneg w) h1
  -- outside half the ball the set is a cone
  have hcone : ∀ w t, 2⁻¹ ≤ ‖((stretchFactor r (l t) ‖w‖ : ℂ) * w, 2 * t - 1)‖ →
      (A (w, t) ∈ P ↔ ‖((stretchFactor r (l t) ‖w‖ : ℂ) * w, 2 * t - 1)‖⁻¹ •
        ((stretchFactor r (l t) ‖w‖ : ℂ) * w, 2 * t - 1) ∈ centred '' rim S S') := fun w t h1 => by
    rw [hA, h _ (by rw [norm_smul, Real.norm_two]; linarith), norm_smul, Real.norm_two, mul_inv,
      smul_smul, mul_right_comm, inv_mul_cancel₀ two_ne_zero, one_mul]
  refine ⟨A, fun ⟨w, t⟩ => ?_, ?_⟩
  · rw [hA, norm_smul, Real.norm_two, mul_le_iff_le_one_right two_pos, ← norm_centred_le_one_iff,
      centred_apply, Prod.norm_mk, Prod.norm_mk, max_le_iff, max_le_iff, hfle]
  have hsc : IsClosed solidCylinder := isClosed_closedBall.prod isClosed_Icc
  have hsmem : ∀ {w : ℂ} {t : ℝ}, ‖w‖ ≤ 1 → 0 ≤ t → t ≤ 1 → (w, t) ∈ solidCylinder :=
    fun h1 h2 h3 => EmbeddedCob3.mem_solidCylinder.2 ⟨h1, h2, h3⟩
  refine .of_radial (hsc.inter (hP.preimage A.continuous)) inter_subset_left
    ⟨1 / 4, by norm_num, ?_⟩ ⟨1 / 4, by norm_num, ?_⟩
    ⟨max ((1 + r) / 2) (1 / 2), max_lt (by linarith) (by norm_num), ?_⟩ ?_
  · intro w t ht ht'
    by_cases hw : ‖w‖ ≤ 1
    · have hl : l t = 2 * t - 1 := by
        change max 2⁻¹ (min 1 |2 * t - 1|) = _
        rw [abs_of_pos (by linarith), min_eq_right (by linarith), max_eq_right (by linarith)]
      have hs0 : 0 < 2 * t - 1 := by linarith
      rw [mem_inter_iff, and_iff_right (hsmem hw (by linarith) ht'), mem_preimage,
        hcone w t (le_max_of_le_right (by
          rw [Real.norm_of_nonneg hs0.le]
          linarith)), mem_cone_iff_mem_taper hs0 ((hfle w t).2 hw), hl,
        stretch_mem_taper_iff S.subset_closedBall hr (fun z hz => h₁ z (by linarith)) hs0
          (by linarith)]
    · exact iff_of_false (fun h' => hw (EmbeddedCob3.mem_solidCylinder.1 h'.1).1)
        fun h' => hw (mem_closedBall_zero_iff.1 (S.subset_closedBall h'))
  · intro w t ht ht'
    by_cases hw : ‖w‖ ≤ 1
    · have hl : l t = 1 - 2 * t := by
        change max 2⁻¹ (min 1 |2 * t - 1|) = _
        rw [abs_of_neg (by linarith), neg_sub, min_eq_right (by linarith),
          max_eq_right (by linarith)]
      have hs0 : 0 < 1 - 2 * t := by linarith
      rw [mem_inter_iff, and_iff_right (hsmem hw ht (by linarith)), mem_preimage,
        hcone w t (le_max_of_le_right (by
          rw [Real.norm_of_nonpos (by linarith)]
          linarith)), show 2 * t - 1 = -(1 - 2 * t) by ring,
        mem_cone_iff_mem_taper' hs0 ((hfle w t).2 hw), hl,
        stretch_mem_taper_iff S'.subset_closedBall hr (fun z hz => h₂ z (by linarith)) hs0
          (by linarith)]
    · exact iff_of_false (fun h' => hw (EmbeddedCob3.mem_solidCylinder.1 h'.1).1)
        fun h' => hw (mem_closedBall_zero_iff.1 (S'.subset_closedBall h'))
  · intro w t hw hw' ht ht'
    rw [max_lt_iff] at hw
    have h1 : (stretchFactor r (l t) ‖w‖ : ℂ) * w = w := by
      rw [stretchFactor_of_ge hr (hl1 t) hw.1.le, Complex.ofReal_one, one_mul]
    have h2 := hcone w t
    rw [h1] at h2
    rw [mem_inter_iff, and_iff_right (hsmem hw' ht ht'), mem_preimage,
      h2 (le_max_of_le_left (by linarith))]
    have hw0 : 0 < ‖w‖ := by linarith
    have hin : ∀ {s : ℝ}, ‖w‖ < s → s ≤ 1 → r < ‖((s⁻¹ : ℝ) : ℂ) * w‖ ∧ ‖((s⁻¹ : ℝ) : ℂ) * w‖ ≤ 1 :=
      fun {s} h1 h2 => by
        have hs := hw0.trans h1
        rw [norm_mul, Complex.norm_real, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_le_one₀ hs,
          lt_inv_mul_iff₀ hs]
        exact ⟨(by nlinarith : s * r < ‖w‖), h1.le⟩
    rcases le_or_gt |2 * t - 1| ‖w‖ with h3 | h3
    · exact mem_cone_wall (norm_pos_iff.1 hw0) h3
    rcases lt_abs.1 h3 with h3 | h3
    · have h4 := hin h3 (by linarith)
      rw [mem_cone_top (hw0.trans h3) h3.le, h₁ _ (hr1.trans_lt h4.1) h4.2,
        mul_mem_rays_iff (inv_pos.2 (hw0.trans h3))]
    · have h4 := hin h3 (by linarith)
      rw [show 2 * t - 1 = -(-(2 * t - 1)) by ring, mem_cone_bottom (hw0.trans h3) h3.le,
        h₂ _ (hr2.trans_lt h4.1) h4.2, mul_mem_rays_iff (inv_pos.2 (hw0.trans h3))]
  · rintro p ⟨hp, hpA⟩ hp'
    have h1 := (hf _ hpA).image_homeomorph A.symm
    rw [A.symm_apply_apply, A.image_symm] at h1
    refine h1.of_inter_eq isOpen_openCylinder hp' ?_
    ext q
    exact and_congr_left fun hq => (and_iff_right (openCylinder_subset hq)).symm

/-- The flat disc of radius two in space. -/
theorem nonempty_flatDisc_homeomorph :
    Nonempty ({y : EuclideanSpace ℝ (Fin 3) // y 2 = 0 ∧ ‖y‖ ≤ 2} ≃ₜ closedBall (0 : ℂ) 1) := by
  have hn : ∀ y : EuclideanSpace ℝ (Fin 3), y 2 = 0 → ‖y‖ = ‖(⟨y 0, y 1⟩ : ℂ)‖ := fun y hy => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, hy, Complex.norm_eq_sqrt_sq_add_sq]
    simp
  refine ⟨{
    toFun := fun y => ⟨(2⁻¹ : ℝ) • (⟨y.1 0, y.1 1⟩ : ℂ), mem_closedBall_zero_iff.2 ?_⟩
    invFun := fun z => ⟨!₂[2 * z.1.re, 2 * z.1.im, 0], rfl, ?_⟩
    left_inv := fun y => ?_
    right_inv := fun z => ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }⟩
  · rw [norm_smul, ← hn _ y.2.1, norm_inv, Real.norm_two, inv_mul_le_one₀ two_pos]
    exact y.2.2
  · rw [hn _ rfl]
    have h1 : (⟨2 * z.1.re, 2 * z.1.im⟩ : ℂ) = (2 : ℝ) • z.1 := by
      apply Complex.ext <;> simp
    change ‖(⟨2 * z.1.re, 2 * z.1.im⟩ : ℂ)‖ ≤ 2
    rw [h1, norm_smul, Real.norm_two]
    have := mem_closedBall_zero_iff.1 z.2
    linarith
  · obtain ⟨y, hy, -⟩ := y
    refine Subtype.ext ?_
    ext i
    fin_cases i
    · simp
    · simp
    · exact hy.symm
  · refine Subtype.ext (Complex.ext ?_ ?_) <;> simp
  · refine Continuous.subtype_mk (Continuous.const_smul ?_ (2⁻¹ : ℝ)) _
    exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun
      y : {y : EuclideanSpace ℝ (Fin 3) // y 2 = 0 ∧ ‖y‖ ≤ 2} => (y.1 0, y.1 1))
  · refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const.mul (Complex.continuous_re.comp continuous_subtype_val)
    · exact continuous_const.mul (Complex.continuous_im.comp continuous_subtype_val)
    · exact continuous_const

/-- The image of a coordinate plane under a homeomorphism is locally flat. -/
theorem hasFlatChartAt_plane {M : Type*} [TopologicalSpace M] (H : EuclideanSpace ℝ (Fin 3) ≃ₜ M)
    {x : M} (hx : x ∈ H '' {y | y 2 = 0}) : HasFlatChartAt 3 2 (H '' {y | y 2 = 0}) x := by
  obtain ⟨y, -, rfl⟩ := hx
  refine HasFlatChartAt.image_homeomorph ⟨.refl _, mem_univ y, ?_⟩ H
  have h : coordPlane 3 2 = {y | y 2 = 0} := by
    ext y
    simp [coordPlane, Fin.forall_fin_succ]
  simp [h]

/-- Between any two smoothings there is a cobordism all of whose components are discs. -/
theorem exists_discs (hB : B.Finite) (S S' : DiskCob3 B) : ∃ C, IsCobordism S S' C ∧
    ∀ p ∈ C, Nonempty (connectedComponentIn C p ≃ₜ closedBall (0 : ℂ) 1) := by
  let ι := ↥(connectedComponentIn (rim S S') '' rim S S')
  have : Finite ι := finite_components_rim hB S S'
  let J : ι → Set (ℂ × ℝ) := fun i => centred '' i
  have hJr : ∀ x, x ∈ centred '' rim S S' ↔ ∃ i, x ∈ J i := fun x => by
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨_, p, hp, rfl⟩, mem_image_of_mem _ (mem_connectedComponentIn hp)⟩
    · rintro ⟨⟨_, p, hp, rfl⟩, q, hq, rfl⟩
      exact mem_image_of_mem _ (connectedComponentIn_subset _ _ hq)
  have hJ1 : ∀ i, ∀ x ∈ J i, ‖x‖ = 1 := by
    intro i x hx
    obtain ⟨p, hp, rfl⟩ := (hJr x).2 ⟨i, hx⟩
    exact (norm_centred_le_one_iff.2 (rim_subset hp)).antisymm
      (not_lt.1 fun h => notMem_openCylinder_of_mem_rim hp (norm_centred_lt_one_iff.1 h))
  have hJJ : ∀ i, IsJordanCurve (J i) := by
    rintro ⟨_, p, hp, rfl⟩
    obtain ⟨γ, hγ, hi, hr⟩ := isJordanCurve_rim hB hp
    exact ⟨_, centred.continuous.comp hγ, centred.injective.comp hi, by rw [range_comp, hr]⟩
  have hJd : Pairwise fun i j => Disjoint (J i) (J j) := by
    rintro ⟨_, p, hp, rfl⟩ ⟨_, q, hq, rfl⟩ hij
    refine (disjoint_image_iff centred.injective).2 (disjoint_left.2 fun x hx hx' => hij ?_)
    exact Subtype.ext ((connectedComponentIn_eq hx).trans (connectedComponentIn_eq hx').symm)
  obtain ⟨H, hHd, hHo, hHn⟩ := exists_planes hJJ hJ1 hJd
  let V : ι → Set (ℂ × ℝ) := fun i => H i '' {y | y 2 = 0}
  have hV : ∀ i, IsClosed (V i) := fun i =>
    (H i).isClosedMap _ (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨A, hA, hC⟩ := exists_isCobordism (S := S) (S' := S') (P := ⋃ i, V i)
    (isClosed_iUnion_of_finite hV) (fun x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      have hW : IsClosed (⋃ j : {j // j ≠ i}, V j) := isClosed_iUnion_of_finite fun j => hV j
      refine (hasFlatChartAt_plane (H i) hi).of_inter_eq hW.isOpen_compl (fun h => ?_) ?_
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h
        exact disjoint_left.1 (hHd j.2) hj hi
      · ext z
        refine and_congr_left fun hz => ⟨fun h => mem_iUnion.2 ⟨i, h⟩, fun h => ?_⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 h
        by_contra hzi
        exact hz (mem_iUnion.2 ⟨⟨j, fun h => hzi (h ▸ hj)⟩, hj⟩)) fun x hx => by
      rw [mem_iUnion, hJr]
      exact exists_congr fun i => hHo i x hx
  refine ⟨_, hC, fun p hp => ?_⟩
  obtain ⟨d⟩ := nonempty_flatDisc_homeomorph
  let K : ι → Set (ℂ × ℝ) := fun i => solidCylinder ∩ A ⁻¹' V i
  let e : ∀ i, K i ≃ₜ closedBall (0 : ℂ) 1 := fun i =>
    (((H i).trans A.symm).subtype (p := fun y => y 2 = 0 ∧ ‖y‖ ≤ 2) (q := K i) fun y => by
      change _ ↔ A.symm (H i y) ∈ solidCylinder ∧ A (A.symm (H i y)) ∈ H i '' {y | y 2 = 0}
      rw [← hA, A.apply_symm_apply, (H i).injective.mem_set_image, and_comm]
      have h1 := hHn i y
      have h2 : ∀ a : ℝ, a ≤ 2 ↔ max 1 a ≤ 2 := fun a => by
        rw [max_le_iff, and_iff_right one_le_two]
      rw [h2, ← h1, ← h2]
      rfl).symm.trans d
  have hK : ∀ i, IsConnected (K i) := fun i => by
    have : ConnectedSpace (closedBall (0 : ℂ) 1) := isConnected_iff_connectedSpace.1
      ((convex_closedBall 0 1).isConnected (nonempty_closedBall.2 zero_le_one))
    exact isConnected_iff_connectedSpace.2
      ((e i).symm.surjective.connectedSpace (e i).symm.continuous)
  rw [preimage_iUnion, inter_iUnion] at hp ⊢
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp
  have h1 : connectedComponentIn (⋃ i, K i) p = K i :=
    connectedComponentIn_iUnion_eq_of_pairwise_disjoint hK
      (fun i => (isClosed_closedBall.prod isClosed_Icc).inter ((hV i).preimage A.continuous))
      (fun i j hij => ((hHd hij).preimage A).mono inter_subset_right inter_subset_right) hi
  exact ⟨(Homeomorph.setCongr h1).trans (e i)⟩

end DiskCob3

end BarNatan
