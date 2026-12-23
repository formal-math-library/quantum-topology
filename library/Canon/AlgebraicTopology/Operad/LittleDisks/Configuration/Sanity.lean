/-
Tests for configurations of little disks.
-/
import Canon.AlgebraicTopology.Operad.LittleDisks.Configuration
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for configurations of little disks

* A tuple of little disks is a configuration exactly when the interiors of the images are pairwise
  disjoint; the configurations of no disk and of one disk; permuting the entries; the topology of
  the space is the one induced by the parameters; the image under a linear isometry.
* In the interval `[-1, 1]` there are configurations of `j` little intervals for every `j`, but
  none of three intervals of radius `1/2`; in the zero space no two disks fit; moving the centre
  of a little interval is a path in the space of configurations.
-/

noncomputable section

namespace Operad.LittleDiskConfigSanity

universe u

open Function Topology Metric Set

section General

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Distinct entries of a configuration are apart. -/
theorem apart_of_ne {j : ℕ} (c : LittleDiskConfig E j) {r s : Fin j} (h : r ≠ s) :
    (c.1 r).Apart (c.1 s) :=
  c.2 h

/-- The interiors of the images of the entries of a configuration are pairwise disjoint. -/
theorem pairwise_disjoint_ball {j : ℕ} (c : LittleDiskConfig E j) :
    Pairwise (Disjoint on fun r ↦ ball (c.1 r).centre (c.1 r).radius) := fun _ _ h ↦ c.2 h

/-- A tuple of little disks is a configuration exactly when the distance of the centres of two
distinct entries is at least the sum of their radii. -/
theorem exists_config_iff {j : ℕ} (f : Fin j → LittleDisk E) :
    (∃ c : LittleDiskConfig E j, c.1 = f) ↔
      Pairwise fun r s ↦ (f r).radius + (f s).radius ≤ dist (f r).centre (f s).centre := by
  constructor
  · rintro ⟨c, rfl⟩ r s h
    exact (disjoint_ball_ball_iff (c.1 r).radius_pos (c.1 s).radius_pos).1 (c.2 h)
  · intro h
    exact ⟨⟨f, fun r s hrs ↦
      (disjoint_ball_ball_iff (f r).radius_pos (f s).radius_pos).2 (h hrs)⟩, rfl⟩

/-- There is exactly one configuration of no disks. -/
theorem existsUnique_config_zero : ∃! _c : LittleDiskConfig E 0, True :=
  ⟨⟨Fin.elim0, fun r ↦ r.elim0⟩, trivial, fun _ _ ↦ Subtype.ext (funext fun r ↦ r.elim0)⟩

/-- The configurations of one disk are the little disks. -/
theorem bijective_config_one : Bijective fun c : LittleDiskConfig E 1 ↦ c.1 0 := by
  refine ⟨fun c c' h ↦ Subtype.ext (funext fun r ↦ ?_), fun d ↦
    ⟨⟨fun _ ↦ d, fun r s h ↦ absurd (Subsingleton.elim r s) h⟩, rfl⟩⟩
  rw [Subsingleton.elim r 0]
  exact h

/-- The symmetric group acts on configurations by permuting the entries. -/
theorem exists_config_comp_perm {j : ℕ} (c : LittleDiskConfig E j) (σ : Equiv.Perm (Fin j)) :
    ∃ c' : LittleDiskConfig E j, c'.1 = c.1 ∘ σ :=
  ⟨⟨c.1 ∘ σ, c.2.comp_of_injective σ.injective⟩, rfl⟩

/-- In the zero space there is no configuration of two disks. -/
theorem isEmpty_config_two_of_subsingleton [Subsingleton E] : IsEmpty (LittleDiskConfig E 2) := by
  refine ⟨fun c ↦ ?_⟩
  have h := c.2 (show (0 : Fin 2) ≠ 1 by decide)
  have hc : (c.1 0).centre = (c.1 1).centre := Subsingleton.elim _ _
  have h0 := (c.1 0).radius_pos
  have h1 := (c.1 1).radius_pos
  simp only [LittleDisk.apart_iff, hc, sub_self, norm_zero] at h
  linarith

/-- In the zero space the configurations of one disk form a single point: the unit disk is a
point, and a point has one map to itself. -/
theorem subsingleton_config_one_of_subsingleton [Subsingleton E] :
    Subsingleton (LittleDiskConfig E 1) :=
  ⟨fun c c' ↦ Subtype.ext (funext fun r ↦ LittleDisk.ext
    (((c.1 r).radius_eq_one inferInstance).trans ((c'.1 r).radius_eq_one inferInstance).symm)
    (Subsingleton.elim _ _))⟩

/-- The configurations carry the topology of the parameters `(a_i, b_i)` of their entries. -/
theorem isEmbedding_parameters (j : ℕ) :
    IsEmbedding fun (c : LittleDiskConfig E j) (r : Fin j) ↦ ((c.1 r).radius, (c.1 r).centre) := by
  have h1 : IsEmbedding fun d : LittleDisk E ↦ (d.radius, d.centre) :=
    ⟨⟨rfl⟩, fun d e h ↦ LittleDisk.ext (congrArg Prod.fst h) (congrArg Prod.snd h)⟩
  have h2 : IsEmbedding fun (f : Fin j → LittleDisk E) (r : Fin j) ↦ ((f r).radius, (f r).centre) :=
    IsEmbedding.piMap fun _ ↦ h1
  exact h2.comp IsEmbedding.subtypeVal

/-- The space of configurations is topologised by the parameters `(a_i, b_i)` of its entries: its
topology is the one induced by the map to `(ℝ × E)^j` that lists the radii and the centres. -/
theorem topology_eq_induced_parameters (j : ℕ) :
    (inferInstance : TopologicalSpace (LittleDiskConfig E j)) = TopologicalSpace.induced
      (fun (c : LittleDiskConfig E j) (r : Fin j) ↦ ((c.1 r).radius, (c.1 r).centre))
      inferInstance := by
  have h1 : IsInducing fun d : LittleDisk E ↦ (d.radius, d.centre) := ⟨rfl⟩
  have h2 : IsInducing fun (f : Fin j → LittleDisk E) (r : Fin j) ↦
      ((f r).radius, (f r).centre) := IsInducing.piMap fun _ ↦ h1
  exact (h2.comp IsInducing.subtypeVal).eq_induced

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The image of a configuration under a linear isometry keeps the radii and moves the centres. -/
theorem map_apply (f : E →ₗᵢ[ℝ] F) {j : ℕ} (c : LittleDiskConfig E j) (r : Fin j) :
    ((LittleDiskConfig.map f c).1 r).radius = (c.1 r).radius ∧
      ((LittleDiskConfig.map f c).1 r).centre = f (c.1 r).centre :=
  ⟨rfl, rfl⟩

/-- The identity isometry does not change a configuration. -/
theorem map_id {j : ℕ} (c : LittleDiskConfig E j) :
    LittleDiskConfig.map (LinearIsometry.id (R := ℝ) (E := E)) c = c :=
  Subtype.ext (funext fun _ ↦ LittleDisk.ext rfl rfl)

end General


section Real

/-- The little disk `v ↦ a v + b` of the interval `[-1, 1]`. -/
def diskR (a b : ℝ) (ha : 0 < a) (h : a + |b| ≤ 1) : LittleDisk ℝ :=
  ⟨a, b, ha, by rwa [Real.norm_eq_abs], fun h ↦ absurd h (not_subsingleton ℝ)⟩

/-- The disk `(1/4, 1/2)`, with image `[1/4, 3/4]`. -/
def dQ : LittleDisk ℝ :=
  diskR (1 / 4) (1 / 2) (by norm_num) (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num)

/-- The disk `(1/4, −1/2)`, with image `[−3/4, −1/4]`. -/
def dQ' : LittleDisk ℝ :=
  diskR (1 / 4) (-1 / 2) (by norm_num)
    (by rw [abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)]; norm_num)

/-- The configuration `((1/4, 1/2), (1/4, −1/2))` of two little intervals. -/
def pairQ : LittleDiskConfig ℝ 2 :=
  ⟨![dQ, dQ'], by
    intro r s h
    fin_cases r <;> fin_cases s
    · exact absurd rfl h
    · refine (Operad.LittleDisk.apart_iff _ _).2 ?_
      show 1 / 4 + 1 / 4 ≤ ‖(1 / 2 : ℝ) - -1 / 2‖
      norm_num
    · refine (Operad.LittleDisk.apart_iff _ _).2 ?_
      show 1 / 4 + 1 / 4 ≤ ‖(-1 / 2 : ℝ) - 1 / 2‖
      norm_num
    · exact absurd rfl h⟩

/-- There is a configuration of one little interval. -/
theorem nonempty_config_real_one : Nonempty (LittleDiskConfig ℝ 1) :=
  ⟨⟨fun _ ↦ dQ, fun r s h ↦ absurd (Subsingleton.elim r s) h⟩⟩

/-- There is a configuration of two little intervals. -/
theorem nonempty_config_real_two : Nonempty (LittleDiskConfig ℝ 2) :=
  ⟨pairQ⟩

/-- In the zero space there is no configuration of two disks: `D_0(U)_2 = ∅`. -/
theorem isEmpty_config_zero_space_two : IsEmpty (LittleDiskConfig (EuclideanSpace ℝ (Fin 0)) 2) :=
  isEmpty_config_two_of_subsingleton

/-- For every `j` there is a configuration of `j` little intervals: the interval `[-1, 1]` cut
into `j` equal parts, neighbours being tangent. -/
theorem nonempty_config_real (j : ℕ) : Nonempty (LittleDiskConfig ℝ j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact ⟨⟨Fin.elim0, fun r ↦ r.elim0⟩⟩
  have hj' : (0 : ℝ) < j := Nat.cast_pos.2 hj
  have hb : ∀ r : Fin j, 1 / (j : ℝ) + |(-1 : ℝ) + (2 * ((r : ℕ) : ℝ) + 1) / j| ≤ 1 := by
    intro r
    have h1 : ((r : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast r.2
    have h0 : (0 : ℝ) ≤ ((r : ℕ) : ℝ) := Nat.cast_nonneg _
    have ht1 : 1 / (j : ℝ) ≤ (2 * ((r : ℕ) : ℝ) + 1) / j :=
      div_le_div_of_nonneg_right (by linarith) hj'.le
    have ht2 : (2 * ((r : ℕ) : ℝ) + 1) / j ≤ 2 - 1 / (j : ℝ) := by
      rw [div_le_iff₀ hj', sub_mul, one_div, inv_mul_cancel₀ hj'.ne']
      linarith
    have h := abs_le.2 (⟨by linarith, by linarith⟩ :
      -(1 - 1 / (j : ℝ)) ≤ (-1 : ℝ) + (2 * ((r : ℕ) : ℝ) + 1) / j ∧
        (-1 : ℝ) + (2 * ((r : ℕ) : ℝ) + 1) / j ≤ 1 - 1 / (j : ℝ))
    linarith
  refine ⟨⟨fun r ↦ diskR (1 / j) (-1 + (2 * ((r : ℕ) : ℝ) + 1) / j) (one_div_pos.2 hj') (hb r),
    fun r s h ↦ ?_⟩⟩
  refine (LittleDisk.apart_iff _ _).2 ?_
  show 1 / (j : ℝ) + 1 / (j : ℝ) ≤
    ‖(-1 + (2 * ((r : ℕ) : ℝ) + 1) / j) - (-1 + (2 * ((s : ℕ) : ℝ) + 1) / j)‖
  have he : (-1 + (2 * ((r : ℕ) : ℝ) + 1) / j) - (-1 + (2 * ((s : ℕ) : ℝ) + 1) / j) =
      2 * (((r : ℕ) : ℝ) - ((s : ℕ) : ℝ)) / j := by ring
  rw [he, Real.norm_eq_abs, le_abs', ← add_div, ← neg_div, div_le_div_iff_of_pos_right hj',
    div_le_div_iff_of_pos_right hj']
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hlt
  · left
    have : ((r : ℕ) : ℝ) + 1 ≤ ((s : ℕ) : ℝ) := by exact_mod_cast hlt
    linarith
  · right
    have : ((s : ℕ) : ℝ) + 1 ≤ ((r : ℕ) : ℝ) := by exact_mod_cast hlt
    linarith

/-- There is no room for three little intervals of radius `1/2` in `[-1, 1]`. -/
theorem not_exists_config_three_half :
    ¬ ∃ c : LittleDiskConfig ℝ 3, ∀ r, (c.1 r).radius = 1 / 2 := by
  rintro ⟨c, hc⟩
  have hb : ∀ r, |(c.1 r).centre| ≤ 1 / 2 := fun r ↦ by
    have h := (c.1 r).radius_add_norm_le
    rw [hc, Real.norm_eq_abs] at h
    linarith
  have ha : ∀ r s, r ≠ s → 1 ≤ |(c.1 r).centre - (c.1 s).centre| := fun r s h ↦ by
    have h' := c.2 h
    simp only [LittleDisk.apart_iff, hc, Real.norm_eq_abs] at h'
    linarith
  have h0 := abs_le.1 (hb 0)
  have h1 := abs_le.1 (hb 1)
  have h2 := abs_le.1 (hb 2)
  rcases le_abs'.1 (ha 0 1 (by decide)) with h01 | h01 <;>
  rcases le_abs'.1 (ha 0 2 (by decide)) with h02 | h02 <;>
  rcases le_abs'.1 (ha 1 2 (by decide)) with h12 | h12 <;>
  linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

/-- The little intervals of radius `1/2` with centre `t`, for `|t| ≤ 1/2`, form a path in the space
of configurations of one little interval: there is a continuous map from `[-1/2, 1/2]` to this
space that takes `t` to the interval of radius `1/2` and centre `t`. -/
theorem exists_continuousMap_centre_real_one :
    ∃ f : C(Icc (-1 / 2 : ℝ) (1 / 2), LittleDiskConfig ℝ 1),
      ∀ t, ((f t).1 0).radius = 1 / 2 ∧ ((f t).1 0).centre = t := by
  have hd : ∀ t : Icc (-1 / 2 : ℝ) (1 / 2), (1 / 2 : ℝ) + ‖(t : ℝ)‖ ≤ 1 := fun t ↦ by
    have h := abs_le.2 (⟨by linarith [t.2.1], t.2.2⟩ : -(1 / 2 : ℝ) ≤ t ∧ (t : ℝ) ≤ 1 / 2)
    rw [Real.norm_eq_abs]; linarith
  have hcont : Continuous fun t : Icc (-1 / 2 : ℝ) (1 / 2) ↦
      (fun _ : Fin 1 ↦ (⟨1 / 2, t, by norm_num, hd t,
      fun h ↦ absurd h (not_subsingleton ℝ)⟩ : LittleDisk ℝ)) :=
    continuous_pi fun _ ↦ continuous_induced_rng.2 (continuous_const.prodMk continuous_subtype_val)
  exact ⟨⟨fun t ↦ ⟨fun _ ↦ ⟨1 / 2, t, by norm_num, hd t,
      fun h ↦ absurd h (not_subsingleton ℝ)⟩,
    fun r s hrs ↦ absurd (Subsingleton.elim r s) hrs⟩, hcont.subtype_mk _⟩, fun t ↦ ⟨rfl, rfl⟩⟩

/-- The radius is a continuous function on the space of configurations of one little interval:
the space is topologised by the radii as well as by the centres. -/
theorem exists_continuousMap_radius_real_one :
    ∃ f : C(LittleDiskConfig ℝ 1, ℝ), ∀ c, f c = (c.1 0).radius := by
  have h1 : Continuous fun d : LittleDisk ℝ ↦ (d.radius, d.centre) := continuous_induced_dom
  have hcont : Continuous fun c : LittleDiskConfig ℝ 1 ↦ (c.1 0).radius :=
    continuous_fst.comp (h1.comp ((continuous_apply 0).comp continuous_subtype_val))
  exact ⟨⟨fun c ↦ (c.1 0).radius, hcont⟩, fun _ ↦ rfl⟩

/-- The image of `((1/4, 1/2), (1/4, −1/2))` under `x ↦ −x` has first centre `−1/2`. -/
theorem map_neg_pairQ :
    ((LittleDiskConfig.map (LinearIsometryEquiv.neg ℝ (E := ℝ)).toLinearIsometry pairQ).1 0).centre
      = -1 / 2 := by
  simp [LittleDiskConfig.map, pairQ, dQ, diskR]; norm_num

end Real

end Operad.LittleDiskConfigSanity

end
