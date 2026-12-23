/-
Spaces glued from triangles with three kinds of corners.
-/
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Spaces glued from triangles

A set of triangles, the corners of each of them numbered by `0`, `1` and `2`, is glued by three
permutations: the triangle `x` has the side opposite to the corner `i` in common with the triangle
`σ i x`.  The barycentric subdivision of a cell decomposition of a surface is of this kind, with
the vertices, the middles of the edges and the centres of the faces as corners.

## Main definitions and results

* `FlagSpace σ`: the space glued from the triangles.
* `FlagSpace.instT2Space`, `FlagSpace.instCompactSpace`: it is Hausdorff, and compact for finitely
  many triangles.
* `FlagSpace.desc`: maps out of it.
* `FlagSpace.rescale`: positive weights on the corners give a homeomorphism.
-/

open Set Topology

variable {Φ : Type*} (σ : Fin 3 → Equiv.Perm Φ)

/-- The changes of triangle that keep a point with the coordinates `t`: those across the sides on
which it lies. -/
def FlagSpace.changes (t : Fin 3 → ℝ) : Subgroup (Equiv.Perm Φ) :=
  Subgroup.closure (σ '' {i | t i = 0})

/-- Points of the triangles are glued when they have the same coordinates and lie in triangles
joined across sides that contain them. -/
def FlagSpace.setoid : Setoid (Σ _ : Φ, stdSimplex ℝ (Fin 3)) where
  r p q := p.2 = q.2 ∧ ∃ g ∈ FlagSpace.changes σ p.2.1, g p.1 = q.1
  iseqv :=
    { refl := fun _ => ⟨rfl, 1, one_mem _, rfl⟩
      symm := fun {p q} ⟨h, g, hg, hpq⟩ => ⟨h.symm, g⁻¹, h ▸ inv_mem hg, by simp [← hpq]⟩
      trans := fun {p q r} ⟨h, g, hg, hpq⟩ ⟨h', g', hg', hqr⟩ =>
        ⟨h.trans h', g' * g, mul_mem (h ▸ hg') hg, by simp [hpq, hqr]⟩ }

/-- The space glued from one triangle for each `x`, the side opposite to the corner `i` of the
triangle `x` glued to that of the triangle `σ i x`. -/
def FlagSpace : Type _ :=
  Quotient (FlagSpace.setoid σ)

namespace FlagSpace

/-- The quotient topology of the disjoint union of the triangles. -/
instance : TopologicalSpace (FlagSpace σ) :=
  inferInstanceAs (TopologicalSpace (Quotient (FlagSpace.setoid σ)))

/-- The point of a triangle with given coordinates. -/
def mk (x : Φ) (t : stdSimplex ℝ (Fin 3)) : FlagSpace σ :=
  Quotient.mk (FlagSpace.setoid σ) ⟨x, t⟩

variable {σ}

theorem mk_eq_mk {x y : Φ} {t s : stdSimplex ℝ (Fin 3)} :
    mk σ x t = mk σ y s ↔ t = s ∧ ∃ g ∈ changes σ t.1, g x = y :=
  Quotient.eq (r := FlagSpace.setoid σ)

/-- A point on a side lies in the next triangle. -/
theorem mk_apply {i : Fin 3} (x : Φ) {t : stdSimplex ℝ (Fin 3)} (h : t.1 i = 0) :
    mk σ (σ i x) t = mk σ x t :=
  (mk_eq_mk.2 ⟨rfl, σ i, Subgroup.subset_closure ⟨i, h, rfl⟩, rfl⟩).symm

theorem exists_mk (p : FlagSpace σ) : ∃ x t, mk σ x t = p :=
  Quotient.inductionOn p fun q => ⟨q.1, q.2, rfl⟩

theorem isQuotientMap_mk :
    IsQuotientMap fun p : Σ _ : Φ, stdSimplex ℝ (Fin 3) => mk σ p.1 p.2 :=
  isQuotientMap_quotient_mk'

theorem continuous_mk (x : Φ) : Continuous (mk σ x) :=
  isQuotientMap_mk.continuous.comp continuous_sigmaMk

/-- A function of the triangles that the changes of triangle keep is unchanged by the group that
they generate. -/
theorem apply_eq_of_mem_changes {α : Type*} {f : Φ → α} {t : Fin 3 → ℝ}
    (h : ∀ i, t i = 0 → ∀ x, f (σ i x) = f x) {g : Equiv.Perm Φ} (hg : g ∈ changes σ t) (x : Φ) :
    f (g x) = f x := by
  induction hg using Subgroup.closure_induction generalizing x with
  | mem g hg =>
    obtain ⟨i, hi, rfl⟩ := hg
    exact h i hi x
  | one => rfl
  | mul g g' _ _ ih ih' => rw [Equiv.Perm.mul_apply, ih, ih']
  | inv g _ ih => rw [← ih, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

/-- A function on the glued space from functions on the triangles that agree on common sides. -/
def desc {Y : Type*} (f : Φ → stdSimplex ℝ (Fin 3) → Y)
    (h : ∀ i x t, t.1 i = 0 → f (σ i x) t = f x t) : FlagSpace σ → Y :=
  Quotient.lift (fun p => f p.1 p.2) fun p q ⟨hpq, g, hg, hgp⟩ => by
    rw [← hpq, ← hgp]
    exact (apply_eq_of_mem_changes (f := fun x => f x p.2) (fun i hi x => h i x _ hi) hg _).symm

@[simp]
theorem desc_mk {Y : Type*} (f : Φ → stdSimplex ℝ (Fin 3) → Y)
    (h : ∀ i x t, t.1 i = 0 → f (σ i x) t = f x t) (x : Φ) (t : stdSimplex ℝ (Fin 3)) :
    desc f h (mk σ x t) = f x t :=
  rfl

theorem continuous_desc {Y : Type*} [TopologicalSpace Y] {f : Φ → stdSimplex ℝ (Fin 3) → Y}
    (h : ∀ i x t, t.1 i = 0 → f (σ i x) t = f x t) (hf : ∀ x, Continuous (f x)) :
    Continuous (desc f h) :=
  isQuotientMap_mk.continuous_iff.2 (continuous_sigma hf)

/-- The coordinates of a point. -/
def coord : FlagSpace σ → stdSimplex ℝ (Fin 3) :=
  desc (fun _ t => t) fun _ _ _ _ => rfl

@[simp]
theorem coord_mk (x : Φ) (t : stdSimplex ℝ (Fin 3)) : coord (mk σ x t) = t :=
  rfl

theorem continuous_coord : Continuous (coord : FlagSpace σ → _) :=
  continuous_desc _ fun _ => continuous_id

/-- The points of the triangles of a set `A` at which no coordinate vanishes that is positive
for `t` form an open set, when `A` contains with a triangle its neighbours across the sides
through `t`. -/
theorem isOpen_setOf_exists {A : Set Φ} {t : Fin 3 → ℝ}
    (hA : ∀ i, t i = 0 → ∀ x, σ i x ∈ A ↔ x ∈ A) :
    IsOpen {p : FlagSpace σ | ∃ x ∈ A, ∃ s : stdSimplex ℝ (Fin 3), (∀ i, t i ≠ 0 → s.1 i ≠ 0) ∧
      mk σ x s = p} := by
  rw [← isQuotientMap_mk.isOpen_preimage, isOpen_sigma_iff]
  intro x
  have : Sigma.mk x ⁻¹' ((fun p : Σ _ : Φ, stdSimplex ℝ (Fin 3) => mk σ p.1 p.2) ⁻¹'
      {p : FlagSpace σ | ∃ x ∈ A, ∃ s : stdSimplex ℝ (Fin 3), (∀ i, t i ≠ 0 → s.1 i ≠ 0) ∧
        mk σ x s = p}) =
      {s | x ∈ A ∧ ∀ i, t i ≠ 0 → s.1 i ≠ 0} := by
    ext s
    refine ⟨fun ⟨y, hy, s', hs', h⟩ => ?_, fun ⟨hx, hs⟩ => ⟨x, hx, s, hs, rfl⟩⟩
    obtain ⟨rfl, g, hg, rfl⟩ := mk_eq_mk.1 h
    refine ⟨?_, hs'⟩
    exact (apply_eq_of_mem_changes (f := (· ∈ A))
      (fun i hi z => propext (hA i (by_contra fun h => hs' i h hi) z)) hg y).mpr hy
  rw [this]
  by_cases hx : x ∈ A
  · simp only [hx, true_and]
    have : {s : stdSimplex ℝ (Fin 3) | ∀ i, t i ≠ 0 → s.1 i ≠ 0} =
        ⋂ i, {s : stdSimplex ℝ (Fin 3) | t i ≠ 0 → s.1 i ≠ 0} := by
      ext; simp
    rw [this]
    refine isOpen_iInter_of_finite fun i => ?_
    by_cases hi : t i = 0
    · simp [hi]
    · simp only [hi, ne_eq, not_false_eq_true, forall_const]
      exact isOpen_ne.preimage ((continuous_apply i).comp continuous_subtype_val)
  · simp [hx]

/-- The glued space is Hausdorff. -/
instance instT2Space : T2Space (FlagSpace σ) := by
  refine ⟨fun p q hpq => ?_⟩
  obtain ⟨x, t, rfl⟩ := exists_mk p
  obtain ⟨y, s, rfl⟩ := exists_mk q
  by_cases hts : t = s
  · subst hts
    let A : Φ → Set Φ := fun z => {w | ∃ g ∈ changes σ t.1, g z = w}
    have hA : ∀ z i, t.1 i = 0 → ∀ w, σ i w ∈ A z ↔ w ∈ A z := fun z i hi w => by
      have hm : σ i ∈ changes σ t.1 := Subgroup.subset_closure ⟨i, hi, rfl⟩
      exact ⟨fun ⟨g, hg, h⟩ => ⟨(σ i)⁻¹ * g, mul_mem (inv_mem hm) hg, by simp [h]⟩,
        fun ⟨g, hg, h⟩ => ⟨σ i * g, mul_mem hm hg, by simp [h]⟩⟩
    refine ⟨_, _, isOpen_setOf_exists (hA x), isOpen_setOf_exists (hA y),
      ⟨x, ⟨1, one_mem _, rfl⟩, t, fun _ h => h, rfl⟩,
      ⟨y, ⟨1, one_mem _, rfl⟩, t, fun _ h => h, rfl⟩, disjoint_left.2 ?_⟩
    rintro _ ⟨x', ⟨g, hg, rfl⟩, u, hu, rfl⟩ ⟨y', ⟨g', hg', rfl⟩, u', -, h⟩
    obtain ⟨rfl, k, hk, hk'⟩ := mk_eq_mk.1 h
    have hkt : k ∈ changes σ t.1 := Subgroup.closure_mono
      (image_mono fun i hi => by_contra fun h => hu i h hi) hk
    exact hpq (mk_eq_mk.2 ⟨rfl, g⁻¹ * (k * g'), mul_mem (inv_mem hg) (mul_mem hkt hg'), by
      simp [hk']⟩).symm
  · obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := t2_separation hts
    exact ⟨_, _, hU.preimage continuous_coord, hV.preimage continuous_coord, hx, hy,
      hUV.preimage _⟩

/-- Finitely many triangles make a compact space. -/
instance instCompactSpace [Finite Φ] : CompactSpace (FlagSpace σ) :=
  have : CompactSpace (stdSimplex ℝ (Fin 3)) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ..)
  Quotient.compactSpace

open scoped Classical in
/-- The sum of the coordinates of a point at the corners in a set `K` of corners, which contains
with a corner of a triangle the same corner of the neighbours that share it. -/
noncomputable def weight (K : Φ → Fin 3 → Prop) (hK : ∀ i j, j ≠ i → ∀ x, K (σ i x) j ↔ K x j) :
    FlagSpace σ → ℝ :=
  desc (fun x t => ∑ i, if K x i then t.1 i else 0) fun i x t h =>
    Finset.sum_congr rfl fun j _ => by
      by_cases hj : j = i
      · subst hj
        simp [h]
      · simp only [hK i j hj]

theorem continuous_weight {K : Φ → Fin 3 → Prop}
    (hK : ∀ i j, j ≠ i → ∀ x, K (σ i x) j ↔ K x j) : Continuous (weight K hK) := by
  classical
  refine continuous_desc _ fun x => continuous_finsetSum _ fun i _ => ?_
  split_ifs
  · exact (continuous_apply i).comp continuous_subtype_val
  · exact continuous_const

/-- Some coordinate does not vanish. -/
theorem exists_ne_zero (t : stdSimplex ℝ (Fin 3)) : ∃ i, t.1 i ≠ 0 := by
  by_contra! h
  simpa [h] using t.2.2

/-- A weighted sum of coordinates with positive weights is positive. -/
theorem sum_mul_pos {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) (t : stdSimplex ℝ (Fin 3)) :
    0 < ∑ i, w i * t.1 i := by
  obtain ⟨i, hi⟩ := exists_ne_zero t
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j).le (t.2.1 j))
    ⟨i, Finset.mem_univ i, mul_pos (hw i) ((t.2.1 i).lt_of_ne' hi)⟩

/-- The coordinates multiplied by positive weights and divided by their sum. -/
noncomputable def rescaleCoord (w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i) (t : stdSimplex ℝ (Fin 3)) :
    stdSimplex ℝ (Fin 3) :=
  ⟨fun i => w i * t.1 i / ∑ j, w j * t.1 j,
    fun i => div_nonneg (mul_nonneg (hw i).le (t.2.1 i)) (sum_mul_pos hw t).le, by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (sum_mul_pos hw t).ne'⟩

theorem continuous_rescaleCoord {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) :
    Continuous (rescaleCoord w hw) := by
  have h : ∀ i, Continuous fun t : stdSimplex ℝ (Fin 3) => t.1 i :=
    fun i => (continuous_apply i).comp continuous_subtype_val
  exact (continuous_pi fun i => (continuous_const.mul (h i)).div
    (continuous_finsetSum _ fun j _ => continuous_const.mul (h j))
    fun t => (sum_mul_pos hw t).ne').subtype_mk _

theorem rescaleCoord_rescaleCoord {w w' : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) (hw' : ∀ i, 0 < w' i)
    (h : ∀ i, w' i * w i = 1) (t : stdSimplex ℝ (Fin 3)) :
    rescaleCoord w' hw' (rescaleCoord w hw t) = t := by
  refine Subtype.ext (funext fun i => ?_)
  have hpos := sum_mul_pos hw t
  have key : ∀ i, w' i * (w i * t.1 i / ∑ j, w j * t.1 j) = t.1 i / ∑ j, w j * t.1 j := fun i => by
    rw [mul_div_assoc', ← mul_assoc, h, one_mul]
  show w' i * (w i * t.1 i / ∑ j, w j * t.1 j) /
    ∑ k, w' k * (w k * t.1 k / ∑ j, w j * t.1 j) = t.1 i
  have hsum : ∑ k, w' k * (w k * t.1 k / ∑ j, w j * t.1 j) = (∑ j, w j * t.1 j)⁻¹ := by
    rw [Finset.sum_congr rfl fun k _ => key k]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [show ∑ k, t.1 k = 1 from t.2.2, one_mul]
  rw [hsum, key, div_inv_eq_mul, div_mul_cancel₀ _ hpos.ne']

/-- Positive weights on the corners give a homeomorphism of the glued space. -/
noncomputable def rescale (w : Φ → Fin 3 → ℝ) (hw : ∀ x i, 0 < w x i)
    (h : ∀ i j, j ≠ i → ∀ x, w (σ i x) j = w x j) : FlagSpace σ ≃ₜ FlagSpace σ :=
  have key : ∀ (w : Φ → Fin 3 → ℝ) (hw : ∀ x i, 0 < w x i),
      (∀ i j, j ≠ i → ∀ x, w (σ i x) j = w x j) → ∀ i x (t : stdSimplex ℝ (Fin 3)), t.1 i = 0 →
        mk σ (σ i x) (rescaleCoord (w (σ i x)) (hw _) t) = mk σ x (rescaleCoord (w x) (hw _) t) :=
    fun w hw h i x t ht => by
      have h1 : ∀ j, w (σ i x) j * t.1 j = w x j * t.1 j := fun j => by
        by_cases hj : j = i
        · subst hj
          simp [ht]
        · rw [h i j hj]
      have h2 : rescaleCoord (w (σ i x)) (hw _) t = rescaleCoord (w x) (hw _) t :=
        Subtype.ext (funext fun j => by simp only [rescaleCoord, h1])
      rw [h2]
      exact mk_apply x (by simp [rescaleCoord, ht])
  have hw' : ∀ x i, 0 < (w x i)⁻¹ := fun x i => inv_pos.2 (hw x i)
  have h' : ∀ i j, j ≠ i → ∀ x, (w (σ i x) j)⁻¹ = (w x j)⁻¹ := fun i j hj x => by rw [h i j hj]
  { toFun := desc (fun x t => mk σ x (rescaleCoord (w x) (hw x) t)) (key w hw h)
    invFun := desc (fun x t => mk σ x (rescaleCoord (fun i => (w x i)⁻¹) (hw' x) t))
      (key _ hw' h')
    left_inv := fun p => by
      obtain ⟨x, t, rfl⟩ := exists_mk p
      simp only [desc_mk]
      rw [rescaleCoord_rescaleCoord _ _ fun i => inv_mul_cancel₀ (hw x i).ne']
    right_inv := fun p => by
      obtain ⟨x, t, rfl⟩ := exists_mk p
      simp only [desc_mk]
      rw [rescaleCoord_rescaleCoord _ _ fun i => mul_inv_cancel₀ (hw x i).ne']
    continuous_toFun := continuous_desc _ fun x =>
      (continuous_mk x).comp (continuous_rescaleCoord _)
    continuous_invFun := continuous_desc _ fun x =>
      (continuous_mk x).comp (continuous_rescaleCoord _) }

@[simp]
theorem rescale_mk {w : Φ → Fin 3 → ℝ} (hw : ∀ x i, 0 < w x i)
    (h : ∀ i j, j ≠ i → ∀ x, w (σ i x) j = w x j) (x : Φ) (t : stdSimplex ℝ (Fin 3)) :
    rescale w hw h (mk σ x t) = mk σ x (rescaleCoord (w x) (hw x) t) :=
  rfl

end FlagSpace
