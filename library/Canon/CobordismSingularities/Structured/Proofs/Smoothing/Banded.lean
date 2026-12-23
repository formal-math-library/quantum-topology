import Canon.CobordismSingularities.Structured.Proofs.Smoothing.FieldDefect

/-!
# Banded families of strata

The strata of a manifold with singularities, the cone neighbourhoods removed and each stratum
doubled along its corners, sit in one vector space with a scalar product.  The stratum of each
codimension uses its own coordinates, given by an orthogonal projection; in a band about the
hyperplane of a radial coordinate it is a product with the radial line, and the projection to the
coordinates of the deeper stratum carries it submersively into that stratum.  The width of the bands
is a positive function constant along the radial lines and the projections; a family over an open
set of parameters, compact over its compact sets, is banded with a width depending on the parameter.

## Main definitions

* `CobordismSingularities.StrataSmoothing.StrataCoords E k`: projections and radial directions.
* `StrataCoords.flip`, `StrataCoords.slide`: reflections and moves of radial coordinates.
* `StrataCoords.IsWidthOn`, `StrataCoords.IsBandedStrata`, `StrataCoords.IsBanded`: widths of
  bands, strata with bands, and banded families.
* `StrataCoords.IsBandedField`, `StrataCoords.IsBandedDefect`: fields of projections and defects
  compatible with the bands.
-/

open Set Filter HigherBord Canon.Bordism
open scoped ContDiff Topology

namespace CobordismSingularities.StrataSmoothing

/-- The coordinates of strata of codimensions `0, …, k`: a scalar product, orthogonal projections
onto the coordinates of the strata, each containing those of the deeper ones, and for the
codimension `i + 1` a unit radial direction in the coordinates of the strata `0, …, i` alone. -/
structure StrataCoords (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) where
  /-- The scalar product. -/
  form : E →L[ℝ] E →L[ℝ] ℝ
  form_pos : ∀ v, v ≠ 0 → 0 < form v v
  form_symm : ∀ u v, form u v = form v u
  /-- The projection onto the coordinates of the stratum of codimension `j`. -/
  proj : Fin (k + 1) → E →L[ℝ] E
  /-- The radial direction of codimension `i + 1`. -/
  dir : Fin k → E
  proj_comp : ∀ {j i : Fin (k + 1)}, j ≤ i → (proj i).comp (proj j) = proj i ∧
    (proj j).comp (proj i) = proj i
  proj_symm : ∀ j u v, form (proj j u) v = form u (proj j v)
  form_dir : ∀ i i', form (dir i) (dir i') = if i = i' then 1 else 0
  proj_dir : ∀ (j : Fin (k + 1)) (i : Fin k),
    proj j (dir i) = if j ≤ i.castSucc then dir i else 0

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

namespace StrataCoords

variable (B : StrataCoords E k)

/-- The radial coordinate of codimension `i + 1`. -/
noncomputable def radial (i : Fin k) : E →L[ℝ] ℝ :=
  B.form (B.dir i)

/-- The reflection in the hyperplane of the radial coordinate of codimension `i + 1`. -/
noncomputable def flip (i : Fin k) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (2 : ℝ) • (B.radial i).smulRight (B.dir i)

/-- The point with the radial coordinate of codimension `i + 1` moved to `a`. -/
noncomputable def slide (i : Fin k) (a : ℝ) (e : E) : E :=
  e + (a - B.radial i e) • B.dir i

/-- The radial coordinates of a radial direction. -/
theorem radial_dir (i i' : Fin k) : B.radial i (B.dir i') = if i = i' then 1 else 0 :=
  B.form_dir i i'

/-- The projection of a stratum keeps the radial coordinates in its coordinates and kills the
others. -/
theorem radial_proj (j : Fin (k + 1)) (i : Fin k) (v : E) :
    B.radial i (B.proj j v) = if j ≤ i.castSucc then B.radial i v else 0 := by
  show B.form (B.dir i) (B.proj j v) = _
  rw [← B.proj_symm, B.proj_dir]
  split_ifs <;> simp [radial]

/-- The moved radial coordinate. -/
theorem radial_slide (i i' : Fin k) (a : ℝ) (e : E) :
    B.radial i' (B.slide i a e) = if i' = i then a else B.radial i' e := by
  rw [slide, map_add, map_smul, B.radial_dir]
  split_ifs with h
  · subst h
    simp
  · simp

/-- A reflection in coordinates. -/
theorem flip_apply (i : Fin k) (v : E) :
    B.flip i v = v - (2 * B.radial i v) • B.dir i := by
  simp [flip, smul_smul]

/-- A reflection is an involution. -/
theorem flip_flip (i : Fin k) (v : E) : B.flip i (B.flip i v) = v := by
  simp only [B.flip_apply, map_sub, map_smul, B.radial_dir, if_true, smul_eq_mul, mul_one]
  module

/-- The reflections keep the scalar product. -/
theorem form_flip (i : Fin k) (u v : E) : B.form (B.flip i u) (B.flip i v) = B.form u v := by
  have h1 : ∀ w, B.form w (B.dir i) = B.radial i w := fun w ↦ B.form_symm _ _
  simp only [B.flip_apply, map_sub, map_smul, sub_apply,
    smul_apply, smul_eq_mul, h1, B.radial_dir, if_true]
  rw [show B.form (B.dir i) v = B.radial i v from rfl]
  ring

/-- The reflections commute with the projections. -/
theorem proj_flip (j : Fin (k + 1)) (i : Fin k) (v : E) :
    B.proj j (B.flip i v) = B.flip i (B.proj j v) := by
  simp only [B.flip_apply, map_sub, map_smul, B.proj_dir, B.radial_proj]
  split_ifs <;> simp

/-- The tangent space of a member of a family at a point. -/
abbrev tangent (S : Set (E × P)) (q : E × P) : Submodule ℝ E :=
  Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1)

variable [FiniteDimensional ℝ E] [TopologicalSpace P]

/-- A width of bands on an open set of the space times the parameters: positive, smooth along
fibres and constant along the radial lines and the projections, which keep the set. -/
structure IsWidthOn (D : Set (E × P)) (w : E × P → ℝ) : Prop where
  isOpen : IsOpen D
  smooth : IsSmoothAlongFibres w D
  pos : ∀ q ∈ D, 0 < w q
  proj : ∀ j, ∀ q ∈ D, (B.proj j q.1, q.2) ∈ D ∧ w (B.proj j q.1, q.2) = w q
  slide : ∀ (i : Fin k) (a : ℝ), ∀ q ∈ D,
    (B.slide i a q.1, q.2) ∈ D ∧ w (B.slide i a q.1, q.2) = w q

/-- Strata with bands of width `w` in `D`: doubles in their coordinates, symmetric under the
reflections, which within the width of a band are products with the radial line over the deeper
stratum, into which the projection maps them submersively. -/
structure IsBandedStrata (d : Fin (k + 1) → ℕ) (S : Fin (k + 1) → Set (E × P)) (D : Set (E × P))
    (w : E × P → ℝ) : Prop where
  dom : ∀ j, ∀ q ∈ S j, q ∈ D
  submanifold : ∀ j, IsFibrewiseSubmanifold (d j) (S j)
  support : ∀ j, ∀ q ∈ S j, B.proj j q.1 = q.1
  flip_mem : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q ∈ S j,
    (B.flip i q.1, q.2) ∈ S j
  proj_mem : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q ∈ S j,
    |B.radial i q.1| < w q → (B.proj i.succ q.1, q.2) ∈ S i.succ
  slide_mem : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q ∈ S j,
    |B.radial i q.1| < w q → ∀ a : ℝ, |a| < w q → (B.slide i a q.1, q.2) ∈ S j
  submersive : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q ∈ S j,
    |B.radial i q.1| < w q →
      (tangent (S j) q).map (B.proj i.succ).toLinearMap =
        tangent (S i.succ) (B.proj i.succ q.1, q.2)

/-- A banded family of strata: strata with bands whose width depends on the parameter alone,
compact over the compact subsets of the open set of parameters. -/
structure IsBanded (d : Fin (k + 1) → ℕ) (S : Fin (k + 1) → Set (E × P)) (D : Set P)
    (ε : P → ℝ) : Prop
    extends B.IsBandedStrata d S (Prod.snd ⁻¹' D) fun q ↦ ε q.2 where
  isOpen_dom : IsOpen D
  continuous_width : ContinuousOn ε D
  width_pos : ∀ s ∈ D, 0 < ε s
  compact : ∀ (j) (K : Set P), K ⊆ D → IsCompact K → IsCompact (S j ∩ Prod.snd ⁻¹' K)

variable {B}

omit [FiniteDimensional ℝ E] in
/-- A width is constant under the reflections. -/
theorem IsWidthOn.flip {D : Set (E × P)} {w : E × P → ℝ} (h : B.IsWidthOn D w) (i : Fin k)
    {q : E × P} (hq : q ∈ D) : (B.flip i q.1, q.2) ∈ D ∧ w (B.flip i q.1, q.2) = w q := by
  have he : B.flip i q.1 = B.slide i (-B.radial i q.1) q.1 := by
    rw [B.flip_apply, StrataCoords.slide]
    module
  rw [he]
  exact h.slide i _ q hq

omit [FiniteDimensional ℝ E] in
/-- A positive multiple of a width is a width. -/
theorem IsWidthOn.const_mul {D : Set (E × P)} {w : E × P → ℝ} (h : B.IsWidthOn D w) {c : ℝ}
    (hc : 0 < c) : B.IsWidthOn D fun q ↦ c * w q where
  isOpen := h.isOpen
  smooth := (h.smooth.comp_left (c • ContinuousLinearMap.id ℝ ℝ)).congr h.isOpen fun _ _ ↦ rfl
  pos q hq := mul_pos hc (h.pos q hq)
  proj j q hq := ⟨(h.proj j q hq).1, congrArg (c * ·) (h.proj j q hq).2⟩
  slide i a q hq := ⟨(h.slide i a q hq).1, congrArg (c * ·) (h.slide i a q hq).2⟩

/-- The width of a banded family is a width. -/
theorem IsBanded.isWidthOn {d : Fin (k + 1) → ℕ} {S : Fin (k + 1) → Set (E × P)} {D : Set P}
    {ε : P → ℝ} (h : B.IsBanded d S D ε) :
    B.IsWidthOn (Prod.snd ⁻¹' D) fun q ↦ ε q.2 where
  isOpen := h.isOpen_dom.preimage continuous_snd
  smooth := by
    refine ⟨fun q _ ↦ contDiffAt_const (c := ε q.2), fun m ↦ ?_⟩
    rcases m with _ | m
    · simp only [iteratedFDeriv_zero_eq_comp]
      exact (continuousMultilinearCurryFin0 ℝ E ℝ).symm.continuous.comp_continuousOn
        (h.continuous_width.comp continuousOn_snd fun _ hq ↦ hq)
    · exact (continuousOn_const (c := (0 : E [×m + 1]→L[ℝ] ℝ))).congr fun q _ ↦
        congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m) (ε q.2)) q.1
  pos q hq := h.width_pos _ hq
  proj _ _ hq := ⟨hq, rfl⟩
  slide _ _ _ hq := ⟨hq, rfl⟩

variable (B) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The reparametrisations in `Γ` are smooth, and along them the family and its width are. -/
def IsSmoothAlong (d : Fin (k + 1) → ℕ) (S : Fin (k + 1) → Set (E × V)) (D : Set (E × V))
    (w : E × V → ℝ) (Γ : Set (V → V)) : Prop :=
  ∀ ψ ∈ Γ, ContDiff ℝ ∞ ψ ∧
    ContDiffOn ℝ ∞ (fun x : E × V ↦ w (x.1, ψ x.2)) ((fun x : E × V ↦ (x.1, ψ x.2)) ⁻¹' D) ∧
    ∀ j, IsSmoothFamilyOn (d j) ((fun x : E × V ↦ (x.1, ψ x.2)) ⁻¹' S j) univ

/-- Fields of projections along the strata with their supports and symmetries, in the bands of
width `w` constant along the radial lines, without radial component, and over the fields of the
deeper strata. -/
structure IsBandedField (Γ : Set (V → V)) (S : Fin (k + 1) → Set (E × V)) (w : E × V → ℝ)
    (C : Fin (k + 1) → E × V → E →L[ℝ] E) (W : Fin (k + 1) → Set (E × V)) : Prop where
  field : ∀ j, IsProjectionField Γ (S j) (C j) (W j)
  support : ∀ j, ∀ q ∈ S j, ∀ v, C j q (v - B.proj j v) = v - B.proj j v ∧
    B.proj j (C j q (B.proj j v)) = C j q (B.proj j v)
  flip : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q ∈ S j, ∀ v,
    C j (B.flip i q.1, q.2) (B.flip i v) = B.flip i (C j q v)
  radial_eq_zero : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q ∈ S j,
    |B.radial i q.1| < w q → ∀ v, B.radial i (C j q v) = 0
  slide : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q ∈ S j,
    |B.radial i q.1| < w q → ∀ a : ℝ, |a| < w q → C j (B.slide i a q.1, q.2) = C j q
  proj : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q ∈ S j,
    |B.radial i q.1| < w q → ∀ v,
      B.proj i.succ (C j q v) = C i.succ (B.proj i.succ q.1, q.2) (B.proj i.succ v)

/-- Defects of the strata which have their supports and symmetries and, within the width `w` of a
band, are constant along the radial lines, without radial component, and over the defects of the
deeper strata. -/
structure IsBandedDefect (Γ : Set (V → V)) (S : Fin (k + 1) → Set (E × V)) (w : E × V → ℝ)
    (g : Fin (k + 1) → E × V → E) (W : Fin (k + 1) → Set (E × V)) : Prop where
  isOpen : ∀ j, IsOpen (W j)
  subset : ∀ j, S j ⊆ W j
  controlled : ∀ j, IsControlled Γ (g j) (W j)
  eq_zero : ∀ j, ∀ q ∈ S j, g j q = 0
  foot_mem : ∀ j, ∀ q ∈ W j, (q.1 - g j q, q.2) ∈ S j
  idem : ∀ j, ∀ q ∈ S j, IsIdempotentElem (fibreDeriv (g j) q)
  ker_eq : ∀ j, ∀ q ∈ S j,
    LinearMap.ker (fibreDeriv (g j) q).toLinearMap = tangent (S j) q
  support : ∀ j, ∀ q ∈ W j, (B.proj j q.1, q.2) ∈ W j →
    g j q = g j (B.proj j q.1, q.2) + (q.1 - B.proj j q.1)
  flip : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q ∈ W j,
    (B.flip i q.1, q.2) ∈ W j → g j (B.flip i q.1, q.2) = B.flip i (g j q)
  radial_eq_zero : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q ∈ W j,
    |B.radial i q.1| < w q → B.radial i (g j q) = 0
  slide : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q ∈ W j,
    |B.radial i q.1| < w q → ∀ a : ℝ, |a| < w q → (B.slide i a q.1, q.2) ∈ W j →
      g j (B.slide i a q.1, q.2) = g j q
  proj : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q ∈ W j,
    |B.radial i q.1| < w q → (B.proj i.succ q.1, q.2) ∈ W i.succ →
      B.proj i.succ (g j q) = g i.succ (B.proj i.succ q.1, q.2)

end StrataCoords

end CobordismSingularities.StrataSmoothing
