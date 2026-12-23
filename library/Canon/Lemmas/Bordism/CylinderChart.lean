/-
Charts of a cylinder onto the bottom part of a collar domain.
-/
import Canon.Lemmas.Bordism.CylinderReparam
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Manifold.HalfLine

/-!
# Charts of the cylinder onto the bottom of a collar

Let `β` be a cylinder reparametrisation.  The cylinder `[0, 1] × X` over a manifold `X` has two
charts onto the part `{t ≤ 1} × X` of the collar domain `[0, ∞) × X`:

* `BordismB.cylinderChartDown β X`, which sends `(u, x)` to `(1 - β u, x)`: it turns the collar
  of the end `{0} × X` upside down and restores the collar of the end `{1} × X`;
* `BordismB.cylinderChartUp β X`, which sends `(u, x)` to `(β u, x)`: it restores the collar of
  the end `{0} × X` and turns the collar of the end `{1} × X` upside down.

Both are continuous and injective, and local diffeomorphisms off the end which they send to the
level `t = 1`.  Through them the cylinder fills the room made by squeezing a manifold along a
collar over `X` (`Canon.Lemmas.Manifold.CollarSqueeze`); this is how cylinders are units for the
gluing of bordisms, with or without corners.
-/

open scoped ContDiff Topology Manifold
open Set Function Manifold

noncomputable section

namespace BordismB

variable {β : ℝ → ℝ} {X : Type}

/-- The map from the cylinder `[0, 1] × X` to `[0, ∞) × X` which sends `(u, x)` to
`(1 - β u, x)`. -/
def cylinderChartDown (β : ℝ → ℝ) (X : Type) (w : Icc (0 : ℝ) 1 × X) :
    EuclideanHalfSpace 1 × X :=
  (halfLineMk (1 - β w.1), w.2)

/-- The map from the cylinder `[0, 1] × X` to `[0, ∞) × X` which sends `(u, x)` to
`(β u, x)`. -/
def cylinderChartUp (β : ℝ → ℝ) (X : Type) (w : Icc (0 : ℝ) 1 × X) : EuclideanHalfSpace 1 × X :=
  (halfLineMk (β w.1), w.2)

/-- The chart `(u, x) ↦ (1 - β u, x)` is continuous. -/
theorem continuous_cylinderChartDown [TopologicalSpace X] (hβ : IsCylinderReparam β) :
    Continuous (cylinderChartDown β X) :=
  (continuous_halfLineMk.comp (continuous_const.sub
    (hβ.contDiff.continuous.comp (continuous_subtype_val.comp continuous_fst)))).prodMk
      continuous_snd

/-- The chart `(u, x) ↦ (β u, x)` is continuous. -/
theorem continuous_cylinderChartUp [TopologicalSpace X] (hβ : IsCylinderReparam β) :
    Continuous (cylinderChartUp β X) :=
  (continuous_halfLineMk.comp
    (hβ.contDiff.continuous.comp (continuous_subtype_val.comp continuous_fst))).prodMk
      continuous_snd

/-- The chart `(u, x) ↦ (1 - β u, x)` is injective. -/
theorem injective_cylinderChartDown (hβ : IsCylinderReparam β) :
    Injective (cylinderChartDown β X) := by
  intro w w' h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have h3 := congrArg halfLineCoord h1
  rw [halfLineCoord_mk_of_nonneg (by linarith [hβ.le_one w.1.2.2]),
    halfLineCoord_mk_of_nonneg (by linarith [hβ.le_one w'.1.2.2])] at h3
  exact Prod.ext (Subtype.ext (hβ.strictMono.injective (by linarith))) h2

/-- The chart `(u, x) ↦ (β u, x)` is injective. -/
theorem injective_cylinderChartUp (hβ : IsCylinderReparam β) :
    Injective (cylinderChartUp β X) := by
  intro w w' h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have h3 := congrArg halfLineCoord h1
  rw [halfLineCoord_mk_of_nonneg (hβ.nonneg w.1.2.1),
    halfLineCoord_mk_of_nonneg (hβ.nonneg w'.1.2.1)] at h3
  exact Prod.ext (Subtype.ext (hβ.strictMono.injective h3)) h2

/-- The image of the chart `(u, x) ↦ (1 - β u, x)` is the part `{t ≤ 1} × X` of `[0, ∞) × X`. -/
theorem range_cylinderChartDown (hβ : IsCylinderReparam β) :
    range (cylinderChartDown β X) = {q | halfLineCoord q.1 ≤ 1} := by
  ext q
  constructor
  · rintro ⟨w, rfl⟩
    change halfLineCoord (halfLineMk (1 - β w.1)) ≤ 1
    rw [halfLineCoord_mk_of_nonneg (by linarith [hβ.le_one w.1.2.2])]
    linarith [hβ.nonneg w.1.2.1]
  · intro hq
    have hq' : halfLineCoord q.1 ≤ 1 := hq
    obtain ⟨u, hu, hβu⟩ := hβ.exists_eq (s := 1 - halfLineCoord q.1)
      ⟨by linarith, by linarith [halfLineCoord_nonneg q.1]⟩
    refine ⟨(⟨u, hu⟩, q.2), Prod.ext ?_ rfl⟩
    change halfLineMk (1 - β u) = q.1
    rw [hβu, sub_sub_cancel, halfLineMk_coord]

/-- The image of the chart `(u, x) ↦ (β u, x)` is the part `{t ≤ 1} × X` of `[0, ∞) × X`. -/
theorem range_cylinderChartUp (hβ : IsCylinderReparam β) :
    range (cylinderChartUp β X) = {q | halfLineCoord q.1 ≤ 1} := by
  ext q
  constructor
  · rintro ⟨w, rfl⟩
    change halfLineCoord (halfLineMk (β w.1)) ≤ 1
    rw [halfLineCoord_mk_of_nonneg (hβ.nonneg w.1.2.1)]
    exact hβ.le_one w.1.2.2
  · intro hq
    have hq' : halfLineCoord q.1 ≤ 1 := hq
    obtain ⟨u, hu, hβu⟩ := hβ.exists_eq (s := halfLineCoord q.1) ⟨halfLineCoord_nonneg _, hq'⟩
    refine ⟨(⟨u, hu⟩, q.2), Prod.ext ?_ rfl⟩
    change halfLineMk (β u) = q.1
    rw [hβu, halfLineMk_coord]

/-- The chart `(u, x) ↦ (1 - β u, x)` turns the collar of the end `{0} × X` upside down: it
sends the collar point with coordinates `(s, x)`, `s` small, to `(1 - s, x)`. -/
theorem cylinderChartDown_cylinderInCollar (hβ : IsCylinderReparam β) {s : ℝ} (hs : 0 ≤ s)
    (hs' : s ≤ 1 / 14) (x : X) :
    cylinderChartDown β X (cylinderInCollar X (halfLineMk s, x)) = (halfLineMk (1 - s), x) := by
  refine Prod.ext ?_ rfl
  change halfLineMk (1 - β ((cylinderInCollar X (halfLineMk s, x)).1 : ℝ)) = halfLineMk (1 - s)
  rw [cylinderInCollar_fst]
  change halfLineMk (1 - β (collarProfile (halfLineCoord (halfLineMk s)))) = _
  rw [halfLineCoord_mk_of_nonneg hs, hβ.apply_collarProfile hs hs']

/-- The chart `(u, x) ↦ (1 - β u, x)` restores the collar of the end `{1} × X` near that end. -/
theorem cylinderChartDown_cylinderOutCollar (hβ : IsCylinderReparam β)
    (p : EuclideanHalfSpace 1 × X) (hp : halfLineCoord p.1 ≤ 1 / 14) :
    cylinderChartDown β X (cylinderOutCollar X p) = p := by
  refine Prod.ext ?_ rfl
  change halfLineMk (1 - β ((cylinderOutCollar X p).1 : ℝ)) = p.1
  rw [cylinderOutCollar_fst, hβ.apply_one_sub_collarProfile (halfLineCoord_nonneg _) hp,
    sub_sub_cancel, halfLineMk_coord]

/-- The chart `(u, x) ↦ (β u, x)` turns the collar of the end `{1} × X` upside down: it sends
the collar point with coordinates `(s, x)`, `s` small, to `(1 - s, x)`. -/
theorem cylinderChartUp_cylinderOutCollar (hβ : IsCylinderReparam β) {s : ℝ} (hs : 0 ≤ s)
    (hs' : s ≤ 1 / 14) (x : X) :
    cylinderChartUp β X (cylinderOutCollar X (halfLineMk s, x)) = (halfLineMk (1 - s), x) := by
  refine Prod.ext ?_ rfl
  change halfLineMk (β ((cylinderOutCollar X (halfLineMk s, x)).1 : ℝ)) = halfLineMk (1 - s)
  rw [cylinderOutCollar_fst]
  change halfLineMk (β (1 - collarProfile (halfLineCoord (halfLineMk s)))) = _
  rw [halfLineCoord_mk_of_nonneg hs, hβ.apply_one_sub_collarProfile hs hs']

/-- The chart `(u, x) ↦ (β u, x)` restores the collar of the end `{0} × X` near that end. -/
theorem cylinderChartUp_cylinderInCollar (hβ : IsCylinderReparam β)
    (p : EuclideanHalfSpace 1 × X) (hp : halfLineCoord p.1 ≤ 1 / 14) :
    cylinderChartUp β X (cylinderInCollar X p) = p := by
  refine Prod.ext ?_ rfl
  change halfLineMk (β ((cylinderInCollar X p).1 : ℝ)) = p.1
  rw [cylinderInCollar_fst, hβ.apply_collarProfile (halfLineCoord_nonneg _) hp, halfLineMk_coord]

/-- The chart `(u, x) ↦ (1 - β u, x)` sends a point below the level `t = 1` exactly when the
point is off the end `{0} × X`. -/
theorem halfLineCoord_cylinderChartDown_lt_one_iff (hβ : IsCylinderReparam β)
    (w : Icc (0 : ℝ) 1 × X) :
    halfLineCoord (cylinderChartDown β X w).1 < 1 ↔ 0 < (w.1 : ℝ) := by
  change halfLineCoord (halfLineMk (1 - β w.1)) < 1 ↔ _
  rw [halfLineCoord_mk_of_nonneg (by linarith [hβ.le_one w.1.2.2]), sub_lt_self_iff]
  have h := hβ.strictMono.lt_iff_lt (a := 0) (b := (w.1 : ℝ))
  rwa [hβ.apply_zero] at h

/-- The chart `(u, x) ↦ (β u, x)` sends a point below the level `t = 1` exactly when the point
is off the end `{1} × X`. -/
theorem halfLineCoord_cylinderChartUp_lt_one_iff (hβ : IsCylinderReparam β)
    (w : Icc (0 : ℝ) 1 × X) :
    halfLineCoord (cylinderChartUp β X w).1 < 1 ↔ (w.1 : ℝ) < 1 := by
  change halfLineCoord (halfLineMk (β w.1)) < 1 ↔ _
  rw [halfLineCoord_mk_of_nonneg (hβ.nonneg w.1.2.1)]
  have h := hβ.strictMono.lt_iff_lt (a := (w.1 : ℝ)) (b := 1)
  rwa [hβ.apply_one] at h

section Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace X] [ChartedSpace H X]

/-- The chart `(u, x) ↦ (1 - β u, x)` is a local diffeomorphism off the end `{0} × X`. -/
theorem isLocalDiffeomorphAt_cylinderChartDown (hβ : IsCylinderReparam β)
    {w : Icc (0 : ℝ) 1 × X} (hw : 0 < (w.1 : ℝ)) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ (cylinderChartDown β X) w :=
  hβ.isLocalDiffeomorphAt_prod_one_sub hw

/-- The chart `(u, x) ↦ (β u, x)` is a local diffeomorphism off the end `{1} × X`. -/
theorem isLocalDiffeomorphAt_cylinderChartUp (hβ : IsCylinderReparam β)
    {w : Icc (0 : ℝ) 1 × X} (hw : (w.1 : ℝ) < 1) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ (cylinderChartUp β X) w :=
  hβ.isLocalDiffeomorphAt_prod hw

end Smooth

end BordismB
