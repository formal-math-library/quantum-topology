/-
Links in a thickened manifold swept by moving points.
-/
import Canon.Lemmas.Clasper.Link
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Path
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Links swept by moving points

A family of `n` points of a manifold `S` that move smoothly with the time `t ∈ [0, 1]`, stay in
the interior of `S` and never collide sweeps out `n` arcs `t ↦ (p i t, t)` in the thickened
manifold `S × [0, 1]`.  These arcs form a link, `Clasper.ofPaths`, a braid in the thickened
manifold.

The file also contains the two changes of time `t ↦ 2t` and `t ↦ 2t - 1` used to run two such
families one after the other, and their relation with the concatenation of paths, and the link
`Clasper.ofCurves` traced in a thickened normed space by curves whose height need not be the
time.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

/-- The link without arcs and without circles; its pattern `P` has no end points. -/
def emptyLink (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {P : Fin 0 × Bool → M} : Link I M P 0 where
  toLink := Link.noCircles
  arc i := i.elim0
  arc_zero' i := i.elim0
  arc_one' i := i.elim0
  arc_contMDiff' i := i.elim0
  arc_mfderiv_ne_zero' i := i.elim0
  arc_injective' i := i.elim0
  arc_ne_circle' i := i.elim0
  arc_mem_boundary_iff' i := i.elim0
  arc_transverse' i := i.elim0
  circle_mem_interior' j := j.elim0

/-- The height of a point of a thickened space `S × [0, 1]`, as a real number. -/
def height {S : Type*} (p : S × unitInterval) : ℝ := p.2

/-- The height is a smooth function on the thickened space. -/
theorem contMDiff_height :
    ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ (height (S := S)) :=
  contMDiff_subtypeVal_Icc.comp contMDiff_snd

/-- A smooth map of the interval whose composite with a differentiable real function has
non-zero differential has non-zero differential. -/
theorem mfderiv_ne_zero_of_comp {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {f : unitInterval → M} {g : M → ℝ} {t : unitInterval}
    (hf : MDifferentiableAt (𝓡∂ 1) I f t) (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g (f t))
    (h : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (g ∘ f) t ≠ 0) : mfderiv (𝓡∂ 1) I f t ≠ 0 := by
  intro h0
  apply h
  rw [mfderiv_comp t hg hf, h0]
  exact ContinuousLinearMap.comp_zero _

/-- The differential of the inclusion of the interval `[0, 1]` into the line vanishes nowhere. -/
theorem mfderiv_subtypeVal_ne_zero (t : unitInterval) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) t ≠ 0 := by
  intro h0
  have h1 := mfderiv_subtypeVal_Icc_one (x := (0 : ℝ)) (y := 1) t
  rw [h0] at h1
  exact zero_ne_one (α := ℝ) h1

/-- A curve in a thickened space whose height at the time `t` is `t` has non-zero differential. -/
theorem mfderiv_ne_zero_of_height {f : unitInterval → S × unitInterval}
    (hf : ContMDiff (𝓡∂ 1) (I.prod (𝓡∂ 1)) ∞ f) (hh : ∀ t, height (f t) = t)
    (t : unitInterval) : mfderiv (𝓡∂ 1) (I.prod (𝓡∂ 1)) f t ≠ 0 := by
  refine mfderiv_ne_zero_of_comp (hf.mdifferentiableAt (by simp))
    ((contMDiff_height (I := I) (S := S)).mdifferentiableAt (by simp)) ?_
  have h1 : height ∘ f = (Subtype.val : unitInterval → ℝ) := funext hh
  rw [h1]
  exact mfderiv_subtypeVal_ne_zero t

/-- A point of the interval `[0, 1]` lies on its boundary exactly when it is `0` or `1`. -/
theorem mem_boundary_unitInterval_iff (t : unitInterval) :
    t ∈ (𝓡∂ 1).boundary unitInterval ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
  rw [show (𝓡∂ 1).boundary unitInterval = {⊥, ⊤} from boundary_Icc]
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (h | h)
    · left; exact congrArg Subtype.val h
    · right; exact congrArg Subtype.val h
  · rintro (h | h)
    · left; exact Subtype.ext h
    · right; exact Subtype.ext h

/-- The function `(y, s) ↦ ρ y * (s * (1 - s))` on a thickened space, used to measure the
distance to the boundary near the bottom and the top. -/
def edgeFunction (ρ : S → ℝ) (q : S × unitInterval) : ℝ := ρ q.1 * (height q * (1 - height q))

theorem contMDiff_edgeFunction {ρ : S → ℝ} (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ) :
    ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ (edgeFunction (S := S) ρ) := by
  have h1 : ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ fun q : S × unitInterval => ρ q.1 :=
    hρ.comp contMDiff_fst
  have h2 : ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      fun q : S × unitInterval => height q * (1 - height q) :=
    (contMDiff_height (I := I) (S := S)).mul (contMDiff_const.sub (contMDiff_height (I := I)))
  exact h1.mul h2

theorem edgeFunction_eq_zero_of_mem_boundary {ρ : S → ℝ} (hρ : ∀ y ∈ I.boundary S, ρ y = 0)
    {q : S × unitInterval} (hq : q ∈ (I.prod (𝓡∂ 1)).boundary (S × unitInterval)) :
    edgeFunction ρ q = 0 := by
  rw [ModelWithCorners.boundary_prod] at hq
  rcases hq with hq | hq
  · rcases (mem_boundary_unitInterval_iff q.2).1 hq.2 with h | h
    · simp [edgeFunction, height, h]
    · simp [edgeFunction, height, h]
  · simp [edgeFunction, hρ q.1 hq.1]

/-- Along a curve `t ↦ (p t, t)` the function `edgeFunction ρ` has non-zero derivative at the two
end points of the interval, provided `ρ` does not vanish at the end points of the path `p`. -/
theorem mfderiv_edgeFunction_ne_zero {ρ : S → ℝ} (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    {p : unitInterval → S} (hp : ContMDiff (𝓡∂ 1) I ∞ p) (t : unitInterval)
    (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) (h : ρ (p t) ≠ 0) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s => edgeFunction ρ (p s, s)) t ≠ 0 := by
  have hu : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s => ρ (p s)) t :=
    (hρ.comp hp).mdifferentiableAt (by simp)
  have hV : HasDerivAt (fun r : ℝ => r * (1 - r)) (1 - 2 * (t : ℝ)) (t : ℝ) := by
    have h1 : HasDerivAt (fun r : ℝ => r * (1 - r)) (1 * (1 - (t : ℝ)) + (t : ℝ) * (0 - 1))
        (t : ℝ) :=
      (hasDerivAt_id' (t : ℝ)).mul ((hasDerivAt_const (t : ℝ) (1 : ℝ)).sub
        (hasDerivAt_id' (t : ℝ)))
    have h2 : (1 * (1 - (t : ℝ)) + (t : ℝ) * (0 - 1)) = 1 - 2 * (t : ℝ) := by ring
    rwa [h2] at h1
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) t :=
    (contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiableAt (by simp)
  have hv : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s : unitInterval => (s : ℝ) * (1 - (s : ℝ))) t
      ((fderiv ℝ (fun r : ℝ => r * (1 - r)) (t : ℝ)).comp
        (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) t)) :=
    HasMFDerivAt.comp t hV.differentiableAt.hasFDerivAt.hasMFDerivAt hval.hasMFDerivAt
  have hmul := hu.hasMFDerivAt.mul hv
  have hfun : (fun s : unitInterval => edgeFunction ρ (p s, s)) =
      (fun s => ρ (p s)) * (fun s : unitInterval => (s : ℝ) * (1 - (s : ℝ))) := rfl
  rw [hfun, hmul.mfderiv]
  intro h0
  have h1 := congrArg (fun φ : TangentSpace (𝓡∂ 1) t →L[ℝ] ℝ => φ 1) h0
  have h1' : ρ (p t) * (fderiv ℝ (fun r : ℝ => r * (1 - r)) (t : ℝ)
      (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) t 1)) +
      ((t : ℝ) * (1 - (t : ℝ))) *
        (show ℝ from mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s => ρ (p s)) t 1) = 0 := h1
  have h2 : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) t 1 = (1 : ℝ) :=
    mfderiv_subtypeVal_Icc_one t
  have h3 : fderiv ℝ (fun r : ℝ => r * (1 - r)) (t : ℝ) 1 = 1 - 2 * (t : ℝ) := by
    rw [hV.hasFDerivAt.fderiv]; simp
  have hz : (t : ℝ) * (1 - (t : ℝ)) = 0 := by rcases ht with h | h <;> simp [h]
  rw [h2, h3, hz, zero_mul, add_zero] at h1'
  rcases ht with ht | ht
  · rw [ht] at h1'; simp at h1'; exact h h1'
  · rw [ht] at h1'; norm_num at h1'; exact h h1'


/-- The link of `n` arcs in the thickened space `S × [0, 1]` swept by `n` moving points of `S`:
the `i`-th arc is `t ↦ (p i t, t)`.  The points move smoothly, stay in the interior of `S` and
never collide.  The last hypothesis provides, for each `i`, a smooth function on `S` that vanishes
on the boundary of `S` but not at the two end points of the `i`-th path; it is used to see that
the arcs are not tangent to the boundary of the thickened space, and holds with `ρ = 1` when `S`
has no boundary. -/
def ofPaths [IsManifold I ∞ S] [T2Space S]
    (p : Fin n → unitInterval → S) (hp : ∀ i, ContMDiff (𝓡∂ 1) I ∞ (p i))
    (hne : ∀ i j t, p i t = p j t → i = j) (hint : ∀ i t, p i t ∈ I.interior S)
    (hρ : ∀ i, ∃ ρ : S → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ y ∈ I.boundary S, ρ y = 0) ∧
      ρ (p i 0) ≠ 0 ∧ ρ (p i 1) ≠ 0) :
    Link (I.prod (𝓡∂ 1)) (S × unitInterval)
      (fun e : Fin n × Bool => (p e.1 (if e.2 then (1 : unitInterval) else 0),
        if e.2 then (1 : unitInterval) else 0)) 0 where
  toLink := Link.noCircles
  arc i t := (p i t, t)
  arc_zero' _ := rfl
  arc_one' _ := rfl
  arc_contMDiff' i := (hp i).prodMk contMDiff_id
  arc_mfderiv_ne_zero' i t :=
    mfderiv_ne_zero_of_height ((hp i).prodMk contMDiff_id) (fun _ => rfl) t
  arc_injective' i i' t t' h := by
    obtain rfl : t = t' := congrArg Prod.snd h
    exact ⟨hne i i' t (congrArg Prod.fst h), rfl⟩
  arc_ne_circle' i t j := j.elim0
  arc_mem_boundary_iff' i t := by
    rw [ModelWithCorners.boundary_prod]
    have hxi : p i t ∉ I.boundary S := by
      rw [← ModelWithCorners.compl_interior]
      exact fun h => h (hint i t)
    constructor
    · rintro (h | h)
      · exact (mem_boundary_unitInterval_iff t).1 h.2
      · exact absurd h.1 hxi
    · intro h
      exact Or.inl ⟨mem_univ _, (mem_boundary_unitInterval_iff t).2 h⟩
  arc_transverse' i t ht := by
    obtain ⟨ρ, hρ, hρ0, h0, h1⟩ := hρ i
    refine ⟨edgeFunction ρ, contMDiff_edgeFunction hρ,
      fun q hq => edgeFunction_eq_zero_of_mem_boundary hρ0 hq,
      mfderiv_edgeFunction_ne_zero hρ (hp i) t ht ?_⟩
    rcases ht with ht | ht
    · have : t = 0 := Subtype.ext ht
      rw [this]; exact h0
    · have : t = 1 := Subtype.ext ht
      rw [this]; exact h1
  circle_mem_interior' j := j.elim0

variable (p : Fin n → unitInterval → S) (hp : ∀ i, ContMDiff (𝓡∂ 1) I ∞ (p i))
  (hne : ∀ i j t, p i t = p j t → i = j) (hint : ∀ i t, p i t ∈ I.interior S)
  (hρ : ∀ i, ∃ ρ : S → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ y ∈ I.boundary S, ρ y = 0) ∧
    ρ (p i 0) ≠ 0 ∧ ρ (p i 1) ≠ 0)

/-- The `i`-th arc of the link swept by the paths `p` is `t ↦ (p i t, t)`. -/
theorem ofPaths_arc [IsManifold I ∞ S] [T2Space S] (i : Fin n) (t : unitInterval) :
    (ofPaths p hp hne hint hρ).arc i t = (p i t, t) := rfl

/-- The image of the `i`-th arc of the link swept by the paths `p` is the graph of `p i`. -/
theorem range_ofPaths_arc [IsManifold I ∞ S] [T2Space S] (i : Fin n) :
    range ((ofPaths p hp hne hint hρ).arc i) = {q | q.1 = p i q.2} := by
  ext q
  constructor
  · rintro ⟨t, rfl⟩
    rfl
  · intro hq
    exact ⟨q.2, Prod.ext hq.symm rfl⟩

/-- The time `2t` of the first half of the interval, for `t ≤ 1/2`. -/
def doubleTime (t : unitInterval) : unitInterval := Set.projIcc 0 1 zero_le_one (2 * (t : ℝ))

/-- The time `2t - 1` of the second half of the interval, for `1/2 ≤ t`. -/
def doubleTimeSub (t : unitInterval) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)

theorem coe_doubleTime {t : unitInterval} (ht : (t : ℝ) ≤ 1 / 2) :
    (doubleTime t : ℝ) = 2 * (t : ℝ) := by
  rw [doubleTime, Set.projIcc_of_mem zero_le_one ⟨by linarith [t.2.1], by linarith⟩]

theorem coe_doubleTimeSub {t : unitInterval} (ht : 1 / 2 ≤ (t : ℝ)) :
    (doubleTimeSub t : ℝ) = 2 * (t : ℝ) - 1 := by
  rw [doubleTimeSub, Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith [t.2.2]⟩]

omit [TopologicalSpace H] [ChartedSpace H S] in
/-- A path is the concatenation of two paths exactly when it runs through the first at double
speed during the first half of the time and through the second at double speed during the second
half. -/
theorem eq_trans_iff {x y z : S} (P : Path x y) (P' : Path y z) (P'' : Path x z) :
    P'' = P.trans P' ↔
      ∀ t : unitInterval, ((t : ℝ) ≤ 1 / 2 → P'' t = P (doubleTime t)) ∧
        (1 / 2 ≤ (t : ℝ) → P'' t = P' (doubleTimeSub t)) := by
  constructor
  · rintro rfl t
    constructor
    · intro ht
      rw [Path.trans_apply, dif_pos ht]
      congr 1
      exact Subtype.ext (coe_doubleTime ht).symm
    · intro ht
      rw [Path.trans_apply]
      split_ifs with h
      · have h1 : (t : ℝ) = 1 / 2 := le_antisymm h ht
        have h2 : (⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩⟩ :
            unitInterval) = 1 := by
          apply Subtype.ext
          show 2 * (t : ℝ) = 1
          rw [h1]; norm_num
        have h3 : doubleTimeSub t = 0 := by
          apply Subtype.ext
          rw [coe_doubleTimeSub ht, h1]
          norm_num
        rw [h2, h3, P.target, P'.source]
      · congr 1
        exact Subtype.ext (coe_doubleTimeSub ht).symm
  · intro h
    ext t
    rw [Path.trans_apply]
    split_ifs with ht
    · rw [(h t).1 ht]
      congr 1
      exact Subtype.ext (coe_doubleTime ht)
    · rw [(h t).2 (not_le.1 ht).le]
      congr 1
      exact Subtype.ext (coe_doubleTimeSub (not_le.1 ht).le)

/-- A point of a thickened space at the level `0` or `1` lies on the boundary. -/
theorem mem_boundary_of_level (y : S) {s : unitInterval} (hs : (s : ℝ) = 0 ∨ (s : ℝ) = 1) :
    (y, s) ∈ (I.prod (𝓡∂ 1)).boundary (S × unitInterval) := by
  rw [ModelWithCorners.boundary_prod]
  refine Or.inl ⟨mem_univ _, ?_⟩
  rw [show (𝓡∂ 1).boundary unitInterval = {⊥, ⊤} from boundary_Icc]
  rcases hs with hs | hs
  · exact Or.inl (Subtype.ext hs)
  · exact Or.inr (Subtype.ext hs)

/-- A point of a thickened space over a boundary point of the base lies on the boundary. -/
theorem mem_boundary_of_mem_boundary {y : S} (hy : y ∈ I.boundary S) (s : unitInterval) :
    (y, s) ∈ (I.prod (𝓡∂ 1)).boundary (S × unitInterval) := by
  rw [ModelWithCorners.boundary_prod]
  exact Or.inr ⟨hy, mem_univ _⟩

/-- At a corner of a thickened space, that is at a point of the bottom or of the top over a
boundary point of the base, the differential of a smooth function that vanishes on the boundary
is zero. -/
theorem mfderiv_eq_zero_of_corner {f : S × unitInterval → ℝ}
    (hf : ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ f)
    (h0 : ∀ q ∈ (I.prod (𝓡∂ 1)).boundary (S × unitInterval), f q = 0) {y : S}
    (hy : y ∈ I.boundary S) {s : unitInterval} (hs : (s : ℝ) = 0 ∨ (s : ℝ) = 1) :
    mfderiv (I.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) f (y, s) = 0 := by
  have h1 : (fun z : S => f (z, ((y, s) : S × unitInterval).2)) = fun _ => (0 : ℝ) :=
    funext fun z => h0 _ (mem_boundary_of_level z hs)
  have h2 : (fun z : unitInterval => f (((y, s) : S × unitInterval).1, z)) = fun _ => (0 : ℝ) :=
    funext fun z => h0 _ (mem_boundary_of_mem_boundary hy z)
  apply ContinuousLinearMap.ext
  intro v
  rw [mfderiv_prod_eq_add_apply (hf.mdifferentiableAt (by simp)), h1, h2, mfderiv_const,
    mfderiv_const]
  exact add_zero (0 : ℝ)

/-- Two continuous injective maps of the interval `[0, 1]` into a Hausdorff space with the same
image differ by a homeomorphism of the interval. -/
theorem exists_homeomorph_of_range_eq {X : Type*} [TopologicalSpace X] [T2Space X]
    {a₁ a₂ : unitInterval → X} (h₁ : Continuous a₁) (h₂ : Continuous a₂)
    (i₁ : Function.Injective a₁) (i₂ : Function.Injective a₂) (h : range a₁ = range a₂) :
    ∃ φ : unitInterval ≃ₜ unitInterval, ∀ t, a₂ (φ t) = a₁ t := by
  have c₁ : Continuous (Equiv.ofInjective a₁ i₁) := h₁.subtype_mk _
  have c₂ : Continuous (Equiv.ofInjective a₂ i₂) := h₂.subtype_mk _
  let e₁ : unitInterval ≃ₜ range a₁ := c₁.homeoOfEquivCompactToT2
  let e₂ : unitInterval ≃ₜ range a₂ := c₂.homeoOfEquivCompactToT2
  refine ⟨(e₁.trans (Homeomorph.setCongr h)).trans e₂.symm, fun t => ?_⟩
  have h3 : e₂ (e₂.symm (Homeomorph.setCongr h (e₁ t))) = Homeomorph.setCongr h (e₁ t) :=
    e₂.apply_symm_apply _
  exact congrArg Subtype.val h3

/-! ### Links traced by curves in a thickened normed space -/

section Curves

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The real number under the projection to `[0, 1]` of a number of `[0, 1]`. -/
theorem coe_projIcc_of_mem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ((projIcc (0 : ℝ) 1 zero_le_one r : unitInterval) : ℝ) = r := by
  rw [projIcc_of_mem zero_le_one hr]

/-- A smooth real function that maps `[0, 1]` into itself induces a smooth map of the interval
`[0, 1]`. -/
theorem contMDiff_projIcc_comp {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, u t ∈ Icc (0 : ℝ) 1) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (fun t : unitInterval => projIcc (0 : ℝ) 1 zero_le_one (u t)) :=
  (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp_contMDiff
    (hu.contMDiff.comp contMDiff_subtypeVal_Icc) (fun t => hmem t t.2)

/-- A map of the interval `[0, 1]` to a manifold has non-zero differential at `t` as soon as
some differentiable real function on the manifold, composed with it, is the restriction of a
real function with non-zero derivative at `t`. -/
theorem mfderiv_ne_zero_of_deriv_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {f : unitInterval → M} {g : M → ℝ} {G : ℝ → ℝ} {t : unitInterval}
    (hf : MDifferentiableAt (𝓡∂ 1) I f t) (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g (f t))
    (hG : ∀ s : unitInterval, g (f s) = G s) (hd : DifferentiableAt ℝ G t)
    (hne : deriv G t ≠ 0) : mfderiv (𝓡∂ 1) I f t ≠ 0 := by
  refine mfderiv_ne_zero_of_comp hf hg ?_
  have h1 : g ∘ f = fun s : unitInterval => G s := funext hG
  rw [h1]
  intro h0
  have h2 := mfderiv_comp_subtypeVal_Icc_one t hd
  rw [h0] at h2
  exact hne h2.symm

/-- The link of `n` arcs in the thickened normed space `F × [0, 1]` traced by the smooth curves
`t ↦ (q i t, u i t)`, `0 ≤ t ≤ 1`.  The curves have non-zero velocity and no two parameters have
the same image, the height `u i t` stays in `[0, 1]` and takes the values `0` and `1` exactly at
the two end points of the parameter interval, where its derivative does not vanish. -/
def ofCurves (q : Fin n → ℝ → F) (u : Fin n → ℝ → ℝ) (hq : ∀ i, ContDiff ℝ ∞ (q i))
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hmem : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, u i t ∈ Icc (0 : ℝ) 1)
    (hderiv : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (q i) t ≠ 0 ∨ deriv (u i) t ≠ 0)
    (hinj : ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      q i t = q i' t' → u i t = u i' t' → i = i' ∧ t = t')
    (hbdry : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (u i t = 0 ∨ u i t = 1) ↔ (t = 0 ∨ t = 1))
    (h0 : ∀ i, deriv (u i) 0 ≠ 0) (h1 : ∀ i, deriv (u i) 1 ≠ 0) :
    Link (𝓘(ℝ, F).prod (𝓡∂ 1)) (F × unitInterval)
      (fun e : Fin n × Bool => (q e.1 ((if e.2 then (1 : unitInterval) else 0 : unitInterval) : ℝ),
        projIcc 0 1 zero_le_one
          (u e.1 ((if e.2 then (1 : unitInterval) else 0 : unitInterval) : ℝ)))) 0 where
  toLink := Link.noCircles
  arc i t := (q i t, projIcc 0 1 zero_le_one (u i t))
  arc_zero' _ := rfl
  arc_one' _ := rfl
  arc_contMDiff' i :=
    ((hq i).contMDiff.comp contMDiff_subtypeVal_Icc).prodMk (contMDiff_projIcc_comp (hu i) (hmem i))
  arc_mfderiv_ne_zero' i t := by
    have hsm : ContMDiff (𝓡∂ 1) (𝓘(ℝ, F).prod (𝓡∂ 1)) ∞
        (fun t : unitInterval => (q i t, projIcc (0 : ℝ) 1 zero_le_one (u i t))) :=
      ((hq i).contMDiff.comp contMDiff_subtypeVal_Icc).prodMk
        (contMDiff_projIcc_comp (hu i) (hmem i))
    rcases hderiv i t t.2 with hd | hd
    · obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ (deriv (q i) t) (norm_ne_zero_iff.2 hd)
      have hg : ContMDiff (𝓘(ℝ, F).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
          (fun p : F × unitInterval => ℓ p.1) :=
        ℓ.contDiff.contMDiff.comp contMDiff_fst
      have hq' : HasDerivAt (q i) (deriv (q i) t) t :=
        ((hq i).differentiable (by simp)).differentiableAt.hasDerivAt
      have hG : HasDerivAt (fun s : ℝ => ℓ (q i s)) (ℓ (deriv (q i) t)) t :=
        ℓ.hasFDerivAt.comp_hasDerivAt (t : ℝ) hq'
      refine mfderiv_ne_zero_of_deriv_ne_zero (hsm.mdifferentiableAt (by simp))
        (hg.mdifferentiableAt (by simp)) (G := fun s : ℝ => ℓ (q i s)) (fun s => rfl)
        hG.differentiableAt ?_
      rw [hG.deriv, hℓ]
      exact_mod_cast norm_ne_zero_iff.2 hd
    · refine mfderiv_ne_zero_of_deriv_ne_zero (hsm.mdifferentiableAt (by simp))
        ((contMDiff_height (I := 𝓘(ℝ, F)) (S := F)).mdifferentiableAt (by simp)) (G := u i)
        (fun s => coe_projIcc_of_mem (hmem i s s.2))
        ((hu i).differentiable (by simp)).differentiableAt hd
  arc_injective' i i' t t' h := by
    have h1 : q i t = q i' t' := congrArg Prod.fst h
    have h2 : u i t = u i' t' := by
      have := congrArg (fun p : F × unitInterval => (p.2 : ℝ)) h
      simpa [coe_projIcc_of_mem (hmem i t t.2), coe_projIcc_of_mem (hmem i' t' t'.2)] using this
    obtain ⟨hi, ht⟩ := hinj i i' t t.2 t' t'.2 h1 h2
    exact ⟨hi, Subtype.ext ht⟩
  arc_ne_circle' i t j := j.elim0
  arc_mem_boundary_iff' i t := by
    rw [ModelWithCorners.boundary_prod,
      ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓘(ℝ, F)) (M := F)]
    have key : projIcc (0 : ℝ) 1 zero_le_one (u i t) ∈ (𝓡∂ 1).boundary unitInterval ↔
        ((t : ℝ) = 0 ∨ (t : ℝ) = 1) := by
      rw [mem_boundary_unitInterval_iff, coe_projIcc_of_mem (hmem i t t.2)]
      exact hbdry i t t.2
    constructor
    · rintro (h | h)
      · exact key.1 h.2
      · exact absurd h.1 (notMem_empty _)
    · intro h
      exact Or.inl ⟨mem_univ _, key.2 h⟩
  arc_transverse' i t ht := by
    refine ⟨edgeFunction (fun _ => 1), contMDiff_edgeFunction contMDiff_const, fun p hp =>
      edgeFunction_eq_zero_of_mem_boundary (fun y hy => ?_) hp, ?_⟩
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓘(ℝ, F)) (M := F)] at hy
      exact absurd hy (notMem_empty _)
    · have hfun : (fun s : unitInterval => edgeFunction (fun _ : F => (1 : ℝ))
          (q i s, projIcc (0 : ℝ) 1 zero_le_one (u i s))) =
          fun s : unitInterval => (fun r : ℝ => 1 * (u i r * (1 - u i r))) s := by
        funext s
        simp only [edgeFunction, height, coe_projIcc_of_mem (hmem i s s.2)]
      rw [hfun]
      have hu' : HasDerivAt (u i) (deriv (u i) t) t :=
        ((hu i).differentiable (by simp)).differentiableAt.hasDerivAt
      have hG : HasDerivAt (fun r : ℝ => 1 * (u i r * (1 - u i r)))
          (1 * (deriv (u i) t * (1 - u i t) + u i t * (0 - deriv (u i) t))) t :=
        (hu'.mul ((hasDerivAt_const (t : ℝ) (1 : ℝ)).sub hu')).const_mul 1
      intro h0'
      have h2 := mfderiv_comp_subtypeVal_Icc_one t hG.differentiableAt
      rw [h0', hG.deriv] at h2
      have h3 : (0 : ℝ) = 1 * (deriv (u i) t * (1 - u i t) + u i t * (0 - deriv (u i) t)) := h2
      rcases ht with ht | ht
      · have hval := (hbdry i t t.2).2 (Or.inl ht)
        rw [ht] at h3 hval
        rcases hval with hv | hv
        · rw [hv] at h3
          exact h0 i (by linarith)
        · rw [hv] at h3
          exact h0 i (by linarith)
      · have hval := (hbdry i t t.2).2 (Or.inr ht)
        rw [ht] at h3 hval
        rcases hval with hv | hv
        · rw [hv] at h3
          exact h1 i (by linarith)
        · rw [hv] at h3
          exact h1 i (by linarith)
  circle_mem_interior' j := j.elim0

/-- The `i`-th arc of the link traced by the curves `(q, u)`. -/
theorem ofCurves_arc (q : Fin n → ℝ → F) (u : Fin n → ℝ → ℝ) (hq : ∀ i, ContDiff ℝ ∞ (q i))
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hmem : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, u i t ∈ Icc (0 : ℝ) 1)
    (hderiv : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (q i) t ≠ 0 ∨ deriv (u i) t ≠ 0)
    (hinj : ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      q i t = q i' t' → u i t = u i' t' → i = i' ∧ t = t')
    (hbdry : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (u i t = 0 ∨ u i t = 1) ↔ (t = 0 ∨ t = 1))
    (h0 : ∀ i, deriv (u i) 0 ≠ 0) (h1 : ∀ i, deriv (u i) 1 ≠ 0) (i : Fin n) (t : unitInterval) :
    (ofCurves q u hq hu hmem hderiv hinj hbdry h0 h1).arc i t =
      (q i t, projIcc 0 1 zero_le_one (u i t)) := rfl

end Curves

end Clasper
