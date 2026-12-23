/-
Loops in the complement of a closed part of the axis of `ℂ × ℝ`.
-/
import Canon.Lemmas.FundamentalGroup.UnionGeneration
import Canon.Lemmas.Manifold.PuncturedTangentProduct
import Canon.Lemmas.Topology.MappingTorus.Presentation
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PathConnected

/-!
# Loops around a closed part of the axis

Let `Z` be a closed set of real numbers and let `S` be the complement in `ℂ × ℝ` of the part
`{0} × Z` of the axis `z = 0`.  Then `S` is path-connected and its fundamental group at `(1, 0)`
consists of the powers of the class of the circle `t ↦ (exp (2 π i t), 0)` around the axis.

The set `S` is the union of the complement `U` of the whole axis and of the open set `V` of the
points whose height is not in `Z` or whose first coordinate has positive real part.  The set `U`
is the product of the punctured plane and the line, so that its loops are powers of the circle.
Every loop of `V` at `(1, 0)` is null-homotopic in `S`: move the first coordinate to `1` along
segments, then the height to `0`.  The intersection of `U` and `V` is path-connected, and the
generation half of the theorem of Seifert and van Kampen applies.

## Main statements

* `Path.homotopic_of_segment_subset`: two paths in a subset of a real topological vector space
  are homotopic in it if the segments between their points at equal times lie in the subset.
* `BranchedCover.forall_mem_zpowers_compl_axis`: the statement above.
-/

open Set Topology unitInterval

noncomputable section

/-- Two paths with the same end points in a subset of a real topological vector space are
homotopic in the subset as soon as the segment joining their points at each time lies in the
subset. -/
theorem Path.homotopic_of_segment_subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {S : Set E} {x y : S}
    (p q : Path x y) (h : ∀ t, segment ℝ (p t : E) (q t : E) ⊆ S) : p.Homotopic q := by
  refine ⟨{
    toFun := fun c => ⟨(1 - (c.1 : ℝ)) • (p c.2 : E) + (c.1 : ℝ) • (q c.2 : E),
      h c.2 ⟨1 - (c.1 : ℝ), c.1, sub_nonneg.2 c.1.2.2, c.1.2.1, sub_add_cancel _ _, rfl⟩⟩
    continuous_toFun := Continuous.subtype_mk (by fun_prop) _
    map_zero_left := fun t => Subtype.ext (by simp)
    map_one_left := fun t => Subtype.ext (by simp)
    prop' := fun τ t ht => Subtype.ext ?_ }⟩
  rcases ht with rfl | rfl
  · simp [← add_smul]
  · simp [← add_smul]

namespace BranchedCover

/-- In `ℂ × ℝ`, every point of the half-space `0 < re z` is joined to `(1, 0)` inside every set
that contains this half-space. -/
theorem joinedIn_of_re_pos {A : Set (ℂ × ℝ)} (hA : {q : ℂ × ℝ | 0 < q.1.re} ⊆ A) {q : ℂ × ℝ}
    (hq : 0 < q.1.re) : JoinedIn A (1, 0) q :=
  JoinedIn.of_segment_subset
    ((((convex_halfSpace_re_gt 0).linear_preimage (LinearMap.fst ℝ ℂ ℝ)).segment_subset
      (by simp) hq).trans hA)

/-- In `ℂ × ℝ`, two points off the axis `z = 0` with the same height are joined inside every
set that contains the points of this height off the axis. -/
theorem joinedIn_of_ne_zero {A : Set (ℂ × ℝ)} {h : ℝ}
    (hA : ∀ z : ℂ, z ≠ 0 → (z, h) ∈ A) {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    JoinedIn A (z, h) (w, h) := by
  have hp : IsPathConnected (({0}ᶜ : Set ℂ) ×ˢ ({h} : Set ℝ)) :=
    (isPathConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0).prod
        (isPathConnected_singleton h)
  refine (hp.joinedIn (z, h) ⟨hz, rfl⟩ (w, h) ⟨hw, rfl⟩).mono ?_
  rintro ⟨u, k⟩ ⟨hu, hk⟩
  rw [mem_singleton_iff] at hk
  subst hk
  exact hA u hu

/-- The complement of the axis `z = 0` of `ℂ × ℝ` is path-connected. -/
theorem isPathConnected_fst_ne_zero : IsPathConnected {q : ℂ × ℝ | q.1 ≠ 0} := by
  refine ⟨(1, 0), one_ne_zero, ?_⟩
  rintro ⟨z, h⟩ hz
  exact (joinedIn_of_re_pos (fun q hq => Complex.ne_zero_of_re_pos hq) (q := (1, h))
    (by simp)).trans (joinedIn_of_ne_zero (fun u hu => hu) one_ne_zero hz)

/-- The set of the points of `ℂ × ℝ` whose height is not in `Z` or whose first coordinate has
positive real part is path-connected. -/
theorem isPathConnected_notMem_or_re_pos (Z : Set ℝ) :
    IsPathConnected {q : ℂ × ℝ | q.2 ∉ Z ∨ 0 < q.1.re} := by
  refine ⟨(1, 0), Or.inr (by simp), ?_⟩
  rintro ⟨z, h⟩ hq
  rcases hq with hq | hq
  · refine (joinedIn_of_re_pos (fun q hq => Or.inr hq) (q := (1, h)) (by simp)).trans
      (JoinedIn.of_segment_subset ?_)
    rintro _ ⟨a, b, -, -, hab, rfl⟩
    left
    have : a * h + b * h = h := by rw [← add_mul, hab, one_mul]
    simpa [this] using hq
  · exact joinedIn_of_re_pos (fun q hq => Or.inr hq) hq

/-- The set of the points of `ℂ × ℝ` off the axis `z = 0` whose height is not in `Z` or whose
first coordinate has positive real part is path-connected. -/
theorem isPathConnected_ne_zero_inter_notMem_or_re_pos (Z : Set ℝ) :
    IsPathConnected ({q : ℂ × ℝ | q.1 ≠ 0} ∩ {q : ℂ × ℝ | q.2 ∉ Z ∨ 0 < q.1.re}) := by
  have hP : {q : ℂ × ℝ | 0 < q.1.re} ⊆
      {q : ℂ × ℝ | q.1 ≠ 0} ∩ {q : ℂ × ℝ | q.2 ∉ Z ∨ 0 < q.1.re} :=
    fun q hq => ⟨Complex.ne_zero_of_re_pos hq, Or.inr hq⟩
  refine ⟨(1, 0), hP (show (0 : ℝ) < (1 : ℂ).re by simp), ?_⟩
  rintro ⟨z, h⟩ ⟨hz, hq⟩
  rcases hq with hq | hq
  · refine (joinedIn_of_re_pos hP (q := (1, h)) (by simp)).trans
      (joinedIn_of_ne_zero (fun u hu => ?_) one_ne_zero hz)
    exact ⟨hu, Or.inl hq⟩
  · exact joinedIn_of_re_pos hP hq

/-- In a subset of `ℂ × ℝ` that contains the points whose height is not in `Z` or whose first
coordinate has positive real part, a loop at `(1, 0)` through such points only is
null-homotopic: move the first coordinate to `1` along segments, then the height to `0`. -/
theorem homotopic_refl_of_notMem_or_re_pos {Z : Set ℝ} {S : Set (ℂ × ℝ)}
    (hS : {q : ℂ × ℝ | q.2 ∉ Z ∨ 0 < q.1.re} ⊆ S) {a : S} (ha : (a : ℂ × ℝ) = (1, 0))
    (ℓ : Path a a) (hℓ : ∀ t, (ℓ t : ℂ × ℝ).2 ∉ Z ∨ 0 < (ℓ t : ℂ × ℝ).1.re) :
    ℓ.Homotopic (Path.refl a) := by
  have hcont : Continuous fun t => (ℓ t : ℂ × ℝ) := continuous_subtype_val.comp ℓ.continuous
  let ℓ₁ : Path a a :=
    { toFun := fun t => ⟨(1, (ℓ t : ℂ × ℝ).2), hS (Or.inr (by simp))⟩
      continuous_toFun :=
        Continuous.subtype_mk (continuous_const.prodMk (continuous_snd.comp hcont)) _
      source' := Subtype.ext (by simp [ha])
      target' := Subtype.ext (by simp [ha]) }
  have h1 : ℓ.Homotopic ℓ₁ := by
    refine Path.homotopic_of_segment_subset ℓ ℓ₁ fun t => ?_
    rintro _ ⟨c, d, hc, hd, hcd, rfl⟩
    refine hS ?_
    show (c • (ℓ t : ℂ × ℝ) + d • ((1 : ℂ), (ℓ t : ℂ × ℝ).2)).2 ∉ Z ∨
      0 < (c • (ℓ t : ℂ × ℝ) + d • ((1 : ℂ), (ℓ t : ℂ × ℝ).2)).1.re
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul,
      Complex.add_re, Complex.smul_re, Complex.one_re, mul_one]
    rcases hℓ t with h | h
    · left
      rwa [← add_mul, hcd, one_mul]
    · right
      rcases hd.eq_or_lt with h0 | h0
      · have hc1 : c = 1 := by linarith
        rw [← h0, hc1, one_mul, add_zero]
        exact h
      · have := mul_nonneg hc h.le
        linarith
  have h2 : ℓ₁.Homotopic (Path.refl a) := by
    refine Path.homotopic_of_segment_subset ℓ₁ (Path.refl a) fun t => ?_
    rintro _ ⟨c, d, hc, hd, hcd, rfl⟩
    refine hS (Or.inr ?_)
    show 0 < (c • ((1 : ℂ), (ℓ t : ℂ × ℝ).2) + d • (a : ℂ × ℝ)).1.re
    rw [ha]
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Complex.add_re, Complex.smul_re,
      Complex.one_re, mul_one]
    rw [hcd]
    exact one_pos
  exact h1.trans h2

/-- In a subset of `ℂ × ℝ` that contains the complement of the axis `z = 0`, the class of a
loop off the axis is a power of the class of the circle `t ↦ (exp (2 π i t), 0)`, at the base
point of this circle. -/
theorem mem_zpowers_of_fst_ne_zero {S : Set (ℂ × ℝ)} (hS : {q : ℂ × ℝ | q.1 ≠ 0} ⊆ S) {a : S}
    (μ : Path a a)
    (hμ : ∀ t, (μ t : ℂ × ℝ) = (Complex.exp (2 * Real.pi * t * Complex.I), 0))
    (q : Path a a) (hq : ∀ t, (q t : ℂ × ℝ).1 ≠ 0) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) ∈
      Subgroup.zpowers (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)) := by
  -- the product of the punctured plane and the line, and its map to the subset
  let f : C(ℂˣ × ℝ, S) :=
    ⟨fun y => ⟨((y.1 : ℂ), y.2), hS y.1.ne_zero⟩,
      Continuous.subtype_mk ((Units.continuous_val.comp continuous_fst).prodMk continuous_snd) _⟩
  have hμ0 : ∀ t, (μ t : ℂ × ℝ).1 ≠ 0 := fun t => by
    rw [hμ]
    exact Complex.exp_ne_zero _
  have ha0 : (a : ℂ × ℝ).1 ≠ 0 := by
    have h := hμ0 0
    rwa [μ.source] at h
  -- loops off the axis come from the product
  have hlift : ∀ p : Path a a, (∀ t, (p t : ℂ × ℝ).1 ≠ 0) →
      ∃ p' : Path (Units.mk0 (a : ℂ × ℝ).1 ha0, (a : ℂ × ℝ).2)
        (Units.mk0 (a : ℂ × ℝ).1 ha0, (a : ℂ × ℝ).2), ∀ t, f (p' t) = p t := by
    intro p hp
    have hcont : Continuous fun t => (p t : ℂ × ℝ) := continuous_subtype_val.comp p.continuous
    refine ⟨{ toFun := fun t => (Units.mk0 (p t : ℂ × ℝ).1 (hp t), (p t : ℂ × ℝ).2)
              continuous_toFun := ?_
              source' := ?_
              target' := ?_ }, fun t => rfl⟩
    · have h1 : Continuous fun t => Units.mk0 (p t : ℂ × ℝ).1 (hp t) :=
        Units.isEmbedding_val₀.continuous_iff.2 (continuous_fst.comp hcont)
      exact h1.prodMk (continuous_snd.comp hcont)
    · simp
    · simp
  obtain ⟨μ', hμ'⟩ := hlift μ hμ0
  obtain ⟨q', hq'⟩ := hlift q hq
  refine FundamentalGroup.mem_zpowers_of_lift f μ' ?_ μ hμ' q q' hq'
  -- the product is homotopy equivalent to the circle, and the circle goes once around
  refine FundamentalGroup.forall_mem_zpowers_of_homotopyEquiv_circle
    ((MappingTorusB.prodRealHomotopyEquiv ℂˣ).trans
      Manifold.PuncturedTangentBundle.unitsDirectionHomotopyEquiv) μ'
    ⟨fun t => 2 * Real.pi * t, by fun_prop⟩ (fun t => Circle.ext ?_) (by simp)
  have h1 : ((μ' t).1 : ℂ) = Complex.exp (2 * Real.pi * t * Complex.I) := by
    have h := congrArg (fun x : S => (x : ℂ × ℝ).1) (hμ' t)
    rw [hμ] at h
    exact h
  show (Circle.exp (2 * Real.pi * t) : ℂ) = ((μ' t).1 : ℂ) / ((‖((μ' t).1 : ℂ)‖ : ℝ) : ℂ)
  rw [h1, Circle.coe_exp]
  have h2 : (2 * (Real.pi : ℂ) * ((t : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h2, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, div_one]

/-- **Loops around a closed part of the axis.**  Let `Z` be a closed set of real numbers.  The
complement in `ℂ × ℝ` of the part `{0} × Z` of the axis is path-connected, and every element of
its fundamental group at `(1, 0)` is a power of the class of the loop `t ↦ (exp (2 π i t), 0)`. -/
theorem forall_mem_zpowers_compl_axis {Z : Set ℝ} (hZ : IsClosed Z)
    (a : ↥{q : ℂ × ℝ | q.1 = 0 → q.2 ∉ Z}) (ha : (a : ℂ × ℝ) = (1, 0)) (μ : Path a a)
    (hμ : ∀ t, (μ t : ℂ × ℝ) = (Complex.exp (2 * Real.pi * t * Complex.I), 0)) :
    IsPathConnected {q : ℂ × ℝ | q.1 = 0 → q.2 ∉ Z} ∧
      ∀ g : FundamentalGroup ↥{q : ℂ × ℝ | q.1 = 0 → q.2 ∉ Z} a,
        g ∈ Subgroup.zpowers (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)) := by
  have hSU : {q : ℂ × ℝ | q.1 ≠ 0} ⊆ {q : ℂ × ℝ | q.1 = 0 → q.2 ∉ Z} :=
    fun q hq h0 => absurd h0 hq
  have hSV : {q : ℂ × ℝ | q.2 ∉ Z ∨ 0 < q.1.re} ⊆ {q : ℂ × ℝ | q.1 = 0 → q.2 ∉ Z} :=
    fun q hq h0 => hq.resolve_right fun h => Complex.ne_zero_of_re_pos h h0
  have hSeq : {q : ℂ × ℝ | q.1 = 0 → q.2 ∉ Z} =
      {q : ℂ × ℝ | q.1 ≠ 0} ∪ {q : ℂ × ℝ | q.2 ∉ Z ∨ 0 < q.1.re} := by
    refine Subset.antisymm (fun q hq => ?_) (union_subset hSU hSV)
    by_cases h0 : q.1 = 0
    · exact Or.inr (Or.inl (hq h0))
    · exact Or.inl h0
  refine ⟨?_, ?_⟩
  · rw [hSeq]
    exact isPathConnected_fst_ne_zero.union (isPathConnected_notMem_or_re_pos Z)
      ⟨(1, 0), one_ne_zero, Or.inr (show (0 : ℝ) < (1 : ℂ).re by simp)⟩
  have haU : (a : ℂ × ℝ).1 ≠ 0 := by
    rw [ha]
    exact one_ne_zero
  have haV : (a : ℂ × ℝ).2 ∉ Z ∨ 0 < (a : ℂ × ℝ).1.re := by
    rw [ha]
    exact Or.inr (by simp)
  have key := FundamentalGroup.eq_top_of_isOpen_union
    (U := Subtype.val ⁻¹' {q : ℂ × ℝ | q.1 ≠ 0})
    (V := Subtype.val ⁻¹' {q : ℂ × ℝ | q.2 ∉ Z ∨ 0 < q.1.re})
    ((isOpen_ne_fun continuous_fst continuous_const).preimage continuous_subtype_val)
    (((hZ.isOpen_compl.preimage continuous_snd).union (isOpen_lt continuous_const
      (Complex.continuous_re.comp continuous_fst))).preimage continuous_subtype_val)
    (by
      rw [← preimage_union, ← hSeq]
      exact Subtype.coe_preimage_self _)
    (isPathConnected_fst_ne_zero.preimage_coe hSU)
    ((isPathConnected_notMem_or_re_pos Z).preimage_coe hSV)
    (by
      rw [← preimage_inter]
      exact (isPathConnected_ne_zero_inter_notMem_or_re_pos Z).preimage_coe
        (inter_subset_left.trans hSU)) (w := a) ⟨haU, haV⟩
    (Subgroup.zpowers (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)))
    (fun q hq => mem_zpowers_of_fst_ne_zero hSU μ hμ q hq) (fun ℓ hℓ => ?_)
  · intro g
    rw [key]
    exact Subgroup.mem_top g
  · rw [Path.Homotopic.Quotient.eq.2 (homotopic_refl_of_notMem_or_re_pos hSV ha ℓ hℓ),
      Path.Homotopic.Quotient.mk_refl]
    exact Subgroup.one_mem _

end BranchedCover
