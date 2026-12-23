/-
Tests for smooth manifolds in a product of lines.
-/
import Canon.Geometry.Manifold.Euclidean.Defs
import Canon.Geometry.Manifold.Euclidean.SmoothManifold
import Canon.Lemmas.Geometry.CoordinateChart
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Tests for `Set.IsSmoothManifold`

The first part links the notion with the library: a subset of `ℝ^A` is a smooth manifold of
dimension `n > 0` exactly when `CoordinateSpace.IsSmoothManifold` holds, and exactly when each of
its points has a parametrization written in the ambient space, a smooth map `h` on an open set
`U` of `ℝⁿ` that is a topological embedding with independent partial derivatives and whose image
is the part of `M` in an open set of `ℝ^A`.

The second part gives examples: the open subsets of `ℝⁿ`, and the unit circle of the plane,
which is a smooth manifold of dimension `1` covered by four graphs.

The third part gives subsets that are not smooth manifolds: no set is one of dimension `0`; a
one-point set is not one of any dimension; the closed half-line is not one of dimension `1`,
because a parametrization around its end point would have a minimum there; and the cuspidal
cubic `y² = x³` is not one of dimension `1`, although `t ↦ (t², t³)` is a smooth homeomorphism of
the line onto it, because every smooth curve in it has velocity zero at the cusp.
-/

namespace Set

open scoped ContDiff
open Topology Filter

variable {A : Type*} {M : Set (A → ℝ)} {n : ℕ}

/-! ### Links with the library -/

/-- A parametrization in the ambient space gives a smooth manifold: it is enough that every
point `x` of `M` lies in an open set `W` of `ℝ^A` such that `M ∩ W` is the image of an open set
`U` of `ℝⁿ` under a map `h` with smooth coordinates on `U`, whose restriction to `U` is a
topological embedding, and whose partial derivatives are linearly independent at each point of
`U`. -/
theorem isSmoothManifold_of_forall_exists_isEmbedding (hn : 0 < n)
    (H : ∀ x ∈ M, ∃ (U : Set (Fin n → ℝ)) (W : Set (A → ℝ)) (h : (Fin n → ℝ) → A → ℝ),
      IsOpen U ∧ IsOpen W ∧ x ∈ W ∧ (∀ a : A, ContDiffOn ℝ ∞ (fun u => h u a) U) ∧
      IsEmbedding (U.domRestrict h) ∧ h '' U = M ∩ W ∧
      ∀ u ∈ U, LinearIndependent ℝ fun j : Fin n => fun a : A =>
        fderiv ℝ (fun w => h w a) u (Pi.single j 1)) :
    M.IsSmoothManifold n := by
  refine ⟨hn, fun x => ?_⟩
  obtain ⟨U, W, h, hU, hW, hxW, hsm, hemb, himg, hli⟩ := H x x.2
  obtain ⟨e, he⟩ := CoordinateChart.exists_homeomorph_of_isEmbedding_restrict hemb himg
  exact ⟨U, (↑) ⁻¹' W, h, hU, hW.preimage continuous_subtype_val, Set.mem_preimage.2 hxW, hsm,
    ⟨e, he⟩, hli⟩

/-- Conversely, every point of a smooth manifold has a parametrization in the ambient space. -/
theorem IsSmoothManifold.exists_isEmbedding (hM : M.IsSmoothManifold n) {x : A → ℝ}
    (hx : x ∈ M) :
    ∃ (U : Set (Fin n → ℝ)) (W : Set (A → ℝ)) (h : (Fin n → ℝ) → A → ℝ),
      IsOpen U ∧ IsOpen W ∧ x ∈ W ∧ (∀ a : A, ContDiffOn ℝ ∞ (fun u => h u a) U) ∧
      IsEmbedding (U.domRestrict h) ∧ h '' U = M ∩ W ∧
      ∀ u ∈ U, LinearIndependent ℝ fun j : Fin n => fun a : A =>
        fderiv ℝ (fun w => h w a) u (Pi.single j 1) := by
  obtain ⟨U, V, h, hU, hV, hxV, hsm, ⟨e, he⟩, hli⟩ := hM.2 ⟨x, hx⟩
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
  refine ⟨U, W, h, hU, hW, hxV, hsm, ?_, ?_, hli⟩
  · have h1 : U.domRestrict h = Subtype.val ∘ Subtype.val ∘ e := by
      funext u
      exact (he u).symm
    rw [h1]
    exact IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp e.isEmbedding)
  · ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [← he ⟨u, hu⟩]
      exact ⟨(e ⟨u, hu⟩ : M).2, (e ⟨u, hu⟩).2⟩
    · rintro ⟨hyM, hyW⟩
      refine ⟨e.symm ⟨⟨y, hyM⟩, hyW⟩, (e.symm ⟨⟨y, hyM⟩, hyW⟩).2, ?_⟩
      rw [← he, e.apply_symm_apply]

/-- The notion agrees with `CoordinateSpace.IsSmoothManifold` of the library, which allows
every `n` and packs a local parametrization into a partial homeomorphism between `ℝⁿ` and the
subspace `M`. -/
theorem isSmoothManifold_iff_coordinateSpace :
    M.IsSmoothManifold n ↔ 0 < n ∧ CoordinateSpace.IsSmoothManifold M n := by
  constructor
  · rintro ⟨hn, H⟩
    refine ⟨hn, fun x hx => ?_⟩
    obtain ⟨U, V, h, hU, hV, hxV, hsm, ⟨e, he⟩, hli⟩ := H ⟨x, hx⟩
    classical
    let u₀ : Fin n → ℝ := (e.symm ⟨⟨x, hx⟩, hxV⟩ : U)
    let φ : OpenPartialHomeomorph (Fin n → ℝ) M :=
      { toFun := fun u => if hu : u ∈ U then (e ⟨u, hu⟩ : M) else ⟨x, hx⟩
        invFun := fun p => if hp : p ∈ V then (e.symm ⟨p, hp⟩ : U) else u₀
        source := U
        target := V
        map_source' := fun u hu => by simp only [dif_pos hu, Subtype.coe_prop]
        map_target' := fun p hp => by simp only [dif_pos hp, Subtype.coe_prop]
        left_inv' := fun u hu => by simp [dif_pos hu]
        right_inv' := fun p hp => by simp [dif_pos hp]
        open_source := hU
        open_target := hV
        continuousOn_toFun := by
          rw [continuousOn_iff_continuous_domRestrict]
          have : U.domRestrict (fun u => if hu : u ∈ U then (e ⟨u, hu⟩ : M) else ⟨x, hx⟩) =
              fun u : U => (e u : M) := by
            funext u
            simp [Set.domRestrict]
          rw [this]
          exact continuous_subtype_val.comp e.continuous
        continuousOn_invFun := by
          rw [continuousOn_iff_continuous_domRestrict]
          have : V.domRestrict (fun p => if hp : p ∈ V then ((e.symm ⟨p, hp⟩ : U) : Fin n → ℝ)
              else u₀) = fun p : V => ((e.symm p : U) : Fin n → ℝ) := by
            funext p
            simp [Set.domRestrict]
          rw [this]
          exact continuous_subtype_val.comp e.symm.continuous }
    have hφ : ∀ u ∈ U, ((φ u : M) : A → ℝ) = h u := fun u hu => by
      show ((if hu : u ∈ U then (e ⟨u, hu⟩ : M) else ⟨x, hx⟩ : M) : A → ℝ) = h u
      rw [dif_pos hu, he]
    refine ⟨⟨φ, fun a => (hsm a).congr fun u hu => congrFun (hφ u hu) a, fun u hu => ?_⟩, hxV⟩
    have hev : ∀ a : A, (fun w => ((φ w : M) : A → ℝ) a) =ᶠ[𝓝 u] fun w => h w a := fun a => by
      filter_upwards [hU.mem_nhds hu] with w hw
      exact congrFun (hφ w hw) a
    have h1 : (fun j : Fin n => CoordinateSpace.partialDeriv
        (fun w => ((φ w : M) : A → ℝ)) j u) =
        fun j : Fin n => fun a : A => fderiv ℝ (fun w => h w a) u (Pi.single j 1) := by
      funext j a
      show fderiv ℝ (fun w => ((φ w : M) : A → ℝ) a) u (Pi.single j 1) = _
      rw [(hev a).fderiv_eq]
    have h2 := hli u hu
    rw [← h1] at h2
    exact h2
  · rintro ⟨hn, H⟩
    refine ⟨hn, fun x => ?_⟩
    obtain ⟨φ, hx⟩ := H x x.2
    exact ⟨φ.source, φ.target, fun u => ((φ.toOpenPartialHomeomorph u : M) : A → ℝ),
      φ.open_source, φ.open_target, hx, φ.smoothOn,
      ⟨φ.toHomeomorphSourceTarget, fun u => rfl⟩, φ.linearIndependent⟩

/-! ### Examples -/

/-- An open subset of `ℝⁿ`, with `n > 0`, is a smooth manifold of dimension `n`: the identity is
a local parametrization around each of its points. -/
theorem isSmoothManifold_of_isOpen {W : Set (Fin n → ℝ)} (hW : IsOpen W) (hn : 0 < n) :
    W.IsSmoothManifold n :=
  isSmoothManifold_of_forall_exists_isEmbedding hn fun x hx =>
    ⟨W, W, id, hW, hW, hx, fun a => (contDiff_apply ℝ ℝ a).contDiffOn, IsEmbedding.subtypeVal,
      by simp, fun u _ => CoordinateChart.linearIndependent_fderiv_apply u⟩

/-- The space `ℝⁿ`, with `n > 0`, is a smooth manifold of dimension `n`. -/
theorem isSmoothManifold_univ (hn : 0 < n) : (univ : Set (Fin n → ℝ)).IsSmoothManifold n :=
  isSmoothManifold_of_isOpen isOpen_univ hn

/-- The sum of the squares of the two coordinates of a point of the plane, in either order. -/
theorem sq_add_sq_of_ne {i j : Fin 2} (hij : i ≠ j) (p : Fin 2 → ℝ) :
    p i ^ 2 + p j ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢
  ring

/-- The part of the unit circle on one side of a coordinate axis is the graph of a smooth
function: for distinct indices `i`, `j` and a sign `s = ±1`, the points of the circle with
`s * p j > 0` are parametrized by their coordinate `t = p i` in `(-1, 1)`, the other coordinate
being `s * √(1 - t²)`.  This is a local parametrization of the circle. -/
theorem exists_graph_chart_circle {i j : Fin 2} (hij : i ≠ j) {s : ℝ} (hs : s * s = 1) :
    ∃ (U : Set (Fin 1 → ℝ)) (h : (Fin 1 → ℝ) → Fin 2 → ℝ),
      IsOpen U ∧ (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun u => h u a) U) ∧
      IsEmbedding (U.domRestrict h) ∧
      h '' U = {p : Fin 2 → ℝ | p 0 ^ 2 + p 1 ^ 2 = 1} ∩ {p | 0 < s * p j} ∧
      ∀ u ∈ U, LinearIndependent ℝ fun k : Fin 1 => fun a : Fin 2 =>
        fderiv ℝ (fun w => h w a) u (Pi.single k 1) := by
  have hji : j ≠ i := hij.symm
  have hk : ∀ k : Fin 2, k ≠ i → k = j := by
    intro k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij ⊢
  refine ⟨{u | u 0 ^ 2 < 1}, fun u k => if k = i then u 0 else s * √(1 - u 0 ^ 2), ?_, ?_, ?_,
    ?_, ?_⟩
  · exact isOpen_lt ((continuous_apply 0).pow 2) continuous_const
  · intro a
    by_cases ha : a = i
    · simp only [ha, if_true]
      exact (contDiff_apply ℝ ℝ (0 : Fin 1)).contDiffOn
    · simp only [ha, if_false]
      refine contDiffOn_const.mul (ContDiffOn.sqrt ?_ ?_)
      · exact (contDiff_const.sub ((contDiff_apply ℝ ℝ (0 : Fin 1)).pow 2)).contDiffOn
      · intro u hu
        have : u 0 ^ 2 < 1 := hu
        linarith
  · have hc : Continuous fun u : Fin 1 → ℝ => fun k : Fin 2 =>
        if k = i then u 0 else s * √(1 - u 0 ^ 2) := by
      refine continuous_pi fun k => ?_
      by_cases hki : k = i
      · simp only [hki, if_true]
        exact continuous_apply 0
      · simp only [hki, if_false]
        exact continuous_const.mul
          (Real.continuous_sqrt.comp (continuous_const.sub ((continuous_apply 0).pow 2)))
    refine IsEmbedding.of_comp (hc.comp continuous_subtype_val)
      (g := fun p : Fin 2 → ℝ => fun _ : Fin 1 => p i) (continuous_pi fun _ => continuous_apply i)
      ?_
    have h1 : ((fun p : Fin 2 → ℝ => fun _ : Fin 1 => p i) ∘
        ({u : Fin 1 → ℝ | u 0 ^ 2 < 1}.domRestrict
          fun u k => if k = i then u 0 else s * √(1 - u 0 ^ 2))) = Subtype.val := by
      funext u k
      have hk0 : k = 0 := Subsingleton.elim _ _
      simp [Set.domRestrict, hk0]
    rw [h1]
    exact IsEmbedding.subtypeVal
  · ext p
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu' : u 0 ^ 2 < 1 := hu
      have h0 : (0 : ℝ) ≤ 1 - u 0 ^ 2 := by linarith
      constructor
      · show (if (0 : Fin 2) = i then u 0 else s * √(1 - u 0 ^ 2)) ^ 2 +
          (if (1 : Fin 2) = i then u 0 else s * √(1 - u 0 ^ 2)) ^ 2 = 1
        rw [← sq_add_sq_of_ne hij fun k => if k = i then u 0 else s * √(1 - u 0 ^ 2)]
        simp only [if_true, hji, if_false]
        rw [mul_pow, Real.sq_sqrt h0]
        nlinarith
      · show 0 < s * (if j = i then u 0 else s * √(1 - u 0 ^ 2))
        rw [if_neg hji, ← mul_assoc, hs, one_mul]
        exact Real.sqrt_pos.2 (by linarith)
    · rintro ⟨hp, hpj⟩
      have hp' : p i ^ 2 + p j ^ 2 = 1 := (sq_add_sq_of_ne hij p).trans hp
      have hpj' : 0 < s * p j := hpj
      have hj0 : p j ≠ 0 := by
        rintro h
        rw [h, mul_zero] at hpj'
        exact lt_irrefl 0 hpj'
      have hj2 : 0 < p j ^ 2 := by positivity
      refine ⟨fun _ => p i, show p i ^ 2 < 1 by linarith, ?_⟩
      funext k
      by_cases hki : k = i
      · simp [hki]
      · rw [hk k hki]
        simp only [hji, if_false]
        have h1 : 1 - p i ^ 2 = (s * p j) ^ 2 := by
          rw [mul_pow]
          nlinarith
        rw [h1, Real.sqrt_sq hpj'.le, ← mul_assoc, hs, one_mul]
  · intro u hu
    rw [linearIndependent_unique_iff]
    intro h0
    have h1 := congrFun h0 i
    simp only [if_true, Pi.zero_apply] at h1
    rw [(hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) u).fderiv] at h1
    have h2 : (default : Fin 1) = 0 := rfl
    simp [h2] at h1

/-- The unit circle of the plane is a smooth manifold of dimension `1`: the four open half
circles on either side of the two axes are graphs, and they cover it. -/
theorem isSmoothManifold_circle :
    ({p : Fin 2 → ℝ | p 0 ^ 2 + p 1 ^ 2 = 1}).IsSmoothManifold 1 := by
  refine isSmoothManifold_of_forall_exists_isEmbedding one_pos fun x hx => ?_
  have hx' : x 0 ^ 2 + x 1 ^ 2 = 1 := hx
  have key : ∀ (i j : Fin 2) (_ : i ≠ j) (s : ℝ) (_ : s * s = 1) (_ : 0 < s * x j),
      ∃ (U : Set (Fin 1 → ℝ)) (W : Set (Fin 2 → ℝ)) (h : (Fin 1 → ℝ) → Fin 2 → ℝ),
      IsOpen U ∧ IsOpen W ∧ x ∈ W ∧ (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun u => h u a) U) ∧
      IsEmbedding (U.domRestrict h) ∧
      h '' U = {p : Fin 2 → ℝ | p 0 ^ 2 + p 1 ^ 2 = 1} ∩ W ∧
      ∀ u ∈ U, LinearIndependent ℝ fun k : Fin 1 => fun a : Fin 2 =>
        fderiv ℝ (fun w => h w a) u (Pi.single k 1) := by
    intro i j hij s hs hpos
    obtain ⟨U, h, hU, hsm, hemb, himg, hli⟩ := exists_graph_chart_circle hij hs
    exact ⟨U, {p | 0 < s * p j}, h, hU,
      isOpen_lt continuous_const (continuous_const.mul (continuous_apply j)), hpos, hsm, hemb,
      himg, hli⟩
  by_cases h1 : x 1 = 0
  · have h0 : x 0 ≠ 0 := by
      intro h
      rw [h, h1] at hx'
      norm_num at hx'
    rcases lt_or_gt_of_ne h0 with h | h
    · exact key 1 0 (by decide) (-1) (by norm_num) (by linarith)
    · exact key 1 0 (by decide) 1 (by norm_num) (by linarith)
  · rcases lt_or_gt_of_ne h1 with h | h
    · exact key 0 1 (by decide) (-1) (by norm_num) (by linarith)
    · exact key 0 1 (by decide) 1 (by norm_num) (by linarith)

/-! ### Subsets that are not smooth manifolds -/

/-- No subset is a smooth manifold of dimension `0`: the dimension is positive. -/
theorem not_isSmoothManifold_zero : ¬ M.IsSmoothManifold 0 := fun h => lt_irrefl 0 h.1

/-- A one-point subset of `ℝ^A` is not a smooth manifold of any dimension: a nonempty open
subset of `ℝⁿ`, `n > 0`, has more than one point. -/
theorem not_isSmoothManifold_singleton (x : A → ℝ) (n : ℕ) :
    ¬ ({x} : Set (A → ℝ)).IsSmoothManifold n := by
  rintro ⟨hn, H⟩
  obtain ⟨U, V, h, hU, hV, hxV, hsm, ⟨e, he⟩, hli⟩ := H ⟨x, rfl⟩
  have hsub : Subsingleton V :=
    ⟨fun p q => Subtype.ext (Subtype.ext ((p : ({x} : Set (A → ℝ))).2.trans
      (q : ({x} : Set (A → ℝ))).2.symm))⟩
  set u₀ : U := e.symm ⟨⟨x, rfl⟩, hxV⟩ with hu₀
  have hc : Continuous fun t : ℝ => (u₀ : Fin n → ℝ) + t • Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hmem : (fun t : ℝ => (u₀ : Fin n → ℝ) + t • Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) ⁻¹' U ∈
      𝓝 (0 : ℝ) := hc.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds u₀.2)
  obtain ⟨t, ht, ht0⟩ : ∃ t : ℝ, t ∈ (fun t : ℝ => (u₀ : Fin n → ℝ) +
      t • Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) ⁻¹' U ∧ t ∈ ({0}ᶜ : Set ℝ) :=
    Filter.nonempty_of_mem (f := 𝓝[≠] (0 : ℝ))
      (inter_mem (mem_nhdsWithin_of_mem_nhds hmem) self_mem_nhdsWithin)
  have hne : (⟨_, ht⟩ : U) ≠ u₀ := by
    intro heq
    have h1 := congrFun (congrArg Subtype.val heq) ⟨0, hn⟩
    simp at h1
    exact ht0 h1
  exact hne (e.injective (Subsingleton.elim _ _))

/-- The closed half-line `[0, ∞)` is not a smooth manifold of dimension `1`: the coordinate of a
local parametrization around the end point `0` would have a minimum there, so its derivative
would vanish. -/
theorem not_isSmoothManifold_halfLine :
    ¬ ({p : Fin 1 → ℝ | 0 ≤ p 0}).IsSmoothManifold 1 := by
  rintro ⟨-, H⟩
  obtain ⟨U, V, h, hU, hV, hxV, hsm, ⟨e, he⟩, hli⟩ :=
    H ⟨0, show (0 : ℝ) ≤ (0 : Fin 1 → ℝ) 0 from le_rfl⟩
  set u₀ : U := e.symm ⟨⟨0, show (0 : ℝ) ≤ (0 : Fin 1 → ℝ) 0 from le_rfl⟩, hxV⟩ with hu₀
  have h0 : h u₀ = 0 := by rw [← he, hu₀, e.apply_symm_apply]
  have hnn : ∀ u ∈ U, 0 ≤ h u 0 := fun u hu => by
    rw [← he ⟨u, hu⟩]
    exact (e ⟨u, hu⟩ : {p : Fin 1 → ℝ | 0 ≤ p 0}).2
  have hmin : IsLocalMin (fun w => h w 0) (u₀ : Fin 1 → ℝ) := by
    filter_upwards [hU.mem_nhds u₀.2] with w hw
    rw [h0]
    exact hnn w hw
  have hd : fderiv ℝ (fun w => h w 0) (u₀ : Fin 1 → ℝ) = 0 := hmin.fderiv_eq_zero
  have hli' := hli u₀ u₀.2
  rw [linearIndependent_unique_iff] at hli'
  apply hli'
  funext a
  have ha : a = 0 := Subsingleton.elim _ _
  rw [ha, hd]
  rfl

/-- The cuspidal cubic `y² = x³`, the image of `t ↦ (t², t³)`, is not a smooth manifold of
dimension `1`: along a local parametrization around the cusp `(0, 0)` the first coordinate has a
minimum and the second satisfies `y² = x³`, so both derivatives vanish at the cusp. -/
theorem not_isSmoothManifold_cusp :
    ¬ (range CoordinateChart.cuspCurve).IsSmoothManifold 1 := by
  rintro ⟨-, H⟩
  have hmem0 : (0 : Fin 2 → ℝ) ∈ range CoordinateChart.cuspCurve := by
    refine ⟨0, ?_⟩
    funext a
    fin_cases a <;> simp [CoordinateChart.cuspCurve]
  obtain ⟨U, V, h, hU, hV, hxV, hsm, ⟨e, he⟩, hli⟩ := H ⟨0, hmem0⟩
  set u₀ : U := e.symm ⟨⟨0, hmem0⟩, hxV⟩ with hu₀
  have h0 : h u₀ = 0 := by rw [← he, hu₀, e.apply_symm_apply]
  have hcusp : ∀ u ∈ U, h u 1 ^ 2 = h u 0 ^ 3 := fun u hu => by
    rw [← he ⟨u, hu⟩]
    exact CoordinateChart.sq_eq_cube_of_mem_range_cuspCurve
      ((e ⟨u, hu⟩ : V) : range CoordinateChart.cuspCurve).2
  have hnn : ∀ u ∈ U, 0 ≤ h u 0 := fun u hu => by
    by_contra hneg
    have h1 : h u 0 ^ 3 < 0 := Odd.pow_neg (by decide) (not_le.1 hneg)
    have h2 := sq_nonneg (h u 1)
    rw [hcusp u hu] at h2
    exact absurd h1 (not_lt.2 h2)
  have hmin : IsLocalMin (fun w => h w 0) (u₀ : Fin 1 → ℝ) := by
    filter_upwards [hU.mem_nhds u₀.2] with w hw
    rw [h0]
    exact hnn w hw
  have hd0 : fderiv ℝ (fun w => h w 0) (u₀ : Fin 1 → ℝ) = 0 := hmin.fderiv_eq_zero
  have hdiff : ∀ a : Fin 2, HasFDerivAt (fun w => h w a)
      (fderiv ℝ (fun w => h w a) (u₀ : Fin 1 → ℝ)) (u₀ : Fin 1 → ℝ) := fun a =>
    (((hsm a).differentiableOn (by simp)).differentiableAt (hU.mem_nhds u₀.2)).hasFDerivAt
  let ℓ : ℝ → Fin 1 → ℝ := fun t => (u₀ : Fin 1 → ℝ) + t • Pi.single (0 : Fin 1) (1 : ℝ)
  have hℓ0 : ℓ 0 = u₀ := by simp [ℓ]
  have hline : HasDerivAt ℓ (Pi.single (0 : Fin 1) (1 : ℝ)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • Pi.single (0 : Fin 1) (1 : ℝ))
        ((1 : ℝ) • Pi.single (0 : Fin 1) (1 : ℝ)) 0 := (hasDerivAt_id (0 : ℝ)).smul_const _
    rw [one_smul] at h1
    exact h1.const_add _
  have hcomp : ∀ a : Fin 2, HasDerivAt (fun t : ℝ => h (ℓ t) a)
      (fderiv ℝ (fun w => h w a) (u₀ : Fin 1 → ℝ) (Pi.single (0 : Fin 1) (1 : ℝ))) 0 := fun a => by
    have hd : HasFDerivAt (fun w => h w a) (fderiv ℝ (fun w => h w a) (u₀ : Fin 1 → ℝ))
        (ℓ 0) := by
      rw [hℓ0]
      exact hdiff a
    exact hd.comp_hasDerivAt 0 hline
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), h (ℓ t) 1 ^ 2 = h (ℓ t) 0 ^ 3 := by
    have hm : U ∈ 𝓝 (ℓ 0) := by
      rw [hℓ0]
      exact hU.mem_nhds u₀.2
    filter_upwards [hline.continuousAt.preimage_mem_nhds hm] with t ht
    exact hcusp _ ht
  have hψ := hcomp 0
  rw [hd0] at hψ
  have hd1 : fderiv ℝ (fun w => h w 1) (u₀ : Fin 1 → ℝ) (Pi.single (0 : Fin 1) (1 : ℝ)) = 0 :=
    CoordinateChart.deriv_eq_zero_of_sq_eq_cube (hcomp 1) hψ (by simp [hℓ0, h0])
      (by simp [hℓ0, h0]) hev
  have hli' := hli u₀ u₀.2
  rw [linearIndependent_unique_iff] at hli'
  apply hli'
  funext a
  fin_cases a
  · show fderiv ℝ (fun w => h w 0) (u₀ : Fin 1 → ℝ) (Pi.single default 1) = 0
    rw [hd0]
    rfl
  · exact hd1

end Set
