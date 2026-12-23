/-
The Poincaré lemma with compact supports, on boxes in a half-space.
-/
import Canon.Lemmas.Analysis.TranslationPrimitive
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The Poincaré lemma with supports in a box

A form with support in a box of `ℝⁿ` is integrated along one coordinate after another.  A closed
form on the whole space is, up to the exterior derivative of a form supported in the same box, a
multiple of one form of degree `n`, and exact in the other degrees; the same holds on a half-space
for forms tangentially zero on the wall.  On a half-space with no condition on the wall every
closed form with support in a box is the exterior derivative of one with support in the box.

## Main results

* `CompactPoincare.exists_isExactInBox_sub_smul`: the whole space.
* `CompactPoincare.exists_primitive_tangential`: a half-space, tangentially zero on the wall.
* `CompactPoincare.exists_primitive_halfSpace`: a half-space, no condition on the wall.
-/

open Set Filter MeasureTheory Function
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace CompactPoincare

variable {n q k : ℕ}

/-- Outside the box in some coordinate of index at least `j`, the form vanishes on `S`. -/
def SupportedInBox (S : Set (EuclideanSpace ℝ (Fin n))) (j : ℕ) (l r : Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ) : Prop :=
  ∀ x ∈ S, ∀ i : Fin n, j ≤ (i : ℕ) → x i ∉ Icc (l i) (r i) → θ x = 0

/-- The form vanishes on `S` on arguments among which is a coordinate vector of index below
`j`. -/
def AnnihilatedBelow (S : Set (EuclideanSpace ℝ (Fin n))) (j : ℕ)
    (θ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ) : Prop :=
  ∀ x ∈ S, ∀ (v : Fin q → EuclideanSpace ℝ (Fin n)) (m : Fin q) (i : Fin n), (i : ℕ) < j →
    v m = EuclideanSpace.single i 1 → θ x v = 0

/-- The form is the exterior derivative of one with support in the box; in degree zero, it is
zero. -/
def IsExactInBox (j : ℕ) (l r : Fin n → ℝ) : {q : ℕ} →
    (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ) → Prop
  | 0, θ => θ = 0
  | _ + 1, θ => ∃ β, ContDiff ℝ ∞ β ∧ SupportedInBox univ j l r β ∧ extDeriv β = θ

/-- The half-space of the points whose coordinate `j` is at least `a`. -/
def coordHalfSpace (j : Fin n) (a : ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {x | a ≤ x j}

/-- A coordinate half-space is convex. -/
theorem convex_coordHalfSpace (j : Fin n) (a : ℝ) : Convex ℝ (coordHalfSpace j a) :=
  (convex_Ici a).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) j).toLinearMap

/-- The points with coordinate `j` above `a` are interior to the half-space. -/
theorem coordHalfSpace_mem_nhds {j : Fin n} {a : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : a < x j) : coordHalfSpace j a ∈ 𝓝 x :=
  mem_of_superset ((isOpen_lt continuous_const
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).mem_nhds h)
      fun y (hy : a < y j) => (hy.le : a ≤ y j)

/-- A coordinate half-space has unique derivatives. -/
theorem uniqueDiffOn_coordHalfSpace (j : Fin n) (a : ℝ) :
    UniqueDiffOn ℝ (coordHalfSpace j a) := by
  refine uniqueDiffOn_convex (convex_coordHalfSpace j a)
    ⟨(a + 1) • EuclideanSpace.single j 1, mem_interior_iff_mem_nhds.2 ?_⟩
  exact coordHalfSpace_mem_nhds (by simp)

/-- The projection along the coordinate vector `j` onto its coordinate hyperplane. -/
def coordRemove (j : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.id ℝ _ -
    (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (EuclideanSpace.single j 1)

/-- The values of the projection. -/
theorem coordRemove_apply (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    coordRemove j x i = if i = j then 0 else x i := by
  by_cases h : i = j
  · subst h; simp [coordRemove]
  · simp [coordRemove, h]

/-- An alternating map killed by the coordinate vector `j` factors through the projection. -/
theorem compContinuousLinearMap_coordRemove {j : Fin n}
    {a : EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ}
    (h : ∀ (v : Fin q → EuclideanSpace ℝ (Fin n)) (m : Fin q),
      v m = EuclideanSpace.single j 1 → a v = 0) :
    a.compContinuousLinearMap (coordRemove j) = a := by
  refine ContinuousAlternatingMap.toAlternatingMap_injective
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext_alternating fun v _ => ?_)
  have hb : ∀ m, (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (v m) =
      EuclideanSpace.single (v m) (1 : ℝ) := fun m => by simp
  simp only [hb]
  show a (⇑(coordRemove j) ∘ fun m => EuclideanSpace.single (v m) (1 : ℝ)) =
    a fun m => EuclideanSpace.single (v m) (1 : ℝ)
  by_cases hj : ∃ m, v m = j
  · obtain ⟨m, hm⟩ := hj
    rw [h (fun m => EuclideanSpace.single (v m) (1 : ℝ)) m (by simp [hm]), a.map_coord_zero m]
    ext i
    by_cases hi : i = j <;> simp [coordRemove_apply, hm, hi]
  · push Not at hj
    congr 1
    funext m
    ext i
    by_cases hi : i = j
    · subst hi
      simp [coordRemove_apply, Ne.symm (hj m)]
    · simp [coordRemove_apply, hi]

/-- The exterior derivative of the zero form vanishes. -/
theorem extDeriv_zero_form (x : EuclideanSpace ℝ (Fin n)) :
    extDeriv (fun _ => (0 : EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ)) x = 0 := by
  rw [extDeriv, fderiv_fun_const]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ _ ℝ)

/-- A closed form of degree zero is constant. -/
theorem apply_eq_of_extDeriv_eq_zero
    {θ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hd : ∀ x, extDeriv θ x = 0) (x y : EuclideanSpace ℝ (Fin n)) :
    θ x = θ y := by
  have hg : Differentiable ℝ fun y => θ y ![] := fun z =>
    (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ℝ ![]).differentiableAt.comp z
      (hθ.differentiable (by simp) z)
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Subsingleton.elim v ![]]
  refine is_const_of_fderiv_eq_zero hg (fun z => ContinuousLinearMap.ext fun u => ?_) x y
  have h := congrArg (fun a => a ![u]) (hd z)
  rw [extDeriv_apply (hθ.differentiable (by simp) z)] at h
  have hrem : ∀ i : Fin 1, i.removeNth ![u] = (![] : Fin 0 → EuclideanSpace ℝ (Fin n)) :=
    fun i => Subsingleton.elim _ _
  simpa [hrem] using h

variable {l r : Fin n → ℝ}

/-- Outside the box, a supported form vanishes nearby. -/
theorem SupportedInBox.eventually_eq_zero {S : Set (EuclideanSpace ℝ (Fin n))} {j : ℕ}
    {θ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ}
    (h : SupportedInBox S j l r θ) {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} (hi : j ≤ (i : ℕ))
    (hx : x i ∉ Icc (l i) (r i)) : θ =ᶠ[𝓝[S] x] fun _ => 0 := by
  have hp : ∀ᶠ y in 𝓝 x, y i ∉ Icc (l i) (r i) :=
    (isClosed_Icc.isOpen_compl.preimage
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).mem_nhds hx
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hp] with y hy hyi
  exact h y hy i hi hyi

/-- The translation primitive, with the opposite sign, of a closed form on a coordinate half-space
with support in a box.  It is killed by the coordinate vectors up to `j` and is independent of the
coordinate `j` below the box. -/
theorem exists_primitive_halfSpace_along (j : Fin n) {a : ℝ} (har : a ≤ r j)
    {θ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hθ : ContDiffOn ℝ ∞ θ (coordHalfSpace j a))
    (hc : ∀ x ∈ coordHalfSpace j a, extDerivWithin θ (coordHalfSpace j a) x = 0)
    (hs : SupportedInBox (coordHalfSpace j a) j l r θ)
    (ha : AnnihilatedBelow (coordHalfSpace j a) j θ) :
    ∃ β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ,
      ContDiffOn ℝ ∞ β (coordHalfSpace j a) ∧
      (∀ x ∈ coordHalfSpace j a, extDerivWithin β (coordHalfSpace j a) x = θ x) ∧
      AnnihilatedBelow (coordHalfSpace j a) ((j : ℕ) + 1) β ∧
      SupportedInBox (coordHalfSpace j a) ((j : ℕ) + 1) l r β ∧
      (∀ x ∈ coordHalfSpace j a, r j < x j → β x = 0) ∧
      ∀ x ∈ coordHalfSpace j a, x j < l j →
        β x = β (coordRemove j x + a • EuclideanSpace.single j 1) := by
  set S := coordHalfSpace j a
  set e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1 with he
  set T : ℝ := r j - a + 1 with hT
  have hT0 : 0 < T := by linarith
  set w : EuclideanSpace ℝ (Fin n) := T • e with hwdef
  have hS := convex_coordHalfSpace j a
  have hu := uniqueDiffOn_coordHalfSpace j a
  have hwS : ∀ x ∈ S, x + w ∈ S := fun x hx => by
    show a ≤ (x + w) j
    have : a ≤ x j := hx
    simp [hwdef, he]
    linarith
  set F := ConvexPrimitive.translationPrimitive w θ
  have hF := ConvexPrimitive.contDiffOn_translationPrimitive hS hu hwS hθ
  have hval := fun {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) (v : Fin k → _) =>
    ConvexPrimitive.translationPrimitive_apply (w := w) hS hwS hθ hx v
  have hseg : ∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, x + t • w ∈ S := fun x hx t ht =>
    ConvexPrimitive.add_smul_mem_of_translation hS hwS hx ht
  -- the primitive vanishes where the integrand does
  have hzero : ∀ x ∈ S, (∀ t ∈ Icc (0 : ℝ) 1, θ (x + t • w) = 0) → F x = 0 := fun x hx h => by
    refine ContinuousAlternatingMap.ext fun v => (hval hx v).trans ?_
    refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le zero_le_one] at ht
    rw [h t ht]
    rfl
  refine ⟨fun x => (-1 : ℝ) • F x, hF.const_smul (-1), fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · rw [extDerivWithin_fun_smul _ _ (hu x hx),
      ConvexPrimitive.extDerivWithin_translationPrimitive hS hu hwS hθ hc hx]
    have hz : θ (x + w) = 0 := by
      refine hs _ (hwS x hx) j le_rfl fun h => ?_
      have h1 : a ≤ x j := hx
      have h2 := h.2
      simp [hwdef, he] at h2
      linarith
    rw [hz, zero_sub, neg_one_smul, neg_neg]
  · intro x hx v m i hi hv
    show (-1 : ℝ) • F x v = 0
    rw [hval hx v]
    refine smul_eq_zero_of_right _ ((intervalIntegral.integral_congr fun t ht => ?_).trans
      intervalIntegral.integral_zero)
    rw [uIcc_of_le zero_le_one] at ht
    rcases eq_or_ne i j with rfl | hij
    · show (θ (x + t • w)).curryLeft (T • e) v = 0
      rw [map_smul]
      refine smul_eq_zero_of_right T ((θ (x + t • w)).map_eq_zero_of_eq (Matrix.vecCons e v)
        (i := (0 : Fin (k + 1))) (j := m.succ) ?_ (Fin.succ_ne_zero m).symm)
      simp [hv, he]
    · exact ha _ (hseg x hx t ht) _ m.succ i
        (lt_of_le_of_ne (Nat.lt_succ_iff.1 hi) fun h => hij (Fin.ext h)) (by simpa using hv)
  · intro x hx i hi hxi
    show (-1 : ℝ) • F x = 0
    rw [hzero x hx fun t ht => hs _ (hseg x hx t ht) i (by omega) ?_, smul_zero]
    have hij : i ≠ j := fun h => by rw [h] at hi; omega
    simpa [hwdef, he, hij] using hxi
  · intro x hx hxr
    show (-1 : ℝ) • F x = 0
    rw [hzero x hx fun t ht => hs _ (hseg x hx t ht) j le_rfl fun h => ?_, smul_zero]
    have h2 := h.2
    simp [hwdef, he] at h2
    nlinarith [ht.1]
  · intro x hx hxl
    set y := coordRemove j x + a • e with hy
    have hyS : y ∈ S := by
      show a ≤ y j
      simp [hy, he, coordRemove_apply]
    show (-1 : ℝ) • F x = (-1 : ℝ) • F y
    congr 1
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [hval hx v, hval hyS v]
    set g : ℝ → ℝ := fun s => θ (coordRemove j x + s • e) (Matrix.vecCons w v)
    have hsupp : support g ⊆ Icc (l j) (r j) ∪ Iio a := fun s hgs => by
      by_contra hne
      simp only [mem_union, mem_Iio, not_or, not_lt] at hne
      refine hgs ?_
      show θ _ _ = 0
      rw [hs (coordRemove j x + s • e)
        (show a ≤ (coordRemove j x + s • e) j by simp [he, coordRemove_apply]; exact hne.2) j le_rfl
        (by simpa [he, coordRemove_apply] using hne.1)]
      rfl
    -- both integrals are the integral over the line
    have key : ∀ c, a ≤ c → c < l j →
        ∫ t in (0 : ℝ)..1, g (c + T * t) = T⁻¹ • ∫ s in a..a + T, g s := fun c hca hcl => by
      rw [intervalIntegral.integral_comp_add_mul g hT0.ne']
      simp only [mul_zero, add_zero, mul_one]
      congr 1
      have hgc : ContinuousOn g (Ici a) :=
        (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ℝ
          (Matrix.vecCons w v)).continuous.comp_continuousOn
          (hθ.continuousOn.comp (by fun_prop : Continuous fun s : ℝ =>
            coordRemove j x + s • e).continuousOn fun s hs' =>
              show a ≤ (coordRemove j x + s • e) j by simpa [he, coordRemove_apply] using hs')
      have hgi : ∀ u v, a ≤ u → u ≤ v → IntervalIntegrable g volume u v := fun u v hu huv =>
        (hgc.mono fun s hs' => mem_Ici.2 (hu.trans hs'.1)).intervalIntegrable_of_Icc huv
      have hout : ∀ u v, a ≤ u → u ≤ v → (v ≤ l j ∨ r j < u) → ∫ s in u..v, g s = 0 := by
        intro u v hu huv hcase
        refine intervalIntegral.integral_zero_ae ?_
        have hae : ∀ᵐ s : ℝ, s ≠ v := Measure.ae_ne volume v
        filter_upwards [hae] with s hsv hs'
        rw [uIoc_of_le huv] at hs'
        by_contra hgs
        rcases hsupp hgs with h | h
        · rcases hcase with hv | hv
          · exact hsv (le_antisymm hs'.2 (hv.trans h.1))
          · linarith [hs'.1, h.2]
        · linarith [hs'.1, mem_Iio.1 h]
      have e1 : ∫ s in c..c + T, g s = ∫ s in a..c + T, g s := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hgi a c le_rfl hca)
          (hgi c (c + T) hca (by linarith)), hout a c le_rfl hca (Or.inl hcl.le), zero_add]
      rw [e1, ← intervalIntegral.integral_add_adjacent_intervals
          (hgi a (a + T) le_rfl (by linarith)) (hgi (a + T) (c + T) (by linarith) (by linarith)),
        hout (a + T) (c + T) (by linarith) (by linarith) (Or.inr (by linarith)), add_zero]
    have hline : ∀ z, coordRemove j z = coordRemove j x → ∀ t : ℝ,
        θ (z + t • w) (Matrix.vecCons w v) = g (z j + T * t) := fun z hz t => by
      show _ = θ (coordRemove j x + (z j + T * t) • e) _
      rw [← hz]
      congr 2
      ext i
      by_cases hi : i = j
      · subst hi; simp [hwdef, he, coordRemove_apply, mul_comm]
      · simp [hwdef, he, coordRemove_apply, hi]
    have hyr : coordRemove j y = coordRemove j x := by
      ext i
      by_cases hi : i = j <;> simp [hy, he, coordRemove_apply, hi]
    have hxa : a ≤ x j := hx
    have hyj : y j = a := by simp [hy, he, coordRemove_apply]
    simp only [hline x rfl, hline y hyr, hyj]
    rw [key (x j) hxa hxl, key a le_rfl (hxa.trans_lt hxl)]

/-- The cut-off of an interval: one up to its middle, zero beyond it. -/
def cutoff (l r t : ℝ) : ℝ := Real.smoothTransition (2 * (r - t) / (r - l))

/-- The cut-off is one up to the middle of the interval. -/
theorem cutoff_of_le {l r t : ℝ} (hlr : l < r) (h : 2 * t ≤ l + r) : cutoff l r t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

/-- The cut-off is zero beyond the interval. -/
theorem cutoff_of_ge {l r t : ℝ} (hlr : l < r) (h : r ≤ t) : cutoff l r t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- The cut-off of a coordinate is smooth. -/
theorem contDiff_cutoff (j : Fin n) :
    ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin n) => cutoff (l j) (r j) (x j) := by
  have h : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin n) => x j :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_const.sub h)).div_const _)

/-- One step along the coordinate `j`: a closed form on the half-space, tangentially zero on
its wall, is an exterior derivative plus that of the cut-off times a closed form on the whole
space which is killed by the coordinate `j` as well. -/
theorem exists_fibre_decomposition (j : Fin n) {a : ℝ} (hal : a ≤ l j) (hlr : l j < r j)
    {θ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hθ : ContDiffOn ℝ ∞ θ (coordHalfSpace j a))
    (hc : ∀ x ∈ coordHalfSpace j a, extDerivWithin θ (coordHalfSpace j a) x = 0)
    (hs : SupportedInBox (coordHalfSpace j a) j l r θ)
    (ha : AnnihilatedBelow (coordHalfSpace j a) j θ)
    (hw : ∀ x, x j = a → ∀ v : Fin (k + 1) → EuclideanSpace ℝ (Fin n), (∀ m, v m j = 0) →
      θ x v = 0) :
    ∃ (β P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ),
      ContDiffOn ℝ ∞ β (coordHalfSpace j a) ∧ SupportedInBox (coordHalfSpace j a) j l r β ∧
      (∀ x, x j = a → ∀ v : Fin k → EuclideanSpace ℝ (Fin n), (∀ m, v m j = 0) → β x v = 0) ∧
      ContDiff ℝ ∞ P ∧ (∀ x, extDeriv P x = 0) ∧ SupportedInBox univ ((j : ℕ) + 1) l r P ∧
      AnnihilatedBelow univ ((j : ℕ) + 1) P ∧
      ∀ x ∈ coordHalfSpace j a, extDerivWithin β (coordHalfSpace j a) x +
        extDeriv (fun y => cutoff (l j) (r j) (y j) • P y) x = θ x := by
  set S := coordHalfSpace j a
  obtain ⟨β, hβ, hβd, hβa, hβs, hβr, hβl⟩ :=
    exists_primitive_halfSpace_along j (hal.trans hlr.le) hθ hc hs ha
  set e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1 with he
  set ρ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x => coordRemove j x + a • e with hρ
  have hρS : ∀ x, ρ x ∈ S := fun x => show a ≤ ρ x j by simp [hρ, he, coordRemove_apply]
  have hρi : ∀ x i, i ≠ j → ρ x i = x i := fun x i hi => by
    simp [hρ, he, coordRemove_apply, hi]
  set P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ :=
    fun x => (β (ρ x)).compContinuousLinearMap (coordRemove j) with hP
  have hρc : ContDiff ℝ ∞ ρ := (coordRemove j).contDiff.add contDiff_const
  have hρd : ∀ x, fderivWithin ℝ ρ univ x = coordRemove j := fun x => by
    rw [fderivWithin_univ]
    exact ((coordRemove j).hasFDerivAt.add_const _).fderiv
  have hPc : ContDiff ℝ ∞ P := by
    refine contDiffOn_univ.1 ?_
    exact (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (coordRemove j)).contDiff.comp_contDiffOn
        (hβ.comp hρc.contDiffOn fun x _ => hρS x)
  have hPd : ∀ x, extDeriv P x = 0 := fun x => by
    have h : P = fun x => (β (ρ x)).compContinuousLinearMap (fderivWithin ℝ ρ univ x) :=
      funext fun x => by rw [hρd]
    rw [← extDerivWithin_univ, h, extDerivWithin_pullback (r := ∞)
      ((hβ.differentiableOn (by simp)) _ (hρS x)) hρc.contDiffAt.contDiffWithinAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
      uniqueDiffOn_univ (by simp) (mem_univ x) (fun y _ => hρS y), hρd, hβd _ (hρS x)]
    refine ContinuousAlternatingMap.ext fun v => hw _ ?_ _ fun m => ?_
    · simp [hρ, he, coordRemove_apply]
    · simp [coordRemove_apply]
  have hPs : SupportedInBox univ ((j : ℕ) + 1) l r P := fun x _ i hi hxi => by
    have hij : i ≠ j := fun h => by rw [h] at hi; omega
    rw [hP]
    simp only [hβs _ (hρS x) i hi (by rwa [hρi x i hij])]
    rfl
  have hPa : AnnihilatedBelow univ ((j : ℕ) + 1) P := fun x _ v m i hi hv => by
    show β (ρ x) (⇑(coordRemove j) ∘ v) = 0
    rcases eq_or_ne i j with rfl | hij
    · refine (β (ρ x)).map_coord_zero m ?_
      ext p
      simp [hv, coordRemove_apply]
    · refine hβa _ (hρS x) _ m i hi ?_
      ext p
      by_cases hp : p = j <;> simp [hv, coordRemove_apply, hp, Ne.symm hij]
  set χ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => cutoff (l j) (r j) (y j)
  have hχ : ContDiff ℝ ∞ χ := contDiff_cutoff j
  have hχP : ContDiff ℝ ∞ fun y => χ y • P y := hχ.smul hPc
  have hu := uniqueDiffOn_coordHalfSpace j a
  refine ⟨fun x => β x + (-1 : ℝ) • (χ x • P x), P,
    hβ.add ((hχP.const_smul (-1 : ℝ)).contDiffOn), ?_, ?_, hPc, hPd, hPs, hPa,
    fun x hx => ?_⟩
  · intro x hx i hi hxi
    show β x + (-1 : ℝ) • (χ x • P x) = 0
    rcases eq_or_ne i j with rfl | hij
    · rcases not_and_or.1 hxi with h | h
      · have hxl : x i < l i := not_le.1 h
        have hx' : P x = β x := by
          show (β (ρ x)).compContinuousLinearMap _ = β x
          rw [← hβl x hx hxl]
          exact compContinuousLinearMap_coordRemove fun v m hv =>
            hβa x hx v m i (Nat.lt_succ_self _) hv
        rw [show χ x = 1 from cutoff_of_le hlr (by linarith), one_smul, hx', neg_one_smul,
          add_neg_cancel]
      · have hxr : r i < x i := not_le.1 h
        rw [hβr x hx hxr, show χ x = 0 from cutoff_of_ge hlr hxr.le, zero_smul, smul_zero,
          add_zero]
    · have hi' : (j : ℕ) + 1 ≤ i :=
        Nat.succ_le_of_lt (lt_of_le_of_ne hi fun h => hij (Fin.ext h.symm))
      rw [hβs x hx i hi' hxi, hPs x (mem_univ x) i hi' hxi, smul_zero, smul_zero, add_zero]
  · intro x hx v hv
    show β x v + (-1 : ℝ) • (χ x • β (ρ x) (⇑(coordRemove j) ∘ v)) = 0
    have h1 : ρ x = x := by
      ext i
      by_cases hi : i = j <;> simp [hρ, he, coordRemove_apply, hi, hx]
    have h2 : ⇑(coordRemove j) ∘ v = v := by
      funext m
      ext i
      by_cases hi : i = j <;> simp [coordRemove_apply, hi, hv m]
    have h3 : χ x = 1 := cutoff_of_le hlr (by rw [hx]; linarith)
    rw [h1, h2, h3, one_smul, neg_one_smul, add_neg_cancel]
  · have hd : DifferentiableWithinAt ℝ (fun y => χ y • P y) S x :=
      (hχP.differentiable (by simp) x).differentiableWithinAt
    have hd' : DifferentiableWithinAt ℝ (fun y => (-1 : ℝ) • (χ y • P y)) S x :=
      hd.const_smul (-1 : ℝ)
    rw [extDerivWithin_fun_add (hu x hx) (hβ.differentiableOn (by simp) x hx) hd',
      extDerivWithin_fun_smul _ _ (hu x hx), hβd x hx, neg_one_smul]
    have : extDerivWithin (fun y => χ y • P y) S x = extDeriv (fun y => χ y • P y) x := by
      rw [extDerivWithin, extDeriv, (hχP.differentiable (by simp) x).fderivWithin (hu x hx)]
    rw [this, neg_add_cancel_right]

/-- The exterior derivative of the cut-off times a form exact in the box in the later coordinates
is that of a form supported in the box and zero below the middle. -/
theorem exists_primitive_cutoff (j : Fin n) (hlr : l j < r j) {k : ℕ}
    {P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    (hP : IsExactInBox ((j : ℕ) + 1) l r P) :
    ∃ ε : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ,
      ContDiff ℝ ∞ ε ∧ SupportedInBox univ j l r ε ∧ (∀ x, 2 * x j < l j + r j → ε x = 0) ∧
      ∀ x, extDeriv ε x = extDeriv (fun y => cutoff (l j) (r j) (y j) • P y) x := by
  set χ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => cutoff (l j) (r j) (y j)
  have hχ : ContDiff ℝ ∞ χ := contDiff_cutoff j
  cases k with
  | zero =>
    refine ⟨fun _ => 0, contDiff_const, fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun x => ?_⟩
    have h : P = 0 := hP
    simp [h]
  | succ m =>
    obtain ⟨γ, hγ, hγs, hγd⟩ : ∃ γ, ContDiff ℝ ∞ γ ∧ SupportedInBox univ ((j : ℕ) + 1) l r γ ∧
      extDeriv γ = P := hP
    have hd : ∀ {p : ℕ} {f : EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℝ}, ContDiff ℝ ∞ f →
          ContDiff ℝ ∞ (extDeriv f) := fun {p f} hf =>
      (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (EuclideanSpace ℝ (Fin n)) ℝ).contDiff
        |>.comp (hf.fderiv_right (by simp))
    have hχγ : ContDiff ℝ ∞ fun y => χ y • γ y := hχ.smul hγ
    refine ⟨fun y => χ y • extDeriv γ y + (-1 : ℝ) • extDeriv (fun y => χ y • γ y) y,
      (hχ.smul (hd hγ)).add ((hd hχγ).const_smul (-1 : ℝ)), ?_, fun x hx => ?_, fun x => ?_⟩
    · intro x _ i hi hxi
      have hzero : (fun y => χ y • γ y) =ᶠ[𝓝 x] (fun _ => 0) →
          χ x • extDeriv γ x = 0 →
          χ x • extDeriv γ x + (-1 : ℝ) • extDeriv (fun y => χ y • γ y) x = 0 := fun h h' => by
        rw [h', h.extDeriv_eq, extDeriv_zero_form, smul_zero, add_zero]
      rcases eq_or_ne i j with rfl | hij
      · rcases not_and_or.1 hxi with h | h
        · have hev : (fun y => χ y • γ y) =ᶠ[𝓝 x] γ := by
            filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.eventually
              (Iio_mem_nhds (not_le.1 h))] with y hy
            rw [show χ y = 1 from cutoff_of_le hlr (by linarith [show y i < l i from hy]), one_smul]
          show χ x • extDeriv γ x + (-1 : ℝ) • extDeriv (fun y => χ y • γ y) x = 0
          rw [hev.extDeriv_eq, show χ x = 1 from cutoff_of_le hlr (by linarith [not_le.1 h]),
            one_smul, neg_one_smul, add_neg_cancel]
        · refine hzero ?_ ?_
          · filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.eventually
              (Ioi_mem_nhds (not_le.1 h))] with y hy
            rw [show χ y = 0 from cutoff_of_ge hlr (show r i < y i from hy).le, zero_smul]
          · rw [show χ x = 0 from cutoff_of_ge hlr (not_le.1 h).le, zero_smul]
      · have hi' : (j : ℕ) + 1 ≤ i :=
          Nat.succ_le_of_lt (lt_of_le_of_ne hi fun h => hij (Fin.ext h.symm))
        have hev : γ =ᶠ[𝓝 x] fun _ => 0 := by
          simpa [nhdsWithin_univ] using hγs.eventually_eq_zero hi' hxi
        refine hzero (hev.mono fun y hy => ?_) ?_
        · show χ y • γ y = 0
          rw [hy, smul_zero]
        · rw [hev.extDeriv_eq, extDeriv_zero_form, smul_zero]
    · have hev : (fun y => χ y • γ y) =ᶠ[𝓝 x] γ := by
        filter_upwards [((continuous_const.mul
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).continuousAt (x := x)).eventually_lt_const
            hx] with y hy
        rw [show χ y = 1 from cutoff_of_le hlr (le_of_lt hy), one_smul]
      show χ x • extDeriv γ x + (-1 : ℝ) • extDeriv (fun y => χ y • γ y) x = 0
      rw [hev.extDeriv_eq, show χ x = 1 from cutoff_of_le hlr hx.le,
        one_smul, neg_one_smul, add_neg_cancel]
    · have h1 : ContDiff ℝ ∞ fun y => χ y • extDeriv γ y := hχ.smul (hd hγ)
      have h2 : extDeriv (fun y => (-1 : ℝ) • extDeriv (fun z => χ z • γ z) y) x =
          (-1 : ℝ) • extDeriv (extDeriv fun z => χ z • γ z) x := extDeriv_smul _ _
      rw [extDeriv_fun_add (h1.differentiable (by simp) x)
          (((hd hχγ).const_smul (-1 : ℝ)).differentiable (by simp) x), h2,
        extDeriv_extDeriv_apply (r := ∞) hχγ.contDiffAt
          (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top),
        smul_zero, add_zero, hγd]

variable (hlr : ∀ i, l i < r i)

include hlr in
/-- **The Poincaré lemma with supports in a box.**  Closed forms of degree `q` killed by the first
`j` coordinate vectors, with support in the box in the other coordinates, are exact with such
supports up to multiples of one form, which is zero unless `q + j = n`. -/
theorem exists_isExactInBox_sub_smul (j q : ℕ) (hj : j ≤ n) :
    ∃ Ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ,
      ContDiff ℝ ∞ Ω ∧ (q + j ≠ n → Ω = 0) ∧
      ∀ θ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ,
        ContDiff ℝ ∞ θ → (∀ x, extDeriv θ x = 0) → SupportedInBox univ j l r θ →
        AnnihilatedBelow univ j θ → ∃ c : ℝ, IsExactInBox j l r (θ - c • Ω) := by
  induction hj using Nat.decreasingInduction generalizing q with
  | self =>
    cases q with
    | zero =>
      refine ⟨fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) 1, contDiff_const,
        fun h => absurd (zero_add n) h, fun θ hθ hd _ _ => ⟨θ 0 ![], funext fun x => ?_⟩⟩
      refine ContinuousAlternatingMap.ext fun v => ?_
      rw [Subsingleton.elim v ![]]
      simp [apply_eq_of_extDeriv_eq_zero hθ hd x 0]
    | succ m =>
      refine ⟨0, contDiff_const, fun _ => rfl, fun θ _ _ _ ha => ⟨0, fun _ => 0, contDiff_const,
        fun _ _ _ _ _ => rfl, funext fun x => ?_⟩⟩
      have h : θ x = 0 := by
        refine ContinuousAlternatingMap.toAlternatingMap_injective
          ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext_alternating fun v _ => ?_)
        simpa using ha x (mem_univ x) (fun m => EuclideanSpace.single (v m) 1) 0 (v 0) (v 0).2 rfl
      rw [extDeriv_zero_form]
      simp [h]
  | @of_succ j hjn ih =>
    set J : Fin n := ⟨j, hjn⟩
    set χ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => cutoff (l J) (r J) (y J)
    have hχ : ContDiff ℝ ∞ χ := contDiff_cutoff J
    cases q with
    | zero =>
      refine ⟨0, contDiff_const, fun _ => rfl, fun θ hθ hd hs _ => ⟨0, ?_⟩⟩
      rw [zero_smul, sub_zero]
      funext x
      rw [apply_eq_of_extDeriv_eq_zero hθ hd x ((r J + 1) • EuclideanSpace.single J (1 : ℝ)),
        hs _ (mem_univ _) J le_rfl (by simp)]
      rfl
    | succ m =>
      obtain ⟨Ω', hΩ', hΩ0, hIH⟩ := ih m
      have hχΩ : ContDiff ℝ ∞ fun y => χ y • Ω' y := hχ.smul hΩ'
      refine ⟨extDeriv fun y => χ y • Ω' y,
        (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (EuclideanSpace ℝ (Fin n)) ℝ).contDiff
          |>.comp (hχΩ.fderiv_right (by simp)), fun h => ?_, fun θ hθ hd hs ha => ?_⟩
      · funext x
        rw [show (fun y => χ y • Ω' y) = fun _ => 0 from
          funext fun y => by simp [hΩ0 (by omega)], extDeriv_zero_form]
        rfl
      set a := l J - 1 with hadef
      set S := coordHalfSpace J a
      have hu := uniqueDiffOn_coordHalfSpace J a
      obtain ⟨β, P, hβ, hβs, -, hP, hPd, hPs, hPa, heq⟩ := exists_fibre_decomposition
        (l := l) (r := r) J (a := a) (by linarith) (hlr J) hθ.contDiffOn
        (fun x hx => by
          rw [extDerivWithin, (hθ.differentiable (by simp) x).fderivWithin (hu x hx)]
          exact hd x)
        (fun x _ => hs x (mem_univ x)) (fun x _ => ha x (mem_univ x))
        (fun x hx v _ => by
          rw [hs x (mem_univ x) J le_rfl (fun h => by rw [hx] at h; linarith [h.1])]
          rfl)
      -- extension of the primitive by zero
      set β' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin m]→L[ℝ] ℝ :=
        fun x => if a < x J then β x else 0 with hβ'
      have hlow : ∀ x, x J < l J → β' =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
        filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) J).continuous.continuousAt.eventually
          (Iio_mem_nhds hx)] with y hy
        show (if a < y J then β y else 0) = 0
        split_ifs with h
        · exact hβs y h.le J le_rfl fun hI => absurd hI.1 (not_le.2 hy)
        · rfl
      have hhigh : ∀ x, a < x J → β' =ᶠ[𝓝 x] β := fun x hx => by
        filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) J).continuous.continuousAt.eventually
          (Ioi_mem_nhds hx)] with y hy
        exact if_pos hy
      have hβ'c : ContDiff ℝ ∞ β' := contDiff_iff_contDiffAt.2 fun x => by
        rcases lt_or_ge a (x J) with h | h
        · exact (hβ.contDiffAt (coordHalfSpace_mem_nhds h)).congr_of_eventuallyEq (hhigh x h)
        · exact contDiffAt_const.congr_of_eventuallyEq (hlow x (by linarith))
      have hβ'd : ∀ x, extDeriv β' x + extDeriv (fun y => χ y • P y) x = θ x := fun x => by
        rcases lt_or_ge a (x J) with h | h
        · rw [(hhigh x h).extDeriv_eq, ← heq x h.le]
          congr 1
          rw [extDeriv, extDerivWithin, fderivWithin_of_mem_nhds (coordHalfSpace_mem_nhds h)]
        · have hxl : x J < l J := by linarith
          have hev : (fun y => χ y • P y) =ᶠ[𝓝 x] P := by
            filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) J).continuous.continuousAt.eventually
              (Iio_mem_nhds hxl)] with y hy
            rw [show χ y = 1 from cutoff_of_le (hlr J)
              (by linarith [show y J < l J from hy, hlr J]), one_smul]
          rw [(hlow x hxl).extDeriv_eq, hev.extDeriv_eq, hPd,
            hs x (mem_univ x) J le_rfl fun hI => absurd hI.1 (not_le.2 hxl),
            extDeriv_zero_form, add_zero]
      obtain ⟨c, hc⟩ := hIH P hP hPd hPs hPa
      obtain ⟨ε, hε, hεs, -, hεd⟩ := exists_primitive_cutoff J (hlr J) hc
      refine ⟨c, β' + ε, hβ'c.add hε, fun x _ i hi hxi => ?_, funext fun x => ?_⟩
      · show β' x + ε x = 0
        rw [hεs x (mem_univ x) i hi hxi, add_zero]
        show (if a < x J then β x else 0) = 0
        split_ifs with h
        · exact hβs x h.le i hi hxi
        · rfl
      · rw [extDeriv_add (hβ'c.differentiable (by simp) x) (hε.differentiable (by simp) x), hεd x]
        show _ = θ x - c • extDeriv (fun y => χ y • Ω' y) x
        rw [← hβ'd x, eq_sub_iff_add_eq, add_assoc]
        congr 1
        have h1 : ContDiff ℝ ∞ fun y => χ y • (P y - c • Ω' y) :=
          hχ.smul (hP.sub (hΩ'.const_smul c))
        rw [← extDeriv_smul]
        refine (extDeriv_fun_add (h1.differentiable (by simp) x)
          ((hχΩ.const_smul c).differentiable (by simp) x)).symm.trans ?_
        congr 1
        funext y
        show χ y • (P y - c • Ω' y) + c • χ y • Ω' y = χ y • P y
        rw [smul_sub, smul_comm c, sub_add_cancel]

include hlr in
/-- **The Poincaré lemma with supports in a box of a half-space, tangentially zero on the wall.**
Closed forms are exact with such supports and the same condition on the wall up to multiples of
one form, which is zero except in degree `n`. -/
theorem exists_primitive_tangential [NeZero n] (hl0 : l 0 = 0) (k : ℕ) :
    ∃ Ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ,
      (k + 1 ≠ n → Ω = 0) ∧
      ∀ θ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ,
        ContDiffOn ℝ ∞ θ (coordHalfSpace 0 0) →
        (∀ x ∈ coordHalfSpace 0 0, extDerivWithin θ (coordHalfSpace 0 0) x = 0) →
        SupportedInBox (coordHalfSpace 0 0) 0 l r θ →
        (∀ x, x 0 = 0 → ∀ v : Fin (k + 1) → EuclideanSpace ℝ (Fin n), (∀ m, v m 0 = 0) →
          θ x v = 0) →
        ∃ (c : ℝ) (β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ),
          ContDiffOn ℝ ∞ β (coordHalfSpace 0 0) ∧ SupportedInBox (coordHalfSpace 0 0) 0 l r β ∧
          (∀ x, x 0 = 0 → ∀ v : Fin k → EuclideanSpace ℝ (Fin n), (∀ m, v m 0 = 0) →
            β x v = 0) ∧
          ∀ x ∈ coordHalfSpace 0 0,
            extDerivWithin β (coordHalfSpace 0 0) x = θ x - c • Ω x := by
  obtain ⟨Ω', hΩ', hΩ0, hIH⟩ :=
    exists_isExactInBox_sub_smul hlr 1 k (Nat.one_le_iff_ne_zero.2 (NeZero.ne n))
  set χ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => cutoff (l 0) (r 0) (y 0)
  have hχ : ContDiff ℝ ∞ χ := contDiff_cutoff 0
  refine ⟨extDeriv fun y => χ y • Ω' y, fun h => funext fun x => by
      rw [show (fun y => χ y • Ω' y) = fun _ => 0 from funext fun y => by simp [hΩ0 h],
        extDeriv_zero_form]
      rfl,
    fun θ hθ hd hs hw => ?_⟩
  set S : Set (EuclideanSpace ℝ (Fin n)) := coordHalfSpace 0 0
  have hu := uniqueDiffOn_coordHalfSpace (0 : Fin n) 0
  obtain ⟨β, P, hβ, hβs, hβw, hP, hPd, hPs, hPa, heq⟩ := exists_fibre_decomposition
    (l := l) (r := r) (0 : Fin n) (a := 0) hl0.ge (hlr 0) hθ hd (by simpa using hs)
    (fun x _ v m i hi => absurd hi (by simp)) hw
  obtain ⟨c, hc⟩ := hIH P hP hPd (by simpa using hPs) (by simpa using hPa)
  obtain ⟨ε, hε, hεs, hεl, hεd⟩ :=
    exists_primitive_cutoff (0 : Fin n) (hlr 0) (P := P - c • Ω') (by simpa using hc)
  refine ⟨c, fun x => β x + ε x, hβ.add hε.contDiffOn, fun x hx i hi hxi => ?_,
    fun x hx v hv => ?_, fun x hx => ?_⟩
  · show β x + ε x = 0
    rw [hβs x hx i (by simp) hxi, hεs x (mem_univ x) i (by simp) hxi, add_zero]
  · show β x v + ε x v = 0
    rw [hβw x hx v hv, hεl x (by rw [hx, hl0]; linarith [hlr 0]), zero_add]
    rfl
  · rw [extDerivWithin_fun_add (hu x hx) (hβ.differentiableOn (by simp) x hx)
      (hε.differentiable (by simp) x).differentiableWithinAt]
    have : extDerivWithin ε S x = extDeriv ε x := by
      rw [extDerivWithin, extDeriv, (hε.differentiable (by simp) x).fderivWithin (hu x hx)]
    rw [this, hεd x, ← heq x hx, eq_sub_iff_add_eq, add_assoc]
    congr 1
    have h1 : ContDiff ℝ ∞ fun y => χ y • (P y - c • Ω' y) :=
      hχ.smul (hP.sub (hΩ'.const_smul c))
    rw [← extDeriv_smul]
    refine (extDeriv_fun_add (h1.differentiable (by simp) x)
      (((hχ.smul hΩ').const_smul c).differentiable (by simp) x)).symm.trans ?_
    congr 1
    funext y
    show χ y • (P y - c • Ω' y) + c • χ y • Ω' y = χ y • P y
    rw [smul_sub, smul_comm c, sub_add_cancel]

/-- **The Poincaré lemma with supports in a box of a half-space, no condition on the wall.** -/
theorem exists_primitive_halfSpace [NeZero n] (hl0 : l 0 = 0) (hr : 0 ≤ r 0)
    {θ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hθ : ContDiffOn ℝ ∞ θ (coordHalfSpace 0 0))
    (hd : ∀ x ∈ coordHalfSpace 0 0, extDerivWithin θ (coordHalfSpace 0 0) x = 0)
    (hs : SupportedInBox (coordHalfSpace 0 0) 0 l r θ) :
    ∃ β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ,
      ContDiffOn ℝ ∞ β (coordHalfSpace 0 0) ∧ SupportedInBox (coordHalfSpace 0 0) 0 l r β ∧
      ∀ x ∈ coordHalfSpace 0 0, extDerivWithin β (coordHalfSpace 0 0) x = θ x := by
  obtain ⟨β, hβ, hβd, -, hβs, hβr, -⟩ := exists_primitive_halfSpace_along (l := l) (r := r)
    (0 : Fin n) hr hθ hd (by simpa using hs) (fun x _ v m i hi => absurd hi (by simp))
  refine ⟨β, hβ, fun x hx i _ hxi => ?_, hβd⟩
  rcases eq_or_ne i 0 with rfl | hi
  · rcases not_and_or.1 hxi with h | h
    · exact absurd (show (0 : ℝ) ≤ x 0 from hx) (by linarith [not_le.1 h])
    · exact hβr x hx (not_le.1 h)
  · exact hβs x hx i (Nat.one_le_iff_ne_zero.2 fun h => hi (Fin.ext (by simpa using h))) hxi

end CompactPoincare
