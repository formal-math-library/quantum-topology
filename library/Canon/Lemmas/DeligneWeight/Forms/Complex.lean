/-
The forms on an open part of a manifold as a complex with local conditions.
-/
import Canon.Lemmas.DeligneWeight.Comparison.PullBack
import Canon.Lemmas.DeligneWeight.Comparison.Truncation
import Canon.Lemmas.DeligneWeight.Forms.Open
import Canon.Lemmas.Manifold.DifferentialForm.PullbackComp

/-!
# The complex of the forms on an open part of a manifold

The smooth complex valued forms on an open part `U` of a manifold `M` form a complex with local
conditions on `M`: its steps `0` and `-1` over a subset `V` of `M` consist of all forms and of those
that vanish near the points of `V`.  Thus its canonical truncations are those of the direct image of
the de Rham complex of `U`.  Complex conjugation acts on it.

## Main definitions

* `FurtherNotions.DeligneWeight.openForms.vanishing I U V`: the forms that vanish near `V`.
* `FurtherNotions.DeligneWeight.openForms.localComplex I U`: the complex of the forms on `U`.
* `FurtherNotions.DeligneWeight.openForms.conjHom`: the complex conjugation.
* `FurtherNotions.DeligneWeight.openForms.pullBack`: the pull-back along a smooth map.
-/

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight.openForms

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {U : Opens M}

/-! ### Complex conjugation -/

variable (U) in
/-- The **complex conjugate** of a form. -/
def conj : openForms I U →ₛₗ[starRingEnd ℂ] openForms I U where
  toFun α := ⟨fun k x => (Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousAlternatingMap (α.1 k x),
    fun k x => ⟨fun hx => ((α.2 k x).1 hx).comp _, fun hx => ContinuousAlternatingMap.ext fun v =>
      (congrArg (fun η => starRingEnd ℂ (η v)) ((α.2 k x).2 hx)).trans (map_zero _)⟩⟩
  map_add' _ _ := Subtype.ext <| funext fun _ => funext fun _ => ContinuousAlternatingMap.ext
    fun _ => map_add (starRingEnd ℂ) _ _
  map_smul' _ _ := Subtype.ext <| funext fun _ => funext fun _ => ContinuousAlternatingMap.ext
    fun _ => map_mul (starRingEnd ℂ) _ _

theorem conj_apply (α : openForms I U) (k : ℕ) (x : M) : (conj U α).1 k x =
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousAlternatingMap (α.1 k x) := rfl

theorem conj_conj (α : openForms I U) : conj U (conj U α) = α :=
  Subtype.ext <| funext fun k => funext fun x => ContinuousAlternatingMap.ext fun v =>
    Complex.conj_conj (α.1 k x v)

/-- The exterior derivative commutes with complex conjugation. -/
theorem deriv_conj (α : openForms I U) : deriv U (conj U α) = conj U (deriv U α) := by
  refine Subtype.ext <| funext fun k => funext fun x => ?_
  by_cases hx : x ∈ U
  · cases k with
    | zero => exact ContinuousAlternatingMap.ext fun v => (map_zero (starRingEnd ℂ)).symm
    | succ k =>
      refine (deriv_apply _ hx).trans ((((α.2 k x).1 hx).extDeriv_comp _).trans ?_)
      rw [conj_apply, deriv_apply α hx]
  · exact ((deriv U (conj U α)).2 k x).2 hx |>.trans ((conj U (deriv U α)).2 k x |>.2 hx).symm

theorem conj_mem_ofDegree {n : ℤ} {α : openForms I U} (h : α ∈ ofDegree I U n) :
    conj U α ∈ ofDegree I U n := fun k hk => funext fun x => ContinuousAlternatingMap.ext fun v =>
  (congrArg (fun η => starRingEnd ℂ (η x v)) (h k hk)).trans (map_zero _)

/-! ### The complex -/

variable (I U) in
/-- The forms on `U` that **vanish near the points of** `V`. -/
def vanishing (V : Set M) : Submodule ℂ (openForms I U) where
  carrier := {α | ∀ k, ∀ x ∈ V, ∀ᶠ y in 𝓝 x, α.1 k y = 0}
  zero_mem' _ _ _ := Eventually.of_forall fun _ => rfl
  add_mem' h h' k x hx := by
    filter_upwards [h k x hx, h' k x hx] with y hy hy'
    exact (congrArg₂ (· + ·) hy hy').trans (add_zero _)
  smul_mem' c _ h k x hx := (h k x hx).mono fun y hy => (congrArg (c • ·) hy).trans (smul_zero c)

theorem deriv_mem_vanishing {V : Set M} {α : openForms I U} (h : α ∈ vanishing I U V) :
    deriv U α ∈ vanishing I U V := fun k x hx => by
  cases k with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ k =>
    filter_upwards [eventually_eventually_nhds.2 (h k x hx)] with y hy
    by_cases hyU : y ∈ U
    · refine (deriv_apply α hyU).trans ((Manifold.extDeriv_congr_of_eventuallyEq hy).trans ?_)
      exact (IsSmoothFormAt.zero (I := I) (k := k) (x := y)).extDeriv_comp (0 : ℂ →L[ℝ] ℂ)
    · exact ((deriv U α).2 _ y).2 hyU

theorem conj_mem_vanishing {V : Set M} {α : openForms I U} (h : α ∈ vanishing I U V) :
    conj U α ∈ vanishing I U V := fun k x hx => (h k x hx).mono fun _ hy =>
  ContinuousAlternatingMap.ext fun v =>
    (congrArg (fun η => starRingEnd ℂ (η v)) hy).trans (map_zero _)

variable (I U) in
/-- The **complex of the forms on** `U`: its steps `0` and `-1` over `V` consist of all forms and of
those that vanish near the points of `V`. -/
abbrev localComplex : LocalComplex M :=
  .ofVanishing (deriv U).toAddMonoidHom (fun n => (ofDegree I U n).toAddSubgroup)
    (fun V => (vanishing I U V).toAddSubgroup) deriv_deriv deriv_mem_ofDegree
    (fun _ _ h _ hα k x hx => hα k x (h hx)) deriv_mem_vanishing
    (eq_top_iff.2 fun _ _ _ _ hx => hx.elim)

theorem isBoundedBelow_localComplex : (localComplex I U).IsBoundedBelow := fun m =>
  ⟨0, fun V n hn α hα => by
    have h : α = 0 := Subtype.ext <| funext fun k => hα.1 k (by omega)
    rw [h]
    exact zero_mem _⟩

/-- The **complex conjugation** of the complex of forms. -/
abbrev conjHom : (localComplex I U).Hom (localComplex I U) where
  f := (conj U).toAddMonoidHom
  f_d α := (deriv_conj α).symm
  f_mem {V n m α} h := ⟨conj_mem_ofDegree h.1, by
    by_cases hm : 0 ≤ m
    · simp [hm]
    · simpa [hm] using conj_mem_vanishing (by simpa [hm] using h.2)⟩

section Pullback

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {V : Opens N} {g : M → N} (hg : ContMDiff I I' ∞ g)
  (h : ∀ x, g x ∈ V ↔ x ∈ U)

/-- The pull-back of a form that vanishes near the points of `W` vanishes near those over `W`. -/
theorem pullback_mem_vanishing {W : Set N} {α : openForms I' V} (hα : α ∈ vanishing I' V W) :
    pullback hg h α ∈ vanishing I U (g ⁻¹' W) := fun k x hx =>
  (hg.continuous.continuousAt.eventually (hα k (g x) hx)).mono fun y hy => by
    change (α.1 k (g y)).compContinuousLinearMap _ = 0
    rw [hy]
    rfl

/-- The **pull-back of the complex of forms** along a smooth map that takes exactly the points of
`U` to `V`. -/
abbrev pullBack : LocalComplex.PullBack g (localComplex I' V) (localComplex I U) where
  f := (pullback hg h).toAddMonoidHom
  f_d α := (deriv_pullback hg h α).symm
  f_mem {W n m α} hα := ⟨fun k hk => pullback_apply_eq_zero hg h (hα.1 k hk), by
    by_cases hm : 0 ≤ m
    · simp [hm]
    · simpa [hm] using pullback_mem_vanishing hg h (by simpa [hm] using hα.2)⟩

/-- Pull-backs are functorial. -/
theorem pullback_comp {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
    [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {N' : Type*} [TopologicalSpace N']
    [ChartedSpace H'' N'] [IsManifold I'' ∞ N'] {W : Opens N'} {g' : N → N'}
    (hg' : ContMDiff I' I'' ∞ g') (h' : ∀ x, g' x ∈ W ↔ x ∈ V) (α : openForms I'' W) :
    pullback (hg'.comp hg) (fun x => (h' (g x)).trans (h x)) α =
      pullback hg h (pullback hg' h' α) :=
  Subtype.ext <| funext fun k => funext fun x => (Manifold.pullback_pullback_apply
    (hg.mdifferentiableAt (by simp)) (hg'.mdifferentiableAt (by simp)) (α.1 k)).symm

end Pullback

end FurtherNotions.DeligneWeight.openForms

end
