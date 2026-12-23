/-
Families of solutions of a Cauchy-Riemann system on half rectangles with a linear condition on
the edge.
-/
import Canon.Lemmas.FloerAnalysis.REG.PlaneCalculus
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Edge families

Bookkeeping for the regularity theory of holomorphic strips at a totally real boundary condition.
The equation is `∂u/∂s + A (z, u) ∂u/∂t = B (z, u)` with `A² = -1`, on a rectangle
`[0, a] × [-b, b]`, and the condition on the edge `s = 0` is `P u = 0` for a fixed linear map `P`
such that `v ↦ (P v, P (A v))` is uniformly injective.  Everything is stated for a family indexed
by an arbitrary type, with bounds that do not depend on the index, so that each result is at the
same time a uniform estimate.
-/

open Set
open scoped ContDiff Topology

namespace FloerAnalysis

/-- The members of the family `f` are of class `C^n` on `s`, and for each `k ≤ n` their
derivatives of order `k` within `s` are bounded there independently of the index. -/
def HasUniformDerivBounds {ι X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (n : ℕ∞) (f : ι → X → Y) (s : Set X) : Prop :=
  (∀ i, ContDiffOn ℝ n (f i) s) ∧
    ∀ k : ℕ, (k : ℕ∞) ≤ n → ∃ C : ℝ, ∀ i, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ k (f i) s x‖ ≤ C

namespace HasUniformDerivBounds

variable {ι κ X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n m : ℕ∞} {f : ι → X → Y} {s t : Set X}

/-- A lower class has bounds as well. -/
theorem of_le (h : HasUniformDerivBounds n f s) (hm : m ≤ n) : HasUniformDerivBounds m f s :=
  ⟨fun i => (h.1 i).of_le (by exact_mod_cast hm), fun k hk => h.2 k (hk.trans hm)⟩

/-- The bounds pass to a subfamily, or to a family with repetitions. -/
theorem comp_index (h : HasUniformDerivBounds n f s) (σ : κ → ι) :
    HasUniformDerivBounds n (fun j => f (σ j)) s :=
  ⟨fun j => h.1 (σ j), fun k hk => (h.2 k hk).imp fun _ hC j => hC (σ j)⟩

/-- The bounds pass to a subset on which derivatives are unique. -/
theorem mono (h : HasUniformDerivBounds n f s) (hts : t ⊆ s) (ht : UniqueDiffOn ℝ t)
    (hs : UniqueDiffOn ℝ s) : HasUniformDerivBounds n f t := by
  refine ⟨fun i => (h.1 i).mono hts, fun k hk => (h.2 k hk).imp fun C hC i x hx => ?_⟩
  rw [iteratedFDerivWithin_subset hts ht hs ((h.1 i).of_le (by exact_mod_cast hk)) hx]
  exact hC i x (hts hx)

/-- The values are bounded. -/
theorem exists_norm_le (h : HasUniformDerivBounds n f s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈ s, ‖f i x‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.2 0 bot_le
  refine ⟨max C 0, le_max_right _ _, fun i x hx => ?_⟩
  have := hC i x hx
  rw [norm_iteratedFDerivWithin_zero] at this
  exact this.trans (le_max_left _ _)

/-- The first derivatives are bounded. -/
theorem exists_norm_fderivWithin_le (h : HasUniformDerivBounds n f s) (hn : 1 ≤ n)
    (hs : UniqueDiffOn ℝ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈ s, ‖fderivWithin ℝ (f i) s x‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.2 1 (by exact_mod_cast hn)
  refine ⟨max C 0, le_max_right _ _, fun i x hx => ?_⟩
  have := hC i x hx
  rw [norm_iteratedFDerivWithin_one _ (hs x hx)] at this
  exact this.trans (le_max_left _ _)

end HasUniformDerivBounds

/-- The closed half rectangle `[0, a] × [-b, b]`. -/
def closedRect (a b : ℝ) : Set (ℝ × ℝ) := Icc 0 a ×ˢ Icc (-b) b

/-- The open half rectangle `(0, a) × (-b, b)`. -/
def openRect (a b : ℝ) : Set (ℝ × ℝ) := Ioo 0 a ×ˢ Ioo (-b) b

variable {a b a' b' : ℝ}

theorem isOpen_openRect : IsOpen (openRect a b) := isOpen_Ioo.prod isOpen_Ioo

theorem isCompact_closedRect : IsCompact (closedRect a b) := isCompact_Icc.prod isCompact_Icc

theorem convex_closedRect : Convex ℝ (closedRect a b) := (convex_Icc _ _).prod (convex_Icc _ _)

theorem convex_openRect : Convex ℝ (openRect a b) := (convex_Ioo _ _).prod (convex_Ioo _ _)

theorem openRect_subset_closedRect : openRect a b ⊆ closedRect a b :=
  prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

theorem closedRect_mono (ha : a' ≤ a) (hb : b' ≤ b) : closedRect a' b' ⊆ closedRect a b :=
  prod_mono (Icc_subset_Icc le_rfl ha) (Icc_subset_Icc (neg_le_neg hb) hb)

theorem openRect_mono (ha : a' ≤ a) (hb : b' ≤ b) : openRect a' b' ⊆ openRect a b :=
  prod_mono (Ioo_subset_Ioo le_rfl ha) (Ioo_subset_Ioo (neg_le_neg hb) hb)

theorem closure_openRect (ha : 0 < a) (hb : 0 < b) :
    closure (openRect a b) = closedRect a b := by
  rw [openRect, closure_prod_eq, closure_Ioo ha.ne, closure_Ioo (by linarith : -b ≠ b), closedRect]

theorem uniqueDiffOn_closedRect (ha : 0 < a) (hb : 0 < b) : UniqueDiffOn ℝ (closedRect a b) :=
  UniqueDiffOn.prod (uniqueDiffOn_Icc ha) (uniqueDiffOn_Icc (by linarith : -b < b))

theorem uniqueDiffOn_closedRect_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set E} (ha : 0 < a) (hb : 0 < b) (hO : IsOpen O) :
    UniqueDiffOn ℝ (closedRect a b ×ˢ O) :=
  UniqueDiffOn.prod (uniqueDiffOn_closedRect ha hb) hO.uniqueDiffOn

/-- A family of solutions of `∂u/∂s + A (z, u) ∂u/∂t = B (z, u)` on the half rectangle
`[0, a] × [-b, b]`: continuous up to the boundary, smooth inside, with values in the bounded
convex open set `O` and in the kernel of `P` on the edge `s = 0`.  The coefficients have bounded
derivatives of all orders, independently of the index, `A² = -1`, and `v ↦ (P v, P (A v))` is
uniformly injective. -/
structure IsEdgeFamily {ι E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (P : E →L[ℝ] W) (O : Set E) (a b : ℝ)
    (A : ι → (ℝ × ℝ) × E → E →L[ℝ] E) (B : ι → (ℝ × ℝ) × E → E)
    (u : ι → ℝ × ℝ → E) : Prop where
  pos_left : 0 < a
  pos_right : 0 < b
  isOpen_range : IsOpen O
  convex_range : Convex ℝ O
  isBounded_range : Bornology.IsBounded O
  coeff : HasUniformDerivBounds ⊤ A (closedRect a b ×ˢ O)
  inhom : HasUniformDerivBounds ⊤ B (closedRect a b ×ˢ O)
  sq_apply : ∀ i, ∀ x ∈ closedRect a b ×ˢ O, ∀ v, A i x (A i x v) = -v
  injective_bound : ∃ c : ℝ, ∀ i, ∀ x ∈ closedRect a b ×ˢ O, ∀ v,
    ‖v‖ ≤ c * (‖P v‖ + ‖P (A i x v)‖)
  continuousOn : ∀ i, ContinuousOn (u i) (closedRect a b)
  mapsTo : ∀ i, MapsTo (u i) (closedRect a b) O
  contDiffOn : ∀ i, ContDiffOn ℝ ∞ (u i) (openRect a b)
  equation : ∀ i, ∀ z ∈ openRect a b,
    dirDeriv (1, 0) (u i) z + A i (z, u i z) (dirDeriv (0, 1) (u i) z) = B i (z, u i z)
  boundary : ∀ i, ∀ t ∈ Icc (-b) b, P (u i (0, t)) = 0

namespace IsEdgeFamily

variable {ι κ E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {P : E →L[ℝ] W} {O : Set E} {A : ι → (ℝ × ℝ) × E → E →L[ℝ] E}
  {B : ι → (ℝ × ℝ) × E → E} {u : ι → ℝ × ℝ → E}

theorem uniqueDiffOn (h : IsEdgeFamily P O a b A B u) :
    UniqueDiffOn ℝ (closedRect a b ×ˢ O) :=
  uniqueDiffOn_closedRect_prod h.pos_left h.pos_right h.isOpen_range

/-- A subfamily of an edge family is one. -/
theorem comp_index (h : IsEdgeFamily P O a b A B u) (σ : κ → ι) :
    IsEdgeFamily P O a b (fun j => A (σ j)) (fun j => B (σ j)) fun j => u (σ j) where
  pos_left := h.pos_left
  pos_right := h.pos_right
  isOpen_range := h.isOpen_range
  convex_range := h.convex_range
  isBounded_range := h.isBounded_range
  coeff := h.coeff.comp_index σ
  inhom := h.inhom.comp_index σ
  sq_apply j := h.sq_apply (σ j)
  injective_bound := h.injective_bound.imp fun _ hc j => hc (σ j)
  continuousOn j := h.continuousOn (σ j)
  mapsTo j := h.mapsTo (σ j)
  contDiffOn j := h.contDiffOn (σ j)
  equation j := h.equation (σ j)
  boundary j := h.boundary (σ j)

/-- An edge family restricts to a smaller rectangle. -/
theorem mono (h : IsEdgeFamily P O a b A B u) (ha₀ : 0 < a') (ha : a' ≤ a) (hb₀ : 0 < b')
    (hb : b' ≤ b) : IsEdgeFamily P O a' b' A B u := by
  have hsub : closedRect a' b' ×ˢ O ⊆ closedRect a b ×ˢ O :=
    prod_mono (closedRect_mono ha hb) Subset.rfl
  exact
    { pos_left := ha₀
      pos_right := hb₀
      isOpen_range := h.isOpen_range
      convex_range := h.convex_range
      isBounded_range := h.isBounded_range
      coeff := h.coeff.mono hsub (uniqueDiffOn_closedRect_prod ha₀ hb₀ h.isOpen_range)
        h.uniqueDiffOn
      inhom := h.inhom.mono hsub (uniqueDiffOn_closedRect_prod ha₀ hb₀ h.isOpen_range)
        h.uniqueDiffOn
      sq_apply := fun i x hx => h.sq_apply i x (hsub hx)
      injective_bound := h.injective_bound.imp fun _ hc i x hx => hc i x (hsub hx)
      continuousOn := fun i => (h.continuousOn i).mono (closedRect_mono ha hb)
      mapsTo := fun i => (h.mapsTo i).mono_left (closedRect_mono ha hb)
      contDiffOn := fun i => (h.contDiffOn i).mono (openRect_mono ha hb)
      equation := fun i z hz => h.equation i z (openRect_mono ha hb hz)
      boundary := fun i t ht => h.boundary i t (Icc_subset_Icc (neg_le_neg hb) hb ht) }

/-- The solutions are bounded independently of the index. -/
theorem exists_norm_le (h : IsEdgeFamily P O a b A B u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ z ∈ closedRect a b, ‖u i z‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.isBounded_range.exists_norm_le
  exact ⟨max C 0, le_max_right _ _, fun i z hz => (hC _ (h.mapsTo i hz)).trans (le_max_left _ _)⟩

end IsEdgeFamily

end FloerAnalysis
