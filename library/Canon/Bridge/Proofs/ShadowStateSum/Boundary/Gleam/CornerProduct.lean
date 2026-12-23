/-
The product of the side values of short pushes in the chart of a corner.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.LiftProduct

/-!
# The product at a corner

Near the rim of a cell of a surface the product of the side values of lifts of the pushes, and
elsewhere the product of their normal coordinates, is continuous and without zeros for short
pushes and real on the rim.

## Main definitions

* `Canon.ShadowRow.cornerProduct`: the product.
* `Canon.ShadowRow.pairIm`: imaginary parts of a function added up over a pair.

## Main results

* `Canon.ShadowRow.eventually_cornerProduct_eq`: off the boundary.
* `Canon.ShadowRow.eventually_cornerProduct`: on a compact part whose rim is covered by lifts.
-/

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex
open HandleCalculus HandleCalculus.LineField

noncomputable section

namespace Canon.ShadowRow

/-- The imaginary parts of `L` at the two points of a pair, added up. -/
def pairIm {E : Type*} (L : E → ℂ) (π : Sym2 E) : ℝ :=
  Sym2.lift ⟨fun x y => (L x).im + (L y).im, fun _ _ => add_comm _ _⟩ π

/-- The sum for a pair given by two points. -/
@[simp]
theorem pairIm_mk {E : Type*} (L : E → ℂ) (x y : E) : pairIm L s(x, y) = (L x).im + (L y).im :=
  rfl

open Classical in
/-- The product of the side values of the lifts `a`, `b` of the pairs on the closure of `V`, of
the normal coordinates of the pairs elsewhere. -/
def cornerProduct {E : Type*} {k : ℕ} (g : (Fin 4 → ℝ) → E) (κ : Fin 3) (V : Set (Fin k → ℝ))
    (a b : (Fin k → ℝ) × ℝ → Fin 4 → ℝ) (P : (Fin k → ℝ) → ℝ → Sym2 E) (s : ℝ)
    (z : Fin k → ℝ) : ℂ :=
  if z ∈ closure V then liftProduct κ a b s z else pairProduct g (P z s)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {k : ℕ}
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E} {x₀ : E}
  {C : SimplicialComplex ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → E}
  {g : (Fin 4 → ℝ) → E} {κ : Fin 3} {O : Set E} {N V A : Set (Fin k → ℝ)}
  {P : (Fin k → ℝ) → ℝ → Sym2 E} {ε : ℝ} {a b : (Fin k → ℝ) × ℝ → Fin 4 → ℝ}
  (hc : IsSheetChart ω X C f g κ O N) (h : IsCutSurface X (regionAt X x₀) C f)
  (hl : IsSideLift C f P g κ (closure V ∩ C.space) ε a b) (hA : IsCompact A) (hAN : A ⊆ N)
  (hP : ∀ z ∈ A, IsPushOffAt W.space X C.space (C.boundary 2).space f P z)

include hc h hl hA hAN hP

/-- Off the boundary the product is that of the normal coordinates. -/
theorem eventually_cornerProduct_eq (hAB : Disjoint A (C.boundary 2).space) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∀ z ∈ A, cornerProduct g κ V a b P s z = pairProduct g (P z s) := by
  classical
  filter_upwards [hc.eventually_pairProduct h hA hAN hAB hP (U := W.space)
    fun z _ => self_mem_nhdsWithin, Ioc_mem_nhdsGT hl.pos] with s ⟨hmem, _⟩ hs z hz
  rw [cornerProduct]
  split_ifs with hV
  · exact hl.liftProduct_eq hc.patch ⟨hV, hc.subset (hAN hz)⟩ hs fun e he =>
      (hmem z hz e he).2.2.2
  · rfl

/-- **The product on a part whose rim is covered.**  It is continuous, without zeros and real on
the rim. -/
theorem eventually_cornerProduct (hV : IsOpen V)
    (hrim : A ∩ (C.boundary 2).space ⊆ V) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ContinuousOn (cornerProduct g κ V a b P s) A ∧
      (∀ z ∈ A, cornerProduct g κ V a b P s z ≠ 0) ∧
      ∀ z ∈ A, z ∈ (C.boundary 2).space → (cornerProduct g κ V a b P s z).im = 0 := by
  classical
  set A₀ := A \ V
  have hA₀ : IsCompact A₀ := hA.diff hV
  have hA₀B : Disjoint A₀ (C.boundary 2).space :=
    disjoint_left.2 fun z hz hzB => hz.2 (hrim ⟨hz.1, hzB⟩)
  have hP₀ := fun z (hz : z ∈ A₀) => hP z hz.1
  filter_upwards [eventually_cornerProduct_eq hc h hl hA₀ (sdiff_subset.trans hAN) hP₀ hA₀B,
    hc.eventually_pairProduct h hA₀ (sdiff_subset.trans hAN) hA₀B hP₀ (U := W.space)
      fun z _ => self_mem_nhdsWithin, Ioc_mem_nhdsGT hl.pos] with s heq ⟨_, hcont, hne, _⟩ hs
  have hin : EqOn (cornerProduct g κ V a b P s) (liftProduct κ a b s) (A ∩ closure V) :=
    fun z hz => if_pos hz.2
  have hsub : A ∩ closure V ⊆ closure V ∩ C.space := fun z hz => ⟨hz.2, hc.subset (hAN hz.1)⟩
  have hAeq : A = (A ∩ closure V) ∪ A₀ := by
    ext z
    refine ⟨fun hz => ?_, fun hz => hz.elim And.left And.left⟩
    by_cases hzV : z ∈ V
    exacts [.inl ⟨hz, subset_closure hzV⟩, .inr ⟨hz, hzV⟩]
  refine ⟨?_, fun z hz => ?_, fun z hz hzB => ?_⟩
  · rw [hAeq]
    exact (((hl.continuousOn_liftProduct hs).mono hsub).congr hin).union_of_isClosed
      (hcont.congr heq) (hA.inter_right isClosed_closure).isClosed hA₀.isClosed
  · by_cases hzV : z ∈ closure V
    · rw [hin ⟨hz, hzV⟩]
      exact hl.liftProduct_ne_zero (hsub ⟨hz, hzV⟩) hs
    · rw [heq z ⟨hz, fun h' => hzV (subset_closure h')⟩]
      exact hne z ⟨hz, fun h' => hzV (subset_closure h')⟩
  · have hzV := subset_closure (hrim ⟨hz, hzB⟩)
    rw [hin ⟨hz, hzV⟩]
    exact hl.liftProduct_im (hsub ⟨hz, hzV⟩) hzB hs

end Canon.ShadowRow

end
