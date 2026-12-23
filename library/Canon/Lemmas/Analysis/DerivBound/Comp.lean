/-
More rules for functions with bounded derivatives.
-/
import Canon.Lemmas.Analysis.DerivBound

/-!
# Rules for functions with bounded derivatives

Sums and compositions of functions whose derivatives are bounded. In a composition `Φ ∘ f` only the
derivative of `f` need be bounded, not `f`.

## Main results

* `DerivBoundOn.comp_of_lt`: compositions.
-/

open Set
open scoped ContDiff

universe u

variable {E F G H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace DerivBoundOn

variable {N : ℕ} {w : E → ℝ} {S O : Set E} {f : E → F}

/-- A finite sum inherits a common bound. -/
theorem sum (hO : IsOpen O) (hSO : S ⊆ O) {ι : Type*} {f : ι → E → F} (s : Finset ι)
    (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) O) (h : ∀ i ∈ s, DerivBoundOn N w (f i) S) :
    DerivBoundOn N w (∑ i ∈ s, f i) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero S
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hs (j) (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem hj
    refine add hO hSO (hf i (Finset.mem_insert_self _ _)) ?_ (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (hs j hj)) fun j hj => h j (hs j hj))
    have h1 := ContDiffOn.sum fun j hj => hf j (hs j hj)
    simpa only [← Finset.sum_apply] using h1

/-- A function of the second variable has bounded derivatives on compact sets. -/
theorem comp_snd {O K : Set F} {f : F → G} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    (hK : IsCompact K) (hKO : K ⊆ O) :
    DerivBoundOn N (fun _ => 1) (fun q : E × F => f q.2) (univ ×ˢ K) := by
  refine of_invariant (isOpen_univ.prod hO) (hf.comp contDiffOn_snd fun q hq => hq.2)
    ((isCompact_singleton (x := (0 : E))).prod hK) (prod_mono (subset_univ _) hKO) fun q hq =>
      ⟨(q.1, 0), ⟨by simp, by simpa using hq.2⟩, fun y => by simp⟩

/-- The second variable has bounded derivatives where it is bounded. -/
theorem snd {S : Set (E × F)} {C : ℝ} (hS : ∀ q ∈ S, ‖q.2‖ ≤ C) :
    DerivBoundOn N (fun _ => 1) (fun q : E × F => q.2) S := by
  have h : ∃ C, ∀ q ∈ S, ‖q.2‖ ≤ C * 1 := ⟨C, fun q hq => by simpa using hS q hq⟩
  cases N with
  | zero => exact .of_norm_le h
  | succ N => exact .of_fderiv h (fderiv_clm (.snd ℝ E F) S)

/-- The derivative of a composition is bounded if those of both maps are. -/
theorem fderiv_comp (hO : IsOpen O) (hSO : S ⊆ O) {V T : Set F} (hV : IsOpen V) (hTV : T ⊆ V)
    {Φ : F → G} (hΦ : ContDiffOn ℝ ∞ Φ V) (hf : ContDiffOn ℝ ∞ f O) (hmap : MapsTo f O V)
    (hST : MapsTo f S T) (hb : DerivBoundOn N (fun _ => 1) (_root_.fderiv ℝ Φ) T)
    (h : DerivBoundOn N (fun _ => 1) (_root_.fderiv ℝ f) S) :
    DerivBoundOn N (fun _ => 1) (_root_.fderiv ℝ fun x => Φ (f x)) S := by
  have hΦ' := hΦ.fderiv_of_isOpen hV (m := ∞) (by simp)
  have h2 := comp hO hSO hV hTV hΦ' hf hmap hST (fun _ _ => zero_le_one) (K := 1)
    (w := fun _ => 1) (fun _ _ => by simp) hb h
  have h3 := bilinear hO hSO (ContinuousLinearMap.compL ℝ E F G) (hΦ'.comp hf hmap)
    (hf.fderiv_of_isOpen hO (m := ∞) (by simp)) (fun _ _ => zero_le_one)
    (fun _ _ => zero_le_one) h2 h
  simp only [mul_one] at h3
  refine h3.congr_eventuallyEq fun x hx => ?_
  filter_upwards [hO.mem_nhds (hSO hx)] with y hy
  exact (((hΦ.contDiffAt (hV.mem_nhds (hmap hy))).differentiableAt (by simp)).hasFDerivAt.comp y
    ((hf.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt).fderiv

/-- A composition inherits the bound of the outer map, with bounds for the inner one of the same
order only. -/
theorem comp_of_lt (hO : IsOpen O) (hSO : S ⊆ O) {V T : Set F} (hV : IsOpen V) (hTV : T ⊆ V)
    {Φ : F → G} (hΦ : ContDiffOn ℝ ∞ Φ V) (hf : ContDiffOn ℝ ∞ f O) (hmap : MapsTo f O V)
    (hST : MapsTo f S T) (hb : DerivBoundOn N (fun _ => 1) Φ T)
    (h : ∀ M < N, DerivBoundOn M (fun _ => 1) (_root_.fderiv ℝ f) S) :
    DerivBoundOn N (fun _ => 1) (fun x => Φ (f x)) S := by
  have h0 : ∃ C, ∀ x ∈ S, ‖Φ (f x)‖ ≤ C * 1 := hb.exists_norm_le.imp fun C hC x hx => hC _ (hST hx)
  cases N with
  | zero => exact .of_norm_le h0
  | succ N =>
    exact .of_fderiv h0 (fderiv_comp hO hSO hV hTV hΦ hf hmap hST hb.fderiv (h N N.lt_succ_self))

/-- The derivative of the graph of a function with bounded derivative. -/
theorem fderiv_graph (hO : IsOpen O) (hSO : S ⊆ O) (hf : ContDiffOn ℝ ∞ f O)
    (h : DerivBoundOn N (fun _ => 1) (_root_.fderiv ℝ f) S) :
    DerivBoundOn N (fun _ => 1) (_root_.fderiv ℝ fun x => (x, f x)) S := by
  set J := ContinuousLinearMap.compL ℝ E F (E × F) (.inr ℝ E F)
  have hf' := hf.fderiv_of_isOpen hO (m := ∞) (by simp)
  refine (DerivBoundOn.add hO hSO contDiffOn_const (J.contDiff.comp_contDiffOn hf')
    (.const (.inl ℝ E F) S) (.clm hO hSO J hf' h)).congr_eventuallyEq fun x hx => ?_
  filter_upwards [hO.mem_nhds (hSO hx)] with y hy
  refine ((hasFDerivAt_id y).prodMk ((hf.contDiffAt (hO.mem_nhds hy)).differentiableAt
    (by simp)).hasFDerivAt).fderiv.trans ?_
  ext <;> simp [J]

end DerivBoundOn
