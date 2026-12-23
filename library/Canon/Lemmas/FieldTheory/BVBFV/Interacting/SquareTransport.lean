/-
The square of the boundary operator does not see the residual fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.KernelTransport
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.OperatorSquare

/-!
# The kernel of the square does not see residual data

The kernel of `Ω ∘ Ω` on a list of composite boundary fields is the same for the gauge data `G`
and for `G.boundaryData G.eta`, and it vanishes on lists with a residual coordinate.  It is linear
in the functional and sees it only on lists of at most one variable.

## Main results

* `BVBFV.squareValue_inclusion`
* `BVBFV.squareValue_eq_zero_of_mem`
* `BVBFV.squareValue_congr`, `BVBFV.squareValue_add`, `BVBFV.squareValue_const_mul`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

section General

variable {W W' : GradedSpace.{0}} {R : Type*} [CommRing R]

/-- Divisions of an image are the images of the divisions. -/
theorem splitSum_map (φ : W'.Point → W.Point) (hdeg : ∀ x, W.degree (φ x).1 = W'.degree x.1)
    (Φ : List W.Point → List W.Point → R) (l : List W'.Point) :
    splitSum Φ (l.map φ) = splitSum (fun S T => Φ (S.map φ) (T.map φ)) l := by
  have hlist : ∀ S : List W'.Point, W.listDegree (S.map φ) = W'.listDegree S := fun S => by
    simp [GradedSpace.listDegree, Function.comp_def, hdeg]
  induction l generalizing Φ with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, splitSum_cons, ih, hdeg, hlist]

/-- A sum over divisions of a list with a marked entry, of terms vanishing where one is marked. -/
theorem splitSum_eq_zero_of_mem {p : W.Point → Prop} {Φ : List W.Point → List W.Point → R}
    (h : ∀ S T, (∃ x ∈ S ++ T, p x) → Φ S T = 0) {l : List W.Point} (hl : ∃ x ∈ l, p x) :
    splitSum Φ l = 0 := by
  induction l generalizing Φ with
  | nil => simp at hl
  | cons a l ih =>
    rw [splitSum_cons]
    by_cases ha : p a
    · have hzero : ∀ Ψ : List W.Point → List W.Point → R, (∀ S T, Ψ S T = 0) →
          splitSum Ψ l = 0 := fun Ψ hΨ => by simp [splitSum, hΨ]
      rw [hzero _ fun S T => h _ _ ⟨a, by simp, ha⟩,
        hzero _ fun S T => by rw [h _ _ ⟨a, by simp, ha⟩, mul_zero], add_zero]
    · obtain ⟨x, hx, hpx⟩ := hl
      have hl' : ∃ x ∈ l, p x := ⟨x, (List.mem_cons.1 hx).resolve_left fun e => ha (e ▸ hpx), hpx⟩
      have hfirst : ∀ S T, (∃ x ∈ S ++ T, p x) → Φ (a :: S) T = 0 :=
        fun S T ⟨y, hy, hpy⟩ => h _ _ ⟨y, List.mem_cons_of_mem _ hy, hpy⟩
      have hsecond : ∀ S T, (∃ x ∈ S ++ T, p x) →
          koszulSign R (W.degree a.1) (W.listDegree S) * Φ S (a :: T) = 0 :=
        fun S T ⟨y, hy, hpy⟩ => by
          rw [h _ _ ⟨y, by simp only [List.mem_append, List.mem_cons] at hy ⊢; tauto, hpy⟩,
            mul_zero]
      rw [ih hfirst hl', ih hsecond hl', add_zero]

/-- The value on the zero functional. -/
theorem listKernelValue_eq_zero (q : List (R × List W.Point)) {f : List W.Point → R}
    (h : ∀ c ∈ q, f c.2 = 0) : listKernelValue q f = 0 :=
  List.sum_eq_zero fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    rw [h c hc, mul_zero]

variable [Algebra ℝ R] {s : ℤ}

omit [Algebra ℝ R] in
/-- A derivation on the image of a map that commutes with the field. -/
theorem derivation_map (L : GradedMap W W s) (L' : GradedMap W' W' s) (φ : W'.Point → W.Point)
    (hdeg : ∀ x, W.degree (φ x).1 = W'.degree x.1)
    (hL : ∀ x, L.apply (φ x) = (L'.apply x).map φ) (f : List W.Point → R) (l : List W'.Point) :
    derivation L f (l.map φ) = derivation L' (fun m => f (m.map φ)) l := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, derivation_cons, derivation_cons, ih, hL, List.map_map, hdeg]
    rfl

omit [Algebra ℝ R] in
/-- A derivation by a field killing the marked entries, of a functional vanishing where one is
marked, vanishes where one is marked. -/
theorem derivation_eq_zero_of_mem {p : W.Point → Prop} (L : GradedMap W W s)
    (hL : ∀ x, p x → L.apply x = []) {f : List W.Point → R}
    (hf : ∀ m, (∃ x ∈ m, p x) → f m = 0) {l : List W.Point} (hl : ∃ x ∈ l, p x) :
    derivation L f l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [derivation_cons]
    by_cases ha : p a
    · have h0 : insertion a f = 0 := funext fun m => hf _ ⟨a, List.mem_cons_self, ha⟩
      have hzero : derivation L (0 : List W.Point → R) l = 0 := by
        have e := congrFun (derivation_smul L (0 : R) (0 : List W.Point → R)) l
        simpa using e
      simp [hL a ha, h0, hzero]
    · obtain ⟨x, hx, hpx⟩ := hl
      have hl' : ∃ x ∈ l, p x := ⟨x, (List.mem_cons.1 hx).resolve_left fun e => ha (e ▸ hpx), hpx⟩
      obtain ⟨y, hy, hpy⟩ := hl'
      rw [ih (f := insertion a f) (fun m ⟨z, hz, hpz⟩ => hf _ ⟨z, List.mem_cons_of_mem _ hz, hpz⟩) ⟨y, hy, hpy⟩,
        mul_zero, add_zero]
      exact List.sum_eq_zero fun t ht => by
        obtain ⟨z, -, rfl⟩ := List.mem_map.1 ht
        exact hf _ ⟨y, List.mem_cons_of_mem _ hy, hpy⟩

end General

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} (V : Interaction n M ι) (G : GaugeData n M N) (hA : IsClopen G.aPart)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The differential commutes with the inclusion of the composite fields. -/
theorem apply_boundaryMap_inclusion (x : ((G.boundaryData G.eta).variables ι).Point) :
    (boundaryMap G hA).apply (boundaryInclusion G G.eta x) =
      ((boundaryMap (G.boundaryData G.eta) hA).apply x).map (boundaryInclusion G G.eta) := by
  obtain ⟨⟨_, _, r⟩ | ⟨inA, I, q⟩, α⟩ := x
  · exact (r : Empty).elim
  · rfl

variable [T2Space N] [CompactSpace N] [Fintype ι] (oN : Manifold.Orientation (𝓡 n) N) (K : ℕ)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The kernel of the square does not see residual fields.** -/
theorem squareValue_inclusion (U : List ((G.boundaryData G.eta).variables ι).Point)
    (F : List (G.variables ι).Point → StateRing) :
    squareValue G hA V oN K (U.map (boundaryInclusion G G.eta)) F =
      squareValue (G.boundaryData G.eta) hA V oN K U
        fun m => F (m.map (boundaryInclusion G G.eta)) := by
  have hdeg : ∀ x : ((G.boundaryData G.eta).variables ι).Point,
      (G.variables ι).degree (boundaryInclusion G G.eta x).1 =
        ((G.boundaryData G.eta).variables ι).degree x.1 :=
    fun x => (degree_boundaryInclusion G x).1
  simp only [squareValue, nestedValue]
  refine congrArg₂ (· + ·) (congrArg (_ * ·) (congrArg₂ (· + ·) ?_ ?_)) ?_
  · rw [derivation_map (boundaryMap G hA) (boundaryMap (G.boundaryData G.eta) hA) _ hdeg
      (apply_boundaryMap_inclusion G hA)]
    exact congrArg (fun f => derivation (boundaryMap (G.boundaryData G.eta) hA) f U)
      (funext fun S => listKernelValue_operatorKernel_inclusion G S oN K F)
  · rw [listKernelValue_operatorKernel_inclusion]
    refine listKernelValue_congr fun c _ => ?_
    obtain ⟨r, _ | ⟨y, _ | ⟨z, m⟩⟩⟩ := c
    · rfl
    · simp only [List.map_cons, List.map_nil]
      rw [apply_boundaryMap_inclusion, List.map_map]
      rfl
    · rfl
  · rw [splitSum_map _ hdeg]
    refine splitSum_congr fun S T _ => ?_
    rw [listKernelValue_operatorKernel_inclusion]
    refine listKernelValue_congr fun c _ => ?_
    obtain ⟨r, _ | ⟨y, _ | ⟨z, m⟩⟩⟩ := c
    · rfl
    · simp only [List.map_cons, List.map_nil]
      rw [← listKernelValue_operatorKernel_inclusion G (y :: T) oN K F, List.map_cons]
    · rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- The kernel vanishes on lists with a residual coordinate. -/
theorem operatorKernel_eq_nil_of_mem {S : List (G.variables ι).Point}
    (h : ∃ x ∈ S, CompositeIndex.block? x.1 = none) : operatorKernel V G oN K S = [] := by
  obtain ⟨x, hx, hb⟩ := h
  have hno : ∀ inA, ¬ IsOnPart G inA S := fun inA hS => by
    obtain ⟨J, hJ⟩ := hS x hx
    rw [hb] at hJ
    cases hJ
  simp [operatorKernel, hno]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- **The kernel of the square vanishes on lists with a residual coordinate.** -/
theorem squareValue_eq_zero_of_mem {U : List (G.variables ι).Point}
    (hU : ∃ x ∈ U, CompositeIndex.block? x.1 = none)
    (g : List (G.variables ι).Point → StateRing) :
    squareValue G hA V oN K U g = 0 := by
  have hL : ∀ x : (G.variables ι).Point, CompositeIndex.block? x.1 = none →
      (boundaryMap G hA).apply x = [] := by
    rintro ⟨_ | c, α⟩ hb
    · rfl
    · cases hb
  have h₁ : derivation (boundaryMap G hA)
      (fun S => listKernelValue (operatorKernel V G oN K S) g) U = 0 :=
    derivation_eq_zero_of_mem _ hL
      (fun m hm => by rw [operatorKernel_eq_nil_of_mem V G oN K hm]; rfl) hU
  have h₂ : nestedValue (operatorKernel V G oN K) U g = 0 := by
    refine splitSum_eq_zero_of_mem (fun S T ⟨x, hx, hb⟩ => ?_) hU
    rcases List.mem_append.1 hx with hx | hx
    · rw [operatorKernel_eq_nil_of_mem V G oN K ⟨x, hx, hb⟩]
      rfl
    · refine listKernelValue_eq_zero _ fun c _ => ?_
      obtain ⟨r, _ | ⟨y, _ | ⟨z, m⟩⟩⟩ := c
      · rfl
      · show listKernelValue _ _ = 0
        rw [operatorKernel_eq_nil_of_mem V G oN K ⟨x, List.mem_cons_of_mem _ hx, hb⟩]
        rfl
      · rfl
  simp [squareValue, h₁, h₂, operatorKernel_eq_nil_of_mem V G oN K hU, listKernelValue_nil]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- A collapse puts at most one variable in the place of a list. -/
theorem length_le_one_of_mem_operatorKernel {S : List (G.variables ι).Point}
    {c : StateRing × List (G.variables ι).Point} (hc : c ∈ operatorKernel V G oN K S) :
    c.2.length ≤ 1 := by
  simp only [operatorKernel, List.mem_flatMap] at hc
  obtain ⟨inA, -, hc⟩ := hc
  split_ifs at hc with h
  · simp only [List.mem_flatMap, graphEntry, List.mem_map, collapsedEntry] at hc
    obtain ⟨k', -, τ, -, P, -, d, hd, rfl⟩ := hc
    split_ifs at hd <;> simp at hd <;> simp [hd]
  · simp at hc

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- **The kernel of the square sees a functional only on lists of at most one variable.** -/
theorem squareValue_congr (U : List (G.variables ι).Point)
    {g g' : List (G.variables ι).Point → StateRing}
    (h : ∀ m, m.length ≤ 1 → g m = g' m) :
    squareValue G hA V oN K U g = squareValue G hA V oN K U g' := by
  have hk : ∀ S, listKernelValue (operatorKernel V G oN K S) g =
      listKernelValue (operatorKernel V G oN K S) g' := fun S =>
    listKernelValue_congr fun c hc => h _ (length_le_one_of_mem_operatorKernel V G oN K hc)
  have h₂ : ∀ S, (listKernelValue (operatorKernel V G oN K S) fun m => match m with
      | [y] => (((boundaryMap G hA).apply y).map fun z => g [z]).sum
      | _ => 0) =
      listKernelValue (operatorKernel V G oN K S) fun m => match m with
        | [y] => (((boundaryMap G hA).apply y).map fun z => g' [z]).sum
        | _ => 0 := fun S => by
    refine listKernelValue_congr fun c _ => ?_
    obtain ⟨r, _ | ⟨y, _ | ⟨z, m⟩⟩⟩ := c
    · rfl
    · exact congrArg List.sum (List.map_congr_left fun z _ => h [z] le_rfl)
    · rfl
  have h₃ : nestedValue (operatorKernel V G oN K) U g =
      nestedValue (operatorKernel V G oN K) U g' := by
    simp only [nestedValue, hk]
  simp only [squareValue, hk, h₃]
  exact congrArg₂ (· + ·) (congrArg₂ (· * ·) rfl (congrArg₂ (· + ·) rfl (h₂ U))) rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- **The kernel of the square is additive in the functional.** -/
theorem squareValue_add (U : List (G.variables ι).Point)
    (g g' : List (G.variables ι).Point → StateRing) :
    squareValue G hA V oN K U (fun m => g m + g' m) =
      squareValue G hA V oN K U g + squareValue G hA V oN K U g' := by
  have hd : (fun S => listKernelValue (operatorKernel V G oN K S) fun m => g m + g' m) =
      (fun S => listKernelValue (operatorKernel V G oN K S) g) +
        fun S => listKernelValue (operatorKernel V G oN K S) g' :=
    funext fun S => listKernelValue_add _ g g'
  have h₂ : ∀ S, (listKernelValue (operatorKernel V G oN K S) fun m => match m with
      | [y] => (((boundaryMap G hA).apply y).map fun z => g [z] + g' [z]).sum
      | _ => 0) =
      (listKernelValue (operatorKernel V G oN K S) fun m => match m with
        | [y] => (((boundaryMap G hA).apply y).map fun z => g [z]).sum
        | _ => 0) +
      listKernelValue (operatorKernel V G oN K S) fun m => match m with
        | [y] => (((boundaryMap G hA).apply y).map fun z => g' [z]).sum
        | _ => 0 := fun S => by
    rw [← listKernelValue_add]
    refine listKernelValue_congr fun c _ => ?_
    obtain ⟨r, _ | ⟨y, _ | ⟨z, m⟩⟩⟩ := c <;> simp [List.sum_map_add]
  have h₃ : nestedValue (operatorKernel V G oN K) U (fun m => g m + g' m) =
      nestedValue (operatorKernel V G oN K) U g +
        nestedValue (operatorKernel V G oN K) U g' := by
    simp only [nestedValue]
    rw [← splitSum_add]
    refine splitSum_congr fun S T _ => ?_
    rw [← listKernelValue_add]
    refine listKernelValue_congr fun c _ => ?_
    obtain ⟨r, _ | ⟨y, _ | ⟨z, m⟩⟩⟩ := c <;> simp [listKernelValue_add]
  have key : ∀ c A A' B B' C C' : StateRing,
      c * (A + A' + (B + B')) + (C + C') = c * (A + B) + C + (c * (A' + B') + C') := by
    intros
    ring
  simp only [squareValue, hd, derivation_add, h₃, Pi.add_apply]
  exact (congrArg₂ (· + ·) (congrArg₂ (· * ·) rfl (congrArg₂ (· + ·) rfl (h₂ U))) rfl).trans
    (key _ _ _ _ _ _ _)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- **The kernel of the square commutes with scalars.** -/
theorem squareValue_const_mul (U : List (G.variables ι).Point) (a : StateRing)
    (g : List (G.variables ι).Point → StateRing) :
    squareValue G hA V oN K U (fun m => a * g m) = a * squareValue G hA V oN K U g := by
  have hd : (fun S => listKernelValue (operatorKernel V G oN K S) fun m => a * g m) =
      a • fun S => listKernelValue (operatorKernel V G oN K S) g :=
    funext fun S => listKernelValue_const_mul _ a g
  have h₂ : ∀ S, (listKernelValue (operatorKernel V G oN K S) fun m => match m with
      | [y] => (((boundaryMap G hA).apply y).map fun z => a * g [z]).sum
      | _ => 0) =
      a * listKernelValue (operatorKernel V G oN K S) fun m => match m with
        | [y] => (((boundaryMap G hA).apply y).map fun z => g [z]).sum
        | _ => 0 := fun S => by
    rw [← listKernelValue_const_mul]
    refine listKernelValue_congr fun c _ => ?_
    obtain ⟨r, _ | ⟨y, _ | ⟨z, m⟩⟩⟩ := c <;> simp [List.sum_map_mul_left]
  have h₃ : nestedValue (operatorKernel V G oN K) U (fun m => a * g m) =
      a * nestedValue (operatorKernel V G oN K) U g := by
    simp only [nestedValue]
    rw [← splitSum_const_mul]
    refine splitSum_congr fun S T _ => ?_
    rw [← listKernelValue_const_mul]
    refine listKernelValue_congr fun c _ => ?_
    obtain ⟨r, _ | ⟨y, _ | ⟨z, m⟩⟩⟩ := c <;> simp [listKernelValue_const_mul]
  have key : ∀ c A B C : StateRing, c * (a * A + a * B) + a * C = a * (c * (A + B) + C) := by
    intros
    ring
  simp only [squareValue, hd, derivation_smul, h₃, Pi.smul_apply, smul_eq_mul]
  exact (congrArg₂ (· + ·) (congrArg₂ (· * ·) rfl (congrArg₂ (· + ·) rfl (h₂ U))) rfl).trans
    (key _ _ _ _)

end BVBFV
