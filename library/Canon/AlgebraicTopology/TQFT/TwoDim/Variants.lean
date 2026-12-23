/-
Topological field theories whose cobordisms are embedded in a Euclidean slab.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Topology.Algebra.Module.Determinant

/-!
# Genus zero field theories

Put `n = d + 2`.  An `n`-dimensional theory of genus zero is evaluated only on cobordisms of
dimension `d` that are embedded in `ℝ^n`.  The category of these cobordisms is built here.  Its
objects are closed oriented manifolds of dimension `d - 1` lying in `ℝ^(d + 1)`.  A morphism is an
oriented cobordism in a layer `ℝ^(d + 1) × [0, h]`, where two cobordisms count as equal if an
isotopy that keeps the ends relates them.  The case `n = 3` is that of tangles.  One composes by
placing layers on top of each other; for the tensor product, the second factor is put on the right
of the first.

For both to be strictly associative a cobordism has a height, which may be any `h ≥ 0`, and a wall
on its right, behind which its neighbour stands.  Neither matters up to isomorphism.

All these manifolds are oriented submanifolds of codimension two.  Such a submanifold is given here
by its conormal frames: at its points these are the linear maps onto the plane that vanish on the
tangent space and carry the orientation of the normal plane to that of the plane; at all other
points there are none.

## Main definitions

* `Tangle.IsSmoothFamily P`: a smooth family of oriented submanifolds of codimension two.
* `Tangle.EmbeddedManifold d`: closed oriented manifolds in `ℝ^(d + 1)`.
* `Tangle.EmbeddedBordism Y₀ Y₁`: the cobordisms, and `Tangle.EmbeddedBordism Y₀ Y₁ S` their smooth
  families.
* `Tangle.TangleCategory d`: the monoidal category of cobordisms in `ℝ^(d + 2)`.
* `Tangle.GenusZeroTQFT d 𝓐`: genus zero theories valued in `𝓐`.
-/

open CategoryTheory
open CategoryTheory.Limits CategoryTheory.MonoidalCategory Set Filter
open scoped ContDiff Topology

noncomputable section

universe v u

namespace Tangle

section Frames

variable {X Y Z S T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup S]
  [NormedSpace ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- The conormal frames of the origin of the plane at the point `z`: at the origin the linear maps
that preserve orientation, elsewhere none. -/
def originFrames (z : ℝ × ℝ) : Set (ℝ × ℝ →L[ℝ] ℝ × ℝ) :=
  {A | z = 0 ∧ 0 < A.det}

/-- The conormal frames at `y` of the preimage under `h` of the submanifold with the frames `P`. -/
def pullFrames (h : Y → X) (P : X → Set (X →L[ℝ] ℝ × ℝ)) (y : Y) : Set (Y →L[ℝ] ℝ × ℝ) :=
  (· ∘SL fderiv ℝ h y) '' P (h y)

/-- The sets `P s x` are the conormal frames, at the points `x`, of a smooth family of oriented
submanifolds of codimension two, closed as subsets: near every parameter and point they are given
by an equation `F (s, x) = 0` with values in the plane, smooth in both and regular in `x`. -/
def IsSmoothFamily (P : S → X → Set (X →L[ℝ] ℝ × ℝ)) : Prop :=
  ∀ s x, ∃ F : S × X → ℝ × ℝ, ContDiff ℝ ∞ F ∧
    (F (s, x) = 0 → Function.Surjective (fderiv ℝ (fun y => F (s, y)) x)) ∧
    ∀ᶠ q in 𝓝 (s, x), P q.1 q.2 = pullFrames (fun y => F (q.1, y)) originFrames q.2

/-- The preimage of a preimage is the preimage under the composite. -/
theorem pullFrames_comp {h : Y → X} {k : Z → Y} {z : Z} (hh : DifferentiableAt ℝ h (k z))
    (hk : DifferentiableAt ℝ k z) (P : X → Set (X →L[ℝ] ℝ × ℝ)) :
    pullFrames k (pullFrames h P) z = pullFrames (h ∘ k) P z := by
  simp only [pullFrames, image_image, fderiv_comp z hh hk, Function.comp_apply]
  rfl

/-- The preimage under the identity. -/
theorem pullFrames_id (P : X → Set (X →L[ℝ] ℝ × ℝ)) : pullFrames id P = P := by
  funext x
  simp [pullFrames]

/-- The preimage under a translation. -/
theorem pullFrames_sub_const (P : X → Set (X →L[ℝ] ℝ × ℝ)) (c x : X) :
    pullFrames (fun x => x - c) P x = P (x - c) := by
  simp [pullFrames, fderiv_sub_const]

/-- The preimage of a union. -/
theorem pullFrames_union (h : Y → X) (P Q : X → Set (X →L[ℝ] ℝ × ℝ)) (y : Y) :
    pullFrames h (fun x => P x ∪ Q x) y = pullFrames h P y ∪ pullFrames h Q y :=
  image_union _ _ _

/-- The points of the preimage are those that are mapped into the submanifold. -/
theorem nonempty_pullFrames {h : Y → X} {P : X → Set (X →L[ℝ] ℝ × ℝ)} {y : Y} :
    (pullFrames h P y).Nonempty ↔ (P (h y)).Nonempty :=
  image_nonempty

variable {P Q : S → X → Set (X →L[ℝ] ℝ × ℝ)}

/-- Smoothness is local. -/
theorem isSmoothFamily_of_eventually
    (h : ∀ s x, ∃ Q : S → X → Set (X →L[ℝ] ℝ × ℝ), IsSmoothFamily Q ∧
      ∀ᶠ q in 𝓝 (s, x), P q.1 q.2 = Q q.1 q.2) : IsSmoothFamily P := fun s x => by
  obtain ⟨Q, hQ, e⟩ := h s x
  obtain ⟨F, h₁, h₂, h₃⟩ := hQ s x
  exact ⟨F, h₁, h₂, by filter_upwards [e, h₃] with q e e' using e.trans e'⟩

/-- The empty family is smooth. -/
theorem isSmoothFamily_empty : IsSmoothFamily fun (_ : S) (_ : X) => (∅ : Set (X →L[ℝ] ℝ × ℝ)) :=
  fun _ _ => ⟨fun _ => (1, 0), contDiff_const, fun h => absurd (congrArg Prod.fst h) one_ne_zero,
    Eventually.of_forall fun _ => by simp [pullFrames, originFrames]⟩

/-- The points outside the submanifolds of a smooth family form an open set. -/
theorem IsSmoothFamily.eventually_empty (h : IsSmoothFamily P) {s : S} {x : X} (hP : P s x = ∅) :
    ∀ᶠ q in 𝓝 (s, x), P q.1 q.2 = ∅ := by
  obtain ⟨F, h₁, h₂, h₃⟩ := h s x
  have h₀ : F (s, x) ≠ 0 := fun h => by
    have : (P s x).Nonempty := h₃.self_of_nhds ▸ nonempty_pullFrames.2
      ⟨.id ℝ _, h, by simp [ContinuousLinearMap.det]⟩
    exact this.ne_empty hP
  filter_upwards [h₃, h₁.continuous.continuousAt.eventually_ne h₀] with q hq hq'
  rw [hq, ← not_nonempty_iff_eq_empty, nonempty_pullFrames]
  exact fun ⟨L, hL⟩ => hq' hL.1

/-- The union of two smooth families without common points is smooth. -/
theorem IsSmoothFamily.union (hP : IsSmoothFamily P) (hQ : IsSmoothFamily Q)
    (h : ∀ s x, (P s x).Nonempty → ¬(Q s x).Nonempty) :
    IsSmoothFamily fun s x => P s x ∪ Q s x :=
  isSmoothFamily_of_eventually fun s x => by
    by_cases hx : (P s x).Nonempty
    · refine ⟨P, hP, ?_⟩
      filter_upwards [hQ.eventually_empty (not_nonempty_iff_eq_empty.1 (h s x hx))] with q hq
      simp [hq]
    · refine ⟨Q, hQ, ?_⟩
      filter_upwards [hP.eventually_empty (not_nonempty_iff_eq_empty.1 hx)] with q hq
      simp [hq]

/-- The preimages of a smooth family under a smooth family of submersions form a smooth family. -/
theorem IsSmoothFamily.pull (hP : IsSmoothFamily P) {θ : T → S} {Φ : T → Y → X}
    (hθ : ContDiff ℝ ∞ θ) (hΦ : ContDiff ℝ ∞ fun q : T × Y => Φ q.1 q.2)
    (hs : ∀ t y, Function.Surjective (fderiv ℝ (Φ t) y)) :
    IsSmoothFamily fun t => pullFrames (Φ t) (P (θ t)) := fun t y => by
  obtain ⟨F, h₁, h₂, h₃⟩ := hP (θ t) (Φ t y)
  have hc : ContDiff ℝ ∞ fun q : T × Y => (θ q.1, Φ q.1 q.2) := (hθ.comp contDiff_fst).prodMk hΦ
  have d₁ (s : S) : Differentiable ℝ fun x => F (s, x) :=
    (h₁.comp (contDiff_prodMk_right s)).differentiable (by simp)
  have d₂ (t : T) : Differentiable ℝ (Φ t) :=
    (hΦ.comp (contDiff_prodMk_right t)).differentiable (by simp)
  refine ⟨fun q => F (θ q.1, Φ q.1 q.2), h₁.comp hc, fun h => ?_, ?_⟩
  · have := fderiv_comp (g := fun x => F (θ t, x)) y (d₁ _ _) (d₂ t y)
    exact this ▸ (h₂ h).comp (hs t y)
  · filter_upwards [hc.continuous.continuousAt.eventually h₃] with q hq
    refine Eq.trans ?_ (pullFrames_comp (d₁ _ _) (d₂ q.1 q.2) _)
    exact congrArg (Set.image _) hq

/-- A smooth family stays smooth when its members are translated and its parameters changed. -/
theorem IsSmoothFamily.sub (hP : IsSmoothFamily P) {θ : T → S} {c : T → X} (hθ : ContDiff ℝ ∞ θ)
    (hc : ContDiff ℝ ∞ c) : IsSmoothFamily fun t x => P (θ t) (x - c t) := by
  have := hP.pull (Φ := fun t x => x - c t) hθ (contDiff_snd.sub (hc.comp contDiff_fst))
    fun t x => by simpa [fderiv_sub_const] using Function.surjective_id
  simpa only [funext (pullFrames_sub_const _ _)] using this

end Frames

/-- The Euclidean space of dimension `d + 1`, with its first coordinate set apart. -/
abbrev Space (d : ℕ) : Type := ℝ × EuclideanSpace ℝ (Fin d)

/-- A closed oriented manifold of dimension `d - 1` in `ℝ^(d + 1)`, given by its conormal frames.
It lies between two walls, where the first coordinate is `0` and where it is `width`.

See more: khovanov-functor-valued-tangles p.52
Convention: the source's `n` is `d + 2`; a manifold is oriented by an orientation of its normal planes; any closed manifold can be moved to the right of the wall at `0`, and the place of the other wall does not matter up to isomorphism. -/
@[ext]
structure EmbeddedManifold (d : ℕ) where
  /-- The conormal frames at each point. -/
  frames : Space d → Set (Space d →L[ℝ] ℝ × ℝ)
  /-- The manifold is smooth and a closed subset. -/
  isSmooth : IsSmoothFamily fun _ : Unit => frames
  /-- The place of the wall on the right. -/
  width : ℝ
  /-- The walls are in the right order. -/
  width_nonneg : 0 ≤ width
  /-- The manifold lies strictly between the walls. -/
  fst_mem : ∀ x, (frames x).Nonempty → x.1 ∈ Ioo 0 width
  /-- The manifold is bounded. -/
  bounded : ∃ R, ∀ x, (frames x).Nonempty → ‖x‖ ≤ R

variable {d : ℕ}

/-- What the straight cylinder over `Y` is like at every height: its frames and its wall. -/
def EmbeddedManifold.layer (Y : EmbeddedManifold d) :
    (Space d → Set (Space d × ℝ →L[ℝ] ℝ × ℝ)) × ℝ :=
  (fun x => (· ∘SL ContinuousLinearMap.fst ℝ (Space d) ℝ) '' Y.frames x, Y.width)

/-- What a family with the frames `P` and the walls `w` is like at the parameter `q.1` and the
height `q.2`. -/
def layer {S : Type} (P : S → Space d × ℝ → Set (Space d × ℝ →L[ℝ] ℝ × ℝ)) (w : S → ℝ → ℝ)
    (q : S × ℝ) : (Space d → Set (Space d × ℝ →L[ℝ] ℝ × ℝ)) × ℝ :=
  (fun x => P q.1 (x, q.2), w q.1 q.2)

/-- An oriented cobordism of dimension `d` in `ℝ^(d + 2)` from `Y₀` to `Y₁`, for `d = 1` a tangle:
an oriented submanifold of `ℝ^(d + 1) × ℝ` that is the straight cylinder over `Y₀` at the heights up
to `0` and the one over `Y₁` from some height on, and also near these heights.  With `S`, a smooth
family of them with parameters in `S`.

See more: khovanov-functor-valued-tangles p.52
See more: khovanov-functor-valued-tangles p.1
See more: khovanov-functor-valued-tangles p.2
Convention: the morphisms of the category of cobordisms before isotopy, in every dimension; a cobordism is extended by straight cylinders below the height `0` and above its own height, which may be any number that is not negative; without `S` there is a single one. -/
@[ext]
structure EmbeddedBordism (Y₀ Y₁ : EmbeddedManifold d) (S : Type := Unit) [NormedAddCommGroup S]
    [NormedSpace ℝ S] where
  /-- The conormal frames at each point. -/
  frames : S → Space d × ℝ → Set (Space d × ℝ →L[ℝ] ℝ × ℝ)
  /-- The submanifolds form a smooth family and are closed subsets. -/
  isSmooth : IsSmoothFamily frames
  /-- The place of the wall on the right at each height. -/
  width : S → ℝ → ℝ
  /-- The wall is smooth. -/
  contDiff_width : ContDiff ℝ ∞ fun q : S × ℝ => width q.1 q.2
  /-- The walls are in the right order. -/
  width_nonneg : ∀ s t, 0 ≤ width s t
  /-- The submanifold lies strictly between the walls. -/
  fst_mem : ∀ s p, (frames s p).Nonempty → p.1.1 ∈ Ioo 0 (width s p.2)
  /-- The submanifold is bounded at each height. -/
  bounded : ∀ q : S × ℝ, ∃ R, ∀ᶠ q' in 𝓝 q, ∀ x, (frames q'.1 (x, q'.2)).Nonempty → ‖x‖ ≤ R
  /-- The height of the cobordism. -/
  height : S → ℝ
  /-- The height varies smoothly. -/
  contDiff_height : ContDiff ℝ ∞ height
  /-- The upper end is not below the lower one. -/
  height_nonneg : ∀ s, 0 ≤ height s
  /-- The lower end is `Y₀`. -/
  lower : ∀ s t, t ≤ 0 → ∀ᶠ q in 𝓝 (s, t), layer frames width q = Y₀.layer
  /-- The upper end is `Y₁`. -/
  upper : ∀ s t, height s ≤ t → ∀ᶠ q in 𝓝 (s, t), layer frames width q = Y₁.layer

/-- A point is not much farther from the origin than its translate. -/
theorem norm_le_of_shift (x : Space d) {w R : ℝ} (hw : 0 ≤ w) (h : ‖(x.1 - w, x.2)‖ ≤ R) :
    ‖x‖ ≤ R + w := by
  have e : x = (x.1 - w, x.2) + (w, 0) := by simp
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add h ?_)
  simp [Prod.norm_def, abs_of_nonneg hw, hw]

/-- Equal layers have equal frames. -/
theorem frames_eq_of_layer_eq {S : Type} {P Q : S → Space d × ℝ → Set (Space d × ℝ →L[ℝ] ℝ × ℝ)}
    {w w' : S → ℝ → ℝ} {q r : S × ℝ} (h : layer P w q = layer Q w' r) (x : Space d) :
    P q.1 (x, q.2) = Q r.1 (x, r.2) :=
  congrFun (congrArg Prod.fst h) x

namespace EmbeddedManifold

/-- The empty manifold. -/
def empty (d : ℕ) : EmbeddedManifold d where
  frames _ := ∅
  isSmooth := isSmoothFamily_empty
  width := 0
  width_nonneg := le_rfl
  fst_mem _ h := absurd h not_nonempty_empty
  bounded := ⟨0, fun _ h => absurd h not_nonempty_empty⟩

/-- The manifold `Y` with `Y'` behind its wall. -/
def tensor (Y Y' : EmbeddedManifold d) : EmbeddedManifold d where
  frames x := Y.frames x ∪ Y'.frames (x.1 - Y.width, x.2)
  width := Y.width + Y'.width
  width_nonneg := add_nonneg Y.width_nonneg Y'.width_nonneg
  isSmooth := by
    have := Y'.isSmooth.sub contDiff_id (contDiff_const (c := ((Y.width, 0) : Space d)))
    simp only [Prod.sub_def, sub_zero] at this
    exact Y.isSmooth.union this fun _ x h h' =>
      (sub_pos.1 (Y'.fst_mem _ h').1).not_gt (Y.fst_mem x h).2
  fst_mem x h := by
    rcases union_nonempty.1 h with h | h
    · exact ⟨(Y.fst_mem x h).1,
        (Y.fst_mem x h).2.trans_le (le_add_of_nonneg_right Y'.width_nonneg)⟩
    · exact ⟨Y.width_nonneg.trans_lt (sub_pos.1 (Y'.fst_mem _ h).1),
        sub_lt_iff_lt_add'.1 (Y'.fst_mem _ h).2⟩
  bounded := by
    obtain ⟨⟨R, h⟩, R', h'⟩ := Y.bounded, Y'.bounded
    refine ⟨max R (R' + Y.width), fun x hx => ?_⟩
    rcases union_nonempty.1 hx with hx | hx
    · exact (h x hx).trans (le_max_left _ _)
    · exact (norm_le_of_shift x Y.width_nonneg (h' _ hx)).trans (le_max_right _ _)

/-- Placing side by side is associative. -/
theorem tensor_assoc (X Y Z : EmbeddedManifold d) :
    (X.tensor Y).tensor Z = X.tensor (Y.tensor Z) :=
  EmbeddedManifold.ext (funext fun x => by
    simp only [tensor, union_assoc, sub_add_eq_sub_sub]) (add_assoc _ _ _)

/-- The empty manifold is a left unit. -/
theorem empty_tensor (X : EmbeddedManifold d) : (empty d).tensor X = X :=
  EmbeddedManifold.ext (funext fun x => by simp [tensor, empty]) (zero_add _)

/-- The empty manifold is a right unit. -/
theorem tensor_empty (X : EmbeddedManifold d) : X.tensor (empty d) = X :=
  EmbeddedManifold.ext (funext fun x => by simp [tensor, empty]) (add_zero _)

end EmbeddedManifold

/-- Two functions that agree where they are glued. -/
theorem eventually_glue {α S : Type*} [TopologicalSpace S] {T : S → ℝ} (hT : Continuous T)
    {A B C : S × ℝ → α} (hAB : ∀ s, ∀ᶠ q in 𝓝 (s, T s), A q = B q)
    (hC : ∀ q, C q = if q.2 ≤ T q.1 then A q else B q) (q : S × ℝ) :
    (q.2 ≤ T q.1 → ∀ᶠ r in 𝓝 q, C r = A r) ∧ (T q.1 ≤ q.2 → ∀ᶠ r in 𝓝 q, C r = B r) := by
  have h (h : q.2 = T q.1) : ∀ᶠ r in 𝓝 q, A r = B r := by
    simpa [← h] using hAB q.1
  have hl (h : q.2 < T q.1) : ∀ᶠ r in 𝓝 q, r.2 < T r.1 :=
    continuousAt_snd.eventually_lt (hT.comp continuous_fst).continuousAt h
  have hr (h : T q.1 < q.2) : ∀ᶠ r in 𝓝 q, T r.1 < r.2 :=
    (hT.comp continuous_fst).continuousAt.eventually_lt continuousAt_snd h
  constructor <;> intro hq <;> rcases hq.lt_or_eq with hq | hq
  · filter_upwards [hl hq] with r hr using by rw [hC, if_pos hr.le]
  · filter_upwards [h hq] with r hr using by rw [hC]; split_ifs <;> simp [hr]
  · filter_upwards [hr hq] with r hr using by rw [hC, if_neg hr.not_ge]
  · filter_upwards [h hq.symm] with r hr using by rw [hC]; split_ifs <;> simp [hr]

namespace EmbeddedBordism

variable {S S' : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup S']
  [NormedSpace ℝ S'] {Y₀ Y₁ Y₂ Y₃ Z₀ Z₁ Z₂ : EmbeddedManifold d}

/-- The family with the member `P` at `θ s` as its member at `s`. -/
def reparam (P : EmbeddedBordism Y₀ Y₁ S) (θ : S' → S) (hθ : ContDiff ℝ ∞ θ) :
    EmbeddedBordism Y₀ Y₁ S' :=
  have hc (q : S' × ℝ) : Tendsto (fun q : S' × ℝ => (θ q.1, q.2)) (𝓝 q) (𝓝 (θ q.1, q.2)) :=
    ((hθ.continuous.comp continuous_fst).prodMk continuous_snd).tendsto q
  { frames := fun s => P.frames (θ s)
    width := fun s => P.width (θ s)
    height := fun s => P.height (θ s)
    isSmooth := by simpa only [sub_zero] using P.isSmooth.sub hθ (contDiff_const (c := 0))
    contDiff_width := P.contDiff_width.comp ((hθ.comp contDiff_fst).prodMk contDiff_snd)
    width_nonneg := fun s => P.width_nonneg (θ s)
    fst_mem := fun s => P.fst_mem (θ s)
    bounded := fun q => (P.bounded (θ q.1, q.2)).imp fun R h => (hc q).eventually h
    contDiff_height := P.contDiff_height.comp hθ
    height_nonneg := fun s => P.height_nonneg (θ s)
    lower := fun s t h => (hc (s, t)).eventually (P.lower (θ s) t h)
    upper := fun s t h => (hc (s, t)).eventually (P.upper (θ s) t h) }

/-- The member of a family at the parameter `s`. -/
def member (P : EmbeddedBordism Y₀ Y₁ S) (s : S) : EmbeddedBordism Y₀ Y₁ :=
  P.reparam (fun _ => s) contDiff_const

/-- The constant family. -/
def const (S : Type) [NormedAddCommGroup S] [NormedSpace ℝ S] (a : EmbeddedBordism Y₀ Y₁) :
    EmbeddedBordism Y₀ Y₁ S :=
  a.reparam (fun _ => ()) contDiff_const

/-- The members of a constant family. -/
theorem member_const (a : EmbeddedBordism Y₀ Y₁) (s : S) : (a.const S).member s = a := by
  ext1 <;> rfl

/-- Families with equal layers and equal heights are equal. -/
theorem ext_layer {P Q : EmbeddedBordism Y₀ Y₁ S}
    (h : ∀ s t, layer P.frames P.width (s, t) = layer Q.frames Q.width (s, t))
    (h' : P.height = Q.height) : P = Q :=
  EmbeddedBordism.ext (funext fun s => funext fun p => frames_eq_of_layer_eq (h s p.2) p.1)
    (funext fun s => funext fun t => congrArg Prod.snd (h s t)) h'

/-- The straight cylinder over `Y`, of height `0`. -/
protected def id (Y : EmbeddedManifold d) : EmbeddedBordism Y Y where
  frames _ p := Y.layer.1 p.1
  width _ _ := Y.width
  height _ := 0
  isSmooth := by
    have h := Y.isSmooth.pull contDiff_id (Φ := fun _ => (Prod.fst : Space d × ℝ → Space d))
      (by fun_prop) fun _ p => by
        rw [fderiv_fst]
        exact Prod.fst_surjective
    have e : pullFrames (Prod.fst : Space d × ℝ → Space d) Y.frames = fun p => Y.layer.1 p.1 :=
      funext fun p => by
        rw [pullFrames, fderiv_fst]
        rfl
    simpa only [e] using h
  contDiff_width := contDiff_const
  width_nonneg _ _ := Y.width_nonneg
  fst_mem _ p h := Y.fst_mem p.1 (image_nonempty.1 h)
  bounded _ := Y.bounded.imp fun _ h => Eventually.of_forall fun _ x hx => h x (image_nonempty.1 hx)
  contDiff_height := contDiff_const
  height_nonneg _ := le_rfl
  lower _ _ _ := Eventually.of_forall fun _ => rfl
  upper _ _ _ := Eventually.of_forall fun _ => rfl

/-- Shifting a layer to height zero. -/
theorem tendsto_sub_height (P : EmbeddedBordism Y₀ Y₁ S) (q : S × ℝ) :
    Tendsto (fun q : S × ℝ => (q.1, q.2 - P.height q.1)) (𝓝 q) (𝓝 (q.1, q.2 - P.height q.1)) :=
  (continuous_fst.prodMk
    (continuous_snd.sub (P.contDiff_height.continuous.comp continuous_fst))).tendsto q

/-- Near every layer, `P` with `Q` on top of it is like `P` or like `Q`. -/
theorem eventually_stack (P : EmbeddedBordism Y₀ Y₁ S) (Q : EmbeddedBordism Y₁ Y₂ S) (q : S × ℝ) :
    (q.2 ≤ P.height q.1 → ∀ᶠ r in 𝓝 q,
      layer (fun s p => if p.2 ≤ P.height s then P.frames s p
          else Q.frames s (p.1, p.2 - P.height s))
        (fun s t => if t ≤ P.height s then P.width s t else Q.width s (t - P.height s)) r =
      layer P.frames P.width r) ∧
    (P.height q.1 ≤ q.2 → ∀ᶠ r in 𝓝 q,
      layer (fun s p => if p.2 ≤ P.height s then P.frames s p
          else Q.frames s (p.1, p.2 - P.height s))
        (fun s t => if t ≤ P.height s then P.width s t else Q.width s (t - P.height s)) r =
      layer Q.frames Q.width (r.1, r.2 - P.height r.1)) := by
  refine eventually_glue P.contDiff_height.continuous (fun s => ?_) (fun q => ?_) q
  · filter_upwards [P.upper s _ le_rfl, (P.tendsto_sub_height (s, P.height s)).eventually
      (Q.lower s _ (sub_self _).le)] with q h h' using h.trans h'.symm
  · simp only [layer]
    split_ifs <;> rfl

/-- The cobordism `P` with `Q` on top of it. -/
def comp (P : EmbeddedBordism Y₀ Y₁ S) (Q : EmbeddedBordism Y₁ Y₂ S) :
    EmbeddedBordism Y₀ Y₂ S where
  frames s p := if p.2 ≤ P.height s then P.frames s p else Q.frames s (p.1, p.2 - P.height s)
  width s t := if t ≤ P.height s then P.width s t else Q.width s (t - P.height s)
  height s := P.height s + Q.height s
  isSmooth := isSmoothFamily_of_eventually fun s p => by
    have hp : Tendsto (fun q : S × Space d × ℝ => (q.1, q.2.2)) (𝓝 (s, p)) (𝓝 (s, p.2)) :=
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).tendsto (s, p)
    rcases le_total p.2 (P.height s) with h | h
    · exact ⟨_, P.isSmooth, (hp.eventually ((eventually_stack P Q _).1 h)).mono fun q hq =>
        frames_eq_of_layer_eq hq q.2.1⟩
    · have := Q.isSmooth.sub contDiff_id ((contDiff_const (c := (0 : Space d))).prodMk
        P.contDiff_height)
      simp only [Prod.sub_def, sub_zero] at this
      exact ⟨_, this, (hp.eventually ((eventually_stack P Q _).2 h)).mono fun q hq =>
        frames_eq_of_layer_eq hq q.2.1⟩
  contDiff_width := contDiff_iff_contDiffAt.2 fun q => by
    rcases le_total q.2 (P.height q.1) with h | h
    · exact P.contDiff_width.contDiffAt.congr_of_eventuallyEq
        (((eventually_stack P Q q).1 h).mono fun r hr => congrArg Prod.snd hr)
    · exact (Q.contDiff_width.comp (contDiff_fst.prodMk (contDiff_snd.sub
        (P.contDiff_height.comp contDiff_fst)))).contDiffAt.congr_of_eventuallyEq
        (((eventually_stack P Q q).2 h).mono fun r hr => congrArg Prod.snd hr)
  width_nonneg s t := by
    split_ifs
    exacts [P.width_nonneg _ _, Q.width_nonneg _ _]
  fst_mem s p := by
    split_ifs
    exacts [P.fst_mem s p, Q.fst_mem s (p.1, p.2 - P.height s)]
  bounded q := by
    rcases le_total q.2 (P.height q.1) with h | h
    · obtain ⟨R, hR⟩ := P.bounded q
      exact ⟨R, (((eventually_stack P Q q).1 h).and hR).mono fun r hr x hx =>
        hr.2 x (frames_eq_of_layer_eq hr.1 x ▸ hx)⟩
    · obtain ⟨R, hR⟩ := Q.bounded (q.1, q.2 - P.height q.1)
      exact ⟨R, (((eventually_stack P Q q).2 h).and
        ((P.tendsto_sub_height q).eventually hR)).mono fun r hr x hx =>
        hr.2 x (frames_eq_of_layer_eq hr.1 x ▸ hx)⟩
  contDiff_height := P.contDiff_height.add Q.contDiff_height
  height_nonneg s := add_nonneg (P.height_nonneg s) (Q.height_nonneg s)
  lower s t ht := by
    filter_upwards [(eventually_stack P Q (s, t)).1 (ht.trans (P.height_nonneg s)),
      P.lower s t ht] with q h h' using h.trans h'
  upper s t ht := by
    filter_upwards [(eventually_stack P Q (s, t)).2
      ((le_add_of_nonneg_right (Q.height_nonneg s)).trans ht),
      (P.tendsto_sub_height (s, t)).eventually (Q.upper s _ (le_sub_iff_add_le'.2 ht))] with q h h'
        using h.trans h'

/-- The layers of `P` with `Q` on top of it. -/
theorem layer_comp (P : EmbeddedBordism Y₀ Y₁ S) (Q : EmbeddedBordism Y₁ Y₂ S) (s : S) (t : ℝ) :
    layer (P.comp Q).frames (P.comp Q).width (s, t) = if t ≤ P.height s
      then layer P.frames P.width (s, t) else layer Q.frames Q.width (s, t - P.height s) := by
  simp only [layer, comp]
  split_ifs <;> rfl

/-- Nothing changes when a straight cylinder is put below. -/
theorem id_comp (a : EmbeddedBordism Y₀ Y₁) : (EmbeddedBordism.id Y₀).comp a = a := by
  refine ext_layer (fun s t => ?_) (funext fun s => zero_add _)
  rw [layer_comp]
  change (if t ≤ 0 then Y₀.layer else layer a.frames a.width (s, t - 0)) = _
  split_ifs with h
  · exact (a.lower s t h).self_of_nhds.symm
  · rw [sub_zero]

/-- Nothing changes when a straight cylinder is put on top. -/
theorem comp_id (a : EmbeddedBordism Y₀ Y₁) : a.comp (EmbeddedBordism.id Y₁) = a := by
  refine ext_layer (fun s t => ?_) (funext fun s => add_zero _)
  rw [layer_comp]
  split_ifs with h
  · rfl
  · exact (a.upper s t (le_of_not_ge h)).self_of_nhds.symm

/-- Stacking is associative. -/
theorem comp_assoc (a : EmbeddedBordism Y₀ Y₁) (b : EmbeddedBordism Y₁ Y₂)
    (c : EmbeddedBordism Y₂ Y₃) : (a.comp b).comp c = a.comp (b.comp c) := by
  refine ext_layer (fun s t => ?_) (funext fun s => add_assoc _ _ _)
  simp only [layer_comp]
  change (if t ≤ a.height s + b.height s then _
    else layer _ _ (s, t - (a.height s + b.height s))) = _
  by_cases h : t ≤ a.height s
  · rw [if_pos h, if_pos h, if_pos (h.trans (le_add_of_nonneg_right (b.height_nonneg s)))]
  · simp only [if_neg h, sub_add_eq_sub_sub, ← sub_le_iff_le_add']

/-- The shear of `ℝ^(d + 1) × ℝ` to the left, by `w t` at the height `t`. -/
def shear (w : ℝ → ℝ) (p : Space d × ℝ) : Space d × ℝ :=
  ((p.1.1 - w p.2, p.1.2), p.2)

/-- A smooth shear is differentiable. -/
theorem differentiable_shear {w : ℝ → ℝ} (hw : Differentiable ℝ w) :
    Differentiable ℝ (shear w (d := d)) := by
  unfold shear
  fun_prop

/-- Shears are composed by adding them. -/
theorem shear_comp_shear (w v : ℝ → ℝ) : shear v ∘ shear w = shear (d := d) (w + v) := by
  funext p
  simp [shear, sub_add_eq_sub_sub]

/-- The shear by zero. -/
theorem shear_zero : shear 0 = id (α := Space d × ℝ) := by
  funext p
  simp [shear]

/-- The derivative of a shear is onto. -/
theorem surjective_fderiv_shear {w : ℝ → ℝ} (hw : Differentiable ℝ w) (p : Space d × ℝ) :
    Function.Surjective (fderiv ℝ (shear w) p) := by
  have e : shear (-w) (shear w p) = p := by simp [shear]
  have := fderiv_comp (shear w p) (differentiable_shear hw (shear (-w) (shear w p)))
    (differentiable_shear hw.neg (shear w p))
  rw [shear_comp_shear, neg_add_cancel, shear_zero, fderiv_id, e] at this
  exact Function.Surjective.of_comp (g := fderiv ℝ (shear (-w)) (shear w p)) fun v =>
    ⟨v, congrArg (fun L : Space d × ℝ →L[ℝ] Space d × ℝ => L v) this.symm⟩

/-- The points of a sheared submanifold. -/
theorem nonempty_of_shear {w : ℝ → ℝ} {P : Space d × ℝ → Set (Space d × ℝ →L[ℝ] ℝ × ℝ)}
    {p : Space d × ℝ} (h : (pullFrames (shear w) P p).Nonempty) :
    (P ((p.1.1 - w p.2, p.1.2), p.2)).Nonempty :=
  nonempty_pullFrames (h := shear w).1 h

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- Where two families agree with two others up to a shift of heights, so do the families with the
second behind the wall of the first. -/
theorem layer_tensor_congr {P Q P' Q' : S → Space d × ℝ → Set (Space d × ℝ →L[ℝ] ℝ × ℝ)}
    {w v w' v' : S → ℝ → ℝ} {s : S} {t c : ℝ}
    (h : ∀ᶠ r in 𝓝 t, layer P w (s, r) = layer P' w' (s, r - c))
    (h' : layer Q v (s, t) = layer Q' v' (s, t - c)) :
    layer (fun s p => P s p ∪ pullFrames (shear (w s)) (Q s) p) (fun s t => w s t + v s t) (s, t) =
      layer (fun s p => P' s p ∪ pullFrames (shear (w' s)) (Q' s) p) (fun s t => w' s t + v' s t)
        (s, t - c) := by
  have hw : w s t = w' s (t - c) := congrArg Prod.snd h.self_of_nhds
  refine Prod.ext (funext fun x => congrArg₂ (· ∪ ·)
    (congrFun (congrArg Prod.fst h.self_of_nhds) x) ?_)
    (congrArg₂ (· + ·) hw (congrArg Prod.snd h'))
  have e : shear (w s) =ᶠ[𝓝 (x, t)] fun p => shear (w' s) (p - (0, c)) + (0, c) :=
    (continuous_snd.tendsto (x, t)).eventually h |>.mono fun p hp => by
      have : w s p.2 = w' s (p.2 - c) := congrArg Prod.snd hp
      simp [shear, this]
  have e' : fderiv ℝ (shear (w s)) (x, t) = fderiv ℝ (shear (w' s)) (x, t - c) := by
    rw [e.fderiv_eq, fderiv_add_const, fderiv_comp_sub]
    simp
  have := congrFun (congrArg Prod.fst h') (x.1 - w s t, x.2)
  change (· ∘SL fderiv ℝ (shear (w s)) (x, t)) '' Q s ((x.1 - w s t, x.2), t) =
    (· ∘SL fderiv ℝ (shear (w' s)) (x, t - c)) '' Q' s ((x.1 - w' s (t - c), x.2), t - c)
  rw [e', ← hw]
  exact congrArg _ this

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- Where two families are straight cylinders, so is the family with the second behind the wall of
the first. -/
theorem eventually_layer_tensor [TopologicalSpace S]
    {P Q : S → Space d × ℝ → Set (Space d × ℝ →L[ℝ] ℝ × ℝ)} {w v : S → ℝ → ℝ} {q : S × ℝ}
    (h : ∀ᶠ r in 𝓝 q, layer P w r = Y₀.layer) (h' : ∀ᶠ r in 𝓝 q, layer Q v r = Z₀.layer) :
    ∀ᶠ r in 𝓝 q, layer (fun s p => P s p ∪ pullFrames (shear (w s)) (Q s) p)
      (fun s t => w s t + v s t) r = (Y₀.tensor Z₀).layer := by
  filter_upwards [h.eventually_nhds, h'] with ⟨s, t⟩ h h'
  have ht : ∀ᶠ r in 𝓝 t, layer P w (s, r) = Y₀.layer :=
    ((continuous_const.prodMk continuous_id).tendsto t).eventually h
  refine (layer_tensor_congr (c := 0) (P' := fun _ p => Y₀.layer.1 p.1) (w' := fun _ _ => Y₀.width)
    (Q' := fun _ p => Z₀.layer.1 p.1) (v' := fun _ _ => Z₀.width) ht h').trans ?_
  refine Prod.ext (funext fun x => (congrArg (Y₀.layer.1 x ∪ ·) ?_).trans
    (image_union _ _ _).symm) rfl
  have e : shear (fun _ => Y₀.width) = fun p : Space d × ℝ => p - ((Y₀.width, 0), 0) := by
    funext p
    simp [shear, Prod.sub_def]
  rw [e, pullFrames_sub_const]
  simp [EmbeddedManifold.layer, Prod.sub_def]

/-- The cobordism `P` with `Q` behind its wall; the sum of the heights is high enough for both. -/
def tensor (P : EmbeddedBordism Y₀ Y₁ S) (Q : EmbeddedBordism Z₀ Z₁ S) :
    EmbeddedBordism (Y₀.tensor Z₀) (Y₁.tensor Z₁) S where
  frames s p := P.frames s p ∪ pullFrames (shear (P.width s)) (Q.frames s) p
  width s t := P.width s t + Q.width s t
  height s := P.height s + Q.height s
  isSmooth := by
    refine P.isSmooth.union (Q.isSmooth.pull contDiff_id (Φ := fun s => shear (P.width s)) ?_
      fun s => surjective_fderiv_shear ?_) fun s p h h' => ?_
    · have := P.contDiff_width.comp (contDiff_fst.prodMk contDiff_snd.snd :
        ContDiff ℝ ∞ fun q : S × Space d × ℝ => (q.1, q.2.2))
      exact ((contDiff_snd.fst.fst.sub this).prodMk contDiff_snd.fst.snd).prodMk contDiff_snd.snd
    · exact (P.contDiff_width.comp (contDiff_prodMk_right s)).differentiable (by simp)
    · exact (sub_pos.1 (Q.fst_mem s _ (nonempty_of_shear h')).1).not_gt (P.fst_mem s p h).2
  contDiff_width := P.contDiff_width.add Q.contDiff_width
  width_nonneg s t := add_nonneg (P.width_nonneg s t) (Q.width_nonneg s t)
  fst_mem s p h := by
    rcases union_nonempty.1 h with h | h
    · have := P.fst_mem s p h
      exact ⟨this.1, this.2.trans_le (le_add_of_nonneg_right (Q.width_nonneg _ _))⟩
    · have := Q.fst_mem s _ (nonempty_of_shear h)
      exact ⟨(P.width_nonneg _ _).trans_lt (sub_pos.1 this.1), sub_lt_iff_lt_add'.1 this.2⟩
  bounded q := by
    obtain ⟨⟨R, h⟩, R', h'⟩ := P.bounded q, Q.bounded q
    refine ⟨max R (R' + (P.width q.1 q.2 + 1)), ?_⟩
    filter_upwards [h, h', P.contDiff_width.continuous.continuousAt.eventually_lt
      continuousAt_const (lt_add_one _)] with r h h' hw x hx
    rcases union_nonempty.1 hx with hx | hx
    · exact (h x hx).trans (le_max_left _ _)
    · refine (norm_le_of_shift x (P.width_nonneg _ _) (h' _ (nonempty_of_shear hx))).trans ?_
      exact (add_le_add_right hw.le R').trans (le_max_right _ _)
  contDiff_height := P.contDiff_height.add Q.contDiff_height
  height_nonneg s := add_nonneg (P.height_nonneg s) (Q.height_nonneg s)
  lower s t h := eventually_layer_tensor (P.lower s t h) (Q.lower s t h)
  upper s t h := eventually_layer_tensor
    (P.upper s t ((le_add_of_nonneg_right (Q.height_nonneg s)).trans h))
    (Q.upper s t ((le_add_of_nonneg_left (P.height_nonneg s)).trans h))

/-- Straight cylinders side by side. -/
theorem id_tensor_id (Y Z : EmbeddedManifold d) :
    (EmbeddedBordism.id Y).tensor (EmbeddedBordism.id Z) = EmbeddedBordism.id (Y.tensor Z) :=
  ext_layer (fun s t => (eventually_layer_tensor (q := (s, t)) (Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun _ => rfl)).self_of_nhds) (funext fun _ => zero_add _)

/-- Three cobordisms side by side: their frames do not depend on the brackets. -/
theorem frames_tensor_assoc {X₀ X₁ : EmbeddedManifold d} (a : EmbeddedBordism X₀ X₁)
    (b : EmbeddedBordism Y₀ Y₁) (c : EmbeddedBordism Z₀ Z₁) :
    ((a.tensor b).tensor c).frames = (a.tensor (b.tensor c)).frames := by
  have h {Y₀ Y₁ : EmbeddedManifold d} (a : EmbeddedBordism Y₀ Y₁) (s : Unit) :
      Differentiable ℝ (shear (a.width s) (d := d)) :=
    differentiable_shear
      ((a.contDiff_width.comp (contDiff_prodMk_right s)).differentiable (by simp))
  funext s p
  refine Eq.trans ?_ (congrArg (a.frames s p ∪ ·) (pullFrames_union _ _ _ _)).symm
  rw [pullFrames_comp (h b s _) (h a s _), shear_comp_shear, ← union_assoc]
  rfl

/-- A cobordism behind the wall of nothing. -/
theorem frames_id_empty_tensor (a : EmbeddedBordism Y₀ Y₁) :
    ((EmbeddedBordism.id (.empty d)).tensor a).frames = a.frames := by
  funext s p
  have h : (EmbeddedBordism.id (.empty d)).frames s p = ∅ := image_empty _
  change _ ∪ pullFrames (shear 0) _ p = _
  rw [h, shear_zero, pullFrames_id, empty_union]

/-- A cobordism with nothing behind its wall. -/
theorem frames_tensor_id_empty (a : EmbeddedBordism Y₀ Y₁) :
    (a.tensor (EmbeddedBordism.id (.empty d))).frames = a.frames := by
  funext s p
  refine (congrArg (a.frames s p ∪ ·) ?_).trans (union_empty _)
  rw [← not_nonempty_iff_eq_empty, nonempty_pullFrames]
  exact fun h => not_nonempty_empty (image_nonempty.1 h)

/-- Two cobordisms with the same ends are isotopic if they are the members at `0` and at `1` of a
smooth family of cobordisms with these ends. -/
def Isotopic (a b : EmbeddedBordism Y₀ Y₁) : Prop :=
  ∃ P : EmbeddedBordism Y₀ Y₁ ℝ, P.member 0 = a ∧ P.member 1 = b

/-- A cobordism is isotopic to itself. -/
theorem Isotopic.refl (a : EmbeddedBordism Y₀ Y₁) : Isotopic a a :=
  ⟨a.const ℝ, a.member_const 0, a.member_const 1⟩

/-- Isotopies can be stacked. -/
theorem Isotopic.comp {a a' : EmbeddedBordism Y₀ Y₁} {b b' : EmbeddedBordism Y₁ Y₂}
    (h : Isotopic a a') (h' : Isotopic b b') : Isotopic (a.comp b) (a'.comp b') := by
  obtain ⟨⟨P, rfl, rfl⟩, Q, rfl, rfl⟩ := h, h'
  exact ⟨P.comp Q, by ext1 <;> rfl, by ext1 <;> rfl⟩

/-- Isotopies can be put side by side. -/
theorem Isotopic.tensor {a a' : EmbeddedBordism Y₀ Y₁} {b b' : EmbeddedBordism Z₀ Z₁}
    (h : Isotopic a a') (h' : Isotopic b b') : Isotopic (a.tensor b) (a'.tensor b') := by
  obtain ⟨⟨P, rfl, rfl⟩, Q, rfl, rfl⟩ := h, h'
  exact ⟨P.tensor Q, by ext1 <;> rfl, by ext1 <;> rfl⟩

/-- Neither the height of a cobordism nor its wall matters up to isotopy. -/
theorem isotopic_of_frames_eq {a b : EmbeddedBordism Y₀ Y₁} (h : a.frames = b.frames) :
    Isotopic a b := by
  let σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have h₀ (s : ℝ) : 0 ≤ σ s := Real.smoothTransition.nonneg s
  have h₁ (s : ℝ) : 0 ≤ 1 - σ s := sub_nonneg.2 (Real.smoothTransition.le_one s)
  -- first the height grows, then the wall moves, then the height shrinks
  let wall (s : ℝ) (t : ℝ) := (1 - σ (3 * s - 1)) * a.width () t + σ (3 * s - 1) * b.width () t
  let height (s : ℝ) := σ (3 - 3 * s) * a.height () + σ (3 * s) * b.height ()
  have hm (s t : ℝ) : Tendsto (fun q : ℝ × ℝ => ((), q.2)) (𝓝 (s, t)) (𝓝 ((), t)) :=
    (continuous_const.prodMk continuous_snd).tendsto _
  have hb (s t : ℝ) (Y : EmbeddedManifold d)
      (h₁ : ∀ᶠ q in 𝓝 ((), t), layer a.frames a.width q = Y.layer)
      (h₂ : ∀ᶠ q in 𝓝 ((), t), layer b.frames b.width q = Y.layer) :
      ∀ᶠ q in 𝓝 (s, t), layer (a.const ℝ).frames wall q = Y.layer := by
    filter_upwards [(hm s t).eventually h₁, (hm s t).eventually h₂] with q h₁ h₂
    refine Prod.ext (congrArg Prod.fst h₁ :) ?_
    have h₁ : a.width () q.2 = Y.width := congrArg Prod.snd h₁
    have h₂ : b.width () q.2 = Y.width := congrArg Prod.snd h₂
    change _ * a.width () q.2 + _ * b.width () q.2 = Y.width
    rw [h₁, h₂]
    ring
  have z {s : ℝ} (h : s ≤ 0) : σ s = 0 := Real.smoothTransition.zero_of_nonpos h
  have o {s : ℝ} (h : 1 ≤ s) : σ s = 1 := Real.smoothTransition.one_of_one_le h
  refine ⟨{ a.const ℝ with
    width := wall
    contDiff_width := ?_
    width_nonneg := fun s t => add_nonneg (mul_nonneg (h₁ _) (a.width_nonneg () t))
      (mul_nonneg (h₀ _) (b.width_nonneg () t))
    fst_mem := fun s p hp => ?_
    height := height
    contDiff_height := by fun_prop
    height_nonneg := fun s => add_nonneg (mul_nonneg (h₀ _) (a.height_nonneg ()))
      (mul_nonneg (h₀ _) (b.height_nonneg ()))
    lower := fun s t ht => hb s t Y₀ (a.lower () t ht) (b.lower () t ht)
    upper := fun s t ht => ?_ }, ?_, ?_⟩
  · have hw (c : EmbeddedBordism Y₀ Y₁) : ContDiff ℝ ∞ fun q : ℝ × ℝ => c.width () q.2 :=
      c.contDiff_width.comp (contDiff_const.prodMk contDiff_snd)
    have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ => σ (3 * q.1 - 1) := hσ.comp (by fun_prop)
    exact ((contDiff_const.sub hs).mul (hw a)).add (hs.mul (hw b))
  · have ha := a.fst_mem () p hp
    have hb := b.fst_mem () p (h ▸ hp)
    refine ⟨ha.1, (lt_min ha.2 hb.2).trans_le ?_⟩
    nlinarith [h₀ (3 * s - 1), h₁ (3 * s - 1), min_le_left (a.width () p.2) (b.width () p.2),
      min_le_right (a.width () p.2) (b.width () p.2)]
  · have hc (c : EmbeddedBordism Y₀ Y₁) (hc : a.frames = c.frames) (hct : c.height () ≤ t)
        (hw : ∀ᶠ r in 𝓝 s, wall r = c.width ()) :
        ∀ᶠ q in 𝓝 (s, t), layer (a.const ℝ).frames wall q = Y₁.layer := by
      filter_upwards [(hm s t).eventually (c.upper () t hct), continuousAt_fst.eventually hw]
        with q hq hw
      exact Prod.ext ((congrArg (fun P x => P () (x, q.2)) hc).trans (congrArg Prod.fst hq :))
        ((congrFun hw q.2).trans (congrArg Prod.snd hq :))
    rcases lt_or_ge s (1 / 3) with hs | hs
    · refine hc a rfl ?_ ?_
      · have := mul_nonneg (h₀ (3 * s)) (b.height_nonneg ())
        simp only [height, o (show 1 ≤ 3 - 3 * s by linarith), one_mul] at ht
        linarith
      · filter_upwards [eventually_lt_nhds hs] with r hr
        funext t
        simp only [wall, z (show 3 * r - 1 ≤ 0 by linarith)]
        ring
    rcases lt_or_ge (2 / 3) s with hs' | hs'
    · refine hc b h ?_ ?_
      · have := mul_nonneg (h₀ (3 - 3 * s)) (a.height_nonneg ())
        simp only [height, o (show 1 ≤ 3 * s by linarith), one_mul] at ht
        linarith
      · filter_upwards [eventually_gt_nhds hs'] with r hr
        funext t
        simp only [wall, o (show 1 ≤ 3 * r - 1 by linarith)]
        ring
    · simp only [height, o (show 1 ≤ 3 - 3 * s by linarith), o (show 1 ≤ 3 * s by linarith),
        one_mul] at ht
      exact hb s t Y₁ (a.upper () t (by linarith [b.height_nonneg ()]))
        (b.upper () t (by linarith [a.height_nonneg ()]))
  · ext1
    · rfl
    · funext _ t
      change (1 - σ (3 * 0 - 1)) * _ + σ (3 * 0 - 1) * _ = _
      rw [z (by norm_num)]
      ring_nf
    · funext _
      change σ (3 - 3 * 0) * _ + σ (3 * 0) * _ = _
      rw [z (s := 3 * 0) (by norm_num), o (by norm_num)]
      ring_nf
  · ext1
    · exact h
    · funext _ t
      change (1 - σ (3 * 1 - 1)) * _ + σ (3 * 1 - 1) * _ = _
      rw [o (by norm_num)]
      ring_nf
    · funext _
      change σ (3 - 3 * 1) * _ + σ (3 * 1) * _ = _
      rw [z (by norm_num), o (by norm_num)]
      ring_nf

/-- The cobordism `a` with a straight cylinder of height `c` above it. -/
def raise (a : EmbeddedBordism Y₀ Y₁) (c : ℝ) (hc : 0 ≤ c) : EmbeddedBordism Y₀ Y₁ :=
  { a with
    height := fun _ => a.height () + c
    contDiff_height := contDiff_const
    height_nonneg := fun _ => add_nonneg (a.height_nonneg ()) hc
    upper := fun s t h => a.upper s t ((le_add_of_nonneg_right hc).trans h) }

/-- Two stacks side by side are isotopic to two rows on top of each other, once the lower parts of
the stacks have equal heights. -/
theorem isotopic_exchange (a : EmbeddedBordism Y₀ Y₁) (b : EmbeddedBordism Y₁ Y₂)
    (a' : EmbeddedBordism Z₀ Z₁) (b' : EmbeddedBordism Z₁ Z₂) :
    Isotopic (((a.raise _ (a'.height_nonneg ())).comp b).tensor
      ((a'.raise _ (a.height_nonneg ())).comp b')) ((a.tensor a').comp (b.tensor b')) := by
  set A := a.raise _ (a'.height_nonneg ())
  set A' := a'.raise _ (a.height_nonneg ())
  have hA' : A'.height () = (a.tensor a').height () := add_comm _ _
  have h (s : Unit) (t : ℝ) : layer ((A.comp b).tensor (A'.comp b')).frames
      ((A.comp b).tensor (A'.comp b')).width (s, t) =
      layer ((a.tensor a').comp (b.tensor b')).frames
        ((a.tensor a').comp (b.tensor b')).width (s, t) := by
    have ht : Tendsto (fun r : ℝ => (s, r)) (𝓝 t) (𝓝 (s, t)) :=
      (continuous_const.prodMk continuous_id).tendsto t
    rw [EmbeddedBordism.layer_comp]
    split_ifs with h
    · have e : ∀ᶠ r in 𝓝 t, layer (A.comp b).frames (A.comp b).width (s, r) =
          layer A.frames A.width (s, r - 0) := by
        simp only [sub_zero]
        exact ht.eventually ((A.eventually_stack b (s, t)).1 h)
      have := EmbeddedBordism.layer_tensor_congr (Q := (A'.comp b').frames)
        (v := (A'.comp b').width) (Q' := A'.frames) (v' := A'.width) e
        (by rw [EmbeddedBordism.layer_comp, sub_zero, if_pos (h.trans_eq hA'.symm)])
      rwa [sub_zero] at this
    · have e : ∀ᶠ r in 𝓝 t, layer (A.comp b).frames (A.comp b).width (s, r) =
          layer b.frames b.width (s, r - A.height s) :=
        ht.eventually ((A.eventually_stack b (s, t)).2 (le_of_not_ge h))
      refine EmbeddedBordism.layer_tensor_congr e ?_
      rw [EmbeddedBordism.layer_comp, if_neg (hA' ▸ h : ¬t ≤ A'.height ())]
      exact congrArg (fun c => layer b'.frames b'.width (s, t - c)) hA'
  exact isotopic_of_frames_eq (funext fun s => funext fun p => frames_eq_of_layer_eq (h s p.2) p.1)

end EmbeddedBordism

open EmbeddedBordism

/-- The category of cobordisms in `ℝ^(d + 2)` without its tensor product: the morphisms are the
isotopy classes of cobordisms, composed by stacking. -/
instance : Category (EmbeddedManifold d) where
  Hom Y₀ Y₁ := Quot (Isotopic (Y₀ := Y₀) (Y₁ := Y₁))
  id Y := Quot.mk _ (EmbeddedBordism.id Y)
  comp := Quot.map₂ EmbeddedBordism.comp (fun a _ _ h => (Isotopic.refl a).comp h)
    fun _ _ b h => h.comp (Isotopic.refl b)
  id_comp := by
    rintro _ _ ⟨a⟩
    exact congrArg (Quot.mk _) a.id_comp
  comp_id := by
    rintro _ _ ⟨a⟩
    exact congrArg (Quot.mk _) a.comp_id
  assoc := by
    rintro _ _ _ _ ⟨a⟩ ⟨b⟩ ⟨c⟩
    exact congrArg (Quot.mk _) (a.comp_assoc b c)

/-- The morphism given by a cobordism: its isotopy class. -/
def EmbeddedBordism.toHom {Y₀ Y₁ : EmbeddedManifold d} (a : EmbeddedBordism Y₀ Y₁) : Y₀ ⟶ Y₁ :=
  Quot.mk _ a

/-- The tensor product puts the second manifold or cobordism behind the wall of the first; the
empty manifold is its unit. -/
instance : MonoidalCategoryStruct (EmbeddedManifold d) where
  tensorObj := EmbeddedManifold.tensor
  tensorHom := Quot.map₂ EmbeddedBordism.tensor (fun a _ _ h => (Isotopic.refl a).tensor h)
    fun _ _ b h => h.tensor (Isotopic.refl b)
  whiskerLeft X _ _ := Quot.map (EmbeddedBordism.id X).tensor fun _ _ => (Isotopic.refl _).tensor
  whiskerRight f Z := Quot.map (fun a => a.tensor (EmbeddedBordism.id Z))
    (fun _ _ h => h.tensor (Isotopic.refl _)) f
  tensorUnit := .empty d
  associator X Y Z := eqToIso (X.tensor_assoc Y Z)
  leftUnitor X := eqToIso X.empty_tensor
  rightUnitor X := eqToIso X.tensor_empty

/-- Cobordisms with the same frames between equal ends give the same morphism. -/
theorem toHom_comp_eqToHom {Y₀ Y₁ Z₀ Z₁ : EmbeddedManifold d} (h₀ : Y₀ = Z₀) (h₁ : Y₁ = Z₁)
    {a : EmbeddedBordism Y₀ Y₁} {b : EmbeddedBordism Z₀ Z₁} (h : a.frames = b.frames) :
    a.toHom ≫ eqToHom h₁ = eqToHom h₀ ≫ b.toHom := by
  subst h₀ h₁
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact Quot.sound (isotopic_of_frames_eq h)

/-- Equalities of ends side by side. -/
theorem eqToHom_tensorHom_eqToHom {Y Y' Z Z' : EmbeddedManifold d} (h : Y = Y') (h' : Z = Z') :
    eqToHom h ⊗ₘ eqToHom h' = eqToHom (congrArg₂ EmbeddedManifold.tensor h h') := by
  subst h h'
  exact congrArg (Quot.mk _) (EmbeddedBordism.id_tensor_id Y Z)

/-- The **category of oriented `d`-dimensional cobordisms in `ℝ^(d + 2)`**, with its tensor product;
for `d = 1`, the category of tangles.

See more: khovanov-functor-valued-tangles p.52
Convention: the source's `n` is `d + 2`; cobordisms are taken up to isotopy that keeps their ends. -/
instance TangleCategory (d : ℕ) : MonoidalCategory (EmbeddedManifold d) := .ofTensorHom
  (id_tensorHom_id := fun Y Z => congrArg (Quot.mk _) (EmbeddedBordism.id_tensor_id Y Z))
  (id_tensorHom := by
    rintro _ _ _ ⟨a⟩
    rfl)
  (tensorHom_id := by
    rintro _ _ ⟨a⟩ _
    rfl)
  (tensorHom_comp_tensorHom := by
    rintro X Y Z X' Y' Z' ⟨a : EmbeddedBordism X Y⟩ ⟨a' : EmbeddedBordism X' Y'⟩
      ⟨b : EmbeddedBordism Y Z⟩ ⟨b' : EmbeddedBordism Y' Z'⟩
    have h {Y₀ Y₁ : EmbeddedManifold d} (c : EmbeddedBordism Y₀ Y₁) (e : ℝ) (he : 0 ≤ e) :
        (c.raise e he).toHom = c.toHom :=
      Quot.sound (isotopic_of_frames_eq rfl)
    refine (Quot.sound (isotopic_exchange a b a' b')).symm.trans ?_
    exact congrArg₂ (fun (f : X ⟶ Y) (f' : X' ⟶ Y') => (f ≫ b.toHom) ⊗ₘ (f' ≫ b'.toHom))
      (h a _ _) (h a' _ _))
  (associator_naturality := by
    rintro _ _ _ _ _ _ ⟨a⟩ ⟨b⟩ ⟨c⟩
    exact toHom_comp_eqToHom (EmbeddedManifold.tensor_assoc _ _ _)
      (EmbeddedManifold.tensor_assoc _ _ _) (a.frames_tensor_assoc b c))
  (leftUnitor_naturality := by
    rintro _ _ ⟨a⟩
    exact toHom_comp_eqToHom (EmbeddedManifold.empty_tensor _) (EmbeddedManifold.empty_tensor _)
      a.frames_id_empty_tensor)
  (rightUnitor_naturality := by
    rintro _ _ ⟨a⟩
    exact toHom_comp_eqToHom (EmbeddedManifold.tensor_empty _) (EmbeddedManifold.tensor_empty _)
      a.frames_tensor_id_empty)
  (pentagon := fun W X Y Z => by
    have h (Y : EmbeddedManifold d) : 𝟙 Y = eqToHom rfl := rfl
    have h' (X Y Z : EmbeddedManifold d) : (α_ X Y Z).hom = eqToHom (X.tensor_assoc Y Z) := rfl
    simp only [h, h', eqToHom_tensorHom_eqToHom, eqToHom_trans])
  (triangle := fun X Y => by
    have h (Y : EmbeddedManifold d) : 𝟙 Y = eqToHom rfl := rfl
    have h' (X Y Z : EmbeddedManifold d) : (α_ X Y Z).hom = eqToHom (X.tensor_assoc Y Z) := rfl
    have hl (X : EmbeddedManifold d) : (λ_ X).hom = eqToHom X.empty_tensor := rfl
    have hr (X : EmbeddedManifold d) : (ρ_ X).hom = eqToHom X.tensor_empty := rfl
    simp only [h, h', hl, hr, eqToHom_tensorHom_eqToHom, eqToHom_trans])

/-- A **genus zero topological quantum field theory**, that is, a tensor functor defined on the
category of oriented cobordisms in `ℝ^(d + 2)` and taking values in an additive tensor category.

See more: khovanov-functor-valued-tangles p.52
Convention: a tensor functor is a strong monoidal functor; the dimension of the source is `n = d + 2`. -/
structure GenusZeroTQFT (d : ℕ) (𝓐 : Type u) [Category.{v} 𝓐] [Preadditive 𝓐]
    [HasFiniteBiproducts 𝓐] [MonoidalCategory 𝓐] [MonoidalPreadditive 𝓐] where
  /-- The functor underlying the theory. -/
  toFunctor : EmbeddedManifold d ⥤ 𝓐
  /-- Its strong monoidal structure. -/
  [monoidal : toFunctor.Monoidal]

end Tangle
