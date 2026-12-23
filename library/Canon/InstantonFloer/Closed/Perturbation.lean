/-
Holonomy perturbations of the Chern-Simons functional of a closed oriented 3-manifold.
-/
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Canon.InstantonFloer.Closed.Connection
import Canon.Manifold.FrameVolume
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Holonomy perturbations

A cylinder function is the mean, over a disc of parallel closed curves, of a conjugation invariant
function of the holonomies around finitely many such curves.  A Banach space of perturbations is
given by a sequence of cylinder functions `F i`, dense among all cylinder data, and positive
weights `C i` which dominate the derivatives of `F i` and of its gradient; its elements are the
sequences `π` with `∑ C i |π i|` finite, and `π` stands for the function `∑ π i F i`.

## Main definitions

* `InstantonFloer.Closed.CylinderData M`: the data `(l, q, h, μ)` of a cylinder function.
* `InstantonFloer.Closed.IsGradient e f A ν`: `ν` is the `L²` gradient of `f` at `A`.
* `InstantonFloer.Closed.PerturbationSpace e`: a Banach space of holonomy perturbations, with
  `PerturbationFamily.norm`, the gradient `PerturbationFamily.gradient` and its derivative
  `PerturbationFamily.gradientDeriv`.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set MeasureTheory

noncomputable section

namespace InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

variable (M) in
/-- The data of a cylinder function on the connections of `M`: a number `l` of maps
`q j : S¹ × D² → M`, given as `2π`-periodic smooth immersions of `ℝ × D²` which agree on
`[-η, η] × D²` for some `η > 0`, a smooth function `h` of `l` quaternions that is invariant under simultaneous
conjugation by unit quaternions, and a smooth non-negative density `μ` on the plane with support
inside the open unit disc and integral `1`.

See more: kronheimer-mrowka-dehn-surgery-fundamental p.3 ; standard
Convention: Floer's form on the trivial `SU(2)` bundle, in quaternions; loops of period `2π`, any natural number, and an invariant function; they share base points disc by disc and coincide near the base disc (Kronheimer–Mrowka, Knot homology groups from instantons §3.2), else the gradient is discontinuous. -/
structure CylinderData where
  /-- The number of solid tori. -/
  l : ℕ
  /-- The solid tori, a loop for each point of the disc. -/
  q : Fin l → ℝ → EuclideanSpace ℝ (Fin 2) → M
  /-- The invariant function of the holonomies. -/
  h : (Fin l → ℍ[ℝ]) → ℝ
  /-- The density on the disc. -/
  μ : EuclideanSpace ℝ (Fin 2) → ℝ
  /-- The solid tori are smooth. -/
  contMDiff_q : ∀ j, ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞
    fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q j p.1 p.2
  /-- The loops are closed. -/
  periodic_q : ∀ j y, Function.Periodic (fun τ => q j τ y) (2 * Real.pi)
  /-- The solid tori are immersed. -/
  immersion_q : ∀ j τ y, ‖y‖ ≤ 1 → Function.Injective
    (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3)
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q j p.1 p.2) (τ, y))
  /-- The loops through one point of the disc coincide near their common base point. -/
  base_q : ∃ η > 0, ∀ j j' τ y, |τ| ≤ η → ‖y‖ ≤ 1 → q j τ y = q j' τ y
  /-- The function of the holonomies is smooth. -/
  contDiff_h : ContDiff ℝ ∞ h
  /-- It is invariant under conjugation. -/
  invariant_h : ∀ (g : ℍ[ℝ]) (w : Fin l → ℍ[ℝ]), ‖g‖ = 1 → h (fun j => g * w j * star g) = h w
  /-- The density is smooth. -/
  contDiff_μ : ContDiff ℝ ∞ μ
  /-- The density is non-negative. -/
  nonneg_μ : ∀ y, 0 ≤ μ y
  /-- The density is supported inside the disc. -/
  support_μ : ∃ r < 1, ∀ y, r ≤ ‖y‖ → μ y = 0
  /-- The density has integral one. -/
  integral_μ : ∫ y, μ y = 1

/-- The cylinder function of the data: the integral against `μ` of `h` of the holonomies around
the loops through the points of the disc. -/
def CylinderData.eval (D : CylinderData M) (A : Form M) : ℝ :=
  ∫ y, D.h (fun j => holonomy e A fun τ => D.q j τ y) * D.μ y

/-- The value `⟨ν, b⟩` of the `L²` inner product of two 1-forms for the metric of the frame, the
inner product of `su(2)` being that of the quaternions. -/
def l2Inner [MeasurableSpace M] [BorelSpace M] (ν b : Form M) : ℝ :=
  ∫ x, ∑ a, ⟪ν a x, b a x⟫ ∂Manifold.frameVolume e.toFun

/-- The smooth imaginary 1-form `ν` is the `L²` gradient at the connection `A` of the function `f`
of connections, for the metric of the frame: the derivative of `f` at `A` in the direction of
every smooth imaginary 1-form `b` of compact support is `⟨ν, b⟩`.  On a compact manifold these
are all smooth imaginary 1-forms.  There is one gradient at most.

See more: standard textbooks
Convention: the Lie algebra has the inner product of the imaginary quaternions, half of `-tr (XY)`; `M` is meant closed (compact); on any other the directions have compact support, so that the integral exists. -/
def IsGradient [MeasurableSpace M] [BorelSpace M] (f : Form M → ℝ) (A ν : Form M) : Prop :=
  IsConnection ν ∧ ∀ b : Form M, IsConnection b → (∀ a, HasCompactSupport (b a)) →
    HasDerivAt (fun s : ℝ => f (A + s • b)) (l2Inner e ν b) 0

/-- The iterated derivative of a function along a word of fields of the frame. -/
def OrientedFrame.iteratedDeriv (w : List (Fin 3)) (f : M → ℍ[ℝ]) : M → ℍ[ℝ] :=
  w.foldr e.deriv f

/-- The `C^m` size of the 1-form `b` is at most `R`: all derivatives of order at most `m` along
the frame of its components have norm at most `R`. -/
def HasCBound (m : ℕ) (R : ℝ) (b : Form M) : Prop :=
  ∀ w : List (Fin 3), w.length ≤ m → ∀ a x, ‖e.iteratedDeriv w (b a) x‖ ≤ R

/-- The `L^p_m` norm of the 1-form `b` for the metric of the frame: the `p`-th root of the integral
of the `p`-th powers of the derivatives of order at most `m` along the frame of its components. -/
def sobolevNorm [MeasurableSpace M] [BorelSpace M] (m : ℕ) (p : ℝ) (b : Form M) : ℝ :=
  (∫ x, ∑ j ∈ Finset.range (m + 1), ∑ w : Fin j → Fin 3, ∑ a,
    ‖e.iteratedDeriv (List.ofFn w) (b a) x‖ ^ p ∂Manifold.frameVolume e.toFun) ^ (1 / p)

/-- The `j`-th derivative at `A` of a map `V` from connections to 1-forms along the line in the
direction `b`, point by point. -/
def derivAlong (V : Form M → Form M) (j : ℕ) (A b : Form M) : Form M :=
  fun a x => _root_.iteratedDeriv j (fun s : ℝ => V (A + s • b) a x) 0

/-- The cylinder data `D'` are `k`-near to the data `D`: they have as many solid tori, and the
functions `φ ∘ q` for every `φ` in the finite family `Φ` of smooth functions on `M`, the functions
`h` on the closed ball of radius `2` and the densities differ by less than `1 / (k + 1)` with all
derivatives of order at most `k`. -/
def CylinderData.IsNear (D D' : CylinderData M) {N : ℕ} (Φ : Fin N → M → ℝ) (k : ℕ) : Prop :=
  let ε : ℝ := 1 / (k + 1)
  ∃ hl : D'.l = D.l, ∀ i ≤ k,
    (∀ j n τ y, ‖y‖ ≤ 1 →
      ‖iteratedFDeriv ℝ i (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => Φ n (D.q j p.1 p.2)) (τ, y) -
        iteratedFDeriv ℝ i
          (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => Φ n (D'.q (Fin.cast hl.symm j) p.1 p.2))
          (τ, y)‖ < ε) ∧
    (∀ w : Fin D.l → ℍ[ℝ], ‖w‖ ≤ 2 →
      ‖iteratedFDeriv ℝ i D.h w -
        iteratedFDeriv ℝ i (fun v : Fin D.l → ℍ[ℝ] => D'.h fun j => v (Fin.cast hl j)) w‖ < ε) ∧
    ∀ y, ‖iteratedFDeriv ℝ i D.μ y - iteratedFDeriv ℝ i D'.μ y‖ < ε

/-- A sequence of cylinder data on the closed manifold `M`, the gradient `grad i A` of the `i`-th
cylinder function at each connection `A`, and positive weights `C i` which dominate, with
constants that do not depend on `i`:
* all derivatives of the cylinder functions;
* all derivatives of the gradients in every `C^m` norm, with growth of degree `m` in the `C^m`
  norm of the connection, so that the gradients themselves are uniformly bounded;
* all derivatives of the gradients in the `L^p_m` norms with `m p > 2`, `p ≥ 2`, with growth of
  degree `m` in the `L^p_m` norm of the connection;
* the Lipschitz constants of the gradients in every `L^p` norm, `p ≥ 1`.
Cylinder functions and gradients are smooth on every finite-dimensional affine family of
connections.  For a sequence `π` with `∑ C i |π i|` finite the series `∑ π i F i` then converges to
a bounded function whose gradient is `∑ π i grad i`, with the same estimates.

See more: kronheimer-mrowka-dehn-surgery-fundamental p.3 ; kronheimer-mrowka-unknot-detector p.30 ; standard
Convention: closed `M`, trivial `SU(2)` bundle: no link, no determinant line; the data from which the Banach space of the `π` with `∑ C i |π i|` finite and `f_π = ∑ π i f i` are formed; smooth connections with `C^m` and `L^p_m` bounds stand for Sobolev completions; `grad i` counts only at connections. -/
structure PerturbationFamily [MeasurableSpace M] [BorelSpace M] where
  /-- The cylinder data of the sequence. -/
  data : ℕ → CylinderData M
  /-- The weights. -/
  weight : ℕ → ℝ
  /-- The gradients of the cylinder functions. -/
  grad : ℕ → Form M → Form M
  /-- The manifold is closed. -/
  compactSpace : CompactSpace M
  /-- The weights are positive. -/
  weight_pos : ∀ i, 0 < weight i
  /-- The gradients are the gradients of the cylinder functions. -/
  isGradient : ∀ i A, IsConnection A → IsGradient e ((data i).eval e) A (grad i A)
  /-- Cylinder functions and gradients are smooth on finite-dimensional families of connections. -/
  smooth : ∀ (i n : ℕ) (A : Form M) (b : Fin n → Form M), IsConnection A →
    (∀ k, IsConnection (b k)) →
      ContDiff ℝ ∞ (fun s : Fin n → ℝ => (data i).eval e (A + ∑ k, s k • b k)) ∧
        ∀ a, ContMDiff (𝓘(ℝ, Fin n → ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
          fun p : (Fin n → ℝ) × M => grad i (A + ∑ k, p.1 k • b k) a p.2
  /-- The weights dominate the derivatives of the functions. -/
  bound_eval : ∀ j, ∃ K, ∀ i A b, IsConnection A → IsConnection b → HasCBound e 0 1 b →
    |_root_.iteratedDeriv j (fun s : ℝ => (data i).eval e (A + s • b)) 0| ≤ K * weight i
  /-- The weights dominate the derivatives of the gradients in all smooth norms. -/
  bound_grad_smooth : ∀ j m, ∃ K, ∀ i A b R, IsConnection A → IsConnection b → 0 ≤ R →
    HasCBound e m R A → HasCBound e m 1 b →
      HasCBound e m (K * weight i * (1 + R) ^ m) (derivAlong (grad i) j A b)
  /-- The weights dominate the derivatives of the gradients in the Sobolev norms. -/
  bound_grad_sobolev : ∀ j m p : ℕ, 2 ≤ p → 2 < m * p → ∃ K, ∀ i A b,
    IsConnection A → IsConnection b → sobolevNorm e m p b ≤ 1 →
      sobolevNorm e m p (derivAlong (grad i) j A b) ≤
        K * weight i * (1 + sobolevNorm e m p A) ^ m
  /-- The weights dominate the Lipschitz constants of the gradients in the `L^p` norms. -/
  lipschitz_grad : ∃ K, ∀ (i : ℕ) (p : ℝ) (A A' : Form M), 1 ≤ p →
    IsConnection A → IsConnection A' →
      sobolevNorm e 0 p (grad i A - grad i A') ≤ K * weight i * sobolevNorm e 0 p (A - A')

/-- A Banach space of holonomy perturbations for the metric of the frame `e`: a sequence of
cylinder data with gradients and dominating weights, as in
`InstantonFloer.Closed.PerturbationFamily`, which is dense among all cylinder data in the smooth
topology.  The elements of the space are the sequences `π` with `∑ C i |π i|` finite, a separable
Banach space with that norm.

See more: kronheimer-mrowka-dehn-surgery-fundamental p.3 ; kronheimer-mrowka-tait-colorings-instanton p.17 ; standard
Convention: closed `M` and the trivial `SU(2)` bundle; smooth connections with `C^m` and `L^p_m` bounds stand for Sobolev completions; the space is any one built from a sequence of cylinder data `(l, q, h, μ)`, jointly dense, with dominating weights. -/
structure PerturbationSpace [MeasurableSpace M] [BorelSpace M] extends PerturbationFamily e where
  /-- The sequence is dense among all cylinder data. -/
  dense : ∀ (D : CylinderData M) (N : ℕ) (Φ : Fin N → M → ℝ),
    (∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (Φ n)) →
      ∀ k : ℕ, ∃ i, D.IsNear (data i) Φ k

namespace PerturbationFamily

variable {e} [MeasurableSpace M] [BorelSpace M] (P : PerturbationFamily e)

/-- The sequences `π` with `∑ C i |π i|` finite form a linear subspace. -/
def sequences : Submodule ℝ (ℕ → ℝ) where
  carrier := {π | Summable fun i => P.weight i * |π i|}
  zero_mem' := summable_zero.congr fun _ => by simp
  add_mem' {π π'} hπ hπ' := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _))
    (fun i => (mul_le_mul_of_nonneg_left (abs_add_le _ _) (P.weight_pos i).le).trans_eq
      (mul_add _ _ _)) (hπ.add hπ')
  smul_mem' c π hπ := (hπ.mul_left |c|).congr fun i => by
    simp [abs_mul, mul_left_comm]

/-- The elements of the space: the sequences of finite norm.  Sums and multiples are taken term by
term, and `PerturbationFamily.norm` makes it a normed space.

See more: standard textbooks
Convention: the underlying set of the space of the `π` with `∑ C i |π i|` finite; its linear structure, term by term, and its norm `PerturbationFamily.norm` are carried by instances, for which it is a separable Banach space. -/
def Element : Type := P.sequences

instance : AddCommGroup P.Element := inferInstanceAs (AddCommGroup P.sequences)

instance : Module ℝ P.Element := inferInstanceAs (Module ℝ P.sequences)

/-- The weighted absolute values of an element are summable. -/
theorem Element.summable (π : P.Element) : Summable fun i => P.weight i * |π.1 i| :=
  π.2

/-- The zero perturbation.

See more: standard textbooks -/
def zero : P.Element :=
  ⟨0, P.sequences.zero_mem⟩

/-- The norm `∑ C i |π i|` of an element.

See more: standard textbooks -/
def norm (π : P.Element) : ℝ :=
  ∑' i, P.weight i * |π.1 i|

/-- The weighted sum of absolute values vanishes at zero. -/
theorem tsum_weight_zero : ∑' i, P.weight i * |(0 : P.Element).1 i| = 0 :=
  (tsum_congr fun _ => mul_eq_zero_of_right _ (abs_eq_zero.2 rfl)).trans tsum_zero

/-- The weighted sum of absolute values is subadditive. -/
theorem tsum_weight_add_le (π π' : P.Element) : ∑' i, P.weight i * |(π + π').1 i| ≤
    (∑' i, P.weight i * |π.1 i|) + ∑' i, P.weight i * |π'.1 i| :=
  (Element.summable P (π + π')).tsum_le_tsum
    (fun i => (mul_le_mul_of_nonneg_left (abs_add_le _ _) (P.weight_pos i).le).trans_eq
      (mul_add _ _ _)) ((Element.summable P π).add (Element.summable P π'))
    |>.trans_eq ((Element.summable P π).tsum_add (Element.summable P π'))

/-- The weighted sum of absolute values is even. -/
theorem tsum_weight_neg (π : P.Element) :
    ∑' i, P.weight i * |(-π).1 i| = ∑' i, P.weight i * |π.1 i| :=
  tsum_congr fun i => congrArg (P.weight i * ·) (abs_neg (π.1 i))

/-- The weighted sum of absolute values vanishes only at zero. -/
theorem eq_zero_of_tsum_weight (π : P.Element) (h : ∑' i, P.weight i * |π.1 i| = 0) : π = 0 :=
  Subtype.ext (funext fun i => by
    have hs : HasSum (fun j => P.weight j * |π.1 j|) 0 := h ▸ (Element.summable P π).hasSum
    have h' := congrFun ((hasSum_zero_iff_of_nonneg fun j =>
      mul_nonneg (P.weight_pos j).le (abs_nonneg (π.1 j))).1 hs) i
    exact abs_eq_zero.1 ((mul_eq_zero.1 h').resolve_left (P.weight_pos i).ne'))

/-- The elements form a normed group with the norm `∑ C i |π i|`. -/
instance : NormedAddCommGroup P.Element :=
  AddGroupNorm.toNormedAddCommGroup
    ⟨⟨fun π => ∑' i, P.weight i * |π.1 i|, P.tsum_weight_zero, P.tsum_weight_add_le,
      P.tsum_weight_neg⟩, P.eq_zero_of_tsum_weight⟩

/-- The norm is absolutely homogeneous. -/
instance : NormedSpace ℝ P.Element where
  norm_smul_le c π := le_of_eq <| by
    change (∑' i, P.weight i * |c * π.1 i|) = |c| * ∑' i, P.weight i * |π.1 i|
    rw [← tsum_mul_left]
    exact tsum_congr fun i => by rw [abs_mul, mul_left_comm]

/-- The perturbation `f_π = ∑ π i F i` of the Chern-Simons functional. -/
def eval (π : P.Element) (A : Form M) : ℝ :=
  ∑' i, π.1 i * (P.data i).eval e A

/-- The gradient `∑ π i grad i` of the perturbation `π`.

See more: standard textbooks
Convention: at a connection the series converges absolutely, as the weights dominate the gradients; elsewhere it is not meant, and its value is `0` where it diverges. -/
def gradient (π : P.Element) (A : Form M) : Form M :=
  fun a x => ∑' i, π.1 i • P.grad i A a x

/-- The derivative at the connection `A` of the gradient of the perturbation `π`, applied to the
1-form `b`. -/
def gradientDeriv (π : P.Element) (A b : Form M) : Form M :=
  fun a x => _root_.deriv (fun s : ℝ => P.gradient π (A + s • b) a x) 0

end PerturbationFamily

end InstantonFloer.Closed
