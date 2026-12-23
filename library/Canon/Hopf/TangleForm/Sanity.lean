/-
Tests for Lyubashenko's value of a diagram of a framed link in a 3-modular Hopf algebra.
-/
import Canon.Diagram.BottomClosure.Sanity
import Canon.Hopf.QuantumTrace
import Canon.Hopf.TangleForm
import Canon.Hopf.ThreeModular.Sanity
import Canon.Lemmas.Diagram.BottomTangleScan
import Canon.Lemmas.Diagram.SlicedChainScan
import Canon.Lemmas.Hopf.CyclicThree
import Canon.Lemmas.Hopf.DualCoeff
import Canon.Lemmas.Hopf.Integral
import Canon.Lemmas.Hopf.LarsonSweedler
import Canon.Lemmas.Hopf.NicholsTwo
import Canon.Lemmas.Hopf.RMatrixExamples
import Canon.Lemmas.Hopf.ScanSumWord
import Canon.Lemmas.Hopf.TangleFormBraid
import Canon.Lemmas.Hopf.TangleFormValues
import Canon.Lemmas.Hopf.TwistElement
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for Lyubashenko's value

* Every diagram of a bottom tangle has exactly one value; it is `Ψ (α, …, α)` for any multilinear
  form `Ψ` through which the forms of the coloured diagram factor, and it depends on the diagram
  only through these forms.
* Values for every 3-modular Hopf algebra `(A, R, κ)` and invariant form `α` that the antipode of
  the coend fixes: the empty diagram
  has the value `1`, the cap `α 1`, two caps `α 1 * α 1`, two caps that clasp, the Hopf link,
  `∑ α (S M') α (M'')` for the monodromy `R₂₁ R = ∑ M' ⊗ M''`, and the arc with a kink `α ν` for
  the twist element `ν = ∑ R'' κ R'`; the value at a matrix coefficient is the form of the diagram
  on the module.
* Invariance: the first Reidemeister move of framed links (the two kinks), the second
  Reidemeister move and the two zig-zag moves below a cap, and the third Reidemeister move below
  two nested caps, do not change the values.
* Framed links in the 3-sphere: the trivial knot with the framing `0` or `1` and a Hopf link are the
  closures of tangles with the values `α 1`, `α ν` and `∑ α (S M') α (M'')`.
* No value: for a diagram that is not a bottom tangle with `m` components (the circle, a cap
  taken for two components, a vertical strand, two nested caps), and for the two-tensor `0`,
  which is not a universal R-matrix.
* Super vector spaces: the group algebra of the group with two elements with its universal
  R-matrix `(1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g) / 2`.  With `κ = g` it is 3-modular, the cap and
  the arc with a kink have the value `α 1`, and two caps that clasp have the value `α 1 * α 1` of
  two caps side by side; with `κ = 1` it is a ribbon Hopf algebra that is not 3-modular, and
  there is no value.  The odd line has the braiding `-1`, the twist `-1` for
  `κ = 1` and `1` for `κ = g`, and the circle has the form `-2` for `κ = g`.
* No value at an invariant form that the antipode of the coend does not fix: the coordinate along
  the generator, for the group of order three.
* The group of order three: the group algebra with the universal R-matrix
  `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` of a primitive cube root of unity `ζ` and `κ = 1`; at the left
  integral, the coefficient of the unit, the arc with a kink has the Gauss sum `(1 + 2 ζ) / 3`
  as its value, and two caps that clasp have the value `⅓`, two caps side by side the value `1`.
* Nichols' eight-dimensional Hopf algebra `E(2)` with the R-matrix `R_s`, `s ≠ 0`, and `κ = c`,
  which is 3-modular: at the left integral, the coordinate along `x y`, the cap has the value `0`
  and the arc with a kink, turning either way, has the value `s`; the coordinate along `x` is not
  an invariant form, and no diagram has a value at it.
* The form of a diagram on a module on which the antipode and the transpose can be told apart:
  the plane, with the generator of the infinite cyclic group acting by a triangular matrix.
* The form is zero on lists of states of the wrong length, and for a diagram with upper ends.
-/

namespace Hopf.TangleFormSanity

open TensorProduct Diagram HopfAlgebra

section General

variable {k : Type*} {A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A]

/-! ### The value and the forms of the diagram -/

/-- A diagram has at most one value: the antipode is bijective and the matrix coefficients span
the dual space, so that only one multilinear form factors the forms of the diagram. -/
theorem isLyubashenkoValue_unique (R : A ⊗[k] A) (κ : A) (α : A →ₗ[k] k)
    (T : List (List Elementary)) (m : ℕ) (z z' : k)
    (h : IsLyubashenkoValue k R κ α T m z) (h' : IsLyubashenkoValue k R κ α T m z') : z = z' := by
  obtain ⟨-, -, -, -, Ψ, hΨ, rfl⟩ := h
  obtain ⟨-, -, -, -, Ψ', hΨ', rfl⟩ := h'
  rw [multilinearMap_ext_dualCoeff (antipode_bijective k A) Ψ Ψ' fun n ρ a b =>
    (hΨ n ρ a b).symm.trans (hΨ' n ρ a b)]

/-- For a 3-modular Hopf algebra and an invariant form `α` with `α ∘ γ = α`, a diagram `T` of a
bottom tangle with `m` components has the value `Ψ (α, …, α)`, and no other, for any multilinear
form `Ψ` on the dual space whose values at matrix coefficients are the values of the form of
`T`. -/
theorem isLyubashenkoValue_iff_of_forall {R : A ⊗[k] A} {κ : A} (H : IsThreeModular k R κ)
    {α : A →ₗ[k] k} (hα : ∀ x y : A, α (x * y) = α (y * antipode k (antipode k x)))
    (hγ : α ∘ₗ dualBraidedAntipode R = α)
    {T : List (List Elementary)} {m : ℕ} (hT : Sliced.IsBottomTangle T m)
    (Ψ : MultilinearMap k (fun _ : Fin m => Module.Dual k A) k)
    (hΨ : ∀ (n : ℕ) (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (a b : Fin m → Fin n),
      tangleForm ρ R κ T ((List.finRange m).flatMap fun j => [(false, a j), (true, b j)]) =
        Ψ fun j => dualCoeff ρ (a j) (b j)) (z : k) :
    IsLyubashenkoValue k R κ α T m z ↔ z = Ψ fun _ => α :=
  ⟨fun h => isLyubashenkoValue_unique R κ α T m z _ h ⟨H, hα, hγ, hT, Ψ, hΨ, rfl⟩,
    fun h => ⟨H, hα, hγ, hT, Ψ, hΨ, h⟩⟩

/-- The values depend on the diagram only through its forms: two diagrams of bottom tangles with
`m` components whose forms agree on every module have the same values. -/
theorem isLyubashenkoValue_congr {R : A ⊗[k] A} {κ : A} {α : A →ₗ[k] k}
    {T T' : List (List Elementary)} {m : ℕ} (hT : Sliced.IsBottomTangle T m)
    (hT' : Sliced.IsBottomTangle T' m)
    (h : ∀ (n : ℕ) (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (a b : Fin m → Fin n),
      tangleForm ρ R κ T ((List.finRange m).flatMap fun j => [(false, a j), (true, b j)]) =
        tangleForm ρ R κ T' ((List.finRange m).flatMap fun j => [(false, a j), (true, b j)]))
    (z : k) : IsLyubashenkoValue k R κ α T m z ↔ IsLyubashenkoValue k R κ α T' m z := by
  constructor
  · rintro ⟨H, hα, hγ, -, Ψ, hΨ, rfl⟩
    exact ⟨H, hα, hγ, hT', Ψ, fun n ρ a b => (h n ρ a b).symm.trans (hΨ n ρ a b), rfl⟩
  · rintro ⟨H, hα, hγ, -, Ψ, hΨ, rfl⟩
    exact ⟨H, hα, hγ, hT, Ψ, fun n ρ a b => (h n ρ a b).trans (hΨ n ρ a b), rfl⟩

/-- The value at a matrix coefficient is forced: if `α` is the matrix coefficient of the dual of
the module of `ρ` at the indices `a`, `b`, the only possible value of a diagram with one component
is the value of its form on the corresponding basis vector of the dual module tensor the
module. -/
theorem eq_tangleForm_of_isLyubashenkoValue_dualCoeff (R : A ⊗[k] A) (κ : A) {n : ℕ}
    (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (a b : Fin n) (T : List (List Elementary)) (z : k)
    (h : IsLyubashenkoValue k R κ (dualCoeff ρ a b) T 1 z) :
    z = tangleForm ρ R κ T [(false, a), (true, b)] := by
  obtain ⟨-, -, -, -, Ψ, hΨ, rfl⟩ := h
  have h1 := hΨ n ρ (fun _ => a) fun _ => b
  simpa [List.finRange_succ] using h1.symm

/-- The forms of a diagram of a bottom tangle on the modules factor through the matrix
coefficients: there is a multilinear form on the dual space that gives them all. -/
theorem exists_multilinearMap_tangleForm {R : A ⊗[k] A} {κ : A} (H : IsThreeModular k R κ)
    {T : List (List Elementary)} {m : ℕ} (hT : Sliced.IsBottomTangle T m) :
    ∃ Ψ : MultilinearMap k (fun _ : Fin m => Module.Dual k A) k,
      ∀ (n : ℕ) (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (a b : Fin m → Fin n),
        tangleForm ρ R κ T ((List.finRange m).flatMap fun j => [(false, a j), (true, b j)]) =
          Ψ fun j => dualCoeff ρ (a j) (b j) := by
  classical
  have hS := H.toIsPivotalElem.antipode_bijective
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset R
  have hR : R = ∑ j : s, j.1.1 ⊗ₜ[k] j.1.2 := by
    rw [Finset.sum_coe_sort s fun p => p.1 ⊗ₜ[k] p.2]
    exact hs
  have hRinv : Ring.inverse R = ∑ j : s, antipode k j.1.1 ⊗ₜ[k] j.1.2 := by
    let u : (A ⊗[k] A)ˣ := ⟨R, (antipode k).rTensor A R,
      H.toIsUniversalRMatrix.mul_antipode_rTensor, H.toIsUniversalRMatrix.antipode_rTensor_mul⟩
    rw [show Ring.inverse R = (antipode k).rTensor A R from Ring.inverse_unit u]
    conv_lhs => rw [hR]
    simp
  have hscan := Sliced.chainInv_scan T (2 * m) hT.1
  obtain ⟨path, back, arcs', hloops, hM, hF2, hperm, hpath⟩ :=
    hT.exists_paths_of_scan hscan.1 hscan.2
  let Sinv : A → A := Function.surjInv hS.2
  have hSinv : ∀ x, antipode k (Sinv x) = x := Function.surjInv_eq hS.2
  refine ⟨sumProdEval fun (f : Fin (Sliced.scan T).2.2 → s) j => Sinv (evWord k κ
    (legAt (fun j : s => j.1.1) f) (legAt (fun j : s => j.1.2) f)
    (legAt (fun j : s => antipode k j.1.1) f) (legAt (fun j : s => j.1.2) f) (path j)),
    fun n ρ a b => ?_⟩
  rw [sumProdEval_apply]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      have hrows := Sliced.eq_nil_of_isBottomTangle_zero hT
      have hscan0 : (Sliced.scan T).2.2 = 0 := by
        unfold Sliced.scan
        rw [Sliced.scanFrom_of_forall_eq_nil T hrows]
      simp only [List.finRange_zero, List.flatMap_nil]
      rw [tangleForm_of_forall_eq_nil ρ R _ T hrows]
      simp [hscan0]
    · exact (a ⟨0, hm⟩).elim0
  · rw [tangleForm_eq_sum_prod ρ R κ _ _ _ _ hR hRinv T m hT.1 path back arcs' hloops hF2 hperm
      hn a b]
    refine Finset.sum_congr rfl fun f _ => Finset.prod_congr rfl fun j _ => ?_
    simp [dualCoeff, hSinv]

/-- Every diagram of a bottom tangle has exactly one value, for every 3-modular Hopf algebra and
every invariant form `α` that the antipode of the coend fixes: the forms of the diagram on the
modules factor through the coend. -/
theorem existsUnique_isLyubashenkoValue {R : A ⊗[k] A} {κ : A} (H : IsThreeModular k R κ)
    {α : A →ₗ[k] k} (hα : ∀ x y : A, α (x * y) = α (y * antipode k (antipode k x)))
    (hγ : α ∘ₗ dualBraidedAntipode R = α) {T : List (List Elementary)} {m : ℕ}
    (hT : Sliced.IsBottomTangle T m) : ∃! z, IsLyubashenkoValue k R κ α T m z := by
  obtain ⟨Ψ, hΨ⟩ := exists_multilinearMap_tangleForm H hT
  exact ⟨_, ⟨H, hα, hγ, hT, Ψ, hΨ, rfl⟩, fun z hz =>
    (isLyubashenkoValue_iff_of_forall H hα hγ hT Ψ hΨ z).1 hz⟩

/-- A form that has a value is fixed by the square of the antipode: an invariant element of the
coend is. -/
theorem comp_antipode_antipode_of_isLyubashenkoValue {R : A ⊗[k] A} {κ : A} {α : A →ₗ[k] k}
    {T : List (List Elementary)} {m : ℕ} {z : k} (h : IsLyubashenkoValue k R κ α T m z) (x : A) :
    α (antipode k (antipode k x)) = α x := by
  have h1 := h.2.1 x 1
  rw [mul_one, one_mul] at h1
  exact h1.symm

/-! ### Values -/

/-- The empty diagram, with no component, has the value `1` and no other. -/
theorem isLyubashenkoValue_nil_iff {R : A ⊗[k] A} {κ : A} (H : IsThreeModular k R κ)
    {α : A →ₗ[k] k} (hα : ∀ x y : A, α (x * y) = α (y * antipode k (antipode k x)))
    (hγ : α ∘ₗ dualBraidedAntipode R = α) (z : k) :
    IsLyubashenkoValue k R κ α [] 0 z ↔ z = 1 := by
  rw [isLyubashenkoValue_iff_of_forall H hα hγ (by decide) (MultilinearMap.constOfIsEmpty k _ 1)
    fun n ρ a b => by simp [tangleForm_nil]]
  simp

/-- A cap, the diagram of the unknot cut open, has the value `α 1` and no other. -/
theorem isLyubashenkoValue_max_iff {R : A ⊗[k] A} {κ : A} (H : IsThreeModular k R κ)
    {α : A →ₗ[k] k} (hα : ∀ x y : A, α (x * y) = α (y * antipode k (antipode k x)))
    (hγ : α ∘ₗ dualBraidedAntipode R = α) (z : k) :
    IsLyubashenkoValue k R κ α [[.max]] 1 z ↔ z = α 1 := by
  rw [isLyubashenkoValue_iff_of_forall H hα hγ (by decide)
    (MultilinearMap.ofSubsingleton k (Module.Dual k A) k (0 : Fin 1) (LinearMap.applyₗ (1 : A)))
    fun n ρ a b => by
      simp [List.finRange_succ, tangleForm_max_down_up, dualCoeff, HopfAlgebra.antipode_one,
        Matrix.one_apply]]
  simp

/-- Two caps side by side, the diagram of the unlink with two components, have the value
`α 1 * α 1` and no other. -/
theorem isLyubashenkoValue_max_max_iff {R : A ⊗[k] A} {κ : A} (H : IsThreeModular k R κ)
    {α : A →ₗ[k] k} (hα : ∀ x y : A, α (x * y) = α (y * antipode k (antipode k x)))
    (hγ : α ∘ₗ dualBraidedAntipode R = α) (z : k) :
    IsLyubashenkoValue k R κ α [[.max, .max]] 2 z ↔ z = α 1 * α 1 := by
  rw [isLyubashenkoValue_iff_of_forall H hα hγ (by decide)
    ((MultilinearMap.mkPiAlgebra k (Fin 2) k).compLinearMap fun _ => LinearMap.applyₗ (1 : A))
    fun n ρ a b => by
      rw [tangleForm_singleton ρ R κ _ rfl]
      simp [List.finRange_succ, rowWeight, pieceWeight, Elementary.ends, dualCoeff,
        HopfAlgebra.antipode_one, Matrix.one_apply, Fin.prod_univ_two]]
  simp [pow_two]

/-- A cap with a positive kink has the value `α c`, and no other, for every `c` whose antipode is
the twist element `∑ R'' κ R'`. -/
theorem isLyubashenkoValue_kink_iff_of_antipode_eq {R : A ⊗[k] A} {κ : A}
    (H : IsThreeModular k R κ) {α : A →ₗ[k] k}
    (hα : ∀ x y : A, α (x * y) = α (y * antipode k (antipode k x)))
    (hγ : α ∘ₗ dualBraidedAntipode R = α) (c : A)
    (hc : antipode k c = twistElement k R κ) (z : k) :
    IsLyubashenkoValue k R κ α [[.max, .max], [.id, .crossPos, .id], [.id, .id, .min]] 1 z ↔
      z = α c := by
  rw [isLyubashenkoValue_iff_of_forall H hα hγ (by decide)
    (MultilinearMap.ofSubsingleton k (Module.Dual k A) k (0 : Fin 1) (LinearMap.applyₗ c))
    fun n ρ a b => by
      simp [List.finRange_succ, tangleForm_kink, dualCoeff, hc, twistElement]]
  simp

/-- A cap with a positive kink, the diagram of the unknot with the framing `1` cut open, has the
value of `α` at the twist element `ν = ∑ R'' κ R'`, which the antipode fixes, and no other. -/
theorem isLyubashenkoValue_kink_iff {R : A ⊗[k] A} {κ : A} (H : IsThreeModular k R κ)
    {α : A →ₗ[k] k} (hα : ∀ x y : A, α (x * y) = α (y * antipode k (antipode k x)))
    (hγ : α ∘ₗ dualBraidedAntipode R = α) (z : k) :
    IsLyubashenkoValue k R κ α [[.max, .max], [.id, .crossPos, .id], [.id, .id, .min]] 1 z ↔
      z = α (twistElement k R κ) :=
  isLyubashenkoValue_kink_iff_of_antipode_eq H hα hγ _
    (antipode_twistElement H.toIsUniversalRMatrix H.toIsPivotalElem H.sq_mul_antipode) z

/-- Two caps that clasp, the diagram of the Hopf link cut open, have the value
`∑ α (S M') α (M'')` on the monodromy `R₂₁ R = ∑ M' ⊗ M''`, and no other. -/
theorem isLyubashenkoValue_clasp_iff {R : A ⊗[k] A} {κ : A} (H : IsThreeModular k R κ)
    {α : A →ₗ[k] k} (hα : ∀ x y : A, α (x * y) = α (y * antipode k (antipode k x)))
    (hγ : α ∘ₗ dualBraidedAntipode R = α) (z : k) :
    IsLyubashenkoValue k R κ α [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id]] 2 z ↔
      z = legPair (α ∘ₗ antipode k) α (TensorProduct.comm k A A R * R) := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset (TensorProduct.comm k A A R * R)
  obtain ⟨T, hT⟩ := (antipode_bijective k A).surjective.hasRightInverse
  have hΨ : ∀ (n : ℕ) (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (a b : Fin 2 → Fin n),
      tangleForm ρ R κ [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id]]
          ((List.finRange 2).flatMap fun j => [(false, a j), (true, b j)]) =
        sumProdEval (fun p : s => ![T p.1.1, p.1.2]) fun j => dualCoeff ρ (a j) (b j) := by
    intro n ρ a b
    rw [show ((List.finRange 2).flatMap fun j => [(false, a j), (true, b j)]) =
        [(false, a 0), (true, b 0), (false, a 1), (true, b 1)] by simp [List.finRange_succ],
      tangleForm_clasp, hs, sumProdEval_apply, ← Finset.sum_coe_sort s fun p => p.1 ⊗ₜ[k] p.2,
      legPair_sum_tmul]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [Fin.prod_univ_two, dualCoeff, hT p.1.1]
  rw [isLyubashenkoValue_iff_of_forall H hα hγ (by decide) _ hΨ, sumProdEval_apply, hs,
    ← Finset.sum_coe_sort s fun p => p.1 ⊗ₜ[k] p.2, legPair_sum_tmul]
  have hα' : ∀ x : A, α (antipode k x) = α (T x) := by
    intro x
    have h1 := hα (T x) 1
    rw [mul_one, one_mul, hT x] at h1
    exact h1.symm
  simp [Fin.prod_univ_two, hα']

/-! ### Invariance -/

/-- The first Reidemeister move of framed links: the two caps with a positive kink, which turn in
opposite ways and are diagrams of the same framed unknot, have the same values. -/
theorem isLyubashenkoValue_kink_right_iff_kink (R : A ⊗[k] A) (κ : A) (α : A →ₗ[k] k) (z : k) :
    IsLyubashenkoValue k R κ α
        [[.max], [.id, .max, .id], [.id, .id, .crossPos], [.id, .min, .id]] 1 z ↔
      IsLyubashenkoValue k R κ α [[.max, .max], [.id, .crossPos, .id], [.id, .id, .min]] 1 z := by
  by_cases H : IsThreeModular k R κ
  · exact isLyubashenkoValue_congr (by decide) (by decide) (fun n ρ a b => by
      simpa [List.finRange_succ] using tangleForm_kink_right_eq_kink H.toIsUniversalRMatrix
        H.toIsPivotalElem H.sq_mul_antipode ρ (a 0) (b 0)) z
  · exact ⟨fun h => absurd h.1 H, fun h => absurd h.1 H⟩

/-- The second Reidemeister move: a positive crossing above a negative crossing, below a cap, do
not change the values. -/
theorem isLyubashenkoValue_reidemeister_two (R : A ⊗[k] A) (κ : A) (α : A →ₗ[k] k) (z : k) :
    IsLyubashenkoValue k R κ α [[.max], [.crossPos], [.crossNeg]] 1 z ↔
      IsLyubashenkoValue k R κ α [[.max]] 1 z := by
  by_cases H : IsThreeModular k R κ
  · exact isLyubashenkoValue_congr (by decide) (by decide) (fun n ρ a b => by
      simpa [List.finRange_succ] using tangleForm_reidemeister_two ρ R κ
        (Ring.mul_inverse_cancel _ H.isUnit) [[.max]] (false, a 0) (true, b 0)) z
  · exact ⟨fun h => absurd h.1 H, fun h => absurd h.1 H⟩

/-- The third Reidemeister move: below two nested caps, the crossings `σ₁ σ₂ σ₁` and `σ₂ σ₁ σ₂` of
the three left strands give two diagrams of the same framed link with two components, cut open,
and the two diagrams have the same values: this is the quantum Yang–Baxter equation for `R`. -/
theorem isLyubashenkoValue_reidemeister_three (R : A ⊗[k] A) (κ : A) (α : A →ₗ[k] k) (z : k) :
    IsLyubashenkoValue k R κ α [[.max], [.id, .max, .id], [.crossPos, .id, .id],
        [.id, .crossPos, .id], [.crossPos, .id, .id]] 2 z ↔
      IsLyubashenkoValue k R κ α [[.max], [.id, .max, .id], [.id, .crossPos, .id],
        [.crossPos, .id, .id], [.id, .crossPos, .id]] 2 z := by
  by_cases H : IsThreeModular k R κ
  · exact isLyubashenkoValue_congr (by decide) (by decide) (fun n ρ a b => by
      simpa [List.finRange_succ] using tangleForm_reidemeister_three H.toIsUniversalRMatrix ρ κ
        [[.max], [.id, .max, .id]] (false, a 0) (true, b 0) (false, a 1) (true, b 1)) z
  · exact ⟨fun h => absurd h.1 H, fun h => absurd h.1 H⟩

/-- A zig-zag on the right strand below a cap does not change the values. -/
theorem isLyubashenkoValue_zigzag_right (R : A ⊗[k] A) (κ : A) (α : A →ₗ[k] k) (z : k) :
    IsLyubashenkoValue k R κ α [[.max], [.id, .id, .max], [.id, .min, .id]] 1 z ↔
      IsLyubashenkoValue k R κ α [[.max]] 1 z := by
  by_cases H : IsThreeModular k R κ
  · exact isLyubashenkoValue_congr (by decide) (by decide) (fun n ρ a b => by
      simpa [List.finRange_succ] using tangleForm_zigzag_right ρ R κ
        H.toIsPivotalElem.mul_antipode_cancel [[.max]] (false, a 0) (true, b 0)) z
  · exact ⟨fun h => absurd h.1 H, fun h => absurd h.1 H⟩

/-- A zig-zag on the left strand below a cap does not change the values. -/
theorem isLyubashenkoValue_zigzag_left (R : A ⊗[k] A) (κ : A) (α : A →ₗ[k] k) (z : k) :
    IsLyubashenkoValue k R κ α [[.max], [.max, .id, .id], [.id, .min, .id]] 1 z ↔
      IsLyubashenkoValue k R κ α [[.max]] 1 z := by
  by_cases H : IsThreeModular k R κ
  · exact isLyubashenkoValue_congr (by decide) (by decide) (fun n ρ a b => by
      simpa [List.finRange_succ] using tangleForm_zigzag_left ρ R κ
        H.toIsPivotalElem.antipode_mul_cancel [[.max]] (false, a 0) (true, b 0)) z
  · exact ⟨fun h => absurd h.1 H, fun h => absurd h.1 H⟩

/-! ### Framed links -/

section Links

open scoped Manifold ContDiff

/-- The value `τ(L, α)` of a trivial knot `L` in the 3-sphere with the framing `0` is `α 1`: `L` is
the closure of a tangle whose only value is `α 1`. -/
theorem exists_isClosureLink_unknot {R : A ⊗[k] A} {κ : A} (H : IsThreeModular k R κ)
    {α : A →ₗ[k] k} (hα : ∀ x y : A, α (x * y) = α (y * antipode k (antipode k x)))
    (hγ : α ∘ₗ dualBraidedAntipode R = α)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : L.toLink.IsotopicB Knot.unknot.toSphere) (h0 : L.framing 0 = 0) :
    ∃ T, Sliced.IsClosureLink T 1 L ∧ ∀ z, IsLyubashenkoValue k R κ α T 1 z ↔ z = α 1 :=
  ⟨_, (Sliced.BottomClosureSanity.isClosureLink_trivial_one_iff L).2 ⟨hL, h0⟩,
    isLyubashenkoValue_max_iff H hα hγ⟩

/-- The value `τ(L, α)` of a trivial knot `L` in the 3-sphere with the framing `1` is the value of
`α` at the twist element `∑ R'' κ R'`. -/
theorem exists_isClosureLink_unknot_one {R : A ⊗[k] A} {κ : A} (H : IsThreeModular k R κ)
    {α : A →ₗ[k] k} (hα : ∀ x y : A, α (x * y) = α (y * antipode k (antipode k x)))
    (hγ : α ∘ₗ dualBraidedAntipode R = α)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : L.toLink.IsotopicB Knot.unknot.toSphere) (h1 : L.framing 0 = 1) :
    ∃ T, Sliced.IsClosureLink T 1 L ∧
      ∀ z, IsLyubashenkoValue k R κ α T 1 z ↔ z = α (twistElement k R κ) :=
  ⟨_, (Sliced.BottomClosureSanity.isClosureLink_kink_iff L).2 ⟨hL, h1⟩,
    isLyubashenkoValue_kink_iff H hα hγ⟩

/-- The value `τ(L, α)` of the Hopf link `L` whose two components have the framings `0` and the
linking number `-1` is `∑ α (S M') α (M'')` on the monodromy `R₂₁ R = ∑ M' ⊗ M''`. -/
theorem exists_isClosureLink_hopf {R : A ⊗[k] A} {κ : A} (H : IsThreeModular k R κ)
    {α : A →ₗ[k] k} (hα : ∀ x y : A, α (x * y) = α (y * antipode k (antipode k x)))
    (hγ : α ∘ₗ dualBraidedAntipode R = α) :
    ∃ T, Sliced.IsClosureLink T 2 ⟨Kirby.flatHopf.mirror.toSphere, fun _ => 0⟩ ∧
      ∀ z, IsLyubashenkoValue k R κ α T 2 z ↔
        z = legPair (α ∘ₗ antipode k) α (TensorProduct.comm k A A R * R) :=
  ⟨_, Sliced.BottomClosureSanity.isClosureLink_clasp, isLyubashenkoValue_clasp_iff H hα hγ⟩

end Links

/-! ### No value -/

/-- The circle is a closed component, not a diagram cut open at one point of each component: it
has no value. -/
theorem not_isLyubashenkoValue_circle (R : A ⊗[k] A) (κ : A) (α : A →ₗ[k] k) (z : k) :
    ¬ IsLyubashenkoValue k R κ α [[.max], [.min]] 0 z :=
  fun h => absurd h.2.2.2.1 (by decide)

/-- One cap is not the diagram of a link with two components cut open: it has no value for
`m = 2`, although its form vanishes on all lists of four states. -/
theorem not_isLyubashenkoValue_max_two (R : A ⊗[k] A) (κ : A) (α : A →ₗ[k] k) (z : k) :
    ¬ IsLyubashenkoValue k R κ α [[.max]] 2 z :=
  fun h => absurd h.2.2.2.1 (by decide)

/-- A vertical strand has an upper end: it is not the diagram of a link cut open and it has no
value, although its form is zero. -/
theorem not_isLyubashenkoValue_id (R : A ⊗[k] A) (κ : A) (α : A →ₗ[k] k) (z : k) :
    ¬ IsLyubashenkoValue k R κ α [[.id]] 1 z :=
  fun h => absurd h.2.2.2.1 (by decide)

/-- Two nested caps join the ends `0`, `3` and the ends `1`, `2`: the two ends of a component are
not neighbours, and the diagram has no value for `m = 2`. -/
theorem not_isLyubashenkoValue_nested_caps (R : A ⊗[k] A) (κ : A) (α : A →ₗ[k] k) (z : k) :
    ¬ IsLyubashenkoValue k R κ α [[.max], [.id, .max, .id]] 2 z :=
  fun h => absurd h.2.2.2.1 (by decide)

/-- The zero two-tensor is not a universal R-matrix: with it no diagram has a value, not even the
empty one, whose form is `1`. -/
theorem not_isLyubashenkoValue_zero (κ : A) (α : A →ₗ[k] k) (T : List (List Elementary)) (m : ℕ)
    (z : k) : ¬ IsLyubashenkoValue k (0 : A ⊗[k] A) κ α T m z :=
  fun h => not_isThreeModular_zero κ h.1

end General

/-! ### Wrong numbers of ends -/

section Defaults

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {n : ℕ}

/-- A row has the entry zero at lower ends whose number is wrong. -/
theorem rowWeight_eq_zero (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (s : List Elementary) (l u : List (Bool × Fin n)) (hl : l.length ≠ simpleEnds s false) :
    rowWeight ρ R κ s l u = 0 := by
  induction s generalizing l u with
  | nil => exact if_neg fun h => hl (by simp [h.1, simpleEnds])
  | cons e s ih =>
    rw [rowWeight]
    by_cases h : e.ends false ≤ l.length
    · rw [ih _ _ fun h' => hl ?_, mul_zero]
      rw [List.length_drop] at h'
      rw [simpleEnds, List.map_cons, List.sum_cons, ← simpleEnds]
      omega
    · rw [List.take_of_length_le (by omega)]
      have h0 : ∀ v, pieceWeight ρ R κ e l v = 0 := fun v => by
        rcases e with _ | _ | _ | _ | _ <;> rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩ <;>
          first | rfl | (simp [Elementary.ends] at h; try omega)
      rw [h0, zero_mul]

/-- The form of a diagram is zero on a list of states whose length is not the number of lower
ends. -/
theorem tangleForm_eq_zero_of_length_ne (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A)
    (κ : A) (w : List (List Elementary)) (s : List Elementary) (l : List (Bool × Fin n))
    (hl : l.length ≠ simpleEnds s false) : tangleForm ρ R κ (w ++ [s]) l = 0 := by
  rw [tangleForm, List.foldl_append]
  exact Finset.sum_eq_zero fun u _ => by rw [rowWeight_eq_zero ρ R κ s l _ hl, zero_mul]

/-- A diagram with upper ends has the form zero. -/
theorem tangleForm_eq_zero_of_upper_ends (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A)
    (κ : A) (s : List Elementary) (w : List (List Elementary)) (l : List (Bool × Fin n))
    (hs : simpleEnds s true ≠ 0) : tangleForm ρ R κ (s :: w) l = 0 := by
  rw [tangleForm, List.foldl_cons]
  have h0 : (fun l : List (Bool × Fin n) => ∑ u : Fin (simpleEnds s true) → Bool × Fin n,
      rowWeight ρ R κ s l (List.ofFn u) * (if List.ofFn u = [] then 1 else 0)) = fun _ => 0 :=
    funext fun l => Finset.sum_eq_zero fun u _ => by
      rw [if_neg fun h => hs (by simpa using congrArg List.length h), mul_zero]
  rw [h0]
  induction w generalizing l with
  | nil => rfl
  | cons t w ih =>
    rw [List.foldl_cons]
    simp only [mul_zero, Finset.sum_const_zero]
    exact ih l

end Defaults

/-! ### Super vector spaces -/

section Super

/-- The generator `g` of the group algebra of the group `ℤˣ` with two elements. -/
noncomputable def parity : MonoidAlgebra ℚ ℤˣ :=
  MonoidAlgebra.of ℚ ℤˣ (-1)

/-- The odd line: the module `ℚ` of the group algebra of `ℤˣ` on which `g` acts by `-1`. -/
noncomputable def oddLine : MonoidAlgebra ℚ ℤˣ →ₐ[ℚ] Matrix (Fin 1) (Fin 1) ℚ :=
  MonoidAlgebra.lift ℚ (Matrix (Fin 1) (Fin 1) ℚ) ℤˣ
    ((Matrix.scalar (Fin 1)).toMonoidHom.comp
      ((Int.castRingHom ℚ).toMonoidHom.comp (Units.coeHom ℤ)))

/-- The universal R-matrix `(1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g) / 2` of super vector spaces. -/
noncomputable def superR : MonoidAlgebra ℚ ℤˣ ⊗[ℚ] MonoidAlgebra ℚ ℤˣ :=
  (1 / 2 : ℚ) • ((1 : MonoidAlgebra ℚ ℤˣ) ⊗ₜ[ℚ] (1 : MonoidAlgebra ℚ ℤˣ) + 1 ⊗ₜ[ℚ] parity +
    parity ⊗ₜ[ℚ] 1 - parity ⊗ₜ[ℚ] parity)

/-! ### Plumbing for super vector spaces -/

/-- The generator acts on the odd line by `-1`. -/
theorem oddLine_parity : oddLine parity = -1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [oddLine, parity]

/-- The generator is an involution. -/
theorem parity_mul_parity : parity * parity = 1 := by
  rw [parity, ← map_mul, show ((-1 : ℤˣ) * -1) = 1 by decide, map_one]

/-- The antipode fixes the generator. -/
theorem antipode_parity : antipode ℚ parity = parity := by
  simp [parity]

/-- The R-matrix of super vector spaces as a sum of four pure tensors. -/
theorem superR_eq_sum : superR = ∑ i : Fin 4,
    (![(1 / 2 : ℚ) • 1, (1 / 2 : ℚ) • 1, (1 / 2 : ℚ) • parity, (-1 / 2 : ℚ) • parity] i :
      MonoidAlgebra ℚ ℤˣ) ⊗ₜ[ℚ] (![1, parity, 1, parity] i : MonoidAlgebra ℚ ℤˣ) := by
  simp only [superR, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    TensorProduct.smul_tmul', smul_add, smul_sub]
  rw [sub_eq_add_neg, ← TensorProduct.neg_tmul, ← neg_smul, neg_div]

/-- The generator is group-like. -/
theorem isGroupLikeElem_parity : IsGroupLikeElem ℚ parity :=
  MonoidAlgebra.isGroupLikeElem_of _

/-- The antipode of the group algebra of `ℤˣ` is an involution. -/
theorem antipode_antipode_units (x : MonoidAlgebra ℚ ℤˣ) : antipode ℚ (antipode ℚ x) = x := by
  induction x using MonoidAlgebra.induction_on with
  | of g => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | smul r x hx => rw [map_smul, map_smul, hx]

/-- Super vector spaces are a ribbon Hopf algebra in the sense of the sources: `superR` is a
universal R-matrix, and both `1` and `g` are group-like elements `κ` with `κ x κ⁻¹ = S² x` and
`κ² = u S(u)⁻¹` for the Drinfeld element `u`. -/
theorem isUniversalRMatrix_superR :
    IsUniversalRMatrix ℚ superR ∧
      ∀ κ : MonoidAlgebra ℚ ℤˣ, κ = 1 ∨ κ = parity →
        IsPivotalElem ℚ κ ∧
          κ * κ * antipode ℚ (drinfeldElement ℚ superR) = drinfeldElement ℚ superR := by
  have : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  have hR : superR = Bicharacter.rMatrix ℚ parity parity := by
    rw [superR, Bicharacter.rMatrix, Bicharacter.tensor, invOf_eq_inv, one_div]
  have hu : drinfeldElement ℚ superR = parity := by
    rw [hR]
    exact Bicharacter.drinfeldElement_rMatrix_self isGroupLikeElem_parity parity_mul_parity
  refine ⟨?_, ?_⟩
  · rw [hR]
    exact Bicharacter.isUniversalRMatrix_rMatrix isGroupLikeElem_parity isGroupLikeElem_parity
      parity_mul_parity parity_mul_parity
  · rintro κ (rfl | rfl)
    · refine ⟨⟨IsGroupLikeElem.one, fun x => ?_⟩, ?_⟩
      · rw [antipode_one, one_mul, mul_one, antipode_antipode_units]
      · rw [hu, antipode_parity, one_mul, one_mul]
    · refine ⟨⟨isGroupLikeElem_parity, fun x => ?_⟩, ?_⟩
      · rw [antipode_parity, antipode_antipode_units, mul_comm parity x, mul_assoc,
          parity_mul_parity, mul_one]
      · rw [hu, antipode_parity, parity_mul_parity, one_mul]

/-! ### Values for super vector spaces -/

/-- The R-matrix of super vector spaces is its own inverse: the braiding is a symmetry. -/
theorem superR_mul_self : superR * superR = 1 := by
  simp only [superR, smul_mul_smul_comm, mul_add, add_mul, mul_sub,
    sub_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, parity_mul_parity]
  rw [Algebra.TensorProduct.one_def]
  module

/-- Two odd lines that cross once, with `κ = 1`: the braiding of two odd lines is `-1`. -/
theorem tangleForm_crossed_caps_oddLine :
    tangleForm oddLine superR 1 [[.max, .max], [.id, .crossPos, .id]]
      [(true, 0), (true, 0), (false, 0), (false, 0)] = -1 := by
  rw [superR_eq_sum, tangleForm_crossed_caps_sum]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_one,
    one_mul, antipode_parity, antipode_one, map_smul, map_one, oddLine_parity]
  norm_num [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply]

/-- Super vector spaces are a ribbon Hopf algebra, `superR` being a universal R-matrix and `1`
and `g` group-like elements `κ` with `κ x κ⁻¹ = S² x` and `κ² = u S(u)⁻¹`, and the odd line with
a kink has the twist `-1` for `κ = 1` and the twist `1` for `κ = g`. -/
theorem tangleForm_kink_oddLine :
    (IsUniversalRMatrix ℚ superR ∧
      ∀ κ : MonoidAlgebra ℚ ℤˣ, κ = 1 ∨ κ = parity →
        IsPivotalElem ℚ κ ∧
          κ * κ * antipode ℚ (drinfeldElement ℚ superR) = drinfeldElement ℚ superR) ∧
    tangleForm oddLine superR 1 [[.max, .max], [.id, .crossPos, .id], [.id, .id, .min]]
        [(false, 0), (true, 0)] = -1 ∧
      tangleForm oddLine superR parity [[.max, .max], [.id, .crossPos, .id], [.id, .id, .min]]
        [(false, 0), (true, 0)] = 1 := by
  refine ⟨isUniversalRMatrix_superR, ?_, ?_⟩
  · rw [superR_eq_sum, tangleForm_kink_sum]
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_one,
      one_mul, mul_smul_comm, parity_mul_parity, map_add, map_smul, map_one, oddLine_parity]
    norm_num [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply]
  · rw [superR_eq_sum, tangleForm_kink_sum]
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_one,
      one_mul, mul_smul_comm, parity_mul_parity, map_add, map_smul, map_one, oddLine_parity]
    norm_num [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply]

/-- The circle coloured by the odd line, with `κ = g`: the dimension `-1` of the odd line, once
for each direction of the circle. -/
theorem tangleForm_circle_oddLine (R : MonoidAlgebra ℚ ℤˣ ⊗[ℚ] MonoidAlgebra ℚ ℤˣ) :
    tangleForm oddLine R parity [[.max], [.min]] [] = -2 := by
  rw [tangleForm_circle, antipode_parity, oddLine_parity]
  norm_num [Matrix.trace]

/-- The second Reidemeister move holds for super vector spaces, below any diagram. -/
theorem tangleForm_reidemeister_two_super {n : ℕ}
    (ρ : MonoidAlgebra ℚ ℤˣ →ₐ[ℚ] Matrix (Fin n) (Fin n) ℚ) (κ : MonoidAlgebra ℚ ℤˣ)
    (w : List (List Elementary)) (x y : Bool × Fin n) :
    tangleForm ρ superR κ (w ++ [[.crossPos], [.crossNeg]]) [x, y] =
      tangleForm ρ superR κ w [x, y] := by
  refine tangleForm_reidemeister_two ρ superR κ ?_ w x y
  have hu : IsUnit superR := isUnit_iff_exists.mpr ⟨superR, superR_mul_self, superR_mul_self⟩
  exact Ring.mul_inverse_cancel _ hu

/-- With `κ = g` super vector spaces are a 3-modular Hopf algebra; with `κ = 1` they are a ribbon
Hopf algebra that is not 3-modular. -/
theorem isThreeModular_superR :
    IsThreeModular ℚ superR parity ∧ ¬ IsThreeModular ℚ superR 1 := by
  have : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  have hR : superR = Bicharacter.rMatrix ℚ parity parity := by
    rw [superR, Bicharacter.rMatrix, Bicharacter.tensor, invOf_eq_inv, one_div]
  rw [hR]
  exact ⟨isThreeModular_cyclicTwo, not_isThreeModular_cyclicTwo_one⟩

/-- In super vector spaces with `κ = g` the antipode of the coend fixes every linear form: on
every form it is `α ↦ α (g² S ·)`, and the antipode is the identity. -/
theorem comp_dualBraidedAntipode_superR (α : MonoidAlgebra ℚ ℤˣ →ₗ[ℚ] ℚ) :
    α ∘ₗ dualBraidedAntipode superR = α := by
  have hS : ∀ x : MonoidAlgebra ℚ ℤˣ, antipode ℚ x = x := fun x => by
    induction x using MonoidAlgebra.induction_on with
    | of g => simp [Int.units_inv_eq_self]
    | add x y hx hy => rw [map_add, hx, hy]
    | smul r x hx => rw [map_smul, hx]
  obtain ⟨hR, h⟩ := isUniversalRMatrix_superR
  obtain ⟨hκ, hsq⟩ := h parity (Or.inr rfl)
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, hR.apply_dualBraidedAntipode hκ hsq
    (fun a b => by rw [antipode_antipode_units, mul_comm]) x, antipode_parity, parity_mul_parity,
    one_mul, hS]

/-- The twist element of super vector spaces with `κ = g` is the unit. -/
theorem twistElement_superR : twistElement ℚ superR parity = 1 := by
  rw [twistElement, superR]
  simp only [map_smul, map_add, map_sub, TensorProduct.comm_tmul, smul_mul_assoc, add_mul,
    sub_mul, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.mul'_apply, mul_one, one_mul,
    parity_mul_parity]
  module

/-- The cap, in super vector spaces with `κ = g`: the value is `α 1` and no other, for every
linear form `α`; all forms are invariant, the algebra being commutative. -/
theorem isLyubashenkoValue_max_super_iff (α : MonoidAlgebra ℚ ℤˣ →ₗ[ℚ] ℚ) (z : ℚ) :
    IsLyubashenkoValue ℚ superR parity α [[.max]] 1 z ↔ z = α 1 :=
  isLyubashenkoValue_max_iff isThreeModular_superR.1
    (fun x y => by rw [antipode_antipode_units, mul_comm])
    (comp_dualBraidedAntipode_superR α) z

/-- The cap with a positive kink, in super vector spaces with `κ = g`: the twist element is `1`,
and the value is `α 1` and no other. -/
theorem isLyubashenkoValue_kink_super_iff (α : MonoidAlgebra ℚ ℤˣ →ₗ[ℚ] ℚ) (z : ℚ) :
    IsLyubashenkoValue ℚ superR parity α [[.max, .max], [.id, .crossPos, .id], [.id, .id, .min]]
      1 z ↔ z = α 1 := by
  rw [isLyubashenkoValue_kink_iff isThreeModular_superR.1
    (fun x y => by rw [antipode_antipode_units, mul_comm])
    (comp_dualBraidedAntipode_superR α) z, twistElement_superR]

/-- Two caps that clasp, in super vector spaces with `κ = g`: the braiding is a symmetry, the
monodromy `R₂₁ R` is `1 ⊗ 1`, and the value is `α 1 * α 1`, that of two caps side by side, and no
other. -/
theorem isLyubashenkoValue_clasp_super_iff (α : MonoidAlgebra ℚ ℤˣ →ₗ[ℚ] ℚ) (z : ℚ) :
    IsLyubashenkoValue ℚ superR parity α
      [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id]] 2 z ↔ z = α 1 * α 1 := by
  have hc : TensorProduct.comm ℚ _ _ superR = superR := by
    simp only [superR, map_smul, map_add, map_sub, TensorProduct.comm_tmul]
    module
  rw [isLyubashenkoValue_clasp_iff isThreeModular_superR.1
    (fun x y => by rw [antipode_antipode_units, mul_comm])
    (comp_dualBraidedAntipode_superR α) z, hc, superR_mul_self,
    Algebra.TensorProduct.one_def, legPair_tmul, LinearMap.comp_apply, antipode_one]

/-- Super vector spaces with `κ = 1` are not 3-modular, and no diagram has a value: on the odd
line the kink would be the twist `-1`, which the monodromy does not reach. -/
theorem not_isLyubashenkoValue_super_one (α : MonoidAlgebra ℚ ℤˣ →ₗ[ℚ] ℚ)
    (T : List (List Elementary)) (m : ℕ) (z : ℚ) :
    ¬ IsLyubashenkoValue ℚ superR 1 α T m z :=
  fun h => isThreeModular_superR.2 h.1

end Super

/-! ### The group of order three -/

section CyclicThree

variable {k : Type*} [Field k] [Invertible (3 : k)]

/-- The product `∑ R' R''` of the legs of `⅓ ∑ ζ^(-a b) g^a ⊗ g^b`, for `g³ = 1`. -/
theorem mul'_cyclicThree_rMatrix {A : Type*} [CommRing A] [HopfAlgebra k A] (ζ : k) {g : A}
    (hg : g ^ 3 = 1) :
    LinearMap.mul' k A (CyclicThree.rMatrix k ζ g) =
      (⅟3 : k) • ((1 + 2 * ζ) • (1 : A) + (2 + ζ ^ 2) • (g + g ^ 2)) := by
  have h := CyclicThree.map_poly (Algebra.TensorProduct.lmul' k (S := A)) ζ
    (g ⊗ₜ[k] (1 : A)) ((1 : A) ⊗ₜ[k] g)
  rw [Algebra.TensorProduct.lmul'_apply_tmul, Algebra.TensorProduct.lmul'_apply_tmul, mul_one,
    one_mul] at h
  rw [CyclicThree.rMatrix, map_smul, CyclicThree.tensor, ← Algebra.TensorProduct.lmul'_toLinearMap,
    AlgHom.toLinearMap_apply, h]
  congr 1
  simp only [CyclicThree.poly, Algebra.smul_def, map_add, map_mul, map_pow, map_one, map_ofNat]
  linear_combination (2 * algebraMap k A ζ + algebraMap k A ζ ^ 2 * g) * hg

/-- For the group algebra of `ℤ/3` with `κ = 1` the antipode of the coend is `α ↦ α ∘ S`. -/
theorem apply_dualBraidedAntipode_cyclicThree {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (α : MonoidAlgebra k (Multiplicative (ZMod 3)) →ₗ[k] k)
    (x : MonoidAlgebra k (Multiplicative (ZMod 3))) :
    α (dualBraidedAntipode (CyclicThree.rMatrix k ζ (CyclicThree.gen k)) x) =
      α (antipode k x) := by
  have H := isThreeModular_cyclicThree hζ
  rw [H.toIsUniversalRMatrix.apply_dualBraidedAntipode H.toIsPivotalElem H.sq_mul_antipode
    (fun a b => by rw [isInvolutory_groupAlgebra a, mul_comm]) x, antipode_one, one_mul, one_mul]

/-- The cap with a positive kink for the group algebra of `ℤ/3` with the R-matrix
`⅓ ∑ ζ^(-a b) g^a ⊗ g^b` of a primitive cube root of unity `ζ` and `κ = 1`: the value is that of
`α` at `⅓ ((1 + 2 ζ) + (2 + ζ²) (g + g²))`, and no other, for every linear form `α` with
`α ∘ S = α`, the forms that the antipode of the coend fixes. -/
theorem isLyubashenkoValue_kink_cyclicThree_iff {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (α : MonoidAlgebra k (Multiplicative (ZMod 3)) →ₗ[k] k)
    (hα : ∀ x, α (antipode k x) = α x) (z : k) :
    IsLyubashenkoValue k (CyclicThree.rMatrix k ζ (CyclicThree.gen k)) 1 α
        [[.max, .max], [.id, .crossPos, .id], [.id, .id, .min]] 1 z ↔
      z = α ((⅟3 : k) • ((1 + 2 * ζ) • (1 : MonoidAlgebra k (Multiplicative (ZMod 3))) +
        (2 + ζ ^ 2) • (CyclicThree.gen k + CyclicThree.gen k ^ 2))) := by
  have hg := CyclicThree.isGroupLikeElem_gen k
  have hg3 := CyclicThree.gen_pow_three k
  have hS := CyclicThree.antipode_eq_sq hg hg3
  have hS2 : antipode k (CyclicThree.gen k ^ 2) = CyclicThree.gen k := by
    calc antipode k (CyclicThree.gen k ^ 2)
        = antipode k (CyclicThree.gen k * CyclicThree.gen k) := by rw [sq]
      _ = CyclicThree.gen k ^ 2 * CyclicThree.gen k ^ 2 := by rw [antipode_mul_antidistrib, hS]
      _ = CyclicThree.gen k ^ 3 * CyclicThree.gen k := by ring
      _ = CyclicThree.gen k := by rw [hg3, one_mul]
  refine isLyubashenkoValue_kink_iff_of_antipode_eq (isThreeModular_cyclicThree hζ)
    (fun x y => by rw [isInvolutory_groupAlgebra x, mul_comm])
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, apply_dualBraidedAntipode_cyclicThree hζ, hα]) _ ?_ z
  rw [twistElement, ← Algebra.TensorProduct.one_def, mul_one, CyclicThree.comm_rMatrix,
    mul'_cyclicThree_rMatrix ζ hg3, map_smul, map_add, map_smul, map_smul, map_add, antipode_one,
    hS, hS2, add_comm (CyclicThree.gen k ^ 2)]

/-- For a primitive cube root of unity `ζ` the group algebra of `ℤ/3` with the R-matrix
`⅓ ∑ ζ^(-a b) g^a ⊗ g^b` and `κ = 1` is 3-modular and the coefficient of the unit is a left
integral on it; at this integral the cap with a positive kink has the value `(1 + 2 ζ) / 3`, the
Gauss sum `⅓ ∑ ζ^(a²)`, and no other. -/
theorem isLyubashenkoValue_kink_cyclicThree_coeffOne {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    IsThreeModular k (CyclicThree.rMatrix k ζ (CyclicThree.gen k))
        (1 : MonoidAlgebra k (Multiplicative (ZMod 3))) ∧
      IsLeftIntegralOn k (coeffOne k (Multiplicative (ZMod 3))) ∧
      ∀ z : k, IsLyubashenkoValue k (CyclicThree.rMatrix k ζ (CyclicThree.gen k)) 1
          (coeffOne k (Multiplicative (ZMod 3)))
          [[.max, .max], [.id, .crossPos, .id], [.id, .id, .min]] 1 z ↔ z = ⅟3 * (1 + 2 * ζ) := by
  refine ⟨isThreeModular_cyclicThree hζ, isLeftIntegralOn_coeffOne, fun z => ?_⟩
  rw [isLyubashenkoValue_kink_cyclicThree_iff hζ _ fun x => by
    rw [← apply_dualBraidedAntipode_cyclicThree hζ, ← LinearMap.comp_apply,
      (isThreeModular_cyclicThree hζ).leftIntegralOn_comp_dualBraidedAntipode
        isLeftIntegralOn_coeffOne]]
  have h1 : coeffOne k (Multiplicative (ZMod 3)) (CyclicThree.gen k) = 0 := by
    rw [CyclicThree.gen, MonoidAlgebra.of_apply, coeffOne_single, if_neg (by decide)]
  have h2 : coeffOne k (Multiplicative (ZMod 3)) (CyclicThree.gen k ^ 2) = 0 := by
    rw [CyclicThree.gen, ← map_pow, MonoidAlgebra.of_apply, coeffOne_single, if_neg (by decide)]
  have h0 : coeffOne k (Multiplicative (ZMod 3)) 1 = 1 := by
    rw [MonoidAlgebra.one_def, coeffOne_single, if_pos rfl]
  simp [h0, h1, h2]

/-- Two caps that clasp, the Hopf link, for the group algebra of `ℤ/3` with the R-matrix
`⅓ ∑ ζ^(-a b) g^a ⊗ g^b` of a primitive cube root of unity `ζ` and `κ = 1`: at the left integral,
the coefficient of the unit, the value is `⅓`, and no other; two caps side by side have the
value `1`. -/
theorem isLyubashenkoValue_clasp_cyclicThree_coeffOne {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) (z : k) :
    (IsLyubashenkoValue k (CyclicThree.rMatrix k ζ (CyclicThree.gen k)) 1
        (coeffOne k (Multiplicative (ZMod 3)))
        [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id]] 2 z ↔ z = ⅟3) ∧
      (IsLyubashenkoValue k (CyclicThree.rMatrix k ζ (CyclicThree.gen k)) 1
        (coeffOne k (Multiplicative (ZMod 3))) [[.max, .max]] 2 z ↔ z = 1) := by
  have hg := CyclicThree.isGroupLikeElem_gen k
  have hg3 := CyclicThree.gen_pow_three k
  have hS := CyclicThree.antipode_eq_sq hg hg3
  have hS2 : antipode k (CyclicThree.gen k ^ 2) = CyclicThree.gen k := by
    calc antipode k (CyclicThree.gen k ^ 2)
        = antipode k (CyclicThree.gen k * CyclicThree.gen k) := by rw [sq]
      _ = CyclicThree.gen k ^ 2 * CyclicThree.gen k ^ 2 := by rw [antipode_mul_antidistrib, hS]
      _ = CyclicThree.gen k ^ 3 * CyclicThree.gen k := by ring
      _ = CyclicThree.gen k := by rw [hg3, one_mul]
  have h1 : coeffOne k (Multiplicative (ZMod 3)) (CyclicThree.gen k) = 0 := by
    rw [CyclicThree.gen, MonoidAlgebra.of_apply, coeffOne_single, if_neg (by decide)]
  have h2 : coeffOne k (Multiplicative (ZMod 3)) (CyclicThree.gen k ^ 2) = 0 := by
    rw [CyclicThree.gen, ← map_pow, MonoidAlgebra.of_apply, coeffOne_single, if_neg (by decide)]
  have h0 : coeffOne k (Multiplicative (ZMod 3)) 1 = 1 := by
    rw [MonoidAlgebra.one_def, coeffOne_single, if_pos rfl]
  have hα : ∀ x y : MonoidAlgebra k (Multiplicative (ZMod 3)),
      coeffOne k (Multiplicative (ZMod 3)) (x * y) =
        coeffOne k (Multiplicative (ZMod 3)) (y * antipode k (antipode k x)) :=
    fun x y => by rw [isInvolutory_groupAlgebra x, mul_comm]
  have hγ := (isThreeModular_cyclicThree hζ).leftIntegralOn_comp_dualBraidedAntipode
    (σ := coeffOne k (Multiplicative (ZMod 3))) isLeftIntegralOn_coeffOne
  constructor
  · rw [isLyubashenkoValue_clasp_iff (isThreeModular_cyclicThree hζ) hα hγ,
      CyclicThree.comm_rMatrix_mul_rMatrix hζ hg3]
    simp only [legPair, CyclicThree.rMatrix, CyclicThree.tensor, CyclicThree.poly, map_smul,
      map_add, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul, one_pow,
      mul_one, one_mul, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
      antipode_one, hS, hS2, h0, h1, h2, smul_eq_mul, mul_zero, add_zero]
    rw [Algebra.TensorProduct.one_def, TensorProduct.map_tmul, LinearMap.mul'_apply,
      LinearMap.comp_apply, antipode_one, h0, mul_one, mul_one]
  · rw [isLyubashenkoValue_max_max_iff (isThreeModular_cyclicThree hζ) hα hγ, h0, mul_one]

/-- An invariant form that the antipode of the coend does not fix has no value.  On the group
algebra of `ℤ/3` with `κ = 1` the coordinate `α` along `g` is invariant, as every form is, and
`α (γ g) = α (g²) = 0`, while `α g = 1`.  No diagram has a value at `α`, not even the empty
one. -/
theorem not_isLyubashenkoValue_cyclicThree_coeffGen {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (T : List (List Elementary)) (m : ℕ) (z : k) :
    ¬ IsLyubashenkoValue k (CyclicThree.rMatrix k ζ (CyclicThree.gen k)) 1
      (coeffOne k (Multiplicative (ZMod 3)) ∘ₗ LinearMap.mulLeft k (CyclicThree.gen k ^ 2))
      T m z := by
  intro H
  have h := LinearMap.congr_fun H.2.2.1 (CyclicThree.gen k)
  rw [LinearMap.comp_apply, apply_dualBraidedAntipode_cyclicThree hζ,
    CyclicThree.antipode_eq_sq (CyclicThree.isGroupLikeElem_gen k) (CyclicThree.gen_pow_three k),
    LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
    ← pow_add, ← pow_succ, pow_succ (CyclicThree.gen k) 3, CyclicThree.gen_pow_three, one_mul,
    CyclicThree.gen, MonoidAlgebra.one_def, MonoidAlgebra.of_apply, coeffOne_single,
    coeffOne_single, if_neg (by decide), if_pos rfl] at h
  exact zero_ne_one h

end CyclicThree

/-! ### Nichols' eight-dimensional Hopf algebra -/

section NicholsTwo

variable {k : Type*} [Field k]

/-- The cap with a positive kink for Nichols' eight-dimensional Hopf algebra `E(2)`, with the
R-matrix `R_s`, `s ≠ 0`, and the balancing element `c`: the value is that of `α` at `1 + s xy`,
the twist element `∑ R'' c R'`, and no other, for every invariant form `α`. -/
theorem isLyubashenkoValue_kink_nicholsTwo_iff {h s : k} (hh : 2 * h = 1) (hs : s ≠ 0)
    {α : NicholsTwo k →ₗ[k] k}
    (hα : ∀ x y : NicholsTwo k, α (x * y) = α (y * antipode k (antipode k x)))
    (hγ : α ∘ₗ dualBraidedAntipode (NicholsTwo.rMatrix h s) = α) (z : k) :
    IsLyubashenkoValue k (NicholsTwo.rMatrix h s) NicholsTwo.c α
        [[.max, .max], [.id, .crossPos, .id], [.id, .id, .min]] 1 z ↔
      z = α (1 + s • NicholsTwo.xy) := by
  rw [isLyubashenkoValue_kink_iff (isThreeModular_nicholsTwo hh hs) hα hγ, twistElement,
    NicholsTwo.mul'_comm_rMatrix_mul_tmul_one hh]

/-- Nichols' algebra `E(2)` with the R-matrix `R_s`, `s ≠ 0`, and `κ = c` is 3-modular, and the
coordinate `σ` along `xy` is a left integral on it.  At `σ` the cap has the value `σ 1 = 0`, and
the cap with a positive kink, turning either way, has the value `s`. -/
theorem isLyubashenkoValue_nicholsTwo_integral {h s : k} (hh : 2 * h = 1) (hs : s ≠ 0) :
    IsThreeModular k (NicholsTwo.rMatrix h s) (NicholsTwo.c : NicholsTwo k) ∧
      IsLeftIntegralOn k (NicholsTwo.coeffXYLin : NicholsTwo k →ₗ[k] k) ∧
      IsLyubashenkoValue k (NicholsTwo.rMatrix h s) NicholsTwo.c NicholsTwo.coeffXYLin
        [[.max]] 1 0 ∧
      IsLyubashenkoValue k (NicholsTwo.rMatrix h s) NicholsTwo.c NicholsTwo.coeffXYLin
        [[.max, .max], [.id, .crossPos, .id], [.id, .id, .min]] 1 s ∧
      IsLyubashenkoValue k (NicholsTwo.rMatrix h s) NicholsTwo.c NicholsTwo.coeffXYLin
        [[.max], [.id, .max, .id], [.id, .id, .crossPos], [.id, .min, .id]] 1 s := by
  have H := isThreeModular_nicholsTwo hh hs
  have hα : ∀ x y : NicholsTwo k, NicholsTwo.coeffXYLin (x * y) =
      NicholsTwo.coeffXYLin (y * antipode k (antipode k x)) := NicholsTwo.coeffXY_mul
  have hγ := H.leftIntegralOn_comp_dualBraidedAntipode
    (σ := NicholsTwo.coeffXYLin) NicholsTwo.rid_lTensor_coeffXYLin_comul
  have hk : IsLyubashenkoValue k (NicholsTwo.rMatrix h s) NicholsTwo.c NicholsTwo.coeffXYLin
      [[.max, .max], [.id, .crossPos, .id], [.id, .id, .min]] 1 s := by
    rw [isLyubashenkoValue_kink_nicholsTwo_iff hh hs hα hγ]
    simp
  refine ⟨H, NicholsTwo.rid_lTensor_coeffXYLin_comul, ?_, hk,
    (isLyubashenkoValue_kink_right_iff_kink _ _ _ _).mpr hk⟩
  rw [isLyubashenkoValue_max_iff H hα hγ]
  simp

/-- A form that is not invariant has no value.  On `E(2)` the coordinate `τ` along `x` is not an
invariant element of the coend: `c (c x) = x`, while `(c x) S²(c) = -x`.  No diagram has a value
at `τ`, not even the empty one. -/
theorem not_isLyubashenkoValue_nicholsTwo_coeffX {h s : k} (hh : 2 * h = 1)
    (T : List (List Elementary)) (m : ℕ) (z : k) :
    ¬ IsLyubashenkoValue k (NicholsTwo.rMatrix h s) NicholsTwo.c
      (NicholsTwo.coeffXLin : NicholsTwo k →ₗ[k] k) T m z := by
  intro H
  have h1 := H.2.1 NicholsTwo.c NicholsTwo.cx
  have h2 : (2 : k) ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at hh
    exact zero_ne_one hh
  simp at h1
  exact h2 (by linear_combination h1)

end NicholsTwo

/-! ### The form on a module that tells the antipode from the transpose -/

section Example

/-- The matrix with the rows `(2, 1)` and `(0, 1)`, as a unit of the rational `2 × 2` matrices;
its inverse has the rows `(1/2, -1/2)` and `(0, 1)`. -/
def shear : (Matrix (Fin 2) (Fin 2) ℚ)ˣ where
  val := !![2, 1; 0, 1]
  inv := !![1 / 2, -1 / 2; 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- The module `ℚ²` of the group algebra of the infinite cyclic group on which the generator acts
by the matrix with the rows `(2, 1)` and `(0, 1)`. -/
noncomputable def shearRep :
    MonoidAlgebra ℚ (Multiplicative ℤ) →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
  MonoidAlgebra.lift ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Multiplicative ℤ)
    ((Units.coeHom (Matrix (Fin 2) (Fin 2) ℚ)).comp (zpowersHom (Matrix (Fin 2) (Fin 2) ℚ)ˣ shear))

/-- The generator of the infinite cyclic group, a group-like element of its rational group
algebra. -/
noncomputable def gen : MonoidAlgebra ℚ (Multiplicative ℤ) :=
  MonoidAlgebra.of ℚ (Multiplicative ℤ) (Multiplicative.ofAdd 1)

/-! ### Plumbing for the example -/

/-- The generator acts by the matrix with the rows `(2, 1)` and `(0, 1)`. -/
theorem shearRep_gen : shearRep gen = !![2, 1; 0, 1] := by
  simp [shearRep, gen, shear]

/-- The antipode of the generator, its inverse, acts by the inverse matrix. -/
theorem shearRep_antipode_gen : shearRep (antipode ℚ gen) = !![1 / 2, -1 / 2; 0, 1] := by
  simp [shearRep, gen, shear]

/-- The antipode of the generator times the generator is the unit. -/
theorem antipode_gen_mul_gen : antipode ℚ gen * gen = 1 := by
  simp [gen, MonoidAlgebra.one_def]

/-! ### Values in the example -/

/-- The cap with `κ = g` on the module tensor its dual: the entry of the matrix of `g` from the
basis vector of the left end to the basis vector of the right end. -/
theorem tangleForm_max_shearRep (R : MonoidAlgebra ℚ (Multiplicative ℤ) ⊗[ℚ] _) :
    tangleForm shearRep R gen [[.max]] [(true, 1), (false, 0)] = 1 ∧
      tangleForm shearRep R gen [[.max]] [(true, 0), (false, 1)] = 0 := by
  simp [tangleForm_max_up_down, shearRep_gen]

/-- The circle with `κ = g`: the traces `3` of the matrix of `g` and `3 / 2` of its inverse. -/
theorem tangleForm_circle_shearRep (R : MonoidAlgebra ℚ (Multiplicative ℤ) ⊗[ℚ] _) :
    tangleForm shearRep R gen [[.max], [.min]] [] = 9 / 2 := by
  rw [tangleForm_circle, shearRep_gen, shearRep_antipode_gen]
  norm_num [Matrix.trace, Fin.sum_univ_two]

/-- Two arcs that cross once, with `R = 1 ⊗ g` and `κ = 1`: the underpassing arc, whose ends are
directed upwards on the left and downwards on the right, carries the inverse of `g`. -/
theorem tangleForm_crossed_caps_shearRep :
    tangleForm shearRep ((1 : MonoidAlgebra ℚ (Multiplicative ℤ)) ⊗ₜ[ℚ] gen) 1
      [[.max, .max], [.id, .crossPos, .id]] [(true, 1), (true, 0), (false, 0), (false, 0)] =
      -1 / 2 := by
  rw [tangleForm_crossed_caps_tmul, mul_one, one_mul, map_one, shearRep_antipode_gen]
  norm_num

/-- The arc with a kink, with `R = 1 ⊗ g` and `κ = g`: the matrix of `g * g`, whose upper right
entry is `3`. -/
theorem tangleForm_kink_shearRep :
    tangleForm shearRep ((1 : MonoidAlgebra ℚ (Multiplicative ℤ)) ⊗ₜ[ℚ] gen) gen
      [[.max, .max], [.id, .crossPos, .id], [.id, .id, .min]] [(false, 0), (true, 1)] = 3 := by
  rw [tangleForm_kink, TensorProduct.comm_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    LinearMap.mul'_apply, mul_one, mul_one, map_mul, shearRep_gen]
  norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- The arc with the kink that turns the other way, with `R = 1 ⊗ g` and `κ = g`: the matrix of
`1 * g⁻¹ * g = 1`, whose upper right entry is `0`, while the first kink has `3`.  This `(R, κ)` is
not a ribbon structure, and the first Reidemeister move of framed links fails. -/
theorem tangleForm_kink_right_shearRep :
    tangleForm shearRep ((1 : MonoidAlgebra ℚ (Multiplicative ℤ)) ⊗ₜ[ℚ] gen) gen
      [[.max], [.id, .max, .id], [.id, .id, .crossPos], [.id, .min, .id]]
      [(false, 0), (true, 1)] = 0 := by
  rw [tangleForm_kink_right, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.mul'_apply, one_mul,
    mul_one, antipode_gen_mul_gen, map_one]
  simp

end Example

end Hopf.TangleFormSanity
