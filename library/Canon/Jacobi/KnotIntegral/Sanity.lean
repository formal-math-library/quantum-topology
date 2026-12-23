/-
Tests for the configuration space integrals of Jacobi diagrams on a knot.
-/
import Canon.Jacobi.KnotIntegral
import Canon.Lemmas.Checks.KnotIntegral.Integral
import Canon.Lemmas.Checks.KnotIntegral.SmallLoops
import Canon.Lemmas.Jacobi.ChordGaussIntegral
import Canon.Lemmas.Jacobi.Universality.ChordResolution
import Canon.Lemmas.Vassiliev.SymbolUnique
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Tests for `Canon.Jacobi.KnotIntegral`

* graphs with and without small loop, the choices of directions, reversing a vertex;
* the graphs without small loop are those whose edges have directions, the others have class zero;
* the domain: order on the circle, distinct points;
* the density of one chord is the Gauss integrand, with its sign and normalisation;
* the density does not see the direction of an edge and changes sign with a vertex orientation;
* the sign of the density of a tripod: the coordinates of a vertex in the order of its slots;
* the integral: the Gauss double integral on one chord, its sign under a reversed vertex, no
  dependence on the directions or on the parameter zero of the knot; the jump by two at a crossing
  change, so a non-zero value;
* a plane knot has vanishing Gauss integral; the empty graph has integral one.
-/

noncomputable section

namespace Jacobi.KnotIntegralSanity

open Jacobi.Diagram MeasureTheory
open scoped Manifold

/-- One chord. -/
def chord : Diagram (Fin 0) (Fin 2) where
  pair := Equiv.swap (Sum.inr 0) (Sum.inr 1)
  pair_pair := Equiv.swap_apply_self _ _
  pair_ne := by
    rintro (⟨v, _⟩ | l)
    · exact v.elim0
    · fin_cases l <;> simp

/-- The half-edges of a tripod exchanged in pairs: the slot `i` with the leg `i`. -/
def tripodPair : Equiv.Perm (HalfEdge (Fin 1) (Fin 3)) :=
  Function.Involutive.toPerm (Sum.elim (fun a => Sum.inr a.2) fun l => Sum.inl (0, l)) <| by
    rintro (⟨v, i⟩ | l)
    · simp [Subsingleton.elim v 0]
    · rfl

/-- A trivalent vertex joined to three legs. -/
def tripod : Diagram (Fin 1) (Fin 3) where
  pair := tripodPair
  pair_pair := by decide
  pair_ne := by decide

/-- A trivalent vertex with a loop and one leg. -/
def lollipop : Diagram (Fin 1) (Fin 1) where
  pair := Equiv.swap (Sum.inl (0, 0)) (Sum.inl (0, 1)) *
    Equiv.swap (Sum.inl (0, 2)) (Sum.inr 0)
  pair_pair := by decide
  pair_ne := by decide

/-- Two trivalent vertices joined by two edges, each with one leg. -/
def bubble : Diagram (Fin 2) (Fin 2) where
  pair := Equiv.swap (Sum.inl (0, 0)) (Sum.inl (1, 0)) *
    Equiv.swap (Sum.inl (0, 1)) (Sum.inl (1, 1)) *
    Equiv.swap (Sum.inl (0, 2)) (Sum.inr 0) * Equiv.swap (Sum.inl (1, 2)) (Sum.inr 1)
  pair_pair := by decide
  pair_ne := by decide

/-- Example: a tripod and a bubble, whose two edges have the same ends, have no small loop. -/
theorem isLoopFree_tripod_bubble : tripod.IsLoopFree ∧ bubble.IsLoopFree := by
  unfold IsLoopFree
  decide

/-- Non-example: a lollipop has a small loop. -/
theorem not_isLoopFree_lollipop : ¬ lollipop.IsLoopFree := fun h => by
  have := h (Sum.inl (0, 0))
  revert this
  decide

/-- Property: a chord diagram has no small loop, as the ends of a chord are two legs. -/
theorem isLoopFree_chordDiagram {s : ℕ} (D : Diagram (Fin 0) (Fin s)) : D.IsLoopFree := by
  rintro (⟨v, _⟩ | l) h
  · exact v.elim0
  · rcases hp : D.pair (Sum.inr l) with ⟨v, _⟩ | m
    · exact v.elim0
    · rw [hp] at h
      exact D.pair_ne _ (hp.trans (congrArg Sum.inr (Sum.inr.inj h)))

/-- Property: the graphs without small loop are those for which the map `Ψ` to the directions of the
edges is defined: at a configuration the two ends of every edge are different points. -/
theorem isLoopFree_iff_ends_ne {t s : ℕ} {D : Diagram (Fin t) (Fin s)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {c : (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))}
    (hc : c ∈ D.knotConfigurationDomain γ) : D.IsLoopFree ↔
      ∀ h, knotPosition γ c (vertexOf (D.pair h)) - knotPosition γ c (vertexOf h) ≠ 0 :=
  Checks.KnotIntegral.isLoopFree_iff_forall_ne hc

/-- Property: a graph with a small loop has class zero in `A(S¹)`, so the sum over the graphs
without small loop loses nothing. -/
theorem closedClass_eq_zero (k : Type*) [Field k] [CharZero k] {t s : ℕ}
    {D : Diagram (Fin t) (Fin s)} (hD : ¬ D.IsLoopFree) : D.closedClass k = 0 :=
  Checks.KnotIntegral.closedClass_eq_zero_of_not_isLoopFree k hD

/-- Example: the three slots are a choice of tails of the tripod, and so are the three legs. -/
theorem isEdgeDirection_tripod :
    tripod.IsEdgeDirection {Sum.inl (0, 0), Sum.inl (0, 1), Sum.inl (0, 2)} ∧
      tripod.IsEdgeDirection {Sum.inr 0, Sum.inr 1, Sum.inr 2} := by
  unfold IsEdgeDirection
  decide

/-- Non-example: neither all the half-edges nor only two slots are a choice of tails. -/
theorem not_isEdgeDirection_tripod :
    ¬ tripod.IsEdgeDirection Finset.univ ∧
      ¬ tripod.IsEdgeDirection {Sum.inl (0, 0), Sum.inl (0, 1)} := by
  unfold IsEdgeDirection
  decide

/-- Property: reversing the vertex exchanges the partners of two slots, twice gives it back. -/
theorem reverseVertex_tripod :
    (tripod.reverseVertex 0).pair (Sum.inl (0, 0)) = Sum.inr 0 ∧
      (tripod.reverseVertex 0).pair (Sum.inl (0, 1)) = Sum.inr 2 ∧
      (tripod.reverseVertex 0).pair (Sum.inl (0, 2)) = Sum.inr 1 ∧
      (tripod.reverseVertex 0).reverseVertex 0 = tripod := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  apply Diagram.ext
  decide

/-- Property: the cyclic order of the legs at the vertex is turned round, whichever two slots are
exchanged: if a slot goes to the leg `l`, the next slot goes to the leg `l - 1`. -/
theorem reverseVertex_tripod_cyclicOrder :
    ∀ i l : Fin 3, (tripod.reverseVertex 0).pair (Sum.inl (0, i)) = Sum.inr l →
      (tripod.reverseVertex 0).pair (Sum.inl (0, i + 1)) = Sum.inr (l - 1) := by
  decide

/-- Value: reversing keeps the slot `0` in place. -/
theorem reverseVertex_tripod_fixed :
    (tripod.reverseVertex 0).pair (Sum.inl (0, 0)) = Sum.inr 0 := by decide

/-- Property: reversing one vertex of two leaves the other alone. -/
theorem reverseVertex_bubble :
    (bubble.reverseVertex 0).pair (Sum.inr 0) = Sum.inl (0, 1) ∧
      (bubble.reverseVertex 0).pair (Sum.inr 1) = Sum.inl (1, 2) ∧
      (bubble.reverseVertex 1).pair (Sum.inr 0) = Sum.inl (0, 2) ∧
      (bubble.reverseVertex 0).IsLoopFree := by
  unfold IsLoopFree
  decide

/-- A space curve through `(t, t², t³)`. -/
def twisted (t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[t, t ^ 2, t ^ 3]

theorem deriv_twisted (t : ℝ) : deriv twisted t = !₂[1, 2 * t, 3 * t ^ 2] := by
  refine HasDerivAt.deriv ?_
  have h : HasDerivAt (fun t : ℝ => ![t, t ^ 2, t ^ 3]) ![1, 2 * t, 3 * t ^ 2] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hasDerivAt_id t
    · simpa using hasDerivAt_pow 2 t
    · simpa using hasDerivAt_pow 3 t
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivAt t h

theorem solidAngleForm_eq (y u v : EuclideanSpace ℝ (Fin 3)) :
    Manifold.solidAngleForm y ![u, v] = (4 * Real.pi * ‖y‖ ^ 3)⁻¹ *
      (y 0 * (u 1 * v 2 - u 2 * v 1) - u 0 * (y 1 * v 2 - y 2 * v 1) +
        v 0 * (y 1 * u 2 - y 2 * u 1)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) := ⟨finrank_euclideanSpace_fin⟩
  have h : Manifold.spaceVolume ![y, u, v] = Matrix.det (!![y 0, u 0, v 0; y 1, u 1, v 1;
      y 2, u 2, v 2] : Matrix (Fin 3) (Fin 3) ℝ) := by
    show (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.volumeForm
      (![y, u, v] ∘ Fin.cast rfl) = _
    rw [Orientation.volumeForm_robust _ (EuclideanSpace.basisFun (Fin 3) ℝ) rfl,
      Module.Basis.det_apply]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  show (4 * Real.pi * ‖y‖ ^ 3)⁻¹ * Manifold.spaceVolume ![y, u, v] = _
  rw [h]
  congr 1
  simp [Matrix.det_fin_three]
  ring

/-- Property: the density of one chord is the integrand of the Gauss integral: the solid angle
form at `γ u₁ - γ u₀` on the two velocities, whichever end is the tail. -/
theorem density_chord (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (c : (Fin 2 → ℝ) × (Fin 0 → EuclideanSpace ℝ (Fin 3))) :
    chord.knotConfigurationDensity {Sum.inr 0} γ c =
        Manifold.solidAngleForm (γ (c.1 1) - γ (c.1 0))
          ![-deriv γ (c.1 0), deriv γ (c.1 1)] ∧
      chord.knotConfigurationDensity {Sum.inr 1} γ c =
        chord.knotConfigurationDensity {Sum.inr 0} γ c := by
  have hu : (Finset.univ : Finset (Equiv.Perm (HalfEdge (Fin 0) (Fin 2)))) =
      {1, Equiv.swap (Sum.inr 0) (Sum.inr 1)} := by decide
  have hne : (1 : Equiv.Perm (HalfEdge (Fin 0) (Fin 2))) ≠ Equiv.swap (Sum.inr 0) (Sum.inr 1) := by
    decide
  constructor
  · rw [knotConfigurationDensity, directionFormValue, hu, Finset.sum_pair hne]
    simp [chord, knotPosition, knotCoordinateVector, vertexOf, solidAngleForm_eq]
    ring
  · rw [knotConfigurationDensity, knotConfigurationDensity, directionFormValue,
      directionFormValue, hu, Finset.sum_pair hne, Finset.sum_pair hne]
    simp [chord, knotPosition, knotCoordinateVector, vertexOf, solidAngleForm_eq,
      norm_sub_rev]
    ring

/-- Value: the density of one chord on the twisted cubic at the parameters `0, 1` is
`1/(4π √3³)`. -/
theorem density_chord_twisted :
    chord.knotConfigurationDensity {Sum.inr 0} twisted (![0, 1], Fin.elim0) =
      (4 * Real.pi * √3 ^ 3)⁻¹ := by
  rw [(density_chord _ _).1, deriv_twisted, deriv_twisted, solidAngleForm_eq]
  simp [twisted, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  ring_nf

/-- Property: the density of one chord vanishes on a plane curve. -/
theorem density_chord_plane (f g : ℝ → ℝ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (c : (Fin 2 → ℝ) × (Fin 0 → EuclideanSpace ℝ (Fin 3))) :
    chord.knotConfigurationDensity {Sum.inr 0} (fun t => !₂[f t, g t, 0]) c = 0 := by
  have hd : ∀ t, deriv (fun t => !₂[f t, g t, (0 : ℝ)]) t = !₂[deriv f t, deriv g t, 0] := by
    intro t
    refine HasDerivAt.deriv ?_
    have h : HasDerivAt (fun t : ℝ => ![f t, g t, 0]) ![deriv f t, deriv g t, 0] t := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · exact (hf t).hasDerivAt
      · exact (hg t).hasDerivAt
      · exact hasDerivAt_const t 0
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap
      |>.hasFDerivAt.comp_hasDerivAt t h
  rw [(density_chord _ _).1, hd, hd, solidAngleForm_eq]
  simp

/-- Property: a plane closed curve has vanishing integral on one chord. -/
theorem integral_chord_circle :
    chord.knotConfigurationIntegral (fun t => !₂[Real.cos t, Real.sin t, 0]) = 0 := by
  have hT : chord.edgeTails = {Sum.inr 0} := by decide
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun c => ?_)
  show chord.knotConfigurationDensity chord.edgeTails _ c = 0
  rw [hT]
  exact density_chord_plane _ _ Real.differentiable_cos Real.differentiable_sin c

/-- Two crossed chords. -/
def crossed : Diagram (Fin 0) (Fin 4) where
  pair := Equiv.swap (Sum.inr 0) (Sum.inr 2) * Equiv.swap (Sum.inr 1) (Sum.inr 3)
  pair_pair := by decide
  pair_ne := by decide

/-- The permutations of the ends of two crossed chords that keep each chord. -/
def crossedKeep : Finset (Equiv.Perm (HalfEdge (Fin 0) (Fin 4))) :=
  {1, Equiv.swap (Sum.inr 0) (Sum.inr 2), Equiv.swap (Sum.inr 1) (Sum.inr 3),
    Equiv.swap (Sum.inr 0) (Sum.inr 2) * Equiv.swap (Sum.inr 1) (Sum.inr 3)}

/-- Property: the density of two crossed chords is the product of those of the chords, the
coordinates being taken edge by edge, tail first, and the sum over orders not divided further. -/
theorem density_crossed (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (c : (Fin 4 → ℝ) × (Fin 0 → EuclideanSpace ℝ (Fin 3))) :
    crossed.knotConfigurationDensity {Sum.inr 0, Sum.inr 1} γ c =
      Manifold.solidAngleForm (γ (c.1 2) - γ (c.1 0)) ![-deriv γ (c.1 0), deriv γ (c.1 2)] *
        Manifold.solidAngleForm (γ (c.1 3) - γ (c.1 1)) ![-deriv γ (c.1 1), deriv γ (c.1 3)] := by
  rw [knotConfigurationDensity, directionFormValue,
    ← Finset.sum_subset (Finset.subset_univ crossedKeep)]
  · rw [crossedKeep, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
    simp [crossed, knotPosition, knotCoordinateVector, vertexOf, solidAngleForm_eq,
      Equiv.swap_apply_def, Equiv.Perm.sign_mul]
    ring
  · intro σ _ hσ
    have h : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (HalfEdge (Fin 0) (Fin 4)))),
        σ ∈ crossedKeep ∨
        ((σ (Sum.inr 0) ≠ Sum.inr 0 ∧ σ (Sum.inr 0) ≠ Sum.inr 2) ∨
          (σ (Sum.inr 2) ≠ Sum.inr 0 ∧ σ (Sum.inr 2) ≠ Sum.inr 2)) := by
      decide
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := Sum.inr 0) (by simp) ?_)
    rcases (h σ (Finset.mem_univ σ)).resolve_left hσ with ⟨h0, h2⟩ | ⟨h0, h2⟩
    · rcases hx : σ (Sum.inr 0) with ⟨v, _⟩ | l
      · exact v.elim0
      · rw [hx] at h0 h2
        fin_cases l <;> simp_all [crossed, knotPosition, knotCoordinateVector, vertexOf,
          solidAngleForm_eq, Equiv.swap_apply_def]
    · rcases hx : σ (Sum.inr 2) with ⟨v, _⟩ | l
      · exact v.elim0
      · rw [hx] at h0 h2
        fin_cases l <;> simp_all [crossed, knotPosition, knotCoordinateVector, vertexOf,
          solidAngleForm_eq, Equiv.swap_apply_def]

/-- Value: the integral of one chord takes the first leg as the tail. -/
theorem edgeTails_chord : chord.edgeTails = {Sum.inr 0} := by decide

/-- Property: the density does not depend on the directions of the edges. -/
theorem density_eq_of_isEdgeDirection {t s : ℕ} (D : Diagram (Fin t) (Fin s))
    {T T' : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T)
    (hT' : D.IsEdgeDirection T') (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (c : (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))) :
    D.knotConfigurationDensity T' γ c = D.knotConfigurationDensity T γ c := by
  let r : HalfEdge (Fin t) (Fin s) → HalfEdge (Fin t) (Fin s) := fun h =>
    if h ∈ T then h else D.pair h
  let q : HalfEdge (Fin t) (Fin s) → HalfEdge (Fin t) (Fin s) := fun h =>
    if h ∈ T' then h else D.pair h
  have hr : ∀ h ∈ T', r h ∈ T := by
    intro h _
    simp only [r]
    split_ifs with h'
    · exact h'
    · by_contra hn
      exact h' ((hT h).2 hn)
  have hq : ∀ h ∈ T, q h ∈ T' := by
    intro h _
    simp only [q]
    split_ifs with h'
    · exact h'
    · by_contra hn
      exact h' ((hT' h).2 hn)
  have hqr : ∀ h ∈ T', q (r h) = h := by
    intro h h'
    simp only [r]
    split_ifs with h''
    · simp [q, h']
    · simp only [q, (hT' h).1 h', if_false, D.pair_pair]
  have hrq : ∀ h ∈ T, r (q h) = h := by
    intro h h'
    simp only [q]
    split_ifs with h''
    · simp [r, h']
    · simp only [r, (hT h).1 h', if_false, D.pair_pair]
  have hcard : T'.card = T.card := Finset.card_nbij' r q hr hq hqr hrq
  simp only [knotConfigurationDensity, directionFormValue, hcard]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => congrArg _ ?_
  refine Finset.prod_nbij' r q hr hq hqr hrq fun h h' => ?_
  simp only [r]
  split_ifs
  · rfl
  · simp only [D.pair_pair, solidAngleForm_eq, norm_sub_rev (knotPosition γ c (vertexOf h)),
      PiLp.sub_apply]
    ring

/-- Property: of the two halves of every edge one is the tail chosen for the integral. -/
theorem isEdgeDirection_edgeTails {t s : ℕ} (D : Diagram (Fin t) (Fin s)) :
    D.IsEdgeDirection D.edgeTails := by
  intro h
  have hne : halfEdgeIndex (D.pair h) ≠ halfEdgeIndex h :=
    fun e => D.pair_ne h (halfEdgeIndex.injective e)
  simp only [edgeTails, Finset.mem_filter, Finset.mem_univ, true_and, D.pair_pair, not_lt]
  exact ⟨fun l => l.le, fun l => lt_of_le_of_ne l fun e => hne e.symm⟩

/-- Property: a configuration of one chord is a pair of distinct points of the knot. -/
theorem mem_domain_chord (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (c : (Fin 2 → ℝ) × (Fin 0 → EuclideanSpace ℝ (Fin 3))) :
    c ∈ chord.knotConfigurationDomain γ ↔
      (∀ l, c.1 l ∈ Set.Ico 0 (2 * Real.pi)) ∧ γ (c.1 0) ≠ γ (c.1 1) := by
  constructor
  · refine fun h => ⟨h.1, fun e => ?_⟩
    have := h.2.2 (show knotPosition γ c (Sum.inr 0) = knotPosition γ c (Sum.inr 1) from e)
    simp at this
  · rintro ⟨h, hne⟩
    refine ⟨h, ?_, ?_⟩
    · rcases lt_or_gt_of_ne (fun e => hne (congrArg γ e) : c.1 0 ≠ c.1 1) with l | l
      · exact ⟨[0, 1], ⟨0, by decide⟩, by simp [l]⟩
      · exact ⟨[1, 0], ⟨1, by decide⟩, by simp [l]⟩
    · rintro (v | a) (w | b) e
      · exact v.elim0
      · exact v.elim0
      · exact w.elim0
      · fin_cases a <;> fin_cases b <;> first | rfl | exact absurd e hne |
          exact absurd e.symm hne

/-- Property: reversing the orientation of a vertex changes the sign of the density, the edges
keeping their directions. -/
theorem density_reverseVertex {t s : ℕ} (D : Diagram (Fin t) (Fin s)) (v : Fin t)
    (T : Finset (HalfEdge (Fin t) (Fin s))) (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (c : (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))) :
    (D.reverseVertex v).knotConfigurationDensity
        (T.image (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)))) γ c =
      -D.knotConfigurationDensity T γ c := by
  set g : Equiv.Perm (HalfEdge (Fin t) (Fin s)) := Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2))
    with hg
  have hv : ∀ h, vertexOf (g h) = vertexOf h := by
    intro h
    rw [hg, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1]; rfl
    · rw [h2]; rfl
    · rfl
  have hp : ∀ h, (D.reverseVertex v).pair (g h) = g (D.pair h) := fun h => D.map_pair_apply g h
  have hs : (Equiv.Perm.sign g : ℤ) = -1 := by
    rw [hg, Equiv.Perm.sign_swap (by simp)]
    rfl
  simp only [knotConfigurationDensity, directionFormValue, ← mul_neg, ← Finset.sum_neg_distrib,
    Finset.card_image_of_injective _ g.injective]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun σ => ?_
  rw [Finset.prod_image fun a _ b _ h => g.injective h]
  simp only [hp, hv, Equiv.coe_mulRight, Equiv.Perm.sign_mul, Units.val_mul, hs,
    Equiv.Perm.mul_apply]
  push_cast
  ring

/-- A curve through the basis vectors at the parameters `0`, `1`, `2`, moving at `e_l` towards
the next one. -/
def cornerCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 + 3 * t) * ((t - 1) * (t - 2) / 2) ^ 2 + (t - 2) * (t * (t - 1) / 2) ^ 2,
    (t * (t - 2)) ^ 2 + t * ((t - 1) * (t - 2) / 2) ^ 2,
    (7 - 3 * t) * (t * (t - 1) / 2) ^ 2 + (t - 1) * (t * (t - 2)) ^ 2]

theorem cornerCurve_spec (l : Fin 3) :
    cornerCurve (l : ℕ) = EuclideanSpace.single l 1 ∧
      deriv cornerCurve (l : ℕ) = EuclideanSpace.single (l + 1) 1 := by
  refine ⟨?_, HasDerivAt.deriv ?_⟩
  · ext i
    fin_cases l <;> fin_cases i <;> simp [cornerCurve] <;> norm_num
  · have h : HasDerivAt (fun t : ℝ => ![(1 + 3 * t) * ((t - 1) * (t - 2) / 2) ^ 2 +
        (t - 2) * (t * (t - 1) / 2) ^ 2, (t * (t - 2)) ^ 2 + t * ((t - 1) * (t - 2) / 2) ^ 2,
        (7 - 3 * t) * (t * (t - 1) / 2) ^ 2 + (t - 1) * (t * (t - 2)) ^ 2])
        (fun i => if i = l + 1 then 1 else 0) ((l : ℕ) : ℝ) := by
      rw [hasDerivAt_pi, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
      refine ⟨(DifferentiableAt.hasDerivAt (by fun_prop)).congr_deriv ?_,
        (DifferentiableAt.hasDerivAt (by fun_prop)).congr_deriv ?_,
        (DifferentiableAt.hasDerivAt (by fun_prop)).congr_deriv ?_⟩ <;>
        fin_cases l <;>
        simp (disch := fun_prop) [deriv_fun_add, deriv_fun_mul, deriv_fun_pow, deriv_fun_sub,
          deriv_div_const] <;> norm_num
    have h' := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap
      |>.hasFDerivAt.comp_hasDerivAt _ h
    convert h' using 1
    · ext i
      simp [cornerCurve]
    · ext i
      simp [PiLp.single_apply]

/-- The coordinate orders of the tripod that keep each edge. -/
def tripodKeep (ε : Fin 3 → Bool) : Equiv.Perm (HalfEdge (Fin 1) (Fin 3)) :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.refl (Fin 1)) (Equiv.addRight 2)) (Equiv.refl (Fin 3)) *
    ((if ε 0 then Equiv.swap (Sum.inl (0, 0)) (Sum.inr 0) else 1) *
      (if ε 1 then Equiv.swap (Sum.inl (0, 1)) (Sum.inr 1) else 1) *
      (if ε 2 then Equiv.swap (Sum.inl (0, 2)) (Sum.inr 2) else 1))

/-- Value: with the trivalent point at the origin, its legs at the three basis vectors, the leg
`l` moving towards the leg `l + 1`, and the slots as tails, the density of the tripod is
`(4π)⁻³`, positive: the three coordinates of the point stand in the order of its slots. -/
theorem density_tripod_corner :
    tripod.knotConfigurationDensity {Sum.inl (0, 0), Sum.inl (0, 1), Sum.inl (0, 2)} cornerCurve
        (fun l => (l : ℕ), ![0]) = ((4 * Real.pi) ^ 3)⁻¹ := by
  set T : Finset (HalfEdge (Fin 1) (Fin 3)) :=
    {Sum.inl (0, 0), Sum.inl (0, 1), Sum.inl (0, 2)}
  have hv (l : Fin 3) := (cornerCurve_spec l).1
  have hd (l : Fin 3) := (cornerCurve_spec l).2
  have hsign : ∀ ε, Equiv.Perm.sign (tripodKeep ε) =
      (if ε 0 then -1 else 1) * (if ε 1 then -1 else 1) * (if ε 2 then -1 else 1) := by decide
  have hterm : ∀ ε : Fin 3 → Bool, ((Equiv.Perm.sign (tripodKeep ε) : ℤ) : ℝ) *
      ∏ h ∈ T, Manifold.solidAngleForm
        (knotPosition cornerCurve (fun l => (l : ℕ), ![0]) (vertexOf (tripod.pair h)) -
          knotPosition cornerCurve (fun l => (l : ℕ), ![0]) (vertexOf h))
        ![knotCoordinateVector cornerCurve (fun l => (l : ℕ), ![0]) (tripodKeep ε h)
              (vertexOf (tripod.pair h)) -
            knotCoordinateVector cornerCurve (fun l => (l : ℕ), ![0]) (tripodKeep ε h) (vertexOf h),
          knotCoordinateVector cornerCurve (fun l => (l : ℕ), ![0])
              (tripodKeep ε (tripod.pair h)) (vertexOf (tripod.pair h)) -
            knotCoordinateVector cornerCurve (fun l => (l : ℕ), ![0])
              (tripodKeep ε (tripod.pair h)) (vertexOf h)] = ((4 * Real.pi) ^ 3)⁻¹ := by
    intro ε
    rw [hsign, show T = {Sum.inl (0, 0), Sum.inl (0, 1), Sum.inl (0, 2)} from rfl,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    rw [show ∀ l, tripod.pair (Sum.inl (0, l)) = Sum.inr l from fun l => rfl,
      show ∀ l, tripod.pair (Sum.inl (0, l)) = Sum.inr l from fun l => rfl,
      show ∀ l, tripod.pair (Sum.inl (0, l)) = Sum.inr l from fun l => rfl]
    simp only [vertexOf, knotPosition, Sum.elim_inl, Sum.elim_inr, hv, solidAngleForm_eq]
    cases h0 : ε 0 <;> cases h1 : ε 1 <;> cases h2 : ε 2 <;>
      simp [tripodKeep, h0, h1, h2, knotCoordinateVector, hd, Equiv.swap_apply_def] <;> ring
  rw [knotConfigurationDensity, directionFormValue]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image tripodKeep)) ?_]
  · rw [Finset.sum_image (by decide), Finset.sum_congr rfl fun ε _ => hterm ε]
    simp [T]
    ring
  · intro σ _ hσ
    refine mul_eq_zero_of_right _ ?_
    by_contra hne
    refine hσ ?_
    have key : ∀ l : Fin 3, (σ (Sum.inl (0, l)) = Sum.inl (0, l + 2) ∧
          σ (Sum.inr l) = Sum.inr l) ∨
        (σ (Sum.inl (0, l)) = Sum.inr l ∧ σ (Sum.inr l) = Sum.inl (0, l + 2)) := by
      have hl : ∀ l, Manifold.solidAngleForm (EuclideanSpace.single l 1)
          ![knotCoordinateVector cornerCurve (fun l => (l : ℕ), ![0]) (σ (Sum.inl (0, l)))
              (Sum.inr l) -
            knotCoordinateVector cornerCurve (fun l => (l : ℕ), ![0]) (σ (Sum.inl (0, l)))
              (Sum.inl 0),
          knotCoordinateVector cornerCurve (fun l => (l : ℕ), ![0]) (σ (Sum.inr l)) (Sum.inr l) -
            knotCoordinateVector cornerCurve (fun l => (l : ℕ), ![0]) (σ (Sum.inr l))
              (Sum.inl 0)] ≠ 0 := by
        intro l
        have := Finset.prod_ne_zero_iff.1 hne (Sum.inl (0, l)) (by fin_cases l <;> simp [T])
        simpa only [show tripod.pair (Sum.inl (0, l)) = Sum.inr l from rfl, vertexOf,
          knotPosition, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_fin_one, sub_zero, hv]
          using this
      have hleg : ∀ l m : Fin 3, σ (Sum.inl (0, l)) = Sum.inr m ∨ σ (Sum.inr l) = Sum.inr m →
          m = l := by
        intro l m hm
        by_contra hml
        refine hl l ?_
        have h' : (Sum.inr l : Fin 1 ⊕ Fin 3) ≠ Sum.inr m := by simpa using Ne.symm hml
        rcases hm with hm | hm <;>
          simp [hm, knotCoordinateVector, solidAngleForm_eq, Pi.single_eq_of_ne h']
      intro l
      obtain ⟨h, hh⟩ := σ.surjective (Sum.inr l)
      rcases h with ⟨v, m⟩ | m
      · rw [Subsingleton.elim v 0] at hh
        obtain rfl := (hleg m l (Or.inl hh))
        refine Or.inr ⟨hh, ?_⟩
        have := hl l
        rcases hx : σ (Sum.inr l) with ⟨a, i⟩ | i
        · rw [hh, hx, Subsingleton.elim a 0] at this
          rw [Subsingleton.elim a 0]
          revert this
          fin_cases l <;> fin_cases i <;> simp [knotCoordinateVector, hd, solidAngleForm_eq]
        · obtain rfl := hleg l i (Or.inr hx)
          exact absurd (σ.injective (hh.trans hx.symm)) (by simp)
      · obtain rfl := (hleg m l (Or.inr hh))
        refine Or.inl ⟨?_, hh⟩
        have := hl l
        rcases hx : σ (Sum.inl (0, l)) with ⟨a, i⟩ | i
        · rw [hh, hx, Subsingleton.elim a 0] at this
          rw [Subsingleton.elim a 0]
          revert this
          fin_cases l <;> fin_cases i <;> simp [knotCoordinateVector, hd, solidAngleForm_eq]
        · obtain rfl := hleg l i (Or.inl hx)
          exact absurd (σ.injective (hh.trans hx.symm)) (by simp)
    refine Finset.mem_image.2 ⟨fun l => decide (σ (Sum.inl (0, l)) = Sum.inr l),
      Finset.mem_univ _, Equiv.ext fun h => ?_⟩
    rcases key 0 with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases key 1 with ⟨b, b'⟩ | ⟨b, b'⟩ <;>
      rcases key 2 with ⟨c, c'⟩ | ⟨c, c'⟩ <;>
      rcases h with ⟨v, i⟩ | i <;> (try rw [Subsingleton.elim v 0]) <;> fin_cases i <;>
      simp [tripodKeep, a, a', b, b', c, c', Equiv.swap_apply_def]

/-- Example: a configuration of the tripod, its legs in cyclic order from any of them. -/
theorem mem_domain_tripod (y : EuclideanSpace ℝ (Fin 3)) (hy : y 2 = 1) :
    (![1, 2, 0], ![y]) ∈ tripod.knotConfigurationDomain (fun t => !₂[t, 0, 0]) := by
  refine ⟨fun l => ?_, ⟨[2, 0, 1], ⟨1, by decide⟩, by simp⟩, ?_⟩
  · have := Real.pi_gt_three
    fin_cases l <;> simp <;> linarith
  · rintro (v | a) (w | b) h
    · rw [Subsingleton.elim v w]
    all_goals
      first
        | (fin_cases v; fin_cases b <;> simp [knotPosition] at h <;>
            exact absurd (congrArg (fun z => z 2) h) (by simp [hy]))
        | (fin_cases w; fin_cases a <;> simp [knotPosition] at h <;>
            exact absurd (congrArg (fun z => z 2) h) (by simp [hy]))
        | (fin_cases a <;> fin_cases b <;> simp [knotPosition] at h <;>
            rfl)

/-- Non-example: the legs in the opposite cyclic order are no configuration. -/
theorem not_mem_domain_tripod (y : EuclideanSpace ℝ (Fin 3)) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    (![2, 1, 0], ![y]) ∉ tripod.knotConfigurationDomain γ := by
  rintro ⟨-, ⟨r, hr, hp⟩, -⟩
  have h3 : r ∈ [[(0 : Fin 3), 1, 2], [1, 2, 0], [2, 0, 1]] := by
    have := List.isRotated_iff_mem_map_range.mp hr.symm
    simp [List.finRange, List.range, List.range.loop] at this
    simp
    tauto
  simp at h3
  rcases h3 with rfl | rfl | rfl <;>
    norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hp

/-- Non-example: the parameters are taken in `[0, 2π)`. -/
theorem not_mem_domain_out_of_range (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (y : Fin 0 → EuclideanSpace ℝ (Fin 3)) : (![0, 7], y) ∉ chord.knotConfigurationDomain γ :=
  fun h => by
    have h1 : (7 : ℝ) < 2 * Real.pi := (h.1 1).2
    linarith [Real.pi_lt_d2]

/-- Non-example: points of distinct vertices that coincide are no configuration. -/
theorem not_mem_domain_collision (u : Fin 3 → ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    (u, ![γ (u 1)]) ∉ tripod.knotConfigurationDomain γ := fun h => by
  have := h.2.2 (show knotPosition γ (u, ![γ (u 1)]) (Sum.inl 0) =
    knotPosition γ (u, ![γ (u 1)]) (Sum.inr 1) by simp [knotPosition])
  simp at this

/-- Non-example: two trivalent vertices at the same point are no configuration. -/
theorem not_mem_domain_bubble (u : Fin 2 → ℝ) (y : EuclideanSpace ℝ (Fin 3))
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) : (u, ![y, y]) ∉ bubble.knotConfigurationDomain γ :=
  fun h => by simpa using h.2.2 (show knotPosition γ (u, ![y, y]) (Sum.inl 0) =
    knotPosition γ (u, ![y, y]) (Sum.inl 1) from rfl)

/-- Property: the reversal of a vertex takes a choice of directions to one of the reversed graph. -/
theorem isEdgeDirection_reverseVertex {t s : ℕ} (D : Diagram (Fin t) (Fin s)) (v : Fin t)
    {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T) :
    (D.reverseVertex v).IsEdgeDirection
      (T.image (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)))) := by
  intro h
  obtain ⟨a, rfl⟩ := (Equiv.swap (Sum.inl (v, 1) : HalfEdge (Fin t) (Fin s))
    (Sum.inl (v, 2))).surjective h
  rw [show (D.reverseVertex v).pair (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)) a) =
      Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)) (D.pair a) from D.map_pair_apply _ a]
  simpa using hT a

/-- Property: the integral is that of the density for any directions of the edges. -/
theorem integral_eq_of_isEdgeDirection {t s : ℕ} (D : Diagram (Fin t) (Fin s))
    {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    D.knotConfigurationIntegral γ =
      ∫ c in D.knotConfigurationDomain γ, D.knotConfigurationDensity T γ c :=
  integral_congr_ae (Filter.Eventually.of_forall fun c =>
    density_eq_of_isEdgeDirection D hT (isEdgeDirection_edgeTails D) γ c)

/-- Property: reversing the orientation of a vertex changes the sign of the integral. -/
theorem integral_reverseVertex {t s : ℕ} (D : Diagram (Fin t) (Fin s)) (v : Fin t)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    (D.reverseVertex v).knotConfigurationIntegral γ = -D.knotConfigurationIntegral γ := by
  rw [integral_eq_of_isEdgeDirection _
      (isEdgeDirection_reverseVertex D v (isEdgeDirection_edgeTails D)),
    knotConfigurationIntegral, ← integral_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun c =>
    density_reverseVertex D v D.edgeTails γ c)

/-- Property: the integral does not depend on the point at which the circle is cut: turning the
parameter of the knot does not change it. -/
theorem integral_add_right {t s : ℕ} {D : Diagram (Fin t) (Fin s)} (hD : D.IsLoopFree)
    {K : AddCircle (2 * Real.pi) → EuclideanSpace ℝ (Fin 3)}
    (hK : ContDiff ℝ (↑(⊤ : ℕ∞)) fun u : ℝ => K u) (a : AddCircle (2 * Real.pi)) :
    D.knotConfigurationIntegral (fun u => K (u + a)) = D.knotConfigurationIntegral fun u => K u :=
  Checks.KnotIntegral.knotConfigurationIntegral_add_right hD hK a

/-- Property: `I(K; θ)` is the Gauss double integral of the knot, the integral over a square of
one period of `det (γ' u, γ' v, γ u - γ v) / (4π ‖γ u - γ v‖³)`. -/
theorem integral_chord_gauss (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (hγ : ContDiff ℝ (↑(⊤ : ℕ∞)) γ) (hper : Function.Periodic γ (2 * Real.pi))
    (hγ' : ∀ u, deriv γ u ≠ 0)
    (hinj : ∀ u v, γ u = γ v → ∃ k : ℤ, u - v = k * (2 * Real.pi)) :
    chord.knotConfigurationIntegral γ =
      ∫ u in Set.Ico 0 (2 * Real.pi), ∫ v in Set.Ico 0 (2 * Real.pi),
        Matrix.det !![deriv γ u 0, deriv γ v 0, γ u 0 - γ v 0;
            deriv γ u 1, deriv γ v 1, γ u 1 - γ v 1;
            deriv γ u 2, deriv γ v 2, γ u 2 - γ v 2] /
          (4 * Real.pi * ‖γ u - γ v‖ ^ 3) := by
  refine (Universality.knotConfigurationIntegral_singleChord_eq hγ hper hγ' hinj).trans ?_
  simp only [Universality.chordDensity_eq_gauss, Convergence.tripleDet, PiLp.sub_apply,
    Matrix.det_fin_three]
  congr 1
  ext u
  congr 1
  ext v
  simp
  ring

open Universality Filter in
open scoped Classical in
/-- Value: at a crossing change `I(K; θ)` jumps by two, so there are knots whose chord integrals
differ by more than one; in particular the integral is not zero on every knot. -/
theorem exists_integral_chord_gap :
    ∃ K L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      1 < chord.knotConfigurationIntegral (K 0) - chord.knotConfigurationIntegral (L 0) := by
  obtain ⟨S, -⟩ := Vassiliev.exists_singularLink_branch_eq (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 2)
    (fun _ => ⟨zero_le_one, by linarith [Real.pi_gt_three]⟩)
    (fun _ => ⟨zero_le_two, by linarith [Real.pi_gt_three]⟩)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ _ => by norm_num)
  obtain ⟨g, -, -, r₀, -, -, -, hr₀, -, hres, hlim⟩ := exists_chordResolution S
  have hall : ∀ φ : Fin (2 * 1) ≃ Fin 1 × Bool, ∀ l, singleChord.pair (Sum.inr l) =
      Sum.inr (φ.symm ((φ l).1, !(φ l).2)) := by decide
  have hcount : namingCount (branchParam S) singleChord = 2 := by
    refine (congrArg Finset.card (Finset.filter_congr fun φ _ => ?_)).trans
      ((card_increasing _ (branchParam_injective S)).trans rfl)
    exact and_iff_right (hall φ)
  have hgap := hlim singleChord isLoopFree_singleChord
  rw [hcount] at hgap
  obtain ⟨r, hr, hnear⟩ := ((Eventually.and (Ioo_mem_nhdsGT hr₀)
    (hgap.eventually (Metric.ball_mem_nhds _ one_pos)))).exists
  obtain ⟨T, -, hiso⟩ := hres r hr
  choose K _ hKg using fun b : Bool => hiso fun _ => b
  refine ⟨K true, K false, ?_⟩
  have halt : ∀ F : (Fin 1 → Bool) → ℝ,
      altSum F = F (fun _ => true) - F (fun _ => false) := fun F => by
    rw [altSum, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
    simp [Equiv.funUnique, sub_eq_add_neg]
    rfl
  rw [Real.dist_eq, halt, abs_lt] at hnear
  rw [hKg, hKg]
  push_cast at hnear
  have hc : chord = singleChord := rfl
  rw [hc]
  linarith [hnear.1]

/-- The graph without vertices. -/
def noVertices : Diagram (Fin 0) (Fin 0) where
  pair := 1
  pair_pair := by simp
  pair_ne := by rintro (⟨v, _⟩ | l); exacts [v.elim0, l.elim0]

/-- Value: the integral of the empty graph is one. -/
theorem integral_noVertices (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    noVertices.knotConfigurationIntegral γ = 1 := by
  have hd : noVertices.knotConfigurationDomain γ = Set.univ := by
    ext c
    simp only [Set.mem_univ, iff_true]
    exact ⟨fun l => l.elim0, ⟨[], List.IsRotated.refl _, List.Pairwise.nil⟩,
      fun a => (a.elim (fun v => v.elim0) fun l => l.elim0 : _)⟩
  have hT : ∀ c, noVertices.knotConfigurationDensity noVertices.edgeTails γ c = 1 := by
    intro c
    have : noVertices.edgeTails = ∅ := by decide
    simp [knotConfigurationDensity, directionFormValue, this]
  simp only [knotConfigurationIntegral, hd, hT]
  simp [MeasureTheory.measureReal_def, Measure.volume_eq_prod, volume_pi, ← Set.univ_prod_univ,
    Measure.prod_prod]

end Jacobi.KnotIntegralSanity

end
