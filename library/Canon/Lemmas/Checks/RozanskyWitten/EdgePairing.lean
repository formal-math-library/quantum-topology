/-
The form of a trivalent graph pairs the curvature with itself along the edges.
-/
import Canon.Lemmas.RozanskyWitten.Orderings

/-!
# The form of a trivalent graph as a pairing along its edges

Let `σ` be a nondegenerate two-form.  The source identifies covectors with vectors by `σ`, writes
the curvature as a one-form with values in `T ⊗ T ⊗ T`, and applies `σ` to the two vectors that meet
at each edge of the graph.  The form of the library keeps the tensors covariant and contracts them
with the inverse of the matrix of `σ`.  The two agree up to `(-1) ^ k` for a graph with `2 k`
vertices: the inverse matrix is minus the form on covectors that corresponds to `σ`, and there are
`3 k` edges.

The source has the form with values in a line, one factor for the order of the vertices and one for
the direction of each edge, and identifies this line with that of the cyclic orders.  The sign of a
list of half-edges does this: it changes with the order of the vertices and with the direction of
each edge, and with nothing else.

## Main results

* `Checks.EdgePairing.weightForm_thetaForm_eq_sum_edgePairing`: the form of a graph for the
  curvature of a connection.
* `Checks.EdgePairing.weightForm_eq_sum_edgePairing`: the same for a form with values in covariant
  tensors; every such tensor is as supposed there, by `Checks.EdgePairing.exists_eq_sum_prod`.
* `Checks.EdgePairing.sign_shuffle_eq`: the signs of two lists of the half-edges of one graph.
-/

open Manifold Equiv
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Checks.EdgePairing

open RozanskyWitten

/-- A sum over the labellings of the ends of edges is a product over the edges. -/
theorem sum_prod_edges {H J M : Type*} [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]
    [Fintype M] (e : J × Fin 2 ≃ H) (G : J → M → M → ℂ) :
    ∑ l : H → M, ∏ j, G j (l (e (j, 0))) (l (e (j, 1))) = ∏ j, ∑ p, ∑ q, G j p q := by
  let χ : (H → M) ≃ (J → M × M) :=
    ((e.arrowCongr (Equiv.refl M)).symm.trans (Equiv.curry J (Fin 2) M)).trans
      (Equiv.arrowCongr (Equiv.refl J) (finTwoArrowEquiv M))
  simp only [← Fintype.sum_prod_type']
  rw [Fintype.prod_sum, ← χ.sum_comp]
  rfl

variable {m k : ℕ}

/-- A two-form changes its sign when its two arguments are exchanged. -/
theorem twoForm_swap (s : Coord m [⋀^Fin 2]→L[ℂ] ℂ) (u v : Coord m) :
    s ![u, v] = -s ![v, u] := by
  have e : ![v, u] ∘ Equiv.swap (0 : Fin 2) 1 = ![u, v] := by
    funext i; fin_cases i <;> simp
  rw [← e]
  exact s.toAlternatingMap.map_swap _ (by decide)

/-- The inverse of the matrix of a two-form, on the covectors that the two-form makes of two
vectors, is minus the value of the two-form on the vectors. -/
theorem sum_bivector_mul {s : Coord m [⋀^Fin 2]→L[ℂ] ℂ} (h : IsUnit (twoFormMatrix s).det)
    (u v : Coord m) :
    ∑ p, ∑ q, (twoFormMatrix s)⁻¹ p q * (s ![u, EuclideanSpace.single p (1 : ℂ)] *
      s ![v, EuclideanSpace.single q (1 : ℂ)]) = -s ![u, v] := by
  conv_rhs => rw [eq_sum_bivector h v, ← pairing_apply, map_sum]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, smul_eq_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [twoForm_swap s v, pairing_apply]
  ring

/-- A nondegenerate two-form turns sums of products of three vectors into all covariant tensors of
rank three. -/
theorem exists_eq_sum_prod {s : Coord m [⋀^Fin 2]→L[ℂ] ℂ} (h : ∀ u, (∀ w, s ![u, w] = 0) → u = 0)
    (t : CovariantTensor (Coord m) 3) :
    ∃ a : (Fin 3 → Fin m) → Fin 3 → Coord m, ∀ w, t w = ∑ r, ∏ i, s ![a r i, w i] := by
  let b : Fin m → Coord m := fun q =>
    ∑ p, (twoFormMatrix s)⁻¹ q p • EuclideanSpace.single p (1 : ℂ)
  have hb : ∀ (w : Coord m) (q : Fin m), pairing s (b q) w = w q := fun w q => by
    conv_rhs => rw [eq_sum_bivector (isUnit_det_twoFormMatrix h) w]
    simp [b, map_sum, sum_apply, Pi.single_apply]
  refine ⟨fun r i => (if i = 0 then t fun i => EuclideanSpace.single (r i) (1 : ℂ) else 1) •
    b (r i), fun w => ?_⟩
  conv_lhs => rw [show w = fun i => ∑ q, w i q • EuclideanSpace.single q (1 : ℂ) from
    funext fun i => (euclidean_sum_single (w i)).symm, ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp only [← pairing_apply, map_smul, smul_apply, hb, smul_eq_mul, Finset.prod_mul_distrib]
  simp [mul_comm]

variable {D : Jacobi.Diagram (Fin (2 * k)) Empty}

/-- The two-form `s` applied along the edges of a graph to vectors `b` at its half-edges: the
product over the edges of the values of `s` on the vectors at the two halves. -/
def edgePairing (s : Coord m [⋀^Fin 2]→L[ℂ] ℂ) (c : Choices D)
    (b : Fin (2 * k) × Fin 3 → Coord m) : ℂ :=
  ∏ j, s ![b (c.edge (j, 0)), b (c.edge (j, 1))]

/-- When the vectors at the half-edges are multiplied by scalars, the pairing along the edges is
multiplied by the product of these scalars. -/
theorem edgePairing_smul (s : Coord m [⋀^Fin 2]→L[ℂ] ℂ) (c : Choices D)
    (ε : Fin (2 * k) × Fin 3 → ℂ) (b : Fin (2 * k) × Fin 3 → Coord m) :
    edgePairing s c (fun y => ε y • b y) = (∏ y, ε y) * edgePairing s c b := by
  rw [← Equiv.prod_comp c.edge, Fintype.prod_prod_type, edgePairing, edgePairing,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fin.prod_univ_two, ← pairing_apply, map_smul, map_smul, smul_apply, pairing_apply,
    smul_eq_mul, smul_eq_mul]
  ring

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord m) X]
  [IsManifold 𝓘(ℂ, Coord m) ω X]
  {σ : (x : X) → TangentSpace 𝓘(ℂ, Coord m) x [⋀^Fin 2]→L[ℂ] ℂ}
  {ι : Type*} [Fintype ι]

/-- Let the tensor of `Φ` at the vector `v i` be the one that `σ` makes of the sum over `r` of the
products `a i r 0 ⊗ a i r 1 ⊗ a i r 2`.  The form of a graph at `v` is the sum over the orders of
`v`, with the sign of each, of the pairings of these vectors along the edges, the `i`-th tensor in
the order standing at the `i`-th vertex. -/
theorem weightForm_eq_sum_edgePairing
    {Φ : (x : X) → TangentSpace 𝓘(ℝ, Coord m) x [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord m) 3}
    (x : X) (hσ : ∀ u, (∀ w, σ x ![u, w] = 0) → u = 0)
    (v : Fin (2 * k) → Coord m) (a : Fin (2 * k) → ι → Fin 3 → Coord m)
    (h : ∀ i w, Φ x (fun _ => v i) w = ∑ r, ∏ s, σ x ![a i r s, w s]) (c : Choices D) :
    weightForm σ Φ D c x v = (-1) ^ k * ((Perm.sign c.shuffle : ℤ) : ℂ) *
      ∑ g : Perm (Fin (2 * k)), ((Perm.sign g : ℤ) : ℂ) * ∑ r : Fin (2 * k) → ι,
        edgePairing (σ x) c fun y =>
          a (g (c.vertexSlot.symm y).1) (r (c.vertexSlot.symm y).1) (c.vertexSlot.symm y).2 := by
  have hdet : IsUnit (twoFormMatrix (σ x)).det := isUnit_det_twoFormMatrix hσ
  change formValue (weightForm σ Φ D c) x v = _
  rw [weightForm_eq_orderedField, orderedField_apply, bivectorInChart_center]
  have hsign : orderSign c.edge c.vertexSlot = Perm.sign c.shuffle := rfl
  rw [hsign, mul_comm ((-1 : ℂ) ^ k), mul_assoc ((Perm.sign c.shuffle : ℤ) : ℂ),
    Finset.mul_sum _ _ ((-1 : ℂ) ^ k)]
  refine congrArg (((Perm.sign c.shuffle : ℤ) : ℂ) * ·) (Finset.sum_congr rfl fun g _ => ?_)
  rw [Units.smul_def, zsmul_eq_mul, mul_left_comm]
  refine congrArg (((Perm.sign g : ℤ) : ℂ) * ·) ?_
  let A : (Fin (2 * k) → ι) → Fin (2 * k) × Fin 3 → Coord m := fun r y =>
    a (g (c.vertexSlot.symm y).1) (r (c.vertexSlot.symm y).1) (c.vertexSlot.symm y).2
  have hterm : ∀ l : Fin (2 * k) × Fin 3 → Fin m,
      ∏ i, slotOfForm Φ x (v (g i)) (fun s =>
          EuclideanSpace.single (l (c.vertexSlot (i, s))) (1 : ℂ)) =
        ∑ r : Fin (2 * k) → ι, ∏ j, (σ x ![A r (c.edge (j, 0)),
            EuclideanSpace.single (l (c.edge (j, 0))) (1 : ℂ)] *
          σ x ![A r (c.edge (j, 1)), EuclideanSpace.single (l (c.edge (j, 1))) (1 : ℂ)]) := by
    intro l
    have h1 : ∀ i, slotOfForm Φ x (v (g i)) (fun s =>
        EuclideanSpace.single (l (c.vertexSlot (i, s))) (1 : ℂ)) = ∑ r, ∏ s, σ x ![a (g i) r s,
          EuclideanSpace.single (l (c.vertexSlot (i, s))) (1 : ℂ)] := fun i => h (g i) _
    simp only [h1]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    let F : Fin (2 * k) × Fin 3 → ℂ := fun y =>
      σ x ![A r y, EuclideanSpace.single (l y) (1 : ℂ)]
    calc ∏ i, ∏ s, σ x ![a (g i) (r i) s,
          EuclideanSpace.single (l (c.vertexSlot (i, s))) (1 : ℂ)]
        = ∏ p : Fin (2 * k) × Fin 3, F (c.vertexSlot p) := by
          rw [Fintype.prod_prod_type]
          simp only [F, A, Equiv.symm_apply_apply]
      _ = ∏ p, F (c.edge p) :=
          (Equiv.prod_comp c.vertexSlot F).trans (Equiv.prod_comp c.edge F).symm
      _ = _ := by
          rw [Fintype.prod_prod_type]
          exact Finset.prod_congr rfl fun j _ => Fin.prod_univ_two _
  simp only [hterm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [← Finset.prod_mul_distrib]
  rw [sum_prod_edges c.edge fun j p q => poissonBivector σ x p q *
    (σ x ![A r (c.edge (j, 0)), EuclideanSpace.single p (1 : ℂ)] *
      σ x ![A r (c.edge (j, 1)), EuclideanSpace.single q (1 : ℂ)])]
  have h3 : ((-1 : ℂ) ^ k) = ∏ _j : Fin (3 * k), (-1 : ℂ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
    norm_num
  rw [h3]
  refine Eq.trans ?_ Finset.prod_mul_distrib
  exact Finset.prod_congr rfl fun j _ => (sum_bivector_mul hdet _ _).trans (neg_one_mul _).symm

/-- With its vector lowered by the two-form, the product `a 1 ⊗ a 2 ⊗ a 0` becomes the tensor of the
three vectors `-a 0`, `a 1` and `a 2`. -/
theorem lowered_eq (s : Coord m [⋀^Fin 2]→L[ℂ] ℂ) (u v w : Coord m) (a : Fin 3 → Coord m) :
    (s ![a 1, v] * s ![a 2, w]) • pairing s u (a 0) =
      s ![(if (0 : Fin 3) = 0 then (-1 : ℂ) else 1) • a 0, u] *
        s ![(if (1 : Fin 3) = 0 then (-1 : ℂ) else 1) • a 1, v] *
          s ![(if (2 : Fin 3) = 0 then (-1 : ℂ) else 1) • a 2, w] := by
  rw [if_pos rfl, if_neg (by decide), if_neg (by decide), one_smul, one_smul,
    ← pairing_apply s (_ • _), map_smul, smul_apply, pairing_apply, pairing_apply, twoForm_swap s u,
    smul_eq_mul, smul_eq_mul]
  ring

/-- Let the curvature of the connection `Γ` at the vector `v i` be
`(w, w') ↦ ∑ r, σ (a i r 1, w) σ (a i r 2, w') a i r 0`, that is `∑ r, a i r 1 ⊗ a i r 2 ⊗ a i r 0`
with covectors and vectors identified by `σ`.  The form of a graph at `v` is the sum over the orders
of `v`, with the sign of each, of the pairings of these vectors along the edges. -/
theorem weightForm_thetaForm_eq_sum_edgePairing {Γ : X → Coord m →L[ℂ] Coord m →L[ℂ] Coord m}
    (x : X) (hσ : ∀ u, (∀ w, σ x ![u, w] = 0) → u = 0)
    (v : Fin (2 * k) → Coord m) (a : Fin (2 * k) → ι → Fin 3 → Coord m)
    (h : ∀ i w w', atiyahForm Γ x (fun _ => v i) w w' =
      ∑ r, (σ x ![a i r 1, w] * σ x ![a i r 2, w']) • a i r 0) (c : Choices D) :
    weightForm σ (thetaForm σ Γ) D c x v = (-1) ^ k * ((Perm.sign c.shuffle : ℤ) : ℂ) *
      ∑ g : Perm (Fin (2 * k)), ((Perm.sign g : ℤ) : ℂ) * ∑ r : Fin (2 * k) → ι,
        edgePairing (σ x) c fun y =>
          a (g (c.vertexSlot.symm y).1) (r (c.vertexSlot.symm y).1) (c.vertexSlot.symm y).2 := by
  let δ : Fin 3 → ℂ := fun s => if s = 0 then -1 else 1
  have hδ : ∏ y, δ (c.vertexSlot.symm y).2 = 1 := by
    rw [Equiv.prod_comp c.vertexSlot.symm fun p => δ p.2, Fintype.prod_prod_type]
    simp [δ, pow_mul]
  refine (weightForm_eq_sum_edgePairing x hσ v (fun i r s => δ s • a i r s) (fun i w => ?_)
    c).trans (congrArg (_ * ·) (Finset.sum_congr rfl fun g _ => congrArg (_ * ·)
      (Finset.sum_congr rfl fun r _ => (edgePairing_smul _ c _ _).trans
        ((congrArg (· * _) hδ).trans (one_mul _)))))
  change pairing (σ x) (w 0) (atiyahForm Γ x (fun _ => v i) (w 1) (w 2)) = _
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, Fin.prod_univ_three]
  exact lowered_eq (σ x) (w 0) (w 1) (w 2) (a i r)

/-- The signs of two lists of the half-edges of one graph differ by the sign of the permutation of
the vertices and by `-1` for each edge that is listed in the other direction.  The order of the
edges and the half-edges with which the cyclic orders start do not matter. -/
theorem sign_shuffle_eq (c c' : Choices D) :
    Perm.sign c'.shuffle = Perm.sign (c'.vertex.trans c.vertex.symm) *
      (∏ j, if (c.edge.symm (c'.edge (j, 0))).2 = 0 then 1 else -1) * Perm.sign c.shuffle := by
  obtain ⟨τ, f, he⟩ := exists_edgeReorder c c'
  obtain ⟨ρ, p, hp⟩ := exists_vertexReorder c c'
  have hρ : ρ = c'.vertex.trans c.vertex.symm := Equiv.ext fun i => by
    have := congrArg Prod.fst (DFunLike.congr_fun hp (i, 0))
    exact (c.vertex.symm_apply_eq.2 this).symm
  have hf : ∀ j, Perm.sign (f j) = if (c.edge.symm (c'.edge (j, 0))).2 = 0 then 1 else -1 := by
    intro j
    rw [he, Equiv.trans_apply, Equiv.symm_apply_apply, edgeReorder_apply]
    exact (by decide : ∀ q : Perm (Fin 2), Perm.sign q = if q 0 = 0 then 1 else -1) (f j)
  change orderSign c'.edge c'.vertexSlot = _ * _ * orderSign c.edge c.vertexSlot
  rw [hp]
  nth_rw 1 [he]
  rw [orderSign_edge, orderSign_vertex, sign_edgeReorder, sign_vertexReorder, ← hρ]
  simp only [sign_addRight_three, hf, Finset.prod_const_one, mul_one]
  rw [← mul_assoc, mul_comm (Perm.sign ρ)]

end Checks.EdgePairing

end
