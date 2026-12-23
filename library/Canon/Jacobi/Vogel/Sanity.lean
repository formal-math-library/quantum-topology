import Canon.Jacobi.Vogel
import Canon.Jacobi.Connected.Sanity
import Canon.Jacobi.VogelRing.Sanity
import Canon.Lemmas.Jacobi.EpsilonWeight

/-!
# Tests for Vogel's `Λ`

The permutations of the three legs act on the space of diagrams on three points; `Λ` is the part
of the connected part on which every transposition acts by `-1`, equivalently the image of the
connected part under the antisymmetrisation. The class of the tripod is a non-zero element of `Λ`;
the class of a tripod next to a theta graph is antisymmetric and not zero, but it is not an
element of `Λ`, since that graph is not connected.

`Λ` is an algebra: its product, given by the ring structure of `Canon.Jacobi.VogelRing`, is
insertion at a trivalent vertex; it is commutative, its unit is the tripod, and the square of the
triangle is computed.
-/

namespace Jacobi

namespace VogelSanity

open Equiv

/-- The identity permutation of the legs acts as the identity. -/
theorem relabelLegs_one (u : Space ℚ (Fin 3)) :
    Space.relabelLegs ℚ (1 : Perm (Fin 3)) u = u :=
  ConnectedSanity.relabelLegs_refl u

/-- The permutations of the three legs act on the space of diagrams on three points: a product
acts as the composite. -/
theorem relabelLegs_mul (σ τ : Perm (Fin 3)) (u : Space ℚ (Fin 3)) :
    Space.relabelLegs ℚ (σ * τ) u = Space.relabelLegs ℚ σ (Space.relabelLegs ℚ τ u) :=
  (ConnectedSanity.relabelLegs_trans τ σ u).symm

/-- An element that every transposition of two legs sends to its negative is sent by every
permutation to its multiple by the sign. -/
theorem relabelLegs_eq_sign_smul {u : Space ℚ (Fin 3)}
    (h : ∀ x y : Fin 3, x ≠ y → Space.relabelLegs ℚ (swap x y) u = -u) (σ : Perm (Fin 3)) :
    Space.relabelLegs ℚ σ u = Perm.sign σ • u := by
  induction σ using Perm.swap_induction_on with
  | one => rw [relabelLegs_one, Perm.sign_one, one_smul]
  | swap_mul f x y hxy ih =>
    rw [relabelLegs_mul, ih, Units.smul_def, map_zsmul, h x y hxy, Perm.sign_mul,
      Perm.sign_swap hxy, Units.smul_def, Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul,
      neg_smul, smul_neg]

/-- Membership in `Λ` is tested on the transpositions: the elements of `Λ` are the elements of
the connected part that change sign when two legs are exchanged. -/
theorem mem_lambda_iff_swap (u : Space ℚ (Fin 3)) :
    u ∈ Lambda ↔ u ∈ connSubmodule ℚ (Fin 3) ∧
      ∀ x y : Fin 3, x ≠ y → Space.relabelLegs ℚ (swap x y) u = -u := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x y hxy => ?_⟩
    rw [h2, Perm.sign_swap hxy, Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul]
  · rintro ⟨h1, h2⟩
    exact ⟨h1, relabelLegs_eq_sign_smul h2⟩

/-- An element of `Λ` changes sign when two legs are exchanged. -/
theorem relabelLegs_swap_val (u : Lambda) {x y : Fin 3} (hxy : x ≠ y) :
    Space.relabelLegs ℚ (swap x y) (Lambda.val u) = -Lambda.val u :=
  ((mem_lambda_iff_swap _).mp u.2).2 x y hxy

/-- An element of `Λ` is fixed by the cyclic permutation of the three legs. -/
theorem relabelLegs_finRotate_val (u : Lambda) :
    Space.relabelLegs ℚ (finRotate 3) (Lambda.val u) = Lambda.val u := by
  rw [Lambda.relabelLegs_val, sign_finRotate]
  norm_num

/-- The elements of `Λ` are exactly the antisymmetric elements of the connected part. -/
theorem range_val : Set.range Lambda.val =
    {u | u ∈ connSubmodule ℚ (Fin 3) ∧
      ∀ σ : Perm (Fin 3), Space.relabelLegs ℚ σ u = Perm.sign σ • u} := by
  ext u
  exact ⟨fun ⟨v, hv⟩ => hv ▸ v.2, fun h => ⟨⟨u, h⟩, rfl⟩⟩

/-! ### The tripod -/

/-- Exchanging two legs of the tripod is exchanging the two half-edges of its vertex that they
are joined to. -/
theorem tripod_relabelLegs_swap {x y : Fin 3} (hxy : x ≠ y) :
    Diagram.tripod.relabelLegs (swap x y) =
      Diagram.tripod.conj (swap (Sum.inl (0, x)) (Sum.inl (0, y))) := by
  have key : ∀ x y : Fin 3, x ≠ y → ∀ z, (Diagram.tripod.relabelLegs (swap x y)).pair z =
      (Diagram.tripod.conj (swap (Sum.inl (0, x)) (Sum.inl (0, y)))).pair z := by decide
  exact Diagram.ext (key x y hxy)

/-- The class of the tripod lies in `Λ`. -/
theorem tripod_cls_mem : Diagram.tripod.cls ℚ ∈ Lambda := by
  rw [mem_lambda_iff_swap]
  refine ⟨ConnectedSanity.tripod_cls_mem, fun x y hxy => ?_⟩
  rw [← Diagram.cls_relabelLegs, tripod_relabelLegs_swap hxy]
  exact Diagram.cls_swap_slots _ _ hxy

/-- The tripod as an element of `Λ`. -/
noncomputable def tripodElement : Lambda :=
  (⟨Diagram.tripod.cls ℚ, tripod_cls_mem⟩ : ↥Lambda)

theorem val_tripodElement : Lambda.val tripodElement = Diagram.tripod.cls ℚ := rfl

/-- `Λ` is not zero: the tripod is a non-zero element. -/
theorem tripodElement_ne_zero : tripodElement ≠ 0 := fun h =>
  cls_tripod_ne_zero ℚ (by rw [← val_tripodElement, h, map_zero])

/-- The tripod with two legs exchanged is the negative of the tripod in `Λ`, and a different
element. -/
theorem relabelLegs_swap_tripodElement_ne :
    Space.relabelLegs ℚ (swap (0 : Fin 3) 1) (Lambda.val tripodElement) ≠
      Lambda.val tripodElement := by
  rw [relabelLegs_swap_val _ (by decide)]
  intro h
  have h2 : (2 : ℚ) • Lambda.val tripodElement = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel _
  exact cls_tripod_ne_zero ℚ ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- `Λ` has a non-zero element: the class of the graph with one trivalent vertex whose three
half-edges are joined, in their cyclic order, to the legs `0, 1, 2`. -/
theorem exists_val_eq_tripod : ∃ u : Lambda, u ≠ 0 ∧ ∃ D : Diagram (Fin 1) (Fin 3),
    (∀ i : Fin 3, D.pair (Sum.inl (0, i)) = Sum.inr i) ∧ Lambda.val u = D.cls ℚ :=
  ⟨tripodElement, tripodElement_ne_zero, Diagram.tripod, fun _ => rfl, rfl⟩

/-! ### A diagram that is antisymmetric but not connected -/

/-- The pairing of a tripod at the vertex `0` next to a theta graph on the vertices `1, 2`. -/
def tripodThetaFun : HalfEdge (Fin 3) (Fin 3) → HalfEdge (Fin 3) (Fin 3)
  | Sum.inl (0, i) => Sum.inr i
  | Sum.inl (1, i) => Sum.inl (2, -i)
  | Sum.inl (2, i) => Sum.inl (1, -i)
  | Sum.inr l => Sum.inl (0, l)

theorem tripodThetaFun_involutive : Function.Involutive tripodThetaFun := by
  intro x; revert x; decide

/-- A tripod and a theta graph side by side, as a diagram on three points. -/
def tripodTheta : Diagram (Fin 3) (Fin 3) where
  pair := tripodThetaFun_involutive.toPerm
  pair_pair := tripodThetaFun_involutive
  pair_ne := by decide

theorem not_connected_tripodTheta : ¬ tripodTheta.Connected := by
  rintro ⟨-, h⟩
  have step : ∀ x : HalfEdge (Fin 3) (Fin 3),
      (Diagram.vertexOf x = Sum.inl 1 ∨ Diagram.vertexOf x = Sum.inl 2) →
      (Diagram.vertexOf (tripodTheta.pair x) = Sum.inl 1 ∨
        Diagram.vertexOf (tripodTheta.pair x) = Sum.inl 2) := by
    decide
  have key : ∀ a b, tripodTheta.Linked a b → (a = Sum.inl 1 ∨ a = Sum.inl 2) →
      (b = Sum.inl 1 ∨ b = Sum.inl 2) := by
    intro a b hab
    induction hab with
    | refl => exact id
    | tail _ hbc ih =>
      intro ha
      obtain ⟨x, rfl, rfl⟩ := hbc
      exact step x (ih ha)
  have h2 := key _ _ (h (Sum.inl 1) (Sum.inr 0)) (Or.inl rfl)
  simp at h2

/-- Exchanging two legs of the tripod next to the theta graph is exchanging two half-edges of the
vertex of the tripod. -/
theorem tripodTheta_relabelLegs_swap {x y : Fin 3} (hxy : x ≠ y) :
    tripodTheta.relabelLegs (swap x y) =
      tripodTheta.conj (swap (Sum.inl (0, x)) (Sum.inl (0, y))) := by
  have key : ∀ x y : Fin 3, x ≠ y → ∀ z, (tripodTheta.relabelLegs (swap x y)).pair z =
      (tripodTheta.conj (swap (Sum.inl (0, x)) (Sum.inl (0, y)))).pair z := by
    decide
  exact Diagram.ext (key x y hxy)

/-- The class of the tripod next to the theta graph is antisymmetric. -/
theorem relabelLegs_tripodTheta_cls (σ : Perm (Fin 3)) :
    Space.relabelLegs ℚ σ (tripodTheta.cls ℚ) = Perm.sign σ • tripodTheta.cls ℚ :=
  relabelLegs_eq_sign_smul (fun x y hxy => by
    rw [← Diagram.cls_relabelLegs, tripodTheta_relabelLegs_swap hxy]
    exact Diagram.cls_swap_slots _ _ hxy) σ

/-- The edge of the tripod next to the theta graph to which a half-edge belongs. -/
def tripodThetaEdge : HalfEdge (Fin 3) (Fin 3) → Fin 6
  | Sum.inl (v, i) => ![![0, 1, 2], ![3, 4, 5], ![3, 5, 4]] v i
  | Sum.inr l => ![0, 1, 2] l

/-- The state sum of the alternating tensor on the tripod next to the theta graph, for three
different colours of the legs. -/
theorem stateSum_tripodTheta :
    tripodTheta.stateSum epsilonInt (fun l : Fin 3 => l) = -6 := by
  rw [Diagram.stateSum_eq_sum_comp epsilonInt tripodTheta _ tripodThetaEdge (by decide)
    (by decide)]
  simp only [Diagram.sum_fin_succ_fun, Diagram.sum_fin_zero_fun]
  decide

/-- The class of the tripod next to the theta graph is not zero. -/
theorem tripodTheta_cls_ne_zero : tripodTheta.cls ℚ ≠ 0 := by
  intro h
  have h1 := Space.epsilonWeight_cls ℚ (fun l : Fin 3 => l) tripodTheta
  rw [h, map_zero, stateSum_tripodTheta] at h1
  norm_num at h1

/-- Connectedness is needed: the graph made of a tripod at the vertex `0` and a theta graph on
the vertices `1, 2` has a class that is not zero and that every permutation of the legs
multiplies by its sign, but this class is not an element of `Λ`. -/
theorem exists_antisymmetric_not_val : ∃ D : Diagram (Fin 3) (Fin 3),
    (∀ i : Fin 3, D.pair (Sum.inl (0, i)) = Sum.inr i) ∧
    (∀ i : Fin 3, D.pair (Sum.inl (1, i)) = Sum.inl (2, -i)) ∧
    D.cls ℚ ≠ 0 ∧
    (∀ σ : Perm (Fin 3), Space.relabelLegs ℚ σ (D.cls ℚ) = Perm.sign σ • D.cls ℚ) ∧
    ¬ ∃ u : Lambda, Lambda.val u = D.cls ℚ := by
  refine ⟨tripodTheta, by decide, by decide, tripodTheta_cls_ne_zero, relabelLegs_tripodTheta_cls,
    ?_⟩
  rintro ⟨u, hu⟩
  exact tripodTheta_cls_ne_zero
    ((ConnectedSanity.cls_mem_iff_of_not_connected not_connected_tripodTheta).mp
      (hu ▸ Lambda.val_mem_conn u))

/-! ### The antisymmetrisation -/

/-- The antisymmetrisation over the permutations of the three legs. -/
noncomputable def alt : Space ℚ (Fin 3) →ₗ[ℚ] Space ℚ (Fin 3) :=
  (6 : ℚ)⁻¹ • ∑ σ : Perm (Fin 3), ((Perm.sign σ : ℤˣ) : ℤ) • Space.relabelLegs ℚ σ

theorem alt_apply (x : Space ℚ (Fin 3)) :
    alt x = (6 : ℚ)⁻¹ • ∑ σ : Perm (Fin 3), ((Perm.sign σ : ℤˣ) : ℤ) • Space.relabelLegs ℚ σ x := by
  simp [alt, LinearMap.sum_apply]

/-- The antisymmetrisation of any element is antisymmetric. -/
theorem relabelLegs_alt (τ : Perm (Fin 3)) (x : Space ℚ (Fin 3)) :
    Space.relabelLegs ℚ τ (alt x) = Perm.sign τ • alt x := by
  have key : ∑ σ : Perm (Fin 3),
      Space.relabelLegs ℚ τ (((Perm.sign σ : ℤˣ) : ℤ) • Space.relabelLegs ℚ σ x) =
      ((Perm.sign τ : ℤˣ) : ℤ) •
        ∑ σ : Perm (Fin 3), ((Perm.sign σ : ℤˣ) : ℤ) • Space.relabelLegs ℚ σ x := by
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft τ)
      (fun σ => Space.relabelLegs ℚ τ (((Perm.sign σ : ℤˣ) : ℤ) • Space.relabelLegs ℚ σ x))
      (fun σ => ((Perm.sign τ : ℤˣ) : ℤ) • ((Perm.sign σ : ℤˣ) : ℤ) • Space.relabelLegs ℚ σ x)
      fun σ => ?_
    rw [map_zsmul, ← relabelLegs_mul, Equiv.coe_mulLeft, smul_smul, ← Units.val_mul,
      Perm.sign_mul, ← mul_assoc, Int.units_mul_self, one_mul]
  rw [alt_apply, map_smul, map_sum, key, Units.smul_def, smul_comm]

/-- The antisymmetrisation maps the connected part into `Λ`. -/
theorem alt_mem {x : Space ℚ (Fin 3)} (hx : x ∈ connSubmodule ℚ (Fin 3)) :
    alt x ∈ Lambda := by
  refine ⟨?_, fun τ => relabelLegs_alt τ x⟩
  rw [alt_apply]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ =>
    zsmul_mem (ConnectedSanity.relabelLegs_mem σ hx) _)

/-- The antisymmetrisation fixes the elements of `Λ`. -/
theorem alt_of_mem {u : Space ℚ (Fin 3)} (hu : u ∈ Lambda) : alt u = u := by
  have h : ∀ σ : Perm (Fin 3), ((Perm.sign σ : ℤˣ) : ℤ) • Space.relabelLegs ℚ σ u = u := fun σ => by
    rw [hu.2 σ, Units.smul_def, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      one_smul]
  rw [alt_apply, Finset.sum_congr rfl fun σ _ => h σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  norm_num [Nat.factorial]

/-- `Λ` is the image of the connected part under the antisymmetrisation: its elements are the
elements of the connected part that the antisymmetrisation fixes. -/
theorem mem_lambda_iff_alt (u : Space ℚ (Fin 3)) :
    u ∈ Lambda ↔ u ∈ connSubmodule ℚ (Fin 3) ∧ alt u = u :=
  ⟨fun h => ⟨h.1, alt_of_mem h⟩, fun h => h.2 ▸ alt_mem h.1⟩

/-- The elements of `Λ` are the elements of the connected part that change sign whenever two
legs are exchanged. -/
theorem range_val_eq_swap : Set.range Lambda.val =
    {u | u ∈ connSubmodule ℚ (Fin 3) ∧
      ∀ x y : Fin 3, x ≠ y → Space.relabelLegs ℚ (swap x y) u = -u} := by
  ext u
  rw [Set.mem_ofPred_eq, ← mem_lambda_iff_swap]
  exact ⟨fun ⟨v, hv⟩ => hv ▸ v.2, fun h => ⟨⟨u, h⟩, rfl⟩⟩

/-- The elements of `Λ` are the antisymmetrisations of the elements of the connected part. -/
theorem range_val_eq_alt : Set.range Lambda.val =
    alt '' {x | x ∈ connSubmodule ℚ (Fin 3)} := by
  ext u
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨Lambda.val v, Lambda.val_mem_conn v, alt_of_mem v.2⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨alt x, alt_mem hx⟩, rfl⟩

/-- The antisymmetrisation fixes the elements of `Λ`. -/
theorem alt_val (u : Lambda) : alt (Lambda.val u) = Lambda.val u :=
  alt_of_mem u.2

section Product

open Diagram Lambda

/-- The product of `Λ`: `x * y` is `x` inserted at a trivalent vertex of a connected graph
representing `y`, whichever vertex is taken. -/
theorem val_mul_eq_insertAt (x y : Lambda) {V : Type} [Fintype V] [DecidableEq V]
    (E : Diagram V (Fin 3)) (hE : E.Connected) (hy : Lambda.val y = E.cls ℚ) (v : V) :
    Lambda.val (x * y) = E.insertAt ℚ v (Lambda.val x) :=
  VogelRingSanity.val_mul_eq_insertAt x y E hE hy v

/-- The product of `Λ` is commutative and associative, and it is bilinear over the rationals. -/
theorem mul_comm_assoc_smul (c : ℚ) (x y z : Lambda) :
    x * y = y * x ∧ x * y * z = x * (y * z) ∧ (x + y) * z = x * z + y * z ∧
      c • x * y = c • (x * y) :=
  ⟨mul_comm x y, mul_assoc x y z, add_mul x y z, smul_mul_assoc c x y⟩

/-- The unit of the product of `Λ` is the element whose underlying class is the tripod. -/
theorem exists_val_eq_tripod_mul : ∃ e : Lambda,
    Lambda.val e = tripod.cls ℚ ∧ ∀ x : Lambda, e * x = x ∧ x * e = x :=
  ⟨1, VogelRingSanity.val_algebraMap_one ▸ congrArg Lambda.val (map_one _).symm,
    fun x => ⟨one_mul x, mul_one x⟩⟩

/-- The triangle, written out: the vertex `w` carries the leg `w` on its half-edge `0`, and its
half-edge `1` is joined to the half-edge `2` of the vertex `w + 1`. -/
theorem triangle_pair :
    triangle.pair = Equiv.swap (Sum.inl (0, 0)) (Sum.inr 0) *
      Equiv.swap (Sum.inl (1, 0)) (Sum.inr 1) * Equiv.swap (Sum.inl (2, 0)) (Sum.inr 2) *
      Equiv.swap (Sum.inl (0, 1)) (Sum.inl (1, 2)) * Equiv.swap (Sum.inl (1, 1)) (Sum.inl (2, 2)) *
      Equiv.swap (Sum.inl (2, 1)) (Sum.inl (0, 2)) :=
  VogelRingSanity.triangle_pair

/-- The triangle with a triangle in place of its vertex `0`, written out: the vertices `0`, `1`,
`2` form a triangle whose first half-edges go to the leg `0`, to the vertex `3` and to the vertex
`4`, while the vertices `3` and `4` are joined by an edge and carry the legs `1` and `2`. -/
theorem triangleSquare_pair :
    triangleSquare.pair = Equiv.swap (Sum.inl (0, 0)) (Sum.inr 0) *
      Equiv.swap (Sum.inl (3, 0)) (Sum.inr 1) * Equiv.swap (Sum.inl (4, 0)) (Sum.inr 2) *
      Equiv.swap (Sum.inl (1, 0)) (Sum.inl (3, 2)) * Equiv.swap (Sum.inl (2, 0)) (Sum.inl (4, 1)) *
      Equiv.swap (Sum.inl (0, 1)) (Sum.inl (1, 2)) * Equiv.swap (Sum.inl (1, 1)) (Sum.inl (2, 2)) *
      Equiv.swap (Sum.inl (2, 1)) (Sum.inl (0, 2)) * Equiv.swap (Sum.inl (3, 1)) (Sum.inl (4, 2)) :=
  VogelRingSanity.triangleSquare_pair

/-- A product of two elements that are not multiples of the unit: the square of an element of `Λ`
whose underlying class is that of the triangle has the class of the triangle with a triangle in
place of its vertex `0` as underlying class, and it is not zero. -/
theorem val_triangle_mul_self (x : Lambda) (hx : Lambda.val x = triangle.cls ℚ) :
    Lambda.val (x * x) = triangleSquare.cls ℚ ∧ x * x ≠ 0 := by
  rw [← sq]
  exact ⟨VogelRingSanity.val_sq_triangle_explicit triangle triangleSquare triangle_pair
    triangleSquare_pair x hx, VogelRingSanity.sq_triangle_ne_zero triangle triangle_pair x hx⟩

/-- The triangle is an element of `Λ`, and its square is computed, with nothing assumed: there is
an element of `Λ` whose underlying class is that of the triangle, and its square has the class of
the triangle with a triangle in place of its vertex `0` as underlying class and is not zero. -/
theorem exists_val_eq_triangle_mul_self :
    ∃ x : Lambda, Lambda.val x = triangle.cls ℚ ∧ Lambda.val (x * x) = triangleSquare.cls ℚ ∧
      x * x ≠ 0 := by
  obtain ⟨x, hx, -⟩ := VogelRingSanity.exists_val_eq_triangle triangle triangle_pair
  exact ⟨x, hx, val_triangle_mul_self x hx⟩

end Product

end VogelSanity

end Jacobi
