import Canon.AlgebraicTopology.FactorizationHomology.CharacterStack
import Canon.Algebra.Lie.Bialgebra.Dressing
import Canon.Lemmas.Lie.CiliatedJacobi
import Mathlib.RingTheory.PiTensorProduct

/-!
# The Fock-Rosly Poisson structure

A gluing pattern `P` of rank `n` presents a surface with a base point on its boundary as a ciliated
fat graph with one vertex and `n` edges.  A framed local system for an affine group `G` is then
the tuple of its `n` holonomies, so the functions on the framed character variety form the tensor
power `O(G)^⊗n`.  Each of the `2 n` half-edges gives an action of the Lie algebra, by
right-invariant or left-invariant fields on one factor, and a classical r-matrix turns the
cyclic order of the half-edges, cut at the cilium, into a Poisson bracket.

## Main definitions

* `GluingPattern.halfEdgeField`: the action of a half-edge.
* `GluingPattern.ciliatedTensor`: the tensor of a pair of half-edges.
* `GluingPattern.fockRoslyBracket`: the Fock-Rosly Poisson structure.
-/

noncomputable section

universe u

open TensorProduct HopfAlgebra

namespace GluingPattern

variable {R : Type u} [CommRing R] {n : ℕ}

/-- An endomorphism of `H`, acting on the factor `i` of the tensor power of `H`. -/
def factorMap {H : Type*} [CommRing H] [Algebra R H] (i : Fin n) :
    Module.End R H →ₗ[R] Module.End R (⨂[R] _ : Fin n, H) :=
  (PiTensorProduct.mapMultilinear R (fun _ : Fin n => H) (fun _ : Fin n => H)).toLinearMap
    (fun _ => LinearMap.id) i

variable (G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ)

/-- The action of the half-edge `p` of `P`: at the first foot of the handle `i` it is minus the
right-invariant field on the factor `i`, the derivative of `g ↦ exp (-s x) * g`; at the second
foot it is the left-invariant field, the derivative of `g ↦ g * exp (s x)`. -/
def halfEdgeField (P : GluingPattern n) (p : Fin (2 * n)) :
    TangentLieAlgebra R G →ₗ[R] Module.End R (⨂[R] _ : Fin n, FunctionAlgebra R G) :=
  Sum.elim (fun i => -(factorMap i ∘ₗ rightInvariantField G))
    (fun i => factorMap i ∘ₗ leftInvariantField G) (P.foot.symm p)

variable [Invertible (2 : R)]

/-- The tensor of the pair of half-edges `(p, q)`: `r²¹` if `p` comes before `q` after the cilium,
`-r` if it comes after, and minus the antisymmetric part of `r` if they are equal. -/
def ciliatedTensor {L : Type*} [AddCommGroup L] [Module R L] (r : L ⊗[R] L) (p q : Fin (2 * n)) :
    L ⊗[R] L :=
  if p < q then TensorProduct.comm R L L r else if q < p then -r else -TensorProduct.antisymmPart r

section Proofs

omit [Invertible (2 : R)]

variable {H : Type*} [CommRing H] [Algebra R H]

theorem factorMap_tprod (i : Fin n) (T : Module.End R H) (x : Fin n → H) :
    factorMap i T (PiTensorProduct.tprod R x) =
      PiTensorProduct.tprod R (Function.update x i (T (x i))) := by
  simp only [factorMap, MultilinearMap.toLinearMap_apply, PiTensorProduct.mapMultilinear_apply,
    PiTensorProduct.map_tprod]
  congr 1
  ext j
  rcases eq_or_ne j i with rfl | h <;> simp [*]

theorem factorMap_mul (i : Fin n) (T : Module.End R H)
    (hT : ∀ a b, T (a * b) = a * T b + T a * b) (f g : ⨂[R] _ : Fin n, H) :
    factorMap i T (f * g) = f * factorMap i T g + factorMap i T f * g := by
  induction f using PiTensorProduct.induction_on with
  | add f f' hf hf' => simp only [add_mul, map_add, hf, hf']; abel
  | smul_tprod r x =>
    induction g using PiTensorProduct.induction_on with
    | add f f' hf hf' => simp only [mul_add, map_add, hf, hf']; abel
    | smul_tprod s y =>
      simp only [smul_mul_smul_comm, map_smul, factorMap_tprod, PiTensorProduct.tprod_mul_tprod,
        ← smul_add]
      congr 1
      rw [Pi.mul_apply, hT, MultilinearMap.map_update_add]
      congr 1 <;> congr 1 <;> ext j <;> rcases eq_or_ne j i with rfl | h <;> simp [*]

theorem factorMap_factorMap (i : Fin n) (S T : Module.End R H) (f : ⨂[R] _ : Fin n, H) :
    factorMap i S (factorMap i T f) = factorMap i (S ∘ₗ T) f := by
  induction f using PiTensorProduct.induction_on with
  | add f f' hf hf' => simp only [map_add, hf, hf']
  | smul_tprod r x => simp [factorMap_tprod]

theorem factorMap_comm {i j : Fin n} (h : i ≠ j) (S T : Module.End R H)
    (f : ⨂[R] _ : Fin n, H) :
    factorMap i S (factorMap j T f) = factorMap j T (factorMap i S f) := by
  induction f using PiTensorProduct.induction_on with
  | add f f' hf hf' => simp only [map_add, hf, hf']
  | smul_tprod r x => simp [factorMap_tprod, h, h.symm, Function.update_comm h]

/-- The bivector of two actions on one factor acts on that factor alone. -/
theorem bivectorBracket_factorMap_tprod {L : Type*} [AddCommGroup L] [Module R L] (i : Fin n)
    (u : L →ₗ[R] Module.End R H) (s : L ⊗[R] L) (x y : Fin n → H) :
    LieAlgebra.bivectorBracket (factorMap i ∘ₗ u) (factorMap i ∘ₗ u) s (PiTensorProduct.tprod R x)
        (PiTensorProduct.tprod R y) =
      PiTensorProduct.tprod R
        (Function.update (x * y) i (LieAlgebra.bivectorBracket u u s (x i) (y i))) := by
  induction s using TensorProduct.induction_on with
  | zero => simp [MultilinearMap.map_update_zero]
  | tmul a b =>
    simp only [LieAlgebra.bivectorBracket_tmul, LinearMap.comp_apply, factorMap_tprod,
      PiTensorProduct.tprod_mul_tprod]
    congr 1
    ext j
    rcases eq_or_ne j i with rfl | h <;> simp [*]
  | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs',
      MultilinearMap.map_update_add]

variable {G} (P : GluingPattern n)

/-- The fields of the half-edges are derivations. -/
theorem halfEdgeField_mul (p : Fin (2 * n)) (X : TangentLieAlgebra R G)
    (f g : ⨂[R] _ : Fin n, FunctionAlgebra R G) :
    halfEdgeField G P p X (f * g) =
      f * halfEdgeField G P p X g + halfEdgeField G P p X f * g := by
  obtain ⟨x, rfl⟩ := P.foot.surjective p
  cases x with
  | inl i =>
    simp only [halfEdgeField, Equiv.symm_apply_apply, Sum.elim_inl, LinearMap.neg_apply,
      LinearMap.comp_apply, factorMap_mul i _ (rightInvariantField_mul G X)]
    ring
  | inr i =>
    simp only [halfEdgeField, Equiv.symm_apply_apply, Sum.elim_inr, LinearMap.comp_apply,
      factorMap_mul i _ (leftInvariantField_mul G X)]

/-- The fields of the half-edges are commuting representations of the Lie algebra. -/
theorem halfEdgeField_lie (p q : Fin (2 * n)) (X Y : TangentLieAlgebra R G)
    (f : ⨂[R] _ : Fin n, FunctionAlgebra R G) :
    halfEdgeField G P p X (halfEdgeField G P q Y f) -
        halfEdgeField G P q Y (halfEdgeField G P p X f) =
      if p = q then halfEdgeField G P p ⁅X, Y⁆ f else 0 := by
  obtain ⟨x, rfl⟩ := P.foot.surjective p
  obtain ⟨y, rfl⟩ := P.foot.surjective q
  simp only [halfEdgeField, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq]
  have hRL : rightInvariantField G X ∘ₗ leftInvariantField G Y =
      leftInvariantField G Y ∘ₗ rightInvariantField G X :=
    LinearMap.ext fun a => rightInvariantField_leftInvariantField X Y a
  have hLR : leftInvariantField G X ∘ₗ rightInvariantField G Y =
      rightInvariantField G Y ∘ₗ leftInvariantField G X :=
    LinearMap.ext fun a => (rightInvariantField_leftInvariantField Y X a).symm
  rcases x with i | i <;> rcases y with j | j <;> rcases eq_or_ne i j with rfl | h
  all_goals simp only [Sum.elim_inl, Sum.elim_inr, LinearMap.neg_apply, LinearMap.comp_apply,
    map_neg, neg_neg, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_true, if_false]
  all_goals try simp only [factorMap_factorMap, hRL, hLR]
  all_goals try rw [factorMap_comm h]
  all_goals try simp [h]
  all_goals try exact sub_self _
  · rw [← LinearMap.sub_apply, ← map_sub, ← LinearMap.neg_apply, ← map_neg]
    congr 2
    ext a
    simp [rightInvariantField_lie]
  · rw [← LinearMap.sub_apply, ← map_sub]
    congr 2
    ext a
    simp [leftInvariantField_lie]

end Proofs

variable {G}

section Jacobi

/-- The flip negates the antisymmetric part. -/
theorem comm_antisymmPart_eq_neg {L : Type*} [AddCommGroup L] [Module R L] (r : L ⊗[R] L) :
    TensorProduct.comm R L L (TensorProduct.antisymmPart r) = -TensorProduct.antisymmPart r := by
  rw [TensorProduct.antisymmPart, map_smul, map_sub, TensorProduct.comm_comm, ← smul_neg, neg_sub]

/-- The flip fixes the symmetric part. -/
theorem comm_symmPart_eq_self {L : Type*} [AddCommGroup L] [Module R L] (r : L ⊗[R] L) :
    TensorProduct.comm R L L (TensorProduct.symmPart r) = TensorProduct.symmPart r := by
  rw [TensorProduct.symmPart, map_smul, map_add, TensorProduct.comm_comm, add_comm]

/-- The tensor of a pair is `-t + c`, `-t - c` or `-t`, by the order of the pair. -/
theorem ciliatedTensor_eq {L : Type*} [AddCommGroup L] [Module R L] (r : L ⊗[R] L)
    (p q : Fin (2 * n)) :
    ciliatedTensor r p q = -TensorProduct.antisymmPart r +
      LieAlgebra.orderSign R p q • TensorProduct.symmPart r := by
  simp only [ciliatedTensor, LieAlgebra.orderSign, TensorProduct.antisymmPart,
    TensorProduct.symmPart]
  split_ifs
  all_goals match_scalars <;> simp [← neg_add, invOf_two_add_invOf_two]

/-- The tensors of the two orders of a pair. -/
theorem comm_ciliatedTensor {L : Type*} [AddCommGroup L] [Module R L] (r : L ⊗[R] L)
    (p q : Fin (2 * n)) :
    TensorProduct.comm R L L (ciliatedTensor r p q) = -ciliatedTensor r q p := by
  rw [ciliatedTensor_eq, ciliatedTensor_eq, map_add, map_neg, map_smul, comm_antisymmPart_eq_neg,
    comm_symmPart_eq_self, LieAlgebra.orderSign_swap, neg_add, neg_smul]

variable (P : GluingPattern n) (r : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G)

omit [Invertible (2 : R)] in
/-- The trivector value changes sign with its three actions. -/
theorem trivectorValue_neg {L : Type*} [AddCommGroup L] [Module R L] {B : Type*} [CommRing B]
    [Algebra R B] (u : L →ₗ[R] B →ₗ[R] B) (f g h : B) (X : L ⊗[R] (L ⊗[R] L)) :
    LieAlgebra.trivectorValue (-u) (-u) (-u) f g h X =
      -LieAlgebra.trivectorValue u u u f g h X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X Y hX hY => simp only [map_add, hX, hY, neg_add]
  | tmul x yz =>
    induction yz using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz, neg_add]
    | tmul y z => simp

omit [Invertible (2 : R)] in
/-- Equal bivectors on `H` stay equal on one factor of the tensor power. -/
theorem bivectorBracket_factorMap_congr {H : Type*} [CommRing H] [Algebra R H] {L : Type*}
    [AddCommGroup L] [Module R L] (i : Fin n) {u w : L →ₗ[R] Module.End R H} {c : L ⊗[R] L}
    (hc : LieAlgebra.bivectorBracket u u c = LieAlgebra.bivectorBracket w w c) :
    LieAlgebra.bivectorBracket (factorMap i ∘ₗ u) (factorMap i ∘ₗ u) c =
      LieAlgebra.bivectorBracket (factorMap i ∘ₗ w) (factorMap i ∘ₗ w) c := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  refine PiTensorProduct.ext (MultilinearMap.ext fun y => ?_)
  simp only [LinearMap.compMultilinearMap_apply, bivectorBracket_factorMap_tprod, hc]

omit [Invertible (2 : R)] in
/-- On one factor the trivectors of an invariant symmetric tensor agree in the two actions. -/
theorem trivectorValue_factorMap {c : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G}
    (hcs : TensorProduct.comm R _ _ c = c)
    (hc : LieAlgebra.bivectorBracket (rightInvariantField G) (rightInvariantField G) c =
      LieAlgebra.bivectorBracket (leftInvariantField G) (leftInvariantField G) c)
    (i : Fin n) (f g h : ⨂[R] _ : Fin n, FunctionAlgebra R G) :
    LieAlgebra.trivectorValue (factorMap i ∘ₗ rightInvariantField G)
        (factorMap i ∘ₗ rightInvariantField G) (factorMap i ∘ₗ rightInvariantField G) f g h
        (LieAlgebra.cartanTrivector R c) =
      LieAlgebra.trivectorValue (factorMap i ∘ₗ leftInvariantField G)
        (factorMap i ∘ₗ leftInvariantField G) (factorMap i ∘ₗ leftInvariantField G) f g h
        (LieAlgebra.cartanTrivector R c) := by
  refine LieAlgebra.trivectorValue_cartanTrivector_eq ?_ ?_ ?_ hcs
    (bivectorBracket_factorMap_congr i hc) f g h
  · intro X Y a
    simp only [LinearMap.comp_apply, factorMap_factorMap, ← LinearMap.sub_apply, ← map_sub]
    congr 2
    exact LinearMap.ext fun b => rightInvariantField_lie X Y b
  · intro X Y a
    simp only [LinearMap.comp_apply, factorMap_factorMap, ← LinearMap.sub_apply, ← map_sub]
    congr 2
    exact LinearMap.ext fun b => leftInvariantField_lie X Y b
  · intro X Y a
    simp only [LinearMap.comp_apply, factorMap_factorMap]
    congr 2
    exact LinearMap.ext fun b => rightInvariantField_leftInvariantField X Y b

omit [Invertible (2 : R)] in
/-- The trivectors of an invariant symmetric tensor cancel on the two feet of a handle. -/
theorem sum_trivectorValue_halfEdgeField {c : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G}
    (hcs : TensorProduct.comm R _ _ c = c)
    (hc : LieAlgebra.bivectorBracket (rightInvariantField G) (rightInvariantField G) c =
      LieAlgebra.bivectorBracket (leftInvariantField G) (leftInvariantField G) c)
    (f g h : ⨂[R] _ : Fin n, FunctionAlgebra R G) :
    ∑ p, LieAlgebra.trivectorValue (halfEdgeField G P p) (halfEdgeField G P p)
      (halfEdgeField G P p) f g h (LieAlgebra.cartanTrivector R c) = 0 := by
  rw [← P.foot.sum_comp, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [halfEdgeField, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  rw [trivectorValue_neg, trivectorValue_factorMap hcs hc, neg_add_cancel]

/-- The bracket satisfies the Jacobi identity. -/
theorem fockRoslyBracket_jacobi (hr : LieAlgebra.IsClassicalYangBaxter R r)
    (hc : LieAlgebra.IsInvariantPairing R (r + TensorProduct.comm R _ _ r))
    (hG : IsAdInvariant G (r + TensorProduct.comm R _ _ r))
    (f g h : ⨂[R] _ : Fin n, FunctionAlgebra R G) :
    LieAlgebra.halfEdgeBracket (halfEdgeField G P) (ciliatedTensor r) f
        (LieAlgebra.halfEdgeBracket (halfEdgeField G P) (ciliatedTensor r) g h) =
      LieAlgebra.halfEdgeBracket (halfEdgeField G P) (ciliatedTensor r)
          (LieAlgebra.halfEdgeBracket (halfEdgeField G P) (ciliatedTensor r) f g) h +
        LieAlgebra.halfEdgeBracket (halfEdgeField G P) (ciliatedTensor r) g
          (LieAlgebra.halfEdgeBracket (halfEdgeField G P) (ciliatedTensor r) f h) := by
  set t := TensorProduct.antisymmPart r with htdef
  set c := TensorProduct.symmPart r with hcdef
  have ht : TensorProduct.comm R _ _ (-t) = -(-t) := by
    rw [map_neg, htdef, comm_antisymmPart_eq_neg]
  have hinv : ∀ X : TangentLieAlgebra R G, ⁅X, c⁆ = 0 := fun X => by
    rw [hcdef, TensorProduct.symmPart, lie_smul, hc.2.1, smul_zero]
  have hbiv : LieAlgebra.bivectorBracket (rightInvariantField G) (rightInvariantField G) c =
      LieAlgebra.bivectorBracket (leftInvariantField G) (leftInvariantField G) c := by
    refine LinearMap.ext₂ fun a b => ?_
    have e : ∀ (u : TangentLieAlgebra R G →ₗ[R] FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G)
        (s : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G),
        LieAlgebra.bivectorBracket u u s a b =
          TensorProduct.lift ((LinearMap.mul R _).compl₁₂ (u.flip a) (u.flip b)) s := by
      intro u s
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs']
      | tmul x y => simp
    rw [e, e, hcdef, TensorProduct.symmPart, map_smul, map_smul, hG a b]
  have hrc : t + c = r := by
    simp only [htdef, hcdef, TensorProduct.antisymmPart, TensorProduct.symmPart]
    match_scalars <;> simp
  have hcyb : LieAlgebra.IsClassicalYangBaxter R (-t + c) := by
    have hneg : LieAlgebra.classicalYangBaxter R (-t) = LieAlgebra.classicalYangBaxter R t := by
      simp [LieAlgebra.classicalYangBaxter, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    have h1 := LieAlgebra.yangBaxterTriple_add_smul hinv
      (show TensorProduct.comm R _ _ t = -t from comm_antisymmPart_eq_neg r) 1 1 1
    have h2 := LieAlgebra.yangBaxterTriple_add_smul hinv ht 1 1 1
    rw [one_smul, ← LieAlgebra.classicalYangBaxter_eq_triple, hrc, hr] at h1
    rw [one_smul, ← LieAlgebra.classicalYangBaxter_eq_triple, hneg, ← h1] at h2
    exact h2
  have hK : ciliatedTensor r = fun p q : Fin (2 * n) => -t + LieAlgebra.orderSign R p q • c :=
    funext₂ fun p q => ciliatedTensor_eq r p q
  have hJ := LieAlgebra.halfEdgeBracket_ordered_jacobiator (α := halfEdgeField G P) ht
    (comm_symmPart_eq_self r) hinv hcyb (halfEdgeField_mul P) (halfEdgeField_lie P) f g h
  simp only at hJ
  rw [sum_trivectorValue_halfEdgeField P (comm_symmPart_eq_self r) hbiv, neg_zero, ← hK] at hJ
  have hswap := LieAlgebra.halfEdgeBracket_swap (α := halfEdgeField G P)
    (K := ciliatedTensor r) (comm_ciliatedTensor r)
  have h3 : LieAlgebra.halfEdgeBracket (halfEdgeField G P) (ciliatedTensor r) g
      (LieAlgebra.halfEdgeBracket (halfEdgeField G P) (ciliatedTensor r) h f) =
      -LieAlgebra.halfEdgeBracket (halfEdgeField G P) (ciliatedTensor r) g
        (LieAlgebra.halfEdgeBracket (halfEdgeField G P) (ciliatedTensor r) f h) := by
    rw [hswap h f, map_neg]
  rw [h3, hswap h] at hJ
  linear_combination hJ

end Jacobi

/-- The Fock-Rosly Poisson structure of a gluing pattern `P` and a classical r-matrix `r`: on
`O(G)^⊗n`, the functions on the framed character variety of the surface of `P`, it is
`{f, g} = ∑ (p, q), K_pq (α_p f, α_q g)` over pairs of half-edges, with the fields
`α = halfEdgeField` and the tensors `K = ciliatedTensor r`.

See more: ganev-jordan-safronov p.3
See more: ganev-jordan-safronov p.39; ganev-jordan-safronov p.3, p.12
Convention: `S = Σ(P)` with `p` at the marked interval, so `Ch^fr_G(S) = G^n`, as `π₁(S, p)` is free on the handles. `G` is any affine group over a ring with `2` invertible; the form is given by its tensor `r + r²¹`. Signs: the boundary holonomy of the annulus is a moment map for `r`. -/
def fockRoslyBracket (P : GluingPattern n)
    (r : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G)
    (hr : LieAlgebra.IsClassicalYangBaxter R r)
    (hc : LieAlgebra.IsInvariantPairing R (r + TensorProduct.comm R _ _ r))
    (hG : IsAdInvariant G (r + TensorProduct.comm R _ _ r)) :
    PoissonAlgebra R (⨂[R] _ : Fin n, FunctionAlgebra R G) where
  bracket := LieAlgebra.halfEdgeBracket (halfEdgeField G P) (ciliatedTensor r)
  bracket_self f := by
    have hK := LieAlgebra.halfEdgeBracket_swap (α := halfEdgeField G P)
      (K := ciliatedTensor r) (comm_ciliatedTensor r) f f
    refine (smul_eq_zero_iff_eq (isUnit_of_invertible (2 : R)).unit).1 ?_
    rw [Units.smul_def, IsUnit.unit_spec, two_smul]
    nth_rw 2 [hK]
    exact add_neg_cancel _
  leibniz := LieAlgebra.halfEdgeBracket_leibniz (halfEdgeField_mul P)
  jacobi := fockRoslyBracket_jacobi P r hr hc hG

end GluingPattern
