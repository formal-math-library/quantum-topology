import Canon.AlgebraicTopology.FactorizationHomology.FockRosly
import Canon.Lemmas.Lie.LogTorus
import Canon.Lemmas.Lie.GeneralLinearTwoExample
import Canon.Algebra.Lie.Bialgebra.MomentMap.Sanity
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# Tests for the Fock-Rosly Poisson structure

* The algebra: its points are the representations of the free group on the handles.
* The choice of pattern: the pair of pants has a nested and an unlinked pattern, and sliding the
  handle is an isomorphism of their Poisson algebras.  In the unlinked pattern the product of the
  holonomies, the boundary through `p`, is a moment map for simultaneous conjugation.
* The annulus: the bracket on `O(G)` is the one for which the identity map, the holonomy around
  the boundary, is a multiplicative moment map for conjugation and the given r-matrix.
* Two unlinked handles: the cross bracket is the fusion term, the conjugation fields paired by the
  flipped r-matrix.  Two linked handles: the four pairs of feet.
* The change of framing: the bracket is covariant up to the cobracket of the r-matrix.
* `GL₂` with its standard r-matrix: on the annulus the two off-diagonal entries of the holonomy
  `!![a, b; c, d]` have the bracket `{b, c} = (a - d) d`; between two unlinked handles they have
  a bracket that tells `r²¹` from `r`.
* The multiplicative group: the bracket of the two holonomies of the punctured torus is
  `2 s x y` for `r = s • x ⊗ x`, it does not vanish, and that of unlinked handles does.
-/

noncomputable section

universe u

open TensorProduct HopfAlgebra

namespace GluingPattern.FockRoslySanity

variable {R : Type u} [CommRing R] {G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ} {n : ℕ}

section Points

variable (G)

section Values

variable (A : Type u) [CommRing A] [Algebra R A]

/-- The points of the algebra of a pattern of rank `n` with values in `A` are the homomorphisms to
`G(A)` from the free group on the handles: the framed local systems on the surface. -/
theorem exists_unique_algHom
    (ρ : FreeGroup (Fin n) →* WithConv (FunctionAlgebra R G →ₐ[R] A)) :
    ∃! φ : (⨂[R] _ : Fin n, FunctionAlgebra R G) →ₐ[R] A,
      ∀ i, φ.comp (PiTensorProduct.singleAlgHom i) = (ρ (FreeGroup.of i)).ofConv := by
  let m : MultilinearMap R (fun _ : Fin n => FunctionAlgebra R G) A :=
    (MultilinearMap.mkPiAlgebra R (Fin n) A).compLinearMap
      fun i => (ρ (FreeGroup.of i)).ofConv.toLinearMap
  have hm : ∀ (i : Fin n) (a : FunctionAlgebra R G),
      PiTensorProduct.lift m (PiTensorProduct.tprod R (Pi.mulSingle i a)) =
        (ρ (FreeGroup.of i)).ofConv a := by
    intro i a
    rw [PiTensorProduct.lift.tprod]
    simp only [m, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  refine ⟨PiTensorProduct.liftAlgHom m (by simp [m]) (fun x y => by
    simp [m, Finset.prod_mul_distrib]), fun i => AlgHom.ext fun a => hm i a, fun φ hφ => ?_⟩
  refine PiTensorProduct.algHom_ext fun i => ?_
  rw [hφ i]
  exact AlgHom.ext fun a => (hm i a).symm

end Values

/-- Every point of the algebra over `R` comes from one homomorphism of the free group. -/
theorem exists_unique_monoidHom (φ : (⨂[R] _ : Fin n, FunctionAlgebra R G) →ₐ[R] R) :
    ∃! ρ : FreeGroup (Fin n) →* WithConv (FunctionAlgebra R G →ₐ[R] R),
      ∀ i, φ.comp (PiTensorProduct.singleAlgHom i) = (ρ (FreeGroup.of i)).ofConv := by
  refine ⟨FreeGroup.lift fun i => WithConv.toConv (φ.comp
      (PiTensorProduct.singleAlgHom (A := fun _ : Fin n => FunctionAlgebra R G) i)),
    fun i => by simp, fun ρ hρ => FreeGroup.ext_hom _ _ fun i => ?_⟩
  simp only [FreeGroup.lift_apply_of, hρ i]

end Points

/-- A derivation of `H`, acting on one factor, kills the other factors. -/
theorem factorMap_single {H : Type*} [CommRing H] [Algebra R H] (i j : Fin n) (T : Module.End R H)
    (hT : T 1 = 0) (a : H) :
    factorMap i T (PiTensorProduct.singleAlgHom (A := fun _ : Fin n => H) j a) =
      if i = j then PiTensorProduct.singleAlgHom (A := fun _ : Fin n => H) j (T a) else 0 := by
  simp only [PiTensorProduct.singleAlgHom_apply, factorMap_tprod]
  rcases eq_or_ne i j with rfl | h
  · simp [Pi.mulSingle]
  · rw [if_neg h]
    simp [Pi.mulSingle, h, hT, MultilinearMap.map_update_zero]

/-- An invariant field of a constant vanishes. -/
theorem rightInvariantField_one (X : TangentLieAlgebra R G) : rightInvariantField G X 1 = 0 := by
  simpa using rightInvariantField_mul G X 1 1

/-- An invariant field of a constant vanishes. -/
theorem leftInvariantField_one (X : TangentLieAlgebra R G) : leftInvariantField G X 1 = 0 := by
  simpa using leftInvariantField_mul G X 1 1

/-- The value of a half-edge field on the function of one holonomy. -/
theorem halfEdgeField_single (P : GluingPattern n) (s : Fin n ⊕ Fin n) (j : Fin n)
    (X : TangentLieAlgebra R G) (a : FunctionAlgebra R G) :
    halfEdgeField G P (P.foot s) X
        (PiTensorProduct.singleAlgHom (A := fun _ : Fin n => FunctionAlgebra R G) j a) =
      Sum.elim
        (fun i => if i = j then -PiTensorProduct.singleAlgHom
          (A := fun _ : Fin n => FunctionAlgebra R G) j (rightInvariantField G X a) else 0)
        (fun i => if i = j then PiTensorProduct.singleAlgHom
          (A := fun _ : Fin n => FunctionAlgebra R G) j (leftInvariantField G X a) else 0) s := by
  cases s with
  | inl i =>
    simp only [halfEdgeField, Equiv.symm_apply_apply, Sum.elim_inl, LinearMap.neg_apply,
      LinearMap.comp_apply, factorMap_single i j _ (rightInvariantField_one X)]
    split_ifs <;> simp
  | inr i =>
    simp only [halfEdgeField, Equiv.symm_apply_apply, Sum.elim_inr, LinearMap.comp_apply,
      factorMap_single i j _ (leftInvariantField_one X)]

variable [Invertible (2 : R)]
  {r : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G}
  (hr : LieAlgebra.IsClassicalYangBaxter R r)
  (hc : LieAlgebra.IsInvariantPairing R (r + TensorProduct.comm R _ _ r))
  (hG : IsAdInvariant G (r + TensorProduct.comm R _ _ r))

/-- The holonomy of the handle `i`, on functions. -/
abbrev hol (i : Fin n) : FunctionAlgebra R G →ₐ[R] ⨂[R] _ : Fin n, FunctionAlgebra R G :=
  PiTensorProduct.singleAlgHom (A := fun _ : Fin n => FunctionAlgebra R G) i

/-- The product of two families of functions, over a tensor. -/
abbrev pairing {B : Type*} [CommRing B] [Algebra R B] (a b : TangentLieAlgebra R G →ₗ[R] B) :
    TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G →ₗ[R] B :=
  TensorProduct.lift ((LinearMap.mul R B).compl₁₂ a b)

/-- The field of a map `φ` at a function. -/
abbrev fieldAt {B : Type*} [CommRing B] [Algebra R B] (φ : FunctionAlgebra R G →ₐ[R] B)
    (w : TangentLieAlgebra R G →ₗ[R] FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G)
    (f : FunctionAlgebra R G) : TangentLieAlgebra R G →ₗ[R] B :=
  φ.toLinearMap ∘ₗ w.flip f

/-- The product of two invariant fields of two holonomies, over a tensor. -/
abbrev pair (i j : Fin n)
    (u w : TangentLieAlgebra R G →ₗ[R] FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G)
    (f g : FunctionAlgebra R G) :
    TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G →ₗ[R]
      ⨂[R] _ : Fin n, FunctionAlgebra R G :=
  pairing (fieldAt (hol i) u f) (fieldAt (hol j) w g)

/-- The bracket of two holonomy functions, as a sum over the feet of their handles. -/
theorem bracket_hol (P : GluingPattern n) (i j : Fin n) (f g : FunctionAlgebra R G) :
    (P.fockRoslyBracket r hr hc hG).bracket (hol i f) (hol j g) =
      pair i j (rightInvariantField G) (rightInvariantField G) f g
          (ciliatedTensor r (P.foot (.inl i)) (P.foot (.inl j))) -
        pair i j (rightInvariantField G) (leftInvariantField G) f g
          (ciliatedTensor r (P.foot (.inl i)) (P.foot (.inr j))) -
        pair i j (leftInvariantField G) (rightInvariantField G) f g
          (ciliatedTensor r (P.foot (.inr i)) (P.foot (.inl j))) +
        pair i j (leftInvariantField G) (leftInvariantField G) f g
          (ciliatedTensor r (P.foot (.inr i)) (P.foot (.inr j))) := by
  change LieAlgebra.halfEdgeBracket (halfEdgeField G P) (ciliatedTensor r) _ _ = _
  rw [LieAlgebra.halfEdgeBracket_apply, ← P.foot.sum_comp]
  have key : ∀ (a b : Fin n ⊕ Fin n) (s : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G),
      LieAlgebra.bivectorBracket (halfEdgeField G P (P.foot a)) (halfEdgeField G P (P.foot b)) s
          (hol i f) (hol j g) =
        Sum.elim
          (fun k => if k = i then Sum.elim
            (fun l => if l = j then
              pair i j (rightInvariantField G) (rightInvariantField G) f g s else 0)
            (fun l => if l = j then
              -pair i j (rightInvariantField G) (leftInvariantField G) f g s else 0) b else 0)
          (fun k => if k = i then Sum.elim
            (fun l => if l = j then
              -pair i j (leftInvariantField G) (rightInvariantField G) f g s else 0)
            (fun l => if l = j then
              pair i j (leftInvariantField G) (leftInvariantField G) f g s else 0) b else 0) a := by
    intro a b s
    induction s using TensorProduct.induction_on with
    | zero => rcases a with k | k <;> rcases b with l | l <;> simp
    | add s t hs ht =>
      simp only [map_add, LinearMap.add_apply, hs, ht]
      rcases a with k | k <;> rcases b with l | l <;>
        simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> simp [add_comm]
    | tmul x y =>
      rw [LieAlgebra.bivectorBracket_tmul, halfEdgeField_single, halfEdgeField_single]
      rcases a with k | k <;> rcases b with l | l <;>
        simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> simp
  simp only [← P.foot.sum_comp (fun q => LieAlgebra.bivectorBracket (halfEdgeField G P _)
    (halfEdgeField G P q) _ _ _), key, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  abel

/-- In two handles in a row, the feet of the first come before those of the second. -/
theorem foot_lt :
    ∀ a b : Fin 2 ⊕ Fin 2, (a = .inl 0 ∨ a = .inr 0) → (b = .inl 1 ∨ b = .inr 1) →
      (annulus.sum annulus).foot a < (annulus.sum annulus).foot b := by decide

/-- Two handles in a row, unlinked: the cross bracket is the fusion term, the conjugation fields
paired by the flipped r-matrix. -/
theorem bracket_unlinked (f g : FunctionAlgebra R G) :
    ((annulus.sum annulus).fockRoslyBracket r hr hc hG).bracket (hol 0 f) (hol 1 g) =
      pair 0 1 (rightInvariantField G - leftInvariantField G)
        (rightInvariantField G - leftInvariantField G) f g (TensorProduct.comm R _ _ r) := by
  rw [bracket_hol]
  have h := foot_lt
  simp only [ciliatedTensor, h _ _ (.inl rfl) (.inl rfl), h _ _ (.inl rfl) (.inr rfl),
    h _ _ (.inr rfl) (.inl rfl), h _ _ (.inr rfl) (.inr rfl), if_true]
  generalize TensorProduct.comm R _ _ r = s
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, ← hs, ← ht]; abel
  | tmul x y =>
    simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
      LinearMap.flip_apply, LinearMap.mul_apply', AlgHom.toLinearMap_apply, LinearMap.sub_apply,
      map_sub]
    ring

/-- The punctured torus: of the four pairs of feet, one is in the opposite order, and it alone
carries `-r`. -/
theorem bracket_puncturedTorus (f g : FunctionAlgebra R G) :
    (puncturedTorus.fockRoslyBracket r hr hc hG).bracket (hol 0 f) (hol 1 g) =
      pair 0 1 (rightInvariantField G) (rightInvariantField G) f g (TensorProduct.comm R _ _ r) -
        pair 0 1 (rightInvariantField G) (leftInvariantField G) f g (TensorProduct.comm R _ _ r) +
        pair 0 1 (leftInvariantField G) (rightInvariantField G) f g r +
        pair 0 1 (leftInvariantField G) (leftInvariantField G) f g
          (TensorProduct.comm R _ _ r) := by
  rw [bracket_hol]
  have h₁ : puncturedTorus.foot (.inl 0) < puncturedTorus.foot (.inl 1) := by decide
  have h₂ : puncturedTorus.foot (.inl 0) < puncturedTorus.foot (.inr 1) := by decide
  have h₃ : puncturedTorus.foot (.inl 1) < puncturedTorus.foot (.inr 0) := by decide
  have h₄ : puncturedTorus.foot (.inr 0) < puncturedTorus.foot (.inr 1) := by decide
  simp only [ciliatedTensor, h₁, h₂, h₃, h₄, lt_asymm h₃, if_true, if_false, map_neg,
    sub_neg_eq_add]

/-- The annulus: on the functions of the one holonomy, which is the holonomy around the boundary
through `p`, the bracket is the one for which the identity map is a multiplicative moment map for
conjugation and `r`. -/
theorem annulus_moment (π : FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G →ₗ[R]
      FunctionAlgebra R G)
    (hπ : ∀ f g, hol (0 : Fin 1) (π f g) =
      (annulus.fockRoslyBracket r hr hc hG).bracket (hol 0 f) (hol 0 g))
    (ρ : FunctionAlgebra R G →ₐ[R] FunctionAlgebra R G ⊗[R] FunctionAlgebra R G)
    (hρ : ρ.toLinearMap = conjCoaction) :
    IsMomentMapOfTensor ρ π r (AlgHom.id R _) := by
  have hconj : coactionField conjCoaction ∘ₗ TangentLieAlgebra.toDual R G =
      rightInvariantField G - leftInvariantField G :=
    LinearMap.ext₂ fun X g => MomentMapSanity.coactionField_conjCoaction X g
  refine ⟨by rw [AlgHom.toLinearMap_id, LinearMap.comp_id, LinearMap.lTensor_id,
    LinearMap.id_comp, hρ], fun h f => ?_⟩
  have hinj : Function.Injective (hol (R := R) (G := G) (0 : Fin 1)) := fun a b hab => by
    simpa [PiTensorProduct.singleAlgHom_apply] using
      congrArg (PiTensorProduct.subsingletonEquiv (0 : Fin 1)) hab
  apply hinj
  rw [AlgHom.toLinearMap_id, LinearMap.id_comp, LinearMap.id_comp, hρ, hconj, AlgHom.id_apply, hπ,
    bracket_hol]
  have h01 : annulus.foot (.inl 0) < annulus.foot (.inr 0) := annulus.lt 0
  simp only [ciliatedTensor, lt_irrefl, h01, lt_asymm h01, if_true, if_false,
    TensorProduct.antisymmPart]
  have hsym := hG h f
  have hsym' : pair (0 : Fin 1) 0 (rightInvariantField G) (rightInvariantField G) h f
        (r + TensorProduct.comm R _ _ r) =
      pair (0 : Fin 1) 0 (leftInvariantField G) (leftInvariantField G) h f
        (r + TensorProduct.comm R _ _ r) := by
    have e : ∀ (u : TangentLieAlgebra R G →ₗ[R] FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G)
        (s : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G),
        pair (0 : Fin 1) 0 u u h f s = hol 0 (TensorProduct.lift
          ((LinearMap.mul R _).compl₁₂ (u.flip h) (u.flip f)) s) := by
      intro u s
      induction s using TensorProduct.induction_on with
      | zero => simp [-PiTensorProduct.singleAlgHom_apply]
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul x y => simp [-PiTensorProduct.singleAlgHom_apply]
    rw [e, e, hsym]
  have key : ∀ s : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G,
      pair (0 : Fin 1) 0 (rightInvariantField G) (rightInvariantField G) h f
            (-((⅟2 : R) • (s - TensorProduct.comm R _ _ s))) -
          pair (0 : Fin 1) 0 (rightInvariantField G) (leftInvariantField G) h f
            (TensorProduct.comm R _ _ s) -
          pair (0 : Fin 1) 0 (leftInvariantField G) (rightInvariantField G) h f (-s) +
          pair (0 : Fin 1) 0 (leftInvariantField G) (leftInvariantField G) h f
            (-((⅟2 : R) • (s - TensorProduct.comm R _ _ s))) =
        hol 0 (TensorProduct.lift ((LinearMap.mul R _).compl₁₂
            ((rightInvariantField G - leftInvariantField G).flip f)
            ((rightInvariantField G).flip h) +
          (LinearMap.mul R _).compl₁₂ ((leftInvariantField G).flip h)
            ((rightInvariantField G - leftInvariantField G).flip f)) s) +
        (⅟2 : R) • (pair (0 : Fin 1) 0 (leftInvariantField G) (leftInvariantField G) h f
            (s + TensorProduct.comm R _ _ s) -
          pair (0 : Fin 1) 0 (rightInvariantField G) (rightInvariantField G) h f
            (s + TensorProduct.comm R _ _ s)) := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp [-PiTensorProduct.singleAlgHom_apply]
    | add s t hs ht =>
      simp only [map_add, map_sub, map_neg, map_smul, smul_add, smul_sub] at hs ht ⊢
      linear_combination hs + ht
    | tmul x y =>
      simp only [TensorProduct.comm_tmul, map_add, map_sub, map_neg, map_smul,
        TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
        LinearMap.flip_apply, LinearMap.mul_apply', LinearMap.add_apply, LinearMap.sub_apply,
        AlgHom.toLinearMap_apply, map_mul]
      simp only [Algebra.smul_def]
      have ha : algebraMap R (⨂[R] _ : Fin 1, FunctionAlgebra R G) ⅟2 + algebraMap R _ ⅟2 = 1 := by
        rw [← map_add, invOf_two_add_invOf_two, map_one]
      linear_combination (hol 0 (rightInvariantField G y h) * hol 0 (rightInvariantField G x f) -
        hol 0 (leftInvariantField G x h) * hol 0 (leftInvariantField G y f)) * ha
  rw [key, hsym', sub_self, smul_zero, add_zero]

section Equivariance

variable (P : GluingPattern n)

/-- The change of framing, infinitesimally: the sum of the fields of all half-edges, minus the
conjugation field on every factor. -/
abbrev framingField (X : TangentLieAlgebra R G) :
    Module.End R (⨂[R] _ : Fin n, FunctionAlgebra R G) :=
  ∑ p, halfEdgeField G P p X

omit [Invertible (2 : R)] in
/-- The sum of the fields of the two feet of a handle is minus the conjugation field. -/
theorem framingField_eq (X : TangentLieAlgebra R G) :
    framingField P X = -∑ i, factorMap i
      (rightInvariantField G X - leftInvariantField G X) := by
  rw [framingField, ← P.foot.sum_comp, Fintype.sum_sum_type, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [halfEdgeField]
  abel

include hr hc hG in
/-- A change of framing carries the bracket to itself up to the cobracket of `r`: the framed
character variety is a Poisson space for the Poisson group of `r`. -/
theorem bracket_framing (X : TangentLieAlgebra R G)
    (f g : ⨂[R] _ : Fin n, FunctionAlgebra R G) :
    framingField P X ((P.fockRoslyBracket r hr hc hG).bracket f g) =
      (P.fockRoslyBracket r hr hc hG).bracket (framingField P X f) g +
        (P.fockRoslyBracket r hr hc hG).bracket f (framingField P X g) -
        ∑ p, ∑ q, LieAlgebra.bivectorBracket (halfEdgeField G P p) (halfEdgeField G P q) ⁅X, r⁆
          f g := by
  change framingField P X (LieAlgebra.halfEdgeBracket (halfEdgeField G P) (ciliatedTensor r) f g) =
    LieAlgebra.halfEdgeBracket (halfEdgeField G P) (ciliatedTensor r) _ g +
      LieAlgebra.halfEdgeBracket (halfEdgeField G P) (ciliatedTensor r) f _ - _
  have hcomm : ∀ p Y a, framingField P X (halfEdgeField G P p Y a) =
      halfEdgeField G P p Y (framingField P X a) + halfEdgeField G P p ⁅X, Y⁆ a := by
    intro p Y a
    simp only [LinearMap.sum_apply, map_sum]
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
    simp [halfEdgeField_lie]
  have hder : ∀ a b, framingField P X (a * b) =
      a * framingField P X b + framingField P X a * b := by
    intro a b
    simp only [LinearMap.sum_apply, halfEdgeField_mul, Finset.sum_add_distrib, Finset.mul_sum,
      Finset.sum_mul]
  have key : ∀ p q (s : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G),
      framingField P X (LieAlgebra.bivectorBracket (halfEdgeField G P p) (halfEdgeField G P q)
          s f g) =
        LieAlgebra.bivectorBracket (halfEdgeField G P p) (halfEdgeField G P q) s
            (framingField P X f) g +
          LieAlgebra.bivectorBracket (halfEdgeField G P p) (halfEdgeField G P q) s f
            (framingField P X g) +
          LieAlgebra.bivectorBracket (halfEdgeField G P p) (halfEdgeField G P q) ⁅X, s⁆ f g := by
    intro p q s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht =>
      simp only [map_add, LinearMap.add_apply, lie_add, hs, ht]
      abel
    | tmul a b =>
      simp only [LieAlgebra.bivectorBracket_tmul, TensorProduct.LieModule.lie_tmul_right, map_add,
        LinearMap.add_apply, hder, hcomm]
      ring
  have hK : ∀ p q : Fin (2 * n), ⁅X, ciliatedTensor r p q⁆ = -⁅X, r⁆ := by
    intro p q
    have h0 := hc.2.1 X
    rw [lie_add] at h0
    have h1 : ⁅X, TensorProduct.comm R _ _ r⁆ = -⁅X, r⁆ := eq_neg_of_add_eq_zero_right h0
    simp only [ciliatedTensor, TensorProduct.antisymmPart]
    split_ifs
    · exact h1
    · exact lie_neg X r
    · rw [lie_neg, lie_smul, lie_sub, h1, sub_neg_eq_add, ← two_smul R, invOf_smul_smul]
  simp only [LieAlgebra.halfEdgeBracket_apply, map_sum, key, hK, map_neg, LinearMap.neg_apply,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]
  abel

end Equivariance

section Slide

omit [Invertible (2 : R)] in
/-- The field on the last argument of a first factor is the field on the first argument of the
second. -/
theorem comul_middleField (X : TangentLieAlgebra R G) (f : FunctionAlgebra R G) :
    (leftInvariantField G X).rTensor _ (Coalgebra.comul (R := R) f) =
      (rightInvariantField G X).lTensor _ (Coalgebra.comul (R := R) f) := by
  set D := TangentLieAlgebra.toDual R G X
  have h : ∀ z : (FunctionAlgebra R G ⊗[R] FunctionAlgebra R G) ⊗[R] FunctionAlgebra R G,
      ((TensorProduct.rid R (FunctionAlgebra R G)).toLinearMap ∘ₗ D.lTensor _).rTensor _ z =
        ((TensorProduct.lid R (FunctionAlgebra R G)).toLinearMap ∘ₗ D.rTensor _).lTensor _
          (TensorProduct.assoc R _ _ _ z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul w c =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
      | tmul a b => simp [TensorProduct.smul_tmul]
  have hc : ∀ x : FunctionAlgebra R G ⊗[R] FunctionAlgebra R G,
      TensorProduct.lid R _ (D.rTensor _ (TensorProduct.comm R _ _ x)) =
        TensorProduct.rid R _ (D.lTensor _ x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp
  have e : leftInvariantField G X = (TensorProduct.rid R (FunctionAlgebra R G)).toLinearMap ∘ₗ
      D.lTensor _ ∘ₗ Coalgebra.comul := LinearMap.ext fun a => hc _
  have e' : rightInvariantField G X = (TensorProduct.lid R (FunctionAlgebra R G)).toLinearMap ∘ₗ
      D.rTensor _ ∘ₗ Coalgebra.comul := LinearMap.ext fun a => rfl
  rw [e, e']
  simp only [← LinearMap.comp_assoc, LinearMap.rTensor_comp_apply, LinearMap.lTensor_comp_apply,
    ← Coalgebra.coassoc_apply, h]

variable (G) in
/-- The product of the two holonomies. -/
abbrev prodHol : FunctionAlgebra R G →ₐ[R] ⨂[R] _ : Fin 2, FunctionAlgebra R G :=
  (WithConv.toConv (hol (0 : Fin 2)) * WithConv.toConv (hol 1)).ofConv

/-- A product of functions of the two holonomies. -/
abbrev twoHol : FunctionAlgebra R G ⊗[R] FunctionAlgebra R G →ₗ[R]
    ⨂[R] _ : Fin 2, FunctionAlgebra R G :=
  TensorProduct.lift ((LinearMap.mul R _).compl₁₂ (hol (0 : Fin 2)).toLinearMap
    (hol (1 : Fin 2)).toLinearMap)

omit [Invertible (2 : R)] in
/-- The product of the holonomies is the coproduct followed by the two holonomies. -/
theorem prodHol_apply (f : FunctionAlgebra R G) :
    prodHol G f = twoHol (Coalgebra.comul (R := R) f) := by
  change Algebra.TensorProduct.lmul' R
    (Algebra.TensorProduct.map (hol (0 : Fin 2)) (hol 1) (Coalgebra.comul (R := R) f)) = _
  generalize Coalgebra.comul (R := R) f = T
  induction T using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp

/-- The bracket with the holonomy around the boundary, as prescribed by the moment map. -/
abbrev momentValue {B : Type*} [CommRing B] [Algebra R B] (φ ψ : FunctionAlgebra R G →ₐ[R] B)
    (r : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) (f g : FunctionAlgebra R G) : B :=
  pairing (fieldAt φ (rightInvariantField G) f)
      (fieldAt ψ (rightInvariantField G - leftInvariantField G) g) (TensorProduct.comm R _ _ r) +
    pairing (fieldAt φ (leftInvariantField G) f)
      (fieldAt ψ (rightInvariantField G - leftInvariantField G) g) r

/-- A field in the first factor of a product of two functions. -/
abbrev fstField (w : TangentLieAlgebra R G →ₗ[R] FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G)
    (T : FunctionAlgebra R G ⊗[R] FunctionAlgebra R G) :
    TangentLieAlgebra R G →ₗ[R] ⨂[R] _ : Fin 2, FunctionAlgebra R G :=
  twoHol ∘ₗ (LinearMap.rTensorHom (FunctionAlgebra R G) ∘ₗ w).flip T

/-- A field in the second factor of a product of two functions. -/
abbrev sndField (w : TangentLieAlgebra R G →ₗ[R] FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G)
    (T : FunctionAlgebra R G ⊗[R] FunctionAlgebra R G) :
    TangentLieAlgebra R G →ₗ[R] ⨂[R] _ : Fin 2, FunctionAlgebra R G :=
  twoHol ∘ₗ (LinearMap.lTensorHom (FunctionAlgebra R G) ∘ₗ w).flip T

omit [Invertible (2 : R)] in
/-- A right-invariant field of the product acts in the first factor. -/
theorem fstField_right (f : FunctionAlgebra R G) :
    fstField (rightInvariantField G) (Coalgebra.comul (R := R) f) =
      fieldAt (prodHol G) (rightInvariantField G) f :=
  LinearMap.ext fun X => (congrArg twoHol (comul_rightInvariantField G X f).symm).trans
    (prodHol_apply _).symm

omit [Invertible (2 : R)] in
/-- A left-invariant field of the product acts in the second factor. -/
theorem sndField_left (f : FunctionAlgebra R G) :
    sndField (leftInvariantField G) (Coalgebra.comul (R := R) f) =
      fieldAt (prodHol G) (leftInvariantField G) f :=
  LinearMap.ext fun X => (congrArg twoHol (comul_leftInvariantField G X f).symm).trans
    (prodHol_apply _).symm

omit [Invertible (2 : R)] in
/-- The inner fields of a product agree. -/
theorem fstField_left (f : FunctionAlgebra R G) :
    fstField (leftInvariantField G) (Coalgebra.comul (R := R) f) =
      sndField (rightInvariantField G) (Coalgebra.comul (R := R) f) :=
  LinearMap.ext fun X => congrArg twoHol (comul_middleField X f)

omit [Invertible (2 : R)] in
/-- A pairing is additive in its first family. -/
theorem pairing_add_left {B : Type*} [CommRing B] [Algebra R B]
    (a a' b : TangentLieAlgebra R G →ₗ[R] B)
    (s : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) :
    pairing (a + a') b s = pairing a b s + pairing a' b s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]; abel
  | tmul x y => simp

omit [Invertible (2 : R)] in
/-- A pairing with the zero family vanishes. -/
theorem pairing_zero_left {B : Type*} [CommRing B] [Algebra R B]
    (b : TangentLieAlgebra R G →ₗ[R] B)
    (s : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) : pairing 0 b s = 0 := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht, add_zero]
  | tmul x y => simp

omit [Invertible (2 : R)] in
include hG in
/-- The invariant form, in one holonomy. -/
theorem pairing_invariant {B : Type*} [CommRing B] [Algebra R B]
    (φ : FunctionAlgebra R G →ₐ[R] B) (f g : FunctionAlgebra R G) :
    pairing (fieldAt φ (rightInvariantField G) f) (fieldAt φ (rightInvariantField G) g)
        (r + TensorProduct.comm R _ _ r) =
      pairing (fieldAt φ (leftInvariantField G) f) (fieldAt φ (leftInvariantField G) g)
        (r + TensorProduct.comm R _ _ r) := by
  have e : ∀ (w : TangentLieAlgebra R G →ₗ[R] FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G)
      (s : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G),
      pairing (fieldAt φ w f) (fieldAt φ w g) s =
        φ (TensorProduct.lift ((LinearMap.mul R _).compl₁₂ (w.flip f) (w.flip g)) s) := by
    intro w s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul x y => simp
  rw [e, e, hG f g]

omit [Invertible (2 : R)] in
include hG in
/-- The invariant form in the second factor of a product of two functions. -/
theorem pairing_invariant_snd (T : FunctionAlgebra R G ⊗[R] FunctionAlgebra R G)
    (g : FunctionAlgebra R G) :
    pairing (sndField (rightInvariantField G) T) (fieldAt (hol 1) (rightInvariantField G) g)
        (r + TensorProduct.comm R _ _ r) =
      pairing (sndField (leftInvariantField G) T) (fieldAt (hol 1) (leftInvariantField G) g)
        (r + TensorProduct.comm R _ _ r) := by
  have e : ∀ (w : TangentLieAlgebra R G →ₗ[R] FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G)
      (a b : FunctionAlgebra R G) (s : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G),
      pairing (sndField w (a ⊗ₜ[R] b)) (fieldAt (hol 1) w g) s =
        hol 0 a * pairing (fieldAt (hol (1 : Fin 2)) w b) (fieldAt (hol 1) w g) s := by
    intro w a b s
    induction s using TensorProduct.induction_on with
    | zero => simp [-PiTensorProduct.singleAlgHom_apply]
    | add s t hs ht => simp only [map_add, hs, ht, mul_add]
    | tmul x y => simp [-PiTensorProduct.singleAlgHom_apply, mul_assoc]
  induction T using TensorProduct.induction_on with
  | zero => simp only [sndField, map_zero, LinearMap.comp_zero, pairing_zero_left]
  | add S T hS hT =>
    simp only [sndField, map_add, LinearMap.comp_add, pairing_add_left] at hS hT ⊢
    linear_combination hS + hT
  | tmul a b => rw [e, e, pairing_invariant hG]

omit [Invertible (2 : R)] in
include hG in
/-- The invariant form in the first factor of a product of two functions. -/
theorem pairing_invariant_fst (T : FunctionAlgebra R G ⊗[R] FunctionAlgebra R G)
    (g : FunctionAlgebra R G) :
    pairing (fstField (rightInvariantField G) T) (fieldAt (hol 0) (rightInvariantField G) g)
        (r + TensorProduct.comm R _ _ r) =
      pairing (fstField (leftInvariantField G) T) (fieldAt (hol 0) (leftInvariantField G) g)
        (r + TensorProduct.comm R _ _ r) := by
  have e : ∀ (w : TangentLieAlgebra R G →ₗ[R] FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G)
      (a b : FunctionAlgebra R G) (s : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G),
      pairing (fstField w (a ⊗ₜ[R] b)) (fieldAt (hol 0) w g) s =
        hol 1 b * pairing (fieldAt (hol (0 : Fin 2)) w a) (fieldAt (hol 0) w g) s := by
    intro w a b s
    induction s using TensorProduct.induction_on with
    | zero => simp [-PiTensorProduct.singleAlgHom_apply]
    | add s t hs ht => simp only [map_add, hs, ht, mul_add]
    | tmul x y => simp [-PiTensorProduct.singleAlgHom_apply]; ring
  induction T using TensorProduct.induction_on with
  | zero => simp only [fstField, map_zero, LinearMap.comp_zero, pairing_zero_left]
  | add S T hS hT =>
    simp only [fstField, map_add, LinearMap.comp_add, pairing_add_left] at hS hT ⊢
    linear_combination hS + hT
  | tmul a b => rw [e, e, pairing_invariant hG]

include hr hc hG in
/-- The bracket is a derivation in its first argument. -/
theorem bracket_mul_left {n : ℕ} (P : GluingPattern n)
    (a b c : ⨂[R] _ : Fin n, FunctionAlgebra R G) :
    (P.fockRoslyBracket r hr hc hG).bracket (a * b) c =
      a * (P.fockRoslyBracket r hr hc hG).bracket b c +
        b * (P.fockRoslyBracket r hr hc hG).bracket a c := by
  set π := P.fockRoslyBracket r hr hc hG
  have sw : ∀ u v, π.bracket u v = -π.bracket v u := fun u v =>
    eq_neg_of_add_eq_zero_left (by
      simpa [map_add, π.bracket_self, add_comm] using π.bracket_self (u + v))
  rw [sw (a * b), π.leibniz, sw b, sw a]
  ring

omit [Invertible (2 : R)] in
/-- A pairing with a field in the first factor of a pure tensor. -/
theorem pairing_fst_tmul (w :
    TangentLieAlgebra R G →ₗ[R] FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G)
    (v : TangentLieAlgebra R G →ₗ[R] ⨂[R] _ : Fin 2, FunctionAlgebra R G)
    (a b : FunctionAlgebra R G) (s : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) :
    pairing (fstField w (a ⊗ₜ[R] b)) v s =
      hol 1 b * pairing (fieldAt (hol (0 : Fin 2)) w a) v s := by
  induction s using TensorProduct.induction_on with
  | zero => simp [-PiTensorProduct.singleAlgHom_apply]
  | add s t hs ht => simp only [map_add, hs, ht, mul_add]
  | tmul x y => simp [-PiTensorProduct.singleAlgHom_apply]; ring

omit [Invertible (2 : R)] in
/-- A pairing with a field in the second factor of a pure tensor. -/
theorem pairing_snd_tmul (w :
    TangentLieAlgebra R G →ₗ[R] FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G)
    (v : TangentLieAlgebra R G →ₗ[R] ⨂[R] _ : Fin 2, FunctionAlgebra R G)
    (a b : FunctionAlgebra R G) (s : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) :
    pairing (sndField w (a ⊗ₜ[R] b)) v s =
      hol 0 a * pairing (fieldAt (hol (1 : Fin 2)) w b) v s := by
  induction s using TensorProduct.induction_on with
  | zero => simp [-PiTensorProduct.singleAlgHom_apply]
  | add s t hs ht => simp only [map_add, hs, ht, mul_add]
  | tmul x y => simp [-PiTensorProduct.singleAlgHom_apply]; ring

/-- The bracket of two functions of one holonomy, by the feet of its handle. -/
theorem bracket_same {n : ℕ} (P : GluingPattern n) (i : Fin n) (f g : FunctionAlgebra R G) :
    (P.fockRoslyBracket r hr hc hG).bracket (hol i f) (hol i g) =
      pair i i (rightInvariantField G) (rightInvariantField G) f g (-TensorProduct.antisymmPart r) -
        pair i i (rightInvariantField G) (leftInvariantField G) f g (TensorProduct.comm R _ _ r) -
        pair i i (leftInvariantField G) (rightInvariantField G) f g (-r) +
        pair i i (leftInvariantField G) (leftInvariantField G) f g
            (-TensorProduct.antisymmPart r) := by
  rw [bracket_hol]
  simp only [ciliatedTensor, lt_irrefl, P.lt i, lt_asymm (P.lt i), if_true, if_false]

include hr hc hG in
/-- The product of the holonomies of unlinked handles, bracketed with the second. -/
theorem bracket_prodHol_one (f g : FunctionAlgebra R G) :
    ((annulus.sum annulus).fockRoslyBracket r hr hc hG).bracket (prodHol G f) (hol 1 g) =
      momentValue (prodHol G) (hol 1) r f g := by
  set π := (annulus.sum annulus).fockRoslyBracket r hr hc hG with hπ
  set s₂₁ := TensorProduct.comm R (TangentLieAlgebra R G) (TangentLieAlgebra R G) r with hs
  set t := TensorProduct.antisymmPart r with ht
  have key : ∀ T : FunctionAlgebra R G ⊗[R] FunctionAlgebra R G,
      π.bracket (twoHol T) (hol 1 g) =
        pairing (fstField (rightInvariantField G) T - fstField (leftInvariantField G) T)
            (fieldAt (hol 1) (rightInvariantField G - leftInvariantField G) g) s₂₁ +
          (pairing (sndField (rightInvariantField G) T)
              (fieldAt (hol 1) (rightInvariantField G) g) (-t) -
            pairing (sndField (rightInvariantField G) T)
              (fieldAt (hol 1) (leftInvariantField G) g) s₂₁ -
            pairing (sndField (leftInvariantField G) T)
              (fieldAt (hol 1) (rightInvariantField G) g) (-r) +
            pairing (sndField (leftInvariantField G) T)
              (fieldAt (hol 1) (leftInvariantField G) g) (-t)) := by
    intro T
    induction T using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply, fstField, sndField, LinearMap.comp_zero,
        sub_self, pairing_zero_left, add_zero]
    | add S T hS hT =>
      simp only [fstField, sndField, map_add, LinearMap.add_apply, LinearMap.comp_add,
        add_sub_add_comm, pairing_add_left] at hS hT ⊢
      linear_combination hS + hT
    | tmul a b =>
      have e : fstField (rightInvariantField G) (a ⊗ₜ[R] b) - fstField (leftInvariantField G)
          (a ⊗ₜ[R] b) =
          fstField (rightInvariantField G - leftInvariantField G) (a ⊗ₜ[R] b) := by
        ext X; simp
      rw [e, pairing_fst_tmul, pairing_snd_tmul, pairing_snd_tmul, pairing_snd_tmul,
        pairing_snd_tmul, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
        AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, bracket_mul_left hr hc hG,
        bracket_unlinked, bracket_same]
      simp only [fieldAt, pairing, pair]
      ring
  rw [prodHol_apply, key, fstField_right, sndField_left, fstField_left]
  have hinv := pairing_invariant_snd hG (Coalgebra.comul (R := R) f) g
  rw [sndField_left] at hinv
  have hh : ∀ v : TangentLieAlgebra R G →ₗ[R] ⨂[R] _ : Fin 2, FunctionAlgebra R G,
      ∀ w : TangentLieAlgebra R G →ₗ[R] ⨂[R] _ : Fin 2, FunctionAlgebra R G,
      pairing v w (-t) = -((⅟2 : R) • (pairing v w r - pairing v w s₂₁)) := by
    intro v w
    rw [map_neg, ht, TensorProduct.antisymmPart, map_smul, map_sub]
  simp only [momentValue, hh, map_neg, map_add] at hinv ⊢
  have subr : ∀ (v : TangentLieAlgebra R G →ₗ[R] ⨂[R] _ : Fin 2, FunctionAlgebra R G) x,
      pairing v (fieldAt (hol 1) (rightInvariantField G - leftInvariantField G) g) x =
        pairing v (fieldAt (hol 1) (rightInvariantField G) g) x - pairing v (fieldAt (hol 1)
            (leftInvariantField G) g) x := by
    intro v x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; abel
    | tmul x y => simp [-PiTensorProduct.singleAlgHom_apply, mul_sub]
  have subl : ∀ (v v' w : TangentLieAlgebra R G →ₗ[R] ⨂[R] _ : Fin 2, FunctionAlgebra R G) x,
      pairing (v - v') w x = pairing v w x - pairing v' w x := by
    intro v v' w x
    rw [eq_sub_iff_add_eq, ← pairing_add_left, sub_add_cancel]
  simp only [subl, subr, hs] at hinv ⊢
  have h2 : (⅟2 : R) * 2 = 1 := invOf_mul_self _
  linear_combination (norm := (match_scalars <;>
    first | ring1 | linear_combination h2 | linear_combination -h2)) (-(⅟2 : R)) • hinv

omit [Invertible (2 : R)] in
/-- A pairing is additive in its second family. -/
theorem pairing_add_right {B : Type*} [CommRing B] [Algebra R B]
    (a b b' : TangentLieAlgebra R G →ₗ[R] B)
    (s : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) :
    pairing a (b + b') s = pairing a b s + pairing a b' s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]; abel
  | tmul x y => simp [mul_add]

omit [Invertible (2 : R)] in
/-- A pairing with a field in the first factor of a pure tensor, on the right. -/
theorem pairing_tmul_fst
    (v : TangentLieAlgebra R G →ₗ[R] ⨂[R] _ : Fin 2, FunctionAlgebra R G)
    (w : TangentLieAlgebra R G →ₗ[R] FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G)
    (a b : FunctionAlgebra R G) (s : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) :
    pairing v (fstField w (a ⊗ₜ[R] b)) s =
      hol 1 b * pairing v (fieldAt (hol (0 : Fin 2)) w a) s := by
  induction s using TensorProduct.induction_on with
  | zero => simp [-PiTensorProduct.singleAlgHom_apply]
  | add s t hs ht => simp only [map_add, hs, ht, mul_add]
  | tmul x y => simp [-PiTensorProduct.singleAlgHom_apply]; ring

omit [Invertible (2 : R)] in
/-- A pairing with a field in the second factor of a pure tensor, on the right. -/
theorem pairing_tmul_snd
    (v : TangentLieAlgebra R G →ₗ[R] ⨂[R] _ : Fin 2, FunctionAlgebra R G)
    (w : TangentLieAlgebra R G →ₗ[R] FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G)
    (a b : FunctionAlgebra R G) (s : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) :
    pairing v (sndField w (a ⊗ₜ[R] b)) s =
      hol 0 a * pairing v (fieldAt (hol (1 : Fin 2)) w b) s := by
  induction s using TensorProduct.induction_on with
  | zero => simp [-PiTensorProduct.singleAlgHom_apply]
  | add s t hs ht => simp only [map_add, hs, ht, mul_add]
  | tmul x y => simp [-PiTensorProduct.singleAlgHom_apply]; ring

/-- Unlinked handles, in the opposite order: every pair of feet carries `-r`. -/
theorem bracket_unlinked_swap (f g : FunctionAlgebra R G) :
    ((annulus.sum annulus).fockRoslyBracket r hr hc hG).bracket (hol 1 f) (hol 0 g) =
      pairing (fieldAt (hol (1 : Fin 2)) (rightInvariantField G - leftInvariantField G) f) (fieldAt
          (hol 0) (rightInvariantField G - leftInvariantField G) g) (-r) := by
  rw [bracket_hol]
  simp only [ciliatedTensor, lt_asymm (foot_lt _ _ (.inl rfl) (.inl rfl)),
    lt_asymm (foot_lt _ _ (.inl rfl) (.inr rfl)), lt_asymm (foot_lt _ _ (.inr rfl) (.inl rfl)),
    lt_asymm (foot_lt _ _ (.inr rfl) (.inr rfl)), foot_lt _ _ (.inl rfl) (.inl rfl),
    foot_lt _ _ (.inl rfl) (.inr rfl), foot_lt _ _ (.inr rfl) (.inl rfl),
    foot_lt _ _ (.inr rfl) (.inr rfl), if_true, if_false]
  generalize -r = s
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, ← hs, ← ht]; abel
  | tmul x y => simp [-PiTensorProduct.singleAlgHom_apply]; ring

include hr hc hG in
/-- The product of the holonomies of unlinked handles, bracketed with the first. -/
theorem bracket_prodHol_zero (f g : FunctionAlgebra R G) :
    ((annulus.sum annulus).fockRoslyBracket r hr hc hG).bracket (prodHol G f) (hol 0 g) =
      momentValue (prodHol G) (hol 0) r f g := by
  set π := (annulus.sum annulus).fockRoslyBracket r hr hc hG with hπ
  set s₂₁ := TensorProduct.comm R (TangentLieAlgebra R G) (TangentLieAlgebra R G) r with hs
  set t := TensorProduct.antisymmPart r with ht
  have key : ∀ T : FunctionAlgebra R G ⊗[R] FunctionAlgebra R G,
      π.bracket (twoHol T) (hol 0 g) =
        pairing (sndField (rightInvariantField G) T - sndField (leftInvariantField G) T)
            (fieldAt (hol 0) (rightInvariantField G - leftInvariantField G) g) (-r) +
          (pairing (fstField (rightInvariantField G) T)
              (fieldAt (hol 0) (rightInvariantField G) g) (-t) -
            pairing (fstField (rightInvariantField G) T)
              (fieldAt (hol 0) (leftInvariantField G) g) s₂₁ -
            pairing (fstField (leftInvariantField G) T)
              (fieldAt (hol 0) (rightInvariantField G) g) (-r) +
            pairing (fstField (leftInvariantField G) T)
              (fieldAt (hol 0) (leftInvariantField G) g) (-t)) := by
    intro T
    induction T using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply, fstField, sndField, LinearMap.comp_zero,
        sub_self, pairing_zero_left, add_zero]
    | add S T hS hT =>
      simp only [fstField, sndField, map_add, LinearMap.add_apply, LinearMap.comp_add,
        add_sub_add_comm, pairing_add_left] at hS hT ⊢
      linear_combination hS + hT
    | tmul a b =>
      have e : sndField (rightInvariantField G) (a ⊗ₜ[R] b) - sndField (leftInvariantField G)
          (a ⊗ₜ[R] b) =
          sndField (rightInvariantField G - leftInvariantField G) (a ⊗ₜ[R] b) := by
        ext X; simp
      rw [e, pairing_snd_tmul, pairing_fst_tmul, pairing_fst_tmul, pairing_fst_tmul,
        pairing_fst_tmul, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
        AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, bracket_mul_left hr hc hG,
        bracket_unlinked_swap, bracket_same]
      simp only [fieldAt, pairing, pair]
      ring
  rw [prodHol_apply, key, fstField_right, sndField_left, ← fstField_left]
  have hinv := pairing_invariant_fst hG (Coalgebra.comul (R := R) f) g
  rw [fstField_right] at hinv
  have hh : ∀ v : TangentLieAlgebra R G →ₗ[R] ⨂[R] _ : Fin 2, FunctionAlgebra R G,
      ∀ w : TangentLieAlgebra R G →ₗ[R] ⨂[R] _ : Fin 2, FunctionAlgebra R G,
      pairing v w (-t) = -((⅟2 : R) • (pairing v w r - pairing v w s₂₁)) := by
    intro v w
    rw [map_neg, ht, TensorProduct.antisymmPart, map_smul, map_sub]
  simp only [momentValue, hh, map_neg, map_add] at hinv ⊢
  have subr : ∀ (v : TangentLieAlgebra R G →ₗ[R] ⨂[R] _ : Fin 2, FunctionAlgebra R G) x,
      pairing v (fieldAt (hol 0) (rightInvariantField G - leftInvariantField G) g) x =
        pairing v (fieldAt (hol 0) (rightInvariantField G) g) x - pairing v (fieldAt (hol 0)
            (leftInvariantField G) g) x := by
    intro v x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; abel
    | tmul x y => simp [-PiTensorProduct.singleAlgHom_apply, mul_sub]
  have subl : ∀ (v v' w : TangentLieAlgebra R G →ₗ[R] ⨂[R] _ : Fin 2, FunctionAlgebra R G) x,
      pairing (v - v') w x = pairing v w x - pairing v' w x := by
    intro v v' w x
    rw [eq_sub_iff_add_eq, ← pairing_add_left, sub_add_cancel]
  simp only [subl, subr, hs] at hinv ⊢
  have h2 : (⅟2 : R) * 2 = 1 := invOf_mul_self _
  linear_combination (norm := (match_scalars <;>
    first | ring1 | linear_combination h2 | linear_combination -h2)) (-(⅟2 : R)) • hinv

include hr hc hG in
/-- The product of the holonomies of unlinked handles has the bracket of one holonomy. -/
theorem bracket_prodHol_prodHol (f g : FunctionAlgebra R G) :
    ((annulus.sum annulus).fockRoslyBracket r hr hc hG).bracket (prodHol G f) (prodHol G g) =
      momentValue (prodHol G) (prodHol G) r f g := by
  set π := (annulus.sum annulus).fockRoslyBracket r hr hc hG with hπ
  have key : ∀ T : FunctionAlgebra R G ⊗[R] FunctionAlgebra R G,
      π.bracket (prodHol G f) (twoHol T) =
        pairing (fieldAt (prodHol G) (rightInvariantField G) f) (fstField
            (rightInvariantField G - leftInvariantField G) T + sndField
                (rightInvariantField G - leftInvariantField G) T)
            (TensorProduct.comm R _ _ r) +
          pairing (fieldAt (prodHol G) (leftInvariantField G) f) (fstField
              (rightInvariantField G - leftInvariantField G) T + sndField
                  (rightInvariantField G - leftInvariantField G) T) r := by
    intro T
    induction T using TensorProduct.induction_on with
    | zero =>
      have z : ∀ (v : TangentLieAlgebra R G →ₗ[R] ⨂[R] _ : Fin 2, FunctionAlgebra R G) s,
          pairing v 0 s = 0 := fun v s => by
        simpa using pairing_add_right v 0 0 s
      simp only [map_zero, fstField, sndField, LinearMap.comp_zero, add_zero, z]
    | add S T hS hT =>
      simp only [fstField, sndField, map_add, LinearMap.comp_add, pairing_add_right] at hS hT ⊢
      linear_combination hS + hT
    | tmul a b =>
      rw [pairing_add_right, pairing_add_right, pairing_tmul_fst, pairing_tmul_fst,
        pairing_tmul_snd, pairing_tmul_snd, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
        LinearMap.mul_apply', AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, π.leibniz,
        bracket_prodHol_zero hr hc hG, bracket_prodHol_one hr hc hG]
      simp only [momentValue]
      ring
  rw [prodHol_apply g, key]
  have e : fstField (rightInvariantField G - leftInvariantField G) (Coalgebra.comul (R := R) g) +
      sndField (rightInvariantField G - leftInvariantField G) (Coalgebra.comul (R := R) g) =
          fieldAt (prodHol G) (rightInvariantField G - leftInvariantField G) g := by
    have h1 := fstField_right (G := G) g
    have h2 := sndField_left (G := G) g
    have h3 := fstField_left (G := G) g
    refine LinearMap.ext fun X => ?_
    have a1 := LinearMap.congr_fun h1 X
    have a2 := LinearMap.congr_fun h2 X
    have a3 := LinearMap.congr_fun h3 X
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      LinearMap.sub_apply, map_sub, AlgHom.toLinearMap_apply] at a1 a2 a3 ⊢
    linear_combination a1 - a2 - a3
  rw [e]

/-- The nested pattern of rank `2`: the handle `0` encloses the handle `1`. -/
abbrev nestedPattern : GluingPattern 2 where
  toEquiv := { toFun := Sum.elim ![0, 1] ![3, 2], invFun := ![.inl 0, .inl 1, .inr 1, .inr 0]
               left_inv := by intro x; revert x; decide
               right_inv := by intro x; revert x; decide }
  lt' := by decide

/-- Nested handles: the bracket of the outer holonomy with the inner one is that of the moment
map. -/
theorem bracket_nested (f g : FunctionAlgebra R G) :
    (nestedPattern.fockRoslyBracket r hr hc hG).bracket (hol 0 f) (hol 1 g) =
      momentValue (hol (0 : Fin 2)) (hol 1) r f g := by
  rw [bracket_hol]
  have h₁ : nestedPattern.foot (.inl 0) < nestedPattern.foot (.inl 1) := by decide
  have h₂ : nestedPattern.foot (.inl 0) < nestedPattern.foot (.inr 1) := by decide
  have h₃ : nestedPattern.foot (.inl 1) < nestedPattern.foot (.inr 0) := by decide
  have h₄ : nestedPattern.foot (.inr 1) < nestedPattern.foot (.inr 0) := by decide
  simp only [ciliatedTensor, h₁, h₂, h₃, h₄, lt_asymm h₃, lt_asymm h₄, if_true, if_false,
    momentValue, map_neg]
  have e : ∀ (v : TangentLieAlgebra R G →ₗ[R] ⨂[R] _ : Fin 2, FunctionAlgebra R G) x,
      pairing v (fieldAt (hol 1) (rightInvariantField G - leftInvariantField G) g) x =
        pairing v (fieldAt (hol 1) (rightInvariantField G) g) x - pairing v (fieldAt (hol 1)
            (leftInvariantField G) g) x := by
    intro v x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; abel
    | tmul x y => simp [-PiTensorProduct.singleAlgHom_apply, mul_sub]
  rw [e, e]
  simp only [fieldAt, pairing, pair]
  ring

include hr hc hG in
/-- The bracket of one holonomy is given by the formula of the moment map, in any pattern. -/
theorem bracket_same_eq {n : ℕ} (P : GluingPattern n) (i : Fin n) (f g : FunctionAlgebra R G) :
    (P.fockRoslyBracket r hr hc hG).bracket (hol i f) (hol i g) =
      momentValue (hol i) (hol i) r f g := by
  rw [bracket_same]
  have hinv := pairing_invariant hG (hol (R := R) (G := G) i) f g
  have e : ∀ (v : TangentLieAlgebra R G →ₗ[R] ⨂[R] _ : Fin n, FunctionAlgebra R G) x,
      pairing v (fieldAt (hol i) (rightInvariantField G - leftInvariantField G) g) x =
        pairing v (fieldAt (hol i) (rightInvariantField G) g) x - pairing v (fieldAt (hol i)
            (leftInvariantField G) g) x := by
    intro v x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; abel
    | tmul x y => simp [-PiTensorProduct.singleAlgHom_apply, mul_sub]
  simp only [momentValue, e, fieldAt, pairing, pair, TensorProduct.antisymmPart, map_neg, map_add,
    map_smul, map_sub] at hinv ⊢
  have h2 : (⅟2 : R) * 2 = 1 := invOf_mul_self _
  linear_combination (norm := (match_scalars <;>
    first | ring1 | linear_combination h2 | linear_combination -h2)) (-(⅟2 : R)) • hinv

omit [Invertible (2 : R)] in
/-- A pure tensor of functions of two holonomies. -/
theorem tprod_eq_mul (x : Fin 2 → FunctionAlgebra R G) :
    PiTensorProduct.tprod R x = hol 0 (x 0) * hol 1 (x 1) := by
  simp only [hol, PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod]
  congr 1
  ext i
  fin_cases i <;> simp

omit [Invertible (2 : R)] in
/-- Two derivations along an algebra map agree if they agree on the functions of one holonomy. -/
theorem derivation_ext {B : Type*} [CommRing B] [Algebra R B]
    (φ : (⨂[R] _ : Fin 2, FunctionAlgebra R G) →ₐ[R] B)
    {D E : (⨂[R] _ : Fin 2, FunctionAlgebra R G) →ₗ[R] B}
    (hD : ∀ a b, D (a * b) = φ a * D b + φ b * D a)
    (hE : ∀ a b, E (a * b) = φ a * E b + φ b * E a)
    (h : ∀ i f, D (hol i f) = E (hol i f)) (a) : D a = E a := by
  induction a using PiTensorProduct.induction_on with
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul_tprod c x => rw [map_smul, map_smul, tprod_eq_mul, hD, hE, h, h]

include hr hc hG in
/-- Sliding a handle: the pair of pants has two patterns, nested and unlinked, and the change of
holonomies `(x, y) ↦ (x * y, y)` between them is an isomorphism of Poisson algebras. -/
theorem exists_algEquiv_nested :
    ∃ Φ : (⨂[R] _ : Fin 2, FunctionAlgebra R G) ≃ₐ[R] ⨂[R] _ : Fin 2, FunctionAlgebra R G,
      (∀ f, Φ (hol 0 f) = prodHol G f) ∧ (∀ f, Φ (hol 1 f) = hol 1 f) ∧
      ∀ a b, Φ ((nestedPattern.fockRoslyBracket r hr hc hG).bracket a b) =
        ((annulus.sum annulus).fockRoslyBracket r hr hc hG).bracket (Φ a) (Φ b) := by
  let W := WithConv (FunctionAlgebra R G →ₐ[R] ⨂[R] _ : Fin 2, FunctionAlgebra R G)
  let post : ∀ {B : Type u} [CommRing B] [Algebra R B],
      (B →ₐ[R] ⨂[R] _ : Fin 2, FunctionAlgebra R G) →
        WithConv (FunctionAlgebra R G →ₐ[R] B) →* W :=
    fun {B} _ _ φ =>
      { toFun := fun u => WithConv.toConv (φ.comp u.ofConv)
        map_one' := WithConv.ofConv_injective (AlgHom.ext fun a => φ.commutes _)
        map_mul' := fun u v => congrArg WithConv.toConv (AlgHom.comp_convMul_distrib φ u v) }
  let unitOf : (FunctionAlgebra R G →ₐ[R] ⨂[R] _ : Fin 2, FunctionAlgebra R G) → Wˣ := fun φ =>
    Units.map (post φ) (toUnits (WithConv.toConv (AlgHom.id R (FunctionAlgebra R G))))
  let x := unitOf (hol (0 : Fin 2))
  let y := unitOf (hol (1 : Fin 2))
  obtain ⟨F, hF, -⟩ := exists_unique_algHom G (⨂[R] _ : Fin 2, FunctionAlgebra R G)
    ((Units.coeHom W).comp (FreeGroup.lift ![x * y, y]))
  obtain ⟨F', hF', -⟩ := exists_unique_algHom G (⨂[R] _ : Fin 2, FunctionAlgebra R G)
    ((Units.coeHom W).comp (FreeGroup.lift ![x * y⁻¹, y]))
  simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, Units.coeHom_apply] at hF hF'
  have hF0 : WithConv.toConv (F.comp (hol 0)) = (x * y : Wˣ) :=
    congrArg WithConv.toConv (hF 0)
  have hF1 : WithConv.toConv (F.comp (hol 1)) = (y : W) :=
    congrArg WithConv.toConv (hF 1)
  have hF0' : WithConv.toConv (F'.comp (hol 0)) = (x * y⁻¹ : Wˣ) :=
    congrArg WithConv.toConv (hF' 0)
  have hF1' : WithConv.toConv (F'.comp (hol 1)) = (y : W) :=
    congrArg WithConv.toConv (hF' 1)
  have e1 : F.comp F' = AlgHom.id R _ := by
    refine PiTensorProduct.algHom_ext fun i => WithConv.toConv_injective ?_
    change post F (WithConv.toConv (F'.comp (hol i))) = WithConv.toConv (hol i)
    have hx : Units.map (post F) x = x * y := Units.ext hF0
    have hy : Units.map (post F) y = y := Units.ext hF1
    fin_cases i
    · change post F (WithConv.toConv (F'.comp (hol 0))) = (x : W)
      rw [hF0', ← Units.coe_map, map_mul, map_inv, hx, hy, mul_inv_cancel_right]
    · change post F (WithConv.toConv (F'.comp (hol 1))) = (y : W)
      rw [hF1', ← Units.coe_map, hy]
  have e2 : F'.comp F = AlgHom.id R _ := by
    refine PiTensorProduct.algHom_ext fun i => WithConv.toConv_injective ?_
    change post F' (WithConv.toConv (F.comp (hol i))) = WithConv.toConv (hol i)
    have hx : Units.map (post F') x = x * y⁻¹ := Units.ext hF0'
    have hy : Units.map (post F') y = y := Units.ext hF1'
    fin_cases i
    · change post F' (WithConv.toConv (F.comp (hol 0))) = (x : W)
      rw [hF0, ← Units.coe_map, map_mul, hx, hy, inv_mul_cancel_right]
    · change post F' (WithConv.toConv (F.comp (hol 1))) = (y : W)
      rw [hF1, ← Units.coe_map, hy]
  have g0 : ∀ f, F (hol 0 f) = prodHol G f := fun f =>
    congrArg (fun u : W => u.ofConv f) hF0
  have g1 : ∀ f, F (hol 1 f) = hol 1 f := fun f =>
    congrArg (fun u : W => u.ofConv f) hF1
  refine ⟨AlgEquiv.ofAlgHom F F' e1 e2, g0, g1, ?_⟩
  set π := (annulus.sum annulus).fockRoslyBracket r hr hc hG with hπ
  set ν := nestedPattern.fockRoslyBracket r hr hc hG with hν
  have sw : ∀ (Q : GluingPattern 2) u v, (Q.fockRoslyBracket r hr hc hG).bracket u v =
      -(Q.fockRoslyBracket r hr hc hG).bracket v u := fun Q u v =>
    eq_neg_of_add_eq_zero_left (by
      simpa [map_add, (Q.fockRoslyBracket r hr hc hG).bracket_self, add_comm] using
        (Q.fockRoslyBracket r hr hc hG).bracket_self (u + v))
  have hmom : ∀ (φ ψ : FunctionAlgebra R G →ₐ[R] ⨂[R] _ : Fin 2, FunctionAlgebra R G) f g,
      F (momentValue φ ψ r f g) = momentValue (F.comp φ) (F.comp ψ) r f g := by
    intro φ ψ f g
    have e : ∀ u w s, F (pairing (fieldAt φ u f) (fieldAt ψ w g) s) =
        pairing (fieldAt (F.comp φ) u f) (fieldAt (F.comp ψ) w g) s := by
      intro u w s
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul a b => simp
    simp only [momentValue, map_add, e]
  have c0 : F.comp (hol 0) = prodHol G := AlgHom.ext g0
  have c1 : F.comp (hol 1) = hol 1 := AlgHom.ext g1
  have gen : ∀ i j f g, F (ν.bracket (hol i f) (hol j g)) =
      π.bracket (F (hol i f)) (F (hol j g)) := by
    intro i j f g
    fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · rw [bracket_same_eq hr hc hG, hmom, c0, g0, g0, bracket_prodHol_prodHol hr hc hG]
    · rw [bracket_nested, hmom, c0, c1, g0, g1, bracket_prodHol_one hr hc hG]
    · rw [sw, map_neg, bracket_nested, hmom, c0, c1, g0, g1, sw _ (hol 1 f),
        bracket_prodHol_one hr hc hG]
    · rw [bracket_same_eq hr hc hG, hmom, c1, g1, g1, bracket_same_eq hr hc hG]
  have step : ∀ j g a, F (ν.bracket (hol j g) a) = π.bracket (F (hol j g)) (F a) := by
    intro j g a
    refine derivation_ext F (D := F.toLinearMap ∘ₗ ν.bracket (hol j g))
      (E := π.bracket (F (hol j g)) ∘ₗ F.toLinearMap) ?_ ?_ (fun i f => gen j i g f) a
    · intro a b
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ν.leibniz, map_add, map_mul]
      ring
    · intro a b
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, π.leibniz]
      ring
  intro a b
  change F (ν.bracket a b) = π.bracket (F a) (F b)
  refine derivation_ext F (D := F.toLinearMap ∘ₗ ν.bracket.flip b)
    (E := π.bracket.flip (F b) ∘ₗ F.toLinearMap) ?_ ?_ (fun i f => step i f b) a
  · intro a c
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, AlgHom.toLinearMap_apply,
      hν, bracket_mul_left hr hc hG, map_add, map_mul]
  · intro a c
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, AlgHom.toLinearMap_apply, map_mul,
      hπ, bracket_mul_left hr hc hG]

include hr hc hG in
/-- The holonomy around the boundary of the pair of pants is a moment map: its brackets with all
functions are the simultaneous conjugation, paired by `r`. -/
theorem bracket_prodHol (f : FunctionAlgebra R G) (a : ⨂[R] _ : Fin 2, FunctionAlgebra R G) :
    ((annulus.sum annulus).fockRoslyBracket r hr hc hG).bracket (prodHol G f) a =
      pairing (fieldAt (prodHol G) (rightInvariantField G) f)
          ((-∑ p, halfEdgeField G (annulus.sum annulus) p).flip a) (TensorProduct.comm R _ _ r) +
        pairing (fieldAt (prodHol G) (leftInvariantField G) f)
          ((-∑ p, halfEdgeField G (annulus.sum annulus) p).flip a) r := by
  set π := (annulus.sum annulus).fockRoslyBracket r hr hc hG with hπ
  set C := -∑ p, halfEdgeField G (annulus.sum annulus) p with hC
  have hCX : ∀ X b, C X b = -framingField (annulus.sum annulus) X b := fun X b => by
    simp [hC, framingField]
  have hCmul : ∀ b c, C.flip (b * c) = LinearMap.mul R _ b ∘ₗ C.flip c +
      LinearMap.mul R _ c ∘ₗ C.flip b := fun b c => LinearMap.ext fun X => by
    simp only [LinearMap.flip_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.mul_apply', hCX, framingField, LinearMap.sum_apply, halfEdgeField_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hmul : ∀ (v w : TangentLieAlgebra R G →ₗ[R] ⨂[R] _ : Fin 2, FunctionAlgebra R G) b s,
      pairing v (LinearMap.mul R _ b ∘ₗ w) s = b * pairing v w s := by
    intro v w b s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht, mul_add]
    | tmul x y => simp; ring
  let E : (⨂[R] _ : Fin 2, FunctionAlgebra R G) →ₗ[R] ⨂[R] _ : Fin 2, FunctionAlgebra R G :=
    { toFun := fun b => pairing (fieldAt (prodHol G) (rightInvariantField G) f) (C.flip b)
        (TensorProduct.comm R _ _ r) +
        pairing (fieldAt (prodHol G) (leftInvariantField G) f) (C.flip b) r
      map_add' := fun b c => by simp only [map_add, pairing_add_right]; abel
      map_smul' := fun k b => by
        have e : ∀ v s, pairing v (k • C.flip b) s = k • pairing v (C.flip b) s := by
          intro v s
          induction s using TensorProduct.induction_on with
          | zero => simp
          | add s t hs ht => simp only [map_add, hs, ht, smul_add]
          | tmul x y => simp
        simp only [map_smul, e, RingHom.id_apply, smul_add] }
  refine derivation_ext (AlgHom.id R _) (D := π.bracket (prodHol G f)) (E := E)
    (fun b c => π.leibniz _ b c |>.trans (by simp [AlgHom.id_apply]; ring)) (fun b c => ?_)
    (fun i g => ?_) a
  · simp only [E, LinearMap.coe_mk, AddHom.coe_mk, AlgHom.id_apply, hCmul, pairing_add_right, hmul]
    ring
  · have e : C.flip (hol i g) = fieldAt (hol i) (rightInvariantField G - leftInvariantField G) g :=
      LinearMap.ext fun X => by
      simp only [LinearMap.flip_apply, hCX, framingField_eq, LinearMap.neg_apply,
        LinearMap.sum_apply, neg_neg, LinearMap.comp_apply]
      rw [Finset.sum_eq_single i]
      · simp only [map_sub, LinearMap.sub_apply, factorMap_single i i _ (rightInvariantField_one X),
          factorMap_single i i _ (leftInvariantField_one X), if_true, AlgHom.toLinearMap_apply]
      · intro j _ hj
        simp only [map_sub, LinearMap.sub_apply, factorMap_single j i _ (rightInvariantField_one X),
          factorMap_single j i _ (leftInvariantField_one X), if_neg hj, sub_zero]
      · simp
    simp only [E, LinearMap.coe_mk, AddHom.coe_mk, e]
    fin_cases i
    · exact bracket_prodHol_zero hr hc hG f g
    · exact bracket_prodHol_one hr hc hG f g

end Slide

/-- The pattern of rank `0` presents the disc, whose bracket is zero. -/
theorem bracket_null (f g : ⨂[R] _ : Fin 0, FunctionAlgebra R G) :
    (null.fockRoslyBracket r hr hc hG).bracket f g = 0 := by
  change LieAlgebra.halfEdgeBracket (halfEdgeField G null) (ciliatedTensor r) f g = 0
  rw [LieAlgebra.halfEdgeBracket_apply]
  exact Finset.sum_eq_zero fun p _ => absurd p.isLt (by simp)

section Torus

open LaurentPolynomial HopfAlgebra.LogTorus

/-- `2` is invertible in `ℚ`. -/
local instance invertibleTwoRat : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero

/-- The Lie algebra of the multiplicative group is commutative. -/
theorem lie_Gm (X Y : TangentLieAlgebra ℚ Gm) : ⁅X, Y⁆ = 0 := by
  rw [tangent_eq X, tangent_eq Y, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

/-- The r-matrix `s • x ⊗ x` of the multiplicative group. -/
abbrev rTorus (s : ℚ) : TangentLieAlgebra ℚ Gm ⊗[ℚ] TangentLieAlgebra ℚ Gm := s • (x ⊗ₜ x)

/-- The Yang-Baxter equation holds for the multiplicative group. -/
theorem isClassicalYangBaxter_rTorus (s : ℚ) : LieAlgebra.IsClassicalYangBaxter ℚ (rTorus s) := by
  show LieAlgebra.classicalYangBaxter ℚ (rTorus s) = 0
  simp [LieAlgebra.classicalYangBaxter_eq_triple, LieAlgebra.yangBaxterTriple]

/-- For `s ≠ 0` the symmetric part is a nondegenerate invariant form. -/
theorem isInvariantPairing_rTorus {s : ℚ} (hs : s ≠ 0) : LieAlgebra.IsInvariantPairing ℚ
    (rTorus s + TensorProduct.comm ℚ _ _ (rTorus s)) := by
  have he : rTorus s + TensorProduct.comm ℚ _ _ (rTorus s) =
      (2 * s) • (x ⊗ₜ[ℚ] x : TangentLieAlgebra ℚ Gm ⊗[ℚ] TangentLieAlgebra ℚ Gm) := by
    rw [rTorus, map_smul, TensorProduct.comm_tmul, ← add_smul, two_mul]
  have hx : evT x = 1 := by rw [evT_apply, toDual_x, derivOne_T, Int.cast_one]
  have hξ : ∀ (ξ : Module.Dual ℚ (TangentLieAlgebra ℚ Gm)) X, ξ X = evT X * ξ x := by
    intro ξ X
    conv_lhs => rw [tangent_eq X]
    rw [map_smul, evT_apply, smul_eq_mul]
  rw [he]
  refine ⟨by simp, fun X => by simp [lie_Gm], fun ξ η h => ?_, fun X => ?_⟩
  · have h' := congrArg evT h
    simp [hx] at h'
    refine LinearMap.ext fun X => ?_
    rw [hξ ξ, hξ η]
    rcases h' with h' | h'
    · rw [h']
    · exact absurd h' hs
  · refine ⟨(evT X / (2 * s)) • evT, ?_⟩
    simp only [map_smul, LinearMap.rTensor_tmul, LinearMap.smul_apply, hx, smul_eq_mul, mul_one,
      TensorProduct.lid_tmul, smul_smul]
    rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hs)]
    exact (tangent_eq X).symm

variable {s : ℚ} (hs : s ≠ 0)

/-- The structure of a pattern for the multiplicative group and `r = s • x ⊗ x`. -/
abbrev torusBracket {n : ℕ} (P : GluingPattern n) :
    PoissonAlgebra ℚ (⨂[ℚ] _ : Fin n, O) :=
  P.fockRoslyBracket (G := Gm) (rTorus s) (isClassicalYangBaxter_rTorus s)
    (isInvariantPairing_rTorus hs) (isAdInvariant_Gm _)

/-- On the punctured torus the bracket of the two holonomies is `2 s` times their product. -/
theorem torus_value :
    (torusBracket hs puncturedTorus).bracket (hol (G := Gm) 0 (T 1)) (hol (G := Gm) 1 (T 1)) =
      (2 * s) • (hol (G := Gm) (0 : Fin 2) (T 1) * hol (G := Gm) 1 (T 1)) := by
  rw [torusBracket, bracket_puncturedTorus]
  simp only [rTorus, map_smul, TensorProduct.comm_tmul, TensorProduct.lift.tmul,
    LinearMap.compl₁₂_apply, LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.mul_apply',
    AlgHom.toLinearMap_apply, rightField_x_T, leftField_x_T, Int.cast_one, one_smul]
  module

/-- The bracket of the punctured torus is not zero. -/
theorem torus_ne_zero :
    (torusBracket hs puncturedTorus).bracket (hol (G := Gm) 0 (T 1)) (hol (G := Gm) 1 (T 1)) ≠
      0 := by
  rw [torus_value]
  obtain ⟨φ, hφ, -⟩ := exists_unique_algHom Gm ℚ (n := 2)
    (FreeGroup.lift fun _ => WithConv.toConv (Bialgebra.counitAlgHom ℚ O))
  intro h
  have h' := congrArg φ h
  simp only [map_smul, map_mul, map_zero, ← AlgHom.comp_apply] at h'
  rw [hφ 0, hφ 1] at h'
  have e : ∀ i : Fin 2, ((FreeGroup.lift fun _ =>
      WithConv.toConv (Bialgebra.counitAlgHom ℚ O)) (FreeGroup.of i)).ofConv (T 1) = (1 : ℚ) := by
    intro i
    erw [FreeGroup.lift_apply_of]
    exact counit_T' 1
  simp only [smul_eq_mul, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h'
  rcases h' with h' | h' | h'
  · exact hs h'
  · exact one_ne_zero ((e 0).symm.trans h')
  · exact one_ne_zero ((e 1).symm.trans h')

/-- Two unlinked handles of the multiplicative group commute. -/
theorem unlinked_value :
    (torusBracket hs (annulus.sum annulus)).bracket (hol (G := Gm) 0 (T 1))
      (hol (G := Gm) 1 (T 1)) = 0 := by
  rw [torusBracket, bracket_unlinked]
  simp [rTorus, rightField_x_T, leftField_x_T, -PiTensorProduct.singleAlgHom_apply]

end Torus

section GeneralLinear

open HopfAlgebra.GLTwoExample

/-- `2` is invertible in `ℚ`. -/
local instance invertibleTwoRatGL : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero

/-- The structure of a pattern for `GL₂` and its standard r-matrix. -/
abbrev glBracket {n : ℕ} (P : GluingPattern n) :
    PoissonAlgebra ℚ (⨂[ℚ] _ : Fin n, GLTwoExample.O) :=
  P.fockRoslyBracket (G := GL2) rStd isClassicalYangBaxter_rStd isInvariantPairing_rStd
    isAdInvariant_rStd

/-- A nonabelian value: on the annulus `{b, c} = (a - d) d`. -/
theorem gl_annulus_value :
    (glBracket annulus).bracket (hol (G := GL2) 0 (u 0 1)) (hol (G := GL2) 0 (u 1 0)) =
      (hol (G := GL2) (0 : Fin 1) (u 0 0) - hol (G := GL2) 0 (u 1 1)) *
        hol (G := GL2) 0 (u 1 1) := by
  rw [glBracket, bracket_hol]
  have h01 : annulus.foot (.inl 0) < annulus.foot (.inr 0) := annulus.lt 0
  simp only [ciliatedTensor, lt_irrefl, h01, lt_asymm h01, if_true, if_false,
    TensorProduct.antisymmPart, rStd, map_add, map_sub, map_neg, map_smul,
    TensorProduct.comm_tmul, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
    LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.mul_apply', AlgHom.toLinearMap_apply,
    rightField_E, leftField_E, Fin.isValue, Fin.reduceEq, if_true, if_false, map_zero, add_zero,
    zero_add, invOf_eq_inv]
  simp only [Algebra.smul_def, ← one_div]
  have hh : algebraMap ℚ (⨂[ℚ] _ : Fin 1, GLTwoExample.O) (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ (⨂[ℚ] _ : Fin 1, GLTwoExample.O)) 2, ← map_mul]
    norm_num
  linear_combination (hol (G := GL2) (0 : Fin 1) (u 1 1) * hol (G := GL2) 0 (u 0 0)) * hh

/-- A nonabelian value between unlinked handles: the flipped r-matrix, not the r-matrix, pairs
the conjugation fields of the first handle with those of the second. -/
theorem gl_unlinked_value :
    (glBracket (annulus.sum annulus)).bracket (hol (G := GL2) 0 (u 0 1))
        (hol (G := GL2) 1 (u 1 0)) =
      -(hol (G := GL2) (0 : Fin 2) (u 0 1) * hol (G := GL2) 1 (u 1 0)) +
        (hol (G := GL2) (0 : Fin 2) (u 1 1) - hol (G := GL2) 0 (u 0 0)) *
          (hol (G := GL2) (1 : Fin 2) (u 0 0) - hol (G := GL2) 1 (u 1 1)) := by
  rw [glBracket, bracket_unlinked]
  simp only [rStd, map_add, map_smul, TensorProduct.comm_tmul, TensorProduct.lift.tmul,
    LinearMap.compl₁₂_apply, LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.sub_apply,
    LinearMap.mul_apply', AlgHom.toLinearMap_apply, rightField_E, leftField_E, Fin.isValue,
    Fin.reduceEq, if_true, if_false, map_sub, sub_zero, zero_sub, map_neg, LinearMap.neg_apply]
  simp only [Algebra.smul_def]
  have hh : algebraMap ℚ (⨂[ℚ] _ : Fin 2, GLTwoExample.O) (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ (⨂[ℚ] _ : Fin 2, GLTwoExample.O)) 2, ← map_mul]
    norm_num
  linear_combination -(hol (G := GL2) (0 : Fin 2) (u 0 1) * hol (G := GL2) 1 (u 1 0)) * hh

end GeneralLinear

end GluingPattern.FockRoslySanity

end
