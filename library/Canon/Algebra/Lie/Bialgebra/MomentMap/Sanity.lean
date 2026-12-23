/-
Tests for multiplicative moment maps.
-/
import Canon.Algebra.Lie.Bialgebra.Dressing
import Canon.Algebra.Lie.Bialgebra.MomentMap
import Canon.Algebra.Lie.Bialgebra.QuasiPoisson.Sanity
import Canon.Lemmas.Lie.GeneralLinearTwoExample
import Canon.Lemmas.Lie.HeisenbergFields
import Canon.Lemmas.Lie.LogTorus
import Canon.Lemmas.Lie.SelfMomentMap

/-!
# Tests for `HopfAlgebra.PoissonGVariety.IsMomentMap`

* In general: the notion is `HopfAlgebra.IsMomentMapOfTensor` for the classical
  r-matrix `r = t + c` of a factorizable structure; the identity may be tested on any basis of
  the Lie algebra; pullbacks along a moment map Poisson-commute with invariant functions; the
  dressing field is the one of `HopfAlgebra.dressingField`, a derivation, with the value
  `r₊(ξ) - r₋(ξ)` at the unit.
* The orientation.  The bracket of a factorizable structure is `t^L - t^R`, left-invariant fields
  minus right-invariant fields (`sklyaninBracket_tmul`, `bracket_eq_of_isMomentMap`), and the
  conjugation action of a tangent vector `X` is the field `X^R - X^L`
  (`coactionField_conjCoaction`).  For `r = c` symmetric the dressing field of `ξ` is the sum of
  the two invariant fields of `(ξ ⊗ id) c`, and for `r = t` antisymmetric it is the conjugation
  field of `(ξ ⊗ id) t`.  With `G` acting on itself by conjugation, the identity map of `G`
  satisfies the moment map identity for the bivector `∑ c^{ab} e_a^L ∧ e_b^R - t^{ad}`
  (`sum_dressing_mul_conjugation`).  The structure of `(-c, t)` has the same Poisson-Lie group,
  and its moment maps are the maps that satisfy the identity with the two legs of `r` exchanged
  and the opposite sign (`isMomentMap_neg_iff`).
* The example of Ganev, Jordan and Safronov: for every factorizable structure, with `2`
  invertible, `G` under conjugation with the bracket of Semenov-Tian-Shansky is a Poisson
  `G`-variety and the identity map is a moment map (`isMomentMap_id`).  For `GL₂` with the
  standard structure, which is not commutative and has a nonzero twist, `{b, c} = (a - d) d`,
  and with the opposite twist in the dressing field the identity fails.
* For a pure tensor `r = v ⊗ w` the dressing field of `ξ` is `ξ(v) w^R + ξ(w) v^L`.  On the
  Heisenberg group, which is not commutative, it is computed on the three coordinates for
  `r = ∂_y ⊗ ∂_x`: there the two invariant fields of a tangent vector differ, the field of
  `r = ∂_x ⊗ ∂_y` kills `z`, and the value on `z` changes with the sign of the twist.  The
  bracket `t^L - t^R`, the conjugation coaction and the dressing field of a twist are computed
  there as well.
* The example is the log-canonical torus `(𝔾_m², {x, y} = x y)` of
  `Canon.Lemmas.Lie.LogTorus`, on which `𝔾_m` acts by scaling `x`.  The map `(x, y) ↦ y` is a
  moment map exactly for `c = -½ x ⊗ x` and `t = 0`; it is not one for `c = ½ x ⊗ x`, for which
  `(x, y) ↦ y⁻¹` is a moment map; the map `(x, y) ↦ x` is not equivariant, so it is not a moment
  map.  Two tests spell out the data of the example and the three terms of the identity.  The
  factorizable structures of `𝔾_m` are those with zero bracket, zero twist and `c ≠ 0`, and
  only these have moment maps.
-/

namespace HopfAlgebra.MomentMapSanity

open TensorProduct

universe u w

section General

variable {R : Type u} [CommRing R] {G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ}
  [Module.Free R (TangentLieAlgebra R G)] [Module.Finite R (TangentLieAlgebra R G)]
  {A : Type w} [CommRing A] [Algebra R A] {P : PoissonGroup R G}

/-- A moment map of a Poisson variety over a factorizable group is a
map satisfying `HopfAlgebra.IsMomentMapOfTensor`, for the
classical r-matrix `r = t + c`. -/
theorem isMomentMap_iff_isMomentMapOfTensor (X : PoissonGVariety G A P)
    (c t : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) (μ : FunctionAlgebra R G →ₐ[R] A) :
    X.IsMomentMap c t μ ↔ IsFactorizablePoissonGroup G P c t ∧
      IsMomentMapOfTensor X.coaction X.bracket (t + c) μ := by
  rw [isMomentMapOfTensor_iff_sum_dressingField G
    (Module.Free.chooseBasis R (TangentLieAlgebra R G))]
  rfl

/-- The choice of the basis is harmless: the condition may be tested on any basis `b` of the Lie
algebra, with its dual basis `b.coord`. -/
theorem isMomentMap_iff_of_basis {ι : Type*} [Fintype ι]
    (b : Module.Basis ι R (TangentLieAlgebra R G)) (X : PoissonGVariety G A P)
    (c t : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) (μ : FunctionAlgebra R G →ₐ[R] A) :
    X.IsMomentMap c t μ ↔ IsFactorizablePoissonGroup G P c t ∧
      X.coaction.toLinearMap ∘ₗ μ.toLinearMap = μ.toLinearMap.lTensor _ ∘ₗ conjCoaction ∧
      ∀ (h : FunctionAlgebra R G) (a : A), X.bracket (μ h) a =
        ∑ i, μ (PoissonGVariety.IsMomentMap.dressing c t (b.coord i) h) *
          X.toGVariety.action (b i) a := by
  rw [isMomentMap_iff_isMomentMapOfTensor,
    isMomentMapOfTensor_iff_sum_dressingField G b]
  rfl

/-- Pullbacks along a moment map Poisson-commute with the functions that are invariant under the
infinitesimal action of the Lie algebra. -/
theorem bracket_eq_zero_of_action_eq_zero (X : PoissonGVariety G A P)
    (c t : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) (μ : FunctionAlgebra R G →ₐ[R] A)
    (hμ : X.IsMomentMap c t μ) (a : A) (ha : ∀ x, X.toGVariety.action x a = 0)
    (h : FunctionAlgebra R G) : X.bracket (μ h) a = 0 := by
  rw [hμ.2.2 h a]
  exact Finset.sum_eq_zero fun i _ => by rw [ha, mul_zero]

omit [Module.Free R (TangentLieAlgebra R G)] [Module.Finite R (TangentLieAlgebra R G)]

/-- Link with the older part of the library: the dressing field of the factorizable structure of `c` and `t`
is `HopfAlgebra.dressingField` for `r = t + c`. -/
theorem dressing_eq_dressingField (c t : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G)
    (ξ : Module.Dual R (TangentLieAlgebra R G)) :
    PoissonGVariety.IsMomentMap.dressing c t ξ = dressingField G (t + c) ξ :=
  rfl

/-- The dressing field of a linear form is a vector field: it is a derivation of the ring of
functions of the group. -/
theorem dressing_mul (c t : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G)
    (ξ : Module.Dual R (TangentLieAlgebra R G)) (f g : FunctionAlgebra R G) :
    PoissonGVariety.IsMomentMap.dressing c t ξ (f * g) =
      f * PoissonGVariety.IsMomentMap.dressing c t ξ g +
        PoissonGVariety.IsMomentMap.dressing c t ξ f * g :=
  dressingField_mul G (t + c) ξ f g

/-- The value of the dressing field at the unit of the group is the tangent vector
`r₊(ξ) - r₋(ξ) = (ξ ⊗ id) r + (id ⊗ ξ) r` for `r = t + c`. -/
theorem counit_dressing (c t : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G)
    (ξ : Module.Dual R (TangentLieAlgebra R G)) (h : FunctionAlgebra R G) :
    Coalgebra.counit (R := R) (PoissonGVariety.IsMomentMap.dressing c t ξ h) =
      TangentLieAlgebra.toDual R G (TensorProduct.lid R _ (ξ.rTensor _ (t + c)) +
        TensorProduct.rid R _ (ξ.lTensor _ (t + c))) h := by
  rw [PoissonGVariety.IsMomentMap.dressing, LinearMap.sub_apply, map_sub,
    counit_rightInvariantField, counit_leftInvariantField]
  simp only [map_neg, map_add, LinearMap.neg_apply, LinearMap.add_apply, sub_neg_eq_add]

/-- The dressing field for a pure tensor `r = v ⊗ w`: there `r₊(ξ) = ξ(v) w` and
`r₋(ξ) = -ξ(w) v`, and the field of `ξ` is `ξ(v)` times the right-invariant field of `w` plus
`ξ(w)` times the left-invariant field of `v`. -/
theorem dressing_tmul (v w : TangentLieAlgebra R G) (ξ : Module.Dual R (TangentLieAlgebra R G)) :
    PoissonGVariety.IsMomentMap.dressing 0 (v ⊗ₜ[R] w) ξ =
      ξ v • rightInvariantField G w + ξ w • leftInvariantField G v := by
  simp only [PoissonGVariety.IsMomentMap.dressing, add_zero, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, TensorProduct.lid_tmul, TensorProduct.rid_tmul, map_smul, map_neg,
    sub_neg_eq_add]

end General

section Orientation

variable {R : Type u} [CommRing R] {G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ}
  {A : Type w} [CommRing A] [Algebra R A] {P : PoissonGroup R G}

/-- The bracket of a factorizable structure in terms of invariant vector fields: the Sklyanin
bracket of `Y ⊗ Z` is `Y^L ⊗ Z^L - Y^R ⊗ Z^R`, left-invariant fields minus right-invariant
fields. -/
theorem sklyaninBracket_tmul (Y Z : TangentLieAlgebra R G) (a b : FunctionAlgebra R G) :
    sklyaninBracket R G (Y ⊗ₜ[R] Z) a b =
      leftInvariantField G Y a * leftInvariantField G Z b -
        rightInvariantField G Y a * rightInvariantField G Z b := by
  have key : ∀ x y : FunctionAlgebra R G ⊗[R] FunctionAlgebra R G,
      (TensorProduct.rid R (FunctionAlgebra R G))
          (TensorProduct.map (LinearMap.mul' R (FunctionAlgebra R G))
            (TensorProduct.dualDistrib R _ _ (TangentLieAlgebra.toDual R G Y ⊗ₜ[R]
              TangentLieAlgebra.toDual R G Z))
            (TensorProduct.tensorTensorTensorComm R _ _ _ _ (x ⊗ₜ[R] y))) -
        (TensorProduct.lid R (FunctionAlgebra R G))
          (TensorProduct.map (TensorProduct.dualDistrib R _ _ (TangentLieAlgebra.toDual R G Y ⊗ₜ[R]
              TangentLieAlgebra.toDual R G Z)) (LinearMap.mul' R (FunctionAlgebra R G))
            (TensorProduct.tensorTensorTensorComm R _ _ _ _ (x ⊗ₜ[R] y))) =
      TensorProduct.lid R _ ((TangentLieAlgebra.toDual R G Y).rTensor _
          (TensorProduct.comm R _ _ x)) *
        TensorProduct.lid R _ ((TangentLieAlgebra.toDual R G Z).rTensor _
          (TensorProduct.comm R _ _ y)) -
      TensorProduct.lid R _ ((TangentLieAlgebra.toDual R G Y).rTensor _ x) *
        TensorProduct.lid R _ ((TangentLieAlgebra.toDual R G Z).rTensor _ y) := by
    intro x y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' =>
      simp only [TensorProduct.add_tmul, map_add, add_mul] at hx hx' ⊢
      linear_combination hx + hx'
    | tmul p q =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' =>
        simp only [TensorProduct.tmul_add, map_add, mul_add] at hy hy' ⊢
        linear_combination hy + hy'
      | tmul p' q' =>
        simp only [TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
          LinearMap.mul'_apply, TensorProduct.dualDistrib_apply, TensorProduct.rid_tmul,
          TensorProduct.lid_tmul, TensorProduct.comm_tmul, LinearMap.rTensor_tmul,
          smul_mul_smul_comm]
  simpa only [sklyaninBracket, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lcurry_apply,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    leftInvariantField, rightInvariantField, coactionField, LinearMap.mk₂_apply]
    using key (Coalgebra.comul a) (Coalgebra.comul b)

/-- The group of a Hamiltonian variety: if `μ` is a moment map for the structure of `c` and `t`,
the Poisson bracket of the group is that of the bivector `t^L - t^R`, the left-invariant fields
of the two legs of `t` minus their right-invariant fields. -/
theorem bracket_eq_of_isMomentMap [Module.Free R (TangentLieAlgebra R G)]
    [Module.Finite R (TangentLieAlgebra R G)] (X : PoissonGVariety G A P)
    (c t : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) (μ : FunctionAlgebra R G →ₐ[R] A)
    (hμ : X.IsMomentMap c t μ) (a b : FunctionAlgebra R G) :
    P.bracket a b =
      TensorProduct.lift ((LinearMap.mul R _).compl₁₂ ((leftInvariantField G).flip a)
          ((leftInvariantField G).flip b)) t -
        TensorProduct.lift ((LinearMap.mul R _).compl₁₂ ((rightInvariantField G).flip a)
          ((rightInvariantField G).flip b)) t := by
  have key : ∀ s : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G,
      sklyaninBracket R G s a b =
        TensorProduct.lift ((LinearMap.mul R _).compl₁₂ ((leftInvariantField G).flip a)
            ((leftInvariantField G).flip b)) s -
          TensorProduct.lift ((LinearMap.mul R _).compl₁₂ ((rightInvariantField G).flip a)
            ((rightInvariantField G).flip b)) s := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs']; ring
    | tmul Y Z =>
      simp only [sklyaninBracket_tmul, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
        LinearMap.flip_apply, LinearMap.mul_apply']
  rw [hμ.1.2.2, key]

/-- The infinitesimal conjugation action: through the conjugation coaction `h ↦ h₁ S(h₃) ⊗ h₂`,
the functions `h(g p g⁻¹)` of `(g, p)`, a tangent vector `X` acts on the functions of `G` by the
vector field `X^R - X^L`. -/
theorem coactionField_conjCoaction (X : TangentLieAlgebra R G) (f : FunctionAlgebra R G) :
    coactionField conjCoaction (TangentLieAlgebra.toDual R G X) f =
      rightInvariantField G X f - leftInvariantField G X f := by
  set D := TangentLieAlgebra.toDual R G X with hDdef
  have hD : ∀ a b, D (a * b) = Coalgebra.counit (R := R) a * D b +
      D a * Coalgebra.counit (R := R) b := X.2
  have h1 : D 1 = 0 := by simpa using hD 1 1
  -- a tangent vector at the unit changes sign under the inverse
  have hS : ∀ b, D (antipode R b) = -D b := by
    intro b
    have hmul : ∀ x : FunctionAlgebra R G ⊗[R] FunctionAlgebra R G,
        D (LinearMap.mul' R _ ((antipode R).rTensor _ x)) =
          D (antipode R (TensorProduct.rid R _ ((Coalgebra.counit (R := R)).lTensor _ x))) +
            D (TensorProduct.lid R _ ((Coalgebra.counit (R := R)).rTensor _ x)) := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]; abel
      | tmul p q =>
        simp only [LinearMap.rTensor_tmul, LinearMap.mul'_apply, hD, counit_antipode,
          LinearMap.lTensor_tmul, TensorProduct.rid_tmul, TensorProduct.lid_tmul, map_smul,
          smul_eq_mul]
        ring
    have e := hmul (Coalgebra.comul b)
    rw [mul_antipode_rTensor_comul_apply, Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero,
      Coalgebra.lTensor_counit_comul, Coalgebra.rTensor_counit_comul, TensorProduct.rid_tmul,
      TensorProduct.lid_tmul, one_smul] at e
    linear_combination -e
  have key : ∀ x : FunctionAlgebra R G ⊗[R] FunctionAlgebra R G,
      TensorProduct.lid R _ (D.rTensor _
        (TensorProduct.map (LinearMap.mul' R (FunctionAlgebra R G) ∘ₗ
            (antipode R).lTensor (FunctionAlgebra R G)) LinearMap.id
          ((TensorProduct.rightComm R _ _ _)
            ((Coalgebra.comul (R := R) (A := FunctionAlgebra R G)).rTensor _ x)))) =
        TensorProduct.lid R _ (D.rTensor _ (Coalgebra.comul (R := R)
          (TensorProduct.rid R _ ((Coalgebra.counit (R := R)).lTensor _ x)))) -
          TensorProduct.lid R _ (D.rTensor _ (TensorProduct.comm R _ _ x)) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; abel
    | tmul a b =>
      have inner : ∀ y : FunctionAlgebra R G ⊗[R] FunctionAlgebra R G,
          TensorProduct.lid R _ (D.rTensor _
            (TensorProduct.map (LinearMap.mul' R (FunctionAlgebra R G) ∘ₗ
                (antipode R).lTensor (FunctionAlgebra R G)) LinearMap.id
              ((TensorProduct.rightComm R _ _ _) (y ⊗ₜ[R] b)))) =
            Coalgebra.counit (R := R) b • TensorProduct.lid R _ (D.rTensor _ y) -
              D b • TensorProduct.lid R _ ((Coalgebra.counit (R := R)).rTensor _ y) := by
        intro y
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add y y' hy hy' =>
          simp only [TensorProduct.add_tmul, map_add, hy, hy', smul_add]; abel
        | tmul p q =>
          simp only [TensorProduct.rightComm_tmul, TensorProduct.map_tmul, LinearMap.comp_apply,
            LinearMap.lTensor_tmul, LinearMap.mul'_apply, LinearMap.id_apply,
            LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hD, hS, counit_antipode]
          module
      simp only [LinearMap.rTensor_tmul, inner, Coalgebra.rTensor_counit_comul,
        TensorProduct.lid_tmul, one_smul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
        map_smul, TensorProduct.comm_tmul]
  have h2 := key (Coalgebra.comul f)
  rw [Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul] at h2
  exact h2

/-- The symmetric part of the dressing field: for `r = c` symmetric the field of `ξ` is the sum
of the right-invariant and the left-invariant field of the tangent vector `(ξ ⊗ id) c`. -/
theorem dressing_of_comm_eq {c : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G}
    (hc : TensorProduct.comm R _ _ c = c) (ξ : Module.Dual R (TangentLieAlgebra R G)) :
    PoissonGVariety.IsMomentMap.dressing c 0 ξ =
      rightInvariantField G (TensorProduct.lid R _ (ξ.rTensor _ c)) +
        leftInvariantField G (TensorProduct.lid R _ (ξ.rTensor _ c)) := by
  rw [PoissonGVariety.IsMomentMap.dressing, zero_add, rid_lTensor_eq_lid_rTensor_comm, hc,
    map_neg, sub_neg_eq_add]

/-- The antisymmetric part of the dressing field: for `r = t` antisymmetric the field of `ξ` is
the vector field of the conjugation action of the tangent vector `(ξ ⊗ id) t`. -/
theorem dressing_of_comm_eq_neg {t : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G}
    (ht : TensorProduct.comm R _ _ t = -t) (ξ : Module.Dual R (TangentLieAlgebra R G))
    (f : FunctionAlgebra R G) :
    PoissonGVariety.IsMomentMap.dressing 0 t ξ f =
      coactionField conjCoaction
        (TangentLieAlgebra.toDual R G (TensorProduct.lid R _ (ξ.rTensor _ t))) f := by
  rw [coactionField_conjCoaction, PoissonGVariety.IsMomentMap.dressing, add_zero,
    rid_lTensor_eq_lid_rTensor_comm, ht]
  simp only [map_neg, neg_neg, LinearMap.sub_apply]

/-- The group as a Hamiltonian space of itself.  For a factorizable structure the identity map of
`G`, with `G` acting on itself by conjugation, satisfies the moment map identity
`{h, f} = ∑ i, ã(eⁱ).h · (e_i.f)` for the bracket of the bivector
`∑ c^{ab} e_a^L ∧ e_b^R - t^{ad}` of Semenov-Tian-Shansky, where `t^{ad}` is the image of `t`
under the infinitesimal conjugation action.  This fixes the two legs of `r` in the dressing
field: in terms of `HopfAlgebra.stsBracket`, whose first leg is right-invariant as in Ganev,
Jordan and Safronov, this bivector is that of `-c`, so with their bivector the identity is the
moment map of the structure of `(-c, t)`. -/
theorem sum_dressing_mul_conjugation {ι : Type*} [Fintype ι]
    (b : Module.Basis ι R (TangentLieAlgebra R G))
    {c t : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G}
    (ht : LieAlgebra.IsClassicalTwist R c t) (hAd : IsAdInvariant G c)
    (h f : FunctionAlgebra R G) :
    ∑ i, PoissonGVariety.IsMomentMap.dressing c t (b.coord i) h *
        coactionField conjCoaction (TangentLieAlgebra.toDual R G (b i)) f =
      stsBracket G (-c) h f - TensorProduct.lift ((LinearMap.mul R _).compl₁₂
        ((coactionField conjCoaction ∘ₗ TangentLieAlgebra.toDual R G).flip h)
        ((coactionField conjCoaction ∘ₗ TangentLieAlgebra.toDual R G).flip f)) t := by
  have hconj : coactionField conjCoaction ∘ₗ TangentLieAlgebra.toDual R G =
      rightInvariantField G - leftInvariantField G :=
    LinearMap.ext₂ fun X g => coactionField_conjCoaction X g
  rw [hconj]
  simp only [coactionField_conjCoaction]
  obtain ⟨⟨hcs, -, -⟩, hts, -⟩ := ht
  have hta := comm_eq_neg_of_mem_span hts
  -- the sum over the basis, for any `r`
  have hsum : ∀ (r : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G)
      (a : TangentLieAlgebra R G →ₗ[R] FunctionAlgebra R G),
      ∑ i, PoissonGVariety.IsMomentMap.dressing 0 r (b.coord i) h * a (b i) =
        TensorProduct.lift ((LinearMap.mul R _).compl₁₂ a ((rightInvariantField G).flip h) +
          (LinearMap.mul R _).compl₁₂ ((leftInvariantField G).flip h) a) r := by
    intro r a
    have hb : ∀ x : TangentLieAlgebra R G, ∑ i, b.coord i x • a (b i) = a x := by
      intro x
      conv_rhs => rw [← b.sum_repr x]
      simp only [map_sum, map_smul, Module.Basis.coord_apply]
    induction r using TensorProduct.induction_on with
    | zero => simp [PoissonGVariety.IsMomentMap.dressing]
    | add r r' hr hr' =>
      rw [map_add, ← hr, ← hr', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [PoissonGVariety.IsMomentMap.dressing, add_zero, map_add, LinearMap.add_apply,
        LinearMap.sub_apply, map_neg, LinearMap.neg_apply]
      ring
    | tmul v w =>
      simp only [dressing_tmul, LinearMap.add_apply, LinearMap.smul_apply, add_mul, smul_mul_assoc,
        Finset.sum_add_distrib, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
        LinearMap.flip_apply, LinearMap.mul_apply']
      simp only [← mul_smul_comm, ← Finset.mul_sum, hb]
      ring
  -- exchanging the two legs
  have hswap : ∀ (p q : TangentLieAlgebra R G →ₗ[R] FunctionAlgebra R G)
      (x : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G),
      TensorProduct.lift ((LinearMap.mul R _).compl₁₂ p q) (TensorProduct.comm R _ _ x) =
        TensorProduct.lift ((LinearMap.mul R _).compl₁₂ q p) x := by
    intro p q x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul v w =>
      simp only [TensorProduct.comm_tmul, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
        LinearMap.mul_apply', mul_comm]
  have hsts : ∀ x : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G,
      stsBracket G (-TensorProduct.comm R _ _ x) h f =
      TensorProduct.lift ((LinearMap.mul R _).compl₁₂ ((leftInvariantField G).flip h)
        ((rightInvariantField G).flip f)) x -
      TensorProduct.lift ((LinearMap.mul R _).compl₁₂ ((leftInvariantField G).flip f)
        ((rightInvariantField G).flip h)) x := by
    intro x
    rw [stsBracket]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, neg_add, LinearMap.add_apply, hx, hy]; ring
    | tmul v w =>
      simp only [TensorProduct.comm_tmul, map_neg, wedgeBracket, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply, LinearMap.neg_apply, LinearMap.sub_apply, LinearMap.compl₁₂_apply,
        LinearMap.flip_apply, LinearMap.mul_apply']
      ring
  have hdr : ∀ i, PoissonGVariety.IsMomentMap.dressing c t (b.coord i) =
      PoissonGVariety.IsMomentMap.dressing 0 (t + c) (b.coord i) := fun i => by
    simp only [PoissonGVariety.IsMomentMap.dressing, add_zero]
  simp only [hdr]
  have h1 := hsum (t + c) ((rightInvariantField G - leftInvariantField G).flip f)
  simp only [LinearMap.flip_apply, LinearMap.sub_apply] at h1
  have hstsc := hsts c
  rw [hcs] at hstsc
  rw [h1, map_add, hstsc]
  have hadd : ∀ (p q p' q' : TangentLieAlgebra R G →ₗ[R] FunctionAlgebra R G)
      (x : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G),
      TensorProduct.lift ((LinearMap.mul R _).compl₁₂ p q + (LinearMap.mul R _).compl₁₂ p' q') x =
        TensorProduct.lift ((LinearMap.mul R _).compl₁₂ p q) x +
          TensorProduct.lift ((LinearMap.mul R _).compl₁₂ p' q') x := by
    intro p q p' q' x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; ring
    | tmul v w => simp
  have hsubl : ∀ (p p' q : TangentLieAlgebra R G →ₗ[R] FunctionAlgebra R G)
      (x : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G),
      TensorProduct.lift ((LinearMap.mul R _).compl₁₂ (p - p') q) x =
        TensorProduct.lift ((LinearMap.mul R _).compl₁₂ p q) x -
          TensorProduct.lift ((LinearMap.mul R _).compl₁₂ p' q) x := by
    intro p p' q x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; ring
    | tmul v w => simp
  have hsubr : ∀ (p q q' : TangentLieAlgebra R G →ₗ[R] FunctionAlgebra R G)
      (x : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G),
      TensorProduct.lift ((LinearMap.mul R _).compl₁₂ p (q - q')) x =
        TensorProduct.lift ((LinearMap.mul R _).compl₁₂ p q) x -
          TensorProduct.lift ((LinearMap.mul R _).compl₁₂ p q') x := by
    intro p q q' x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; ring
    | tmul v w => simp [mul_sub]
  have hflip : ∀ g : FunctionAlgebra R G, (rightInvariantField G - leftInvariantField G).flip g =
      (rightInvariantField G).flip g - (leftInvariantField G).flip g := fun g => rfl
  have e1 := hswap ((rightInvariantField G).flip f) ((rightInvariantField G).flip h) t
  have e2 := hswap ((leftInvariantField G).flip f) ((rightInvariantField G).flip h) t
  have e3 := hswap ((leftInvariantField G).flip f) ((leftInvariantField G).flip h) c
  have e4 := hAd f h
  rw [hta, map_neg] at e1 e2
  rw [hcs] at e3
  simp only [hflip, hadd, hsubl, hsubr]
  linear_combination -e1 + e2 + e4 + e3

/-- The sign of `c` is not seen by the Poisson-Lie group: the structures of `(c, t)` and of
`(-c, t)`, that is of the classical r-matrices `r = t + c` and `-r₂₁ = t - c`, have the same
bracket `t^L - t^R`. -/
theorem isFactorizablePoissonGroup_neg_iff (P : PoissonGroup R G)
    (c t : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) :
    IsFactorizablePoissonGroup G P (-c) t ↔ IsFactorizablePoissonGroup G P c t := by
  have key : ∀ c : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G,
      IsFactorizablePoissonGroup G P c t → IsFactorizablePoissonGroup G P (-c) t := by
    rintro c ⟨⟨⟨hs, hinv, hbij⟩, hts, hyb⟩, hAd, hbr⟩
    refine ⟨⟨⟨by rw [map_neg, hs], fun x => by rw [lie_neg, hinv, neg_zero], ?_⟩, hts, ?_⟩,
      fun f h => by rw [map_neg, map_neg, hAd f h], hbr⟩
    · have : (fun ξ : Module.Dual R (TangentLieAlgebra R G) =>
          TensorProduct.lid R _ (ξ.rTensor _ (-c))) =
          (LinearEquiv.neg R : TangentLieAlgebra R G ≃ₗ[R] TangentLieAlgebra R G) ∘
            fun ξ => TensorProduct.lid R _ (ξ.rTensor _ c) := by
        funext ξ
        simp
      rw [this]
      exact (LinearEquiv.neg R).bijective.comp hbij
    · rw [hyb, LieAlgebra.cartanTrivector, LieAlgebra.cartanTrivector, TensorProduct.neg_tmul,
        TensorProduct.tmul_neg, neg_neg]
  exact ⟨fun h => by simpa using key (-c) h, key c⟩

/-- The other orientation.  With the two legs of `r = t + c` exchanged the field of `ξ` is
`((id ⊗ ξ) r)^R + ((ξ ⊗ id) r)^L`: it is minus the dressing field of `ξ` for `(-c, t)`. -/
theorem dressing_neg {c t : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G}
    (hc : TensorProduct.comm R _ _ c = c) (ht : TensorProduct.comm R _ _ t = -t)
    (ξ : Module.Dual R (TangentLieAlgebra R G)) :
    PoissonGVariety.IsMomentMap.dressing (-c) t ξ =
      -(rightInvariantField G (TensorProduct.rid R _ (ξ.lTensor _ (t + c))) +
        leftInvariantField G (TensorProduct.lid R _ (ξ.rTensor _ (t + c)))) := by
  have h1 : t + -c = -TensorProduct.comm R _ _ (t + c) := by rw [map_add, hc, ht]; abel
  have h2 : TensorProduct.comm R _ _ (t + -c) = -(t + c) := by
    rw [map_add, map_neg, hc, ht]; abel
  rw [PoissonGVariety.IsMomentMap.dressing, rid_lTensor_eq_lid_rTensor_comm ξ (t + -c), h2]
  simp only [h1, rid_lTensor_eq_lid_rTensor_comm, map_neg, neg_neg]
  abel

/-- The two orientations of the identity.  The moment maps of the structure `(-c, t)` are the
equivariant maps that satisfy the identity for `r = t + c` with the two legs of `r` exchanged in
the dressing field and with the opposite sign of the infinitesimal action:
`{μ(h), a} = -∑ i, μ((((id ⊗ eⁱ) r)^R + ((eⁱ ⊗ id) r)^L).h) · (e_i.a)`. -/
theorem isMomentMap_neg_iff [Module.Free R (TangentLieAlgebra R G)]
    [Module.Finite R (TangentLieAlgebra R G)] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι R (TangentLieAlgebra R G)) (X : PoissonGVariety G A P)
    (c t : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) (μ : FunctionAlgebra R G →ₐ[R] A) :
    X.IsMomentMap (-c) t μ ↔ IsFactorizablePoissonGroup G P c t ∧
      X.coaction.toLinearMap ∘ₗ μ.toLinearMap = μ.toLinearMap.lTensor _ ∘ₗ conjCoaction ∧
      ∀ (h : FunctionAlgebra R G) (a : A), X.bracket (μ h) a =
        -∑ i, μ (rightInvariantField G (TensorProduct.rid R _ ((b.coord i).lTensor _ (t + c))) h +
            leftInvariantField G (TensorProduct.lid R _ ((b.coord i).rTensor _ (t + c))) h) *
          X.toGVariety.action (b i) a := by
  rw [isMomentMap_iff_of_basis b, isFactorizablePoissonGroup_neg_iff]
  refine and_congr_right fun hP => and_congr_right fun _ => ?_
  have hd := fun i => dressing_neg hP.1.1.1 (comm_eq_neg_of_mem_span hP.1.2.1) (b.coord i)
  simp only [hd, LinearMap.neg_apply, LinearMap.add_apply, map_neg, neg_mul,
    Finset.sum_neg_distrib]

end Orientation

section Conjugation

variable {R : Type u} [CommRing R] {G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ}
  [Invertible (2 : R)]

/-- The group as a Poisson variety over itself: `G` with the conjugation action and the bracket of
Semenov-Tian-Shansky of `-c` minus `t^{ad}` is a Poisson `G`-variety for the bracket `t^L - t^R`
of the group.  Here conjugation is a Poisson action, which it would not be with `t` in place of
`-t` on the variety. -/
noncomputable def conjugationVariety (c t : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G)
    (ht : LieAlgebra.IsClassicalTwist R c t) (hAd : IsAdInvariant G c) :
    PoissonGVariety G (FunctionAlgebra R G) (twistGroup c t ht hAd) where
  coaction := ConjugationSanity.conjPoint
  coassoc := by
    rw [ConjugationSanity.conjPoint_toLinearMap, ← ConjugationSanity.conjCoaction_coassoc,
      ← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
    ext f
    simp
  counit := by
    rw [ConjugationSanity.conjPoint_toLinearMap]
    exact ConjugationSanity.conjCoaction_counit
  toPoissonAlgebra := selfPoisson c t ht hAd
  poissonAction f g := coaction_selfBracket hAd ConjugationSanity.conjPoint rfl f g

omit [Invertible (2 : R)] in
/-- The bracket of the group of a twist is the Sklyanin bracket. -/
theorem twistBracket_eq_sklyanin (t : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) :
    twistBracket t = sklyaninBracket R G t := by
  refine LinearMap.ext₂ fun a b => ?_
  induction t using TensorProduct.induction_on with
  | zero => simp [twistBracket]
  | add x y hx hy =>
    simp only [twistBracket, map_add, LinearMap.sub_apply, LinearMap.add_apply] at hx hy ⊢
    linear_combination hx + hy
  | tmul Y Z => simp [twistBracket, sklyaninBracket_tmul]

/-- The bracket of the variety is the one of `sum_dressing_mul_conjugation`. -/
theorem conjugationVariety_bracket {c : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G}
    {t : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G}
    (ht : LieAlgebra.IsClassicalTwist R c t) (hAd : IsAdInvariant G c)
    (h f : FunctionAlgebra R G) :
    (conjugationVariety c t ht hAd).bracket h f = stsBracket G (-c) h f -
      TensorProduct.lift ((LinearMap.mul R _).compl₁₂
        ((coactionField conjCoaction ∘ₗ TangentLieAlgebra.toDual R G).flip h)
        ((coactionField conjCoaction ∘ₗ TangentLieAlgebra.toDual R G).flip f)) t := by
  have hconj : coactionField conjCoaction ∘ₗ TangentLieAlgebra.toDual R G =
      rightInvariantField G - leftInvariantField G :=
    LinearMap.ext₂ fun X g => coactionField_conjCoaction X g
  rw [hconj]
  have hcs := ht.1.1
  have e : ∀ s : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G,
      LieAlgebra.bivectorBracket (rightInvariantField G - leftInvariantField G)
        (rightInvariantField G - leftInvariantField G) s h f =
      TensorProduct.lift ((LinearMap.mul R _).compl₁₂
        ((rightInvariantField G - leftInvariantField G).flip h)
        ((rightInvariantField G - leftInvariantField G).flip f)) s := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul x y => simp [sub_mul]
  have e' : ∀ s : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G,
      LieAlgebra.bivectorBracket (leftInvariantField G) (rightInvariantField G)
          (TensorProduct.comm R _ _ s) h f -
        LieAlgebra.bivectorBracket (rightInvariantField G) (leftInvariantField G) s h f =
      stsBracket G (-s) h f := by
    intro s
    rw [stsBracket]
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, neg_add, LinearMap.add_apply] at hx hy ⊢
      linear_combination hx + hy
    | tmul x y =>
      simp only [TensorProduct.comm_tmul, map_neg, wedgeBracket, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply, LinearMap.neg_apply, LinearMap.sub_apply, LinearMap.compl₁₂_apply,
        LinearMap.flip_apply, LinearMap.mul_apply', LieAlgebra.bivectorBracket_tmul]
      ring
  have ec := e' c
  rw [hcs] at ec
  show selfBracket c t h f = _
  rw [← e, ← ec]
  simp [selfBracket]

variable [Module.Free R (TangentLieAlgebra R G)] [Module.Finite R (TangentLieAlgebra R G)]

/-- The example of Ganev, Jordan and Safronov: for every factorizable structure the identity map
of `G`, with `G` acting on itself by conjugation, is a moment map. -/
theorem isMomentMap_id {c t : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G}
    (ht : LieAlgebra.IsClassicalTwist R c t) (hAd : IsAdInvariant G c) :
    (conjugationVariety c t ht hAd).IsMomentMap c t (AlgHom.id R _) := by
  refine ⟨⟨ht, hAd, twistBracket_eq_sklyanin t⟩, ?_, fun h a => ?_⟩
  · rw [AlgHom.toLinearMap_id, LinearMap.comp_id, LinearMap.lTensor_id, LinearMap.id_comp]
    exact ConjugationSanity.conjPoint_toLinearMap
  · rw [AlgHom.id_apply, conjugationVariety_bracket,
      ← sum_dressing_mul_conjugation (Module.Free.chooseBasis R (TangentLieAlgebra R G)) ht hAd]
    refine Finset.sum_congr rfl fun i _ => ?_
    show _ = _ * coactionField (conjugationVariety c t ht hAd).coaction.toLinearMap _ a
    rw [AlgHom.id_apply, show (conjugationVariety c t ht hAd).coaction.toLinearMap = conjCoaction
      from ConjugationSanity.conjPoint_toLinearMap]

/-- Proposition 2.6 of Ganev, Jordan and Safronov: a moment map is a Poisson morphism to the group
with the bracket of `conjugationVariety`, for the same `c` and `t`. -/
theorem bracket_map_map {A : Type w} [CommRing A] [Algebra R A] {P : PoissonGroup R G}
    (X : PoissonGVariety G A P) {c t : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G}
    (ht : LieAlgebra.IsClassicalTwist R c t) (hAd : IsAdInvariant G c)
    (μ : FunctionAlgebra R G →ₐ[R] A) (hμ : X.IsMomentMap c t μ)
    (h h' : FunctionAlgebra R G) :
    X.bracket (μ h) (μ h') = μ ((conjugationVariety c t ht hAd).bracket h h') := by
  have e : ∀ x : TangentLieAlgebra R G, X.toGVariety.action x (μ h') =
      μ ((conjugationVariety c t ht hAd).toGVariety.action x h') := by
    intro x
    have hm : X.coaction (μ h') = μ.toLinearMap.lTensor _ (conjCoaction h') :=
      LinearMap.congr_fun hμ.2.1 h'
    show coactionField X.coaction.toLinearMap _ (μ h') =
      μ (coactionField (conjugationVariety c t ht hAd).coaction.toLinearMap _ h')
    rw [show (conjugationVariety c t ht hAd).coaction.toLinearMap = conjCoaction
      from ConjugationSanity.conjPoint_toLinearMap]
    simp only [coactionField, LinearMap.mk₂_apply, AlgHom.toLinearMap_apply, hm]
    induction conjCoaction (R := R) h' using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul p q => simp
  have hid := (isMomentMap_id ht hAd).2.2 h h'
  rw [AlgHom.id_apply] at hid
  rw [hμ.2.2, hid, map_sum]
  simp only [AlgHom.id_apply, map_mul, e]

end Conjugation

section GeneralLinear

open GLTwoExample

/-- `2` is invertible in `ℚ`. -/
local instance invertibleTwoRat : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero

/-- Half the Casimir tensor of the trace form of `GL₂`. -/
noncomputable def cGL : gl ⊗[ℚ] gl :=
  (1 / 2 : ℚ) • (rStd + TensorProduct.comm ℚ gl gl rStd)

/-- The standard twist `½ (E₁₀ ⊗ E₀₁ - E₀₁ ⊗ E₁₀)` of `GL₂`. -/
noncomputable def tGL : gl ⊗[ℚ] gl :=
  (1 / 2 : ℚ) • (E 1 0 ⊗ₜ[ℚ] E 0 1 - E 0 1 ⊗ₜ[ℚ] E 1 0)

theorem tGL_add_cGL : tGL + cGL = rStd := by
  simp only [tGL, cGL, rStd, map_add, map_smul, TensorProduct.comm_tmul]
  module

theorem isClassicalTwist_GL : LieAlgebra.IsClassicalTwist ℚ cGL tGL := by
  obtain ⟨hs, hinv, hbij⟩ := isInvariantPairing_rStd
  have hc : LieAlgebra.IsInvariantPairing ℚ cGL := by
    refine ⟨?_, fun x => by rw [cGL, lie_smul, hinv, smul_zero], ?_⟩
    · rw [cGL, map_smul, hs]
    · have : (fun ξ : Module.Dual ℚ gl => TensorProduct.lid ℚ gl (ξ.rTensor gl cGL)) =
          (LinearEquiv.smulOfNeZero ℚ gl (1 / 2 : ℚ) (by norm_num)) ∘
            fun ξ => TensorProduct.lid ℚ gl (ξ.rTensor gl
              (rStd + TensorProduct.comm ℚ gl gl rStd)) := by
        funext ξ
        simp [cGL]
      rw [this]
      exact (LinearEquiv.bijective _).comp hbij
  refine ⟨hc, Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, rfl⟩), ?_⟩
  have hts : TensorProduct.comm ℚ gl gl tGL = -tGL := by
    simp only [tGL, map_smul, map_sub, TensorProduct.comm_tmul]
    module
  have h := LieAlgebra.yangBaxterTriple_add_smul hc.2.1 hts 1 1 1
  rw [one_smul, ← LieAlgebra.classicalYangBaxter_eq_triple, tGL_add_cGL,
    isClassicalYangBaxter_rStd] at h
  simp only [mul_one, sub_self, zero_add, one_smul] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem isAdInvariant_GL : IsAdInvariant GL2 cGL := fun f h => by
  rw [cGL, map_smul, map_smul, isAdInvariant_rStd f h]

instance : Module.Finite ℚ gl :=
  Module.Finite.of_basis
    (Module.Basis.mk (v := fun p : Fin 2 × Fin 2 => E p.1 p.2)
      (by
        rw [Fintype.linearIndependent_iff]
        intro g hg p
        have h := congrArg (fun Z : gl => TangentLieAlgebra.toDual ℚ GL2 Z (u p.1 p.2)) hg
        obtain ⟨i, j⟩ := p
        fin_cases i <;> fin_cases j <;>
          simpa [map_sum, toDual_E, Prod.ext_iff, Fintype.sum_prod_type, Fin.sum_univ_two] using h)
      (fun X _ => by
        rw [eq_sum X]
        exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, b), rfl⟩)))

/-- `GL₂` acting on itself by conjugation, with the standard factorizable structure: the group is
not commutative and the twist is not zero. -/
theorem isMomentMap_GL :
    (conjugationVariety cGL tGL isClassicalTwist_GL isAdInvariant_GL).IsMomentMap cGL tGL
      (AlgHom.id ℚ _) :=
  isMomentMap_id isClassicalTwist_GL isAdInvariant_GL

/-- The bracket of this Hamiltonian variety on the entries `b` and `c`: `{b, c} = (a - d) d`. -/
theorem isMomentMap_GL_value :
    (conjugationVariety cGL tGL isClassicalTwist_GL isAdInvariant_GL).bracket (u 0 1) (u 1 0) =
      (u 0 0 - u 1 1) * u 1 1 := by
  show selfBracket cGL tGL _ _ = _
  simp only [selfBracket, cGL, tGL, rStd, map_add, map_sub, map_smul, TensorProduct.comm_tmul,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LieAlgebra.bivectorBracket_tmul, rightField_E, leftField_E, Fin.isValue, Fin.reduceEq,
    if_true, if_false]
  simp only [Algebra.smul_def]
  have hh : algebraMap ℚ GLTwoExample.O (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ GLTwoExample.O) 2, ← map_mul]
    norm_num
  linear_combination (u 0 0 * u 1 1 - u 1 1 * u 1 1) * hh

/-- The sign of the twist is seen by this moment map: with `-t` in place of `t` in the dressing
field, that is with `r = c - t`, the sum over the basis is no longer the bracket.  The two differ
on the entries `b` and `c` by `(a - d)²`. -/
theorem isMomentMap_GL_neg_twist {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ gl) :
    ∑ i, PoissonGVariety.IsMomentMap.dressing cGL (-tGL) (b.coord i) (u 0 1) *
        coactionField conjCoaction (TangentLieAlgebra.toDual ℚ GL2 (b i)) (u 1 0) ≠
      (conjugationVariety cGL tGL isClassicalTwist_GL isAdInvariant_GL).bracket (u 0 1) (u 1 0) := by
  obtain ⟨hc, hts, hyb⟩ := isClassicalTwist_GL
  have ht' : LieAlgebra.IsClassicalTwist ℚ cGL (-tGL) :=
    ⟨hc, Submodule.neg_mem _ hts, by rw [classicalYangBaxter_neg, hyb]⟩
  intro hsum
  replace hsum := ((sum_dressing_mul_conjugation b ht' isAdInvariant_GL _ _).symm.trans
    hsum).trans (conjugationVariety_bracket isClassicalTwist_GL isAdInvariant_GL _ _)
  have hconj : coactionField (conjCoaction (R := ℚ) (H := FunctionAlgebra ℚ GL2)) ∘ₗ
      TangentLieAlgebra.toDual ℚ GL2 = rightInvariantField GL2 - leftInvariantField GL2 :=
    LinearMap.ext₂ fun X g => coactionField_conjCoaction X g
  erw [hconj] at hsum
  rw [map_neg, sub_neg_eq_add] at hsum
  simp only [tGL, map_smul, map_sub, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
    LinearMap.flip_apply, LinearMap.mul_apply', LinearMap.sub_apply, rightField_E, leftField_E,
    Fin.isValue, Fin.reduceEq, if_true, if_false, sub_zero] at hsum
  obtain ⟨φ, hφ⟩ : ∃ φ : GLTwoExample.O →ₐ[ℚ] ℚ,
      ∀ i j, φ (u i j) = if i = j then (if i = 0 then 2 else 1) else 0 :=
    ⟨HopfPoint.GLTwo.lift (fun i j => if i = j then (if i = 0 then 2 else 1) else 0) (by norm_num),
      fun i j => HopfPoint.GLTwo.lift_x _ _ i j⟩
  have h := congrArg φ hsum
  simp [map_add, map_sub, map_smul, map_mul, hφ] at h
  linarith

end GeneralLinear

section Heisenberg

open HeisenbergGroup

/-- A group that is not commutative: the Heisenberg group, with the coordinates `x, y, z`,
`Δ z = z ⊗ 1 + 1 ⊗ z + x ⊗ y`, and the coordinate tangent vectors `∂_x, ∂_y, ∂_z` at the unit.
Its right-invariant fields are `∂_x + y ∂_z`, `∂_y`, `∂_z` and its left-invariant fields are
`∂_x`, `∂_y + x ∂_z`, `∂_z`.  For `r = ∂_y ⊗ ∂_x`, so that `r₊(ξ) = ξ(∂_y) ∂_x` and
`r₋(ξ) = -ξ(∂_x) ∂_y`, the dressing field of `ξ` is `ξ(∂_y) (∂_x + y ∂_z) + ξ(∂_x) (∂_y + x ∂_z)`:
it sends `z` to `ξ(∂_y) y + ξ(∂_x) x`. -/
theorem dressing_heisenberg (ξ : Module.Dual ℚ (TangentLieAlgebra ℚ (grp ℚ))) (i j : Fin 3) :
    Coalgebra.comul (R := ℚ) (X ℚ 2) = X ℚ 2 ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] X ℚ 2 + X ℚ 0 ⊗ₜ[ℚ] X ℚ 1 ∧
      TangentLieAlgebra.toDual ℚ (grp ℚ) (tangent ℚ i) (X ℚ j) = (if i = j then 1 else 0) ∧
      PoissonGVariety.IsMomentMap.dressing 0 (tangent ℚ 1 ⊗ₜ[ℚ] tangent ℚ 0) ξ (X ℚ 2) =
        ξ (tangent ℚ 1) • X ℚ 1 + ξ (tangent ℚ 0) • X ℚ 0 := by
  refine ⟨comul_X_two ℚ, derivAt_X ℚ i j, ?_⟩
  simp only [PoissonGVariety.IsMomentMap.dressing, add_zero, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, TensorProduct.lid_tmul, TensorProduct.rid_tmul, map_smul, map_neg,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply,
    rightInvariantField_tangent_X, leftInvariantField_tangent_X]
  simp

/-- On the other two coordinates of the Heisenberg group the same dressing field, for
`r = ∂_y ⊗ ∂_x`, has the constant values `ξ(∂_y)` on `x` and `ξ(∂_x)` on `y`. -/
theorem dressing_heisenberg_coordinates (ξ : Module.Dual ℚ (TangentLieAlgebra ℚ (grp ℚ))) :
    PoissonGVariety.IsMomentMap.dressing 0 (tangent ℚ 1 ⊗ₜ[ℚ] tangent ℚ 0) ξ (X ℚ 0) =
        ξ (tangent ℚ 1) • (1 : CoordRing ℚ) ∧
      PoissonGVariety.IsMomentMap.dressing 0 (tangent ℚ 1 ⊗ₜ[ℚ] tangent ℚ 0) ξ (X ℚ 1) =
        ξ (tangent ℚ 0) • (1 : CoordRing ℚ) := by
  constructor <;>
  · simp only [PoissonGVariety.IsMomentMap.dressing, add_zero, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, TensorProduct.lid_tmul, TensorProduct.rid_tmul, map_smul, map_neg,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply,
      rightInvariantField_tangent_X, leftInvariantField_tangent_X]
    simp

/-- The two legs of `r` are not exchangeable, since the two translations differ: the
right-invariant field of `∂_y` and the left-invariant field of `∂_x` both kill `z`, so for
`r = ∂_x ⊗ ∂_y` the dressing field `ξ(∂_x) ∂_y + ξ(∂_y) ∂_x` of every `ξ` kills `z`. -/
theorem dressing_heisenberg_swap (ξ : Module.Dual ℚ (TangentLieAlgebra ℚ (grp ℚ))) :
    rightInvariantField (grp ℚ) (tangent ℚ 1) (X ℚ 2) = 0 ∧
      leftInvariantField (grp ℚ) (tangent ℚ 0) (X ℚ 2) = 0 ∧
      PoissonGVariety.IsMomentMap.dressing 0 (tangent ℚ 0 ⊗ₜ[ℚ] tangent ℚ 1) ξ (X ℚ 2) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [rightInvariantField_tangent_X]; simp
  · rw [leftInvariantField_tangent_X]; simp
  · simp only [PoissonGVariety.IsMomentMap.dressing, add_zero, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, TensorProduct.lid_tmul, TensorProduct.rid_tmul, map_smul, map_neg,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply,
      rightInvariantField_tangent_X, leftInvariantField_tangent_X]
    simp

/-- A symmetric and an antisymmetric part on the Heisenberg group: the right-invariant field of
`∂_x` sends `z` to `y`, the left-invariant field of `∂_y` sends `z` to `x`, and for
`c = ∂_x ⊗ ∂_y + ∂_y ⊗ ∂_x` and `t = ∂_y ⊗ ∂_x - ∂_x ⊗ ∂_y`, so that `r = t + c = 2 ∂_y ⊗ ∂_x`,
the dressing field of `ξ` sends `z` to `2 ξ(∂_y) y + 2 ξ(∂_x) x`. -/
theorem dressing_heisenberg_twist (ξ : Module.Dual ℚ (TangentLieAlgebra ℚ (grp ℚ))) :
    rightInvariantField (grp ℚ) (tangent ℚ 0) (X ℚ 2) = X ℚ 1 ∧
      leftInvariantField (grp ℚ) (tangent ℚ 1) (X ℚ 2) = X ℚ 0 ∧
      PoissonGVariety.IsMomentMap.dressing
          (tangent ℚ 0 ⊗ₜ[ℚ] tangent ℚ 1 + tangent ℚ 1 ⊗ₜ[ℚ] tangent ℚ 0)
          (tangent ℚ 1 ⊗ₜ[ℚ] tangent ℚ 0 - tangent ℚ 0 ⊗ₜ[ℚ] tangent ℚ 1) ξ (X ℚ 2) =
        (2 * ξ (tangent ℚ 1)) • X ℚ 1 + (2 * ξ (tangent ℚ 0)) • X ℚ 0 := by
  have hr : (tangent ℚ 1 ⊗ₜ[ℚ] tangent ℚ 0 - tangent ℚ 0 ⊗ₜ[ℚ] tangent ℚ 1) +
      (tangent ℚ 0 ⊗ₜ[ℚ] tangent ℚ 1 + tangent ℚ 1 ⊗ₜ[ℚ] tangent ℚ 0) =
      (2 : ℚ) • (tangent ℚ 1 ⊗ₜ[ℚ] tangent ℚ 0) := by
    rw [two_smul]; abel
  refine ⟨?_, ?_, ?_⟩
  · rw [rightInvariantField_tangent_X]; simp
  · rw [leftInvariantField_tangent_X]; simp
  · simp only [PoissonGVariety.IsMomentMap.dressing, hr, map_smul, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, TensorProduct.lid_tmul, TensorProduct.rid_tmul, map_neg,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply,
      rightInvariantField_tangent_X, leftInvariantField_tangent_X]
    simp [smul_smul]

/-- The sign of the twist is seen on the Heisenberg group: for the same `c` and the opposite
twist, so that `r = 2 ∂_x ⊗ ∂_y`, the dressing field of `ξ` is `2 ξ(∂_x) ∂_y + 2 ξ(∂_y) ∂_x`,
which kills `z`. -/
theorem dressing_heisenberg_neg (ξ : Module.Dual ℚ (TangentLieAlgebra ℚ (grp ℚ))) :
    PoissonGVariety.IsMomentMap.dressing
        (tangent ℚ 0 ⊗ₜ[ℚ] tangent ℚ 1 + tangent ℚ 1 ⊗ₜ[ℚ] tangent ℚ 0)
        (-(tangent ℚ 1 ⊗ₜ[ℚ] tangent ℚ 0 - tangent ℚ 0 ⊗ₜ[ℚ] tangent ℚ 1)) ξ (X ℚ 2) = 0 := by
  have hr : -(tangent ℚ 1 ⊗ₜ[ℚ] tangent ℚ 0 - tangent ℚ 0 ⊗ₜ[ℚ] tangent ℚ 1) +
      (tangent ℚ 0 ⊗ₜ[ℚ] tangent ℚ 1 + tangent ℚ 1 ⊗ₜ[ℚ] tangent ℚ 0) =
      (2 : ℚ) • (tangent ℚ 0 ⊗ₜ[ℚ] tangent ℚ 1) := by
    rw [two_smul]; abel
  simp only [PoissonGVariety.IsMomentMap.dressing, hr, map_smul, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, TensorProduct.lid_tmul, TensorProduct.rid_tmul, map_neg,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply,
    rightInvariantField_tangent_X, leftInvariantField_tangent_X]
  simp

/-- A twist on a group that is not commutative: `t = ∂_x ⊗ ∂_y - ∂_y ⊗ ∂_x` on the Heisenberg
group.  For its bracket `t^L - t^R` the left-invariant part of `{z, y}` is `0` and the
right-invariant part is `y`, the left-invariant part of `{z, x}` is `-x` and the right-invariant
part is `0`: so `{z, y} = -y`, `{z, x} = -x` and `{x, y} = 0`, and the first two change sign when
the two families of fields are exchanged.  Conjugation is
`(x, y, z) (x', y', z') (x, y, z)⁻¹ = (x', y', z' + x y' - y x')`, so that `∂_x` and `∂_y` act
on `z` through conjugation by `y` and `-x`; and the dressing field of `ξ` for `r = t`, the
conjugation field of `(ξ ⊗ id) t = ξ(∂_x) ∂_y - ξ(∂_y) ∂_x`, sends `z` to
`-ξ(∂_x) x - ξ(∂_y) y`. -/
theorem dressing_heisenberg_antisymmetric
    (ξ : Module.Dual ℚ (TangentLieAlgebra ℚ (grp ℚ))) :
    sklyaninBracket ℚ (grp ℚ) (tangent ℚ 0 ⊗ₜ[ℚ] tangent ℚ 1 - tangent ℚ 1 ⊗ₜ[ℚ] tangent ℚ 0)
        (X ℚ 2) (X ℚ 1) = -X ℚ 1 ∧
      sklyaninBracket ℚ (grp ℚ) (tangent ℚ 0 ⊗ₜ[ℚ] tangent ℚ 1 - tangent ℚ 1 ⊗ₜ[ℚ] tangent ℚ 0)
        (X ℚ 2) (X ℚ 0) = -X ℚ 0 ∧
      sklyaninBracket ℚ (grp ℚ) (tangent ℚ 0 ⊗ₜ[ℚ] tangent ℚ 1 - tangent ℚ 1 ⊗ₜ[ℚ] tangent ℚ 0)
        (X ℚ 0) (X ℚ 1) = 0 ∧
      conjCoaction (R := ℚ) (X ℚ 2) =
        1 ⊗ₜ[ℚ] X ℚ 2 + X ℚ 0 ⊗ₜ[ℚ] X ℚ 1 - X ℚ 1 ⊗ₜ[ℚ] X ℚ 0 ∧
      coactionField conjCoaction (TangentLieAlgebra.toDual ℚ (grp ℚ) (tangent ℚ 0)) (X ℚ 2) =
        X ℚ 1 ∧
      coactionField conjCoaction (TangentLieAlgebra.toDual ℚ (grp ℚ) (tangent ℚ 1)) (X ℚ 2) =
        -X ℚ 0 ∧
      PoissonGVariety.IsMomentMap.dressing 0
          (tangent ℚ 0 ⊗ₜ[ℚ] tangent ℚ 1 - tangent ℚ 1 ⊗ₜ[ℚ] tangent ℚ 0) ξ (X ℚ 2) =
        -(ξ (tangent ℚ 0) • X ℚ 0 + ξ (tangent ℚ 1) • X ℚ 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [map_sub, LinearMap.sub_apply, sklyaninBracket_tmul, rightInvariantField_tangent_X,
      leftInvariantField_tangent_X]
    simp
  · simp only [map_sub, LinearMap.sub_apply, sklyaninBracket_tmul, rightInvariantField_tangent_X,
      leftInvariantField_tangent_X]
    simp
  · simp only [map_sub, LinearMap.sub_apply, sklyaninBracket_tmul, rightInvariantField_tangent_X,
      leftInvariantField_tangent_X]
    simp
  · simp only [conjCoaction, LinearMap.comp_apply, LinearEquiv.coe_coe, comul_X_two, map_add,
      TensorProduct.add_tmul, LinearMap.rTensor_tmul, comul_X_zero, Bialgebra.comul_one,
      TensorProduct.rightComm_tmul, TensorProduct.map_tmul, LinearMap.lTensor_tmul,
      LinearMap.mul'_apply, LinearMap.id_apply, antipode_X_one, antipode_X_two,
      Algebra.TensorProduct.one_def, antipode_one, mul_one, one_mul, mul_neg,
      TensorProduct.neg_tmul, TensorProduct.add_tmul]
    abel
  · refine (coactionField_conjCoaction (G := grp ℚ) (tangent ℚ 0) (X ℚ 2)).trans ?_
    rw [rightInvariantField_tangent_X, leftInvariantField_tangent_X]
    simp
  · refine (coactionField_conjCoaction (G := grp ℚ) (tangent ℚ 1) (X ℚ 2)).trans ?_
    rw [rightInvariantField_tangent_X, leftInvariantField_tangent_X]
    simp
  · simp only [PoissonGVariety.IsMomentMap.dressing, add_zero, map_sub, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, TensorProduct.lid_tmul, TensorProduct.rid_tmul, map_smul, map_neg,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply,
      rightInvariantField_tangent_X, leftInvariantField_tangent_X]
    simp
    abel

end Heisenberg

section LogTorus

open LaurentPolynomial HopfAlgebra.LogTorus

/-- The moment maps `μ = y` of the log-canonical torus `(𝔾_m², {x, y} = x y)`, on which `𝔾_m`
acts by scaling `x`: the map `(x, y) ↦ y` is a moment map exactly for the factorizable structure
of `c = -½ x ⊗ x` with the twist `t = 0`. -/
theorem isMomentMap_logTorus_iff
    (c t : TangentLieAlgebra ℚ Gm ⊗[ℚ] TangentLieAlgebra ℚ Gm) :
    logPoisson.IsMomentMap c t momentGm ↔ c = rGm ∧ t = 0 := by
  rw [isMomentMap_iff_isMomentMapOfTensor]
  constructor
  · rintro ⟨⟨htw, -, -⟩, hm⟩
    obtain ⟨-, rfl⟩ := (isClassicalTwist_iff c t).1 htw
    obtain ⟨s, rfl⟩ := exists_eq_smul_tmul c
    rw [zero_add] at hm
    rw [(isMomentMapOfTensor_smul_iff s).1 hm]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨isClassicalTwist_smul_tmul (by norm_num), isAdInvariant_Gm _, ?_⟩, ?_⟩
    · rw [map_zero]
      rfl
    · rw [zero_add]
      exact isMomentMapOfTensor_logTorus

/-- A real example: on the log-canonical torus, with `𝔾_m` scaling `x`, the map `(x, y) ↦ y` is a
moment map for the factorizable structure of `c = -½ x ⊗ x` on `𝔾_m`. -/
theorem isMomentMap_logTorus : logPoisson.IsMomentMap rGm 0 momentGm :=
  (isMomentMap_logTorus_iff rGm 0).2 ⟨rfl, rfl⟩

/-- The identity fixes the sign of `c`: the same map is not a moment map for `c = ½ x ⊗ x`. -/
theorem not_isMomentMap_logTorus_neg : ¬ logPoisson.IsMomentMap (-rGm) 0 momentGm := by
  intro h
  have h1 := ((isMomentMap_logTorus_iff (-rGm) 0).1 h).1
  have h2 : (2 : ℚ) • rGm = 0 := by rw [two_smul]; nth_rewrite 1 [← h1]; exact neg_add_cancel _
  have h3 : rGm = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
  exact not_isClassicalTwist_zero 0 (h3 ▸ isMomentMap_logTorus.1.1)

/-- A map that is not equivariant is not a moment map: `(x, y) ↦ x` on the log-canonical torus,
which sends `T^n` to `x^n`. -/
theorem not_isMomentMap_logTorus_momentX :
    (∀ n : ℤ, momentX (T n) = AddMonoidAlgebra.single (n, (0 : ℤ)) 1) ∧
      ¬ logPoisson.IsMomentMap rGm 0 momentX :=
  ⟨momentX_T, fun h => scaleCoaction_comp_momentX_ne h.2.1⟩

/-- The example spelled out.  The Lie algebra of `𝔾_m` is spanned by `x = T d/dT`, the element
`c` is `-½ x ⊗ x`, the group carries the zero Poisson bracket and scales the coordinate `x` of the
torus, whose bracket is the log-canonical one,
`{x^a y^b, x^c y^d} = (a d - b c) • x^(a + c) y^(b + d)`, and `μ` sends `T^n` to `y^n`. -/
theorem isMomentMap_logTorus_data (n : ℤ) (α β : ℤ × ℤ) :
    logPoisson.IsMomentMap rGm 0 momentGm ∧
      TangentLieAlgebra.toDual ℚ Gm x (T n) = n ∧ rGm = (-(1 / 2) : ℚ) • x ⊗ₜ[ℚ] x ∧
      zeroPoissonGm.bracket = 0 ∧
      logPoisson.coaction (AddMonoidAlgebra.single β 1) =
        T β.1 ⊗ₜ AddMonoidAlgebra.single β 1 ∧
      logPoisson.bracket (AddMonoidAlgebra.single α 1) (AddMonoidAlgebra.single β 1) =
        AddMonoidAlgebra.single (α + β) ((α.1 * β.2 - α.2 * β.1 : ℤ) : ℚ) ∧
      momentGm (T n) = AddMonoidAlgebra.single ((0 : ℤ), n) 1 := by
  refine ⟨isMomentMap_logTorus, ?_, rfl, rfl, ?_, ?_, momentGm_T n⟩
  · rw [toDual_x, derivOne_T]
  · show scaleCoaction (AddMonoidAlgebra.single β 1) = _
    rw [scaleCoaction_single]
  · show logBracket (AddMonoidAlgebra.single α 1) (AddMonoidAlgebra.single β 1) = _
    rw [logBracket_single, mul_one, mul_one]
    rfl

/-- The terms of the identity in the example.  The dressing vector field of a linear form `ξ` is
`-ξ(x) • T ∂_T`, the generator `x` of the Lie algebra acts on the torus by `x ∂_x`, and
`{y^n, x^a y^b} = -n a • y^n x^a y^b`. -/
theorem isMomentMap_logTorus_values (ξ : Module.Dual ℚ (TangentLieAlgebra ℚ Gm)) (n : ℤ)
    (β : ℤ × ℤ) :
    logPoisson.IsMomentMap rGm 0 momentGm ∧
      PoissonGVariety.IsMomentMap.dressing rGm 0 ξ (T n) = -(ξ x * n) • T n ∧
      logPoisson.toGVariety.action x (AddMonoidAlgebra.single β 1) =
        (β.1 : ℚ) • AddMonoidAlgebra.single β 1 ∧
      logPoisson.bracket (momentGm (T n)) (AddMonoidAlgebra.single β 1) =
        -(n * β.1 : ℚ) • (momentGm (T n) * AddMonoidAlgebra.single β 1) := by
  refine ⟨isMomentMap_logTorus, ?_, ?_, ?_⟩
  · rw [dressing_eq_dressingField, zero_add, rGm, dressingField_smul_tmul_T]
    congr 1
    ring
  · show coactionField scaleCoaction.toLinearMap (TangentLieAlgebra.toDual ℚ Gm x)
      (AddMonoidAlgebra.single β 1) = _
    rw [action_x_single, AddMonoidAlgebra.smul_single', mul_one]
  · show logBracket (momentGm (T n)) (AddMonoidAlgebra.single β 1) = _
    rw [momentGm_T, logBracket_single, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.smul_single']
    congr 1
    simp only [omega]
    push_cast
    ring

/-- The normalisation of Ganev, Jordan and Safronov: for `GL₁ = 𝔾_m` their classical r-matrix is
`r = ½ x ⊗ x`, and for its factorizable structure the map `(x, y) ↦ y⁻¹` of the log-canonical
torus, which sends `T^n` to `y^(-n)`, is a moment map. -/
theorem isMomentMap_logTorus_momentInv :
    (∀ n : ℤ, momentInv (T n) = AddMonoidAlgebra.single ((0 : ℤ), -n) 1) ∧
      logPoisson.IsMomentMap ((1 / 2 : ℚ) • (x ⊗ₜ[ℚ] x)) 0 momentInv := by
  refine ⟨momentInv_T, ?_⟩
  rw [isMomentMap_iff_isMomentMapOfTensor]
  refine ⟨⟨isClassicalTwist_smul_tmul (by norm_num), isAdInvariant_Gm _, ?_⟩, ?_⟩
  · rw [map_zero]
    rfl
  · rw [zero_add]
    exact isMomentMapOfTensor_momentInv

/-- The factorizable structures of `𝔾_m`: the Poisson bracket is zero, the twist is zero and `c`
is a nonzero multiple of `x ⊗ x`. -/
theorem isFactorizablePoissonGroup_Gm_iff (P : PoissonGroup ℚ Gm)
    (c t : TangentLieAlgebra ℚ Gm ⊗[ℚ] TangentLieAlgebra ℚ Gm) :
    IsFactorizablePoissonGroup Gm P c t ↔
      P.bracket = 0 ∧ t = 0 ∧ ∃ s : ℚ, s ≠ 0 ∧ c = s • (x ⊗ₜ[ℚ] x) := by
  constructor
  · rintro ⟨htw, -, hbr⟩
    obtain ⟨hc, rfl⟩ := (isClassicalTwist_iff c t).1 htw
    obtain ⟨s, rfl⟩ := exists_eq_smul_tmul c
    exact ⟨by rw [hbr, map_zero], rfl, s, fun hs => hc (by rw [hs, zero_smul]), rfl⟩
  · rintro ⟨hbr, rfl, s, hs, rfl⟩
    exact ⟨isClassicalTwist_smul_tmul hs, isAdInvariant_Gm _, by rw [hbr, map_zero]⟩

/-- Moment maps over `𝔾_m`: whatever the Poisson variety and the map, a moment map for the
structure of `c` and `t` exists only if the bracket of the group is zero, the twist is zero and
`c` is a nonzero multiple of `x ⊗ x`. -/
theorem isMomentMap_Gm {A : Type w} [CommRing A] [Algebra ℚ A] {P : PoissonGroup ℚ Gm}
    (X : PoissonGVariety Gm A P) (c t : TangentLieAlgebra ℚ Gm ⊗[ℚ] TangentLieAlgebra ℚ Gm)
    (μ : O →ₐ[ℚ] A) (hμ : X.IsMomentMap c t μ) :
    P.bracket = 0 ∧ t = 0 ∧ ∃ s : ℚ, s ≠ 0 ∧ c = s • (x ⊗ₜ[ℚ] x) :=
  (isFactorizablePoissonGroup_Gm_iff P c t).1 hμ.1

/-- The degenerate element `c = 0` has no moment map: it gives no factorizable structure. -/
theorem not_isMomentMap_zero {A : Type w} [CommRing A] [Algebra ℚ A] {P : PoissonGroup ℚ Gm}
    (X : PoissonGVariety Gm A P) (t : TangentLieAlgebra ℚ Gm ⊗[ℚ] TangentLieAlgebra ℚ Gm)
    (μ : O →ₐ[ℚ] A) : ¬ X.IsMomentMap 0 t μ := fun h =>
  not_isClassicalTwist_zero t h.1.1

end LogTorus

end HopfAlgebra.MomentMapSanity
