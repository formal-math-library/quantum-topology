/-
Tests for the triplets of a morphism out of a Drinfeld double and of an R-matrix.
-/
import Canon.Hopf.DoubleTriplet
import Canon.Lemmas.HandleCalculus.Triplets.CyclicRMatrix
import Canon.Lemmas.HandleCalculus.Triplets.DoubleAlgebras
import Canon.Lemmas.HandleCalculus.Triplets.DoubleMorphisms
import Canon.Lemmas.HandleCalculus.Triplets.DoubletMaps
import Canon.Lemmas.Hopf.KleinFour
import Canon.Lemmas.Hopf.RMatrixExamples
import Canon.Lemmas.Hopf.TripletToDouble

/-!
# Tests for triplets from Drinfeld doubles

* Values: the three pairings, the reversed product and coproducts of the first two algebras.
* Link: the triplet of an R-matrix is that of any morphism `q ⊗ h ↦ (q ⊗ id) R * h`.
* Properties: the pairings give back the morphism, and the products of the first and the third
  algebra are read in them.
* The morphism of an R-matrix is built and gives that triplet; a morphism out of the double is
  the product of its restrictions, which are morphisms of Hopf algebras; a morphism out of the
  double of the Klein four-group.
* Examples: the identity of a double, whose two restrictions give back the evaluation; the
  counit of a double, where the third algebra alone is one-dimensional; the R-matrix of the Klein
  four-group, where the third pairing is not symmetric; the trivial R-matrix of a cocommutative
  algebra, where it is the product of the counits; the cyclic triplet of `ℤ/N` for every `N`.
-/

namespace Hopf.DoubleTripletSanity

noncomputable section

open TensorProduct Coalgebra

universe u

variable {k H K : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  [Ring K] [HopfAlgebra k K] [FiniteDimensional k K]

/-- Value. The evaluation, and forms on `K` evaluated at the images of elements and of forms. -/
theorem doubleTriplet_values (φ : DrinfeldDouble k H →ₐc[k] K) (q : Dual k H) (h : H)
    (p : Dual k K) :
    (doubleTriplet φ).pairAB q h = q h ∧
      (doubleTriplet φ).pairBC h p = p (φ (DrinfeldDouble.inr k H h)) ∧
      (doubleTriplet φ).pairCA p q = p (φ (DrinfeldDouble.inl k H q)) :=
  ⟨rfl, rfl, rfl⟩

/-- Value. The products and coproducts of the three algebras: the forms on `H` with both
reversed, `H` with the coproduct reversed, and the forms on `K`. -/
theorem doubleTriplet_algebras (φ : DrinfeldDouble k H →ₐc[k] K) :
    (doubleTriplet φ).algA = HopfAlgCat.of k (OpCop k (Dual k H)) ∧
      (doubleTriplet φ).algB = HopfAlgCat.of k (Cop k H) ∧
      (doubleTriplet φ).algC = HopfAlgCat.of k (Dual k K) :=
  ⟨rfl, rfl, rfl⟩

/-- Value. The triplet of an R-matrix: two evaluations and `(p, q) ↦ (q ⊗ p) R`, on the same
algebras as the triplet of a morphism to `H`. -/
theorem quasitriangularTriplet_values {R : H ⊗[k] H} (hR : IsUniversalRMatrix k R) (q : Dual k H)
    (h : H) (p : Dual k H) :
    (quasitriangularTriplet hR).pairAB q h = q h ∧
      (quasitriangularTriplet hR).pairBC h p = p h ∧
      (quasitriangularTriplet hR).pairCA p q = Dual.dualDistrib k H (q ⊗ₜ p) R ∧
      (quasitriangularTriplet hR).algA = HopfAlgCat.of k (OpCop k (Dual k H)) ∧
      (quasitriangularTriplet hR).algB = HopfAlgCat.of k (Cop k H) := by
  refine ⟨rfl, rfl, ?_, rfl, rfl⟩
  change Dual.linearEquiv k H p (evalFst k H R q) = _
  generalize R = X
  induction X with
  | zero => simp [evalFst_zero]
  | tmul a b => simp
  | add x y hx hy => rw [evalFst_add, map_add, map_add, hx, hy]

/-- Link. The triplet of an R-matrix is the triplet of a morphism that is the identity on `H`
and `q ↦ (q ⊗ id) R` on forms. -/
theorem quasitriangularTriplet_eq_doubleTriplet {R : H ⊗[k] H} (hR : IsUniversalRMatrix k R)
    (φ : DrinfeldDouble k H →ₐc[k] H) (hr : ∀ h, φ (DrinfeldDouble.inr k H h) = h)
    (hl : ∀ q, φ (DrinfeldDouble.inl k H q) = evalFst k H R q) (q : Dual k H) (h : H)
    (p : Dual k H) :
    (quasitriangularTriplet hR).pairBC h p = (doubleTriplet φ).pairBC h p ∧
      (quasitriangularTriplet hR).pairCA p q = (doubleTriplet φ).pairCA p q :=
  ⟨(congrArg p (hr h)).symm, (congrArg p (hl q)).symm⟩

/-- Link. The morphism `φ_H : q ⊗ h ↦ (q ⊗ id) R * h` of a universal R-matrix is a morphism of
bialgebras out of the double, and its triplet has the pairings of that of the R-matrix. -/
theorem exists_doubleTriplet_quasitriangular {R : H ⊗[k] H} (hR : IsUniversalRMatrix k R) :
    ∃ φ : DrinfeldDouble k H →ₐc[k] H,
      (∀ (q : Dual k H) (h : H), φ (DrinfeldDouble.inl k H q * DrinfeldDouble.inr k H h) =
        evalFst k H R q * h) ∧
      ∀ (q : Dual k H) (h : H) (p : Dual k H),
        (doubleTriplet φ).pairAB q h = (quasitriangularTriplet hR).pairAB q h ∧
          (doubleTriplet φ).pairBC h p = (quasitriangularTriplet hR).pairBC h p ∧
          (doubleTriplet φ).pairCA p q = (quasitriangularTriplet hR).pairCA p q := by
  obtain ⟨φ, h1, h2⟩ := hR.isTriplet_evalFst.exists_doubleHom
  have hr : ∀ h, φ (DrinfeldDouble.inr k H h) = h := fun h => LinearMap.congr_fun h2 h
  have hl : ∀ q, φ (DrinfeldDouble.inl k H q) = evalFst k H R q := fun q =>
    LinearMap.congr_fun h1 q
  refine ⟨φ, fun q h => by rw [map_mul, hl, hr], fun q h p => ⟨rfl, ?_⟩⟩
  have e := quasitriangularTriplet_eq_doubleTriplet hR φ hr hl q h p
  exact ⟨e.1.symm, e.2.symm⟩

/-- Property. The restrictions of a morphism out of the double to the forms and to `H` are
morphisms of Hopf algebras, out of `H*cop` and `H`, and the morphism is their product. -/
theorem doubleTriplet_restrictions (φ : DrinfeldDouble k H →ₐc[k] K) :
    let φ₁ : Module.Dual k H →ₗ[k] K :=
      (φ : DrinfeldDouble k H →ₗ[k] K) ∘ₗ DrinfeldDouble.dualInclusion k H
    (∀ l l' : Module.Dual k H,
        φ₁ (LinearMap.mul' k k ∘ₗ TensorProduct.map l l' ∘ₗ Coalgebra.comul) = φ₁ l * φ₁ l') ∧
      φ₁ (Coalgebra.counit (R := k) (A := H)) = 1 ∧
      (∀ (l : Module.Dual k H) (t : Module.Dual k H ⊗[k] Module.Dual k H),
        (∀ a b : H, TensorProduct.dualDistrib k H H t (a ⊗ₜ[k] b) = l (b * a)) →
          Coalgebra.comul (R := k) (φ₁ l) = TensorProduct.map φ₁ φ₁ t) ∧
      (∀ l : Module.Dual k H, Coalgebra.counit (R := k) (φ₁ l) = l 1) ∧
      (∃ φ₂ : H →ₐc[k] K, ∀ h, φ₂ h = φ (DrinfeldDouble.inrBialgHom k H h)) ∧
      ∀ (l : Module.Dual k H) (h : H),
        φ (DrinfeldDouble.dualInclusion k H l * DrinfeldDouble.inrBialgHom k H h) =
          φ₁ l * φ (DrinfeldDouble.inrBialgHom k H h) :=
  HandleCalculus.double_restrictions φ

/-- Property. A form on `K` at the image of `q h` is the sum over its coproduct of the third
pairing at `q` times the second at `h`: the morphism is the product of its restrictions. -/
theorem doubleTriplet_apply_mul (φ : DrinfeldDouble k H →ₐc[k] K) (q : Dual k H) (h : H)
    (p : Dual k K) :
    p (φ (DrinfeldDouble.inl k H q * DrinfeldDouble.inr k H h)) = ∑ i ∈ (ℛ k p).index,
      (doubleTriplet φ).pairCA ((ℛ k p).left i) q *
        (doubleTriplet φ).pairBC h ((ℛ k p).right i) :=
  HandleCalculus.apply_inl_mul_inr_eq_sum φ q h p

/-- Property. The restrictions `φ₁` and `φ₂` are morphisms of Hopf algebras out of `H*cop` and
`H`, they give the second and third pairing, and the morphism is their product. -/
theorem doubleTriplet_hopfMaps (φ : DrinfeldDouble k H →ₐc[k] K) :
    ∃ (φ₁ : Cop k (Dual k H) →ₐc[k] K) (φ₂ : H →ₐc[k] K),
      (∀ (q : Dual k H) (p : Dual k K), (doubleTriplet φ).pairCA p q = p (φ₁ q)) ∧
        (∀ (h : H) (p : Dual k K), (doubleTriplet φ).pairBC h p = p (φ₂ h)) ∧
        (∀ (q : Dual k H) (h : H),
          φ (DrinfeldDouble.inl k H q * DrinfeldDouble.inr k H h) = φ₁ q * φ₂ h) ∧
        (∀ q, φ₁ (HopfAlgebra.antipode k q) = HopfAlgebra.antipode k (φ₁ q)) ∧
        ∀ h, φ₂ (HopfAlgebra.antipode k h) = HopfAlgebra.antipode k (φ₂ h) :=
  HandleCalculus.exists_restrictions_doubleTriplet φ

/-- Property. The pairings of the triplet determine the morphism out of the double. -/
theorem doubleTriplet_determines {φ ψ : DrinfeldDouble k H →ₐc[k] K}
    (hBC : ∀ (h : H) (p : Dual k K),
      (doubleTriplet φ).pairBC h p = (doubleTriplet ψ).pairBC h p)
    (hCA : ∀ (p : Dual k K) (q : Dual k H),
      (doubleTriplet φ).pairCA p q = (doubleTriplet ψ).pairCA p q) : φ = ψ :=
  HandleCalculus.eq_of_doubleTriplet_pairings hBC hCA

/-- Property. In the first algebra forms on `H` multiply in the reversed order. -/
theorem doubleTriplet_mul_first (φ : DrinfeldDouble k H →ₐc[k] K)
    (x y : (doubleTriplet φ).algA) (h : H) :
    (doubleTriplet φ).pairAB (x * y) h = ∑ i ∈ (ℛ k h).index,
      (doubleTriplet φ).pairAB y ((ℛ k h).left i) *
        (doubleTriplet φ).pairAB x ((ℛ k h).right i) :=
  HandleCalculus.doubleTriplet_mul_algA φ x y h

/-- Property. In the third algebra forms on `K` multiply in their own order. -/
theorem doubleTriplet_mul_third (φ : DrinfeldDouble k H →ₐc[k] K)
    (p q : (doubleTriplet φ).algC) (h : H) :
    (doubleTriplet φ).pairBC h (p * q) = ∑ i ∈ (ℛ k h).index,
      (doubleTriplet φ).pairBC ((ℛ k h).left i) p *
        (doubleTriplet φ).pairBC ((ℛ k h).right i) q :=
  HandleCalculus.doubleTriplet_mul_algC φ p q h

/-- Example. For the identity of a double the second pairing sees `H` and the third the forms
on `H`: with the counit of `H` in the second factor it gives back the evaluation. -/
theorem doubleTriplet_id (q : Dual k H) (h : H) :
    (doubleTriplet (BialgHom.id k (DrinfeldDouble k H))).pairBC h
        ((Dual.linearEquiv k (DrinfeldDouble k H)).symm (LinearMap.mul' k k ∘ₗ
          TensorProduct.map (Dual.counit k H) (Dual.linearEquiv k H q))) = q h := by
  change LinearMap.mul' k k (TensorProduct.map _ _ ((1 : Dual k H) ⊗ₜ[k] h)) = _
  rw [TensorProduct.map_tmul, LinearMap.mul'_apply, Dual.counit_one, one_mul]
  rfl

/-- Example. For a cocommutative algebra `1 ⊗ 1` is universal, and in its triplet the third
pairing is the product of the two counits. -/
theorem quasitriangularTriplet_one [Coalgebra.IsCocomm k H] :
    ∃ hR : IsUniversalRMatrix k (1 : H ⊗[k] H),
      ∀ q p : Dual k H, (quasitriangularTriplet hR).pairCA p q = q 1 * p 1 := by
  refine ⟨isUniversalRMatrix_one_iff.2 (Coalgebra.comm_comul k), fun q p => ?_⟩
  change Dual.linearEquiv k H p (evalFst k H (1 : H ⊗[k] H) q) = _
  rw [Algebra.TensorProduct.one_def, evalFst_tmul, map_smul, smul_eq_mul]
  rfl

/-- One half, for the R-matrix of the Klein four-group over `ℚ`. -/
private local instance : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero

/-- Example. The R-matrix `½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)` of the Klein four-group is
universal. -/
theorem isUniversalRMatrix_klein :
    IsUniversalRMatrix ℚ (Bicharacter.rMatrix ℚ (KleinFour.genA ℚ) (KleinFour.genB ℚ)) :=
  Bicharacter.isUniversalRMatrix_rMatrix (KleinFour.isGroupLikeElem_genA ℚ)
    (KleinFour.isGroupLikeElem_genB ℚ) (KleinFour.genA_mul_self ℚ) (KleinFour.genB_mul_self ℚ)

/-- Example. The R-matrix `½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)` of the Klein four-group is
universal, and in its triplet the third pairing takes the value `-1` at the characters `(p, q)` that are `-1` on `b`, respectively
on `a`, and the value `1` at the two in the other order. -/
theorem quasitriangularTriplet_klein :
    ∃ hR : IsUniversalRMatrix ℚ (Bicharacter.rMatrix ℚ (KleinFour.genA ℚ) (KleinFour.genB ℚ)),
      (quasitriangularTriplet hR).pairCA
          ((Dual.linearEquiv ℚ _).symm
            ((MonoidAlgebra.basis _ ℚ).constr ℚ fun g : ℤˣ × ℤˣ => ((g.2 : ℤ) : ℚ)))
          ((Dual.linearEquiv ℚ _).symm
            ((MonoidAlgebra.basis _ ℚ).constr ℚ fun g : ℤˣ × ℤˣ => ((g.1 : ℤ) : ℚ))) = -1 ∧
      (quasitriangularTriplet hR).pairCA
          ((Dual.linearEquiv ℚ _).symm
            ((MonoidAlgebra.basis _ ℚ).constr ℚ fun g : ℤˣ × ℤˣ => ((g.1 : ℤ) : ℚ)))
          ((Dual.linearEquiv ℚ _).symm
            ((MonoidAlgebra.basis _ ℚ).constr ℚ fun g : ℤˣ × ℤˣ => ((g.2 : ℤ) : ℚ))) = 1 := by
  refine ⟨isUniversalRMatrix_klein, ?_⟩
  have v : ∀ (F : ℤˣ × ℤˣ → ℚ) (g : ℤˣ × ℤˣ),
      (MonoidAlgebra.basis _ ℚ).constr ℚ F (MonoidAlgebra.single g (1 : ℚ)) = F g := fun F g => by
    rw [← MonoidAlgebra.basis_apply, Module.Basis.constr_basis]
  rw [(quasitriangularTriplet_values isUniversalRMatrix_klein _ 1 _).2.2.1,
    (quasitriangularTriplet_values isUniversalRMatrix_klein _ 1 _).2.2.1]
  simp [Bicharacter.rMatrix, Bicharacter.tensor, KleinFour.genA, KleinFour.genB,
    MonoidAlgebra.one_def, MonoidAlgebra.of_apply, v, map_sub, map_add]
  norm_num

/-- Example. The triplet of the morphism `φ_H` of the Klein four-group with that R-matrix: there
is a morphism out of the double that is `q ↦ (q ⊗ id) R` on forms and the identity on the group,
and for each of them the third pairing tells the two orders of the characters apart. -/
theorem doubleTriplet_klein :
    (∃ φ : DrinfeldDouble ℚ (MonoidAlgebra ℚ (ℤˣ × ℤˣ)) →ₐc[ℚ] MonoidAlgebra ℚ (ℤˣ × ℤˣ),
      (∀ h, φ (DrinfeldDouble.inr ℚ _ h) = h) ∧
        ∀ q, φ (DrinfeldDouble.inl ℚ _ q) = evalFst ℚ _
          (Bicharacter.rMatrix ℚ (KleinFour.genA ℚ) (KleinFour.genB ℚ)) q) ∧
    ∀ φ : DrinfeldDouble ℚ (MonoidAlgebra ℚ (ℤˣ × ℤˣ)) →ₐc[ℚ] MonoidAlgebra ℚ (ℤˣ × ℤˣ),
      (∀ h, φ (DrinfeldDouble.inr ℚ _ h) = h) →
      (∀ q, φ (DrinfeldDouble.inl ℚ _ q) = evalFst ℚ _
        (Bicharacter.rMatrix ℚ (KleinFour.genA ℚ) (KleinFour.genB ℚ)) q) →
      (doubleTriplet φ).pairCA
          ((Dual.linearEquiv ℚ _).symm
            ((MonoidAlgebra.basis _ ℚ).constr ℚ fun g : ℤˣ × ℤˣ => ((g.2 : ℤ) : ℚ)))
          ((Dual.linearEquiv ℚ _).symm
            ((MonoidAlgebra.basis _ ℚ).constr ℚ fun g : ℤˣ × ℤˣ => ((g.1 : ℤ) : ℚ))) = -1 ∧
      (doubleTriplet φ).pairCA
          ((Dual.linearEquiv ℚ _).symm
            ((MonoidAlgebra.basis _ ℚ).constr ℚ fun g : ℤˣ × ℤˣ => ((g.1 : ℤ) : ℚ)))
          ((Dual.linearEquiv ℚ _).symm
            ((MonoidAlgebra.basis _ ℚ).constr ℚ fun g : ℤˣ × ℤˣ => ((g.2 : ℤ) : ℚ))) = 1 := by
  obtain ⟨φ₀, h1, h2⟩ := isUniversalRMatrix_klein.isTriplet_evalFst.exists_doubleHom
  obtain ⟨hR, e1, e2⟩ := quasitriangularTriplet_klein
  exact ⟨⟨φ₀, fun h => LinearMap.congr_fun h2 h, fun q => LinearMap.congr_fun h1 q⟩,
    fun φ hr hl => ⟨((quasitriangularTriplet_eq_doubleTriplet hR φ hr hl _ 1 _).2).symm.trans e1,
      ((quasitriangularTriplet_eq_doubleTriplet hR φ hr hl _ 1 _).2).symm.trans e2⟩⟩

/-- Example. For the identity of a double the third pairing sees the forms on `H`: with the
counit of `H` in the second factor it gives back the evaluation. -/
theorem doubleTriplet_id_left (q : Dual k H) (h : H) :
    (doubleTriplet (BialgHom.id k (DrinfeldDouble k H))).pairCA
        ((Dual.linearEquiv k (DrinfeldDouble k H)).symm (LinearMap.mul' k k ∘ₗ
          TensorProduct.map ((Dual.linearEquiv k H).toLinearMap.flip h)
            (Coalgebra.counit (R := k) (A := H)))) q = q h := by
  change LinearMap.mul' k k (TensorProduct.map _ _ (q ⊗ₜ[k] (1 : H))) = _
  rw [TensorProduct.map_tmul, LinearMap.mul'_apply, Bialgebra.counit_one, mul_one]
  rfl

/-- Example. For the counit of a double the third algebra is one-dimensional, while the first
two have the dimension of `H`. -/
theorem doubleTriplet_counit :
    let T := doubleTriplet (Bialgebra.counitBialgHom k (DrinfeldDouble k H))
    Module.finrank k T.algA = Module.finrank k H ∧ Module.finrank k T.algB = Module.finrank k H ∧
      Module.finrank k T.algC = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · change Module.finrank k (OpCop k (Dual k H)) = _
    exact ((Dual.linearEquiv k H).finrank_eq).trans Subspace.dual_finrank_eq
  · change Module.finrank k (Cop k H) = _
    rfl
  · change Module.finrank k (Dual k k) = _
    rw [(Dual.linearEquiv k k).finrank_eq]
    exact (Subspace.dual_finrank_eq).trans (Module.finrank_self k)

/-- Example. The cyclic triplet: for a primitive `N`th root of unity `ω` the element
`N⁻¹ ∑ ω^(a b) [a] ⊗ [b]` is a universal R-matrix of the algebra of `ℤ/N`, and in its triplet the
third pairing is `ω^(-p q)` at the characters `[a] ↦ ω^(p a)` and `[a] ↦ ω^(q a)`. -/
theorem quasitriangularTriplet_cyclic {k : Type u} [Field k] {N : ℕ} [NeZero N] {ω : k}
    (hω : IsPrimitiveRoot ω N) :
    ∃ hR : IsUniversalRMatrix k ((N : k)⁻¹ • ∑ a : ZMod N, ∑ b : ZMod N,
        ω ^ (a.val * b.val) • ((MonoidAlgebra.single (Multiplicative.ofAdd a) (1 : k)) ⊗ₜ[k]
          (MonoidAlgebra.single (Multiplicative.ofAdd b) (1 : k)))),
      ∀ p q : ZMod N, (quasitriangularTriplet hR).pairCA
          ((Dual.linearEquiv k _).symm ((MonoidAlgebra.basis _ k).constr k
            fun g : Multiplicative (ZMod N) => ω ^ (p * g.toAdd).val))
          ((Dual.linearEquiv k _).symm ((MonoidAlgebra.basis _ k).constr k
            fun g : Multiplicative (ZMod N) => ω ^ (q * g.toAdd).val)) =
        ω ^ (-(p * q)).val :=
  HandleCalculus.exists_quasitriangularTriplet_cyclic hω

end

end Hopf.DoubleTripletSanity
