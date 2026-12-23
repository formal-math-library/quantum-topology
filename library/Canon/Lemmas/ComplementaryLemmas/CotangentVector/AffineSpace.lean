import Canon.Lemmas.ComplementaryLemmas.CotangentVector.Coordinates
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The cotangent bundle of affine space

Let `Y` be an affine scheme over `k` whose functions are the polynomials in `n` coordinates `xᵢ`,
for example `Spec k[x₁, …, xₙ]`. The rational points of `Y` are the vectors `y ∈ kⁿ`, the cotangent
vectors are the pairs of vectors `(y, c)`, which stand for `∑ cᵢ dxᵢ` at `y`, and the closed sets of
cotangent vectors are the zero sets of polynomials in the `2n` coordinates.

## Main results

* `ComplementaryLemmas.RationalPoint.equivAlgHom`: the rational points of an affine scheme.
* `ComplementaryLemmas.CotangentVector.AffineSpace.cotangentVectorEquiv`: the cotangent vectors of affine
  space.
* `ComplementaryLemmas.CotangentVector.AffineSpace.isClosed_iff`: the closed sets of cotangent vectors.
* `ComplementaryLemmas.CotangentVector.AffineSpace.sectionsEquiv`: the functions on `Spec A`.
-/

universe u

open CategoryTheory IsLocalRing AlgebraicGeometry MonoidalCategory

noncomputable section

namespace ComplementaryLemmas

attribute [local instance] stalkAlgebra sectionAlgebra

variable {k : Type u} [Field k] {Y : Over (Spec (.of k))}

namespace RationalPoint

variable [IsAffine Y.left]

/-- The rational point of an affine scheme given by a homomorphism from its functions to `k`. -/
def ofAlgHom (φ : Γ(Y.left, ⊤) →ₐ[k] k) : RationalPoint Y :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Y.left.isoSpec.inv) (by
    have e : Y.hom.appLE ⊤ ⊤ le_top = Y.hom.appTop := Y.hom.appLE_eq_app
    have h : (Scheme.ΓSpecIso (.of k)).inv ≫ Y.hom.appTop ≫ CommRingCat.ofHom φ.toRingHom =
        𝟙 _ := by
      rw [← e]
      ext c
      exact φ.commutes c
    have h1 := congrArg Spec.map h
    rw [Spec.map_comp, Spec.map_comp, Spec.map_id, ← Scheme.isoSpec_Spec_inv, Category.assoc,
      Scheme.isoSpec_inv_naturality] at h1
    exact (Category.assoc _ _ _).trans h1)

/-- The values of functions at the rational point given by a homomorphism. -/
theorem valueHom_ofAlgHom (φ : Γ(Y.left, ⊤) →ₐ[k] k) : (ofAlgHom φ).valueHom = φ.toRingHom :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono Y.left.isoSpec.inv).1
    (CotangentVector.map_valueHom_comp (ofAlgHom φ))))

/-- The rational points of an affine scheme are the homomorphisms from its functions to `k`. -/
def equivAlgHom : RationalPoint Y ≃ (Γ(Y.left, ⊤) →ₐ[k] k) where
  toFun y := { y.valueHom with commutes' := y.value_algebraMap }
  invFun := ofAlgHom
  left_inv y := Over.OverMorphism.ext (CotangentVector.map_valueHom_comp y)
  right_inv φ := AlgHom.coe_ringHom_injective (valueHom_ofAlgHom φ)

end RationalPoint

namespace CotangentVector.AffineSpace

variable {n : ℕ} (e : MvPolynomial (Fin n) k ≃ₐ[k] Γ(Y.left, ⊤))

/-- The differentials of the coordinates generate all differentials. -/
theorem span_D_coordinate : Submodule.span Γ(Y.left, ⊤)
    (Set.range fun i => KaehlerDifferential.D k _ (e (.X i))) = ⊤ := by
  refine CotangentVector.span_D_eq_top ?_
  have h := congrArg (Subalgebra.map e.toAlgHom)
    (MvPolynomial.adjoin_range_X (R := k) (σ := Fin n))
  rw [AlgHom.map_adjoin, ← Set.range_comp, Algebra.map_top] at h
  exact h.trans ((AlgHom.range_eq_top _).2 e.surjective)

/-- The partial derivatives of the functions on affine space. -/
def pderiv (j : Fin n) : Derivation k Γ(Y.left, ⊤) Γ(Y.left, ⊤) :=
  .mk' (e.toLinearMap ∘ₗ (MvPolynomial.pderiv j).toLinearMap ∘ₗ e.symm.toLinearMap) fun f g => by
    simp [Derivation.leibniz]

/-- The partial derivatives of the coordinates. -/
theorem pderiv_coordinate (i j : Fin n) : pderiv e j (e (.X i)) = if i = j then 1 else 0 := by
  have h : pderiv e j (e (.X i)) = e (MvPolynomial.pderiv j (.X i)) :=
    congrArg (fun f => e (MvPolynomial.pderiv j f)) (e.symm_apply_apply _)
  rw [h, MvPolynomial.pderiv_X, Pi.single_apply]
  split_ifs <;> simp_all

variable [IsAffine Y.left]

/-- The values of functions at the point of affine space with coordinates `y`. -/
theorem valueHom_ofAlgHom_aeval (y : Fin n → k) (f : MvPolynomial (Fin n) k) :
    (RationalPoint.ofAlgHom ((MvPolynomial.aeval y).comp e.symm.toAlgHom)).valueHom (e f) =
      MvPolynomial.eval y f := by
  rw [RationalPoint.valueHom_ofAlgHom]
  exact congrArg (MvPolynomial.aeval y) (e.symm_apply_apply f)

/-- The rational points of affine space are the vectors. -/
def point : (Fin n → k) ≃ RationalPoint Y where
  toFun y := .ofAlgHom ((MvPolynomial.aeval y).comp e.symm.toAlgHom)
  invFun p i := p.valueHom (e (.X i))
  left_inv y := funext fun i => (valueHom_ofAlgHom_aeval e y _).trans (MvPolynomial.eval_X i)
  right_inv p := by
    refine (RationalPoint.equivAlgHom.eq_symm_apply.2 (AlgHom.ext fun g => ?_)).symm
    obtain ⟨f, rfl⟩ := e.surjective g
    refine (DFunLike.congr_fun (MvPolynomial.aeval_unique
      ((RationalPoint.equivAlgHom p).comp e.toAlgHom)) f).trans ?_
    exact congrArg _ (e.symm_apply_apply f).symm

/-- The value of a polynomial at the point with coordinates `y`. -/
theorem valueHom_point (y : Fin n → k) (f : MvPolynomial (Fin n) k) :
    (point e y).valueHom (e f) = MvPolynomial.eval y f :=
  valueHom_ofAlgHom_aeval e y f

/-- The differentials of the coordinates are linearly independent at every point. -/
theorem eq_zero_of_sum_eq_zero (y : RationalPoint Y) {c : Fin n → k}
    (h : ∑ i, c i • differentialAt (e (.X i)) y trivial = 0) : c = 0 := by
  ext j
  have : Algebra.FormallySmooth k Γ(Y.left, ⊤) := .of_equiv e
  have h1 : CotangentVector.differentialValue (V := ⊤) y trivial
      (∑ i, c i • KaehlerDifferential.D k _ (e (.X i))) = 0 := by
    refine (map_sum _ _ _).trans (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h)
    exact (map_smul _ _ _).trans
      (congrArg _ (CotangentVector.differentialValue_D (V := ⊤) y trivial _))
  have h2 := (CotangentVector.differentialValue_eq_zero_iff (V := ⊤) y trivial
    (isAffineOpen_top _) _).1 h1 (pderiv e j).liftKaehlerDifferential
  have h3 : (pderiv e j).liftKaehlerDifferential
      (∑ i, c i • KaehlerDifferential.D k _ (e (.X i))) = algebraMap k _ (c j) := by
    rw [map_sum, Finset.sum_eq_single j, LinearMap.map_smul_of_tower,
      Derivation.liftKaehlerDifferential_comp_D, pderiv_coordinate, if_pos rfl,
      Algebra.algebraMap_eq_smul_one]
    · intro i _ hij
      rw [LinearMap.map_smul_of_tower, Derivation.liftKaehlerDifferential_comp_D,
        pderiv_coordinate, if_neg hij, smul_zero]
    · exact fun hj => (hj (Finset.mem_univ j)).elim
  rw [h3, RationalPoint.germValue_germ, RationalPoint.value_algebraMap] at h2
  exact h2

/-- The cotangent vectors of affine space are the pairs of a vector `y` and the coefficients `cᵢ` of
`∑ cᵢ dxᵢ(y)`. -/
def cotangentVectorEquiv : (Fin n → k) × (Fin n → k) ≃ CotangentVector Y :=
  .ofBijective
    (fun p => ⟨point e p.1, ∑ i, p.2 i • differentialAt (e (.X i)) _ trivial⟩) (by
    constructor
    · rintro ⟨y, c⟩ ⟨z, d⟩ h
      obtain rfl := (point e).injective (congrArg CotangentVector.point h)
      have h1 := eq_of_heq (CotangentVector.mk.inj h).2
      have h2 : c - d = 0 := eq_zero_of_sum_eq_zero e (point e y) (by
        simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
        exact sub_eq_zero.2 h1)
      rw [sub_eq_zero.1 h2]
    · rintro ⟨y, ξ⟩
      obtain ⟨c, rfl⟩ := CotangentVector.exists_eq_sum_differentialAt (span_D_coordinate e) y ξ
      obtain ⟨y, rfl⟩ := (point e).surjective y
      exact ⟨(y, c), rfl⟩)

/-- The closed sets of cotangent vectors of affine space are the zero sets of polynomials in the
coordinates of the point and the coefficients of the covector. -/
theorem isClosed_iff {N : Set (CotangentVector Y)} :
    IsClosed N ↔ ∃ S : Set (MvPolynomial (Fin n ⊕ Fin n) k), ∀ y c : Fin n → k,
      cotangentVectorEquiv e (y, c) ∈ N ↔ ∀ f ∈ S, MvPolynomial.eval (Sum.elim y c) f = 0 := by
  rw [isClosed_iff_exists_polynomials (span_D_coordinate e)]
  constructor
  · rintro ⟨S, hS⟩
    let ψ : MvPolynomial (Fin n) Γ(Y.left, ⊤) →+* MvPolynomial (Fin n ⊕ Fin n) k :=
      MvPolynomial.eval₂Hom ((MvPolynomial.rename Sum.inl).toRingHom.comp e.symm.toRingHom)
        fun i => .X (.inr i)
    refine ⟨ψ '' S, fun y c => (hS (point e y) c).trans ?_⟩
    have h : (MvPolynomial.eval (Sum.elim y c)).comp ψ =
        MvPolynomial.eval₂Hom (point e y).valueHom c := by
      refine MvPolynomial.ringHom_ext (fun g => ?_) fun i => ?_
      · obtain ⟨f, rfl⟩ := e.surjective g
        have h1 : (MvPolynomial.eval (Sum.elim y c)).comp ψ (.C (e f)) =
            MvPolynomial.eval y f := by
          simp [ψ, MvPolynomial.eval_rename]
        exact h1.trans ((valueHom_point e y f).symm.trans
          (MvPolynomial.eval₂_C (point e y).valueHom c _).symm)
      · simp [ψ]
    rw [Set.forall_mem_image]
    exact forall₂_congr fun f _ => Eq.congr_left (DFunLike.congr_fun h f).symm
  · rintro ⟨S, hS⟩
    let χ : MvPolynomial (Fin n ⊕ Fin n) k →+* MvPolynomial (Fin n) Γ(Y.left, ⊤) :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap k _))
        (Sum.elim (fun i => .C (e (.X i))) .X)
    refine ⟨χ '' S, fun y c => ?_⟩
    obtain ⟨y, rfl⟩ := (point e).surjective y
    refine (hS y c).trans ?_
    have h : (MvPolynomial.eval₂Hom (point e y).valueHom c).comp χ =
        MvPolynomial.eval (Sum.elim y c) := by
      refine MvPolynomial.ringHom_ext (fun g => ?_) fun i => ?_
      · have h1 : (MvPolynomial.eval₂Hom (point e y).valueHom c).comp χ (.C g) =
            (point e y).valueHom (algebraMap k _ g) := by
          simp [χ]
        exact h1.trans (((point e y).value_algebraMap g).trans (MvPolynomial.eval_C g).symm)
      · obtain i | i := i
        · have h1 : (MvPolynomial.eval₂Hom (point e y).valueHom c).comp χ (.X (.inl i)) =
              (point e y).valueHom (e (.X i)) := by
            simp [χ]
          exact h1.trans ((congrFun ((point e).symm_apply_apply y) i).trans
            (MvPolynomial.eval_X (f := Sum.elim y c) (Sum.inl i)).symm)
        · simp [χ]
    rw [Set.forall_mem_image]
    exact forall₂_congr fun f _ => Eq.congr_left (DFunLike.congr_fun h f).symm

/-- The functions on the spectrum of an algebra. -/
def sectionsEquiv (A : Type u) [CommRing A] [Algebra k A] :
    A ≃ₐ[k] Γ((Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))).left, ⊤) where
  __ := (Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv
  commutes' c := by
    let X : Over (Spec (.of k)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))
    have e : X.hom.appLE ⊤ ⊤ le_top = X.hom.appTop := X.hom.appLE_eq_app
    refine (congrArg (fun f => f.hom c) (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap k A)))).trans ?_
    exact congrArg (fun f => f.hom ((Scheme.ΓSpecIso (.of k)).inv c)) e.symm

end CotangentVector.AffineSpace

end ComplementaryLemmas
