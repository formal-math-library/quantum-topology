import Canon.AlgebraicGeometry.Prestack.Conventions
import Canon.AlgebraicGeometry.IndScheme.Basic
import Canon.AlgebraicGeometry.IndScheme.Formal
import Canon.AlgebraicGeometry.IndScheme.LoopSpace
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.PowerSeries.Trunc

noncomputable section

universe u

open CategoryTheory Opposite
open scoped TensorProduct PowerSeries

namespace MvPolynomial

variable (σ k : Type*) [CommRing k]

def jetDerivation : Derivation k (MvPolynomial (σ × ℕ) k) (MvPolynomial (σ × ℕ) k) :=
  mkDerivation k fun p => ((p.2 : k) + 1) • X (p.1, p.2 + 1)

variable {σ k}

def jetIdeal [Algebra ℚ k] {ι : Type*} (F : ι → MvPolynomial σ k) :
    Ideal (MvPolynomial (σ × ℕ) k) :=
  Ideal.span (Set.range fun p : ι × ℕ =>
    (⇑(jetDerivation σ k))^[p.2] (rename (fun j => (j, 0)) (F p.1)))

end MvPolynomial

namespace AlgebraicGeometry

section Disc

variable (k : Type u) [CommRing k]

@[simps]
def arcAlgebraFunctor : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k where
  obj R := .of k R⟦X⟧
  map φ := CommAlgCat.ofHom (PowerSeries.mapAlgHom φ.hom)
  map_id _ := by
    ext
    simp only [CommAlgCat.hom_id, ConcreteCategory.hom_ofHom, PowerSeries.mapAlgHom_apply,
      AlgHom.id_toRingHom, PowerSeries.map_id, id_eq, AlgHom.coe_id]
  map_comp _ _ := by
    ext
    simp only [CommAlgCat.hom_comp, ConcreteCategory.hom_ofHom, PowerSeries.mapAlgHom_apply,
      PowerSeries.coeff_map, RingHom.coe_coe, AlgHom.coe_comp, Function.comp_apply]

abbrev jetScheme (X : CommAlgCat.{u} k ⥤ Type u) : CommAlgCat.{u} k ⥤ Type u :=
  arcAlgebraFunctor k ⋙ X

@[simps]
def tensorLeftFunctor (S Q : Type u) [CommRing S] [Algebra k S] [CommRing Q] [Algebra k Q]
    [Algebra S Q] [IsScalarTower k S Q] : CommAlgCat.{u} k ⥤ CommAlgCat.{u} S where
  obj R := .of S (Q ⊗[k] R)
  map φ := CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id S Q) φ.hom)
  map_id _ := CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun _ _ => rfl)
  map_comp _ _ := CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun _ _ => rfl)

abbrev formalNeighborhood (n : ℕ) : ClassicalAffineScheme k :=
  op (.of k (k⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : k⟦X⟧) ^ (n + 1)}))

abbrev finiteJetScheme (n : ℕ) (X : CommAlgCat.{u} k ⥤ Type u) : CommAlgCat.{u} k ⥤ Type u :=
  tensorLeftFunctor k k ↥(formalNeighborhood k n).unop ⋙ X

def finiteJetTruncation (n : ℕ) (X : CommAlgCat.{u} k ⥤ Type u) :
    finiteJetScheme k (n + 1) X ⟶ finiteJetScheme k n X :=
  Functor.whiskerRight (show tensorLeftFunctor k k ↥(formalNeighborhood k (n + 1)).unop ⟶
      tensorLeftFunctor k k ↥(formalNeighborhood k n).unop from
    { app R := CommAlgCat.ofHom (Algebra.TensorProduct.map (Ideal.Quotient.factorₐ k
        (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow PowerSeries.X (by omega))))
        (AlgHom.id k R))
      naturality R R' φ := CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun q r => by
        show Algebra.TensorProduct.map _ _ (Algebra.TensorProduct.map _ _ (q ⊗ₜ r)) =
          Algebra.TensorProduct.map _ _ (Algebra.TensorProduct.map _ _ (q ⊗ₜ r))
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]) }) X

def arcTruncation (n : ℕ) (R : Type u) [CommRing R] [Algebra k R] :
    R⟦X⟧ →ₐ[k] ↥(formalNeighborhood k n).unop ⊗[k] R :=
  have hτ : (Ideal.Quotient.mk _ (PowerSeries.X ^ (n + 2)) : ↥(formalNeighborhood k n).unop) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (pow_dvd_pow _ (by omega)))
  have key : ∀ p : Polynomial R, (PowerSeries.trunc (n + 2) (p : R⟦X⟧)).eval₂
      (Algebra.TensorProduct.includeRight : R →ₐ[k] _).toRingHom
      ((Ideal.Quotient.mk _ PowerSeries.X : ↥(formalNeighborhood k n).unop) ⊗ₜ[k] (1 : R)) =
      p.eval₂ (Algebra.TensorProduct.includeRight : R →ₐ[k] _).toRingHom
      ((Ideal.Quotient.mk _ PowerSeries.X : ↥(formalNeighborhood k n).unop) ⊗ₜ[k] (1 : R)) :=
    fun p => by
      obtain ⟨q, hq⟩ : (Polynomial.X : Polynomial R) ^ (n + 2) ∣
          p - PowerSeries.trunc (n + 2) (p : R⟦X⟧) :=
        Polynomial.X_pow_dvd_iff.2 fun d hd => by
          simp only [Polynomial.coeff_sub, PowerSeries.coeff_trunc, hd, ↓reduceIte,
            Polynomial.coeff_coe, sub_self]
      rw [← sub_eq_zero, ← Polynomial.eval₂_sub, ← neg_sub, hq, Polynomial.eval₂_neg,
        neg_eq_zero, Polynomial.eval₂_mul_noncomm]
      · simp only [Polynomial.eval₂_X_pow, Algebra.TensorProduct.tmul_pow, one_pow, ← map_pow,
          hτ, TensorProduct.zero_tmul, zero_mul]
      · exact fun _ => @mul_comm (↥(formalNeighborhood k n).unop ⊗[k] R) _ _ _
  { toFun f := (PowerSeries.trunc (n + 2) f).eval₂
      (Algebra.TensorProduct.includeRight : R →ₐ[k] _).toRingHom
      ((Ideal.Quotient.mk _ PowerSeries.X : ↥(formalNeighborhood k n).unop) ⊗ₜ[k] (1 : R))
    map_one' := by rw [PowerSeries.trunc_one, Polynomial.eval₂_one]
    map_mul' f g := by
      rw [← PowerSeries.trunc_trunc_mul_trunc, ← Polynomial.coe_mul, key,
        Polynomial.eval₂_mul_noncomm]
      exact fun _ => @mul_comm (↥(formalNeighborhood k n).unop ⊗[k] R) _ _ _
    map_zero' := by rw [map_zero, Polynomial.eval₂_zero]
    map_add' f g := by rw [map_add, Polynomial.eval₂_add]
    commutes' c := by
      rw [PowerSeries.algebraMap_apply, PowerSeries.trunc_C, Polynomial.eval₂_C]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeRight_apply, Algebra.algebraMap_eq_smul_one,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      rw [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul'] }

def jetTruncation (n : ℕ) (X : CommAlgCat.{u} k ⥤ Type u) :
    arcAlgebraFunctor k ⋙ X ⟶ finiteJetScheme k n X :=
  Functor.whiskerRight (show arcAlgebraFunctor k ⟶
      tensorLeftFunctor k k ↥(formalNeighborhood k n).unop from
    { app R := CommAlgCat.ofHom (arcTruncation k n R)
      naturality R R' φ := CommAlgCat.hom_ext (AlgHom.ext fun (f : R⟦X⟧) => by
        show arcTruncation k n R' (PowerSeries.map φ.hom.toRingHom f) =
          Algebra.TensorProduct.map (AlgHom.id k _) φ.hom (arcTruncation k n R f)
        simp only [arcTruncation, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [PowerSeries.trunc_map, Polynomial.eval₂_map]
        induction PowerSeries.trunc (n + 2) f using Polynomial.induction_on' with
        | add p q hp hq =>
          rw [Polynomial.eval₂_add, Polynomial.eval₂_add, map_add, hp, hq]
        | monomial m a =>
          rw [Polynomial.eval₂_monomial, Polynomial.eval₂_monomial, map_mul, map_pow]
          simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
            AlgHom.toRingHom_eq_coe, Algebra.TensorProduct.includeRight_apply,
            Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]) }) X

abbrev jetSpace (n : ℕ) (X : CommAlgCat.{u} k⟦X⟧ ⥤ Type u) : CommAlgCat.{u} k ⥤ Type u :=
  tensorLeftFunctor k k⟦X⟧ (k⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : k⟦X⟧) ^ n}) ⋙ X

def jetAffineSpaceEquiv (σ : Type*) (R : Type u) [CommRing R] [Algebra k R] :
    (MvPolynomial σ k →ₐ[k] R⟦X⟧) ≃ (MvPolynomial (σ × ℕ) k →ₐ[k] R) where
  toFun f := MvPolynomial.aeval fun p => PowerSeries.coeff p.2 (f (MvPolynomial.X p.1))
  invFun g := MvPolynomial.aeval fun j => PowerSeries.mk fun m => g (MvPolynomial.X (j, m))
  left_inv f := MvPolynomial.algHom_ext fun j => PowerSeries.ext fun m => by
    simp only [MvPolynomial.aeval_X, PowerSeries.coeff_mk]
  right_inv g := MvPolynomial.algHom_ext fun p => by
    simp only [MvPolynomial.aeval_X, PowerSeries.coeff_mk, Prod.mk.eta]

end Disc

section Curve

variable {k B : Type u} [CommRing k] [CommRing B] [Algebra k B] {R : Type u} [CommRing R]
  [Algebra k R] {I : Type*} [Fintype I]

abbrev truncatedMultiDisc (x : I → B →ₐ[k] R) (n : ℕ) : CommAlgCat.{u} B :=
  .of B ((B ⊗[k] R) ⧸ MeromorphicJets.multiGraphIdeal x ^ n)

abbrev multiJets (Y : CommAlgCat.{u} B ⥤ Type u) (x : I → B →ₐ[k] R) (n : ℕ) : Type u :=
  Y.obj (truncatedMultiDisc x n)

abbrev multiJetsOmega (x : I → B →ₐ[k] R) (n : ℕ) : Type u :=
  ((B ⊗[k] R) ⧸ MeromorphicJets.multiGraphIdeal x ^ n) ⊗[B] Ω[B⁄k]

def relativeDeRham (k B R : Type u) [CommRing k] [CommRing B] [Algebra k B] [CommRing R]
    [Algebra k R] : Derivation k (B ⊗[k] R) ((B ⊗[k] R) ⊗[B] Ω[B⁄k]) :=
  Derivation.mk' (TensorProduct.lift (LinearMap.mk₂ k
    (fun b r => ((1 : B) ⊗ₜ[k] r) ⊗ₜ[B] KaehlerDifferential.D k B b)
    (fun b b' r => by rw [map_add, TensorProduct.tmul_add])
    (fun c b r => by rw [Derivation.map_smul, TensorProduct.tmul_smul])
    (fun b r r' => by rw [TensorProduct.tmul_add, TensorProduct.add_tmul])
    (fun c b r => by
      rw [TensorProduct.tmul_smul]; exact (TensorProduct.smul_tmul' c _ _).symm))) fun a a' => by
    induction a using TensorProduct.induction_on with
    | zero => simp only [zero_mul, map_zero, zero_smul, smul_zero, add_zero]
    | add a₁ a₂ h₁ h₂ =>
      simp only [add_mul, map_add, h₁, h₂, add_smul, smul_add]
      abel
    | tmul b r =>
      induction a' using TensorProduct.induction_on with
      | zero => simp only [mul_zero, map_zero, zero_smul, smul_zero, add_zero]
      | add a₁ a₂ h₁ h₂ =>
        simp only [mul_add, map_add, h₁, h₂, smul_add, add_smul]
        abel
      | tmul b' r' =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.lift.tmul,
          LinearMap.mk₂_apply, Derivation.leibniz, TensorProduct.tmul_add,
          TensorProduct.smul_tmul', smul_eq_mul, mul_comm r r']
        rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul',
          TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul]

def multiJetsDeRham (x : I → B →ₐ[k] R) (n : ℕ) :
    ((B ⊗[k] R) ⧸ MeromorphicJets.multiGraphIdeal x ^ (n + 1)) →ₗ[k] multiJetsOmega x n :=
  have hpow : ∀ m : ℕ, ∀ f ∈ MeromorphicJets.multiGraphIdeal x ^ (m + 1),
      relativeDeRham k B R f ∈ MeromorphicJets.multiGraphIdeal x ^ m •
        (⊤ : Submodule (B ⊗[k] R) ((B ⊗[k] R) ⊗[B] Ω[B⁄k])) := fun m => by
    induction m with
    | zero => intro f _; rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]; trivial
    | succ m ih =>
      intro f hf
      rw [pow_succ'] at hf
      refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) (fun f g hf hg => ?_)
      · rw [Derivation.leibniz]
        refine add_mem ?_ (Submodule.smul_mem_smul hb trivial)
        rw [pow_succ', Submodule.mul_smul]
        exact Submodule.smul_mem_smul ha (ih b hb)
      · rw [map_add]; exact add_mem hf hg
  have hker : ∀ y ∈ MeromorphicJets.multiGraphIdeal x ^ n •
      (⊤ : Submodule (B ⊗[k] R) ((B ⊗[k] R) ⊗[B] Ω[B⁄k])),
      LinearMap.rTensor Ω[B⁄k]
        (Ideal.Quotient.mkₐ B (MeromorphicJets.multiGraphIdeal x ^ n)).toLinearMap y = 0 :=
    fun y hy => by
      refine Submodule.smul_induction_on hy (fun a ha y _ => ?_)
        (fun y z hy hz => by rw [map_add, hy, hz, add_zero])
      induction y using TensorProduct.induction_on with
      | zero => rw [smul_zero, map_zero]
      | add y z hy hz => rw [smul_add, map_add, hy trivial, hz trivial, add_zero]
      | tmul p ω =>
        rw [TensorProduct.smul_tmul', LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
          Ideal.Quotient.mkₐ_eq_mk, smul_eq_mul,
          Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ ha), TensorProduct.zero_tmul]
  (((MeromorphicJets.multiGraphIdeal x ^ (n + 1)).restrictScalars k).liftQ
    ((LinearMap.rTensor Ω[B⁄k] (Ideal.Quotient.mkₐ B
      (MeromorphicJets.multiGraphIdeal x ^ n)).toLinearMap).restrictScalars k ∘ₗ
        (relativeDeRham k B R).toLinearMap) fun f hf => LinearMap.mem_ker.2
          (hker _ (hpow n f hf))) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv k
      (MeromorphicJets.multiGraphIdeal x ^ (n + 1))).symm.toLinearMap

abbrev horizontalMultiJets (x : I → B →ₐ[k] R) (n : ℕ) :
    Submodule k ((B ⊗[k] R) ⧸ MeromorphicJets.multiGraphIdeal x ^ (n + 1)) :=
  LinearMap.ker (multiJetsDeRham x n)

def jets (Y : CommAlgCat.{u} B ⥤ Type u) (x : I → B →ₐ[k] R) : Type u :=
  {s : ∀ n, Y.obj (truncatedMultiDisc x n) // ∀ n, Y.map (CommAlgCat.ofHom
    (Ideal.Quotient.factorₐ B (Ideal.pow_le_pow_right (I := MeromorphicJets.multiGraphIdeal x)
      n.le_succ))) (s (n + 1)) = s n}

def truncatedMultiDiscMap {R' : Type u} [CommRing R'] [Algebra k R'] (φ : R →ₐ[k] R')
    (x : I → B →ₐ[k] R) (n : ℕ) :
    truncatedMultiDisc x n ⟶ truncatedMultiDisc (fun i => φ.comp (x i)) n :=
  CommAlgCat.ofHom (Ideal.quotientMapₐ _ (MeromorphicJets.tensorMap φ)
    (Ideal.map_le_iff_le_comap.1 (le_of_eq ((Ideal.map_pow _ _ _).trans
      (congrArg (· ^ n) (MeromorphicJets.multiGraphIdeal_map φ x))))))

def jetsMap (Y : CommAlgCat.{u} B ⥤ Type u) {R' : Type u} [CommRing R'] [Algebra k R']
    (φ : R →ₐ[k] R') (x : I → B →ₐ[k] R) : jets Y x → jets Y (fun i => φ.comp (x i)) :=
  fun s => ⟨fun n => Y.map (truncatedMultiDiscMap φ x n) (s.1 n), fun n => by
    refine Eq.trans ?_ (congrArg (Y.map (truncatedMultiDiscMap φ x n)) (s.2 n))
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
    congr 3
    apply CommAlgCat.hom_ext
    apply Ideal.Quotient.algHom_ext
    exact AlgHom.ext fun _ => rfl⟩

abbrev formalDiscHull (x : I → B →ₐ[k] R) : ClassicalAffineScheme B :=
  op (.of B (MeromorphicJets.MultiFormalDisc x))

end Curve

section Diagonal

variable {k A T C : Type u} [CommRing k] [CommRing A] [Algebra k A] [CommRing T] [Algebra k T]
  [CommRing C]

def diagonalJetIdeal (ι ψ : A →ₐ[k] T) : Ideal (A ⊗[k] A) :=
  RingHom.ker (Algebra.TensorProduct.productMap ι ψ)

abbrev truncatedArcAlgebra (ι ψ : A →ₐ[k] T) (δ : A ⊗[k] A) (n : ℕ) :
    Subalgebra (A ⊗[k] A) (Localization.Away (δ ^ n)) :=
  (diagonalJetIdeal ι ψ).dilatation (δ ^ n)

def _root_.Ideal.saturation (𝔞 𝔟 : Ideal C) : Ideal C :=
  ⨆ m : ℕ, Submodule.colon 𝔞 ((𝔟 ^ m : Ideal C) : Set C)

abbrev multiTruncatedArcAlgebra (𝔞 𝔟 : Ideal C) (δ : C) (n : ℕ) :
    Subalgebra C (Localization.Away (δ ^ n)) :=
  (𝔞.saturation 𝔟).dilatation (δ ^ n)

end Diagonal

end AlgebraicGeometry
