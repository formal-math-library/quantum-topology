import Canon.AlgebraicGeometry.FarguesFontaine.Newton
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.RingTheory.FiniteType


noncomputable section

namespace NewtonWidening

open CategoryTheory PeriodSheaf
open scoped Isocrystal

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]

def gaNat : CommAlgCat.{0} (WittVector.FractionRing.frobeniusFixedField p k) ⥤ GrpCat.{0} where
  obj R := GrpCat.of (Multiplicative (ℕ → R))
  map f := GrpCat.ofHom
    (AddMonoidHom.toMultiplicative (f.hom.compLeft ℕ).toRingHom.toAddMonoidHom)
  map_id _ := rfl
  map_comp _ _ := rfl

def gaNatCorep : (gaNat (p := p) (k := k) ⋙ forget GrpCat).CorepresentableBy
    (CommAlgCat.of (WittVector.FractionRing.frobeniusFixedField p k)
      (MvPolynomial ℕ (WittVector.FractionRing.frobeniusFixedField p k))) where
  homEquiv {Y} :=
    { toFun := fun f => Multiplicative.ofAdd fun n => f.hom (MvPolynomial.X n)
      invFun := fun y => CommAlgCat.ofHom
        (MvPolynomial.aeval (R := WittVector.FractionRing.frobeniusFixedField p k)
          (Multiplicative.toAdd (show Multiplicative (ℕ → Y) from y)))
      left_inv := fun f => CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun n => by
        rw [CommAlgCat.hom_ofHom, MvPolynomial.aeval_X]
        rfl)
      right_inv := fun y => by
        apply Multiplicative.toAdd.injective
        funext n
        exact MvPolynomial.aeval_X _ n }
  homEquiv_comp _ _ := rfl

instance : (gaNat (p := p) (k := k) ⋙ forget GrpCat).IsCorepresentable :=
  gaNatCorep.isCorepresentable

theorem not_finiteType_gaNat :
    ¬ Algebra.FiniteType (WittVector.FractionRing.frobeniusFixedField p k)
      (gaNat (p := p) (k := k) ⋙ forget GrpCat).coreprX := by
  intro h
  have hP := h.equiv (CommAlgCat.algEquivOfIso gaNatCorep.isoCoreprX).symm
  obtain ⟨s, hs⟩ := hP.out
  classical
  let T : Finset ℕ := s.biUnion MvPolynomial.vars
  have hle : Algebra.adjoin (WittVector.FractionRing.frobeniusFixedField p k)
      (s : Set (MvPolynomial ℕ (WittVector.FractionRing.frobeniusFixedField p k))) ≤
        MvPolynomial.supported (WittVector.FractionRing.frobeniusFixedField p k) (T : Set ℕ) := by
    rw [Algebra.adjoin_le_iff]
    intro q hq
    rw [SetLike.mem_coe, MvPolynomial.mem_supported]
    intro n hn
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨q, hq, hn⟩)
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset T
  have hX := hle (hs ▸ Algebra.mem_top (x := MvPolynomial.X n))
  exact hn (MvPolynomial.X_mem_supported.1 hX)

variable {A C : Type} [CommRing A] [CommRing C]
  [Algebra (WittVector.FractionRing.frobeniusFixedField p k) A]
  [Algebra (WittVector.FractionRing.frobeniusFixedField p k) C]
  {θ : A →ₐ[WittVector.FractionRing.frobeniusFixedField p k] C} {ξ : A} {B : Type} [CommRing B]
  [Algebra (WittVector.FractionRing.frobeniusFixedField p k) B]
  {σB : B ≃ₐ[WittVector.FractionRing.frobeniusFixedField p k] B}
  {ι : K(p, k) →ₐ[WittVector.FractionRing.frobeniusFixedField p k] B}
  {loc : B →ₐ[WittVector.FractionRing.frobeniusFixedField p k] BdR (θ : A →+* C) ξ}

theorem gaNat_mem_newtonStratum
    (hι : ∀ a, σB (ι a) = ι (φ(p, k) a))
    (a : (gaNat (p := p) (k := k)).obj
      (CommAlgCat.of (WittVector.FractionRing.frobeniusFixedField p k) K(p, k))) :
    (QuotientGroup.mk ((gaNat.map (CommAlgCat.ofHom loc)).hom
        ((gaNat.map (CommAlgCat.ofHom ι)).hom a)) :
      AlgebraicGroup.BdRAffineGrassmannian gaNat (θ : A →+* C) ξ) ∈
      AlgebraicGroup.newtonStratum gaNat θ ξ σB ι loc hι
        (Quot.mk _ (a⁻¹ * (gaNat.map (CommAlgCat.ofHom
          (WittVector.FractionRing.frobeniusAlgEquiv p k).toAlgHom)).hom a)) := by
  simp only [AlgebraicGroup.newtonStratum, Set.mem_ofPred_eq]
  refine ⟨_, (gaNat.map (CommAlgCat.ofHom ι)).hom a, rfl, ?_, rfl⟩
  rw [map_mul, map_inv, mul_inv_cancel_left]
  apply Multiplicative.toAdd.injective
  funext n
  exact hι _

def gaNatTrivCochar :
    AlgebraicTorus.weilRestrictionGm (F := WittVector.FractionRing.frobeniusFixedField p k)
      (WittVector.FractionRing.frobeniusFixedField p k) ⋙ forget₂ CommGrpCat GrpCat ⟶
        gaNat (p := p) (k := k) where
  app _ := GrpCat.ofHom 1
  naturality _ _ f := by
    ext x
    exact (map_one ((gaNat (p := p) (k := k)).map f).hom).symm

theorem one_mem_flagNewtonStratum_gaNat (hι : ∀ a, σB (ι a) = ι (φ(p, k) a)) :
    (QuotientGroup.mk 1 : (gaNat (p := p) (k := k)).obj
        (CommAlgCat.of (WittVector.FractionRing.frobeniusFixedField p k) C) ⧸
      AlgebraicGroup.cocharacterParabolic gaNatTrivCochar
        (CommAlgCat.of (WittVector.FractionRing.frobeniusFixedField p k) C)) ∈
      AlgebraicGroup.flagNewtonStratum gaNat θ ξ σB ι loc gaNatTrivCochar hι (Quot.mk _ 1) := by
  simp only [AlgebraicGroup.flagNewtonStratum, AlgebraicGroup.newtonStratum, Set.mem_ofPred_eq]
  refine ⟨1, by rw [map_one], 1, 1, rfl, by rw [map_one, map_one, mul_one], ?_⟩
  rw [map_one, map_one, one_mul]
  change _ = QuotientGroup.mk ((1 : (gaNat (p := p) (k := k)).obj
    (CommAlgCat.of (WittVector.FractionRing.frobeniusFixedField p k)
      (BdR (θ : A →+* C) ξ)))⁻¹)
  rw [inv_one]

end NewtonWidening
