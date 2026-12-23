import Canon.AlgebraicGeometry.Group.Reductive.Kottwitz
import Canon.Lemmas.ComplementaryLemmas.Kottwitz.NormTorusSplitting
import Canon.Lemmas.ComplementaryLemmas.Kottwitz.Parity
import Canon.Lemmas.ComplementaryLemmas.Kottwitz.UniversalCocharacter
import Canon.Lemmas.ComplementaryLemmas.Kottwitz.Valuation

/-!
# Kottwitz's homomorphism for a torus of dimension one that is not split

For the torus of elements of norm one in `F(√d)`, and a discretely valued field `L` over `F` in
which the valuation of `d` is odd, Kottwitz's homomorphism is not zero at `-1`.
-/

open CategoryTheory TensorProduct

noncomputable section

namespace ComplementaryLemmas.Kottwitz.NormTorus

variable {F : Type} [Field F] (d : F) (L : Type) [Field L] [Algebra F L]

section Hom

/-- The element `w / σ(w)` of norm one. -/
def divConj (R : Type) [CommRing R] [Algebra F R] :
    (Quadratic d R)ˣ →* (Units.map (QuadraticAlgebra.norm : Quadratic d R →* R)).ker :=
  (MonoidHom.id (Quadratic d R)ˣ / Units.map ((starRingEnd (Quadratic d R) :
    Quadratic d R →+* Quadratic d R) : Quadratic d R →* Quadratic d R)).codRestrict _ fun w => by
    rw [MonoidHom.mem_ker, MonoidHom.div_apply, map_div, div_eq_one]
    exact Units.ext (QuadraticAlgebra.norm_star _).symm

theorem divConj_map {R S : Type} [CommRing R] [Algebra F R] [CommRing S] [Algebra F S]
    (φ : R →ₐ[F] S) (w : (Quadratic d R)ˣ) :
    ((group d).map (CommAlgCat.ofHom φ)).hom (divConj d R w) =
      divConj d S (Units.map (map d φ : Quadratic d R →* Quadratic d S) w) := by
  refine Subtype.ext ((map_div (Units.map (map d φ : Quadratic d R →* Quadratic d S)) _ _).trans
    (congrArg (Units.map (map d φ : Quadratic d R →* Quadratic d S) w / ·) (Units.ext ?_)))
  have h (z : Quadratic d R) : map d φ (star z) = star (map d φ z) := by
    ext <;> simp [map]
  exact h _

/-- The map `L(√d) ⊗_L R → R[√d]`. -/
def baseChange (R : Type) [CommRing R] [Algebra F R] [Algebra L R] [IsScalarTower F L R] :
    Quadratic d L ⊗[L] R →ₐ[L] Quadratic d R :=
  Algebra.TensorProduct.productMap (QuadraticAlgebra.lift ⟨QuadraticAlgebra.omega, by
    ext <;> simp [Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_one,
      QuadraticAlgebra.im_one]⟩)
    (IsScalarTower.toAlgHom L R _)

theorem baseChange_tmul (R : Type) [CommRing R] [Algebra F R] [Algebra L R] [IsScalarTower F L R]
    (z : Quadratic d L) (r : R) :
    baseChange d L R (z ⊗ₜ r) = ⟨algebraMap L R z.re * r, algebraMap L R z.im * r⟩ := by
  refine (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).trans ?_
  have h (a : L) : algebraMap L (Quadratic d R) a = ⟨algebraMap L R a, 0⟩ := rfl
  ext <;> simp [Algebra.smul_def, h]

variable [Fact (∀ r : L, r ^ 2 ≠ algebraMap F L d + 0 * r)]

/-- The homomorphism `x ↦ x / σ(x)` to the torus from `R_{L(√d)/L} 𝔾_m`. -/
def hom : InducedTorusHom (group d) L (Quadratic d L) where
  app R _ _ _ _ := (divConj d R).comp (Units.map (baseChange d L R : _ →* _))
  natural R S _ _ _ _ _ _ _ _ φ x := by
    refine (divConj_map d (φ.restrictScalars F) _).trans (congrArg (divConj d S) (Units.ext ?_))
    have h (w : Quadratic d L ⊗[L] R) : map d (φ.restrictScalars F) (baseChange d L R w) =
        baseChange d L S (Algebra.TensorProduct.map (AlgHom.id L _) φ w) := by
      induction w using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul z r =>
        rw [Algebra.TensorProduct.map_tmul, baseChange_tmul, baseChange_tmul]
        simp [map]
    exact h _

end Hom

section Galois

variable {d L} [Fact (∀ r : L, r ^ 2 ≠ algebraMap F L d + 0 * r)]

variable (d L) in
/-- The conjugation of `L(√d)`. -/
def conj : Quadratic d L ≃ₐ[L] Quadratic d L :=
  AlgEquiv.ofRingEquiv (f := starRingAut) fun r => by
    ext <;> simp

theorem isGalois (h2 : (2 : L) ≠ 0) : IsGalois L (Quadratic d L) := by
  refine IsGalois.of_fixedField_eq_bot L _ (le_bot_iff.1 fun z hz => ?_)
  have h : star z = z := (IntermediateField.mem_fixedField_iff _ _).1 hz (conj d L) trivial
  have him : z.im = 0 := by
    have := congrArg QuadraticAlgebra.im h
    rw [QuadraticAlgebra.im_star] at this
    exact (mul_eq_zero.1 (by linear_combination -this : (2 : L) * z.im = 0)).resolve_left h2
  exact IntermediateField.mem_bot.2 ⟨z.re, QuadraticAlgebra.ext rfl him.symm⟩

end Galois

variable {d L} {Ω : Type} [Field Ω] [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω] {s : Ω}
  (hs : s * s = algebraMap F Ω d) (h2 : (2 : Ω) * s ≠ 0)
  {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra A L]
  [IsFractionRing A L]

/-- **Kottwitz's homomorphism** of the torus is not zero at `-1`. -/
theorem map_negOne {κ : (group d).obj (.of F L) → (splitting d hs h2).FundamentalCoinvariants}
    (hκ : (splitting d hs h2).IsKottwitzHom A κ) {ϖ : A} {n : ℤ} {u : Aˣ} (hϖ : Irreducible ϖ)
    (hn : Odd n) (hd : algebraMap F L d = u • algebraMap A L ϖ ^ n) : κ (negOne d L) ≠ 0 := by
  have _ : Fact (∀ r : L, r ^ 2 ≠ algebraMap F L d + 0 * r) := ⟨fun r => by
    rw [zero_mul, add_zero]
    exact sq_ne_of_odd hϖ hn hd r⟩
  have h2' : (2 : L) ≠ 0 := fun h => left_ne_zero_of_mul h2 <| by
    rw [← map_ofNat (algebraMap L Ω) 2, h, map_zero]
  have _ : IsGalois L (Quadratic d L) := isGalois h2'
  let g : Quadratic d L →ₐ[L] Ω := QuadraticAlgebra.lift ⟨s, by
    rw [hs, zero_smul, add_zero, IsScalarTower.algebraMap_apply F L Ω,
      Algebra.algebraMap_eq_smul_one]⟩
  let _ : Algebra (Quadratic d L) Ω := g.toAlgebra
  have _ : IsScalarTower L (Quadratic d L) Ω := .of_algebraMap_eq fun r => (g.commutes r).symm
  have hx : (QuadraticAlgebra.omega : Quadratic d L) ≠ 0 := fun h =>
    one_ne_zero (congrArg QuadraticAlgebra.im h)
  have h := hκ.map_induced (Quadratic d L) (hom d L) (universal L _)
    (isUniversalCocharacter_universal L _) 1 ?_ (Units.mk0 _ hx) ϖ n (-u) hϖ ?_
  · have e : (hom d L).app L (Units.map ((Algebra.TensorProduct.includeLeft :
        Quadratic d L →ₐ[L] Quadratic d L ⊗[L] L) : _ →* _) (Units.mk0 _ hx)) = negOne d L := by
      refine Subtype.ext (div_eq_iff_eq_mul.2 (Units.ext ?_))
      have hb : baseChange d L L (QuadraticAlgebra.omega ⊗ₜ 1) = QuadraticAlgebra.omega := by
        rw [baseChange_tmul]
        ext <;> simp
      refine hb.trans ?_
      refine Eq.trans ?_ (congrArg (fun z : Quadratic d L => -1 * star z) hb).symm
      ext <;> simp
    rw [← e, h]
    exact fun h0 => cocharacterImage_ne_zero (splitting d hs h2) (fun i => i.elim)
      (y := n • 1) (by rwa [smul_eq_mul, mul_one]) ((map_smul (Submodule.mkQ _) n (1 : ℤ)).trans h0)
  · refine ⟨1, fun z => ?_⟩
    rw [one_mul, inv_one, mul_one]
    refine (torusEquiv d Ω hs h2).injective
      (Eq.trans ?_ (torusEquiv_cocharacterValue d hs h2 1 z).symm)
    rw [zpow_one]
    have hg (e : Quadratic d L) : algebraMap (Quadratic d L) Ω e =
        algebraMap L Ω e.re + algebraMap L Ω e.im * s := by
      change e.re • 1 + e.im • s = _
      rw [Algebra.smul_def, mul_one, Algebra.smul_def]
    have h1 (w : Quadratic d L ⊗[L] Ω) :
        evalRoot d Ω hs (baseChange d L Ω w) = component Ω 1 w := by
      induction w using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul e a =>
        rw [component_tmul, baseChange_tmul, evalRoot_apply, AlgEquiv.one_apply, hg,
          Algebra.algebraMap_self_apply]
        ring
    have h3 (w : Quadratic d L ⊗[L] Ω) :
        evalRoot d Ω hs (star (baseChange d L Ω w)) = component Ω (conj d L) w := by
      induction w using TensorProduct.induction_on with
      | zero => simp only [map_zero, star_zero]
      | add x y hx hy => simp only [map_add, star_add, hx, hy]
      | tmul e a =>
        have hc : conj d L e = star e := rfl
        rw [component_tmul, baseChange_tmul, evalRoot_apply, hc, hg, Algebra.algebraMap_self_apply,
          QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, QuadraticAlgebra.re_star,
          QuadraticAlgebra.im_star, zero_mul, zero_mul, map_neg, add_zero, add_zero]
        ring
    classical
    have hc : conj d L ≠ 1 := fun e => h2' <| by
      have h4 : (-1 : L) = 1 :=
        congrArg QuadraticAlgebra.im (DFunLike.congr_fun e QuadraticAlgebra.omega)
      linear_combination -h4
    refine (map_div (Units.map (evalRoot d Ω hs : Quadratic d Ω →* Ω)) _ _).trans
      (div_eq_iff_eq_mul.2 (Units.ext ?_))
    refine (h1 _).trans (Eq.trans ?_ (congrArg (fun a : Ω => (z : Ω) * a) (h3 _)).symm)
    rw [component_universal _ (isUniversalCocharacter_universal L _),
      component_universal _ (isUniversalCocharacter_universal L _), if_pos rfl, if_neg hc, mul_one]
  · have h3 : Algebra.norm L (QuadraticAlgebra.omega : Quadratic d L) =
        (QuadraticAlgebra.omega : Quadratic d L).norm :=
      QuadraticAlgebra.det_toLinearMap_eq_norm _
    refine h3.trans ?_
    rw [QuadraticAlgebra.norm_def, Units.neg_smul, ← hd]
    simp

end ComplementaryLemmas.Kottwitz.NormTorus
