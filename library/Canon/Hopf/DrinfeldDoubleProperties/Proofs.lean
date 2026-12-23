/-
Proofs of quasitriangularity, factorizability, the description of the centre and the criterion
for ribbon elements of the Drinfeld double.
-/
import Canon.Hopf.DrinfeldDoubleInclusion.Proofs.Centre
import Canon.Hopf.DrinfeldDoubleProperties.Statements
import Canon.Hopf.Modulus.Proofs
import Canon.Lemmas.Hopf.DoubleKauffmanRadford
import Canon.Lemmas.Hopf.FactorizableFirstLeg

/-!
# The Drinfeld double: proofs

* `Hopf.DrinfeldDouble.exists_hopfAlgebra_isUniversalRMatrix_proved`
* `Hopf.DrinfeldDouble.isFactorizable_and_bijective_proved`
* `Hopf.DrinfeldDouble.exists_braided_equivalence_center_proved`
* `Hopf.DrinfeldDouble.exists_isRibbonElement_iff_proved`
-/

universe u

open TensorProduct

namespace Hopf.DrinfeldDouble

open CategoryTheory MonoidalCategory MonoidalOpposite

variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The structure maps make the double a Hopf algebra with universal R-matrix `R`.

Route: the source takes this from its Section 7.14, where the double is found from the centre of the
category of modules. Departure: here the axioms are checked on the given structure maps
(`Hopf.DrinfeldDouble.comul_coassoc`, `Hopf.DrinfeldDouble.comul_mul`,
`Hopf.DrinfeldDouble.mul_antipode_rTensor_comul`, `Hopf.DrinfeldDouble.mul_antipode_lTensor_comul`,
`Hopf.DrinfeldDouble.isUniversalRMatrix_rMatrix`). That the multiplication is the only one with
these properties is not used. -/
theorem exists_hopfAlgebra_isUniversalRMatrix_proved :
    let μ : DrinfeldDouble k H →ₗ[k] DrinfeldDouble k H →ₗ[k] DrinfeldDouble k H := mul k H
    let Δ : DrinfeldDouble k H →ₗ[k] DrinfeldDouble k H ⊗[k] DrinfeldDouble k H :=
      DrinfeldDouble.comul k H
    let η : DrinfeldDouble k H →ₗ[k] k := DrinfeldDouble.counit k H
    let S : DrinfeldDouble k H →ₗ[k] DrinfeldDouble k H := DrinfeldDouble.antipode k H
    ∃ (D : HopfAlgCat.{u} k) (e : D ≃ₗ[k] DrinfeldDouble k H),
      (∀ x y : D, e (x * y) = μ (e x) (e y)) ∧
      e 1 = dualInclusion k H (Coalgebra.counit (R := k) (A := H)) ∧
      (∀ x : D, TensorProduct.map e.toLinearMap e.toLinearMap (Coalgebra.comul (R := k) x) =
        Δ (e x)) ∧
      (∀ x : D, Coalgebra.counit (R := k) x = η (e x)) ∧
      (∀ x : D, e (HopfAlgebra.antipode k x) = S (e x)) ∧
      IsUniversalRMatrix k
        (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap (rMatrix k H)) := by
  intro μ Δ η S
  refine ⟨DrinfeldDouble k H, LinearEquiv.refl k _, fun x y => mul_def k H x y, ?_,
    fun x => ?_, fun x => rfl, fun x => rfl, ?_⟩
  · rfl
  · simp only [LinearEquiv.refl_toLinearMap, TensorProduct.map_id, LinearMap.id_apply]
    rfl
  · simpa only [LinearEquiv.refl_symm, LinearEquiv.refl_toLinearMap, TensorProduct.map_id,
      LinearMap.id_apply] using isUniversalRMatrix_rMatrix k H

/-- The double is factorizable, with the linear forms applied to either leg.

Route: `R₂₁ R` is a sum over two bases of the double (`Hopf.DrinfeldDouble.isFactorizable_rMatrix`);
the flip gives the first leg (`Hopf.IsFactorizable.bijective_lid_rTensor`). -/
theorem isFactorizable_and_bijective_proved :
    IsFactorizable k (rMatrix k H) ∧
      ∀ (D : HopfAlgCat.{u} k) (e : DrinfeldDouble k H ≅ D) (R : D ⊗[k] D),
        R = TensorProduct.map (e.hom.toBialgHom : DrinfeldDouble k H →ₗ[k] D)
            (e.hom.toBialgHom : DrinfeldDouble k H →ₗ[k] D) (rMatrix k H) →
        Function.Bijective fun φ : Module.Dual k D =>
          TensorProduct.lid k D (φ.rTensor D (TensorProduct.comm k D D R * R)) := by
  refine ⟨isFactorizable_rMatrix k H, fun D e R hR => ?_⟩
  subst hR
  let φ : DrinfeldDouble k H →ₐ[k] D := e.hom.toBialgHom
  have hφ : Function.Bijective φ := by
    refine Function.bijective_iff_has_inverse.2 ⟨e.inv.toBialgHom, fun x => ?_, fun x => ?_⟩
    · exact congrArg (fun f => f.toBialgHom x) e.hom_inv_id
    · exact congrArg (fun f => f.toBialgHom x) e.inv_hom_id
  let ψ : DrinfeldDouble k H ≃ₗ[k] D := LinearEquiv.ofBijective φ.toLinearMap hφ
  have hQ : ∀ X : DrinfeldDouble k H ⊗[k] DrinfeldDouble k H,
      TensorProduct.comm k D D (TensorProduct.map φ.toLinearMap φ.toLinearMap X) *
          TensorProduct.map φ.toLinearMap φ.toLinearMap X =
        TensorProduct.map φ.toLinearMap φ.toLinearMap
          (TensorProduct.comm k _ _ X * X) := by
    intro X
    rw [← TensorProduct.map_comm]
    exact (map_mul (Algebra.TensorProduct.map φ φ) _ X).symm
  have hc : ∀ (X : DrinfeldDouble k H ⊗[k] DrinfeldDouble k H) (f : Module.Dual k D),
      TensorProduct.lid k D (f.rTensor D (TensorProduct.map φ.toLinearMap φ.toLinearMap X)) =
        φ (TensorProduct.lid k (DrinfeldDouble k H)
          ((ψ.dualMap f).rTensor (DrinfeldDouble k H) X)) := by
    intro X f
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have h := hφ.comp ((isFactorizable_rMatrix k H).bijective_lid_rTensor.comp ψ.dualMap.bijective)
  convert h using 1
  funext f
  exact (congrArg (fun Z => TensorProduct.lid k D (f.rTensor D Z)) (hQ _)).trans (hc _ f)

/-- The representations of the double are the centre of right half-braidings.

Route: the source refers to Proposition 8.3.8, that the double is quasitriangular
(`Hopf.DrinfeldDouble.isUniversalRMatrix_rMatrix`), and to Section 7.14. There the half-braidings
are actions of the dual that satisfy the commutation relation of the double
(`Hopf.DrinfeldDouble.inr_mul_inl`). Proposition 7.14.6 is the functor to the centre with its
inverse (`Hopf.DrinfeldDouble.exists_centreFunctor_inverse`), an isomorphism of categories here, and
Proposition 7.14.8 that it is a tensor functor; it is proved together with the compatibility with
the braiding (`Hopf.DrinfeldDouble.exists_centreFunctor_braided`). -/
theorem exists_braided_equivalence_center_proved :
    letI := fdRepBraidedCategory k H
    ∃ (γ : ∀ V, HalfBraiding ((FDRep.restrict
        (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) ⋙ mopFunctor _).obj V))
      (hγ : ∀ {V W : FDRep k (DrinfeldDouble k H)} (f : V ⟶ W) (Y : (FDRep k H)ᴹᵒᵖ),
        (FDRep.restrict (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) ⋙
            mopFunctor _).map f ▷ Y ≫ ((γ W).β Y).hom =
          ((γ V).β Y).hom ≫ Y ◁ (FDRep.restrict
            (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) ⋙ mopFunctor _).map f),
      (∀ (n : ℕ) (b : Module.Basis (Fin n) k H) (V : FDRep k (DrinfeldDouble k H))
          (X : (FDRep k H)ᴹᵒᵖ) (x : X.unmop.V) (v : V.V),
        FDRep.underlyingMap ((γ V).β X).hom.unmop (x ⊗ₜ[k] v) =
          ∑ i, V.ρ (dualInclusion k H (b.coord i)) v ⊗ₜ[k] X.unmop.ρ (b i) x) ∧
      let F := MonoidalOpposite.liftToRightCenter
        (FDRep.restrict (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H)) γ hγ
      F.IsEquivalence ∧ Nonempty F.Braided := by
  let := fdRepBraidedCategory k H
  obtain ⟨G, h1, h2⟩ := exists_centreFunctor_inverse (k := k) (H := H)
  obtain ⟨hB, -⟩ := exists_centreFunctor_braided (k := k) (H := H)
  exact ⟨centreBraiding, centreBraiding_natural, centreBraiding_apply,
    (CategoryTheory.Equivalence.mk (centreFunctor k H) G (eqToIso h1.symm)
      (eqToIso h2)).isEquivalence_functor, ⟨hB⟩⟩

/-- The criterion of Kauffman and Radford for ribbon elements of the double.

Route: the distinguished elements and the formula for `S⁴` are
`Hopf.exists_radford_antipode_iterate_four_proved`; `u S(u)⁻¹ = α g` comes from factorizability
and the integral of the double (`Hopf.DrinfeldDouble.drinfeldElement_mul_inverse_antipode_eq`);
the equivalence is `Hopf.DrinfeldDouble.exists_isRibbonElement_iff_exists_sqrt`, through the
pivotal group-like elements, with no use of quasi-ribbon elements. -/
theorem exists_isRibbonElement_iff_proved :
    ∃ (α : H →ₐ[k] k) (g : Hˣ),
      IsDistinguishedCharacter k α ∧
      (∀ α' : H →ₐ[k] k, IsDistinguishedCharacter k α' → α' = α) ∧
      IsRightDistinguishedGroupLike k (g : H) ∧
      (∀ a : H, IsRightDistinguishedGroupLike k a → a = g) ∧
      (∀ h : H, (HopfAlgebra.antipode k)^[4] h =
        g * hitRight k (α.toLinearMap ∘ₗ HopfAlgebra.antipode k)
          (hitLeft k α.toLinearMap h) * (↑g⁻¹ : H)) ∧
      ((∃ v : DrinfeldDouble k H, IsRibbonElement k (rMatrix k H) v) ↔
        ∃ (l : Hˣ) (β : H →ₐ[k] k),
          IsGroupLikeElem k (l : H) ∧ (l : H) * l = g ∧
          WithConv.toConv β.toLinearMap * WithConv.toConv β.toLinearMap =
            WithConv.toConv α.toLinearMap ∧
          ∀ h : H, HopfAlgebra.antipode k (HopfAlgebra.antipode k h) =
            l * hitRight k (β.toLinearMap ∘ₗ HopfAlgebra.antipode k)
              (hitLeft k β.toLinearMap h) * (↑l⁻¹ : H)) := by
  obtain ⟨α, g, g', hα, hαu, hg, hgu, -, -, -, -, hS⟩ :=
    exists_radford_antipode_iterate_four_proved (k := k) (H := H)
  have hinv : ∀ l : Hˣ, IsGroupLikeElem k (l : H) →
      (↑l⁻¹ : H) = HopfAlgebra.antipode k (l : H) :=
    fun l hl => Units.inv_eq_of_mul_eq_one_right hl.mul_antipode_cancel
  refine ⟨α, g, hα, hαu, hg, hgu, fun h => (hS h).2.1, ?_⟩
  rw [exists_isRibbonElement_iff_exists_sqrt hα hg]
  constructor
  · rintro ⟨l, β, hl, h1, h2, h3⟩
    refine ⟨hl.isUnit.unit, β, hl, h1, h2, fun h => ?_⟩
    rw [hinv _ hl]
    exact h3 h
  · rintro ⟨l, β, hl, h1, h2, h3⟩
    exact ⟨l, β, hl, h1, h2, fun h => by rw [← hinv l hl]; exact h3 h⟩

end Hopf.DrinfeldDouble
