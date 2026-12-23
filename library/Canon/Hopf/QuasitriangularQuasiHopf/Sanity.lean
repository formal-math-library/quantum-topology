/-
Tests for quasitriangular quasi-Hopf algebras.
-/
import Canon.Hopf.QuasitriangularQuasiHopf
import Canon.Hopf.QuasiHopfAlgebra.Sanity
import Canon.Hopf.Quasitriangular
import Canon.Lemmas.Hopf.AdicQuasiBialgebra
import Canon.Lemmas.Hopf.AbelianCocycle
import Canon.Lemmas.Hopf.Drinfeld
import Canon.Lemmas.Hopf.RepHexagon
import Canon.Lemmas.Hopf.SweedlerRMatrix
import Mathlib.Data.Fintype.Perm
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Tests for `Hopf.QuasitriangularQuasiHopfAlgebra`

The algebraic notion is given back: for `I = ⊥`, and whenever the tensor powers of `H` are
separated and complete, the structures are the quasi-Hopf algebras over `k`, in the sense of
`QuasiBialgebra.IsQuasiHopf`, with an invertible `R` in `H ⊗ H` satisfying Drinfeld's three
laws in the algebraic tensor powers (`exists_ofQuasiBialgebra_iff`,
`exists_eq_ofQuasiBialgebra`). With the associator `1` on a Hopf algebra they are the universal
R-matrices of `Hopf.IsUniversalRMatrix` (`exists_ofBialgebra_iff`).

The braiding of the modules: for such algebraic data the maps `c : V ⊗ W → W ⊗ V`, the action
of `R` followed by the flip, are bijective homomorphisms of modules
(`isRepHom_braidMap_of_eq`) and satisfy the two hexagon identities for the associativity
constraint given by the action of `Φ` (`hexagon_fst_braidMap`, `hexagon_snd_braidMap`).

Examples: Sweedler's Hopf algebra with its R-matrices `R_a`; the functions on a finite group
with a 3-cocycle `ω` and `R` with values `r`, exactly when the group is commutative and
`(ω, r)` satisfies the hexagon equations of an abelian 3-cocycle (`exists_ofCocycle_iff`); the
twist of the trivial structure on the functions on the cyclic group of order three, over `ℚ`
and, in the formal setting, over `ℚ⟦X⟧` with the `X`-adically completed tensor product and
the value `exp X`; the functions on the group of order two with the associator of value `-1`
at `(-1, -1, -1)` and `R(-1, -1) = i`.

Non-examples: `R = 1` on Sweedler's Hopf algebra; the functions on a non-commutative group,
for every associator and `R`; the functions on the group of order two with the associator of
value `-1` over `ℚ`, which has no square root of `-1`; the functions on a monoid that is not
a group, which have no antipode.
-/

namespace Hopf

namespace QuasitriangularQuasiHopfAlgebra

open scoped TensorProduct

open AdicAlgebra

universe u v

section Algebraic

variable {k : Type u} [CommRing k] (I : Ideal k) {H : Type v} [Ring H] [Algebra k H]

/-- A quasi-Hopf algebra over `k` with an invertible element `R` of `H ⊗ H` that
satisfies Drinfeld's three laws for the algebraic tensor product, as a quasitriangular
quasi-Hopf algebra for the `I`-adically completed tensor product: the comultiplication, the
associator and `R` are read in the completions. -/
noncomputable def ofAlgebraic (Q : QuasiBialgebra k H) (hQ : Q.IsQuasiHopf) (R : (H ⊗[k] H)ˣ)
    (h₁ : ∀ h : H, R.val * Q.comul h =
      (Algebra.TensorProduct.comm k H H).toAlgHom (Q.comul h) * R.val)
    (h₂ : Algebra.TensorProduct.map Q.comul (AlgHom.id k H) R.val =
      swapLast k H (swapFirst k H Q.associator.val) *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k H) R.val * swapLast k H Q.associator⁻¹.val *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k H) R.val * Q.associator.val)
    (h₃ : comulLast H Q.comul R.val =
      swapFirst k H (swapLast k H Q.associator⁻¹.val) *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k H) R.val * swapFirst k H Q.associator.val *
        (Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) R.val *
        Q.associator⁻¹.val) :
    QuasitriangularQuasiHopfAlgebra I H :=
  { AdicQuasiBialgebra.ofQuasiBialgebra I Q with
    exists_antipode := by
      obtain ⟨S, α, β, ⟨h1, h2, h3, h4, h5, h6⟩, hS⟩ := hQ
      refine ⟨S, α, β, h1, h2, fun a => ?_, fun a => ?_, ?_, ?_, hS⟩
      · exact (mapLinear_of I _ _).trans (congrArg (of I H) (h3 a))
      · exact (mapLinear_of I _ _).trans (congrArg (of I H) (h4 a))
      · exact (mapLinear_of I _ _).trans ((congrArg (of I H) h5).trans (map_one _))
      · exact (mapLinear_of I _ _).trans ((congrArg (of I H) h6).trans (map_one _))
    rMatrix := Units.map (of I (H ⊗[k] H)).toMonoidHom R
    rMatrix_comul := fun h => by
      change of I _ R.val * of I _ (Q.comul h) = map I _ (of I _ (Q.comul h)) * of I _ R.val
      rw [map_of, ← map_mul, ← map_mul, h₁]
    hexagon_fst := by
      change comulLeft I ((of I (H ⊗[k] H)).comp Q.comul) (of I _ R.val) =
        map I _ (of I _ Q.associator.val) * map I _ (of I _ R.val) *
          map I _ (of I _ Q.associator⁻¹.val) * oneTensor I H (of I _ R.val) *
          of I _ Q.associator.val
      simp only [comulLeft_of_comp, oneTensor, map_of]
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
      exact congrArg _ h₂
    hexagon_snd := by
      change comulRight I H ((of I (H ⊗[k] H)).comp Q.comul) (of I _ R.val) =
        map I _ (of I _ Q.associator⁻¹.val) * map I _ (of I _ R.val) *
          map I _ (of I _ Q.associator.val) * tensorOne I H (of I _ R.val) *
          of I _ Q.associator⁻¹.val
      simp only [comulRight_of_comp, tensorOne, map_of]
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
      exact congrArg _ h₃ }

/-- Link. The quasi-bialgebra over `k` under a quasitriangular quasi-Hopf algebra is a
quasi-Hopf algebra in the sense of `QuasiBialgebra.IsQuasiHopf`: the antipode of the notion,
asked in the completion of `H`, is an antipode of the quasi-bialgebra when `H` is separated. -/
theorem isQuasiHopf_of_eq_ofQuasiBialgebra [IsHausdorff I H]
    (T : QuasitriangularQuasiHopfAlgebra I H) (Q : QuasiBialgebra k H)
    (hT : T.toAdicQuasiBialgebra = AdicQuasiBialgebra.ofQuasiBialgebra I Q) :
    Q.IsQuasiHopf := by
  obtain ⟨S, α, β, h1, h2, h3, h4, h5, h6, hS⟩ := T.exists_antipode
  rw [hT] at h3 h4 h5 h6
  refine ⟨S, α, β, ⟨h1, h2, fun a => ?_, fun a => ?_, ?_, ?_⟩, hS⟩
  · exact of_injective I H ((mapLinear_of I _ _).symm.trans (h3 a))
  · exact of_injective I H ((mapLinear_of I _ _).symm.trans (h4 a))
  · exact of_injective I H ((mapLinear_of I _ _).symm.trans (h5.trans (map_one _).symm))
  · exact of_injective I H ((mapLinear_of I _ _).symm.trans (h6.trans (map_one _).symm))

/-- Link. When `H` and its tensor square and cube are separated, as for `I = ⊥`, a
quasi-bialgebra `(H, Δ, ε, Φ)` over `k` and an invertible element `R` of `H ⊗ H` give a
quasitriangular quasi-Hopf algebra for the completed tensor product exactly when the
quasi-bialgebra is a quasi-Hopf algebra, in the sense of `QuasiBialgebra.IsQuasiHopf`, and
`R Δ(h) = Δᵒᵖ(h) R`, `(Δ ⊗ id)(R) = Φ₃₁₂ R₁₃ Φ₁₃₂⁻¹ R₂₃ Φ` and
`(id ⊗ Δ)(R) = Φ₂₃₁⁻¹ R₁₃ Φ₂₁₃ R₁₂ Φ⁻¹` hold in the algebraic tensor powers. -/
theorem exists_ofQuasiBialgebra_iff [IsHausdorff I H] [IsHausdorff I (H ⊗[k] H)]
    [IsHausdorff I ((H ⊗[k] H) ⊗[k] H)] (Q : QuasiBialgebra k H) (R : (H ⊗[k] H)ˣ) :
    (∃ T : QuasitriangularQuasiHopfAlgebra I H,
        T.toAdicQuasiBialgebra = AdicQuasiBialgebra.ofQuasiBialgebra I Q ∧
        T.rMatrix = Units.map (of I (H ⊗[k] H)).toMonoidHom R) ↔
      Q.IsQuasiHopf ∧
      (∀ h : H, R.val * Q.comul h =
        (Algebra.TensorProduct.comm k H H).toAlgHom (Q.comul h) * R.val) ∧
      Algebra.TensorProduct.map Q.comul (AlgHom.id k H) R.val =
        swapLast k H (swapFirst k H Q.associator.val) *
          Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
            (AlgHom.id k H) R.val * swapLast k H Q.associator⁻¹.val *
          Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
            (AlgHom.id k H) R.val * Q.associator.val ∧
      comulLast H Q.comul R.val =
        swapFirst k H (swapLast k H Q.associator⁻¹.val) *
          Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
            (AlgHom.id k H) R.val * swapFirst k H Q.associator.val *
          (Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) R.val *
          Q.associator⁻¹.val := by
  constructor
  · rintro ⟨T, hT, hR⟩
    refine ⟨?_, fun h => ?_, ?_, ?_⟩
    · exact isQuasiHopf_of_eq_ofQuasiBialgebra I T Q hT
    · have e := T.rMatrix_comul h
      rw [hT, hR] at e
      change of I _ R.val * of I _ (Q.comul h) = map I _ (of I _ (Q.comul h)) * of I _ R.val
        at e
      rw [map_of, ← map_mul, ← map_mul] at e
      exact of_injective I _ e
    · have e := T.hexagon_fst
      rw [hT, hR] at e
      change comulLeft I ((of I (H ⊗[k] H)).comp Q.comul) (of I _ R.val) =
        map I _ (of I _ Q.associator.val) * map I _ (of I _ R.val) *
          map I _ (of I _ Q.associator⁻¹.val) * oneTensor I H (of I _ R.val) *
          of I _ Q.associator.val at e
      simp only [comulLeft_of_comp, oneTensor, map_of] at e
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul] at e
      exact of_injective I _ e
    · have e := T.hexagon_snd
      rw [hT, hR] at e
      change comulRight I H ((of I (H ⊗[k] H)).comp Q.comul) (of I _ R.val) =
        map I _ (of I _ Q.associator⁻¹.val) * map I _ (of I _ R.val) *
          map I _ (of I _ Q.associator.val) * tensorOne I H (of I _ R.val) *
          of I _ Q.associator⁻¹.val at e
      simp only [comulRight_of_comp, tensorOne, map_of] at e
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul] at e
      exact of_injective I _ e
  · rintro ⟨hQ, h₁, h₂, h₃⟩
    exact ⟨ofAlgebraic I Q hQ R h₁ h₂ h₃, rfl, rfl⟩

/-- When the tensor powers of `H` are separated and complete, as for `I = ⊥`, every
quasitriangular quasi-Hopf algebra for the completed tensor product comes from a
quasi-bialgebra over `k` and an invertible element of `H ⊗ H`: with
`exists_ofQuasiBialgebra_iff`, for `I = ⊥` the notion is that of a quasi-Hopf algebra over `k`
with an element `R` satisfying Drinfeld's laws for the algebraic tensor product. -/
theorem exists_eq_ofQuasiBialgebra [IsHausdorff I H] [IsAdicComplete I (H ⊗[k] H)]
    [IsAdicComplete I ((H ⊗[k] H) ⊗[k] H)] [IsHausdorff I (((H ⊗[k] H) ⊗[k] H) ⊗[k] H)]
    (T : QuasitriangularQuasiHopfAlgebra I H) :
    ∃ (Q : QuasiBialgebra k H) (R : (H ⊗[k] H)ˣ),
      T.toAdicQuasiBialgebra = AdicQuasiBialgebra.ofQuasiBialgebra I Q ∧
      T.rMatrix = Units.map (of I (H ⊗[k] H)).toMonoidHom R := by
  have hΔ : T.comul = (of I (H ⊗[k] H)).comp
      ((ofEquiv I (H ⊗[k] H)).symm.toAlgHom.comp T.comul) :=
    AlgHom.ext fun h => ((ofEquiv I (H ⊗[k] H)).apply_symm_apply (T.comul h)).symm
  have hΦ : T.associator = Units.map (of I ((H ⊗[k] H) ⊗[k] H)).toMonoidHom
      (Units.map (ofEquiv I ((H ⊗[k] H) ⊗[k] H)).symm.toAlgHom.toMonoidHom T.associator) :=
    Units.ext ((ofEquiv I ((H ⊗[k] H) ⊗[k] H)).apply_symm_apply T.associator.val).symm
  refine ⟨AdicQuasiBialgebra.toQuasiBialgebra I T.toAdicQuasiBialgebra _ _ hΔ hΦ,
    Units.map (ofEquiv I (H ⊗[k] H)).symm.toAlgHom.toMonoidHom T.rMatrix,
    (AdicQuasiBialgebra.ofQuasiBialgebra_toQuasiBialgebra I _ _ _ hΔ hΦ).symm,
    Units.ext ((ofEquiv I (H ⊗[k] H)).apply_symm_apply T.rMatrix.val).symm⟩

end Algebraic

section Modules

variable {k : Type u} [CommRing k] (I : Ideal k) {H : Type v} [Ring H] [Algebra k H]
  [IsHausdorff I H] [IsHausdorff I (H ⊗[k] H)] [IsHausdorff I ((H ⊗[k] H) ⊗[k] H)]
  {U V W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- The braiding of the modules. For a quasitriangular quasi-Hopf algebra whose
comultiplication `Δ`, associator and element `R` come from the algebraic tensor powers, as all
do for `I = ⊥`, and modules `V`, `W` over `H`, the map `c : V ⊗ W → W ⊗ V`, the action of `R`
followed by the flip (`Hopf.braidMap`), is a homomorphism of modules from `V ⊗ W` to `W ⊗ V`,
where `H` acts on a tensor product through `Δ`, and it is bijective. It is natural in `V` and
`W` by `Hopf.braidMap_natural`. -/
theorem isRepHom_braidMap_of_eq (T : QuasitriangularQuasiHopfAlgebra I H)
    (Q : QuasiBialgebra k H) (R : (H ⊗[k] H)ˣ)
    (hT : T.toAdicQuasiBialgebra = AdicQuasiBialgebra.ofQuasiBialgebra I Q)
    (hR : T.rMatrix = Units.map (of I (H ⊗[k] H)).toMonoidHom R)
    (ρ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W) :
    IsRepHom ((extTensorRep ρ σ).comp Q.comul) ((extTensorRep σ ρ).comp Q.comul)
        (braidMap R.val ρ σ) ∧
      Function.Bijective (braidMap R.val ρ σ) := by
  obtain ⟨-, h₁, -, -⟩ := (exists_ofQuasiBialgebra_iff I Q R).1 ⟨T, hT, hR⟩
  refine ⟨fun a => ?_, ?_⟩
  · change ((TensorProduct.comm k V W).toLinearMap ∘ₗ extTensorRep ρ σ R.val) ∘ₗ
      extTensorRep ρ σ (Q.comul a) =
        extTensorRep σ ρ (Q.comul a) ∘ₗ
          ((TensorProduct.comm k V W).toLinearMap ∘ₗ extTensorRep ρ σ R.val)
    rw [LinearMap.comp_assoc, ← Module.End.mul_eq_comp, ← map_mul, h₁ a, map_mul,
      Module.End.mul_eq_comp, ← LinearMap.comp_assoc]
    change ((TensorProduct.comm k V W).toLinearMap ∘ₗ
      extTensorRep ρ σ (TensorProduct.comm k H H (Q.comul a))) ∘ₗ extTensorRep ρ σ R.val = _
    rw [comm_comp_extTensorRep_flip, LinearMap.comp_assoc]
  · exact ⟨fun x y h => by
      have e := congrArg (extTensorRep ρ σ (Ring.inverse R.val) ∘ₗ
        (TensorProduct.comm k V W).symm.toLinearMap) h
      rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply,
        extTensorRep_inverse_comp_braidMap R.isUnit] at e,
      fun y => ⟨(extTensorRep ρ σ (Ring.inverse R.val) ∘ₗ
        (TensorProduct.comm k V W).symm.toLinearMap) y,
        LinearMap.congr_fun (braidMap_comp_extTensorRep_inverse R.isUnit ρ σ) y⟩⟩

/-- The first hexagon identity of the braiding of the modules. For algebraic data as in
`isRepHom_braidMap_of_eq` and modules `U`, `V`, `W` over `H`, with the associativity
constraint `a_{U,V,W} : (U ⊗ V) ⊗ W → U ⊗ (V ⊗ W)` the action of `Φ` followed by the
reassociation, and its inverse the reassociation followed by the action of `Φ⁻¹`, the braiding
satisfies `c_{U ⊗ V, W} = a_{W,U,V} ∘ (c_{U,W} ⊗ id) ∘ a_{U,W,V}⁻¹ ∘ (id ⊗ c_{V,W}) ∘ a_{U,V,W}`. -/
theorem hexagon_fst_braidMap (T : QuasitriangularQuasiHopfAlgebra I H)
    (Q : QuasiBialgebra k H) (R : (H ⊗[k] H)ˣ)
    (hT : T.toAdicQuasiBialgebra = AdicQuasiBialgebra.ofQuasiBialgebra I Q)
    (hR : T.rMatrix = Units.map (of I (H ⊗[k] H)).toMonoidHom R)
    (ρ : H →ₐ[k] Module.End k U) (σ : H →ₐ[k] Module.End k V) (τ : H →ₐ[k] Module.End k W) :
    braidMap R.val ((extTensorRep ρ σ).comp Q.comul) τ =
      ((TensorProduct.assoc k W U V).toLinearMap ∘ₗ
          extTensorRep (extTensorRep τ ρ) σ Q.associator.val) ∘ₗ
        (braidMap R.val ρ τ).rTensor V ∘ₗ
        (extTensorRep (extTensorRep ρ τ) σ Q.associator⁻¹.val ∘ₗ
          (TensorProduct.assoc k U W V).symm.toLinearMap) ∘ₗ
        (braidMap R.val σ τ).lTensor U ∘ₗ
        ((TensorProduct.assoc k U V W).toLinearMap ∘ₗ
          extTensorRep (extTensorRep ρ σ) τ Q.associator.val) := by
  obtain ⟨-, -, h₂, -⟩ := (exists_ofQuasiBialgebra_iff I Q R).1 ⟨T, hT, hR⟩
  exact braidMap_comp_comul_left Q.comul _ _ _ h₂ ρ σ τ

/-- The second hexagon identity of the braiding of the modules. For algebraic data as in
`isRepHom_braidMap_of_eq` and modules `U`, `V`, `W` over `H`, with `a` as in
`hexagon_fst_braidMap`, the braiding satisfies
`c_{U, V ⊗ W} = a_{V,W,U}⁻¹ ∘ (id ⊗ c_{U,W}) ∘ a_{V,U,W} ∘ (c_{U,V} ⊗ id) ∘ a_{U,V,W}⁻¹`. -/
theorem hexagon_snd_braidMap (T : QuasitriangularQuasiHopfAlgebra I H)
    (Q : QuasiBialgebra k H) (R : (H ⊗[k] H)ˣ)
    (hT : T.toAdicQuasiBialgebra = AdicQuasiBialgebra.ofQuasiBialgebra I Q)
    (hR : T.rMatrix = Units.map (of I (H ⊗[k] H)).toMonoidHom R)
    (ρ : H →ₐ[k] Module.End k U) (σ : H →ₐ[k] Module.End k V) (τ : H →ₐ[k] Module.End k W) :
    braidMap R.val ρ ((extTensorRep σ τ).comp Q.comul) =
      (extTensorRep (extTensorRep σ τ) ρ Q.associator⁻¹.val ∘ₗ
          (TensorProduct.assoc k V W U).symm.toLinearMap) ∘ₗ
        (braidMap R.val ρ τ).lTensor V ∘ₗ
        ((TensorProduct.assoc k V U W).toLinearMap ∘ₗ
          extTensorRep (extTensorRep σ ρ) τ Q.associator.val) ∘ₗ
        (braidMap R.val ρ σ).rTensor W ∘ₗ
        (extTensorRep (extTensorRep ρ σ) τ Q.associator⁻¹.val ∘ₗ
          (TensorProduct.assoc k U V W).symm.toLinearMap) := by
  obtain ⟨-, -, -, h₃⟩ := (exists_ofQuasiBialgebra_iff I Q R).1 ⟨T, hT, hR⟩
  exact braidMap_comp_comul_right Q.comul _ _ _ h₃ ρ σ τ

end Modules

section Hopf

variable {k : Type u} [CommRing k] (I : Ideal k) (H : Type v) [Ring H] [HopfAlgebra k H]

/-- Link. On a Hopf algebra, with its own comultiplication and counit and the associator `1`,
the elements `R` that give a quasitriangular quasi-Hopf algebra are the universal R-matrices
in the sense of `Hopf.IsUniversalRMatrix`: a quasitriangular quasi-Hopf algebra with trivial
associator is a quasitriangular Hopf algebra. The antipode of a quasitriangular Hopf algebra
is bijective, so nothing is asked of it. -/
theorem exists_ofBialgebra_iff [IsHausdorff I H] [IsHausdorff I (H ⊗[k] H)]
    [IsHausdorff I ((H ⊗[k] H) ⊗[k] H)] (R : (H ⊗[k] H)ˣ) :
    (∃ T : QuasitriangularQuasiHopfAlgebra I H,
        T.toAdicQuasiBialgebra = AdicQuasiBialgebra.ofBialgebra I H ∧
        T.rMatrix = Units.map (of I (H ⊗[k] H)).toMonoidHom R) ↔
      IsUniversalRMatrix k R.val := by
  rw [show AdicQuasiBialgebra.ofBialgebra I H =
    AdicQuasiBialgebra.ofQuasiBialgebra I (QuasiBialgebra.ofBialgebra k H) from rfl,
    exists_ofQuasiBialgebra_iff, QuasiBialgebra.isQuasiHopf_ofBialgebra_iff]
  have h1 : (QuasiBialgebra.ofBialgebra k H).associator = 1 := rfl
  simp only [h1, inv_one, Units.val_one, map_one, one_mul, mul_one]
  constructor
  · rintro ⟨-, h₁, h₂, h₃⟩
    exact ⟨R.isUnit, h₁, h₂, h₃⟩
  · intro hR
    exact ⟨hR.antipode_bijective, hR.mul_comul, hR.comul_fst, hR.comul_snd⟩

/-- Example. Sweedler's four-dimensional Hopf algebra over `ℚ`, which is neither commutative
nor cocommutative, with the associator `1` and each of its R-matrices
`R_a = ½ (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g) + (a/2) (x ⊗ x + x ⊗ gx - gx ⊗ x + gx ⊗ gx)`. -/
theorem exists_sweedler (a : ℚ) :
    ∃ T : QuasitriangularQuasiHopfAlgebra (⊥ : Ideal ℚ) (Sweedler ℚ),
      T.toAdicQuasiBialgebra = AdicQuasiBialgebra.ofBialgebra ⊥ (Sweedler ℚ) ∧
      T.rMatrix.val = of ⊥ _ (Sweedler.rMatrix 2⁻¹ a) := by
  have hh : (2 : ℚ) * 2⁻¹ = 1 := by norm_num
  obtain ⟨T, hT, hT'⟩ := (exists_ofBialgebra_iff ⊥ (Sweedler ℚ)
    ⟨Sweedler.rMatrix 2⁻¹ a, TensorProduct.comm ℚ _ _ (Sweedler.rMatrix 2⁻¹ a),
      Sweedler.rMatrix_mul_comm hh a, Sweedler.comm_mul_rMatrix hh a⟩).2
    ⟨⟨_, rfl⟩, Sweedler.rMatrix_mul_comul _ a, Sweedler.rTensor_comul_rMatrix hh a,
      Sweedler.lTensor_comul_rMatrix hh a⟩
  exact ⟨T, hT, by rw [hT']; rfl⟩

/-- Non-example. On Sweedler's Hopf algebra with the associator `1` the element `R = 1` does
not give a quasitriangular quasi-Hopf algebra: the comultiplication is not cocommutative. -/
theorem not_exists_sweedler_one :
    ¬ ∃ T : QuasitriangularQuasiHopfAlgebra (⊥ : Ideal ℚ) (Sweedler ℚ),
      T.toAdicQuasiBialgebra = AdicQuasiBialgebra.ofBialgebra ⊥ (Sweedler ℚ) ∧
      T.rMatrix = 1 := by
  rintro ⟨T, hT, hR⟩
  have h := (exists_ofBialgebra_iff ⊥ (Sweedler ℚ) 1).1 ⟨T, hT, by rw [hR, map_one]⟩
  have e := h.mul_comul Sweedler.x
  rw [Units.val_one, one_mul, mul_one] at e
  exact Sweedler.comm_comul_x_ne one_ne_zero e.symm

end Hopf

section Fun

variable {k : Type u} [CommRing k] [Nontrivial k] (I : Ideal k)

/-- A function algebra with the comultiplication of a binary operation that is not commutative
carries no quasitriangular quasi-Hopf algebra, whatever the counit, the associator and `R`:
the law `R Δ(f) = Δᵒᵖ(f) R` forces the operation to be commutative. -/
theorem comm_of_comul_eq {M : Type v} [Fintype M] [DecidableEq M] (m : M → M → M)
    [IsHausdorff I ((M → k) ⊗[k] (M → k))] (T : QuasitriangularQuasiHopfAlgebra I (M → k))
    (hT : T.comul = (of I ((M → k) ⊗[k] (M → k))).comp (FunAlg.comul k m)) (a b : M) :
    m a b = m b a := by
  refine (FunAlg.mul_comul_iff (k := k) m 1).1 (fun f => ?_) a b
  have e := T.rMatrix_comul f
  rw [hT] at e
  change T.rMatrix.val * of I _ (FunAlg.comul k m f) =
    map I _ (of I _ (FunAlg.comul k m f)) * T.rMatrix.val at e
  rw [map_of] at e
  have hc : Commute (of I ((M → k) ⊗[k] (M → k))
      ((Algebra.TensorProduct.comm k (M → k) (M → k)).toAlgHom (FunAlg.comul k m f)))
      T.rMatrix.val := by
    have h := commute_of_map I (AlgHom.id k ((M → k) ⊗[k] (M → k)))
      ((Algebra.TensorProduct.comm k (M → k) (M → k)).toAlgHom (FunAlg.comul k m f))
      (fun s => Commute.all _ _) T.rMatrix.val
    rwa [map_id] at h
  rw [hc.eq] at e
  rw [Units.val_one, one_mul, mul_one]
  exact of_injective I _ ((Units.mul_right_inj T.rMatrix).1 e)

variable {G : Type v} [Fintype G] [DecidableEq G] [Group G]

/-- The function algebra of a finite group `G` with a normalised 3-cocycle `ω` as associator
and the element `R` with the invertible values `r(a, b)`: it is a quasitriangular quasi-Hopf
algebra exactly when `G` is commutative and `(ω, r)` satisfies the two hexagon equations of an
abelian 3-cocycle, `r(ab, c) = ω(c, a, b) r(a, c) ω(a, c, b)⁻¹ r(b, c) ω(a, b, c)` and
`r(a, bc) = ω(b, c, a)⁻¹ r(a, c) ω(b, a, c) r(a, b) ω(a, b, c)⁻¹`. These are the braidings of
the category of `G`-graded modules with associativity constraint `ω`. -/
theorem exists_ofCocycle_iff [IsHausdorff I (G → k)] [IsHausdorff I ((G → k) ⊗[k] (G → k))]
    [IsHausdorff I (((G → k) ⊗[k] (G → k)) ⊗[k] (G → k))] (ω : G → G → G → kˣ) (hω) (hn)
    (r : G → G → kˣ) :
    (∃ T : QuasitriangularQuasiHopfAlgebra I (G → k),
        T.toAdicQuasiBialgebra = AdicQuasiBialgebra.ofCocycle I ω hω hn ∧
        T.rMatrix = Units.map (of I ((G → k) ⊗[k] (G → k))).toMonoidHom (FunAlg.unitTwo r)) ↔
      (∀ a b : G, a * b = b * a) ∧
      (∀ a b c, r (a * b) c = ω c a b * r a c * (ω a c b)⁻¹ * r b c * ω a b c) ∧
      ∀ a b c, r a (b * c) = (ω b c a)⁻¹ * r a c * ω b a c * r a b * (ω a b c)⁻¹ := by
  have hq : (AdicQuasiBialgebra.baseOfCocycle ω hω hn).IsQuasiHopf :=
    QuasiBialgebra.isQuasiHopf_ofCocycle ω hω hn
  rw [show AdicQuasiBialgebra.ofCocycle I ω hω hn =
    AdicQuasiBialgebra.ofQuasiBialgebra I (AdicQuasiBialgebra.baseOfCocycle ω hω hn) from rfl,
    exists_ofQuasiBialgebra_iff, and_iff_right hq]
  refine and_congr (FunAlg.mul_comul_iff (· * ·) (FunAlg.unitTwo r)) (and_congr ?_ ?_)
  · refine (FunAlg.hexagon_fst_iff (· * ·) (FunAlg.unitThree ω) (FunAlg.unitTwo r)).trans ?_
    refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun c => ?_
    simp only [FunAlg.evalTwo_unitTwo, FunAlg.evalThree_unitThree,
      FunAlg.evalThree_unitThree_inv, Units.ext_iff, Units.val_mul]
  · refine (FunAlg.hexagon_snd_iff (· * ·) (FunAlg.unitThree ω) (FunAlg.unitTwo r)).trans ?_
    refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun c => ?_
    simp only [FunAlg.evalTwo_unitTwo, FunAlg.evalThree_unitThree,
      FunAlg.evalThree_unitThree_inv, Units.ext_iff, Units.val_mul]

/-- The direction of `exists_ofCocycle_iff` that builds the structure holds for every ideal
`I`, with no assumption of separation. -/
theorem exists_ofCocycle_of_hexagon (ω : G → G → G → kˣ) (hω) (hn) (r : G → G → kˣ)
    (hc : ∀ a b : G, a * b = b * a)
    (h₁ : ∀ a b c, r (a * b) c = ω c a b * r a c * (ω a c b)⁻¹ * r b c * ω a b c)
    (h₂ : ∀ a b c, r a (b * c) = (ω b c a)⁻¹ * r a c * ω b a c * r a b * (ω a b c)⁻¹) :
    ∃ T : QuasitriangularQuasiHopfAlgebra I (G → k),
      T.toAdicQuasiBialgebra = AdicQuasiBialgebra.ofCocycle I ω hω hn ∧
      T.rMatrix = Units.map (of I ((G → k) ⊗[k] (G → k))).toMonoidHom (FunAlg.unitTwo r) := by
  refine ⟨ofAlgebraic I (AdicQuasiBialgebra.baseOfCocycle ω hω hn)
    (QuasiBialgebra.isQuasiHopf_ofCocycle ω hω hn) (FunAlg.unitTwo r)
    ((FunAlg.mul_comul_iff (· * ·) (FunAlg.unitTwo r)).2 hc)
    ((FunAlg.hexagon_fst_iff (· * ·) (FunAlg.unitThree ω) (FunAlg.unitTwo r)).2
      fun a b c => ?_)
    ((FunAlg.hexagon_snd_iff (· * ·) (FunAlg.unitThree ω) (FunAlg.unitTwo r)).2
      fun a b c => ?_), rfl, rfl⟩
  · simp only [FunAlg.evalTwo_unitTwo, FunAlg.evalThree_unitThree,
      FunAlg.evalThree_unitThree_inv, h₁ a b c, Units.val_mul]
  · simp only [FunAlg.evalTwo_unitTwo, FunAlg.evalThree_unitThree,
      FunAlg.evalThree_unitThree_inv, h₂ a b c, Units.val_mul]

end Fun

section Examples

variable {k : Type u} [CommRing k] [Nontrivial k] (I : Ideal k)

/-- Example. The functions on the cyclic group of order three, for every ground ring `k`,
ideal `I` and unit `t`: the associator has the values of the 3-cocycle `FunAlg.cocycleThree t`
and `R` the values of `FunAlg.braidThree t`, the twists of the trivial ones by the 2-cochain
with value `t` at `(g, g²)`. -/
theorem exists_cocycleThree (t : kˣ) :
    ∃ T : QuasitriangularQuasiHopfAlgebra I (Multiplicative (ZMod 3) → k),
      T.toAdicQuasiBialgebra = AdicQuasiBialgebra.ofCocycle I (FunAlg.cocycleThree t)
        (FunAlg.cocycleThree_cocycle t) (FunAlg.cocycleThree_normalised t) ∧
      T.rMatrix = Units.map (of I _).toMonoidHom (FunAlg.unitTwo (FunAlg.braidThree t)) :=
  exists_ofCocycle_of_hexagon I _ _ _ _ mul_comm (FunAlg.braidThree_hexagon_fst t)
    (FunAlg.braidThree_hexagon_snd t)

/-- Example over `ℚ`, for the algebraic tensor product: the functions on the cyclic group of
order three with the twist of value `2`. The associator, with value `1/2` at `(g, g, g)`, and
`R`, with value `2` at `(g, g²)`, are not `1`. -/
theorem exists_cocycleThree_rat :
    ∃ T : QuasitriangularQuasiHopfAlgebra (⊥ : Ideal ℚ) (Multiplicative (ZMod 3) → ℚ),
      T.toAdicQuasiBialgebra = AdicQuasiBialgebra.ofCocycle ⊥
        (FunAlg.cocycleThree (Units.mk0 (2 : ℚ) two_ne_zero))
        (FunAlg.cocycleThree_cocycle _) (FunAlg.cocycleThree_normalised _) ∧
      T.rMatrix = Units.map (of ⊥ _).toMonoidHom
        (FunAlg.unitTwo (FunAlg.braidThree (Units.mk0 (2 : ℚ) two_ne_zero))) ∧
      T.associator ≠ 1 ∧ T.rMatrix ≠ 1 := by
  obtain ⟨T, hT, hR⟩ := exists_cocycleThree (⊥ : Ideal ℚ) (Units.mk0 (2 : ℚ) two_ne_zero)
  refine ⟨T, hT, hR, fun h => ?_, fun h => ?_⟩
  · have hΦ : T.associator = Units.map (of ⊥ _).toMonoidHom
        (FunAlg.unitThree (FunAlg.cocycleThree (Units.mk0 (2 : ℚ) two_ne_zero))) :=
      congrArg AdicQuasiBialgebra.associator hT
    rw [h] at hΦ
    have e := congrArg Units.val hΦ
    rw [coe_units_map_of, Units.val_one, ← map_one (of ⊥ _)] at e
    have e' := congrArg (FunAlg.evalThree ℚ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd 1)) (of_injective ⊥ _ e)
    rw [FunAlg.evalThree_one, FunAlg.evalThree_unitThree, FunAlg.cocycleThree_ofAdd_one] at e'
    norm_num at e'
  · rw [h] at hR
    have e := congrArg Units.val hR
    rw [coe_units_map_of, Units.val_one, ← map_one (of ⊥ _)] at e
    have e' := congrArg (FunAlg.evalTwo ℚ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 2))
      (of_injective ⊥ _ e)
    rw [FunAlg.evalTwo_one, FunAlg.evalTwo_unitTwo, FunAlg.braidThree_ofAdd_one_two] at e'
    norm_num at e'

/-- Example in the formal setting: over the power series ring `ℚ⟦X⟧` with the `X`-adically
completed tensor product, the functions on the cyclic group of order three with the twist of
value `exp X`. The values of the associator and of `R` are power series: `R` has the value
`exp X` at `(g, g²)`. -/
theorem exists_cocycleThree_powerSeries :
    ∃ T : QuasitriangularQuasiHopfAlgebra (Ideal.span {(PowerSeries.X : PowerSeries ℚ)})
        (Multiplicative (ZMod 3) → PowerSeries ℚ),
      T.toAdicQuasiBialgebra = AdicQuasiBialgebra.ofCocycle _
        (FunAlg.cocycleThree (Units.mkOfMulEqOne (PowerSeries.exp ℚ)
          (PowerSeries.evalNegHom (PowerSeries.exp ℚ)) PowerSeries.exp_mul_exp_neg_eq_one))
        (FunAlg.cocycleThree_cocycle _) (FunAlg.cocycleThree_normalised _) ∧
      T.rMatrix = Units.map (of _ _).toMonoidHom
        (FunAlg.unitTwo (FunAlg.braidThree (Units.mkOfMulEqOne (PowerSeries.exp ℚ)
          (PowerSeries.evalNegHom (PowerSeries.exp ℚ)) PowerSeries.exp_mul_exp_neg_eq_one))) :=
  exists_cocycleThree _ _

/-- Example. The functions on the group of order two with the associator of value `-1` at
`(-1, -1, -1)`, a quasi-Hopf algebra that is not a Hopf algebra: with a square root `i` of
`-1` in `k`, the element `R` with value `i` at `(-1, -1)` makes it quasitriangular. -/
theorem exists_sign {i : kˣ} (hi : i * i = -1) :
    ∃ T : QuasitriangularQuasiHopfAlgebra I (ℤˣ → k),
      T.toAdicQuasiBialgebra = AdicQuasiBialgebra.ofCocycle I (FunAlg.signCocycle k)
        FunAlg.signCocycle_cocycle FunAlg.signCocycle_normalised ∧
      T.rMatrix = Units.map (of I _).toMonoidHom (FunAlg.unitTwo (FunAlg.signBraid i)) :=
  exists_ofCocycle_of_hexagon I _ _ _ _ mul_comm (FunAlg.signBraid_hexagon_fst hi)
    (FunAlg.signBraid_hexagon_snd hi)

/-- Non-example. Over `ℚ`, which has no square root of `-1`, the same quasi-Hopf algebra of
functions on the group of order two carries no quasitriangular structure at all: the hexagon
identities force `R(-1, -1)² = -1`. -/
theorem not_exists_sign_rat :
    ¬ ∃ T : QuasitriangularQuasiHopfAlgebra (⊥ : Ideal ℚ) (ℤˣ → ℚ),
      T.toAdicQuasiBialgebra = AdicQuasiBialgebra.ofCocycle ⊥ (FunAlg.signCocycle ℚ)
        FunAlg.signCocycle_cocycle FunAlg.signCocycle_normalised := by
  rintro ⟨T, hT⟩
  obtain ⟨-, R, -, hR⟩ := exists_eq_ofQuasiBialgebra ⊥ T
  rw [FunAlg.eq_unitTwo R] at hR
  have h := ((exists_ofCocycle_iff ⊥ _ _ _ _).1 ⟨T, hT, hR⟩).2.1
  have e := congrArg Units.val (FunAlg.sq_eq_neg_one_of_hexagon_fst
    (r := fun a b => Units.map (FunAlg.evalTwo ℚ a b : (ℤˣ → ℚ) ⊗[ℚ] (ℤˣ → ℚ) →* ℚ) R) h)
  rw [Units.val_mul, Units.val_neg, Units.val_one] at e
  nlinarith [mul_self_nonneg ((Units.map (FunAlg.evalTwo ℚ (-1 : ℤˣ) (-1) :
    (ℤˣ → ℚ) ⊗[ℚ] (ℤˣ → ℚ) →* ℚ) R : ℚˣ) : ℚ)]

/-- Non-example. The functions on the symmetric group on three letters with their usual
comultiplication `(Δ f)(a, b) = f (a * b)` carry no quasitriangular quasi-Hopf algebra,
whatever the associator and `R`: the group is not commutative. -/
theorem not_exists_perm :
    ¬ ∃ T : QuasitriangularQuasiHopfAlgebra (⊥ : Ideal ℚ) (Equiv.Perm (Fin 3) → ℚ),
      T.comul = (of ⊥ _).comp (FunAlg.comul ℚ (· * ·)) := by
  rintro ⟨T, hT⟩
  have h := comm_of_comul_eq ⊥ (· * ·) T hT (Equiv.swap 0 1) (Equiv.swap 1 2)
  exact absurd (congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) h) (by decide)

/-- Non-example. The functions on the multiplicative monoid of the integers modulo two, a
commutative and cocommutative bialgebra, with associator `1`: it carries no quasitriangular
quasi-Hopf algebra, since it has no antipode. -/
theorem not_exists_ofMonoid_zmod_two :
    ¬ ∃ T : QuasitriangularQuasiHopfAlgebra (⊥ : Ideal ℚ) (ZMod 2 → ℚ),
      T.toAdicQuasiBialgebra = AdicQuasiBialgebra.ofCocycle ⊥ (fun _ _ _ => 1)
        (fun _ _ _ _ => (mul_one _).symm) fun _ _ => rfl := by
  rintro ⟨T, hT⟩
  exact QuasiBialgebra.not_isQuasiHopf_zmod_two (k := ℚ)
    (isQuasiHopf_of_eq_ofQuasiBialgebra ⊥ T (AdicQuasiBialgebra.baseOfCocycle (fun _ _ _ => 1)
      (fun _ _ _ _ => (mul_one _).symm) fun _ _ => rfl) hT)

end Examples

end QuasitriangularQuasiHopfAlgebra

end Hopf
