/-
Khovanov, Lee and Bar-Natan complexes as specialisations of the universal complex: proof.
-/
import Canon.Khovanov.RankTwoBaseChange.Statements
import Canon.Lemmas.Frobenius.QuadraticBaseChange
import Canon.Lemmas.Khovanov.RankTwoComplexBaseChange
import Canon.Lemmas.Khovanov.RankTwoHomology
import Canon.Lemmas.Khovanov.RankTwoKhovanov

/-!
# Proof of the specialisations of the universal complex

Extension of scalars of a complex of free modules applies the homomorphism to the matrices of the
differentials, and the matrix of the cube commutes with homomorphisms; at `(0, 0)` and `(0, 1)` it
is the matrix of Khovanov and of Lee.
-/

open CategoryTheory DirectSum Coalgebra
open scoped TensorProduct ChangeOfRings

namespace KhovanovB

/-- The base change of `F₅` along `φ` is the system of the images of `h` and `t`, with `1 ⊗ X`
going to `X`. -/
theorem exists_baseChange_universalRankTwo_iso {S : Type} [CommRing S]
    (φ : MvPolynomial (Fin 2) ℤ →+* S) :
    letI := φ.toAlgebra
    ∃ e : universalRankTwo.toSystem.baseChange φ ≅
        rankTwoFrobenius (φ (MvPolynomial.X 0)) (φ (MvPolynomial.X 1)),
      e.hom ((1 : S) ⊗ₜ[MvPolynomial (Fin 2) ℤ]
        (QuadraticAlgebra.omega : QuadraticAlgebra (MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1)
          (MvPolynomial.X 0))) =
        (QuadraticAlgebra.omega :
          QuadraticAlgebra S (φ (MvPolynomial.X 1)) (φ (MvPolynomial.X 0))) := by
  let := φ.toAlgebra
  obtain ⟨b, hb, him⟩ := RankTwoFrobenius.exists_baseChangeEquiv (R := S)
    (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 0)
  let e : (universalRankTwo.toSystem.baseChange φ).carrier ≃ₐ[S]
      (rankTwoFrobenius (φ (MvPolynomial.X 0)) (φ (MvPolynomial.X 1))).carrier := b
  have h : ∀ a, (counit (e a) : S) = counit a := by
    intro (a : S ⊗[MvPolynomial (Fin 2) ℤ]
      QuadraticAlgebra (MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1) (MvPolynomial.X 0))
    show (b a).im = _
    rw [him]
    induction a using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact (map_zero _).symm
    | tmul s z =>
      show (QuadraticAlgebra.imₗ _ _ z : MvPolynomial (Fin 2) ℤ) • s = _
      rfl
    | add x z hx hz => rw [map_add, map_add, hx, hz]; exact (map_add _ x z).symm
  obtain ⟨f, hf⟩ := FrobeniusAlgebra.exists_bialgHom_of_algEquiv e h
  obtain ⟨g, hgf, hfg⟩ := FrobeniusAlgebra.exists_bialgHom_inverse f
  refine ⟨{ hom := f, inv := g, hom_inv_id := hgf, inv_hom_id := hfg }, ?_⟩
  refine (hf _).trans ((hb _ _).trans ?_)
  ext <;> simp

/-- The sign of the edge of the cube that leaves a state `s` and changes the crossing `c` is `-1` to
the number of earlier crossings with the 1-smoothing. -/
theorem sign_ofTail_eq_edgeSign (D : Diagram.PD) :
    (fun (s : Fin D.numCrossings → Bool) (c : Fin D.numCrossings) =>
      ((Khovanov.CubeEdge.ofTail s c).sign : ℤ)) = edgeSign (D := D) := by
  funext s c
  have h : ∀ k, k < (Khovanov.CubeEdge.ofTail s c).star ∧
      (Khovanov.CubeEdge.ofTail s c).label k = some true ↔ k < c ∧ s k = true := fun k =>
    and_congr_right fun hk => by
      simp [Khovanov.CubeEdge.ofTail, Function.update_of_ne (ne_of_lt hk : k ≠ c)]
  simp [Khovanov.CubeEdge.sign, edgeSign, h]

/-- **Khovanov, Lee and Bar-Natan complexes as specialisations of the universal complex.**

Route: the source gives the specialisations as substitutions in the cube.  Extension of scalars
applies `φ` to the matrix of the cube (`KhovanovB.RankTwo.exists_extendScalarsIso`); the matrices
at `(0, 0)` and `(0, 1)` are compared entry by entry
(`KhovanovB.RankTwo.rankTwoIncidence_zero_zero`, `KhovanovB.RankTwo.rankTwoIncidence_zero_one`),
and the homologies by cutting the free module on all enhanced states into heights, and for
Khovanov into quantum degrees (`KhovanovB.RankTwo.nonempty_khovanovHomologyEquiv`,
`KhovanovB.RankTwo.nonempty_leeHomologyEquiv`).  The base change of the Frobenius system is an
isomorphism of algebras that keeps the counit, hence one of Frobenius algebras
(`KhovanovB.exists_baseChange_universalRankTwo_iso`). -/
theorem nonempty_extendScalars_rankTwoComplex_iso_proved (D : Diagram.PD) (o : D.Orientation) :
    ∃ hσ : IsSignAssignment D fun (s : Fin D.numCrossings → Bool) (c : Fin D.numCrossings) =>
        ((Khovanov.CubeEdge.ofTail s c).sign : ℤ),
      let σ : (Fin D.numCrossings → Bool) → Fin D.numCrossings → ℤ :=
        fun s c => ((Khovanov.CubeEdge.ofTail s c).sign : ℤ)
      let C := rankTwoComplex (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1) D o σ
        hσ
      (∀ (S : Type) [CommRing S] (φ : MvPolynomial (Fin 2) ℤ →+* S),
        (letI := φ.toAlgebra
         ∃ e : universalRankTwo.toSystem.baseChange φ ≅
            rankTwoFrobenius (φ (MvPolynomial.X 0)) (φ (MvPolynomial.X 1)),
          e.hom ((1 : S) ⊗ₜ[MvPolynomial (Fin 2) ℤ]
            (QuadraticAlgebra.omega : QuadraticAlgebra (MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1)
              (MvPolynomial.X 0))) =
            (QuadraticAlgebra.omega :
              QuadraticAlgebra S (φ (MvPolynomial.X 1)) (φ (MvPolynomial.X 0)))) ∧
        ∀ (σ' : (Fin D.numCrossings → Bool) → Fin D.numCrossings → ℤ)
            (hσ' : IsSignAssignment D σ'),
          ∃ e : ((ModuleCat.extendScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
              (rankTwoComplex (MvPolynomial.X 0) (MvPolynomial.X 1) D o σ' hσ') ≅
              rankTwoComplex (φ (MvPolynomial.X 0)) (φ (MvPolynomial.X 1)) D o σ' hσ',
            ∀ (i : ℤ) (x : {x : EnhancedState D //
                (Khovanov.cubeHeight (X := Fin D.numCrossings) x.state : ℤ) = i +
                  (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card}),
              (e.hom.f i).hom ((1 : S) ⊗ₜ[MvPolynomial (Fin 2) ℤ, φ]
                (fun v => if v = x then 1 else 0 : {x : EnhancedState D //
                  (Khovanov.cubeHeight (X := Fin D.numCrossings) x.state : ℤ) = i +
                    (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card} →
                      MvPolynomial (Fin 2) ℤ)) =
                fun v => if v = x then 1 else 0) ∧
      ((∀ x y, rankTwoIncidence (0 : ℤ) 0 D σ hσ x y = differential ℤ D (Pi.single x 1) y) ∧
        ∀ φ : MvPolynomial (Fin 2) ℤ →+* ℤ, φ (MvPolynomial.X 0) = 0 →
          φ (MvPolynomial.X 1) = 0 → ∀ i,
            Nonempty ((((ModuleCat.extendScalars φ).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj C).homology i ≃ₗ[ℤ] ⨁ j : ℤ, homology ℤ D o i j)) ∧
      ((∀ x y, ((rankTwoIncidence (0 : ℤ) 1 D σ hσ x y : ℤ) : ℚ) =
            leeDifferential D (Pi.single x 1) y ∧
          rankTwoIncidence (0 : ℚ) 1 D σ hσ x y = leeDifferential D (Pi.single x 1) y) ∧
        ∀ φ : MvPolynomial (Fin 2) ℤ →+* ℚ, φ (MvPolynomial.X 0) = 0 →
          φ (MvPolynomial.X 1) = 1 → ∀ i,
            Nonempty ((((ModuleCat.extendScalars φ).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj C).homology i ≃ₗ[ℚ] leeHomologyDegree D o i)) ∧
      ∀ φ : MvPolynomial (Fin 2) ℤ →+* Polynomial ℤ, φ (MvPolynomial.X 0) = Polynomial.X →
        φ (MvPolynomial.X 1) = 0 →
          Nonempty (((ModuleCat.extendScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj C ≅
            rankTwoComplex Polynomial.X 0 D o σ hσ) ∧
          Nonempty (((ModuleCat.extendScalars
            (Polynomial.evalRingHom (1 : ℤ))).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj (rankTwoComplex Polynomial.X 0 D o σ hσ) ≅
              rankTwoComplex (1 : ℤ) 0 D o σ hσ) ∧
          Nonempty (((ModuleCat.extendScalars
            (Polynomial.eval₂RingHom (Int.castRingHom (ZMod 2)) 1)).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj (rankTwoComplex Polynomial.X 0 D o σ hσ) ≅
                rankTwoComplex (1 : ZMod 2) 0 D o σ hσ) := by
  rw [sign_ofTail_eq_edgeSign]
  have hσ : IsSignAssignment D edgeSign :=
    ⟨fun _ _ => neg_one_pow_eq_or ℤ _, fun s _ _ hne hc hc' =>
      CubeCommutes.edgeSign_antisymm s hne hc hc'⟩
  refine ⟨hσ, fun S _ φ => ⟨exists_baseChange_universalRankTwo_iso φ, fun σ' hσ' => ?_⟩,
    ⟨fun x y => ?_, fun φ h0 h1 i => ?_⟩, ⟨fun x y => ⟨?_, ?_⟩, fun φ h0 h1 i => ?_⟩,
    fun φ h0 h1 => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨e, he⟩ := RankTwo.exists_extendScalarsIso φ (MvPolynomial.X 0) (MvPolynomial.X 1) D o σ'
      hσ'
    refine ⟨e, fun i x => ?_⟩
    rw [he i]
    funext (v : {x : EnhancedState D //
      (Khovanov.cubeHeight (X := Fin D.numCrossings) x.state : ℤ) = i +
        (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card})
    let := φ.toAlgebra
    show (if v = x then (1 : MvPolynomial (Fin 2) ℤ) else 0) • (1 : S) = _
    split_ifs <;> simp
  · refine (RankTwo.rankTwoIncidence_zero_zero hσ x y).trans ?_
    unfold differential
    rw [Matrix.vecMulLinear_apply, Matrix.single_one_vecMul]
    rfl
  · obtain ⟨e⟩ := RankTwo.nonempty_extendScalarsIso φ (MvPolynomial.X 0) (MvPolynomial.X 1) D o _ hσ
    obtain ⟨g⟩ := RankTwo.nonempty_khovanovHomologyEquiv (R := ℤ) o hσ i
    simp only [h0, h1] at e
    exact ⟨(CategoryTheory.Iso.toLinearEquiv (HomologicalComplex.homologyMapIso e i)).trans g⟩
  · refine (congrArg (Int.cast : ℤ → ℚ) (RankTwo.rankTwoIncidence_zero_one hσ x y)).trans ?_
    unfold leeDifferential
    rw [Matrix.vecMulLinear_apply, Matrix.single_one_vecMul]
    rfl
  · refine (RankTwo.rankTwoIncidence_zero_one hσ x y).trans ?_
    unfold leeDifferential
    rw [Matrix.vecMulLinear_apply, Matrix.single_one_vecMul]
    rfl
  · obtain ⟨e⟩ := RankTwo.nonempty_extendScalarsIso φ (MvPolynomial.X 0) (MvPolynomial.X 1) D o _ hσ
    obtain ⟨g⟩ := RankTwo.nonempty_leeHomologyEquiv o hσ i
    simp only [h0, h1] at e
    exact ⟨(CategoryTheory.Iso.toLinearEquiv (HomologicalComplex.homologyMapIso e i)).trans g⟩
  · have e := RankTwo.nonempty_extendScalarsIso φ (MvPolynomial.X 0) (MvPolynomial.X 1) D o _ hσ
    simp only [h0, h1] at e
    exact e
  · have e := RankTwo.nonempty_extendScalarsIso (Polynomial.evalRingHom (1 : ℤ)) Polynomial.X 0 D o
      _ hσ
    simp only [map_zero, Polynomial.coe_evalRingHom, Polynomial.eval_X] at e
    exact e
  · have e := RankTwo.nonempty_extendScalarsIso
      (Polynomial.eval₂RingHom (Int.castRingHom (ZMod 2)) 1) Polynomial.X 0 D o _ hσ
    simp only [map_zero, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at e
    exact e

end KhovanovB
