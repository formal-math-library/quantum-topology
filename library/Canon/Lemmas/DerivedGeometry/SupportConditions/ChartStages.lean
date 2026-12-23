import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartGeneration
import Canon.Lemmas.DerivedGeometry.SupportConditions.DiagonalStages

/-!
# Generation of the coherent modules on a chart by stages

On a Koszul chart with a flat groupoid whose diagonal has finite projective dimension, a class
closed under cofibres and retracts contains every coherent module with singular support in a
conic closed set as soon as, for each finitely generated graded module with resolved Koszul duals
supported there, it contains what resolves the Koszul duals of enough finitely generated stages
of the twist of the module along the arrows.

## Main results

* `DerivedGeometry.SupportConditions.prop_of_chart_stages`.
-/

universe u

open CategoryTheory TensorProduct DirectSum

namespace DerivedGeometry.SupportConditions

open DGModule (quasiIsomorphisms homClass homCycleOfHom homCycles homId)

variable {k : Type u} [CommRing k] {C : Type u} [CommRing C] [Algebra k C] {n : ℕ}
  {R : CommDGAlgCat.{u} k} {C₁ : Type u} [CommRing C₁] [Algebra C C₁]

/-- **Generation of a chart by stages.** -/
theorem prop_of_chart_stages [Fact (IsSemifree R)] [IsNoetherianRing C] [IsNoetherianRing C₁]
    [Module.Flat C C₁] (σ : C →+* C₁) (g : Fin n → Fin n → C₁) (ε : C₁ →+* C)
    (hε : ∀ c, ε (algebraMap C C₁ c) = c) (hσ : ∀ c, ε (σ c) = c)
    (hg : ∀ i j, ε (g i j) = if i = j then 1 else 0) (D : ℕ)
    (hC : letI := Module.compHom C ε
      HasProjectiveDimensionLT (ModuleCat.of C₁ C) (D + 1))
    (hR : ∀ e < 0, R.obj.deg e = ⊥) (hfin : ∀ l, (DGModule.self R.obj).HasFiniteHomology l)
    (ρ : R ⟶ exteriorDG k C (Fin n → C)) (e : CommDGAlgCat.zeroHomology R ≃ₐ[k] C)
    (hρ : ∀ a : CommDGAlgCat.zeroCycles R, ρ.hom.toAlgHom a.1 =
      algebraMap C (ExteriorAlgebra C (Fin n → C)) (e (CommDGAlgCat.toZeroHomology R a)))
    (ξ : Fin n → homCycles (DG.differentials R) (DGModule.self R.obj) (-1))
    (hξ : ∀ j a, ρ.hom.toAlgHom ((DG.derivationOfCycle (ξ j)).1 a) =
      (contractionDerivation k (LinearMap.proj j : (Fin n → C) →ₗ[C] C)).1 (ρ.hom.toAlgHom a))
    (hspan : Submodule.span R.zeroHomology (Set.range fun j => homClass (ξ j)) = ⊤)
    {S : Set (PrimeSpectrum (DG.SingularityRing R))} (hS : DG.IsConicClosed S)
    {Q : SemifreeModule R.obj → Prop} (hQ : SemifreeModule.IsCofibreClosed Q)
    (hret : ∀ {L L' : SemifreeModule R.obj} (a : L.toDGModule ⟶ L'.toDGModule)
      (b : L'.toDGModule ⟶ L.toDGModule),
      homClass (homCycleOfHom (a ≫ b)) = homId L.toDGModule → Q L' → Q L)
    (hstage : ∀ (Z : Set (MvPolynomial (Fin n) C)),
      (∀ X : SemifreeModule R.obj, IsKoszulResolved ρ.hom Z X → DG.mapSupport X ⊆ S) →
      (∀ P : Ideal (MvPolynomial (Fin n) C), P.IsPrime → Z ⊆ P →
        ∃ p ∈ S, p.asIdeal.comap (chartForm e ξ) = P) →
      ∀ (N : Type u) [AddCommGroup N] [Module C N] [Module (MvPolynomial (Fin n) C) N]
        [IsScalarTower C (MvPolynomial (Fin n) C) N] (G : PolyGrading C n N)
        [Module.Finite (MvPolynomial (Fin n) C) N], (∀ f ∈ Z, ∀ v : N, f • v = 0) →
      ∀ E : Finset (TwistedTensor σ g C₁ N),
        ∃ (T : Submodule (MvPolynomial (Fin n) C) (TwistedTensor σ g C₁ N))
          (hT : (TwistedTensor.grading σ g C₁ G).IsHomogeneous T),
          (E : Set (TwistedTensor σ g C₁ N)) ⊆ T ∧ T.FG ∧ ∀ (a : ℤ) (L : SemifreeModule R.obj)
            (π : L.toDGModule ⟶ ((hT.sub.shift a).koszulDual k).restrictScalars ρ.hom),
            quasiIsomorphisms R.obj π → Q L)
    (c : SemifreeModule R.obj) (hc : c.toDGModule.IsCoherent) (hcS : DG.mapSupport c ⊆ S) :
    Q c := by
  have : IsNoetherianRing (CommDGAlgCat.zeroHomology R) :=
    isNoetherianRing_of_ringEquiv C e.symm.toRingEquiv
  obtain ⟨Z, -, -, hZS, hZprime, hZ⟩ := exists_forms_generate hR ρ e hρ ξ hξ hspan hS c hc hcS
  refine hZ Q hQ hret fun X hX => ?_
  obtain ⟨N, _, _, _, _, G, q, hN, hkill, hq⟩ := hX
  refine prop_of_diagonal_stages ε hε hσ hg D hC ρ.hom (fun x => ?_) hR hfin hQ hret G
    (hstage Z hZS hZprime N G hkill) hq
  obtain ⟨a, ha⟩ := DG.toZeroHomology_surjective (R := R) (e.symm x)
  exact ⟨a.1, a.2.1, a.2.2, by rw [hρ, ha, AlgEquiv.apply_symm_apply]⟩

end DerivedGeometry.SupportConditions
