import Canon.AlgebraicGeometry.Group.Reductive.Kottwitz

/-!
# Kottwitz's homomorphism on cocharacters defined over the base
-/

open CategoryTheory TensorProduct

noncomputable section

namespace ComplementaryLemmas.Kottwitz

/-- The map `a ↦ 1 ⊗ a` from `𝔾_m` to `R_{E/L} 𝔾_m`. -/
def diagonal (L E : Type) [Field L] [Field E] [Algebra L E] (R : Type) [CommRing R] [Algebra L R]
    [Algebra E R] [IsScalarTower L E R] : Rˣ →* (E ⊗[L] R)ˣ :=
  Units.map ((Algebra.TensorProduct.includeRight : R →ₐ[L] E ⊗[L] R) : R →* E ⊗[L] R)

/-- For `E = L` it is the universal cocharacter. -/
theorem isUniversalCocharacter_diagonal (L : Type) [Field L] :
    AlgebraicTorus.IsUniversalCocharacter (diagonal L L) := by
  intro R _ _ _ _ a
  refine ⟨?_, fun σ hσ => (hσ (AlgEquiv.ext fun x => σ.commutes x)).elim⟩
  simp [diagonal]

variable {F : Type} [Field F] {G : CommAlgCat.{0} F ⥤ GrpCat.{0}} {Ω : Type} [Field Ω] [Algebra F Ω]
  {ι X Y : Type} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] {D : GeometricSplitting G Ω ι X Y} {L : Type} [Field L] [Algebra F L]
  [Algebra L Ω] [IsScalarTower F L Ω] {A : Type} [CommRing A] [IsDomain A]
  [IsDiscreteValuationRing A] [Algebra A L] [IsFractionRing A L]
  {κ : G.obj (.of F L) → D.FundamentalCoinvariants}

/-- Kottwitz's homomorphism on a cocharacter `c : 𝔾_m → G` defined over `L`. -/
theorem map_cocharacter (hκ : D.IsKottwitzHom A κ)
    (c : ∀ (R : Type) [CommRing R] [Algebra F R] [Algebra L R] [IsScalarTower F L R],
      Rˣ →* G.obj (.of F R))
    (hc : ∀ (R S : Type) [CommRing R] [Algebra F R] [Algebra L R] [IsScalarTower F L R]
      [CommRing S] [Algebra F S] [Algebra L S] [IsScalarTower F L S] (φ : R →ₐ[L] S) (x : Rˣ),
      (G.map (CommAlgCat.ofHom (φ.restrictScalars F))).hom (c R x) = c S (Units.map (φ : R →* S) x))
    {y : Y} (hy : D.IsConjCocharacter (c Ω) y) {x : Lˣ} {ϖ : A} {n : ℤ} {u : Aˣ}
    (hϖ : Irreducible ϖ) (hx : (x : L) = u • algebraMap A L ϖ ^ n) :
    κ (c L x) = n • D.split.rootDatum.cocharacterImage D.cocharacterGaloisRep y := by
  let f : InducedTorusHom G L L :=
    { app R _ _ _ _ := (c R).comp (Units.map (Algebra.TensorProduct.lid L R : L ⊗[L] R →* R))
      natural R S _ _ _ _ _ _ _ _ φ x := by
        refine (hc R S φ _).trans (congrArg (c S) (Units.ext ?_))
        have h (w : L ⊗[L] R) : φ (Algebra.TensorProduct.lid L R w) =
            Algebra.TensorProduct.lid L S (Algebra.TensorProduct.map (AlgHom.id L L) φ w) := by
          induction w using TensorProduct.induction_on with
          | zero => simp only [map_zero]
          | add x y hx hy => simp only [map_add, hx, hy]
          | tmul a r =>
            simp only [Algebra.TensorProduct.lid_tmul, Algebra.TensorProduct.map_tmul, map_smul]
            rfl
        exact h _ }
  have hN : Algebra.norm L (x : L) = u • algebraMap A L ϖ ^ n := by
    rw [Algebra.norm_self, MonoidHom.id_apply, hx]
  refine Eq.trans (congrArg κ (congrArg (c L) (Units.ext ?_)))
    (hκ.map_induced L f (diagonal L L) (isUniversalCocharacter_diagonal L) y ?_ x ϖ n u hϖ hN)
  · exact ((Algebra.TensorProduct.lid_tmul _ _).trans (mul_one _)).symm
  · obtain ⟨g, hg⟩ := hy
    refine ⟨g, fun z => (congrArg (c Ω) (Units.ext ?_)).trans (hg z)⟩
    exact (Algebra.TensorProduct.lid_tmul _ _).trans (one_smul _ _)

end ComplementaryLemmas.Kottwitz
