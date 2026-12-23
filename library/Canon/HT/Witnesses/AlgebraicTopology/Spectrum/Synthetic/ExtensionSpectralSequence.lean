import Canon.AlgebraicTopology.Spectrum.Synthetic.ExtensionSpectralSequence

universe w u

open CategoryTheory MonoidalCategory Limits Pretriangulated SSet

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Synthetic.ExtensionSpectralSequence

/-- In a pretriangulated category whose hom-sets are subsingletons, every triangle is
distinguished (it is isomorphic to the contractible triangle on its first object). -/
theorem mem_distTriang_of_subsingleton {C : Type*} [Category C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [∀ A B : C, Subsingleton (A ⟶ B)] (T : Triangle C) : T ∈ distTriang C := by
  have e : ∀ A B : C, A ≅ B := fun A B =>
    ⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  refine isomorphic_distinguished _ (contractible_distinguished T.obj₁) T ?_
  exact Triangle.isoMk _ _ (Iso.refl _) (e _ _) (e _ _) (Subsingleton.elim _ _)
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)

variable {Sp : SSet.{u}} [Preadditive (hoFunctor.obj Sp)] [HasZeroObject (hoFunctor.obj Sp)]
  [HasShift (hoFunctor.obj Sp) ℤ] [∀ n : ℤ, (shiftFunctor (hoFunctor.obj Sp) n).Additive]
  [Pretriangulated (hoFunctor.obj Sp)] [MonoidalCategory (hoFunctor.obj Sp)]
  [SymmetricCategory (hoFunctor.obj Sp)] [MonoidalPreadditive (hoFunctor.obj Sp)]
  [(curriedTensor (hoFunctor.obj Sp)).CommShift₂Int]
  [NatTrans.CommShift (leftUnitorNatIso (hoFunctor.obj Sp)).hom ℤ]
  {H : hoFunctor.obj Sp}

/-- Over a synthetic category `S` whose `hSyn_H` has subsingleton hom-sets (e.g. the zero
quasi-category `Δ⁰`), `H` has no Adams resolution: the binders `RX`, `RY` of `FErPageData`
need a nonzero `Syn_H`. -/
theorem isEmpty_adamsResolution_of_carrier_subsingleton
    (S : SSet.SyntheticSpectra.{w} Sp H) [∀ A B : hoFunctor.obj S.carrier, Subsingleton (A ⟶ B)]
    {p : ℕ} [Fact p.Prime] (X : hoFunctor.obj Sp) : IsEmpty (AdamsResolution p H X) := by
  refine ⟨fun R => R.unitH_ne_zero ?_⟩
  have hT := S.trivialOnHomology_of_distinguished _
    (contractible_distinguished₂ ((𝟙_ (hoFunctor.obj Sp))⟦(-1 : ℤ)⟧))
    ⟨0, mem_distTriang_of_subsingleton _⟩
  let e : ((H ⊗ ((𝟙_ (hoFunctor.obj Sp))⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧)⟦(0 : ℤ)⟧) ≅ H :=
    (shiftFunctorZero _ ℤ).app _ ≪≫
      whiskerLeftIso H ((shiftFunctorCompIsoId _ (-1 : ℤ) 1 (by norm_num)).app _) ≪≫ ρ_ H
  have h0 := hT 0 (R.unitH ≫ e.inv)
  have h1 : R.unitH ≫ e.inv = 0 := by
    refine Eq.trans ?_ h0
    erw [MonoidalCategory.whiskerLeft_id, CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  simpa using congrArg (· ≫ e.hom) h1

end HT.Witnesses.AlgebraicTopology.Spectrum.Synthetic.ExtensionSpectralSequence
