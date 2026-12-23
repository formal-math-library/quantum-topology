/-
Maps that split over two factors, compared after maps of the factors.
-/
import Canon.Lemmas.ConformalNet.Dual.UnitFusion
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalMaps
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalDefects

/-!
# Maps split over tensor factors

A map `k ∘ ψ` into a tensor product that is the tensor product of two maps, followed by maps
acting on the factors, is again one; so two such composites agree, and they commute with moving
brackets, exchanging the factors and removing a scalar one. The tensor product of two defects and
the constraints are also read from equal nets on the white side.

## Main results

* `FieldTheoryResults.ConformalNets.split_natural`, `FieldTheoryResults.ConformalNets.split_reassociation`,
  `FieldTheoryResults.ConformalNets.split_exchange`, `FieldTheoryResults.ConformalNets.split_removal`.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

section Factors

variable {M M' M'' N N' N'' U U' R R' R'' P P' T T' T'' Q Q' G G' H H' : VonNeumannAlgCat.{0}}
  {e : NormalStarAlgHom R.alg (spatialTensor M.alg M'.alg)}
  {f : NormalStarAlgHom T.alg (spatialTensor N.alg N'.alg)}
  {ψ : NormalStarAlgHom R.alg G.alg} {k : NormalStarAlgHom G.alg T.alg}
  {a : NormalStarAlgHom M.alg N.alg} {a' : NormalStarAlgHom M'.alg N'.alg}

/-- A tensor product of maps only depends on the maps. -/
theorem IsTensorMap.congr {b : NormalStarAlgHom M.alg N.alg} {b' : NormalStarAlgHom M'.alg N'.alg}
    {Φ : NormalStarAlgHom R.alg T.alg} (h : IsTensorMap e f a a' Φ) (hb : ∀ x, a x = b x)
    (hb' : ∀ x, a' x = b' x) : IsTensorMap e f b b' Φ :=
  ⟨fun z x hz => (h.1 z x hz).trans (congrArg (leftFactor _) (hb x)),
    fun z x hz => (h.2 z x hz).trans (congrArg (rightFactor _) (hb' x)), h.source, h.target⟩

/-- **Split maps are natural.** -/
theorem split_natural {e₂ : NormalStarAlgHom R'.alg (spatialTensor P.alg P'.alg)}
    {f₂ : NormalStarAlgHom T'.alg (spatialTensor Q.alg Q'.alg)}
    {ψ₂ : NormalStarAlgHom R'.alg G'.alg} {k₂ : NormalStarAlgHom G'.alg T'.alg}
    {b : NormalStarAlgHom P.alg Q.alg} {b' : NormalStarAlgHom P'.alg Q'.alg}
    {κ : NormalStarAlgHom N.alg Q.alg} {κ' : NormalStarAlgHom N'.alg Q'.alg}
    {δ : NormalStarAlgHom M.alg P.alg} {δ' : NormalStarAlgHom M'.alg P'.alg}
    {t : NormalStarAlgHom T.alg T'.alg} {τ : NormalStarAlgHom R.alg R'.alg}
    {m : NormalStarAlgHom G.alg G'.alg} (he : Function.Bijective e.toStarAlgHom)
    (hf₂ : Function.Bijective f₂.toStarAlgHom) (h : IsTensorMap e f a a' (k.comp ψ))
    (h₂ : IsTensorMap e₂ f₂ b b' (k₂.comp ψ₂)) (ht : IsTensorMap f f₂ κ κ' t)
    (hτ : IsTensorMap e e₂ δ δ' τ) (hκ : ∀ x, κ (a x) = b (δ x))
    (hκ' : ∀ x, κ' (a' x) = b' (δ' x)) (hm : ∀ x, m (ψ x) = ψ₂ (τ x)) (x : R.Elements) :
    t (k (ψ x)) = k₂ (m (ψ x)) :=
  (congrArg (fun Φ : NormalStarAlgHom R.alg T'.alg => Φ x)
    (IsTensorMap.hom_eq he hf₂ ((h.comp ht).congr (b := b.comp δ) (b' := b'.comp δ') hκ hκ')
      (hτ.comp h₂))).trans (congrArg k₂ (hm x).symm)

/-- **Split maps commute with exchanging the factors.** -/
theorem split_exchange {e₂ : NormalStarAlgHom R'.alg (spatialTensor M'.alg M.alg)}
    {f₂ : NormalStarAlgHom T'.alg (spatialTensor N'.alg N.alg)}
    {ψ₂ : NormalStarAlgHom R'.alg G'.alg} {k₂ : NormalStarAlgHom G'.alg T'.alg}
    {χ : NormalStarAlgHom R.alg R'.alg} {χ₂ : NormalStarAlgHom T.alg T'.alg}
    {m : NormalStarAlgHom G.alg G'.alg} (he : Function.Bijective e.toStarAlgHom)
    (hf₂ : Function.Bijective f₂.toStarAlgHom) (h : IsTensorMap e f a a' (k.comp ψ))
    (h₂ : IsTensorMap e₂ f₂ a' a (k₂.comp ψ₂)) (hχ : IsExchangeMap e e₂ χ)
    (hχ₂ : IsExchangeMap f f₂ χ₂) (hm : ∀ x, m (ψ x) = ψ₂ (χ x)) (x : R.Elements) :
    χ₂ (k (ψ x)) = k₂ (m (ψ x)) :=
  (IsExchangeMap.natural he hf₂ (IsOrientedHom.of_hom (M := R) (N := T) (k.comp ψ))
    (IsOrientedHom.of_hom (M := R') (N := T') (k₂.comp ψ₂)) h.on_factors h₂.on_factors hχ₂ hχ x).trans
    (congrArg k₂ (hm x).symm)

/-- **Split maps commute with removing a scalar factor.** -/
theorem split_removal {t : NormalStarAlgHom T.alg T'.alg}
    {f₂ : NormalStarAlgHom T'.alg (spatialTensor N.alg N''.alg)}
    {c : NormalStarAlgHom N'.alg N''.alg} {ρ : NormalStarAlgHom R.alg M.alg}
    {ρ₂ : NormalStarAlgHom T'.alg N.alg} {m : NormalStarAlgHom G.alg N.alg}
    (h : IsTensorMap e f a a' (k.comp ψ))
    (ht : IsTensorMap f f₂ (NormalStarAlgHom.id N.alg) c t) (hρ : IsRightUnitMap e ρ)
    (hρ₂ : IsRightUnitMap f₂ ρ₂) (hm : ∀ x, m (ψ x) = a (ρ x)) (x : R.Elements) :
    ρ₂ (t (k (ψ x))) = m (ψ x) :=
  (IsRightUnitMap.natural (ι₁ := e) (ι := f₂) (μ := fun y => a y)
    (m := fun y => t (k (ψ y))) (fun z y hz => ht.1 _ _ (h.1 z y hz)) hρ₂ hρ x).trans
    (hm x).symm

/-- **Split maps commute with moving brackets.** -/
theorem split_reassociation {ι : NormalStarAlgHom R.alg (spatialTensor M.alg M'.alg)}
    {ι₂ : NormalStarAlgHom R'.alg (spatialTensor M'.alg M''.alg)}
    {π : NormalStarAlgHom P.alg (spatialTensor R.alg M''.alg)}
    {π' : NormalStarAlgHom P'.alg (spatialTensor M.alg R'.alg)}
    {j : NormalStarAlgHom T.alg (spatialTensor N.alg N'.alg)}
    {j₂ : NormalStarAlgHom T'.alg (spatialTensor N'.alg N''.alg)}
    {σ : NormalStarAlgHom Q.alg (spatialTensor T.alg N''.alg)}
    {σ' : NormalStarAlgHom Q'.alg (spatialTensor N.alg T'.alg)}
    {σ₀ : NormalStarAlgHom U.alg (spatialTensor G.alg N''.alg)}
    {σ₀' : NormalStarAlgHom U'.alg (spatialTensor N.alg G'.alg)}
    {ψ₂ : NormalStarAlgHom R'.alg G'.alg} {k₂ : NormalStarAlgHom G'.alg T'.alg}
    {a'' : NormalStarAlgHom M''.alg N''.alg} {ω : NormalStarAlgHom P.alg H.alg}
    {q : NormalStarAlgHom H.alg U.alg} {t : NormalStarAlgHom U.alg Q.alg}
    {ω' : NormalStarAlgHom P'.alg H'.alg} {q' : NormalStarAlgHom H'.alg U'.alg}
    {t' : NormalStarAlgHom U'.alg Q'.alg} {χ : NormalStarAlgHom P.alg P'.alg}
    {χ₂ : NormalStarAlgHom Q.alg Q'.alg} {m : NormalStarAlgHom H.alg H'.alg}
    (hι : Function.Bijective ι.toStarAlgHom) (hπ : Function.Bijective π.toStarAlgHom)
    (hι₂ : Function.Bijective ι₂.toStarAlgHom) (hσ' : Function.Bijective σ'.toStarAlgHom)
    (h : IsTensorMap ι j a a' (k.comp ψ)) (h₂ : IsTensorMap ι₂ j₂ a' a'' (k₂.comp ψ₂))
    (hq : IsTensorMap π σ₀ ψ a'' (q.comp ω)) (hq' : IsTensorMap π' σ₀' a ψ₂ (q'.comp ω'))
    (ht : IsTensorMap σ₀ σ k (NormalStarAlgHom.id N''.alg) t)
    (ht' : IsTensorMap σ₀' σ' (NormalStarAlgHom.id N.alg) k₂ t')
    (hχ : IsReassociationMap ι π ι₂ π' χ) (hχ₂ : IsReassociationMap j σ j₂ σ' χ₂)
    (hm : ∀ x, m (ω x) = ω' (χ x)) (x : P.Elements) :
    χ₂ (t (q (ω x))) = t' (q' (m (ω x))) :=
  (IsReassociationMap.natural (ι := j) (π := σ) (κ := j₂) (π' := σ') (ι₁ := ι) (π₁ := π)
    (κ₁ := ι₂) (π₁' := π') hι hπ hι₂ hσ' (μ := fun y => a y) (ν := fun y => a' y)
    (ω := fun y => a'' y) (l := fun y => k (ψ y)) (n := fun y => k₂ (ψ₂ y))
    (IsOrientedHom.of_hom (M := P) (N := Q) (t.comp (q.comp ω)))
    (IsOrientedHom.of_hom (M := P') (N := Q') (t'.comp (q'.comp ω'))) h.on_factors h₂.on_factors
    ⟨fun z y hz => ht.1 _ _ (hq.1 z y hz), fun z y hz => ht.2 _ _ (hq.2 z y hz)⟩
    ⟨fun z y hz => ht'.1 _ _ (hq'.1 z y hz), fun z y hz => ht'.2 _ _ (hq'.2 z y hz)⟩
    hχ₂ hχ x).trans (congrArg (fun z => t' (q' z)) (hm x).symm)

end Factors

open DefectObj (tensor tensorProduct tensorMap reassociation exchange removal unit)

variable {X Y Y' Y'' Y₂ Y₂' : DefectObj} {P P' P'' P₂ P₂' : FiniteNet}

/-- The tensor product of two defects seen from equal nets on the white side. -/
def castTensorProduct (e : P = Y.src) (e' : P' = Y'.src) :
    BicolouredNet.TensorProduct (P.tensorProduct P') (Y.tgt.tensorProduct Y'.tgt)
      (castSrc e).net
      (castSrc e').net
      (castSrc (Y := tensor Y Y')
        (congrArg₂ FiniteNet.tensor e e' : P.tensor P' = (tensor Y Y').src)).net := by
  subst e e'
  exact tensorProduct Y Y'

/-- A product of isomorphisms seen from equal nets still acts on each factor. -/
theorem isTensorMap_castSrcIso (e : P = Y.src) (e' : P' = Y'.src) (e₂ : P₂ = Y₂.src)
    (e₂' : P₂' = Y₂'.src) (φ : P ⟶ P₂) (φ' : P' ⟶ P₂') (χ : P.tensor P' ⟶ P₂.tensor P₂')
    (g : Y ⟶ Y₂) (g' : Y' ⟶ Y₂') (w : φ ≫ eqToHom e₂ = eqToHom e ≫ g.src)
    (w' : φ' ≫ eqToHom e₂' = eqToHom e' ≫ g'.src)
    (w'' : χ ≫ eqToHom (congrArg₂ FiniteNet.tensor e₂ e₂' :
        P₂.tensor P₂' = (tensor Y₂ Y₂').src) =
      eqToHom (congrArg₂ FiniteNet.tensor e e' : P.tensor P' = (tensor Y Y').src) ≫
        (tensorMap g g').src) (I : BiInterval) :
    IsTensorMap ((castTensorProduct e e').iso I) ((castTensorProduct e₂ e₂').iso I)
      ((castSrcIso e e₂ φ g w).hom I) ((castSrcIso e' e₂' φ' g' w').hom I)
      ((castSrcIso _ _ χ (tensorMap g g') w'').hom I) := by
  subst e e' e₂ e₂'
  exact DefectObj.isTensorMap_tensorMap g g' I

/-- The exchange seen from equal nets still exchanges the factors. -/
theorem isExchangeMap_castSrcIso (e : P = Y.src) (e' : P' = Y'.src)
    (χ : P.tensor P' ⟶ P'.tensor P)
    (w : χ ≫ eqToHom (congrArg₂ FiniteNet.tensor e' e : P'.tensor P = (tensor Y' Y).src) =
      eqToHom (congrArg₂ FiniteNet.tensor e e' : P.tensor P' = (tensor Y Y').src) ≫
        (exchange Y Y').src) (I : BiInterval) :
    IsExchangeMap ((castTensorProduct e e').iso I) ((castTensorProduct e' e).iso I)
      ((castSrcIso _ _ χ (exchange Y Y') w).hom I) := by
  subst e e'
  exact DefectObj.isExchangeMap_exchange Y Y' I

/-- Removing the unit seen from equal nets still forgets the scalars. -/
theorem isRightUnitMap_castSrcIso (e : P = Y.src)
    (χ : P.tensor FiniteNet.trivial ⟶ P)
    (w : χ ≫ eqToHom e = eqToHom (congrArg₂ FiniteNet.tensor e rfl :
        P.tensor FiniteNet.trivial = (tensor Y unit).src) ≫ (removal Y).src) (I : BiInterval) :
    IsRightUnitMap ((castTensorProduct (Y' := unit) e rfl).iso I)
      ((castSrcIso _ e χ (removal Y) w).hom I) := by
  subst e
  exact DefectObj.isRightUnitMap_removal Y I

/-- Moving brackets seen from equal nets still keeps the three factors. -/
theorem isReassociationMap_castSrcIso (e : P = Y.src) (e' : P' = Y'.src) (e'' : P'' = Y''.src)
    (χ : (P.tensor P').tensor P'' ⟶ P.tensor (P'.tensor P''))
    (w : χ ≫ eqToHom (congrArg₂ FiniteNet.tensor e (congrArg₂ FiniteNet.tensor e' e'') :
        P.tensor (P'.tensor P'') = (tensor Y (tensor Y' Y'')).src) =
      eqToHom (congrArg₂ FiniteNet.tensor (congrArg₂ FiniteNet.tensor e e') e'' :
        (P.tensor P').tensor P'' = (tensor (tensor Y Y') Y'').src) ≫
        (reassociation Y Y' Y'').src) (I : BiInterval) :
    IsReassociationMap ((castTensorProduct e e').iso I)
      ((castTensorProduct (Y := tensor Y Y') (congrArg₂ FiniteNet.tensor e e') e'').iso I)
      ((castTensorProduct e' e'').iso I)
      ((castTensorProduct (Y' := tensor Y' Y'') e (congrArg₂ FiniteNet.tensor e' e'')).iso I)
      ((castSrcIso _ _ χ (reassociation Y Y' Y'') w).hom I) := by
  subst e e' e''
  exact DefectObj.isReassociationMap_reassociation Y Y' Y'' I

/-- The composite of the unit with itself is isomorphic to the unit over identities of nets. -/
theorem Operations.exists_compUnit (op : Operations) :
    ∃ ν : op.compObj unit unit rfl ⟶ unit, ν.src = NetIso.id _ ∧ ν.tgt = NetIso.id _ := by
  obtain ⟨κ, -, -⟩ := (op.compFusion unit unit rfl).exists_iso Net.isConformal_trivial
    (BicolouredNet.leftUnitFusion Net.isConformal_trivial
      (Defect.identity FiniteNet.trivial).isDefect
      ⟨(op.vacuum (Defect.identity FiniteNet.trivial)).sector,
        op.standard (Defect.identity FiniteNet.trivial), op.vacuumIso _,
        (op.isBimoduleUnitary_vacuumIso _).1, (op.isBimoduleUnitary_vacuumIso _).2⟩)
  exact ⟨⟨NetIso.id _, NetIso.id _,
    ⟨κ.hom, κ.bijective, κ.natural, κ.natural_white, κ.natural_black⟩⟩, rfl, rfl⟩

end FieldTheoryResults.ConformalNets
