import Canon.AlgebraicTopology.Quasicategory.Operad.NonSymmetric.Category
import Canon.AlgebraicTopology.Quasicategory.Operad.OperadicColimit
import Canon.AlgebraicTopology.Quasicategory.Algebra.LeftModule.Free


universe w u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet

variable {M N O V : SSet.{u}}

abbrev trivialAlgebras (π : M ⟶ deltaOpNerve.{u}) (ρ : O ⟶ deltaOpNerve.{u}) :
    (relativeFunctorSpace (trivialGeneralizedOperadProj π) ρ).Subcomplex :=
  planarOperadAlgebras (trivialGeneralizedOperadProj π) ρ

def trivialAlgebraRestriction (π : M ⟶ deltaOpNerve.{u}) (ρ : O ⟶ deltaOpNerve.{u})
    (hτ : ∀ e, IsPlanarInertEdge (trivialGeneralizedOperadProj π) e →
      IsCocartesianEdge π ((trivialGeneralizedOperadι π).app _ e)) :
    (planarOperadAlgebras π ρ : SSet.{u}) ⟶
      (planarOperadAlgebras (trivialGeneralizedOperadProj π) ρ : SSet.{u}) :=
  Subcomplex.lift ((planarOperadAlgebras π ρ).ι ≫
    relativeFunctorSpace.precomp (trivialGeneralizedOperadι π) pullback.condition ρ) (by
    refine le_sSup ?_
    rintro _ ⟨v, rfl⟩ e he
    have hv := v.2
    simp only [planarOperadAlgebras, edgePreservingFunctors, Subcomplex.largestWith,
      Subfunctor.sSup_obj, Set.sSup_eq_sUnion, Set.mem_sUnion] at hv
    obtain ⟨_, ⟨B, hB, rfl⟩, hvB⟩ := hv
    have hy (w : ((ihom M).obj O) _⦋0⦌) : yonedaEquiv.symm
        (((pre (trivialGeneralizedOperadι π)).app O).app _ w) =
          yonedaEquiv.symm w ≫ (pre (trivialGeneralizedOperadι π)).app O :=
      yonedaEquiv.injective (by rw [yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply])
    have h1 : (pullback.fst _ _ : relativeFunctorSpace (trivialGeneralizedOperadProj π) ρ ⟶
        (ihom _).obj O).app _ ((relativeFunctorSpace.precomp (trivialGeneralizedOperadι π)
          pullback.condition ρ).app _ v.1) = ((pre (trivialGeneralizedOperadι π)).app O).app _
            ((pullback.fst _ _ : relativeFunctorSpace π ρ ⟶ (ihom M).obj O).app _ v.1) := by
      change (relativeFunctorSpace.precomp _ _ ρ ≫ pullback.fst _ _).app _ v.1 = _
      simp only [relativeFunctorSpace.precomp, pullback.map, pullback.lift_fst]
      rfl
    have hhom : relativeFunctorSpace.toHom ((relativeFunctorSpace.precomp
        (trivialGeneralizedOperadι π) pullback.condition ρ).app _ v.1) =
          trivialGeneralizedOperadι π ≫ relativeFunctorSpace.toHom v.1 := by
      rw [relativeFunctorSpace.toHom, relativeFunctorSpace.toHom]
      erw [h1]
      rw [homOfVertex, homOfVertex,
        hy, uncurry_pre_app, ← Category.assoc, lift_whiskerRight, ← Category.assoc, comp_lift]
      congr 1
    have hb : π.app _ ((trivialGeneralizedOperadι π).app _ e) =
        (trivialGeneralizedOperadProj π).app _ e :=
      congrArg (fun φ => φ.app _ e) (pullback.condition (f := π) (g := inertDeltaOpInclusion))
    change IsPlanarInertEdge ρ ((relativeFunctorSpace.toHom ((relativeFunctorSpace.precomp
      (trivialGeneralizedOperadι π) pullback.condition ρ).app _ v.1)).app _ e)
    rw [hhom]
    exact hB _ hvB _ ⟨(congrArg IsInertDeltaOpEdge hb).mpr he.1, hτ e he⟩)

def planarActiveSubcategory (q : O ⟶ deltaOpNerve.{u}) : O.Subcomplex :=
  Subcomplex.largestWith O 1 (IsPlanarActiveEdge q)

def IsPlanarApproximation (π : M ⟶ deltaOpNerve.{u}) (q : O ⟶ deltaOpNerve.{u}) (f : M ⟶ O) :
    Prop :=
  ∃ (M' : SSet.{u}) (π' : M' ⟶ deltaOpNerve.{u}) (g : M ⟶ M') (f' : M' ⟶ O), g ≫ f' = f ∧
    IsGeneralizedOperadMap π π' g ∧ IsWeakCategoricalEquivalence g ∧
    IsGeneralizedOperadFibration π' q f' ∧ ∀ (c : M' _⦋0⦌) (a : O _⦋1⦌), O.δ 0 a = f'.app _ c →
      IsPlanarActiveEdge q a → ∃ e : M' _⦋1⦌, M'.δ 0 e = c ∧ f'.app _ e = a ∧ IsCartesianEdge f' e

def planarApproximationFactorizations (q : O ⟶ deltaOpNerve.{u}) (f : M ⟶ O) (c : M _⦋0⦌)
    (α : O _⦋1⦌) : SSet.{u} :=
  let t := pre (stdSimplex.δ (n := 1) 1) |>.app O
  let v := diagramVertex (yonedaEquiv.symm α)
  let g₁ := lift ((ihom Δ[1]).map f) (evalAt M (stdSimplex.obj₀Equiv.symm 1))
  let g₂ : fiber t v ⟶ _ := lift (pullback.fst t (const v) ≫ (pre (stdSimplex.δ 0)).app O) (const c)
  (Subcomplex.largestWith (pullback g₁ g₂) 0 fun z => IsPlanarInertEdge q (edgeOfArrowVertex
    (((pre (stdSimplex.δ (n := 1) 2)).app O).app _ ((pullback.fst t (const v)).app _
      ((pullback.snd g₁ g₂).app _ z)))) : SSet.{u})

def IsPlanarWeakApproximation (π : M ⟶ deltaOpNerve.{u}) (q : O ⟶ deltaOpNerve.{u})
    (f : M ⟶ O) : Prop :=
  ∃ (M' : SSet.{u}) (π' : M' ⟶ deltaOpNerve.{u}) (g : M ⟶ M') (f' : M' ⟶ O), g ≫ f' = f ∧
    IsGeneralizedOperadMap π π' g ∧ IsWeakCategoricalEquivalence g ∧
    IsGeneralizedOperadFibration π' q f' ∧ ∀ (c : M' _⦋0⦌) (α : O _⦋1⦌), O.δ 0 α = f'.app _ c →
      ContractibleSpace (toTop.obj (planarApproximationFactorizations q f' c α))

abbrev activeDeltaOpEdge (n : ℕ) : deltaOpNerve.{u} _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ (SimplexCategory.mkOfLe (n := n) 0 (Fin.last n)
    (Fin.zero_le _)).op)

abbrev activeInto (π : M ⟶ deltaOpNerve.{u}) (x : M _⦋0⦌) (n : ℕ) : SSet.{u} :=
  (Subcomplex.largestWith (pullback (trivialGeneralizedOperadι π)
      (pullback.fst (evalAt (K := Δ[1]) M (stdSimplex.obj₀Equiv.symm 1)) (const (X := Δ[0]) x) ≫
        evalAt (K := Δ[1]) M (stdSimplex.obj₀Equiv.symm 0))) 0 fun z =>
    π.app _ (edgeOfArrowVertex ((pullback.snd (trivialGeneralizedOperadι π) _ ≫
      pullback.fst _ _).app _ z)) = activeDeltaOpEdge n : SSet.{u})

def IsActiveColimit (π : M ⟶ deltaOpNerve.{u}) (q : V ⟶ deltaOpNerve.{u})
    (F : trivialGeneralizedOperad π ⟶ V) (x : M _⦋0⦌) (n : ℕ)
    (v : (fiber q (deltaOpVertex 1)) _⦋0⦌) : Prop :=
  ∃ (g : activeInto π x n ⟶ fiber q (deltaOpVertex 1)) (H : activeInto π x n ⊗ Δ[1] ⟶ V)
    (c : (coconeSpace g) _⦋0⦌), ι₀ ≫ H = Subcomplex.ι _ ≫ pullback.fst _ _ ≫ F ∧
    ι₁ ≫ H = g ≫ pullback.fst _ _ ∧ H ≫ q = snd _ _ ≫ yonedaEquiv.symm (activeDeltaOpEdge n) ∧
    (∀ z, IsCocartesianEdge q (natTransComponent H z)) ∧ IsColimitCocone c ∧ coconeApex c = v

abbrev trivialActiveSlice (π : M ⟶ deltaOpNerve.{u})
    (x : (planarActiveSubcategory π : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  pullback (pullback.fst (planarActiveSubcategory π).ι (trivialGeneralizedOperadι π))
    (pullback.fst (evalAt (K := Δ[1]) _ (stdSimplex.obj₀Equiv.symm 1)) (const (X := Δ[0]) x) ≫
      evalAt (K := Δ[1]) (planarActiveSubcategory π : SSet.{u}) (stdSimplex.obj₀Equiv.symm 0))

def planarEnvelope (q : O ⟶ deltaOpNerve.{u}) :
    pullback q ((Subcomplex.largestWith ((ihom Δ[1]).obj deltaOpNerve.{u}) 0 fun v =>
      IsPlanarActiveEdge (𝟙 _) (edgeOfArrowVertex v)).ι ≫
        evalAt (K := Δ[1]) deltaOpNerve.{u} (stdSimplex.obj₀Equiv.symm 0)) ⟶ deltaOpNerve.{u} :=
  pullback.snd _ _ ≫ Subcomplex.ι _ ≫ evalAt (K := Δ[1]) _ (stdSimplex.obj₀Equiv.symm 1)

def cutToFinPointed : deltaOpNerve.{u} ⟶ finPointedNerve.{u} := cutNerve ≫ assProj

def symmetricOperadPullback (p : O ⟶ finPointedNerve.{u}) :
    pullback p cutToFinPointed.{u} ⟶ deltaOpNerve.{u} := pullback.snd _ _

def IsPlanarCompatibleWithColimitsOfShape (q : V ⟶ deltaOpNerve.{u}) (K : SSet.{u}) : Prop :=
  (∀ d : K ⟶ fiber q (deltaOpVertex 1), ∃ c : (coconeSpace d) _⦋0⦌, IsColimitCocone c) ∧
  ∀ (n : ℕ) (φ : deltaOpNerve.{u} _⦋1⦌) (i : Fin n) (c : Fin n → V _⦋0⦌)
    (G : fiber q (deltaOpVertex 1) ⟶ fiber q (deltaOpVertex 1)),
    deltaOpNerve.δ 1 φ = deltaOpVertex n → IsPlanarActiveEdge (𝟙 _) φ →
    (∃ (E H : fiber q (deltaOpVertex 1) ⊗ Δ[1] ⟶ V)
      (P : Fin n → (fiber q (deltaOpVertex 1) ⊗ Δ[1] ⟶ V)),
      ι₀ ≫ H = ι₀ ≫ E ∧ ι₁ ≫ H = G ≫ pullback.fst _ _ ∧ H ≫ q = snd _ _ ≫ yonedaEquiv.symm φ ∧
      (∀ y, IsCocartesianEdge q (natTransComponent H y)) ∧ ∀ j, ι₀ ≫ P j = ι₀ ≫ E ∧
        ι₁ ≫ P j = (if j = i then pullback.fst _ _ else const (c j)) ∧ ∀ y,
          IsPlanarInertEdge q (natTransComponent (P j) y) ∧
            q.app _ (natTransComponent (P j) y) = deltaOpRho n j) →
    ∀ (d : K ⟶ fiber q (deltaOpVertex 1)) (cc : (coconeSpace d) _⦋0⦌), IsColimitCocone cc →
      MapsToColimit G cc

def IsPresentablyMonoidal (q : V ⟶ deltaOpNerve.{u}) : Prop :=
  IsPlanarInfinityOperad q ∧ IsCocartesianFibration q ∧
    IsPresentable.{w} (fiber q (deltaOpVertex 1)) ∧
    ∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) → IsPlanarCompatibleWithColimitsOfShape q K

def IsPresentablyMonoidalFunctor (q : V ⟶ deltaOpNerve.{u}) (r : N ⟶ deltaOpNerve.{u})
    (F : V ⟶ N) (F₁ : fiber q (deltaOpVertex 1) ⟶ fiber r (deltaOpVertex 1)) : Prop :=
  F ≫ r = q ∧ (∀ e, IsCocartesianEdge q e → IsCocartesianEdge r (F.app _ e)) ∧
    F₁ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ F ∧ ∀ (K : SSet.{u}), (∀ n, Small.{w} (K.obj n)) →
      ∀ (d : K ⟶ fiber q (deltaOpVertex 1)) (c : (coconeSpace d) _⦋0⦌), IsColimitCocone c →
        MapsToColimit F₁ c

end SSet
