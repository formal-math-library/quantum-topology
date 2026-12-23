import Canon.Lemmas.CategoryTheory.Monoidal.ExchangeProjection

/-!
# Traces and duality

Let `P` be a monoidal functor with right adjoint `R`. A trace, which is a morphism `t : R U ⟶ V`,
takes a pairing `P X ⊗ K ⟶ U` to a pairing `X ⊗ R K ⟶ V`. So it defines a morphism from `R L` to the
dual of `R K` with values in `V`, where `L` is the dual of `K` with values in `U`. We ask when this
morphism is bijective on the morphisms from an object `X`. This only depends on the pairings with
`X`, which can be compared after monoidal functors that commute with `P`.

## Main definitions

* `CategoryTheory.Adjunction.pairingOfTrace`: the pairing that a trace defines.

## Main results

* `CategoryTheory.Adjunction.bijective_comp_iff_pairingOfTrace`: the criterion for duals.
* `CategoryTheory.Adjunction.bijective_pairingOfTrace`: the pairings with an object that has a dual.
* `CategoryTheory.Adjunction.bijective_pairingOfTrace_iff`: localisation.
-/

namespace CategoryTheory.Adjunction

open Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

section

variable {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
  {P : A ⥤ B} [P.Monoidal] {R : B ⥤ A} (adj : P ⊣ R) {U : B} {V : A} (t : R.obj U ⟶ V)

/-- A morphism `t : R U ⟶ V` takes a pairing `P X ⊗ K ⟶ U` to a pairing `X ⊗ R K ⟶ V`. -/
def pairingOfTrace (X : A) (K : B) (x : P.obj X ⊗ K ⟶ U) : X ⊗ R.obj K ⟶ V :=
  adj.projectionMap X K ≫ R.map x ≫ t

/-- The pairing that a trace defines is natural. -/
theorem whiskerRight_pairingOfTrace {X Y : A} (f : X ⟶ Y) (K : B) (x : P.obj Y ⊗ K ⟶ U) :
    f ▷ R.obj K ≫ adj.pairingOfTrace t Y K x = adj.pairingOfTrace t X K (P.map f ▷ K ≫ x) := by
  rw [pairingOfTrace, pairingOfTrace, reassoc_of% (adj.projectionMap_naturality_left f K),
    R.map_comp, assoc]

/-- A trace that is bijective on morphisms is bijective on the pairings with an object that has a
dual. -/
theorem bijective_pairingOfTrace (X X' : A) [ExactPairing X X'] (K : B)
    (h : Function.Bijective fun x : P.obj X ⊗ K ⟶ U ↦ R.map x ≫ t) :
    Function.Bijective (adj.pairingOfTrace t X K) := by
  have := adj.isIso_projectionMap X X' K
  exact (asIso (adj.projectionMap X K)).symm.homFromEquiv.bijective.comp h

/-- Let `L` be the dual of `K` with values in `U` and `M` the dual of `R K` with values in `V`. The
morphism `R L ⟶ M` that a trace defines is bijective on the morphisms from `X` if and only if the
trace is bijective on the pairings with `X`. -/
theorem bijective_comp_iff_pairingOfTrace {K L : B} {M : A} (p : L ⊗ K ⟶ U) (q : M ⊗ R.obj K ⟶ V)
    (hp : ∀ X, Function.Bijective fun f : X ⟶ L ↦ f ▷ K ≫ p)
    (hq : ∀ X, Function.Bijective fun f : X ⟶ M ↦ f ▷ R.obj K ≫ q) {θ : R.obj L ⟶ M}
    (hθ : θ ▷ R.obj K ≫ q = adj.pairingOfTrace t _ K (adj.counit.app L ▷ K ≫ p)) (X : A) :
    Function.Bijective (fun f : X ⟶ R.obj L ↦ f ≫ θ) ↔
      Function.Bijective (adj.pairingOfTrace t X K) := by
  rw [← (hq X).of_comp_iff', ← Function.Bijective.of_comp_iff (adj.pairingOfTrace t X K)
    ((hp (P.obj X)).comp (adj.homEquiv X L).symm.bijective)]
  refine iff_of_eq (congrArg _ (funext fun f ↦ ?_))
  simp [homEquiv_counit, hθ, whiskerRight_pairingOfTrace]

end

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory A'] [MonoidalCategory B']
  {P : A ⥤ B} {Q : A ⥤ A'} {P' : A' ⥤ B'} {Q' : B ⥤ B'}
  [P.Monoidal] [Q.Monoidal] [P'.Monoidal] [Q'.Monoidal]
  {R : B ⥤ A} {R' : B' ⥤ A'} (adjP : P ⊣ R) (adjP' : P' ⊣ R')
  (e : Q ⋙ P' ⟶ P ⋙ Q') [NatTrans.IsMonoidal e]
  {U : B} {V : A} {t : R.obj U ⟶ V} {t' : R'.obj (Q'.obj U) ⟶ Q.obj V}
  (ht : exchangeMap adjP adjP' e U ≫ t' = Q.map t)

include ht

/-- A monoidal functor takes the pairing of a trace to the pairing of a compatible trace. -/
theorem map_pairingOfTrace (X : A) (K : B) (x : P.obj X ⊗ K ⟶ U) :
    μ Q X (R.obj K) ≫ Q.map (adjP.pairingOfTrace t X K x) =
      Q.obj X ◁ exchangeMap adjP adjP' e K ≫ adjP'.pairingOfTrace t' (Q.obj X) (Q'.obj K)
        (e.app X ▷ Q'.obj K ≫ μ Q' (P.obj X) K ≫ Q'.map x) := by
  have h := map_projectionMap_exchangeMap adjP adjP' e X K
  have h' : Q.map (adjP.projectionMap X K) ≫ exchangeMap adjP adjP' e (P.obj X ⊗ K) =
      δ Q X (R.obj K) ≫ Q.obj X ◁ exchangeMap adjP adjP' e K ≫
        adjP'.projectionMap (Q.obj X) (Q'.obj K) ≫ R'.map (e.app X ▷ Q'.obj K ≫ μ Q' _ _) := by
    rw [R'.map_comp, ← reassoc_of% h, ← R'.map_comp, Functor.Monoidal.δ_μ, R'.map_id, comp_id]
  rw [pairingOfTrace, pairingOfTrace, Q.map_comp, Q.map_comp, ← ht,
    reassoc_of% (exchangeMap_naturality adjP adjP' e x), reassoc_of% h',
    Functor.Monoidal.μ_δ_assoc]
  simp

/-- **Localisation of traces**: let `X'` be an object of `A'` such that the pairings with `X'` over
`A'` are the pairings with `X` over `A`. Then a trace is bijective on the pairings with `X` if and
only if a compatible trace over `A'` is bijective on those with `X'`. -/
theorem bijective_pairingOfTrace_iff {X : A} {X' : A'} (u : X' ⟶ Q.obj X) (K : B)
    [IsIso (exchangeMap adjP adjP' e K)]
    (h₁ : Function.Bijective fun y : X ⊗ R.obj K ⟶ V ↦ u ▷ _ ≫ μ Q _ _ ≫ Q.map y)
    (h₂ : Function.Bijective fun x : P.obj X ⊗ K ⟶ U ↦
      (P'.map u ≫ e.app X) ▷ _ ≫ μ Q' _ _ ≫ Q'.map x) :
    Function.Bijective (adjP.pairingOfTrace t X K) ↔
      Function.Bijective (adjP'.pairingOfTrace t' X' (Q'.obj K)) := by
  rw [← h₁.of_comp_iff', ← h₂.of_comp_iff, ← Function.Bijective.of_comp_iff'
    ((asIso (X' ◁ exchangeMap adjP adjP' e K)).symm.homFromEquiv.bijective)]
  refine iff_of_eq (congrArg _ (funext fun x ↦ ?_))
  have h := map_pairingOfTrace adjP adjP' e ht X K x
  simp [h, ← whisker_exchange_assoc, whiskerRight_pairingOfTrace]

end CategoryTheory.Adjunction
