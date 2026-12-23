/-
Evaluation of a coinduced space at the unit and the homotopy fibres of adjuncts.
-/
import Canon.Lemmas.FusionFieldTheory.FixedPoints.BasedMaps
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Induced
import Canon.FusionFieldTheory.Proofs.FixedPoints.RetractFibres

/-!
# Evaluation of coinduced spaces at the unit

The `H`-equivariant maps from `G` to `Y` are the lifts over the orbits of `H` in `G`, so their
evaluation at the unit is a Kan fibration that lifts against boundaries from dimension `N - d`
when `Y` fills them from `N` and the orbits are `(d - 1)`-connected. The adjunct of a weak
equivalence is a homotopy section of it.

* `FusionFieldTheory.coinducedEval`: evaluation at the unit.
* `FusionFieldTheory.liftsFrom_coinducedEval`: its dimensions.
* `FusionFieldTheory.liftsFrom_hoPullback_snd_coinducedOrbit`: those of the homotopy fibres of
  the adjunct.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

namespace FusionFieldTheory

section Precomp

variable {K K' E B : SSet.{u}}

/-- Restriction of lifts along a monomorphism is a Kan fibration. -/
theorem fibration_liftSpace_precomp (v : K' ⟶ K) [Mono v] (q : E ⟶ B) [Fibration q] {f : K ⟶ B}
    {f' : K' ⟶ B} (h : v ≫ f = f') : Fibration (CobordismLow.liftSpace.precomp v q h) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A A' i hi
  have := CobordismLow.fibration_leibnizMap v q
  have : HasLiftingProperty i (CobordismLow.leibnizMap v q) :=
    (SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance i hi
  exact CobordismLow.hasLiftingProperty_liftSpace_precomp_of_leibnizMap v q h i

end Precomp

variable {H G Y Z : SSet.{u}} [GrpObj H] [GrpObj G] [ModObj H G] [ModObj H Y] [ModObj G Z]

/-- Evaluation of the equivariant maps out of `G` at the unit of `G`. -/
def coinducedEval : (equivariantHom H G Y).toSSet ⟶ Y where
  app n := ↾fun a => a.1.app n (𝟙 n) (oneApp G n)
  naturality n m θ := by
    ext a
    refine Eq.trans ?_ (ihom_app_map_id a.1 θ (oneApp G n))
    exact congrArg₂ (fun b x => a.1.app m b x) (Category.comp_id θ) (map_oneApp G θ).symm

/-- The adjunct of `q` evaluates to `q` at the unit. -/
theorem coinducedOrbit_comp_coinducedEval (q : Z ⟶ Y)
    (hq : ∀ (c : SimplexCategoryᵒᵖ) (h : H.obj c) (x : G.obj c) (z : Z.obj c),
      q.app c (smulApp G Z (smulApp H G h x) z) = smulApp H Y h (q.app c (smulApp G Z x z))) :
    coinducedOrbit q hq ≫ coinducedEval = q := by
  ext n z
  exact congrArg (q.app n)
    ((oneApp_smulApp G Z _).trans (Functor.map_id_apply Z n z))

/-- **Evaluation at the unit**: it is a Kan fibration, and lifts against the boundaries from
dimension `N - d` when `Y` fills them from `N` and the orbits of `H` in `G` fill those of
dimension `1` to `d`. -/
theorem liftsFrom_coinducedEval [SSet.KanComplex Y] [SSet.KanComplex (orbitSSet H G)]
    (hfree : ∀ (c : SimplexCategoryᵒᵖ) (x : G.obj c),
      Function.Injective fun h : H.obj c => smulApp H G h x) {N : ℕ}
    (hY : ∀ n, N ≤ n → ∀ F : (∂Δ[n] : SSet.{u}) ⟶ Y, ∃ g : Δ[n] ⟶ Y, ∂Δ[n].ι ≫ g = F) (d : ℕ)
    (hK : ∀ k, 1 ≤ k → k ≤ d → ∀ F : (∂Δ[k] : SSet.{u}) ⟶ orbitSSet H G,
      ∃ g : Δ[k] ⟶ orbitSSet H G, ∂Δ[k].ι ≫ g = F) :
    Fibration (coinducedEval (H := H) (G := G) (Y := Y)) ∧
      LiftsFrom (coinducedEval (H := H) (G := G) (Y := Y)) (N - d) := by
  let _ := ModObj.regular H
  let K := orbitSSet H G
  let q := orbitFst H G Y
  have : Fibration q := CobordismLow.fibration_orbitFst hfree
  have hqN : LiftsFrom q N := fun m hm =>
    CobordismLow.hasLiftingProperty_orbitFst hfree _ fun F => hY m hm F
  let w : H ⟶ G :=
    { app := fun c => ↾fun h => smulApp H G h (oneApp G c)
      naturality := fun c e θ => by
        ext h
        exact (congrArg (smulApp H G _) (map_oneApp G θ).symm).trans (map_smulApp H G θ h _).symm }
  have : IsModHom H w := (isModHom_iff_smulApp H H G w).2 fun c a h => mulApp_smulApp H G a h _
  have := CobordismLow.isModHom_id (G := H) (P := G)
  have : IsModHom H (w ≫ 𝟙 G) := (Category.comp_id w).symm ▸ inferInstanceAs (IsModHom H w)
  have := CobordismLow.isIso_orbitLift (Y := Y) (𝟙 G) hfree
  have := CobordismLow.isIso_orbitLift (Y := Y) (w ≫ 𝟙 G) hfree
  -- the orbits of `H` in itself are a point
  let v : K _⦋0⦌ := Quot.mk _ (oneApp G _)
  let t : orbitSSet H H ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  have : IsIso t := by
    rw [NatTrans.isIso_iff_isIso_app]
    refine fun c => (isIso_iff_bijective _).2 ⟨fun x y _ => ?_, fun y => ?_⟩
    · induction x using Quot.ind with
      | _ a =>
        induction y using Quot.ind with
        | _ b =>
          refine Quot.sound ⟨mulApp H b (invApp H a), ?_⟩
          change mulApp H (mulApp H b (invApp H a)) a = b
          rw [mulApp_assoc, invApp_mulApp, mulApp_oneApp]
    · exact ⟨Quot.mk _ (oneApp H c), SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)⟩
  have ht : CobordismLow.orbitMap (G := H) w = t ≫ SSet.yonedaEquiv.symm v := by
    ext c x
    induction x using Quot.ind with
    | _ h =>
      refine (Quot.sound (r := orbitRel H G c) (a := oneApp G c) ⟨h, rfl⟩).symm.trans ?_
      exact congrArg (Quot.mk _) (map_oneApp G _).symm
  let f : K ⟶ K := CobordismLow.orbitMap (𝟙 G)
  have h₁ : SSet.yonedaEquiv.symm v ≫ f = SSet.yonedaEquiv.symm v ≫ f := rfl
  have h₂ : t ≫ SSet.yonedaEquiv.symm v ≫ f = CobordismLow.orbitMap (G := H) (w ≫ 𝟙 G) := by
    rw [← Category.assoc, ← ht, CobordismLow.orbitMap_comp]
  let p₁ := CobordismLow.liftSpace.precomp (SSet.yonedaEquiv.symm v) q h₁
  let p₂ := CobordismLow.liftSpace.precomp t q h₂
  have : Mono (SSet.yonedaEquiv.symm v : Δ[0] ⟶ K) :=
    ⟨fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have := fibration_liftSpace_precomp (SSet.yonedaEquiv.symm v) q h₁
  have := fibration_liftSpace_precomp t q h₂
  let reg : (equivariantHom H H Y).toSSet ⟶ Y :=
    { app := fun n => ↾fun a => a.1.app n (𝟙 n) (oneApp H n)
      naturality := fun n m θ => by
        ext a
        refine Eq.trans ?_ (ihom_app_map_id a.1 θ (oneApp H n))
        exact congrArg₂ (fun b x => a.1.app m b x) (Category.comp_id θ) (map_oneApp H θ).symm }
  have : IsIso reg := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun n => (isIso_iff_bijective _).2 (equivariantHom_regular_eval_bijective H Y n)
  have e : coinducedEval = CobordismLow.orbitLift Y (𝟙 G) ≫ p₁ ≫ p₂ ≫
      inv (CobordismLow.orbitLift Y (w ≫ 𝟙 G)) ≫ reg := by
    have hp : p₁ ≫ p₂ = CobordismLow.liftSpace.precomp (CobordismLow.orbitMap w) q
        (CobordismLow.orbitMap_comp w (𝟙 G)) := by
      rw [← cancel_mono (CobordismLow.liftSpace q _).ι]
      simp only [p₁, p₂, Category.assoc, CobordismLow.liftSpace.precomp_ι,
        reassoc_of% CobordismLow.liftSpace.precomp_ι]
      rw [ht, MonoidalClosed.pre_map, NatTrans.comp_app]
    rw [reassoc_of% hp,
      ← reassoc_of% CobordismLow.precomp_comp_orbitLift (Y := Y) (𝟙 G) w
        (CobordismLow.orbitMap_comp w (𝟙 G)), IsIso.hom_inv_id_assoc]
    ext n a
    exact congrArg (a.1.app n (𝟙 n)) (oneApp_smulApp H G (oneApp G n)).symm
  rw [e]
  refine ⟨inferInstance, fun m hm => ?_⟩
  have := hqN.liftSpace_precomp_point v d hK h₁ m hm
  have := CobordismLow.hasLiftingProperty_liftSpace_precomp t q
    (isWeakEquivalence_of_isIso t) h₂ (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι
  infer_instance

/-- **The homotopy fibres of adjuncts**: for a weak equivalence `q` into a Kan complex that fills
boundaries from dimension `N`, the adjunct of `q` has homotopy fibres that fill them from `M` on
when the orbits of `H` in `G` fill those of dimension `1` to `d` and `N ≤ M + 1 + d`. -/
theorem liftsFrom_hoPullback_snd_coinducedOrbit [SSet.KanComplex Z] [SSet.KanComplex Y]
    [SSet.KanComplex (orbitSSet H G)] (q : Z ⟶ Y)
    (hq : ∀ (c : SimplexCategoryᵒᵖ) (h : H.obj c) (x : G.obj c) (z : Z.obj c),
      q.app c (smulApp G Z (smulApp H G h x) z) = smulApp H Y h (q.app c (smulApp G Z x z)))
    (hqw : IsWeakEquivalence q)
    (hfree : ∀ (c : SimplexCategoryᵒᵖ) (x : G.obj c),
      Function.Injective fun h : H.obj c => smulApp H G h x) {N d M : ℕ} (hM : N ≤ M + 1 + d)
    (hY : ∀ n, N ≤ n → ∀ F : (∂Δ[n] : SSet.{u}) ⟶ Y, ∃ g : Δ[n] ⟶ Y, ∂Δ[n].ι ≫ g = F)
    (hK : ∀ k, 1 ≤ k → k ≤ d → ∀ F : (∂Δ[k] : SSet.{u}) ⟶ orbitSSet H G,
      ∃ g : Δ[k] ⟶ orbitSSet H G, ∂Δ[k].ι ≫ g = F) :
    LiftsFrom (hoPullback.snd (coinducedOrbit q hq) (𝟙 (equivariantHom H G Y).toSSet)) M := by
  have := kanComplex_equivariantHom_of_free (Y := Y) hfree
  obtain ⟨hfib, hev⟩ := liftsFrom_coinducedEval (Y := Y) hfree hY d hK
  exact liftsFrom_hoPullback_snd_of_comp _ coinducedEval
    ((coinducedOrbit_comp_coinducedEval q hq).symm ▸ hqw)
    ((liftsFrom_hoPullback_snd_iff_liftsFrom coinducedEval).2 fun m hm => hev m (by omega))

end FusionFieldTheory
