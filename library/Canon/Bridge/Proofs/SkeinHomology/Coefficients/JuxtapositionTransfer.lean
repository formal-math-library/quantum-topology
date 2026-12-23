/-
The transfer of juxtaposed values to labels in linear presheaves.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.JuxtapositionComparison
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.LabelComparisons
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.OrbitComparisons
import Canon.Bridge.Proofs.SkeinHomology.Coefficients.Labels

/-!
# Transfer of juxtaposed values

Suppose coordinates of a cocone of the half plane, with labels in linear presheaves on a small
category of colours, carry the values of universal lawful products inside any number of planes.
If a cocone with such labels restricts at representable labels to values inside each family which
are juxtaposed from lawful values inside one disc, then inside each family it is the values inside
the planes followed by a linear functor.

## Main results

* `FactorizationHomology.Bridge.exists_normalised_of_juxtaposition`: the comparison at a family.
* `FactorizationHomology.Bridge.nonempty_transfer_of_juxtaposition`: the comparisons at all
  families.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor Canon
open FactorizationHomology.Bridge.DiskFunctor
open FactorizationHomology.Bridge.HalfPlane

noncomputable section

namespace FactorizationHomology.Bridge

universe w vC uC uY

variable {k : Type w} [CommRing k] {A : Type w} [SmallCategory A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  [MonoidalCategory (LabelModule k A)] [BraidedCategory (LabelModule k A)]
  [BalancedBraided (LabelModule k A)] [(labelYoneda k A).Braided]
  (hleft : ∀ X : LabelModule k A, Canon.IsCocontinuousLinear k (tensorLeft X))
  (hright : ∀ X : LabelModule k A, Canon.IsCocontinuousLinear k (tensorRight X))
  (htw : ∀ a, (BalancedBraided.twist ((labelYoneda k A).obj a)).hom =
    (labelYoneda k A).map (BalancedBraided.twist a).hom)

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  [MonoidalCategory (LabelModule k A)] [BraidedCategory (LabelModule k A)]
  [BalancedBraided (LabelModule k A)] [(labelYoneda k A).Braided] in
/-- A functor of several labels after a linear functor in each variable is cocontinuous and
linear in each. -/
theorem isTested_pi_comp {n : ℕ} {E₁ E : Pr.{w, w, w+1} k} (G : LabelModule k A ⥤ E₁.carrier)
    [G.Additive] [G.Linear k] [PreservesColimitsOfSize.{w, w} G]
    {T : (Fin n → E₁.carrier) ⥤ E.carrier}
    (hT : IsTested (piTests fun _ : Fin n => idTests E₁) T) :
    IsTested (piTests fun _ : Fin n => idTests (leftModulePr k A))
      ((Functor.pi fun _ : Fin n => G) ⋙ T) := isTested_pi_iff.2 fun j x => isTested_id_iff.2 <| by
  obtain ⟨h₁, h₂, h₃⟩ := isTested_id_iff.1 (isTested_pi_iff.1 hT j fun i => G.obj (x i))
  rw [← Functor.assoc, single_comp_pi (fun _ : Fin n => G), Functor.assoc]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {Pd : C → Prop} {F : DiskFunctor.{w, w + 1} hC Pd} {D : PlaneModel Pd}
  {L : F.LinearStructure k} {Q : PlaneProducts F D (leftModulePr k A).carrier}
  {E : PresentableLinearCategory.{w, w, w + 1} k} {M : C} {R : RoundModel.{vC, uC, uY} D M}
  {σ : DiscSystem.Cocone R.system (LabelModule k A) E.carrier k} (hQ : Q.IsUniversal L)
  (hl : Q.Laws) (σ₀ : DiscCocone k (LabelModule k A) (LabelModule k A) orientation)
  (ζ : (DiscSystem.wholeFunctor k (LabelModule k A) (LabelModule k A)).obj (wholeCocone σ₀) ≅
    𝟭 _)
  (hcoord : ∀ n, Nonempty (DiscSystem.Comparison (coordOps σ₀ n) (Q.selfOps n)
    (DiscSystem.Map.id _) (Q.mult n)))
  {C₁ : Type w} [SmallCategory C₁] [Preadditive C₁] [Linear k C₁]
  {w₁ : DiscSystem.Value (DiscSystem.conf 1) A C₁} (O₁ : DiscSystem.Ops w₁) (hO₁ : O₁.Laws)
  (hw₁ : ∀ r e, ((w₁ r).obj e).IsSlotwiseLinear k)
  (hσ : ∀ r e, labelFunctors k A r (asPr E) ((σ.value r).obj e))
  {Cv : Type w} [SmallCategory Cv] [Preadditive Cv] [Linear k Cv]
  {v : DiscSystem.Value R.system A Cv} {O : DiscSystem.Ops v} {Y : Cv ⥤ E.carrier} [Y.Additive]
  [Y.Linear k] (κ : DiscSystem.LabelComparison (O.postcomp Y) σ.ops (labelYoneda k A))

include hleft hright htw hl ζ hcoord hO₁ hw₁ hσ κ in
/-- **Inside a family, values juxtaposed from those inside one disc are those inside the planes
followed by the linear functor of the family.** -/
theorem exists_normalised_of_juxtaposition {n : ℕ} (y : R.system.Y n)
    {J : (Fin n → C₁) ⥤ Cv} (hJ : J.IsSlotwiseLinear k)
    (P : Juxtaposition O O₁ y J) :
    ∃ κ' : DiscSystem.Comparison (Q.selfOps n) σ.ops (R.system.orbitMap y)
      ((PlaneProducts.orbitLeg σ hQ n).obj ⟨y⟩), PlaneProducts.IsNormalised σ hQ κ' := by
  let B := leftModulePr k A
  let Y₁ : C₁ ⥤ (leftModulePr k C₁).carrier := Linear.yonedaModule k C₁
  have : Y₁.Additive := additive_yonedaModule k C₁
  have : Y₁.Linear k := linear_yonedaModule k C₁
  have : Y₁.Full := Functor.Full.of_comp_faithful_iso
    (G := (Linear.IsLinearPresheaf k C₁).ι) (H := linearYoneda k C₁) (Iso.refl _)
  have : Y₁.Faithful := Functor.Faithful.of_comp_iso
    (G := (Linear.IsLinearPresheaf k C₁).ι) (H := linearYoneda k C₁) (Iso.refl _)
  obtain ⟨ρ, -, ⟨lam₀⟩⟩ := exists_cocone_leftModule (E := leftModulePr k C₁) hleft hright htw
    (O₁.postcomp Y₁) (hO₁.postcomp Y₁) (fun r e => (hw₁ r e).comp Y₁)
  let G := (DiscSystem.wholeFunctor k (LabelModule k A) (leftModulePr k C₁).carrier).obj ρ
  have : G.Additive := DiscSystem.additive_wholeFunctor ρ
  have : G.Linear k := DiscSystem.linear_wholeFunctor ρ
  have : PreservesColimitsOfSize.{w, w} G := DiscSystem.preservesColimits_wholeFunctor ρ
  obtain ⟨f₁, -⟩ := DiscSystem.existsUnique_iso_postcomp (wholeCocone σ₀) ζ G (σ := ρ)
    (Iso.refl _)
  let lam : DiscSystem.LabelComparison (O₁.postcomp Y₁) ((wholeCocone σ₀).ops.postcomp G)
      (labelYoneda k A) :=
    DiscSystem.LabelComparison.compComparison (Ψ := 𝟭 _) lam₀ f₁.hom.comparison
  obtain ⟨T, hT, ⟨eT⟩⟩ :=
    exists_factor_pi_yonedaModule (C := fun _ : Fin n => C₁) (D := asPr E) (F := J ⋙ Y)
      (hJ.comp Y)
  let lam₁ := P.labelComparison lam eT
  obtain ⟨Φ, hΦ, ⟨η⟩⟩ := (hQ n).exists_factor (D := asPr E) (isTested_pi_comp G hT)
  let := L.preadditive (D.obj n)
  let := L.linear (D.obj n)
  obtain ⟨_, _, _⟩ := isTested_id_iff.1 hΦ
  have hleg : L.IsLinearLeg Φ := ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨κc⟩ := hcoord n
  let τ := (PlaneProducts.selfCocone hQ hl n).postcomp Φ
  let κc' : DiscSystem.Comparison (coordOps σ₀ n) τ.ops (DiscSystem.Map.id _)
      ((Functor.pi fun _ : Fin n => G) ⋙ T) :=
    (κc.comp ((Q.selfOps n).postcompComparison Φ)).changeFunctor η.symm
  let lam₂ : DiscSystem.LabelComparison ((O.postcomp Y).pullback (R.system.orbitMap y)) τ.ops
      (labelYoneda k A) :=
    lam₁.compComparison κc'
  have hτ : ∀ r e, labelFunctors k A r (asPr E) ((τ.value r).obj e) := fun r e =>
    isTested_multi_iff.2 fun j x => by
      have h₁ := τ.additive e.as x j
      have h₂ := τ.linear e.as x j
      have h₃ := τ.preservesColimits e.as x j
      obtain ⟨a, b, c⟩ := isCocontinuousLinear_of_iso
        (Functor.isoWhiskerRight (updateSingleIso x j) ((τ.value r).obj e)) ⟨h₁, h₂, h₃⟩
      exact ⟨a, b, c⟩
  obtain ⟨f, -⟩ := existsUnique_hom_leftModule hleft hright hτ
    (σ' := σ.comap (R.system.orbitMap y))
    (fun r e => hσ r ⟨(R.system.orbitMap y).toMap r e.as⟩) lam₂
    (κ.pullback (R.system.orbitMap y)) (fun r => Iso.refl _)
    (fun _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
  exact PlaneProducts.exists_normalised σ hQ hleg
    ((((Q.selfOps n).postcompComparison Φ).comp f.comparison).comp
      (σ.ops.pullbackComparison (R.system.orbitMap y)))

include hleft hright htw hl ζ hcoord hO₁ hw₁ hσ κ in
/-- **Values juxtaposed inside every family from those inside one disc transfer.** -/
theorem nonempty_transfer_of_juxtaposition
    (hP : ∀ {n : ℕ} (y : R.system.Y n), ∃ J : (Fin n → C₁) ⥤ Cv,
      J.IsSlotwiseLinear k ∧ Nonempty (Juxtaposition O O₁ y J)) :
    Nonempty (PlaneProducts.Transfer σ hQ) := by
  choose κ' hκ' using fun (n : ℕ) (y : R.system.Y n) =>
    exists_normalised_of_juxtaposition hleft hright htw hQ hl σ₀ ζ hcoord O₁ hO₁ hw₁ hσ κ y
      (hP y).choose_spec.1 (hP y).choose_spec.2.some
  exact ⟨⟨fun {n} y => κ' n y, fun {n} y => hκ' n y⟩⟩

end FactorizationHomology.Bridge

end
