import Canon.Lemmas.ClassicalLanglands.DerivedTensor.InducedComplex
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTorAssociator

/-!
# Associativity of derived tensor products on complexes bounded above

If at every point the stalk of `T'` has no higher Tor with the stalk of `T`, then `T` is acyclic
on every term of `T' ⊗^L K`: such a term is `T' ⊗` a retract of an induced module. So the
associativity map is invertible on every complex bounded above.

## Main results

* `ClassicalLanglands.RelativeBimodule.isIso_derivedAssociator_app_of_boundedAbove`
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite HomologicalComplex₂

universe w₁ w₂ w₃ u

namespace ClassicalLanglands.RelativeBimodule

open DerivedTensor (stalkObj moduleStalk)

variable {X Y Z : TopCat.{u}} {k : Type u} [Field k] {f : X ⟶ Y} {g : Y ⟶ Z}
  {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {Q : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
  (α : constRing Y k ⟶ R.obj) (β : constRing Z k ⟶ Q.obj)
  (T : RelativeBimodule f S.obj R.obj) (T' : RelativeBimodule g R.obj Q.obj)

variable {T} in
/-- A retract of a module without higher Tor has none. -/
theorem IsTorAcyclicAt.of_retract {x : X}
    {N N' : ModuleCat.{u} (DerivedTensor.ringStalk R.obj (f x))}
    (r : Retract N N') (h : T.IsTorAcyclicAt x N') : T.IsTorAcyclicAt x N := fun n => by
  let L := (T.stalkTensor x).leftDerived (n + 1)
  rw [IsZero.iff_id_eq_zero, ← L.map_id, ← r.retract, L.map_comp, (h n).eq_of_tgt (L.map r.i) 0,
    zero_comp]

/-- The terms of `T' ⊗^L K` vanish above a bound of `K`. -/
theorem isZero_tensorComplex_X (K : CochainComplex (SheafOfModules.{u} Q) ℤ) {b : ℤ}
    (hK : ∀ p, b < p → IsZero (K.X p)) (p : ℤ) (hp : b < p) :
    IsZero (((tensorComplex β T').obj K).X p) :=
  (T'.sheafTensorOnSheaves.map_isZero (isZero_sheafResolution_X β K hK p hp)).of_iso
    ((HomologicalComplex.eval _ _ p).mapIso ((sheafResolutionTensorIso β T').app K)).symm

variable (hT : ∀ x, T.IsTorAcyclicAt x (stalkObj T'.carrier (f x)))

include hT in
/-- `T` is acyclic on the terms of `T' ⊗^L K`. -/
theorem quasiIso_augmentation_tensorComplex_X (K : CochainComplex (SheafOfModules.{u} Q) ℤ)
    (p : ℤ) :
    QuasiIso ((tensorResolutionAugmentation α T).app (((tensorComplex β T').obj K).X p)) := by
  obtain ⟨M, ⟨⟨s⟩⟩, ⟨e⟩⟩ := exists_sheafResolution_X_iso β K p
  refine quasiIso_augmentation_of_iso α T
    ((T'.tensorSheafifyIso.app M).symm ≪≫ T'.sheafTensorOnSheaves.mapIso e ≪≫
      (HomologicalComplex.eval _ _ p).mapIso ((sheafResolutionTensorIso β T').app K)) ?_
  refine (quasiIso_tensorResolutionAugmentation_iff α T _).2 fun x => ?_
  let F := T'.sheafTensor ⋙ SheafOfModules.forget R ⋙ moduleStalk R.obj (f x)
  exact IsTorAcyclicAt.of_retract
    ⟨F.map s.section_, F.map ((inducedAction β).app M), by
      exact (F.map_comp _ _).symm.trans ((congrArg F.map s.id).trans (F.map_id M))⟩
    ((quasiIso_tensorResolutionAugmentation_iff α T _).1
      (quasiIso_augmentation_sheafTensor_induced α β T T' hT M) x)

variable [HasDerivedCategory.{w₁} (SheafOfModules.{u} Q)]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w₃} (SheafOfModules.{u} S)]

include hT in
/-- **Associativity on complexes bounded above**, from Tor on stalks. -/
theorem isIso_derivedAssociator_app_of_boundedAbove
    (K : CochainComplex (SheafOfModules.{u} Q) ℤ) {b : ℤ} (hK : ∀ p, b < p → IsZero (K.X p)) :
    IsIso ((derivedAssociator α β T T').app (DerivedCategory.Q.obj K)) :=
  isIso_derivedAssociator_app α β T T' K
    (quasiIso_tensorComplexAssociator_app α β T T' K (isZero_tensorComplex_X β T' K hK)
      (quasiIso_augmentation_tensorComplex_X α β T T' hT K))

end ClassicalLanglands.RelativeBimodule
