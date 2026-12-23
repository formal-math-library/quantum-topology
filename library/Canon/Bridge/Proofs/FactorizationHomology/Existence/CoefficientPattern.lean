/-
What the surface of a gluing pattern asks of factorization homology: existence.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Existence.Coefficient
import Canon.Bridge.Proofs.FactorizationHomology.Existence.Underlying

/-!
# Existence at the surface of a gluing pattern

Data on families of planes with standard readings give the module at the proper collar of the
surface of a gluing pattern, underlain by a functor on surfaces.

* `PlanesPseudo.exists_moduleOfPattern`: existence at the surface of a gluing pattern.
-/

universe w

open CategoryTheory MonoidalCategory MonoidalRightAction InfinityCat OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge.PlanesPseudo

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [Field k] {A : Pr.{w, w, w + 1} k}
  [IsLocallyFinitelyPresentable.{w} A.carrier] [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
  (V : PlanesPseudo A) (hV : V.HasSelections)
  {hcoc : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier))}
  {pick : ∀ (n : ℕ) (j : Fin n),
    (V.val n 1).obj ⟨inertHom (Disk2Op.planes.{w + 1} n) j⟩ ⟶ Hom.proj (planesPower A n) j}
  (D : V.StandardReadings hcoc θ pick) (hθ : TensorCat.IsTwist θ)

include hV D hθ in
/-- Data on planes with standard readings give what the surface of a gluing pattern asks of the
existence of factorization homology. -/
theorem exists_moduleOfPattern {n : ℕ} (P : Surface.GluingPattern n) :
    ∃ (𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k)
      (F : (underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶
        (underlying (PrOp.proj.{w} k) : SSet.{w + 2}))
      (M : Pr.{w, w, w + 1} k) (_ : MonoidalRightAction A.carrier M.carrier) (O : M.carrier),
      ModuleOfPattern θ P 𝔽 F M O := by
  let hP := V.hasProjections_toDiskPseudo hV
  let K := (V.toDiskAgreement hV).extend hP
  obtain ⟨ι, hK⟩ := (V.toDiskAgreement hV).exists_isInert_extend (hV := hP) pick
  have : Small.{w} (GluingPattern.markedInterval.surface.{w + 1} P) :=
    small_of_injective (f := fun m : GluingPattern.Carrier.{w + 1} P => m.down.1)
      fun _ _ h => ULift.ext _ _ (Subtype.ext h)
  obtain ⟨𝔽, M, act, O, hM, hO⟩ :=
    FamPseudo.exists_intervalModule_extension hP (toDiskPseudo_isFusing V) hθ (K.planeMul D) ι
      (FamPseudo.isAlgebra_planeMul D K hK) (FamPseudo.isBalanced_planeMul D K hK)
      (GluingPattern.isProperAtEnd_collarHom.{w + 1} P)
  obtain ⟨F, hF⟩ := Bridge.exists_moduleOfPattern P O hM hO
  exact ⟨𝔽, F, M, act, O, hF⟩

end FactorizationHomology.Bridge.PlanesPseudo

end
