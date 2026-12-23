/-
The reading at a marked point of a factorization homology of marked surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedPairMap
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedPointReadingOfMap
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedPushforward
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSlitProduct
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PunctureShiftUniversal

/-!
# The reading at a marked point

In a factorization homology of marked surfaces the universal looped action of the punctured surface
and the braided module category map by equivalences to the planes attached at the puncture and at
the marked point, and the distinguished object glues to the pushforward; the gluing is a universal
shift of these attachments, so it reads the marked point.

* `FactorizationHomology.Bridge.markedPointReading_of_isUniversal`
* `FactorizationHomology.Bridge.markedPointReading`
-/

universe w

open CategoryTheory Limits MonoidalCategory Topology InfinityCat InfinityCat.OperadicNerve
open PrTensor PrTensor.PrOp.Fam
open Canon (DiscEmbeddings PresentableLinearCategory)

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface DiskFunctor

attribute [local instance] endofunctorMonoidalCategory
attribute [local instance] Canon.MarkedInterval.BoundaryAction.monoidal
attribute [local instance] markedPreadditive markedLinear

variable {k : Type w} [Field k] {A : Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} (hθ : TensorCat.IsTwist θ)
  {S S' : Surface.{w + 1} false} [BoundarylessManifold S.corners S] [ConnectedSpace S]
  [BoundarylessManifold S'.corners S'] {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  {c : Surface.plane.{w + 1} false ⟶ S'} (hc : Surface.IsPlaneBesidePuncture e j c)
  (hp : Surface.IsProperAtEnd c) {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀] (hS₀ : S ≃ₜ M₀)
  {𝕄 : Pr.{w, w, w + 1} k} [MonoidalRightAction A.carrier 𝕄.carrier]
  {EM : TensorCat.BraidedModuleCategory A.carrier 𝕄.carrier} {φ : 𝟭 𝕄.carrier ≅ 𝟭 𝕄.carrier}
  {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k} {D : Pr.{w, w, w + 1} k} {i : 𝕄.carrier ⥤ D.carrier}

include hθ hp in
/-- The reading at a marked point, from the universality of the gluing at the puncture. -/
theorem markedPointReading_of_isUniversal (h𝔾 : IsMarkedFactorizationHomologyOf 𝔾 A θ 𝕄 EM φ)
    (hi : IsPointPushforward 𝔾 e 𝕄 D i)
    (hQ : ∀ (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
      (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾)
      (eA : readObj (markedData 𝔾) ⟨markedOne plane.{w + 1}, trivial⟩ = single A)
      (eT : readObj (markedData 𝔾) ⟨markedOne (ofChart e), trivial⟩ = single D),
      ∃ Q : MarkedShift (punctureAttachments h hG hc.1 eA) k D.carrier,
        Q.IsUniversal ∧ Q.functor =
          (pairPairing h hG (unmarked S') markedPlane).along
              (V := ⟨markedOne (ofChart e), trivial⟩) (glueMu hc.1) ⋙
            (Functor.whiskeringRight _ _ _).obj (oneEval eT)) :
    letI := balancedBraided hθ
    ∀ (E₀ : PresentableLinearCategory.{w, w, w + 1} k)
      (σ₀ : Canon.DiscCocone k A.carrier E₀.carrier (Puncture.punctured (chartDisc hS₀ e))),
      σ₀.IsUniversal →
      ∀ (B : (chartDisc hS₀ e).punctureInterval.BoundaryAction σ₀)
        (L : Canon.LoopedAction B.act),
        (∀ {r : ℕ} (x : DiscEmbeddings (Puncture.punctured (chartDisc hS₀ e)) r) (a : A.carrier)
          (X : Fin r → A.carrier),
          (L.loop a).hom.app (σ₀.value.obj x X) = (B.insertion.loopIso x a X).hom) →
        ∀ (G : E₀.carrier ⥤ A.carrier), (B.act.flip.obj σ₀.distinguished ⊣ G) →
          ∀ [G.ReflectsIsomorphisms] [PreservesColimitsOfShape WalkingParallelPair G],
            MarkedPointReading L σ₀.distinguished EM D i := by
  intro E₀ σ₀ hσ₀ B L hL G adj _ _
  let := balancedBraided hθ
  obtain ⟨hFH, -, hM, -⟩ := id h𝔾
  have hG := hFH.2.2.1
  have h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2 := hG.1
  let eA : readObj (markedData 𝔾) ⟨markedOne plane.{w + 1}, trivial⟩ = single A := readObj_plane hM
  obtain ⟨D', eD⟩ := exists_eq_single
    (card_markedData h ⟨markedOne (unmarked S'), trivial⟩)
  obtain ⟨hi', he⟩ := arr_markedData_chart hi
  have eT : readObj (markedData 𝔾) ⟨markedOne (ofChart e), trivial⟩ = single D := by
    simp only [Arr.mk.injEq] at he
    exact he.2.1
  obtain ⟨K, N, hN, -, ⟨hA, hm, e₂, η₀, hT⟩, ν, hν, ⟨κ⟩⟩ :=
    Puncture.exists_markedValueCocone hθ hS₀ hc eD eA h𝔾
  have : HasCoequalizers E₀.carrier := by
    have := E₀.isLocallyPresentable
    obtain ⟨μ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} E₀.carrier
    have : HasColimitsOfSize.{w, w} E₀.carrier :=
      IsCardinalLocallyPresentable.toHasColimitsOfSize μ
    have : HasColimitsOfSize.{0, 0} E₀.carrier := hasColimitsOfSizeShrink.{0, 0, w, w} E₀.carrier
    infer_instance
  obtain ⟨ψ, hle, hre, hl, hr', ⟨iO⟩, hright⟩ := exists_markedPairMap h hG hM eA hN η₀ hT hS₀ hc
    hp eD hν κ hσ₀ B L hL adj
  obtain ⟨Q, hQU, hQf⟩ := hQ h hG eA eT
  obtain ⟨iP⟩ := nonempty_emptyTo_iso h κ (P := ψ.left.obj σ₀.distinguished) iO
  refine markedPointReading_of_map L σ₀.distinguished EM i hQU ψ hl hr'
    (fun g a b => markedAttachments_assocOut_natural h hG planesBraidPath eA
      (punctureSite h hG hc.1) (pointSite h hG) g a b)
    (fun g a b => markedAttachments_assocIn_natural h hG planesBraidPath eA
      (punctureSite h hG hc.1) (pointSite h hG) g a b)
    (fun g => markedAttachments_unitOut_natural h hG planesBraidPath eA
      (punctureSite h hG hc.1) (pointSite h hG) g)
    (fun g => markedAttachments_unitIn_natural h hG planesBraidPath eA
      (punctureSite h hG hc.1) (pointSite h hG) g)
    (fun g a => markedAttachments_loopOut_natural h hG planesBraidPath eA
      (punctureSite h hG hc.1) (pointSite h hG) g a)
    (fun g a => markedAttachments_loopIn_natural h hG planesBraidPath eA
      (punctureSite h hG hc.1) (pointSite h hG) g a) ?_
  obtain ⟨b⟩ := nonempty_glueMu_pushforward hc.1 h hG hM hi eT
  rw [hQf, hright]
  exact ⟨Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
    (((pairPairing h hG (unmarked S') markedPlane).along
      (V := ⟨markedOne (ofChart e), trivial⟩) (glueMu hc.1)).mapIso iP) (oneEval eT)) ≪≫ b⟩

include hθ hc hp in
/-- **The reading at a marked point.** -/
theorem markedPointReading (h𝔾 : IsMarkedFactorizationHomologyOf 𝔾 A θ 𝕄 EM φ)
    (hi : IsPointPushforward 𝔾 e 𝕄 D i) :
    letI := balancedBraided hθ
    ∀ (E₀ : PresentableLinearCategory.{w, w, w + 1} k)
      (σ₀ : Canon.DiscCocone k A.carrier E₀.carrier (Puncture.punctured (chartDisc hS₀ e))),
      σ₀.IsUniversal →
      ∀ (B : (chartDisc hS₀ e).punctureInterval.BoundaryAction σ₀)
        (L : Canon.LoopedAction B.act),
        (∀ {r : ℕ} (x : DiscEmbeddings (Puncture.punctured (chartDisc hS₀ e)) r) (a : A.carrier)
          (X : Fin r → A.carrier),
          (L.loop a).hom.app (σ₀.value.obj x X) = (B.insertion.loopIso x a X).hom) →
        ∀ (G : E₀.carrier ⥤ A.carrier), (B.act.flip.obj σ₀.distinguished ⊣ G) →
          ∀ [G.ReflectsIsomorphisms] [PreservesColimitsOfShape WalkingParallelPair G],
            MarkedPointReading L σ₀.distinguished EM D i :=
  have : Small.{w} S := Puncture.small_of_hom hS₀ (𝟙 S)
  markedPointReading_of_isUniversal hθ hc hp hS₀ h𝔾 hi fun h hG eA eT =>
    exists_isUniversal_punctureShift h h𝔾.1 hc.1 eA eT fun Δ x y P m =>
      isSlitProduct_markedLayerGlue h hG hc.1 Δ x y P m eA

end FactorizationHomology.Bridge

end
