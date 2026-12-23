import Canon.ClassicalLanglands.AssociatedDeRham
import Canon.Lemmas.ClassicalLanglands.CurveBridge.LocalFrame
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TorsorAction
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TorsorVectorBundle

/-!
# Frames of associated bundles along maps of torsors

Spanning equivariant sections form a frame of the associated bundle of a torsor, and a map of
torsors pulls them back to spanning sections.  The comparisons along a section of a map of
torsors compose to restriction.

## Main results

* `AlgebraicGeometry.SchemeTorsor.isFrame_of_span`.
* `AlgebraicGeometry.SchemeTorsor.span_bundleComparison`.
* `AlgebraicGeometry.SchemeTorsor.bundleComparison_section`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace TensorProduct
  Opposite AlgebraicGeometry
open ClassicalLanglands hiding associatedBundle

namespace AlgebraicGeometry.SchemeTorsor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y Y' : Over (Spec (CommRingCat.of k))}
  (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y)

/-- Spanning equivariant sections: their values span the functions on the preimage with values
in the representation. -/
def IsSpanning (V : FDComod.{u, u} k H) {U : Y.left.Opens}
    (e : Fin (Module.finrank k V) → Γ(P.associatedBundle V, U)) : Prop :=
  Submodule.span (totalSections Y.hom P.proj.left U) (Set.range fun i =>
    (show equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj V U from e i).1) = ⊤

/-- The laws of the action of a torsor. -/
theorem isTorsorAction :
    IsTorsorAction Y.hom P.proj.left P.schemeAct P.schemeAct_proj :=
  isTorsorAction_of_schemeTorsor P P.schemeAct rfl P.schemeAct_proj

/-- **Spanning sections form a frame.** -/
theorem isFrame_of_span {V : FDComod.{u, u} k H} {U : Y.left.Opens}
    {e : Fin (Module.finrank k V) → Γ(P.associatedBundle V, U)} (he : P.IsSpanning V e) :
    CurveBridge.IsFrame (P.associatedBundle V) e := by
  intro W hW
  obtain ⟨b, hb⟩ := SquareRoot.exists_basis_of_frame Y.hom P.proj.left P.schemeAct
    P.schemeAct_proj P.isTorsorAction.existsUnique_toTotal
    (SquareRoot.span_equivariantRes Y.hom P.proj.left P.schemeAct P.schemeAct_proj he hW)
  have h := b.equivFun.symm.bijective
  convert! h using 1
  funext c
  rw [Module.Basis.equivFun_symm_apply, hb]
  rfl

/-- Near every point there are spanning sections. -/
theorem exists_spanning (V : FDComod.{u, u} k H) (y : Y.left) :
    ∃ (U : Y.left.Opens) (e : Fin (Module.finrank k V) → Γ(P.associatedBundle V, U)),
      y ∈ U ∧ P.IsSpanning V e :=
  P.isTorsorAction.exists_frame V y

/-- Spanning sections restrict to spanning sections. -/
theorem IsSpanning.res {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver
      (Spec (CommRingCat.of k))) Y} {V : FDComod.{u, u} k H} {U U' : Y.left.Opens}
    {e : Fin (Module.finrank k V) → Γ(P.associatedBundle V, U)} (he : P.IsSpanning V e)
    (h : U' ≤ U) :
    P.IsSpanning V fun i => (P.associatedBundle V).presheaf.map (homOfLE h).op (e i) :=
  SquareRoot.span_equivariantRes Y.hom P.proj.left P.schemeAct P.schemeAct_proj he h

variable {P} {Q : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y'}
  {f : Y' ⟶ Y}

/-- **A map of torsors pulls spanning sections back to spanning sections.** -/
theorem span_bundleComparison (m : MapOver f Q P) {V : FDComod.{u, u} k H} {U : Y.left.Opens}
    {e : Fin (Module.finrank k V) → Γ(P.associatedBundle V, U)} (he : P.IsSpanning V e) :
    Q.IsSpanning V (U := f.left ⁻¹ᵁ U) fun i => (bundleComparison m V).app U (e i) :=
  SquareRoot.span_rTensor_eq_top (totalPullback Y.hom Y'.hom P.proj.left Q.proj.left f.left
    (Over.w f) m.hom.left (congrArg CommaMorphism.left m.isPullback.w) U) he

/-- The comparisons along a map and along a section of it compose to restriction. -/
theorem bundleComparison_section (m : MapOver f Q P) {d : Y ⟶ Y'} (md : MapOver d P Q)
    (h : md.hom ≫ m.hom = 𝟙 _) (V : FDComod.{u, u} k H) (U : Y.left.Opens)
    (hle : d.left ⁻¹ᵁ f.left ⁻¹ᵁ U ≤ U) (s : Γ(P.associatedBundle V, U)) :
    (bundleComparison md V).app (f.left ⁻¹ᵁ U) ((bundleComparison m V).app U s) =
      (P.associatedBundle V).presheaf.map (homOfLE hle).op s := by
  refine Subtype.ext ?_
  have hl : md.hom.left ≫ m.hom.left = 𝟙 P.tot.left := by
    rw [← Over.comp_left, h]
    rfl
  have key : ∀ a : totalSections Y.hom P.proj.left U,
      totalPullback Y'.hom Y.hom Q.proj.left P.proj.left d.left (Over.w d) md.hom.left
          (congrArg CommaMorphism.left md.isPullback.w) (f.left ⁻¹ᵁ U)
        (totalPullback Y.hom Y'.hom P.proj.left Q.proj.left f.left (Over.w f) m.hom.left
          (congrArg CommaMorphism.left m.isPullback.w) U a) =
        totalRes Y.hom P.proj.left hle a := fun a =>
    (overMap_comp _ _ _ _ _ _ a).trans (overMap_congr hl _ _ _ _ a)
  exact (LinearMap.rTensor_comp_apply V _ _ _).symm.trans
    (LinearMap.congr_fun (congrArg (LinearMap.rTensor V) (LinearMap.ext key)) _)

end AlgebraicGeometry.SchemeTorsor

end
