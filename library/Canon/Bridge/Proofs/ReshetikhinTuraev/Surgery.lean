import Canon.Bridge.Proofs.Braid.ClosureSurgeryExists
import Canon.Bridge.Proofs.Braid.LabelledClosure
import Canon.Bridge.Proofs.ReshetikhinTuraev.ClosedTrace
import Canon.Bridge.Proofs.ReshetikhinTuraev.GaussSum
import Canon.Bridge.Proofs.Surgery.Gluing
import Canon.Bridge.Proofs.Surgery.Presentation
import Canon.Lemmas.Braid.ClosureInertia
import Canon.Lemmas.Inertia.ToQuadraticForm
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Kirby.SurgeryIsotopy
import Canon.Other.Proofs.Lemmas.Category.Modular.DimensionNonzero
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.SurgeryValue

/-!
# Values of surgery presentations in the two parts of the library

The value `ReshetikhinTuraev.braidClosureValue` of a braid word whose closure presents a closed
oriented manifold is the Reshetikhin–Turaev value of that manifold in the other part of the library, and
every closed connected oriented manifold is presented by the closure of a word.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

universe w v u

namespace Braid

open Canon.BraidGroup (ofWord)

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- A manifold obtained by surgery along a closed word is orientedly homeomorphic to one that is
presented by a framed closure of its braid; the signature of the word is that of this link. -/
theorem IsClosureSurgery.exists_presentation (h : IsClosureSurgery w M o) :
    ∃ (F : Canon.SpatialFramedLink) (N : Canon.ClosedOrientedManifold 3),
      Canon.BraidGroup.IsFramedClosure (ofWord w) F ∧ F.IsSurgeryPresentation N.orientation ∧
        Canon.AreOrientedHomeomorphic o.toOther N.orientation ∧
          ReshetikhinTuraev.braidClosureValue.signature w = (F.sigmaPos : ℤ) - F.sigmaNeg := by
  obtain ⟨m, L, e, hcl, hs⟩ := h
  obtain ⟨L₀, v, hv, g, hiso, hlab, heg, hfr⟩ := hcl.exists_isLabelledClosure
  set F : Canon.SpatialFramedLink := ⟨L₀.toPeriodOne, v, hv⟩ with hF
  obtain ⟨τ, hτ⟩ := F.exists_hasTubeFramings
  obtain ⟨N, ψ, σ, gl⟩ := hτ.1.exists_isSurgeryGluing
  have hint : F.toLink.IsIntegralSurgery F.framingNumber N.orientation := ⟨τ, ψ, σ, hτ, gl⟩
  set L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m :=
    ⟨L₀.toSphere, L.framing⟩ with hL'
  have hN : Kirby.IsSurgery L' N.carrier (Manifold.Orientation.ofOther N.orientation) := by
    have := Kirby.isSurgery_of_isIntegralSurgery hint (Equiv.refl (Fin m))
    convert this using 2
    · exact (congrArg Knot.Link.toSphere (Knot.Link.ofPeriodOne_toPeriodOne L₀)).symm
    · funext i
      exact (hfr i).symm
  have hLL' : L.IsotopicB L' := ⟨Equiv.refl _, fun _ => false, hiso, fun _ => rfl⟩
  have hom := (hs.of_isotopicB hLL').areOrientedHomeomorphic hN
  rw [Manifold.Orientation.toOther_ofOther] at hom
  refine ⟨F, N, hlab.isFramedClosure, ⟨F, Canon.SpatialFramedLink.isIsotopicUnoriented_refl F,
    hint⟩, hom, ?_⟩
  obtain ⟨f, L₁, hf, hiso₁, he, hfr₁⟩ := hcl
  have hcl' : IsFramedClosure w L' e := ⟨f, L₁, hf, hiso.symm.trans hiso₁, he, hfr₁⟩
  have hmat : L'.toLink.linkingMatrix L'.framing = F.linkingMatrix := by
    have := Knot.Link.linkingMatrix_toSphere_ofPeriodOne F (Equiv.refl (Fin m))
    refine Eq.trans ?_ (this.trans (Matrix.submatrix_id_id _))
    rw [hL']
    congr 1
    · exact (congrArg Knot.Link.toSphere (Knot.Link.ofPeriodOne_toPeriodOne L₀)).symm
    · funext i
      exact (hfr i).symm
  obtain ⟨hp, hn⟩ := Matrix.posInertia_eq_sigPos_toQuadraticForm
    (F.linkingMatrix.map (Int.cast : ℤ → ℝ)) (F.isSymm_linkingMatrix.map _)
  rw [ReshetikhinTuraev.braidClosureValue.signature, Matrix.signature,
    hcl'.posInertia_linkingMatrix, hcl'.negInertia_linkingMatrix, hmat]
  exact congrArg₂ (fun a b : ℕ => (a : ℤ) - b) hp hn

end Braid

namespace ReshetikhinTuraev

open CategoryTheory MonoidalCategory Limits

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.IsModularCategory k C]
  [∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep] [Fintype (Canon.SimpleClass C)]
  {θ : 𝟭 C ≅ 𝟭 C} {I : Type*} [Fintype I] {V : I → C}

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- The value of a word is the Reshetikhin–Turaev value, in the other part of the library, of every manifold
obtained by surgery along its closure. -/
theorem ofFamily_eq_of_isClosureSurgery
    (htr : ∀ {X : C} (f : X ⟶ X), Canon.catTrace f = TensorCat.ribbonTrace θ f)
    (htw : ∀ X : C, θ.hom.app X = (Canon.RibbonCategory.twist X).hom)
    [HasBiproduct V] (σ : I ≃ Canon.SimpleClass C) (hV : ∀ i, Nonempty (V i ≅ (σ i).rep))
    {D : k} (hD : D ^ 2 = Canon.sphericalDim k C) {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (h : Braid.IsClosureSurgery w M o) {x : k}
    (hx : Canon.IsReshetikhinTuraevValue k C D o.toOther x) :
    braidClosureValue.ofFamily k θ V D w = x := by
  obtain ⟨F, N, hcl, hpres, hom, hsig⟩ := h.exists_presentation
  obtain ⟨d, hd⟩ := F.exists_isNumberedDiagram
  have hy : Canon.IsReshetikhinTuraevValue k C D N.orientation
      (Canon.reshetikhinTuraevFormula k C D F d hd.isComponentLabelled) :=
    ⟨hD, F, _, d, hd.isComponentLabelled, hpres, hd.representsFramed, rfl⟩
  refine Eq.trans ?_ (Canon.Modular.isReshetikhinTuraevValue_eq_of_areOrientedHomeomorphic
    (P := { carrier := M, orientation := o.toOther }) hom hx hy).symm
  have hD0 : D ≠ 0 := fun h0 => Canon.sphericalDim_ne_zero_of_isModularCategory (k := k) (C := C)
    (by rw [← hD, h0]; simp)
  rw [braidClosureValue.ofFamily, gaussSumInv_eq_other htr htw σ hV, hsig,
    card_component_eq_numComponents w hcl,
    kirbySum_eq_colouringSum k θ htr V σ hV w hcl d hd.isComponentLabelled hd.representsFramed,
    Canon.reshetikhinTuraevFormula]
  congr 1
  rw [div_zpow, ← zpow_natCast, show -((F.sigmaPos : ℤ) - F.sigmaNeg) - (F.numComponents : ℤ) - 1 =
      -((F.numComponents + 1 : ℕ) : ℤ) - ((F.sigmaPos : ℤ) - F.sigmaNeg) by push_cast; ring,
    zpow_sub₀ hD0, zpow_neg]
  ring

end ReshetikhinTuraev
