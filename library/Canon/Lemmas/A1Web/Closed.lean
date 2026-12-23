/-
The A1-web space of a surface without marked points: link diagrams and the basis of reduced webs.
-/
import Canon.Lemmas.A1Web.Module

/-!
# Webs without ends

A web in `(F, ∅)` has no end: it is a link diagram on the surface `F` without marked points.
So the A1-web space of `(F, ∅)` is the module of link diagrams of
`Canon.Lemmas.SurfaceDiagram.Bracket` in which the trivial loops are the components that bound a
disc, and the basis theorem proved there gives a basis of the A1-web space.

## Main definitions and results

* `Skein.A1WebSpace.Web.IsReduced`: a web without crossings and without trivial loops.
* `Skein.A1WebSpace.exists_linearEquiv_loopSkein`: the A1-web space of `(F, ∅)` is the module
  of link diagrams of `F`, by an isomorphism that sends the class of a web to the class of its
  diagram.
* `Skein.A1WebSpace.exists_basis`: the classes of the reduced webs form a basis of the A1-web
  space of `(F, ∅)`, one vector for each isotopy class.
* `Skein.A1WebSpace.exists_linearMap_diagramSkeinModule`: the linear map onto the skein module
  of link diagrams `Skein.DiagramSkeinModule`, in which the trivial loops are the contractible
  components.
-/

open scoped Manifold ContDiff Topology

open Set

namespace Skein.A1WebSpace

open SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}

/-- The web `W` is reduced: it has no crossing, and none of its connected components bounds a
disc in the surface, so that it has no trivial loop.  The empty web is reduced. -/
def Web.IsReduced (W : Web B) : Prop :=
  (∀ p, ¬ IsCrossingAt W.carrier p (W.mark p)) ∧
    ∀ p ∈ W.carrier, ¬ Surface.BoundsDisk (connectedComponentIn W.carrier p)

/-- Bounding a disc is invariant under isotopy. -/
theorem isotopyInvariant_boundsDisk : IsotopyInvariant (F := F) Surface.BoundsDisk :=
  fun _ _ C => Surface.boundsDisk_image_homeomorph _ C

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- A web in `(F, ∅)` is reduced exactly when its link diagram has no crossing and no component
that bounds a disc. -/
theorem Web.isReduced_iff {W : Web (∅ : Set F)} :
    W.IsReduced ↔ IsMulticurveOf Surface.BoundsDisk W.toClosedDiagram := by
  unfold Web.IsReduced IsMulticurveOf
  rw [eq_empty_iff_forall_notMem]
  rfl

section Space

variable [T2Space F] (R : Type*) [CommRing R] (A : Rˣ)

/-- The linear map from the A1-web space of `(F, ∅)` to the module of link diagrams of `F` that
sends the class of a web to the class of its diagram. -/
theorem exists_linearMap_loopSkein :
    ∃ φ : A1WebSpace R A (∅ : Set F) →ₗ[R] LoopSkein Surface.BoundsDisk R A (∅ : Set F),
      ∀ W, φ (mk R A W) = LoopSkein.mk Surface.BoundsDisk R A W.toClosedDiagram :=
  exists_linearMap R A (fun W => LoopSkein.mk Surface.BoundsDisk R A W.toClosedDiagram)
    (fun _ _ h => LoopSkein.mk_eq_of_isotopic _ R A h)
    (fun _ _ _ h => LoopSkein.mk_eq_of_isKauffmanTriple _ R A h)
    fun _ _ h => LoopSkein.mk_eq_of_isLoopRemovalOf _ R A
      (Web.isLoopErasure_iff_toClosedDiagram.1 h)

/-- The linear map from the module of link diagrams of `F` to the A1-web space of `(F, ∅)` that
sends the class of a diagram to the class of the web with the same image and marked corners. -/
theorem exists_linearMap_of_loopSkein :
    ∃ ψ : LoopSkein Surface.BoundsDisk R A (∅ : Set F) →ₗ[R] A1WebSpace R A (∅ : Set F),
      ∀ D : SurfaceDiagram (∅ : Set F), ψ (LoopSkein.mk Surface.BoundsDisk R A D) =
        mk R A (Web.mk D.carrier D.mark D.isWeb_empty) := by
  let g : SurfaceDiagram (∅ : Set F) → A1WebSpace R A (∅ : Set F) := fun D =>
    mk R A (Web.mk D.carrier D.mark D.isWeb_empty)
  let gq : DiagramClass (∅ : Set F) → A1WebSpace R A (∅ : Set F) :=
    Quot.lift g fun D D' h => mk_eq_of_isotopic R A h
  let ψ : (DiagramClass (∅ : Set F) →₀ R) →ₗ[R] A1WebSpace R A (∅ : Set F) :=
    Finsupp.linearCombination R gq
  have hψ : ∀ D : SurfaceDiagram (∅ : Set F), ψ (D.single R) = g D := fun D => by
    change Finsupp.linearCombination R gq (Finsupp.single (DiagramClass.mk D) 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
    rfl
  have hker : Submodule.span R (loopRelators Surface.BoundsDisk R A (∅ : Set F)) ≤
      LinearMap.ker ψ := by
    rw [Submodule.span_le]
    rintro x (⟨D, DA, DB, hT, rfl⟩ | ⟨D, D', hl, rfl⟩)
    · change ψ (D.single R - (A : R) • DA.single R - ((A⁻¹ : Rˣ) : R) • DB.single R) = 0
      rw [map_sub, map_sub, map_smul, map_smul, hψ, hψ, hψ]
      have h := mk_eq_of_isCrossingTriple R A (W := (Web.mk D.carrier D.mark D.isWeb_empty))
        (WA := (Web.mk DA.carrier DA.mark DA.isWeb_empty))
        (WB := (Web.mk DB.carrier DB.mark DB.isWeb_empty)) hT
      rw [show g D = _ from h]
      abel
    · change ψ (D.single R +
        ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • D'.single R) = 0
      rw [map_add, map_smul, hψ, hψ]
      have h := mk_eq_of_isLoopErasure R A (W := (Web.mk D.carrier D.mark D.isWeb_empty))
        (W' := (Web.mk D'.carrier D'.mark D'.isWeb_empty))
        (Web.isLoopErasure_iff_toClosedDiagram.2 hl)
      rw [show g D = _ from h, neg_smul, neg_add_cancel]
  exact ⟨Submodule.liftQ _ ψ hker, fun D => (Submodule.liftQ_apply _ _ _).trans (hψ D)⟩

/-- **The A1-web space of a surface without marked points is the module of link diagrams.**
On a Hausdorff surface `F` the A1-web space of `(F, ∅)` is isomorphic to the free module on the
isotopy classes of link diagrams of `F` divided by the Kauffman relation and by the removal,
with the factor `-(A² + A⁻²)`, of the components without crossings that bound a disc; the
isomorphism sends the class of a web to the class of its diagram. -/
theorem exists_linearEquiv_loopSkein :
    ∃ φ : A1WebSpace R A (∅ : Set F) ≃ₗ[R] LoopSkein Surface.BoundsDisk R A (∅ : Set F),
      ∀ W, φ (mk R A W) = LoopSkein.mk Surface.BoundsDisk R A W.toClosedDiagram := by
  obtain ⟨φ, hφ⟩ := exists_linearMap_loopSkein (F := F) R A
  obtain ⟨ψ, hψ⟩ := exists_linearMap_of_loopSkein (F := F) R A
  have h1 : φ ∘ₗ ψ = LinearMap.id := by
    refine LinearMap.ext_on (LoopSkein.span_range_mk Surface.BoundsDisk R A) ?_
    rintro _ ⟨D, rfl⟩
    rw [LinearMap.comp_apply, hψ, hφ, LinearMap.id_apply, Web.toClosedDiagram_mk]
  have h2 : ψ ∘ₗ φ = LinearMap.id := by
    refine LinearMap.ext_on (span_range_mk R A) ?_
    rintro _ ⟨W, rfl⟩
    rw [LinearMap.comp_apply, hφ, hψ, LinearMap.id_apply]
    rfl
  exact ⟨LinearEquiv.ofLinearMap φ ψ h1 h2, hφ⟩

/-- **The basis of reduced webs.**  On a Hausdorff surface `F` the A1-web space of `(F, ∅)` is
a free module: the isotopy classes of the reduced webs, those without crossings and without
trivial loops, index a basis, and the basis vector of a class is the class of any reduced web in
it. -/
theorem exists_basis :
    ∃ b : Module.Basis
        (Quot fun W W' : {W : Web (∅ : Set F) // W.IsReduced} => W.1.Isotopic W'.1) R
        (A1WebSpace R A (∅ : Set F)),
      ∀ (W : Web (∅ : Set F)) (hW : W.IsReduced), b (Quot.mk _ ⟨W, hW⟩) = mk R A W := by
  have heq : Equivalence fun W W' : {W : Web (∅ : Set F) // W.IsReduced} =>
      W.1.Isotopic W'.1 :=
    (isotopic_equivalence (B := (∅ : Set F))).comap
      fun W : {W : Web (∅ : Set F) // W.IsReduced} => W.1.toClosedDiagram
  obtain ⟨b, hb⟩ := exists_basis_loopSkein R A (B := (∅ : Set F)) (empty_subset _)
    isotopyInvariant_boundsDisk
    (ι := Quot fun W W' : {W : Web (∅ : Set F) // W.IsReduced} => W.1.Isotopic W'.1)
    (fun D hD => Quot.mk _ ⟨(Web.mk D.carrier D.mark D.isWeb_empty),
      Web.isReduced_iff.2 (by rwa [Web.toClosedDiagram_mk])⟩)
    (fun D D' hD hD' => by
      rw [Quot.eq]
      exact heq.eqvGen_iff)
    (fun c => by
      induction c using Quot.ind with
      | _ W => exact ⟨W.1.toClosedDiagram, Web.isReduced_iff.1 W.2, rfl⟩)
  obtain ⟨e, he⟩ := exists_linearEquiv_loopSkein (F := F) R A
  refine ⟨b.map e.symm, fun W hW => ?_⟩
  rw [Module.Basis.map_apply, LinearEquiv.symm_apply_eq, he]
  exact hb W.toClosedDiagram (Web.isReduced_iff.1 hW)

/-- **The link with the skein module of link diagrams.**  On a Hausdorff surface `F` there is
a linear map from the A1-web space of `(F, ∅)` onto the skein module of link diagrams of `F`
without marked points, `Skein.DiagramSkeinModule`, which sends the class of a web to the class
of the link diagram with the same image and the same marked corners.  The two modules have the
same generators and the same crossing relation; the first erases the loops that bound a disc,
the second the loops that are contractible, and a loop that bounds a disc is contractible. -/
theorem exists_linearMap_diagramSkeinModule :
    ∃ φ : A1WebSpace R A (∅ : Set F) →ₗ[R] DiagramSkeinModule R A (∅ : Set F),
      Function.Surjective φ ∧ ∀ (W : Web (∅ : Set F)) (D : SurfaceDiagram (∅ : Set F)),
        D.carrier = W.carrier → D.mark = W.mark → φ (mk R A W) = DiagramSkeinModule.mk R A D := by
  obtain ⟨φ, hφ⟩ := exists_linearMap R A
    (fun W : Web (∅ : Set F) => DiagramSkeinModule.mk R A W.toClosedDiagram)
    (fun _ _ h => DiagramSkeinModule.mk_eq_of_isotopic R A h)
    (fun _ _ _ h => DiagramSkeinModule.mk_eq_of_isKauffmanTriple R A h)
    fun W W' h => DiagramSkeinModule.mk_eq_of_isLoopRemoval R A (by
      obtain ⟨p, hp, hC, hcr, hK, hm⟩ := Web.isLoopErasure_iff.1 h
      exact ⟨p, hp, hC.isContractibleCurve, hcr, hK, hm⟩)
  refine ⟨φ, ?_, fun W D hc hm => ?_⟩
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← DiagramSkeinModule.span_range_mk R A,
      Submodule.span_le]
    rintro _ ⟨D, rfl⟩
    exact ⟨mk R A (Web.mk D.carrier D.mark D.isWeb_empty), by
      rw [hφ, Web.toClosedDiagram_mk]⟩
  · rw [hφ, show W.toClosedDiagram = D from SurfaceDiagram.ext' hc.symm hm.symm]

end Space

end Skein.A1WebSpace
