/-
Shifts of a connected surface from the total signature.
-/
import Canon.Lemmas.BordismPresentation.Signature.ShiftExact.Reduction
import Canon.Lemmas.BordismPresentation.Signature.ShiftExact.Loops
import Canon.Lemmas.BordismPresentation.Signature.ShiftRealise

/-!
# Shifts of connected surfaces

A 2-cell over the class of the cylinder over a connected surface is the shift of the identity by
the signature of its bounding 4-manifold, the total of the function.  The surface of the identity
of an object with connected manifold is connected, so a loop of such an object over the class of
the cylinder shifts the circle by its signature.

## Main results

* `BordismPresentation.Signature.isSeamShift_of_isSignature_top`.
* `BordismPresentation.Signature.isSeamShift_inPoint_of_isSignature`.
-/

open scoped Manifold ContDiff
open CategoryTheory Set TopologicalSpace

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismB.TwoBordism

variable {B : Bordism.ComponentwiseSignatureBordismBicategory}

/-- **A 2-cell over the cylinder of a connected surface shifts by its total signature.** -/
theorem isSeamShift_of_isSignature_top {a b : B.toSymMonBicat.carrier} {f : a ⟶ b}
    [PreconnectedSpace (B.hom f).bordism.carrier] {κ : f ⟶ f}
    (hcl : (B.hom₂ κ).bordismClass = (B.hom₂ (𝟙 f)).bordismClass)
    {x : TwoHom (B.hom f) (B.hom f)} (hx : TwoClass.mk x = B.hom₂ κ) {n : ℤ}
    (hn : Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens ⊤) n)
    {v : ConnectedComponents (B.hom f).bordism.carrier →₀ ℤ} (hv : componentSum v univ = n) :
    IsSeamShift (B.hom₂ κ) v := by
  obtain ⟨u, hu⟩ := exists_isSeamShift hcl
  obtain ⟨e, k, ρ, hk, he0, -, hρ⟩ := id hu
  have htop : IsClosed ((⊤ : Opens k.bounding.carrier) : Set k.bounding.carrier) := isClosed_univ
  have hk' := (hρ.2 ⊤ ⊤ isClosed_univ htop (fun _ => Iff.rfl) 0).1 (he0 ⊤ isClosed_univ)
  obtain ⟨σ, hσ⟩ := (isRelated_of_mk_eq_mk (hk.trans hx.symm)).exists_shiftsBy
  have hx' := (hσ.2 ⊤ ⊤ htop isClosed_univ (fun _ => Iff.rfl) _).1 hk'
  have h := x.bounding.isSignature_restrictOpens_unique ⊤ isClosed_univ hx' hn
  rw [componentSum_zero, add_zero, zero_add] at h
  rw [show v = u from eq_of_componentSum_univ ?_]
  · exact hu
  rw [hv, ← h, ← componentSum_pushComponents_univ (continuous_sourcePoint e) u]
  exact congrArg (componentSum _) (Set.ext fun _ => iff_of_true trivial trivial).symm

/-- The surface of the identity of an object with a connected manifold is connected. -/
theorem preconnectedSpace_hom_id (a : B.toSymMonBicat.carrier)
    [PreconnectedSpace (B.obj a).manifold.carrier] :
    PreconnectedSpace (B.hom (𝟙 a)).bordism.carrier := by
  obtain ⟨c, -⟩ := B.cells.hom_id a
  have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  exact c.surjective.denseRange.preconnectedSpace c.continuous

/-- **A loop over the cylinder shifts a connected circle by its signature.** -/
theorem isSeamShift_inPoint_of_isSignature {a : B.toSymMonBicat.carrier}
    [PreconnectedSpace (B.obj a).manifold.carrier] {κ : 𝟙 a ⟶ 𝟙 a}
    (hcl : (B.hom₂ κ).bordismClass = (B.hom₂ (𝟙 (𝟙 a))).bordismClass)
    {x : TwoHom (B.hom (𝟙 a)) (B.hom (𝟙 a))} (hx : TwoClass.mk x = B.hom₂ κ) {n : ℤ}
    (hn : Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens ⊤) n)
    (p : (B.obj a).manifold.carrier) :
    IsSeamShift (B.hom₂ κ) (pushComponents (continuous_inPoint (B.hom (𝟙 a)))
      (Finsupp.single (p : ConnectedComponents (B.obj a).manifold.carrier) n)) := by
  classical
  have := preconnectedSpace_hom_id a
  refine isSeamShift_of_isSignature_top hcl hx hn ?_
  rw [componentSum_pushComponents_univ, componentSum_single isClopen_univ, if_pos (mem_univ p)]

end BordismPresentation.Signature

end
