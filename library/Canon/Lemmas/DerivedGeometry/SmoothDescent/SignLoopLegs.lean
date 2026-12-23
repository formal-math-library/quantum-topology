import Canon.DerivedGeometry.SmoothPoints
import Canon.Lemmas.DerivedGeometry.DG.BaseChangeEdgeEnds
import Canon.Lemmas.DerivedGeometry.RelativeMappingExamples
import Canon.Lemmas.DerivedGeometry.SliceLegs

/-!
# Legs along the loop of a sign

On the constant prestack of the classifying space of the signs the loop of sign `-1` squares to the
identity, so over it there are maps of legs from the leg of sign one to that of sign minus one
and back.

## Main definitions and results

* `DerivedGeometry.signLoop k`: the loop;
* `DerivedGeometry.exists_signSwapLegs`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace DerivedGeometry

open Prestack

open classifyingPrestack

variable (k : Type u) [CommRing k]

/-- The signs, as a group of the size of the points. -/
abbrev Signs : Type (u + 1) := ULift.{u + 1} ℤˣ

/-- The constant prestack of the classifying space of the signs. -/
abbrev signSpace : Prestack k := classifyingPrestack k Signs.{u}

/-- The sign of an edge of points. -/
def edgeSign (e : (signSpace k).points _⦋1⦌) : ℤˣ :=
  (element ((snd (animatedAlgebras k) (nerve (SingleObj Signs.{u}))).app _ e)).down

theorem edgeSign_σ (z : (signSpace k).points _⦋0⦌) :
    edgeSign k ((signSpace k).points.σ 0 z) = 1 :=
  congrArg ULift.down ((congrArg element (σ_naturality_apply
    (snd (animatedAlgebras k) (nerve (SingleObj Signs.{u}))) 0 z).symm).trans (element_σ _))

theorem edgeSign_comp {a b c : (signSpace k).points _⦋0⦌} {e : SSet.Edge a b}
    {e' : SSet.Edge b c} {e'' : SSet.Edge a c} (h : SSet.Edge.CompStruct e e' e'') :
    edgeSign k e''.edge = edgeSign k e'.edge * edgeSign k e.edge := by
  let p := snd (animatedAlgebras k) (nerve (SingleObj Signs.{u}))
  refine (congrArg ULift.down (congrArg element (h.map p).d₁.symm)).trans ?_
  exact (congrArg ULift.down (element_comp (h.map p).simplex)).trans
    (congrArg₂ (fun x y => ULift.down (element x) * ULift.down (element y)) (h.map p).d₀
      (h.map p).d₂)

/-- Along an edge of a slice the sign of the leg is multiplied by that of its image. -/
theorem edgeSign_slicePointEdge {z : (signSpace k).points _⦋0⦌}
    {s t : (altSlice (SSet.const z : Δ[0] ⟶ (signSpace k).points)) _⦋0⦌} (ω : SSet.Edge s t) :
    edgeSign k (slicePointEdge t).edge =
      edgeSign k (forgetEdge ω).edge * edgeSign k (slicePointEdge s).edge := by
  obtain ⟨D, ⟨c₁⟩, ⟨c₂⟩⟩ := exists_compStruct_slicePointEdge ω
  have h₂ := edgeSign_comp k c₂
  rw [show (SSet.Edge.id z).edge = (signSpace k).points.σ 0 z from rfl, edgeSign_σ, mul_one] at h₂
  exact h₂.symm.trans (edgeSign_comp k c₁)

/-- The point of the ground ring. -/
abbrev signPoint : PUnit.{u + 2} → (signSpace k).points _⦋0⦌ := fun _ =>
  ((toAnimated k).app _ (algebraVertex (groundSemifree k)),
    nerveEquiv.symm (SingleObj.star Signs.{u}))

/-- The point of the ground ring, as a dg point. -/
def signLoopPoint : (dgPoints (signSpace k) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨(signPoint k PUnit.unit, algebraVertex (groundSemifree k)), rfl⟩

/-- The loop of sign `-1` at the point, over the identity of the ground algebra. -/
def signLoop : SSet.Edge (X := (dgPoints (signSpace k) : SSet.{u + 1}))
    (signLoopPoint k) (signLoopPoint k) :=
  SSet.Edge.mk
    ⟨(((animatedAlgebras k).σ 0 ((toAnimated k).app _ (algebraVertex (groundSemifree k))),
        ComposableArrows.mk₁ (X₀ := SingleObj.star Signs.{u}) (X₁ := SingleObj.star Signs.{u})
          (ULift.up (-1 : ℤˣ))), (DGAlgebra k).σ 0 (algebraVertex (groundSemifree k))),
      (σ_naturality_apply (toAnimated k) 0 (algebraVertex (groundSemifree k))).symm⟩
    (Subtype.ext (Prod.ext (Prod.ext
      (show (animatedAlgebras k).δ 1 ((animatedAlgebras k).σ 0
          ((toAnimated k).app _ (algebraVertex (groundSemifree k)))) =
        (toAnimated k).app _ (algebraVertex (groundSemifree k)) from
          δ_comp_σ_succ_apply (i := 0) _)
      (ComposableArrows.ext₀ rfl))
      (show (DGAlgebra k).δ 1 ((DGAlgebra k).σ 0 (algebraVertex (groundSemifree k))) =
        algebraVertex (groundSemifree k) from δ_comp_σ_succ_apply (i := 0) _)))
    (Subtype.ext (Prod.ext (Prod.ext
      (show (animatedAlgebras k).δ 0 ((animatedAlgebras k).σ 0
          ((toAnimated k).app _ (algebraVertex (groundSemifree k)))) =
        (toAnimated k).app _ (algebraVertex (groundSemifree k)) from
          δ_comp_σ_self_apply (i := 0) _)
      (ComposableArrows.ext₀ rfl))
      (show (DGAlgebra k).δ 0 ((DGAlgebra k).σ 0 (algebraVertex (groundSemifree k))) =
        algebraVertex (groundSemifree k) from δ_comp_σ_self_apply (i := 0) _)))

/-- Two legs of signs one and minus one with edges over the loop from each to the other. -/
theorem exists_signSwapLegs [Algebra ℚ k] :
    ∃ (x y : (altSlice (SSet.const (signPoint k PUnit.unit) : Δ[0] ⟶ _)) _⦋0⦌)
      (e₁ : SSet.Edge x y) (e₂ : SSet.Edge y x),
      (altSlice.forget (SSet.const (signPoint k PUnit.unit))).app _ x = signPoint k PUnit.unit ∧
      (altSlice.forget (SSet.const (signPoint k PUnit.unit))).app _ y = signPoint k PUnit.unit ∧
      (e₁.map (altSlice.forget (SSet.const (signPoint k PUnit.unit)))).edge =
          (e₂.map (altSlice.forget (SSet.const (signPoint k PUnit.unit)))).edge ∧
        edgeSign k (slicePointEdge x).edge = 1 ∧ edgeSign k (slicePointEdge y).edge = -1 := by
  let A := (toAnimated k).app _ (algebraVertex (groundSemifree k))
  let g : SingleObj.star Signs.{u} ⟶ SingleObj.star Signs.{u} := ULift.up (-1 : ℤˣ)
  let σ : (signSpace k).points _⦋2⦌ :=
    ((animatedAlgebras k).σ 0 ((animatedAlgebras k).σ 0 A), ComposableArrows.mk₂ g g)
  have hA₀ : (animatedAlgebras k).δ 0 ((animatedAlgebras k).σ 0 ((animatedAlgebras k).σ 0 A)) =
      (animatedAlgebras k).σ 0 A := δ_comp_σ_self_apply (i := 0) _
  have hA₁ : (animatedAlgebras k).δ 1 ((animatedAlgebras k).σ 0 ((animatedAlgebras k).σ 0 A)) =
      (animatedAlgebras k).σ 0 A := δ_comp_σ_succ_apply (i := 0) _
  have hA₂ : (animatedAlgebras k).δ 2 ((animatedAlgebras k).σ 0 ((animatedAlgebras k).σ 0 A)) =
      (animatedAlgebras k).σ 0 A :=
    (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _).trans
      (congrArg ((animatedAlgebras k).σ 0) (δ_comp_σ_succ_apply (i := 0) A))
  let L : SSet.Edge (signPoint k PUnit.unit) (signPoint k PUnit.unit) :=
    (signLoop k).map (Prestack.dgPoints.point (signSpace k))
  have hd₀ : (signSpace k).points.δ 0 σ = L.edge :=
    Prod.ext hA₀ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
  have hd₂ : (signSpace k).points.δ 2 σ = L.edge :=
    Prod.ext hA₂ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
  have hd₁ : (signSpace k).points.δ 1 σ = (signSpace k).points.σ 0 (signPoint k PUnit.unit) := by
    refine Prod.ext hA₁ (ComposableArrows.ext₁ rfl rfl ?_)
    simp
    rfl
  obtain ⟨x, y, e₁, e₂, h₁, h₂, hx, hy⟩ := exists_swapLegs (SSet.Edge.CompStruct.mk σ hd₂ hd₀ hd₁)
  exact ⟨x, y, e₁, e₂, forget_eq_of_slicePointEdge _ hx, forget_eq_of_slicePointEdge _ hy,
    h₁.trans h₂.symm, (congrArg (edgeSign k) hx).trans (edgeSign_σ k _),
    (congrArg (edgeSign k) hy).trans rfl⟩

end DerivedGeometry
