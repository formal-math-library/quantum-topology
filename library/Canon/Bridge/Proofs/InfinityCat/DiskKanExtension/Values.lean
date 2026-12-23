/-
Values of sections along pushes of slices.
-/
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.Push
import Canon.Bridge.Proofs.InfinityCat.Rectification.ExtensionAlong

/-!
# Values of sections along pushes

A section on the vertices with a property has the same diagram on the slice over an edge at both
ends.  If it inverts the coCartesian edges between such vertices, then along a push its diagram
at the source is equivalent to the pushed one at the target.

## Main results

* `Canon.RelativeExtension.toSlice_zero_comp_sliceDiagram`
* `InfinityCat.DiskKanExtension.IsPush.areEquivalentMaps_sliceDiagram`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.overVertex (initialFace)
open Canon.RelativeExtension

noncomputable section

namespace Canon.RelativeExtension

open RelativeJoin

variable {I : Type} [SmallCategory I] {X : SSet.{u}}
  {p : X ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve I)} {F : I ⥤ SSet.{u}} {c : I}
  {P : X _⦋0⦌ → Prop}

/-- The slice over an edge gives the same simplices over an object at both of its ends. -/
theorem sliceOver_toSlice (e : X _⦋1⦌) (h : (baseChain p e).obj (Fin.last 1) ⟶ c) (v : Fin 2)
    {a : SimplexCategoryᵒᵖ} (σ : (overSimplex P e : SSet.{u}).obj a) :
    (sliceOver p (restrictHom p (vertexMap v).op e ≫ h)).app a ((toSlice P e v).app a σ) =
      (over p c : SSet.{u}).map (initialFace a.unop ≫ rightMap (vertexMap v) a.unop).op
        (joinOver h σ) :=
  (congrArg ((over p c : SSet.{u}).map (initialFace a.unop).op)
    (map_rightMap_joinOver h v σ).symm).trans ((over p c : SSet.{u}).map_comp_apply _ _ _).symm

/-- A section has the same diagram on the slice over an edge at both ends. -/
theorem toSlice_zero_comp_sliceDiagram
    (Φ : PartialSection p F fun {m} σ ↦ σ ∈ (X.fullSubcomplex_o P).obj m) (e : X _⦋1⦌)
    (h : (baseChain p e).obj (Fin.last 1) ⟶ c) :
    toSlice P e 0 ≫ sliceDiagram p Φ _ (restrictHom p (vertexMap (0 : Fin 2)).op e ≫ h) =
      toSlice P e 1 ≫ sliceDiagram p Φ _ (restrictHom p (vertexMap (1 : Fin 2)).op e ≫ h) := by
  refine SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Φ.val_congr ?_ _ _
  refine (sliceOver_toSlice e h 0 σ).trans (Eq.trans ?_ (sliceOver_toSlice e h 1 σ).symm)
  refine congrArg (fun θ ↦ (over p c : SSet.{u}).map θ _)
    (congrArg Quiver.Hom.op (hom_ext fun i ↦ ?_))
  exact (rightFun_left (vertexMap (0 : Fin 2)) i).trans (rightFun_left (vertexMap (1 : Fin 2)) i).symm

/-- The diagram on a slice composed with a map of the diagram. -/
theorem sliceDiagram_comp
    (Φ : PartialSection p F fun {m} σ ↦ σ ∈ (X.fullSubcomplex_o P).obj m) (x : X _⦋0⦌) {c' : I}
    (h : vertexObj p x ⟶ c) (g : c ⟶ c') :
    sliceDiagram p Φ x (h ≫ g) = sliceDiagram p Φ x h ≫ F.map g := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
  refine (Φ.val_congr ?_ _ (forget_mem P σ)).trans (Φ.val_push g _ (forget_mem P σ))
  show (over p c' : SSet.{u}).map _ (mk p σ.1.1 (eqToHom _ ≫ h ≫ g)) = _
  rw [← Category.assoc, ← overMap_mk]
  exact (NatTrans.naturality_apply (overMap p g) _ _).symm

end Canon.RelativeExtension

namespace InfinityCat.DiskKanExtension

open InfinityCat.Rectification (idPart toSegalNerve)
open Canon (SegalGamma)

variable {X : SSet.{u}} {π : X ⟶ NFin.{u}} {P : X _⦋0⦌ → Prop} {F : SegalGamma ⥤ SSet.{u}}

/-- A section on the vertices with a property *inverts the coCartesian edges* between them when
its values at these edges are equivalences over every object. -/
def InvertsCoCartesian (π : X ⟶ NFin.{u})
    (Φ : PartialSection (π ≫ toSegalNerve) F fun {m} σ ↦ σ ∈ (X.fullSubcomplex_o P).obj m) : Prop :=
  ∀ (e : X _⦋1⦌) (he : e ∈ (X.fullSubcomplex_o P).obj (op ⦋1⦌)), IsCoCartesianEdge π e →
    ∀ (c : SegalGamma) (h : (baseChain (π ≫ toSegalNerve) e).obj (Fin.last 1) ⟶ c),
      IsEquivalenceEdge_o (Edge.mk' (Φ.val c (mk (π ≫ toSegalNerve) (m := op ⦋1⦌) e h) he))

variable {Φ : PartialSection (π ≫ toSegalNerve) F fun {m} σ ↦ σ ∈ (X.fullSubcomplex_o P).obj m}

/-- Along a cylinder in a slice with coCartesian edges the diagram of a section which inverts
these is changed by an equivalence. -/
theorem InvertsCoCartesian.areEquivalentMaps_of_cylinder (hΦ : InvertsCoCartesian π Φ)
    {A : SSet.{u}} {y : X _⦋0⦌} (H : A ⊗ Δ[1] ⟶ (slice P y : SSet.{u}))
    (hH : ∀ a, IsCoCartesianEdge π ((SSet.overVertex.forget _).app _
      (H.app (op ⦋1⦌) (A.σ 0 a, stdSimplex.objMk₁ 1)).1))
    {c : SegalGamma} (h : vertexObj (π ≫ toSegalNerve) y ⟶ c) [Quasicategory (F.obj c)] :
    AreEquivalentMaps (ι₀ ≫ H ≫ sliceDiagram _ Φ y h) (ι₁ ≫ H ≫ sliceDiagram _ Φ y h) := by
  refine AreEquivalentMaps.of_homotopy (Homotopy.ofCylinder (H ≫ sliceDiagram _ Φ y h) rfl rfl)
    fun a ↦ ?_
  let σ := H.app (op ⦋1⦌) (A.σ 0 a, stdSimplex.objMk₁ 1)
  have key : ∀ (z : (Canon.RelativeExtension.over (π ≫ toSegalNerve) c : SSet.{u}) _⦋1⦌)
      (hz : under z ∈ (X.fullSubcomplex_o P).obj (op ⦋1⦌)),
      under z = (SSet.overVertex.forget y).app _ σ.1 →
      IsEquivalenceEdge_o (Edge.mk' (Φ.val c z hz)) := fun z hz e ↦ by
    obtain ⟨τ, k, rfl⟩ : ∃ τ k, z = mk (π ≫ toSegalNerve) τ k := ⟨_, _, eq_mk z⟩
    exact hΦ τ hz ((congrArg (IsCoCartesianEdge π) e).mpr (hH a)) c k
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_
    (key ((sliceOver _ h).app (op ⦋1⦌) σ) (forget_mem P σ) rfl)
  rfl

/-- Along a push the diagram of a section which inverts coCartesian edges at the source is
equivalent to the pushed diagram at the target. -/
theorem IsPush.areEquivalentMaps_sliceDiagram (hΦ : InvertsCoCartesian π Φ) {e : X _⦋1⦌}
    {r : (idPart π P (X.map (vertexMap (0 : Fin 2)).op e) : SSet.{u}) ⟶
      (idPart π P (X.map (vertexMap (1 : Fin 2)).op e) : SSet.{u})}
    (hr : IsPush π P e r) {c : SegalGamma}
    (h : (baseChain (π ≫ toSegalNerve) e).obj (Fin.last 1) ⟶ c) [Quasicategory (F.obj c)] :
    AreEquivalentMaps
      ((idPart π P _).ι ≫ sliceDiagram _ Φ _
        (restrictHom (π ≫ toSegalNerve) (vertexMap (0 : Fin 2)).op e ≫ h))
      (r ≫ (idPart π P _).ι ≫ sliceDiagram _ Φ _
        (restrictHom (π ≫ toSegalNerve) (vertexMap (1 : Fin 2)).op e ≫ h)) := by
  obtain ⟨τ, H, hτ, h₀, h₁, hH⟩ := hr
  have := hΦ.areEquivalentMaps_of_cylinder H hH
    (restrictHom (π ≫ toSegalNerve) (vertexMap (1 : Fin 2)).op e ≫ h)
  rw [← Category.assoc, h₀, Category.assoc, ← toSlice_zero_comp_sliceDiagram, ← Category.assoc,
    hτ, ← Category.assoc (ι₁), h₁, Category.assoc] at this
  exact this

end InfinityCat.DiskKanExtension
