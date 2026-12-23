import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.Inputs
import Canon.Bridge.Proofs.InfinityCat.Rigid.DiagramSquare
import Canon.Bridge.Proofs.InfinityCat.Rigid.DoublingTensor
import Canon.Bridge.Proofs.InfinityCat.Rigid.MonoidalSection
import Canon.Bridge.Proofs.InfinityCat.Rigid.PushforwardValues

/-!
# Tensor squares of presentably stable symmetric monoidal infinity-categories

A presentably stable symmetric monoidal infinity-category is a section of operators between
products of presentable infinity-categories.  Doubling the section and transporting it along the
fold gives `A ⊗ A` with its two maps from `A` and the multiplication, once pairs of presentable
infinity-categories have universal bilinear maps.

See more: Lurie, *Higher algebra*, Propositions 3.2.4.7 and 4.8.2.18.

## Main results

* `InfinityCat.exists_isMultiplication_of_bilinearMaps`
* `InfinityCat.exists_isMultiplication`: the unconditional statement.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet Opposite Limits

noncomputable section

namespace InfinityCat

attribute [local instance] quasicategory_catInfty_obj

/-- The Segal condition only depends on the underlying edges. -/
theorem isEquivalence_pi_functor_of_edge_eq {x y x' y' : CatInfty.{u} _⦋0⦌} {n : ℕ}
    {r : Fin n → Edge x y} {r' : Fin n → Edge x' y'} (hx : x = x') (hy : y = y')
    (hr : ∀ i, (r i).edge = (r' i).edge)
    (h : IsEquivalence (Pi.lift fun i => (CatInfty.functor (r' i)).hom)) :
    IsEquivalence (Pi.lift fun i => (CatInfty.functor (r i)).hom) := by
  subst hx hy
  obtain rfl : r = r' := funext fun i => Edge.ext (hr i)
  exact h

open ProductOperators twoTriangles in
/-- **Every presentably stable symmetric monoidal infinity-category has a tensor square with a
multiplication, once pairs of presentable infinity-categories have universal bilinear maps.** -/
theorem exists_isMultiplication_of_bilinearMaps (hB : HasUniversalBilinearMaps.{w, u})
    (A : SymmetricMonoidalInfinityCategory.{u})
    (hA : A.IsPresentablyStableSymmetricMonoidal.{w}) :
    ∃ (B : SymmetricMonoidalInfinityCategory.{u}) (i : Fin 2 → (A.total ⟶ B.total))
      (m : B.total ⟶ A.total), A.IsMultiplication.{w} i m := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨F₀, ⟨α, hα, hαe⟩, hF⟩ :=
    exists_diagramFibrations A.isSymmetricMonoidal.isCoCartesianFibration
  obtain ⟨s, hs, hobj, hinert, hsF⟩ := A.exists_operators_section hA.1 F₀ α hα hαe
  have hsI : ∀ e : NFin.{u} _⦋1⦌, NFin.IsInertEdge e →
      IsCoCartesianEdge proj.{w, u} (s.app _ (ULift.up e)) := fun e he => hinert ⟨e⟩ he
  obtain ⟨E⟩ := nonempty_doubling hB hs
  obtain ⟨D, hD⟩ := hF twoTriangles E.diagram
  obtain ⟨e, he⟩ := hD (corner 0 2) (E.map_slice_end_diagram ▸ hsF)
  have hmid : ∀ {m : SimplexCategoryᵒᵖ} (z : NFin.{u}.obj m),
      E.diagram.app m (ULift.up ((productSlice NFin.{u} (corner 0 1)).app m z)) =
        (E.target ≫ forget).app m (ULift.up z) := fun z =>
    congrArg (fun f => f.app _ (ULift.up z)) E.map_slice_middle_diagram
  obtain ⟨Λ, hV, hVs, hΛc, hΛ, hext, hback⟩ :=
    IsSquareData.of_edge_eq.{w}
      (r₀ := (liftedEdge ((NFin.rho.{u} 2 0).map
        (productSlice NFin.{u} (corner 0 1)))).map E.diagram)
      (r₁ := (liftedEdge ((NFin.rho.{u} 2 1).map
        (productSlice NFin.{u} (corner 0 1)))).map E.diagram)
      (φ := (liftedEdge ((NFin.fold.{u} 2).map
        (productSlice NFin.{u} (corner 0 1)))).map E.diagram)
      (a₀ := (liftedEdge (productSliceEdge (NFin.pt.{u} 1) (leg 0))).map E.diagram)
      (a₁ := (liftedEdge (productSliceEdge (NFin.pt.{u} 1) (leg 1))).map E.diagram)
      (β := (liftedEdge (productSliceEdge (NFin.pt.{u} 1) base)).map E.diagram)
      (by exact hmid _) (by exact hmid _) (by exact hmid _) (by exact E.diagram_app_leg _ 0)
      (by exact E.diagram_app_leg _ 1)
      (by exact E.diagram_app_base _)
      (E.isSquareData hB hs hsI (A.underlyingObj hA.1) hA.2
        fun n => hobj (NFin.pt.{u} n))
  refine DiagramFibrations.exists_isMultiplication hA D he (fun k x => ?_) (fun n => ?_) hV hVs hΛc
    hΛ hext hback
  · refine CatTransfer.isEquivalence_functor
      (isInvertibleEdge_of_edge_eq
      (f := Edge.id ((s ≫ ProductOperators.forget).app _ (ULift.up x))) ?_ ?_)
    · exact ((E.diagram_app_long x k).trans (Edge.id_edge _).symm).symm
    · exact ⟨Edge.id _, Edge.id _, ⟨Edge.CompStruct.idCompId _⟩, ⟨Edge.CompStruct.idCompId _⟩⟩
  · exact isEquivalence_pi_functor_of_edge_eq (by exact hmid _) (by exact hmid _)
      (fun i => by exact hmid _)
      (isEquivalence_pi_functor_rho E.target_proj (fun a ha =>
        isCoCartesianEdge_app_of_pushforward hsI E.ι₀_transport E.ι₁_transport
          E.isCoCartesianEdge_transport a ha) n)

/-- **Every presentably stable symmetric monoidal infinity-category has a tensor square with a
multiplication.** -/
theorem exists_isMultiplication (A : SymmetricMonoidalInfinityCategory.{max u (w + 1)})
    (hA : A.IsPresentablyStableSymmetricMonoidal.{w}) :
    ∃ (B : SymmetricMonoidalInfinityCategory.{max u (w + 1)})
      (i : Fin 2 → (A.total ⟶ B.total)) (m : B.total ⟶ A.total), A.IsMultiplication.{w} i m :=
  exists_isMultiplication_of_bilinearMaps hasUniversalBilinearMaps.{w, u} A hA

end InfinityCat
