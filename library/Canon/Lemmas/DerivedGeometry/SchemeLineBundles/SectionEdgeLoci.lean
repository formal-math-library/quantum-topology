import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.LineBundles
import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.SectionLoci

/-!
# The edge of tuples of a section of a line bundle

A global section of a line bundle is an edge from the empty tuple to the bundle.  Its value at an
affine point is coCartesian exactly when the section has no zero there.

## Main results

* `DerivedGeometry.exists_sectionEdge`.
-/

universe u v w

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat InfinityCat.RelativeLocalization SSet

noncomputable section

/-- Behind a coCartesian edge the edges of a composite and of its second map are coCartesian
together. -/
theorem InfinityCat.isCoCartesianEdge_mk₁_comp_iff {C : Type w} [Category.{v} C]
    {K V S : SSet.{max w v}} [Quasicategory S] {p : V ⟶ S} (hp : InnerFibration p)
    (H : nerve C ⟶ K) (G : K ⟶ V) {x y z : C} (a : x ⟶ y) (b : y ⟶ z)
    (ha : IsCoCartesianEdge p (G.app _ (H.app (op ⦋1⦌) (ComposableArrows.mk₁ a)))) :
    IsCoCartesianEdge p (G.app _ (H.app (op ⦋1⦌) (ComposableArrows.mk₁ (a ≫ b)))) ↔
      IsCoCartesianEdge p (G.app _ (H.app (op ⦋1⦌) (ComposableArrows.mk₁ b))) := by
  let t := (H ≫ G).app (op ⦋2⦌) (ComposableArrows.mk₂ a b)
  have h₀ : V.δ 0 t = G.app _ (H.app (op ⦋1⦌) (ComposableArrows.mk₁ b)) :=
    (δ_naturality_apply (H ≫ G) (0 : Fin 3) _).symm.trans
      (congrArg ((H ≫ G).app _) (nerve.δ₀_mk₂_eq a b))
  have h₁ : V.δ 1 t = G.app _ (H.app (op ⦋1⦌) (ComposableArrows.mk₁ (a ≫ b))) :=
    (δ_naturality_apply (H ≫ G) (1 : Fin 3) _).symm.trans
      (congrArg ((H ≫ G).app _) (nerve.δ₁_mk₂_eq a b))
  have h₂ : V.δ 2 t = G.app _ (H.app (op ⦋1⦌) (ComposableArrows.mk₁ a)) :=
    (δ_naturality_apply (H ≫ G) (2 : Fin 3) _).symm.trans
      (congrArg ((H ≫ G).app _) (nerve.δ₂_mk₂_eq a b))
  have ha' := (congrArg (IsCoCartesianEdge p) h₂).mpr ha
  exact ⟨fun h => (congrArg (IsCoCartesianEdge p) h₀).mp
      (.second_of_triangle hp t ha' ((congrArg (IsCoCartesianEdge p) h₁).mpr h)),
    fun h => (congrArg (IsCoCartesianEdge p) h₁).mp
      (.long_of_triangle hp t ha' ((congrArg (IsCoCartesianEdge p) h₀).mpr h))⟩

namespace DerivedGeometry

open Scheme (KFlatTuple lineComplex)
open Scheme.Modules (multiples nonvanishingLocus)

variable {k : Type u} [Field k] [CharZero k]
  (c : CocartesianLifts (KFlatTuple.proj (P := qcsSchemes k))) {X : (qcsSchemes k).FullSubcategory}
  {N : X.obj.left.Modules} (hN : N.IsInvertible)

/-- **A section of a line bundle as an edge of tuples**, from the empty tuple to the bundle: its
value at an affine point is coCartesian exactly when the section has no zero there. -/
theorem exists_sectionEdge (σ : Γ(N, ⊤)) :
    ∃ e : (kFlatFibre X) _⦋1⦌,
      (tuplePositions X).app _ e = (NFin.fold.{u + 1} 0).edge ∧
      (kFlatFibre X).δ 0 e = (nerveFamilyFibreIso _ X).hom.app (op ⦋0⦌)
        (nerveEquiv.symm (overScheme fun _ : Fin 1 => lineComplex N hN)) ∧
      ∀ x : ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements,
        IsCoCartesianEdge (moduleFamilyProj k) ((lift (SSet.const (ComposableArrows.mk₀ x))
          (𝟙 (kFlatFibre X)) ≫ tupleValues c X).app _ e) ↔
            x.2.left ⁻¹ᵁ nonvanishingLocus N σ = ⊤ := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensor_NFin _
  obtain ⟨f, hf, hi, hu⟩ := KFlatTuple.exists_power_hom (P := qcsSchemes k) (X := X) hN 0
  have hO := StatementNotions.isInvertible_tensorPower hN 0
  let g := (KFlatTuple.single X).map (Scheme.lineComplexMap (hM := hO) (hN := hN) (multiples σ))
  let a : overScheme (fun _ : Fin 0 => lineComplex N hN) ⟶
    overScheme fun _ : Fin 1 => lineComplex _ hO := overSchemeHom f hf
  let b : (overScheme fun _ : Fin 1 => lineComplex _ hO) ⟶
    overScheme fun _ : Fin 1 => lineComplex N hN := overSchemeHom g rfl
  let ν := (nerveFamilyFibreIso (KFlatTuple.proj.{u} (P := qcsSchemes k)) X).hom
  refine ⟨ν.app (op ⦋1⦌) (ComposableArrows.mk₁ (a ≫ b)), ?_, ?_, fun x => ?_⟩
  · exact ComposableArrows.ext₁ rfl rfl (funext fun i : Fin 0 => i.elim0)
  · exact Subtype.ext (ComposableArrows.ext₀ rfl)
  · let x₀ : (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements) _⦋0⦌ :=
      ComposableArrows.mk₀ x
    let E := lift (SSet.const x₀) (𝟙 (kFlatFibre X))
    have ha : IsCoCartesianEdge (moduleFamilyProj k)
        ((E ≫ tupleValues c X).app _ (ν.app (op ⦋1⦌) (ComposableArrows.mk₁ a))) := by
      rw [NatTrans.comp_app_apply]
      exact isCoCartesianEdge_tupleValues c X _
        (KFlatTuple.isStronglyCocartesian_of_isUniversal f hu)
    refine (isCoCartesianEdge_mk₁_comp_iff (innerFibration_moduleFamilyProj k) ν
      (E ≫ tupleValues c X) a b ha).trans ?_
    rw [NatTrans.comp_app_apply]
    exact isCoCartesianEdge_tupleValues_multiples_iff c hN hO σ x
      (E.app _ (ν.app (op ⦋1⦌) (ComposableArrows.mk₁ b)))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

end DerivedGeometry
