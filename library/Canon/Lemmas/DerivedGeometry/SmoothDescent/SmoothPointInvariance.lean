import Canon.DerivedGeometry.DeRham
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothInvariance
import Canon.Lemmas.DerivedGeometry.SmoothDescent.InitialEdges
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.CoCartesianBaseEquivalence
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.DerivedGeometry.AffineMorphism.LeftFibration
import Canon.Lemmas.InfinityCat.LeftFibrationLocality

/-!
# Smooth points and invertible edges

The slices under the two ends of an invertible edge are equivalent over the simplicial set, being
corepresented by one object, and so are their fibre products with every affine point.  So a point
with an invertible edge from a smooth point is smooth.

## Main results

* `DerivedGeometry.exists_sliceEquivalence`: slices under the ends of an invertible edge.
* `DerivedGeometry.Prestack.IsSmoothPoint.of_isInvertibleEdge`: invariance of smooth points.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

namespace DerivedGeometry

variable {X : SSet.{u + 1}} [Quasicategory X] {y y' : X _⦋0⦌}

/-- **The slices under the ends of an invertible edge are equivalent.** -/
theorem exists_sliceEquivalence (j : SSet.Edge y y') (hj : IsInvertibleEdge j) :
    ∃ φ : altSlice (SSet.const y' : Δ[0] ⟶ X) ⟶ altSlice (SSet.const y : Δ[0] ⟶ X),
      φ ≫ altSlice.forget (SSet.const y : Δ[0] ⟶ X) =
        altSlice.forget (SSet.const y' : Δ[0] ⟶ X) ∧ IsEquivalence φ := by
  have hy := HomInitial.isStronglyInitial_identity y
  obtain ⟨x, hx, hxe⟩ := exists_slicePointEdge_eq j
  obtain ⟨ω⟩ := hy.nonempty_edge x
  have hid : (altSlice.forget (SSet.const y : Δ[0] ⟶ X)).app _
      (altSlice.coconeVertexOf (p := (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) (SSet.const y) y
        (SSet.comp_const _ _) (SSet.comp_const _ _)) = y :=
    SSet.yonedaEquiv_const y
  obtain ⟨t⟩ := nonempty_compStruct_slicePointEdge ω
  let g : SSet.Edge y y' := (forgetEdge ω).ofEq hid hx
  have t' : SSet.Edge.CompStruct (SSet.Edge.id y) g j := t.ofEq
    ((congrArg SSet.yonedaEquiv (SSet.comp_const _ _)).trans
      (congrArg (fun f => X.map f y) (congrArg Quiver.Hom.op (Subsingleton.elim _ _)))) rfl hxe
  have hg : homMk g.toTruncated = homMk j.toTruncated :=
    (Category.id_comp _).symm.trans
      ((congrArg (· ≫ _) (SSet.Truncated.HomotopyCategory.homMk_id _).symm).trans
        ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t'⟩))
  have hgi : IsInvertibleEdge g := by
    obtain ⟨I⟩ := hj.nonempty_invStruct
    have hi : IsIso (homMk (V := (truncation 2).obj X) g.toTruncated) := by
      rw [hg]
      exact isIso_homMk_of_invStruct I
    obtain ⟨J⟩ := SSet.nonempty_invStruct_of_isIso_homMk g hi
    exact ⟨J.inv, J.inv, ⟨J.homInvId⟩, ⟨J.invHomId⟩⟩
  have hxi : IsStronglyInitial x :=
    hy.of_invertible_forget ω (isInvertibleEdge_of_edge_eq (f := g) rfl hgi)
  obtain ⟨φ, hφ, hφ₀⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial
    (altSlice.leftFibrations_forget (SSet.const y : Δ[0] ⟶ X))
    (altSlice.forget (SSet.const y' : Δ[0] ⟶ X)) (HomInitial.isStronglyInitial_identity y') x
    (hx.trans (SSet.yonedaEquiv_const y').symm)
  exact ⟨φ, hφ, SSet.leftFibrations.isEquivalence_of_isStronglyInitial
    (altSlice.leftFibrations_forget _) (altSlice.leftFibrations_forget _) φ hφ
    (HomInitial.isStronglyInitial_identity y') (hφ₀ ▸ hxi)⟩

/-- The fibre products with an affine point of the affines of the ends of an invertible edge are
equivalent, compatibly with the projection to that point. -/
theorem exists_pointFibreProductEquivalence (j : SSet.Edge y y') (hj : IsInvertibleEdge j)
    (b : X _⦋0⦌) :
    ∃ Φ : (pointFibreProduct (altSlice.forget (SSet.const y' : Δ[0] ⟶ X)) b : SSet.{u + 1}) ⟶
        (pointFibreProduct (altSlice.forget (SSet.const y : Δ[0] ⟶ X)) b : SSet.{u + 1}),
      IsEquivalence Φ ∧ ∀ d, (Φ.app (op ⦋0⦌) d).1.2 = d.1.2 := by
  obtain ⟨φ, hφ, hφe⟩ := exists_sliceEquivalence j hj
  let fy := altSlice.forget (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let fy' := altSlice.forget (SSet.const y' : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let fb := altSlice.forget (SSet.const b : (Δ[0] : SSet.{u + 1}) ⟶ X)
  have hy := isPullback_fibreProduct fy fb
  have hy' := isPullback_fibreProduct fy' fb
  let Φ : (fibreProduct fy' fb : SSet.{u + 1}) ⟶ (fibreProduct fy fb : SSet.{u + 1}) :=
    hy.lift ((fibreProduct fy' fb).ι ≫ fst _ _ ≫ φ) ((fibreProduct fy' fb).ι ≫ snd _ _) (by
      rw [Category.assoc, Category.assoc, hφ]
      exact hy'.w)
  have hΦ₁ : Φ ≫ (fibreProduct fy fb).ι ≫ fst _ _ =
      ((fibreProduct fy' fb).ι ≫ fst _ _) ≫ φ := by
    rw [Category.assoc]
    exact hy.lift_fst _ _ _
  have hΦ₂ : Φ ≫ (fibreProduct fy fb).ι ≫ snd _ _ = (fibreProduct fy' fb).ι ≫ snd _ _ :=
    hy.lift_snd _ _ _
  have key : ∀ d : (fibreProduct fy' fb : SSet.{u + 1}) _⦋0⦌,
      (Φ.app (op ⦋0⦌) d).1.2 = d.1.2 := fun d => by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hΦ₂ (op ⦋0⦌)) d
    exact h
  refine ⟨Φ, ?_, key⟩
  have sq : IsPullback Φ ((fibreProduct fy' fb).ι ≫ fst _ _)
      ((fibreProduct fy fb).ι ≫ fst _ _) φ := by
    refine IsPullback.of_right ?_ hΦ₁ hy.flip
    rw [hΦ₂, hφ]
    exact hy'.flip
  have hF : SSet.leftFibrations ((fibreProduct fy fb).ι ≫ fst _ _) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) hy.flip
      (altSlice.leftFibrations_forget _)
  obtain ⟨hy₀, hy₀', g, -, hg⟩ := id hφe
  exact ((leftFibrations.isCoCartesianFibration hF).exists_isEquivalence_lift_of_isPullback
    sq hφe hg.symm).1

namespace Prestack

variable {k : Type u} [CommRing k] {Y : Prestack k}

/-- **A point with an invertible edge from a smooth point is smooth.** -/
theorem IsSmoothPoint.of_isInvertibleEdge [Quasicategory Y.points] {y y' : Y.points _⦋0⦌}
    (h : IsSmoothPoint Y y) (j : SSet.Edge y y') (hj : IsInvertibleEdge j) :
    IsSmoothPoint Y y' := by
  refine ⟨h.1, ?_, ?_, fun b => ?_⟩
  · exact h.2
  · exact SSet.leftHornInclusions.rlp.comp_mem _ _ (altSlice.leftFibrations_forget _) h.2
  obtain ⟨c, hc, hcS⟩ := h.4 b
  obtain ⟨Φ, hΦ, hΦ₂⟩ := exists_pointFibreProductEquivalence j hj b
  obtain ⟨c', hc'⟩ := (exists_isStronglyInitial_iff_of_isEquivalence hΦ).2 ⟨c, hc⟩
  obtain ⟨e⟩ := hc.nonempty_edge (Φ.app _ c')
  let F := pointFibreProduct (altSlice.forget (SSet.const y : Δ[0] ⟶ Y.points)) b
  obtain ⟨t⟩ := nonempty_compStruct_slicePointEdge (e.map (F.ι ≫ snd _ _))
  refine ⟨c', hc', ?_⟩
  have hinv := (((hc.isInvertibleEdge (hΦ.isStronglyInitial_app hc') e).map
    (F.ι ≫ snd _ _)).map (altSlice.forget (SSet.const b : Δ[0] ⟶ Y.points))).map Y.proj
  have hs := animatedAlgebras.IsSmooth.comp (t.map Y.proj) hcS
    (animatedAlgebras.isSmooth_of_isInvertibleEdge _ hinv)
  rw [SSet.Edge.map_edge] at hs
  have he : (slicePointEdge (Φ.app (op ⦋0⦌) c').1.2).edge = pointFibreProduct.edge c' :=
    congrArg (fun w => (slicePointEdge w).edge) (hΦ₂ c')
  exact he ▸ hs

end Prestack

end DerivedGeometry
