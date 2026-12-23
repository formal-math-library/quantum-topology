import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.LocalCanonical
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.NormalClass
import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.PairForms
import Canon.Lemmas.DerivedGeometry.NegatedSheavesEdge

/-!
# The canonical sheaf, recognised on the homology of sheaves as a bifunctor

Additive maps from the top forms of the rings at the affine opens to the homology of a sheaf,
linear, natural in restrictions and bijective at coordinates, the other homology vanishing there,
identify the homology of the sheaf with that of the canonical sheaf.

## Main results

* `DerivedGeometry.Prestack.hasCanonicalHomology_of_sheafHomologyIn`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {X : Prestack k}

/-- The section of a sheaf at a point is the value there of the values as single modules. -/
theorem toFamily_ofVertex_qcohSingle (F : (QCoh X : SSet.{u + 1}) _⦋0⦌)
    (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌) :
    (SemifreePair.toFamily k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (SemifreePair.ofVertex ((qcohSingle X).app _ (y, F)))) =
      (sheafSection F).app _ y := by
  refine (congrArg Subtype.val (SemifreePair.toSingle_ofVertex _)).trans ?_
  show (qcohFamily X).app _ (y, F) = (sectionMap X F).app _ y
  rw [sectionMap_eq_qcohFamily]
  exact congrArg (fun G => (qcohFamily X).app (op ⦋0⦌) (y, G)) (const_app_zero F y).symm

/-- The section of a sheaf along a map of points is the map of pairs of the values. -/
theorem edge_valueMap (F : (QCoh X : SSet.{u + 1}) _⦋0⦌)
    {y y' : (dgPoints X : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge y y') :
    SemifreePair.edge (valueMap e F) = (e.map (sheafSection F)).edge := by
  refine (SemifreePair.edge_edgeMap _).trans ?_
  show (qcohFamily X).app _ (e.edge, (SSet.Edge.id F).edge) = (sectionMap X F).app _ e.edge
  rw [sectionMap_eq_qcohFamily]
  refine congrArg (fun G => (qcohFamily X).app (op ⦋1⦌) (e.edge, G)) ?_
  exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => (QCoh X : SSet.{u + 1}).map φ.op F)
    (Subsingleton.elim _ _)

variable {d : ℕ} {X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  {e : (classicalPoints X.obj).left ⟶ schemePointsNerve X₀}
  (he : IsUnderlyingScheme X.obj X₀ e)
  (hd : AlgebraicGeometry.SmoothOfRelativeDimension d X₀.hom)

include he hd

/-- **The canonical sheaf on the homology of sheaves.**  On a scheme smooth of relative dimension
`d`, linear maps from the top forms of the rings at the affine opens to the homology of degree `n`
of a sheaf that are natural, and bijective at coordinates where the other homology vanishes,
identify the homology of the sheaf with that of the canonical sheaf. -/
theorem hasCanonicalHomology_of_sheafHomologyIn (F : (QCoh X : SSet.{u + 1}) _⦋0⦌) (n : ℤ)
    (L : ∀ y : (dgPoints X : SSet.{u + 1}) _⦋0⦌, IsAffineOpenPoint X y.1.1 →
      canonicalModule k ((sheafHomologyIn n X).obj (.mk y, .mk F)).ring d →+
        ((sheafHomologyIn n X).obj (.mk y, .mk F)).module)
    (hlin : ∀ y hy (r : ((sheafHomologyIn n X).obj (.mk y, .mk F)).ring) w,
      L y hy (r • w) = r • L y hy w)
    (hnat : ∀ y y' hy hy' (e : SSet.Edge (X := (dgPoints X : SSet.{u + 1})) y y') w,
      ((sheafHomologyIn n X).map (pointClass e F)).map (L y hy w) =
        L y' hy' (canonicalModuleMap ((sheafHomologyIn n X).map (pointClass e F)).ring.hom d w))
    (hgood : ∀ z hz (r : Fin d → ((sheafHomologyIn n X).obj (.mk z, .mk F)).ring)
      (b : Module.Basis (Fin d) ((sheafHomologyIn n X).obj (.mk z, .mk F)).ring
        Ω[((sheafHomologyIn n X).obj (.mk z, .mk F)).ring⁄k]),
      (∀ i, b i = KaehlerDifferential.D k _ (r i)) →
      Function.Bijective (L z hz) ∧
        ∀ m : ℤ, m ≠ n → Subsingleton ((sheafHomologyIn m X).obj (.mk z, .mk F)).module) :
    HasCanonicalHomology (sheafSection F) {y | IsAffineOpenPoint X y.1.1} d n := by
  let V : (dgPoints X : SSet.{u + 1}) _⦋0⦌ → SemifreePair k :=
    fun y => SemifreePair.ofVertex ((qcohSingle X).app _ (y, F))
  obtain ⟨L', hnat', hbij, hvan, hcoord⟩ := SemifreePair.exists_levelForms (d := d) (n := n)
    (fun y => (sheafSection F).app _ y) V (toFamily_ofVertex_qcohSingle F)
    (fun y => IsAffineOpenPoint X y.1.1)
    fun y hy => { toFun := L y hy, map_add' := map_add _, map_smul' := hlin y hy }
  refine hasCanonicalHomology_of_coordinates he hd F n L'
    (fun y y' hy hy' e' => hnat' y y' hy hy' (e'.map (sheafSection F)) (valueMap e' F)
      (edge_valueMap F e') fun w => ?_)
    fun z hz r b hb a => ?_
  · have h := hnat y y' hy hy' e' w
    rw [sheafHomologyIn_map_pointClass n e' F] at h
    exact h.symm
  · obtain ⟨r', b', hb'⟩ := hcoord z r b hb
    obtain ⟨h₁, h₂⟩ := hgood z hz r' b' hb'
    exact ⟨hbij z hz a h₁, fun m hm => hvan z m (h₂ m hm) a⟩

end DerivedGeometry.Prestack

end
