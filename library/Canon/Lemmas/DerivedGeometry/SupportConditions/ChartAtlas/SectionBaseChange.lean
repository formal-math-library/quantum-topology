import Canon.DerivedGeometry.PrestackFibreProduct
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Calculus
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.DerivedGeometry.SmoothDescent.CoveredDescent
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ChartCover
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ChartCoverEdges
import Canon.Lemmas.InfinityCat.PathPointInitial
import Canon.Lemmas.InfinityCat.SquarePointUniversal
import Canon.Lemmas.InfinityCat.UniversalArrowEdges

/-!
# Points of the base change of a chart

When animated algebras have pushouts, a map whose base change to the affine of a point is affine
has affine base change to every affine under it.  If the base change of `s : X ⟶ V` to the image
of a point of `U` is corepresented, so is the base change of the fibre product of `s` and
`g : U ⟶ V` to that point.

## Main results

* `DerivedGeometry.Prestack.exists_isStronglyInitial_of_edge`: base change along an edge.
* `DerivedGeometry.Prestack.exists_isStronglyInitial_snd`: the point over a point of `U`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Y U : Prestack k} [Quasicategory U.points]
  [Quasicategory Y.points]

/-- **A corepresented base change stays so along edges.** -/
theorem exists_isStronglyInitial_of_edge
    (hpush : InfinityCat.HasColimitsOfShape
      (Limits.pushout intervalZero.{u + 1} intervalZero.{u + 1}) (animatedAlgebras k))
    (G : Y.points ⟶ U.points) (hG : G ≫ U.proj = Y.proj) {v w : U.points _⦋0⦌} (e : Edge v w)
    {q : (pointFibreProduct G v : SSet.{u + 1}) _⦋0⦌} (hq : IsStronglyInitial q) :
    ∃ c : (pointFibreProduct G w : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial c := by
  have := animatedAlgebras.quasicategory k
  let σ := altSlice.forget (SSet.const v : Δ[0] ⟶ U.points)
  let F := pointFibreProduct G v
  let m := F.ι ≫ snd _ _
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  have := quasicategory_of_leftFibrations hσ
  have hm : leftFibrations (m ≫ σ ≫ U.proj) := by
    have h : m ≫ σ ≫ U.proj = (F.ι ≫ fst _ _) ≫ Y.proj := by
      rw [← hG, ← Category.assoc (F.ι ≫ fst _ _) G U.proj, ← Category.assoc m σ U.proj]
      exact congrArg (· ≫ U.proj) (isPullback_fibreProduct G σ).w.symm
    rw [h]
    exact MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (leftFibrations_pointFibreProduct_fst G v) Y.2
  have hA : IsAffineMorphism m := isAffineMorphism_of_isStronglyInitial hpush m
    (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hσ U.2) hm ⟨q, hq⟩
    ⟨_, HomInitial.isStronglyInitial_identity v⟩
  obtain ⟨x, hx, -⟩ := exists_slicePointEdge_eq e
  obtain ⟨b, hb⟩ := hA.exists_isStronglyInitial_pullback
    (altSlice.leftFibrations_forget (SSet.const x : Δ[0] ⟶ altSlice (SSet.const v : Δ[0] ⟶ U.points)))
    (HomInitial.isStronglyInitial_identity x)
  obtain ⟨c, hc, -⟩ := exists_isStronglyInitial_chartPoint_slice G hx
    ((isStronglyInitial_app_iff_of_isIso (Limits.pullbackSymmetry _ _).hom b).2 hb)
  exact ⟨c, hc⟩

omit [Quasicategory U.points] [Quasicategory Y.points] in
/-- **The point over a point of `U`.**  If the base change of `s` to the image of `w` is
corepresented, so is the base change to `w` of the fibre product of `s` and `g`. -/
theorem exists_isStronglyInitial_snd {X V : Prestack k} [Quasicategory V.points] (s : X ⟶ V)
    (g : U ⟶ V) {w : U.points _⦋0⦌}
    {c : (pointFibreProduct (Hom.points s) ((Hom.points g).app _ w) : SSet.{u + 1}) _⦋0⦌}
    (hc : IsStronglyInitial c) :
    ∃ d : (pointFibreProduct (Hom.points (fibreProduct.snd s g)) w : SSet.{u + 1}) _⦋0⦌,
      IsStronglyInitial d := by
  have := animatedAlgebras.quasicategory k
  let d : Edge ((Hom.points g).app _ w) ((Hom.points s).app _ c.1.1) :=
    (slicePointEdge c.1.2).ofEq rfl c.2.symm
  have hd : IsStronglyInitial (underObjects.ofEdge (G := Hom.points s) d) := by
    obtain ⟨v, hv, hvx, hve⟩ := underObjects.exists_pointFibreProduct d
    obtain rfl : v = c := Subtype.ext (Prod.ext hvx (eq_of_slicePointEdge_eq hve))
    exact hv.1 hc
  have hXV : V.proj.app _ ((Hom.points s).app _ c.1.1) = X.proj.app _ c.1.1 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj s) (op ⦋0⦌)) _
  have hUV : ∀ {n} (z : U.points _⦋n⦌), V.proj.app _ ((Hom.points g).app _ z) = U.proj.app _ z :=
    fun z ↦ ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj g) _) z
  obtain ⟨u', bR, hu', hbR⟩ := (U.2 : leftFibrations U.proj).exists_edge_lift w
    ((d.map V.proj).ofEq (hUV w) hXV)
  obtain ⟨l, hl, -, ⟨t⟩⟩ := (V.2 : leftFibrations V.proj).exists_invertible_between_lifts d
    (bR.map (Hom.points g)) ((hUV bR.edge).trans hbR)
  obtain ⟨z, -, hzx, hzu, hzl⟩ := pathFibreProduct.exists_vertex_of_path
    (D := Discrete PUnit.{u + 2}) (Θ := SSet.const (X.proj.app _ c.1.1))
    (R := Discrete.mk PUnit.unit) (f := s.hom) (g := g.hom) (x := c.1.1) (w := u')
    (InfinityCat.const_app_vertex _ _).symm (hu'.trans (InfinityCat.const_app_vertex _ _).symm) l
    ((hl.trans (congrArg ((animatedAlgebras k).σ 0) hXV)).trans
      (InfinityCat.const_app_one _ _).symm)
  subst hzu
  obtain ⟨c', hc', -⟩ := underObjects.exists_isStronglyInitial_pointFibreProduct
    (pathFibreProduct.isStronglyInitial_ofEdge_snd s.hom g.hom X.2 U.2 V.2 (z := z) (bR := bR)
      (d := d.ofEq rfl (congrArg ((Hom.points s).app _) hzx.symm))
      (Edge.CompStruct.mk t.simplex t.d₂ (t.d₀.trans hzl.symm) t.d₁) (by
        have key : ∀ {x' : X.points _⦋0⦌} (h : c.1.1 = x'), IsStronglyInitial
            (underObjects.ofEdge (G := Hom.points s)
              (d.ofEq rfl (congrArg ((Hom.points s).app _) h))) := by
          intro x' h
          subst h
          exact hd
        exact key hzx.symm))
  exact ⟨c', hc'⟩

end DerivedGeometry.Prestack

end
