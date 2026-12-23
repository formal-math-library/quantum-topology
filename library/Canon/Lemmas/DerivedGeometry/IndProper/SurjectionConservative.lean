import Canon.Lemmas.AlgebraicGeometry.SurjectivePoints
import Canon.Lemmas.DerivedGeometry.CoherentSheavesIso
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductSquares
import Canon.Lemmas.DerivedGeometry.IndProper.PointsDetect

/-!
# Pullback of crystals along surjections detects acyclicity

Let `α i : H i ⟶ G` be maps of functors of points over a field such that every element of `G` in
a field lifts along one of them over an extension of the field, and let the elements of `G` in
reduced algebras come from subalgebras of finite type.  For a prestack `X` over the de Rham
prestack of `G`, a sheaf on `X` is acyclic at all dg points as soon as its pullbacks to the base
changes along the de Rham maps of the `α i` are; so it is on fibre products over any prestack.
Jointly surjective families of schemes over a scheme locally of finite presentation are examples.

## Main results

* `DerivedGeometry.Prestack.forall_homologyVanishes_of_functorDeRham_baseChange`;
* `DerivedGeometry.Prestack.forall_homologyVanishes_of_pullback_mapLeft`: for fibre products.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
  ReducedPoints

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [Algebra ℚ k] {G : CommAlgCat.{u} k ⥤ Type u} {ι₀ : Type*}
  {H : ι₀ → CommAlgCat.{u} k ⥤ Type u} (α : ∀ i, H i ⟶ G)
  (hG : ∀ (A : CommAlgCat.{u} k) [IsReduced A] (b : G.obj A), ∃ (S : FGSubalgebra A)
    (c : G.obj (CommAlgCat.of k S.1)), G.map (CommAlgCat.ofHom S.1.val) c = b)
  (hα : ∀ (L : Type u) [Field L] [Algebra k L] (a : G.obj (CommAlgCat.of k L)),
    ∃ (i : ι₀) (L' : Type u) (_ : Field L') (_ : Algebra k L') (g : L →ₐ[k] L')
      (w : (H i).obj (CommAlgCat.of k L')), (α i).app _ w = G.map (CommAlgCat.ofHom g) a)

include hG hα

/-- **Pullback of crystals along surjections detects acyclicity.**  If every element of `G` in a
field lifts along some `α i` over an extension of the field, a sheaf on a prestack `X` over the
de Rham prestack of `G` is acyclic at all dg points when its pullbacks to strict base changes
along the de Rham maps of the `α i` are. -/
theorem forall_homologyVanishes_of_functorDeRham_baseChange {X : Prestack k}
    {X' : ι₀ → Prestack k} {π : X ⟶ (functorDeRham k).obj G}
    {π' : ∀ i, X' i ⟶ (functorDeRham k).obj (H i)} {v : ∀ i, X' i ⟶ X}
    (hv : ∀ i, IsPullback (Hom.points (π' i)) (Hom.points (v i))
      (Hom.points ((functorDeRham k).map (α i))) (Hom.points π))
    (F : (QCoh X : SSet.{u + 1}) _⦋0⦌)
    (hF : ∀ i x n a, ((valueTuple (X' i) ((underlyingPullback (v i)).app _ F) x).obj
      a).toDGModule.HomologyVanishes n)
    (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌) (n : ℤ) (a) :
    ((valueTuple X F y).obj a).toDGModule.HomologyVanishes n := by
  refine forall_homologyVanishes_of_fieldPoints hG π F (fun L _ _ z => ?_) y n a
  obtain ⟨i, L', _, _, g, w, hw⟩ := hα L z
  refine ⟨L', inferInstance, inferInstance, g, fun R ι p _ hb m b => ?_⟩
  rw [← hw, ← NatTrans.naturality_apply] at hb
  let q : ((functorDeRham k).obj (H i)).points _⦋0⦌ :=
    ⟨(nerveEquiv.symm ((H i).elementsMk _ ((H i).map ι w)), (toAnimated k).app _ p.1.2), by
      refine Eq.trans ?_ (pointsProjection_pointUnder π p)
      rw [hb]
      exact ComposableArrows.ext₀ rfl⟩
  have hp := ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj π) (op ⦋0⦌)) p.1.1
  have hq : (Hom.points ((functorDeRham k).map (α i))).app _ q = (Hom.points π).app _ p.1.1 :=
    Subtype.ext (Prod.ext ((ComposableArrows.ext₀ rfl).trans hb.symm) (hp.trans p.2).symm)
  let l := (hv i).lift (SSet.const (X := Δ[0]) q) (SSet.const (X := Δ[0]) p.1.1)
    (by rw [SSet.const_comp, SSet.const_comp, hq])
  have hl : (Hom.points (v i)).app _ (l.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)) = p.1.1 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app ((hv i).lift_snd _ _ _) (op ⦋0⦌))
      (SSet.stdSimplex.obj₀Equiv.symm 0)).trans (const_app_vertex _ _)
  let x' : (dgPoints (X' i) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(l.app _ (SSet.stdSimplex.obj₀Equiv.symm 0), p.1.2), by
      change (X' i).proj.app _ (l.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)) =
        (toAnimated k).app _ p.1.2
      rw [← Hom.points_proj (v i), NatTrans.comp_app_apply, hl]
      exact p.2⟩
  have hx' : (dgPointsMap (v i)).app _ x' = p := Subtype.ext (Prod.ext hl rfl)
  have h := hF i x' m
  rw [valueTuple_pullback, hx'] at h
  exact h b

/-- **Pullback to fibre products of crystals along surjections detects acyclicity**: over any
map `t` to the target of a map out of the de Rham prestack of `G`. -/
theorem forall_homologyVanishes_of_pullback_mapLeft {V S : Prestack k}
    (h : (functorDeRham k).obj G ⟶ V) (t : S ⟶ V)
    (F : (QCoh (fibreProduct h t) : SSet.{u + 1}) _⦋0⦌)
    (hF : ∀ i x n a, ((valueTuple _ ((underlyingPullback
      (fibreProduct.mapLeft (g := t) ((functorDeRham k).map (α i)) rfl :
        fibreProduct ((functorDeRham k).map (α i) ≫ h) t ⟶ fibreProduct h t)).app _ F) x).obj
      a).toDGModule.HomologyVanishes n)
    (y : (dgPoints (fibreProduct h t) : SSet.{u + 1}) _⦋0⦌) (n : ℤ) (a) :
    ((valueTuple _ F y).obj a).toDGModule.HomologyVanishes n :=
  forall_homologyVanishes_of_functorDeRham_baseChange α hG hα
    (fun i => fibreProduct.isPullback_fst_mapLeft ((functorDeRham k).map (α i)) h t) F hF y n a

end DerivedGeometry.Prestack

end
