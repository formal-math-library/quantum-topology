import Canon.Bridge.Proofs.HigherCat.Duals.CellAdjoints
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.CurvePaths
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.DualsPlane

/-!
# Curves in the plane of duals

An algebra with all indices zero gives, along a curve in the first direction with tags into
`⟨a⟩`, a point of the plane of duals at `(a, b)`. Simplicial operators of either direction carry
these points to those of the restricted and pushed curves, exactly.

## Main definitions and results

* `HigherCat.Bridge.planeVertex`, `HigherCat.Bridge.map_planeVertex`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

variable (S : Canon.SymmetricMonoidalQuasicategory.{u}) {n : ℕ}

/-- The index with first entry `b` and all later entries zero. -/
abbrev planeIndex (n : ℕ) (b : SimplexCategory) : Canon.MultiSimplex (n + 1) :=
  (sliceFunctor 0 (zeroIndex (n + 1))).obj b

/-- The plane of duals of the Morita diagram. -/
noncomputable abbrev moritaPlane (n : ℕ) : SimplicialObject (SimplicialObject SSet.{u}) :=
  deloopingPlane (ofGammaSpace (S.moritaGamma n))

/-- The algebras with all indices zero. -/
abbrev ZeroAlgebra (n : ℕ) : Type u :=
  ((S.moritaGamma n).obj (Canon.SegalGamma.mk 1, op (planeIndex n ⦋0⦌))) _⦋0⦌

/-- Only the first index of the plane can be positive. -/
theorem len_planeIndex_le {b : SimplexCategory} (hb : b.len ≤ 1) (i : Fin (n + 1)) :
    (planeIndex n b i).len ≤ 1 := by
  induction i using Fin.cases with
  | zero => exact hb
  | succ l => exact Nat.zero_le _

variable (hn : 1 ≤ n)

/-- The first direction. -/
abbrev planeDirection : Fin n := ⟨0, hn⟩

/-- The curves with tags into `⟨a⟩` over `[b]`. -/
abbrev PlaneCurve (a : ℕ) (b : SimplexCategory) :=
  Canon.Planar.Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj (SegalGamma.ofSimplex.obj (op ⦋a⦌)))
    b

/-- The projection of an index of the plane to the zero index. -/
abbrev planeConst (n : ℕ) (b : SimplexCategory) : planeIndex n b ⟶ planeIndex n ⦋0⦌ :=
  (sliceFunctor 0 (zeroIndex (n + 1))).map (SimplexCategory.const b ⦋0⦌ 0)

variable (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn n)) {S} {a a' : ℕ}
  {b b' : SimplexCategory}

/-- The family of a curve on an algebra with all indices zero. -/
noncomputable def planeFamily (C : PlaneCurve a b) (hC : C.IsValid) (f : ZeroAlgebra S n) :=
  Canon.Planar.curveFamily C hC (planeConst n b) (planeDirection hn) (𝟙 b) f

/-- The point of the plane of a curve whose family is composite. -/
noncomputable def planeVertex (C : PlaneCurve a b) (hC : C.IsValid) (f : ZeroAlgebra S n)
    (h : (planeFamily hn C hC f).IsRelativeTensorComposite) :
    (((moritaPlane S n) _⦋a⦌).obj (op b)) _⦋0⦌ :=
  Canon.Planar.curveCell C hC (planeConst n b) (planeDirection hn) (𝟙 b) hgood f h

/-- At an index at most one the family of a curve is composite. -/
theorem isComposite_planeFamily (C : PlaneCurve a b) (hC : C.IsValid) (f : ZeroAlgebra S n)
    (hb : b.len ≤ 1) : (planeFamily hn C hC f).IsRelativeTensorComposite :=
  Canon.Planar.isRelativeTensorComposite_curveFamily C hC _ _ _ f fun _ => len_planeIndex_le hb _

variable {C : PlaneCurve a b} {hC : C.IsValid} {D : PlaneCurve a' b'} {hD : D.IsValid}
  {f : ZeroAlgebra S n}

/-- Operators of both directions carry the point of a curve to that of the restricted and pushed
curve. -/
theorem map_planeVertex (θ : ⦋a'⦌ ⟶ ⦋a⦌) (g : b' ⟶ b)
    (R : Canon.Planar.Curve.Restricts D C g (𝟙 _) (Canon.SegalGamma.ofSimplexHom θ))
    {h : (planeFamily hn C hC f).IsRelativeTensorComposite}
    {h' : (planeFamily hn D hD f).IsRelativeTensorComposite} :
    ((((moritaPlane S n).map θ.op).app (op b')).app (op ⦋0⦌))
        ((((moritaPlane S n) _⦋a⦌).map g.op).app (op ⦋0⦌) (planeVertex hn hgood C hC f h)) =
      planeVertex hn hgood D hD f h' := by
  have key := Canon.Planar.curveSection_transport hC hD R (𝟙 _) (planeConst n b)
    (planeDirection hn) (𝟙 b) ((sliceFunctor 0 (zeroIndex (n + 1))).map g) (𝟙 b')
    ((Category.id_comp g).trans (Category.comp_id _).symm) rfl f.1
  rw [CategoryTheory.Functor.map_id, Canon.NerveSection.transport_id] at key
  have hr : (sliceFunctor 0 (zeroIndex (n + 1))).map g ≫ planeConst n b ≫ 𝟙 _ =
      planeConst n b' := by
    rw [Category.comp_id, ← Functor.map_comp]
    rfl
  rw [hr] at key
  refine Subtype.ext (Eq.trans ?_ key)
  refine (Canon.NerveSection.transport_transport _ _ _ _ _ _ _).trans ?_
  refine congr (congr (congrArg _ ?_) ?_) ?_
  · rw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact congrArg _ (toCanonGamma_map_ofSimplex θ.op)
  · exact Category.id_comp _
  · exact Category.comp_id _

end HigherCat.Bridge
