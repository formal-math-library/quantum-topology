/-
Framed theories of dimension three restricted to framed curves times a plane.
-/
import Canon.Bordism.Higher.PointEvaluation
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.Device.Arrows
import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.Lemmas.FusionFieldTheory.Stabilisation.TruncationPrecomp
import Canon.Lemmas.HigherCat.Strictification
import Canon.Lemmas.FurtherProofs.TVRT.NonBounding.StabilisedCircle

/-!
# The theory of curves of a framed theory of dimension three

Framed curves times a plane are framed bordisms of dimension three, so a framed theory of dimension
three restricts to a theory of framed curves with values in the truncation of its target to one
direction.  The restricted theory has the same value at the point.

## Main definitions

* `FurtherProofs.TVRT.curveTheory`: the restricted theory.

## Main results

* `FurtherProofs.TVRT.π₀_mk_evalAt_eq_map`: values at cells related by an operator up to a path.
* `FurtherProofs.TVRT.evalAt_curveTheory`: the values of the restricted theory.
* `FurtherProofs.TVRT.objClass_curveTheory`: its value at the point.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord
open FusionFieldTheory.Stabilise
open FusionFieldTheory.Dualizable (truncOne truncVertex truncLevel)

noncomputable section

namespace FurtherProofs.TVRT

/-- The values of a symmetric monoidal functor at two cells, one of which comes from the other by an
operator of levels up to a path, are related in the same way. -/
theorem π₀_mk_evalAt_eq_map {n : ℕ} {P A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (T : (symmMonoidalFun P A).Obj) {K K' : (Fin n → SimplexCategory)ᵒᵖ} (f : K ⟶ K')
    {q : ((P.obj (1 : ℕ)).obj K) _⦋0⦌} {q' : ((P.obj (1 : ℕ)).obj K') _⦋0⦌}
    (h : SSet.π₀.mk q' = SSet.π₀.mk (((P.obj (1 : ℕ)).map f).app (op ⦋0⦌) q)) :
    SSet.π₀.mk ((symmMonoidalFun.evalAt A K' q').app (op ⦋0⦌) T) =
      SSet.π₀.mk (((A.obj (1 : ℕ)).map f).app (op ⦋0⦌)
        ((symmMonoidalFun.evalAt A K q).app (op ⦋0⦌) T)) := by
  let R := symmMonoidalFun.resolution A
  let v := (symmMonoidalFun.evalAt A K q).app (op ⦋0⦌) T
  have h₁ : ((R.obj (1 : ℕ)).map f).app (op ⦋0⦌)
        ((((symmMonoidalFun.resolutionUnit A).app (1 : ℕ)).app K).app (op ⦋0⦌) v) =
      (((symmMonoidalFun.resolutionUnit A).app (1 : ℕ)).app K').app (op ⦋0⦌)
        (((A.obj (1 : ℕ)).map f).app (op ⦋0⦌) v) := by
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, NatTrans.naturality]
  have h₂ : ((R.obj (1 : ℕ)).map f).app (op ⦋0⦌)
        ((((symmMonoidalFun.strictify T).app (1 : ℕ)).app K).app (op ⦋0⦌) q) =
      (((symmMonoidalFun.strictify T).app (1 : ℕ)).app K').app (op ⦋0⦌)
        (((P.obj (1 : ℕ)).map f).app (op ⦋0⦌) q) := by
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, NatTrans.naturality]
  refine (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A
    (1 : ℕ) K').bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  exact (symmMonoidalFun.π₀_mk_strictify T (1 : ℕ) K' q').symm.trans
    ((Bridge.π₀_mk_app_eq _ h).trans ((congrArg SSet.π₀.mk h₂).symm.trans
      ((Bridge.π₀_mk_app_eq ((R.obj (1 : ℕ)).map f)
        (symmMonoidalFun.π₀_mk_strictify T (1 : ℕ) K q)).trans (congrArg SSet.π₀.mk h₁))))

/-- The value of a restricted functor at a cell. -/
theorem evalAt_truncationPrecomp {n : ℕ} {P : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    {P' A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)} (T : P ⟶ P' ⋙ truncation n 1)
    (Z : (symmMonoidalFun P' A).Obj) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (y : ((P.obj (1 : ℕ)).obj K) _⦋0⦌) :
    (symmMonoidalFun.evalAt (A ⋙ truncation n 1) K y).app (op ⦋0⦌)
        ((truncationPrecomp T A).app (op ⦋0⦌) Z) =
      (symmMonoidalFun.evalAt A ((appendZeroFunctor n 1).op.obj K)
        (((T.app (1 : ℕ)).app K).app _ y)).app (op ⦋0⦌) Z :=
  congrArg (fun t => t.app (op ⦋0⦌) Z) (truncationPrecomp_evalAt T A K y)

/-- The stabilised point has the graph of the point. -/
theorem stabiliseGraph_point (n : ℕ) :
    stabiliseGraph (appendSpeed n) ((PBordFrGamma.point n).1.2 0) =
      (PBordFrGamma.point (n + 1)).1.2 0 := by
  ext z
  have key : appendSpeed n (⟨PUnit.unit, WithLp.toLp 2 fun i => z.1.2.2 i.castSucc⟩,
      z.1.2.2 (Fin.last n)) = ⟨PUnit.unit, WithLp.toLp 2 z.1.2.2⟩ := by
    refine congrArg (Bundle.TotalSpace.mk PUnit.unit) ?_
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [euclideanSnoc]
  rw [mem_stabiliseGraph_iff, PBordFrGamma.mem_point_graph]
  constructor
  · rintro ⟨ht, e, he, he'⟩
    obtain ⟨h1, h2, h3, h4⟩ := (PBordFrGamma.mem_point_graph n _).1 he
    exact ⟨h1, Fin.lastCases ht h2, h3,
      he'.trans ((congrArg (fun e => appendSpeed n (e, _)) h4).trans key)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h2 (Fin.last n), ⟨PUnit.unit, WithLp.toLp 2 fun i => z.1.2.2 i.castSucc⟩,
      (PBordFrGamma.mem_point_graph n _).2 ⟨h1, fun i => h2 i.castSucc, h3, rfl⟩,
      h4.trans key.symm⟩

/-- The comparison of the levels of the objects is the identity in every direction. -/
instance : IsIso truncVertex :=
  (isIso_pi_iff _).2 fun j => match j with
    | ⟨0, _⟩ => inferInstanceAs (IsIso (𝟙 ⦋0⦌))
    | ⟨1, _⟩ => inferInstanceAs (IsIso (𝟙 ⦋0⦌))
    | ⟨2, _⟩ => inferInstanceAs (IsIso (𝟙 ⦋0⦌))

/-- Framed curves times a plane. -/
abbrev timesPlane (K : (Fin 1 → SimplexCategory)ᵒᵖ)
    (x : (((PBordFrGamma 1 1).obj (1 : ℕ)).obj K) _⦋0⦌) :
    (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op (truncLevel K.unop))) _⦋0⦌ :=
  (((stabiliseTruncated 2 2 (appendSpeed 2) (isStabilisingIso_appendSpeed 2)).app (1 : ℕ)).app
    _).app (op ⦋0⦌) ((((stabiliseTruncated 1 1 (appendSpeed 1)
      (isStabilisingIso_appendSpeed 1)).app (1 : ℕ)).app K).app (op ⦋0⦌) x)

/-- The framed point times a plane is the framed point. -/
theorem timesPlane_point :
    (((PBordFrGamma 3 3).obj (1 : ℕ)).map truncVertex.op).app (op ⦋0⦌)
      (timesPlane (op (zeroIndex 1)) (PBordFrGamma.point 1)) = PBordFrGamma.point 3 := by
  refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_))
  · fin_cases i <;> rfl
  · obtain rfl : β = 0 := Subsingleton.elim _ _
    exact (graph_map_of_isIso truncVertex.op _).trans
      ((graph_stabiliseTruncated (isStabilisingIso_appendSpeed 2) _ _).trans
        ((congrArg (stabiliseGraph (appendSpeed 2)) ((graph_stabiliseTruncated
          (isStabilisingIso_appendSpeed 1) _ _).trans (stabiliseGraph_point 1))).trans
            (stabiliseGraph_point 2)))

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (Z : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj)

/-- **The theory of curves** of a framed theory of dimension three: its restriction to the framed
curves times a plane. -/
def curveTheory : (symmMonoidalFun (PBordFrGamma 1 1) (truncOne A)).Obj :=
  (truncationPrecomp (stabiliseTruncated 1 1 (appendSpeed 1) (isStabilisingIso_appendSpeed 1))
    (A ⋙ truncation 2 1)).app (op ⦋0⦌)
      ((truncationPrecomp (stabiliseTruncated 2 2 (appendSpeed 2)
        (isStabilisingIso_appendSpeed 2)) A).app (op ⦋0⦌) Z)

/-- The value of the theory of curves at a curve is that of the theory at the curve times a
plane. -/
theorem evalAt_curveTheory (K : (Fin 1 → SimplexCategory)ᵒᵖ)
    (x : (((PBordFrGamma 1 1).obj (1 : ℕ)).obj K) _⦋0⦌) :
    (symmMonoidalFun.evalAt (truncOne A) K x).app (op ⦋0⦌) (curveTheory Z) =
      (symmMonoidalFun.evalAt A _ (timesPlane K x)).app (op ⦋0⦌) Z :=
  (evalAt_truncationPrecomp (stabiliseTruncated 1 1 (appendSpeed 1)
    (isStabilisingIso_appendSpeed 1)) (A := A ⋙ truncation 2 1) _ K x).trans
      (evalAt_truncationPrecomp (stabiliseTruncated 2 2 (appendSpeed 2)
        (isStabilisingIso_appendSpeed 2)) Z _ _)

/-- The theory of curves has the value of the theory at the point. -/
theorem objClass_curveTheory :
    SSet.π₀.mk (((A.obj (1 : ℕ)).map truncVertex.op).app (op ⦋0⦌)
        ((PBordFrGamma.evalPoint 1 (truncOne A)).app (op ⦋0⦌) (curveTheory Z))) =
      SSet.π₀.mk ((PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z) := by
  have h₃ : (PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z =
      (symmMonoidalFun.evalAt A (op (zeroIndex 3)) (PBordFrGamma.point 3)).app (op ⦋0⦌) Z :=
    congrArg (fun t => t.app (op ⦋0⦌) Z) (symmMonoidalFun.evalObj_eq A (PBordFrGamma.point 3))
  have h₁ : (PBordFrGamma.evalPoint 1 (truncOne A)).app (op ⦋0⦌) (curveTheory Z) =
      (symmMonoidalFun.evalAt (truncOne A) (op (zeroIndex 1)) (PBordFrGamma.point 1)).app (op ⦋0⦌)
        (curveTheory Z) :=
    congrArg (fun t => t.app (op ⦋0⦌) (curveTheory Z))
      (symmMonoidalFun.evalObj_eq (truncOne A) (PBordFrGamma.point 1))
  rw [h₃, h₁, evalAt_curveTheory]
  exact (π₀_mk_evalAt_eq_map Z truncVertex.op
    (congrArg SSet.π₀.mk timesPlane_point.symm)).symm

end FurtherProofs.TVRT
