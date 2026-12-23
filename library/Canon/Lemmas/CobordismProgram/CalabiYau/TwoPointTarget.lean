import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.CobordismProgram.CalabiYau.TrivialLift
import Canon.Lemmas.HigherCat.CoherentIntoCodiscrete
import Canon.Lemmas.HigherCat.DualizableExamples

/-!
# Lifts in the contractible 2-category with two objects

In the constant diagram at the nerve of the groupoid with two isomorphic objects every space of
arrows is connected, so all 2-morphisms are invertible and every lift is the counit of an
adjunction.  A coherent theory there need not respect identities on the nose: there is a lift
whose value at the empty 1-manifold is a different point from the identity that ends a cut value.

## Main definitions

* `CobordismProgram.twoPointGamma`: the target.
* `CobordismProgram.twoPointLift E`: the lift.

## Main results

* `CobordismProgram.isCounitLift_twoPoint`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HigherCat HigherBord Bundle
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace CobordismProgram

/-- The contractible 2-category with two isomorphic objects. -/
abbrev twoPointGamma : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1) :=
  (Functor.const SegalGamma).obj
    (NUpleSimplicialSpace.const (1 + 1) (nerve (Codiscrete (ULift.{0} Bool))))

/-- A symmetric monoidal complete target. -/
theorem isSymmetricMonoidalComplete_twoPointGamma : IsSymmetricMonoidalComplete twoPointGamma :=
  isSymmetricMonoidalComplete_const_nerve_codiscrete (1 + 1)

/-- Joining two simplices along an interval. -/
def twoPointJoin (T : Type) :
    (nerve (Codiscrete T) ⊗ nerve (Codiscrete T)) ⊗ Δ[1] ⟶ nerve (Codiscrete T) where
  app q := ↾fun x => Codiscrete.functor fun j =>
    if (SSet.stdSimplex.objEquiv x.2).toOrderHom j = 0 then
      ((x.1.1 : ComposableArrows (Codiscrete T) q.unop.len).obj j).as
    else ((x.1.2 : ComposableArrows (Codiscrete T) q.unop.len).obj j).as
  naturality q q' f := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact CategoryTheory.Functor.ext (fun j => Codiscrete.ext rfl) fun _ _ _ => rfl

section Arrows

variable (a b : SimplexCategory)

/-- A level of the target in the direction of 2-morphisms, as a simplicial space. -/
abbrev twoPointLevel : SimplicialObject SSet.{0} :=
  (pairLevels (twoPointGamma.obj (1 : ℕ))).obj (op a)

/-- Any two points have at most one arrow. -/
theorem subsingleton_twoPointArrows (y z : ((twoPointLevel a) _⦋0⦌) _⦋0⦌) :
    Subsingleton (SSet.π₀ (mapSpace (twoPointLevel a) y z)) :=
  subsingleton_π₀_mapSpace_of_conv (twoPointLevel a) (fun _ => twoPointJoin (ULift.{0} Bool))
    (fun _ => rfl)
    (fun _ => NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
      CategoryTheory.Functor.ext (fun _ => Codiscrete.ext rfl) fun _ _ _ => rfl))
    (fun _ => NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
      CategoryTheory.Functor.ext (fun _ => Codiscrete.ext rfl) fun _ _ _ => rfl))
    (fun _ => NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
      CategoryTheory.Functor.ext (fun _ => Codiscrete.ext (ite_self _)) fun _ _ _ => rfl)) y z

variable {a}

/-- Any two arrows that meet compose to any arrow with their outer ends. -/
theorem isComposite_twoPoint (u v w : HoArrow (twoPointLevel a)) (h₁ : u.tgt = v.src)
    (h₂ : u.src = w.src) (h₃ : v.tgt = w.tgt) : HoArrow.IsComposite u v w := by
  obtain ⟨x, y, u⟩ := u
  obtain ⟨y', z, v⟩ := v
  obtain ⟨x', z', w⟩ := w
  obtain rfl : y = y' := h₁
  obtain rfl : x = x' := h₂
  obtain rfl : z = z' := h₃
  obtain ⟨t⟩ := nonempty_compSpace_of_conv (twoPointLevel a)
    (fun _ => twoPointJoin (ULift.{0} Bool))
    (fun _ => NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
      CategoryTheory.Functor.ext (fun _ => Codiscrete.ext rfl) fun _ _ _ => rfl))
    (fun _ => NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
      CategoryTheory.Functor.ext (fun _ => Codiscrete.ext rfl) fun _ _ _ => rfl)) x y z
  exact ⟨x, y, z, u, v, w, ⟨t, (subsingleton_twoPointArrows a x y).elim _ _,
    (subsingleton_twoPointArrows a y z).elim _ _, (subsingleton_twoPointArrows a x z).elim _ _⟩,
    rfl, rfl, rfl⟩

/-- The arrow between two points. -/
theorem exists_twoPointArrow (y z : ((twoPointLevel a) _⦋0⦌) _⦋0⦌) :
    ∃ u : HoArrow (twoPointLevel a), u.src = y ∧ u.tgt = z := by
  obtain ⟨t⟩ := nonempty_compSpace_of_conv (twoPointLevel a)
    (fun _ => twoPointJoin (ULift.{0} Bool))
    (fun _ => NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
      CategoryTheory.Functor.ext (fun _ => Codiscrete.ext rfl) fun _ _ _ => rfl))
    (fun _ => NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
      CategoryTheory.Functor.ext (fun _ => Codiscrete.ext rfl) fun _ _ _ => rfl)) y z z
  exact ⟨⟨y, z, SSet.π₀.mk ((compSpace.composite _ y z z).app _ t)⟩, rfl, rfl⟩

/-- Every arrow is invertible. -/
theorem isIso_twoPoint (u : HoArrow (twoPointLevel a)) : u.IsIso := by
  obtain ⟨v, hs, ht⟩ := exists_twoPointArrow u.tgt u.src
  exact ⟨⟨v, isComposite_twoPoint _ _ _ hs.symm (HoArrow.src_id _).symm
      (ht.trans (HoArrow.tgt_id _).symm)⟩,
    ⟨v, isComposite_twoPoint _ _ _ ht (hs.trans (HoArrow.src_id _).symm)
      (HoArrow.tgt_id _).symm⟩⟩

end Arrows

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

/-- **In this target every lift is a counit.** -/
theorem isCounitLift_twoPoint (hC : IsSymmetricMonoidalComplete twoPointGamma)
    (x : (circleLifts E twoPointGamma hC) _⦋0⦌) : IsCounitLift E twoPointGamma hC x := by
  intro k T hcut
  let Y := twoPointGamma.obj (1 : ℕ)
  let Ψ := (circleLifts.family E twoPointGamma hC).app _ x
  let t := cutValue E twoPointGamma hC x T
  let d := (Y.map (relabelHigh ⦋1⦌).op).app _
    ((coherentNat.evalAt (F := (Functor.const (Ends × UnitalArrowShape)).obj
        (roundDiscs E : SSet.{0}))
      (G := unitalCellIndex ⋙ Functor.uncurry.obj twoPointGamma) cTop k).app _ Ψ)
  have h₀ := cutPath_source E twoPointGamma hC x T
  have h₁ := circlePath_target E twoPointGamma hC x k T hcut.1
  have h₂ := discEdge_source E twoPointGamma k Ψ
  have hJ := congrArg ((Y.map (relabelLow ⦋1⦌).op).app (op ⦋0⦌)) h₁
  have hJ' := (yonedaEquiv_pathMap_comp _ _ _).trans (hJ.trans
    (yonedaEquiv_pathMap_comp _ _ _).symm)
  obtain ⟨u, hus, hut⟩ := exists_twoPointArrow
    ((((pairLevels Y).δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) t)
    (edgeSource (twoPointLevel ⦋1⦌) d)
  obtain ⟨v, hvs, hvt⟩ := exists_twoPointArrow
    ((((pairLevels Y).δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) t)
    (edgeTarget (twoPointLevel ⦋1⦌) d)
  obtain ⟨q, hqs, hqt⟩ := exists_twoPointArrow (edgeTarget (twoPointLevel ⦋1⦌) d)
    (edgeOf (pairLevels Y) t 2 2)
  obtain ⟨e, hes, het⟩ := exists_twoPointArrow
    ((((pairLevels Y).δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) t) (edgeOf (pairLevels Y) t 2 2)
  refine ⟨v, q, e, ⟨hcut, u, ?_, ?_⟩, isIso_twoPoint q,
    isComposite_twoPoint _ _ _ (hvt.trans hqs.symm) (hvs.trans hes.symm) (hqt.trans het.symm), ?_⟩
  · exact isComposite_twoPoint _ _ _ (hut.trans h₂) (hus.trans h₀) hJ'
  · exact isComposite_twoPoint _ _ _ hut (hus.trans hvs.symm) hvt.symm
  let c : Y.Obj := unitCell twoPointGamma
    (nerveEquiv.symm (Codiscrete.mk (ULift.up false))) (1 : ℕ) (op (zeroIndex (1 + 1)))
  obtain ⟨W, hWs, hWt⟩ := exists_twoPointArrow
    ((((twoObjectsFst Y fun _ => c).app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (triangleOf (twoObjects Y fun _ => c)
        (degenerateSimplex (twoObjects Y fun _ => c) 4 (labelledObj Y c)) 0 1 2)) t
  obtain ⟨v', hv's, hv't⟩ := exists_twoPointArrow
    (W.map ((pairLevels Y).δ 1)).src (edgeOf (pairLevels Y) t 2 2)
  have hc := unitCounitCellOf_degenerateSimplex (labelledObj Y c)
  have hp : ∀ n, (((twoObjectsFst Y fun _ => c).app (op ⦋n⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (degenerateSimplex (twoObjects Y fun _ => c) n (labelledObj Y c)) =
        degenerateSimplex (pairLevels Y) n (objPoint Y c) := fun n =>
    (congrArg (fun t => (ConcreteCategory.hom ((t.app (op ⦋0⦌)).app (op ⦋0⦌))) (labelledObj Y c))
      ((twoObjectsFst Y fun _ => c).naturality (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op)).trans
      (congrArg (((pairLevels Y).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op).app (op ⦋0⦌)
        |>.app (op ⦋0⦌)) (labelledObj_fst Y c))
  refine ⟨het, fun _ => c, _, _, _, W, v', hc, isIso_twoPoint W, hWs, hWt, ?_, ?_⟩
  · refine isComposite_twoPoint _ _ _ ?_ hv's.symm (het.trans hv't.symm)
    exact (HoArrow.tgt_map _ _).trans ((congrArg _ hWt).trans hes.symm)
  · refine isComposite_twoPoint _ _ _ ?_ ?_ ?_
    · rw [HoArrow.src_map, HoArrow.tgt_map, hWs, HoArrow.tgt_id]
      rw [triangleOf_degenerateSimplex, hp 2, hp 1]
      exact (map_degenerateSimplex (pairLevels Y) _ (objPoint Y c)).symm
    · rw [hv's, HoArrow.src_map, HoArrow.src_map, hWs, HoArrow.src_id]
      rw [triangleOf_degenerateSimplex, hp 2, hp 1]
      exact (map_degenerateSimplex (pairLevels Y) _ (objPoint Y c)).symm
    · exact (HoArrow.tgt_map _ _).trans ((congrArg _ hWt).trans hv't.symm)

/-- The values of the test lift on one-dimensional bordisms: only pairs of composable 1-morphisms
go to the second point. -/
def twoPointMark (d : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ) : ULift.{0} Bool :=
  ULift.up (decide ((d.2.unop 0).len = 2))

/-- The one-dimensional theory of the test lift. -/
def twoPointTheory :
    (symmMonoidalFun (oneDimensional E) (twoPointGamma ⋙ truncation 1 1)).core _⦋0⦌ :=
  ⟨codiscreteFamily (objectsDiagram (oneDimensional E)) (fun d _ => twoPointMark d),
    codiscreteFamily_isCoherent _ _⟩

/-- The family of the test lift: the first point on every face. -/
def twoPointFaces : (Functor.const (Ends × UnitalArrowShape)).obj (roundDiscs E : SSet.{0}) ⟶
    unitalCellIndex ⋙ Functor.uncurry.obj twoPointGamma where
  app _ := SSet.const (nerveEquiv.symm (Codiscrete.mk (ULift.up false)) :
    (nerve (Codiscrete (ULift.{0} Bool))) _⦋0⦌)
  naturality _ _ _ := rfl

/-- The shape of a 1-morphism has no pair of composable arrows. -/
theorem twoPointMark_unitalArrowIndex (w : UnitalArrowShape) :
    twoPointMark (unitalArrowIndex.obj w) = ULift.up false := by
  obtain ⟨⟨g, a⟩, hw⟩ := w
  rcases a with _ | v <;> rfl

/-- On the two horizontal edges the two agree. -/
theorem cellFace_twoPointFaces (j : Fin 2) :
    (cellFace E twoPointGamma j).app _ (coherentNat.ofNatTrans (twoPointFaces E)) =
      (theoryFace E twoPointGamma j).app _ (twoPointTheory E) := by
  refine Subtype.ext (funext fun n => funext fun σ => ?_)
  refine NatTrans.ext (funext fun q => ConcreteCategory.hom_ext _ _ fun a => ?_)
  refine CategoryTheory.Functor.ext (fun i => Codiscrete.ext ?_) fun _ _ _ => rfl
  show ULift.up false = twoPointMark _
  exact (twoPointMark_unitalArrowIndex _).symm

/-- The test lift. -/
def twoPointLift (hC : IsSymmetricMonoidalComplete twoPointGamma) :
    (circleLifts E twoPointGamma hC) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift
    (SSet.yonedaEquiv.symm (coherentNat.ofNatTrans (twoPointFaces E)))
    (SSet.yonedaEquiv.symm (twoPointTheory E))
    (by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact Prod.ext (cellFace_twoPointFaces E 0) (cellFace_twoPointFaces E 1)))

/-- The family of the test lift. -/
theorem family_twoPointLift (hC : IsSymmetricMonoidalComplete twoPointGamma) :
    (circleLifts.family E twoPointGamma hC).app _ (twoPointLift E hC) =
      coherentNat.ofNatTrans (twoPointFaces E) :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ _)).trans (Equiv.apply_symm_apply _ _))

/-- The theory of the test lift. -/
theorem theory_twoPointLift (hC : IsSymmetricMonoidalComplete twoPointGamma) :
    (circleLifts.theory E twoPointGamma hC).app _ (twoPointLift E hC) = twoPointTheory E :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (pullback.lift_snd _ _ _)).trans (Equiv.apply_symm_apply _ _))

/-- A value of the test lift on a cut disc ends at the other point than the identity at the end
of the cut: it is a counit only after an identification. -/
theorem twoPointLift_tgt_ne (hC : IsSymmetricMonoidalComplete twoPointGamma)
    {k : (roundDiscs E : SSet.{0}) _⦋0⦌}
    {T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌}
    {v : HoArrow (pairLevels (twoPointGamma.obj (1 : ℕ)) _⦋1⦌)}
    (hv : IsCutDiscValue E twoPointGamma hC (twoPointLift E hC) k T v) :
    v.tgt ≠ edgeOf (pairLevels (twoPointGamma.obj (1 : ℕ)))
      (cutValue E twoPointGamma hC (twoPointLift E hC) T) 2 2 := by
  obtain ⟨-, u, -, hc⟩ := hv
  intro h
  have he := hc.endpoints.2.2.symm.trans h
  change edgeTarget _ _ = _ at he
  unfold cutValue at he
  rw [theory_twoPointLift, family_twoPointLift, coherentNat.evalAt_ofNatTrans] at he
  exact Bool.false_ne_true
    (congrArg ULift.down (congrArg (fun p => (p.obj 0).as) he :))

end CobordismProgram
