import Canon.Bridge.Proofs.FactorizationHomology.Agree.Balls

/-!
# The sections of a symmetric monoidal map on families of pieces

A symmetric monoidal map from families of pieces to a symmetric monoidal infinity-category gives,
through a lift to the simplices with slice sections, an algebra over little discs and, for every
framed submanifold, a section over discs and open subsets that restricts to this algebra and
inverts the inert maps of open subsets.

## Main definitions

* `Canon.LittleDiscs.algebraOfLift`, `Canon.DiscsAndOpens.sectionOfFrOpLift`.

## Main results

* `Canon.DiscsAndOpens.sectionOfFrOpLift_inclDiscs`
* `Canon.DiscsAndOpens.isEquivalenceEdge_sectionOfFrOpLift_ofOpens`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat InfinityCat.Rectification
open FactorizationHomology (FrFam FrOp Piece Emb1)

noncomputable section

namespace Canon

variable {n : ℕ} {V : SSet.{u}} {q : V ⟶ InfinityCat.NFin.{u}} {F : FrOp.{u} n ⟶ V}
  {Fl : FrOp.{u} n ⟶ elements q}

/-- A lift composed with a map over pointed finite sets lies over pointed finite sets. -/
theorem lift_comp_base (hF : IsSymMonFunctor (FrOp.proj n) q F)
    (hl : Fl ≫ elementsToTotal q = F) {X : SSet.{0}} {b : X ⟶ CategoryTheory.nerve SegalGamma}
    {j : SSet.uliftFunctor.{u, 0}.obj X ⟶ FrOp.{u} n}
    (hj : j ≫ FrOp.proj n = SSet.uliftFunctor.map b ≫ segalNerve) :
    (j ≫ Fl) ≫ elementsBase q = SSet.uliftFunctor.map b ≫ segalNerve := by
  exact (Category.assoc _ _ _).trans
    ((congrArg (j ≫ ·) ((lift_elementsBase hl).trans hF.1)).trans hj)

/-- The value of a lift composed with a map is the value of the map. -/
theorem lift_comp_total (hl : Fl ≫ elementsToTotal q = F) {X : SSet.{u}} (j : X ⟶ FrOp.{u} n) :
    (j ≫ Fl) ≫ elementsToTotal q = j ≫ F := by
  rw [Category.assoc, hl]

/-- A symmetric monoidal map sends exact morphisms to coCartesian edges. -/
theorem isCoCartesianEdge_of_isExact (hF : IsSymMonFunctor (FrOp.proj n) q F) (X Y : FrFam.{u} n)
    (f : X ⟶ Y) (hf : FrFam.Hom.IsExact f) :
    IsCoCartesianEdge q (F.app _ ((FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) :=
  hF.2 _ (FactorizationHomology.FrOp.isCoCartesianEdge_of_isExact hf)

namespace LittleDiscs

/-- The algebra over little discs of a symmetric monoidal map on families of pieces. -/
def algebraOfLift (hq : IsSymmetricMonoidal q) (hF : IsSymMonFunctor (FrOp.proj n) q F)
    (hl : Fl ≫ elementsToTotal q = F) :
    DiscAlgebra n (InfinityCat.Rectification.symmetricMonoidal hq) where
  toSection := sectionOfLift (toGamma n) (upToFrOp.{u} n ≫ Fl)
    (lift_comp_base hF hl (upToFrOp_proj n))
  inert e he := (isEquivalenceEdge_sectionOfLift_iff hq
    (lift_comp_base hF hl (upToFrOp_proj n)) e).2 (by
      rw [lift_comp_total hl]
      exact isCoCartesianEdge_upToFrOp hq.isCoCartesianFibration.1 F
        (isCoCartesianEdge_of_isExact hF) e he)

end LittleDiscs

namespace OpenTuple

variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : FramedSubmanifold n E} (L : E →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ)) (hL : Function.Injective L)

/-- A map of tuples over an inert map that keeps the members gives an exact morphism. -/
theorem isExact_pieceHom {U W : OpenTuple M.carrier} (φ : U ⟶ W) (hφ : SegalGamma.IsInert φ.1)
    (h : ∀ i j, φ.1.toFun i = some j → U.member i = W.member j) :
    FrFam.Hom.IsExact (pieceHom.{u} L hL φ) := by
  intro j
  obtain ⟨i₀, hi₀, -⟩ := hφ j
  have hidx : ∀ i, FrFam.Hom.index (pieceHom.{u} L hL φ) i = φ.1.toFun i :=
    congrFun (index_pieceHom.{u} L hL φ)
  have key : ∀ {A B : TopologicalSpace.Opens M.carrier} (hAB : A ≤ B), A = B →
      (M.openPieceIncl L hL hAB).HasSmoothInverse ∧
        ∀ q, ∃ p, (M.openPieceIncl L hL hAB).map p = q := by
    rintro A _ hAB rfl
    have e : M.openPieceIncl L hL hAB = Emb1.id _ :=
      Emb1.ext (ContinuousMap.ext fun _ ↦ rfl) rfl
    rw [e]
    exact ⟨Emb1.hasSmoothInverse_id _, fun q ↦ ⟨q, rfl⟩⟩
  have hemb : ∀ i : {i // FrFam.Hom.index (pieceHom.{u} L hL φ) i = some j},
      FrFam.Hom.emb (pieceHom.{u} L hL φ) i.2 =
        M.openPieceIncl L hL (φ.2.1 i.1 j ((hidx i.1).symm.trans i.2)) := fun i ↦
    FrFam.Hom.emb_eq (pieceHom.{u} L hL φ)
      (pieceSlot_of_some.{u} L hL φ ((hidx i.1).symm.trans i.2))
  exact
    { disjoint := FrFam.Hom.disjoint_emb _
      exists_map_eq := fun q ↦ by
        obtain ⟨p, hp⟩ := (key (φ.2.1 i₀ j hi₀) (h i₀ j hi₀)).2 q
        exact ⟨⟨i₀, (hidx i₀).trans hi₀⟩, p, by rw [hemb]; exact hp⟩
      hasSmoothInverse := fun i ↦ by
        rw [hemb]
        exact (key _ (h i.1 j ((hidx i.1).symm.trans i.2))).1 }

end OpenTuple

namespace DiscsAndOpens

variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : FramedSubmanifold n E) (L : E →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ)) (hL : Function.Injective L)

/-- The section over discs and open subsets of a symmetric monoidal map on families of pieces. -/
def sectionOfFrOpLift (hF : IsSymMonFunctor (FrOp.proj n) q F)
    (hl : Fl ≫ elementsToTotal q = F) :
    NerveSection (toGamma M).toNerve (InfinityCat.FinPtd.ofSegal.{u} ⋙ straighten q) :=
  sectionOfLift (toGamma M).toNerve (upToFrOp.{u} M L hL ≫ Fl)
    (lift_comp_base hF hl (upToFrOp_proj M L hL))

/-- On discs the section is the algebra. -/
theorem sectionOfFrOpLift_inclDiscs (hq : IsSymmetricMonoidal q)
    (hF : IsSymMonFunctor (FrOp.proj n) q F) (hl : Fl ≫ elementsToTotal q = F)
    {m : SimplexCategoryᵒᵖ} (σ : (LittleDiscs.nerve n).obj m) :
    (sectionOfFrOpLift M L hL hF hl).app ((inclDiscs M).app m σ) =
      (LittleDiscs.algebraOfLift hq hF hl).toSection.app σ :=
  rfl

/-- The section inverts the inert maps of open subsets that keep the members. -/
theorem isEquivalenceEdge_sectionOfFrOpLift_ofOpens (hq : IsSymmetricMonoidal q)
    (hF : IsSymMonFunctor (FrOp.proj n) q F) (hl : Fl ≫ elementsToTotal q = F)
    (e : ComposableArrows (OpenTuple M.carrier) 1) (he : SegalGamma.IsInert e.hom.1)
    (h : ∀ i j, e.hom.1.toFun i = some j → e.left.member i = e.right.member j) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
      ((sectionOfFrOpLift M L hL hF hl).app (m := op ⦋1⦌) ((ofOpens M).ofNerve.app _ e))) := by
  refine (isEquivalenceEdge_sectionOfLift_iff hq (lift_comp_base hF hl (upToFrOp_proj M L hL))
    ((ofOpens M).ofNerve.app _ e)).2 ?_
  rw [lift_comp_total hl]
  show IsCoCartesianEdge q (F.app _ ((upToFrOp.{u} M L hL).app (op ⦋1⦌)
    (ULift.up ((ofOpens M).ofNerve.app _ e))))
  exact (congrArg (fun z ↦ IsCoCartesianEdge q (F.app _ z))
    ((upToFrOp_ofOpens M L hL (d := op ⦋1⦌) e).trans (congrArg ((FrOp.ofNerve n).app (op ⦋1⦌))
      (show e ⋙ OpenTuple.piecesFunctor.{u} M L hL =
        ComposableArrows.mk₁ (OpenTuple.pieceHom.{u} L hL e.hom) from
          ComposableArrows.ext₁ rfl rfl
            ((Category.id_comp _).trans (Category.comp_id _)).symm)))).mpr
    (isCoCartesianEdge_of_isExact hF _ _ _ (OpenTuple.isExact_pieceHom L hL e.hom he h))

end DiscsAndOpens

end Canon
