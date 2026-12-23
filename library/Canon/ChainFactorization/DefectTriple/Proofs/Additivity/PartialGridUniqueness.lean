import Canon.ChainFactorization.DefectTriple.Proofs.Additivity.GridExtension

/-!
# Algebras over little discs are determined by partial grids

Two algebras over little discs of positive dimension whose restrictions to partial grids are
equivalent are equivalent.

## Main results

* `Canon.DiscAlgebra.isEquivalentTo_of_partialGrid`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd)

universe u

namespace Canon

/-- A reversed simplex of a coherent nerve restricts along reversed maps. -/
theorem coherentNerve.reverse_map {C : Type} [EnrichedCategory SSet.{0} C]
    {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m')
    (σ : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m) :
    coherentNerve.reverse ((SimplicialNerve (ForgetEnrichment SSet.{0} C)).map g σ) =
      (SimplicialNerve (ForgetEnrichment SSet.{0} Cᵒᵖ)).map (SimplexCategory.rev.map g.unop).op
        (coherentNerve.reverse σ) := by
  have hg : SimplexCategory.rev.map (SimplexCategory.rev.map g.unop) = g.unop :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦
      (Fin.rev_rev _).trans (congrArg g.unop.toOrderHom (Fin.rev_rev i))))
  refine Eq.trans (congrArg coherentNerve.reverse ?_) (coherentNerve.reverse_unreverse _)
  refine Eq.trans ?_ (coherentNerve.unreverse_map _ _).symm
  exact (congrArg₂
    (fun φ w ↦ (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map (Quiver.Hom.op φ) w)
    hg (coherentNerve.unreverse_reverse σ)).symm

namespace NerveSection

variable {I : Type} [SmallCategory I] {X : SSet.{0}} {F : I ⥤ SSet.{u}}

/-- A section over a map is one over an equal map, with the same values. -/
theorem exists_app_heq {p q : X ⟶ nerve I} (e : p = q) (s : NerveSection p F) :
    ∃ t : NerveSection q F, ∀ {m : SimplexCategoryᵒᵖ} (x : X.obj m), t.app x ≍ s.app x := by
  subst e
  exact ⟨s, fun _ ↦ HEq.rfl⟩

/-- Edges with the same value over the same objects are inverted together. -/
theorem isEquivalenceEdge_of_heq {a b : I} (h : a = b) {v : (F.obj a) _⦋1⦌} {w : (F.obj b) _⦋1⦌}
    (e : v ≍ w) (hw : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' w)) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' v) := by
  subst h
  rw [eq_of_heq e]
  exact hw

end NerveSection

namespace PartialGrid

variable {n : ℕ}

variable (n) in
/-- The discs under the collage read backwards. -/
noncomputable def revToDiscs : revCollage n ⟶ LittleDiscs.nerve n where
  app m := ↾fun x ↦ coherentNerve.unreverse (SSet.opObjEquiv (X := (collage n : SSet.{0})) x).1.1
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun x ↦ by
    have hg : SimplexCategory.rev.map (SimplexCategory.rev.map g.unop) = g.unop :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦
        (Fin.rev_rev _).trans (congrArg g.unop.toOrderHom (Fin.rev_rev i))))
    have h := coherentNerve.unreverse_map (SimplexCategory.rev.map g.unop).op
      (SSet.opObjEquiv (X := (collage n : SSet.{0})) x).1.1
    rw [Quiver.Hom.unop_op, hg] at h
    refine Eq.trans ?_ h
    show coherentNerve.unreverse
      (SSet.opObjEquiv ((collage n : SSet.{0}).op.map g x)).1.1 = _
    rw [SSet.op_map, Equiv.apply_symm_apply]
    rfl

theorem revToDiscs_base : revToDiscs n ≫ LittleDiscs.toGamma n = revCollageBase n := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  let z := (SSet.opObjEquiv (X := (collage n : SSet.{0})) x).1.1
  have h := CoherentProjection.toNerve_reverse (LittleDiscs.projection n)
    (coherentNerve.unreverse z)
  rw [coherentNerve.reverse_unreverse] at h
  exact ((congrArg reverseChain h).trans (reverseChain_opChain _)).symm

theorem revToDiscs_revGridMap_app {m : SimplexCategoryᵒᵖ} (c : (nerve (PartialGrid n)).obj m) :
    (revToDiscs n).app m ((revGridMap n).app m c) =
      (PartialGrid.toLittleDiscs n).ofNerve.app m c := by
  show coherentNerve.unreverse (SSet.opObjEquiv (SSet.opObjEquiv.symm
    ((gridsIncl n).app m (opChain (c : ComposableArrows (PartialGrid n) m.unop.len))))).1.1 = _
  rw [Equiv.apply_symm_apply]
  refine (congrArg coherentNerve.unreverse ((PartialGrid.toLittleDiscs n).reverse_ofNerve
    (c : ComposableArrows (PartialGrid n) m.unop.len)).symm).trans ?_
  exact coherentNerve.unreverse_reverse _

theorem revGridMap_revToDiscs :
    revGridMap n ≫ revToDiscs n = (PartialGrid.toLittleDiscs n).ofNerve :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun c ↦ revToDiscs_revGridMap_app c

variable (n) in
/-- Little discs in the collage read backwards. -/
noncomputable def discsToRev : LittleDiscs.nerve n ⟶ revCollage n :=
    { app := fun m ↦ ↾fun σ ↦ SSet.opObjEquiv.symm
        ((discsIncl n).app m (coherentNerve.reverse σ))
      naturality := fun m m' g ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ by
        show SSet.opObjEquiv.symm ((discsIncl n).app m'
            (coherentNerve.reverse ((LittleDiscs.nerve n).map g σ))) =
          (collage n : SSet.{0}).op.map g (SSet.opObjEquiv.symm _)
        rw [SSet.op_map, Equiv.apply_symm_apply]
        refine congrArg SSet.opObjEquiv.symm ?_
        refine Eq.trans ?_ (NatTrans.naturality_apply (discsIncl n) _ _)
        exact congrArg ((discsIncl n).app m') (coherentNerve.reverse_map g σ) }

theorem revToDiscs_discsToRev_app {m : SimplexCategoryᵒᵖ} (x : (LittleDiscs.nerve n).obj m) :
    (revToDiscs n).app m ((discsToRev n).app m x) = x := by
  show coherentNerve.unreverse (SSet.opObjEquiv (SSet.opObjEquiv.symm
    ((discsIncl n).app m (coherentNerve.reverse x)))).1.1 = x
  rw [Equiv.apply_symm_apply]
  exact coherentNerve.unreverse_reverse x

theorem discsToRev_revToDiscs : discsToRev n ≫ revToDiscs n = 𝟙 _ :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ revToDiscs_discsToRev_app x

end PartialGrid

namespace DiscAlgebra

open PartialGrid

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}}

/-- An algebra over little discs is a section over the collage read backwards. -/
theorem exists_collageSection (D : DiscAlgebra n S) :
    ∃ s : NerveSection (revCollageBase n) S.diagram,
      (∀ {m : SimplexCategoryᵒᵖ} (x : (revCollage n).obj m),
        s.app x ≍ D.toSection.app ((revToDiscs n).app m x)) ∧
      ∀ e : (revCollage n) _⦋1⦌, SegalGamma.IsInert (NerveSection.chain (revCollageBase n) e).hom →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app e)) := by
  obtain ⟨s, hs⟩ := NerveSection.exists_app_heq revToDiscs_base (D.toSection.pullback (revToDiscs n))
  refine ⟨s, fun x ↦ hs x, fun e he ↦ ?_⟩
  have hc : NerveSection.chain (revCollageBase n) e =
      NerveSection.chain (LittleDiscs.toGamma n) ((revToDiscs n).app _ e) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (revToDiscs_base (n := n)) (op ⦋1⦌)) e).symm
  rw [hc] at he
  exact NerveSection.isEquivalenceEdge_of_heq
    (congrArg (fun c : ComposableArrows SegalGamma 1 ↦ c.right) hc) (hs e)
    (D.inert ((revToDiscs n).app _ e) he)

theorem heq_app_of_eq (E : DiscAlgebra n S) {m : SimplexCategoryᵒᵖ}
    {x y : (LittleDiscs.nerve n).obj m} (h : x = y) :
    E.toSection.app x ≍ E.toSection.app y := by
  subst h
  rfl

/-- Sections over the collage read backwards with the values of two algebras are equivalent when
their restrictions to partial grids are. -/
theorem isEquivalentTo_collage (hn : 1 ≤ n) (s s' : NerveSection (revCollageBase n) S.diagram)
    (hs : ∀ e : (revCollage n) _⦋1⦌,
      SegalGamma.IsInert (NerveSection.chain (revCollageBase n) e).hom →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app e)))
    (hs' : ∀ e : (revCollage n) _⦋1⦌,
      SegalGamma.IsInert (NerveSection.chain (revCollageBase n) e).hom →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s'.app e)))
    (h : (s.pullback (revGridMap n)).IsEquivalentTo (s'.pullback (revGridMap n)).app) :
    s.IsEquivalentTo s'.app := by
  have hF := fun X ↦ S.isQuasicategory X
  obtain ⟨t, hst, ht⟩ := exists_isEquivalentTo_of_grids hF s (s'.pullback (revGridMap n)) h
  have hts := NerveSection.IsEquivalentTo.symm hF hst
  refine NerveSection.IsEquivalentTo.trans hF (t := t) hst ?_
  exact isEquivalentTo_of_eq_on_grids hn t s' (fun c ↦ ht c)
    (fun e _ hi ↦ NerveSection.IsEquivalentTo.isEquivalenceEdge_app hF hts e (hs e hi))
    fun e _ hi ↦ hs' e hi

/-- **Algebras over little discs which agree on partial grids are equivalent.** -/
theorem isEquivalentTo_of_partialGrid (hn : 1 ≤ n) (D D' : DiscAlgebra n S)
    (h : (D.toSection.pullback (PartialGrid.toLittleDiscs n).ofNerve).IsEquivalentTo
      (D'.toSection.pullback (PartialGrid.toLittleDiscs n).ofNerve).app) :
    D.toSection.IsEquivalentTo D'.toSection.app := by
  obtain ⟨s, hs, hsleg⟩ := exists_collageSection D
  obtain ⟨s', hs', hsleg'⟩ := exists_collageSection D'
  have hbase : (PartialGrid.toLittleDiscs n).ofNerve ≫ LittleDiscs.toGamma n =
      revGridMap n ≫ revCollageBase n := by
    exact (congrArg (· ≫ LittleDiscs.toGamma n) revGridMap_revToDiscs).symm.trans
      ((Category.assoc _ _ _).trans (congrArg (revGridMap n ≫ ·) revToDiscs_base))
  have h' : (s.pullback (revGridMap n)).IsEquivalentTo (s'.pullback (revGridMap n)).app :=
    h.congr hbase
      (fun c ↦ (heq_app_of_eq D (revToDiscs_revGridMap_app c).symm).trans (hs _).symm)
      fun c ↦ (heq_app_of_eq D' (revToDiscs_revGridMap_app c).symm).trans (hs' _).symm
  have hall := (isEquivalentTo_collage hn s s' hsleg hsleg' h').pullback (discsToRev n)
  refine hall.congr ?_ (fun x ↦ (hs _).trans (heq_app_of_eq D (revToDiscs_discsToRev_app x)))
    fun x ↦ (hs' _).trans (heq_app_of_eq D' (revToDiscs_discsToRev_app x))
  exact (congrArg (discsToRev n ≫ ·) revToDiscs_base).symm.trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ LittleDiscs.toGamma n)
      discsToRev_revToDiscs).trans (Category.id_comp _)))

end DiscAlgebra

end Canon
