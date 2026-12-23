import Canon.Lemmas.ComplementaryLemmas.StableHull.Cells
import Canon.Lemmas.InfinityCat.Stable.BiCartesianCriterion
import Canon.Lemmas.InfinityCat.Stable.ConeConverse

/-!
# Filled marked simplicial sets are stable

If the cells of stable ∞-categories and their opposites have fillers in a marked simplicial set,
then it is a stable ∞-category. The marked points are zero objects in it, and the marked
squares are pushouts and pullbacks.

## Main results

* `ComplementaryLemmas.StableHull.IsFilled.isStableCategory`
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory Simplicial SSet
  InfinityCat

namespace ComplementaryLemmas.StableHull

namespace IsFilled

variable {X : Marked shape.{u}} (hX : IsFilled X)

include hX

/-- A filled marked simplicial set is an ∞-category. -/
theorem quasicategory : Quasicategory X.right where
  hornFilling' n i σ h₀ hn := by
    obtain ⟨l, hl⟩ := hX (.horn n i h₀ hn) (bareHom σ)
    exact ⟨l.right, (congrArg CommaMorphism.right hl).symm⟩

/-- A filled marked simplicial set has a marked point. -/
theorem exists_zero : ∃ (t : X.left) (v : Δ[0] ⟶ X.right), X.hom t = ⟨true, v⟩ := by
  obtain ⟨l, -⟩ := hX .zero (bareHom (Subcomplex.isInitialBot.to _))
  exact ⟨l.left PUnit.unit, l.right, (hom_left_apply l PUnit.unit).trans
    (congrArg (Sigma.mk true) (Category.id_comp _))⟩

/-- The marked points are initial objects. -/
theorem isStronglyInitial {t : X.left} {v : Δ[0] ⟶ X.right} (h : X.hom t = ⟨true, v⟩) :
    IsStronglyInitial (SSet.yonedaEquiv v) := fun n σ hσ => by
  obtain ⟨l, hl⟩ := hX (.initial n) (singleHom σ t (h.trans (congrArg (Sigma.mk true)
    (SSet.yonedaEquiv.injective (by
      rw [← hσ]
      exact ((SSet.yonedaEquiv_comp _ _).trans
        (congrArg (σ.app _) (Equiv.apply_symm_apply _ _))).symm)))))
  exact ⟨l.right, congrArg CommaMorphism.right hl⟩

/-- Every span extends to a marked square. -/
theorem exists_square (f : (squareSpan : SSet.{u}) ⟶ X.right) :
    ∃ (t : X.left) (s : Δ[1] ⊗ Δ[1] ⟶ X.right), X.hom t = ⟨false, s⟩ ∧ squareSpan.ι ≫ s = f := by
  obtain ⟨l, hl⟩ := hX .square (bareHom f)
  exact ⟨l.left PUnit.unit, l.right, (hom_left_apply l PUnit.unit).trans
    (congrArg (Sigma.mk false) (Category.id_comp _)), congrArg CommaMorphism.right hl⟩

/-- The marked squares are pushouts. -/
theorem isInitialExtension {t : X.left} {s : Δ[1] ⊗ Δ[1] ⟶ X.right} (h : X.hom t = ⟨false, s⟩) :
    IsInitialExtension squareSpan.ι s := by
  rw [isInitialExtension_iff_unionProd]
  intro n f hf
  obtain ⟨l, hl⟩ := hX (.pushout n) (singleHom f t (h.trans (congrArg (Sigma.mk false)
    (hf.symm.trans (Category.assoc _ _ _).symm))))
  exact ⟨l.right, congrArg CommaMorphism.right hl⟩

end IsFilled

/-- Two edges with one source form a span. -/
theorem exists_span {X : SSet.{u}} {x y v : X _⦋0⦌} (g : Edge x y) (a : Edge x v) :
    ∃ q : (squareSpan : SSet.{u}) ⟶ X, q.app _ spanUpperEdge = g.edge ∧
      q.app _ spanLowerVertex = v := by
  refine ⟨spanToHorn ≫ hornSpan g a, (congrArg ((hornSpan g a).app _)
    spanToHorn_spanUpperEdge).trans ?_, (congrArg ((hornSpan g a).app _)
    spanToHorn_spanLowerVertex).trans ?_⟩
  · rw [hornSpan, ← NatTrans.comp_app_apply, horn₂₀.isPushout.inl_desc]
    exact SSet.yonedaEquiv_symm_app_id _
  · rw [hornSpan, ← NatTrans.comp_app_apply, horn₂₀.isPushout.inr_desc]
    refine Eq.trans ?_ a.tgt_eq
    generalize a.edge = e
    obtain ⟨φ, rfl⟩ := SSet.yonedaEquiv.surjective e
    rw [Equiv.symm_apply_apply, δ_zero_yonedaEquiv]

namespace IsFilled

variable {X : Marked shape.{u}}

/-- The marked points are zero objects. -/
theorem isZeroVertex (hX : IsFilled X) (hX' : IsFilled (flip.obj X)) {t : X.left}
    {v : Δ[0] ⟶ X.right} (h : X.hom t = ⟨true, v⟩) :
    IsZeroVertex X.right (SSet.yonedaEquiv v) := by
  have := hX.quasicategory
  have := hX'.quasicategory
  have h' : (flip.obj X).hom t = ⟨true, reverseVertex v⟩ := congrArg reverse h
  have h₁ := (hX.isStronglyInitial h).isHomInitial
  have h₂ := (hX'.isStronglyInitial h').isHomInitial
  exact ⟨h₁, (isHomTerminal_iff_isHomInitial_op _ _).2
    ((congrArg (IsHomInitial X.right.op) (yonedaEquiv_reverseVertex v)).mp h₂)⟩

/-- The marked squares are pullbacks. -/
theorem isPullbackSquare [Quasicategory X.right] (hX' : IsFilled (flip.obj X)) {t : X.left}
    {s : Δ[1] ⊗ Δ[1] ⟶ X.right} (h : X.hom t = ⟨false, s⟩) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s) := by
  have : Quasicategory X.right.op := hX'.quasicategory
  have h' : (flip.obj X).hom t = ⟨false, opSquare s⟩ := congrArg reverse h
  exact (isPullbackSquare_iff_opSquare s).2 ((isPushoutSquare_iff_isInitialExtension _).2
    (hX'.isInitialExtension h'))

/-- Every edge is the upper edge of a marked square with zero lower left corner. -/
theorem exists_nullSquare [Quasicategory X.right] (hX : IsFilled X)
    (h₀ : ∃ o, IsZeroVertex X.right o) {x y : X.right _⦋0⦌} (g : Edge x y) :
    ∃ (t : X.left) (s : Δ[1] ⊗ Δ[1] ⟶ X.right),
      X.hom t = ⟨false, s⟩ ∧ s.app _ (unitSquareEdge 0 0 1 0).edge = g.edge ∧
        IsZeroVertex X.right (s.app _ (unitSquareVertex 0 1)) := by
  obtain ⟨o, ho⟩ := h₀
  obtain ⟨a⟩ := ((isStronglyFinal_iff_isHomTerminal o).2 ho.2).nonempty_edge x
  obtain ⟨q, hq₁, hq₂⟩ := exists_span g a
  obtain ⟨t, s, ht, rfl⟩ := hX.exists_square q
  exact ⟨t, s, ht, hq₁, hq₂ ▸ ho⟩

/-- **A filled marked simplicial set with filled opposite is stable.** -/
theorem isStableCategory (hX : IsFilled X) (hX' : IsFilled (flip.obj X)) :
    IsStableCategory X.right := by
  have := hX.quasicategory
  have : Quasicategory (flip.obj X).right := hX'.quasicategory
  obtain ⟨t, v, hv⟩ := hX.exists_zero
  have h₀ := hX.isZeroVertex hX' hv
  refine isStableCategory_of_biCartesian ⟨_, h₀⟩ (fun {x y} g => ?_) (fun {x y} f => ?_)
  · obtain ⟨t, s, ht, hs, hs₀⟩ := hX.exists_nullSquare ⟨_, h₀⟩ g
    refine ⟨s, hs₀, (isPushoutSquare_iff_isInitialExtension _).2 (hX.isInitialExtension ht),
      isPullbackSquare hX' ht, ?_⟩
    rw [hs]
    exact ⟨Edge.id _, ⟨Edge.InvStruct.invStructId _⟩⟩
  · obtain ⟨t, s', ht, hs, hs₀⟩ :=
      hX'.exists_nullSquare ⟨_, (isZeroVertex_op_iff _).2 h₀⟩ (opEdge f)
    rcases hx : X.hom t with ⟨_ | _, s⟩
    · obtain rfl : s' = opSquare s :=
        eq_of_heq (Sigma.mk.inj (ht.symm.trans (congrArg reverse hx))).2
      refine ⟨s, isZeroVertex_opSquare.1 hs₀,
        (isPushoutSquare_iff_isInitialExtension _).2 (hX.isInitialExtension hx),
        isPullbackSquare hX' hx, ?_⟩
      rw [opObjEquiv.symm.injective ((opSquare_app_upperEdge s).symm.trans hs)]
      exact ⟨Edge.id _, ⟨Edge.InvStruct.invStructId _⟩⟩
    · exact absurd (congrArg Sigma.fst (ht.symm.trans (congrArg reverse hx))) Bool.false_ne_true

end IsFilled

end ComplementaryLemmas.StableHull
