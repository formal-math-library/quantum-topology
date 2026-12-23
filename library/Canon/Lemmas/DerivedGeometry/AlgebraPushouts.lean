import Canon.Lemmas.DerivedGeometry.BaseChange.SemifreePushoutSquare
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.QCohTensorColimits
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Finite
import Canon.Lemmas.InfinityCat.StrictSquareLegs

/-!
# Pushouts of animated algebras

A map of semifree dg algebras is a cell extension followed by an invertible map, and two cell
extensions of one algebra have a pushout in the infinity-category of dg algebras, so that category
has all pushouts.  So does every infinity-category it is equivalent to, in particular that of
animated algebras.

## Main results

* `InfinityCat.IsEquivalence.hasColimitsOfShape`: colimits of a shape pass along equivalences.
* `DerivedGeometry.hasPushouts_dgAlgebra`: pushouts of dg algebras.
* `DerivedGeometry.hasPushouts_animatedAlgebras`: pushouts of animated algebras.
-/

universe u

open CategoryTheory Simplicial CoherentNerve SSet InfinityCat MonoidalCategory Limits Opposite

namespace InfinityCat

/-- An infinity-category equivalent to one with colimits of a shape has them too. -/
theorem IsEquivalence.hasColimitsOfShape {K X Y : SSet.{u}} {F : X ⟶ Y} (hF : IsEquivalence F)
    (hX : HasColimitsOfShape K X) : HasColimitsOfShape K Y := by
  have := hF.1
  have := hF.2.1
  obtain ⟨-, -, G, -, hG⟩ := id hF
  intro p
  obtain ⟨h, x, hp, hh⟩ := hX (p ≫ G)
  obtain ⟨hx, -⟩ := id hh
  have hpp : AreNaturallyEquivalent (ι₀ ≫ h ≫ F) p := by
    have := hG.comp_left p
    rwa [← Category.assoc, ← hp, Category.assoc, Category.comp_id] at this
  obtain ⟨h', x', hp', hh', -⟩ :=
    ((hF.isColimitCocone_comp_iff hx).2 hh).exists_of_areNaturallyEquivalent hpp
  exact ⟨h', x', hp', hh'⟩

end InfinityCat

namespace DerivedGeometry

attribute [local instance 2000] Preorder.smallCategory

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- A span of maps of semifree algebras is naturally equivalent to that of two cell extensions. -/
theorem exists_cellExtensions {R B T : (semifreeAlgebras k).Obj} (φ : R.1 ⟶ B.1) (ψ : R.1 ⟶ T.1)
    {q : (squareSpan.{u + 1} : SSet.{u + 1}) ⟶ DGAlgebra k}
    (hφ : q.app _ spanEdge₁ = (algebraEdge φ).edge)
    (hψ : q.app _ spanEdge₂ = (algebraEdge ψ).edge) :
    ∃ E F : CellExtension R.1,
      AreNaturallyEquivalent (squareSpan.ι ≫ strictSquare (semifreePushoutSquare E F)) q := by
  obtain ⟨E, r, hr, -, -, hi⟩ := CellExtension.exists_semifree_factorization (B := R) (C := B) φ
  obtain ⟨F, r', hr', -, -, hi'⟩ := CellExtension.exists_semifree_factorization (B := R) (C := T) ψ
  have hinv : ∀ {X Y : (semifreeAlgebras k).Obj} {f : X.1 ⟶ Y.1}
      (_ : InfinityCat.IsInvertibleEdge (algebraEdge f)),
      InvertsEdge (ofNerve (semifreeAlgebras k).Obj)
        (ComposableArrows.mk₁ (homOfMap (X := X) (Y := Y) f)) := fun {X Y f} hf =>
    isInvertibleEdge_of_edge_eq (f := algebraEdge f) rfl hf
  exact ⟨E, F, areNaturallyEquivalent_of_legs (semifreePushout_w E F) (hinv hi) (hinv hi')
    (by rw [← homOfMap_comp, hr]; exact hφ) (by rw [← homOfMap_comp, hr']; exact hψ)⟩

variable (k) in
/-- **The infinity-category of dg algebras has pushouts.** -/
theorem hasPushouts_dgAlgebra :
    InfinityCat.HasColimitsOfShape (pushout intervalZero.{u + 1} intervalZero.{u + 1})
      (DGAlgebra k) := by
  have : SSet.Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  refine hasColimitsOfShape_iff_altSlice.2 fun σ => ?_
  let q := squareSpanIsoPushout.inv ≫ σ
  -- the legs are maps of semifree algebras
  have key : ∀ {e : (squareSpan.{u + 1} : SSet.{u + 1}) _⦋1⦌} {x y},
      (squareSpan.{u + 1} : SSet.{u + 1}).δ 1 e = x →
        (squareSpan.{u + 1} : SSet.{u + 1}).δ 0 e = y →
        ∀ {R S}, algebraVertex R = q.app _ x → algebraVertex S = q.app _ y →
          ∃ φ : R.1 ⟶ S.1, (algebraEdge φ).edge = q.app _ e := fun {e _ _} hx hy {R S} hR hS =>
    exists_algebraEdge_eq (R := R) (S := S) (Edge.mk (q.app _ e)
      ((SSet.δ_naturality_apply q _ _).symm.trans ((congrArg _ hx).trans hR.symm))
      ((SSet.δ_naturality_apply q _ _).symm.trans ((congrArg _ hy).trans hS.symm)))
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq (q.app _ (spanVertex 0 0))
  obtain ⟨B, hB⟩ := exists_algebraVertex_eq (q.app _ (spanVertex 1 0))
  obtain ⟨T, hT⟩ := exists_algebraVertex_eq (q.app _ (spanVertex 0 1))
  obtain ⟨φ, hφ⟩ := key (e := spanEdge₁)
    (squareSpan_ext fun l => by fin_cases l; exact ⟨rfl, rfl⟩)
    (squareSpan_ext fun l => by fin_cases l; exact ⟨rfl, rfl⟩) hR hB
  obtain ⟨ψ, hψ⟩ := key (e := spanEdge₂)
    (squareSpan_ext fun l => by fin_cases l; exact ⟨rfl, rfl⟩)
    (squareSpan_ext fun l => by fin_cases l; exact ⟨rfl, rfl⟩) hR hT
  obtain ⟨E, F, h⟩ := exists_cellExtensions (R := R) (B := B) (T := T) φ ψ hφ.symm hψ.symm
  have hz := isPushoutSquare_semifreePushout E F
  obtain ⟨c, hc, -⟩ := FurtherTheory.StrictSpans.hasPreservedColimit_of_isPushoutSquare
    (F := 𝟙 (DGAlgebra k)) hz
    ((Category.comp_id (strictSquare (semifreePushoutSquare E F))).symm ▸ hz) h
  exact ⟨c, hc⟩

/-- **Pushouts of animated algebras**, where the semifree algebras model all of them. -/
theorem hasPushouts_animatedAlgebras (hE : InfinityCat.IsEquivalence (toAnimated k)) :
    InfinityCat.HasColimitsOfShape (pushout intervalZero.{u + 1} intervalZero.{u + 1})
      (animatedAlgebras k) :=
  hE.hasColimitsOfShape (hasPushouts_dgAlgebra k)

end DerivedGeometry
