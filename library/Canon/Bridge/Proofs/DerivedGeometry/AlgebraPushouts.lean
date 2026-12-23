import Canon.Bridge.Proofs.DerivedGeometry.CellExtensionPushout
import Canon.Bridge.Proofs.InfinityCat.CatLimits.StrictSpan
import Canon.DerivedGeometry.DG.Comparison
import Canon.Lemmas.DerivedGeometry.AnimatedDG.HomotopyClasses
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Finite
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Pushouts of animated algebras

A map of semifree dg algebras is a cell extension followed by an invertible map, and the cobase
change of a cell extension is a pushout in the infinity-category of dg algebras, so that category
has all pushouts.  So does every infinity-category it is equivalent to, in particular that of
animated algebras where the semifree algebras model it.

## Main results

* `InfinityCat.IsEquivalence.hasColimitsOfShape`: colimits of a shape pass along equivalences.
* `DerivedGeometry.hasPushouts_dgAlgebra`: pushouts of dg algebras.
* `DerivedGeometry.hasPushouts_animatedAlgebras`: pushouts of animated algebras.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory CoherentNerve SSet InfinityCat HomotopicalAlgebra
open MonoidalCategory CartesianMonoidalCategory Limits Opposite
open SSet.modelCategoryQuillen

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

variable {k : Type u} [CommRing k]

/-- Every edge of dg algebras is the edge of a map of semifree algebras. -/
theorem exists_eq_edgeMap_homOfMap (e : (Δ[1] : SSet.{u + 1}) ⟶ DGAlgebra k) :
    ∃ (X Y : (semifreeAlgebras k).Obj) (φ : X.1 ⟶ Y.1), e = edgeMap (homOfMap φ) := by
  obtain ⟨X, Y, g, hg⟩ : ∃ (X Y : (semifreeAlgebras k).Obj) (g : X ⟶ Y),
      SSet.yonedaEquiv e = (ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ g) :=
    ⟨_, _, _, eq_ofOrderFunctor_mk₁ _⟩
  obtain ⟨φ, rfl⟩ := exists_homOfMap_eq g
  exact ⟨X, Y, φ, SSet.yonedaEquiv.injective (hg.trans (Equiv.apply_symm_apply _ _).symm)⟩

variable [Algebra ℚ k]

variable (k) in
/-- **The infinity-category of dg algebras has pushouts.** -/
theorem hasPushouts_dgAlgebra :
    InfinityCat.HasColimitsOfShape (pushout intervalZero.{u + 1} intervalZero.{u + 1})
      (DGAlgebra k) := by
  have : SSet.Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  have : ∀ R S : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom R S) := fun R S =>
    kanComplex_mapsUnderForms S.1 R.2
  refine hasColimitsOfShape_iff_altSlice.2 fun σ => ?_
  obtain ⟨X, Y, φ, hl⟩ := exists_eq_edgeMap_homOfMap (pushout.inl _ _ ≫ σ)
  obtain ⟨X', Z, ψ, hr⟩ := exists_eq_edgeMap_homOfMap (pushout.inr _ _ ≫ σ)
  obtain rfl : X' = X := by
    have h := congrArg SSet.yonedaEquiv (((intervalZero_edgeMap (homOfMap φ)).symm.trans
      (hl ▸ pushout.condition_assoc σ)).trans (hr ▸ intervalZero_edgeMap (homOfMap ψ)))
    rw [yonedaEquiv_const, yonedaEquiv_const] at h
    exact (congrArg (fun v : (DGAlgebra k) _⦋0⦌ => (show EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin 1))) (semifreeAlgebras k).Obj from v).obj ⟨⟨0⟩⟩) h).symm
  obtain ⟨E, q, hq, -, -, hinv⟩ := CellExtension.exists_semifree_factorization φ
  refine exists_isStronglyInitial_span (i := homOfMap (Y := E.semifreeTotal) E.incl)
    (f := homOfMap ψ) (r := homOfMap (X := E.semifreeTotal) q) (E.homOfMap_push_comm ψ)
    (fun T => ?_) (fun T => ?_) ?_ σ ?_ hr
  · erw [eHomWhiskerRight_homOfMap, eHomWhiskerRight_homOfMap, eHomWhiskerRight_homOfMap,
      eHomWhiskerRight_homOfMap]
    exact isPullback_mapsPrecomp_of_isPushout (E.isPushout_pushHom ψ) T.1
  · erw [eHomWhiskerRight_homOfMap]
    exact E.fibration_mapsPrecomp_incl
      (fun m hm a ha => (Submodule.eq_bot_iff _).1 (X'.2.deg_eq_bot m hm) a ha) T.1
  · exact isInvertibleEdge_of_edge_eq (f := algebraEdge q) rfl hinv
  · exact hl.trans (congrArg edgeMap ((congrArg homOfMap hq).symm.trans
      (homOfMap_comp (Y := E.semifreeTotal) E.incl q)))

/-- **Pushouts of animated algebras**, where the semifree algebras model all of them. -/
theorem hasPushouts_animatedAlgebras (hE : InfinityCat.IsEquivalence (toAnimated k)) :
    InfinityCat.HasColimitsOfShape (pushout intervalZero.{u + 1} intervalZero.{u + 1})
      (animatedAlgebras k) :=
  hE.hasColimitsOfShape (hasPushouts_dgAlgebra k)

end DerivedGeometry
