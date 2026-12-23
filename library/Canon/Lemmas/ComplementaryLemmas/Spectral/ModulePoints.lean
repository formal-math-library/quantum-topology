import Canon.Lemmas.ComplementaryLemmas.CochainAlgebras.Adjoints
import Canon.Lemmas.InfinityCat.CoCartesianClasses
import Canon.Lemmas.InfinityCat.CoCartesianFactor
import Canon.Lemmas.InfinityCat.HomotopyIndexFibre
import Canon.Lemmas.InfinityCat.TrivialAlgebraMap
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses

/-!
# Points of the space of maps out of an object

Let `F` be the functor to spaces that an object `b` of `X` corepresents, and `u : b ⟶ x` a
coCartesian edge over the only arrow to the image of `x`. Then the points of `F(y)`, for `y` in the
fibre of `x`, are the maps from `x` to `y` in this fibre.

## Main results

* `ComplementaryLemmas.ModulePoints.bijective_comp_fibre`: maps out of the source of a coCartesian edge.
* `ComplementaryLemmas.ModulePoints.nonempty_equiv_points`: the points of `F(y)`.
-/

universe v u w

open CategoryTheory Simplicial Opposite SSet InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace ComplementaryLemmas.ModulePoints

section Fibre

variable {D : Type u} [Category.{v} D] {X : SSet.{max u v}} [Quasicategory X] {p : X ⟶ nerve D}
  [InnerFibration p]

/-- Maps out of the source of a coCartesian edge `b ⟶ x` to an object of the fibre of `x`, if there
is one arrow below them: they are the maps out of `x` in the fibre. -/
theorem bijective_comp_fibre {t : (nerve D) _⦋0⦌} {x y : (fibre p t : SSet.{max u v}) _⦋0⦌}
    {b : X _⦋0⦌} {e : Edge b x.1} (he : IsCoCartesianEdge p e.edge)
    (hb : ∀ f : Edge b y.1, p.app _ f.edge = p.app _ e.edge) : Function.Bijective
      fun g : HomotopyCategory.mk (V := (truncation 2).obj (fibre p t : SSet.{max u v})) x ⟶
        HomotopyCategory.mk y => HomotopyCategory.homMk e.toTruncated ≫
          (mapHomotopyCategory ((truncation 2).map (fibre p t).ι)).map g := by
  have := quasicategory_fibre p t
  refine ⟨fun g₁ g₂ h => ?_, fun f => ?_⟩
  · obtain ⟨a₁, rfl⟩ := TwoCells.exists_homMk_eq g₁
    obtain ⟨a₂, rfl⟩ := TwoCells.exists_homMk_eq g₂
    refine homMk_eq_of_map_fibre_ι p t a₁ a₂ (he.eq_of_comp_eq ?_ h)
    exact congrArg nerve.homEquiv
      (Edge.ext ((app_edge_of_fibre a₁.edge).trans (app_edge_of_fibre a₂.edge).symm))
  · obtain ⟨f, rfl⟩ := TwoCells.exists_homMk_eq f
    obtain ⟨σ, h₂, h₁, hσ⟩ := he.exists_two_simplex f.edge (f.src_eq.trans e.src_eq.symm)
      ((nerve D).σ 1 (p.app _ e.edge)) (δ_comp_σ_succ_apply 1 _)
      ((δ_comp_σ_self_apply 1 _).trans (hb f).symm)
    have hr : p.app _ (X.δ 0 σ) = (nerve D).σ 0 t := by
      rw [δ_naturality_apply, hσ]
      refine (δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl _).trans
        (congrArg ((nerve D).σ 0) ?_)
      rw [← δ_naturality_apply, e.tgt_eq]
      exact (vertex_mem_fibre_iff p t x.1).1 x.2
    obtain ⟨r, hr⟩ := exists_fibre_edge_of_app_eq (x := x) (y := y) (X.δ 0 σ)
      ((δ_comp_δ_apply (S := X) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _)
        σ).symm.trans ((congrArg (X.δ 0) h₂).trans e.tgt_eq))
      ((δ_comp_δ_apply (S := X) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl σ).symm.trans
        ((congrArg (X.δ 0) h₁).trans f.tgt_eq)) hr
    exact ⟨HomotopyCategory.homMk r.toTruncated, HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk σ h₂ hr.symm h₁ :
        Edge.CompStruct e (r.map (fibre p t).ι) f).toTruncated⟩

end Fibre

/-- An edge out of the empty set is determined by its end. -/
theorem edge_ext {e e' : NFin.{u} _⦋1⦌} (h : NFin.δ 1 e = NFin.pt 0) (h' : NFin.δ 1 e' = NFin.pt 0)
    (h₀ : NFin.δ 0 e = NFin.δ 0 e') : e = e' := by
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨x', y', f', rfl⟩ := ComposableArrows.mk₁_surjective e'
  obtain rfl : x = FinPtd.of 0 := congrArg (fun s : ComposableArrows FinPtd.{u} 0 => s.obj 0) h
  obtain rfl : x' = FinPtd.of 0 := congrArg (fun s : ComposableArrows FinPtd.{u} 0 => s.obj 0) h'
  obtain rfl : y = y' := congrArg (fun s : ComposableArrows FinPtd.{u} 0 => s.obj 0) h₀
  exact congrArg ComposableArrows.mk₁ (isInitialZero.hom_ext f f')

/-- **The points of the space of maps out of the empty family**: for an object `y` over the set with
one element they are the maps to `y` from the unit, the end of a coCartesian edge from the empty
family. -/
theorem nonempty_equiv_points {V : SSet.{w + 1}} [Quasicategory V] {q : V ⟶ NFin.{w + 1}}
    [InnerFibration q] {x y : (underlying q : SSet.{w + 1}) _⦋0⦌} {b : V _⦋0⦌}
    (hb : q.app _ b = NFin.pt 0) {e : Edge b x.1} (he : IsCoCartesianEdge q e.edge)
    {F : V ⟶ kanComplexNerve.{w}}
    (hF : InfinityFoundations.IsClassifiedBySpaces
      (altSlice.forget (SSet.const b : (Δ[0] : SSet.{w + 1}) ⟶ V)) F) :
    Nonempty ((hoObj kanComplexNerve.point.{w} ⟶ hoObj (F.app _ y.1)) ≃ (hoObj x ⟶ hoObj y)) := by
  have : Quasicategory kanComplexNerve.{w} := kanComplexNerve_isQuasicategory
  obtain ⟨h, hi⟩ := SatakeTheory.ClassifiedFibration.isStronglyInitial_id b
  obtain ⟨v, hv, hv'⟩ :=
    FurtherNotions.MappingSpectrum.exists_isStronglyInitial_of_isClassifiedBySpaces hF hi
  obtain ⟨a, ha⟩ := CochainAlgebras.exists_isUniversalArrow F hv'
  obtain rfl := hv.trans h
  have hf (f : Edge _ y.1) : q.app _ f.edge = q.app _ e.edge := edge_ext
    (by rw [← δ_naturality_apply, f.src_eq, hb]) (by rw [← δ_naturality_apply, e.src_eq, hb])
    (by rw [← δ_naturality_apply, ← δ_naturality_apply, f.tgt_eq, e.tgt_eq,
      (vertex_mem_fibre_iff _ _ _).1 x.2, (vertex_mem_fibre_iff _ _ _).1 y.2])
  have hb' := @bijective_comp_fibre FinPtd.{w + 1} _ V _ q ‹_› _ x y _ e he hf
  exact ⟨((Equiv.ofBijective _ hb').trans (Equiv.ofBijective _ (ha.bijective_homMk y.1))).symm⟩

end ComplementaryLemmas.ModulePoints
