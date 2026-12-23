/-
Discs in the slit in place of planes, beside a surface.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SlitProductPaths

/-!
# Two unions in place of two planes

Two unions of discs mapped to two planes beside a marked surface commute with keeping two members
and with joining two of three.

* `FactorizationHomology.Bridge.planesTriple`: the morphism of triples.
* `joinAfter_beside`, `joinBefore_beside`, `planesTriple_keepFirst`, `planesTriple_keepLast`.
-/

universe w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface

variable (X : MarkedPointSurface.{w + 1}) {A B K : Surface.{w + 1} false}
  (a : A ⟶ Surface.plane false) (b : B ⟶ Surface.plane false)

theorem pair_hom_ext {T : coveringClass.{w + 1}.Wide} {C D : MarkedPointSurface.{w + 1}}
    {f g : T ⟶ markedPair C D}
    (h₀ : f ≫ inertTo (markedPair C D) (0 : Fin 2) = g ≫ inertTo (markedPair C D) (0 : Fin 2))
    (h₁ : f ≫ inertTo (markedPair C D) (1 : Fin 2) = g ≫ inertTo (markedPair C D) (1 : Fin 2)) :
    f = g :=
  inertTo_jointly_mono fun j => by
    fin_cases j
    exacts [h₀, h₁]

theorem besideArrow_inertTo {U V : Surface.{w + 1} false} (f : U ⟶ V) :
    besideArrow X f ≫ inertTo (markedPair X (unmarked V)) (0 : Fin 2) =
        inertTo (markedPair X (unmarked U)) (0 : Fin 2) ∧
      besideArrow X f ≫ inertTo (markedPair X (unmarked V)) (1 : Fin 2) =
        inertTo (markedPair X (unmarked U)) (1 : Fin 2) ≫ unmarkedOne.map f := by
  obtain ⟨h₀, h₁⟩ := comp_inertTo_pairMap (𝟙 X) (unmarkedFunctor.map f) (hits_id X) (hits_unmarked
      _)
  exact ⟨h₀.trans ((congrArg (_ ≫ ·) (coveredSingle.map_id ⟨X⟩)).trans (Category.comp_id _)), h₁⟩

/-- Two unions mapped to two planes, beside a surface. -/
abbrev planesTriple : markedTriple X (unmarked A) (unmarked B) ⟶
    markedTriple X MarkedPointSurface.plane.{w + 1} MarkedPointSurface.plane :=
  tripleMap (𝟙 X) (unmarkedFunctor.map a) (unmarkedFunctor.map b) (hits_id X) (hits_unmarked _)
    (hits_unmarked _)

/-- Two unions mapped to two planes. -/
abbrev planesPairMap : markedPair (unmarked A) (unmarked B) ⟶
    markedPair MarkedPointSurface.plane.{w + 1} MarkedPointSurface.plane :=
  pairMap (unmarkedFunctor.map a) (unmarkedFunctor.map b) (hits_unmarked _) (hits_unmarked _)

theorem planesTriple_keepFirst :
    planesTriple X a b ≫ keepFirstTwo X MarkedPointSurface.plane MarkedPointSurface.plane =
      keepFirstTwo X (unmarked A) (unmarked B) ≫ besideArrow X a := by
  refine markedHom_ext fun i => ?_
  fin_cases i
  · exact pairInr_congr rfl
  · exact pairInr_congr ((Category.comp_id _).trans (Category.id_comp _).symm)
  · rfl

theorem planesTriple_keepLast :
    planesTriple X a b ≫ keepLastTwo X MarkedPointSurface.plane MarkedPointSurface.plane =
      keepLastTwo X (unmarked A) (unmarked B) ≫ planesPairMap a b := by
  refine markedHom_ext fun i => ?_
  fin_cases i
  · rfl
  · exact pairInr_congr ((Category.comp_id _).trans (Category.id_comp _).symm)
  · exact pairInr_congr ((Category.comp_id _).trans (Category.id_comp _).symm)

theorem planesTriple_inertTo :
    planesTriple X a b ≫
        inertTo (markedTriple X MarkedPointSurface.plane MarkedPointSurface.plane) (2 : Fin 3) =
      inertTo (markedTriple X (unmarked A) (unmarked B)) (2 : Fin 3) ≫ unmarkedOne.map b := by
  refine (congrArg (planesTriple X a b ≫ ·)
    (keepLastTwo_inertTo_one X MarkedPointSurface.plane MarkedPointSurface.plane)).symm.trans ?_
  refine ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (planesTriple_keepLast X a b))).trans ((Category.assoc _ _ _).trans ?_)
  exact ((congrArg (_ ≫ ·) (comp_inertTo_pairMap (unmarkedFunctor.map a) (unmarkedFunctor.map b)
    (hits_unmarked _) (hits_unmarked _)).2).trans (Category.assoc _ _ _).symm).trans
      (congrArg (· ≫ _) (keepLastTwo_inertTo_one X (unmarked A) (unmarked B)))

theorem planesTriple_inertTo_zero :
    planesTriple X a b ≫
        inertTo (markedTriple X MarkedPointSurface.plane MarkedPointSurface.plane) (0 : Fin 3) =
      inertTo (markedTriple X (unmarked A) (unmarked B)) (0 : Fin 3) := by
  refine (congrArg (planesTriple X a b ≫ ·)
    (keepFirstTwo_inertTo_zero X MarkedPointSurface.plane MarkedPointSurface.plane)).symm.trans ?_
  refine ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (planesTriple_keepFirst X a b))).trans ((Category.assoc _ _ _).trans ?_)
  exact (congrArg (_ ≫ ·) (besideArrow_inertTo X a).1).trans
    (keepFirstTwo_inertTo_zero X (unmarked A) (unmarked B))

/-- A union of two pieces, mapped to the plane as two planes are, beside a surface. -/
theorem joinAfter_beside {join : markedPair (unmarked A) (unmarked B) ⟶ markedOne (unmarked K)}
    {f : K ⟶ Surface.plane false}
    {layer : markedPair MarkedPointSurface.plane.{w + 1} MarkedPointSurface.plane ⟶
      markedOne MarkedPointSurface.plane}
    (w₀ : join ≫ unmarkedOne.map f = planesPairMap a b ≫ layer) :
    joinAfter X join ≫ besideArrow X f = planesTriple X a b ≫ joinAfter X layer := by
  refine pair_hom_ext ?_ ?_
  · refine ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (besideArrow_inertTo X f).1).trans (joinAfter_inertTo_zero X
          join))).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (joinAfter_inertTo_zero X layer)).trans
      (planesTriple_inertTo_zero X a b))).symm
  · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (besideArrow_inertTo X f).2).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ unmarkedOne.map f)
        (joinAfter_inertTo_one X join)).trans ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) w₀)))))).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (joinAfter_inertTo_one X layer)).trans
      (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ layer) (planesTriple_keepLast X a b))).trans (Category.assoc _ _ _)))).symm

/-- A union attached, beside another, mapped to planes. -/
theorem joinBefore_beside (φ : markedPair X MarkedPointSurface.plane ⟶ markedOne X) :
    joinBefore (unmarked B) (besideArrow X a ≫ φ) ≫ besideArrow X b =
      planesTriple X a b ≫ joinBefore MarkedPointSurface.plane φ := by
  refine pair_hom_ext ?_ ?_
  · refine ((Category.assoc _ _ _).trans
      ((congrArg (joinBefore (unmarked B) (besideArrow X a ≫ φ) ≫ ·)
        (besideArrow_inertTo X b).1).trans
      (joinBefore_inertTo_zero (unmarked B) (besideArrow X a ≫ φ)))).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (joinBefore_inertTo_zero _ φ)).trans
      (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ φ) (planesTriple_keepFirst X a b))).trans (Category.assoc _ _ _)))).symm
  · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (besideArrow_inertTo X b).2).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ unmarkedOne.map b)
        (joinBefore_inertTo_one (unmarked B) _))))).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (joinBefore_inertTo_one _ φ)).trans
      (planesTriple_inertTo X a b))).symm

end FactorizationHomology.Bridge

end
