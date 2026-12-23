import Canon.Lemmas.ComplementaryLemmas.GeneralizedEllipticCurve.ThickCurve
import Canon.Lemmas.ClassicalLanglands.AlgebraicStack.MultiplicativeGroup
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# The points of the projective line with two thickened points

## Main definitions

* `ComplementaryLemmas.ThickLine.pointsEquiv`: the points of the multiplicative group are the units.

## Main results

* `ComplementaryLemmas.ThickLine.not_exists_comp_group_iff`: over a field the other points of the curve are
  the origins of the two charts.
* `ComplementaryLemmas.ThickLine.natCard_not_exists_comp_group`: there are two of them.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open LaurentPolynomial (T)
open FurtherNotions.StableMap WebsterWilliamson
open scoped LaurentPolynomial MonObj

noncomputable section

namespace ComplementaryLemmas.ThickLine

section Curve

variable (K : Type u)

/-- The thick line is proper. -/
instance [CommRing K] : IsProper (curve K).hom :=
  inferInstanceAs (IsProper (toBase K K))

/-- The thick line is geometrically connected. -/
instance [CommRing K] : GeometricallyConnected (curve K).hom :=
  inferInstanceAs (GeometricallyConnected (toBase K K))

/-- The thick line is locally of finite presentation over a field. -/
instance [Field K] : LocallyOfFinitePresentation (curve K).hom :=
  LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 inferInstance

/-- The thick line is flat over a field. -/
instance [Field K] : Flat (curve K).hom :=
  inferInstanceAs (Flat (toBase K K))

/-- The multiplicative group is smooth of relative dimension one. -/
instance [CommRing K] :
    SmoothOfRelativeDimension 1 (torus K).hom :=
  ClassicalLanglands.ClassifyingStack.smoothOfRelativeDimension_multiplicativeGroup K

end Curve

section Points

variable {K : Type u} [CommRing K] {R : Type u} [CommRing R] [Algebra K R]

/-- A point of the multiplicative group is determined by its unit. -/
theorem unitAt_injective : Function.Injective (unitAt (K := K) (R := R)) := fun g h hgh => by
  have : homAt g = homAt h :=
    laurent_hom_ext (fun a => ((homAt g).commutes a).trans ((homAt h).commutes a).symm) hgh
  exact Over.OverMorphism.ext ((specMap_homAt g).symm.trans (this ▸ specMap_homAt h))

/-- Every unit is the coordinate of a point of the multiplicative group. -/
theorem unitAt_surjective : Function.Surjective (unitAt (K := K) (R := R)) := fun w => by
  refine ⟨Spec.mapMulEquiv (WithConv.toConv (laurentLift (Algebra.ofId K R) w)), ?_⟩
  rw [unitAt, homAt, MulEquiv.symm_apply_apply]
  exact map_laurentLift _ _

variable (K R) in
/-- The points of the multiplicative group are the units. -/
def pointsEquiv :
    ((Spec (.of R)).asOver (Spec (.of K)) ⟶ torus K) ≃* Rˣ :=
  MulEquiv.ofBijective (MonoidHom.mk' (unitAt (K := K) (R := R)) unitAt_mul)
    ⟨unitAt_injective, unitAt_surjective⟩

omit [Algebra K R] in
/-- The same for any map from `Spec R` to the base. -/
theorem nonempty_mulEquiv (s : Spec (.of R) ⟶ Spec (.of K)) : Nonempty
    ((Over.mk s ⟶ torus K) ≃* Rˣ × Multiplicative (ZMod 1)) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective s
  let := φ.hom.toAlgebra
  exact ⟨(pointsEquiv K R).trans MulEquiv.prodUnique.symm⟩

/-- The points of a chart are determined by their coordinates. -/
theorem point_injective (i : Fin 2) : Function.Injective (point K i : R → _) := fun a b h => by
  have h1 := (cancel_mono (incl K K i)).1 (congrArg (fun f => f.left) h :
    Spec.map (CommRingCat.ofHom (evalAt (Algebra.ofId K R) a).toRingHom) ≫ incl K K i =
      Spec.map (CommRingCat.ofHom (evalAt (Algebra.ofId K R) b).toRingHom) ≫ incl K K i)
  have h2 := congrArg (fun f => f.hom (ThickOrigin.coord K)) (Spec.map_injective h1)
  exact (evalAt_coord _ a).symm.trans (h2.trans (evalAt_coord _ b))

/-- The origins of the charts do not lie in the multiplicative group. -/
theorem comp_group_ne_origin [Nontrivial R]
    (g : (Spec (.of R)).asOver (Spec (.of K)) ⟶ torus K)
    (i : Fin 2) : g ≫ group K ≠ point K i 0 := fun h => by
  rw [comp_group g i] at h
  exact Units.ne_zero _ (point_injective i h)

end Points

section Field

variable {K : Type u} [CommRing K] {L : Type u} [Field L] [Algebra K L]

/-- The origins of the two charts are different. -/
theorem origin_injective : Function.Injective fun i => point K i (0 : L) := fun i j h => by
  by_contra hij
  obtain rfl : j = i + 1 := by
    revert hij
    fin_cases i <;> fin_cases j <;> simp
  let o : Spec (.of L) := (default : PrimeSpectrum L)
  have hx : (thickLine K K).chart i (Spec.map (CommRingCat.ofHom
      (evalAt (Algebra.ofId K L) 0).toRingHom) o) = (thickLine K K).chart (i + 1)
        (Spec.map (CommRingCat.ofHom (evalAt (Algebra.ofId K L) 0).toRingHom) o) :=
    congrArg (fun f => f.left o) h
  have h1 := ((thickLine K K).preimage_opensRange (i + 1)).ge ⟨_, hx.symm⟩
  refine ((thickLine K K).mem_range_incl i _).1
    (((thickLine K K).toLine_chart_mem_iff i _).1 h1) ?_
  change evalAt (Algebra.ofId K L) 0 (ThickOrigin.coord K) ∈ o.asIdeal
  rw [evalAt_coord]
  exact zero_mem _

/-- Every point over a field lies in a chart and is given by its coordinate there. -/
theorem exists_point_eq (x : (Spec (.of L)).asOver (Spec (.of K)) ⟶ curve K) :
    ∃ i a, point K i a = x := by
  let o : Spec (.of L) := (default : PrimeSpectrum L)
  obtain ⟨i, y, hy⟩ := (thickLine K K).exists_chart_eq (x.left o)
  have hr : Set.range x.left ⊆ Set.range (incl K K i) := by
    rintro _ ⟨z, rfl⟩
    obtain rfl : o = z := Subsingleton.elim (α := PrimeSpectrum L) _ _
    exact ⟨y, hy⟩
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift (incl K K i) x.left hr)
  have hx : Spec.map φ ≫ incl K K i = x.left := hφ ▸ IsOpenImmersion.lift_fac _ _ _
  have hK : CommRingCat.ofHom (ThickOrigin.const K K).toRingHom ≫ φ =
      CommRingCat.ofHom (algebraMap K L) := Spec.map_injective (by
    rw [Spec.map_comp, ← incl_toBase K K i, ← Category.assoc, hx]
    exact Over.w x)
  refine ⟨i, φ.hom (ThickOrigin.coord K), Over.OverMorphism.ext (Eq.trans ?_ hx)⟩
  refine congrArg (fun f => Spec.map f ≫ incl K K i) (CommRingCat.hom_ext
    (ThickOrigin.ringHom_ext (fun r => ?_) (evalAt_coord _ _) ?_))
  · exact ((evalAt (Algebra.ofId K L) _).commutes r).trans (congrArg (fun f => f.hom r) hK).symm
  · have h : φ.hom (ThickOrigin.eps K) ^ 2 = 0 := by
      rw [← map_pow, ThickOrigin.eps_sq, map_zero]
    exact (evalAt_eps _ _).trans (eq_zero_of_pow_eq_zero h).symm

/-- The points outside the multiplicative group are the origins of the two charts. -/
theorem not_exists_comp_group_iff (x : (Spec (.of L)).asOver (Spec (.of K)) ⟶ curve K) :
    (¬∃ g, g ≫ group K = x) ↔ ∃ i, point K i 0 = x := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨i, a, rfl⟩ := exists_point_eq x
    obtain rfl | ha := eq_or_ne a 0
    · exact ⟨i, rfl⟩
    obtain ⟨g, hg⟩ := unitAt_surjective (K := K) (Units.mk0 a ha ^ (![1, -1] i : ℤ))
    refine (h ⟨g, ?_⟩).elim
    rw [comp_group g i, hg, ← zpow_mul]
    fin_cases i <;> simp
  · rintro ⟨i, rfl⟩ ⟨g, hg⟩
    exact comp_group_ne_origin g i hg

variable (K L) in
/-- **There are two points outside the multiplicative group.** -/
theorem natCard_not_exists_comp_group : Nat.card {x : (Spec (.of L)).asOver (Spec (.of K)) ⟶
    curve K // ¬∃ g, g ≫ group K = x} = 2 := by
  refine (Nat.card_congr (Equiv.ofBijective (fun i : Fin 2 => ⟨point K i (0 : L),
    (not_exists_comp_group_iff _).2 ⟨i, rfl⟩⟩) ⟨fun i j h => ?_, fun x => ?_⟩)).symm.trans
      (Nat.card_fin 2)
  · exact origin_injective (congrArg Subtype.val h)
  · obtain ⟨i, hi⟩ := (not_exists_comp_group_iff x.1).1 x.2
    exact ⟨i, Subtype.ext hi⟩

end Field

end ComplementaryLemmas.ThickLine
