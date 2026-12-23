/-
Normal forms of loops in a split torus.
-/
import Canon.ClassicalLanglands.LoopQuotient
import Canon.Lemmas.ClassicalLanglands.TorusGrassmannian.Points
import Canon.Lemmas.RingTheory.LaurentSeries.NormalForm

/-!
# Normal forms of loops in a split torus

For `T = Spec k[X]` and any `k`-algebra `R` a loop has a normal form, multiplicative and natural
in `R`, which differs from it by an arc and depends only on its coset.  So the presheaf of cosets
is a retract of the loop group.

## Main definitions

* `AlgebraicGeometry.normalLoop`: the normal form.

## Main results

* `AlgebraicGeometry.normalLoop_eq_one_iff`: the arcs are the loops with trivial normal form.
* `AlgebraicGeometry.normalLoop_map`: naturality.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra

namespace AlgebraicGeometry

variable (k : Type u) [CommRing k] (X : Type u) [AddCommGroup X] (R : Type u) [CommRing R]
  [Algebra k R]

/-- The points of a split torus as homomorphisms on characters. -/
def charactersEquiv :
    Points k (AddMonoidAlgebra k X) R ≃* (Multiplicative X →* Rˣ) :=
  MulEquiv.ofBijective _ (charactersEval_bijective k X R)

@[simp]
theorem charactersEquiv_apply (g : Points k (AddMonoidAlgebra k X) R) :
    charactersEquiv k X R g = charactersEval k X R g :=
  rfl

/-- The normal form of a loop in a split torus. -/
def normalLoop : LoopGroup k (AddMonoidAlgebra k X) R →* LoopGroup k (AddMonoidAlgebra k X) R :=
  (charactersEquiv k X (LaurentSeries R)).symm.toMonoidHom.comp
    ((MonoidHom.compHom (LaurentSeries.normalPart R)).comp
      (charactersEquiv k X (LaurentSeries R)).toMonoidHom)

/-- The value of the normal form at a character. -/
theorem charactersEval_normalLoop (g : LoopGroup k (AddMonoidAlgebra k X) R)
    (x : Multiplicative X) :
    charactersEval k X (LaurentSeries R) (normalLoop k X R g) x =
      LaurentSeries.normalPart R (charactersEval k X (LaurentSeries R) g x) :=
  DFunLike.congr_fun ((charactersEquiv k X (LaurentSeries R)).apply_symm_apply
    ((LaurentSeries.normalPart R).comp (charactersEval k X (LaurentSeries R) g))) x

variable {R} in
/-- A loop is an arc exactly when all its values are units of `R[[t]]`. -/
theorem mem_range_toLoopGroup_iff {g : LoopGroup k (AddMonoidAlgebra k X) R} :
    g ∈ (ArcGroup.toLoopGroup k (AddMonoidAlgebra k X) R).range ↔
      ∀ x, charactersEval k X (LaurentSeries R) g x ∈ LaurentSeries.powerSeriesUnits R := by
  constructor
  · rintro ⟨a, rfl⟩ x
    rw [ArcGroup.toLoopGroup, charactersEval_pointsMap]
    exact ⟨charactersEval k X (PowerSeries R) a x, rfl⟩
  · intro h
    choose q hq using h
    have hinj : Function.Injective
        (Units.map (HahnSeries.ofPowerSeries ℤ R : PowerSeries R →* LaurentSeries R)) :=
      Units.map_injective HahnSeries.ofPowerSeries_injective
    obtain ⟨a, ha⟩ := (charactersEval_bijective k X (PowerSeries R)).2
      (MonoidHom.mk' q fun x y => hinj <| by rw [map_mul, hq, hq, hq, map_mul])
    refine ⟨a, (charactersEval_bijective k X (LaurentSeries R)).1 (MonoidHom.ext fun x => ?_)⟩
    rw [ArcGroup.toLoopGroup, charactersEval_pointsMap, ha]
    exact hq x

variable {R}

/-- The loops with trivial normal form are the arcs. -/
theorem normalLoop_eq_one_iff {g : LoopGroup k (AddMonoidAlgebra k X) R} :
    normalLoop k X R g = 1 ↔ g ∈ (ArcGroup.toLoopGroup k (AddMonoidAlgebra k X) R).range := by
  rw [mem_range_toLoopGroup_iff, ← (charactersEval_bijective k X (LaurentSeries R)).1.eq_iff,
    map_one, MonoidHom.ext_iff]
  simp only [charactersEval_normalLoop, MonoidHom.one_apply, LaurentSeries.normalPart_eq_one_iff]

/-- The normal form depends only on the coset. -/
theorem normalLoop_eq_of_inv_mul_mem {g g' : LoopGroup k (AddMonoidAlgebra k X) R}
    (h : g⁻¹ * g' ∈ (ArcGroup.toLoopGroup k (AddMonoidAlgebra k X) R).range) :
    normalLoop k X R g = normalLoop k X R g' := by
  rw [← normalLoop_eq_one_iff, map_mul, map_inv, inv_mul_eq_one] at h
  exact h

/-- A loop and its normal form have the same coset. -/
theorem ofLoop_normalLoop (g : LoopGroup k (AddMonoidAlgebra k X) R) :
    AffineGrassmannian.ofLoop k (AddMonoidAlgebra k X) R (normalLoop k X R g) =
      AffineGrassmannian.ofLoop k (AddMonoidAlgebra k X) R g := by
  refine QuotientGroup.eq.2 ((mem_range_toLoopGroup_iff k X).2 fun x => ?_)
  rw [map_mul, map_inv, MonoidHom.mul_apply, MonoidHom.inv_apply, charactersEval_normalLoop]
  exact LaurentSeries.inv_normalPart_mul_mem _

/-- The normal form is natural in the algebra. -/
theorem normalLoop_map {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (g : LoopGroup k (AddMonoidAlgebra k X) R) :
    normalLoop k X S (((loopGroupPresheaf k (AddMonoidAlgebra k X)).map φ).hom g) =
      ((loopGroupPresheaf k (AddMonoidAlgebra k X)).map φ).hom (normalLoop k X R g) := by
  change normalLoop k X S (pointsMap k _ (LaurentSeries.mapCoeffAlgHom φ.hom) g) =
    pointsMap k _ (LaurentSeries.mapCoeffAlgHom φ.hom) (normalLoop k X R g)
  refine (charactersEval_bijective k X (LaurentSeries S)).1 (MonoidHom.ext fun x => ?_)
  rw [charactersEval_normalLoop, charactersEval_pointsMap, charactersEval_pointsMap,
    MonoidHom.comp_apply, MonoidHom.comp_apply, charactersEval_normalLoop]
  exact LaurentSeries.normalPart_map φ.hom.toRingHom _ (fun _ _ => rfl) _

end AlgebraicGeometry
