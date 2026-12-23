import Canon.LanglandsStatement.TorusGrassmannian
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Action
import Canon.Lemmas.ClassicalLanglands.LoopQuotientSheaf.Descent
import Canon.Lemmas.LanglandsStatement.Torus.LocalCocharacters
import Canon.Lemmas.FurtherNotions.TorusGrassmannian

/-!
# Tests for the points of the affine Grassmannian of a torus

At every algebra the points are the loops modulo arcs, and they lift along square-zero extensions.
Over a reduced algebra they are the locally constant functions to the cocharacters; the rational
point `t^λ` has the constant function `λ` and no other. Over the dual numbers there are more points.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra
open scoped DualNumber

namespace LanglandsStatement.TorusGrassmannianTests

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

/-- **Loops modulo arcs.** At every algebra each point is the class of a loop, and the loops with
the same class are those that differ by exactly one arc. -/
theorem surjective_and_existsUnique_arc (R : CommAlgCat.{u} k) :
    let cls : LoopGroup k (AddMonoidAlgebra k M) R → TorusGrassmannianAt k M R :=
      loopQuotientPoint k _ R
    Function.Surjective cls ∧ ∀ g g', cls g = cls g' ↔
      ∃! a : ArcGroup k (AddMonoidAlgebra k M) R, g * ArcGroup.toLoopGroup k _ R a = g' :=
  ⟨loopQuotientPoint_torus_surjective k M R, fun g g' =>
    ⟨existsUnique_arc_of_loopQuotientPoint_eq k _ R, fun ⟨a, ha, _⟩ =>
      (loopQuotientPoint_torus_eq_iff k M R).2 ⟨a, by rw [← ha, inv_mul_cancel_left]⟩⟩⟩

/-- **The Grassmannian of the multiplicative group is not reduced.** Over the dual numbers it has a
point, that of the loop `1 + ε t⁻¹`, which no locally constant map gives. -/
theorem exists_forall_not_isCocharacterValued (F : Type) [Field F] :
    ∃ y : TorusGrassmannianAt F ℤ (CommAlgCat.of F F[ε]), ∀ l, ¬ IsCocharacterValued y l :=
  FurtherNotions.exists_forall_not_isCocharacterValued F

/-- A map of algebras that is onto and whose kernel has square zero lifts the invertible series. -/
theorem exists_unit_lift {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (hφ : Function.Surjective φ) (h : ∀ a b, φ a = 0 → φ b = 0 → a * b = 0) (v : Bˣ) :
    ∃ u : Aˣ, φ u = v := by
  obtain ⟨a, ha⟩ := hφ v
  obtain ⟨b, hb⟩ := hφ ↑v⁻¹
  have hc : φ (a * b - 1) = 0 := by simp [ha, hb]
  have h₁ := h _ _ hc hc
  exact ⟨⟨a, b * (2 - a * b), by linear_combination -h₁, by linear_combination -h₁⟩, ha⟩

variable [Module.Free ℤ M]

/-- **Smoothness.** Points lift along maps that are onto and whose kernel has square zero. -/
theorem exists_map_eq {R R' : CommAlgCat.{u} k} (φ : R ⟶ R') (hφ : Function.Surjective φ.hom)
    (h : ∀ a b, φ.hom a = 0 → φ.hom b = 0 → a * b = 0) (y : TorusGrassmannianAt k M R') :
    ∃ x : TorusGrassmannianAt k M R, (loopQuotient k (AddMonoidAlgebra k M)).map φ x = y := by
  let ψ := LaurentSeries.mapCoeffAlgHom φ.hom
  have hψ : Function.Surjective ψ := fun y => by
    classical
    let σ : ZeroHom R' R := ⟨fun r => if r = 0 then 0 else (hφ r).choose, if_pos rfl⟩
    refine ⟨y.map σ, HahnSeries.ext (funext fun n => ?_)⟩
    rw [LaurentSeries.coeff_mapCoeffAlgHom, HahnSeries.map_coeff]
    by_cases hn : y.coeff n = 0
    · rw [hn, map_zero, map_zero]
    · exact (congrArg φ.hom (if_neg hn)).trans (hφ _).choose_spec
  have hker (a b : LaurentSeries R) (ha : ψ a = 0) (hb : ψ b = 0) : a * b = 0 := by
    ext n
    rw [HahnSeries.coeff_mul]
    exact Finset.sum_eq_zero fun ij _ => h _ _ (congrArg (HahnSeries.coeff · ij.1) ha)
      (congrArg (HahnSeries.coeff · ij.2) hb)
  obtain ⟨g, rfl⟩ := loopQuotientPoint_torus_surjective k M R' y
  let b := Module.Free.chooseBasis ℤ M
  let f := charactersEval k M _ g
  choose u hu using fun i => exists_unit_lift ψ.toRingHom hψ hker (f (.ofAdd (b i)))
  let f' : Multiplicative M →* (LaurentSeries R)ˣ :=
    MonoidHom.toAdditiveRight.symm (b.constr ℤ fun i => Additive.ofMul (u i)).toAddMonoidHom
  obtain ⟨g', hg'⟩ := (charactersEval_bijective k M (LaurentSeries R)).2 f'
  refine ⟨loopQuotientPoint k _ R g', (loopQuotientPoint_baseChange φ g').trans (congrArg _ ?_)⟩
  refine (charactersEval_bijective k M (LaurentSeries R')).1 ?_
  refine (charactersEval_pointsMap k M ψ g').trans ?_
  rw [hg']
  refine MonoidHom.toAdditiveRight.injective (AddMonoidHom.toIntLinearMap_injective
    (b.ext fun i => congrArg Additive.ofMul (Units.ext ?_)))
  refine Eq.trans ?_ (hu i)
  exact congrArg (fun v : Additive (LaurentSeries R)ˣ => ψ (v.toMul : (LaurentSeries R)ˣ))
    (b.constr_basis ℤ _ i)

variable [Module.Finite ℤ M]

/-- Over a reduced algebra every point is given by exactly one locally constant map. -/
theorem existsUnique_isCocharacterValued (R : CommAlgCat.{u} k) [_root_.IsReduced R]
    (y : TorusGrassmannianAt k M R) : ∃! l, IsCocharacterValued y l := by
  refine ⟨torusQuotientEquiv k M R y, fun f lam h => (map_away_eq_tPow_iff k y f lam).2 h,
    fun l hl => LocallyConstant.ext fun p => ?_⟩
  obtain ⟨f, hp, hf⟩ := exists_basicOpen_eq l p
  exact ((map_away_eq_tPow_iff k y f (l p)).1 (hl f (l p) hf) p hp).symm

/-- Over a reduced algebra every locally constant map gives exactly one point. -/
theorem existsUnique_point (R : CommAlgCat.{u} k) [_root_.IsReduced R]
    (l : LocallyConstant (PrimeSpectrum R) (M →+ ℤ)) :
    ∃! y : TorusGrassmannianAt k M R, IsCocharacterValued y l := by
  obtain ⟨y, rfl⟩ := (torusQuotientEquiv k M R).surjective l
  refine ⟨y, fun f lam h => (map_away_eq_tPow_iff k y f lam).2 h, fun z hz => ?_⟩
  refine (torusQuotientEquiv k M R).injective (LocallyConstant.ext fun p => ?_)
  obtain ⟨f, hp, hf⟩ := exists_basicOpen_eq (torusQuotientEquiv k M R y) p
  exact (map_away_eq_tPow_iff k z f _).1 (hz f _ hf) p hp

/-- The rational point `t^λ` is given by the constant map `λ`. -/
theorem isCocharacterValued_tPow (lam : M →+ ℤ) :
    IsCocharacterValued (M := M) (R := CommAlgCat.of k k)
      (loopQuotientPoint k (AddMonoidAlgebra k M) (CommAlgCat.of k k)
        (AffineGrassmannian.tPow k (AddMonoidAlgebra k M)
          (AddMonoidAlgebra.mapDomainBialgHom k lam)))
      (LocallyConstant.const _ lam) := by
  intro f mu h
  refine (map_away_eq_tPow_iff k _ f mu).2 fun p hp => ?_
  have e := loopQuotient_map_tPow k (CommAlgCat.of k k) lam
  rw [show CommAlgCat.ofHom (Algebra.ofId k (CommAlgCat.of k k)) = 𝟙 (CommAlgCat.of k k) from
    CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl), CategoryTheory.Functor.map_id] at e
  rw [show loopQuotientPoint k (AddMonoidAlgebra k M) (CommAlgCat.of k k) _ =
    loopQuotientPoint k (AddMonoidAlgebra k M) (CommAlgCat.of k k)
      (tPowLoop k (CommAlgCat.of k k) lam) from e, torusQuotientEquiv_tPow]
  exact h p hp

/-- The point `t^λ` is not given by another constant map. -/
theorem not_isCocharacterValued_tPow {lam mu : M →+ ℤ} (h : mu ≠ lam) :
    ¬ IsCocharacterValued (M := M) (R := CommAlgCat.of k k)
      (loopQuotientPoint k (AddMonoidAlgebra k M) (CommAlgCat.of k k)
        (AffineGrassmannian.tPow k (AddMonoidAlgebra k M)
          (AddMonoidAlgebra.mapDomainBialgHom k lam)))
      (LocallyConstant.const _ mu) := fun hm =>
  h (DFunLike.congr_fun ((existsUnique_isCocharacterValued (CommAlgCat.of k k) _).unique hm
    (isCocharacterValued_tPow lam)) default)

end LanglandsStatement.TorusGrassmannianTests

end
