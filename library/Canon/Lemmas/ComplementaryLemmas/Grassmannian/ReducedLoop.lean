import Canon.AlgebraicGeometry.AffineGrassmannian.Schubert

/-!
# Loops over a reduced ring

Let `G = Spec H` be an affine group scheme over `k` and `R` a `k`-algebra.  A loop in `G(R((t)))`
whose image over the algebraic closure of every residue field of `R` lies in `G(O)` lies in `G(O)`
itself if `R` is reduced (`ComplementaryLemmas.mem_range_toLoopGroup`), and need not if `R` has
nilpotents.  So a condition at every point of `Spec R` describes a closed subvariety of the
affine Grassmannian on reduced rings only.
-/

noncomputable section

open AlgebraicGeometry HopfAlgebra WithConv

namespace ComplementaryLemmas

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]

/-- A point of `G` with values in `S` comes from a subring `R` exactly when all its coordinates lie
in `R`. -/
theorem mem_range_pointsMap_iff {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (hφ : Function.Injective φ) (g : Points k H S) :
    g ∈ (pointsMap k H φ).range ↔ ∀ h : H, g.val.ofConv h ∈ φ.range := by
  constructor
  · rintro ⟨a, rfl⟩ h
    exact ⟨a.val.ofConv h, rfl⟩
  · intro hg
    refine ⟨Points.ofAlgHom k H ((AlgEquiv.ofInjective φ hφ).symm.toAlgHom.comp
      (g.val.ofConv.codRestrict φ.range hg)), Units.ext (WithConv.ofConv_injective ?_)⟩
    refine AlgHom.ext fun h => ?_
    exact congrArg Subtype.val ((AlgEquiv.ofInjective φ hφ).apply_symm_apply ⟨_, hg h⟩)

/-- A Laurent series is a power series exactly when its coefficients of negative degree vanish. -/
theorem mem_range_ofPowerSeriesAlgHom_iff {R : Type*} [CommRing R] [Algebra k R]
    (x : LaurentSeries R) :
    x ∈ (LaurentSeries.ofPowerSeriesAlgHom k R).range ↔ ∀ n < 0, x.coeff n = 0 := by
  constructor
  · rintro ⟨p, rfl⟩ n hn
    exact (PowerSeries.coeff_coe p n).trans (if_pos hn)
  · intro hx
    refine ⟨PowerSeries.mk fun n => x.coeff n, HahnSeries.ext (funext fun n => ?_)⟩
    refine (PowerSeries.coeff_coe _ n).trans ?_
    split_ifs with hn
    · exact (hx n hn).symm
    · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.1 hn)]

/-- The map `R[[t]] → R((t))` is injective. -/
theorem ofPowerSeriesAlgHom_injective (k R : Type*) [CommRing k] [CommRing R] [Algebra k R] :
    Function.Injective (LaurentSeries.ofPowerSeriesAlgHom k R) :=
  HahnSeries.ofPowerSeries_injective

/-- A loop is an arc exactly when its coordinates have no coefficients of negative degree. -/
theorem mem_range_toLoopGroup_iff {R : Type*} [CommRing R] [Algebra k R] (g : LoopGroup k H R) :
    g ∈ (ArcGroup.toLoopGroup k H R).range ↔
      ∀ (h : H) (n : ℤ), n < 0 → (g.val.ofConv h : LaurentSeries R).coeff n = 0 :=
  (mem_range_pointsMap_iff _ (ofPowerSeriesAlgHom_injective k R) g).trans
    (forall_congr' fun _ => mem_range_ofPowerSeriesAlgHom_iff _)

/-- **Loops over a reduced ring.** If `R` is reduced, a loop over `R` that is an arc over the
algebraic closure of the residue field of every point of `Spec R` is an arc. -/
theorem mem_range_toLoopGroup {R : Type*} [CommRing R] [Algebra k R] [IsReduced R]
    (g : LoopGroup k H R)
    (hg : ∀ x : PrimeSpectrum R,
      LoopGroup.map k H ((IsScalarTower.toAlgHom k x.asIdeal.ResidueField
        (AlgebraicClosure x.asIdeal.ResidueField)).comp
          (IsScalarTower.toAlgHom k R x.asIdeal.ResidueField)) g ∈
        (ArcGroup.toLoopGroup k H (AlgebraicClosure x.asIdeal.ResidueField)).range) :
    g ∈ (ArcGroup.toLoopGroup k H R).range := by
  rw [mem_range_toLoopGroup_iff]
  intro h n hn
  refine IsReduced.eq_zero _ (nilpotent_iff_mem_prime.2 fun J hJ => ?_)
  have h1 := (mem_range_toLoopGroup_iff _).1 (hg ⟨J, hJ⟩) h n hn
  change algebraMap J.ResidueField (AlgebraicClosure J.ResidueField)
    (algebraMap R J.ResidueField ((g.val.ofConv h : LaurentSeries R).coeff n)) = 0 at h1
  rw [map_eq_zero] at h1
  exact (Ideal.algebraMap_residueField_eq_zero).1 h1

end ComplementaryLemmas
