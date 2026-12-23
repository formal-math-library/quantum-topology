import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.Band
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ChartPoint
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.OrderLattice
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.StableTwist

/-!
# Lattices of points in charts

Fix finitely many affine pieces of `X` with coordinates.  A chart at a point `x` of `X^I` over
`Spec R` is an affine chart around the graphs of `x` over one of the pieces that is a graph chart
for its coordinate.  In a chart a trivialised torsor has a lattice, and with a twist family the
submodules in a band have twist coordinates over `R`.

## Main definitions

* `AlgebraicGeometry.BeilinsonDrinfeld.ChartFamily`: finitely many pieces with coordinates.
* `AlgebraicGeometry.BeilinsonDrinfeld.ChartFamily.IsTwist`: functions on the pieces that span
  the powers of the coordinates and differ by units on overlaps.
* `AlgebraicGeometry.BeilinsonDrinfeld.Chart`: charts at a point.
* `AlgebraicGeometry.BeilinsonDrinfeld.Chart.lattice`: the lattice of a trivialised torsor.
* `AlgebraicGeometry.BeilinsonDrinfeld.Chart.coords`: its twist coordinates.

## Main results

* `AlgebraicGeometry.BeilinsonDrinfeld.Chart.lattice_pullbackOpen`: lattices are natural.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open BeilinsonDrinfeldGrassmannian (graphPoly IsGraphChart twistSubmodule)

namespace AlgebraicGeometry.BeilinsonDrinfeld

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- Finitely many affine pieces of `X`, each with a function as coordinate. -/
structure ChartFamily where
  /-- The number of pieces. -/
  q : ℕ
  /-- The functions on the pieces. -/
  A : Fin q → CommAlgCat.{u} k
  /-- The maps of the pieces to `X`. -/
  w : ∀ h, (Spec (.of (A h))).asOver (Spec (.of k)) ⟶ X
  /-- The coordinates. -/
  y : ∀ h, A h

variable {X}

/-- Functions `s` on the pieces whose spans contain the powers of the coordinates up to `L`, and
which on overlaps differ by units. -/
structure ChartFamily.IsTwist (𝒲 : ChartFamily X) (L : ℕ) {M : ℕ}
    (s : ∀ h, Fin M → 𝒲.A h) : Prop where
  /-- The powers of the coordinate are spanned. -/
  pow_mem_span : ∀ h j, j ≤ L → 𝒲.y h ^ j ∈ Submodule.span k (Set.range (s h))
  /-- The families differ by units on overlaps. -/
  exists_unit : ∀ (B : Type u) [CommRing B] [Algebra k B] (h h' : Fin 𝒲.q) (a : 𝒲.A h →ₐ[k] B)
    (a' : 𝒲.A h' →ₐ[k] B), algHomEquivSpec a ≫ 𝒲.w h = algHomEquivSpec a' ≫ 𝒲.w h' →
      ∃ u, IsUnit u ∧ ∀ c, a (s h c) = u * a' (s h' c)

variable {I : Type u} [Finite I] {R : Type u} [CommRing R] [Algebra k R]

/-- A **chart** at the point `x` of `X^I` over `Spec R`: an affine chart around the graphs over
one of the pieces, which is a graph chart for the coordinate of the piece. -/
structure Chart (𝒲 : ChartFamily X)
    (x : (Spec (.of R)).asOver (Spec (.of k)) ⟶ power X I) where
  /-- The piece. -/
  h : Fin 𝒲.q
  /-- The functions on the chart. -/
  S : Type u
  /-- They form a ring. -/
  [commRing : CommRing S]
  /-- They form an algebra over the ground field. -/
  [algebraField : Algebra k S]
  /-- They form an algebra over the base. -/
  [algebra : Algebra R S]
  /-- The two structures agree. -/
  [isScalarTower : IsScalarTower k R S]
  /-- The map to the piece. -/
  a : 𝒲.A h →ₐ[k] S
  /-- The sections. -/
  σ : I → S →ₐ[R] R
  /-- The chart is open around the graphs. -/
  isPointChart : IsPointChart (𝒲.w h) a x σ
  /-- The coordinate cuts out the graphs. -/
  isGraphChart : IsGraphChart (a (𝒲.y h)) ((@Finset.univ I (Fintype.ofFinite I)).toList.map σ)

namespace Chart

variable {𝒲 : ChartFamily X} {x : (Spec (.of R)).asOver (Spec (.of k)) ⟶ power X I}
  (C : Chart 𝒲 x)

/-- The functions on a chart form a ring. -/
instance instCommRing : CommRing C.S :=
  C.commRing

/-- The functions on a chart form an algebra over the ground field. -/
instance instAlgebraField : Algebra k C.S :=
  C.algebraField

/-- The functions on a chart form an algebra over the base. -/
instance instAlgebra : Algebra R C.S :=
  C.algebra

instance instIsScalarTower : IsScalarTower k R C.S :=
  C.isScalarTower

/-- The coordinate of the chart. -/
def coordinate : C.S :=
  C.a (𝒲.y C.h)

/-- The list of the sections. -/
def sections : List (C.S →ₐ[R] R) :=
  (@Finset.univ I (Fintype.ofFinite I)).toList.map C.σ

/-- The equation of the graphs. -/
abbrev eqn : C.S :=
  Polynomial.aeval C.coordinate (graphPoly C.coordinate C.sections)

/-- The functions outside the graphs. -/
abbrev K : Type u :=
  Localization.Away C.eqn

theorem mem_sections {t : C.S →ₐ[R] R} : t ∈ C.sections ↔ ∃ i, C.σ i = t := by
  simp [sections]

/-- The chart is a graph chart for its coordinate. -/
theorem isGraphChart_coordinate : IsGraphChart C.coordinate C.sections :=
  C.isGraphChart

/-- The equation is a divisor with projective quotients. -/
theorem isBandDivisor : BeilinsonDrinfeldGrassmannian.IsBandDivisor R C.eqn :=
  C.isGraphChart_coordinate.isBandDivisor

instance faithfulSMul : FaithfulSMul C.S C.K :=
  (faithfulSMul_iff_algebraMap_injective _ _).2 <|
    IsLocalization.injective C.K (M := Submonoid.powers C.eqn) <| by
      rintro _ ⟨j, rfl⟩
      rw [mem_nonZeroDivisors_iff]
      exact ⟨C.isBandDivisor.regular_pow j,
        fun s hs => C.isBandDivisor.regular_pow j s (by rwa [mul_comm])⟩

/-- The powers of the equation have quotients spanned by the low powers of the coordinate. -/
theorem exists_eq_sum_pow (e : ℕ) (z : C.S) :
    ∃ (b : Fin (e * Nat.card I) → R) (t : C.S),
      z = ∑ j, b j • C.coordinate ^ (j : ℕ) + C.eqn ^ e * t := by
  obtain ⟨⟨p, hp⟩, hpz⟩ :=
    (C.isGraphChart_coordinate.quotient_pow_bijective e).2 (Ideal.Quotient.mk _ z)
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 hpz.symm)
  have hlen : (List.replicate e C.sections).flatten.length = e * Nat.card I := by
    rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul, sections,
      List.length_map, Finset.length_toList, @Finset.card_univ I (Fintype.ofFinite I), @Nat.card_eq_fintype_card I (Fintype.ofFinite I)]
  have hdeg : p.degree < (e * Nat.card I : ℕ) := by
    rw [← hlen]
    exact Polynomial.mem_degreeLT.1 hp
  refine ⟨fun j => p.coeff j, t, ?_⟩
  have hsum : Polynomial.aeval C.coordinate p =
      ∑ j : Fin (e * Nat.card I), p.coeff j • C.coordinate ^ (j : ℕ) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => p.coeff j • C.coordinate ^ j)]
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    · exact Polynomial.aeval_eq_sum_range' ((Polynomial.natDegree_lt_iff_degree_lt hp0).2 hdeg) _
  rw [← hsum, mul_comm, eq_comm]
  exact (congrArg (_ + ·) ht).trans (add_sub_cancel _ _)

variable {M L : ℕ} {s : ∀ h, Fin M → 𝒲.A h}

/-- **The twist functions span modulo the powers of the equation.** -/
theorem exists_eq_sum_twist (hs : 𝒲.IsTwist L s) {e : ℕ} (he : e * Nat.card I ≤ L) (z : C.S) :
    ∃ (b : Fin M → R) (t : C.S), z = ∑ c, b c • C.a (s C.h c) + C.eqn ^ e * t := by
  obtain ⟨b, t, hz⟩ := C.exists_eq_sum_pow e z
  have hj : ∀ j : Fin (e * Nat.card I),
      C.coordinate ^ (j : ℕ) ∈ Submodule.span R (Set.range fun c => C.a (s C.h c)) := fun j => by
    have h := hs.pow_mem_span C.h j (j.2.le.trans he)
    have := Submodule.mem_map_of_mem (f := C.a.toLinearMap) h
    rw [Submodule.map_span, ← Set.range_comp] at this
    rw [coordinate, ← map_pow]
    exact Submodule.span_le_restrictScalars k R _ this
  obtain ⟨b', hb'⟩ := (Submodule.mem_span_range_iff_exists_fun R).1
    (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (b j) (hj j) :
      ∑ j, b j • C.coordinate ^ (j : ℕ) ∈ Submodule.span R (Set.range fun c => C.a (s C.h c)))
  exact ⟨b', t, by rw [hb']; exact hz⟩

variable [IsSeparated X.hom]

/-- The square relating the chart to the complement of the graphs. -/
theorem offChartMap_comp_inclusion :
    C.isPointChart.offChartMap (K := C.K) C.isGraphChart_coordinate (fun _ => C.mem_sections) ≫
        openInclusion (offGraphs x) =
      algHomEquivSpec (IsScalarTower.toAlgHom k C.S C.K) ≫ chartMap R (𝒲.w C.h) C.a :=
  C.isPointChart.offChartMap_comp _ _

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  (𝔐 : HopfAlgebra.MatrixModel k H)

/-- The restriction of a trivialised torsor to the chart. -/
def restrict (cls : TrivialisedTorsor.Class ((Spec (.of H)).asOver (Spec (.of k)))
    (openInclusion (offGraphs x))) :
    TrivialisedTorsor.Class ((Spec (.of H)).asOver (Spec (.of k)))
      (algHomEquivSpec (IsScalarTower.toAlgHom k C.S C.K)) :=
  cls.pullback (chartMap R (𝒲.w C.h) C.a)
    (C.isPointChart.offChartMap (K := C.K) C.isGraphChart_coordinate fun _ => C.mem_sections)
    C.offChartMap_comp_inclusion

/-- The lattice of a trivialised torsor in a chart. -/
def lattice (cls : TrivialisedTorsor.Class ((Spec (.of H)).asOver (Spec (.of k)))
    (openInclusion (offGraphs x))) : Submodule C.S (Fin 𝔐.n → C.K) :=
  𝔐.classLattice (C.restrict cls)

/-- The lattice is a lattice. -/
theorem isFrameLattice_lattice (cls : TrivialisedTorsor.Class
    ((Spec (.of H)).asOver (Spec (.of k))) (openInclusion (offGraphs x))) :
    HopfAlgebra.IsFrameLattice (C.lattice 𝔐 cls) :=
  𝔐.isFrameLattice_classLattice _

/-- The lattice is admissible. -/
theorem isAdmissible_lattice (cls : TrivialisedTorsor.Class
    ((Spec (.of H)).asOver (Spec (.of k))) (openInclusion (offGraphs x))) :
    HopfAlgebra.IsAdmissible k 𝔐.c (C.lattice 𝔐 cls) :=
  𝔐.isAdmissible_classLattice _

/-- The twist coordinates of a submodule of the band of width `m`. -/
def coords {n : ℕ} (s : ∀ h, Fin M → 𝒲.A h) (m : ℕ) (Λ : Submodule C.S (Fin n → C.K)) :
    Submodule R (ULift.{u} (Fin M) × Fin n → R) :=
  twistSubmodule R (fun c => C.a (s C.h c.down))
    (Λ.comap (HopfAlgebra.divPow C.K C.eqn n m))

variable {R' : Type u} [CommRing R'] [Algebra k R']
  {x' : (Spec (.of R')).asOver (Spec (.of k)) ⟶ power X I} {ψ : R →ₐ[k] R'}
  {C' : Chart 𝒲 x'} {φ : C.S →ₐ[k] C'.S}

/-- A map of charts inverts the equation outside the graphs. -/
theorem isUnit_map_eqn (hx : algHomEquivSpec ψ ≫ x = x')
    (hφ : algHomEquivSpec φ ≫ chartMap R (𝒲.w C.h) C.a =
      chartMap R' (𝒲.w C'.h) C'.a ≫ X ◁ algHomEquivSpec ψ) :
    IsUnit (algebraMap C'.S C'.K (φ C.eqn)) := by
  subst hx
  by_contra hunit
  obtain ⟨P, hP, hmem⟩ := Ideal.exists_le_maximal (Ideal.span {algebraMap C'.S C'.K (φ C.eqn)})
    (mt Ideal.span_singleton_eq_top.1 hunit)
  let z : PrimeSpectrum C'.S :=
    PrimeSpectrum.comap (algebraMap C'.S C'.K) ⟨P, hP.isPrime⟩
  have hz : (chartMap R' (𝒲.w C'.h) C'.a).left z ∈ offGraphs (algHomEquivSpec ψ ≫ x) :=
    (Set.ext_iff.1 (C'.isPointChart.range_algebraMap_eq_preimage (K := C'.K) C'.isGraphChart_coordinate
      fun _ => C'.mem_sections) z).1 ⟨_, rfl⟩
  have hz' := offGraphs_comp_le (algHomEquivSpec ψ) x hz
  have heq : (X ◁ algHomEquivSpec ψ).left ((chartMap R' (𝒲.w C'.h) C'.a).left z) =
      (chartMap R (𝒲.w C.h) C.a).left (PrimeSpectrum.comap φ.toRingHom z) :=
    (congrArg (fun g => g.left z) hφ).symm
  rw [Scheme.Hom.mem_preimage, heq] at hz'
  exact (C.isPointChart.mem_offGraphs_iff C.isGraphChart_coordinate (fun _ => C.mem_sections) _).1 hz'
    (hmem (Ideal.subset_span rfl))

/-- The map of the functions outside the graphs of a map of charts. -/
theorem exists_outsideMap (hx : algHomEquivSpec ψ ≫ x = x')
    (hφ : algHomEquivSpec φ ≫ chartMap R (𝒲.w C.h) C.a =
      chartMap R' (𝒲.w C'.h) C'.a ≫ X ◁ algHomEquivSpec ψ) :
    ∃ Φ : C.K →ₐ[k] C'.K, ∀ t, Φ (algebraMap C.S C.K t) = algebraMap C'.S C'.K (φ t) := by
  have hu : IsUnit (((algebraMap C'.S C'.K).comp φ.toRingHom) C.eqn) := C.isUnit_map_eqn hx hφ
  refine ⟨⟨IsLocalization.Away.lift C.eqn hu, fun r => ?_⟩,
    fun t => IsLocalization.Away.lift_eq C.eqn hu t⟩
  show IsLocalization.Away.lift C.eqn hu (algebraMap k C.K r) = _
  rw [IsScalarTower.algebraMap_apply k C.S C.K, IsLocalization.Away.lift_eq, RingHom.comp_apply]
  show algebraMap C'.S C'.K (φ (algebraMap k C.S r)) = _
  rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]

/-- **Lattices are natural in the chart.** -/
theorem lattice_pullbackOpen (hx : algHomEquivSpec ψ ≫ x = x')
    (hφ : algHomEquivSpec φ ≫ chartMap R (𝒲.w C.h) C.a =
      chartMap R' (𝒲.w C'.h) C'.a ≫ X ◁ algHomEquivSpec ψ)
    {Φ : C.K →ₐ[k] C'.K} (hΦ : ∀ t, Φ (algebraMap C.S C.K t) = algebraMap C'.S C'.K (φ t))
    (cls : TrivialisedTorsor.Class ((Spec (.of H)).asOver (Spec (.of k)))
      (openInclusion (offGraphs x))) :
    C'.lattice 𝔐 (cls.pullbackOpen (X ◁ algHomEquivSpec ψ) (hx ▸ offGraphs_comp_le _ x)) =
      HopfAlgebra.mapLattice C'.S Φ (C.lattice 𝔐 cls) := by
  have w : algHomEquivSpec Φ ≫ algHomEquivSpec (IsScalarTower.toAlgHom k C.S C.K) =
      algHomEquivSpec (IsScalarTower.toAlgHom k C'.S C'.K) ≫ algHomEquivSpec φ := by
    rw [← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
    exact congrArg _ (AlgHom.ext hΦ)
  rw [lattice, lattice, ← 𝔐.classLattice_pullback φ Φ w]
  congr 1
  rw [restrict, restrict, TrivialisedTorsor.Class.pullbackOpen,
    TrivialisedTorsor.Class.pullback_pullback, TrivialisedTorsor.Class.pullback_pullback]
  refine TrivialisedTorsor.Class.pullback_congr _ hφ.symm (hom_ext_openInclusion ?_) _
  rw [Category.assoc, openRestriction_comp_inclusion, reassoc_of% C'.offChartMap_comp_inclusion,
    Category.assoc, C.offChartMap_comp_inclusion, reassoc_of% w, hφ]

end Chart

end AlgebraicGeometry.BeilinsonDrinfeld
