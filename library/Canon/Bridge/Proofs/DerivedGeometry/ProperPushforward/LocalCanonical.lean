import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.DerivedGeometry.CanonicalModule.Localisation
import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.Coordinates
import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.LevelZero
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.BasicOpen
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.ChartLocality

/-!
# The canonical sheaf is recognised locally

Linear maps from the top forms to the homology of the values of a sheaf at the affine opens,
natural in restrictions, identify this homology with that of the canonical sheaf as soon as, after
localising at generators of the unit ideal, they are bijective and the homology vanishes in the other
degrees.
On a scheme smooth of relative dimension `d` it is enough to check this at the affine opens with
`d` coordinates.

## Main results

* `DerivedGeometry.Prestack.hasCanonicalHomology_of_locally`.
* `DerivedGeometry.Prestack.exists_coordinates`: coordinates near each affine open.
* `DerivedGeometry.Prestack.hasCanonicalHomology_of_coordinates`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {X : Prestack k}

/-- The homology algebra at level zero of the value of a sheaf at a dg point. -/
abbrev levelRing (F : (QCoh X : SSet.{u + 1}) _⦋0⦌) (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌) :
    Type u :=
  (levelZeroTuple ((sheafSection F).app _ y)).alg.zeroHomology

/-- An element of `H₀` of a chart is inverted by a flat map of charts. -/
theorem exists_basicOpen_edge (y : AffineChart X)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hR : y.algebra = R) (r : R.1.zeroHomology) :
    ∃ (z : AffineChart X) (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1)
      (E : SSet.Edge (X := (dgPoints X : SSet.{u + 1})) y.1 z.1),
      IsFlatMap φ ∧ (letI := (zeroHomologyMap φ).toRingHom.toAlgebra;
        IsLocalization.Away r S.1.zeroHomology) ∧
      (dgPoints.algebra X).app _ E.edge = (algebraEdge φ).edge := by
  subst hR
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨z, h, ⟨E, hE⟩, -⟩ := exists_basicOpen (isEquivalence_toAnimated k) y a
  exact ⟨z, z.algebra, _, E, isFlatMap_incl_comp_eqToHom a h.symm,
    isLocalization_incl_comp_eqToHom a h.symm, hE⟩

set_option maxHeartbeats 400000 in
/-- An element of the level-zero ring of an affine open is inverted by a restriction, along which
the homology of the values of a sheaf is semilinear with torsion as kernel. -/
theorem exists_levelZero_basicOpen (F : (QCoh X : SSet.{u + 1}) _⦋0⦌)
    (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌) (hy : IsAffineOpenPoint X y.1.1)
    (r : levelRing F y) :
    ∃ (z : (dgPoints X : SSet.{u + 1}) _⦋0⦌) (E : SSet.Edge y z), IsAffineOpenPoint X z.1.1 ∧
      (letI := (zeroHomologyMap (levelZeroMap (E.map (sheafSection F))).algHom).toRingHom.toAlgebra;
        IsLocalization.Away r (levelRing F z)) ∧
      ∀ i, ∃ j, (levelZeroMap (E.map (sheafSection F))).indexHom i = some j ∧
        ∀ n, ∃ g : ((levelZeroTuple ((sheafSection F).app _ y)).obj i).homology n
            →ₛₗ[(zeroHomologyMap (levelZeroMap (E.map (sheafSection F))).algHom).toRingHom]
            ((levelZeroTuple ((sheafSection F).app _ z)).obj j).homology n,
          (∀ x, ∃ x' : ((levelZeroTuple ((sheafSection F).app _ z)).obj j).cycles n,
            ((levelZeroMap (E.map (sheafSection F))).maps j).single i n x.1 x.2.1 = x'.1 ∧
              g (QuotientAddGroup.mk x) = QuotientAddGroup.mk x') ∧
          ∀ c, g c = 0 → ∃ m : ℕ, r ^ m • c = 0 := by
  have hR : AffineChart.algebra (⟨y, hy⟩ : AffineChart X) =
      algebraOf ((moduleFamilyToAlgebra k).app _ ((sheafSection F).app _ y)) :=
    congrArg algebraOf (congrArg Prod.fst
      (congrArg (fun a => a.app (op ⦋0⦌) y) (sectionMap_proj F))).symm
  obtain ⟨z, S, φ, E, hflat, hloc, hE⟩ :=
    exists_basicOpen_edge ⟨y, hy⟩ hR ((levelZeroEquiv _).symm r)
  have hproj := congrArg (fun a => a.app (op ⦋1⦌) E.edge) (sectionMap_proj F)
  have hsingle : (E.map (sheafSection F)).edge ∈ (singleModules k).obj (op ⦋1⦌) :=
    (mem_ofSimplex_vertex_iff _ _).2 ((congrArg Prod.snd hproj).trans rfl)
  have hco : InfinityCat.IsCoCartesianEdge (moduleFamilyProj k) (E.map (sheafSection F)).edge :=
    isCoCartesianEdge_sectionMap F E.edge
  have hφ : (moduleFamilyToAlgebra k).app _ (E.map (sheafSection F)).edge = (algebraEdge φ).edge :=
    (congrArg Prod.fst hproj).trans hE
  exact ⟨z.1, E, z.2,
    exists_levelZero_localisation (E.map (sheafSection F)) hsingle hco φ hflat hφ r hloc⟩

/-- **The homology of the canonical sheaf is recognised locally.**  Let linear maps from the `d`-forms to the
homology of degree `n` be natural in the affine opens, whose differentials are finite projective,
and let every affine open have generators of the unit ideal all of whose localisations lie in `S`.
If on `S` the maps are bijective and the other homology vanishes, the sheaf has the homology of the
canonical sheaf. -/
theorem hasCanonicalHomology_of_locally (F : (QCoh X : SSet.{u + 1}) _⦋0⦌) (d : ℕ) (n : ℤ)
    (L : ∀ y : (dgPoints X : SSet.{u + 1}) _⦋0⦌, IsAffineOpenPoint X y.1.1 →
      ∀ a : Fin (levelZeroTuple ((sheafSection F).app _ y)).index.card,
        canonicalModule k (levelRing F y) d →ₗ[levelRing F y]
          ((levelZeroTuple ((sheafSection F).app _ y)).obj a).homology n)
    (hnat : ∀ y y' hy hy' (e : SSet.Edge (X := (dgPoints X : SSet.{u + 1})) y y') a b,
      (levelZeroMap (e.map (sheafSection F))).indexHom a = some b →
      ∀ (x : ((levelZeroTuple ((sheafSection F).app _ y)).obj a).cycles n)
        (x' : ((levelZeroTuple ((sheafSection F).app _ y')).obj b).cycles n),
        ((levelZeroMap (e.map (sheafSection F))).maps b).single a n x.1 x.2.1 = x'.1 →
        ∀ ω, L y hy a ω = QuotientAddGroup.mk x →
          L y' hy' b (canonicalModuleMap
            (zeroHomologyMap (levelZeroMap (e.map (sheafSection F))).algHom) d ω) =
            QuotientAddGroup.mk x')
    (hproj : ∀ y : (dgPoints X : SSet.{u + 1}) _⦋0⦌, IsAffineOpenPoint X y.1.1 →
      Module.Finite (levelRing F y) Ω[levelRing F y⁄k] ∧
        Module.Projective (levelRing F y) Ω[levelRing F y⁄k])
    (S : Set ((dgPoints X : SSet.{u + 1}) _⦋0⦌))
    (hS : ∀ y : (dgPoints X : SSet.{u + 1}) _⦋0⦌, IsAffineOpenPoint X y.1.1 →
      ∃ (m : ℕ) (g : Fin m → levelRing F y), Ideal.span (Set.range g) = ⊤ ∧
        ∀ (j : Fin m) z, IsAffineOpenPoint X z.1.1 → ∀ e : SSet.Edge y z,
          (letI := (zeroHomologyMap
              (levelZeroMap (e.map (sheafSection F))).algHom).toRingHom.toAlgebra;
            IsLocalization.Away (g j) (levelRing F z)) → z ∈ S)
    (hgood : ∀ z hz, z ∈ S → ∀ a, Function.Bijective (L z hz a) ∧
      ∀ m : ℤ, m ≠ n → ((levelZeroTuple ((sheafSection F).app _ z)).obj a).HomologyVanishes m) :
    HasCanonicalHomology (sheafSection F) {y | IsAffineOpenPoint X y.1.1} d n := by
  have key : ∀ y hy a, Function.Bijective (L y hy a) ∧
      ∀ m : ℤ, m ≠ n → ((levelZeroTuple ((sheafSection F).app _ y)).obj a).HomologyVanishes m := by
    intro y hy a
    obtain ⟨ι, g, hg, hin⟩ := hS y hy
    choose z E hz hloc hpos using fun j => exists_levelZero_basicOpen F y hy (g j)
    choose b hb hmaps using fun j => hpos j a
    choose p hp hker using hmaps
    have hzS : ∀ j, z j ∈ S := fun j => hin j (z j) (hz j) (E j) (hloc j)
    refine ⟨?_, fun m hm => (DGModule.homologyVanishes_iff_subsingleton m).2 ?_⟩
    · obtain ⟨hfin, hpr⟩ := hproj y hy
      refine LinearMap.bijective_of_away hg (L y hy a)
        (fun j => canonicalModuleMap
          (zeroHomologyMap (levelZeroMap ((E j).map (sheafSection F))).algHom) d)
        (fun j => p j n) (fun j => L (z j) (hz j) (b j)) (fun j ω => ?_)
        (fun j => (hgood _ (hz j) (hzS j) (b j)).1)
        (fun j => canonicalModuleMap_away _ (g j) (hloc j) d) fun j => hker j n
      obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (L y hy a ω)
      obtain ⟨x', hx', hpx⟩ := hp j n x
      rw [hnat y (z j) hy (hz j) (E j) a (b j) (hb j) x x' hx' ω hx.symm, ← hx, hpx]
    · refine subsingleton_of_forall_eq 0 fun c => (Submodule.mem_bot (levelRing F y)).1 ?_
      refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ _ hg c ?_
      rintro ⟨_, j, rfl⟩
      have := (DGModule.homologyVanishes_iff_subsingleton m).1
        ((hgood _ (hz j) (hzS j) (b j)).2 m hm)
      obtain ⟨i, hi⟩ := hker j m c (Subsingleton.elim _ _)
      exact ⟨i, (Submodule.mem_bot _).2 hi⟩
  refine ⟨fun y hy a => (LinearEquiv.ofBijective (L y hy a) (key y hy a).1).symm,
    fun y hy a => (key y hy a).2, fun y y' hy hy' e a b hab x x' hxx' => ?_⟩
  rw [LinearEquiv.symm_apply_eq]
  refine (hnat y y' hy hy' e a b hab x x' hxx' _ ?_).symm
  exact (LinearEquiv.ofBijective (L y hy a) (key y hy a).1).apply_symm_apply _

/-- The ring at level zero of an affine open is the ring of its point. -/
theorem nonempty_levelRing_algEquiv (F : (QCoh X : SSet.{u + 1}) _⦋0⦌)
    (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌) (hy : IsAffineOpenPoint X y.1.1) :
    Nonempty (levelRing F y ≃ₐ[k] pointRing (animatedAlgebras.piZero k) X.proj y.1.1) := by
  have hR : algebraOf ((moduleFamilyToAlgebra k).app _ ((sheafSection F).app _ y)) =
      AffineChart.algebra (⟨y, hy⟩ : AffineChart X) :=
    congrArg algebraOf (congrArg Prod.fst
      (congrArg (fun a => a.app (op ⦋0⦌) y) (sectionMap_proj F)))
  obtain ⟨c⟩ : Nonempty (levelRing F y ≃ₐ[k]
      (AffineChart.algebra (⟨y, hy⟩ : AffineChart X)).1.zeroHomology) :=
    hR ▸ ⟨(levelZeroEquiv _).symm⟩
  exact ⟨c.trans (AffineChart.piZeroEquiv (⟨y, hy⟩ : AffineChart X))⟩

variable {d : ℕ} {X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  {e : (classicalPoints X.obj).left ⟶ schemePointsNerve X₀}
  (he : IsUnderlyingScheme X.obj X₀ e)
  (hd : AlgebraicGeometry.SmoothOfRelativeDimension d X₀.hom)

include he hd

/-- On a scheme smooth of relative dimension `d` the ring of an affine open is smooth and has
generators of the unit ideal on whose localisations `d` functions are coordinates. -/
theorem exists_coordinates (F : (QCoh X : SSet.{u + 1}) _⦋0⦌)
    (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌) (hy : IsAffineOpenPoint X y.1.1) :
    Algebra.Smooth k (levelRing F y) ∧
      ∃ (m : ℕ) (g : Fin m → levelRing F y), Ideal.span (Set.range g) = ⊤ ∧
        ∀ (j : Fin m) (B : Type u) [CommRing B] [Algebra (levelRing F y) B] [Algebra k B]
          [IsScalarTower k (levelRing F y) B] [IsLocalization.Away (g j) B],
          ∃ (r : Fin d → B) (b : Module.Basis (Fin d) B Ω[B⁄k]),
            ∀ i, b i = KaehlerDifferential.D k B (r i) := by
  obtain ⟨c⟩ := nonempty_levelRing_algEquiv F y hy
  obtain ⟨G, hG⟩ := exists_openImmersion_of_isAffineOpenPoint he y.1.1 hy
  have := hd
  have : AlgebraicGeometry.Smooth X₀.hom :=
    AlgebraicGeometry.SmoothOfRelativeDimension.smooth d X₀.hom
  have := (smooth_left_comp_hom_iff G).1 inferInstance
  refine ⟨Algebra.Smooth.of_equiv c.symm, Algebra.exists_basis_D_of_locally ?_⟩
  have h := (RingHom.locally_respectsIso
    RingHom.isStandardSmoothOfRelativeDimension_respectsIso).1 _ c.symm.toRingEquiv
      (locally_standardSmooth_of_isAffineOpenPoint he hd hy)
  exact (show c.symm.toRingEquiv.toRingHom.comp (algebraMap k _) = algebraMap k (levelRing F y) from
    RingHom.ext c.symm.commutes) ▸ h

/-- **The canonical sheaf of a smooth scheme is recognised at coordinates.**  Natural linear maps
from the `d`-forms to the homology of degree `n` that are bijective, the other homology vanishing,
at the affine opens with `d` coordinates identify it with that of the canonical sheaf. -/
theorem hasCanonicalHomology_of_coordinates (F : (QCoh X : SSet.{u + 1}) _⦋0⦌) (n : ℤ)
    (L : ∀ y : (dgPoints X : SSet.{u + 1}) _⦋0⦌, IsAffineOpenPoint X y.1.1 →
      ∀ a : Fin (levelZeroTuple ((sheafSection F).app _ y)).index.card,
        canonicalModule k (levelRing F y) d →ₗ[levelRing F y]
          ((levelZeroTuple ((sheafSection F).app _ y)).obj a).homology n)
    (hnat : ∀ y y' hy hy' (e : SSet.Edge (X := (dgPoints X : SSet.{u + 1})) y y') a b,
      (levelZeroMap (e.map (sheafSection F))).indexHom a = some b →
      ∀ (x : ((levelZeroTuple ((sheafSection F).app _ y)).obj a).cycles n)
        (x' : ((levelZeroTuple ((sheafSection F).app _ y')).obj b).cycles n),
        ((levelZeroMap (e.map (sheafSection F))).maps b).single a n x.1 x.2.1 = x'.1 →
        ∀ ω, L y hy a ω = QuotientAddGroup.mk x →
          L y' hy' b (canonicalModuleMap
            (zeroHomologyMap (levelZeroMap (e.map (sheafSection F))).algHom) d ω) =
            QuotientAddGroup.mk x')
    (hgood : ∀ z hz (r : Fin d → levelRing F z)
      (b : Module.Basis (Fin d) (levelRing F z) Ω[levelRing F z⁄k]),
      (∀ i, b i = KaehlerDifferential.D k (levelRing F z) (r i)) →
      ∀ a, Function.Bijective (L z hz a) ∧
        ∀ m : ℤ, m ≠ n → ((levelZeroTuple ((sheafSection F).app _ z)).obj a).HomologyVanishes m) :
    HasCanonicalHomology (sheafSection F) {y | IsAffineOpenPoint X y.1.1} d n := by
  refine hasCanonicalHomology_of_locally F d n L hnat (fun y hy => ?_)
    {z | ∃ (r : Fin d → levelRing F z)
      (b : Module.Basis (Fin d) (levelRing F z) Ω[levelRing F z⁄k]),
      ∀ i, b i = KaehlerDifferential.D k (levelRing F z) (r i)} (fun y hy => ?_)
    fun z hz ⟨r, b, hb⟩ => hgood z hz r b hb
  · have := (exists_coordinates he hd F y hy).1
    exact ⟨inferInstance, inferInstance⟩
  · obtain ⟨-, m, g, hg, hB⟩ := exists_coordinates he hd F y hy
    refine ⟨m, g, hg, fun j z _ E hloc => ?_⟩
    let := (zeroHomologyMap (levelZeroMap (E.map (sheafSection F))).algHom).toRingHom.toAlgebra
    have : IsScalarTower k (levelRing F y) (levelRing F z) := IsScalarTower.of_algebraMap_eq
      fun x => ((zeroHomologyMap (levelZeroMap (E.map (sheafSection F))).algHom).commutes x).symm
    have : IsLocalization.Away (g j) (levelRing F z) := hloc
    exact hB j (levelRing F z)

end DerivedGeometry.Prestack

end
