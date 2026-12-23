import Canon.Lemmas.DerivedGeometry.MappingPrestack.FieldPoints
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.LocalHomology
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.SheafEdges
import Canon.Lemmas.InfinityCat.LeftFibrationLocality

/-!
# Conditions on the homology of sheaves are local

Let Zariski opens of a prestack contain all its points with values in fields.  Every dg point is
pushed into one of them along finitely many localisations at generators of the unit ideal of
`H₀`, so a quasi-coherent sheaf whose homology in some degree vanishes, or is finitely generated,
at all dg points in the opens has that property at every dg point.

## Main results

* `DerivedGeometry.Prestack.exists_dgPoints_edge`: maps of algebras push dg points forward.
* `DerivedGeometry.Prestack.exists_span_mem_open`: localisations land in the opens.
* `DerivedGeometry.Prestack.homologyVanishes_of_cover`,
  `DerivedGeometry.Prestack.hasFiniteHomology_of_cover`: locality.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

omit [Algebra ℚ k] in
/-- A dg point is pushed forward along every map of semifree algebras. -/
theorem exists_dgPoints_edge {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hy : (dgPoints.algebra Y).app _ y = algebraVertex R) (φ : R.1 ⟶ S.1) :
    ∃ (z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (e : SSet.Edge y z),
      (dgPoints.algebra Y).app _ e.edge = (algebraEdge φ).edge := by
  have hy₁ : y.1.2 = algebraVertex R := hy
  obtain ⟨f, hf₁, hf₂⟩ := SSet.leftFibrations.exists_lift_edge Y.property y.1.1
    ((toAnimated k).app _ (algebraEdge φ).edge) (by
      rw [← SSet.δ_naturality_apply, (algebraEdge φ).src_eq, ← hy₁]
      exact y.2.symm)
  let E : (dgPoints Y : SSet.{u + 1}) _⦋1⦌ := ⟨(f, (algebraEdge φ).edge), hf₂⟩
  have hE : (dgPoints Y : SSet.{u + 1}).δ 1 E = y :=
    Subtype.ext (Prod.ext hf₁ ((algebraEdge φ).src_eq.trans hy₁.symm))
  exact ⟨_, SSet.Edge.mk E hE rfl, rfl⟩

/-- Finitely many elements generating the unit ideal of `H₀(R)` are such that inverting one of
them leads into one of given opens covering the spectrum of the ring of the point of `R`. -/
theorem exists_span_seenPrimes {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {s : (animatedAlgebras k) _⦋0⦌} (hs : s = (toAnimated k).app _ (algebraVertex R))
    {ι : Type*} (U : ι → TopologicalSpace.Opens
      (PrimeSpectrum (pointRing (animatedAlgebras.piZero k) (𝟙 (animatedAlgebras k)) s)))
    (hU : ∀ q, ∃ i, q ∈ U i) :
    ∃ (n : ℕ) (a : Fin n → R.1.zeroHomology), Ideal.span (Set.range a) = ⊤ ∧
      ∀ (j : Fin n), ∃ i, ∀ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
        IsUnit (CommDGAlgCat.zeroHomologyMap φ (a j)) →
          ∀ (t : (animatedAlgebras k) _⦋0⦌) (e : SSet.Edge s t),
            e.edge = ((algebraEdge φ).map (toAnimated k)).edge →
              seenPrimes (animatedAlgebras.piZero k) e ⊆ (U i : Set _) := by
  subst hs
  obtain ⟨n, f, hf, hle⟩ := exists_fin_span_eq_top U hU
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = zeroHomologyPointRing R := ⟨_, rfl⟩
  refine ⟨n, fun j => θ.symm (f j), span_range_map θ.symm.toAlgHom.toRingHom hf, fun j => ?_⟩
  obtain ⟨i, hi⟩ := hle j
  refine ⟨i, fun S φ hu t e he => ?_⟩
  rw [seenPrimes_congr _ e _ he]
  rintro _ ⟨q, rfl⟩
  refine hi ?_
  show f j ∉ Ideal.comap _ q.asIdeal
  intro hq
  refine q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_comap.1 hq) ?_)
  have h := edgeMap_zeroHomologyPointRing φ (θ.symm (f j))
  rw [← hθ, θ.apply_symm_apply] at h
  exact (congrArg IsUnit h).mpr (hu.map (zeroHomologyPointRing S))

variable {ι : Type*} {P : ι → Set (Y.points _⦋0⦌)}
  (hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) Y.proj (P i))
  (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Y.proj x) → ∃ i, x ∈ P i)

include hcov

omit [Algebra ℚ k] in
/-- The opens of a cover see every prime of every point. -/
theorem exists_open_mem (x : Y.points _⦋0⦌) (U : ι → TopologicalSpace.Opens
      (PrimeSpectrum (pointRing (animatedAlgebras.piZero k) Y.proj x)))
    (hU : ∀ i (y : Y.points _⦋0⦌) (e : SSet.Edge x y), y ∈ P i ↔
      Set.range (PrimeSpectrum.comap (pointMap (animatedAlgebras.piZero k) Y.proj e).hom.toRingHom)
        ⊆ (U i : Set _))
    (q : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) Y.proj x)) : ∃ i, q ∈ U i := by
  obtain ⟨t, e, ht, he⟩ := exists_edge_field (Y.proj.app _ x) q
  obtain ⟨f, hf₁, hf₂⟩ := SSet.leftFibrations.exists_lift_edge Y.property x e.edge e.src_eq
  let e' : SSet.Edge x (Y.points.δ 0 f) := SSet.Edge.mk f hf₁ rfl
  have hend : Y.proj.app _ (Y.points.δ 0 f) = t :=
    (SSet.δ_naturality_apply Y.proj 0 f).trans ((congrArg _ hf₂).trans e.tgt_eq)
  obtain ⟨i, hi⟩ := hcov (Y.points.δ 0 f) (by
    change IsField (pointRing (animatedAlgebras.piZero k) (𝟙 (animatedAlgebras k))
      (Y.proj.app _ (Y.points.δ 0 f)))
    exact hend ▸ ht)
  let U' : ι → TopologicalSpace.Opens (PrimeSpectrum (pointRing (animatedAlgebras.piZero k)
    (𝟙 (animatedAlgebras k)) (Y.proj.app _ x))) := U
  have hsub : seenPrimes (animatedAlgebras.piZero k) e ⊆ (U' i : Set _) := by
    rw [seenPrimes_congr _ e (e'.map Y.proj) hf₂.symm]
    exact (hU i _ e').1 hi
  have : Nontrivial (pointRing (animatedAlgebras.piZero k) (𝟙 (animatedAlgebras k)) t) :=
    ht.nontrivial
  obtain ⟨q'⟩ := (inferInstance :
    Nonempty (PrimeSpectrum (pointRing (animatedAlgebras.piZero k) (𝟙 (animatedAlgebras k)) t)))
  exact ⟨i, he ⟨q', rfl⟩ ▸ hsub ⟨q', rfl⟩⟩

include hP

/-- At every dg point finitely many elements generate the unit ideal of `H₀` such that
pushforwards inverting one of them lie in one of the opens. -/
theorem exists_span_mem_open {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hy : (dgPoints.algebra Y).app _ y = algebraVertex R) :
    ∃ (n : ℕ) (a : Fin n → R.1.zeroHomology), Ideal.span (Set.range a) = ⊤ ∧
      ∀ (j : Fin n), ∃ i, ∀ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
        IsUnit (CommDGAlgCat.zeroHomologyMap φ (a j)) →
          ∀ (z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (e : SSet.Edge y z),
            (dgPoints.algebra Y).app _ e.edge = (algebraEdge φ).edge → z.1.1 ∈ P i := by
  choose U hU using fun i => hP i y.1.1
  have hs : Y.proj.app _ y.1.1 = (toAnimated k).app _ (algebraVertex R) :=
    (show Y.proj.app _ y.1.1 = (toAnimated k).app _ y.1.2 from y.2).trans
      (congrArg ((toAnimated k).app _) hy)
  obtain ⟨n, a, ha, h⟩ := exists_span_seenPrimes hs U (exists_open_mem hcov y.1.1 U hU)
  refine ⟨n, a, ha, fun j => (h j).imp fun i hi S φ hu z e he => ?_⟩
  let e' := e.map ((dgPoints Y).ι ≫ fst _ _)
  exact (hU i z.1.1 e').2 (hi S φ hu _ (e'.map Y.proj)
    ((show Y.proj.app _ e.edge.1.1 = (toAnimated k).app _ e.edge.1.2 from e.edge.2).trans
      (congrArg ((toAnimated k).app _) he)))

/-- The homology of a sheaf at a dg point is tested on localisations in the opens. -/
theorem exists_local_homology (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ∃ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (M : SemifreeModule R.1.obj),
      valueTuple Y F y = oneTuple R M ∧
        ∃ (m : ℕ) (a : Fin m → R.1.zeroHomology)
          (S : Fin m → {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : ∀ j, R.1 ⟶ (S j).1)
          (N : ∀ j, SemifreeModule (S j).1.obj), Ideal.span (Set.range a) = ⊤ ∧ ∀ j,
          (letI := (CommDGAlgCat.zeroHomologyMap (φ j)).toRingHom.toAlgebra;
            IsLocalization.Away (a j) (S j).1.zeroHomology) ∧
          (∃ z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌, (∃ i, z.1.1 ∈ P i) ∧
            valueTuple Y F z = oneTuple (S j) (N j)) ∧
          ∀ n, ∃ g : M.toDGModule.homology n →ₛₗ[(CommDGAlgCat.zeroHomologyMap (φ j)).toRingHom]
            (N j).toDGModule.homology n, g.IsSemilinearBaseChange := by
  obtain ⟨R, hy⟩ : ∃ R, (dgPoints.algebra Y).app _ y = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  obtain ⟨M, hM⟩ := exists_valueTuple_eq F hy
  obtain ⟨m, a, ha, hopen⟩ := exists_span_mem_open hP hcov hy
  choose S φ hφ hloc using fun j => exists_localisation_model R (a j)
  choose z e he using fun j => exists_dgPoints_edge hy (φ j)
  choose M' N hM' hN hg using fun j => exists_homology_baseChange F (e j) (hφ j) (he j)
  refine ⟨R, M, hM, m, a, S, φ, N, ha, fun j => ⟨hloc j, ⟨z j, ?_, hN j⟩, ?_⟩⟩
  · obtain ⟨i, hi⟩ := hopen j
    have hu : IsUnit (CommDGAlgCat.zeroHomologyMap (φ j) (a j)) := by
      let := (CommDGAlgCat.zeroHomologyMap (φ j)).toRingHom.toAlgebra
      have := hloc j
      exact IsLocalization.Away.algebraMap_isUnit (S := (S j).1.zeroHomology) (a j)
    exact ⟨i, hi (S j) (φ j) hu (z j) (e j) (he j)⟩
  · obtain rfl : M' j = M :=
      congrFun (eq_of_heq (SemifreeTuple.mk.injEq .. |>.mp ((hM' j).symm.trans hM)).2.2) 0
    exact hg j

/-- Homology in one degree that vanishes in the opens vanishes everywhere. -/
theorem homologyVanishes_of_cover (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (n : ℤ)
    (h : ∀ z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌, (∃ i, z.1.1 ∈ P i) →
      ∀ a, ((valueTuple Y F z).obj a).toDGModule.HomologyVanishes n)
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ∀ a, ((valueTuple Y F y).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨R, M, hM, m, a, S, φ, N, ha, hloc⟩ := exists_local_homology hP hcov F y
  rw [hM]
  intro _
  refine (DGModule.homologyVanishes_iff_subsingleton n).2 ?_
  choose g hg using fun j => (hloc j).2.2 n
  refine LinearMap.IsSemilinearBaseChange.subsingleton_of_localisation a ha hg
    (fun j => (hloc j).1) fun j => ?_
  obtain ⟨z, hz, hN⟩ := (hloc j).2.1
  have hv := h z hz
  rw [hN] at hv
  exact (DGModule.homologyVanishes_iff_subsingleton n).1 (hv 0)

/-- Homology in one degree that is finitely generated in the opens is so everywhere. -/
theorem hasFiniteHomology_of_cover (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (n : ℤ)
    (h : ∀ z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌, (∃ i, z.1.1 ∈ P i) →
      ∀ a, ((valueTuple Y F z).obj a).toDGModule.HasFiniteHomology n)
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ∀ a, ((valueTuple Y F y).obj a).toDGModule.HasFiniteHomology n := by
  obtain ⟨R, M, hM, m, a, S, φ, N, ha, hloc⟩ := exists_local_homology hP hcov F y
  rw [hM]
  intro _
  refine (DGModule.hasFiniteHomology_iff_finite n).2 ?_
  choose g hg using fun j => (hloc j).2.2 n
  refine LinearMap.IsSemilinearBaseChange.finite_of_localisation a ha hg
    (fun j => (hloc j).1) fun j => ?_
  obtain ⟨z, hz, hN⟩ := (hloc j).2.1
  have hv := h z hz
  rw [hN] at hv
  exact (DGModule.hasFiniteHomology_iff_finite n).1 (hv 0)

end DerivedGeometry.Prestack

end
