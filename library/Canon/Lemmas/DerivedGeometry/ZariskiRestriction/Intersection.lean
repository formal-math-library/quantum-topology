import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothFlat
import Canon.Lemmas.DerivedGeometry.MappingPrestack.LocalizationHomology
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Homotopy
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Fibre.Local
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.Locality
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.RingTheory.TorsionBaseChange

/-!
# Inclusions of affine opens are flat

Let the dg points `y` and `z` be strongly initial in Zariski opens `P` and `Q`, with `Q` the
smaller, and let an edge from `y` to `z` lie over `φ : R ⟶ S`.  At finitely many cycles of `R`
whose images generate the unit ideal of `H₀(S)` the localisation of `R` gives a point of `Q`, so
the edge out of `z` to it inverts `φ` on homology up to powers of the cycle.  So `φ` is flat.

## Main results

* `DerivedGeometry.exists_span_seenPrimes_of_subset`: basic opens over the primes seen by a map.
* `DerivedGeometry.Prestack.homologyModuleMap_away_of_edge`: kernel and cokernel on homology.
* `DerivedGeometry.Prestack.exists_zeroCycles_of_edge`: the cycles.
* `DerivedGeometry.Prestack.isFlatMap_of_edge`: the inclusion of an affine open is flat.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory

set_option synthInstance.maxHeartbeats 100000

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- If the primes seen by a map of semifree algebras lie in an open, then so do those seen by maps
inverting one of finitely many elements whose images generate the unit ideal. -/
theorem exists_span_seenPrimes_of_subset {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {s t : (animatedAlgebras k) _⦋0⦌} (hs : s = (toAnimated k).app _ (algebraVertex R))
    (U : TopologicalSpace.Opens
      (PrimeSpectrum (pointRing (animatedAlgebras.piZero k) (𝟙 (animatedAlgebras k)) s)))
    (φ : R.1 ⟶ S.1) (e : SSet.Edge s t) (he : e.edge = ((algebraEdge φ).map (toAnimated k)).edge)
    (hsub : seenPrimes (animatedAlgebras.piZero k) e ⊆ (U : Set _)) :
    ∃ (n : ℕ) (a : Fin n → R.1.zeroHomology),
      Ideal.span (Set.range fun j => CommDGAlgCat.zeroHomologyMap φ (a j)) = ⊤ ∧
      ∀ (j : Fin n) (T : {R : CommDGAlgCat.{u} k // IsSemifree R}) (ψ : R.1 ⟶ T.1),
        IsUnit (CommDGAlgCat.zeroHomologyMap ψ (a j)) →
          ∀ (t' : (animatedAlgebras k) _⦋0⦌) (d : SSet.Edge s t'),
            d.edge = ((algebraEdge ψ).map (toAnimated k)).edge →
              seenPrimes (animatedAlgebras.piZero k) d ⊆ (U : Set _) := by
  subst hs
  rw [seenPrimes_congr _ e _ he] at hsub
  let m := (edgeMap (animatedAlgebras.piZero k) ((algebraEdge φ).map (toAnimated k))).hom.toRingHom
  let F := {c | PrimeSpectrum.basicOpen c ≤ U}
  have hF : Ideal.span (m '' F) = ⊤ := by
    by_contra h
    obtain ⟨q, hq, hFq⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨_, ⟨c, rfl⟩, hc, hcU⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        (hsub ⟨⟨q, hq.isPrime⟩, rfl⟩) U.isOpen
    exact hc (hFq (Ideal.subset_span ⟨c, hcU, rfl⟩))
  obtain ⟨T, hTF, hT⟩ := Submodule.mem_span_finite_of_mem_span
    ((Ideal.eq_top_iff_one _).1 hF : (1 : _) ∈ Submodule.span _ (m '' F))
  choose c hc using fun j : Fin T.card => hTF (T.equivFin.symm j).2
  let θ := zeroHomologyPointRing R
  let θ' := zeroHomologyPointRing S
  refine ⟨T.card, fun j => θ.symm (c j), ?_, fun j S' ψ hu t' d hd => ?_⟩
  · have h : ∀ j, CommDGAlgCat.zeroHomologyMap φ (θ.symm (c j)) = θ'.symm (m (c j)) := fun j => by
      refine θ'.injective ((edgeMap_zeroHomologyPointRing φ _).symm.trans ?_)
      rw [θ.apply_symm_apply, θ'.apply_symm_apply]
      rfl
    rw [show (fun j => CommDGAlgCat.zeroHomologyMap φ (θ.symm (c j))) =
      fun j => θ'.symm (m (c j)) from funext h]
    refine span_range_map θ'.symm.toAlgHom.toRingHom ((Ideal.eq_top_iff_one _).2 ?_)
    refine Submodule.span_mono ?_ hT
    intro x hx
    exact ⟨T.equivFin ⟨x, hx⟩, (hc _).2.trans (by simp)⟩
  · rw [seenPrimes_congr _ d _ hd]
    rintro _ ⟨q, rfl⟩
    refine (hc j).1 ?_
    show c j ∉ Ideal.comap _ q.asIdeal
    intro hq
    refine q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hq ?_)
    have h := edgeMap_zeroHomologyPointRing ψ (θ.symm (c j))
    rw [θ.apply_symm_apply] at h
    exact (congrArg IsUnit h).mpr (hu.map (zeroHomologyPointRing S'))

namespace Prestack

open CommDGAlgCat

local instance (A : CommDGAlgCat.{u} k) (n : ℤ) : AddCommGroup (A.homologyModule n) :=
  (A.homologyModule n).addCommGroup

local instance (A : CommDGAlgCat.{u} k) (n : ℤ) : AddCommMonoid (A.homologyModule n) :=
  (A.homologyModule n).addCommGroup.toAddCommMonoid

local instance (A : CommDGAlgCat.{u} k) (n : ℤ) : Module A.homologyZero (A.homologyModule n) :=
  (A.homologyModule n).module

/-- A class killed in the localisation at a cycle is killed by a power of it. -/
theorem exists_pow_smul_eq_zero_of_incl {A : CommDGAlgCat.{u} k} (c : A.zeroCycles) {q : ℤ}
    (x : A.homologyModule q) (h : homologyModuleMap (Localisation.incl c) q x = 0) :
    ∃ N : ℕ, zeroCycleClass A c ^ N • x = 0 := by
  obtain ⟨z, rfl⟩ := toHomologyModule_surjective q x
  rw [homologyModuleMap_toHomologyModule, toHomologyModule_eq_zero_iff] at h
  obtain ⟨N, hN⟩ := (Localisation.isHomologyLocalization_incl c q).2.2 _ z.2 h
  refine ⟨N, ?_⟩
  rw [← map_pow, ← toHomologyModule_mul, toHomologyModule_eq_zero_iff]
  exact hN

/-- A class of the localisation at a cycle is, up to a power of it, one of the algebra. -/
theorem exists_pow_smul_eq_of_incl {A : CommDGAlgCat.{u} k} (c : A.zeroCycles) {q : ℤ}
    (y : (Localisation.algebra c).homologyModule q) :
    ∃ (N : ℕ) (x : A.homologyModule q),
      homologyZeroMap (Localisation.incl c) (zeroCycleClass A c) ^ N • y =
        homologyModuleMap (Localisation.incl c) q x := by
  obtain ⟨y, rfl⟩ := toHomologyModule_surjective q y
  obtain ⟨N, z, hz, h⟩ := (Localisation.isHomologyLocalization_incl c q).2.1 y.1 y.2
  refine ⟨N, toHomologyModule A q ⟨z, hz⟩, ?_⟩
  rw [homologyZeroMap_zeroCycleClass, ← map_pow, ← map_pow, ← toHomologyModule_mul,
    homologyModuleMap_toHomologyModule, toHomologyModule_eq_iff]
  exact h

variable {Y : Prestack k}
  {P Q : Set (Y.points _⦋0⦌)} (hP : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj P)
  (hQ : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj Q)
  {y z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  {hyP : y ∈ (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1})
    {w | w.1.1 ∈ P}).obj (op ⦋0⦌)}
  (hy : InfinityCat.IsStronglyInitial (X := (InfinityCat.fullSubcomplex
    (dgPoints Y : SSet.{u + 1}) {w | w.1.1 ∈ P} : SSet.{u + 1})) ⟨y, hyP⟩)
  {hzQ : z ∈ (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1})
    {w | w.1.1 ∈ Q}).obj (op ⦋0⦌)}
  (hz : InfinityCat.IsStronglyInitial (X := (InfinityCat.fullSubcomplex
    (dgPoints Y : SSet.{u + 1}) {w | w.1.1 ∈ Q} : SSet.{u + 1})) ⟨z, hzQ⟩)
  {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} {φ : R.1 ⟶ S.1} (e : SSet.Edge y z)
  (he : (dgPoints.algebra Y).app _ e.edge = (algebraEdge φ).edge)

include hP hQ hy hz he in
set_option maxHeartbeats 800000 in
/-- Where the localisation of `R` at a cycle lands in the smaller open, `φ` is bijective on
homology up to powers of the cycle. -/
theorem homologyModuleMap_away_of_edge (a : R.1.zeroCycles)
    {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hw : w.1.1 ∈ Q) (ew : SSet.Edge y w)
    (hew : (dgPoints.algebra Y).app _ ew.edge =
      (algebraEdge (S := ⟨Localisation.algebra a, Localisation.isSemifree_algebra a R.2⟩)
        (Localisation.incl a)).edge) (q : ℤ) :
    (∀ x, homologyModuleMap φ q x = 0 → ∃ N : ℕ, zeroCycleClass R.1 a ^ N • x = 0) ∧
      ∀ x', ∃ (N : ℕ) (x : R.1.homologyModule q),
        homologyZeroMap φ (zeroCycleClass R.1 a) ^ N • x' = homologyModuleMap φ q x := by
  let L : {R : CommDGAlgCat.{u} k // IsSemifree R} :=
    ⟨Localisation.algebra a, Localisation.isSemifree_algebra a R.2⟩
  let L' : {R : CommDGAlgCat.{u} k // IsSemifree R} :=
    ⟨Localisation.algebra (zeroCyclesMap φ a), Localisation.isSemifree_algebra _ S.2⟩
  let u : R.1 ⟶ L.1 := Localisation.incl a
  let v : S.1 ⟶ L'.1 := Localisation.incl (zeroCyclesMap φ a)
  let χ : L.1 ⟶ L'.1 := Localisation.map φ a
  -- the edge from `z` to `w`
  obtain ⟨ez⟩ := hz.nonempty_edge ⟨w, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hw⟩
  let ez' := ez.map (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1}) _).ι
  let dz := ez'.map (dgPoints.algebra Y)
  obtain ⟨ψ, hψ⟩ := exists_algebraEdge_eq (R := S) (S := L)
    (SSet.Edge.mk dz.edge (dz.src_eq.trans (algebra_src_tgt e he).2)
      (dz.tgt_eq.trans (algebra_src_tgt ew hew).2))
  obtain ⟨ec, hec⟩ := exists_edge_comp e ez' he hψ.symm
  obtain ⟨H, h₀, h₁⟩ := exists_path_of_edges hP hy ec ew hec hew
  have hu : ∀ (p : ℤ) (x : R.1.homologyModule p),
      homologyModuleMap ψ p (homologyModuleMap φ p x) = homologyModuleMap u p x := fun p x =>
    (homologyModuleMap_comp_apply φ ψ x).trans (homologyModuleMap_eq_of_homotopy H h₀ h₁ p x)
  -- the pushforward of `z` to the localisation
  obtain ⟨w', ev, hev⟩ := exists_dgPoints_edge (algebra_src_tgt e he).2 v
  obtain ⟨ec', hec'⟩ := exists_edge_comp e ev he hev
  rw [show φ ≫ v = u ≫ χ from (Localisation.incl_map φ a).symm] at hec'
  obtain ⟨eχ, heχ⟩ := exists_edge_comparison ew ec' hew hec'
  obtain ⟨ez'', hez''⟩ := exists_edge_comp ez' eχ hψ.symm heχ
  obtain ⟨H', h₀', h₁'⟩ := exists_path_of_edges hQ hz ez'' ev hez'' hev
  have hv : ∀ x', homologyModuleMap χ q (homologyModuleMap ψ q x') = homologyModuleMap v q x' :=
    fun x' => (homologyModuleMap_comp_apply ψ χ x').trans
      (homologyModuleMap_eq_of_homotopy H' h₀' h₁' q x')
  have hcomp : ∀ x, homologyModuleMap χ q (homologyModuleMap u q x) =
      homologyModuleMap v q (homologyModuleMap φ q x) := fun x => by
    rw [homologyModuleMap_comp_apply, homologyModuleMap_comp_apply]
    exact congrArg (fun f : R.1 ⟶ L'.1 => homologyModuleMap f q x) (Localisation.incl_map φ a)
  refine LinearMap.bijective_away_of_localisations _ _ _ (homologyModuleMap v q) _ (hu q) hv hcomp
    ?_ (fun x => exists_pow_smul_eq_zero_of_incl a x) (exists_pow_smul_eq_of_incl a)
    fun x' => exists_pow_smul_eq_zero_of_incl (zeroCyclesMap φ a) x'
  exact Subtype.ext (congrArg Subtype.val
    (hu 0 ⟨(zeroCycleClass R.1 a).1, (zeroCycleClass R.1 a).2⟩) :)

include hP hQ hy hz he in
set_option maxHeartbeats 800000 in
/-- Finitely many cycles have images generating the unit ideal, with `φ` bijective on homology up
to powers of each. -/
theorem exists_zeroCycles_of_edge :
    ∃ (n : ℕ) (a : Fin n → R.1.zeroCycles),
      Ideal.span (Set.range fun j => homologyZeroMap φ (zeroCycleClass R.1 (a j))) = ⊤ ∧
      ∀ j q, (∀ x, homologyModuleMap φ q x = 0 →
          ∃ N : ℕ, zeroCycleClass R.1 (a j) ^ N • x = 0) ∧
        ∀ x', ∃ (N : ℕ) (x : R.1.homologyModule q),
          homologyZeroMap φ (zeroCycleClass R.1 (a j)) ^ N • x' = homologyModuleMap φ q x := by
  obtain ⟨U, hU⟩ := hQ y.1.1
  have hyR := (algebra_src_tgt e he).1
  have hs : Y.proj.app _ y.1.1 = (toAnimated k).app _ (algebraVertex R) :=
    (show Y.proj.app _ y.1.1 = (toAnimated k).app _ y.1.2 from y.2).trans
      (congrArg ((toAnimated k).app _) hyR)
  let e' := e.map ((dgPoints Y).ι ≫ fst _ _)
  have hzQ' : z.1.1 ∈ Q := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 hzQ
  obtain ⟨n, c, hc, hopen⟩ := exists_span_seenPrimes_of_subset (S := S) hs U φ (e'.map Y.proj)
    ((show Y.proj.app _ e.edge.1.1 = (toAnimated k).app _ e.edge.1.2 from e.edge.2).trans
      (congrArg ((toAnimated k).app _) he)) ((hU _ e').1 hzQ')
  choose a ha using fun j => Ideal.Quotient.mk_surjective (c j)
  have hcl : ∀ j, zeroClassEquiv R.1 (c j) = zeroCycleClass R.1 (a j) := fun j =>
    ha j ▸ zeroClassEquiv_toZeroHomology (a j)
  refine ⟨n, a, ?_, fun j q => ?_⟩
  · rw [show (fun j => homologyZeroMap φ (zeroCycleClass R.1 (a j))) =
      fun j => zeroClassEquiv S.1 (zeroHomologyMap φ (c j)) from funext fun j =>
        (congrArg (homologyZeroMap φ) (hcl j).symm).trans
          (zeroClassEquiv_zeroHomologyMap φ (c j)).symm]
    exact span_range_map (zeroClassEquiv S.1).toRingHom hc
  · let L : {R : CommDGAlgCat.{u} k // IsSemifree R} :=
      ⟨Localisation.algebra (a j), Localisation.isSemifree_algebra _ R.2⟩
    obtain ⟨w, ew, hew⟩ := exists_dgPoints_edge (S := L) hyR (Localisation.incl (a j))
    have hunit : IsUnit (zeroHomologyMap (B := L.1) (Localisation.incl (a j)) (c j)) := by
      rw [← isUnit_map_iff (zeroClassEquiv L.1), zeroClassEquiv_zeroHomologyMap, hcl,
        homologyZeroMap_zeroCycleClass]
      exact Localisation.isUnit_zeroCycleClass (a j)
    let ew' := ew.map ((dgPoints Y).ι ≫ fst _ _)
    have hseen := hopen j L (Localisation.incl (a j)) hunit _ (ew'.map Y.proj)
      ((show Y.proj.app _ ew.edge.1.1 = (toAnimated k).app _ ew.edge.1.2 from ew.edge.2).trans
        (congrArg ((toAnimated k).app _) hew))
    have hwQ : w.1.1 ∈ Q := (hU _ ew').2 hseen
    exact homologyModuleMap_away_of_edge hP hQ hy hz e he (a j) hwQ ew hew q

include hP hQ hy hz he in
/-- **The inclusion of an affine open in a larger one is a flat map of algebras.** -/
theorem isFlatMap_of_edge : IsFlatMap φ := by
  obtain ⟨n, a, ha, h⟩ := exists_zeroCycles_of_edge hP hQ hy hz e he
  have hring : ∀ j (s : S.1.homologyZero), ∃ (N : ℕ) (r : R.1.homologyZero),
      homologyZeroMap φ (zeroCycleClass R.1 (a j)) ^ N * s = homologyZeroMap φ r := fun j s => by
    obtain ⟨N, x, hx⟩ := (h j 0).2 ⟨s.1, s.2⟩
    exact ⟨N, ⟨x.1, x.2⟩, Subtype.ext (congrArg Subtype.val hx)⟩
  refine ⟨RingHom.flat_of_bijective_away _ _ ha (fun j r hr => ?_) hring, fun q =>
    LinearMap.IsSemilinearBaseChange.of_bijective_away _ _ ha hring
      (fun j => (h j q).1) fun j => (h j q).2⟩
  obtain ⟨N, hN⟩ := (h j 0).1 ⟨r.1, r.2⟩ (Subtype.ext (congrArg Subtype.val hr))
  exact ⟨N, Subtype.ext (congrArg Subtype.val hN)⟩

end Prestack

end DerivedGeometry

end
