import Canon.DerivedGeometry.AtlasAmplitude
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.DG.ModuleDegrees
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyDetection
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.DerivedGeometry.BaseChange.PointSlice
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasCover
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothPointInvariance
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.LocalHomology
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.SheafEdges
import Canon.Lemmas.InfinityCat.CechConerveEdge
import Canon.Lemmas.InfinityCat.HoEquivalence

/-!
# Degrees of the homology of sheaves are read on a smooth atlas

Along a map of dg points the values of a sheaf are base changes.  So connectivity passes along all
maps and vanishing of homology in a degree along flat ones, and the latter descends along flat
maps that together see every prime.  A smooth atlas supplies such maps from each point to points
under its members, flat over the members when the point is smooth.  Hence a sheaf has connective,
or coconnective, pullback to a smooth atlas exactly when it has connective, or coconnective,
values at all smooth dg points.

## Main results

* `DerivedGeometry.Prestack.homologyVanishes_of_seen`: detection along flat maps of dg points.
* `DerivedGeometry.Prestack.connective_valueTuple_of_mem_atlasConnective`: connectivity on an atlas
  gives connectivity at all dg points.
* `DerivedGeometry.Prestack.atlasConnective_eq`, `DerivedGeometry.Prestack.atlasCoconnective_eq`:
  the two conditions do not depend on the atlas.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

namespace LinearMap.IsSemilinearBaseChange

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A base change of the zero module is zero. -/
theorem subsingleton_target {S N : Type*} [CommRing S] [AddCommGroup N] [Module S N]
    {φ : R →+* S} {g : M →ₛₗ[φ] N} (hg : g.IsSemilinearBaseChange) [Subsingleton M] :
    Subsingleton N := by
  let := φ.toAlgebra
  exact ((isSemilinearBaseChange_iff g).1 hg).2.subsingleton

end LinearMap.IsSemilinearBaseChange

namespace InfinityCat

variable {X Z : SSet.{u}} {F : X ⟶ Z}

/-- An edge whose class is an isomorphism is invertible. -/
theorem isInvertibleEdge_of_isIso_class [Quasicategory X] {x y : X _⦋0⦌} (e : SSet.Edge x y)
    (h : IsIso (homMk (V := (truncation 2).obj X) e.toTruncated)) : IsInvertibleEdge e := by
  obtain ⟨J⟩ := SSet.nonempty_invStruct_of_isIso_homMk e h
  exact ⟨J.inv, J.inv, ⟨J.homInvId⟩, ⟨J.invHomId⟩⟩

/-- An equivalence meets every vertex up to an invertible edge. -/
theorem IsEquivalence.exists_edge_to_app (hF : IsEquivalence F) (z : Z _⦋0⦌) :
    ∃ (x : X _⦋0⦌) (j : SSet.Edge z (F.app _ x)), IsInvertibleEdge j := by
  obtain ⟨hX, hZ, -⟩ := id hF
  have := isEquivalence_hoFunctor_map hF
  obtain ⟨⟨⟨x⟩⟩, ⟨m⟩⟩ := Functor.EssSurj.mem_essImage
    (F := (hoFunctor.map F).toFunctor) (Truncated.HomotopyCategory.mk z)
  obtain ⟨j, hj⟩ := TwoCells.exists_homMk_eq (E := Z) (x := z) (y := F.app _ x) m.inv
  refine ⟨x, j, isInvertibleEdge_of_isIso_class j ?_⟩
  rw [hj]
  exact m.isIso_inv

/-- An equivalence is full on edges. -/
theorem IsEquivalence.exists_edge_lift (hF : IsEquivalence F) {x x' : X _⦋0⦌} {z : Z _⦋0⦌}
    (f : SSet.Edge (F.app _ x) z) (j : SSet.Edge z (F.app _ x')) :
    ∃ e : SSet.Edge x x', Nonempty (SSet.Edge.CompStruct f j (e.map F)) := by
  obtain ⟨hX, hZ, -⟩ := id hF
  have := isEquivalence_hoFunctor_map hF
  obtain ⟨m, hm⟩ := (hoFunctor.map F).toFunctor.map_surjective
    (homMk (V := (truncation 2).obj Z) f.toTruncated ≫ homMk j.toTruncated :
      (hoFunctor.map F).toFunctor.obj (Truncated.HomotopyCategory.mk x) ⟶
        (hoFunctor.map F).toFunctor.obj (Truncated.HomotopyCategory.mk x'))
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq (E := X) m
  exact ⟨e, (TwoCells.nonempty_compStruct_iff _ _ _).2
    (hm.symm.trans (hoFunctor_map_homMk F e))⟩

end InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

variable [Algebra ℚ k]

namespace Prestack

variable {Y : Prestack k}

omit [Algebra ℚ k] in
/-- A map of dg points is that of a map of semifree algebras. -/
theorem exists_algebraEdge_of_edge {w z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (e : SSet.Edge w z) {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : (dgPoints.algebra Y).app _ w = algebraVertex R) :
    ∃ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      (dgPoints.algebra Y).app _ e.edge = (algebraEdge φ).edge ∧
      Y.proj.app _ (e.map (dgPoints.point Y)).edge =
        ((algebraEdge φ).map (toAnimated k)).edge := by
  obtain ⟨S, hS⟩ := exists_algebraVertex_eq ((dgPoints.algebra Y).app _ z)
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq ((e.map (dgPoints.algebra Y)).ofEq hR hS.symm)
  exact ⟨S, φ, hφ.symm, e.edge.2.trans (congrArg ((toAnimated k).app _) hφ.symm)⟩

variable (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)

/-- Connectivity of the values of a sheaf passes along all maps of dg points. -/
theorem connective_valueTuple_of_edge (hM : IsCoCartesianFibration (moduleFamilyProj k))
    {w z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge w z)
    (h : ∀ a, ∀ n : ℤ, n < 0 → ((valueTuple Y F w).obj a).toDGModule.HomologyVanishes n) :
    ∀ a, ∀ n : ℤ, n < 0 → ((valueTuple Y F z).obj a).toDGModule.HomologyVanishes n := by
  let x : (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) _⦋1⦌ :=
    ⟨(sectionMap Y F).app _ e.edge, (mem_ofSimplex_vertex_iff _ _).2
      ((congrArg Prod.snd (congrArg (fun a => a.app (op ⦋1⦌) e.edge) (sectionMap_proj F))).trans
        rfl)⟩
  have hx : IsCoCartesianEdge (moduleOneProj k) x :=
    (Straightening.isCoCartesianEdge_app_iff_of_isPullback hM isPullback_moduleOneProj x).1
      (isCoCartesianEdge_sectionMap F e.edge)
  have hend : ∀ (i : Fin 2) (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌),
      (dgPoints Y : SSet.{u + 1}).δ i e.edge = y →
        tupleOf ((InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) :
          SSet.{u + 1}).δ i x).1 = valueTuple Y F y := by
    rintro i y rfl
    rw [← tupleOf_sectionMap, SSet.δ_naturality_apply]
    rfl
  have hz := connective_of_isCoCartesianEdge hM x hx
    (Eq.mpr (congrArg (fun T : SemifreeTuple k =>
      ∀ a, ∀ n : ℤ, n < 0 → (T.obj a).toDGModule.HomologyVanishes n) (hend 1 w e.src_eq)) h)
  exact Eq.mp (congrArg (fun T : SemifreeTuple k =>
    ∀ a, ∀ n : ℤ, n < 0 → (T.obj a).toDGModule.HomologyVanishes n) (hend 0 z e.tgt_eq)) hz

/-- Along a flat map of dg points vanishing homology stays so. -/
theorem homologyVanishes_valueTuple_of_flat_edge {w z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (e : SSet.Edge w z)
    (hflat : animatedAlgebras.IsFlat (Y.proj.app _ (e.map (dgPoints.point Y)).edge)) {n : ℤ}
    (h : ∀ a, ((valueTuple Y F w).obj a).toDGModule.HomologyVanishes n) :
    ∀ a, ((valueTuple Y F z).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra Y).app _ w)
  obtain ⟨S, φ, he, he'⟩ := exists_algebraEdge_of_edge e hR.symm
  obtain ⟨M, N, hMw, hNz, hbc⟩ := exists_homology_baseChange F e
    (isFlatMap_of_isFlat φ (Eq.mp (congrArg animatedAlgebras.IsFlat he') hflat)) he
  obtain ⟨g, hg⟩ := hbc n
  rw [hMw] at h
  rw [hNz]
  have := (DGModule.homologyVanishes_iff_subsingleton n).1 (h 0)
  exact fun _ => (DGModule.homologyVanishes_iff_subsingleton n).2 hg.subsingleton_target

/-- **Detection along flat maps of dg points.**  Homology in a degree vanishes at a dg point if
every prime is seen along a flat map to a dg point where it vanishes. -/
theorem homologyVanishes_of_seen (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) {n : ℤ}
    (h : ∀ p : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) Y.proj
        ((dgPoints.point Y).app _ w)),
      ∃ (z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (e : SSet.Edge w z),
        animatedAlgebras.IsFlat (Y.proj.app _ (e.map (dgPoints.point Y)).edge) ∧
        p ∈ Set.range (PrimeSpectrum.comap (pointMap (animatedAlgebras.piZero k) Y.proj
          (e.map (dgPoints.point Y))).hom.toRingHom) ∧
        ∀ a, ((valueTuple Y F z).obj a).toDGModule.HomologyVanishes n) :
    ∀ a, ((valueTuple Y F w).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra Y).app _ w)
  obtain ⟨M, hM⟩ := exists_valueTuple_eq F hR.symm
  rw [hM]
  intro _
  have hs : Y.proj.app _ ((dgPoints.point Y).app _ w) =
      (toAnimated k).app _ (algebraVertex R) :=
    (show Y.proj.app _ w.1.1 = (toAnimated k).app _ w.1.2 from w.2).trans
      (congrArg ((toAnimated k).app _) hR.symm)
  obtain ⟨m, hm⟩ := exists_primeMap hs
  refine (DGModule.homologyVanishes_iff_subsingleton n).2 (subsingleton_of_forall_eq 0 fun c => ?_)
  by_contra hne
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal
    (LinearMap.ker (LinearMap.toSpanSingleton R.1.zeroHomology _ c)) fun htop => hne (by
      have := (Ideal.eq_top_iff_one _).1 htop
      rwa [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, one_smul] at this)
  obtain ⟨z, e, hflat, hp, hz⟩ := h (m ⟨P, hP.isPrime⟩)
  obtain ⟨S, φ, he, he'⟩ := exists_algebraEdge_of_edge e hR.symm
  obtain ⟨q, hq⟩ := hm S φ _ ((e.map (dgPoints.point Y)).map Y.proj) he' _ hp
  have hfl := isFlatMap_of_isFlat φ (Eq.mp (congrArg animatedAlgebras.IsFlat he') hflat)
  obtain ⟨M', N, hM', hN, hbc⟩ := exists_homology_baseChange F e hfl he
  obtain rfl : M' = M :=
    congrFun (eq_of_heq (SemifreeTuple.mk.injEq .. |>.mp (hM'.symm.trans hM)).2.2) 0
  rw [hN] at hz
  have := (DGModule.homologyVanishes_iff_subsingleton n).1 (hz 0)
  obtain ⟨g, hg⟩ := hbc n
  have htop := hg.map_eq_top hfl.flat_zeroHomologyMap (c := c) (Subsingleton.elim _ _)
  refine q.isPrime.ne_top (top_le_iff.1 (htop.symm.le.trans (Ideal.map_le_iff_le_comap.2 ?_)))
  exact hle.trans (congrArg PrimeSpectrum.asIdeal hq).ge

omit F

variable (hT : InfinityCat.IsEquivalence (toAnimated k)) {ι : Type (u + 1)}
  {v : ι → Y.points _⦋0⦌}
include hT

omit [Algebra ℚ k] in
/-- Every prime at a dg point is seen along a smooth map to a dg point under chosen dg models of
the members of a smooth atlas, by a map that is smooth when the point is. -/
theorem exists_dgPoints_edges_of_isSmoothAtlas (hv : IsSmoothAtlas Y v)
    {u : ι → (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (a : ∀ i, SSet.Edge ((dgPoints.point Y).app _ (u i)) (v i))
    (ha : ∀ i, IsInvertibleEdge (a i)) (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (p : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) Y.proj
      ((dgPoints.point Y).app _ w))) :
    ∃ (i : ι) (z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (e : SSet.Edge w z)
      (e' : SSet.Edge (u i) z),
      animatedAlgebras.IsSmooth (Y.proj.app _ (e.map (dgPoints.point Y)).edge) ∧
      (IsSmoothPoint Y ((dgPoints.point Y).app _ w) →
        animatedAlgebras.IsSmooth (Y.proj.app _ (e'.map (dgPoints.point Y)).edge)) ∧
      p ∈ Set.range (PrimeSpectrum.comap (pointMap (animatedAlgebras.piZero k) Y.proj
        (e.map (dgPoints.point Y))).hom.toRingHom) := by
  have := pointSlice.quasicategory_base Y
  have hE := isEquivalence_dgPoints_fst hT Y
  obtain ⟨i, z₀, f, f', hf, hf', hp⟩ := exists_smooth_edges_of_isSmoothAtlas hv _ p
  obtain ⟨z, j, hj⟩ := hE.exists_edge_to_app z₀
  obtain ⟨e, ⟨s⟩⟩ := hE.exists_edge_lift f j
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq
    (homMk (V := (truncation 2).obj Y.points) (a i).toTruncated ≫ homMk f'.toTruncated)
  obtain ⟨r⟩ := (TwoCells.nonempty_compStruct_iff (a i) f' g).2 hg.symm
  obtain ⟨e', ⟨s'⟩⟩ := hE.exists_edge_lift g j
  have hj' : animatedAlgebras.IsSmooth (j.map Y.proj).edge :=
    animatedAlgebras.isSmooth_of_isInvertibleEdge _ (hj.map Y.proj)
  refine ⟨i, z, e, e', ?_, fun h => ?_, range_comap_pointMap_subset _ _ s hj hp⟩
  · have h := animatedAlgebras.IsSmooth.comp (s.map Y.proj) hf hj'
    rw [SSet.Edge.map_edge] at h
    exact h
  · have ha' : animatedAlgebras.IsSmooth ((a i).map Y.proj).edge :=
      animatedAlgebras.isSmooth_of_isInvertibleEdge _ ((ha i).map Y.proj)
    have hr := animatedAlgebras.IsSmooth.comp (r.map Y.proj) ha' (hf' h)
    have h := animatedAlgebras.IsSmooth.comp (s'.map Y.proj) hr hj'
    rw [SSet.Edge.map_edge] at h
    exact h

omit [Algebra ℚ k] in
/-- Every point has an invertible edge to a dg point. -/
theorem exists_dgPoint_model (y : Y.points _⦋0⦌) :
    ∃ (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
      (j : SSet.Edge y ((dgPoints.point Y).app _ w)), IsInvertibleEdge j :=
  (isEquivalence_dgPoints_fst hT Y).exists_edge_to_app y

omit [Algebra ℚ k] hT in
/-- An isomorphism in the homotopy category of points is given by an invertible edge. -/
theorem exists_isInvertibleEdge_of_iso {x y : Y.points _⦋0⦌} (h : Nonempty (hoObj x ≅ hoObj y)) :
    ∃ a : SSet.Edge x y, IsInvertibleEdge a := by
  have := pointSlice.quasicategory_base Y
  obtain ⟨m⟩ := h
  obtain ⟨a, ha⟩ := TwoCells.exists_homMk_eq (E := Y.points) m.hom
  refine ⟨a, isInvertibleEdge_of_isIso_class a ?_⟩
  rw [ha]
  exact m.isIso_hom

omit [Algebra ℚ k] hT in
/-- An invertible edge gives an isomorphism in the homotopy category of points. -/
theorem nonempty_iso_of_isInvertibleEdge {x y : Y.points _⦋0⦌} (j : SSet.Edge x y)
    (hj : IsInvertibleEdge j) : Nonempty (hoObj y ≅ hoObj x) := by
  have := pointSlice.quasicategory_base Y
  obtain ⟨I⟩ := hj.nonempty_invStruct
  have := isIso_homMk_of_invStruct I
  exact ⟨(asIso (homMk (V := (truncation 2).obj Y.points) j.toTruncated)).symm⟩

/-- A sheaf with connective pullback to a smooth atlas has connective values at all dg points. -/
theorem connective_valueTuple_of_mem_atlasConnective (hv : IsSmoothAtlas Y v)
    {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hF : F ∈ atlasConnective Y v)
    (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ∀ a, ∀ n : ℤ, n < 0 → ((valueTuple Y F w).obj a).toDGModule.HomologyVanishes n := by
  intro b n hn
  choose u hu hval using hF
  choose a ha using fun i => exists_isInvertibleEdge_of_iso (hu i)
  refine homologyVanishes_of_seen F w (fun p => ?_) b
  obtain ⟨i, z, e, e', he, -, hp⟩ := exists_dgPoints_edges_of_isSmoothAtlas hT hv a ha w p
  exact ⟨z, e, he.1, hp, fun c => connective_valueTuple_of_edge F
    (isCoCartesianFibration_moduleFamilyProj k) e' (hval i) c n hn⟩

/-- **Connective pullback to an atlas.**  A sheaf has connective pullback to a smooth atlas
exactly when its values at all smooth dg points are connective. -/
theorem atlasConnective_eq (hv : IsSmoothAtlas Y v) :
    atlasConnective Y v =
      {F | ∀ w, IsSmoothPoint Y ((dgPoints.point Y).app _ w) → ∀ a, ∀ n : ℤ, n < 0 →
        ((valueTuple Y F w).obj a).toDGModule.HomologyVanishes n} := by
  have := pointSlice.quasicategory_base Y
  refine Set.ext fun F =>
    ⟨fun hF w _ => connective_valueTuple_of_mem_atlasConnective hT hv hF w, fun hF i => ?_⟩
  obtain ⟨w, j, hj⟩ := exists_dgPoint_model hT (v i)
  exact ⟨w, nonempty_iso_of_isInvertibleEdge j hj,
    hF w (IsSmoothPoint.of_isInvertibleEdge (Y := Y) (y := v i) (hv.1 i) j hj)⟩

/-- **Coconnective pullback to an atlas.**  A sheaf has coconnective pullback to a smooth atlas
exactly when its values at all smooth dg points are coconnective. -/
theorem atlasCoconnective_eq (hv : IsSmoothAtlas Y v) :
    atlasCoconnective Y v =
      {F | ∀ w, IsSmoothPoint Y ((dgPoints.point Y).app _ w) → ∀ a, ∀ n : ℤ, 0 < n →
        ((valueTuple Y F w).obj a).toDGModule.HomologyVanishes n} := by
  have := pointSlice.quasicategory_base Y
  refine Set.ext fun F => ⟨fun hF w hw b n hn => ?_, fun hF i => ?_⟩
  · choose u hu hval using hF
    choose a ha using fun i => exists_isInvertibleEdge_of_iso (hu i)
    refine homologyVanishes_of_seen F w (fun p => ?_) b
    obtain ⟨i, z, e, e', he, he', hp⟩ := exists_dgPoints_edges_of_isSmoothAtlas hT hv a ha w p
    exact ⟨z, e, he.1, hp, fun c => homologyVanishes_valueTuple_of_flat_edge F e' (he' hw).1
      (fun c => hval i c n hn) c⟩
  · obtain ⟨w, j, hj⟩ := exists_dgPoint_model hT (v i)
    exact ⟨w, nonempty_iso_of_isInvertibleEdge j hj,
      hF w (IsSmoothPoint.of_isInvertibleEdge (Y := Y) (y := v i) (hv.1 i) j hj)⟩

end Prestack

end DerivedGeometry
