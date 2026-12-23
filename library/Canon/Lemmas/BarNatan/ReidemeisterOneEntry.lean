import Canon.BarNatan.MovieEntry
import Canon.Lemmas.BarNatan.MovieLocal
import Canon.Lemmas.BarNatan.ReidemeisterOneReduction

/-!
# The chain maps of the first Reidemeister move

The entries `BarNatan.kinkEntry b` and `BarNatan.kinkEntryInv b` of the chain maps of the first
Reidemeister move are the retraction of the bracket of the curl onto the bracket of the strand
and the inclusion of the invariance proof, so that they are the entries of mutually inverse
homotopy equivalences of degree `0` (`BarNatan.exists_localEquiv_kink`,
`BarNatan.exists_localEquiv_kink_inv`).

More generally the retraction and the inclusion of data retracting the bracket of a diagram
onto the bracket of a diagram without crossings are homotopy equivalences of degree `0`
(`BarNatan.LocalRetract.toLocalEquiv`, `BarNatan.LocalRetract.fromLocalEquiv`).
-/

open CategoryTheory

namespace BarNatan

namespace LocalRetract

variable {s : List Bool} {L P : OrientedTangleDiagram s} [IsEmpty P.Crossing]
  (D : LocalRetract L P)

/-- The height at which the smoothing of the diagram without crossings sits is the one that
makes the homological degrees agree. -/
theorem height_ne (t : L.State) (u : P.State)
    (h : (cubeHeight t : ℤ) - L.numNegative ≠ cubeHeight u - P.numNegative) :
    cubeHeight t ≠ D.r := by
  intro e
  have hu : cubeHeight u = 0 := cubeHeight_of_isEmpty u
  have hs := D.shift
  rw [e, hu] at h
  push_cast at h
  exact h (by linarith)

/-- The entries of the retraction vanish off the height of the smoothing of the diagram without
crossings. -/
theorem toEntry_eq_zero (t : L.State) (u : P.State) (h : cubeHeight t ≠ D.r) :
    D.toEntry t u = 0 := by
  obtain rfl : D.v₀ = u := Subsingleton.elim _ _
  rw [D.toEntry_self, D.data.G_zero t h]

/-- The entries of the inclusion vanish off the height of the smoothing of the diagram without
crossings. -/
theorem fromEntry_eq_zero (u : P.State) (t : L.State) (h : cubeHeight t ≠ D.r) :
    D.fromEntry u t = 0 := by
  obtain rfl : D.v₀ = u := Subsingleton.elim _ _
  rw [D.fromEntry_self, D.data.F_zero t h]

/-- The retraction of the bracket of a diagram onto the bracket of a diagram without crossings
is a homotopy equivalence of degree `0`. -/
noncomputable def toLocalEquiv : LocalEquiv L P where
  entry := D.toEntry
  comm := D.isChainMap_toEntry
  degree := D.toEntry_mem_homogeneous
  support := fun t u h => D.toEntry_eq_zero t u (D.height_ne t u h)
  isEquiv := fun so so' =>
    (isIso_quotient_map_bracketMap_iff so so' D.isChainMap_toEntry).2
      (D.isIso_quotient_map_bracketHom_toEntry so so')

/-- The inclusion of the bracket of a diagram without crossings into the bracket of a diagram
that retracts onto it is a homotopy equivalence of degree `0`. -/
noncomputable def fromLocalEquiv : LocalEquiv P L where
  entry := D.fromEntry
  comm := D.isChainMap_fromEntry
  degree := D.fromEntry_mem_homogeneous
  support := fun u t h => D.fromEntry_eq_zero u t (D.height_ne t u fun e => h e.symm)
  isEquiv := fun so so' =>
    (isIso_quotient_map_bracketMap_iff so so' D.isChainMap_fromEntry).2
      (D.isIso_quotient_map_bracketHom_fromEntry so so')

end LocalRetract

open TangleDiagram

/-- **The first Reidemeister move, with its chain maps.**  The bracket of an oriented strand
with a curl retracts onto the bracket of the strand in degree `0`, the retraction having the
entries `kinkEntry b` and the inclusion the entries `kinkEntryInv b`. -/
theorem exists_localRetract_kink {a c : Bool} (b : Bool) (L P : OrientedTangleDiagram [a, c])
    [IsEmpty P.Crossing] (hL : L.toTangleDiagram = kink b) (hP : P.toTangleDiagram = strand) :
    ∃ D : LocalRetract L P, HEq D.toEntry (kinkEntry b) ∧ HEq D.fromEntry (kinkEntryInv b) := by
  have hn := OrientedTangleDiagram.numNegative_of_kink b L hL
  have hp := OrientedTangleDiagram.numPositive_of_kink b L hL
  have hn' := OrientedTangleDiagram.numNegative_eq_zero P
    (congrArg TangleDiagram.numCrossings hP)
  have hg := LocalEquiv.grade_of_isEmpty P
  have hc : IsCommCube L.cubeFreeMap :=
    TangleDiagram.isCommCube_cubeFreeMap_of_numCrossings_le_one _
      (le_of_eq (congrArg TangleDiagram.numCrossings hL))
  obtain ⟨T, st, h1, h2, h3, lf, hlf⟩ := L
  obtain ⟨T', st', h1', h2', h3', lf', hlf'⟩ := P
  subst hL hP
  cases b
  · let L : OrientedTangleDiagram [a, c] := ⟨kink false, st, h1, h2, h3, lf, hlf⟩
    let P : OrientedTangleDiagram [a, c] := ⟨strand, st', h1', h2', h3', lf', hlf'⟩
    have hgL : LocalEquiv.grade L ![false] = (0 : ℕ) + (1 : ℕ) - 2 * (0 : ℕ) :=
      LocalEquiv.grade_eq L ![false] cubeHeight_cube_one.1 hp hn
    have hgP : LocalEquiv.grade P ![] = 0 := hg _
    obtain ⟨D0, hF, hG⟩ : ∃ D0 : CubePointRetract
        (X := fun t => Cob3l.of ((kink false).smoothing t)) (kink false).cubeEdgeMap
        (inferInstance : LinearOrder (Fin 1)) (Cob3l.of strandSmoothing) 0,
        D0.F = cubeCol _ ![false] kinkRetractBot.F ∧
          D0.G = cubeRow _ ![false] kinkRetractBot.G :=
      ⟨kinkRetractBot.toPoint inferInstance, rfl, rfl⟩
    have hFm : kinkRetractBot.F ∈ Cob3l.homogeneous strandSmoothing (kinkLoop false)
        (LocalEquiv.grade P ![] - LocalEquiv.grade L ![false]) := by
      rw [hgP, hgL]
      exact sub_mem (Cob3l.homMk_mem_homogeneous_of_eq _ kink_false_degree.1)
        (Cob3l.homMk_mem_homogeneous_of_eq _ kink_false_degree.2.1)
    have hGm : kinkRetractBot.G ∈ Cob3l.homogeneous (kinkLoop false) strandSmoothing
        (LocalEquiv.grade L ![false] - LocalEquiv.grade P ![]) := by
      rw [hgP, hgL]
      exact Cob3l.homMk_mem_homogeneous_of_eq _ kink_false_degree.2.2
    refine ⟨LocalRetract.mk (L := L) (P := P) (![] : Fin 0 → Bool) 0 D0 hc
      (by rw [hn, hn']; rfl) ?_ ?_, heq_of_eq (funext fun t => funext fun u => ?_),
      heq_of_eq (funext fun u => funext fun t => ?_)⟩
    · rw [hF]
      exact cubeCol_mem ![false] kinkRetractBot.F
        (fun t => Cob3l.homogeneous strandSmoothing ((kink false).smoothing t)
          (LocalEquiv.grade P ![] - LocalEquiv.grade L t)) hFm
    · rw [hG]
      exact cubeRow_mem ![false] kinkRetractBot.G
        (fun t => Cob3l.homogeneous ((kink false).smoothing t) strandSmoothing
          (LocalEquiv.grade L t - LocalEquiv.grade P ![])) hGm
    · obtain rfl : (![] : Fin 0 → Bool) = u := Subsingleton.elim _ _
      rw [LocalRetract.toEntry_self]
      change D0.G t = kinkEntry false t ![]
      rw [hG]
      unfold cubeRow kinkEntry
      by_cases ht : t = ![false]
      · subst ht
        rw [dif_pos rfl, if_pos rfl, eqToHom_refl, Category.id_comp, kinkRetractBot_eq.1]
        rfl
      · exact (dif_neg ht).trans (if_neg ht).symm
    · obtain rfl : (![] : Fin 0 → Bool) = u := Subsingleton.elim _ _
      rw [LocalRetract.fromEntry_self]
      change D0.F t = kinkEntryInv false ![] t
      rw [hF]
      unfold cubeCol kinkEntryInv
      by_cases ht : t = ![false]
      · subst ht
        rw [dif_pos rfl, if_pos rfl, eqToHom_refl, Category.comp_id, kinkRetractBot_eq.2]
        rfl
      · exact (dif_neg ht).trans (if_neg ht).symm
  · let L : OrientedTangleDiagram [a, c] := ⟨kink true, st, h1, h2, h3, lf, hlf⟩
    let P : OrientedTangleDiagram [a, c] := ⟨strand, st', h1', h2', h3', lf', hlf'⟩
    have hgL : LocalEquiv.grade L ![true] = (1 : ℕ) + (0 : ℕ) - 2 * (1 : ℕ) :=
      LocalEquiv.grade_eq L ![true] cubeHeight_cube_one.2 hp hn
    have hgP : LocalEquiv.grade P ![] = 0 := hg _
    obtain ⟨D0, hF, hG⟩ : ∃ D0 : CubePointRetract
        (X := fun t => Cob3l.of ((kink true).smoothing t)) (kink true).cubeEdgeMap
        (inferInstance : LinearOrder (Fin 1)) (Cob3l.of strandSmoothing) 1,
        D0.F = cubeCol _ ![true] kinkRetractTop.F ∧
          D0.G = cubeRow _ ![true] kinkRetractTop.G :=
      ⟨kinkRetractTop.toPoint inferInstance, rfl, rfl⟩
    have hFm : kinkRetractTop.F ∈ Cob3l.homogeneous strandSmoothing (kinkLoop true)
        (LocalEquiv.grade P ![] - LocalEquiv.grade L ![true]) := by
      rw [hgP, hgL]
      exact Cob3l.homMk_mem_homogeneous_of_eq _ kink_true_degree.1
    have hGm : kinkRetractTop.G ∈ Cob3l.homogeneous (kinkLoop true) strandSmoothing
        (LocalEquiv.grade L ![true] - LocalEquiv.grade P ![]) := by
      rw [hgP, hgL]
      exact sub_mem (Cob3l.homMk_mem_homogeneous_of_eq _ kink_true_degree.2.1)
        (Cob3l.homMk_mem_homogeneous_of_eq _ kink_true_degree.2.2)
    refine ⟨LocalRetract.mk (L := L) (P := P) (![] : Fin 0 → Bool) 1 D0 hc
      (by rw [hn, hn']; rfl) ?_ ?_, heq_of_eq (funext fun t => funext fun u => ?_),
      heq_of_eq (funext fun u => funext fun t => ?_)⟩
    · rw [hF]
      exact cubeCol_mem ![true] kinkRetractTop.F
        (fun t => Cob3l.homogeneous strandSmoothing ((kink true).smoothing t)
          (LocalEquiv.grade P ![] - LocalEquiv.grade L t)) hFm
    · rw [hG]
      exact cubeRow_mem ![true] kinkRetractTop.G
        (fun t => Cob3l.homogeneous ((kink true).smoothing t) strandSmoothing
          (LocalEquiv.grade L t - LocalEquiv.grade P ![])) hGm
    · obtain rfl : (![] : Fin 0 → Bool) = u := Subsingleton.elim _ _
      rw [LocalRetract.toEntry_self]
      change D0.G t = kinkEntry true t ![]
      rw [hG]
      unfold cubeRow kinkEntry
      by_cases ht : t = ![true]
      · subst ht
        rw [dif_pos rfl, if_pos rfl, eqToHom_refl, Category.id_comp, kinkRetractTop_eq.2]
        rfl
      · exact (dif_neg ht).trans (if_neg ht).symm
    · obtain rfl : (![] : Fin 0 → Bool) = u := Subsingleton.elim _ _
      rw [LocalRetract.fromEntry_self]
      change D0.F t = kinkEntryInv true ![] t
      rw [hF]
      unfold cubeCol kinkEntryInv
      by_cases ht : t = ![true]
      · subst ht
        rw [dif_pos rfl, if_pos rfl, eqToHom_refl, Category.comp_id, kinkRetractTop_eq.1]
        rfl
      · exact (dif_neg ht).trans (if_neg ht).symm

/-- **The chain map of the first Reidemeister move that removes a curl is a homotopy
equivalence of degree `0`**: for two oriented tangle diagrams whose underlying diagrams are the
curl `kink b` and the strand, the entries `kinkEntry b` are those of a homotopy equivalence of
degree `0` between their brackets. -/
theorem exists_localEquiv_kink {a c : Bool} (b : Bool) (L L' : OrientedTangleDiagram [a, c])
    (hL : L.toTangleDiagram = kink b) (hL' : L'.toTangleDiagram = strand) :
    ∃ E : LocalEquiv L L', HEq E.entry (kinkEntry b) := by
  have : IsEmpty L'.Crossing :=
    TangleDiagram.isEmpty_crossing _ (congrArg TangleDiagram.numCrossings hL')
  obtain ⟨D, h, -⟩ := exists_localRetract_kink b L L' hL hL'
  exact ⟨D.toLocalEquiv, h⟩

/-- **The chain map of the first Reidemeister move that creates a curl is a homotopy
equivalence of degree `0`**: the entries `kinkEntryInv b` are those of a homotopy equivalence
of degree `0` from the bracket of the strand to the bracket of the curl `kink b`. -/
theorem exists_localEquiv_kink_inv {a c : Bool} (b : Bool) (L L' : OrientedTangleDiagram [a, c])
    (hL : L.toTangleDiagram = kink b) (hL' : L'.toTangleDiagram = strand) :
    ∃ E : LocalEquiv L' L, HEq E.entry (kinkEntryInv b) := by
  have : IsEmpty L'.Crossing :=
    TangleDiagram.isEmpty_crossing _ (congrArg TangleDiagram.numCrossings hL')
  obtain ⟨D, -, h⟩ := exists_localRetract_kink b L L' hL hL'
  exact ⟨D.fromLocalEquiv, h⟩

end BarNatan
