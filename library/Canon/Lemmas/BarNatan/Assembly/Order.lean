/-
The order of the crossings of records put together.
-/
import Canon.Lemmas.BarNatan.Assembly.Assoc
import Canon.Lemmas.BarNatan.Assembly.Radial
import Canon.Lemmas.BarNatan.OperationLaws

/-!
# The order of the crossings

The crossings of a composite diagram are numbered piece by piece.  This is kept when records are put
together in two stages.

## Main definitions and results

* `BarNatan.OrientedPlanarArcCode.Assembly.IsOrdered`: the crossings are numbered piece by piece.
* `BarNatan.OrientedPlanarArcCode.Assembly.IsOrdered.assoc`: records put together in two stages.
-/

namespace BarNatan

namespace OrientedPlanarArcCode

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool} {D : OrientedPlanarArcCode (Fin d) ss s}

/-- The crossings of a record put together are numbered hole by hole, in the order in which the
records in the holes number them. -/
structure Assembly.IsOrdered {V : ∀ i, OrientedTangleDiagram (ss i)} {U : OrientedTangleDiagram s}
    (A : D.Assembly V U) : Prop where
  fst : ∀ x y, x.1 < y.1 → A.cross x < A.cross y
  snd : ∀ i {c c'}, c < c' → A.cross ⟨i, c⟩ < A.cross ⟨i, c'⟩

/-- Records put together from the same records have their crossings in the same order. -/
theorem Assembly.IsOrdered.lt_of_lt {V : ∀ i, OrientedTangleDiagram (ss i)}
    {U U' : OrientedTangleDiagram s} {A : D.Assembly V U} {A' : D.Assembly V U'} (hA : A.IsOrdered)
    (hA' : A'.IsOrdered) {x y} (h : A.cross x < A.cross y) : A'.cross x < A'.cross y := by
  obtain ⟨i, c⟩ := x
  obtain ⟨i', c'⟩ := y
  rcases lt_trichotomy i i' with hi | rfl | hi
  · exact hA'.fst _ _ hi
  · rcases lt_trichotomy c c' with hc | rfl | hc
    · exact hA'.snd i hc
    · exact absurd h (lt_irrefl _)
    · exact absurd h (lt_asymm (hA.snd i hc))
  · exact absurd h (lt_asymm (hA.fst _ _ hi))

theorem isOrdered_compositeAssembly (T : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ}
    (J : D.PieceRegion T → Fin m) (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T)
    (hJ : D.IsRegionGluing T J) : (D.compositeAssembly T J ν hJ).IsOrdered :=
  ⟨fun _ _ h => finSigmaFinEquiv_lt_of_fst_lt _ _ _ _ h,
    fun _ _ _ h => finSigmaFinEquiv_lt_of_snd_lt _ _ _ h⟩

theorem isOrdered_radialAssembly (R : OrientedPlanarArcCode (Fin 1) (fun _ => s) s)
    (hR : R.toArcDiagram = ArcDiagram.radial s.length) (T : OrientedTangleDiagram s) :
    (R.radialAssembly hR T).IsOrdered :=
  ⟨fun _ _ h => absurd (Subsingleton.elim _ _) h.ne, fun _ _ _ h => h⟩

/-- **Records put together in two stages** have their crossings numbered hole by hole, if this
holds for the two stages. -/
theorem Assembly.IsOrdered.assoc {n : Fin d → ℕ} {ts : ∀ i, Fin (n i) → List Bool}
    {E : ∀ i, OrientedPlanarArcCode (Fin (n i)) (ts i) (ss i)}
    {P : ∀ x : Σ i, Fin (n i), OrientedTangleDiagram (ts x.1 x.2)}
    {V : ∀ i, OrientedTangleDiagram (ss i)} {U : OrientedTangleDiagram s} {A : D.Assembly V U}
    (hA : A.IsOrdered) {B : ∀ i, (E i).Assembly (fun j => P ⟨i, j⟩) (V i)}
    (hB : ∀ i, (B i).IsOrdered) : (A.assoc B finSigmaFinEquiv).IsOrdered := by
  have key : ∀ x x' (c : Fin (P x).numCrossings) (c' : Fin (P x').numCrossings),
      finSigmaFinEquiv x < finSigmaFinEquiv x' →
      A.cross ⟨x.1, (B x.1).cross ⟨x.2, c⟩⟩ < A.cross ⟨x'.1, (B x'.1).cross ⟨x'.2, c'⟩⟩ := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ c c' h
    rcases lt_trichotomy i i' with hi | rfl | hi
    · exact hA.fst _ _ hi
    · rcases lt_trichotomy j j' with hj | rfl | hj
      · exact hA.snd i ((hB i).fst _ _ hj)
      · exact absurd h (lt_irrefl _)
      · exact absurd h (lt_asymm (finSigmaFinEquiv_lt_of_snd_lt i j' j hj))
    · exact absurd h (lt_asymm (finSigmaFinEquiv_lt_of_fst_lt i' i j' j hi))
  refine ⟨fun x y h => key _ _ x.2 y.2 ?_, fun i c c' h => hA.snd _ ((hB _).snd _ h)⟩
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end OrientedPlanarArcCode

end BarNatan
