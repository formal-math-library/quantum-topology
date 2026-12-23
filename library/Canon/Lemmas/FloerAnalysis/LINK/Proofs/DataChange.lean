/-
The minus comparison for all data follows from the one for good paths of marked basepoints.
-/
import Canon.Grid.Complex
import Canon.Grid.Filtered
import Canon.Lemmas.FloerAnalysis.LINK.DiagramOf
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.GoodPaths
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.UnmarkedSquare
import Canon.Manifold.Orientation.Sphere

/-!
# The comparison of minus complexes for all data

The statement of Manolescu, Ozsváth and Sarkar allows every triple with a marked point in every
region, while analysis is done with marked basepoints.  Moving each numbered basepoint to a marked
point of its region changes neither the gradings, nor the differentials, nor admissibility, and
good paths are generic.  So what holds at good paths of the moved diagrams holds for a generic
path of every triple.

## Main definitions

* `FloerAnalysis.Link.LinkPointed.moved`: the diagram with the numbered basepoints moved.

## Main results

* `FloerAnalysis.Link.LinkPointed.isGrading_iff_of_mem_region`: the gradings do not change.
* `FloerAnalysis.Link.LinkPointed.IsValid.moved`: a moved diagram is valid.
* `FloerAnalysis.Link.LinkPointed.holdsForGenericPath_of_good`: from good paths to all data.
* `FloerAnalysis.Link.holdsForGenericPath_core_of_good`: for the comparison with a grid.
-/

open Set Metric HeegaardFloer
open _root_.Grid (Diagram)
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

namespace LinkPointed

variable {k r : ℕ} (P : LinkPointed k) (w' : Fin k → P.D.Surface)

/-- The number of a basepoint of the diagram. -/
def number (m : Fin P.D.k) : Fin k :=
  (show P.D.w m ∈ range P.w from P.range_w.symm ▸ mem_range_self m).choose

/-- The numbered point of this number is the basepoint. -/
theorem w_number (m : Fin P.D.k) : P.w (P.number m) = P.D.w m :=
  (show P.D.w m ∈ range P.w from P.range_w.symm ▸ mem_range_self m).choose_spec

/-- Every number is that of a basepoint. -/
theorem number_surjective : Function.Surjective P.number := fun i => by
  obtain ⟨m, hm⟩ := P.range_w ▸ mem_range_self i
  exact ⟨m, P.w_injective ((P.w_number m).trans hm)⟩

variable (hw' : ∀ i, w' i ∈
  connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (P.w i))

include hw' in
/-- The basepoints of the diagram move with their numbers. -/
theorem moved_mem_region (m : Fin P.D.k) : w' (P.number m) ∈
    connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (P.D.w m) :=
  P.w_number m ▸ hw' _

/-- **The diagram with the numbered basepoints moved** inside their regions. -/
@[reducible] def moved : LinkPointed k where
  D := Grid.moveBasepoints P.D (fun m => w' (P.number m)) (P.moved_mem_region w' hw')
  w := w'
  z := P.z
  w_injective i j h := by
    obtain ⟨m, rfl⟩ := P.number_surjective i
    obtain ⟨m', rfl⟩ := P.number_surjective j
    exact congrArg P.number
      ((Grid.moveBasepoints P.D _ (P.moved_mem_region w' hw')).w_injective h)
  range_w := (P.number_surjective.range_comp w').symm

variable {comp : Fin k → Fin r}

include hw' in
/-- The hat differential of a moved diagram is that of the diagram. -/
theorem hatFloerDifferential_eq_of_mem_region (J : P.Path) :
    hatFloerDifferential SymmetricProductSpace.mk (range ∘ P.D.lower) (range ∘ P.D.upper) w' P.z J =
      hatFloerDifferential SymmetricProductSpace.mk (range ∘ P.D.lower) (range ∘ P.D.upper) P.w P.z
        J := by
  unfold hatFloerDifferential
  refine congrArg _ (funext fun x => finsum_congr fun y => congrArg _ ?_)
  congr 1
  funext φ
  refine propext (and_congr_right fun _ => forall_congr' fun i => and_congr_left fun _ =>
    forall_congr' fun n => iff_congr ?_ Iff.rfl)
  exact Grid.isClassMultiplicity_iff_of_mem_region P.D (P.w_mem_offCurves i) (hw' i) φ n

/-- The relative gradings of a moved diagram are those of the diagram. -/
theorem isRelativeGrading_moved_iff {M : P.D.Generator → ℤ} {A : P.D.Generator → Fin r → ℚ} :
    (P.moved w' hw').IsRelativeGrading comp M A ↔ P.IsRelativeGrading comp M A := by
  have h := fun {x y : P.D.Generator} (φ : WhitneyClass (torus (range ∘ P.D.lower))
      (torus (range ∘ P.D.upper)) x.1 y.1) i n =>
    Grid.isClassMultiplicity_iff_of_mem_region P.D (P.w_mem_offCurves i) (hw' i) φ n
  exact ⟨fun ⟨hM, hA⟩ => ⟨fun x y φ μ nw hμ hn => hM x y φ μ nw hμ fun i => (h φ i _).2 (hn i),
      fun x y φ j nw nz hw hz => hA x y φ j nw nz (fun i hi => (h φ i _).2 (hw i hi)) hz⟩,
    fun ⟨hM, hA⟩ => ⟨fun x y φ μ nw hμ hn => hM x y φ μ nw hμ fun i => (h φ i _).1 (hn i),
      fun x y φ j nw nz hw hz => hA x y φ j nw nz (fun i hi => (h φ i _).1 (hw i hi)) hz⟩⟩

/-- **A moved diagram is valid** when the diagram is. -/
theorem IsValid.moved (hP : P.IsValid comp) : (P.moved w' hw').IsValid comp where
  isAdmissible := (Grid.isAdmissible_moveBasepoints P.D _ (P.moved_mem_region w' hw')).2
    hP.isAdmissible
  z_mem_offCurves := hP.z_mem_offCurves
  joined := hP.joined
  gradings := hP.gradings.imp fun _ h => h.imp fun _ => (P.isRelativeGrading_moved_iff w' hw').2

include hw' in
/-- **The gradings do not change** when the basepoints move inside their regions. -/
theorem isGrading_iff_of_mem_region {J : P.Path} {M : P.D.Generator → ℤ}
    {A : P.D.Generator → Fin r → ℚ} :
    IsGrading (range ∘ P.D.lower) (range ∘ P.D.upper) w' P.z J comp M A ↔
      IsGrading (range ∘ P.D.lower) (range ∘ P.D.upper) P.w P.z J comp M A := by
  have hδ := minusDifferential_eq_of_mem_region P.D P.w w' P.w_mem_offCurves hw' J
  unfold minusDifferential at hδ
  unfold IsGrading IsGrading.model
  rw [P.hatFloerDifferential_eq_of_mem_region w' hw' J, hδ]
  have hrel : (P.moved w' hw').IsRelativeGrading comp M A ↔ P.IsRelativeGrading comp M A :=
    P.isRelativeGrading_moved_iff w' hw'
  exact ⟨fun h => ⟨(hrel.1 ⟨h.1, h.2.1⟩).1, (hrel.1 ⟨h.1, h.2.1⟩).2, h.2.2⟩,
    fun h => ⟨(hrel.2 ⟨h.1, h.2.1⟩).1, (hrel.2 ⟨h.1, h.2.1⟩).2, h.2.2⟩⟩

/-- **From good paths to all data.**  A property of the numbered basepoints and the path that
survives moving the basepoints inside their regions holds for a generic path of any data with a
marked point in every region, when it holds at good paths of the moved diagrams. -/
theorem holdsForGenericPath_of_good (A : NearlySymmetricData P.D)
    (hA : Disjoint (closure A.nearDiagonal) (torus (range ∘ P.D.lower) ∪ torus (range ∘ P.D.upper)))
    (Φ : (Fin k → P.D.Surface) → P.Path → Prop)
    (hΦ : ∀ w', (∀ i, w' i ∈
      connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (P.w i)) →
        ∀ J, Φ w' J → Φ P.w J)
    (h : ∀ w' hw', ∀ a : AnalyticData (P.moved w' hw').D, ∀ J, IsGood (P.moved w' hw') a J →
      Φ w' J) :
    A.HoldsForGenericPath fun J => Φ P.w J := by
  obtain ⟨v, hvA, hv⟩ := Grid.exists_marked_mem_region P.D A
  choose f hf using fun i : Fin k => P.range_w ▸ mem_range_self i
  have hw' : ∀ i, v (f i) ∈
      connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (P.w i) :=
    fun i => hf i ▸ hv (f i)
  let a : AnalyticData (P.moved _ hw').D :=
    { marked := A.marked
      nearDiagonal := A.nearDiagonal
      metric := A.metric
      isData := A.isData
      meetsEveryRegion := A.meetsEveryRegion
      disjoint_closure := hA
      w_mem := fun m => hvA _ }
  obtain ⟨U, hU, hd, hUP⟩ := (P.moved _ hw').holdsForGenericPath_isGood a
  exact ⟨U, hU, hd, fun J hJ => hΦ _ hw' _ (h _ hw' a _ (hUP J hJ))⟩

end LinkPointed

/-- **The comparison with a grid for all data** follows from the one at good paths of the
diagrams with moved basepoints. -/
theorem holdsForGenericPath_core_of_good {n l : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} {G : Diagram n}
    {start : Fin l → Fin n}
    (hgood : ∀ P : LinkPointed l, P.IsDiagramOfLink (Manifold.sphereOrientation 3) L id →
      P.D.IsAdmissible → ∀ (w' : Fin l → P.D.Surface)
        (hw' : ∀ i, w' i ∈
          connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (P.w i))
        (A : AnalyticData (P.moved w' hw').D) (J : P.Path),
        LinkPointed.IsGood (P.moved w' hw') A J →
        ∃ (M : P.D.Generator → ℤ) (A' : P.D.Generator → Fin l → ℚ),
          IsGrading (range ∘ P.D.lower) (range ∘ P.D.upper) w' P.z J id M A' ∧
          letI := (MvPolynomial.rename start : MvPolynomial (Fin l) (ZMod 2) →ₐ[ZMod 2]
            MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
          Grid.FilteredQuasiIsomorphic
            (fun i : Fin l => Pi.single (G.comp (start i)) (1 : ℚ))
            (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup)
            (fun s => (G.alexanderFiltration (ZMod 2) s).restrictScalars
              (MvPolynomial (Fin l) (ZMod 2)))
            ((G.gridDifferential (ZMod 2) (fun _ => 1)).restrictScalars
              (MvPolynomial (Fin l) (ZMod 2)))
            (maslovPiece M)
            (fun s => alexanderLevel id A' fun i => s (G.comp (start i)))
            (minusDifferential (range ∘ P.D.lower) (range ∘ P.D.upper) w' J)) :
    ∀ P : LinkPointed l, P.IsDiagramOfLink (Manifold.sphereOrientation 3) L id →
      P.D.IsAdmissible → ∀ A : NearlySymmetricData P.D,
        Disjoint (closure A.nearDiagonal) (torus (range ∘ P.D.lower) ∪ torus (range ∘ P.D.upper)) →
        A.HoldsForGenericPath fun J =>
        ∃ (M : P.D.Generator → ℤ) (A' : P.D.Generator → Fin l → ℚ),
          IsGrading (range ∘ P.D.lower) (range ∘ P.D.upper) P.w P.z J id M A' ∧
          letI := (MvPolynomial.rename start : MvPolynomial (Fin l) (ZMod 2) →ₐ[ZMod 2]
            MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
          Grid.FilteredQuasiIsomorphic
            (fun i : Fin l => Pi.single (G.comp (start i)) (1 : ℚ))
            (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup)
            (fun s => (G.alexanderFiltration (ZMod 2) s).restrictScalars
              (MvPolynomial (Fin l) (ZMod 2)))
            ((G.gridDifferential (ZMod 2) (fun _ => 1)).restrictScalars
              (MvPolynomial (Fin l) (ZMod 2)))
            (maslovPiece M)
            (fun s => alexanderLevel id A' fun i => s (G.comp (start i)))
            (minusDifferential (range ∘ P.D.lower) (range ∘ P.D.upper) P.w J) := by
  intro P hP hadm A hA
  refine P.holdsForGenericPath_of_good A hA (fun w' J =>
        ∃ (M : P.D.Generator → ℤ) (A' : P.D.Generator → Fin l → ℚ),
          IsGrading (range ∘ P.D.lower) (range ∘ P.D.upper) w' P.z J id M A' ∧
          letI := (MvPolynomial.rename start : MvPolynomial (Fin l) (ZMod 2) →ₐ[ZMod 2]
            MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
          Grid.FilteredQuasiIsomorphic
            (fun i : Fin l => Pi.single (G.comp (start i)) (1 : ℚ))
            (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup)
            (fun s => (G.alexanderFiltration (ZMod 2) s).restrictScalars
              (MvPolynomial (Fin l) (ZMod 2)))
            ((G.gridDifferential (ZMod 2) (fun _ => 1)).restrictScalars
              (MvPolynomial (Fin l) (ZMod 2)))
            (maslovPiece M)
            (fun s => alexanderLevel id A' fun i => s (G.comp (start i)))
            (minusDifferential (range ∘ P.D.lower) (range ∘ P.D.upper) w' J))
    ?_ (hgood P hP hadm)
  rintro w' hw' J ⟨M, A', hg, hq⟩
  refine ⟨M, A', (P.isGrading_iff_of_mem_region w' hw').1 hg, ?_⟩
  rwa [minusDifferential_eq_of_mem_region P.D P.w w' P.w_mem_offCurves hw' J] at hq

end FloerAnalysis.Link
