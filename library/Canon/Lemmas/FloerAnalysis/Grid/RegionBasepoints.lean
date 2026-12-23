/-
Moving the basepoints of a pointed diagram inside their regions.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves

/-!
# Basepoints moved inside their regions

The multiplicity of a class at a point off the circles depends only on the region of the point.
So when every basepoint of a pointed diagram is moved inside its region, to a marked point say,
the new diagram has the same generators, hat differential, relative gradings, levels and periodic
domains.

## Main results

* `FloerAnalysis.Grid.moveBasepoints`: the diagram with the moved basepoints.
* `FloerAnalysis.Grid.hatDifferential_moveBasepoints`: the same hat differential.
* `FloerAnalysis.Grid.hasDegreeDifference_moveBasepoints`,
  `FloerAnalysis.Grid.isLevel_moveBasepoints`, `FloerAnalysis.Grid.vanishesOnPeriodic_moveBasepoints`,
  `FloerAnalysis.Grid.isAdmissible_moveBasepoints`: the rest of the hat complex.
* `FloerAnalysis.Grid.exists_marked_mem_region`: every basepoint has a marked point in its region.
-/

open Set Topology HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Grid

variable (D : PointedDiagram) (w' : Fin D.k → D.Surface)
  (hw' : ∀ i, w' i ∈
    connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (D.w i))

/-- The complement of both families of circles, as regions see it. -/
theorem offCurves_eq_compl :
    offCurves (range ∘ D.lower) (range ∘ D.upper) =
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)ᶜ := rfl

/-- Points of one region have the same multiplicities. -/
theorem isClassMultiplicity_iff_of_mem_region {p q : D.Surface}
    (hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hq : q ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p)
    {x y : SymmetricProductSpace D.Surface D.d}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y) (n : ℤ) :
    IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q φ n ↔
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) p φ n := by
  obtain ⟨f, hf⟩ := exists_isDomain φ
  rw [hf p hp, hf q (connectedComponentIn_subset _ _ hq),
    hf.eq_of_mem_connectedComponentIn (fun i => (D.isClosed_circles i).1)
      (fun i => (D.isClosed_circles i).2) hp hq]

include hw'

/-- Moved basepoints lie off the curves. -/
theorem moved_mem_offCurves (i : Fin D.k) :
    w' i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
  connectedComponentIn_subset _ _ (hw' i)

/-- A moved basepoint is in the component of the old one off either family of circles. -/
theorem moved_mem_component (i : Fin D.k) {A : Set D.Surface}
    (hA : offCurves (range ∘ D.lower) (range ∘ D.upper) ⊆ Aᶜ) :
    w' i ∈ connectedComponentIn Aᶜ (D.w i) :=
  connectedComponentIn_mono _ hA (hw' i)

/-- One moved basepoint in every component off one family of circles. -/
theorem existsUnique_moved {A : Set D.Surface}
    (hA : offCurves (range ∘ D.lower) (range ∘ D.upper) ⊆ Aᶜ) {p : D.Surface}
    (h : ∃! m, D.w m ∈ connectedComponentIn Aᶜ p) :
    ∃! m, w' m ∈ connectedComponentIn Aᶜ p := by
  have key : ∀ m, w' m ∈ connectedComponentIn Aᶜ p ↔ D.w m ∈ connectedComponentIn Aᶜ p := by
    intro m
    have hm := moved_mem_component D w' hw' m hA
    constructor
    · intro h1
      rw [connectedComponentIn_eq h1, ← connectedComponentIn_eq hm]
      exact mem_connectedComponentIn (hA (D.w_notMem m))
    · intro h1
      rwa [connectedComponentIn_eq h1]
  simpa only [key] using h

omit hw' in
/-- The diagram with the basepoints moved inside their regions. -/
@[reducible] def moveBasepoints (hw' : ∀ i, w' i ∈
    connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (D.w i)) :
    PointedDiagram :=
  { D with
    w := w'
    w_injective := fun m m' e => by
      have hA : offCurves (range ∘ D.lower) (range ∘ D.upper) ⊆
          (⋃ i, range (D.lower i))ᶜ := fun p hp h => hp (Or.inl h)
      have hp : D.w m ∈ (⋃ i, range (D.lower i))ᶜ := hA (D.w_notMem m)
      refine (D.lower_component _ hp).unique (mem_connectedComponentIn hp) ?_
      rw [connectedComponentIn_eq (e ▸ moved_mem_component D w' hw' m hA),
        ← connectedComponentIn_eq (moved_mem_component D w' hw' m' hA)]
      exact mem_connectedComponentIn (hA (D.w_notMem m'))
    w_notMem := moved_mem_offCurves D w' hw'
    lower_component := fun p hp => existsUnique_moved D w' hw' (fun _ h h' => h (Or.inl h'))
      (D.lower_component p hp)
    upper_component := fun p hp => existsUnique_moved D w' hw' (fun _ h h' => h (Or.inr h'))
      (D.upper_component p hp) }

/-- The multiplicities at a moved basepoint are those at the old one. -/
theorem isClassMultiplicity_moved (i : Fin D.k) {x y : SymmetricProductSpace D.Surface D.d}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y) (n : ℤ) :
    IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w' i) φ n ↔
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ n :=
  isClassMultiplicity_iff_of_mem_region D (D.w_notMem i) (hw' i) φ n

/-- **The hat differential** does not change. -/
theorem hatDifferential_moveBasepoints (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) :
    (moveBasepoints D w' hw').hatDifferential J = D.hatDifferential J := by
  show hatFloerDifferential SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) w' w' J =
    hatFloerDifferential SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.w D.w J
  unfold hatFloerDifferential
  refine congrArg _ (funext fun x => finsum_congr fun y => congrArg _ ?_)
  congr 1
  funext φ
  refine propext (and_congr_right fun _ => forall_congr' fun i => ?_)
  have h := isClassMultiplicity_moved D w' hw' i φ
  exact and_congr (forall_congr' fun n => iff_congr (h n) Iff.rfl)
    (forall_congr' fun n => iff_congr (h n) Iff.rfl)

/-- The relative Maslov grading does not change. -/
theorem hasDegreeDifference_moveBasepoints :
    (moveBasepoints D w' hw').HasDegreeDifference = D.HasDegreeDifference := by
  funext x y m
  refine propext (exists_congr fun φ => exists_congr fun μ => exists_congr fun nw =>
    and_congr_right fun _ => and_congr_left fun _ => forall_congr' fun i => ?_)
  exact isClassMultiplicity_moved D w' hw' i φ (nw i)

/-- The levels do not change. -/
theorem isLevel_moveBasepoints {Γ : Type*} [AddCommGroupWithOne Γ] (z : Finset D.Surface)
    (A : D.Generator → Γ) : (moveBasepoints D w' hw').IsLevel z A ↔ D.IsLevel z A := by
  refine forall_congr' fun x => forall_congr' fun y => forall_congr' fun φ =>
    forall_congr' fun c => forall_congr' fun n => imp_congr_left (forall_congr' fun i => ?_)
  exact isClassMultiplicity_moved D w' hw' i φ c

/-- The periodic domains that vanish at the basepoints do not change. -/
theorem isPeriodicDomain_moved (P : D.Surface → ℤ) :
    Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower) (Manifold3.circleSet D.upper)
        (range w') P ↔
      Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower) (Manifold3.circleSet D.upper)
        (range D.w) P := by
  refine and_congr_right fun hP => and_congr_left fun _ => ?_
  simp only [forall_mem_range]
  refine forall_congr' fun i => ?_
  rw [hP (D.w i) ⟨trivial, D.w_notMem i⟩ (w' i) (by
    rw [← compl_eq_univ_sdiff, ← offCurves_eq_compl]
    exact hw' i)]

/-- Admissibility does not change. -/
theorem isAdmissible_moveBasepoints : (moveBasepoints D w' hw').IsAdmissible ↔ D.IsAdmissible :=
  forall_congr' fun P => imp_congr_left (isPeriodicDomain_moved D w' hw' P)

/-- The condition to filter does not change. -/
theorem vanishesOnPeriodic_moveBasepoints (z : Finset D.Surface) :
    (moveBasepoints D w' hw').VanishesOnPeriodic z ↔ D.VanishesOnPeriodic z :=
  forall_congr' fun P => imp_congr_left (isPeriodicDomain_moved D w' hw' P)

/-- A copy of the hat complex of one diagram is one of the other. -/
theorem isHatComplex_moveBasepoints (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
    (z : Finset D.Surface) (C : GridConcordance.FilteredComplex) :
    IsHatComplex (moveBasepoints D w' hw') J z C ↔ IsHatComplex D J z C := by
  refine exists_congr fun e => and_congr ?_ (and_congr ?_ ?_)
  · rw [hasDegreeDifference_moveBasepoints]
  · exact isLevel_moveBasepoints D w' hw' z _
  · rw [hatDifferential_moveBasepoints]

omit hw' in
/-- **Every basepoint has a marked point in its region.** -/
theorem exists_marked_mem_region (A : NearlySymmetricData D) :
    ∃ w' : Fin D.k → D.Surface, (∀ i, w' i ∈ A.marked) ∧ ∀ i, w' i ∈
      connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (D.w i) := by
  have h : ∀ i, ∃ q, q ∈ A.marked ∧ q ∈
      connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (D.w i) := by
    intro i
    have hset : offCurves (range ∘ D.lower) (range ∘ D.upper) =
        (⋃ k, (range ∘ D.lower) k ∪ (range ∘ D.upper) k)ᶜ := FloerAnalysis.offCurves_eq
    have hw : D.w i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := D.w_notMem i
    rw [hset] at hw
    obtain ⟨q, hq, hq'⟩ := A.meetsEveryRegion (D.w i) hw
    exact ⟨q, hq, hset.symm ▸ hq'⟩
  choose w' h1 h2 using h
  exact ⟨w', h1, h2⟩

end FloerAnalysis.Grid
