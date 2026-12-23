/-
The levels of the generator that define Υ, on grid diagrams: concordance and the genus bound.
-/
import Canon.Knot.FourBallGenus
import Canon.KnotFloer.Tau.Proofs.ConcordanceInvariance
import Canon.Lemmas.Diagram.Descending
import Canon.Lemmas.Diagram.PlaneMovieReverse
import Canon.Lemmas.Grid.Concordance.WeightCycle
import Canon.Lemmas.GridConcordance.Hat.UnknotTwoPresents
import Canon.Lemmas.Knot.SeifertExistence
import Canon.Lemmas.Knot.SliceMovie

/-!
# The levels that define Υ, on grid diagrams

For `0 < t ≤ 2` the weights `s` at which a grid diagram has the class of the generator of the
homology of `CFK^∞` in the region `(t / 2) j + (1 - t / 2) i ≤ s` depend only on the concordance
class of the knot.  Along a movie of Euler characteristic `-2 g` they move by at most `(t / 2) g`,
and for the unknot they are the `s ≥ 0`; so for a knot with a slice surface of genus `g` they
contain `(t / 2) g` and are at least `-(t / 2) g`.

## Main results

* `Grid.hasWeightCycle_iff_of_presents`, `Grid.hasWeightCycle_of_planeMovie`: weight cycles.
* `Grid.hasLevelClass_iff_of_presents`, `Grid.hasLevelClass_iff_of_concordant`: invariance.
* `Grid.hasLevelClass_fourBallGenus`, `Grid.neg_fourBallGenus_le_of_hasLevelClass`: the bound.
-/

open scoped Manifold

namespace Grid

variable {p : ℕ} {j : ℕ → ℤ}

/-- The diagrams of one knot have weight cycles in the same levels, whatever the marked column. -/
theorem hasWeightCycle_iff_of_presents (hj : ∀ k, j k + 1 ≤ j (k + 1)) {n n' : ℕ} {G : Diagram n}
    {G' : Diagram n'} {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : G.Presents K) (h' : G'.Presents K) (μ : Fin n) (μ' : Fin n') (a : ℤ) :
    G.HasWeightCycle μ p j a ↔ G'.HasWeightCycle μ' p j a := by
  obtain ⟨start, hs⟩ := Diagram.presents_iff_exists_presentsAt.1 h
  obtain ⟨start', hs'⟩ := Diagram.presents_iff_exists_presentsAt.1 h'
  obtain ⟨e, -⟩ := hs.exists_labelling
  have hm := Diagram.lMoveEquiv_of_presentsAt K G G' start start' hs hs' (fun _ => 0) (fun _ => 0)
    (fun _ => rfl) (fun a => Subsingleton.elim _ a) (fun _ => rfl) fun a => Subsingleton.elim _ a
  have key := (isFamilyKind_hasWeightFamily p hj).lMove hm e (fun c => Subsingleton.elim _ _)
    (m := fun _ => μ) (fun i => Subsingleton.elim _ _) (m' := fun _ => μ')
    (fun i => Subsingleton.elim _ _) (fun _ => 0) (a + 1)
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · simpa using (key.1 (hz.hasWeightFamily hj _)).hasWeightCycle hj
  · simpa using (key.2 (hz.hasWeightFamily hj _)).hasWeightCycle hj

/-- **Weight cycles along a connected movie between knot diagrams**: one of level `a` at the first
level gives one of level `b` at the last, where `2 b` is `2 a` minus the Euler characteristic. -/
theorem hasWeightCycle_of_planeMovie (hj : ∀ k, j k + 1 ≤ j (k + 1)) (M : _root_.Diagram.PlaneMovie)
    (hM : M.IsConnected) {D₀ D₁ : _root_.Diagram.PlaneDiagram 1} (h0 : M.level 0 = ⟨1, D₀⟩)
    (hN : M.level (Fin.last M.length) = ⟨1, D₁⟩)
    {k k' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hD₀ : D₀.IsDiagramOf k) (hK : K.IsotopicB k.toSphere)
    (hD₁ : D₁.IsDiagramOf k') (hK' : K'.IsotopicB k'.toSphere)
    {n n' : ℕ} {G : Diagram n} {G' : Diagram n'} (hG : G.Presents K) (hG' : G'.Presents K')
    (μ : Fin n) (μ' : Fin n') {a : ℤ} (ha : G.HasWeightCycle μ p j a) :
    ∃ b : ℤ, 2 * b = 2 * a - M.euler ∧ G'.HasWeightCycle μ' p j b := by
  have h : LevelFamily (fun {_n _l} G m cl L => Diagram.HasWeightFamily G m cl p j L)
      ⟨1, D₀⟩ (fun _ => 0) (a + 1) := by
    intro Lk hLk m H start hH
    have hp : H.Presents K := ((Diagram.PresentsAt.presents hH).of_isotopic
      ((Knot.Link.isotopic_toSphere_iff.2 (hLk.isotopic hD₀)).trans hK.symm))
    rw [show start = fun _ : Fin 1 => start 0 from funext fun t => by rw [Subsingleton.elim t 0]]
    exact ((hasWeightCycle_iff_of_presents hj hG hp μ (start 0) a).1 ha).hasWeightFamily hj _
  obtain ⟨cl, L, hL, hF⟩ :=
    exists_levelFamily_of_planeMovie (isFamilyKind_hasWeightFamily p hj) M hM h0 hN h
  obtain ⟨start, hs⟩ := Diagram.presents_iff_exists_presentsAt.1 hG'
  exact ⟨L - 1, by omega, (hasWeightCycle_iff_of_presents hj hG' hG' (start 0) μ' _).1
    ((hF k' hD₁ _ G' start (hs.of_isotopic hK')).hasWeightCycle hj)⟩

variable {t : ℝ}

/-- The diagrams of one knot have the class of the generator at the same weights, whatever the
marked column. -/
theorem hasLevelClass_iff_of_presents (ht : 0 < t) (ht2 : t ≤ 2) {n n' : ℕ} {G : Diagram n}
    {G' : Diagram n'} {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : G.Presents K) (h' : G'.Presents K) (μ : Fin n) (μ' : Fin n') (s : ℝ) :
    G.HasLevelClass μ t s ↔ G'.HasLevelClass μ' t s := by
  rw [show s = s + t / 2 * (0 : ℤ) by simp, Diagram.hasLevelClass_iff ht,
    Diagram.hasLevelClass_iff ht]
  exact exists_congr fun p =>
    hasWeightCycle_iff_of_presents (levelOffset_add_one_le ht ht2 s p) h h' μ μ' 0

/-- **The weights along a connected movie between knot diagrams** rise by at most `t / 4` times
minus the Euler characteristic. -/
theorem hasLevelClass_of_planeMovie (ht : 0 < t) (ht2 : t ≤ 2) (M : _root_.Diagram.PlaneMovie)
    (hM : M.IsConnected) {D₀ D₁ : _root_.Diagram.PlaneDiagram 1} (h0 : M.level 0 = ⟨1, D₀⟩)
    (hN : M.level (Fin.last M.length) = ⟨1, D₁⟩)
    {k k' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hD₀ : D₀.IsDiagramOf k) (hK : K.IsotopicB k.toSphere)
    (hD₁ : D₁.IsDiagramOf k') (hK' : K'.IsotopicB k'.toSphere)
    {n n' : ℕ} {G : Diagram n} {G' : Diagram n'} (hG : G.Presents K) (hG' : G'.Presents K')
    (μ : Fin n) (μ' : Fin n') {s : ℝ} (hs : G.HasLevelClass μ t s) :
    G'.HasLevelClass μ' t (s - t / 4 * M.euler) := by
  rw [show s = s + t / 2 * (0 : ℤ) by simp, Diagram.hasLevelClass_iff ht] at hs
  obtain ⟨p, hp⟩ := hs
  obtain ⟨b, hb, hb'⟩ := hasWeightCycle_of_planeMovie (levelOffset_add_one_le ht ht2 s p) M hM
    h0 hN hD₀ hK hD₁ hK' hG hG' μ μ' hp
  have hb2 : (2 : ℝ) * (b : ℝ) = -(M.euler : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hb
    push_cast at this
    linarith
  rw [show s - t / 4 * M.euler = s + t / 2 * (b : ℝ) by linear_combination (-(t / 4)) * hb2,
    Diagram.hasLevelClass_iff ht]
  exact ⟨p, hb'⟩

/-- **Concordant knots have the class of the generator at the same weights.** -/
theorem hasLevelClass_iff_of_concordant (ht : 0 < t) (ht2 : t ≤ 2)
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : Knot.Concordant K K') {n n' : ℕ} {G : Diagram n} {G' : Diagram n'} (hG : G.Presents K)
    (hG' : G'.Presents K') (μ : Fin n) (μ' : Fin n') (s : ℝ) :
    G.HasLevelClass μ t s ↔ G'.HasLevelClass μ' t s := by
  have key : ∀ {J J' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1},
      Knot.Concordant J J' → ∀ {q q' : ℕ} {H : Diagram q} {H' : Diagram q'},
      H.Presents J → H'.Presents J' → ∀ ν ν', H.HasLevelClass ν t s →
        H'.HasLevelClass ν' t s := by
    intro J J' hJ q q' H H' hH hH' ν ν' ha
    obtain ⟨k, k', M, D₀, D₁, hK, hK', h0, hN, hD₀, hD₁, he, hM⟩ := hJ.exists_planeMovie_sphere
    simpa [he] using hasLevelClass_of_planeMovie ht ht2 M hM h0 hN hD₀ hK hD₁ hK' hH hH' ν ν' ha
  exact ⟨key h hG hG' μ μ', key h.symm hG' hG μ' μ⟩

/-- A slice surface of genus `g` gives movies both ways between a diagram of the knot and one of
the unknot that moves the weights by at most `(t / 2) g`. -/
private theorem exists_shift_of_isSliceSurface (ht : 0 < t) (ht2 : t ≤ 2)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {S : Set (EuclideanSpace ℝ (Fin 4))} {g : ℕ} (hS : Knot.IsSliceSurface K S g)
    {n : ℕ} {G : Diagram n} (hG : G.Presents K) (μ : Fin n) (s : ℝ) :
    (Diagram.unknotTwo.HasLevelClass 0 t s → G.HasLevelClass μ t (s + t / 2 * g)) ∧
      (G.HasLevelClass μ t s → Diagram.unknotTwo.HasLevelClass 0 t (s + t / 2 * g)) := by
  obtain ⟨k, M, D₀, D₁, hK, hD₁, hD₀, h0, hN, he, hc⟩ := hS.exists_planeMovie
  have hM : M.IsConnected :=
    M.isConnected_of_forall_eq hc (Fin.cast (congrArg Sigma.fst h0).symm 0)
  have hM' : M.reverse.IsConnected :=
    M.reverse.isConnected_of_forall_eq (fun T hT => M.forall_eq_reverse hc T hT)
      (Fin.cast (congrArg Sigma.fst ((M.level_reverse_zero).trans hN)).symm 0)
  obtain ⟨k₀, hk₀⟩ := D₀.exists_isDiagramOf
  have hk : Knot.unknot.toSphere.IsotopicB k₀.toSphere :=
    (Knot.Link.isotopic_toSphere_iff.2 (hk₀.isotopic_unknot_of_crossingNumber_le_two
      (by rw [D₀.crossingNumber_eq_zero_iff.2 hD₀]; exact Nat.zero_le 2))).symm
  have hu := GridConcordance.presents_unknotTwo
  have hg : s - t / 4 * M.euler = s + t / 2 * g := by
    rw [he]
    push_cast
    ring
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact hg ▸ hasLevelClass_of_planeMovie ht ht2 M hM h0 hN hk₀ hk hD₁ hK hu hG 0 μ h
  · have h1 := hasLevelClass_of_planeMovie ht ht2 M.reverse hM' (M.level_reverse_zero.trans hN)
      (M.level_reverse_last.trans h0) hD₁ hK hk₀ hk hG hu μ 0 h
    rwa [M.euler_reverse, hg] at h1

/-- **A slice surface of genus `g` gives the class at the weight `(t / 2) g`.** -/
theorem hasLevelClass_of_isSliceSurface (ht : 0 < t) (ht2 : t ≤ 2)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {S : Set (EuclideanSpace ℝ (Fin 4))} {g : ℕ} (hS : Knot.IsSliceSurface K S g)
    {n : ℕ} {G : Diagram n} (hG : G.Presents K) (μ : Fin n) :
    G.HasLevelClass μ t (t / 2 * g) := by
  simpa using (exists_shift_of_isSliceSurface ht ht2 hS hG μ 0).1
    ((Diagram.unknotTwo_hasLevelClass_iff 0 ht2).2 le_rfl)

/-- **A slice surface of genus `g` leaves no class below the weight `-(t / 2) g`.** -/
theorem neg_le_of_hasLevelClass_of_isSliceSurface (ht : 0 < t) (ht2 : t ≤ 2)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {S : Set (EuclideanSpace ℝ (Fin 4))} {g : ℕ} (hS : Knot.IsSliceSurface K S g)
    {n : ℕ} {G : Diagram n} (hG : G.Presents K) {μ : Fin n} {s : ℝ}
    (hs : G.HasLevelClass μ t s) : -(t / 2 * g) ≤ s := by
  have := (Diagram.unknotTwo_hasLevelClass_iff 0 ht2).1
    ((exists_shift_of_isSliceSurface ht ht2 hS hG μ s).2 hs)
  linarith

/-- Some slice surface has the four-ball genus. -/
private theorem exists_isSliceSurface_fourBallGenus
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ S, Knot.IsSliceSurface K S (Knot.fourBallGenus K) :=
  Nat.sInf_mem (s := {g | ∃ S, Knot.IsSurfaceInBall K S g})
    (by obtain ⟨S, g, h⟩ := Knot.exists_isSliceSurface K; exact ⟨g, S, h⟩)

/-- **The class of the generator at the weight `(t / 2) g₄`**: `Υ(t) ≥ -t g₄` on grid diagrams. -/
theorem hasLevelClass_fourBallGenus (ht : 0 < t) (ht2 : t ≤ 2)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {n : ℕ} {G : Diagram n} (hG : G.Presents K) (μ : Fin n) :
    G.HasLevelClass μ t (t / 2 * Knot.fourBallGenus K) :=
  (exists_isSliceSurface_fourBallGenus K).elim fun _ hS =>
    hasLevelClass_of_isSliceSurface ht ht2 hS hG μ

/-- **No class below the weight `-(t / 2) g₄`**: `Υ(t) ≤ t g₄` on grid diagrams. -/
theorem neg_fourBallGenus_le_of_hasLevelClass (ht : 0 < t) (ht2 : t ≤ 2)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {n : ℕ} {G : Diagram n} (hG : G.Presents K) {μ : Fin n} {s : ℝ}
    (hs : G.HasLevelClass μ t s) : -(t / 2 * Knot.fourBallGenus K) ≤ s :=
  (exists_isSliceSurface_fourBallGenus K).elim fun _ hS =>
    neg_le_of_hasLevelClass_of_isSliceSurface ht ht2 hS hG hs

end Grid
