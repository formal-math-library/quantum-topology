/-
Moving finitely many parametrised intervals of a surface onto others.
-/
import Canon.Other.Proofs.Lemmas.Analysis.EmbeddingFamily
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Reflection
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PolarModel
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs

/-!
# Moving intervals with strips about them

A strip about a parametrised interval of a surface is an injective local diffeomorphism of the
plane that is the interval on the axis.  In a connected oriented surface intervals with disjoint
strips are carried, parameter by parameter, onto any others with disjoint strips by an
orientation preserving diffeomorphism: each interval is drawn in along its strip by one and the
same motion of the plane until it lies in a small disc, and the discs are moved by the disc
theorem.

## Main definitions

* `Canon.axisPoint`: the points of the first axis of the plane.

## Main results

* `Canon.exists_diffeomorph_strips`.
-/

noncomputable section

open Set Function Filter Metric Module
open scoped Manifold ContDiff Topology

namespace Canon

/-- The point of the first axis of the plane with coordinate `t`. -/
def axisPoint (t : ℝ) : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 t

/-- The norm of a point of the axis. -/
theorem norm_axisPoint (t : ℝ) : ‖axisPoint t‖ = |t| := by
  rw [axisPoint, PiLp.norm_single, Real.norm_eq_abs]

/-- The reflection of the plane fixes the axis. -/
theorem polarReflection_axisPoint (t : ℝ) : polarReflection (axisPoint t) = axisPoint t := by
  ext i
  fin_cases i <;> simp [polarReflection, axisPoint, Complex.orthonormalBasisOneI]

/-- A motion of the plane with compact support draws the axis interval into a small disc. -/
theorem exists_drawIn {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ S : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), IsSupportedDiffeotopic S ∧
      ∀ t : ℝ, |t| ≤ 1 → ‖S (axisPoint t)‖ < ρ := by
  obtain ⟨g, hg, hout, hmono, hnear⟩ := exists_radial_squeeze (0 : EuclideanSpace ℝ (Fin 2))
    (l := ρ / 4) (l' := ρ / 2) (m := ρ / 2) (r' := 1) (r := 2) (δ := ρ / 4) (by positivity)
    (by linarith) le_rfl (by linarith) (by norm_num) (by positivity)
  simp only [sub_zero] at hout hmono hnear
  refine ⟨g 1, ⟨g, closedBall 0 2, isCompact_closedBall _ _, hg.smooth, fun s q hq => hout s q ?_,
    fun q => by rw [hg.zero, id_eq], rfl, hg.injective, hg.injective_fderiv⟩, fun t ht => ?_⟩
  · rw [mem_closedBall_zero_iff, not_le] at hq
    exact fun h => lt_irrefl (2 : ℝ) (hq.trans h.2)
  · rcases le_or_gt (ρ / 2) |t| with h | h
    · have := abs_lt.1 (hnear (axisPoint t) (by rw [norm_axisPoint]; exact ⟨h, ht⟩))
      linarith
    · have h1 := hmono (axisPoint t) (axisPoint (ρ / 2))
        (by rw [norm_axisPoint, norm_axisPoint, abs_of_pos (half_pos hρ)]; exact h.le)
      have h2 := abs_lt.1 (hnear (axisPoint (ρ / 2)) (by
        rw [norm_axisPoint, abs_of_pos (half_pos hρ)]; exact ⟨le_rfl, by linarith⟩))
      linarith

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] {n : ℕ}

omit [IsManifold (𝓡 2) ∞ M] in
/-- A motion of the plane with compact support is run in all of finitely many disjoint strips at
once. -/
theorem exists_move_in_strips {E : Fin n → EuclideanSpace ℝ (Fin 2) → M}
    (hE : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (E i)) (hi : ∀ i, Injective (E i))
    (hd : Pairwise fun i j => Disjoint (range (E i)) (range (E j)))
    {S : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hS : IsSupportedDiffeotopic S) :
    ∃ h, IsIsotopicToIdIn (𝓡 2) univ h ∧ ∀ i q, h (E i q) = E i (S q) := by
  classical
  suffices ∀ s : Finset (Fin n), ∃ h, IsIsotopicToIdIn (𝓡 2) univ h ∧
      (∀ i ∈ s, ∀ q, h (E i q) = E i (S q)) ∧ ∀ i ∉ s, ∀ q, h (E i q) = E i q by
    obtain ⟨h, hh, hs, -⟩ := this Finset.univ
    exact ⟨h, hh, fun i => hs i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨id, .id, by simp, fun i _ q => rfl⟩
  | insert a s ha ih =>
    obtain ⟨h, hh, hin, hout⟩ := ih
    have ha' := isIsotopicToIdIn_extendById_of_supported (hE a) (hi a) subset_rfl hS
    have hoff : ∀ i ≠ a, ∀ q, extendById (E a) S (E i q) = E i q := fun i hia q =>
      ha'.apply_of_notMem fun hq => disjoint_left.1 (hd hia) (mem_range_self q) hq
    refine ⟨extendById (E a) S ∘ h, (ha'.mono (subset_univ _)).comp hh, fun i hi' q => ?_,
      fun i hi' q => ?_⟩
    · rcases Finset.mem_insert.1 hi' with rfl | hi'
      · rw [comp_apply, hout i ha, extendById_apply (hi i)]
      · rw [comp_apply, hin i hi', hoff i fun e => ha (e ▸ hi')]
    · rw [Finset.mem_insert, not_or] at hi'
      rw [comp_apply, hout i hi'.2, hoff i hi'.1]

omit [T2Space M] in
/-- A strip or its reflection in the axis has a given sense of rotation at the centre. -/
theorem exists_oriented_strip (o : ManifoldOrientation (𝓡 2) M)
    (p : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))
    {E : EuclideanSpace ℝ (Fin 2) → M} (hE : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ E)
    (hi : Injective E) :
    ∃ E' : EuclideanSpace ℝ (Fin 2) → M, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ E' ∧ Injective E' ∧
      range E' = range E ∧ (∀ t, E' (axisPoint t) = E (axisPoint t)) ∧
      PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p) o E' 0 := by
  rcases preservesOrientationAt_or_comp o (hE 0) p polarReflection det_polarReflection with h | h
  · exact ⟨E, hE, hi, rfl, fun _ => rfl, h⟩
  · let R : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2) :=
      polarReflection.toContinuousLinearEquiv.toDiffeomorph
    exact ⟨E ∘ polarReflection, fun z => (R.isLocalDiffeomorph z).comp (g := E) (hg := hE _),
      hi.comp polarReflection.injective, polarReflection.surjective.range_comp E,
      fun t => congrArg E (polarReflection_axisPoint t), h⟩

/-- **Intervals with strips are carried onto one another.**  In a connected oriented surface an
orientation preserving diffeomorphism carries finitely many intervals with disjoint strips,
parameter by parameter, onto as many others with disjoint strips. -/
theorem exists_diffeomorph_strips [ConnectedSpace M] (o : ManifoldOrientation (𝓡 2) M)
    {E F : Fin n → EuclideanSpace ℝ (Fin 2) → M}
    (hE : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (E i)) (hEi : ∀ i, Injective (E i))
    (hEd : Pairwise fun i j => Disjoint (range (E i)) (range (E j)))
    (hF : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (F i)) (hFi : ∀ i, Injective (F i))
    (hFd : Pairwise fun i j => Disjoint (range (F i)) (range (F j))) :
    ∃ φ : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M, IsOrientationPreserving o o φ ∧
      ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, φ (E i (axisPoint t)) = F i (axisPoint t) := by
  let p := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
  choose E' hE' hEi' hEr hEa hEo using fun i => exists_oriented_strip o p (hE i) (hEi i)
  choose F' hF' hFi' hFr hFa hFo using fun i => exists_oriented_strip o p (hF i) (hFi i)
  have hEd' : Pairwise fun i j => Disjoint (range (E' i)) (range (E' j)) := fun i j hij => by
    simpa only [hEr] using hEd hij
  have hFd' : Pairwise fun i j => Disjoint (range (F' i)) (range (F' j)) := fun i j hij => by
    simpa only [hFr] using hFd hij
  have hcentre : ∀ {G : Fin n → EuclideanSpace ℝ (Fin 2) → M},
      (Pairwise fun i j => Disjoint (range (G i)) (range (G j))) → Injective fun i => G i 0 :=
    fun {G} hG i j h => by_contra fun hij =>
      disjoint_left.1 (hG hij) (mem_range_self 0) ⟨0, h.symm⟩
  obtain ⟨g, hg, hgerm⟩ := exists_isCompactlyIsotopicToId_germs (n := 2) le_rfl
    (fun i => hE' i 0) (fun i => hF' i 0) hEo hFo (hcentre hEd') (hcentre hFd')
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hgerm)
  obtain ⟨S, hS, hSt⟩ := exists_drawIn (lt_min hρ one_pos) (min_le_right ρ 1)
  obtain ⟨hA, hhA, hAE⟩ := exists_move_in_strips hE' hEi' hEd' hS
  obtain ⟨hB, hhB, hBF⟩ := exists_move_in_strips hF' hFi' hFd' hS
  obtain ⟨hB', hhB', hBl, -⟩ := hhB.exists_inverse
  have hh : IsIsotopicToIdIn (𝓡 2) univ (hB' ∘ (g ∘ hA)) :=
    hhB'.comp (hg.isIsotopicToIdIn_univ.comp hhA)
  obtain ⟨φ, hφ⟩ := hh.exists_diffeomorph
  refine ⟨φ, hφ ▸ hh.isCompactlyIsotopicToId.isOrientationPreserving, fun i t ht => ?_⟩
  have hb : g (E' i (S (axisPoint t))) = F' i (S (axisPoint t)) := hball (by
    rw [dist_zero_right]
    exact (hSt t (abs_le.2 ht)).trans_le (min_le_left _ _)) i
  rw [hφ, comp_apply, comp_apply, ← hEa, hAE, hb, ← hBF, hBl, hFa]

end Canon
