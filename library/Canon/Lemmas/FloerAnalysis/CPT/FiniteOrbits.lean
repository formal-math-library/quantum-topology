/-
Finitely many orbits of translations in a one-dimensional space of disks that is compact up to
translation.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.EndsCompactification
import Canon.Lemmas.HeegaardFloer.BigonModuli

/-!
# Finitely many orbits

Let `M` be a set of maps of the closed disk that is closed under the translations of the strip, on
which they act freely, and which is a one-dimensional topological manifold for the topology of
uniform convergence, such as a moduli space of holomorphic disks of index one.  Every orbit is
then open in `M`, by invariance of domain on the line.  So if every sequence in `M` has a
subsequence that converges in `M` after translations, there are finitely many orbits: this is the
last step of the finiteness of an index one moduli space.

## Main results

* `FloerAnalysis.isOpen_setOf_isTranslate`: the orbit of a point of `M` is open in `M`.
* `FloerAnalysis.finite_orbits_of_seq_compact`: there are finitely many orbits.
-/

open Filter Set Metric HeegaardFloer
open scoped Topology

namespace FloerAnalysis

variable {X : Type*} [TopologicalSpace X] {M : Set C(closedBall (0 : ℂ) 1, X)}

/-- In a set of maps of the disk that is closed under translation, with free translations and
charts on the line, the translates of each map form an open set. -/
theorem isOpen_setOf_isTranslate
    (hline : ∀ u : M, ∃ Φ : OpenPartialHomeomorph M ℝ, u ∈ Φ.source)
    (hinv : ∀ u ∈ M, ∀ v, IsTranslate u v → v ∈ M)
    (hfree : ∀ u ∈ M, ∀ (c d : ℝ) (hc : |c| < 1) (hd : |d| < 1),
      u.comp (diskTranslation c hc) = u.comp (diskTranslation d hd) → c = d)
    (u : M) : IsOpen {v : M | IsTranslate (u : C(closedBall (0 : ℂ) 1, X)) v} := by
  classical
  have hmem : ∀ c : ℝ, c ∈ Ioo (-1 : ℝ) 1 → |c| < 1 := fun c hc => abs_lt.2 hc
  set g : ℝ → M := fun c => if hc : |c| < 1 then
    ⟨u.1.comp (diskTranslation c hc),
      hinv u.1 u.2 _ (isTranslate_comp_diskTranslation u.1 hc)⟩ else u with hgdef
  have hg : ContinuousOn g (Ioo (-1) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : Continuous fun p : Ioo (-1 : ℝ) 1 × closedBall (0 : ℂ) 1 =>
        diskTranslation p.1 (hmem p.1 p.1.2) p.2 := by
      refine Continuous.subtype_mk ?_ _
      unfold diskTranslationFun
      exact Continuous.div (by fun_prop) (by fun_prop) fun p =>
        one_add_I_mul_ne_zero (hmem p.1 p.1.2) (mem_closedBall_zero_iff.1 p.2.2)
    have hcur : Continuous fun c : Ioo (-1 : ℝ) 1 =>
        u.1.comp (diskTranslation c (hmem c c.2)) :=
      ContinuousMap.continuous_of_continuous_uncurry _ (u.1.continuous.comp h)
    refine (hcur.subtype_mk fun c => hinv u.1 u.2 _
      (isTranslate_comp_diskTranslation u.1 (hmem c c.2))).congr fun c => ?_
    simp [hgdef, domRestrict, hmem c c.2]
  have hinj : InjOn g (Ioo (-1) 1) := fun c hc d hd h => by
    simp only [hgdef, hmem c hc, hmem d hd, dif_pos] at h
    exact hfree u.1 u.2 c d (hmem c hc) (hmem d hd) (congrArg Subtype.val h)
  convert GLUB.isOpen_image_of_injOn_line
    (fun p => ⟨OpenPartialHomeomorph.refl ℝ, mem_univ p⟩) hline isOpen_Ioo hg hinj
  ext v
  constructor
  · intro hv
    obtain ⟨c, hc, hvc⟩ := IsTranslate.exists_eq_comp_diskTranslation hv
    exact ⟨c, abs_lt.1 hc, Subtype.ext (by simp [hgdef, hc, hvc])⟩
  · rintro ⟨c, hc, rfl⟩
    simp only [hgdef, hmem c hc, dif_pos, mem_ofPred_eq]
    exact isTranslate_comp_diskTranslation u.1 (hmem c hc)

/-- A set of maps of the disk that is closed under translation, with free translations, charts
on the line and compactness up to translation, has finitely many orbits. -/
theorem finite_orbits_of_seq_compact
    (hline : ∀ u : M, ∃ Φ : OpenPartialHomeomorph M ℝ, u ∈ Φ.source)
    (hinv : ∀ u ∈ M, ∀ v, IsTranslate u v → v ∈ M)
    (hfree : ∀ u ∈ M, ∀ (c d : ℝ) (hc : |c| < 1) (hd : |d| < 1),
      u.comp (diskTranslation c hc) = u.comp (diskTranslation d hd) → c = d)
    (hseq : ∀ u : ℕ → C(closedBall (0 : ℂ) 1, X), (∀ n, u n ∈ M) →
      ∃ (φ : ℕ → ℕ) (w : ℕ → C(closedBall (0 : ℂ) 1, X)) (v : C(closedBall (0 : ℂ) 1, X)),
        StrictMono φ ∧ v ∈ M ∧ (∀ n, IsTranslate (u (φ n)) (w n)) ∧ Tendsto w atTop (𝓝 v)) :
    {O | ∃ u ∈ M, O = {v | IsTranslate u v}}.Finite := by
  by_contra hinfinite
  set e := Set.Infinite.natEmbedding _ hinfinite with hedef
  choose u hu hOu using fun n => (e n).2
  obtain ⟨φ, w, v, hφ, hv, hwu, hlim⟩ := hseq u hu
  have hwM : ∀ n, w n ∈ M := fun n => hinv _ (hu (φ n)) _ (hwu n)
  have hlim' : Tendsto (fun n => (⟨w n, hwM n⟩ : M)) atTop (𝓝 ⟨v, hv⟩) :=
    tendsto_subtype_rng.2 hlim
  have hev : ∀ᶠ n in atTop, IsTranslate v (w n) :=
    hlim'.eventually ((isOpen_setOf_isTranslate hline hinv hfree ⟨v, hv⟩).mem_nhds
      (IsTranslate.refl v))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hsame : ∀ n ≥ N, ((e (φ n)) : Set C(closedBall (0 : ℂ) 1, X)) = {z | IsTranslate v z} :=
    fun n hn => by rw [hOu, ← (hwu n).setOf_eq, (hN n hn).setOf_eq]
  have h : e (φ N) = e (φ (N + 1)) :=
    Subtype.ext ((hsame N le_rfl).trans (hsame (N + 1) N.le_succ).symm)
  exact (hφ N.lt_succ_self).ne (e.injective h)

end FloerAnalysis
