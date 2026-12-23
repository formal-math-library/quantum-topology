/-
Tests for the triples of two-handle cobordisms turned around.
-/
import Canon.FloerAnalysis.Naturality.DiagramImage.Sanity
import Canon.FloerAnalysis.Naturality.LevelMap.Sanity
import Canon.FloerAnalysis.Naturality.TriangleStep.LevelCount.Sanity
import Canon.FloerAnalysis.TurnedTwoHandle
import Canon.HeegaardFloer.TwoHandleTriple.Sanity
import Canon.Lemmas.FloerAnalysis.DualCore.SolidTorus
import Canon.Lemmas.FloerAnalysis.DualCore.Unknot
import Canon.Lemmas.FloerAnalysis.TRI.FamilyTaming
import Canon.Lemmas.FloerAnalysis.Triangle.ParallelTriple
import Canon.Lemmas.FloerAnalysis.Triangle.ScaledTriangle
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Lemmas.HeegaardFloer.Conjugation.Matching
import Canon.Lemmas.HeegaardFloer.Conjugation.Paths
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.HeegaardFloer.GenericPathIntersection
import Canon.Lemmas.Published5.ShearedStructure
import Canon.Lemmas.Surface.DiscType
import Canon.FloerAnalysis.TurnedUnknot.Bodies
import Canon.Models.FloerAnalysis.TurnedUnknot.Counts
import Mathlib.Tactic

/-!
# Tests for turned two-handle triples

* The core of a solid torus is dual to each meridian, and the great circle to the third circle of
  the unknot.  A dual core lies in the handlebody, meets one of the discs in one point and misses
  the others; in a solid torus it runs once along it.
* So a small circle that touches the disc in one point is no dual core, and neither is a knot that
  runs twice along the solid torus, nor the core with a loop attached.  Two meridians have no dual
  core, nor has a meridian run through twice, in a shell about the core or before a bulge.
* On the torus the triple of `-1` surgery on the unknot is subordinate to the core of a solid
  torus; with an annulus between parallel circles, a tube out of the body or up to the surface, no
  knot, a translate for the framing or degenerate circles it is not.
* A term `[p, k]` of the corner shifts the multiplicity that is counted by `k`.
* For the triple of `-1` surgery two `Spin^c` structures count one triangle, and the sum over all of
  them vanishes, as for the map of the projective plane without two balls.
* The zero-framed unknot: the cobordism from `S³` to `S² × S¹`, turned around, has a triple on the
  torus about the knot.  Its map `ĤF(S² × S¹) → ĤF(S³)` is surjective and not injective.
* The almost complex structures on its two diagrams are chosen independently of each other.
* The two diagrams of a triple have one genus, the structures on both are almost complex, the knot
  misses their surface, and a triple has at most one map for each `Spin^c` structure, zero when no
  triangles are counted in it.  The coefficients count the triangles that end at the point carried
  to the generator; those of the map without a structure are the sums of those for the single ones.
-/

noncomputable section

namespace FloerAnalysis

namespace TurnedTwoHandleSanity

/-- The two bodies on the sides of the torus and the closed tube about the core. -/
def bodies : Fin 3 → Set (ℂ × Circle) :=
  ![{x | 1 ≤ ‖x.1‖}, {x | ‖x.1‖ ≤ 1}, {x | ‖x.1‖ ≤ 1 / 2}]

/-- The core of the solid torus. -/
def core : Set (ℂ × Circle) := {x | x.1 = 0}

section DualCore

open Set Metric
open Topology (IsEmbedding)
open scoped Real

/-- A flat disc and the annulus to a parallel show that the core is dual to a meridian. -/
theorem isDualCore_meridian {β : Fin 1 → Circle → ℂ × Circle} (v : Circle)
    (h : ∀ u, β 0 u = ((u : ℂ), v)) : TurnedTwoHandleTriple.IsDualCore (bodies 1) β core :=
  DualCore.exists_core v h

/-- A dual core lies in the handlebody. -/
theorem isDualCore_subset {M : Type*} [TopologicalSpace M] {d : ℕ} {H : Set M}
    {β : Fin d → Circle → M} {K : Set M} (h : TurnedTwoHandleTriple.IsDualCore H β K) : K ⊆ H := by
  obtain ⟨F, A, -, -, hA, rfl, -⟩ := h
  rintro _ ⟨u, rfl⟩
  exact hA ⟨_, rfl⟩

/-- A dual core meets one of the discs in one point and misses the others. -/
theorem exists_discs {M : Type*} [TopologicalSpace M] {d : ℕ} {H : Set M}
    {β : Fin d → Circle → M} {K : Set M} (h : TurnedTwoHandleTriple.IsDualCore H β K) :
    ∃ F : Fin d → closedBall (0 : ℂ) 1 → M,
      (∀ i, IsEmbedding (F i) ∧ range (F i) ⊆ H ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F i z = β i u) ∧
      ∃ i₀, (∀ i, i ≠ i₀ → Disjoint (range (F i)) K) ∧ (range (F i₀) ∩ K).ncard = 1 := by
  obtain ⟨F, A, hF, hA, -, rfl, -, i₀, v, hd, hi, -⟩ := h
  have hK : (range fun u => A (0, u)) ⊆ range A := range_subset_iff.2 fun u => ⟨_, rfl⟩
  refine ⟨F, hF, i₀, fun i hi => (hd i hi).mono_right hK, ncard_eq_one.2 ⟨A (0, v), ?_⟩⟩
  ext x
  constructor
  · rintro ⟨hx, u, rfl⟩
    obtain ⟨r, hr⟩ := hi.subset ⟨hx, _, rfl⟩
    obtain rfl : v = u := (Prod.ext_iff.1 (hA.injective hr)).2
    rfl
  · rintro rfl
    exact ⟨(hi.superset ⟨0, rfl⟩).1, v, rfl⟩

/-- The meridians of the solid torus at the levels `c i`. -/
def meridians {d : ℕ} (c : Fin d → Circle) (i : Fin d) (u : Circle) : ℂ × Circle := ((u : ℂ), c i)

/-- **A dual core runs once along the solid torus.** -/
theorem exists_natAbs_degree_eq_one {d : ℕ} {c : Fin d → Circle} {H K : Set (ℂ × Circle)}
    (hH : ∀ x ∈ frontier H, ∀ i, x.2 = c i → ‖x.1‖ = 1)
    (hH' : ∀ x : ℂ × Circle, ‖x.1‖ = 1 → ∀ i, 0 < ((x.2 / c i : Circle) : ℂ).re → x ∈ frontier H)
    (h : TurnedTwoHandleTriple.IsDualCore H (meridians c) K) :
    ∃ f g : C(Circle, ℂ × Circle), range f = K ∧ range g ⊆ frontier H ∧
      (Circle.degree (ContinuousMap.snd.comp f)).natAbs = 1 ∧
      (Circle.degree (ContinuousMap.snd.comp g)).natAbs = 1 ∧
      ∃ i₀, ∀ i ≠ i₀, ∀ u, (g u).2 ≠ c i := by
  obtain ⟨F, A, hF, hA, -, hK, hfr, i₀, v, hd, hi, ch, hc⟩ := h
  have hm : ∀ i u, meridians c i u ∈ range (F i) := fun i u =>
    ⟨⟨(u : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩, (hF i).2.2 _ u rfl⟩
  have hB : ∀ i, ∀ x ∈ frontier H, x ∈ range (meridians c i) ↔ x.2 = c i := fun i x hx =>
    (DualCore.mem_range_meridian fun _ => rfl).trans ⟨fun h => h.2, fun h => ⟨hH x hx i h, h⟩⟩
  have key := DualCore.natAbs_degree_annulus hA hc (hB i₀) (fun x h hx => hH x hx _ h)
    (fun x h h' => hH' x h' _ h) (fun u => hfr ⟨u, rfl⟩) fun u hu => by
      obtain ⟨w, hw⟩ := hu
      obtain ⟨r, hr⟩ := hi.subset ⟨hw ▸ hm i₀ w, _, rfl⟩
      exact (Prod.ext_iff.1 (hA.injective hr)).2.symm
  refine ⟨⟨fun u => A (0, u), hA.continuous.comp (by fun_prop)⟩,
    ⟨fun u => A (1, u), hA.continuous.comp (by fun_prop)⟩, hK, hfr, key 0, key 1, i₀,
    fun i hi' u hu => ?_⟩
  obtain ⟨w, hw⟩ := (hB i _ (hfr ⟨u, rfl⟩)).2 hu
  exact disjoint_left.1 (hd i hi') (hw ▸ hm i w) ⟨_, rfl⟩

/-- A dual core of the solid torus runs once along it, and there is no second disc. -/
theorem exists_degree_bodies {d : ℕ} {c : Fin d → Circle} {K : Set (ℂ × Circle)}
    (h : TurnedTwoHandleTriple.IsDualCore (bodies 1) (meridians c) K) :
    (∃ f : C(Circle, ℂ × Circle), range f = K ∧
      (Circle.degree (ContinuousMap.snd.comp f)).natAbs = 1) ∧ d = 1 := by
  have hfr : frontier (bodies 1) = {x | ‖x.1‖ = 1} := DualCore.frontier_solidTorus
  obtain ⟨f, g, hf, -, hf1, hg1, i₀, hi⟩ := exists_natAbs_degree_eq_one
    (fun x hx _ _ => hfr.subset hx) (fun x hx _ _ => hfr.superset hx) h
  refine ⟨⟨f, hf, hf1⟩, ?_⟩
  by_contra hd
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 (by have := i₀.pos; omega)
  obtain ⟨i, hi'⟩ := exists_ne i₀
  obtain ⟨u, hu⟩ := DualCore.surjective_of_degree_ne_zero (f := ContinuousMap.snd.comp g)
    (by omega) (c i)
  exact hi i hi' u hu

/-- Non-example: a set that misses a level of the solid torus is no dual core. -/
theorem not_isDualCore_of_forall_ne {c e : Circle} {K : Set (ℂ × Circle)} (hK : ∀ x ∈ K, x.2 ≠ e) :
    ¬ TurnedTwoHandleTriple.IsDualCore (bodies 1) (meridians fun _ : Fin 1 => c) K := fun h => by
  obtain ⟨⟨f, rfl, hf⟩, -⟩ := exists_degree_bodies h
  obtain ⟨u, hu⟩ := DualCore.surjective_of_degree_ne_zero (f := ContinuousMap.snd.comp f)
    (by omega) e
  exact hK _ ⟨u, rfl⟩ hu

/-- Non-example: a small circle in the solid torus that touches the disc from one side is no dual
core, though it meets the disc in one point. -/
theorem not_isDualCore_touching :
    ¬ TurnedTwoHandleTriple.IsDualCore (bodies 1) (meridians fun _ : Fin 1 => 1)
      (range fun u : Circle => ((Circle.exp (u : ℂ).im : ℂ) / 2, Circle.exp (1 - (u : ℂ).re))) := by
  refine not_isDualCore_of_forall_ne (e := -1) ?_
  rintro _ ⟨u, rfl⟩ h
  have hu := abs_le.1 ((Complex.abs_re_le_norm (u : ℂ)).trans (Circle.norm_coe u).le)
  have h1 := congrArg (fun z : Circle => (z : ℂ).re) h
  have h2 := Real.strictAntiOn_cos (a := 1 - (u : ℂ).re) (b := π)
    ⟨by linarith, by linarith [Real.pi_gt_three]⟩ ⟨Real.pi_pos.le, le_rfl⟩
    (by linarith [Real.pi_gt_three])
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Circle.coe_neg, Circle.coe_one,
    Complex.neg_re, Complex.one_re] at h1
  rw [h1, Real.cos_pi] at h2
  exact lt_irrefl _ h2

/-- Non-example: a knot that runs twice along the solid torus is no dual core. -/
theorem not_isDualCore_twice (c : Circle) :
    ¬ TurnedTwoHandleTriple.IsDualCore (bodies 1) (meridians fun _ : Fin 1 => c)
      (range fun u : Circle => ((u : ℂ) / 2, u ^ 2)) := fun h => by
  obtain ⟨⟨f, hf, h1⟩, -⟩ := exists_degree_bodies h
  have hf' : ∀ u, ∃ w : Circle, (w : ℂ) = 2 * (f u).1 ∧ w ^ 2 = (f u).2 := fun u => by
    obtain ⟨w, hw⟩ := hf.subset ⟨u, rfl⟩
    exact ⟨w, by rw [← hw]; ring, congrArg Prod.snd hw⟩
  choose g hg hg' using hf'
  have hc : Continuous g := continuous_induced_rng.2
    ((continuous_const.mul f.continuous.fst).congr fun u => (hg u).symm)
  rw [show ContinuousMap.snd.comp f = (⟨fun z : Circle => z ^ (2 : ℤ), continuous_zpow 2⟩ :
    C(Circle, Circle)).comp ⟨g, hc⟩ from ContinuousMap.ext fun u => (hg' u).symm,
    Circle.degree_comp, Circle.degree_zpow] at h1
  omega

/-- Non-example: a meridian run through twice bounds no embedded disc, so it has no dual core. -/
theorem not_isDualCore_double (c : Circle) (K : Set (ℂ × Circle)) :
    ¬ TurnedTwoHandleTriple.IsDualCore (bodies 1)
      (fun (_ : Fin 1) (u : Circle) => ((u : ℂ) ^ 2, c)) K := by
  rintro ⟨F, A, hF, -⟩
  have h : F 0 ⟨((1 : Circle) : ℂ), by simp⟩ = F 0 ⟨((-1 : Circle) : ℂ), by simp⟩ := by
    rw [(hF 0).2.2 _ 1 rfl, (hF 0).2.2 _ (-1) rfl]
    simp
  have h1 := congrArg Subtype.val ((hF 0).1.injective h)
  norm_num at h1

/-- Non-example: in a shell about the core the meridian bounds no disc, so it has no dual core. -/
theorem not_isDualCore_shell (c : Circle) (K : Set (ℂ × Circle)) :
    ¬ TurnedTwoHandleTriple.IsDualCore {x | 1 / 2 ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 1}
      (meridians fun _ : Fin 1 => c) K := by
  rintro ⟨F, A, hF, -⟩
  have h0 : ∀ z, (F 0 z).1 ≠ 0 := fun z h => by
    have := ((hF 0).2.1 ⟨z, rfl⟩).1
    rw [h, norm_zero] at this
    norm_num at this
  let q : unitInterval × Circle → closedBall (0 : ℂ) 1 := fun p => ⟨(p.1 : ℝ) * (p.2 : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg p.1.2.1]
    exact p.1.2.2⟩
  have hq : Continuous q := by fun_prop
  let H : unitInterval × Circle → Circle := fun p =>
    ⟨(F 0 (q p)).1 / ‖(F 0 (q p)).1‖, mem_sphere_zero_iff_norm.2 (by simp [h0])⟩
  have hH : Continuous H := continuous_induced_rng.2 (by
    have h1 : Continuous fun p => (F 0 (q p)).1 := ((hF 0).1.continuous.comp hq).fst
    exact h1.div (Complex.continuous_ofReal.comp h1.norm) fun p => by simp [h0])
  have h1 : (ContinuousMap.const Circle (H (0, 1))).Homotopic (ContinuousMap.id Circle) :=
    ⟨{ toFun := H
       continuous_toFun := hH
       map_zero_left := fun u => by simp only [H, q]; simp; rfl
       map_one_left := fun u => Circle.ext (by
        simp only [H, (hF 0).2.2 (q (1, u)) u (by simp [q])]
        simp [meridians, Circle.norm_coe]) }⟩
  have := Circle.degree_eq_of_homotopic h1
  rw [Circle.degree_const, Circle.degree_id] at this
  exact zero_ne_one this

/-- Non-example: in a solid torus with a bulge around it no curve on the boundary runs along the
core, so the meridian before the bulge has no dual core. -/
theorem not_isDualCore_bulge (K : Set (ℂ × Circle)) :
    ¬ TurnedTwoHandleTriple.IsDualCore {x | ‖x.1‖ ≤ 1 ∨ (x.2 : ℂ).re ≤ 0}
      (meridians fun _ : Fin 1 => 1) K := fun h => by
  obtain ⟨f, g, -, hg, -, hg1, -⟩ := exists_natAbs_degree_eq_one
    (fun x hx _ h => (DualCore.mem_frontier_bulge (by simp [h])).1 hx)
    (fun x hx _ h => (DualCore.mem_frontier_bulge (by simpa using h)).2 hx) h
  obtain ⟨u, hu⟩ := DualCore.surjective_of_degree_ne_zero (f := ContinuousMap.snd.comp g)
    (by omega) (-1)
  refine (hg ⟨u, rfl⟩).2 (mem_interior.2 ⟨{x | (x.2 : ℂ).re < 0}, fun x hx => Or.inr (le_of_lt hx),
    isOpen_lt (by fun_prop) continuous_const, ?_⟩)
  have hu' : (g u).2 = -1 := hu
  simp [hu']

/-- Non-example: a dual core is a simple closed curve, so the core with a loop attached is none. -/
theorem not_isDualCore_loop (c : Circle) :
    ¬ TurnedTwoHandleTriple.IsDualCore (bodies 1) (meridians fun _ : Fin 1 => c)
      (core ∪ range fun w : Circle => ((1 - (w : ℂ)) / 4, 1)) := by
  rintro ⟨F, A, -, hA, -, hK, -⟩
  obtain ⟨u₀, hu₀⟩ : ((0 : ℂ), (1 : Circle)) ∈ range fun u => A (0, u) := hK ▸ Or.inl rfl
  obtain ⟨t₀, rfl⟩ := Circle.exp_surjective u₀
  have hK' : ∀ t, ∃ x : ℂ × Circle, A (0, Circle.exp t) = x ∧ (x.1 = 0 ∨ x.2 = 1) := fun t =>
    ⟨_, rfl, (hK.subset ⟨_, rfl⟩).imp id (by rintro ⟨w, hw⟩; exact (congrArg Prod.snd hw).symm)⟩
  -- the curve without the common point is connected
  have hf : Continuous fun t : ℝ => A (0, Circle.exp t) := hA.continuous.comp (by fun_prop)
  have hmem : ∀ x ∈ core ∪ range fun w : Circle => ((1 - (w : ℂ)) / 4, (1 : Circle)), x ≠ (0, 1) →
      x ∈ (fun t => A (0, Circle.exp t)) '' Ioo t₀ (t₀ + 2 * π) := by
    intro x hx hx0
    obtain ⟨u, rfl⟩ := hK.superset hx
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    obtain ⟨t, ht, hst⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos s t₀
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, ht.2⟩, by simp only [hst]⟩
    rintro rfl
    exact hx0 ((congrArg (fun u => A (0, u)) hst).trans hu₀)
  have h1 : (-1 : Circle) ≠ 1 := fun h => by
    have := congrArg (fun u : Circle => (u : ℂ)) h
    norm_num at this
  obtain ⟨-, ⟨t, ht, rfl⟩, h1, h2⟩ := (isPreconnected_Ioo.image _ hf.continuousOn)
    {x : ℂ × Circle | x.1 ≠ 0} {x | x.2 ≠ 1} (isOpen_ne_fun continuous_fst continuous_const)
    (isOpen_ne_fun continuous_snd continuous_const) (by
      rintro _ ⟨t, ht, rfl⟩
      by_contra h
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
      obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1
        (Prod.ext_iff.1 (hA.injective ((Prod.ext h.1 h.2).trans hu₀.symm))).2
      have h2 : (0 : ℝ) < m := by nlinarith [ht.1, Real.pi_pos]
      have h3 : (m : ℝ) < 1 := by nlinarith [ht.2, Real.pi_pos]
      have h2' : 0 < m := by exact_mod_cast h2
      have h3' : m < 1 := by exact_mod_cast h3
      omega) ⟨(1 / 2, 1), hmem _ (Or.inr ⟨-1, by norm_num⟩) (by simp), by simp⟩
    ⟨(0, -1), hmem _ (Or.inl rfl) fun h => h1 (congrArg Prod.snd h), h1⟩
  obtain ⟨x, rfl, hx⟩ := hK' t
  exact hx.elim h1 h2

end DualCore

/-- The unit circle of `ℂ` about `p`, as a family of one. -/
def flat (p : ℂ) (_ : Fin 1) (u : Circle) : ℂ := p + (u : ℂ)

open scoped Manifold in
/-- The identity identifies `ℂ` with itself as a common surface; it does so neither with another
basepoint, nor with another body, nor with inclusions that differ by a translation, nor with
circles of the first or of the second family moved away, and complex conjugation is no
identification although it fits the inclusions. -/
theorem isCommonSurface_values :
    TurnedTwoHandleTriple.IsCommonSurface (S₀ := ℂ) (S := ℂ) id id id id ({0} : Set ℂ) {0} 0 0
        (flat 0) (flat 0) (flat 0) (flat 0) (Homeomorph.refl ℂ) ∧
      ¬ TurnedTwoHandleTriple.IsCommonSurface (S₀ := ℂ) (S := ℂ) id id id id ({0} : Set ℂ) {0} 0 1
          (flat 0) (flat 0) (flat 0) (flat 0) (Homeomorph.refl ℂ) ∧
      ¬ TurnedTwoHandleTriple.IsCommonSurface (S₀ := ℂ) (S := ℂ) id id id id ({0} : Set ℂ) {1} 0 0
          (flat 0) (flat 0) (flat 0) (flat 0) (Homeomorph.refl ℂ) ∧
      ¬ TurnedTwoHandleTriple.IsCommonSurface (S₀ := ℂ) (S := ℂ) id id id (fun p : ℂ => p + 1)
        ({0} : Set ℂ) {0} 0 0 (flat 0) (flat 0) (flat 0) (flat 0) (Homeomorph.refl ℂ) ∧
      ¬ TurnedTwoHandleTriple.IsCommonSurface (S₀ := ℂ) (S := ℂ) id id id id ({0} : Set ℂ) {0} 0 0
        (flat 0) (flat 3) (flat 0) (flat 0) (Homeomorph.refl ℂ) ∧
      ¬ TurnedTwoHandleTriple.IsCommonSurface (S₀ := ℂ) (S := ℂ) id id id id ({0} : Set ℂ) {0} 0 0
        (flat 0) (flat 0) (flat 0) (flat 3) (Homeomorph.refl ℂ) ∧
      ¬ TurnedTwoHandleTriple.IsCommonSurface (S₀ := ℂ) (S := ℂ) id id id
        (fun p : ℂ => (starRingEnd ℂ) p) ({0} : Set ℂ) {0} 0 0 (flat 0) (flat 0) (flat 0) (flat 0)
        Complex.conjCLE.toHomeomorph := by
  have far : (Set.range fun i => Set.range ((Homeomorph.refl ℂ) ∘ flat 0 i)) ≠
      Set.range (Set.range ∘ flat 3) := fun h => by
    obtain ⟨j, hj⟩ := (Set.ext_iff.1 h _).1 ⟨0, rfl⟩
    obtain ⟨u, hu⟩ := (Set.ext_iff.1 hj.symm _).1 ⟨1, rfl⟩
    have h₁ : (3 : ℂ) + (u : ℂ) = 1 := by simpa [flat] using hu
    have hn := Circle.norm_coe u
    rw [show (u : ℂ) = -2 by linear_combination h₁, norm_neg] at hn
    simp at hn
  refine ⟨⟨rfl, rfl, fun _ => rfl, rfl, rfl, mdifferentiable_id, mdifferentiable_id⟩,
    ?_, ?_, ?_, fun h => far h.1, fun h => far h.2.1, ?_⟩
  · rintro ⟨-, -, -, h, -⟩; exact zero_ne_one h
  · rintro ⟨-, -, -, -, h, -⟩; simp at h
  · rintro ⟨-, -, h, -⟩; simpa using h 0
  · rintro ⟨-, -, -, -, -, h, -⟩
    have hd : DifferentiableAt ℂ (fun z : ℂ => Complex.conjCLE z) 0 :=
      mdifferentiableAt_iff_differentiableAt.1 (h 0)
    have hu := (hd.hasFDerivAt.restrictScalars ℝ).unique Complex.conjCLE.hasFDerivAt
    have h1 := DFunLike.congr_fun hu 1
    have hI := DFunLike.congr_fun hu Complex.I
    simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, map_one, Complex.conj_I] at h1 hI
    rw [← mul_one Complex.I, ← smul_eq_mul, map_smul, h1] at hI
    simp [Complex.ext_iff] at hI
    norm_num at hI

/-- The surfaces can be read from the other end: the inverse identifies them with the two ends
exchanged. -/
theorem isCommonSurface_symm {S₀ S M₀ M N : Type*} [TopologicalSpace S₀] [ChartedSpace ℂ S₀]
    [TopologicalSpace S] [ChartedSpace ℂ S] {out : M₀ → N} {top : M → N} {ι₀ : S₀ → M₀} {ι : S → M}
    {H₀ : Set M₀} {H : Set M} {z₀ : S₀} {z : S} {d₀ d : ℕ} {a₀ b₀ : Fin d₀ → Circle → S₀}
    {a b : Fin d → Circle → S} {e : S₀ ≃ₜ S}
    (h : TurnedTwoHandleTriple.IsCommonSurface out top ι₀ ι H₀ H z₀ z a₀ a b₀ b e) :
    TurnedTwoHandleTriple.IsCommonSurface top out ι ι₀ H H₀ z z₀ a a₀ b b₀ e.symm := by
  have key : ∀ {a₀ : Fin d₀ → Circle → S₀} {a : Fin d → Circle → S},
      (Set.range fun i => Set.range (e ∘ a₀ i)) = Set.range (Set.range ∘ a) →
        (Set.range fun i => Set.range (e.symm ∘ a i)) = Set.range (Set.range ∘ a₀) := by
    intro a₀ a h
    have h' := congrArg (Set.image (Set.image e.symm)) h
    simp only [← Set.range_comp] at h'
    simpa [Function.comp_def, ← Set.range_comp] using h'.symm
  obtain ⟨ha, hb, hi, hz, hH, he, he'⟩ := h
  exact ⟨key ha, key hb, fun p => by simp [hi], by simp [← hz], hH.symm, he', he⟩

section Model

open HeegaardFloer TorusTriple
open TriangleModel (torusPt)
open scoped Real

/-- The torus as the boundary of a solid torus in which the circle `c` is a meridian. -/
def solid (p : AngleTorus) : ℂ × Circle := ((p.1 : ℂ), p.1 * p.2)

/-- The torus as the boundary of the solid torus in which the meridian is `y = 0`. -/
def plain (p : AngleTorus) : ℂ × Circle := ((p.1 : ℂ), p.2)

/-- The tube lies in the inner body off the outer one. -/
theorem tube_mem_bodies : bodies 2 ⊆ bodies 1 \ bodies 0 := fun x hx => by
  simp [bodies] at hx ⊢
  constructor <;> linarith

/-- The identity is a common surface for one torus with two families. -/
theorem isCommonSurface_refl (ι : AngleTorus → ℂ × Circle) (z : AngleTorus)
    (a b : Fin 1 → Circle → AngleTorus) : TurnedTwoHandleTriple.IsCommonSurface id id ι ι
      (bodies 0) (bodies 0) z z a a b b (Homeomorph.refl AngleTorus) :=
  ⟨rfl, rfl, fun _ => rfl, rfl, rfl, mdifferentiable_id, mdifferentiable_id⟩

/-- On the torus the triple of `-1` surgery is one of surgery also with the second and third
families exchanged, which reads it from the surgered end. -/
theorem isTwoHandleTriple_surgery_swap :
    IsTwoHandleTriple ScaledTriangle.curveA ScaledTriangle.curveC ScaledTriangle.curveB basepoint
      1 := by
  obtain ⟨⟨hS, ha, hb, hc, hab, hac, hbc, habc⟩, σ, L, hL, -, hin, -⟩ :=
    (TwoHandleTripleSanity.isTwoHandleTriple_iff 1).2 rfl
  refine ⟨⟨hS, ha, hc, hb, hac, hab, fun i j s t h h0 => ?_, by rwa [Set.inter_right_comm]⟩,
    σ, L, hL, fun i j hj => (hj (Subsingleton.elim _ _)).elim, fun i hi => ?_, fun i hi => ?_⟩
  · refine hbc j i t s h.symm ?_
    unfold crossingSign at h0 ⊢
    rw [show ∀ v w : ℂ, ((starRingEnd ℂ) v * w).im = -((starRingEnd ℂ) w * v).im from
      fun v w => by simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring,
      Left.sign_neg, SignType.coe_neg, h0, neg_zero]
  · rw [Set.inter_comm]
    simpa only [Subsingleton.elim (σ i) i] using hin i hi
  · refine (hi ?_).elim
    obtain ⟨k, hk⟩ := Finset.card_pos.1 (hL.trans_gt Nat.one_pos)
    rwa [Subsingleton.elim i k]

/-- Example: the triple of `-1` surgery on the unknot, with the third circle the meridian of a
solid torus and its core the knot, is subordinate. -/
theorem isSubordinate_surgery :
    TurnedTwoHandleTriple.IsSubordinate id id solid solid (bodies 0) (bodies 0) (bodies 1)
      (bodies 2) core basepoint basepoint ScaledTriangle.curveA ScaledTriangle.curveA
      ScaledTriangle.curveB ScaledTriangle.curveC ScaledTriangle.curveC
      (Homeomorph.refl AngleTorus) := by
  refine ⟨isCommonSurface_refl _ _ _ _, tube_mem_bodies, isDualCore_meridian (Circle.exp π)
    fun u => ?_, isTwoHandleTriple_surgery_swap, fun P hP hpos p hp => ?_⟩
  · exact Prod.ext rfl (show u * (Circle.exp π * u⁻¹) = Circle.exp π by
      rw [mul_comm, inv_mul_cancel_right])
  · obtain ⟨j, hj⟩ := (TwoHandleTripleSanity.isTriplyPeriodicDomain_iff P).1 hP
    have key : ∀ r, 0 ≤ j * ![(1 : ℤ), 0, -1] r := fun r => by
      have hr : regionPoint r ∈ offTriple ScaledTriangle.curveA ScaledTriangle.curveB
          ScaledTriangle.curveC :=
        TwoHandleTripleSanity.offTriple_eq ▸ regionSet_subset r (regionPoint_mem r)
      rw [← domain_of_mem_regionSet (regionPoint_mem r), ← hj _ hr]
      exact hpos _ hr
    have h0 := key 0
    have h2 := key 2
    simp at h0 h2
    obtain rfl : j = 0 := by omega
    rw [hj p hp, zero_mul]

/-- The circle is infinite. -/
theorem infinite_circle : Infinite Circle :=
  Infinite.of_injective (fun n : ℕ => Circle.exp (1 / (n + 1)))
    fun m n h => by
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
      have hm : (0 : ℝ) < 1 / (m + 1) ∧ (1 : ℝ) / (m + 1) ≤ 1 := ⟨by positivity, by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]⟩
      have hn : (0 : ℝ) < 1 / (n + 1) ∧ (1 : ℝ) / (n + 1) ≤ 1 := ⟨by positivity, by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
      have h1 : ((k : ℤ) : ℝ) < 1 := by nlinarith [Real.pi_gt_three]
      have h2 : ((-1 : ℤ) : ℝ) < k := by push_cast; nlinarith [Real.pi_gt_three]
      have : k = 0 := le_antisymm (Int.lt_add_one_iff.1 (by exact_mod_cast h1))
        (by exact_mod_cast (Int.add_one_le_iff.2 (Int.cast_lt.1 h2)))
      subst this
      simpa using hk

/-- A circle that runs over the whole torus. -/
theorem exists_filling : ∃ c : Circle → AngleTorus, Function.Surjective c := by
  have := infinite_circle
  have h : Nonempty (Circle ≃ Circle × Circle) :=
    Cardinal.eq.1 (by rw [Cardinal.mk_prod, Cardinal.lift_id,
      Cardinal.mul_eq_self (Cardinal.aleph0_le_mk Circle)])
  obtain ⟨e⟩ := h
  exact ⟨e, e.surjective⟩

/-- Non-examples: the whole space as tube, no knot, a triple with an annulus between parallel
circles, and a family of upper circles that crosses none once are not subordinate. -/
theorem not_isSubordinate :
    ¬ TurnedTwoHandleTriple.IsSubordinate id id solid solid (bodies 0) (bodies 0) (bodies 1)
        Set.univ core basepoint basepoint ScaledTriangle.curveA ScaledTriangle.curveA
        ScaledTriangle.curveB ScaledTriangle.curveC ScaledTriangle.curveC
        (Homeomorph.refl AngleTorus) ∧
      ¬ TurnedTwoHandleTriple.IsSubordinate id id solid solid (bodies 0) (bodies 0) (bodies 1)
        (bodies 2) ∅ basepoint basepoint ScaledTriangle.curveA ScaledTriangle.curveA
        ScaledTriangle.curveB ScaledTriangle.curveC ScaledTriangle.curveC
        (Homeomorph.refl AngleTorus) ∧
      ¬ TurnedTwoHandleTriple.IsSubordinate id id plain plain (bodies 0) (bodies 0) (bodies 1)
        (bodies 2) core ParallelTriple.point ParallelTriple.point ParallelTriple.curveA
        ParallelTriple.curveA ParallelTriple.curveB ParallelTriple.curveC ParallelTriple.curveC
        (Homeomorph.refl AngleTorus) ∧
      ∀ c : Circle → AngleTorus, Function.Surjective c →
        ¬ TurnedTwoHandleTriple.IsSubordinate id id solid solid (bodies 0) (bodies 0) (bodies 1)
          (bodies 2) core basepoint basepoint (fun _ : Fin 1 => c) (fun _ => c)
          ScaledTriangle.curveC ScaledTriangle.curveC ScaledTriangle.curveC
          (Homeomorph.refl AngleTorus) := by
  refine ⟨?_, ?_, ?_, fun c hc => ?_⟩
  · rintro ⟨-, h, -⟩
    have := (h (Set.mem_univ ((0 : ℂ), (1 : Circle)))).1
    have h2 := (h (Set.mem_univ ((2 : ℂ), (1 : Circle)))).1
    simp [bodies] at h2
  · rintro ⟨-, -, ⟨F, A, -, -, -, hK, -⟩, -⟩
    exact (Set.range_nonempty _).ne_empty hK
  · rintro ⟨-, -, -, -, h⟩
    have hb : HasPeriodicBoundary ParallelTriple.curveA ParallelTriple.curveB
        ParallelTriple.curveC ParallelTriple.point ParallelTriple.annulus (fun _ => 1)
        (fun _ => -1) (fun _ => 0) := by
      refine ⟨fun x _ y hy => ParallelTriple.annulus_eq_of_mem_region hy,
        ParallelTriple.annulus_point, fun i s _ => ?_, fun i s _ => ?_, fun i s _ => ?_⟩ <;>
        rw [Subsingleton.elim i 0]
      · exact (ParallelTriple.eventually_jump s).1
      · exact (ParallelTriple.eventually_jump s).2.1
      · exact Filter.Eventually.of_forall (ParallelTriple.eventually_jump s).2.2
    let q : AngleTorus := AngleTorus.mk (Circle.exp (-(π / 2))) (Circle.exp π)
    have hq : q ∈ (Manifold3.circleSet ParallelTriple.curveA ∪
        Manifold3.circleSet ParallelTriple.curveB ∪
          Manifold3.circleSet ParallelTriple.curveC)ᶜ := by
      have h1 : Circle.exp (-(π / 2)) ≠ 1 := fun h => by
        have := congrArg (fun z : Circle => (z : ℂ).im) h
        norm_num [Circle.coe_exp, Complex.exp_im] at this
      have h2 : Circle.exp (-(π / 2)) ≠ Circle.exp π := fun h => by
        have := congrArg (fun z : Circle => (z : ℂ).im) h
        norm_num [Circle.coe_exp, Complex.exp_im] at this
      rintro ((hm | hm) | hm)
      · obtain ⟨i, u, hu⟩ := Set.mem_iUnion.1 hm
        exact h1 (congrArg Prod.fst hu).symm
      · obtain ⟨i, u, hu⟩ := Set.mem_iUnion.1 hm
        exact h2 (congrArg Prod.fst hu).symm
      · exact ParallelTriple.longitude_notMem _ hm
    have := h ParallelTriple.annulus ⟨_, _, _, hb⟩
      (fun p _ => by simp only [ParallelTriple.annulus]; split_ifs <;> norm_num) q hq
    norm_num [ParallelTriple.annulus, q, AngleTorus.mk, Circle.coe_exp, Complex.exp_im] at this
  · rintro ⟨-, -, -, ⟨-, σ, L, hL, -, hin, -⟩, -⟩
    have h0 : (0 : Fin 1) ∈ L := by
      by_contra h0
      have hempty : L = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
        h0 (by rwa [Subsingleton.elim i (0 : Fin 1)] at hi)
      rw [hempty] at hL
      simp at hL
    have h1 := hin 0 h0
    rw [Subsingleton.elim (σ 0) 0, Set.inter_self, Set.Infinite.ncard] at h1
    · omega
    · have := infinite_circle
      exact Set.infinite_range_of_injective (isSmoothEmbedding_curve 2).isEmbedding.injective

/-- Values for the triple of `-1` surgery on the unknot of `isSubordinate_surgery`, with the complex
structure: off the basepoint the `m`-th `Spin^c` structure counts one triangle for `m = 0` and
`m = -1` and none otherwise, so that the maps of these two structures are isomorphisms, and all
structures together count none. -/
theorem cornerSum_surgery (m : ℤ) :
    TurnedTwoHandleTriple.cornerSum (fun (_ : Unit) k => triangleLevelCount
        (Set.range ∘ ScaledTriangle.curveA) (Set.range ∘ ScaledTriangle.curveB)
        (Set.range ∘ ScaledTriangle.curveC) basepoint
        (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) (torusPt 0)
        (torusPt (π * Complex.I)) (torusPt π) k
        (some (TriangleSpinClass.mk (ScaledTriangle.scaledClass m))))
        (Finsupp.single ((), ⟨0, Set.self_mem_Iic⟩) 1) 0 = (if m = 0 ∨ m = -1 then 1 else 0) ∧
      TurnedTwoHandleTriple.cornerSum (fun (_ : Unit) k => triangleLevelCount
        (Set.range ∘ ScaledTriangle.curveA) (Set.range ∘ ScaledTriangle.curveB)
        (Set.range ∘ ScaledTriangle.curveC) basepoint
        (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) (torusPt 0)
        (torusPt (π * Complex.I)) (torusPt π) k)
        (Finsupp.single ((), ⟨0, Set.self_mem_Iic⟩) 1) 0 = 0 := by
  simp only [TurnedTwoHandleTriple.cornerSum, Finsupp.sum_single_index, zero_mul, one_mul, add_zero]
  refine ⟨(LevelCountSanity.triangleLevelCount_scaledClass m 0).trans (if_congr ?_ rfl rfl),
    LevelCountSanity.triangleLevelCount_straight 0⟩
  rw [mul_zero, eq_comm, mul_eq_zero, add_eq_zero_iff_eq_neg]

end Model

/-- The term `[p, -1]` makes the count at `p` in multiplicity `n - 1`; a sum of terms adds the
counts. -/
theorem cornerSum_values :
    TurnedTwoHandleTriple.cornerSum (fun (_ : Unit) m => if m = 0 then 1 else 0)
        (Finsupp.single ((), ⟨-1, by simp⟩) 1) 1 = 1 ∧
      TurnedTwoHandleTriple.cornerSum (fun (_ : Unit) m => if m = 0 then 1 else 0)
        (Finsupp.single ((), ⟨-1, by simp⟩) 1) (-1) = 0 ∧
      TurnedTwoHandleTriple.cornerSum (fun (p : Bool) m => if p = true ∧ m = 0 then 1 else 0)
        (Finsupp.single (false, ⟨0, by simp⟩) 1 + Finsupp.single (true, ⟨0, by simp⟩) 1) 0 = 1 := by
  refine ⟨by simp [TurnedTwoHandleTriple.cornerSum], by simp [TurnedTwoHandleTriple.cornerSum],
    ?_⟩
  rw [TurnedTwoHandleTriple.cornerSum, Finsupp.sum_add_index' (by simp) (fun a b₁ b₂ => by
    split_ifs <;> simp)]
  simp

section Triples

open scoped Manifold ContDiff Polynomial
open HeegaardFloer

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier}
  {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (-X₀.orientation)}
  {J₀ : ℝ → ∀ x : SymmetricProductSpace D₀.Surface (D₀.genus + 1 - 1),
    TangentSpace 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) x}
  {D : AnalyticDiagram (-X.orientation)}
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
    TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x}

/-- A disjoint family of circles has as many images as members. -/
theorem ncard_range_range {Z : Type*} {p : ℕ} {γ : Fin p → Circle → Z}
    (hγ : Pairwise fun i j => Disjoint (Set.range (γ i)) (Set.range (γ j))) :
    (Set.range (Set.range ∘ γ)).ncard = p := by
  rw [Set.ncard_range_of_injective fun i j hij => ?_, Nat.card_fin]
  by_contra hne
  have : Disjoint (Set.range (γ i)) (Set.range (γ j)) := hγ hne
  rw [show Set.range (γ i) = Set.range (γ j) from hij, disjoint_self] at this
  exact (Set.range_nonempty (γ j)).ne_empty this

/-- The two diagrams have one genus. -/
theorem genus_eq (σ : TurnedTwoHandleTriple h D₀ J₀ D J) : D.genus = D₀.genus := by
  have h₀ := (DiagramClasses.isCurveFamily_and_crosses D₀.isDiagram (a := D₀.lower)
    (b := D₀.upper) fun _ _ => ⟨rfl, rfl⟩).1.disjoint
  have h₁ := (DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower)
    (b := D.upper) fun _ _ => ⟨rfl, rfl⟩).1.disjoint
  have he : Pairwise fun i j => Disjoint (Set.range (σ.surfaceEquiv.1 ∘ D₀.lower i))
      (Set.range (σ.surfaceEquiv.1 ∘ D₀.lower j)) := fun i j hij => by
    dsimp only
    rw [Set.range_comp, Set.range_comp]
    exact (Set.disjoint_image_iff σ.surfaceEquiv.1.injective).2 (h₀ hij)
  have hp := ncard_range_range he
  rw [show Set.range (Set.range ∘ fun i => σ.surfaceEquiv.1 ∘ D₀.lower i) =
    Set.range (Set.range ∘ D.lower) from σ.surfaceEquiv.2.1.1, ncard_range_range h₁] at hp
  omega

/-- The tube of the knot misses the Heegaard surface. -/
theorem tube_disjoint_surface (σ : TurnedTwoHandleTriple h D₀ J₀ D J) :
    Disjoint T.closedTube (D.lowerBody ∩ D.upperBody) :=
  Set.disjoint_left.2 fun _ hx hx' => (σ.surfaceEquiv.2.2.1 hx).2 hx'.1

/-- Some circle of the third family bounds a disc of the upper body that meets the knot once. -/
theorem exists_meridian (σ : TurnedTwoHandleTriple h D₀ J₀ D J) :
    ∃ (i : Fin (D₀.genus + 1 - 1)) (F : Metric.closedBall (0 : ℂ) 1 → X.carrier),
      (∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
        F z = D.inclusion (σ.surfaceEquiv.1 (σ.third i u))) ∧
        Set.range F ⊆ D.upperBody ∧ (Set.range F ∩ Set.range (K 0)).ncard = 1 := by
  obtain ⟨F, hF, i, -, hi⟩ := exists_discs σ.surfaceEquiv.2.2.2.1
  exact ⟨i, F i, (hF i).2.2, (hF i).2.1, hi⟩

/-- A path to which an almost complex one is carried squares to `-1`. -/
theorem sq_eq_neg_of_intertwinesPaths {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    [Nonempty S'] {n n' : ℕ} {e : S ≃ₜ S'}
    {A : ℝ → ∀ x : SymmetricProductSpace S n,
      TangentSpace 𝓘(ℝ, Fin n → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) x}
    {B : ℝ → ∀ x : SymmetricProductSpace S' n',
      TangentSpace 𝓘(ℝ, Fin n' → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n' → ℂ) x}
    (hAB : IntertwinesPaths e A B) (he : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e)
    (he' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm) (hn : n' = n) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hA : ∀ x v, A r x (A r x v) = -v) (y : SymmetricProductSpace S' n')
    (w : TangentSpace 𝓘(ℝ, Fin n' → ℂ) y) : B r y (B r y w) = -w := by
  obtain ⟨F, hF⟩ := exists_diffeomorph_carries_of_mdifferentiable he he' hn
  obtain ⟨G, hG, hGJ⟩ := hAB
  obtain rfl : G = F := eq_of_forall_carries hG hF
  obtain ⟨x, rfl⟩ := F.surjective y
  let L := F.mfderivToContinuousLinearEquiv (by simp) x
  obtain ⟨v, rfl⟩ := L.surjective w
  have key : ∀ v, B r (F x) (L v) = L (A r x v) := fun v => (hGJ r hr x v).symm
  change B r (F x) (B r (F x) (L v)) = -L v
  rw [key, key, hA, map_neg]

/-- The structures on both diagrams are almost complex at the times of the unit interval: for the
second diagram because its path is carried to the surface of the first. -/
theorem sq_eq_neg (σ : TurnedTwoHandleTriple h D₀ J₀ D J) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (∀ x v, J₀ r x (J₀ r x v) = -v) ∧ ∀ x v, J r x (J r x v) = -v :=
  ⟨σ.isNearlySymmetric.1.1.1 r hr, sq_eq_neg_of_intertwinesPaths σ.intertwines
    σ.surfaceEquiv.2.1.2.2.2.2.2.1 σ.surfaceEquiv.2.1.2.2.2.2.2.2
    (congrArg (· + 1 - 1) (genus_eq σ)) hr (σ.isNearlySymmetric.2.1.1 r hr)⟩

/-- Two properties of a generic family over a triangle hold for one family. -/
theorem exists_family_and {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] [CompactSpace S] {d : ℕ} {a b c : Fin d → Set S} {B : Set S}
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {P Q : (ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop}
    (hab : IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g)
    (hbc : IsNearlySymmetric.Data SymmetricProductSpace.mk b c B V g)
    (hP : HoldsForGenericTriangleFamily a b c B V g Jab Jbc Jac P)
    (hQ : HoldsForGenericTriangleFamily a b c B V g Jab Jbc Jac Q) : ∃ L, P L ∧ Q L := by
  obtain ⟨⟨L, hL⟩, G, hG, hGd, hP⟩ := hP 1 le_rfl
  obtain ⟨-, H, hH, hHd, hQ⟩ := hQ 1 le_rfl
  have : BaireSpace {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) //
      IsTriangleFamily a b c B V g Jab Jbc Jac 1 J} := baireSpace_isTriangleFamily hab hbc
  have : Nonempty {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) //
      IsTriangleFamily a b c B V g Jab Jbc Jac 1 J} := ⟨⟨L, hL⟩⟩
  obtain ⟨F, hF⟩ := (hGd.inter_of_Gδ hG hH hHd).nonempty
  exact ⟨F.1, hP F hF.1, hQ F hF.2⟩

/-- A triple has at most one map for each `Spin^c` structure, and one for all of them: the generic
choices of two of them meet. -/
theorem isMap_unique (σ : TurnedTwoHandleTriple h D₀ J₀ D J) {G₀ : Set D₀.Generator}
    {G : Set D.Generator}
    {m m' : D₀.homology J₀ Flavour.hat G₀ →ₗ[(ZMod 2)[X]] D.homology J Flavour.hat G}
    {s : Option (TriangleSpinClass (Set.range ∘ D₀.lower) (Set.range ∘ D₀.upper)
      (Set.range ∘ σ.third))}
    (hm : σ.IsMap G₀ G m s) (hm' : σ.IsMap G₀ G m' s) : m = m' := by
  have hd := D₀.isDiagram.complexStructure
  have : CompactSpace D₀.Surface := ((hd.isHeegaardSplitting.isOfType_inter.of_homeomorph
    ((hd.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hd.range_eq)).symm))).compactSpace
  obtain ⟨J₂, ⟨⟨θ, hθ⟩, h₁⟩, -, h₂⟩ :=
    (HoldsForGenericPath.and_of_compactSpace hm hm').exists_path
  obtain ⟨L, hL₁, hL₂, -⟩ := σ.exists_isNearlySymmetric
  obtain ⟨F, hF, hF'⟩ := exists_family_and hL₁.1 hL₂.1 (h₁ θ hθ) (h₂ θ hθ)
  exact LevelMapSanity.inducesOnHomology_unique hF hF'

/-- Coefficients that vanish induce no other map than zero. -/
theorem eq_zero_of_inducesOnHomology {R G G' : Type*} [CommRing R] {L : Set ℤ}
    {cG : G → G → ℤ → R} {cG' : G' → G' → ℤ → R} {f : G × L → G' × L → R} (hf : ∀ p q, f p q = 0)
    {m : levelHomology cG L →ₗ[R[X]] levelHomology cG' L}
    (h : InducesOnHomology (Finsupp.linearCombination R fun p => ∑ᶠ q, Finsupp.single q (f p q))
      m) : m = 0 := by
  refine LevelMapSanity.inducesOnHomology_unique h ?_
  rw [show (Finsupp.linearCombination R fun p => ∑ᶠ q, Finsupp.single q (f p q)) = 0 from
    Finsupp.lhom_ext fun p a => by simp [hf]]
  exact LevelMapSanity.inducesOnHomology_zero

/-- In a `Spin^c` structure in which no triangles are counted the map is zero. -/
theorem eq_zero_of_coefficient (σ : TurnedTwoHandleTriple h D₀ J₀ D J) {G₀ : Set D₀.Generator}
    {G : Set D.Generator}
    {m : D₀.homology J₀ Flavour.hat G₀ →ₗ[(ZMod 2)[X]] D.homology J Flavour.hat G}
    {s : Option (TriangleSpinClass (Set.range ∘ D₀.lower) (Set.range ∘ D₀.upper)
      (Set.range ∘ σ.third))}
    (h0 : ∀ L θ x y n, σ.coefficient L θ G₀ G x y n s = 0) (hm : σ.IsMap G₀ G m s) : m = 0 := by
  have hd := D₀.isDiagram.complexStructure
  have : CompactSpace D₀.Surface := ((hd.isHeegaardSplitting.isOfType_inter.of_homeomorph
    ((hd.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hd.range_eq)).symm))).compactSpace
  obtain ⟨J₂, ⟨⟨θ, hθ⟩, h₁⟩, -⟩ :=
    (HoldsForGenericPath.and_of_compactSpace hm hm).exists_path
  obtain ⟨L, hL₁, hL₂, -⟩ := σ.exists_isNearlySymmetric
  obtain ⟨F, hF, -⟩ := exists_family_and hL₁.1 hL₂.1 (h₁ θ hθ) (h₁ θ hθ)
  exact eq_zero_of_inducesOnHomology (fun p q => h0 F θ p.1 q.1 _) hF

/-- With one generator in the corner, the coefficient at a point `y` to which `v` is carried is the
number of triangles that end at `v`. -/
theorem coefficient_single (σ : TurnedTwoHandleTriple h D₀ J₀ D J)
    (L : ℂ → ∀ x : SymmetricProductSpace D₀.Surface (D₀.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) x)
    (p : ↥(torus (Set.range ∘ D₀.upper) ∩ torus (Set.range ∘ σ.third))) {G₀ : Set D₀.Generator}
    {G : Set D.Generator} (x : G₀) (y : G) (n : ℤ)
    {v : ↥(torus (Set.range ∘ D₀.lower) ∩ torus (Set.range ∘ σ.third))}
    (hv : Carries σ.surfaceEquiv.1 v.1 y.1.1)
    (s : Option (TriangleSpinClass (Set.range ∘ D₀.lower) (Set.range ∘ D₀.upper)
      (Set.range ∘ σ.third))) :
    σ.coefficient L (Finsupp.single (p, ⟨0, Set.self_mem_Iic⟩) 1) G₀ G x y n s =
      triangleLevelCount (Set.range ∘ D₀.lower) (Set.range ∘ D₀.upper) (Set.range ∘ σ.third)
        D₀.basepoint L x.1.1 p.1 v.1 n s := by
  refine (finsum_eq_single _ v fun w hw => if_neg fun hw' =>
    hw (Subtype.ext (Carries.unique hw'.symm hv.symm))).trans ((if_pos hv).trans ?_)
  rw [TurnedTwoHandleTriple.cornerSum, Finsupp.sum_single_index (zero_mul _), one_mul, add_zero]

/-- The map without a `Spin^c` structure is the sum over them: with one generator in the corner and
finitely many triangles, each of its coefficients is the sum of those for the single structures. -/
theorem coefficient_eq_finsum (σ : TurnedTwoHandleTriple h D₀ J₀ D J)
    (L : ℂ → ∀ x : SymmetricProductSpace D₀.Surface (D₀.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) x)
    (p : ↥(torus (Set.range ∘ D₀.upper) ∩ torus (Set.range ∘ σ.third))) {G₀ : Set D₀.Generator}
    {G : Set D.Generator} (x : G₀) (y : G) (n : ℤ)
    (hfin : ∀ v, {u | ∃ ψ : TriangleClass (torus (Set.range ∘ D₀.lower))
        (torus (Set.range ∘ D₀.upper)) (torus (Set.range ∘ σ.third)) x.1.1 p.1 v,
      (∀ μ, IsTriangleIndex (Set.range ∘ D₀.lower) (Set.range ∘ D₀.upper) (Set.range ∘ σ.third) ψ
        μ ↔ μ = 0) ∧ (∀ k, IsTriangleMultiplicity D₀.basepoint ψ k ↔ k = n) ∧
      u ∈ triangleModuli 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) L ψ}.Finite) :
    σ.coefficient L (Finsupp.single (p, ⟨0, Set.self_mem_Iic⟩) 1) G₀ G x y n =
      ∑ᶠ s, σ.coefficient L (Finsupp.single (p, ⟨0, Set.self_mem_Iic⟩) 1) G₀ G x y n (some s) := by
  by_cases hv : ∃ v : ↥(torus (Set.range ∘ D₀.lower) ∩ torus (Set.range ∘ σ.third)),
      Carries σ.surfaceEquiv.1 v.1 y.1.1
  · obtain ⟨v, hv⟩ := hv
    simp only [coefficient_single σ L p x y n hv]
    exact LevelCountSanity.triangleLevelCount_eq_finsum (hfin v.1)
  · have key : ∀ s,
        σ.coefficient L (Finsupp.single (p, ⟨0, Set.self_mem_Iic⟩) 1) G₀ G x y n s = 0 :=
      fun s => finsum_eq_zero_of_forall_eq_zero fun v => if_neg fun h => hv ⟨v, h⟩
    simp only [key, finsum_zero]

end Triples

section Unknot

open HeegaardFloer TurnedUnknot FloerTheory.FingerTriangle
open scoped Manifold ContDiff Polynomial

/-- Example: the great circle is the core dual to the third circle. -/
theorem isDualCore_unknot : TurnedTwoHandleTriple.IsDualCore sphereDiagram.upperBody
    (fun i => sphereInclusion ∘ TorusSphereMaps.upperCircle i)
    (Set.range (Knot.SphereTube.greatCircle 0)) :=
  DualCore.exists_unknot

/-- The complex structure is nearly symmetric for the triangle data. -/
theorem isNearlySymmetricPathFor_unknot : IsNearlySymmetricPathFor SymmetricProductSpace.mk
    triangleData.nearDiagonal triangleData.metric (complexStructurePath sideDiagram.SymProduct) :=
  triangleData.exists_isNearlySymmetric.elim fun _ h =>
    ComplexStructurePath.isNearlySymmetricPathFor_smul_I h.1.1.2.2.2.1 _

/-- Example: the two-handle cobordism of the zero-framed unknot, turned around, from `S² × S¹` to
`S³`, with the torus about the knot, the circles `y = π + cos x`, `y = π` and `x = π`, and the
complex structure. -/
def unknotTriple : TurnedTwoHandleTriple UnknotTrace.isTwoHandle_cobordism sideDiagram
    (complexStructurePath _) sphereDiagram (complexStructurePath _) where
  toTripleData := triangleData
  surfaceEquiv := ⟨Homeomorph.refl AngleTorus, ⟨rfl, rfl, outEnd_sideInclusion, rfl,
    image_outEnd_upper, mdifferentiable_id, mdifferentiable_id⟩, closedTube_subset,
    isDualCore_unknot, isTwoHandleTriple, fun _ => eq_zero_of_isTriplyPeriodicDomain⟩
  output := complexStructurePath _
  intertwines := FloerTheory.CliffordMoves.intertwines_id _
  isNearlySymmetric := ⟨isNearlySymmetricPathFor_unknot, isNearlySymmetricPathFor_unknot⟩

/-- Non-example: the triple of the zero-framed unknot is not subordinate when the second diagram has
another basepoint on the common surface. -/
theorem not_isSubordinate_unknot {z : AngleTorus} (hz : z ≠ sideDiagram.basepoint) :
    ¬ TurnedTwoHandleTriple.IsSubordinate (S₀ := AngleTorus) (S := AngleTorus) outEnd
      (fun x => UnknotTrace.cyl (x, 1)) sideDiagram.inclusion sphereDiagram.inclusion
      sideDiagram.lowerBody sphereDiagram.lowerBody sphereDiagram.upperBody
      (Knot.SphereTube.tube 0).closedTube (Set.range (Knot.SphereTube.greatCircle 0))
      sideDiagram.basepoint z sideDiagram.lower sphereDiagram.lower sideDiagram.upper
      triangleData.third sphereDiagram.upper (Homeomorph.refl AngleTorus) :=
  fun h => hz h.1.2.2.2.1.symm

/-- Non-example: the whole second solid torus, which touches the surface, is no tube of the knot. -/
theorem not_isSubordinate_body :
    ¬ TurnedTwoHandleTriple.IsSubordinate (S₀ := AngleTorus) (S := AngleTorus) outEnd
      (fun x => UnknotTrace.cyl (x, 1)) sideDiagram.inclusion sphereDiagram.inclusion
      sideDiagram.lowerBody sphereDiagram.lowerBody sphereDiagram.upperBody sphereDiagram.upperBody
      (Set.range (Knot.SphereTube.greatCircle 0)) sideDiagram.basepoint sphereDiagram.basepoint
      sideDiagram.lower sphereDiagram.lower sideDiagram.upper triangleData.third
      sphereDiagram.upper (Homeomorph.refl AngleTorus) := fun h => by
  have hs := sphereDiagram.isDiagram.complexStructure.range_eq
  have hp := hs.subset ⟨sphereDiagram.basepoint, rfl⟩
  exact (h.2.1 hp.2).2 hp.1

open CliffordFinger TorusSphereMaps in
/-- Non-example: in place of a framing the meridian `y = π` and its small translate
`y = π + cos x`, which it meets in two points, are a triple without components. -/
theorem not_isSubordinate_translate :
    ¬ TurnedTwoHandleTriple.IsSubordinate id id plain plain (bodies 0) (bodies 0) (bodies 1)
      (bodies 2) core (swap point) (swap point) upperCircle upperCircle finger' lowerCircle
      lowerCircle (Homeomorph.refl AngleTorus) := by
  rintro ⟨-, -, -, ⟨-, σ, L, hL, -, hin, -⟩, -⟩
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hL
  obtain ⟨q, hq⟩ := Set.ncard_eq_one.1 (hin i (Finset.mem_singleton_self i))
  have mem : ∀ u : Circle, (u : ℂ).re = 0 → AngleTorus.mk u (Circle.exp Real.pi) = q := fun u hu =>
    (Set.ext_iff.1 hq _).1 ⟨⟨u, rfl⟩, ⟨u, Prod.ext rfl (show Circle.exp (fingerHeight 1 u) = _ by
      rw [fingerHeight, hu, mul_zero, add_zero]; rfl)⟩⟩
  have h := congrArg (fun p : AngleTorus => (p.1 : ℂ).im) ((mem (Circle.exp (Real.pi / 2)) (by
    simp [Circle.coe_exp])).trans (mem (Circle.exp (-(Real.pi / 2))) (by
    simp [Circle.coe_exp])).symm)
  norm_num [AngleTorus.mk, Circle.coe_exp, Complex.exp_im] at h

/-- The paths of the two ends are chosen independently: the zero-framed unknot has a triple with the
complex structure on the diagram of `S² × S¹` and another one on that of `S³`. -/
theorem exists_unknotTriple_not_intertwines :
    ∃ J₀ J, ∃ σ : TurnedTwoHandleTriple UnknotTrace.isTwoHandle_cobordism sideDiagram J₀
      sphereDiagram J, ¬ IntertwinesPaths σ.surfaceEquiv.1 J₀ J := by
  have : CompactSpace sideDiagram.Surface := inferInstanceAs (CompactSpace AngleTorus)
  obtain ⟨-, ⟨⟨-, -, hV, hdiag, -⟩, -⟩, -⟩ := triangleData.exists_isNearlySymmetric
  obtain ⟨J, hJ, hne⟩ := Published5.exists_isNearlySymmetricPathFor_ne_of_notMem
    (d := sideDiagram.genus + 1 - 1) one_pos hV hdiag triangleData.metric (x₀ := xCorner)
    fun h => Set.disjoint_left.1 triangleData.disjoint_closure h
      (Or.inl (Or.inr triangleCorners_mem.2.1.1))
  refine ⟨complexStructurePath _, fun _ => J,
    { unknotTriple with
      output := fun _ => J
      intertwines := FloerTheory.CliffordMoves.intertwines_id _
      isNearlySymmetric := ⟨isNearlySymmetricPathFor_unknot, hJ⟩ }, fun h => hne ?_⟩
  exact (DiagramImageSanity.eq_of_intertwinesPaths_id h (r := 0) (by simp)).symm

/-- The coefficients of the map of `unknotTriple` are the counts of triangles. -/
theorem coefficient_unknotTriple (L : ℂ → ∀ x : sideDiagram.SymProduct,
      TangentSpace 𝓘(ℝ, Fin (sideDiagram.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (sideDiagram.genus + 1 - 1) → ℂ) x)
    (x : (Set.univ : Set sideDiagram.Generator)) (y : (Set.univ : Set sphereDiagram.Generator))
    (n : ℤ) (s) :
    unknotTriple.coefficient L
        (Finsupp.single (⟨xCorner, triangleCorners_mem.2.1⟩, ⟨0, Set.self_mem_Iic⟩) 1) Set.univ
        Set.univ x y n s =
      triangleLevelCount (Set.range ∘ sideDiagram.lower) (Set.range ∘ sideDiagram.upper)
        (Set.range ∘ triangleData.third) sideDiagram.basepoint L x.1.1 xCorner lowerVCorner n
        s := by
  have hy : y.1.1 = lowerVCorner := eq_lowerVCorner y.1.2
  have hc : Carries unknotTriple.surfaceEquiv.1 lowerVCorner y.1.1 := by
    rw [hy]
    exact ⟨fun _ => _, Equiv.refl _, rfl, rfl⟩
  refine (finsum_eq_single _ ⟨lowerVCorner, hy ▸ y.1.2⟩ fun v hne => absurd (Subtype.ext
    (eq_lowerVCorner v.2)) hne).trans ((if_pos hc).trans ?_)
  rw [TurnedTwoHandleTriple.cornerSum, Finsupp.sum_single_index (zero_mul _), one_mul, add_zero]
  rfl

open Classical in
/-- **The coefficients**: a map of `unknotTriple` is induced by one at the first crossing and zero
at the second, whether all triangles are counted or those of one of the `Spin^c` structures. -/
theorem isMap_unknotTriple_iff :
    ∃ s₀ : TriangleSpinClass (Set.range ∘ sideDiagram.lower) (Set.range ∘ sideDiagram.upper)
        (Set.range ∘ unknotTriple.third), ∀ s ∈ ({none, some s₀} : Set (Option _)),
      ∀ m : sideDiagram.homology (complexStructurePath _) Flavour.hat Set.univ →ₗ[(ZMod 2)[X]]
        sphereDiagram.homology (complexStructurePath _) Flavour.hat Set.univ,
      unknotTriple.IsMap Set.univ Set.univ m s ↔ InducesOnHomology (levelMap
        (fun (x : (Set.univ : Set sideDiagram.Generator))
            (_ : (Set.univ : Set sphereDiagram.Generator)) n =>
          if x.1.1 = lowerThetaCorner ∧ n = 0 then 1 else 0) Flavour.hat.levels) m := by
  obtain ⟨s₀, hs₀⟩ := exists_spinClass_holdsForGenericPath isNearlySymmetricPathFor_unknot
    isNearlySymmetricPathFor_unknot
  have : CompactSpace sideDiagram.Surface := inferInstanceAs (CompactSpace AngleTorus)
  refine ⟨s₀, fun s hs m => FurtherNotions.GenusOneTriangles.holdsForGeneric_iff
    (Jab := fun _ => complexStructurePath _) (Jbc := fun J₂ => J₂)
    (triangleData.exists_isNearlySymmetric.imp fun _ h => h.1)
    (triangleData.exists_isNearlySymmetric.imp fun _ h => h.2.1) hs₀ fun θ A hA => ?_⟩
  obtain ⟨rfl, h1, h2⟩ := hA
  refine iff_of_eq (congrArg (fun g => InducesOnHomology g m) ?_)
  change levelMap (fun x y n => unknotTriple.coefficient A _ Set.univ Set.univ x y n s)
    Flavour.hat.levels = _
  refine congrArg (fun c => levelMap c Flavour.hat.levels)
    (funext fun x => funext fun y => funext fun n => ?_)
  refine (coefficient_unknotTriple A x y n s).trans ?_
  rcases eq_lowerThetaCorner_or_eq_lowCorner x.1.2 with hx | hx
  · rw [hx]
    exact (h1 n s hs).trans (if_congr (and_iff_right rfl).symm rfl rfl)
  · rw [hx]
    exact (h2 n s).trans (if_neg fun h => lowCorner_ne h.1).symm

/-- **The map of the zero-framed unknot**: the cobordism turned around has one map
`ĤF(S² × S¹) → ĤF(S³)`, which is not zero, surjective and not injective; it is also that of one of
the `Spin^c` structures. -/
theorem isMap_unknotTriple :
    ∃ (m : sideDiagram.homology (complexStructurePath _) Flavour.hat Set.univ →ₗ[(ZMod 2)[X]]
        sphereDiagram.homology (complexStructurePath _) Flavour.hat Set.univ)
      (s₀ : TriangleSpinClass (Set.range ∘ sideDiagram.lower) (Set.range ∘ sideDiagram.upper)
        (Set.range ∘ unknotTriple.third)),
      m ≠ 0 ∧ Function.Surjective m ∧ ¬ Function.Injective m ∧
        ∀ s ∈ ({none, some s₀} : Set (Option _)), ∀ m',
          unknotTriple.IsMap Set.univ Set.univ m' s ↔ m' = m := by
  classical
  obtain ⟨s₀, hs₀⟩ := isMap_unknotTriple_iff
  obtain ⟨h₀, h₁⟩ := levelDifferential_eq_zero Set.univ Set.univ Flavour.hat.levels
  obtain ⟨m, hne, hsurj, hinj, hm⟩ := exists_inducesOnHomology_of_unit (u := 1) h₀ h₁
    (x₀ := ⟨⟨lowerThetaCorner, triangleCorners_mem.1⟩, trivial⟩)
    (x₁ := ⟨⟨lowCorner, lowCorner_mem⟩, trivial⟩)
    (y₀ := ⟨⟨lowerVCorner, triangleCorners_mem.2.2⟩, trivial⟩)
    (F := fun x _ n => if x.1.1 = lowerThetaCorner ∧ n = 0 then 1 else 0)
    (fun y => Subtype.ext (Subtype.ext (eq_lowerVCorner y.1.2))) (if_pos ⟨rfl, rfl⟩)
    (if_neg fun h => lowCorner_ne h.1)
  exact ⟨m, s₀, hne, hsurj, hinj, fun s hs m' => (hs₀ s hs m').trans (hm m')⟩

end Unknot

end TurnedTwoHandleSanity

end FloerAnalysis

end
