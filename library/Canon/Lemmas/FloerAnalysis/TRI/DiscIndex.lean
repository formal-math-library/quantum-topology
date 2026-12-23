/-
The Maslov index of a Whitney disk as the index of a polygon with two edges.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PolygonAngles

/-!
# Disks as polygons with two edges

A Whitney disk from `x` to `y` is a polygon with the two edges `a` and `b`, and its Maslov index
is the index of this polygon with twice the corner angle at `y` and minus twice that at `x`.  So
the turns of polygons apply to the disks that are spliced to triangles and rectangles.

## Main results

* `FloerAnalysis.Polygon.hasPolygonIndex_of_hasMaslovIndex`,
  `FloerAnalysis.Polygon.hasMaslovIndex_of_hasPolygonIndex`: the two indices agree.
-/

noncomputable section

namespace FloerAnalysis.Polygon

open HeegaardFloer HeegaardFloer.ClassMaslov
open Complex Metric Set Filter
open HeegaardFloer.CurveFamily
open scoped Manifold Topology Real

/-- The angles of the vertices of the bigon, counterclockwise from `-i` back to it. -/
def bigonTimes : ℕ → ℝ
  | 0 => -(π / 2)
  | 1 => π / 2
  | _ => 3 * π / 2

/-- The families of the edges of a bigon, counterclockwise from `-i`. -/
def bigonFamilies {α : Type*} (a b : α) : ℕ → α
  | 0 => a
  | 1 => b
  | _ => a

/-- The vertices of a bigon, counterclockwise from `-i` back to it. -/
def bigonVertices {α : Type*} (x y : α) : ℕ → α
  | 0 => x
  | 1 => y
  | _ => x

/-- The turns at the vertices after the two edges of a bigon, from the corner angles. -/
def bigonAngles (Θx Θy : ℝ) : ℕ → ℝ
  | 0 => 2 * Θy
  | _ => -(2 * Θx)

theorem bigonTimes_le : ∀ i < 2, bigonTimes i ≤ bigonTimes (i + 1)
  | 0, _ => by simp only [bigonTimes]; linarith [Real.pi_pos]
  | 1, _ => by simp only [bigonTimes]; linarith [Real.pi_pos]
  | n + 2, h => by omega

theorem bigonTimes_two : bigonTimes 2 = bigonTimes 0 + 2 * π := by
  simp only [bigonTimes]
  ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {q : (Fin d → S) → X}
  {a b : Fin d → Circle → S} {x y : X} {u : C(closedBall (0 : ℂ) 1, X)}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [ChartedSpace (Fin d → ℂ) X] in
/-- A Whitney disk is a polygon with two edges. -/
theorem isPolygonMap_of_isWhitneyDisk
    (hu : IsWhitneyDisk (torus.model q fun k => range (a k))
      (torus.model q fun k => range (b k)) x y u) :
    IsPolygonMap q 2 bigonTimes (bigonFamilies a b) (bigonVertices x y) u := by
  obtain ⟨hx, hy, ha, hb⟩ := hu
  have hmem : ∀ s : ℝ, Complex.exp (s * I) ∈ closedBall (0 : ℂ) 1 := fun s =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le
  have heq : ∀ s : ℝ, diskExtension u (Complex.exp (s * I)) = u ⟨_, hmem s⟩ := fun s =>
    dif_pos (hmem s)
  have hre : ∀ s : ℝ, (Complex.exp (s * I)).re = Real.cos s := Complex.exp_ofReal_mul_I_re
  have hn : ∀ s : ℝ, ‖Complex.exp (s * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  refine ⟨?_, ?_⟩
  · intro i hi
    rw [heq]
    match i, hi with
    | 0, _ =>
      refine hx _ ?_
      apply Complex.ext <;> simp [bigonTimes, Complex.exp_re, Complex.exp_im]
    | 1, _ =>
      refine hy _ ?_
      apply Complex.ext <;> simp [bigonTimes]
    | 2, _ =>
      refine hx _ ?_
      have e : (3 * π / 2 : ℝ) = -(π / 2) + 2 * π := by ring
      simp only [bigonTimes, e]
      apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im]
  · intro i hi s hs
    rw [heq]
    match i, hi with
    | 0, _ =>
      exact ha ⟨_, hmem s⟩ (hn s) (by rw [hre]; exact Real.cos_nonneg_of_mem_Icc hs)
    | 1, _ =>
      simp only [bigonTimes, mem_Icc] at hs
      have hcos : Real.cos s ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hs.1 (by linarith)
      exact hb ⟨_, hmem s⟩ (hn s) (by rwa [hre])

variable [RiemannSurface S]

/-- The index of the polygon of a disk is a Maslov index of the disk. -/
theorem hasMaslovIndex_of_hasPolygonIndex (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    {Θx Θy : ℝ} (hΘx : IsCornerAngle q (fun k => range (a k)) (fun k => range (b k)) x Θx)
    (hΘy : IsCornerAngle q (fun k => range (a k)) (fun k => range (b k)) y Θy) {μ : ℤ}
    (h : HasPolygonIndex q 2 bigonTimes (bigonFamilies a b) (bigonAngles Θx Θy) u μ) :
    HasMaslovIndex q (fun k => range (a k)) (fun k => range (b k)) x y u μ := by
  obtain ⟨Ψ, δ, hΨ, hδ, hμ⟩ := h
  obtain ⟨ϑa, hϑa, ea⟩ := (hδ 0 (by omega)).exists_isBoundaryAngle ha
  obtain ⟨ϑb, hϑb, eb⟩ := (hδ 1 (by omega)).exists_isBoundaryAngle hb
  refine ⟨Ψ, ϑa, ϑb, Θx, Θy, hΨ, hϑa, hϑb, hΘx, hΘy, ?_⟩
  simp only [bigonTimes, Nat.reduceAdd] at ea eb
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, bigonAngles] at hμ
  rw [hμ, ea, eb]
  ring

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [T2Space X]
  (hq : ContMDiff (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) 1 q)
  (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
  (hbij : ∀ p : Fin d → S, Function.Injective p →
    Function.Bijective (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q p))

include hq hfib hbij in
/-- For crossing families the Maslov index of a disk is the index of its polygon. -/
theorem hasPolygonIndex_of_hasMaslovIndex (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b)
    (hu : IsWhitneyDisk (torus.model q fun k => range (a k))
      (torus.model q fun k => range (b k)) x y u)
    {Θx Θy : ℝ} (hΘx : IsCornerAngle q (fun k => range (a k)) (fun k => range (b k)) x Θx)
    (hΘy : IsCornerAngle q (fun k => range (a k)) (fun k => range (b k)) y Θy) {μ : ℤ}
    (h : HasMaslovIndex q (fun k => range (a k)) (fun k => range (b k)) x y u μ) :
    HasPolygonIndex q 2 bigonTimes (bigonFamilies a b) (bigonAngles Θx Θy) u μ := by
  obtain ⟨Ψ, ϑa, ϑb, Θx', Θy', hΨ, hϑa, hϑb, hx', hy', hμ⟩ := h
  have hfam : ∀ i, IsCurveFamily (bigonFamilies a b i)
    | 0 => by simpa only [bigonFamilies] using ha
    | 1 => hb
    | _ + 2 => ha
  have hedge := (isPolygonMap_of_isWhitneyDisk hu).2
  have hex : ∀ i, i < 2 → ∃ δ, HasEdgeTurn q (bigonFamilies a b i)
      (fun s => diskExtension u (Complex.exp (s * I))) (fun s => Ψ (Complex.exp (s * I)))
      (bigonTimes i) (bigonTimes (i + 1)) δ := fun i hi =>
    exists_edgeTurn hq hfib hbij (hfam i) hΨ (hedge i hi)
  choose! δ hδ using hex
  refine ⟨Ψ, δ, hΨ, hδ, ?_⟩
  have ea := (hδ 0 (by omega)).eq_of_isBoundaryAngle hfib ha hΨ (bigonTimes_le 0 (by omega)) hϑa
  have eb := (hδ 1 (by omega)).eq_of_isBoundaryAngle hfib hb hΨ (bigonTimes_le 1 (by omega)) hϑb
  obtain ⟨t1, t2, t3⟩ := tangentLines ha hb hab
  have hf : ∀ p p' : Fin d → S, q p = q p' → ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ :=
    fun p p' => (hfib p p').1
  have gx := MaslovUnique.isCornerAngle_unique hf ha.disjoint t1 t2 t3 hΘx hx'
  have gy := MaslovUnique.isCornerAngle_unique hf ha.disjoint t1 t2 t3 hΘy hy'
  simp only [bigonTimes, Nat.reduceAdd] at ea eb
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, bigonAngles]
  rw [hμ, ea, eb, gx, gy]
  ring

end FloerAnalysis.Polygon
