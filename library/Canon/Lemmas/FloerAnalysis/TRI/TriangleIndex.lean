/-
The Maslov index of classes of Whitney triangles.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.Lemmas.FloerAnalysis.TRI.PolygonAngles
import Canon.Lemmas.SymmetricProduct.ContinuouslyDifferentiable

/-!
# The index of a class of triangles

A Whitney triangle is a polygon with three edges, and its index is the index of this polygon with
twice the corner angle at the outgoing vertex and minus twice those at the incoming ones.  So for
three families of curves that cross pairwise every class of Whitney triangles has exactly one
Maslov index.

## Main results

* `FloerAnalysis.Polygon.hasPolygonIndex_of_hasTriangleIndex` and
  `FloerAnalysis.Polygon.hasTriangleIndex_of_hasPolygonIndex`: the two indices agree.
* `FloerAnalysis.Polygon.triangleClass_mk_eq_iff`: equal classes are homotopic triangles.
* `FloerAnalysis.Polygon.existsUnique_isTriangleIndex`: the index of a class.
-/

noncomputable section

namespace FloerAnalysis.Polygon

open HeegaardFloer HeegaardFloer.ClassMaslov
open Complex Metric Set Filter
open HeegaardFloer.CurveFamily
open scoped Manifold Topology Real ContDiff

/-- The angles of the vertices of the triangle, counterclockwise from `-i` back to it. -/
def triangleTimes : ℕ → ℝ
  | 0 => -(π / 2)
  | 1 => π / 2
  | 2 => π
  | _ => 3 * π / 2

/-- The families of the edges of a triangle, counterclockwise from the vertex `-i`. -/
def triangleFamilies {α : Type*} (a b c : α) : ℕ → α
  | 0 => a
  | 1 => c
  | 2 => b
  | _ => a

/-- The vertices of a triangle, counterclockwise from `-i` back to it. -/
def triangleVertices {α : Type*} (x y v : α) : ℕ → α
  | 0 => x
  | 1 => v
  | 2 => y
  | _ => x

/-- The turns at the vertices after the three edges of a triangle, from the corner angles. -/
def triangleAngles (Θx Θy Θv : ℝ) : ℕ → ℝ
  | 0 => 2 * Θv
  | 1 => -(2 * Θy)
  | _ => -(2 * Θx)

theorem triangleTimes_le : ∀ i < 3, triangleTimes i ≤ triangleTimes (i + 1)
  | 0, _ => by simp only [triangleTimes]; linarith [Real.pi_pos]
  | 1, _ => by simp only [triangleTimes]; linarith [Real.pi_pos]
  | 2, _ => by simp only [triangleTimes]; linarith [Real.pi_pos]
  | n + 3, h => by omega

theorem triangleTimes_three : triangleTimes 3 = triangleTimes 0 + 2 * π := by
  simp only [triangleTimes]
  ring

/-- Two Whitney triangles give one class exactly when they are homotopic through such triangles. -/
theorem triangleClass_mk_eq_iff {X : Type*} [TopologicalSpace X] {Tα Tβ Tγ : Set X} {x y v : X}
    (u u' : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyTriangle Tα Tβ Tγ x y v u}) :
    (Quot.mk _ u : TriangleClass Tα Tβ Tγ x y v) = Quot.mk _ u' ↔
      ContinuousMap.HomotopicWith u.1 u'.1 (IsWhitneyTriangle Tα Tβ Tγ x y v) := by
  refine ⟨fun h => ?_, fun h => Quot.sound h⟩
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel a b hab => exact hab
  | refl a => exact ContinuousMap.HomotopicWith.refl a.1 a.2
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {q : (Fin d → S) → X}
  {a b c : Fin d → Circle → S} {x y v : X} {u : C(closedBall (0 : ℂ) 1, X)}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [ChartedSpace (Fin d → ℂ) X] in
/-- A Whitney triangle is a polygon with three edges. -/
theorem isPolygonMap_of_isWhitneyTriangle
    (hu : IsWhitneyTriangle (torus.model q fun k => range (a k))
      (torus.model q fun k => range (b k)) (torus.model q fun k => range (c k)) x y v u) :
    IsPolygonMap q 3 triangleTimes (triangleFamilies a b c) (triangleVertices x y v) u := by
  obtain ⟨hx, hy, hv, ha, hb, hc⟩ := hu
  have hmem : ∀ s : ℝ, Complex.exp (s * I) ∈ closedBall (0 : ℂ) 1 := fun s =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le
  have heq : ∀ s : ℝ, diskExtension u (Complex.exp (s * I)) = u ⟨_, hmem s⟩ := fun s =>
    dif_pos (hmem s)
  have hre : ∀ s : ℝ, (Complex.exp (s * I)).re = Real.cos s := Complex.exp_ofReal_mul_I_re
  have him : ∀ s : ℝ, (Complex.exp (s * I)).im = Real.sin s := Complex.exp_ofReal_mul_I_im
  have hn : ∀ s : ℝ, ‖Complex.exp (s * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  refine ⟨?_, ?_⟩
  · intro i hi
    rw [heq]
    match i, hi with
    | 0, _ =>
      refine hx _ ?_
      apply Complex.ext <;> simp [triangleTimes, Complex.exp_re, Complex.exp_im]
    | 1, _ =>
      refine hv _ ?_
      apply Complex.ext <;> simp [triangleTimes]
    | 2, _ =>
      refine hy _ ?_
      apply Complex.ext <;> simp [triangleTimes]
    | 3, _ =>
      refine hx _ ?_
      have e : (3 * π / 2 : ℝ) = -(π / 2) + 2 * π := by ring
      simp only [triangleTimes, e]
      apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im]
  · intro i hi s hs
    rw [heq]
    match i, hi with
    | 0, _ =>
      exact ha ⟨_, hmem s⟩ (hn s) (by rw [hre]; exact Real.cos_nonneg_of_mem_Icc hs)
    | 1, _ =>
      simp only [triangleTimes, mem_Icc] at hs
      exact hc ⟨_, hmem s⟩ (hn s)
        (by rw [hre]; exact Real.cos_nonpos_of_pi_div_two_le_of_le hs.1 (by linarith [Real.pi_pos]))
        (by rw [him]; exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hs.2)
    | 2, _ =>
      simp only [triangleTimes, mem_Icc] at hs
      have hcos : Real.cos s ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)
      refine hb ⟨_, hmem s⟩ (hn s) (by rwa [hre]) ?_
      rw [him, ← Real.sin_sub_two_pi]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)

variable [RiemannSurface S] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [T2Space X]
  (hq : ContMDiff (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) 1 q)
  (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
  (hbij : ∀ p : Fin d → S, Function.Injective p →
    Function.Bijective (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q p))

include hq hfib in
omit [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] in
/-- A Whitney triangle has corner angles, and they turn the lines of the edges into one another
in the order of the edges. -/
theorem exists_triangleAngles (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hu : IsWhitneyTriangle (torus.model q fun k => range (a k))
      (torus.model q fun k => range (b k)) (torus.model q fun k => range (c k)) x y v u) :
    ∃ Θx Θy Θv : ℝ, IsCornerAngle q (fun k => range (a k)) (fun k => range (b k)) x Θx ∧
      IsCornerAngle q (fun k => range (b k)) (fun k => range (c k)) y Θy ∧
      IsCornerAngle q (fun k => range (a k)) (fun k => range (c k)) v Θv ∧
      ∀ i < 3, IsCornerTurn q (triangleFamilies a b c i) (triangleFamilies a b c (i + 1))
        (triangleVertices x y v (i + 1)) (triangleAngles Θx Θy Θv i) := by
  obtain ⟨hvert, hedge⟩ := isPolygonMap_of_isWhitneyTriangle hu
  have hl : ∀ i < 3, triangleVertices x y v i ∈
      torus.model q fun k => range (triangleFamilies a b c i k) := fun i hi =>
    hvert i hi.le ▸ hedge i hi _ (left_mem_Icc.2 (triangleTimes_le i hi))
  have hr : ∀ i < 3, triangleVertices x y v (i + 1) ∈
      torus.model q fun k => range (triangleFamilies a b c i k) := fun i hi =>
    hvert (i + 1) hi ▸ hedge i hi _ (right_mem_Icc.2 (triangleTimes_le i hi))
  obtain ⟨Θx, hΘx, -, hx'⟩ := exists_cornerAngle_turn hq hfib ha hb (hl 0 (by omega))
    (hr 2 (by omega))
  obtain ⟨Θy, hΘy, -, hy'⟩ := exists_cornerAngle_turn hq hfib hb hc (hl 2 (by omega))
    (hr 1 (by omega))
  obtain ⟨Θv, hΘv, hv', -⟩ := exists_cornerAngle_turn hq hfib ha hc (hr 0 (by omega))
    (hl 1 (by omega))
  refine ⟨Θx, Θy, Θv, hΘx, hΘy, hΘv, fun i hi => ?_⟩
  match i, hi with
  | 0, _ => exact hv'
  | 1, _ => exact hy'
  | 2, _ => exact hx'

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [T2Space X] in
/-- The index of the polygon of a triangle is its index as a triangle. -/
theorem hasTriangleIndex_of_hasPolygonIndex (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) {Θx Θy Θv : ℝ}
    (hΘx : IsCornerAngle q (fun k => range (a k)) (fun k => range (b k)) x Θx)
    (hΘy : IsCornerAngle q (fun k => range (b k)) (fun k => range (c k)) y Θy)
    (hΘv : IsCornerAngle q (fun k => range (a k)) (fun k => range (c k)) v Θv) {μ : ℤ}
    (h : HasPolygonIndex q 3 triangleTimes (triangleFamilies a b c) (triangleAngles Θx Θy Θv)
      u μ) :
    HasTriangleIndex q (fun k => range (a k)) (fun k => range (b k)) (fun k => range (c k))
      x y v u μ := by
  obtain ⟨Ψ, δ, hΨ, hδ, hμ⟩ := h
  obtain ⟨ϑa, hϑa, ea⟩ := (hδ 0 (by omega)).exists_isBoundaryAngle ha
  obtain ⟨ϑc, hϑc, ec⟩ := (hδ 1 (by omega)).exists_isBoundaryAngle hc
  obtain ⟨ϑb, hϑb, eb⟩ := (hδ 2 (by omega)).exists_isBoundaryAngle hb
  refine ⟨Ψ, ϑa, ϑb, ϑc, Θx, Θy, Θv, hΨ, hϑa, hϑc, hϑb, hΘx, hΘy, hΘv, ?_⟩
  simp only [triangleTimes, Nat.reduceAdd] at ea ec eb
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, triangleAngles] at hμ
  rw [hμ, ea, ec, eb]
  ring

include hq hfib hbij in
/-- For families that cross pairwise the index of a triangle is that of its polygon. -/
theorem hasPolygonIndex_of_hasTriangleIndex (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (hu : IsWhitneyTriangle (torus.model q fun k => range (a k))
      (torus.model q fun k => range (b k)) (torus.model q fun k => range (c k)) x y v u)
    {Θx Θy Θv : ℝ}
    (hΘx : IsCornerAngle q (fun k => range (a k)) (fun k => range (b k)) x Θx)
    (hΘy : IsCornerAngle q (fun k => range (b k)) (fun k => range (c k)) y Θy)
    (hΘv : IsCornerAngle q (fun k => range (a k)) (fun k => range (c k)) v Θv) {μ : ℤ}
    (h : HasTriangleIndex q (fun k => range (a k)) (fun k => range (b k)) (fun k => range (c k))
      x y v u μ) :
    HasPolygonIndex q 3 triangleTimes (triangleFamilies a b c) (triangleAngles Θx Θy Θv) u μ := by
  obtain ⟨Ψ, ϑa, ϑb, ϑc, Θx', Θy', Θv', hΨ, hϑa, hϑc, hϑb, hx', hy', hv', hμ⟩ := h
  have hfam (i : ℕ) : IsCurveFamily (triangleFamilies a b c i) := by
    rcases i with _ | _ | _ | i <;> simpa only [triangleFamilies]
  have hedge := (isPolygonMap_of_isWhitneyTriangle hu).2
  have hex : ∀ i, i < 3 → ∃ δ, HasEdgeTurn q (triangleFamilies a b c i)
      (fun s => diskExtension u (Complex.exp (s * I))) (fun s => Ψ (Complex.exp (s * I)))
      (triangleTimes i) (triangleTimes (i + 1)) δ := fun i hi =>
    exists_edgeTurn hq hfib hbij (hfam i) hΨ (hedge i hi)
  choose! δ hδ using hex
  refine ⟨Ψ, δ, hΨ, hδ, ?_⟩
  have ea := (hδ 0 (by omega)).eq_of_isBoundaryAngle hfib ha hΨ (triangleTimes_le 0 (by omega)) hϑa
  have ec := (hδ 1 (by omega)).eq_of_isBoundaryAngle hfib hc hΨ (triangleTimes_le 1 (by omega)) hϑc
  have eb := (hδ 2 (by omega)).eq_of_isBoundaryAngle hfib hb hΨ (triangleTimes_le 2 (by omega)) hϑb
  have hf : ∀ p p' : Fin d → S, q p = q p' → ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ :=
    fun p p' => (hfib p p').1
  obtain ⟨t1, t2, t3⟩ := tangentLines ha hb hab
  obtain ⟨s1, s2, s3⟩ := tangentLines hb hc hbc
  obtain ⟨r1, r2, r3⟩ := tangentLines ha hc hac
  have gx := MaslovUnique.isCornerAngle_unique hf ha.disjoint t1 t2 t3 hΘx hx'
  have gy := MaslovUnique.isCornerAngle_unique hf hb.disjoint s1 s2 s3 hΘy hy'
  have gv := MaslovUnique.isCornerAngle_unique hf ha.disjoint r1 r2 r3 hΘv hv'
  simp only [triangleTimes, Nat.reduceAdd] at ea ec eb
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, triangleAngles]
  rw [hμ, ea, ec, eb, gx, gy, gv]
  ring

include hq hfib hbij in
/-- Homotopic Whitney triangles have a common index, and it is the only index of each. -/
theorem exists_triangleIndex_family (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    {u' : C(closedBall (0 : ℂ) 1, X)}
    (huv : ContinuousMap.HomotopicWith u u'
      (IsWhitneyTriangle (torus.model q fun k => range (a k))
        (torus.model q fun k => range (b k)) (torus.model q fun k => range (c k)) x y v)) :
    ∃ μ : ℤ, HasTriangleIndex q (fun k => range (a k)) (fun k => range (b k))
        (fun k => range (c k)) x y v u μ ∧
      ∀ μ', HasTriangleIndex q (fun k => range (a k)) (fun k => range (b k))
        (fun k => range (c k)) x y v u' μ' → μ' = μ := by
  obtain ⟨H⟩ := huv
  have hu : IsWhitneyTriangle (torus.model q fun k => range (a k))
      (torus.model q fun k => range (b k)) (torus.model q fun k => range (c k)) x y v u := by
    have := H.prop 0
    rwa [show H.toHomotopy.curry 0 = u from ContinuousMap.ext fun z => H.apply_zero z] at this
  have hu' : IsWhitneyTriangle (torus.model q fun k => range (a k))
      (torus.model q fun k => range (b k)) (torus.model q fun k => range (c k)) x y v u' := by
    have := H.prop 1
    rwa [show H.toHomotopy.curry 1 = u' from ContinuousMap.ext fun z => H.apply_one z] at this
  obtain ⟨Θx, Θy, Θv, hΘx, hΘy, hΘv, hθ⟩ := exists_triangleAngles hq hfib ha hb hc hu
  have hfam (i : ℕ) : IsCurveFamily (triangleFamilies a b c i) := by
    rcases i with _ | _ | _ | i <;> simpa only [triangleFamilies]
  obtain ⟨μ, hμ, hμ'⟩ := exists_polygonIndex_family hq hfib hbij triangleTimes_le
    triangleTimes_three (fun i _ => hfam i) rfl hθ
    ⟨⟨H.toHomotopy, fun s => isPolygonMap_of_isWhitneyTriangle (H.prop s)⟩⟩
  exact ⟨μ, hasTriangleIndex_of_hasPolygonIndex ha hb hc hΘx hΘy hΘv hμ, fun μ' h =>
    (hasPolygonIndex_of_hasTriangleIndex hq hfib hbij ha hb hc hab hbc hac hu' hΘx hΘy hΘv
      h).unique hq hfib triangleTimes_le triangleTimes_three (fun i _ => hfam i) hμ'⟩

/-- For three families of curves that cross pairwise, every class of Whitney triangles in the
symmetric product has exactly one Maslov index. -/
theorem existsUnique_isTriangleIndex [Nonempty S] (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    {x y v : SymmetricProductSpace S d}
    (ψ : TriangleClass (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) x y v) :
    ∃! μ, IsTriangleIndex (fun k => range (a k)) (fun k => range (b k)) (fun k => range (c k))
      ψ μ := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep ψ
  obtain ⟨μ, hμ, -⟩ := exists_triangleIndex_family SymmetricProductSpace.contMDiff_mk
    SymmetricProductSpace.mk_eq_mk_iff (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
    ha hb hc hab hbc hac (ContinuousMap.HomotopicWith.refl u hu)
  refine ⟨μ, ⟨u, hu, rfl, hμ⟩, ?_⟩
  rintro μ' ⟨u', hu', he, hμ'⟩
  obtain ⟨ν', hν', hν''⟩ := exists_triangleIndex_family SymmetricProductSpace.contMDiff_mk
    SymmetricProductSpace.mk_eq_mk_iff (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
    ha hb hc hab hbc hac ((triangleClass_mk_eq_iff ⟨u', hu'⟩ ⟨u, hu⟩).1 he)
  have h1 := hν'' μ hμ
  obtain ⟨ν₂, hν₂, hν₂'⟩ := exists_triangleIndex_family SymmetricProductSpace.contMDiff_mk
    SymmetricProductSpace.mk_eq_mk_iff (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
    ha hb hc hab hbc hac (ContinuousMap.HomotopicWith.refl u' hu')
  rw [hν₂' μ' hμ', ← hν₂' ν' hν', ← h1]

end FloerAnalysis.Polygon
