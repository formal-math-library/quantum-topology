/-
The vertices of a triangulation that are not ideal are those off the boundary.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Peripheral.ImageClass
import Mathlib.Analysis.Convex.Extreme

/-!
# The interior vertices of a partially ideal triangulation

`TuraevViro.GluedTetrahedra.Vertex` takes the vertices of the tetrahedra that are not marked ideal,
up to the gluings. On a compact 3-manifold these are the corners of the truncated tetrahedra that do
not lie on the boundary of the manifold.

## Main results

* `Checks.InteriorVertices.mem_extremePoints_iff`: the corners of a truncated tetrahedron off the
  truncation triangles.
* `Checks.InteriorVertices.exists_injective_range_eq`: the interior vertices are the vertices off
  the boundary.
-/

open Set Function TuraevViro
open scoped Manifold

namespace Checks.InteriorVertices

/-- A point of the tetrahedron with one coordinate different from zero is a vertex. -/
theorem eq_single {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) {a : Fin 4}
    (h : ∀ b, b ≠ a → x b = 0) : x = Pi.single a 1 := by
  funext b
  by_cases hb : b = a
  · subst hb
    rw [Pi.single_eq_same, ← hx.2, Finset.sum_eq_single b (fun c _ hc => h c hc) (by simp)]
  · rw [Pi.single_eq_of_ne hb, h b hb]

/-- The corners of a truncated tetrahedron that are not on a truncation triangle are the vertices of
the tetrahedron that are not cut off. -/
theorem mem_extremePoints_iff {I : Fin 4 → Prop} {x : Fin 4 → ℝ} (hx : ∀ a, I a → x a ≠ 2 / 3) :
    x ∈ extremePoints ℝ (truncatedTetrahedron I) ↔ ∃ a, ¬ I a ∧ x = Pi.single a 1 := by
  constructor
  · intro h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h.1
    obtain ⟨a, ha⟩ : ∃ a, x a ≠ 0 := by
      by_contra! h
      simp [h] at h1
    have hz (b : Fin 4) (hb : b ≠ a) : x b = 0 := by
      by_contra hxb
      have hroom (c : Fin 4) : ∃ ε > 0, I c → x c + ε ≤ 2 / 3 := by
        by_cases hc : I c
        · exact ⟨2 / 3 - x c, sub_pos.2 ((h2 c hc).lt_of_ne (hx c hc)), fun _ => by linarith⟩
        · exact ⟨1, one_pos, fun h => absurd h hc⟩
      obtain ⟨α, hα, hα'⟩ := hroom a
      obtain ⟨β, hβ, hβ'⟩ := hroom b
      obtain ⟨ε, hε, hεa, hεb, hεα, hεβ⟩ : ∃ ε > 0, ε ≤ x a ∧ ε ≤ x b ∧ ε ≤ α ∧ ε ≤ β :=
        ⟨min (min (x a) (x b)) (min α β), lt_min (lt_min ((h0 a).lt_of_ne' ha)
          ((h0 b).lt_of_ne' hxb)) (lt_min hα hβ), by simp, by simp, by simp, by simp⟩
      have key {δ : ℝ} (hδ : |δ| ≤ ε) :
          x + δ • (Pi.single a 1 - Pi.single b 1) ∈ truncatedTetrahedron I := by
        obtain ⟨hδ1, hδ2⟩ := abs_le.1 hδ
        refine ⟨⟨fun c => ?_, by simp [Finset.sum_add_distrib, ← Finset.mul_sum, h1]⟩,
          fun c hc => ?_⟩
        · rcases eq_or_ne c a with rfl | hca
          · simp [hb.symm]
            linarith
          rcases eq_or_ne c b with rfl | hcb
          · simp [hb]
            linarith
          simp [hca, hcb, h0 c]
        · rcases eq_or_ne c a with rfl | hca
          · have := hα' hc
            simp [hb.symm]
            linarith
          rcases eq_or_ne c b with rfl | hcb
          · have := hβ' hc
            simp [hb]
            linarith
          simpa [hca, hcb] using h2 c hc
      have e := congrFun (h.2 (key (δ := ε) (abs_of_pos hε).le)
        (key (δ := -ε) (by simp [abs_of_pos hε]))
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩) a
      simp [hb.symm, hε.ne'] at e
    have e := eq_single ⟨h0, h1⟩ hz
    refine ⟨a, fun hI => ?_, e⟩
    have := h2 a hI
    rw [e, Pi.single_eq_same] at this
    norm_num at this
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨single_mem_stdSimplex ℝ a, fun b hb => ?_⟩, ?_⟩
    · rw [Pi.single_eq_of_ne (by rintro rfl; exact ha hb)]
      norm_num
    · rintro y hy w hw ⟨α, β, hα, hβ, -, e⟩
      refine eq_single hy.1 fun b hb => ?_
      have e' := congrFun e b
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hb] at e'
      have h1 := mul_nonneg hα.le (hy.1.1 b)
      have h2 := mul_nonneg hβ.le (hw.1.1 b)
      exact (mul_eq_zero.1 (by linarith)).resolve_left hα.ne'

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The vertices of the triangulation at a point of a tetrahedron. -/
def verticesAt (p : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)) : Set T.Vertex :=
  {v | ∃ (a : Fin 4) (ha : ¬ T.ideal p.1 a), (p.2 : Fin 4 → ℝ) = Pi.single a 1 ∧
    Quot.mk _ ⟨(p.1, a), ha⟩ = v}

/-- Glued points have the same vertices. -/
theorem verticesAt_eq {p q : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)}
    (h : GlueStep T.side T.perm T.ideal p q) : verticesAt T p = verticesAt T q := by
  obtain ⟨t, x⟩ := p
  obtain ⟨t', y⟩ := q
  obtain ⟨f, h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4
  subst h1 h3
  have hne {a : Fin 4} (hx : (x : Fin 4 → ℝ) = Pi.single a 1) : a ≠ (T.side (f, false)).2 := by
    rintro rfl
    rw [hx, Pi.single_eq_same] at h2
    exact one_ne_zero h2
  ext v
  constructor
  · rintro ⟨a, ha, hx, rfl⟩
    refine ⟨T.perm f a, fun hi => ha ((T.ideal_perm f a (hne hx)).1 hi), ?_,
      (Quot.sound ⟨f, rfl, hne hx, rfl⟩).symm⟩
    change (y : Fin 4 → ℝ) = _
    rw [h4, hx]
    funext c
    simp [Pi.single_apply, Equiv.symm_apply_eq]
  · rintro ⟨b, hb, hy, rfl⟩
    obtain ⟨a, rfl⟩ := (T.perm f).surjective b
    have hx : (x : Fin 4 → ℝ) = Pi.single a 1 := by
      have e : (x : Fin 4 → ℝ) = (y : Fin 4 → ℝ) ∘ T.perm f := by
        rw [h4]
        funext c
        simp
      rw [e]
      change (y : Fin 4 → ℝ) = _ at hy
      rw [hy]
      funext c
      simp [Pi.single_apply]
    exact ⟨a, fun hi => hb ((T.ideal_perm f a (hne hx)).2 hi), hx,
      Quot.sound ⟨f, rfl, hne hx, rfl⟩⟩

/-- **The vertices of the triangulation that are not ideal are those that do not lie on the
boundary.** In a triangulated compact 3-manifold the images of the corners of the truncated
tetrahedra, without the points of the boundary, are the points of the vertices that are not
ideal, one for each. -/
theorem exists_injective_range_eq [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] :
    ∃ v : T.Vertex → M, Injective v ∧ range v =
      {p | ∃ (t : T.Tet) (x : truncatedTetrahedron (T.ideal t)),
        (x : Fin 4 → ℝ) ∈ extremePoints ℝ (truncatedTetrahedron (T.ideal t)) ∧
          T.homeo (Quot.mk _ ⟨t, x⟩) = p} \ (𝓡∂ 3).boundary M := by
  have hmem {t : T.Tet} {a : Fin 4} (ha : ¬ T.ideal t a) :
      Pi.single a 1 ∈ truncatedTetrahedron (T.ideal t) :=
    ⟨single_mem_stdSimplex ℝ a, fun b hb => by
      rw [Pi.single_eq_of_ne (by rintro rfl; exact ha hb)]
      norm_num⟩
  have hat {t u : T.Tet} {x : truncatedTetrahedron (T.ideal t)}
      {y : truncatedTetrahedron (T.ideal u)}
      (h : T.homeo (Quot.mk _ ⟨t, x⟩) = T.homeo (Quot.mk _ ⟨u, y⟩)) :
      verticesAt T ⟨t, x⟩ = verticesAt T ⟨u, y⟩ :=
    congrArg (Quot.lift (verticesAt T) fun _ _ => verticesAt_eq T) (T.homeo.injective h)
  let v : T.Vertex → M := Quot.lift (fun z => T.homeo (Quot.mk _ ⟨z.1.1, _, hmem z.2⟩)) (by
    rintro ⟨⟨t, a⟩, ha⟩ ⟨⟨u, b⟩, hb⟩ ⟨f, h1, h2, h3⟩
    obtain ⟨h3, h4⟩ := Prod.mk.inj h3
    refine congrArg T.homeo (Quot.sound ⟨f, h1, Pi.single_eq_of_ne h2.symm _, h3, ?_⟩)
    funext c
    simp [h4, Pi.single_apply, Equiv.symm_apply_eq])
  refine ⟨v, ?_, ?_⟩
  · rintro ⟨⟨⟨t, a⟩, ha⟩⟩ ⟨⟨⟨u, b⟩, hb⟩⟩ h
    obtain ⟨c, hc, hbc, e⟩ := (hat h).le ⟨a, ha, rfl, rfl⟩
    obtain rfl : b = c := by
      by_contra hne
      have := congrFun hbc b
      simp [hne] at this
    exact e.symm
  rw [← SpineCalculus.truncationSurface_eq_boundary T]
  ext p
  constructor
  · rintro ⟨⟨⟨⟨t, a⟩, ha⟩⟩, rfl⟩
    refine ⟨⟨t, ⟨_, hmem ha⟩, (mem_extremePoints_iff fun b hb => ?_).2 ⟨a, ha, rfl⟩, rfl⟩, ?_⟩
    · change (Pi.single a 1 : Fin 4 → ℝ) b ≠ 2 / 3
      rw [Pi.single_eq_of_ne (by rintro rfl; exact ha hb)]
      norm_num
    · rintro ⟨u, b, y, hb, hy, h⟩
      obtain ⟨c, hc, hyc, -⟩ := (hat h).ge ⟨a, ha, rfl, rfl⟩
      change (y : Fin 4 → ℝ) = _ at hyc
      rw [hyc, Pi.single_eq_of_ne (by rintro rfl; exact hc hb)] at hy
      norm_num at hy
  · rintro ⟨⟨t, x, hx, rfl⟩, hp⟩
    obtain ⟨a, ha, e⟩ := (mem_extremePoints_iff fun a ha h => hp ⟨t, a, x, ha, h, rfl⟩).1 hx
    exact ⟨Quot.mk _ ⟨(t, a), ha⟩,
      congrArg (fun y => T.homeo (Quot.mk _ ⟨t, y⟩)) (Subtype.ext e.symm)⟩

end Checks.InteriorVertices
