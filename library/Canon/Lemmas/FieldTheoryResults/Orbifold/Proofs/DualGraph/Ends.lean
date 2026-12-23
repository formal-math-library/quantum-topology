/-
The germs at all faces of a triangulated bordism.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.FreeGerm
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.BordismSystem

/-!
# The germs at all faces of a triangulated bordism

The tetrahedra of a triangulated bordism are those of its system, with the vertices read
backwards.  Germs are chosen at all their faces: at glued faces the two halves of one smooth
framed curve and at the faces on the ends the segments of the collars over the marked points of
the dual graph.

## Main definitions

* `FieldTheoryResults.Orbifold.Dual.tetSign`: the sign of a tetrahedron of the system.
* `FieldTheoryResults.Orbifold.Dual.IsDualGerms`: a choice of germs as described.

## Main results

* `FieldTheoryResults.Orbifold.Dual.exists_isDualGerms`: such a choice exists.
-/

open Set Filter Function RibbonGraphB BordismB Manifold AbstractSimplicialComplex DefectTQFT
open scoped Manifold ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Dual

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} (t : BordismTriangulation W τ τ')

/-- The sign of a tetrahedron of the system, as a real number. -/
def tetSign (k : Fin (orbifoldSystem t).card) : ℝ :=
  ((t.sign (orbifoldTet t k) : ℤ) : ℝ)

/-- The sign is `1` or `-1`. -/
theorem tetSign_eq (k : Fin (orbifoldSystem t).card) : tetSign t k = 1 ∨ tetSign t k = -1 := by
  rcases Int.units_eq_one_or (t.sign (orbifoldTet t k)) with h | h <;> simp [tetSign, h]

/-- The lines leave their tetrahedron through the faces of sign `-1`. -/
theorem tetSign_mul_pow (a : Fin (orbifoldSystem t).card × Fin 4) :
    tetSign t a.1 * (-1) ^ (a.2.rev : ℕ) = -outward ((orbifoldSystem t).outgoing a) := by
  obtain ⟨k, j⟩ := a
  rw [TetraSystem.outgoing, orbifoldSystem_positive, tetSign]
  rcases Int.units_eq_one_or (t.sign (orbifoldTet t k)) with h | h <;> rw [h] <;> fin_cases j <;>
    norm_num [outward, DualModel.isUpper]

/-- Glued faces are partners in the triangulation. -/
theorem partner_of_mate {a b : Fin (orbifoldSystem t).card × Fin 4}
    (h : (orbifoldSystem t).mate a = some b) :
    TetraSystem.partner t.toTriangulation (orbifoldTet t a.1, a.2.rev) =
      some (orbifoldTet t b.1, b.2.rev) :=
  (TetraSystem.partner_eq_some_iff _ _ _).2 ((mate_orbifoldSystem t a b).1 h)

/-- Free faces have no partners in the triangulation. -/
theorem partner_of_mate_eq_none {a : Fin (orbifoldSystem t).card × Fin 4}
    (h : (orbifoldSystem t).mate a = none) :
    TetraSystem.partner t.toTriangulation (orbifoldTet t a.1, a.2.rev) = none := by
  by_contra hn
  obtain ⟨⟨s, i⟩, hb⟩ := Option.ne_none_iff_exists'.1 hn
  obtain ⟨hne, hf⟩ := (TetraSystem.partner_eq_some_iff _ _ _).1 hb
  have hm := (mate_orbifoldSystem t a ((orbifoldTet t).symm s, i.rev)).2
    ⟨by rwa [Equiv.apply_symm_apply], by rwa [Equiv.apply_symm_apply, Fin.rev_rev]⟩
  rw [h] at hm
  exact Option.some_ne_none _ hm.symm

section End

variable {Z : BordismB.ClosedOrientedManifold 2} {σ : OrderedTriangulation Z}
  {ι : Fin σ.toTriangulation.numVertices → Fin t.toTriangulation.numVertices} (hι : StrictMono ι)
  {c : EuclideanHalfSpace 1 × Z.carrier → W.carrier}
  (happly : ∀ (y : σ.toTriangulation.complex.stdRealization)
    (y' : t.toTriangulation.complex.stdRealization),
    (∀ v, (y' : Fin t.toTriangulation.numVertices → ℝ) (ι v) =
      (y : Fin σ.toTriangulation.numVertices → ℝ) v) →
    t.toTriangulation.toHomeomorph y' = c (halfLineMk 0, σ.toTriangulation.toHomeomorph y))
  {a : Fin (orbifoldSystem t).card × Fin 4} {r : σ.toTriangulation.Simplex 2}
  (h : ((orbifoldTet t a.1).face a.2.rev).1 = r.1.image ι)

include hι happly h

/-- The line through the centre of a free face is that of its triangle, carried into the end. -/
theorem collar_triangleLine (u : ℝ) :
    c (halfLineMk 0, triangleLine r u) =
      triangleLine ((orbifoldTet t a.1).face a.2.rev) u := by
  refine (happly _ _ fun v => ?_).symm
  show (stdSimplex.map ((orbifoldTet t a.1).face a.2.rev).vertex _ :
      Fin t.toTriangulation.numVertices → ℝ) (ι v) =
    (stdSimplex.map r.vertex _ : Fin σ.toTriangulation.numVertices → ℝ) v
  have hv : ∀ k, ((orbifoldTet t a.1).face a.2.rev).vertex k = ι (r.vertex k) := fun k => by
    rw [TriangulationB.Simplex.vertex_face]
    exact vertex_of_face_eq t hι h k
  rw [stdSimplex.map_coe, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_congr (Finset.filter_congr fun k _ => by simp [hv, hι.injective.eq_iff])
    fun _ _ => rfl

/-- The collar over the centre of the triangle starts at the centre of the free face. -/
theorem collar_triangleLine_zero :
    c (halfLineMk 0, triangleLine r 0) =
      facePoint t.toTriangulation (orbifoldTet t a.1) a.2.rev := by
  obtain ⟨h1, h2⟩ :=
    (eventually_cellCoord_triangleLine (orbifoldTet t a.1) a.2.rev).self_of_nhds
  rw [collar_triangleLine t hι happly h, ← cellPoint_cellCoord h1, h2, zero_smul, add_zero]
  rfl

/-- The vector of the dual marked point is carried to the step along the free face. -/
theorem mfderiv_collar_triangleLine
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) :
    (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => c (halfLineMk 0, y)) (triangleLine r 0)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (triangleLine r) 0 (1 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))) =
      cellFrame t.toTriangulation (orbifoldTet t a.1) (faceCentre a.2.rev)
        (faceStep a.2.rev) := by
  have hl : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (triangleLine r) 0 := by
    by_contra hn
    exact mfderiv_triangleLine_ne_zero σ.isOfClass r
      (by rw [mfderiv_zero_of_not_mdifferentiableAt hn]; rfl)
  have hincl : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (fun y => c (halfLineMk 0, y))
      (triangleLine r 0) :=
    (hc.mdifferentiable (by simp) _).comp _ (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have e := mfderiv_comp (0 : ℝ) hincl hl
  rw [show (fun y => c (halfLineMk 0, y)) ∘ triangleLine r =
      triangleLine ((orbifoldTet t a.1).face a.2.rev) from
    funext (collar_triangleLine t hι happly h),
    (hasMFDerivAt_triangleLine t.isOfClass (orbifoldTet t a.1) a.2.rev).mfderiv] at e
  exact ((one_smul ℝ _).symm.trans (DFunLike.congr_fun e (1 : ℝ))).symm

end End

/-- A choice of germs at all faces of a triangulated bordism for the dual graph. -/
structure IsDualGerms (P : Fin (orbifoldSystem t).card × Fin 4 → ℝ →
    TangentBundle (𝓡∂ (2 + 1)) W.carrier) : Prop where
  /-- They are germs. -/
  isGerm : ∀ a, ∃ δ, IsGerm t.toTriangulation (orbifoldTet t a.1) a.2.rev (P a) δ
  /-- At glued faces they join smoothly. -/
  joined : ∀ a b, (orbifoldSystem t).mate a = some b → (orbifoldSystem t).outgoing a = true →
    P a 0 = P b 0 ∧ ∃ r > 0, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞
      (fun u => if u ≤ 0 then P a (-u) else P b u) (Icc (-r) r)
  /-- At the ends they are segments of the collars over the dual marked points. -/
  free : ∀ a, (orbifoldSystem t).mate a = none →
    (∃ r : τ.toTriangulation.Simplex 2,
      ((orbifoldTet t a.1).face a.2.rev).1 = r.1.image t.inVertex ∧
      P a = CGP.collarFlow W.inCollar (triangleLine r 0)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (triangleLine r) 0 (1 : ℝ))) ∨
    ∃ r : τ'.toTriangulation.Simplex 2,
      ((orbifoldTet t a.1).face a.2.rev).1 = r.1.image t.outVertex ∧
      P a = CGP.collarFlow W.outCollar (triangleLine r 0)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (triangleLine r) 0 (1 : ℝ))

/-- A point of the incoming collar on the boundary is at its foot. -/
theorem inCollar_mem_boundary {q : EuclideanHalfSpace 1 × X.carrier}
    (hq : W.inCollar q ∈ (𝓡∂ (2 + 1)).boundary W.carrier) : q.1.1 0 = 0 := by
  rcases W.boundary_eq.le hq with ⟨z, hz, e⟩ | ⟨z, -, e⟩
  · rw [← W.injective_inCollar e]
    exact hz
  · exact absurd ⟨z, e⟩ (disjoint_left.1 W.disjoint_range (mem_range_self _))

/-- A point of the outgoing collar on the boundary is at its foot. -/
theorem outCollar_mem_boundary {q : EuclideanHalfSpace 1 × Y.carrier}
    (hq : W.outCollar q ∈ (𝓡∂ (2 + 1)).boundary W.carrier) : q.1.1 0 = 0 := by
  rcases W.boundary_eq.le hq with ⟨z, -, e⟩ | ⟨z, hz, e⟩
  · exact absurd (mem_range_self q) (disjoint_left.1 W.disjoint_range ⟨z, e⟩)
  · rw [← W.injective_outCollar e]
    exact hz

/-- **Germs at all faces** exist. -/
theorem exists_isDualGerms : ∃ P, IsDualGerms t P := by
  classical
  have hfree : ∀ a, (orbifoldSystem t).mate a = none → ∃ p : ℝ → TangentBundle (𝓡∂ (2 + 1)) W.carrier,
      (∃ δ, IsGerm t.toTriangulation (orbifoldTet t a.1) a.2.rev p δ) ∧
      ((∃ r : τ.toTriangulation.Simplex 2,
        ((orbifoldTet t a.1).face a.2.rev).1 = r.1.image t.inVertex ∧
        p = CGP.collarFlow W.inCollar (triangleLine r 0)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (triangleLine r) 0 (1 : ℝ))) ∨
      ∃ r : τ'.toTriangulation.Simplex 2,
        ((orbifoldTet t a.1).face a.2.rev).1 = r.1.image t.outVertex ∧
        p = CGP.collarFlow W.outCollar (triangleLine r 0)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (triangleLine r) 0 (1 : ℝ))) := fun a ha => by
    rcases exists_end_triangle t ha with ⟨r, hr⟩ | ⟨r, hr⟩
    · have happly := fun y y' h =>
        t.inVertex_apply y y' _ (halfLineCoord_mk_of_nonneg le_rfl) h
      exact ⟨_, exists_isGerm_collar t.isOfClass W.isLocalDiffeomorph_inCollar
        (fun q => inCollar_mem_boundary) (partner_of_mate_eq_none t ha)
        (collar_triangleLine_zero t t.strictMono_inVertex happly hr)
        (mfderiv_collar_triangleLine t t.strictMono_inVertex happly hr
          W.isLocalDiffeomorph_inCollar), Or.inl ⟨r, hr, rfl⟩⟩
    · have happly := fun y y' h =>
        t.outVertex_apply y y' _ (halfLineCoord_mk_of_nonneg le_rfl) h
      exact ⟨_, exists_isGerm_collar t.isOfClass W.isLocalDiffeomorph_outCollar
        (fun q => outCollar_mem_boundary) (partner_of_mate_eq_none t ha)
        (collar_triangleLine_zero t t.strictMono_outVertex happly hr)
        (mfderiv_collar_triangleLine t t.strictMono_outVertex happly hr
          W.isLocalDiffeomorph_outCollar), Or.inr ⟨r, hr, rfl⟩⟩
  choose pF hpF hpE using hfree
  choose Z r hZ hZa hZb using fun a b (h : (orbifoldSystem t).mate a = some b) =>
    exists_isGerm_pair t.isOfClass (partner_of_mate t h)
  let P : Fin (orbifoldSystem t).card × Fin 4 → ℝ → TangentBundle (𝓡∂ (2 + 1)) W.carrier :=
    fun a => if h : (orbifoldSystem t).mate a = none then pF a h else
      let hb := (Option.ne_none_iff_exists'.1 h).choose_spec
      if (orbifoldSystem t).outgoing a = true then fun u => Z a _ hb (-u)
      else Z _ a ((orbifoldSystem t).mate_symm _ _ hb)
  have hout : ∀ a b (hm : (orbifoldSystem t).mate a = some b),
      (orbifoldSystem t).outgoing a = true → P a = (fun u => Z a b hm (-u)) := fun a b hm ho => by
    have hn : (orbifoldSystem t).mate a ≠ none := by rw [hm]; exact Option.some_ne_none b
    have hc := (Option.ne_none_iff_exists'.1 hn).choose_spec
    have e : (Option.ne_none_iff_exists'.1 hn).choose = b := Option.some.inj (hc.symm.trans hm)
    simp only [P, dif_neg hn, if_pos ho]
    congr! 2
  have hinc : ∀ a b (hm : (orbifoldSystem t).mate a = some b),
      (orbifoldSystem t).outgoing a = true → P b = Z a b hm := fun a b hm ho => by
    have hm' := (orbifoldSystem t).mate_symm _ _ hm
    have hn : (orbifoldSystem t).mate b ≠ none := by rw [hm']; exact Option.some_ne_none a
    have hb : ¬(orbifoldSystem t).outgoing b = true := by
      have := (orbifoldSystem t).outgoing_mate hm
      simp_all
    have hc := (Option.ne_none_iff_exists'.1 hn).choose_spec
    have e : (Option.ne_none_iff_exists'.1 hn).choose = a := Option.some.inj (hc.symm.trans hm')
    simp only [P, dif_neg hn, if_neg hb]
    congr! 1
  refine ⟨P, fun a => ?_, fun a b hm ho => ?_, fun a ha => ?_⟩
  · cases hm : (orbifoldSystem t).mate a with
    | none =>
      simp only [P, dif_pos hm]
      exact hpF a hm
    | some b =>
      cases ho : (orbifoldSystem t).outgoing a
      · have hm' := (orbifoldSystem t).mate_symm _ _ hm
        have hb : (orbifoldSystem t).outgoing b = true := by
          have := (orbifoldSystem t).outgoing_mate hm
          simp_all
        exact ⟨_, hinc b a hm' hb ▸ hZb b a hm'⟩
      · exact ⟨_, hout a b hm ho ▸ hZa a b hm⟩
  · rw [hout a b hm ho, hinc a b hm ho]
    refine ⟨by simp, r a b hm, (hZa a b hm).pos, (hZ a b hm).congr fun u _ => ?_⟩
    split_ifs
    · simp
    · rfl
  · simp only [P, dif_pos ha]
    exact hpE a ha

end FieldTheoryResults.Orbifold.Dual

end
