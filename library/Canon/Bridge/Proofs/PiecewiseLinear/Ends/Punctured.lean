/-
A locally finite triangulation of a finite polyhedron without some of its vertices.
-/
import Canon.Topology.PiecewiseLinear.LocallyFinite
import Canon.Topology.ThreeManifold.Moise.Proofs.LocallyFiniteSubdivision
import Canon.Other.Proofs.Lemmas.Manifold.PL.Glue
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.LocallyFinite

/-!
# Finite polyhedra without some vertices

The edges at some vertices of a finite complex are halved again and again, which changes no face
away from these vertices.  The faces away from the vertices met on the way make up a locally
finite complex on the complement of the vertices, whose weak topology is that of the complement.
A piecewise linear bijection of such complexes is piecewise affine in both directions.

## Main results

* `Canon.Ends.exists_triangulation_off`: the triangulation of the complement of the vertices.
* `Canon.Ends.exists_piecewiseAffine_bijection`: piecewise linear bijections as piecewise affine
  maps of the ambient spaces.
-/

noncomputable section

open Set Filter Geometry Geometry.SimplicialComplex Metric
open scoped Topology

namespace Canon.Ends

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {K K' K'' : SimplicialComplex ℝ E} {V : Finset E} {R : ℝ}

section Refinement

/-- `K'` is a finite subdivision of `K` with all points of `V` as vertices and with all faces
of `K` that avoid `V`. -/
structure IsRefinementOff (V : Finset E) (K K' : SimplicialComplex ℝ E) : Prop where
  /-- There are finitely many faces. -/
  finite : K'.faces.Finite
  /-- The points of `V` are vertices. -/
  vertex : ∀ v ∈ V, {v} ∈ K'.faces
  /-- The space is the same. -/
  space_eq : K'.space = K.space
  /-- Every face lies in a face of the first complex. -/
  exists_face : ∀ σ ∈ K'.faces, ∃ t ∈ K.faces,
    convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (t : Set E)
  /-- The faces away from `V` are kept. -/
  mem_faces : ∀ t ∈ K.faces, Disjoint t V → t ∈ K'.faces

/-- A finite complex with the given vertices refines itself. -/
theorem IsRefinementOff.refl (hK : K.faces.Finite) (hV : ∀ v ∈ V, {v} ∈ K.faces) :
    IsRefinementOff V K K :=
  ⟨hK, hV, rfl, fun σ hσ ↦ ⟨σ, hσ, subset_rfl⟩, fun _ h _ ↦ h⟩

/-- Refinements compose. -/
theorem IsRefinementOff.trans (h : IsRefinementOff V K K') (h' : IsRefinementOff V K' K'') :
    IsRefinementOff V K K'' := by
  refine ⟨h'.finite, h'.vertex, h'.space_eq.trans h.space_eq, fun σ hσ ↦ ?_,
    fun t ht hd ↦ h'.mem_faces t (h.mem_faces t ht hd) hd⟩
  obtain ⟨τ, hτ, hστ⟩ := h'.exists_face σ hσ
  exact (h.exists_face τ hτ).imp fun t ht ↦ ⟨ht.1, hστ.trans ht.2⟩

/-- The midpoint of an edge is none of the vertices in `V`. -/
theorem lineMap_notMem [DecidableEq E] (hV : ∀ v ∈ V, {v} ∈ K.faces) {a b : E} (hab : a ≠ b)
    (h : {a, b} ∈ K.faces) : AffineMap.lineMap a b (2⁻¹ : ℝ) ∉ V := fun hc ↦ by
  have hseg : AffineMap.lineMap a b (2⁻¹ : ℝ) ∈ convexHull ℝ (({a, b} : Finset E) : Set E) := by
    rw [Finset.coe_pair, convexHull_pair, segment_eq_image_lineMap]
    exact ⟨2⁻¹, ⟨by norm_num, by norm_num⟩, rfl⟩
  rcases Finset.mem_insert.1 (mem_of_singleton_mem_faces (hV _ hc) h hseg) with he | he
  · exact (AffineMap.lineMap_eq_left_iff.1 he).elim hab (by norm_num)
  · exact (AffineMap.lineMap_eq_right_iff.1 (Finset.mem_singleton.1 he)).elim hab (by norm_num)

/-- Edges at the vertices are halved until none is bad, if the new vertices make no bad edge. -/
theorem exists_refinement_of_step [DecidableEq E] (hK : K.faces.Finite)
    (hV : ∀ v ∈ V, {v} ∈ K.faces) (bad : E → E → Prop) (hbad : ∀ a b, bad a b → a ∈ V ∧ a ≠ b)
    (Q : SimplicialComplex ℝ E → Prop) (hQ : Q K)
    (hnew : ∀ (L : SimplicialComplex ℝ E) (a b : E) (hab : a ≠ b) (h0 : (0 : ℝ) < 2⁻¹)
      (h1 : (2⁻¹ : ℝ) < 1), Q L → a ∈ V → AffineMap.lineMap a b (2⁻¹ : ℝ) ∉ V →
        {a, b} ∈ L.faces → bad a b → Q (L.splitEdge hab h0 h1) ∧
        ∀ σ ∈ (L.splitEdge hab h0 h1).faces, ∀ x ∈ σ, ∀ y ∈ σ, bad x y →
          x ≠ AffineMap.lineMap a b (2⁻¹ : ℝ) ∧ y ≠ AffineMap.lineMap a b (2⁻¹ : ℝ)) :
    ∃ K', IsRefinementOff V K K' ∧ Q K' ∧ ∀ σ ∈ K'.faces, ∀ x ∈ σ, ∀ y ∈ σ, ¬ bad x y := by
  let B : SimplicialComplex ℝ E → Set (E × E) := fun L ↦
    {p | ∃ σ ∈ L.faces, p.1 ∈ σ ∧ p.2 ∈ σ ∧ bad p.1 p.2}
  obtain ⟨n, hn⟩ : ∃ n, (B K).ncard = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing K with
  | _ n ih =>
    rcases (B K).eq_empty_or_nonempty with hB | ⟨⟨a, b⟩, s₀, hs₀, ha, hb, hab'⟩
    · exact ⟨K, .refl hK hV, hQ, fun σ hσ x hx y hy h ↦
        (hB.subset (show (x, y) ∈ B K from ⟨σ, hσ, hx, hy, h⟩)).elim⟩
    obtain ⟨haV, hab⟩ := hbad a b hab'
    dsimp only at ha hb hab'
    have habK : ({a, b} : Finset E) ∈ K.faces :=
      K.down_closed hs₀ (by simp [Finset.insert_subset_iff, ha, hb])
        (Finset.insert_nonempty _ _)
    have h0 : (0 : ℝ) < 2⁻¹ := by norm_num
    have h1 : (2⁻¹ : ℝ) < 1 := by norm_num
    obtain ⟨hQ', hne⟩ := hnew K a b hab h0 h1 hQ haV (lineMap_notMem hV hab habK) habK hab'
    have hR : IsRefinementOff V K (K.splitEdge hab h0 h1) :=
      ⟨finite_faces_splitEdge hK hab h0 h1,
        fun v hv ↦ singleton_mem_faces_splitEdge hab h0 h1 (hV v hv),
        space_splitEdge hab h0 h1,
        fun σ hσ ↦ exists_convexHull_subset_of_mem_faces_splitEdge hab h0 h1 hσ,
        fun t ht hd ↦ mem_faces_splitEdge_of_not_subset hab h0 h1 ht fun h ↦
          Finset.disjoint_left.1 hd (h (Finset.mem_insert_self a _)) haV⟩
    have hsub : B (K.splitEdge hab h0 h1) ⊆ B K \ {(a, b)} := by
      rintro ⟨x, y⟩ ⟨σ, hσ, hx, hy, hxy⟩
      obtain ⟨hxc, hyc⟩ := hne σ hσ x hx y hy hxy
      obtain ⟨s, hs, t, hts, hnot, hcase⟩ := exists_of_mem_faces_splitEdge hab h0 h1 hσ
      obtain ⟨hxt, hyt⟩ : x ∈ t ∧ y ∈ t := by
        rcases hcase with rfl | ⟨rfl, -, -⟩
        · exact ⟨hx, hy⟩
        · exact ⟨(Finset.mem_insert.1 hx).resolve_left hxc,
            (Finset.mem_insert.1 hy).resolve_left hyc⟩
      refine ⟨⟨s, hs, hts hxt, hts hyt, hxy⟩, fun h ↦ ?_⟩
      rw [Set.mem_singleton_iff, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hnot (by simp [Finset.insert_subset_iff, hxt, hyt])
    have hfin : (B K).Finite :=
      (hK.biUnion fun σ _ ↦ σ.finite_toSet.prod σ.finite_toSet).subset
        fun p ⟨σ, hσ, hp, hp', _⟩ ↦ mem_biUnion hσ ⟨hp, hp'⟩
    have hlt : (B (K.splitEdge hab h0 h1)).ncard < n := hn ▸ Set.ncard_lt_ncard
      ((Set.ssubset_iff_of_subset (hsub.trans Set.sdiff_subset)).2
        ⟨(a, b), ⟨s₀, hs₀, ha, hb, hab'⟩, fun h ↦ (hsub h).2 rfl⟩) hfin
    obtain ⟨K', hK', hQK', hgood⟩ := ih _ hlt hR.finite hR.vertex hQ' rfl
    exact ⟨K', hR.trans hK', hQK', hgood⟩

/-- No face has two vertices in `V`, and each edge at a vertex in `V` has length at most `R`. -/
def IsShort (V : Finset E) (K : SimplicialComplex ℝ E) (R : ℝ) : Prop :=
  ∀ σ ∈ K.faces, ∀ x ∈ σ, ∀ y ∈ σ, x ∈ V → (y ∈ V → x = y) ∧ dist x y ≤ R

/-- Some refinement has no face with two vertices in `V`. -/
theorem exists_isShort (hK : K.faces.Finite) (hV : ∀ v ∈ V, {v} ∈ K.faces) :
    ∃ K' R, IsRefinementOff V K K' ∧ IsShort V K' R := by
  classical
  obtain ⟨K', hK', -, hgood⟩ := exists_refinement_of_step hK hV
    (fun a b ↦ a ∈ V ∧ b ∈ V ∧ a ≠ b) (fun _ _ h ↦ ⟨h.1, h.2.2⟩) (fun _ ↦ True) trivial
    fun L a b hab h0 h1 _ _ hc _ _ ↦ ⟨trivial, fun σ _ x _ y _ h ↦
      ⟨fun he ↦ hc (he ▸ h.1), fun he ↦ hc (he ▸ h.2.1)⟩⟩
  obtain ⟨R, hR⟩ := isBounded_iff.1
    (hK'.finite.biUnion fun σ _ ↦ σ.finite_toSet).isBounded
  refine ⟨K', R, hK', fun σ hσ x hx y hy hxV ↦ ⟨fun hyV ↦ ?_,
    hR (mem_biUnion hσ hx) (mem_biUnion hσ hy)⟩⟩
  by_contra hne
  exact hgood σ hσ x hx y hy ⟨hxV, hyV, hne⟩

/-- Some refinement halves the edges at the vertices in `V`. -/
theorem IsShort.exists_half (h : IsShort V K R) (hR : 0 ≤ R) (hK : K.faces.Finite)
    (hV : ∀ v ∈ V, {v} ∈ K.faces) :
    ∃ K', IsRefinementOff V K K' ∧ IsShort V K' (R / 2) := by
  classical
  obtain ⟨K', hK', hQ, hgood⟩ := exists_refinement_of_step hK hV
    (fun a b ↦ a ∈ V ∧ R / 2 < dist a b)
    (fun a b h ↦ ⟨h.1, fun he ↦ by rw [he, dist_self] at h; linarith [h.2]⟩)
    (fun L ↦ IsShort V L R) h fun L a b hab h0 h1 hL haV hc habL _ ↦ by
      set c := AffineMap.lineMap a b (2⁻¹ : ℝ) with hcdef
      have key : ∀ σ ∈ (L.splitEdge hab h0 h1).faces, ∀ x ∈ σ, ∀ y ∈ σ, x ∈ V →
          (y ∈ V → x = y) ∧ dist x y ≤ R ∧ (y = c → dist x y ≤ R / 2) := by
        intro σ hσ x hx y hy hxV
        obtain ⟨s, hs, t, hts, -, hcase⟩ := exists_of_mem_faces_splitEdge hab h0 h1 hσ
        have hxt : x ∈ t := by
          rcases hcase with rfl | ⟨rfl, -, -⟩
          · exact hx
          · exact (Finset.mem_insert.1 hx).resolve_left fun he ↦ hc (hcdef ▸ he ▸ hxV)
        have hdist : y = c → σ = insert c t → dist x y ≤ R / 2 := by
          rintro rfl he
          rcases hcase with rfl | ⟨-, has, -⟩
          · -- the new vertex is no vertex of a face of the old complex
            have hct : c ∈ σ := hy
            have hcs : c ∈ s := hts hct
            have hseg : c ∈ convexHull ℝ (({a, b} : Finset E) : Set E) := by
              rw [Finset.coe_pair, convexHull_pair, segment_eq_image_lineMap]
              exact ⟨2⁻¹, ⟨h0.le, h1.le⟩, rfl⟩
            rcases Finset.mem_insert.1 (mem_of_singleton_mem_faces (L.down_closed hs
              (Finset.singleton_subset_iff.2 hcs) (Finset.singleton_nonempty c)) habL hseg)
              with he | he
            · exact absurd ((AffineMap.lineMap_eq_left_iff.1 he).resolve_left hab) (by norm_num)
            · exact absurd ((AffineMap.lineMap_eq_right_iff.1
                (Finset.mem_singleton.1 he)).resolve_left hab) (by norm_num)
          · have hxa : x = a := (hL s hs x (hts hxt) a has hxV).1 haV
            subst hxa
            rw [hcdef, dist_left_lineMap, Real.norm_of_nonneg h0.le]
            have := (hL {x, b} habL x (Finset.mem_insert_self _ _) b
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) haV).2
            linarith
        by_cases hyt : y ∈ t
        · obtain ⟨h₁, h₂⟩ := hL s hs x (hts hxt) y (hts hyt) hxV
          refine ⟨h₁, h₂, fun hyc ↦ hdist hyc ?_⟩
          rcases hcase with rfl | ⟨he, -, -⟩
          · exact (Finset.insert_eq_of_mem (hyc ▸ hy)).symm
          · exact he
        · rcases hcase with rfl | ⟨rfl, -, -⟩
          · exact absurd hy hyt
          · have hyc : y = c := (Finset.mem_insert.1 hy).resolve_right hyt
            refine ⟨fun hyV ↦ absurd (hyc ▸ hyV) hc, ?_, fun _ ↦ hdist hyc rfl⟩
            linarith [hdist hyc rfl]
      exact ⟨fun σ hσ x hx y hy hxV ↦ ⟨(key σ hσ x hx y hy hxV).1, (key σ hσ x hx y hy hxV).2.1⟩,
        fun σ hσ x hx y hy hxy ↦ ⟨fun he ↦ hc (he ▸ hxy.1),
          fun he ↦ ((key σ hσ x hx y hy hxy.1).2.2 he).not_gt hxy.2⟩⟩
  exact ⟨K', hK', fun σ hσ x hx y hy hxV ↦ ⟨(hQ σ hσ x hx y hy hxV).1,
    not_lt.1 fun hlt ↦ hgood σ hσ x hx y hy ⟨hxV, hlt⟩⟩⟩

/-- A sequence of refinements shrinks the faces at the vertices in `V` to these vertices. -/
theorem exists_shrinking (hK : K.faces.Finite) (hV : ∀ v ∈ V, {v} ∈ K.faces) :
    ∃ L : ℕ → SimplicialComplex ℝ E, IsRefinementOff V K (L 0) ∧
      (∀ n m, n ≤ m → IsRefinementOff V (L n) (L m)) ∧
      ∀ ρ : ℝ, 0 < ρ → ∃ n, IsShort V (L n) ρ := by
  obtain ⟨K₁, R, hK₁, hshort⟩ := exists_isShort hK hV
  set R₀ := max R 0 with hR₀
  have hshort₀ : IsShort V K₁ R₀ := fun σ hσ x hx y hy hxV ↦
    ⟨(hshort σ hσ x hx y hy hxV).1, (hshort σ hσ x hx y hy hxV).2.trans (le_max_left _ _)⟩
  have step : ∀ n : ℕ, ∀ L : {L // IsRefinementOff V K L ∧ IsShort V L (R₀ / 2 ^ n)},
      ∃ L' : {L' // IsRefinementOff V K L' ∧ IsShort V L' (R₀ / 2 ^ (n + 1))},
        IsRefinementOff V L.1 L'.1 := fun n L ↦ by
    obtain ⟨L', hL', hs⟩ := L.2.2.exists_half (div_nonneg (le_max_right _ _) (by positivity))
      L.2.1.finite L.2.1.vertex
    exact ⟨⟨L', L.2.1.trans hL', by rwa [pow_succ, ← div_div]⟩, hL'⟩
  choose next hnext using step
  let L : ∀ n, {L // IsRefinementOff V K L ∧ IsShort V L (R₀ / 2 ^ n)} := fun n ↦
    Nat.rec ⟨K₁, hK₁, by rwa [pow_zero, div_one]⟩ (fun n L ↦ next n L) n
  refine ⟨fun n ↦ (L n).1, (L 0).2.1, fun n m hnm ↦ ?_, fun ρ hρ ↦ ?_⟩
  · induction m, hnm using Nat.le_induction with
    | base => exact .refl (L n).2.1.finite (L n).2.1.vertex
    | succ m _ ih => exact ih.trans (hnext m (L m))
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R₀ / ρ) (one_lt_two (α := ℝ))
    refine ⟨n, fun σ hσ x hx y hy hxV ↦ ⟨((L n).2.2 σ hσ x hx y hy hxV).1,
      ((L n).2.2 σ hσ x hx y hy hxV).2.trans ?_⟩⟩
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hρ] at hn
    linarith

/-- A face at a vertex in `V` lies within the bound around it. -/
theorem IsShort.dist_le (h : IsShort V K R) {t : Finset E} (ht : t ∈ K.faces) {v x : E}
    (hv : v ∈ t) (hvV : v ∈ V) (hx : x ∈ convexHull ℝ (t : Set E)) : dist x v ≤ R :=
  mem_closedBall.1 (convexHull_min (fun y hy ↦ mem_closedBall'.2 (h t ht v hv y hy hvV).2)
    (convex_closedBall v R) hx)

end Refinement

/-- A finite polyhedron without some vertices is triangulated by a locally finite complex of
the same space, each of whose faces lies in a face. -/
theorem exists_triangulation_off (hK : K.faces.Finite) (hV : ∀ v ∈ V, {v} ∈ K.faces) :
    ∃ T : SpaceTriangulation ↥(K.space \ (V : Set E)) E,
      (∀ x, (T.homeo x : E) = x.1) ∧ T.complex.space = K.space \ V ∧
      T.complex.faces.Countable ∧
      (∀ σ ∈ T.complex.faces, ∃ t ∈ K.faces,
        convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (t : Set E)) ∧
      ∀ x ∈ T.complex.space, ∃ U ∈ 𝓝 x,
        {σ ∈ T.complex.faces | (convexHull ℝ (σ : Set E) ∩ U).Nonempty}.Finite := by
  classical
  obtain ⟨L, hL₀, hL, hshrink⟩ := exists_shrinking hK hV
  have hLK : ∀ n, IsRefinementOff V K (L n) := fun n ↦ hL₀.trans (hL 0 n n.zero_le)
  have hmono : ∀ n m, n ≤ m → ∀ σ ∈ (L n).faces, Disjoint σ V → σ ∈ (L m).faces :=
    fun n m h ↦ (hL n m h).mem_faces
  let T : SimplicialComplex ℝ E :=
    { faces := {σ | Disjoint σ V ∧ ∃ n, σ ∈ (L n).faces}
      isRelLowerSet_faces := fun σ ⟨hd, n, hn⟩ ↦ ⟨(L n).nonempty_of_mem_faces hn,
        fun τ hτ hne ↦ ⟨Finset.disjoint_of_subset_left hτ hd, n, (L n).down_closed hn hτ hne⟩⟩
      indep := fun ⟨_, n, hn⟩ ↦ (L n).indep hn
      inter_subset_convexHull := fun ⟨hd, n, hn⟩ ⟨hd', m, hm⟩ ↦
        (L (max n m)).inter_subset_convexHull (hmono n _ (le_max_left _ _) _ hn hd)
          (hmono m _ (le_max_right _ _) _ hm hd') }
  -- near a point outside `V` only the faces of one stage are met
  have key : ∀ x ∈ K.space \ (V : Set E), ∃ n, ∃ U ∈ 𝓝 x,
      (∀ t ∈ (L n).faces, (convexHull ℝ (t : Set E) ∩ U).Nonempty → t ∈ T.faces) ∧
      {σ ∈ T.faces | (convexHull ℝ (σ : Set E) ∩ U).Nonempty}.Finite := fun x hx ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
      (V.finite_toSet.isClosed.isOpen_compl.mem_nhds hx.2)
    obtain ⟨n, hn⟩ := hshrink (r / 4) (by linarith)
    have hfree : ∀ t ∈ (L n).faces, (convexHull ℝ (t : Set E) ∩ ball x (r / 2)).Nonempty →
        t ∈ T.faces := fun t ht ⟨z, hzt, hzU⟩ ↦
      ⟨Finset.disjoint_left.2 fun v hv hvV ↦ hball (mem_ball.2 (by
        linarith [hn.dist_le ht hv hvV hzt, mem_ball.1 hzU, dist_triangle_left v x z]))
        hvV, n, ht⟩
    refine ⟨n, ball x (r / 2), ball_mem_nhds x (by linarith), hfree,
      ((hLK n).finite.biUnion fun t _ ↦ t.powerset.finite_toSet).subset ?_⟩
    rintro σ ⟨⟨hd, m, hm⟩, z, hzσ, hzU⟩
    simp only [mem_iUnion₂, Finset.mem_coe, Finset.mem_powerset]
    rcases le_total m n with hmn | hnm
    · exact ⟨σ, hmono m n hmn σ hm hd, subset_rfl⟩
    · obtain ⟨t, ht, hσt⟩ := (hL n m hnm).exists_face σ hm
      exact ⟨t, ht, subset_of_convexHull_subset hm
        (hmono n m hnm t ht (hfree t ht ⟨z, hσt hzσ, hzU⟩).1) hσt⟩
  have hspace : T.space = K.space \ V := by
    ext x
    rw [mem_space_iff]
    constructor
    · rintro ⟨σ, ⟨hd, n, hn⟩, hx⟩
      exact ⟨(hLK n).space_eq ▸ (L n).convexHull_subset_space hn hx, fun hxV ↦
        Finset.disjoint_left.1 hd
          (mem_of_singleton_mem_faces ((hLK n).vertex x hxV) hn hx) hxV⟩
    · intro hx
      obtain ⟨n, U, hU, hfree, -⟩ := key x hx
      obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 ((hLK n).space_eq ▸ hx.1 : x ∈ (L n).space)
      exact ⟨t, hfree t ht ⟨x, hxt, mem_of_mem_nhds hU⟩, hxt⟩
  let e : ↥(K.space \ (V : Set E)) → T.Polyhedron := fun x ↦ ⟨x.1, hspace.symm ▸ x.2⟩
  have he : Continuous e := by
    refine LocallyFinite.continuous
      (f := fun σ : T.faces ↦ (Subtype.val : ↥(K.space \ (V : Set E)) → E) ⁻¹'
        convexHull ℝ (σ.1 : Set E)) (fun x ↦ ?_) ?_
      (fun σ ↦ (σ.1.finite_toSet.isClosed_convexHull ℝ).preimage continuous_subtype_val) fun σ ↦ ?_
    · obtain ⟨n, U, hU, -, hfin⟩ := key x.1 x.2
      refine ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt.preimage_mem_nhds hU,
        (hfin.preimage Subtype.val_injective.injOn).subset ?_⟩
      rintro σ ⟨y, hy, hyU⟩
      exact ⟨σ.2, y.1, hy, hyU⟩
    · exact eq_univ_of_forall fun x ↦ mem_iUnion.2 (by
        obtain ⟨σ, hσ, hx⟩ := mem_space_iff.1 (hspace.symm ▸ x.2 : x.1 ∈ T.space)
        exact ⟨⟨σ, hσ⟩, hx⟩)
    · rw [continuousOn_iff_continuous_domRestrict]
      have h₁ : Continuous fun z : convexHull ℝ (σ.1 : Set E) ↦
          e ⟨z.1, hspace ▸ T.convexHull_subset_space σ.2 z.2⟩ :=
        continuous_iSup_rng (i := σ) continuous_coinduced_rng
      exact h₁.comp (show Continuous fun y : ↥((Subtype.val : ↥(K.space \ (V : Set E)) → E) ⁻¹'
        convexHull ℝ (σ.1 : Set E)) ↦ (⟨y.1.1, y.2⟩ : convexHull ℝ (σ.1 : Set E)) from
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  exact ⟨⟨T,
    { toFun := fun x ↦ ⟨x.1, hspace ▸ x.2⟩
      invFun := e
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_iSup_dom.2 fun σ ↦ continuous_coinduced_dom.2
        (continuous_subtype_val.subtype_mk _)
      continuous_invFun := he }⟩, fun _ ↦ rfl, hspace,
    ((countable_iUnion fun n ↦ (hLK n).finite.countable).mono fun σ hσ ↦
      mem_iUnion.2 hσ.2), fun σ ⟨_, n, hn⟩ ↦ (hLK n).exists_face σ hn,
    fun x hx ↦ (key x (hspace ▸ hx : x ∈ K.space \ (V : Set E))).elim fun _ h ↦
      h.imp fun _ h ↦ ⟨h.1, h.2.2⟩⟩

/-- A piecewise linear map on a complex met locally by finitely many faces is piecewise affine. -/
theorem exists_isPiecewiseAffineOn_of_isPiecewiseLinear [FiniteDimensional ℝ E]
    {T : SimplicialComplex ℝ E} {S : SimplicialComplex ℝ F}
    (hT : ∀ x ∈ T.space, ∃ U ∈ 𝓝 x,
      {σ ∈ T.faces | (convexHull ℝ (σ : Set E) ∩ U).Nonempty}.Finite)
    {f : T.space → S.space} (hf : T.IsPiecewiseLinear S f) :
    ∃ g : E → F, (∀ x : T.space, g x = f x) ∧ IsPiecewiseAffineOn g T.space := by
  classical
  obtain ⟨T', hspace, hsimp, hfin, hlin⟩ := hf
  set g : E → F := fun x ↦ if h : x ∈ T.space then (f ⟨x, h⟩ : F) else 0
  refine ⟨g, fun x ↦ dif_pos x.2, isPiecewiseAffineOn_of_locally fun x hx ↦ ?_⟩
  obtain ⟨U, hU, hfinU⟩ := hT x hx
  have hG : {σ ∈ T'.faces | (convexHull ℝ (σ : Set E) ∩ U).Nonempty}.Finite := by
    refine (hfinU.biUnion fun t ht ↦ hfin t ht.1).subset ?_
    rintro σ ⟨hσ, z, hzσ, hzU⟩
    obtain ⟨t, ht, a, ha⟩ := hsimp σ hσ
    have hσt : convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (t : Set E) := fun y hy ↦ by
      obtain ⟨h₁, h₂⟩ := ha ⟨y, T'.convexHull_subset_space hσ hy⟩ hy
      have h₃ : y = a y := h₁
      exact h₃ ▸ h₂
    exact mem_iUnion₂.2 ⟨t, ⟨ht, z, hσt hzσ, hzU⟩, hσ, hσt⟩
  obtain ⟨v, hvU, hv, hxv⟩ := _root_.mem_nhds_iff.1 hU
  refine ⟨v, hv, hxv, ?_⟩
  have := hG.to_subtype
  refine isPiecewiseAffineOn_of_finite_cover
    (s := fun σ : {σ ∈ T'.faces | (convexHull ℝ (σ : Set E) ∩ U).Nonempty} ↦
      convexHull ℝ (σ.1 : Set E))
    (fun σ ↦ σ.1.finite_toSet.isClosed_convexHull ℝ) (fun y hy ↦ ?_) fun σ ↦ ?_
  · obtain ⟨σ, hσ, hyσ⟩ := mem_space_iff.1 (hspace.symm ▸ hy.1 : y ∈ T'.space)
    exact mem_iUnion.2 ⟨⟨σ, hσ, y, hyσ, hvU hy.2⟩, hyσ⟩
  · obtain ⟨t, -, a, ha⟩ := hlin σ.1 σ.2.1
    refine (isPiecewiseAffineOn_continuousAffineMap
      (⟨a, a.continuous_of_finiteDimensional⟩ : E →ᴬ[ℝ] F) _).congr fun y hy ↦ ?_
    have h := (ha ⟨y, T'.convexHull_subset_space σ.2.1 hy.2⟩ hy.2).1
    show g y = a y
    rw [← h, show g y = _ from dif_pos hy.1.1]
    rfl

/-- A piecewise linear homeomorphism of complexes met locally by finitely many faces is a
bijection, piecewise affine in both directions. -/
theorem exists_piecewiseAffine_bijection [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {T : SimplicialComplex ℝ E} {S : SimplicialComplex ℝ F}
    (hT : ∀ x ∈ T.space, ∃ U ∈ 𝓝 x,
      {σ ∈ T.faces | (convexHull ℝ (σ : Set E) ∩ U).Nonempty}.Finite)
    (hS : ∀ x ∈ S.space, ∃ U ∈ 𝓝 x,
      {σ ∈ S.faces | (convexHull ℝ (σ : Set F) ∩ U).Nonempty}.Finite)
    {f : T.space ≃ S.space} (hf : IsPLHomeomorphism f) :
    ∃ (g : E → F) (g' : F → E), BijOn g T.space S.space ∧ InvOn g' g T.space S.space ∧
      IsPiecewiseAffineOn g T.space ∧ IsPiecewiseAffineOn g' S.space := by
  obtain ⟨g, hg, hga⟩ := exists_isPiecewiseAffineOn_of_isPiecewiseLinear hT hf.1
  obtain ⟨g', hg', hga'⟩ := exists_isPiecewiseAffineOn_of_isPiecewiseLinear hS hf.2
  have hmaps : MapsTo g T.space S.space := fun x hx ↦ hg ⟨x, hx⟩ ▸ (f ⟨x, hx⟩).2
  have hmaps' : MapsTo g' S.space T.space := fun x hx ↦ hg' ⟨x, hx⟩ ▸ (f.symm ⟨x, hx⟩).2
  have hinv : InvOn g' g T.space S.space := by
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · rw [hg ⟨x, hx⟩, hg', Equiv.symm_apply_apply]
    · rw [hg' ⟨y, hy⟩, hg, Equiv.apply_symm_apply]
  exact ⟨g, g', hinv.bijOn hmaps hmaps', hinv, hga, hga'⟩

end Canon.Ends
