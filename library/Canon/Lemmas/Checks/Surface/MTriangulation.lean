import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.SeedQuiver
import Canon.Lemmas.Surface.IdealTriangulationBoundary

/-!
# The oriented edges of an `m`-triangulation

Fock and Goncharov orient the edges of the `m`-triangulation that lie on no side of a face like
the parallel side.  Their form on two vertices is the number of these edges from the first to the
second less the number of those from the second to the first.  The exchangeable vertices are those
off the boundary of the surface; for `m = 2` there is one on each internal edge.

* `Checks.MTriangulation.exchangeForm_eq_ncard_sub_ncard`: the form counts oriented edges.
* `Checks.MTriangulation.seedExchange_eq_ncard_sub_ncard`: so does the matrix of the seed.
* `Checks.MTriangulation.ofFace_mem_innerSeedVertices_iff`: which vertices are exchangeable.
* `Checks.MTriangulation.exists_equiv_internalEdges`: for `m = 2` they are the internal edges.
-/

open Cluster GarsideBaxter Surface
open scoped Manifold

namespace Checks.MTriangulation

variable {S F E : Type*} [TopologicalSpace S] {m : ℕ}

/-- The segment from the vertex `b` of a face to its vertex `c` is an **oriented internal edge** of
the `m`-triangulation: it is the `m`-th part of a side of the face, directed like that side from
its corner `k` to its corner `k + 1`, and it lies on no side. -/
def IsInternalEdge (b c : SmallVertex m) : Prop :=
  (∃ k : Fin 3, ∀ j, (c.point : Fin 3 → ℝ) j =
    (b.point : Fin 3 → ℝ) j + (Pi.single (k + 1) 1 - Pi.single k 1 : Fin 3 → ℝ) j / m) ∧
    ∀ j, ¬ ((b.point : Fin 3 → ℝ) j = 0 ∧ (c.point : Fin 3 → ℝ) j = 0)

/-- The oriented internal edges of the `m`-triangulation that run from the point `u` of the surface
to the point `v`. -/
def edgesBetween (T : IdealTriangulation S F E) (m : ℕ) (u v : T.smallVertices m) :
    Set (F × SmallVertex m × SmallVertex m) :=
  {e | T.smallVertex e.1 e.2.1 = u ∧ T.smallVertex e.1 e.2.2 = v ∧ IsInternalEdge e.2.1 e.2.2}

/-- An arrow of the quiver of a triangle is the `m`-th part of a side, directed like it. -/
theorem isArrow_iff (k : Fin 3) (b c : SmallVertex m) :
    SmallVertex.IsArrow k b c ↔ ∀ j, (c.point : Fin 3 → ℝ) j =
      (b.point : Fin 3 → ℝ) j + (Pi.single (k + 1) 1 - Pi.single k 1 : Fin 3 → ℝ) j / m := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := (b.1 0).isLt; omega)
  have key : ∀ j, (c.point : Fin 3 → ℝ) j = (b.point : Fin 3 → ℝ) j +
      (Pi.single (k + 1) 1 - Pi.single k 1 : Fin 3 → ℝ) j / m ↔
        ((c.1 j : ℕ) : ℝ) = (b.1 j : ℕ) + (Pi.single (k + 1) 1 - Pi.single k 1 : Fin 3 → ℝ) j := by
    intro j
    simp only [SmallVertex.point]
    rw [← add_div, div_left_inj' hm]
  simp only [key]
  fin_cases k <;>
    simp [Fin.forall_fin_succ, SmallVertex.IsArrow, Pi.single_apply, ← sub_eq_add_neg,
      eq_sub_iff_add_eq] <;>
    norm_cast <;> tauto

/-- The internal edges are the arrows of the quiver off the sides. -/
theorem isInternalEdge_iff (b c : SmallVertex m) :
    IsInternalEdge b c ↔ ∃ k, SmallVertex.IsArrow k b c ∧ (b.1 (k + 2) : ℕ) ≠ 0 := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := (b.1 0).isLt; omega)
  have h0 : ∀ (a : SmallVertex m) j, (a.point : Fin 3 → ℝ) j = 0 ↔ (a.1 j : ℕ) = 0 := fun a j => by
    simp [SmallVertex.point, hm]
  simp only [IsInternalEdge, ← isArrow_iff, h0]
  constructor
  · rintro ⟨⟨k, hk⟩, h⟩
    exact ⟨k, hk, fun hb => h (k + 2) ⟨hb, hk.2.2.trans hb⟩⟩
  · rintro ⟨k, hk, hb⟩
    refine ⟨⟨k, hk⟩, fun j hj => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hk
    have : j = k ∨ j = k + 1 ∨ j = k + 2 := by omega
    rcases this with rfl | rfl | rfl <;> omega

open Classical in
/-- The entry of the exchange matrix of a triangle: one for an internal edge, less one for the
internal edge in the other direction. -/
theorem triangleExchange_eq (b c : SmallVertex m) :
    Surface.triangleExchange b c =
      (if IsInternalEdge b c then 1 else 0) - if IsInternalEdge c b then 1 else 0 := by
  have h : ∀ b c : SmallVertex m,
      (∑ k : Fin 3, if b.IsArrow k c ∧ (b.1 (k + 2) : ℕ) ≠ 0 then (1 : ℤ) else 0) =
        if IsInternalEdge b c then 1 else 0 := by
    intro b c
    rw [isInternalEdge_iff]
    split_ifs with h
    · obtain ⟨k, hk⟩ := h
      rw [Finset.sum_eq_single k, if_pos hk]
      · rintro j - hj
        refine if_neg fun h' => hj ?_
        obtain ⟨⟨h1, h2, h3⟩, -⟩ := hk
        obtain ⟨⟨h4, h5, h6⟩, -⟩ := h'
        by_contra hne
        have : j = k + 1 ∨ j = k + 2 := by omega
        rcases this with rfl | rfl
        · omega
        · have e : k + 2 + 1 = k := by omega
          rw [e] at h5
          omega
      · simp
    · exact Finset.sum_eq_zero fun k _ => if_neg fun hk => h ⟨k, hk⟩
  rw [Surface.triangleExchange, Finset.sum_sub_distrib, h b c, h c b]

variable [Fintype F]

/-- **The exchange form counts oriented edges**: on two vertices it is the number of internal
edges from the first to the second less the number of those from the second to the first. -/
theorem exchangeForm_eq_ncard_sub_ncard (T : IdealTriangulation S F E)
    [DecidableEq (T.smallVertices m)] (u v : T.smallVertices m) :
    T.exchangeForm m (Pi.single u 1) (Pi.single v 1) =
      (edgesBetween T m u v).ncard - (edgesBetween T m v u).ncard := by
  classical
  have h : ∀ u v : T.smallVertices m, ((edgesBetween T m u v).ncard : ℤ) =
      ∑ f : F, ∑ b : SmallVertex m, ∑ c : SmallVertex m,
        if T.smallVertex f b = u ∧ T.smallVertex f c = v ∧ IsInternalEdge b c then 1 else 0 := by
    intro u v
    rw [Set.ncard_eq_toFinset_card', edgesBetween, Set.toFinset_ofPred, ← Finset.sum_boole]
    simp only [Fintype.sum_prod_type]
  rw [h u v, h v u, ← Finset.sum_sub_distrib]
  simp only [IdealTriangulation.exchangeForm, AddMonoidHom.mk'_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm (f := fun b c => if T.smallVertex f b = v ∧ _ then (1 : ℤ) else 0),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [triangleExchange_eq, Pi.single_apply, Pi.single_apply]
  by_cases hb : T.smallVertex f b = u <;> by_cases hc : T.smallVertex f c = v <;> simp [hb, hc]

omit [Fintype F] in
/-- Two vertices of faces are one vertex of the seed exactly when they are one point of the
surface. -/
theorem ofFace_eq_ofFace_iff (T : IdealTriangulation S F E) (f g : F) (p r : TriangleVertex m) :
    (SeedVertex.ofFace f p : SeedVertex T.side m) = SeedVertex.ofFace g r ↔
      T.smallVertex f p.toSmallVertex = T.smallVertex g r.toSmallVertex :=
  (DonaldsonThomas.mk_eq_mk_iff T).trans
    (DonaldsonThomas.smallVertex_eq_smallVertex_iff T (a := (f, p)) (b := (g, r))).symm

/-- **The exchange matrix of the seed counts oriented edges**, frozen vertices included. -/
theorem seedExchange_eq_ncard_sub_ncard (T : IdealTriangulation S F E) (f g : F)
    (p r : TriangleVertex m) :
    seedExchange T m (.ofFace f p) (.ofFace g r) =
      (edgesBetween T m (T.smallVertex f p.toSmallVertex)
        (T.smallVertex g r.toSmallVertex)).ncard -
      (edgesBetween T m (T.smallVertex g r.toSmallVertex)
        (T.smallVertex f p.toSmallVertex)).ncard := by
  classical
  have h : ∀ (f : F) (p : TriangleVertex m),
      (SeedVertex.ofFace f p : SeedVertex T.side m).weight T =
        Pi.single (T.smallVertex f p.toSmallVertex) 1 := by
    intro f p
    ext ⟨-, ⟨g, b⟩, rfl⟩
    obtain ⟨r, rfl⟩ := (DonaldsonThomas.toSmallVertexEquiv m).surjective b
    refine (DonaldsonThomas.seedVertex_weight_smallVertex _ g r).trans ?_
    rw [Pi.single_apply]
    exact if_congr (ofFace_eq_ofFace_iff T g f r p) rfl rfl
  rw [← exchangeForm_eq_ncard_sub_ncard, ← h, ← h]
  rfl

omit [Fintype F] in
/-- A vertex of a face lies on the edge of each side that it lies on. -/
theorem smallVertex_mem_edgeSet (T : IdealTriangulation S F E) (f : F) {p : TriangleVertex m}
    {k : Fin 3} (hk : faceWeight p (k + 2) = 0) :
    (T.smallVertex f p.toSmallVertex : S) ∈ T.edgeSet (T.side f k) :=
  T.faceMap_mem_edgeSet (by rw [DonaldsonThomas.point_toSmallVertex, hk, Nat.cast_zero, zero_div])

/-- A vertex is exchangeable when it lies on no boundary edge. -/
theorem ofFace_mem_innerSeedVertices_iff_edgeSet (T : IdealTriangulation S F E) (f : F)
    (p : TriangleVertex m) :
    SeedVertex.ofFace f p ∈ innerSeedVertices T.side m ↔
      ∀ e, T.IsBoundaryEdge e → (T.smallVertex f p.toSmallVertex : S) ∉ T.edgeSet e := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := p.x_lt; omega)
  rw [DonaldsonThomas.mem_innerSeedVertices]
  constructor
  · rintro ⟨u, hu⟩ e he hs
    by_cases hp : ∃ k : Fin 3, faceWeight p (k + 2) = 0
    · obtain ⟨k, hk⟩ := hp
      obtain ⟨q, hq, hq'⟩ := u.2 (f, p) hu.symm k hk
      have h2 : e = T.side f k := by
        by_contra hne
        exact Set.disjoint_left.1 (T.edgeSet_disjoint hne) hs (smallVertex_mem_edgeSet T f hk)
      obtain ⟨z, -, hz⟩ := he
      exact hq ((hz q (hq'.trans h2.symm)).trans (hz (f, k) h2.symm).symm)
    · refine T.faceMap_notMem_edgeSet_of_pos (fun j => ?_) e hs
      rw [DonaldsonThomas.point_toSmallVertex]
      refine div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero fun hj => hp ⟨j + 1, ?_⟩))
        (lt_of_le_of_ne m.cast_nonneg hm.symm)
      rwa [add_assoc, show (1 + 2 : Fin 3) = 0 from rfl, add_zero]
  · intro h
    refine ⟨⟨_, fun a ha k hk => ?_⟩, rfl⟩
    by_contra hne
    push Not at hne
    refine h (T.side a.1 k) ⟨(a.1, k), rfl, fun q hq => by_contra fun hq' => hne q hq' hq⟩ ?_
    rw [← (ofFace_eq_ofFace_iff T a.1 f a.2 p).1 ha]
    exact smallVertex_mem_edgeSet T a.1 hk

/-- **The exchangeable vertices are those off the boundary** of the surface. -/
theorem ofFace_mem_innerSeedVertices_iff [ChartedSpace (EuclideanHalfSpace 2) S]
    (T : IdealTriangulation S F E) (f : F) (p : TriangleVertex m) :
    SeedVertex.ofFace f p ∈ innerSeedVertices T.side m ↔
      (T.smallVertex f p.toSmallVertex : S) ∉ (𝓡∂ 2).boundary S := by
  rw [ofFace_mem_innerSeedVertices_iff_edgeSet, T.boundary_eq_iUnion_edgeSet]
  simp only [Set.mem_iUnion, exists_prop, not_exists, not_and, Set.mem_ofPred_eq]

/-- **For `m = 2` the exchangeable vertices are the internal edges**: each of these vertices lies
on one of these edges, and each of these edges contains one of these vertices. -/
theorem exists_equiv_internalEdges (T : IdealTriangulation S F E) :
    ∃ φ : {v // v ∈ innerSeedVertices T.side 2} ≃ {e // ¬ T.IsBoundaryEdge e},
      ∀ v f p, SeedVertex.ofFace f p = v.1 →
        (T.smallVertex f p.toSmallVertex : S) ∈ T.edgeSet (φ v).1 := by
  -- a vertex of a face lies on exactly one side, in its middle
  have hside : ∀ p : TriangleVertex 2, ∃ k : Fin 3, faceWeight p (k + 2) = 0 := by decide
  have hmid : ∀ (p : TriangleVertex 2) (k : Fin 3), faceWeight p (k + 2) = 0 →
      faceWeight p k = 1 ∧ faceWeight p (k + 1) = 1 := by decide
  have hex : ∀ k : Fin 3, ∃ p : TriangleVertex 2, faceWeight p (k + 2) = 0 := by decide
  have heq : ∀ {s : S} {e e' : E}, s ∈ T.edgeSet e → s ∈ T.edgeSet e' → e = e' :=
    fun hs hs' => by_contra fun hne => Set.disjoint_left.1 (T.edgeSet_disjoint hne) hs hs'
  have hedge : ∀ v : {v // v ∈ innerSeedVertices T.side 2}, ∃ e : {e // ¬ T.IsBoundaryEdge e},
      ∃ f k p, SeedVertex.ofFace f p = v.1 ∧ faceWeight p (k + 2) = 0 ∧ T.side f k = e.1 := by
    rintro ⟨⟨f, p⟩, hv⟩
    obtain ⟨k, hk⟩ := hside p
    exact ⟨⟨T.side f k, fun he => (ofFace_mem_innerSeedVertices_iff_edgeSet T f p).1 hv _ he
      (smallVertex_mem_edgeSet T f hk)⟩, f, k, p, rfl, hk, rfl⟩
  choose φ hφ using hedge
  have hmem : ∀ v f p, SeedVertex.ofFace f p = v.1 →
      (T.smallVertex f p.toSmallVertex : S) ∈ T.edgeSet (φ v).1 := by
    intro v f p hv
    obtain ⟨g, k, r, hr, hk, he⟩ := hφ v
    rw [(ofFace_eq_ofFace_iff T f g p r).1 (hv.trans hr.symm), ← he]
    exact smallVertex_mem_edgeSet T g hk
  refine ⟨Equiv.ofBijective φ ⟨fun v w h => ?_, fun e => ?_⟩, hmem⟩
  · obtain ⟨f, k, p, hp, hk, he⟩ := hφ v
    obtain ⟨g, l, r, hr, hl, he'⟩ := hφ w
    refine Subtype.ext (hp.symm.trans (Eq.trans ?_ hr))
    refine (DonaldsonThomas.mk_eq_mk_iff T).2 ?_
    by_cases hne : (f, k) = (g, l)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hne
      exact Or.inl (Prod.ext rfl (DonaldsonThomas.eq_of_mem_side hk hl
        ((hmid p _ hk).1.trans (hmid r _ hl).1.symm)))
    · exact Or.inr ⟨k, l, hne, he.trans ((congrArg Subtype.val h).trans he'.symm), hk, hl,
        (hmid r l hl).1.trans (hmid p k hk).2.symm, (hmid r l hl).2.trans (hmid p k hk).1.symm⟩
  · obtain ⟨f, k, hfk⟩ := T.side_surjective e.1
    obtain ⟨p, hp⟩ := hex k
    have hs := hfk ▸ smallVertex_mem_edgeSet T f hp
    have hv : SeedVertex.ofFace f p ∈ innerSeedVertices T.side 2 :=
      (ofFace_mem_innerSeedVertices_iff_edgeSet T f p).2 fun e' he' hs' =>
        e.2 (heq hs hs' ▸ he')
    exact ⟨⟨_, hv⟩, Subtype.ext (heq (hmem ⟨_, hv⟩ f p rfl) hs)⟩

end Checks.MTriangulation
