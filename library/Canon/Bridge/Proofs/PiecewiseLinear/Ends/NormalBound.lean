import Canon.Bridge.Proofs.PiecewiseLinear.Ends.NormalEuler

/-!
# The Euler characteristic of a level in normal form

When the base is not a sphere, a connected level in normal form above it has at most the Euler
characteristic of the base, with equality only for one crossing, every piece then being a disc.  If
it is a sphere on the side of the vertex, it crosses no triangle from the vertex.

* `Canon.Ends.IsSignedSubdivision.eulerChar_le_of_isNormal`
* `Canon.Ends.IsSignedSubdivision.exists_height_one_of_isNormal`
* `Canon.Ends.IsSignedSubdivision.neg_of_isNormal`
-/

noncomputable section

open Set Geometry

namespace Canon.Ends

open TriangleSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [LinearOrder E] {K₀ K : SimplicialComplex ℝ E} {v : E} {P : E → ℝ}

omit [FiniteDimensional ℝ E] in
/-- A base which is not a sphere has Euler characteristic at most one. -/
theorem IsConeOnSurface.eulerChar_baseTriangles_le_one (hK₀ : IsConeOnSurface K₀ v)
    (hL : eulerChar (baseTriangles K₀ v hK₀.finite) ≠ 2) :
    eulerChar (baseTriangles K₀ v hK₀.finite) ≤ 1 := by
  have := eulerChar_le hK₀.isSurface.card_eq hK₀.isSurface.degree_le hK₀.isConnected
  simp only [hK₀.boundary_eq, Finset.not_nonempty_empty, if_false] at this
  omega

namespace IsSignedSubdivision

/-- A connected level in normal form has at most the Euler characteristic of a base which is not a
sphere. -/
theorem eulerChar_le_of_isNormal (hK₀ : IsConeOnSurface K₀ v)
    (h : IsSignedSubdivision K₀ K v P True) (hn : IsNormal K₀ K v P)
    (hconn : TriangleSurface.IsConnected (levelSurface K P h.finite))
    (hL : eulerChar (baseTriangles K₀ v hK₀.finite) ≠ 2) :
    eulerChar (levelSurface K P h.finite) ≤ eulerChar (baseTriangles K₀ v hK₀.finite) := by
  obtain ⟨k, N, hN, hk⟩ := h.exists_crossingHeight hK₀ hn
  have hk1 : 1 ≤ k := (hk.2 trivial).pos
  refine (h.eulerChar_le_of_crossingHeight hK₀ hN hconn hk1).trans ?_
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ (k : ℤ) - 1 by omega)
    (show (0 : ℤ) ≤ 2 - eulerChar (baseTriangles K₀ v hK₀.finite) by
      have := hK₀.eulerChar_baseTriangles_le_one hL; omega)]

/-- With equality there is one crossing, and each piece is a disc. -/
theorem exists_height_one_of_isNormal (hK₀ : IsConeOnSurface K₀ v)
    (h : IsSignedSubdivision K₀ K v P True) (hn : IsNormal K₀ K v P)
    (hconn : TriangleSurface.IsConnected (levelSurface K P h.finite))
    (hL : eulerChar (baseTriangles K₀ v hK₀.finite) ≠ 2)
    (heq : eulerChar (levelSurface K P h.finite) = eulerChar (baseTriangles K₀ v hK₀.finite)) :
    ∃ N : E → ℕ,
      IsCrossingHeight h.finite v (baseTriangles K₀ v hK₀.finite) (posVertices K P h.finite) 1 N ∧
      ∀ t ∈ baseTriangles K₀ v hK₀.finite, IsDisc (pieceSurface h.finite P v t) := by
  obtain ⟨k, N, hN, hk⟩ := h.exists_crossingHeight hK₀ hn
  have hk1 : 1 ≤ k := (hk.2 trivial).pos
  have hb := h.eulerChar_le_of_crossingHeight hK₀ hN hconn hk1
  have hL1 := hK₀.eulerChar_baseTriangles_le_one hL
  have : k = 1 := by
    by_contra hne
    have : (2 : ℤ) ≤ k := by omega
    nlinarith
  subst this
  exact ⟨N, hN, fun t ht ↦ h.isDisc_pieceSurface hK₀ hN hconn le_rfl rfl heq ht⟩

/-- A sphere around the positive vertices crosses no triangle from the vertex. -/
theorem neg_of_isNormal (hK₀ : IsConeOnSurface K₀ v) (h : IsSignedSubdivision K₀ K v P False)
    (hn : IsNormal K₀ K v P) (hconn : TriangleSurface.IsConnected (levelSurface K P h.finite))
    (hL : eulerChar (baseTriangles K₀ v hK₀.finite) ≠ 2)
    (hχ : eulerChar (levelSurface K P h.finite) = 2) {e : Finset E}
    (he : e ∈ edges (baseTriangles K₀ v hK₀.finite)) {x : E} (hxK : {x} ∈ K.faces)
    (hx : x ∈ convexHull ℝ ((insert v e : Finset E) : Set E)) : P x < 0 := by
  obtain ⟨k, N, hN, -⟩ := h.exists_crossingHeight hK₀ hn
  have hk : k = 0 := by
    by_contra hne
    have hb := h.eulerChar_le_of_crossingHeight hK₀ hN hconn (by omega)
    have hL1 := hK₀.eulerChar_baseTriangles_le_one hL
    have : (1 : ℤ) ≤ k := by omega
    nlinarith
  subst hk
  obtain ⟨hd, -⟩ := h.isDisc_sideTriangles hK₀ he
  refine lt_of_le_of_ne (not_lt.1 fun hpos ↦ ?_) (h.ne_zero _ hxK x (Finset.mem_singleton_self x))
  have hxT : x ∈ vertices (sideTriangles h.finite v e) :=
    (h.mem_vertices_sideTriangles hK₀ he).2 ⟨hxK, hx⟩
  have hvK : {v} ∈ K.faces := singleton_mem_of_isSubdivision h.subdivision hK₀.vertex_mem
  have hvA : v ∉ posVertices K P h.finite := fun hv ↦
    (mem_posVertices.1 hv).2.not_gt h.vertex_neg
  refine vertex_induction hd.connected (P := fun y ↦ y ∉ posVertices K P h.finite)
    (fun d hd a ha b hb hP hbA ↦ ?_)
    ((h.mem_vertices_sideTriangles hK₀ he).2
      ⟨hvK, subset_convexHull ℝ _ (Finset.mem_insert_self v e)⟩) hvA hxT
    (mem_posVertices.2 ⟨⟨_, hxK, Finset.mem_singleton_self x⟩, hpos⟩)
  have hm : IsMixed (posVertices K P h.finite) d :=
    ⟨⟨b, Finset.mem_inter.2 ⟨hb, hbA⟩⟩, ⟨a, Finset.mem_sdiff.2 ⟨ha, hP⟩⟩⟩
  simpa using hN.sup_mem e he d hd hm

end IsSignedSubdivision

end Canon.Ends
