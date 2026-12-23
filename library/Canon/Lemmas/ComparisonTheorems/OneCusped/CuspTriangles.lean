/-
The truncation triangles of an oriented ideal triangulation glue to the boundary.
-/
import Canon.Lemmas.ComparisonTheorems.OneCusped.Boundary
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.TorusHomeomorph
import Canon.Surface.PuncturedTriangulation

/-!
# The boundary glued from the truncation triangles

In an oriented ideal triangulation the truncation triangles, glued along their sides as the faces of
the tetrahedra are, make up the boundary of the manifold.  Their corners are the ends of the edges,
and different ends are different points.

## Main definitions

* `ComparisonTheorems.OneCusped.triangleSide`: the sides of the triangles, glued in pairs.
* `ComparisonTheorems.OneCusped.vertexPoint`: the point of the boundary at an end of an edge.

## Main results

* `ComparisonTheorems.OneCusped.exists_homeomorph_boundary`: the glued triangles are the boundary.
* `ComparisonTheorems.OneCusped.injective_vertexPoint`: different ends are different points.
* `ComparisonTheorems.OneCusped.exists_triangulation`: the triangles triangulate the boundary, with the
  ends of the edges as vertices.
* `ComparisonTheorems.OneCusped.card_triangleSide`: there are six sides for each tetrahedron.
-/

noncomputable section

open Set TuraevViro TuraevViro.GluedTetrahedra SpineCalculus SpineCalculus.Peripheral
open SpineCalculus.CuspPattern Published2 Published2.CuspTriangulation

namespace ComparisonTheorems.OneCusped

variable {M : Type*} [TopologicalSpace M]

/-- The sides of the truncation triangles, glued in pairs. -/
abbrev TriangleSide (T : GluedTetrahedra M) : Type :=
  Σ h : T.Cusp, CuspPattern.Edge T h

/-- The side `k` of the triangle at a vertex of a tetrahedron. -/
def triangleSide (T : GluedTetrahedra M) (q : T.Tet × Fin 4) (k : Fin 3) : TriangleSide T :=
  ⟨T.cuspAt q.1 q.2, cuspTriangulation T _ ⟨q, rfl⟩ k⟩

variable {T : GluedTetrahedra M}

/-- The side of a triangle at a given cusp. -/
theorem triangleSide_eq {q : T.Tet × Fin 4} {h : T.Cusp} (hq : T.cuspAt q.1 q.2 = h) (k : Fin 3) :
    triangleSide T q k = ⟨h, cuspTriangulation T h ⟨q, hq⟩ k⟩ := by
  subst hq
  rfl

/-- Sides are equal when they are at one cusp and equal there. -/
theorem triangleSide_eq_iff {q q' : T.Tet × Fin 4} {k k' : Fin 3} {h : T.Cusp}
    (hq' : T.cuspAt q'.1 q'.2 = h) : triangleSide T q k = triangleSide T q' k' ↔
      ∃ hq : T.cuspAt q.1 q.2 = h,
        cuspTriangulation T h ⟨q, hq⟩ k = cuspTriangulation T h ⟨q', hq'⟩ k' := by
  rw [triangleSide_eq hq']
  constructor
  · intro e
    have hq : T.cuspAt q.1 q.2 = h := congrArg Sigma.fst e
    rw [triangleSide_eq hq] at e
    exact ⟨hq, eq_of_heq (Sigma.mk.inj e).2⟩
  · rintro ⟨hq, e⟩
    rw [triangleSide_eq hq, e]

/-- Every side is a side of a triangle. -/
theorem exists_triangleSide_eq (s : TriangleSide T) : ∃ q k, triangleSide T q k = s := by
  obtain ⟨h, s⟩ := s
  obtain ⟨q, k, rfl⟩ := exists_side_eq_edge s
  exact ⟨q.1, k, triangleSide_eq q.2 k⟩

/-- No side is a side of the triangles three times. -/
theorem triangleSide_le_two (p q r : (T.Tet × Fin 4) × Fin 3)
    (hpq : triangleSide T p.1 p.2 = triangleSide T q.1 q.2)
    (hqr : triangleSide T q.1 q.2 = triangleSide T r.1 r.2) : p = q ∨ q = r ∨ p = r := by
  obtain ⟨hq, hqr⟩ := (triangleSide_eq_iff rfl).1 hqr
  obtain ⟨hp, hpq⟩ := (triangleSide_eq_iff hq).1 hpq
  simpa [Prod.ext_iff, Subtype.ext_iff] using
    sideLeTwo (⟨p.1, hp⟩, p.2) (⟨q.1, hq⟩, q.2) (⟨r.1, rfl⟩, r.2) hpq hqr

/-- There are six sides for each tetrahedron. -/
theorem card_triangleSide : Nat.card (TriangleSide T) = 6 * Fintype.card T.Tet := by
  have h := Finset.sum_congr rfl fun c (_ : c ∈ (Finset.univ : Finset T.Cusp)) =>
    two_mul_card_edge (T := T) (h := c)
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Nat.card_sigma, ← Nat.card_sigma,
    Nat.card_congr (Equiv.sigmaFiberEquiv fun q : T.Tet × Fin 4 => T.cuspAt q.1 q.2),
    Nat.card_eq_fintype_card (α := T.Tet × Fin 4), Fintype.card_prod, Fintype.card_fin] at h
  change 2 * Nat.card (TriangleSide T) = _ at h
  omega

/-- The corners of the standard triangle go to the corners of the truncation triangle. -/
theorem toTriangle_triangleCorner (a : Fin 4) (k : Fin 3) :
    toTriangle a (Surface.triangleCorner k) = cornerDot a (slot a k) := by
  refine Subtype.ext (funext fun c => ?_)
  rcases eq_or_ne c a with rfl | hc
  · exact (toTriangle c _).2.2.trans (cornerDot c _).2.2.symm
  obtain ⟨l, rfl⟩ := exists_slot a c hc
  have : slot a l = slot a k ↔ l = k := ⟨slot_injective a l k, congrArg _⟩
  rw [toTriangle_slot]
  simp only [cornerDot, Surface.triangleCorner, Pi.single_apply, slot_ne, if_false, this]
  split_ifs <;> norm_num

/-- The corner of a truncation triangle in a glued face. -/
theorem cornerDot_comp_symm (g : Equiv.Perm (Fin 4)) (a c : Fin 4) :
    (cornerDot (g a) (g c)).1 = (cornerDot a c).1 ∘ g.symm := by
  funext d
  obtain ⟨d, rfl⟩ := g.surjective d
  simp [cornerDot]

/-- A point of a truncation triangle is at most at one of its corners. -/
theorem eq_of_eq_third {a c d : Fin 4} (x : trianglePoints a) (hc : a ≠ c) (hd : a ≠ d)
    (h : x.1 c = 1 / 3) (h' : x.1 d = 1 / 3) : c = d := by
  by_contra hcd
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {a, c, d})
    fun i _ _ => x.2.1.1 i
  rw [Finset.sum_insert (by simp [hc, hd]), Finset.sum_pair hcd, x.2.1.2, x.2.2, h, h'] at hsum
  norm_num at hsum

/-- An ordering of the vertices that begins with a given one and numbers the corners there. -/
theorem exists_perm_slot :
    ∀ a, ∃ π : Equiv.Perm (Fin 4), π 0 = a ∧ ∀ k : Fin 3, π k.succ = slot a k := by
  decide +kernel

/-- The coordinates of a point of a truncation triangle in an ordering of the vertices. -/
theorem toTriangle_comp {a : Fin 4} {π : Equiv.Perm (Fin 4)} (h0 : π 0 = a)
    (hk : ∀ k : Fin 3, π k.succ = slot a k) (x : stdSimplex ℝ (Fin 3)) :
    (toTriangle a x).1 ∘ π = ![2 / 3, x.1 0 / 3, x.1 1 / 3, x.1 2 / 3] := by
  funext i
  cases i using Fin.cases with
  | zero =>
    rw [Function.comp_apply, h0, (toTriangle a x).2.2]
    rfl
  | succ k =>
    rw [Function.comp_apply, hk, toTriangle_slot]
    fin_cases k <;> rfl

/-- A point of a truncation triangle lies in the boundary. -/
theorem surfaceMap_mem_boundary (hT : T.IsOrientedIdeal) (p : SurfacePoint T) :
    surfaceMap T p ∈ TopManifold.boundary 3 M := by
  rw [← truncationSurface_eq_boundary hT]
  exact surfaceMap_mem p (hT.1 _ _)

/-- **The truncation triangles, glued along their sides, are the boundary of the manifold.** -/
theorem exists_homeomorph_boundary (hT : T.IsOrientedIdeal) :
    ∃ e : Surface.ClosedRealization (triangleSide T) ≃ₜ TopManifold.boundary 3 M,
      ∀ q x, (e (Surface.ClosedRealization.mk _ q x) : M) =
        surfaceMap T ⟨q, toTriangle q.2 x⟩ := by
  have := (isTopologicalManifold hT).t2Space
  choose e he using exists_closedRealization_homeomorph hT
  let φ : Surface.ClosedRealization (triangleSide T) → TopManifold.boundary 3 M :=
    Quot.lift (fun p => ⟨surfaceMap T ⟨p.1, toTriangle p.1.2 p.2⟩,
      surfaceMap_mem_boundary hT _⟩) <| by
      rintro ⟨q, x⟩ ⟨q', y⟩ ⟨k, l, hne, hs, hxy⟩
      obtain ⟨hq, hs⟩ := (triangleSide_eq_iff (T := T) rfl).1 hs
      have := congrArg (fun z => (e _ z : M)) (Quot.sound
        (r := Surface.ClosedSideGlued (cuspTriangulation T (T.cuspAt q'.1 q'.2)))
        (a := ⟨⟨q, hq⟩, x⟩) (b := ⟨⟨q', rfl⟩, y⟩) ⟨k, l, fun h => hne (by
          simpa [Prod.ext_iff, Subtype.ext_iff] using h), hs, hxy⟩)
      exact Subtype.ext (((he _ _ _).symm.trans this).trans (he _ _ _))
  have hcont : Continuous φ := by
    refine continuous_quot_lift _ (Continuous.subtype_mk (continuous_sigma fun q => ?_) _)
    exact (surfaceMap T).continuous.comp
      ((continuous_sigmaMk (σ := fun z : T.Tet × Fin 4 => trianglePoints z.2) (i := q)).comp
        (continuous_toTriangle q.2))
  have hinj : Function.Injective φ := by
    intro u v huv
    induction u using Quot.ind with | _ p =>
    induction v using Quot.ind with | _ q =>
    obtain ⟨p, x⟩ := p
    obtain ⟨q, y⟩ := q
    have huv : surfaceMap T ⟨p, toTriangle p.2 x⟩ = surfaceMap T ⟨q, toTriangle q.2 y⟩ :=
      congrArg Subtype.val huv
    have hpq := cuspAt_eq_of_surfaceMap_eq huv
    have := (e (T.cuspAt q.1 q.2)).injective (Subtype.ext
      (((he _ ⟨p, hpq⟩ x).trans huv).trans (he _ ⟨q, rfl⟩ y).symm))
    exact congrArg (Quot.map (rb := Surface.ClosedSideGlued (triangleSide T))
      (fun z => ⟨z.1.1, z.2⟩) fun z w ⟨k, l, hne, hs, hxy⟩ => ⟨k, l, fun h => hne (by
        simpa [Prod.ext_iff, Subtype.ext_iff] using h),
        (triangleSide_eq_iff w.1.2).2 ⟨z.1.2, hs⟩, hxy⟩) this
  have hsurj : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    rw [← truncationSurface_eq_boundary hT, ← range_surfaceMap hT.1] at hy
    obtain ⟨⟨q, x⟩, rfl⟩ := hy
    exact ⟨Surface.ClosedRealization.mk _ q (ofTriangle _ x), Subtype.ext
      (by show surfaceMap T _ = _; rw [toTriangle_ofTriangle])⟩
  have : CompactSpace (Surface.ClosedRealization (triangleSide T)) :=
    inferInstanceAs (CompactSpace (Quot (Surface.ClosedSideGlued (triangleSide T))))
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hinj, hsurj⟩) hcont,
    fun _ _ => rfl⟩

/-- The point of the boundary at an end of an edge. -/
def vertexPoint (hT : T.IsOrientedIdeal) : T.CuspVertex → TopManifold.boundary 3 M :=
  Quot.lift (fun c => ⟨surfaceMap T ⟨(c.1.1, c.1.2.1), cornerDot c.1.2.1 c.1.2.2⟩,
    surfaceMap_mem_boundary hT _⟩) <| by
      rintro ⟨⟨t, a, c⟩, hac⟩ ⟨y, hy'⟩ ⟨f, ht, ha, hc, hy⟩
      dsimp only at ht ha hc hy
      subst ht hy
      exact Subtype.ext (surfaceMap_glue f a _ _
        (by simp [cornerDot, Ne.symm ha, Ne.symm hc, Ne.symm hac]) (cornerDot_comp_symm _ a c))

/-- Different ends of edges are at different points. -/
theorem injective_vertexPoint (hT : T.IsOrientedIdeal) : Function.Injective (vertexPoint hT) := by
  classical
  intro u v huv
  obtain ⟨u, rfl⟩ := Quot.exists_rep u
  obtain ⟨v, rfl⟩ := Quot.exists_rep v
  let F : SurfacePoint T → Option T.CuspVertex := fun p =>
    if h : ∃ c, p.1.2 ≠ c ∧ p.2.1 c = 1 / 3 then
      some (T.vertexAt ⟨(p.1.1, p.1.2, h.choose), h.choose_spec.1⟩) else none
  have hF (p : SurfacePoint T) (c : Fin 4) (hc : p.1.2 ≠ c) (h : p.2.1 c = 1 / 3) :
      F p = some (T.vertexAt ⟨(p.1.1, p.1.2, c), hc⟩) := by
    have he : ∃ c, p.1.2 ≠ c ∧ p.2.1 c = 1 / 3 := ⟨c, hc, h⟩
    simp only [F, dif_pos he, eq_of_eq_third p.2 he.choose_spec.1 hc he.choose_spec.2 h]
  have hcorner (c : T.Corner) :
      F ⟨(c.1.1, c.1.2.1), cornerDot c.1.2.1 c.1.2.2⟩ = some (Quot.mk _ c) :=
    hF ⟨(c.1.1, c.1.2.1), _⟩ c.1.2.2 c.2 (by simp [cornerDot, Ne.symm c.2])
  have := eq_of_surfaceMap_eq F (fun f a x y hab hx hy => ?_) (congrArg Subtype.val huv)
  · exact Option.some.inj ((hcorner u).symm.trans (this.trans (hcorner v)))
  by_cases he : ∃ c, a ≠ c ∧ x.1 c = 1 / 3
  · obtain ⟨c, hac, hc⟩ := he
    rw [hF ⟨(_, a), x⟩ c hac hc, hF ⟨(_, T.perm f a), y⟩ (T.perm f c)
      ((T.perm f).injective.ne hac) (by simpa [hy] using hc)]
    refine congrArg some (Quot.sound ⟨f, rfl, hab, fun h => ?_, rfl⟩)
    rw [show c = _ from h, hx] at hc
    norm_num at hc
  · have he' : ¬∃ c, T.perm f a ≠ c ∧ y.1 c = 1 / 3 := fun ⟨c, hc, h⟩ =>
      he ⟨(T.perm f).symm c, fun e => hc (by simp [e]), by simpa [hy] using h⟩
    simp only [F, dif_neg he, dif_neg he']

/-- The corners of the triangles are the ends of the edges. -/
theorem vertexPoint_vertexAt (hT : T.IsOrientedIdeal) (q : T.Tet × Fin 4) (k : Fin 3) :
    (vertexPoint hT (T.vertexAt ⟨(q.1, q.2, slot q.2 k), (slot_ne _ _).symm⟩) : M) =
      surfaceMap T ⟨q, toTriangle q.2 (Surface.triangleCorner k)⟩ := by
  rw [toTriangle_triangleCorner]
  rfl

/-- **The triangulation of the boundary** by the truncation triangles, with the ends of the edges as
vertices. -/
theorem exists_triangulation (hT : T.IsOrientedIdeal) :
    ∃ C : Surface.PuncturedIdealTriangulation (TopManifold.boundary 3 M) (range (vertexPoint hT))
        (T.Tet × Fin 4) (TriangleSide T),
      C.side = triangleSide T ∧
      ∀ q x, (C.toHomeomorph (.mk _ q x) : M) = surfaceMap T ⟨q, toTriangle q.2 x⟩ := by
  obtain ⟨e, he⟩ := exists_homeomorph_boundary hT
  refine ⟨{
    side := triangleSide T
    finite_faces := inferInstance
    side_surjective := exists_triangleSide_eq
    side_le_two := triangleSide_le_two
    toHomeomorph := e
    range_corner := ?_ }, rfl, he⟩
  have hcorner (q : T.Tet × Fin 4) (k : Fin 3) :=
    Subtype.ext ((vertexPoint_vertexAt hT q k).trans (he q _).symm)
  ext y
  constructor
  · rintro ⟨⟨q, k⟩, rfl⟩
    exact ⟨_, hcorner q k⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨⟨⟨t, a, c⟩, hac⟩, rfl⟩ := Quot.exists_rep v
    obtain ⟨k, rfl⟩ := exists_slot a c (Ne.symm hac)
    exact ⟨((t, a), k), (hcorner (t, a) k).symm⟩

end ComparisonTheorems.OneCusped

end
