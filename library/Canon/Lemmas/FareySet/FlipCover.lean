/-
A diagonal exchange of a lifted triangulation keeps the universal cover.
-/
import Canon.Lemmas.FareySet.FlipSurface
import Canon.Lemmas.FareySet.FlipLift

/-!
# A diagonal exchange keeps the universal cover

An ideal triangulation `T : FareySet.IdealTriangulation G p cusp ι` is recorded in the universal
cover `p : E → S` of the surface: its last field gives an ideal triangulation `T₀` of `S`, a map
`π` of the corners of the lifted faces onto the corners of the faces of `T₀`, and for every
corner `(v, x, y)` of `T` a continuous lift through `p` of the characteristic map of the face
under it, which runs into the cusps `v`, `x`, `y` at the three vertices of the triangle.

This file shows that the labelling of a diagonal exchange of `T` has the same property, for the
straight diagonal exchange of `T₀`, in the same cover and with the same cusps.  The lifts of the
two new faces are put together from the lifts of the two old faces of the square, which agree
along the old diagonal.  So the diagonal exchange of `T` is again an ideal triangulation of `S`
recorded in the cover `p`.

## Main statements

* `FareySet.IdealTriangulation.IsFlippableSquare.lift_flipLabel`: the lifts of the faces after
  the exchange in a square, for the explicit new triangulation and map of corners.
* `FareySet.IdealTriangulation.IsFlippableSquare.isLiftOfSurface_flipLabel`: the labelling of
  the exchange in a square is the lift of an ideal triangulation of the surface.
* `FareySet.IdealTriangulation.IsFlippableSquare.exists_corner_map_lift_flipLabel`,
  `FareySet.IdealTriangulation.IsFlip.exists_corner_map_lift`: the triangulation of the surface
  under the exchange is a diagonal exchange of the triangulation under `T`, and its faces lift.
-/

open Filter Topology Surface

namespace FareySet

namespace IdealTriangulation

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {C : Type*} [CircularOrder C]
  {G : Type*} [Group G] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E} {ι : Type*} [IsFareyAction G C] {T : IdealTriangulation G p cusp ι}
  {k : ι} {a b c d : C}

namespace IsFlippableSquare

/-- **The lifts of the faces after a diagonal exchange.**  Let the lifted faces of `T` modulo the
group be the faces of the ideal triangulation `T₀` of the surface `S`, through the map `π` of
corners, and let every corner `(v, x, y)` of `T` have a continuous lift to the universal cover
of the characteristic map of its face which runs into the cusps `v`, `x`, `y` at the vertices of
the triangle.  For a square `a b c d` of `T` cut by a lift `b d` of the edge `k`, none of whose
sides is a lift of `k`, every corner of the labelling `T.flipLabel k a c` of the diagonal
exchange has such a lift of the characteristic map of its face in the straight diagonal exchange
of `T₀`, for the map of corners `FareySet.IdealTriangulation.flipCorner`. -/
theorem lift_flipLabel (h : T.IsFlippableSquare k a b c d) {n : ℕ}
    (T₀ : Surface.IdealTriangulation S (Fin n) ι) (π : C × C × C → Fin n × Fin 3)
    (h4 : ∀ v x y v' x' y' : C, IsCorner T.label v x y → IsCorner T.label v' x' y' →
      (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y')))
    (hf : (π (b, d, a)).1 ≠ (π (d, b, c)).1)
    (hd : T₀.side (π (b, d, a)).1 (π (b, d, a)).2 = T₀.side (π (d, b, c)).1 (π (d, b, c)).2)
    (hout : ∀ v x y : C, IsCorner T.label v x y → T.label s(v, x) ≠ some k →
      T.label s(x, y) ≠ some k → T.label s(y, v) ≠ some k →
      (π (v, x, y)).1 ≠ (π (b, d, a)).1 ∧ (π (v, x, y)).1 ≠ (π (d, b, c)).1)
    (hlift : ∀ v x y : C, IsCorner T.label v x y →
      ∃ L : idealTriangle → E, Continuous L ∧
        (∀ z, p (L z) = T₀.faceMap (π (v, x, y)).1 z) ∧
        Tendsto L (vertexFilter (π (v, x, y)).2) (cusp v) ∧
        Tendsto L (vertexFilter ((π (v, x, y)).2 + 1)) (cusp x) ∧
        Tendsto L (vertexFilter ((π (v, x, y)).2 + 2)) (cusp y))
    (v x y : C) (hc : IsCorner (T.flipLabel k a c) v x y) :
    ∃ L : idealTriangle → E, Continuous L ∧
      (∀ z, p (L z) = (T₀.diagonalExchange hf hd).faceMap (flipCorner G π a b c d (v, x, y)).1 z) ∧
      Tendsto L (vertexFilter (flipCorner G π a b c d (v, x, y)).2) (cusp v) ∧
      Tendsto L (vertexFilter ((flipCorner G π a b c d (v, x, y)).2 + 1)) (cusp x) ∧
      Tendsto L (vertexFilter ((flipCorner G π a b c d (v, x, y)).2 + 2)) (cusp y) := by
  obtain ⟨⟨q1, q2, e1, e2, e3, e4, e5⟩, hk, n1, n2, n3, n4⟩ := id h
  obtain ⟨f1, f2⟩ := h.1.sbtw_faces
  have e5' : T.IsEdge s(d, b) := by rw [Sym2.eq_swap]; exact e5
  have o1 : IsCorner T.label b d a := ⟨f2.cyclic_right, e5, e4, e1⟩
  have o2 : IsCorner T.label d b c := ⟨f1.cyclic_right, e5', e2, e3⟩
  have e11 : ∀ j : Fin 3, j + 1 + 1 = j + 2 := by decide
  have e12 : ∀ j : Fin 3, j + 1 + 2 = j := by decide
  have e21 : ∀ j : Fin 3, j + 2 + 1 = j := by decide
  have e22 : ∀ j : Fin 3, j + 2 + 2 = j + 1 := by decide
  rcases h.isCorner_flipLabel_cases hc with ⟨e, i, g, hq⟩ | ⟨hco, m1, m2, m3⟩
  · -- a corner of a translate of one of the two new faces
    have hπ' : flipCorner G π a b c d (v, x, y) = ((π (if e then (d, b, c) else (b, d, a))).1,
        (π (if e then (d, b, c) else (b, d, a))).2 + i) := by
      rw [hq]
      exact h.flipCorner_smul_newCorner π e i g
    rw [hπ']
    have hv : v = (g • newCorner a b c d e i).1 := congrArg Prod.fst hq
    have hx : x = (g • newCorner a b c d e i).2.1 := congrArg (fun q => q.2.1) hq
    have hy : y = (g • newCorner a b c d e i).2.2 := congrArg (fun q => q.2.2) hq
    subst hv hx hy
    -- the lifts of the two old faces of the translated square
    have o1g : IsCorner T.label (g • b) (g • d) (g • a) :=
      (isCorner_smul_iff (fun g x y => T.label_smul_mk g x y) g).mpr o1
    have o2g : IsCorner T.label (g • d) (g • b) (g • c) :=
      (isCorner_smul_iff (fun g x y => T.label_smul_mk g x y) g).mpr o2
    have π1 : π (g • b, g • d, g • a) = π (b, d, a) :=
      ((h4 b d a (g • b) (g • d) (g • a) o1 o1g).mpr ⟨g, rfl⟩).symm
    have π2 : π (g • d, g • b, g • c) = π (d, b, c) :=
      ((h4 d b c (g • d) (g • b) (g • c) o2 o2g).mpr ⟨g, rfl⟩).symm
    obtain ⟨L₁, hL₁, hp₁, t1b, t1d, t1a⟩ := hlift _ _ _ o1g
    obtain ⟨L₂, hL₂, hp₂, t2d, t2b, t2c⟩ := hlift _ _ _ o2g
    rw [π1] at hp₁ t1b t1d t1a
    rw [π2] at hp₂ t2d t2b t2c
    have hbd : g • b ≠ g • d := fun hbd => e5.ne (MulAction.injective g hbd)
    obtain ⟨⟨L, hL, hpL, tc, ta, tb⟩, ⟨L', hL', hpL', ta', tc', td'⟩⟩ :=
      exists_lift_diagonalExchange T.isQuotientCoveringMap T.disjoint_cusp T.map_smul_cusp
        IsFareyAction.eq_one_of_smul_eq T₀ hf hd hbd hL₁ hL₂ hp₁ hp₂ t1b t1d t1a t2d t2b t2c
    cases e
    · refine ⟨L, hL, hpL, ?_⟩
      fin_cases i
      · change Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (_ + 0)) _)
          (cusp (g • c)) ∧
          Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (_ + 0 + 1)) _)
            (cusp (g • a)) ∧
          Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (_ + 0 + 2)) _)
            (cusp (g • b))
        rw [add_zero]
        exact ⟨tc, ta, tb⟩
      · change Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (_ + 1)) _)
          (cusp (g • a)) ∧
          Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (_ + 1 + 1)) _)
            (cusp (g • b)) ∧
          Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (_ + 1 + 2)) _)
            (cusp (g • c))
        rw [e11, e12]
        exact ⟨ta, tb, tc⟩
      · change Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (_ + 2)) _)
          (cusp (g • b)) ∧
          Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (_ + 2 + 1)) _)
            (cusp (g • c)) ∧
          Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (_ + 2 + 2)) _)
            (cusp (g • a))
        rw [e21, e22]
        exact ⟨tb, tc, ta⟩
    · refine ⟨L', hL', hpL', ?_⟩
      fin_cases i
      · change Tendsto L' (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (_ + 0)) _)
          (cusp (g • a)) ∧
          Tendsto L' (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (_ + 0 + 1)) _)
            (cusp (g • c)) ∧
          Tendsto L' (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (_ + 0 + 2)) _)
            (cusp (g • d))
        rw [add_zero]
        exact ⟨ta', tc', td'⟩
      · change Tendsto L' (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (_ + 1)) _)
          (cusp (g • c)) ∧
          Tendsto L' (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (_ + 1 + 1)) _)
            (cusp (g • d)) ∧
          Tendsto L' (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (_ + 1 + 2)) _)
            (cusp (g • a))
        rw [e11, e12]
        exact ⟨tc', td', ta'⟩
      · change Tendsto L' (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (_ + 2)) _)
          (cusp (g • d)) ∧
          Tendsto L' (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (_ + 2 + 1)) _)
            (cusp (g • a)) ∧
          Tendsto L' (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (_ + 2 + 2)) _)
            (cusp (g • c))
        rw [e21, e22]
        exact ⟨td', ta', tc'⟩
  · -- a corner away from the translates of the square keeps its face and its lift
    have hold : flipCorner G π a b c d (v, x, y) = π (v, x, y) :=
      flipCorner_of_not π fun ⟨e, i, g, hq⟩ => h.not_isCorner_smul_newCorner e i g hq hco
    obtain ⟨o3, o4⟩ := hout v x y hco m1 m2 m3
    obtain ⟨L, hL, hpL, t⟩ := hlift v x y hco
    rw [hold]
    refine ⟨L, hL, fun z => ?_, t⟩
    rw [T₀.diagonalExchange_faceMap_of_ne hf hd o3 o4]
    exact hpL z

/-- **A diagonal exchange keeps the universal cover.**  For a square `a b c d` of `T` cut by a
lift `b d` of the edge `k`, none of whose sides is a lift of `k`, the labelling
`T.flipLabel k a c` of the diagonal exchange is the lift of an ideal triangulation of the
surface `S` to the same universal cover, with the same cusps. -/
theorem isLiftOfSurface_flipLabel (h : T.IsFlippableSquare k a b c d) :
    IsLiftOfSurface G p cusp (T.flipLabel k a c) := by
  obtain ⟨n, T₀, π, h1, h2, h3, h4, h5⟩ := T.exists_surface
  obtain ⟨hf, hd, -, hout, c1, c2, c3, c4⟩ := h.corner_map_flipLabel T₀ π h1 h2 h3 h4
  exact ⟨n, T₀.diagonalExchange hf hd, flipCorner G π a b c d, c1, c2, c3, c4,
    h.lift_flipLabel T₀ π h4 hf hd hout h5⟩

/-- The triangulation of the surface under a diagonal exchange.  Let the lifted faces of `T`
modulo the group be the faces of the ideal triangulation `T₀` of the surface `S`, through the
map `π` of corners, and let every corner `(v, x, y)` of `T` have a continuous lift to the
universal cover of the characteristic map of its face which runs into the cusps `v`, `x`, `y` at
the vertices of the triangle.  For a square `a b c d` of `T` cut by a lift `b d` of the edge
`k`, none of whose sides is a lift of `k`, the labelling `T.flipLabel k a c` of the diagonal
exchange is in the same way the lift of a diagonal exchange of `T₀` in the two faces under the
lifted faces `d a b` and `b c d`, which are different faces with the edge `k` for common
side. -/
theorem exists_corner_map_lift_flipLabel (h : T.IsFlippableSquare k a b c d) {n : ℕ}
    (T₀ : Surface.IdealTriangulation S (Fin n) ι) (π : C × C × C → Fin n × Fin 3)
    (h1 : ∀ v x y : C, IsCorner T.label v x y →
      T.label s(v, x) = some (T₀.side (π (v, x, y)).1 (π (v, x, y)).2))
    (h2 : ∀ v x y : C, IsCorner T.label v x y →
      π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1))
    (h3 : ∀ q : Fin n × Fin 3, ∃ v x y : C, IsCorner T.label v x y ∧ π (v, x, y) = q)
    (h4 : ∀ v x y v' x' y' : C, IsCorner T.label v x y → IsCorner T.label v' x' y' →
      (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y')))
    (hlift : ∀ v x y : C, IsCorner T.label v x y →
        ∃ L : idealTriangle → E, Continuous L ∧
          (∀ z, p (L z) = T₀.faceMap (π (v, x, y)).1 z) ∧
          Tendsto L (vertexFilter (π (v, x, y)).2) (cusp v) ∧
          Tendsto L (vertexFilter ((π (v, x, y)).2 + 1)) (cusp x) ∧
          Tendsto L (vertexFilter ((π (v, x, y)).2 + 2)) (cusp y)) :
    ∃ (T₀' : Surface.IdealTriangulation S (Fin n) ι) (π' : C × C × C → Fin n × Fin 3),
      (π (b, d, a)).1 ≠ (π (d, b, c)).1 ∧ T₀.side (π (b, d, a)).1 (π (b, d, a)).2 = k ∧
      T₀.IsDiagonalExchange T₀' (π (b, d, a)).1 (π (b, d, a)).2 (π (d, b, c)).1 (π (d, b, c)).2 ∧
      (∀ v x y : C, IsCorner (T.flipLabel k a c) v x y →
        T.flipLabel k a c s(v, x) = some (T₀'.side (π' (v, x, y)).1 (π' (v, x, y)).2)) ∧
      (∀ v x y : C, IsCorner (T.flipLabel k a c) v x y →
        π' (x, y, v) = ((π' (v, x, y)).1, (π' (v, x, y)).2 + 1)) ∧
      (∀ q : Fin n × Fin 3, ∃ v x y : C, IsCorner (T.flipLabel k a c) v x y ∧ π' (v, x, y) = q) ∧
      (∀ v x y v' x' y' : C, IsCorner (T.flipLabel k a c) v x y →
        IsCorner (T.flipLabel k a c) v' x' y' →
        (π' (v, x, y) = π' (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y'))) ∧
      ∀ v x y : C, IsCorner (T.flipLabel k a c) v x y →
        ∃ L : idealTriangle → E, Continuous L ∧
          (∀ z, p (L z) = T₀'.faceMap (π' (v, x, y)).1 z) ∧
          Tendsto L (vertexFilter (π' (v, x, y)).2) (cusp v) ∧
          Tendsto L (vertexFilter ((π' (v, x, y)).2 + 1)) (cusp x) ∧
          Tendsto L (vertexFilter ((π' (v, x, y)).2 + 2)) (cusp y) := by
  obtain ⟨hf, hd, s1, hout, c1, c2, c3, c4⟩ := h.corner_map_flipLabel T₀ π h1 h2 h3 h4
  exact ⟨T₀.diagonalExchange hf hd, flipCorner G π a b c d, hf, s1,
    T₀.isDiagonalExchange_diagonalExchange hf hd, c1, c2, c3, c4,
    h.lift_flipLabel T₀ π h4 hf hd hout hlift⟩

end IsFlippableSquare

omit [IsFareyAction G C] in
/-- **A diagonal exchange of lifted triangulations is a diagonal exchange on the surface.**  Let
the lifted faces of `T` modulo the group be the faces of the ideal triangulation `T₀` of the
surface `S`, through the map `π` of corners, and let every corner `(v, x, y)` of `T` have a
continuous lift to the universal cover of the characteristic map of its face which runs into the
cusps `v`, `x`, `y` at the vertices of the triangle.  Let `T'` differ from `T` by a diagonal
exchange in the edge `i`.  Then `T'` is in the same way the lift of an ideal triangulation `T₀'`
of `S` which is obtained from `T₀` by the diagonal exchange in two different faces along their
common side `i`. -/
theorem IsFlip.exists_corner_map_lift {T T' : IdealTriangulation G p cusp ι} {i : ι}
    (hf : T.IsFlip T' i) {n : ℕ}
    (T₀ : Surface.IdealTriangulation S (Fin n) ι) (π : C × C × C → Fin n × Fin 3)
    (h1 : ∀ v x y : C, IsCorner T.label v x y →
      T.label s(v, x) = some (T₀.side (π (v, x, y)).1 (π (v, x, y)).2))
    (h2 : ∀ v x y : C, IsCorner T.label v x y →
      π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1))
    (h3 : ∀ q : Fin n × Fin 3, ∃ v x y : C, IsCorner T.label v x y ∧ π (v, x, y) = q)
    (h4 : ∀ v x y v' x' y' : C, IsCorner T.label v x y → IsCorner T.label v' x' y' →
      (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y')))
    (hlift : ∀ v x y : C, IsCorner T.label v x y →
        ∃ L : idealTriangle → E, Continuous L ∧
          (∀ z, p (L z) = T₀.faceMap (π (v, x, y)).1 z) ∧
          Tendsto L (vertexFilter (π (v, x, y)).2) (cusp v) ∧
          Tendsto L (vertexFilter ((π (v, x, y)).2 + 1)) (cusp x) ∧
          Tendsto L (vertexFilter ((π (v, x, y)).2 + 2)) (cusp y)) :
    ∃ (T₀' : Surface.IdealTriangulation S (Fin n) ι) (π' : C × C × C → Fin n × Fin 3)
      (f₁ f₂ : Fin n) (k₁ k₂ : Fin 3),
      f₁ ≠ f₂ ∧ T₀.side f₁ k₁ = i ∧ T₀.IsDiagonalExchange T₀' f₁ k₁ f₂ k₂ ∧
      (∀ v x y : C, IsCorner T'.label v x y →
        T'.label s(v, x) = some (T₀'.side (π' (v, x, y)).1 (π' (v, x, y)).2)) ∧
      (∀ v x y : C, IsCorner T'.label v x y →
        π' (x, y, v) = ((π' (v, x, y)).1, (π' (v, x, y)).2 + 1)) ∧
      (∀ q : Fin n × Fin 3, ∃ v x y : C, IsCorner T'.label v x y ∧ π' (v, x, y) = q) ∧
      (∀ v x y v' x' y' : C, IsCorner T'.label v x y → IsCorner T'.label v' x' y' →
        (π' (v, x, y) = π' (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y'))) ∧
      ∀ v x y : C, IsCorner T'.label v x y →
        ∃ L : idealTriangle → E, Continuous L ∧
          (∀ z, p (L z) = T₀'.faceMap (π' (v, x, y)).1 z) ∧
          Tendsto L (vertexFilter (π' (v, x, y)).2) (cusp v) ∧
          Tendsto L (vertexFilter ((π' (v, x, y)).2 + 1)) (cusp x) ∧
          Tendsto L (vertexFilter ((π' (v, x, y)).2 + 2)) (cusp y) := by
  have := T.isFareyAction
  obtain ⟨a, b, c, d, h, hlab⟩ := hf.exists_isFlippableSquare
  obtain ⟨T₀', π', hne, hside, hex, c1, c2, c3, c4, c5⟩ :=
    h.exists_corner_map_lift_flipLabel T₀ π h1 h2 h3 h4 hlift
  rw [← hlab] at c1 c2 c3 c4 c5
  exact ⟨T₀', π', _, _, _, _, hne, hside, hex, c1, c2, c3, c4, c5⟩

end IdealTriangulation

end FareySet
