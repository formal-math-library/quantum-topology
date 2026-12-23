/-
The closed polygons of a polygonal link as closed paths of period `2π`, and their roundings.
-/
import Canon.Lemmas.Diagram.PolygonComponents
import Canon.Lemmas.Diagram.PolygonCurve
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Knot.PLPath

/-!
# The polygons of a polygonal link as closed paths

A closed polygon with vertices `w 0, …, w n` in `ℝ³` is run through by a path of period `n + 1`,
one unit of time for each edge (`Diagram.polygonRun w`), and, after a change of the unit, by a
path of period `2π` (`Diagram.polygonLoop w`), the period of the components of a link
(`Knot.Link`).  The second path is piecewise linear (`Knot.IsPLPath`), and the paths of a
polygonal link form an injective family.

* `Diagram.polygonAngle n t`: the parameter of period `2π` of the time `t` of period `n + 1`.
* `Diagram.polygonRun w`, `Diagram.polygonLoop w`: the two paths.
* `Diagram.polygonPosition m j t`: the position, an edge and a parameter on it, of the `j`-th
  polygon at the time `t`; `Diagram.sameParam_polygonAngle_iff`: two times give the same point of
  the circles exactly when they give the same position.
* `Diagram.isPLPath_polygonLoop`, `Diagram.continuous_polygonLoop`,
  `Diagram.polygonLoop_periodic`, `Diagram.polygonLoop_injective`,
  `Diagram.exists_locDir_polygonLoop`.
* `Diagram.IsRounding v L r`: the link `L` runs along the polygons `v` except within the time
  `r` of the vertices, where it rounds the corners in such a way that its shadow gets no new
  double point; `Diagram.IsRounding.hasDerivAt`: its velocity on the edges.
* `Diagram.exists_monoRate_polygonLoop_vertex`: if the shadows of two points of the link coincide
  only inside two edges with crossing shadows, the path advances in a horizontal direction along
  the two edges at every vertex; `Diagram.norm_polygonRun_sub_le`: the speed of the path is at
  most the length of the longest edge.
-/

open Set

open scoped Manifold ContDiff

namespace Diagram

variable {n : ℕ}

/-! ### Times and angles -/

/-- The parameter of period `2π` that corresponds to the time `t` on a closed polygon with `n + 1`
edges, each edge taking one unit of time. -/
noncomputable def polygonAngle (n : ℕ) (t : ℝ) : ℝ := 2 * Real.pi * t / (n + 1)

/-- The difference of two angles is proportional to the difference of the times. -/
theorem polygonAngle_sub (n : ℕ) (s t : ℝ) :
    polygonAngle n s - polygonAngle n t = 2 * Real.pi / (n + 1) * (s - t) := by
  unfold polygonAngle
  ring

/-- A whole number of turns of the polygon is a whole number of periods `2π`. -/
theorem polygonAngle_add_int_mul (n : ℕ) (t : ℝ) (z : ℤ) :
    polygonAngle n (t + z * ((n : ℝ) + 1)) = polygonAngle n t + z * (2 * Real.pi) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  unfold polygonAngle
  field_simp

/-- The angle grows with the time. -/
theorem polygonAngle_strictMono (n : ℕ) : StrictMono (polygonAngle n) := by
  intro s t hst
  have h := polygonAngle_sub n t s
  have hc : 0 < 2 * Real.pi / ((n : ℝ) + 1) := div_pos Real.two_pi_pos (by positivity)
  have : 0 < polygonAngle n t - polygonAngle n s := by
    rw [h]
    exact mul_pos hc (sub_pos.2 hst)
  linarith

/-- The time of an angle. -/
theorem polygonAngle_mul_div (n : ℕ) (θ : ℝ) :
    polygonAngle n (θ * ((n : ℝ) + 1) / (2 * Real.pi)) = θ := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold polygonAngle
  field_simp

/-- The angle of a time, turned back into a time. -/
theorem polygonAngle_mul_div' (n : ℕ) (t : ℝ) :
    polygonAngle n t * ((n : ℝ) + 1) / (2 * Real.pi) = t := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold polygonAngle
  field_simp

/-! ### The path of period `n + 1` -/

section Run

variable (w : Fin (n + 1) → EuclideanSpace ℝ (Fin 3))

/-- The closed polygon through `w 0, …, w n` as a path of period `n + 1` in `ℝ³`: at the time
`i + s`, with `0 ≤ s < 1`, the path is at the position `s` of the edge from `w i` to
`w (i + 1)`. -/
noncomputable def polygonRun (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Knot.polygonPath w (polygonEdgeAt n t, Int.fract t)

/-- The curve `Diagram.polygonCurve w` is the path `Diagram.polygonRun w` in the coordinates
`Knot.spaceComplexReal`. -/
theorem polygonCurve_eq_polygonRun (t : ℝ) :
    polygonCurve w t = Knot.spaceComplexReal (polygonRun w t) := rfl

/-- From the time `⌊t⌋` to the time `⌊t⌋ + 1`, both included, the path runs along the edge at
the time `t`. -/
theorem polygonRun_of_floor_le (t : ℝ) {x : ℝ} (h0 : (⌊t⌋ : ℝ) ≤ x) (h1 : x ≤ ⌊t⌋ + 1) :
    polygonRun w x = AffineMap.lineMap (w (polygonEdgeAt n t)) (w (polygonEdgeAt n t + 1))
      (x - ⌊t⌋) := by
  rcases h1.lt_or_eq with h1 | h1
  · have hf : ⌊x⌋ = ⌊t⌋ := by
      rw [Int.floor_eq_iff]
      exact ⟨h0, h1⟩
    unfold polygonRun Knot.polygonPath
    rw [polygonEdgeAt_of_floor_eq hf]
    unfold Int.fract
    rw [hf]
  · have hx : x = ((⌊t⌋ + 1 : ℤ) : ℝ) := by
      push_cast
      exact h1
    have hf : ⌊x⌋ = ⌊t⌋ + 1 := by
      rw [hx, Int.floor_intCast]
    have he : polygonEdgeAt n x = polygonEdgeAt n t + 1 := by
      rw [← polygonEdgeAt_add_one]
      apply polygonEdgeAt_of_floor_eq
      rw [hf, Int.floor_add_one]
    have hfr : Int.fract x = 0 := by
      rw [hx, Int.fract_intCast]
    unfold polygonRun Knot.polygonPath
    rw [he, hfr, h1]
    simp

/-- The path at the time `t`. -/
theorem polygonRun_eq (t : ℝ) :
    polygonRun w t = AffineMap.lineMap (w (polygonEdgeAt n t)) (w (polygonEdgeAt n t + 1))
      (Int.fract t) := rfl

/-- The path has period `n + 1`. -/
theorem polygonRun_periodic : Function.Periodic (polygonRun w) ((n : ℝ) + 1) := by
  intro t
  have hfr : Int.fract (t + ((n : ℝ) + 1)) = Int.fract t := by
    have : t + ((n : ℝ) + 1) = t + ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [this, Int.fract_add_natCast]
  unfold polygonRun
  rw [polygonEdgeAt_add_period, hfr]

/-- On an interval that contains no whole time in its interior the path is affine. -/
theorem polygonRun_affine {a b : ℝ} (hab : a < b) (hfree : ∀ z : ℤ, ¬ (a < z ∧ (z : ℝ) < b))
    {x : ℝ} (hx : x ∈ Icc a b) :
    polygonRun w x = polygonRun w a + ((x - a) / (b - a)) • (polygonRun w b - polygonRun w a) := by
  have hfa : (⌊a⌋ : ℝ) ≤ a := Int.floor_le a
  have hb : b ≤ ⌊a⌋ + 1 := by
    by_contra hcon
    push Not at hcon
    exact hfree (⌊a⌋ + 1) ⟨by push_cast; exact Int.lt_floor_add_one a, by push_cast; exact hcon⟩
  rw [polygonRun_of_floor_le w a (hfa.trans hx.1) (hx.2.trans hb),
    polygonRun_of_floor_le w a hfa (hab.le.trans hb),
    polygonRun_of_floor_le w a (hfa.trans hab.le) hb]
  simp only [AffineMap.lineMap_apply_module']
  have hne : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have e : x - ⌊a⌋ = (a - ⌊a⌋) + (x - a) / (b - a) * ((b - ⌊a⌋) - (a - ⌊a⌋)) := by
    field_simp
    ring
  rw [e]
  module

end Run

/-! ### The path of period `2π` -/

section Loop

variable (w : Fin (n + 1) → EuclideanSpace ℝ (Fin 3))

/-- The closed polygon through `w 0, …, w n` as a path of period `2π` in `ℝ³`: the path
`Diagram.polygonRun w`, each edge taking the time `2π / (n + 1)`. -/
noncomputable def polygonLoop (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  polygonRun w (θ * ((n : ℝ) + 1) / (2 * Real.pi))

/-- The path of period `2π` at the angle of the time `t` is the path of period `n + 1` at the
time `t`. -/
theorem polygonLoop_polygonAngle (t : ℝ) : polygonLoop w (polygonAngle n t) = polygonRun w t := by
  unfold polygonLoop
  rw [polygonAngle_mul_div']

/-- The path has period `2π`. -/
theorem polygonLoop_periodic : Function.Periodic (polygonLoop w) (2 * Real.pi) := by
  intro θ
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have e : (θ + 2 * Real.pi) * ((n : ℝ) + 1) / (2 * Real.pi) =
      θ * ((n : ℝ) + 1) / (2 * Real.pi) + ((n : ℝ) + 1) := by
    field_simp
  unfold polygonLoop
  rw [e, polygonRun_periodic]

/-- The angles of the vertices of a closed polygon with `n + 1` edges. -/
def polygonBreaks (n : ℕ) : Set ℝ := range fun z : ℤ => polygonAngle n z

/-- The path of period `2π` around a closed polygon is piecewise linear, with break points at the
angles of the vertices. -/
theorem isPLPath_polygonLoop :
    Knot.IsPLPath (polygonBreaks n) (2 * Real.pi / ((n : ℝ) + 1)) (polygonLoop w) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hc : 0 < 2 * Real.pi / ((n : ℝ) + 1) := div_pos hπ hn
  refine ⟨?_, fun a b hab hfree x hx => ?_⟩
  · rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩ hlt
    have hz : z < z' := by
      by_contra hcon
      push Not at hcon
      have : polygonAngle n z' ≤ polygonAngle n z :=
        (polygonAngle_strictMono n).monotone (by exact_mod_cast hcon)
      exact absurd hlt (not_lt.2 this)
    have h1 : (1 : ℝ) ≤ (z' : ℝ) - z := by
      have : z + 1 ≤ z' := hz
      have : ((z + 1 : ℤ) : ℝ) ≤ z' := by exact_mod_cast this
      push_cast at this
      linarith
    show 2 * Real.pi / ((n : ℝ) + 1) ≤ polygonAngle n z' - polygonAngle n z
    rw [polygonAngle_sub]
    nlinarith
  · have hcpos : 0 < ((n : ℝ) + 1) / (2 * Real.pi) := div_pos hn hπ
    have key : ∀ y : ℝ, y * ((n : ℝ) + 1) / (2 * Real.pi) = y * (((n : ℝ) + 1) / (2 * Real.pi)) :=
      fun y => by ring
    have hfree' : ∀ z : ℤ, ¬ (a * ((n : ℝ) + 1) / (2 * Real.pi) < z ∧
        (z : ℝ) < b * ((n : ℝ) + 1) / (2 * Real.pi)) := by
      rintro z ⟨h1, h2⟩
      have hmem : polygonAngle n z ∈ Ioo a b ∩ polygonBreaks n := by
        refine ⟨⟨?_, ?_⟩, z, rfl⟩
        · have := polygonAngle_strictMono n h1
          rwa [polygonAngle_mul_div] at this
        · have := polygonAngle_strictMono n h2
          rwa [polygonAngle_mul_div] at this
      rw [hfree] at hmem
      exact hmem
    have hab' : a * ((n : ℝ) + 1) / (2 * Real.pi) < b * ((n : ℝ) + 1) / (2 * Real.pi) := by
      rw [key, key]
      exact mul_lt_mul_of_pos_right hab hcpos
    have hx' : x * ((n : ℝ) + 1) / (2 * Real.pi) ∈
        Icc (a * ((n : ℝ) + 1) / (2 * Real.pi)) (b * ((n : ℝ) + 1) / (2 * Real.pi)) := by
      rw [key, key, key]
      exact ⟨mul_le_mul_of_nonneg_right hx.1 hcpos.le, mul_le_mul_of_nonneg_right hx.2 hcpos.le⟩
    have h := polygonRun_affine w hab' hfree' hx'
    have e : (x * ((n : ℝ) + 1) / (2 * Real.pi) - a * ((n : ℝ) + 1) / (2 * Real.pi)) /
        (b * ((n : ℝ) + 1) / (2 * Real.pi) - a * ((n : ℝ) + 1) / (2 * Real.pi)) =
        (x - a) / (b - a) := by
      have hne : b - a ≠ 0 := (sub_pos.2 hab).ne'
      have hπ' : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
    rw [e] at h
    exact h

/-- The path of period `2π` around a closed polygon is continuous. -/
theorem continuous_polygonLoop : Continuous (polygonLoop w) :=
  (isPLPath_polygonLoop w).continuous (div_pos Real.two_pi_pos (by positivity))

end Loop

/-! ### The polygons of a polygonal link -/

section Link

variable {k : ℕ} {m : Fin k → ℕ}

/-- The position of the `j`-th polygon at the time `t`: the edge that is run through at this
time, and the parameter on the edge. -/
noncomputable def polygonPosition (m : Fin k → ℕ) (j : Fin k) (t : ℝ) :
    (Σ j : Fin k, Fin (m j + 1)) × ℝ :=
  (⟨j, polygonEdgeAt (m j) t⟩, Int.fract t)

/-- The parameter of the position at a time lies in `[0, 1)`. -/
theorem polygonPosition_mem (j : Fin k) (t : ℝ) :
    polygonPosition m j t ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1 :=
  ⟨mem_univ _, Int.fract_nonneg t, Int.fract_lt_one t⟩

/-- The path around the `j`-th polygon is, at the time `t`, at the point of the position at this
time. -/
theorem polygonRun_eq_polygonPoint (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3))
    (j : Fin k) (t : ℝ) : polygonRun (v j) t = polygonPoint v (polygonPosition m j t) := rfl

/-- The position at the place of a position is this position. -/
theorem polygonPosition_polygonPlace {p : (Σ j : Fin k, Fin (m j + 1)) × ℝ}
    (hp : p.2 ∈ Ico (0 : ℝ) 1) : polygonPosition m p.1.1 (polygonPlace p) = p := by
  obtain ⟨⟨j, i⟩, s⟩ := p
  simp only [polygonPosition, polygonPlace]
  rw [polygonEdgeAt_natCast_add i hp, Int.fract_natCast_add, Int.fract_eq_self.2 ⟨hp.1, hp.2⟩]

/-- The place of the position at the time `t` is the time `t` up to whole turns. -/
theorem exists_polygonPlace_polygonPosition (j : Fin k) (t : ℝ) :
    ∃ z : ℤ, polygonPlace (polygonPosition m j t) = t + z * ((m j : ℝ) + 1) := by
  refine ⟨-(⌊t⌋ / ((m j : ℤ) + 1)), ?_⟩
  have h1 : (((polygonEdgeAt (m j) t : ℕ) : ℤ) : ℝ) =
      ((⌊t⌋ % ((m j : ℤ) + 1) : ℤ) : ℝ) := by
    rw [polygonEdgeAt_coe]
  have h2 := Int.emod_add_mul_ediv ⌊t⌋ ((m j : ℤ) + 1)
  have h3 : ((⌊t⌋ % ((m j : ℤ) + 1) : ℤ) : ℝ) + (((m j : ℤ) + 1 : ℤ) : ℝ) *
      ((⌊t⌋ / ((m j : ℤ) + 1) : ℤ) : ℝ) = (⌊t⌋ : ℝ) := by
    exact_mod_cast h2
  have h4 := Int.floor_add_fract t
  simp only [polygonPosition, polygonPlace]
  push_cast at h1 h3 ⊢
  rw [h1]
  linarith

/-- Two times give the same position exactly when they are times on the same polygon that differ
by a whole number of turns. -/
theorem polygonPosition_eq_iff {i j : Fin k} {s t : ℝ} :
    polygonPosition m i s = polygonPosition m j t ↔
      i = j ∧ ∃ z : ℤ, s - t = z * ((m j : ℝ) + 1) := by
  constructor
  · intro h
    have hij : i = j := congrArg (fun p => p.1.1) h
    subst hij
    refine ⟨rfl, ?_⟩
    have he : polygonEdgeAt (m i) s = polygonEdgeAt (m i) t := by
      have := congrArg Prod.fst h
      simpa [polygonPosition] using this
    have hfr : Int.fract s = Int.fract t := congrArg Prod.snd h
    obtain ⟨z, hz⟩ := polygonEdgeAt_eq_iff.1 he
    refine ⟨-z, ?_⟩
    have h1 := Int.floor_add_fract s
    have h2 := Int.floor_add_fract t
    have h3 : (⌊t⌋ : ℝ) = ⌊s⌋ + z * ((m i : ℝ) + 1) := by exact_mod_cast hz
    push_cast
    linarith
  · rintro ⟨rfl, z, hz⟩
    have hs : s = t + ((z * ((m i : ℤ) + 1) : ℤ) : ℝ) := by
      push_cast
      linarith
    have he : polygonEdgeAt (m i) s = polygonEdgeAt (m i) t := by
      refine (polygonEdgeAt_eq_iff.2 ⟨z, ?_⟩).symm
      rw [hs, Int.floor_add_intCast]
    have hfr : Int.fract s = Int.fract t := by
      rw [hs, Int.fract_add_intCast]
    simp only [polygonPosition, he, hfr]

/-- The angles of two times are the same point of the circles exactly when the two times give the
same position. -/
theorem sameParam_polygonAngle_iff {i j : Fin k} {s t : ℝ} :
    SameParam i j (polygonAngle (m i) s) (polygonAngle (m j) t) ↔
      polygonPosition m i s = polygonPosition m j t := by
  rw [polygonPosition_eq_iff]
  unfold SameParam
  refine and_congr_right fun hij => ?_
  subst hij
  have hn : (0 : ℝ) < (m i : ℝ) + 1 := by positivity
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  refine exists_congr fun z => ?_
  rw [polygonAngle_sub]
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    rw [h]
    field_simp

/-- The path of period `2π` around the `j`-th polygon, at the angle of the time `t`, is at the
point of the position at this time. -/
theorem polygonLoop_polygonAngle_eq_polygonPoint
    (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)) (j : Fin k) (t : ℝ) :
    polygonLoop (v j) (polygonAngle (m j) t) = polygonPoint v (polygonPosition m j t) :=
  polygonLoop_polygonAngle (v j) t

/-- The paths of period `2π` around the polygons of a polygonal link form an injective family:
they take the same value only at the same point of the same circle. -/
theorem polygonLoop_injective {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
    (hv : InjOn (polygonPoint v) (univ ×ˢ Ico (0 : ℝ) 1)) (i j : Fin k) (s t : ℝ)
    (h : polygonLoop (v i) s = polygonLoop (v j) t) :
    i = j ∧ ∃ z : ℤ, s - t = z * (2 * Real.pi) := by
  have hs := polygonAngle_mul_div (m i) s
  have ht := polygonAngle_mul_div (m j) t
  rw [← hs, ← ht, polygonLoop_polygonAngle_eq_polygonPoint,
    polygonLoop_polygonAngle_eq_polygonPoint] at h
  have hpos := hv (polygonPosition_mem _ _) (polygonPosition_mem _ _) h
  have := sameParam_polygonAngle_iff.2 hpos
  rwa [hs, ht] at this

/-- The paths of period `2π` around the polygons of a polygonal link advance in some direction on
every interval of a fixed length. -/
theorem exists_locDir_polygonLoop {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
    (hv : InjOn (polygonPoint v) (univ ×ˢ Ico (0 : ℝ) 1)) :
    ∃ δ, 0 < δ ∧ ∀ j, Knot.LocDir (polygonLoop (v j)) δ := by
  have hγ : ∀ j : Fin k, 0 < 2 * Real.pi / ((m j : ℝ) + 1) / 2 := fun j => by positivity
  obtain ⟨δ, hδ, hle⟩ := Knot.exists_pos_forall_le_of_finite _ hγ
  refine ⟨δ, hδ, fun j s => ?_⟩
  have hm : (2 : ℝ) ≤ m j := by
    exact_mod_cast Knot.two_le_of_injOn_polygonPath (injOn_polygonPath_of_injOn hv j)
  have hlt : 2 * Real.pi / ((m j : ℝ) + 1) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  obtain ⟨w, μ, hμ, hmono⟩ := (isPLPath_polygonLoop (v j)).locDir (by positivity) hlt
    (fun s t h => (polygonLoop_injective hv j j s t h).2) s
  exact ⟨w, μ, hμ, hmono.mono le_rfl (by linarith [hle j])⟩

/-! ### Roundings -/

/-- The link `L` is a rounding of the polygonal link with vertex lists `v`, of size `r`: each
component of `L` runs along the corresponding polygon, at the same times, except within the time
`r` before and after the vertices; the shadow of `L` is an immersed curve; and two different
points of the circles at which the shadow of `L` passes through the same point of the plane lie
on the straight parts, further than the time `2 * r` from the vertices.  The times are those of
`Diagram.polygonRun`, one unit for each edge, turned into parameters of `L` by
`Diagram.polygonAngle`. -/
structure IsRounding (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3))
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k) (r : ℝ) :
    Prop where
  /-- The size is positive. -/
  pos : 0 < r
  /-- The size is small. -/
  lt : r < 1 / 8
  /-- Away from the vertices the link runs along the polygons. -/
  apply_eq : ∀ j t, Int.fract t ∈ Icc r (1 - r) →
    L j (polygonAngle (m j) t) = polygonLoop (v j) (polygonAngle (m j) t)
  /-- The shadow of the link is immersed. -/
  vertProj_deriv_ne : ∀ j θ, vertProj (deriv (L j) θ) ≠ 0
  /-- The double points of the shadow of the link lie on the straight parts. -/
  fract_mem : ∀ i j s t,
    vertProj (L i (polygonAngle (m i) s)) = vertProj (L j (polygonAngle (m j) t)) →
    ¬ SameParam i j (polygonAngle (m i) s) (polygonAngle (m j) t) →
    Int.fract s ∈ Ioo (2 * r) (1 - 2 * r)

/-- On the straight parts a rounding of a polygonal link is at the points of the polygons. -/
theorem IsRounding.apply_eq_polygonPoint
    {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k} {r : ℝ}
    (h : IsRounding v L r) (j : Fin k) {t : ℝ} (ht : Int.fract t ∈ Icc r (1 - r)) :
    L j (polygonAngle (m j) t) = polygonPoint v (polygonPosition m j t) := by
  rw [h.apply_eq j t ht, polygonLoop_polygonAngle_eq_polygonPoint]

/-- On the straight parts the velocity of a rounding of a polygonal link is the vector of the
edge, times the number of edges that are run through in a unit of the parameter. -/
theorem IsRounding.hasDerivAt {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k} {r : ℝ}
    (h : IsRounding v L r) (j : Fin k) {t : ℝ} (ht : Int.fract t ∈ Ioo r (1 - r)) :
    HasDerivAt (L j)
      ((((m j : ℝ) + 1) / (2 * Real.pi)) •
        (v j (polygonEdgeAt (m j) t + 1) - v j (polygonEdgeAt (m j) t)))
      (polygonAngle (m j) t) := by
  have hn : (0 : ℝ) < (m j : ℝ) + 1 := by positivity
  have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  set c : ℝ := ((m j : ℝ) + 1) / (2 * Real.pi) with hc
  have hcpos : 0 < c := div_pos hn hπ
  set P := v j (polygonEdgeAt (m j) t) with hP
  set Q := v j (polygonEdgeAt (m j) t + 1) with hQ
  -- the affine path along the edge
  have hd : HasDerivAt (fun θ : ℝ => P + (θ * c - ⌊t⌋) • (Q - P)) (c • (Q - P))
      (polygonAngle (m j) t) := by
    have h1 : HasDerivAt (fun θ : ℝ => θ * c - ⌊t⌋) c (polygonAngle (m j) t) := by
      simpa using ((hasDerivAt_id (polygonAngle (m j) t)).mul_const c).sub_const (⌊t⌋ : ℝ)
    simpa using (h1.smul_const (Q - P)).const_add P
  refine hd.congr_of_eventuallyEq ?_
  have hopen : IsOpen {θ : ℝ | θ * c ∈ Ioo ((⌊t⌋ : ℝ) + r) (⌊t⌋ + 1 - r)} :=
    isOpen_Ioo.preimage (continuous_id.mul continuous_const)
  have ht0 : polygonAngle (m j) t * c = t := by
    rw [hc, ← mul_div_assoc]
    exact polygonAngle_mul_div' (m j) t
  have hmem : polygonAngle (m j) t * c ∈ Ioo ((⌊t⌋ : ℝ) + r) (⌊t⌋ + 1 - r) := by
    rw [ht0]
    have := Int.floor_add_fract t
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  filter_upwards [hopen.mem_nhds hmem] with θ hθ
  have hθ' : θ * c ∈ Ioo ((⌊t⌋ : ℝ) + r) (⌊t⌋ + 1 - r) := hθ
  have hfl : ⌊θ * c⌋ = ⌊t⌋ := by
    rw [Int.floor_eq_iff]
    exact ⟨by linarith [hθ'.1, h.pos], by linarith [hθ'.2, h.pos]⟩
  have hfr : Int.fract (θ * c) ∈ Icc r (1 - r) := by
    unfold Int.fract
    rw [hfl]
    exact ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩
  have hang : polygonAngle (m j) (θ * c) = θ := by
    rw [hc, ← mul_div_assoc]
    exact polygonAngle_mul_div (m j) θ
  have h1 := h.apply_eq j (θ * c) hfr
  rw [hang] at h1
  rw [h1, ← hang, polygonLoop_polygonAngle, hang,
    polygonRun_of_floor_le (v j) t (by linarith [hθ'.1, h.pos]) (by linarith [hθ'.2, h.pos]),
    AffineMap.lineMap_apply_module']
  module

end Link

/-! ### The shadows of the two edges at a vertex -/

section Shadow

open scoped InnerProductSpace

variable {k : ℕ} {m : Fin k → ℕ} {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}

/-- Two vectors of the plane that are not zero and do not point in opposite directions have
positive inner products with one and the same vector. -/
theorem exists_pos_of_not_opposite {x₁ y₁ x₂ y₂ : ℝ} (h₁ : x₁ ^ 2 + y₁ ^ 2 ≠ 0)
    (h₂ : x₂ ^ 2 + y₂ ^ 2 ≠ 0)
    (hopp : ∀ A B : ℝ, 0 < A → 0 < B → ¬ (A * x₁ + B * x₂ = 0 ∧ A * y₁ + B * y₂ = 0)) :
    ∃ p q : ℝ, 0 < x₁ * p + y₁ * q ∧ 0 < x₂ * p + y₂ * q := by
  have hp₁ : 0 < x₁ ^ 2 + y₁ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h₁)
  have hp₂ : 0 < x₂ ^ 2 + y₂ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h₂)
  obtain ⟨n₁, hn₁0, hs₁⟩ : ∃ n₁ : ℝ, 0 < n₁ ∧ n₁ ^ 2 = x₁ ^ 2 + y₁ ^ 2 :=
    ⟨Real.sqrt (x₁ ^ 2 + y₁ ^ 2), Real.sqrt_pos.2 hp₁, Real.sq_sqrt hp₁.le⟩
  obtain ⟨n₂, hn₂0, hs₂⟩ : ∃ n₂ : ℝ, 0 < n₂ ∧ n₂ ^ 2 = x₂ ^ 2 + y₂ ^ 2 :=
    ⟨Real.sqrt (x₂ ^ 2 + y₂ ^ 2), Real.sqrt_pos.2 hp₂, Real.sq_sqrt hp₂.le⟩
  have key : 0 < n₁ * n₂ + (x₁ * x₂ + y₁ * y₂) := by
    by_contra hcon
    push Not at hcon
    have hnn : 0 < n₁ * n₂ := mul_pos hn₁0 hn₂0
    -- the two vectors are parallel
    have hlag : (x₁ * x₂ + y₁ * y₂) ^ 2 + (x₁ * y₂ - y₁ * x₂) ^ 2 = n₁ ^ 2 * n₂ ^ 2 := by
      rw [hs₁, hs₂]
      ring
    have h1 : (n₁ * n₂) ^ 2 ≤ (x₁ * x₂ + y₁ * y₂) ^ 2 := by nlinarith
    have h2 : (x₁ * y₂ - y₁ * x₂) ^ 2 ≤ 0 := by nlinarith
    have hdet : x₁ * y₂ - y₁ * x₂ = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))
    refine hopp (-(x₁ * x₂ + y₁ * y₂)) (x₁ ^ 2 + y₁ ^ 2) (by linarith) hp₁ ⟨?_, ?_⟩
    · linear_combination (-y₁) * hdet
    · linear_combination x₁ * hdet
  refine ⟨n₂ * x₁ + n₁ * x₂, n₂ * y₁ + n₁ * y₂, ?_, ?_⟩
  · have e : x₁ * (n₂ * x₁ + n₁ * x₂) + y₁ * (n₂ * y₁ + n₁ * y₂) =
        n₁ * (n₁ * n₂ + (x₁ * x₂ + y₁ * y₂)) := by
      linear_combination (-n₂) * hs₁
    rw [e]
    exact mul_pos hn₁0 key
  · have e : x₂ * (n₂ * x₁ + n₁ * x₂) + y₂ * (n₂ * y₁ + n₁ * y₂) =
        n₂ * (n₁ * n₂ + (x₁ * x₂ + y₁ * y₂)) := by
      linear_combination (-n₁) * hs₂
    rw [e]
    exact mul_pos hn₂0 key

/-- If no vertex of a polygonal link lies over or under another point of the link, no edge is
vertical. -/
theorem shadow_edge_ne_zero
    (hreg : ∀ p ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1,
      ∀ q ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q) →
        0 < p.2 ∧ polygonTurn v p.1 q.1 ≠ 0)
    (j : Fin k) (e : Fin (m j + 1)) :
    (v j (e + 1) 0 - v j e 0) ^ 2 + (v j (e + 1) 1 - v j e 1) ^ 2 ≠ 0 := by
  intro h
  have h0 : v j (e + 1) 0 - v j e 0 = 0 := by
    nlinarith [sq_nonneg (v j (e + 1) 0 - v j e 0), sq_nonneg (v j (e + 1) 1 - v j e 1)]
  have h1 : v j (e + 1) 1 - v j e 1 = 0 := by
    nlinarith [sq_nonneg (v j (e + 1) 0 - v j e 0), sq_nonneg (v j (e + 1) 1 - v j e 1)]
  have hsh : polygonShadow (polygonPoint v (⟨j, e⟩, (0 : ℝ))) =
      polygonShadow (polygonPoint v (⟨j, e⟩, (1 / 2 : ℝ))) := by
    simp only [polygonShadow, polygonPoint_apply]
    refine Prod.ext ?_ ?_
    · show (1 - 0) * v j e 0 + 0 * v j (e + 1) 0 = (1 - 1 / 2) * v j e 0 + 1 / 2 * v j (e + 1) 0
      linarith
    · show (1 - 0) * v j e 1 + 0 * v j (e + 1) 1 = (1 - 1 / 2) * v j e 1 + 1 / 2 * v j (e + 1) 1
      linarith
  have hne : ((⟨j, e⟩ : Σ j : Fin k, Fin (m j + 1)), (0 : ℝ)) ≠ (⟨j, e⟩, (1 / 2 : ℝ)) := by
    intro h'
    have := congrArg Prod.snd h'
    norm_num at this
  have := (hreg _ ⟨mem_univ _, by norm_num, by norm_num⟩ _ ⟨mem_univ _, by norm_num, by norm_num⟩
    hne hsh).1
  exact lt_irrefl _ this

/-- If the shadows of two points of a polygonal link coincide only inside two edges with crossing
shadows, the shadows of the two edges at a vertex do not point in opposite directions. -/
theorem shadow_edges_not_opposite (hv : InjOn (polygonPoint v) (univ ×ˢ Ico (0 : ℝ) 1))
    (hreg : ∀ p ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1,
      ∀ q ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q) →
        0 < p.2 ∧ polygonTurn v p.1 q.1 ≠ 0)
    (j : Fin k) (e : Fin (m j + 1)) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ¬ (A * (v j e 0 - v j (e - 1) 0) + B * (v j (e + 1) 0 - v j e 0) = 0 ∧
      A * (v j e 1 - v j (e - 1) 1) + B * (v j (e + 1) 1 - v j e 1) = 0) := by
  rintro ⟨h0, h1⟩
  have hS : 0 < 2 * (A + B) := by linarith
  have hl₁ : 0 < A / (2 * (A + B)) := div_pos hA hS
  have hl₂ : 0 < B / (2 * (A + B)) := div_pos hB hS
  have hl₁' : A / (2 * (A + B)) < 1 / 2 := by
    rw [div_lt_div_iff₀ hS (by norm_num)]
    linarith
  have hl₂' : B / (2 * (A + B)) < 1 / 2 := by
    rw [div_lt_div_iff₀ hS (by norm_num)]
    linarith
  have hne : ((⟨j, e - 1⟩ : Σ j : Fin k, Fin (m j + 1)), 1 - A / (2 * (A + B))) ≠
      (⟨j, e⟩, B / (2 * (A + B))) := by
    intro h'
    have h2 : e - 1 = e := by
      have := congrArg Prod.fst h'
      simpa using this
    have h3 : (1 : Fin (m j + 1)) = 0 := sub_eq_self.1 h2
    have h4 := Fin.one_eq_zero_iff.1 h3
    have h5 := Knot.two_le_of_injOn_polygonPath (injOn_polygonPath_of_injOn hv j)
    omega
  have hc : ∀ c : Fin 3, A * (v j e c - v j (e - 1) c) + B * (v j (e + 1) c - v j e c) = 0 →
      polygonPoint v (⟨j, e - 1⟩, 1 - A / (2 * (A + B))) c =
        polygonPoint v (⟨j, e⟩, B / (2 * (A + B))) c := by
    intro c hc
    rw [polygonPoint_apply, polygonPoint_apply, sub_add_cancel]
    have h2 : A / (2 * (A + B)) * (v j e c - v j (e - 1) c) +
        B / (2 * (A + B)) * (v j (e + 1) c - v j e c) = 0 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, hc, zero_div]
    linarith
  have hsh : polygonShadow (polygonPoint v (⟨j, e - 1⟩, 1 - A / (2 * (A + B)))) =
      polygonShadow (polygonPoint v (⟨j, e⟩, B / (2 * (A + B)))) :=
    Prod.ext (hc 0 h0) (hc 1 h1)
  have hturn := (hreg _ ⟨mem_univ _, by linarith, by linarith⟩ _
    ⟨mem_univ _, hl₂.le, by linarith⟩ hne hsh).2
  apply hturn
  have hB' : B ≠ 0 := hB.ne'
  have e1 : B * polygonTurn v ⟨j, e - 1⟩ ⟨j, e⟩ = 0 := by
    simp only [polygonTurn, sub_add_cancel]
    linear_combination (v j e 0 - v j (e - 1) 0) * h1 - (v j e 1 - v j (e - 1) 1) * h0
  exact (mul_eq_zero.1 e1).resolve_left hB'

/-- **The direction at a vertex.**  Let the shadows of two points of a polygonal link coincide only
inside two edges with crossing shadows.  Then along the two edges at a vertex the path of period
`2π` around the polygon advances at a positive rate in some horizontal direction. -/
theorem exists_monoRate_polygonLoop_vertex (hv : InjOn (polygonPoint v) (univ ×ˢ Ico (0 : ℝ) 1))
    (hreg : ∀ p ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1,
      ∀ q ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q) →
        0 < p.2 ∧ polygonTurn v p.1 q.1 ≠ 0)
    (j : Fin k) (z : ℤ) :
    ∃ w : EuclideanSpace ℝ (Fin 3), w 2 = 0 ∧ ∃ μ, 0 < μ ∧
      Knot.MonoRate (polygonLoop (v j)) w μ (polygonAngle (m j) (z - 1))
        (polygonAngle (m j) (z + 1)) := by
  set e := polygonEdgeAt (m j) z with he
  have hne₁ := shadow_edge_ne_zero hreg j (e - 1)
  rw [sub_add_cancel] at hne₁
  obtain ⟨p, q, hp₁, hp₂⟩ := exists_pos_of_not_opposite hne₁ (shadow_edge_ne_zero hreg j e)
    (shadow_edges_not_opposite hv hreg j e)
  have hn : (0 : ℝ) < (m j : ℝ) + 1 := by positivity
  have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  set c : ℝ := ((m j : ℝ) + 1) / (2 * Real.pi) with hc
  have hcpos : 0 < c := div_pos hn hπ
  set w : EuclideanSpace ℝ (Fin 3) := !₂[p, q, 0] with hw
  have hinner : ∀ u : EuclideanSpace ℝ (Fin 3), ⟪u, w⟫_ℝ = u 0 * p + u 1 * q := by
    intro u
    simp [hw, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  set α₁ := (v j e 0 - v j (e - 1) 0) * p + (v j e 1 - v j (e - 1) 1) * q with hα₁
  set α₂ := (v j (e + 1) 0 - v j e 0) * p + (v j (e + 1) 1 - v j e 1) * q with hα₂
  -- the path along the two edges at the vertex
  have hfl : ⌊(z : ℝ) - 1⌋ = z - 1 := by
    rw [Int.floor_sub_one, Int.floor_intCast]
  have hL : ∀ x : ℝ, (z : ℝ) - 1 ≤ x → x ≤ z →
      ⟪polygonRun (v j) x, w⟫_ℝ = ⟪v j e, w⟫_ℝ + (x - z) * α₁ := by
    intro x h1 h2
    rw [polygonRun_of_floor_le (v j) ((z : ℝ) - 1) (by rw [hfl]; push_cast; exact h1)
      (by rw [hfl]; push_cast; linarith), polygonEdgeAt_sub_one, ← he, sub_add_cancel, hfl,
      hinner, hinner]
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    push_cast
    rw [hα₁]
    ring
  have hR : ∀ x : ℝ, (z : ℝ) ≤ x → x ≤ z + 1 →
      ⟪polygonRun (v j) x, w⟫_ℝ = ⟪v j e, w⟫_ℝ + (x - z) * α₂ := by
    intro x h1 h2
    rw [polygonRun_of_floor_le (v j) (z : ℝ) (by rw [Int.floor_intCast]; exact h1)
      (by rw [Int.floor_intCast]; exact h2), ← he, Int.floor_intCast, hinner, hinner]
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hα₂]
    ring
  refine ⟨w, by simp [hw], min α₁ α₂ * c, mul_pos (lt_min hp₁ hp₂) hcpos, fun a b ha hab hb => ?_⟩
  have hkey : ∀ y : ℝ, y * ((m j : ℝ) + 1) / (2 * Real.pi) = y * c := fun y => by
    rw [hc]
    ring
  have hlo : polygonAngle (m j) ((z : ℝ) - 1) * c = z - 1 := by
    rw [← hkey]
    exact polygonAngle_mul_div' (m j) _
  have hhi : polygonAngle (m j) ((z : ℝ) + 1) * c = z + 1 := by
    rw [← hkey]
    exact polygonAngle_mul_div' (m j) _
  have hs : (z : ℝ) - 1 ≤ a * c := by
    rw [← hlo]
    exact mul_le_mul_of_nonneg_right ha hcpos.le
  have ht : b * c ≤ z + 1 := by
    rw [← hhi]
    exact mul_le_mul_of_nonneg_right hb hcpos.le
  have hst : a * c ≤ b * c := mul_le_mul_of_nonneg_right hab hcpos.le
  have hm₁ : min α₁ α₂ ≤ α₁ := min_le_left _ _
  have hm₂ : min α₁ α₂ ≤ α₂ := min_le_right _ _
  rw [inner_sub_left]
  unfold polygonLoop
  rw [hkey, hkey]
  have e0 : min α₁ α₂ * c * (b - a) = min α₁ α₂ * (b * c - a * c) := by ring
  rw [e0]
  rcases le_total (b * c) z with h1 | h1
  · rw [hL _ (hs.trans hst) h1, hL _ hs (hst.trans h1)]
    nlinarith
  · rcases le_total (z : ℝ) (a * c) with h2 | h2
    · rw [hR _ h1 ht, hR _ h2 (hst.trans ht)]
      nlinarith
    · rw [hR _ h1 ht, hL _ hs h2]
      nlinarith

/-- Between two times at most one unit apart, the path around a closed polygon moves by at most
the elapsed time multiplied by the length of the longest edge. -/
theorem norm_polygonRun_sub_le (w : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) {Λ : ℝ}
    (hΛ : ∀ i, ‖w (i + 1) - w i‖ ≤ Λ) {s t : ℝ} (hst : s ≤ t) (ht : t ≤ s + 1) :
    ‖polygonRun w t - polygonRun w s‖ ≤ Λ * (t - s) := by
  have hfs : (⌊s⌋ : ℝ) ≤ s := Int.floor_le s
  have hfs' : s < ⌊s⌋ + 1 := Int.lt_floor_add_one s
  -- the move inside one closed edge
  have hedge : ∀ (y : ℝ) (a b : ℝ), (⌊y⌋ : ℝ) ≤ a → a ≤ b → b ≤ ⌊y⌋ + 1 →
      ‖polygonRun w b - polygonRun w a‖ ≤ Λ * (b - a) := by
    intro y a b h1 h2 h3
    rw [polygonRun_of_floor_le w y (h1.trans h2) h3, polygonRun_of_floor_le w y h1 (h2.trans h3)]
    simp only [AffineMap.lineMap_apply_module']
    have e : (b - ⌊y⌋) • (w (polygonEdgeAt n y + 1) - w (polygonEdgeAt n y)) +
        w (polygonEdgeAt n y) - ((a - ⌊y⌋) • (w (polygonEdgeAt n y + 1) - w (polygonEdgeAt n y)) +
        w (polygonEdgeAt n y)) = (b - a) • (w (polygonEdgeAt n y + 1) - w (polygonEdgeAt n y)) := by
      module
    rw [e, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h2), mul_comm]
    exact mul_le_mul_of_nonneg_right (hΛ _) (sub_nonneg.2 h2)
  rcases le_total t (⌊s⌋ + 1) with h | h
  · exact hedge s s t hfs hst h
  · -- the vertex at the time `⌊s⌋ + 1` lies between the two times
    have hz : (⌊s⌋ : ℝ) + 1 = ((⌊s⌋ + 1 : ℤ) : ℝ) := by push_cast; ring
    have hfz : ⌊(⌊s⌋ : ℝ) + 1⌋ = ⌊s⌋ + 1 := by
      rw [hz, Int.floor_intCast]
    have h1 := hedge s s (⌊s⌋ + 1) hfs hfs'.le le_rfl
    have h2 := hedge ((⌊s⌋ : ℝ) + 1) (⌊s⌋ + 1) t (by rw [hfz]; push_cast; exact le_rfl) h
      (by rw [hfz]; push_cast; linarith)
    calc ‖polygonRun w t - polygonRun w s‖
        = ‖(polygonRun w t - polygonRun w (⌊s⌋ + 1)) +
            (polygonRun w (⌊s⌋ + 1) - polygonRun w s)‖ := by
          congr 1
          abel
      _ ≤ ‖polygonRun w t - polygonRun w (⌊s⌋ + 1)‖ +
            ‖polygonRun w (⌊s⌋ + 1) - polygonRun w s‖ := norm_add_le _ _
      _ ≤ Λ * (t - (⌊s⌋ + 1)) + Λ * (⌊s⌋ + 1 - s) := add_le_add h2 h1
      _ = Λ * (t - s) := by ring

end Shadow

end Diagram
