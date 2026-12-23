import Canon.Lemmas.Bordism.Higher.HalfCircle

/-!
# A framed line that crosses the hyperplane of `ℝ^∞`

For a real number `c`, the line `v = t - c`, `0 < t < 1` in the plane with coordinates `(v, t)`
is a one-dimensional bordism embedded in `ℝ × (0, 1)`, with the intervals `[0, 1/4] ≤ [3/4, 1]`
of the cup: the height is a submersion on it.  It is framed by the height of a tangent vector.
For `0 < c < 1` it meets the hyperplane `v = 0` of `ℝ^∞` in the one point at the height `c`,
and its tangent line there is spanned by `(1, 1)`, so it crosses the hyperplane transversally.

For `c = 7/8` the crossing lies over the second interval: the cut of the line at that height is
a point on the hyperplane, which has no tangent vector at all.  The tests of the bordisms with
coloured boundary use this line as a bordism whose half is not a bordism with coloured
boundary.  For `c = 1/2` the crossing lies between the two intervals, and the half of the line
is a bordism with coloured boundary from the empty manifold to a point.

## Main definitions

* `HigherBord.tiltedSet c`: the line.
* `HigherBord.PBordSimplex.tilted c`: the line as a simplex of the space of embedded bordisms.
* `HigherBord.StrSimplex.tilted c`: the line with its framing.
* `HigherBord.PBordStrGamma.tilted c`: the framed line as a vertex of the `Γ`-object.

## Main results

* `HigherBord.StrSimplex.mem_graphInf_tilted`: the triples of the graph of the framed line.
* `HigherBord.StrSimplex.height_of_mem_graphInf_tilted`: its points on the hyperplane have
  the height `c`.
-/

open CategoryTheory Opposite Bundle Simplicial

namespace HigherBord

/-- The line `v = t - c`, `0 < t < 1` of the plane with coordinates `(v, t)`, over the
extended `0`-simplex. -/
def tiltedSet (c : ℝ) : Set (Total 1 1 0) :=
  {x | x.1 0 = x.2.1 0 - c ∧ 0 < x.2.1 0 ∧ x.2.1 0 < 1}

/-- The two linear functions whose levels cut out the line in the ambient vector space: the
difference `v - t`, and the coordinate of the extended `0`-simplex. -/
noncomputable def tiltedLinear : Ambient 1 1 0 →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi ![coordV 1 1 0 0 - coordT 1 1 0 0, coordS 1 1 0 0]

/-- The values of the two linear functions. -/
theorem tiltedLinear_apply (e : Ambient 1 1 0) :
    tiltedLinear e = ![e.1 0 - e.2.1 0, e.2.2 0] := by
  ext i
  fin_cases i <;> simp [tiltedLinear]

/-- The two linear functions are onto. -/
theorem surjective_tiltedLinear : Function.Surjective tiltedLinear := fun y =>
  ⟨(fun _ => y 0, 0, fun _ => y 1), by
    rw [tiltedLinear_apply]
    ext i
    fin_cases i <;> simp⟩

/-- The part of the ambient space over the open unit interval of heights is open. -/
theorem isOpen_tiltedDomain : IsOpen {e : Ambient 1 1 0 | 0 < e.2.1 0 ∧ e.2.1 0 < 1} :=
  (isOpen_lt (by fun_prop) (by fun_prop)).and (isOpen_lt (by fun_prop) (by fun_prop))

/-- Over the open unit interval of heights, the image of the line in the ambient space is a
level set of the two linear functions. -/
theorem image_tiltedSet_inter (c : ℝ) :
    Total.toAmbient '' tiltedSet c ∩ {e : Ambient 1 1 0 | 0 < e.2.1 0 ∧ e.2.1 0 < 1} =
      {e | tiltedLinear e = ![-c, 1]} ∩ {e : Ambient 1 1 0 | 0 < e.2.1 0 ∧ e.2.1 0 < 1} := by
  have himage : Total.toAmbient '' tiltedSet c =
      {e | (e.1 0 = e.2.1 0 - c ∧ 0 < e.2.1 0 ∧ e.2.1 0 < 1) ∧ ∑ i, e.2.2 i = 1} :=
    image_coords_setOf fun e => e.1 0 = e.2.1 0 - c ∧ 0 < e.2.1 0 ∧ e.2.1 0 < 1
  have hsum : ∀ e : Ambient 1 1 0, ∑ i, e.2.2 i = e.2.2 0 := fun e => Fin.sum_univ_one _
  rw [himage]
  ext e
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, tiltedLinear_apply, funext_iff,
    Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨⟨⟨h1, h2, h3⟩, h4⟩, -⟩
    exact ⟨⟨by linarith, (hsum e).symm.trans h4⟩, h2, h3⟩
  · rintro ⟨⟨h1, h4⟩, h2, h3⟩
    exact ⟨⟨⟨by linarith, h2, h3⟩, (hsum e).trans h4⟩, h2, h3⟩

/-- The line is bounded in the direction of `v`. -/
theorem isBounded_fst_tiltedSet (c : ℝ) : Bornology.IsBounded (Prod.fst '' tiltedSet c) := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin 1 → ℝ)) (r := |c| + 1)).subset ?_
  rintro v ⟨x, ⟨h1, h2, h3⟩, rfl⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Fin.fin_one_eq_zero i, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [neg_abs_le c, le_abs_self c]

/-- The line is closed in the plane over the open unit interval of heights. -/
theorem mem_tiltedSet_of_mem_closure {c : ℝ} {x : Total 1 1 0} (hx : x ∈ closure (tiltedSet c))
    (hbox : x.2 ∈ boxFamily (fun _ : Fin 1 => cupIntervals)) : x ∈ tiltedSet c := by
  have hC : IsClosed {x : Total 1 1 0 | x.1 0 = x.2.1 0 - c} :=
    isClosed_eq (by unfold Total; fun_prop) (by unfold Total; fun_prop)
  have h1 : x.1 0 = x.2.1 0 - c := closure_minimal (fun y hy => hy.1) hC hx
  exact ⟨h1, (mem_boxFamily_cupIntervals x.2).1 hbox⟩

/-- The line `v = t - c`, `0 < t < 1`, with the intervals `[0, 1/4] ≤ [3/4, 1]`: a
one-dimensional bordism on which the height is a submersion. -/
noncomputable def PBordSimplex.tilted (c : ℝ) : PBordSimplex 1 1 1 (fun _ => 1) 0 where
  I := fun _ => cupIntervals
  M := tiltedSet c
  subset_box x hx := (mem_boxFamily_cupIntervals x.2).2 hx.2
  isBounded := isBounded_fst_tiltedSet c
  isClosed _ hx hbox := mem_tiltedSet_of_mem_closure hx hbox
  proper _ hK hKc :=
    isCompact_inter_preimage_of_isBounded (isBounded_fst_tiltedSet c)
      (fun _ hx hbox => mem_tiltedSet_of_mem_closure hx hbox) hK hKc
  submersion x hx := by
    refine isSubmersiveOnAt_affine tiltedLinear ![-c, 1] surjective_tiltedLinear
      (by rw [finrank_coords]) isOpen_tiltedDomain hx.2 (image_tiltedSet_inter c) _ _
      ((Set.ext_iff.1 (image_tiltedSet_inter c) _).1 ⟨⟨x, hx, rfl⟩, hx.2⟩).1
      (fun e he => (mem_simplexDirection _).2 (by
        rw [tiltedLinear_apply] at he
        simpa [simplexProj, Fin.sum_univ_one] using congrFun he 1))
      fun w hw => ⟨0, map_zero _, ?_⟩
    rw [eq_zero_of_mem_simplexDirection_zero hw, map_zero]
  cut_submersive i j x hx _ _ := by
    refine isSubmersiveOnAt_affine tiltedLinear ![-c, 1] surjective_tiltedLinear
      (by rw [finrank_coords]) isOpen_tiltedDomain hx.2 (image_tiltedSet_inter c) _ _
      ((Set.ext_iff.1 (image_tiltedSet_inter c) _).1 ⟨⟨x, hx, rfl⟩, hx.2⟩).1
      (fun e he => ⟨trivial, (mem_simplexDirection _).2 (by
        rw [tiltedLinear_apply] at he
        simpa [cutProj, Fin.sum_univ_one] using congrFun he 1)⟩)
      fun w hw => ⟨(fun _ => w.1 ⟨i, le_rfl⟩, fun _ => w.1 ⟨i, le_rfl⟩, 0), ?_, ?_⟩
    · rw [tiltedLinear_apply]
      ext m
      fin_cases m <;> simp
    · have hw0 : w.2 = 0 := eq_zero_of_mem_simplexDirection_zero hw.2
      refine Prod.ext (funext fun m => ?_) hw0.symm
      have hm : m = ⟨i, le_rfl⟩ := Subtype.ext (Subsingleton.elim _ _)
      rw [hm]
      rfl

/-- A vector is vertical at a point of the line exactly when its two coordinates agree. -/
theorem mem_verticalSpace_tiltedSet {c : ℝ} {x : Total 1 1 0} (hx : x ∈ tiltedSet c)
    (u : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    u ∈ verticalSpace (tiltedSet c) x ↔ u.1 0 = u.2 0 := by
  have hmem : x.toAmbient ∈ Total.toAmbient '' tiltedSet c := ⟨x, hx, rfl⟩
  have hF := isLocalEquation_affine tiltedLinear ![-c, 1] surjective_tiltedLinear
    isOpen_tiltedDomain (x := x.toAmbient) hx.2 (image_tiltedSet_inter c)
  change (u.1, u.2, (0 : Fin 1 → ℝ)) ∈
    tangentSpace (Total.toAmbient '' tiltedSet c) x.toAmbient ↔ _
  rw [tangentSpace_eq_ker hF hmem, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    fderiv_clm_sub_const, tiltedLinear_apply]
  constructor
  · intro h
    have h0 : u.1 0 - u.2 0 = 0 := congrFun h 0
    linarith
  · intro h
    funext i
    fin_cases i
    · show u.1 0 - u.2 0 = 0
      linarith
    · rfl

/-- The linear form on the plane, with values in the line `ℝ^1`, that is the height of a
vector. -/
noncomputable def tiltedFraming : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun u := WithLp.toLp 2 fun _ => u.2 0
  map_add' u w := by
    ext i
    simp
  map_smul' c u := by
    ext i
    simp

/-- The framing of the line at one of its points: the isomorphism from the tangent line onto
`ℝ^1` that sends a tangent vector to its height. -/
noncomputable def tiltedTriv {c : ℝ} (x : tiltedSet c) :
    verticalSpace (tiltedSet c) (x : Total 1 1 0) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun u := tiltedFraming u.1
  map_add' u w := tiltedFraming.map_add u.1 w.1
  map_smul' c u := tiltedFraming.map_smul c u.1
  invFun c := ⟨(fun _ => c 0, fun _ => c 0), (mem_verticalSpace_tiltedSet x.2 _).2 rfl⟩
  left_inv u := by
    have hu := (mem_verticalSpace_tiltedSet x.2 u.1).1 u.2
    refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · rw [Fin.fin_one_eq_zero i]
      exact hu.symm
    · rw [Fin.fin_one_eq_zero i]
      rfl
  right_inv c := by
    ext i
    rw [Fin.fin_one_eq_zero i]
    rfl

/-- The line `v = t - c` with its framing by the height, as a family of framed
one-dimensional bordisms over the extended `0`-simplex. -/
noncomputable def StrSimplex.tilted (c : ℝ) :
    StrSimplex (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      1 1 1 (fun _ => 1) 0 :=
  StrSimplex.ofContinuous (PBordSimplex.tilted c) (fun _ => PUnit.unit) continuous_const
    (fun x => tiltedTriv x) (by
      have h1 : Continuous fun p : Total 1 1 0 × ((Fin 1 → ℝ) × (Fin 1 → ℝ)) =>
          tiltedFraming p.2 :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => by fun_prop)
      have h2 : Continuous fun p : verticalBundle (tiltedSet c) => tiltedFraming p.1.2 :=
        h1.comp continuous_subtype_val
      exact (Bundle.Trivial.isInducing_toProd PUnit.{1}
        (EuclideanSpace ℝ (Fin 1))).continuous_iff.2 (continuous_const.prodMk h2))

/-- The triples of the graph of the framed line: a point `x` of the line, a vector `u` whose
two coordinates agree, and the height of `u`. -/
theorem StrSimplex.mem_graphInf_tilted (c : ℝ)
    (z : GraphInf (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      1 0) :
    z ∈ (StrSimplex.tilted c).graphInf ↔
      ∃ (x : Total 1 1 0) (u : (Fin 1 → ℝ) × (Fin 1 → ℝ)), x ∈ tiltedSet c ∧ u.1 0 = u.2 0 ∧
        z = ((x.toInf, (extendZero 1 u.1, u.2)), ⟨PUnit.unit, tiltedFraming u⟩) := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.1.1, q.1.2, q.2.1, (mem_verticalSpace_tiltedSet q.2.1 q.1.2).1 q.2.2, rfl⟩
  · rintro ⟨x, u, hx, hu, rfl⟩
    exact ⟨⟨(x, u), hx, (mem_verticalSpace_tiltedSet hx u).2 hu⟩, rfl⟩

/-- The points of the framed line on the hyperplane `v = 0` of `ℝ^∞` have the height `c`. -/
theorem StrSimplex.height_of_mem_graphInf_tilted {c : ℝ}
    {z : GraphInf (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      1 0} (hz : z ∈ (StrSimplex.tilted c).graphInf) (h0 : z.1.1.1 0 = 0) :
    z.1.1.2.1 0 = c := by
  obtain ⟨x, u, hx, -, rfl⟩ := (StrSimplex.mem_graphInf_tilted c z).1 hz
  have hx0 : x.1 0 = 0 := (extendZero_one_zero x.1).symm.trans h0
  have h1 : x.1 0 = x.2.1 0 - c := hx.1
  show x.2.1 0 = c
  linarith

/-- In the graph of the framed line, the first coordinate in `ℝ^∞` of a tangent vector is its
height. -/
theorem StrSimplex.vector_of_mem_graphInf_tilted {c : ℝ}
    {z : GraphInf (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      1 0} (hz : z ∈ (StrSimplex.tilted c).graphInf) : z.1.2.1 0 = z.1.2.2 0 := by
  obtain ⟨x, u, -, hu, rfl⟩ := (StrSimplex.mem_graphInf_tilted c z).1 hz
  exact (extendZero_one_zero u.1).trans hu

/-- Over every point of the framed line the graph has the triple of the tangent vector
`(1, 1)`, whose first coordinate in `ℝ^∞` is `1`. -/
theorem StrSimplex.exists_mem_graphInf_tilted_ne {c : ℝ}
    {z : GraphInf (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      1 0} (hz : z ∈ (StrSimplex.tilted c).graphInf) :
    ∃ z' ∈ (StrSimplex.tilted c).graphInf, z'.1.1 = z.1.1 ∧ z'.1.2.1 0 = 1 := by
  obtain ⟨x, u, hx, -, rfl⟩ := (StrSimplex.mem_graphInf_tilted c z).1 hz
  exact ⟨((x.toInf, (extendZero 1 (fun _ => 1), fun _ => 1)),
    ⟨PUnit.unit, tiltedFraming (fun _ => 1, fun _ => 1)⟩),
    (StrSimplex.mem_graphInf_tilted c _).2 ⟨x, (fun _ => 1, fun _ => 1), hx, rfl, rfl⟩, rfl,
    extendZero_one_zero (fun _ => (1 : ℝ))⟩

/-- The point of the line on the hyperplane, with the zero vector, is a triple of the graph of
the framed line. -/
theorem StrSimplex.zero_mem_graphInf_tilted {c : ℝ} (h0 : 0 < c) (h1 : c < 1) :
    (((planePoint 0 c).toInf, (extendZero 1 (0 : Fin 1 → ℝ), (0 : Fin 1 → ℝ))),
        (⟨PUnit.unit, tiltedFraming (0, 0)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 1))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))))) ∈
      (StrSimplex.tilted c).graphInf := by
  refine (StrSimplex.mem_graphInf_tilted c _).2 ⟨planePoint 0 c, (0, 0), ?_, rfl, rfl⟩
  exact ⟨(sub_self c).symm, h0, h1⟩

/-- The framed line, as a vertex of the level `(1)` of the value at `⟨1⟩` of the `Γ`-object of
one-dimensional framed bordisms: a `1`-morphism from a point to a point. -/
noncomputable def PBordStrGamma.tilted (c : ℝ) :
    (((PBordStrGamma (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1).obj (1 : ℕ)).obj
      (op fun _ : Fin 1 => SimplexCategory.mk 1)) _⦋0⦌ :=
  ⟨(fun _ => cupIntervals, fun _ => (StrSimplex.tilted c).graphInf),
    ⟨1, fun _ => ⟨StrSimplex.tilted c, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

end HigherBord
