/-
The 3-sphere minus eight balls is glued from sixteen truncated tetrahedra.
-/
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.Compact
import Canon.TuraevViro.IdealTriangulation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The sphere minus eight balls

The coordinate hyperplanes cut the unit sphere of `ℝ⁴` into sixteen octants.  The squares of the
coordinates map each of them onto the standard tetrahedron, and the octants of `y` and `y'` meet in
a face where one coordinate vanishes.  The eight unit vectors `± e i` are the vertices.  When balls
around them are taken out of the sphere, a truncated tetrahedron is left of every octant.  So the
sphere minus eight balls has an ideal triangulation by sixteen tetrahedra.

## Main result

* `ComparisonTheorems.IdealTriangulation.exists_gluedTetrahedra_octants`
-/

open Set Topology TuraevViro

namespace ComparisonTheorems.IdealTriangulation

/-- The faces between the octants of the sphere in `ℝ⁴`: the face `(a, s)` lies on the hyperplane
`y a = 0`, and `s` lists the signs of the three other coordinates. -/
def octantSide : (Fin 4 × (Fin 3 → Bool)) × Bool ≃ (Fin 4 → Bool) × Fin 4 where
  toFun p := (p.1.1.insertNth p.2 p.1.2, p.1.1)
  invFun q := ((q.2, q.2.removeNth q.1), q.1 q.2)
  left_inv p := by simp
  right_inv q := by simp

/-- The point of the octant with the signs `t` at which the squares of the coordinates are `x`. -/
noncomputable def octantPoint (t : Fin 4 → Bool) (x : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun i => if t i then -√(x i) else √(x i)

variable {t t' : Fin 4 → Bool} {x x' : Fin 4 → ℝ}

/-- The squares of the coordinates of a point of an octant. -/
theorem octantPoint_sq (hx : x ∈ stdSimplex ℝ (Fin 4)) (i : Fin 4) :
    octantPoint t x i ^ 2 = x i := by
  have := Real.sq_sqrt (hx.1 i)
  by_cases h : t i <;> simp [octantPoint, h, this]

/-- The points of the octants lie on the unit sphere. -/
theorem norm_octantPoint (hx : x ∈ stdSimplex ℝ (Fin 4)) : ‖octantPoint t x‖ = 1 := by
  simp_rw [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, octantPoint_sq hx, hx.2, Real.sqrt_one]

/-- Two octants share the points at which the coordinates with different signs vanish. -/
theorem octantPoint_eq_iff (hx : x ∈ stdSimplex ℝ (Fin 4)) (hx' : x' ∈ stdSimplex ℝ (Fin 4)) :
    octantPoint t x = octantPoint t' x' ↔ x = x' ∧ ∀ i, x i ≠ 0 → t i = t' i := by
  constructor
  · intro h
    obtain rfl : x = x' := by
      ext i
      rw [← octantPoint_sq (t := t) hx, h, octantPoint_sq hx']
    refine ⟨rfl, fun i hi => ?_⟩
    have h' : octantPoint t x i = octantPoint t' x i := by rw [h]
    have hpos : 0 < √(x i) := Real.sqrt_pos.2 ((hx.1 i).lt_of_ne' hi)
    cases h₁ : t i <;> cases h₂ : t' i <;> simp [octantPoint, h₁, h₂] at h' ⊢ <;> linarith
  · rintro ⟨rfl, h⟩
    ext i
    by_cases hi : x i = 0
    · simp [octantPoint, hi]
    · simp [octantPoint, h i hi]

/-- A function of the four signs that does not change with the signs at the places in `Z` depends
on the other signs alone. -/
theorem eq_of_forall_insertNth {β : Type*} {g : (Fin 4 → Bool) → β} {Z : Finset (Fin 4)}
    (hg : ∀ a ∈ Z, ∀ r : Fin 3 → Bool, g (a.insertNth false r) = g (a.insertNth true r))
    (h : ∀ i ∉ Z, t i = t' i) : g t = g t' := by
  have hstep : ∀ s, ∀ a ∈ Z, ∀ b, g s = g (Function.update s a b) := by
    intro s a ha b
    have hs : s = a.insertNth (s a) (a.removeNth s) := by simp
    have hs' : Function.update s a b = a.insertNth b (a.removeNth s) := by simp
    rw [hs']
    nth_rw 1 [hs]
    cases s a <;> cases b
    exacts [rfl, hg a ha _, (hg a ha _).symm, rfl]
  have hS : ∀ S ⊆ Z, g t = g (S.piecewise t' t) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S _ ih =>
      intro hS
      rw [Finset.piecewise_insert, ← hstep _ a (hS (Finset.mem_insert_self a S))]
      exact ih ((Finset.subset_insert a S).trans hS)
  rw [hS Z subset_rfl]
  congr 1
  ext i
  by_cases hi : i ∈ Z <;> simp [hi, h]

/-- The octants are glued along their common points. -/
theorem octant_mk_eq_mk (hx : x ∈ truncatedTetrahedron fun _ => True)
    (h : ∀ i, x i ≠ 0 → t i = t' i) :
    (Quot.mk _ ⟨t, x, hx⟩ : GluedSpace octantSide (fun _ => 1) fun _ _ => True) =
      Quot.mk _ ⟨t', x, hx⟩ :=
  eq_of_forall_insertNth (Z := {i | x i = 0})
    (g := fun t => (Quot.mk _ ⟨t, x, hx⟩ : GluedSpace octantSide (fun _ => 1) fun _ _ => True))
    (fun a ha r => Quot.sound ⟨(a, r), rfl, (Finset.mem_filter.1 ha).2, rfl, rfl⟩)
    (by simpa using h)

/-- The octant with the signs `t`, with its corners cut off, in the sphere minus eight balls. -/
theorem octantPoint_mem (hx : x ∈ truncatedTetrahedron fun _ => True) :
    ‖octantPoint t x‖ = 1 ∧ ∀ i, octantPoint t x i ^ 2 ≤ 2 / 3 :=
  ⟨norm_octantPoint hx.1, fun i => by rw [octantPoint_sq hx.1]; exact hx.2 i trivial⟩

/-- The sphere minus eight balls is glued from the truncated octants. -/
theorem exists_homeomorph_octants :
    ∃ e : GluedSpace octantSide (fun _ => 1) (fun _ _ => True) ≃ₜ
        {y : EuclideanSpace ℝ (Fin 4) // ‖y‖ = 1 ∧ ∀ i, y i ^ 2 ≤ 2 / 3},
      ∀ t x hx, (e (Quot.mk _ ⟨t, x, hx⟩) : EuclideanSpace ℝ (Fin 4)) = octantPoint t x := by
  let F : (Σ _ : Fin 4 → Bool, truncatedTetrahedron fun _ => True) →
      {y : EuclideanSpace ℝ (Fin 4) // ‖y‖ = 1 ∧ ∀ i, y i ^ 2 ≤ 2 / 3} :=
    fun p => ⟨octantPoint p.1 p.2, octantPoint_mem p.2.2⟩
  have hF : ∀ p q, GlueStep octantSide (fun _ => 1) (fun _ _ => True) p q → F p = F q := by
    rintro ⟨t, x, hx⟩ ⟨t', x', hx'⟩ ⟨⟨a, r⟩, h₁, h₂, h₃, h₄⟩
    refine Subtype.ext ((octantPoint_eq_iff hx.1 hx'.1).2 ⟨h₄.symm, fun i hi => ?_⟩)
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (x := i) (y := a) fun h => hi (h ▸ h₂)
    dsimp only at h₁ h₃
    simp [h₁, h₃, octantSide]
  have hFc : Continuous F := by
    refine continuous_sigma fun t => Continuous.subtype_mk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    have : Continuous fun x : truncatedTetrahedron fun _ => True => √((x : Fin 4 → ℝ) i) :=
      ((continuous_apply i).comp continuous_subtype_val).sqrt
    by_cases h : t i
    · simp only [h, if_true]
      exact this.neg
    · simpa [h] using this
  have hbij : Function.Bijective (Quot.lift F hF) := by
    constructor
    · rintro ⟨t, x, hx⟩ ⟨t', x', hx'⟩ h
      obtain ⟨rfl, h⟩ := (octantPoint_eq_iff hx.1 hx'.1).1 (congrArg Subtype.val h)
      exact octant_mk_eq_mk hx h
    · rintro ⟨y, hy, hy'⟩
      have hx : (fun i => y i ^ 2) ∈ truncatedTetrahedron fun _ => True :=
        ⟨⟨fun i => sq_nonneg _, by rw [← EuclideanSpace.real_norm_sq_eq, hy, one_pow]⟩,
          fun i _ => hy' i⟩
      refine ⟨Quot.mk _ ⟨fun i => decide (y i < 0), _, hx⟩, Subtype.ext ?_⟩
      ext i
      by_cases h : y i < 0
      · simp [F, octantPoint, h, Real.sqrt_sq_eq_abs, abs_of_neg]
      · simp [F, octantPoint, h, Real.sqrt_sq_eq_abs, abs_of_nonneg (not_lt.1 h)]
  have : CompactSpace (GluedSpace octantSide (fun _ => 1) (fun _ _ => True)) :=
    compactSpace_gluedSpace
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
    (continuous_quot_lift hF hFc), fun _ _ _ => rfl⟩

/-- The octants of the sphere minus eight balls, as a triangulation by glued tetrahedra. -/
noncomputable def octants :
    GluedTetrahedra {y : EuclideanSpace ℝ (Fin 4) // ‖y‖ = 1 ∧ ∀ i, y i ^ 2 ≤ 2 / 3} where
  Tet := Fin 4 → Bool
  Face := Fin 4 × (Fin 3 → Bool)
  side := octantSide
  perm _ := 1
  perm_apex _ := rfl
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := exists_homeomorph_octants.choose

/-- The point of the octant with the signs `t` that has the barycentric coordinates `x`. -/
theorem octants_homeo_mk {hx : x ∈ truncatedTetrahedron fun _ => True} :
    (octants.homeo (Quot.mk _ ⟨t, x, hx⟩) : EuclideanSpace ℝ (Fin 4)) = octantPoint t x :=
  exists_homeomorph_octants.choose_spec t x hx

/-- No edge is reversed when the octants are glued: their gluings preserve the names of the
vertices. -/
theorem isIdeal_octants : octants.IsIdeal := by
  refine ⟨fun _ _ => trivial, ?_⟩
  rintro ⟨t, b, c, hbc, h⟩
  have key : ∀ p q, Relation.EqvGen octants.DirectedEdgeStep p q → p.2 = q.2 := by
    intro p q h
    induction h with
    | rel _ _ h => obtain ⟨f, -, -, -, rfl⟩ := h; rfl
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact hbc (congrArg Prod.fst (key _ _ h))

/-- The edge of the octants between the vertices `± e a`, `± e b` has the signs of the two vertices.
-/
theorem card_edge_octants : Nat.card octants.Edge = 24 := by
  let F : octants.Tet × TetEdge → Σ s : TetEdge, (s.1 → Bool) := fun p => ⟨p.2, fun i => p.1 i⟩
  have hF : ∀ p q, octants.EdgeStep p q → F p = F q := by
    rintro ⟨t, s⟩ ⟨t', s'⟩ ⟨⟨a, r⟩, h₁, h₂, h₃, h₄⟩
    obtain rfl : s' = s := Subtype.ext (by simpa [octants] using h₄)
    refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := i.1) (y := a) fun h => h₂ (h ▸ i.2)
    change t = a.insertNth false r at h₁
    change t' = a.insertNth true r at h₃
    simp [F, h₁, h₃, ← hj]
  have hbij : Function.Bijective (Quot.lift F hF) := by
    constructor
    · rintro ⟨t, s⟩ ⟨t', s'⟩ h
      obtain ⟨rfl, h⟩ := Sigma.mk.inj h
      refine eq_of_forall_insertNth (Z := s.1ᶜ) (g := fun t => Quot.mk octants.EdgeStep (t, s))
        (fun a ha r => Quot.sound ⟨(a, r), rfl, Finset.mem_compl.1 ha, rfl, by simp [octants]⟩)
        fun i hi => congrFun (eq_of_heq h) ⟨i, by simpa using hi⟩
    · rintro ⟨s, r⟩
      refine ⟨Quot.mk _ (fun i => if h : i ∈ s.1 then r ⟨i, h⟩ else false, s), ?_⟩
      simp [F]
  rw [GluedTetrahedra.Edge, Nat.card_eq_of_bijective _ hbij, Nat.card_eq_fintype_card]
  decide

/-- **The sphere minus eight balls has an ideal triangulation by sixteen tetrahedra.** -/
theorem exists_gluedTetrahedra_octants :
    ∃ T : GluedTetrahedra {y : EuclideanSpace ℝ (Fin 4) // ‖y‖ = 1 ∧ ∀ i, y i ^ 2 ≤ 2 / 3},
      T.IsIdeal ∧ Fintype.card T.Tet = 16 ∧ Fintype.card T.Face = 32 ∧ Nat.card T.Edge = 24 :=
  ⟨octants, isIdeal_octants, rfl, rfl, card_edge_octants⟩

end ComparisonTheorems.IdealTriangulation
