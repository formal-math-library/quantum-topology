/-
Tests for `Canon.CharacterVariety.CurveLift`: lifts of a curve of characters and their
tautological representations.
-/
import Canon.CharacterVariety.CurveLift
import Canon.CharacterVariety.IdealPoint.Sanity
import Canon.Lemmas.AlgebraicSet.CurvePrimes
import Canon.Lemmas.CharacterVariety.CyclicUnipotent

/-!
# Tests for lifts of a curve of characters

* The representation of a lift is the tautological representation `curveTautologicalRep` of its
  curve, so a lift is determined by its curve; its entries take the value `(ρ γ) i j` at every
  representation `ρ` of the curve, its kernel consists of the elements killed by all of them,
  and its trace is the pull-back of the trace function on the curve of characters.
* The curves of the lifts of `C` are the curves of representations whose image is Zariski dense
  in `C`; these are the curves of the lifts of ideal points (`IsLift`). For a finitely generated
  group every point of the smooth projective model of `C` has a point of that of a lift above
  it, points above ideal points are ideal points, and every curve has a lift, for every `n`.
* Examples: the diagonal representations of the infinite cyclic group over the curve of all its
  characters for `n = 2`, with the matrices `diag(uᵐ, u⁻ᵐ)`; the representations
  `t ↦ diag(u, u⁻¹, 1)` for `n = 3`. The curve of the unipotent representations, on which the
  character is constant, is the curve of no lift.
-/

namespace CharacterVariety.CurveLiftSanity

open Matrix AlgebraicSet Topology

variable {G : Type*} [Group G] {n : ℕ}

/-! ### The representation of a lift -/

/-- The representation carried by a lift is the tautological representation of its curve, the
homomorphism `curveTautologicalRep` that the theorems of Culler and Shalen use. -/
theorem rep_eq_curveTautologicalRep {C : Curve (characterCoordinateRingSL n G)}
    (L : CurveLift C) : L.rep = curveTautologicalRep L.curve :=
  MonoidHom.ext fun γ => Subtype.ext (Matrix.ext fun i j => L.rep_apply γ i j)

/-- A lift is determined by its curve: two lifts of `C` with the same curve of representations
are equal. -/
theorem eq_of_curve_eq {C : Curve (characterCoordinateRingSL n G)} (L L' : CurveLift C)
    (h : L.curve = L'.curve) : L = L' := by
  obtain ⟨D, h1, h2, r, hr⟩ := L
  obtain ⟨D', h1', h2', r', hr'⟩ := L'
  change D = D' at h
  subst h
  have hrr : r = r' := MonoidHom.ext fun γ => Subtype.ext
    (Matrix.ext fun i j => (hr γ i j).trans (hr' γ i j).symm)
  subst hrr
  rfl

/-- The lift with a given curve: a curve `D` of representations in the inverse image of `C` on
which the projection to characters is not constant, with the tautological representation of
`D`. -/
noncomputable def ofCurve (C : Curve (characterCoordinateRingSL n G))
    (D : Curve (coordinateRingSL n G))
    (h1 : ∀ ρ ∈ D.carrier, characterMapSL ρ ∈ C.carrier)
    (h2 : ¬ ∃ χ : characterSetSL n G, ∀ ρ ∈ D.carrier, characterMapSL ρ = χ) : CurveLift C :=
  ⟨D, fun ρ hρ => h1 ρ hρ, h2, curveTautologicalRep D, fun _ _ _ => rfl⟩

/-- Every curve `D` of representations in the inverse image of `C` on which the projection to
characters is not constant is the curve of exactly one lift of `C`: the matrices of the entry
functions restricted to `D` do form a homomorphism to `SLₙ` of the function field of `D`, and
the representation of a lift is no further choice. -/
theorem existsUnique_curve_eq (C : Curve (characterCoordinateRingSL n G))
    (D : Curve (coordinateRingSL n G)) (h1 : D.carrier ⊆ characterMapSL ⁻¹' C.carrier)
    (h2 : ¬ ∃ χ : characterSetSL n G, ∀ ρ ∈ D.carrier, characterMapSL ρ = χ) :
    ∃! L : CurveLift C, L.curve = D :=
  ⟨ofCurve C D (fun _ hρ => h1 hρ) h2, rfl, fun L hL => eq_of_curve_eq L _ hL⟩

/-- An entry of the matrix of `γ` under the representation of a lift is the restriction of a
regular function `f` exactly when `f` takes the value of that entry of `ρ γ` at every
representation `ρ` of the curve of the lift: the representation of the lift specialises to `ρ`
at the point `ρ`. -/
theorem rep_apply_eq_restrict_iff {C : Curve (characterCoordinateRingSL n G)} (L : CurveLift C)
    (γ : G) (i j : Fin n) (f : coordinateRingSL n G) :
    (L.rep γ).1 i j = L.curve.restrict f ↔
      ∀ ρ ∈ L.curve.carrier, (ρ γ).1 i j = (f : (G →* SpecialLinearGroup (Fin n) ℂ) → ℂ) ρ := by
  rw [rep_eq_curveTautologicalRep]
  exact IdealPointSanity.curveTautologicalRep_apply_eq_algebraMap_iff L.curve γ i j f

/-- An entry of the matrix of `γ` under the representation of a lift is the constant `c`
exactly when that entry of `ρ γ` is `c` for every representation `ρ` of the curve of the
lift. -/
theorem rep_apply_eq_const_iff {C : Curve (characterCoordinateRingSL n G)} (L : CurveLift C)
    (γ : G) (i j : Fin n) (c : ℂ) :
    (L.rep γ).1 i j = algebraMap ℂ L.curve.functionField c ↔
      ∀ ρ ∈ L.curve.carrier, (ρ γ).1 i j = c := by
  rw [rep_eq_curveTautologicalRep]
  exact IdealPointSanity.curveTautologicalRep_apply_eq_const_iff L.curve γ i j c

/-- The kernel of the representation of a lift consists of the elements sent to the identity
by every representation of the curve of the lift. -/
theorem rep_eq_one_iff {C : Curve (characterCoordinateRingSL n G)} (L : CurveLift C) (γ : G) :
    L.rep γ = 1 ↔ ∀ ρ ∈ L.curve.carrier, ρ γ = 1 := by
  rw [rep_eq_curveTautologicalRep]
  exact IdealPointSanity.curveTautologicalRep_eq_one_iff L.curve γ

/-! ### Lifts and density of the image -/

/-- The image of the curve of a lift of `C` under the projection to characters is Zariski dense
in `C`. -/
theorem closure_image_curve {C : Curve (characterCoordinateRingSL n G)} (L : CurveLift C) :
    @closure _ (zariskiTopology (characterCoordinateRingSL n G))
      (characterMapSL '' L.curve.carrier) = C.carrier :=
  (IdealPointSanity.closure_image_eq_iff L.curve C).2 ⟨fun _ hρ => L.subset_preimage hρ, L.not_const⟩

/-- The curves of the lifts of `C` are the curves of representations whose image under the
projection to characters is Zariski dense in `C`. -/
theorem exists_curve_eq_iff_closure_eq (D : Curve (coordinateRingSL n G))
    (C : Curve (characterCoordinateRingSL n G)) :
    (∃ L : CurveLift C, L.curve = D) ↔
      @closure _ (zariskiTopology (characterCoordinateRingSL n G))
        (characterMapSL '' D.carrier) = C.carrier := by
  constructor
  · rintro ⟨L, rfl⟩
    exact closure_image_curve L
  · intro h
    obtain ⟨h1, h2⟩ := (IdealPointSanity.closure_image_eq_iff D C).1 h
    exact ⟨ofCurve C D h1 h2, rfl⟩

/-- The trace of the matrix of `γ` under the representation of a lift of `C` is the pull-back
to the curve of the lift of the trace function of `γ` on `C`. -/
theorem trace_rep {C : Curve (characterCoordinateRingSL n G)} (L : CurveLift C) (γ : G) :
    Matrix.trace (L.rep γ).1 =
      functionFieldMap L.curve C (closure_image_curve L)
        (C.restrict ⟨traceFunctionSL γ, Algebra.subset_adjoin (Set.mem_range_self γ)⟩) := by
  rw [rep_eq_curveTautologicalRep]
  exact IdealPointSanity.trace_curveTautologicalRep_eq_functionFieldMap L.curve C
    (closure_image_curve L) γ

/-- The trace of the representation of a lift is invariant under conjugation in `G`. -/
theorem trace_rep_conj {C : Curve (characterCoordinateRingSL n G)} (L : CurveLift C) (γ δ : G) :
    Matrix.trace (L.rep (δ * γ * δ⁻¹)).1 = Matrix.trace (L.rep γ).1 := by
  rw [map_mul, map_mul, map_inv, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
    Matrix.trace_mul_cycle, ← SpecialLinearGroup.coe_mul, ← SpecialLinearGroup.coe_mul,
    inv_mul_cancel, one_mul]

/-! ### Lifts of curves and lifts of ideal points -/

/-- A curve of representations with a point lying over a point of `C` is the curve of a lift
of `C`. -/
theorem exists_curve_eq_of_liesOver {D : Curve (coordinateRingSL n G)}
    {y : Place ℂ D.functionField} {C : Curve (characterCoordinateRingSL n G)}
    {x : Place ℂ C.functionField} (h : LiesOver D y C x) : ∃ L : CurveLift C, L.curve = D :=
  (exists_curve_eq_iff_closure_eq D C).2 h.1

/-- The curve of a lift `(D, y)` of an ideal point `x` of `C`, in the sense of `IsLift`, is the
curve of a lift of `C`. -/
theorem exists_curve_eq_of_isLift {D : Curve (coordinateRingSL n G)}
    {y : Place ℂ D.functionField} {C : Curve (characterCoordinateRingSL n G)}
    {x : Place ℂ C.functionField} (h : IsLift D y C x) : ∃ L : CurveLift C, L.curve = D :=
  exists_curve_eq_of_liesOver h.2.2

/-- For a finitely generated group the map of smooth projective models induced by a lift is
onto: every point `x` of the smooth projective model of `C` has a point `y` of the smooth
projective model of the curve of the lift lying over it. -/
theorem exists_liesOver [Group.FG G] {C : Curve (characterCoordinateRingSL n G)}
    (L : CurveLift C) (x : Place ℂ C.functionField) :
    ∃ y : Place ℂ L.curve.functionField, LiesOver L.curve y C x :=
  IdealPointSanity.exists_liesOver_of_closure_eq L.curve C (closure_image_curve L) x

/-- A point of the smooth projective model of the curve of a lift that lies over an ideal point
of `C` is an ideal point. -/
theorem isIdealPoint_of_liesOver {C : Curve (characterCoordinateRingSL n G)} (L : CurveLift C)
    {y : Place ℂ L.curve.functionField} {x : Place ℂ C.functionField}
    (h : LiesOver L.curve y C x) (hx : C.IsIdealPoint x) : L.curve.IsIdealPoint y :=
  IdealPointSanity.isIdealPoint_of_liesOver h hx

/-- For a finitely generated group, every ideal point `x` of `C` has a lift `(D, y)`, in the
sense of `IsLift`, on the curve `D` of any given lift of `C`. -/
theorem exists_isLift [Group.FG G] {C : Curve (characterCoordinateRingSL n G)}
    (L : CurveLift C) (x : Place ℂ C.functionField) (hx : C.IsIdealPoint x) :
    ∃ y : Place ℂ L.curve.functionField, IsLift L.curve y C x :=
  IdealPointSanity.exists_isLift_of_closure_eq L.curve C (closure_image_curve L) x hx

/-- For a finitely generated group, every irreducible curve of characters of the representations
in `SLₙ(ℂ)` has a lift, for every `n`: the projection to characters is onto, the representation
variety is affine, and the curve is an affine variety by itself. -/
theorem nonempty_curveLift [Group.FG G] (C : Curve (characterCoordinateRingSL n G)) :
    Nonempty (CurveLift C) := by
  obtain ⟨D, -, hcl⟩ := exists_curve_closure_image_eq_of_separates (coordinateRingSL n G)
    (characterCoordinateRingSL n G) (characterComap n G) coordinateRingSL.eq_of_forall_apply_eq
    coordinateRingSL.exists_forall_eq_apply characterCoordinateRingSL.eq_of_forall_apply_eq
    characterMapSL (fun _ _ => rfl)
    (fun χ => by
      obtain ⟨_, ρ, rfl⟩ := χ
      exact ⟨ρ, rfl⟩) C
  obtain ⟨L, -⟩ := (exists_curve_eq_iff_closure_eq D C).2 hcl
  exact ⟨L⟩

/-- For a finitely generated group, every irreducible curve in the variety of characters of the
representations in `SL₂(ℂ)`, with the regular functions `characterCoordinateRing G` that the
theorems of Culler and Shalen use, has a lift. -/
theorem nonempty_curveLift_two [Group.FG G] (C : Curve (characterCoordinateRing G)) :
    Nonempty (CurveLift (n := 2) C) :=
  nonempty_curveLift C

/-! ### The infinite cyclic group, `n = 2` -/

/-- The curve of the diagonal representations `t ↦ diag(u, u⁻¹)` of the infinite cyclic group is
the curve of a lift of the curve of all its characters. -/
theorem exists_curve_eq_diagCurve :
    ∃ L : CurveLift (n := 2) Cyclic.curve, L.curve = Cyclic.diagCurve :=
  (exists_curve_eq_iff_closure_eq (n := 2) Cyclic.diagCurve Cyclic.curve).2
    Cyclic.closure_characterMap_image_diagCurve

/-- On the lift by the diagonal representations, the representation of the lift sends the
`m`-th power of the generator to the diagonal matrix with entries `uᵐ` and `u⁻ᵐ`, where `u` is
the upper left entry of the matrix of the generator. -/
theorem rep_diagCurve (L : CurveLift (n := 2) Cyclic.curve) (h : L.curve = Cyclic.diagCurve)
    (g : Multiplicative ℤ) :
    (L.rep g).1 = !![(L.rep (Multiplicative.ofAdd 1)).1 0 0 ^ Multiplicative.toAdd g, 0;
      0, (L.rep (Multiplicative.ofAdd 1)).1 0 0 ^ (-Multiplicative.toAdd g)] := by
  obtain ⟨D, h1, h2, r, hr⟩ := L
  change D = Cyclic.diagCurve at h
  subst h
  have hrr : r = curveTautologicalRep Cyclic.diagCurve :=
    MonoidHom.ext fun γ => Subtype.ext (Matrix.ext fun i j => hr γ i j)
  subst hrr
  exact IdealPointSanity.curveTautologicalRep_diag g

/-- On the lift by the diagonal representations, the upper left entry `u` of the matrix of the
generator is not a constant: the representation of the lift is not a representation over
`ℂ`. -/
theorem rep_diagCurve_generator_ne_const (L : CurveLift (n := 2) Cyclic.curve)
    (h : L.curve = Cyclic.diagCurve) (c : ℂ) :
    (L.rep (Multiplicative.ofAdd 1)).1 0 0 ≠ algebraMap ℂ L.curve.functionField c := by
  obtain ⟨D, h1, h2, r, hr⟩ := L
  change D = Cyclic.diagCurve at h
  subst h
  have hrr : r = curveTautologicalRep Cyclic.diagCurve :=
    MonoidHom.ext fun γ => Subtype.ext (Matrix.ext fun i j => hr γ i j)
  subst hrr
  exact IdealPointSanity.curveTautologicalRep_diag_generator_ne_const c

/-- The curve of the unipotent representations `t ↦ [[1, s], [0, 1]]` of the infinite cyclic
group lies in the inverse image of the curve of all characters, but the projection to characters
is constant on it: it is the curve of no lift. -/
theorem not_exists_curve_eq_upperCurve :
    ¬ ∃ L : CurveLift (n := 2) Cyclic.curve, L.curve = Cyclic.upperCurve := by
  rintro ⟨L, hL⟩
  refine L.not_const ⟨characterMapB (Cyclic.upper 0), fun ρ hρ => ?_⟩
  rw [hL] at hρ
  obtain ⟨s, rfl⟩ := hρ
  exact Cyclic.characterMapB_upper s

/-! ### The infinite cyclic group, `n = 3` -/

/-- For `n = 3`: the curve of the representations `t ↦ diag(u, u⁻¹, 1)` of the infinite cyclic
group is the curve of a lift of the curve of their characters. -/
theorem exists_curve_eq_cyclicThree :
    ∃ L : CurveLift CyclicThree.curve, L.curve = CyclicThree.diagCurve :=
  (exists_curve_eq_iff_closure_eq CyclicThree.diagCurve CyclicThree.curve).2
    CyclicThree.closure_characterMapSL_image_diagCurve

/-- For `n = 3`: on the lift by the representations `t ↦ diag(u, u⁻¹, 1)`, the representation of
the lift sends the `m`-th power of the generator to `diag(uᵐ, u⁻ᵐ, 1)`, where `u` is the upper
left entry of the matrix of the generator. -/
theorem rep_cyclicThree (L : CurveLift CyclicThree.curve) (h : L.curve = CyclicThree.diagCurve)
    (g : Multiplicative ℤ) :
    (L.rep g).1 = Matrix.diagonal ![(L.rep (Multiplicative.ofAdd 1)).1 0 0 ^ Multiplicative.toAdd g,
      (L.rep (Multiplicative.ofAdd 1)).1 0 0 ^ (-Multiplicative.toAdd g), 1] := by
  obtain ⟨D, h1, h2, r, hr⟩ := L
  change D = CyclicThree.diagCurve at h
  subst h
  have hrr : r = curveTautologicalRep CyclicThree.diagCurve :=
    MonoidHom.ext fun γ => Subtype.ext (Matrix.ext fun i j => hr γ i j)
  subst hrr
  have hu : (curveTautologicalRep CyclicThree.diagCurve (Multiplicative.ofAdd 1)).1 0 0 =
      CyclicThree.ratFuncEquivDiag RatFunc.X := by
    rw [IdealPointSanity.curveTautologicalRep_cyclicThree]
    simp
  rw [hu]
  exact IdealPointSanity.curveTautologicalRep_cyclicThree g

end CharacterVariety.CurveLiftSanity
