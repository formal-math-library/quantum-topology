/-
The hyperbolic shadow of a representation of the polynomial core, by way of the non-quantum one.
-/
import Canon.Lemmas.Checks.FareySet.ShearBendFlip
import Canon.Lemmas.FareySet.ArcSquare
import Canon.Lemmas.FareySet.NondegenerateFlips
import Canon.Lemmas.QuantumTeichmuller.RankOneFamily

/-!
# The hyperbolic shadow

Bonahon and Liu define the hyperbolic shadow in two steps (p. 31).  A representation of the
polynomial core at `q = 1` on a line gives a non-zero number to every edge of every triangulation,
and its shadow is the enhanced homomorphism whose pleated surfaces have these numbers for
parameters: it exists, it is unique up to an isometry of hyperbolic space, and it determines the
representation (Proposition 33).  The shadow of another representation is that of its non-quantum
shadow, the representation on a line in which the generators act as their powers of exponent `N`.
This is the notion `FareySet.CoreRepresentation.IsHyperbolicShadow`.

The shadow exists when no edge that can be exchanged acts by `-1`.  This is so on every surface
without boundary other than the sphere with three punctures.

## Main results

* `Checks.HyperbolicShadow.isHyperbolicShadow_iff_exists`: the two steps.
* `Checks.HyperbolicShadow.exists_isHyperbolicShadow_iff`,
  `Checks.HyperbolicShadow.exists_isHyperbolicShadow`: existence.
* `Checks.HyperbolicShadow.isHyperbolicShadow_iff_exists_conj`: uniqueness.
* `Checks.HyperbolicShadow.eq_of_isHyperbolicShadow`: the shadow determines the representation.
-/

open CentralFractionEval Hyperbolic Skein.QuantumTorus

noncomputable section

namespace Checks.HyperbolicShadow

open _root_.FareySet _root_.FareySet.IdealTriangulation Checks.FareySet

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {r r' : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} {z z' : C → OnePoint ℂ}

/-- The number by which the generator of an inner edge acts in a representation on a line at
`q = 1`. -/
def value (ρ : CoreRepresentation G p cusp ι (1 : ℂˣ) ℂ) (T : IdealTriangulation G p cusp ι)
    (i : {i : ι // T.IsInnerEdge i}) : ℂ :=
  ρ.hom T (InnerChekhovFock.gen 1 T i.1 i.2) 1

/-- A generator acts by its number. -/
theorem hom_gen_eq_smul (ρ : CoreRepresentation G p cusp ι (1 : ℂˣ) ℂ)
    (T : IdealTriangulation G p cusp ι) (i : {i : ι // T.IsInnerEdge i}) :
    ρ.hom T (InnerChekhovFock.gen 1 T i.1 i.2) = value ρ T i • 1 :=
  LinearMap.ext_ring (by simp [value])

/-- **Representations from numbers.**  Non-zero numbers on the inner edges of all triangulations
that change by the coordinate changes at `q = 1` are those of a representation. -/
theorem exists_value_eq [Nonempty (IdealTriangulation G p cusp ι)]
    (X : IdealTriangulation G p cusp ι → ι → ℂ)
    (hX0 : ∀ T h, T.IsInnerEdge h → X T h ≠ 0)
    (hflip : ∀ (T T' : IdealTriangulation G p cusp ι) (i : ι), T.IsFlip T' i →
      1 + X T i ≠ 0 ∧ X T' i = (X T i)⁻¹ ∧ ∀ h, T.IsInnerEdge h → h ≠ i →
        X T' h * (1 + (X T i)⁻¹) ^ T.cornerCount i h = X T h * (1 + X T i) ^ T.cornerCount h i)
    (hre : ∀ (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (h : ι),
      (T.reindex α).IsInnerEdge h → X (T.reindex α) h = X T (α h)) :
    ∃ ρ : CoreRepresentation G p cusp ι (1 : ℂˣ) ℂ, ∀ T i, value ρ T i = X T i.1 := by
  obtain ⟨T₀⟩ := ‹Nonempty (IdealTriangulation G p cusp ι)›
  obtain ⟨Θ, hom, hΘ, hX, hc⟩ := exists_family_of_parameters T₀ hX0 hflip hre
  refine ⟨⟨hom, Θ, hΘ, hc⟩, fun T i => ?_⟩
  change hom T _ 1 = _
  rw [hX]
  simp

/-- The embedding of the algebra of a triangulation in its fraction algebra. -/
abbrev toFraction (T : IdealTriangulation G p cusp ι) :
    T.InnerChekhovFock ℂ (1 : ℂˣ) →ₐ[ℂ] T.InnerFractionAlgebra ℂ (1 : ℂˣ) :=
  toFractionField 1 T.edgeFormInner

/-- If the coordinate change carries a generator to an element `x` with `B * x = A`, the number of
the generator is the quotient of those of `A` and `B`. -/
theorem apply_mul_value (ρ : CoreRepresentation G p cusp ι (1 : ℂˣ) ℂ)
    {T T' : IdealTriangulation G p cusp ι} (i : {i : ι // T'.IsInnerEdge i})
    {A B : T.InnerChekhovFock ℂ (1 : ℂˣ)}
    (h : ∀ Θ : ∀ T T' : IdealTriangulation G p cusp ι,
        T'.InnerFractionAlgebra ℂ (1 : ℂˣ) ≃ₐ[ℂ] T.InnerFractionAlgebra ℂ (1 : ℂˣ),
      IsCoordinateChange 1 Θ →
        toFraction T B * Θ T T' (T'.innerFractionGen 1 i.1 i.2) = toFraction T A) :
    ρ.hom T B 1 * value ρ T' i = ρ.hom T A 1 := by
  obtain ⟨Θ, hΘ, hc⟩ := ρ.compatible
  obtain ⟨P, Q, hQ, hu, hP, hv⟩ := hc T T' i.1 i.2
  have hQ0 : toFraction T Q ≠ 0 := toFractionField_ne_zero hQ
  have h1 : toFraction T (B * P) = toFraction T (A * Q) := by
    have h2 : toFraction T B * (toFraction T P * (toFraction T Q)⁻¹) = toFraction T A :=
      (congrArg (toFraction T B * ·) hP).symm.trans (h Θ hΘ)
    rw [map_mul, map_mul, ← h2, mul_assoc, mul_assoc, inv_mul_cancel₀ hQ0, mul_one]
  have h2 : ρ.hom T B * ρ.hom T' (InnerChekhovFock.gen 1 T' i.1 i.2) = ρ.hom T A := by
    rw [hv, ← mul_assoc, ← map_mul, toFractionField_injective h1, map_mul, mul_assoc,
      Ring.mul_inverse_cancel _ hu, mul_one]
  rw [← h2, hom_gen_eq_smul, mul_smul_comm, mul_one, LinearMap.smul_apply, smul_eq_mul, mul_comm]

/-- The number of a generator does not vanish. -/
theorem value_ne_zero (ρ : CoreRepresentation G p cusp ι (1 : ℂˣ) ℂ)
    (T : IdealTriangulation G p cusp ι) (i : {i : ι // T.IsInnerEdge i}) : value ρ T i ≠ 0 := by
  intro h
  have h1 := ((isUnit_e (R := ℂ) (q := 1) (ω := T.edgeFormInner) (Pi.single i 1)).map
    (ρ.hom T)).ne_zero
  exact h1 ((hom_gen_eq_smul ρ T i).trans (by rw [h, zero_smul]))

/-- The number of a polynomial in the generators. -/
theorem apply_one_add_pow_mul (ρ : CoreRepresentation G p cusp ι (1 : ℂˣ) ℂ)
    (T : IdealTriangulation G p cusp ι) (i h : {i : ι // T.IsInnerEdge i}) (n : ℕ) :
    ρ.hom T ((1 + InnerChekhovFock.gen 1 T i.1 i.2) ^ n * InnerChekhovFock.gen 1 T h.1 h.2) 1 =
      (1 + value ρ T i) ^ n * value ρ T h := by
  have hg : ∀ j : {i : ι // T.IsInnerEdge i}, ρ.hom T (InnerChekhovFock.gen 1 T j.1 j.2) =
      algebraMap ℂ (Module.End ℂ ℂ) (value ρ T j) := fun j =>
    (hom_gen_eq_smul ρ T j).trans (Algebra.algebraMap_eq_smul_one _).symm
  have he : ρ.hom T ((1 + InnerChekhovFock.gen 1 T i.1 i.2) ^ n *
      InnerChekhovFock.gen 1 T h.1 h.2) =
        algebraMap ℂ (Module.End ℂ ℂ) ((1 + value ρ T i) ^ n * value ρ T h) := by
    simp only [map_mul, map_pow, map_add, map_one, hg]
  rw [he, Module.algebraMap_end_apply, smul_eq_mul, mul_one]

section Flip

variable (ρ : CoreRepresentation G p cusp ι (1 : ℂˣ) ℂ) {T T' : IdealTriangulation G p cusp ι}
  {i : ι} (hf : T.IsFlip T' i) (hi : T.IsInnerEdge i) (hi' : T'.IsInnerEdge i)
include hf

/-- A diagonal exchange inverts the number of the exchanged edge. -/
theorem value_of_isFlip_self : value ρ T' ⟨i, hi'⟩ = (value ρ T ⟨i, hi⟩)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  have h := apply_mul_value ρ ⟨i, hi'⟩ (A := 1) (B := InnerChekhovFock.gen 1 T i hi)
    fun Θ hΘ => by
      rw [(hΘ.2.2.2 T T' i hi hi' hf).1, map_one]
      exact mul_inv_cancel₀ (toFractionField_ne_zero (e_ne_zero _))
  rw [map_one (ρ.hom T), Module.End.one_apply] at h
  exact h

/-- The number of an edge with a positive entry. -/
theorem value_of_isFlip_of_pos {h : ι} (hh : T.IsInnerEdge h) (hh' : T'.IsInnerEdge h)
    (hne : h ≠ i) (hpos : 0 < T.adjacency h i) :
    value ρ T' ⟨h, hh'⟩ = (1 + value ρ T ⟨i, hi⟩) ^ T.cornerCount h i * value ρ T ⟨h, hh⟩ := by
  have := T.isFareyAction
  have hn : T.adjacency h i = (T.cornerCount h i : ℤ) := by
    have h1 : T.adjacency h i = (T.cornerCount h i : ℤ) - T.cornerCount i h := rfl
    rw [h1, (hf.cornerCount_of_adjacency h).1 hpos, Nat.cast_zero, sub_zero]
  have h1 := apply_mul_value ρ ⟨h, hh'⟩ (B := 1)
    (A := (1 + InnerChekhovFock.gen 1 T i hi) ^ T.cornerCount h i * InnerChekhovFock.gen 1 T h hh)
    fun Θ hΘ => by
      rw [((hΘ.2.2.2 T T' i hi hf.symm.isInnerEdge hf).2 h hh hh' hne).1 hpos, hn,
        Int.toNat_natCast, map_one, one_mul, map_mul, map_pow, map_add, map_one]
      simp only [Units.val_one, one_pow, one_smul, List.map_const', List.length_range,
        List.prod_replicate]
      rfl
  rw [map_one (ρ.hom T), apply_one_add_pow_mul ρ T ⟨i, hi⟩ ⟨h, hh⟩, Module.End.one_apply,
    one_mul] at h1
  exact h1

/-- **The numbers change as the shear-bend parameters**: for an inner edge `h` other than `i`, with
`u` the number of `i`. -/
theorem value_of_isFlip {h : ι} (hh : T.IsInnerEdge h) (hh' : T'.IsInnerEdge h) (hne : h ≠ i) :
    value ρ T' ⟨h, hh'⟩ * (1 + (value ρ T ⟨i, hi⟩)⁻¹) ^ T.cornerCount i h =
      value ρ T ⟨h, hh⟩ * (1 + value ρ T ⟨i, hi⟩) ^ T.cornerCount h i := by
  have := T.isFareyAction
  have hi' : T'.IsInnerEdge i := hf.symm.isInnerEdge
  obtain ⟨c1, c2, c3⟩ := hf.cornerCount_of_adjacency h
  have hadj : T.adjacency h i = (T.cornerCount h i : ℤ) - T.cornerCount i h := rfl
  have h0 := value_ne_zero ρ T ⟨i, hi⟩
  rcases lt_trichotomy 0 (T.adjacency h i) with hs | hs | hs
  · rw [c1 hs, pow_zero, mul_one, value_of_isFlip_of_pos ρ hf hi hh hh' hne hs, mul_comm]
  · have key : ∀ A : T.InnerChekhovFock ℂ (1 : ℂˣ),
        (∀ Θ : ∀ T T' : IdealTriangulation G p cusp ι,
            T'.InnerFractionAlgebra ℂ (1 : ℂˣ) ≃ₐ[ℂ] T.InnerFractionAlgebra ℂ (1 : ℂˣ),
          IsCoordinateChange 1 Θ → Θ T T' (T'.innerFractionGen 1 h hh') = toFraction T A) →
          value ρ T' ⟨h, hh'⟩ = ρ.hom T A 1 := fun A hA => by
      have h1 := apply_mul_value ρ ⟨h, hh'⟩ (B := 1) (A := A) fun Θ hΘ => by
        rw [map_one, one_mul, hA Θ hΘ]
      rwa [map_one (ρ.hom T), Module.End.one_apply, one_mul] at h1
    have hf2 := fun (Θ : ∀ T T' : IdealTriangulation G p cusp ι,
        T'.InnerFractionAlgebra ℂ (1 : ℂˣ) ≃ₐ[ℂ] T.InnerFractionAlgebra ℂ (1 : ℂˣ))
        (hΘ : IsCoordinateChange 1 Θ) => ((hΘ.2.2.2 T T' i hi hi' hf).2 h hh hh' hne).2.2
    rcases c3 hs.symm with hc | hc
    · have hc' : T.cornerCount h i = 0 := by omega
      rw [hc, hc', pow_zero, pow_zero, mul_one, mul_one,
        key (InnerChekhovFock.gen 1 T h hh) fun Θ hΘ => (hf2 Θ hΘ).1 hs.symm hc]
      rfl
    · have hc' : T.cornerCount h i = 1 := by omega
      have h1 := key (InnerChekhovFock.gen 1 T i hi * InnerChekhovFock.gen 1 T h hh) fun Θ hΘ => by
        rw [(hf2 Θ hΘ).2 hs.symm (by omega), map_mul]
        rfl
      rw [map_mul, hom_gen_eq_smul ρ T ⟨i, hi⟩, hom_gen_eq_smul ρ T ⟨h, hh⟩, smul_mul_smul_comm,
        mul_one, LinearMap.smul_apply, Module.End.one_apply, smul_eq_mul, mul_one] at h1
      rw [hc, hc', pow_one, pow_one, h1]
      field_simp
      ring
  · have hc' : T.cornerCount h i = 0 := by
      have := c2 hs
      omega
    have h1 := value_of_isFlip_of_pos ρ hf.symm hi' hh' hh hne
      (by rw [hf.adjacency_right]; omega)
    rw [hc', pow_zero, mul_one, h1, hf.cornerCount_right, value_of_isFlip_self ρ hf hi hi',
      mul_comm]

/-- An edge that can be exchanged and has a non-zero entry with an inner edge does not act by
`-1`. -/
theorem one_add_value_ne_zero {h : ι} (hh : T.IsInnerEdge h) (h0 : T.adjacency h i ≠ 0) :
    1 + value ρ T ⟨i, hi⟩ ≠ 0 := by
  have := T.isFareyAction
  have hh' : T'.IsInnerEdge h := (hf.isInnerEdge_iff h).1 hh
  have hne : h ≠ i := by
    rintro rfl
    exact h0 (sub_self _)
  obtain ⟨c1, c2, -⟩ := hf.cornerCount_of_adjacency h
  have hadj : T.adjacency h i = (T.cornerCount h i : ℤ) - T.cornerCount i h := rfl
  have h1 := value_of_isFlip ρ hf hi hh hh' hne
  intro h2
  have h3 : 1 + (value ρ T ⟨i, hi⟩)⁻¹ = 0 := by
    rw [← neg_eq_of_add_eq_zero_right h2]
    norm_num
  rw [h2, h3] at h1
  rcases lt_or_gt_of_ne h0 with hs | hs
  · have h4 : T.cornerCount h i = 0 := by
      have := c2 hs
      omega
    rw [h4, pow_zero, mul_one, zero_pow (by omega), mul_zero] at h1
    exact value_ne_zero ρ T ⟨h, hh⟩ h1.symm
  · rw [c1 hs, pow_zero, mul_one, zero_pow (by omega), mul_zero] at h1
    exact value_ne_zero ρ T' ⟨h, hh'⟩ h1

end Flip

/-- The numbers follow a re-indexing. -/
theorem value_reindex (ρ : CoreRepresentation G p cusp ι (1 : ℂˣ) ℂ)
    (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) {h : ι} (hh : T.IsInnerEdge (α h))
    (hh' : (T.reindex α).IsInnerEdge h) :
    value ρ (T.reindex α) ⟨h, hh'⟩ = value ρ T ⟨α h, hh⟩ := by
  have h1 := apply_mul_value ρ ⟨h, hh'⟩ (B := 1) (A := InnerChekhovFock.gen 1 T (α h) hh)
    fun Θ hΘ => by
      rw [map_one, one_mul, hΘ.2.2.1 T α h hh hh']
      rfl
  rwa [map_one (ρ.hom T), Module.End.one_apply, one_mul] at h1

/-- An enhanced homomorphism is the shadow of a representation on a line at `q = 1` when it gives
every triangulation a pleated surface with the numbers of the generators as parameters. -/
theorem isHyperbolicShadow_one_iff (ρ : CoreRepresentation G p cusp ι (1 : ℂˣ) ℂ) :
    ρ.IsHyperbolicShadow 1 r z ↔ (∀ (g : G) (c : C), z (g • c) = pslBoundary (r g) (z c)) ∧
      ∀ T : IdealTriangulation G p cusp ι, T.IsShearBendCoordinates r z (value ρ T) := by
  refine and_congr_right fun _ => forall_congr' fun T => ⟨fun ⟨x, hx, h⟩ => ?_, fun h =>
    ⟨_, h, fun i => by rw [pow_one, hom_gen_eq_smul]⟩⟩
  have h1 : value ρ T = x := funext fun i => by
    have h2 := h i
    rw [pow_one] at h2
    rw [value, h2]
    simp
  rwa [h1]

/-- **The shadow under a diagonal exchange**: the points of a pleated surface along `T` with the
numbers of the generators for parameters are those of such a surface along `T'`. -/
theorem isShearBendCoordinates_of_isFlip (ρ : CoreRepresentation G p cusp ι (1 : ℂˣ) ℂ)
    {T T' : IdealTriangulation G p cusp ι} {i : ι} (hf : T.IsFlip T' i) (hi : T.IsInnerEdge i)
    (hne : 1 + value ρ T ⟨i, hi⟩ ≠ 0) (h : T.IsShearBendCoordinates r z (value ρ T)) :
    T'.IsShearBendCoordinates r z (value ρ T') := by
  have := T.isFareyAction
  have hX := isRatio_extend h
  have hx : ∀ (j : ι) (hj : T.IsInnerEdge j), extend (value ρ T) j = value ρ T ⟨j, hj⟩ :=
    fun j hj => by rw [extend, dif_pos hj]
  rw [← hx i hi] at hne
  have hz' := (separates_iff_of_isFlip hf h.2.1 hX).2 hne
  obtain ⟨x', hx'⟩ := exists_isRatio h.1 T'
  have h1 := isShearBendCoordinates_of_isRatio h.1 hz' hx'
  have hi' : T'.IsInnerEdge i := hf.symm.isInnerEdge
  have h2 : value ρ T' = fun j => x' j.1 := funext fun ⟨j, hj'⟩ => by
    have hj : T.IsInnerEdge j := (hf.isInnerEdge_iff j).2 hj'
    by_cases hji : j = i
    · subst hji
      rw [value_of_isFlip_self ρ hf hi hi', ← hx j hi]
      exact (hf.squareRatio_self hX hx').symm
    · have h3 := ratio_of_isFlip hf h.2.1 hX hz' hx' hji hj
      rw [hx i hi, hx j hj, ← value_of_isFlip ρ hf hi hj hj' hji] at h3
      refine (mul_right_cancel₀ (pow_ne_zero _ fun h4 => hne ?_) h3).symm
      rw [hx i hi, ← inv_inv (value ρ T ⟨i, hi⟩), ← neg_eq_of_add_eq_zero_right h4]
      norm_num
  rw [h2]
  exact h1

/-- **When a representation on a line has a shadow**: no edge that can be exchanged acts by `-1`. -/
theorem exists_isHyperbolicShadow_iff [Nonempty (IdealTriangulation G p cusp ι)]
    (ρ : CoreRepresentation G p cusp ι (1 : ℂˣ) ℂ) :
    (∃ r z, ρ.IsHyperbolicShadow 1 r z) ↔
      ∀ (T T' : IdealTriangulation G p cusp ι) (i : ι) (hi : T.IsInnerEdge i), T.IsFlip T' i →
        1 + value ρ T ⟨i, hi⟩ ≠ 0 := by
  constructor
  · rintro ⟨r, z, h⟩ T T' i hi hf
    have h' := (isHyperbolicShadow_one_iff ρ).1 h
    have h1 := (separates_iff_of_isFlip hf (h'.2 T).2.1 (isRatio_extend (h'.2 T))).1 (h'.2 T').2.1
    rwa [extend, dif_pos hi] at h1
  · intro h
    obtain ⟨T₀⟩ := ‹Nonempty (IdealTriangulation G p cusp ι)›
    have := T₀.isFareyAction
    obtain ⟨r, z, h0⟩ := exists_isShearBendCoordinates_of_ne_zero T₀ (value ρ T₀)
      (value_ne_zero ρ T₀)
    have hgen : ∀ U, Relation.ReflTransGen (fun U U' => ∃ i, U.IsFlip U' i) T₀ U →
        U.IsShearBendCoordinates r z (value ρ U) := fun U hU => by
      induction hU with
      | refl => exact h0
      | @tail U U' _ hstep ih =>
        obtain ⟨i, hf⟩ := hstep
        exact isShearBendCoordinates_of_isFlip ρ hf hf.isInnerEdge (h U U' i hf.isInnerEdge hf) ih
    refine ⟨r, z, (isHyperbolicShadow_one_iff ρ).2 ⟨h0.1, fun T => ?_⟩⟩
    obtain ⟨α, hpath⟩ := exists_reflTransGen_isFlip T₀ T
    have h1 := hgen _ hpath
    have he : ∀ a b : C, (T.reindex α).IsEdge s(a, b) ↔ T.IsEdge s(a, b) := fun a b => by
      change (Option.map α.symm (T.label s(a, b))).isSome ↔ (T.label s(a, b)).isSome
      rw [Option.isSome_map]
    refine ⟨h1.1, fun a b hab => h1.2.1 a b ((he a b).2 hab), fun i v₁ v₂ v₃ v₄ hq hl => ?_⟩
    obtain ⟨j, hj⟩ := α.surjective i.1
    have hij : T.IsInnerEdge (α j) := hj ▸ i.2
    have hj' : (T.reindex α).IsInnerEdge j := (isInnerEdge_reindex_iff T α j).2 hij
    have h2 := h1.2.2 ⟨j, hj'⟩ v₁ v₂ v₃ v₄ ((isLiftedSquare_reindex_iff T α _ _ _ _).2 hq)
      ((label_reindex_eq_some_iff T α _ j).2 (hl.trans (congrArg some hj.symm)))
    rw [← h2, value_reindex ρ T α hij hj']
    exact congrArg (value ρ T) (Subtype.ext hj.symm)

omit [Fintype ι] [DecidableEq ι] in
/-- An edge that can be exchanged has a non-zero entry with a side of its square, unless the surface
is the union of the two faces beside it. -/
theorem exists_adjacency_ne_zero {T T' : IdealTriangulation G p cusp ι} {i : ι}
    (hf : T.IsFlip T' i) (hι : T.HasEnoughEdges) : ∃ h, T.adjacency h i ≠ 0 := by
  classical
  have := T.isFareyAction
  obtain ⟨v₁, v₂, v₃, v₄, a, b, c, d, hq, hq', hi, hi', ⟨ha, hb, hc, hd⟩, ⟨ha', hb', hc', hd'⟩⟩ :=
    hf.exists_square
  obtain ⟨t1, t2, t3, t4⟩ := hf.not_three_sides hq hi ha hb hc hd
  by_contra hno
  push Not at hno
  have hadj : ∀ h, ((if h = b then 1 else 0) + (if h = d then 1 else 0) : ℤ) =
      (if h = a then 1 else 0) + (if h = c then 1 else 0) := fun h => by
    have h1 := hno h
    rw [adjacency, hq.cornerCount_right hi hb hd, hq.cornerCount_left hi ha hc] at h1
    push_cast at h1
    omega
  have k1 := hadj a
  have k2 := hadj c
  have k3 := hq.label_eq_of_two_loops hι
  have k4 := hq'.label_eq_of_two_loops (show T'.HasEnoughEdges from hι)
  rw [ha, hb, hc, hd] at k3
  rw [ha', hb', hc', hd'] at k4
  simp only [Option.some.injEq] at k3 k4
  clear hadj hno ha hb hc hd ha' hb' hc' hd' hq hq' hi hi'
  grind

/-- **Existence of the shadow.**  On a surface without boundary other than the sphere with three
punctures every representation on a line has a shadow. -/
theorem exists_isHyperbolicShadow (T₀ : IdealTriangulation G p cusp ι) (hι : T₀.HasEnoughEdges)
    (hin : ∀ i, T₀.IsInnerEdge i) (ρ : CoreRepresentation G p cusp ι (1 : ℂˣ) ℂ) :
    ∃ r z, ρ.IsHyperbolicShadow 1 r z := by
  have : Nonempty (IdealTriangulation G p cusp ι) := ⟨T₀⟩
  refine (exists_isHyperbolicShadow_iff ρ).2 fun T T' i hi hf => ?_
  have := T.isFareyAction
  obtain ⟨h, h0⟩ := exists_adjacency_ne_zero hf (show T.HasEnoughEdges from hι)
  exact one_add_value_ne_zero ρ hf hi (T₀.isInnerEdge_of_forall T hin h) h0

/-- **A representation on a line is determined by its shadow.** -/
theorem eq_of_isHyperbolicShadow {ρ ρ' : CoreRepresentation G p cusp ι (1 : ℂˣ) ℂ}
    (h : ρ.IsHyperbolicShadow 1 r z) (h' : ρ'.IsHyperbolicShadow 1 r z) : ρ = ρ' := by
  have key : ρ.hom = ρ'.hom := funext fun T => by
    have : Finite {i : ι // T.IsInnerEdge i} := inferInstance
    refine algHom_ext_single 1 T.edgeFormInner fun i => ?_
    have h1 : value ρ T = value ρ' T :=
      (eq_iff_exists_conj_of_isShearBendCoordinates (((isHyperbolicShadow_one_iff ρ).1 h).2 T)
        (((isHyperbolicShadow_one_iff ρ').1 h').2 T)).2 ⟨1, by simp, by simp⟩
    have h2 := hom_gen_eq_smul ρ T i
    rw [h1, ← hom_gen_eq_smul ρ' T i] at h2
    exact h2
  cases ρ
  cases ρ'
  simp only at key
  subst key
  rfl

section Quantum

variable {κ : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V] [Nontrivial V] {N : ℕ}
  {ρ : CoreRepresentation G p cusp ι κ V}

/-- **The shadow is unique up to an isometry of hyperbolic space.** -/
theorem isHyperbolicShadow_iff_exists_conj [Nonempty (IdealTriangulation G p cusp ι)]
    (h : ρ.IsHyperbolicShadow N r z) :
    ρ.IsHyperbolicShadow N r' z' ↔ ∃ A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
      (∀ g, r' g = A * r g * A⁻¹) ∧ ∀ c, z' c = pslBoundary A (z c) := by
  constructor
  · intro h'
    obtain ⟨T⟩ := ‹Nonempty (IdealTriangulation G p cusp ι)›
    obtain ⟨x, hx, hρ⟩ := h.2 T
    obtain ⟨x', hx', hρ'⟩ := h'.2 T
    refine (eq_iff_exists_conj_of_isShearBendCoordinates hx hx').1 (funext fun i => ?_)
    exact smul_left_injective ℂ (one_ne_zero (α := Module.End ℂ V)) ((hρ i).symm.trans (hρ' i))
  · rintro ⟨A, hr, hz⟩
    have heq : ∀ (g : G) (c : C), z' (g • c) = pslBoundary (r' g) (z' c) := fun g c => by
      rw [hz, hz, h.1, hr, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← map_mul, ← map_mul,
        inv_mul_cancel_right]
    refine ⟨heq, fun T => ?_⟩
    obtain ⟨x, hx, hρ⟩ := h.2 T
    refine ⟨x, ⟨heq, fun a b hab e => hx.2.1 a b hab ?_, fun i v₁ v₂ v₃ v₄ hq hl => ?_⟩, hρ⟩
    · rw [hz, hz] at e
      exact (pslBoundary A).injective e
    · rw [hz, hz, hz, hz, shearBendRatio_pslBoundary]
      exact hx.2.2 i v₁ v₂ v₃ v₄ hq hl

/-- **The shadow in two steps**, as on p. 31: `(r, z)` is the hyperbolic shadow of `ρ` exactly when
it is that of the non-quantum shadow of `ρ`, a representation on a line at `q = 1` by whose numbers
the powers of exponent `N` of the generators act in `ρ`. -/
theorem isHyperbolicShadow_iff_exists [Nonempty (IdealTriangulation G p cusp ι)] :
    ρ.IsHyperbolicShadow N r z ↔ ∃ ρ₁ : CoreRepresentation G p cusp ι (1 : ℂˣ) ℂ,
      (∀ (T : IdealTriangulation G p cusp ι) (i : {i : ι // T.IsInnerEdge i}),
        ρ.hom T (InnerChekhovFock.gen κ T i.1 i.2) ^ N = value ρ₁ T i • 1) ∧
      ρ₁.IsHyperbolicShadow 1 r z := by
  constructor
  · intro h
    choose X hX using exists_isRatio (p := p) (cusp := cusp) (ι := ι) h.1
    have hz : ∀ T : IdealTriangulation G p cusp ι, Separates T z := fun T => by
      obtain ⟨x, hx, -⟩ := h.2 T
      exact hx.2.1
    have hXx : ∀ (T : IdealTriangulation G p cusp ι) (i : {i : ι // T.IsInnerEdge i}),
        ρ.hom T (InnerChekhovFock.gen κ T i.1 i.2) ^ N = X T i.1 • 1 := fun T i => by
      obtain ⟨x, hx, hρ⟩ := h.2 T
      rw [hρ, (eq_iff_exists_conj_of_isShearBendCoordinates hx
        (isShearBendCoordinates_of_isRatio h.1 (hz T) (hX T))).2 ⟨1, by simp, by simp⟩]
    have hX0 : ∀ (T : IdealTriangulation G p cusp ι) (i : ι), T.IsInnerEdge i → X T i ≠ 0 :=
      fun T i hi h0 => by
        have h1 := ((isUnit_e (R := ℂ) (q := κ) (ω := T.edgeFormInner)
          (Pi.single ⟨i, hi⟩ 1)).map (ρ.hom T)).pow N
        exact h1.ne_zero ((hXx T ⟨i, hi⟩).trans (by rw [h0, zero_smul]))
    have hre : ∀ (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (j : ι),
        (T.reindex α).IsInnerEdge j → X (T.reindex α) j = X T (α j) := fun T α j hj => by
      obtain ⟨s, hs⟩ := T.exists_label_eq (α j)
      induction s using Sym2.ind with
      | _ a c =>
        obtain ⟨d, b, hq⟩ := ((isInnerEdge_reindex_iff T α j).1 hj).exists_isLiftedSquare hs
        rw [hX _ j _ _ _ _ ((isLiftedSquare_reindex_iff T α _ _ _ _).2 hq)
          ((label_reindex_eq_some_iff T α _ j).2 hs), hX T (α j) _ _ _ _ hq hs]
    obtain ⟨ρ₁, hρ₁⟩ := exists_value_eq X hX0 (fun T T' i hf =>
      ⟨(separates_iff_of_isFlip hf (hz T) (hX T)).1 (hz T'), hf.squareRatio_self (hX T) (hX T'),
        fun j hj hji => ratio_of_isFlip hf (hz T) (hX T) (hz T') (hX T') hji hj⟩) hre
    refine ⟨ρ₁, fun T i => by rw [hρ₁, hXx], (isHyperbolicShadow_one_iff ρ₁).2 ⟨h.1, fun T => ?_⟩⟩
    rw [show value ρ₁ T = fun i => X T i.1 from funext (hρ₁ T)]
    exact isShearBendCoordinates_of_isRatio h.1 (hz T) (hX T)
  · rintro ⟨ρ₁, hρ₁, h⟩
    exact ⟨h.1, fun T => ⟨value ρ₁ T, ((isHyperbolicShadow_one_iff ρ₁).1 h).2 T, hρ₁ T⟩⟩

end Quantum

end Checks.HyperbolicShadow

end
