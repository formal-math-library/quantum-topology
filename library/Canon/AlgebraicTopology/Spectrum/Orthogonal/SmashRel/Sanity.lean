import Canon.AlgebraicTopology.Spectrum.Orthogonal.SmashRel
import Mathlib.Analysis.Complex.Isometry

/-!
# Tests for `SmashRel`

The sign representation of `ℤˣ` on `ℝ` with the based `ℤˣ`-space `ℤ`; the whole isometry group
of `V` acting on `V`, where evaluation tells `g` from `g⁻¹`; the collapse below the dimension of
`V`; and the quotient `O(V, W)/O(V)` as a Thom space over the Grassmannian.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped OnePoint

namespace OrthogonalEmbeddingSpace.SmashRel.Sanity

open OrthogonalEmbeddingSpace

/-- `ℤˣ` acting on `ℝ` by sign. -/
def signRep : ℤˣ →* (ℝ ≃ₗᵢ[ℝ] ℝ) where
  toFun g := if g = 1 then 1 else LinearIsometryEquiv.neg ℝ
  map_one' := if_pos rfl
  map_mul' g h := by
    rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or h with rfl | rfl <;>
      ext <;> norm_num

/-- `-1` acts by negation. -/
theorem signRep_neg_one : signRep (-1) = LinearIsometryEquiv.neg ℝ :=
  show (if (-1 : ℤˣ) = 1 then (1 : ℝ ≃ₗᵢ[ℝ] ℝ) else _) = _ from if_neg (by decide)

/-- `ℤ`, based at `0`, with `ℤˣ` acting by multiplication. -/
def signSet : Under (𝟙_ (Action TopCat.{0} ℤˣ)) :=
  Under.mk (Y := ⟨TopCat.of ℤ,
    { toFun g := TopCat.ofHom ⟨fun n => (g : ℤ) * n, continuous_of_discreteTopology⟩
      map_one' := TopCat.ext fun n => one_mul n
      map_mul' g h := TopCat.ext fun n => mul_assoc (g : ℤ) h n }⟩)
    { hom := TopCat.ofHom (ContinuousMap.const _ 0)
      comm := fun g => TopCat.ext fun _ => (mul_zero (g : ℤ)).symm }

/-- The finite point `(-id, 0)` of `O(ℝ, ℝ)`. -/
def negPt : OrthogonalEmbeddingSpace ℝ ℝ :=
  precomp (LinearIsometryEquiv.neg ℝ) (OrthogonalEmbeddingSpace.id ℝ)

/-- The base point of the example is `0`. -/
theorem basePt_signSet : SemifreeSmash.basePt signSet = (0 : ℤ) := rfl

/-- Both actions enter: `[(-id, 0), 1] = [(id, 0), -1]`. -/
theorem negPt_one_rel :
    (Quot.mk _ (negPt, (1 : ℤ)) : Quot (SmashRel ℝ signRep signSet)) =
      Quot.mk _ (OrthogonalEmbeddingSpace.id ℝ, (-1 : ℤ)) := by
  have h := Quot.sound (SmashRel.orbit (ρ := signRep) (A := signSet) (-1 : ℤˣ)
    (OrthogonalEmbeddingSpace.id ℝ) (1 : ℤ))
  rw [signRep_neg_one] at h
  exact h

/-- A pair with base point in the second coordinate becomes the base point. -/
theorem id_zero_rel :
    (Quot.mk _ (OrthogonalEmbeddingSpace.id ℝ, (0 : ℤ)) : Quot (SmashRel ℝ signRep signSet)) =
      Quot.mk _ ((∞ : OrthogonalEmbeddingSpace ℝ ℝ), (0 : ℤ)) :=
  Quot.sound (.base (OrthogonalEmbeddingSpace.id ℝ))

/-- A pair with `∞` in the first coordinate becomes the base point. -/
theorem infty_one_rel :
    (Quot.mk _ ((∞ : OrthogonalEmbeddingSpace ℝ ℝ), (1 : ℤ)) : Quot (SmashRel ℝ signRep signSet)) =
      Quot.mk _ ((∞ : OrthogonalEmbeddingSpace ℝ ℝ), (0 : ℤ)) :=
  Quot.sound (SmashRel.infty (ρ := signRep) (A := signSet) (1 : ℤ))

/-- The sign of a finite point `(φ, w)` of `O(ℝ, ℝ)`, namely `φ 1`, and `0` at `∞`. -/
def deg (x : OrthogonalEmbeddingSpace ℝ ℝ) : ℝ :=
  x.elim 0 fun p => p.1.1 1

/-- A point of the example as a real number. -/
def val (n : signSet.right.V) : ℝ :=
  Int.cast (n : ℤ)

/-- `deg` of a composite with a sign. -/
theorem deg_precomp (g : ℤˣ) (x : OrthogonalEmbeddingSpace ℝ ℝ) :
    deg (precomp (signRep g) x) = (g : ℤ) * deg x := by
  induction x using OnePoint.rec with
  | infty => simp [deg, precomp]
  | coe p =>
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [map_one, Units.val_one, Int.cast_one, one_mul]; rfl
    · change p.1.1 ((signRep (-1)) 1) = _
      rw [show signRep (-1) = LinearIsometryEquiv.neg ℝ from signRep_neg_one]
      simp [deg]

/-- `[(id, 0), 1]` differs from `[(id, 0), -1]`: the product of sign and coordinate is invariant. -/
theorem id_one_ne_id_neg_one :
    (Quot.mk _ (OrthogonalEmbeddingSpace.id ℝ, (1 : ℤ)) : Quot (SmashRel ℝ signRep signSet)) ≠
      Quot.mk _ (OrthogonalEmbeddingSpace.id ℝ, (-1 : ℤ)) := fun h => by
  have hF : ∀ r s, SmashRel ℝ signRep signSet r s →
      deg r.1 * val r.2 = deg s.1 * val s.2 := by
    intro r s hrs
    induction hrs using SmashRel.casesGenerators with
    | orbit g x a =>
      have ha : val ((signSet.right.ρ g).hom a) = (g : ℤ) * val a := Int.cast_mul (g : ℤ) (a : ℤ)
      change deg (precomp (signRep g) x) * val a = deg x * val ((signSet.right.ρ g).hom a)
      rw [deg_precomp, ha]
      ring
    | infty a => exact (zero_mul _).trans (zero_mul _).symm
    | base x =>
      have h0 : val (SemifreeSmash.basePt signSet) = 0 := Int.cast_zero
      simp [h0]
  have h' := congrArg (Quot.lift _ hF) h
  have e : deg (OrthogonalEmbeddingSpace.id ℝ) = 1 := rfl
  have h1 : val (1 : ℤ) = 1 := Int.cast_one
  have h2 : val (-1 : ℤ) = -1 := by simp [val]
  change deg (OrthogonalEmbeddingSpace.id ℝ) * val (1 : ℤ) =
    deg (OrthogonalEmbeddingSpace.id ℝ) * val (-1 : ℤ) at h'
  rw [e, h1, h2] at h'
  norm_num at h'

section IsometryGroup

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W]

variable (V) in
/-- `V`, based at `0`, with its group of all linear isometries acting by application. -/
def isometrySet : Under (𝟙_ (Action TopCat.{0} (V ≃ₗᵢ[ℝ] V))) :=
  Under.mk (Y := ⟨TopCat.of V,
    { toFun g := TopCat.ofHom ⟨g, g.continuous⟩
      map_one' := TopCat.ext fun _ => rfl
      map_mul' _ _ := TopCat.ext fun _ => rfl }⟩)
    { hom := TopCat.ofHom (ContinuousMap.const _ 0)
      comm := fun g => TopCat.ext fun _ => (map_zero g).symm }

/-- Evaluation `((φ, w), v) ↦ φ v`, with value `0` at `∞`. -/
def evalPt (x : OrthogonalEmbeddingSpace V W) (v : V) : W :=
  x.elim 0 fun p => p.1.1 v

/-- Over the whole group of isometries of `V`, which is not commutative from dimension `2` on,
evaluation `((φ, w), v) ↦ φ v` is constant on the generating pairs: `(φ ∘ g) v = φ (g v)`. -/
theorem evalPt_eq_of_rel {r s : OrthogonalEmbeddingSpace V W × (isometrySet V).right.V}
    (h : SmashRel W (MonoidHom.id (V ≃ₗᵢ[ℝ] V)) (isometrySet V) r s) :
    evalPt r.1 r.2 = evalPt s.1 s.2 := by
  induction h using SmashRel.casesGenerators with
  | orbit g x a =>
    induction x using OnePoint.rec with
    | infty => rfl
    | coe p => rfl
  | infty a => rfl
  | base x =>
    induction x using OnePoint.rec with
    | infty => rfl
    | coe p => exact map_zero p.1.1

end IsometryGroup

/-- The rotation of the plane by a quarter turn, of order `4`. -/
def quarterTurn : ℂ ≃ₗᵢ[ℝ] ℂ :=
  rotation ⟨Complex.I, mem_sphere_zero_iff_norm.2 Complex.norm_I⟩

/-- The finite point `(quarter turn, 0)` of `O(ℂ, ℂ)`. -/
def turnPt : OrthogonalEmbeddingSpace ℂ ℂ :=
  precomp quarterTurn (OrthogonalEmbeddingSpace.id ℂ)

/-- The balancing moves `g` across, not `g⁻¹`: `[(R, 0), 1] = [(id, 0), R 1] = [(id, 0), i]` for
the quarter turn `R`. -/
theorem turnPt_one_rel :
    (Quot.mk _ (turnPt, (1 : ℂ)) :
        Quot (SmashRel ℂ (MonoidHom.id (ℂ ≃ₗᵢ[ℝ] ℂ)) (isometrySet ℂ))) =
      Quot.mk _ (OrthogonalEmbeddingSpace.id ℂ, quarterTurn 1) :=
  Quot.sound (SmashRel.orbit (ρ := MonoidHom.id (ℂ ≃ₗᵢ[ℝ] ℂ)) (A := isometrySet ℂ) quarterTurn
    (OrthogonalEmbeddingSpace.id ℂ) (1 : ℂ))

/-- `[(R, 0), 1]` is not `[(id, 0), R⁻¹ 1] = [(id, 0), -i]`. -/
theorem turnPt_one_ne :
    (Quot.mk _ (turnPt, (1 : ℂ)) :
        Quot (SmashRel ℂ (MonoidHom.id (ℂ ≃ₗᵢ[ℝ] ℂ)) (isometrySet ℂ))) ≠
      Quot.mk _ (OrthogonalEmbeddingSpace.id ℂ, quarterTurn⁻¹ 1) := fun h => by
  have e : quarterTurn 1 = quarterTurn⁻¹ 1 := congrArg
    (Quot.lift (r := SmashRel ℂ (MonoidHom.id (ℂ ≃ₗᵢ[ℝ] ℂ)) (isometrySet ℂ))
      (fun p => (evalPt p.1 p.2 : ℂ)) fun _ _ => evalPt_eq_of_rel) h
  have e' : quarterTurn (quarterTurn 1) = 1 := by
    rw [e]
    exact quarterTurn.apply_symm_apply 1
  change Complex.I * (Complex.I * (1 : ℂ)) = 1 at e'
  rw [mul_one, Complex.I_mul_I] at e'
  norm_num at e'

section Collapse

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {G : Type} [Group G]

omit [FiniteDimensional ℝ V] in
/-- When `dim W < dim V` there is no isometric embedding, and `O(V, W) ∧_G A` is one point. -/
theorem mk_eq_base_of_finrank_lt (hd : Module.finrank ℝ W < Module.finrank ℝ V)
    (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (A : Under (𝟙_ (Action TopCat.{0} G)))
    (p : OrthogonalEmbeddingSpace V W × A.right.V) :
    (Quot.mk _ p : Quot (SmashRel W ρ A)) = Quot.mk _ (∞, SemifreeSmash.basePt A) := by
  obtain ⟨x, a⟩ := p
  induction x using OnePoint.rec with
  | infty => exact Quot.sound (SmashRel.infty a)
  | coe q =>
    exact absurd (LinearMap.finrank_le_finrank_of_injective (injective_of_mem q)) (not_le.2 hd)

variable (V) in
/-- `S⁰`, based at `false`, with trivial action of the isometries of `V`. -/
def sphereZero : Under (𝟙_ (Action TopCat.{0} (V ≃ₗᵢ[ℝ] V))) :=
  Under.mk (Y := ⟨TopCat.of Bool,
    { toFun _ := TopCat.ofHom (ContinuousMap.id _)
      map_one' := rfl
      map_mul' _ _ := rfl }⟩)
    { hom := TopCat.ofHom (ContinuousMap.const _ false)
      comm := fun _ => TopCat.ext fun _ => rfl }

/-- `(φ, w) ↦ (φ(V), w)` on the non-base point of `S⁰`, `∞` on the base point. -/
def thomPoint (x : OrthogonalEmbeddingSpace V W) (b : Bool) :
    GrassmannComplementThom W (Module.finrank ℝ V) :=
  bif b then x.map imagePoint else ∞

/-- The source's example `O(ℝᵐ, ℝᵐ⁺ⁿ) ∧_{O(m)} S⁰ = O(ℝᵐ, ℝᵐ⁺ⁿ)/O(m)`: for every `V` and `W`,
`[(φ, w)] ↦ (φ(V), w)` is a bijection onto the Thom space of the complement bundle over the
Grassmannian, so `SmashRel` identifies exactly the `O(V)`-orbits. -/
theorem smashRel_sphereZero_bijective :
    ∃ h : ∀ r s, SmashRel W (MonoidHom.id (V ≃ₗᵢ[ℝ] V)) (sphereZero V) r s →
        thomPoint r.1 r.2 = thomPoint s.1 s.2,
      Function.Bijective (Quot.lift (r := SmashRel W (MonoidHom.id (V ≃ₗᵢ[ℝ] V)) (sphereZero V))
        (fun r => thomPoint r.1 r.2) h) := by
  refine ⟨fun r s hrs => ?_, ?_, ?_⟩
  · induction hrs using SmashRel.casesGenerators with
    | orbit g x a =>
      cases a with
      | false => rfl
      | true =>
        induction x using OnePoint.rec with
        | infty => rfl
        | coe p => exact imagePoint_precomp g p
    | infty a => cases a <;> rfl
    | base x => rfl
  · rintro ⟨x, a⟩ ⟨y, b⟩ e
    have base : ∀ z : OrthogonalEmbeddingSpace V W,
        (Quot.mk _ (z, false) : Quot (SmashRel W (MonoidHom.id (V ≃ₗᵢ[ℝ] V)) (sphereZero V))) =
          Quot.mk _ (∞, false) :=
      fun z => Quot.sound (SmashRel.base (A := sphereZero V) z)
    have top : (Quot.mk _ ((∞ : OrthogonalEmbeddingSpace V W), true) :
        Quot (SmashRel W (MonoidHom.id (V ≃ₗᵢ[ℝ] V)) (sphereZero V))) = Quot.mk _ (∞, false) :=
      Quot.sound (SmashRel.infty (A := sphereZero V) true)
    cases a <;> cases b
    · exact (base x).trans (base y).symm
    · induction y using OnePoint.rec with
      | infty => exact (base x).trans top.symm
      | coe q => exact absurd e.symm (OnePoint.coe_ne_infty _)
    · induction x using OnePoint.rec with
      | infty => exact top.trans (base y).symm
      | coe p => exact absurd e (OnePoint.coe_ne_infty _)
    · induction x using OnePoint.rec with
      | infty =>
        induction y using OnePoint.rec with
        | infty => rfl
        | coe q => exact absurd e.symm (OnePoint.coe_ne_infty _)
      | coe p =>
        induction y using OnePoint.rec with
        | infty => exact absurd e (OnePoint.coe_ne_infty _)
        | coe q =>
          obtain ⟨g, hg⟩ := exists_precomp_of_imagePoint_eq (OnePoint.coe_injective e)
          have h1 := Quot.sound (SmashRel.orbit (ρ := MonoidHom.id (V ≃ₗᵢ[ℝ] V))
            (A := sphereZero V) g (OnePoint.some p) true)
          exact h1.symm.trans (congrArg (Quot.mk _) (Prod.ext hg.symm rfl))
  · intro z
    obtain ⟨⟨x⟩, hx⟩ := (toGrassmannComplement_bijective (V := V) (W := W)).2 z
    exact ⟨Quot.mk _ (x, true), hx⟩

end Collapse

end OrthogonalEmbeddingSpace.SmashRel.Sanity

end
