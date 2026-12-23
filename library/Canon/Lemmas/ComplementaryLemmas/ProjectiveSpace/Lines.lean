/-
The lines over infinite complex projective space.
-/
import Canon.AlgebraicTopology.ComplexOriented.Periodic
import Canon.Lemmas.OpenCochains.Naturality

/-!
# Lines over a space with a map to infinite complex projective space

Let `g` be a continuous map from a space `X` to the projective space of the Hilbert space of square
summable sequences.  The pairs of a point `x` and a vector of the line `g x` form a complex line
bundle over `X`.  It is trivial where a coordinate of `g x` does not vanish.

## Main definitions and results

* `ComplementaryLemmas.ProjectiveSpace.Lines g`, `ComplementaryLemmas.ProjectiveSpace.atlas g`: the bundle.
* `ComplementaryLemmas.ProjectiveSpace.euler R g`: its Euler class.
* `ComplementaryLemmas.ProjectiveSpace.map_euler`: the Euler class is natural.
-/

open Topology OpenCochains AlgebraicTopology

noncomputable section

namespace ComplementaryLemmas.ProjectiveSpace

/-- The Hilbert space of square summable sequences of complex numbers. -/
abbrev Hilbert : Type := lp (fun _ : ℕ => ℂ) 2

/-- The points of infinite complex projective space. -/
abbrev Point : Type := ULift.{0} (Quotient (projectivizationSetoid ℂ Hilbert))

/-- The line through a vector. -/
def line (v : {v : Hilbert // v ≠ 0}) : Point :=
  ULift.up (Quotient.mk _ v)

/-- Every point is the line through a vector. -/
theorem exists_line (p : Point) : ∃ v, line v = p := by
  obtain ⟨p⟩ := p
  obtain ⟨v, rfl⟩ := Quotient.exists_rep p
  exact ⟨v, rfl⟩

/-- Proportional vectors have the same line. -/
theorem line_eq_iff {v w : {v : Hilbert // v ≠ 0}} : line v = line w ↔ ∃ c : ℂˣ, c • w.1 = v.1 :=
  ⟨fun h => Quotient.exact (congrArg ULift.down h), fun h => congrArg ULift.up (Quotient.sound h)⟩

/-- Taking the line is an open quotient map. -/
theorem isOpenQuotientMap_line : IsOpenQuotientMap line := by
  refine Homeomorph.ulift.symm.isOpenQuotientMap.comp ⟨Quotient.mk_surjective, continuous_quot_mk,
    fun U hU => isQuotientMap_quot_mk.isOpen_preimage.1 ?_⟩
  have h (c : ℂˣ) : Continuous fun v : {v : Hilbert // v ≠ 0} =>
      (⟨c • v.1, (smul_ne_zero_iff_ne c).2 v.2⟩ : {v : Hilbert // v ≠ 0}) :=
    ((continuous_const_smul (c : ℂ)).comp continuous_subtype_val).subtype_mk _
  convert isOpen_iUnion fun c : ℂˣ => hU.preimage (h c) using 1
  ext v
  simp only [Set.mem_preimage, Set.mem_iUnion]
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨c, hc⟩ := Quotient.exact h
    exact ⟨c, (Subtype.ext hc : (⟨c • v.1, _⟩ : {v : Hilbert // v ≠ 0}) = w) ▸ hw⟩
  · rintro ⟨c, hc⟩
    exact ⟨_, hc, Quotient.sound ⟨c, rfl⟩⟩

/-- The vectors of a line. -/
abbrev vectors (p : Point) : Submodule ℂ Hilbert :=
  Projectivization.submodule (show Projectivization ℂ Hilbert from p.down)

/-- The vectors of the line through `v` are the multiples of `v`. -/
theorem mem_vectors_line {v : {v : Hilbert // v ≠ 0}} {u : Hilbert} :
    u ∈ vectors (line v) ↔ ∃ c : ℂ, c • v.1 = u := by
  change u ∈ Projectivization.submodule (Projectivization.mk ℂ v.1 v.2) ↔ _
  rw [Projectivization.submodule_mk, Submodule.mem_span_singleton]

/-- A vector other than zero of a line spans it. -/
theorem line_eq_of_mem {v : {v : Hilbert // v ≠ 0}} {p : Point} (h : v.1 ∈ vectors p) :
    line v = p := by
  obtain ⟨w, rfl⟩ := exists_line p
  obtain ⟨c, hc⟩ := mem_vectors_line.1 h
  refine line_eq_iff.2 ⟨Units.mk0 c fun h0 => v.2 ?_, hc⟩
  rw [← hc, h0, zero_smul]

/-- The vector of a line whose coordinate of index `k` is `1`, if there is one. -/
def normal (k : ℕ) (p : Point) : Hilbert :=
  Quotient.lift (s := projectivizationSetoid ℂ Hilbert) (fun v => (v.1 k)⁻¹ • v.1)
    (fun v w ⟨c, hc⟩ => by
      change (c : ℂ) • w.1 = v.1 at hc
      rw [← hc, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_inv, smul_smul, mul_right_comm,
        inv_mul_cancel₀ c.ne_zero, one_mul]) p.down

/-- The normal vector of the line through `v`. -/
theorem normal_line (k : ℕ) (v : {v : Hilbert // v ≠ 0}) :
    normal k (line v) = (v.1 k)⁻¹ • v.1 :=
  rfl

/-- The lines on which the coordinate of index `k` is not zero. -/
def domain (k : ℕ) : Set Point :=
  {p | normal k p ≠ 0}

/-- A vector spans a line in the domain of index `k` if its coordinate is not zero. -/
theorem line_mem_domain {k : ℕ} {v : {v : Hilbert // v ≠ 0}} :
    line v ∈ domain k ↔ v.1 k ≠ 0 := by
  change normal k (line v) ≠ 0 ↔ _
  rw [normal_line, smul_ne_zero_iff, and_iff_left v.2, ne_eq, inv_eq_zero]

/-- The domains are open. -/
theorem isOpen_domain (k : ℕ) : IsOpen (domain k) := by
  refine isOpenQuotientMap_line.isQuotientMap.isOpen_preimage.1 ?_
  have h : line ⁻¹' domain k = {v | v.1 k ≠ 0} := Set.ext fun _ => line_mem_domain
  rw [h]
  exact isOpen_ne_fun ((lp.evalCLM ℂ _ 2 k).continuous.comp continuous_subtype_val)
    continuous_const

/-- The domains cover. -/
theorem exists_mem_domain (p : Point) : ∃ k, p ∈ domain k := by
  obtain ⟨v, rfl⟩ := exists_line p
  by_contra h
  push Not at h
  exact v.2 (lp.ext (funext fun k => not_not.1 fun hk => h k (line_mem_domain.2 hk)))

/-- The normal vectors depend continuously on the line. -/
theorem continuousOn_normal (k : ℕ) : ContinuousOn (normal k) (domain k) := by
  refine fun p hp => ContinuousAt.continuousWithinAt ?_
  obtain ⟨v, rfl⟩ := exists_line p
  refine isOpenQuotientMap_line.continuousAt_comp_iff.1 ?_
  have h : Continuous fun v : {v : Hilbert // v ≠ 0} => v.1 k :=
    (lp.evalCLM ℂ _ 2 k).continuous.comp continuous_subtype_val
  exact (h.continuousAt.inv₀ (line_mem_domain.1 hp)).smul continuous_subtype_val.continuousAt

/-- The normal vector lies on the line. -/
theorem normal_mem (k : ℕ) (p : Point) : normal k p ∈ vectors p := by
  obtain ⟨v, rfl⟩ := exists_line p
  exact mem_vectors_line.2 ⟨_, rfl⟩

/-- A vector of a line is determined by a coordinate that does not vanish on the line. -/
theorem smul_normal {k : ℕ} {p : Point} (hp : p ∈ domain k) {u : Hilbert} (hu : u ∈ vectors p) :
    u k • normal k p = u := by
  obtain ⟨v, rfl⟩ := exists_line p
  obtain ⟨c, rfl⟩ := mem_vectors_line.1 hu
  rw [normal_line, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_smul, mul_assoc,
    mul_inv_cancel₀ (line_mem_domain.1 hp), mul_one]

/-- The coordinate of the normal vector is `1`. -/
theorem normal_apply {k : ℕ} {p : Point} (hp : p ∈ domain k) : normal k p k = 1 := by
  obtain ⟨v, rfl⟩ := exists_line p
  rw [normal_line, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    inv_mul_cancel₀ (line_mem_domain.1 hp)]

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (g : C(X, Point))

/-- The pairs of a point `x` and a vector of the line `g x`. -/
abbrev Lines : Type :=
  {w : X × Hilbert // w.2 ∈ vectors (g w.1)}

/-- The projection to `X`. -/
def proj : C(Lines g, X) :=
  ⟨fun w => w.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- The pairs with a vector other than zero. -/
def offZero : Set (Lines g) :=
  {w | w.1.2 ≠ 0}

/-- The atlas of the line bundle. -/
def atlas : LineAtlas (proj g) (offZero g) where
  U k := g ⁻¹' domain k
  isOpen k := (isOpen_domain k).preimage g.continuous
  cover := Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 (exists_mem_domain (g x))
  chart k :=
    { toFun := fun p => ⟨⟨(p.1.1, p.2 • normal k (g p.1.1)),
        (vectors (g p.1.1)).smul_mem p.2 (normal_mem k _)⟩, p.1.2⟩
      invFun := fun w => (⟨w.1.1.1, w.2⟩, w.1.1.2 k)
      left_inv := fun p => Prod.ext rfl (by
        change (p.2 • normal k (g p.1.1)) k = p.2
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, normal_apply p.1.2, mul_one])
      right_inv := fun w => Subtype.ext (Subtype.ext (Prod.ext rfl (smul_normal w.2 w.1.2)))
      continuous_toFun := by
        have h : Continuous fun x : ↥(g ⁻¹' domain k) => normal k (g x.1) :=
          (continuousOn_normal k).comp_continuous (g.continuous.comp continuous_subtype_val)
            fun x => x.2
        exact (((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_snd.smul (h.comp continuous_fst))).subtype_mk _).subtype_mk _
      continuous_invFun := by
        refine Continuous.prodMk ((continuous_fst.comp (continuous_subtype_val.comp
          continuous_subtype_val)).subtype_mk _) ?_
        exact (lp.evalCLM ℂ _ 2 k).continuous.comp (continuous_snd.comp
          (continuous_subtype_val.comp continuous_subtype_val)) }
  proj_chart _ _ := rfl
  mem_iff k p := by
    change p.2 • normal k (g p.1.1) ≠ 0 ↔ _
    rw [smul_ne_zero_iff]
    exact and_iff_left p.1.2
  change i j x hi hj := ⟨normal j (g x) i, fun h => hj (by
      rw [← smul_normal hi (normal_mem j (g x)), h, zero_smul]), fun z =>
    Subtype.ext (Prod.ext rfl (by
      change z • normal j (g x) = (normal j (g x) i * z) • normal i (g x)
      rw [mul_comm, mul_smul, smul_normal hi (normal_mem j (g x))]))⟩

variable (R : Type) [CommRing R]

/-- The Euler class of the line bundle. -/
def euler : singularCohomologyB R X R 2 :=
  (atlas g).euler R

/-- The Euler class is natural. -/
theorem map_euler (f : C(Y, X)) :
    singularCohomologyB.map R R 2 f (euler g R) = euler (g.comp f) R := by
  let F : C(Lines (g.comp f), Lines g) :=
    ⟨fun w => ⟨(f w.1.1, w.1.2), w.2⟩, by fun_prop⟩
  refine LineAtlas.map_euler (A := atlas g) (A' := atlas (g.comp f)) (F := F)
    (fun i y => ⟨i, ⟨f y.1, y.2⟩, 1, one_ne_zero, ContinuousMap.ext fun z => ?_⟩)
    (fun _ hw => hw) rfl
  refine Subtype.ext (Prod.ext rfl ?_)
  change z • normal i (g (f y.1)) = (1 * z) • normal i (g (f y.1))
  rw [one_mul]

end ComplementaryLemmas.ProjectiveSpace
