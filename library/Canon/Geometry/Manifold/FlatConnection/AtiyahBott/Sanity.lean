/-
Tests for the form of Atiyah–Bott and Goldman on twisted cohomology of a surface.
-/
import Canon.Gauge.AtiyahBott.Sanity
import Canon.Geometry.Manifold.FlatConnection.AtiyahBott
import Canon.QuantumRep.SUn.Moduli
import Mathlib.Analysis.Quaternion
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for `FlatConnection.atiyahBottGoldmanForm`

The form is alternating and invariant under conjugation.  At the trivial connection on the torus
it is `B(u a, v b) - B(u b, v a)`, so it is nondegenerate there, and for unit quaternions it takes
the value of the integral `Gauge.atiyahBottForm` on constant one-forms.  For `SU(n)` with the
form `Re tr(XY) / 8π²` it is `QuantumRep.SUn.atiyahBottPairing`.  At an irreducible connection
of the genus two surface in the unit quaternions with holonomy `-1` it is not zero.
-/

noncomputable section

namespace FlatConnection.AtiyahBott.Sanity

open scoped Manifold ContDiff Quaternion Real RealInnerProductSpace

section General

variable {g : ℕ} {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {d : Subgroup.center G} (B : LieGroup.OrthogonalStructure I G)
  (ρ : centralHolonomyVariety g G d)

/-- The cocycles at a flat connection. -/
abbrev Z := tangentCocycles (LieGroup.adjointRepresentation I G) fun x => ρ.1 (some x)

/-- The value on two classes is that of the representing cocycles. -/
theorem atiyahBottGoldmanForm_mk (u v : Z (I := I) ρ) :
    atiyahBottGoldmanForm B ρ (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) =
      goldmanForm (LieGroup.adjointRepresentation I G) B.form (fun x => ρ.1 (some x)) u.1 v.1 :=
  rfl

/-- The form is alternating. -/
theorem atiyahBottGoldmanForm_isAlt : (atiyahBottGoldmanForm B ρ).IsAlt := fun x => by
  induction x using Submodule.Quotient.induction_on with
  | H u =>
    rw [atiyahBottGoldmanForm_mk]
    have h := goldmanForm_swap B.isSymm B.adjoint_invariant u.2 (v := u.1)
    linarith

/-- An infinitesimal conjugation pairs to zero with every class. -/
theorem atiyahBottGoldmanForm_conj_class (ξ : GroupLieAlgebra I G) (u v : Z (I := I) ρ)
    (hu : u.1 = fun x => LieGroup.adjointRepresentation I G (ρ.1 (some x)) ξ - ξ) :
    atiyahBottGoldmanForm B ρ (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) = 0 := by
  have h : (Submodule.Quotient.mk u : twistedCohomology (LieGroup.adjointRepresentation I G)
      fun x => ρ.1 (some x)) = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨ξ, hu.symm⟩
  rw [h, map_zero, LinearMap.zero_apply]

/-- The form at the conjugate connection is the transported form. -/
theorem atiyahBottGoldmanForm_smul (k : G) (u v : Z (I := I) ρ)
    (u' v' : Z (I := I) (ConjAct.toConjAct k • ρ))
    (hu : ∀ x, u'.1 x = LieGroup.adjointRepresentation I G k (u.1 x))
    (hv : ∀ x, v'.1 x = LieGroup.adjointRepresentation I G k (v.1 x)) :
    atiyahBottGoldmanForm B (ConjAct.toConjAct k • ρ) (Submodule.Quotient.mk u')
        (Submodule.Quotient.mk v') =
      atiyahBottGoldmanForm B ρ (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) := by
  rw [atiyahBottGoldmanForm_mk, atiyahBottGoldmanForm_mk]
  set A := LieGroup.adjointRepresentation I G
  have hx : ∀ x, (ConjAct.toConjAct k • ρ).1 (some x) = k * ρ.1 (some x) * k⁻¹ := fun _ => rfl
  have hl : ∀ w, FreeGroup.lift (fun x => (ConjAct.toConjAct k • ρ).1 (some x)) w =
      k * FreeGroup.lift (fun x => ρ.1 (some x)) w * k⁻¹ := fun w => by
    rw [← FreeGroup.lift_unique ((MulAut.conj k).toMonoidHom.comp
      (FreeGroup.lift fun x => ρ.1 (some x))) (f := fun x => (ConjAct.toConjAct k • ρ).1 (some x))
      (fun x => by simp [hx]) (x := w)]
    rfl
  have ht : ∀ (w : Z (I := I) ρ) (w' : Z (I := I) (ConjAct.toConjAct k • ρ)),
      (∀ x, w'.1 x = A k (w.1 x)) → ∀ l,
      termCocycle A (fun x => (ConjAct.toConjAct k • ρ).1 (some x)) l w'.1 =
        A k (termCocycle A (fun x => ρ.1 (some x)) l w.1) := by
    intro w w' hw l
    simp only [termCocycle, LinearMap.comp_apply, hl, map_mul, Module.End.mul_apply]
    refine congrArg (A k ∘ₗ A _) ?_
    obtain ⟨x, _ | _⟩ := (surfaceWord g).get l <;>
      simp [letterCocycle, hw, hx, map_mul, mul_assoc]
  have hinv : ∀ x y, B.form (A k x) (A k y) = B.form x y := B.adjoint_invariant k
  have hu' := ht u u' hu
  have hv' := ht v v' hv
  simp only [goldmanForm, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.compl₁₂_apply,
    LinearMap.proj_apply, hu', hv', hu, hv, hinv]

/-- The term of the `l`th letter, for any natural number `l`. -/
def term (A : Representation ℝ G (GroupLieAlgebra I G)) (σ : Fin g × Fin 2 → G)
    (y₀ : (Fin g × Fin 2) × Bool) (l : ℕ) (u : Fin g × Fin 2 → GroupLieAlgebra I G) :
    GroupLieAlgebra I G :=
  A (FreeGroup.lift σ (FreeGroup.mk ((surfaceWord g).take l)))
    (letterCocycle A σ (((surfaceWord g)[l]?).getD y₀) u)

omit [LieGroup I ∞ G] in
/-- The terms indexed by positions in the word are those indexed by natural numbers. -/
theorem termCocycle_eq_term (A : Representation ℝ G (GroupLieAlgebra I G))
    (σ : Fin g × Fin 2 → G) (y₀ : (Fin g × Fin 2) × Bool) (l : Fin (surfaceWord g).length)
    (u : Fin g × Fin 2 → GroupLieAlgebra I G) :
    termCocycle A σ l u = term A σ y₀ l u := by
  simp [termCocycle, term]

/-- The cocycle condition as a sum over natural numbers. -/
theorem mem_Z_iff (y₀ : (Fin g × Fin 2) × Bool) (u : Fin g × Fin 2 → GroupLieAlgebra I G) :
    u ∈ Z (I := I) ρ ↔ ∑ l ∈ Finset.range (surfaceWord g).length,
      term (LieGroup.adjointRepresentation I G) (fun x => ρ.1 (some x)) y₀ l u = 0 := by
  rw [← Fin.sum_univ_eq_sum_range fun l =>
    term (LieGroup.adjointRepresentation I G) (fun x => ρ.1 (some x)) y₀ l u]
  simp [tangentCocycles, termCocycle_eq_term _ _ y₀]

/-- The value as a sum over natural numbers. -/
theorem atiyahBottGoldmanForm_mk_range (y₀ : (Fin g × Fin 2) × Bool) (u v : Z (I := I) ρ) :
    atiyahBottGoldmanForm B ρ (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) =
      ∑ l ∈ Finset.range (surfaceWord g).length, ∑ m ∈ Finset.range l,
        B.form (term (LieGroup.adjointRepresentation I G) (fun x => ρ.1 (some x)) y₀ m u.1)
          (term (LieGroup.adjointRepresentation I G) (fun x => ρ.1 (some x)) y₀ l v.1) +
      ∑ x, B.form (u.1 x) (v.1 x) := by
  rw [atiyahBottGoldmanForm_mk, ← Fin.sum_univ_eq_sum_range fun l => ∑ m ∈ Finset.range l,
    B.form (term (LieGroup.adjointRepresentation I G) (fun x => ρ.1 (some x)) y₀ m u.1)
      (term (LieGroup.adjointRepresentation I G) (fun x => ρ.1 (some x)) y₀ l v.1)]
  simp [goldmanForm, termCocycle_eq_term _ _ y₀, ← sum_Iio_eq_sum_range]

/-- At the trivial connection every tuple is a cocycle on the torus. -/
theorem mem_cocycles_torus (ρ : centralHolonomyVariety 1 G d) (h : ∀ x, ρ.1 (some x) = 1)
    (u : Fin 1 × Fin 2 → GroupLieAlgebra I G) : u ∈ Z (I := I) ρ := by
  rw [mem_Z_iff ρ ((0, 0), true)]
  simp [term, letterCocycle, Finset.sum_range_succ, surfaceWord, h, List.finRange_succ,
    FreeGroup.lift_mk]

/-- At the trivial connection on the torus the value is `B(u a, v b) - B(u b, v a)`. -/
theorem atiyahBottGoldmanForm_torus (ρ : centralHolonomyVariety 1 G d)
    (h : ∀ x, ρ.1 (some x) = 1) (u v : Z (I := I) ρ) :
    atiyahBottGoldmanForm B ρ (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) =
      B.form (u.1 (0, 0)) (v.1 (0, 1)) - B.form (u.1 (0, 1)) (v.1 (0, 0)) := by
  rw [atiyahBottGoldmanForm_mk_range B ρ ((0, 0), true)]
  simp [term, letterCocycle, Finset.sum_range_succ, surfaceWord, h, List.finRange_succ,
    FreeGroup.lift_mk, Fintype.sum_prod_type]
  ring

/-- At the trivial connection on the torus the form is nondegenerate. -/
theorem atiyahBottGoldmanForm_torus_nondegenerate (ρ : centralHolonomyVariety 1 G d)
    (h : ∀ x, ρ.1 (some x) = 1) (u : Z (I := I) ρ)
    (hu : ∀ v : Z (I := I) ρ,
      atiyahBottGoldmanForm B ρ (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) = 0) :
    u = 0 := by
  have h0 : ∀ Y, B.form (u.1 (0, 0)) Y = 0 := fun Y => by
    simpa [atiyahBottGoldmanForm_torus B ρ h, Pi.single_apply] using
      hu ⟨Pi.single (0, 1) Y, mem_cocycles_torus ρ h _⟩
  have h1 : ∀ Y, B.form (u.1 (0, 1)) Y = 0 := fun Y => by
    simpa [atiyahBottGoldmanForm_torus B ρ h, Pi.single_apply] using
      hu ⟨Pi.single (0, 0) Y, mem_cocycles_torus ρ h _⟩
  refine Subtype.ext (funext fun ⟨i, j⟩ => ?_)
  obtain rfl : i = 0 := Subsingleton.elim _ _
  fin_cases j
  · exact B.nondegenerate.1 _ h0
  · exact B.nondegenerate.1 _ h1

end General

/-- At the trivial connection on the torus with group `U(1)` the value is
`B(u a, v b) - B(u b, v a)`. -/
theorem atiyahBottGoldmanForm_torus_circle (B : LieGroup.OrthogonalStructure (𝓡 1) Circle)
    (ρ : centralHolonomyVariety 1 Circle 1) (h : ∀ x, ρ.1 (some x) = 1)
    (u v : tangentCocycles (LieGroup.adjointRepresentation (𝓡 1) Circle)
      fun x => ρ.1 (some x)) :
    atiyahBottGoldmanForm B ρ (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) =
      B.form (u.1 (0, 0)) (v.1 (0, 1)) - B.form (u.1 (0, 1)) (v.1 (0, 0)) :=
  atiyahBottGoldmanForm_torus B ρ h u v

section SpecialUnitary

open QuantumRep.SUn Matrix

variable {g n : ℕ} {d : ZMod n}

/-- `SU(n)` acts on matrices by conjugation. -/
def matrixConj (n : ℕ) :
    Representation ℝ (specialUnitaryGroup (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ) where
  toFun k := LinearMap.mulLeft ℝ k.1 ∘ₗ LinearMap.mulRight ℝ (star k.1)
  map_one' := LinearMap.ext fun X => by simp
  map_mul' k l := LinearMap.ext fun X => by simp [mul_assoc]

/-- The form `Re tr(XY) / 8π²`. -/
def traceForm (n : ℕ) : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ) :=
  LinearMap.mk₂ ℝ (fun X Y => (X * Y).trace.re / (8 * π ^ 2))
    (fun X X' Y => by simp [add_mul, trace_add, add_div])
    (fun r X Y => by simp [trace_smul, mul_div_assoc])
    (fun X Y Y' => by simp [mul_add, trace_add, add_div])
    (fun r X Y => by simp [trace_smul, mul_div_assoc])

/-- The form `Re tr(XY) / 8π²` is symmetric. -/
theorem traceForm_isSymm : (traceForm n).IsSymm :=
  ⟨fun X Y => by simp [traceForm, trace_mul_comm X Y]⟩

/-- The form `Re tr(XY) / 8π²` is invariant under conjugation. -/
theorem traceForm_matrixConj (k : specialUnitaryGroup (Fin n) ℂ) (X Y) :
    traceForm n (matrixConj n k X) (matrixConj n k Y) = traceForm n X Y := by
  have h : star k.1 * k.1 = 1 := (Matrix.mem_specialUnitaryGroup_iff.1 k.2).1.1
  have e : k.1 * (X * star k.1) * (k.1 * (Y * star k.1)) = k.1 * (X * Y) * star k.1 := by
    simp only [mul_assoc]
    rw [← mul_assoc (star k.1), h, one_mul]
  show (k.1 * (X * star k.1) * (k.1 * (Y * star k.1))).trace.re / _ = (X * Y).trace.re / _
  rw [e, trace_mul_cycle, h, one_mul]

/-- The central element acts trivially. -/
theorem matrixConj_relator (ρ : IrreducibleRep g n d) :
    matrixConj n (FreeGroup.lift (fun x => ρ.1.1 (some x)) (FreeGroup.mk (surfaceWord g))) = 1 :=
  LinearMap.ext fun X => by
    have h : ρ.holonomy (FreeGroup.mk (surfaceWord g)) * star (ρ.holonomy _) = 1 :=
      ρ.holonomy_mul_star (FreeGroup.mk (surfaceWord g))
    show ρ.holonomy (FreeGroup.mk (surfaceWord g)) *
      (X * star (ρ.holonomy (FreeGroup.mk (surfaceWord g)))) = X
    rw [IrreducibleRep.holonomy_relator] at h ⊢
    obtain ⟨c, hc⟩ : ∃ c : ℂ, (specialUnitaryCentre n d).1.1 = c • 1 := ⟨_, rfl⟩
    rw [hc] at h ⊢
    simp only [star_smul, star_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
      at h ⊢
    rw [← one_mul X, ← smul_mul_assoc]
    rw [h]

variable {ρ : IrreducibleRep g n d} (c : ρ.tangentCocycles)

/-- A cocycle on words is the sum of its terms on the letters of a prefix. -/
theorem apply_prefix (l : ℕ) (hl : l ≤ (surfaceWord g).length) :
    c.1 (FreeGroup.mk ((surfaceWord g).take l)) =
      ∑ m : Fin l, termCocycle (matrixConj n) (fun x => ρ.1.1 (some x))
        (Fin.castLE hl m) (fun x => c.1 (FreeGroup.of x)) := by
  have hone : c.1 1 = 0 := by
    have h := c.2.2.1 1 1
    rw [mul_one, IrreducibleRep.holonomy, map_one, OneMemClass.coe_one, star_one, one_mul,
      mul_one, right_eq_add] at h
    exact h
  induction l with
  | zero => simpa [← FreeGroup.one_eq_mk] using hone
  | succ l ih =>
    rw [List.take_succ_eq_append_getElem (by omega), ← FreeGroup.mul_mk, c.2.2.1,
      Fin.sum_univ_castSucc]
    refine congrArg₂ (· + ·) (ih (by omega)) ?_
    have hlet : ∀ y : (Fin g × Fin 2) × Bool, c.1 (FreeGroup.mk [y]) =
        letterCocycle (matrixConj n) (fun x => ρ.1.1 (some x)) y
          fun x => c.1 (FreeGroup.of x) := by
      rintro ⟨x, _ | _⟩
      · have h := c.2.2.1 (FreeGroup.of x)⁻¹ (FreeGroup.of x)
        rw [inv_mul_cancel, hone] at h
        rw [show FreeGroup.mk [(x, false)] = (FreeGroup.of x)⁻¹ from rfl,
          eq_neg_of_add_eq_zero_left h.symm]
        simp [letterCocycle, matrixConj, IrreducibleRep.holonomy, mul_assoc]
      · simp [letterCocycle]
        rfl
    rw [hlet]
    simp [termCocycle, matrixConj, IrreducibleRep.holonomy, mul_assoc]

/-- The values on the generators of a cocycle on words. -/
def genValues : tangentCocycles (matrixConj n) fun x => ρ.1.1 (some x) :=
  ⟨fun x => c.1 (FreeGroup.of x), by
    have h := apply_prefix c _ le_rfl
    rw [List.take_length, c.2.2.2] at h
    simpa [tangentCocycles] using h.symm⟩

/-- For `SU(n)` with the form `Re tr(XY) / 8π²` this is `QuantumRep.SUn.atiyahBottPairing`. -/
theorem surfacePairing_eq_atiyahBottPairing (c' : ρ.tangentCocycles) :
    surfacePairing (fun x => ρ.1.1 (some x)) (traceForm n) traceForm_isSymm traceForm_matrixConj
        (matrixConj_relator ρ) (Submodule.Quotient.mk (genValues c))
        (Submodule.Quotient.mk (genValues c')) = atiyahBottPairing c c' := by
  set σ := fun x => ρ.1.1 (some x)
  have hs : ∀ (c : ρ.tangentCocycles) (l : Fin (surfaceWord g).length),
      c.1 (FreeGroup.mk ((surfaceWord g).take l)) =
        ∑ m ∈ Finset.Iio l, termCocycle (matrixConj n) σ m fun x => c.1 (FreeGroup.of x) := by
    intro c l
    rw [apply_prefix c l l.2.le]
    refine Finset.sum_bij (fun m _ => Fin.castLE l.2.le m)
      (fun m _ => Finset.mem_Iio.2 m.2) (fun a _ b _ h => Fin.castLE_injective _ h)
      (fun m hm => ⟨⟨m.1, Fin.lt_def.1 (Finset.mem_Iio.1 hm)⟩, Finset.mem_univ _, rfl⟩)
      fun m _ => rfl
  have hsucc : ∀ (c : ρ.tangentCocycles) (l : Fin (surfaceWord g).length),
      c.1 (FreeGroup.mk ((surfaceWord g).take (l + 1))) =
        c.1 (FreeGroup.mk ((surfaceWord g).take l)) +
          termCocycle (matrixConj n) σ l fun x => c.1 (FreeGroup.of x) := by
    intro c l
    rw [apply_prefix c (l + 1) l.2, apply_prefix c l l.2.le, Fin.sum_univ_castSucc]
    rfl
  have hanti : goldmanForm (matrixConj n) (traceForm n) σ (fun x => c'.1 (FreeGroup.of x))
      (fun x => c.1 (FreeGroup.of x)) = -goldmanForm (matrixConj n) (traceForm n) σ
        (fun x => c.1 (FreeGroup.of x)) (fun x => c'.1 (FreeGroup.of x)) :=
    goldmanForm_swap traceForm_isSymm traceForm_matrixConj (genValues c).2
  show goldmanForm (matrixConj n) (traceForm n) σ (fun x => c.1 (FreeGroup.of x))
    (fun x => c'.1 (FreeGroup.of x)) = _
  have hG : ∀ a b : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ,
      goldmanForm (matrixConj n) (traceForm n) σ a b =
        ∑ l, ((∑ m ∈ Finset.Iio l, termCocycle (matrixConj n) σ m a) *
          termCocycle (matrixConj n) σ l b).trace.re / (8 * π ^ 2) +
        ∑ x, (a x * b x).trace.re / (8 * π ^ 2) := fun a b => by
    simp [goldmanForm, traceForm, Finset.sum_mul, trace_sum, Finset.sum_div]
  rw [atiyahBottPairing, ← Fin.sum_univ_eq_sum_range fun l =>
    Matrix.trace (c.1 (FreeGroup.mk ((surfaceWord g).take l)) *
        c'.1 (FreeGroup.mk ((surfaceWord g).take (l + 1))) -
      c'.1 (FreeGroup.mk ((surfaceWord g).take l)) *
        c.1 (FreeGroup.mk ((surfaceWord g).take (l + 1))))]
  simp only [hsucc, hs, mul_add, trace_sub, trace_add, Complex.re_sum, Complex.sub_re,
    Complex.add_re, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    trace_mul_comm
      (∑ m ∈ Finset.Iio _, termCocycle (matrixConj n) σ m fun x => c'.1 (FreeGroup.of x))
      (∑ m ∈ Finset.Iio _, termCocycle (matrixConj n) σ m fun x => c.1 (FreeGroup.of x))]
  rw [hG, hG] at hanti
  rw [hG]
  simp only [trace_mul_comm (c'.1 (FreeGroup.of _)) (c.1 (FreeGroup.of _)), ← Finset.sum_div]
    at hanti ⊢
  field_simp at hanti ⊢
  linarith

end SpecialUnitary

section Quaternion

open Metric

instance : Fact (Module.finrank ℝ ℍ[ℝ] = 3 + 1) := ⟨Quaternion.finrank_eq_four⟩

/-- The unit quaternions, `SU(2)`. -/
abbrev S3 := sphere (0 : ℍ[ℝ]) 1

/-- Conjugation of quaternions as a real linear map. -/
def starLinear : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] where
  toFun := star
  map_add' := star_add
  map_smul' r q := by ext <;> simp

/-- The unit quaternions are a Lie group. -/
instance : LieGroup (𝓡 3) ∞ S3 where
  contMDiff_mul := by
    have h : ContMDiff ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        fun p : S3 × S3 => (p.1 : ℍ[ℝ]) * (p.2 : ℍ[ℝ]) :=
      ((contDiff_fst.mul contDiff_snd).contMDiff (f := fun z : ℍ[ℝ] × ℍ[ℝ] => z.1 * z.2)).comp
        ((contMDiff_coe_sphere.comp contMDiff_fst).prodMk_space
          (contMDiff_coe_sphere.comp contMDiff_snd))
    exact h.codRestrict_sphere (fun p => (p.1 * p.2).2)
  contMDiff_inv := by
    have e : ∀ p : S3, ((p⁻¹ : S3) : ℍ[ℝ]) = star (p : ℍ[ℝ]) := fun p => by
      rw [Metric.unitSphere.coe_inv, Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self,
        norm_eq_of_mem_sphere p, one_mul, inv_one, one_smul]
    have h : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : S3 => ((p⁻¹ : S3) : ℍ[ℝ]) := by
      simp only [e]
      exact (starLinear.toContinuousLinearMap.contDiff.contMDiff).comp
        (contMDiff_coe_sphere (n := 3))
    exact h.codRestrict_sphere (fun p => (p⁻¹).2)

/-- The inclusion of the Lie algebra of the unit quaternions in the quaternions. -/
def incl : GroupLieAlgebra (𝓡 3) S3 →L[ℝ] ℍ[ℝ] :=
  mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ((↑) : S3 → ℍ[ℝ]) 1

/-- The inclusion is injective. -/
theorem eq_zero_of_incl_eq_zero {X : GroupLieAlgebra (𝓡 3) S3} (h : incl X = 0) : X = 0 :=
  mfderiv_coe_sphere_injective (1 : S3) (h.trans (map_zero incl).symm)

/-- The adjoint representation is conjugation of quaternions. -/
theorem incl_adjointRep (p : S3) (X : GroupLieAlgebra (𝓡 3) S3) :
    incl (LieGroup.adjointRep (𝓡 3) p X) = (p : ℍ[ℝ]) * incl X * ((p⁻¹ : S3) : ℍ[ℝ]) := by
  set L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
    (ContinuousLinearMap.mul ℝ ℍ[ℝ] (p : ℍ[ℝ])).comp
      ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip ((p⁻¹ : S3) : ℍ[ℝ]))
  have hι : ∀ q : S3, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ((↑) : S3 → ℍ[ℝ]) q := fun q =>
    (contMDiff_coe_sphere (n := 3) (m := ∞)).mdifferentiableAt (by simp)
  have hfun : ((↑) : S3 → ℍ[ℝ]) ∘ (fun a : S3 => p * a * p⁻¹) = L ∘ ((↑) : S3 → ℍ[ℝ]) :=
    funext fun a => by simp [L, mul_assoc]
  have h1 := mfderiv_comp (I'' := 𝓘(ℝ, ℍ[ℝ])) (1 : S3) (hι ((fun a : S3 => p * a * p⁻¹) 1))
    (LieGroup.mdifferentiableAt_conj (𝓡 3) p 1)
  have h2 := mfderiv_comp (I' := 𝓘(ℝ, ℍ[ℝ])) (1 : S3) L.mdifferentiableAt (hι 1)
  rw [L.mfderiv_eq] at h2
  rw [hfun, h2] at h1
  have key : ∀ y : S3, y = 1 →
      (mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ((↑) : S3 → ℍ[ℝ]) y : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ]) =
        incl := fun y hy => by subst hy; rfl
  have h3 := DFunLike.congr_fun h1 X
  have h4 : incl (LieGroup.adjointRep (𝓡 3) p X) = L (incl X) :=
    (DFunLike.congr_fun (key (p * 1 * p⁻¹) (by simp)).symm _).trans h3.symm
  rw [h4]
  show (p : ℍ[ℝ]) * (incl X * ((p⁻¹ : S3) : ℍ[ℝ])) = _
  rw [mul_assoc]

/-- The invariant form `(X, Y) / 2π²`, with `i`, `j`, `k` orthonormal. -/
def quaternionForm : LieGroup.OrthogonalStructure (𝓡 3) S3 where
  form := (1 / (2 * π ^ 2)) • (innerₗ ℍ[ℝ]).compl₁₂ incl.toLinearMap incl.toLinearMap
  nondegenerate := by
    have hne : ∀ X, ⟪incl X, incl X⟫ = 0 → X = 0 := fun X h =>
      eq_zero_of_incl_eq_zero (inner_self_eq_zero.1 h)
    refine ⟨fun X h => hne X ?_, fun X h => hne X ?_⟩ <;>
      simpa [Real.pi_ne_zero] using h X
  isSymm := ⟨fun X Y => by simp [real_inner_comm]⟩
  adjoint_invariant p X Y := by
    simp only [LinearMap.smul_apply, LinearMap.compl₁₂_apply, innerₗ_apply_apply,
      ContinuousLinearMap.coe_coe, incl_adjointRep]
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two (incl X),
      ← add_mul, ← mul_add]
    simp [norm_eq_of_mem_sphere]

/-- A tangent vector of the unit quaternions at one has real part zero. -/
theorem incl_re (X : GroupLieAlgebra (𝓡 3) S3) : (incl X).re = 0 := by
  have h : incl X ∈ (ℝ ∙ ((1 : S3) : ℍ[ℝ]))ᗮ := by
    rw [← range_mfderiv_coe_sphere (n := 3) (1 : S3)]
    exact ⟨X, rfl⟩
  simpa [Submodule.mem_orthogonal_singleton_iff_inner_right, Quaternion.inner_def] using h

/-- The trivial connection. -/
def trivialConnection (g : ℕ) : centralHolonomyVariety g S3 1 :=
  ⟨fun _ => 1, fun r _ => by
    rw [show FreeGroup.lift (fun _ : Option (Fin g × Fin 2) => (1 : S3)) = 1 from
      FreeGroup.ext_hom _ _ fun _ => by simp]
    rfl, rfl⟩

/-- On the torus the class of a constant form `X dx + Y dy` has values `X`, `Y` on the two
generators, and the form is the integral `Gauge.atiyahBottForm`. -/
theorem atiyahBottGoldmanForm_eq_integral
    (u v : Z (I := 𝓡 3) (trivialConnection 1)) :
    atiyahBottGoldmanForm quaternionForm (trivialConnection 1) (Submodule.Quotient.mk u)
        (Submodule.Quotient.mk v) =
      Gauge.atiyahBottForm (Manifold.FlatTorus.orientation 2)
        (Gauge.Connection.flatTorusQuaternion (incl (u.1 (0, 0))) (incl (u.1 (0, 1)))
          (incl_re _) (incl_re _))
        (Gauge.Connection.flatTorusQuaternion (incl (v.1 (0, 0))) (incl (v.1 (0, 1)))
          (incl_re _) (incl_re _)) := by
  rw [atiyahBottGoldmanForm_torus quaternionForm _ (fun _ => rfl),
    Gauge.atiyahBottForm_flatTorusQuaternion]
  simp [quaternionForm]
  ring

/-- The quaternion `i`, as a quaternion. -/
def quatI : ℍ[ℝ] := ((Complex.I : ℂ) : ℍ[ℝ])

/-- The quaternion `j`, as a quaternion. -/
def quatJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

@[simp] theorem quatJ_re : quatJ.re = 0 := rfl
@[simp] theorem quatJ_imI : quatJ.imI = 0 := rfl
@[simp] theorem quatJ_imJ : quatJ.imJ = 1 := rfl
@[simp] theorem quatJ_imK : quatJ.imK = 0 := rfl

/-- The quaternion `i`. -/
def qi : S3 := ⟨quatI, by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, sq,
    ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp [quatI]⟩

/-- The quaternion `j`. -/
def qj : S3 := ⟨quatJ, by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, sq,
    ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp⟩

/-- The central element `-1`. -/
def negOne : Subgroup.center S3 :=
  ⟨⟨-1, by simp⟩, Subgroup.mem_center_iff.2 fun p => Subtype.ext (by simp)⟩

/-- The commutator of `i` and `j` is `-1`. -/
theorem qi_qj : qi * (qj * (qi⁻¹ * qj⁻¹)) = negOne.1 := by
  apply Subtype.ext
  simp only [Metric.unitSphere.coe_inv, Metric.unitSphere.coe_mul, qi, qj, negOne,
    Quaternion.inv_def, Quaternion.normSq_def']
  ext <;> simp [quatI]

/-- Genus two, holonomy `-1`: the first handle goes to `i`, `j` and the second to `1`, `1`. -/
def twistedConnection : centralHolonomyVariety 2 S3 negOne :=
  ⟨fun o => o.elim negOne.1 fun x => if x.1 = 0 then (if x.2 = 0 then qi else qj) else 1, by
    refine ⟨?_, rfl⟩
    rintro r (rfl | ⟨x, rfl⟩)
    · simp [surfaceWord, List.finRange_succ, FreeGroup.map.mk, FreeGroup.lift_mk, qi_qj]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Option.elim_none]
      rw [← Subgroup.mem_center_iff.1 negOne.2]
      simp [mul_assoc]⟩

/-- The twisted connection is irreducible: only the centre commutes with all its values. -/
theorem twistedConnection_irreducible :
    Subgroup.centralizer (Set.range fun x => twistedConnection.1 (some x)) =
      Subgroup.center S3 := by
  refine le_antisymm (fun z hz => ?_) (Subgroup.center_le_centralizer _)
  have hi := congrArg Subtype.val (Subgroup.mem_centralizer_iff.1 hz qi ⟨(0, 0), rfl⟩)
  have hj := congrArg Subtype.val (Subgroup.mem_centralizer_iff.1 hz qj ⟨(0, 1), rfl⟩)
  simp [qi, qj, quatI, Quaternion.ext_iff] at hi hj
  refine Subgroup.mem_center_iff.2 fun p => Subtype.ext ?_
  have hz' : (z : ℍ[ℝ]) = ((z : ℍ[ℝ]).re : ℍ[ℝ]) := by
    ext <;> simp <;> linarith [hi, hj]
  show (p : ℍ[ℝ]) * z = z * p
  rw [hz', Quaternion.coe_commutes]

/-- The twist does not act on the Lie algebra, so the tuples on the second handle are cocycles. -/
theorem single_mem (j : Fin 2) (X : GroupLieAlgebra (𝓡 3) S3) :
    Pi.single (1, j) X ∈ Z (I := 𝓡 3) twistedConnection := by
  have hc : LieGroup.adjointRepresentation (𝓡 3) S3 negOne.1 = 1 :=
    adjointRepresentation_center negOne
  rw [mem_Z_iff twistedConnection ((0, 0), true)]
  fin_cases j <;>
    simp [term, letterCocycle, Finset.sum_range_succ, surfaceWord, List.finRange_succ,
      FreeGroup.lift_mk, twistedConnection, qi_qj, hc]

/-- At the irreducible twisted connection the form is not zero: for the classes with value `X`
on the two generators of the trivial handle it is `B(X, X)`, positive for `X ≠ 0`. -/
theorem atiyahBottGoldmanForm_twisted_pos (X : GroupLieAlgebra (𝓡 3) S3) (hX : X ≠ 0) :
    0 < atiyahBottGoldmanForm quaternionForm twistedConnection
      (Submodule.Quotient.mk ⟨_, single_mem 0 X⟩) (Submodule.Quotient.mk ⟨_, single_mem 1 X⟩) := by
  have hc : LieGroup.adjointRepresentation (𝓡 3) S3 negOne.1 = 1 :=
    adjointRepresentation_center negOne
  rw [atiyahBottGoldmanForm_mk_range quaternionForm twistedConnection ((0, 0), true)]
  simp [term, letterCocycle, Finset.sum_range_succ, surfaceWord, List.finRange_succ,
    FreeGroup.lift_mk, twistedConnection, qi_qj, hc, Pi.single_apply,
    Fintype.sum_prod_type]
  have h : incl X ≠ 0 := fun h => hX (eq_zero_of_incl_eq_zero h)
  simp [quaternionForm]
  positivity

/-- Two commuting involutions without common eigenvectors of eigenvalue one: a tuple killed by
`(a, b) ↦ a - Q a + P b - b` is an infinitesimal conjugation. -/
theorem exists_conj_of_involutions {V : Type*} [AddCommGroup V] [Module ℝ V] (P Q : V →ₗ[ℝ] V)
    (hP : ∀ v, P (P v) = v) (hQ : ∀ v, Q (Q v) = v) (hPQ : ∀ v, P (Q v) = Q (P v))
    (hsum : ∀ v, v + P v + Q v + P (Q v) = 0) {a b : V} (h : a - Q a + P b - b = 0) :
    ∃ ξ, P ξ - ξ = a ∧ Q ξ - ξ = b := by
  have hP' := congrArg P h
  have hQ' := congrArg Q h
  simp only [map_add, map_sub, map_zero, hP, hQ] at hP' hQ'
  have h1 := hsum a
  have h2 := hsum b
  rw [hPQ b] at h2
  have ha : P a = -a := by
    linear_combination (norm := module) (1 / 2 : ℝ) • h + (1 / 2 : ℝ) • hP' + (1 / 2 : ℝ) • h1
  have hb : Q b = -b := by
    linear_combination (norm := module) (-1 / 2 : ℝ) • h + (-1 / 2 : ℝ) • hQ' + (1 / 2 : ℝ) • h2
  have hb' : P b = b - a + Q a := by linear_combination (norm := module) h
  have ha' : P (Q a) = -Q a := by rw [hPQ, ha, map_neg]
  refine ⟨-(1 / 2 : ℝ) • (a + b) + (1 / 4 : ℝ) • (a - Q a), ?_, ?_⟩ <;>
    simp only [map_add, map_smul, map_sub, ha, hb, hb', ha', hQ] <;> module

/-- The Lie algebra embeds in the quaternions. -/
theorem incl_inj {X Y : GroupLieAlgebra (𝓡 3) S3} (h : incl X = incl Y) : X = Y :=
  sub_eq_zero.1 (eq_zero_of_incl_eq_zero (by rw [map_sub, h, sub_self]))

/-- `Ad i` and `Ad j` are commuting involutions and `1 + Ad i + Ad j + Ad i Ad j = 0`. -/
theorem adjointRep_qi_qj (X : GroupLieAlgebra (𝓡 3) S3) :
    let A := LieGroup.adjointRepresentation (𝓡 3) S3
    A qi (A qi X) = X ∧ A qj (A qj X) = X ∧ A qi (A qj X) = A qj (A qi X) ∧
      X + A qi X + A qj X + A qi (A qj X) = 0 := by
  intro A
  have hA : ∀ p X, incl (A p X) = (p : ℍ[ℝ]) * incl X * ((p⁻¹ : S3) : ℍ[ℝ]) := incl_adjointRep
  refine ⟨incl_inj ?_, incl_inj ?_, incl_inj ?_, incl_inj ?_⟩ <;>
    simp only [map_add, map_zero, hA, Metric.unitSphere.coe_inv, Quaternion.inv_def,
      Quaternion.normSq_def', qi, qj] <;>
    ext <;> simp [quatI, incl_re]

/-- On the first handle of the twisted connection the cocycle condition is
`a - Ad j a + Ad i b - b = 0`. -/
theorem twisted_cocycle_cond (u : Z (I := 𝓡 3) twistedConnection) :
    u.1 (0, 0) - LieGroup.adjointRepresentation (𝓡 3) S3 qj (u.1 (0, 0)) +
      LieGroup.adjointRepresentation (𝓡 3) S3 qi (u.1 (0, 1)) - u.1 (0, 1) = 0 := by
  have hc : LieGroup.adjointRepresentation (𝓡 3) S3 negOne.1 = 1 :=
    adjointRepresentation_center negOne
  have hq : LieGroup.adjointRepresentation (𝓡 3) S3 (qi * (qj * qi⁻¹)) =
      LieGroup.adjointRepresentation (𝓡 3) S3 qj := by
    have e : qi * (qj * qi⁻¹) = negOne.1 * qj := by rw [← qi_qj]; simp [mul_assoc]
    rw [e, map_mul, hc, one_mul]
  have h := (mem_Z_iff twistedConnection ((0, 0), true) u.1).1 u.2
  simp [term, letterCocycle, Finset.sum_range_succ, surfaceWord, List.finRange_succ,
    FreeGroup.lift_mk, twistedConnection] at h
  linear_combination (norm := skip) h
  simp [← Module.End.mul_apply, ← map_mul, qi_qj, hc, hq]
  abel

/-- The value on a class supported on the generator `b` of the second handle. -/
theorem pairing_single_one (u : Z (I := 𝓡 3) twistedConnection) (Y : GroupLieAlgebra (𝓡 3) S3) :
    atiyahBottGoldmanForm quaternionForm twistedConnection (Submodule.Quotient.mk u)
      (Submodule.Quotient.mk ⟨_, single_mem 1 Y⟩) = quaternionForm.form (u.1 (1, 0)) Y := by
  have hc : LieGroup.adjointRepresentation (𝓡 3) S3 negOne.1 = 1 :=
    adjointRepresentation_center negOne
  rw [atiyahBottGoldmanForm_mk_range quaternionForm twistedConnection ((0, 0), true)]
  simp [term, letterCocycle, Finset.sum_range_succ, surfaceWord, List.finRange_succ,
    FreeGroup.lift_mk, twistedConnection, qi_qj, hc, Pi.single_apply, Fintype.sum_prod_type]
  ring

/-- The value on a class supported on the generator `a` of the second handle. -/
theorem pairing_single_zero (u : Z (I := 𝓡 3) twistedConnection) (Y : GroupLieAlgebra (𝓡 3) S3) :
    atiyahBottGoldmanForm quaternionForm twistedConnection (Submodule.Quotient.mk u)
      (Submodule.Quotient.mk ⟨_, single_mem 0 Y⟩) = -quaternionForm.form (u.1 (1, 1)) Y := by
  have hc : LieGroup.adjointRepresentation (𝓡 3) S3 negOne.1 = 1 :=
    adjointRepresentation_center negOne
  rw [atiyahBottGoldmanForm_mk_range quaternionForm twistedConnection ((0, 0), true)]
  simp [term, letterCocycle, Finset.sum_range_succ, surfaceWord, List.finRange_succ,
    FreeGroup.lift_mk, twistedConnection, qi_qj, hc, Pi.single_apply, Fintype.sum_prod_type]
  ring

/-- At the twisted connection every class lives on the second handle, and the form is
nondegenerate. -/
theorem atiyahBottGoldmanForm_twisted_nondegenerate (u : Z (I := 𝓡 3) twistedConnection)
    (hu : ∀ v : Z (I := 𝓡 3) twistedConnection, atiyahBottGoldmanForm quaternionForm
      twistedConnection (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) = 0) :
    (Submodule.Quotient.mk u : twistedCohomology (LieGroup.adjointRepresentation (𝓡 3) S3)
      fun x => twistedConnection.1 (some x)) = 0 := by
  obtain ⟨ξ, hξa, hξb⟩ := exists_conj_of_involutions _ _ (fun X => (adjointRep_qi_qj X).1)
    (fun X => (adjointRep_qi_qj X).2.1) (fun X => (adjointRep_qi_qj X).2.2.1)
    (fun X => (adjointRep_qi_qj X).2.2.2) (twisted_cocycle_cond u)
  have h2 : ∀ j, u.1 (1, j) = 0 := fun j => quaternionForm.nondegenerate.1 _ fun Y => by
    fin_cases j
    · exact (pairing_single_one u Y).symm.trans (hu _)
    · exact neg_eq_zero.1 ((pairing_single_zero u Y).symm.trans (hu _))
  refine (Submodule.Quotient.mk_eq_zero _).2 ⟨ξ, funext fun ⟨i, j⟩ => ?_⟩
  fin_cases i <;> fin_cases j
  · exact hξa
  · exact hξb
  all_goals
    show LieGroup.adjointRepresentation (𝓡 3) S3 1 ξ - ξ = u.1 _
    rw [map_one, Module.End.one_apply, sub_self]
    exact (h2 _).symm

end Quaternion

end FlatConnection.AtiyahBott.Sanity

end
