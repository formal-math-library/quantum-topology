import Canon.CharacterVariety.MulticurveTraceFunction
import Canon.CharacterVariety.KnotCharacter.Sanity
import Canon.CharacterVariety.SignedTraceProduct
import Canon.CharacterVariety.TraceAlgebra.Sanity
import Canon.Lemmas.Matrix.TraceFinTwo

/-!
# Tests for the trace function of a multicurve

The value at a representation is the product of the numbers `-tr (ρ t_i)` for any elements `t_i`
of the fundamental group freely homotopic to the components, so the connecting paths do not
matter; the function is `1` for the empty multicurve, `χ_t` for one component, multiplicative
under disjoint union, and it depends neither on the numbering of the components, nor on their
directions, nor on the components within their free homotopy classes.  It is constant on
conjugacy classes of representations.  For `SL₂(ℂ)` it is the signed product of the trace
functions of the components.  Values: `(-2) ^ n` for `n` null-homotopic components; in the
solid torus, `-tr A` for the core and `(tr A) ^ 2` for two parallel cores at the representation
sending the generator to `A`; for `SU(2)` the values are real, `0` and `-2 c` for the core at
the representations sending the generator to `diag(i, -i)` and to a rotation of cosine `c`.
-/

namespace CharacterVariety.MulticurveTraceFunctionSanity

open FundamentalGroup KnotCharacterSanity

variable {G : Type*} [Group G] (ι : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ)
variable {M : Type*} [TopologicalSpace M] [PathConnectedSpace M]

/-- The inclusion of `SU(2)` into `SL₂(ℂ)`. -/
def su2Hom : Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix.SpecialLinearGroup (Fin 2) ℂ where
  toFun g := ⟨g.1, (Matrix.mem_specialUnitaryGroup_iff.1 g.2).2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The inclusion of `SU(2)` into `SL₂(ℂ)` does not change the matrix. -/
theorem coe_su2Hom (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) : (su2Hom g).1 = g.1 :=
  rfl

/-! ### The formula -/

/-- Link with the value of a character at a knot: the trace function of a multicurve is the
product of the negatives of the values at its components. -/
theorem apply_eq_prod_knotCharacter (x₀ : M) {κ : Type*} [Fintype κ] (C : κ → C(Circle, M))
    (ρ : FundamentalGroup M x₀ →* G) :
    multicurveTraceFunction ι x₀ C ρ = ∏ i, -knotCharacter (ι.comp ρ) (C i) :=
  rfl

/-- The source's definition: for any elements `t i` of the fundamental group freely homotopic
to the components, the value at `ρ` is the product of the numbers `-tr (ρ (t i))`. -/
theorem apply_eq_prod_of_representsLoop {x₀ : M} {κ : Type*} [Fintype κ] {C : κ → C(Circle, M)}
    {t : κ → FundamentalGroup M x₀} (h : ∀ i, RepresentsLoop (t i) (C i))
    (ρ : FundamentalGroup M x₀ →* G) :
    multicurveTraceFunction ι x₀ C ρ = ∏ i, -Matrix.trace (ι (ρ (t i))).1 := by
  rw [apply_eq_prod_knotCharacter]
  exact Finset.prod_congr rfl fun i _ => by
    rw [eq_trace_of_representsLoop (ι.comp ρ) (h i)]
    rfl

/-- The empty multicurve has the trace function `1`. -/
theorem of_isEmpty (x₀ : M) {κ : Type*} [Fintype κ] [IsEmpty κ] (C : κ → C(Circle, M)) :
    multicurveTraceFunction ι x₀ C = 1 := by
  funext ρ
  simp [multicurveTraceFunction]

/-- A multicurve with one component `c` freely homotopic to `t` has the trace function `χ_t`,
which sends `ρ` to `-tr (ρ t)`. -/
theorem single {x₀ : M} {c : C(Circle, M)} {t : FundamentalGroup M x₀} (h : RepresentsLoop t c)
    (ρ : FundamentalGroup M x₀ →* G) :
    multicurveTraceFunction ι x₀ (fun _ : Unit => c) ρ = -Matrix.trace (ι (ρ t)).1 := by
  rw [apply_eq_prod_of_representsLoop ι (t := fun _ => t) (fun _ => h)]
  simp

/-- The trace function of a disjoint union is the product of the trace functions of the two
parts. -/
theorem sumElim (x₀ : M) {κ κ' : Type*} [Fintype κ] [Fintype κ'] (C : κ → C(Circle, M))
    (C' : κ' → C(Circle, M)) :
    multicurveTraceFunction ι x₀ (Sum.elim C C') =
      multicurveTraceFunction ι x₀ C * multicurveTraceFunction ι x₀ C' := by
  funext ρ
  exact Fintype.prod_sum_type _

/-- The trace function does not depend on the numbering of the components. -/
theorem comp_equiv (x₀ : M) {κ κ' : Type*} [Fintype κ] [Fintype κ'] (C : κ → C(Circle, M))
    (e : κ' ≃ κ) : multicurveTraceFunction ι x₀ (C ∘ e) = multicurveTraceFunction ι x₀ C := by
  funext ρ
  exact Fintype.prod_equiv e _ _ fun _ => rfl

/-! ### Homotopy, direction, conjugation -/

/-- Multicurves whose components are freely homotopic, component by component, have the same
trace function; in particular isotopic multicurves do. -/
theorem congr_homotopic (x₀ : M) {κ : Type*} [Fintype κ] {C C' : κ → C(Circle, M)}
    (h : ∀ i, (C i).Homotopic (C' i)) :
    multicurveTraceFunction ι x₀ C = multicurveTraceFunction ι x₀ C' := by
  funext ρ
  rw [apply_eq_prod_knotCharacter, apply_eq_prod_knotCharacter]
  exact Finset.prod_congr rfl fun i _ => by
    rw [KnotCharacterSanity.congr_homotopic (ι.comp ρ) (h i)]

/-- Running some of the components backwards does not change the trace function: the
components carry no direction. -/
theorem reverse (x₀ : M) {κ : Type*} [Fintype κ] {C C' : κ → C(Circle, M)}
    (h : ∀ i, (∀ z, C' i z = C i z) ∨ ∀ z, C' i z = C i z⁻¹) :
    multicurveTraceFunction ι x₀ C' = multicurveTraceFunction ι x₀ C := by
  funext ρ
  rw [apply_eq_prod_knotCharacter, apply_eq_prod_knotCharacter]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases h i with h | h
  · rw [show C' i = C i from ContinuousMap.ext h]
  · rw [KnotCharacterSanity.reverse (ι.comp ρ) h]

/-- The trace function is constant on conjugacy classes of representations, so it is a function
on the quotient `Hom(π, G)/G`. -/
theorem conj (x₀ : M) {κ : Type*} [Fintype κ] (C : κ → C(Circle, M))
    (ρ : FundamentalGroup M x₀ →* G) (g : G) :
    multicurveTraceFunction ι x₀ C ((MulAut.conj g).toMonoidHom.comp ρ) =
      multicurveTraceFunction ι x₀ C ρ := by
  rw [apply_eq_prod_knotCharacter, apply_eq_prod_knotCharacter]
  refine Finset.prod_congr rfl fun i _ => ?_
  have e : ι.comp ((MulAut.conj g).toMonoidHom.comp ρ) =
      (MulAut.conj (ι g)).toMonoidHom.comp (ι.comp ρ) := by
    ext1 x
    simp
  rw [e, comp_conj]

/-! ### Values -/

/-- For `SL₂(ℂ)` the trace function of a multicurve is the signed product of the trace
functions of its components. -/
theorem eq_signedTraceProduct (x₀ : M) {κ : Type*} [Fintype κ] (C : κ → C(Circle, M)) :
    multicurveTraceFunction (MonoidHom.id (Matrix.SpecialLinearGroup (Fin 2) ℂ)) x₀ C =
      (signedTraceProduct x₀ C).1 := by
  funext ρ
  simp only [signedTraceProduct, Finset.prod_apply, Pi.neg_apply]
  rfl

/-- A multicurve with `n` constant components has the value `(-2) ^ n` at every
representation. -/
theorem const (x₀ : M) {κ : Type*} [Fintype κ] (c : κ → M) (ρ : FundamentalGroup M x₀ →* G) :
    multicurveTraceFunction ι x₀ (fun i => ContinuousMap.const Circle (c i)) ρ =
      (-2) ^ Fintype.card κ := by
  rw [apply_eq_prod_knotCharacter]
  simp [KnotCharacterSanity.const, Finset.card_univ]

/-- In the solid torus, at the representation in `G` that sends the class of winding number one
to `g`, the multicurve with the core as its only component has the value `-tr (ι g)`, and the
multicurve of two parallel cores has the value `(tr (ι g)) ^ 2`. -/
theorem solidTorus_core (x₀ : Circle × Metric.closedBall (0 : ℂ) 1) (g : G) :
    multicurveTraceFunction ι x₀ (fun _ : Unit => CircleDisc.core)
        ((zpowersHom G g).comp (CircleDisc.groupEquiv x₀).toMonoidHom) =
        -Matrix.trace (ι g).1 ∧
      multicurveTraceFunction ι x₀ (fun _ : Fin 2 => CircleDisc.core)
        ((zpowersHom G g).comp (CircleDisc.groupEquiv x₀).toMonoidHom) =
        Matrix.trace (ι g).1 ^ 2 := by
  have key : ∀ {κ : Type} [Fintype κ],
      multicurveTraceFunction ι x₀ (fun _ : κ => CircleDisc.core)
        ((zpowersHom G g).comp (CircleDisc.groupEquiv x₀).toMonoidHom) =
        ∏ _i : κ, -Matrix.trace (ι g).1 := by
    intro κ _
    rw [apply_eq_prod_of_representsLoop ι
      (fun _ => KnotCharacterSanity.representsLoop_chosen x₀ CircleDisc.core)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      CircleDisc.groupEquiv_of_representsLoop_core
        (KnotCharacterSanity.representsLoop_chosen x₀ CircleDisc.core),
      zpowersHom_apply, toAdd_ofAdd, zpow_one]
  constructor
  · rw [key]
    simp
  · rw [key]
    simp

/-- For `SU(2)`: at the representation sending the class of winding number one to
`diag(i, -i)` the core of the solid torus has the value `0`, and at the representation sending
it to the rotation with cosine `c` and sine `s` it has the value `-2 c`. -/
theorem solidTorus_core_su2 (x₀ : Circle × Metric.closedBall (0 : ℂ) 1) (c s : ℝ)
    (h : c ^ 2 + s ^ 2 = 1) :
    multicurveTraceFunction su2Hom x₀ (fun _ : Unit => CircleDisc.core)
        ((zpowersHom _ TraceAlgebraSanity.diagI).comp (CircleDisc.groupEquiv x₀).toMonoidHom) =
        0 ∧
      multicurveTraceFunction su2Hom x₀ (fun _ : Unit => CircleDisc.core)
        ((zpowersHom _ (TraceAlgebraSanity.rotation c s h)).comp
          (CircleDisc.groupEquiv x₀).toMonoidHom) = -2 * c := by
  constructor
  · rw [(solidTorus_core su2Hom x₀ _).1, coe_su2Hom]
    simp [TraceAlgebraSanity.diagI, Matrix.trace_fin_two]
  · rw [(solidTorus_core su2Hom x₀ _).1, coe_su2Hom]
    simp [TraceAlgebraSanity.rotation, Matrix.trace_fin_two]
    ring

/-- For `SU(2)` the trace function of a multicurve takes real values. -/
theorem im_eq_zero_su2 (x₀ : M) {κ : Type*} [Fintype κ] (C : κ → C(Circle, M))
    (ρ : FundamentalGroup M x₀ →* Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (multicurveTraceFunction su2Hom x₀ C ρ).im = 0 := by
  have key : ∀ g : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      (starRingEnd ℂ) (Matrix.trace (su2Hom g).1) = Matrix.trace (su2Hom g).1 := by
    intro g
    have h1 : star g.1 * g.1 = 1 :=
      Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 g.2).1
    have h2 : g.1.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.1 g.2).2
    have h3 : star g.1 = g.1.adjugate :=
      Matrix.eq_adjugate_of_mul_eq_one h2 h1
    show star (Matrix.trace g.1) = Matrix.trace g.1
    rw [← Matrix.trace_conjTranspose, ← Matrix.star_eq_conjTranspose, h3,
      Matrix.trace_adjugate_fin_two]
  rw [apply_eq_prod_knotCharacter, ← Complex.conj_eq_iff_im, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_neg]
  exact congrArg Neg.neg (key _)

end CharacterVariety.MulticurveTraceFunctionSanity
