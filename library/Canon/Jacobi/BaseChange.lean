import Canon.Jacobi.Truncation

/-!
# Extension of the coefficients of the spaces of Jacobi diagrams

A homomorphism of commutative rings `φ : R → S` carries combinations of graphs with coefficients
in `R` to combinations of the same graphs with coefficients in `S`; this respects the relations AS
and IHX. On the graphs without legs it respects the disjoint union and the degree, so it extends
to the formal series of trivalent graphs, term by term.

## Main definitions

* `Jacobi.Space.baseChange φ L`: the map `A(L; R) → A(L; S)`, semilinear over `φ`.
* `Jacobi.Space.Completed.baseChange φ`: the ring homomorphism `Â(∅; R) → Â(∅; S)` between the
  algebras of formal series of trivalent graphs.
-/

noncomputable section

namespace Jacobi

namespace Space

variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (L : Type*) [DecidableEq L]

/-- The extension of the coefficients of the space of diagrams along a ring homomorphism
`φ : R → S`: the additive map `A(L; R) → A(L; S)` that sends the class of a graph to the class of
the same graph and a multiple `r • x` to `φ r` times the image of `x`. -/
def baseChange : Space R L →ₛₗ[φ] Space S L :=
  letI : Module R (Space S L) := Module.compHom _ φ
  { toFun := Space.lift (R := R) (M := Space S L) (fun n D => Space.of S n D)
      (fun _ D f => Space.of_relabel _ D f)
      (fun _ D v _ _ hij => Space.of_swap_slots _ D v hij)
      (fun _ D _ _ hvw h => Space.of_ihx _ D hvw h)
    map_add' := fun x y => map_add _ x y
    map_smul' := fun r x => map_smul _ r x }

variable {L}

/-- The extension of the coefficients sends a graph on a standard vertex set to the same
graph. -/
theorem baseChange_of (n : ℕ) (D : Diagram (Fin n) L) :
    baseChange φ L (Space.of R n D) = Space.of S n D :=
  letI : Module R (Space S L) := Module.compHom _ φ
  Space.lift_of (R := R) (M := Space S L) (fun n D => Space.of S n D)
    (fun _ D f => Space.of_relabel _ D f)
    (fun _ D v _ _ hij => Space.of_swap_slots _ D v hij)
    (fun _ D _ _ hvw h => Space.of_ihx _ D hvw h) n D

/-- The extension of the coefficients sends the class of a graph to the class of the same
graph. -/
theorem baseChange_cls {V : Type*} [Fintype V] (D : Diagram V L) :
    baseChange φ L (D.cls R) = D.cls S :=
  baseChange_of φ _ _

/-- The extension of the coefficients keeps the empty graph, the unit of the algebra of trivalent
graphs. -/
theorem baseChange_one : baseChange φ Empty (1 : Space R Empty) = 1 := by
  rw [one_def, one_def, baseChange_cls]

/-- The extension of the coefficients respects the disjoint union of graphs without legs. -/
theorem baseChange_mul (x y : Space R Empty) :
    baseChange φ Empty (x * y) = baseChange φ Empty x * baseChange φ Empty y := by
  induction x using Space.induction_on with
  | h0 => rw [zero_mul, map_zero, zero_mul]
  | hadd x x' hx hx' => rw [add_mul, map_add, map_add, hx, hx', add_mul]
  | hsmul r x hx => rw [smul_mul_assoc, map_smulₛₗ, map_smulₛₗ, hx, smul_mul_assoc]
  | hof n D =>
    induction y using Space.induction_on with
    | h0 => rw [mul_zero, map_zero, mul_zero]
    | hadd y y' hy hy' => rw [mul_add, map_add, map_add, hy, hy', mul_add]
    | hsmul r y hy => rw [mul_smul_comm, map_smulₛₗ, map_smulₛₗ, hy, mul_smul_comm]
    | hof m E =>
      rw [← Diagram.cls_fin, ← Diagram.cls_fin (R := R) m E, cls_mul_cls, baseChange_cls,
        baseChange_cls, baseChange_cls, cls_mul_cls]

/-- The extension of the coefficients keeps the number of trivalent vertices. -/
theorem baseChange_mem_trivalentPart {d : ℕ} {x : Space R L} (hx : x ∈ trivalentPart R L d) :
    baseChange φ L x ∈ trivalentPart S L d := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, rfl⟩ := hx
    rw [baseChange_of]
    exact of_mem_trivalentPart S d D
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ hx

/-- The extension of the coefficients keeps the degree of a combination of graphs without
legs. -/
theorem baseChange_mem_degreePart {d : ℕ} {x : Space R Empty} (hx : x ∈ degreePart R d) :
    baseChange φ Empty x ∈ degreePart S d :=
  baseChange_mem_trivalentPart φ hx

/-- The extension of the coefficients of the algebra `Â(∅; R)` of formal series of trivalent
graphs along a ring homomorphism `φ : R → S`: the ring homomorphism `Â(∅; R) → Â(∅; S)` that
carries a formal series `x₀ + x₁ + x₂ + ⋯` to the series `φ(x₀) + φ(x₁) + φ(x₂) + ⋯` of the same
graphs, in which `φ` is applied to every coefficient. For the inclusion of the rational into the
complex numbers it reads a series with rational coefficients as one with complex coefficients.

See more: standard textbooks -/
def Completed.baseChange : Completed R →+* Completed S where
  toFun x :=
    ⟨PowerSeries.mk fun d =>
        Space.baseChange φ Empty (PowerSeries.coeff d (x : PowerSeries (Space R Empty))),
      fun d => by
        rw [PowerSeries.coeff_mk]
        exact baseChange_mem_degreePart φ (x.2 d)⟩
  map_one' := Subtype.ext <| PowerSeries.ext fun d => by
    rw [PowerSeries.coeff_mk, OneMemClass.coe_one, OneMemClass.coe_one, PowerSeries.coeff_one,
      PowerSeries.coeff_one]
    split_ifs
    · exact baseChange_one φ
    · exact map_zero _
  map_mul' x y := Subtype.ext <| PowerSeries.ext fun d => by
    rw [PowerSeries.coeff_mk, MulMemClass.coe_mul, MulMemClass.coe_mul, PowerSeries.coeff_mul,
      PowerSeries.coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [baseChange_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  map_zero' := Subtype.ext <| PowerSeries.ext fun d => by
    rw [PowerSeries.coeff_mk, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, map_zero, map_zero,
      map_zero]
  map_add' x y := Subtype.ext <| PowerSeries.ext fun d => by
    rw [PowerSeries.coeff_mk, AddMemClass.coe_add, AddMemClass.coe_add, map_add, map_add,
      map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk]

end Space

end Jacobi

end
