/-
Tests for Kuperberg's bracket.
-/
import Canon.Export.Invariant.KuperbergBracket
import Canon.Kuperberg.Invariant.Sanity
import Canon.Lemmas.Manifold3.HeegaardCode
import Canon.Lemmas.Manifold3.HeegaardSphereCircle
import Canon.Manifold.Orientation.Sphere

/-!
# Tests for Kuperberg's bracket

* The trace vector is the trace on the dual and does not depend on the basis; it is the sum of the
  elements of a group algebra.
* The bracket is `dim H` on a circle without crossings, counts colourings for a group algebra, and
  does not depend on the basis. For the dual Hopf algebra it is the bracket with the lower and the
  upper circles exchanged; so it counts colourings for the functions on a group too, which are not
  cocommutative.
* For an involutory Hopf algebra `H` whose dimension is not zero in the field, the brackets of the
  diagrams of a manifold, divided by `(dim H) ^ g`, are the values of Kuperberg's invariant.
* A diagram has only one bracket; a pair that is no splitting has none.
* On the genus-one diagrams of the 3-sphere and of `S² × S¹` the bracket is `|G|` and `|G|²` for a
  group algebra. For an involutory Hopf algebra the diagram of real projective 3-space gives
  `dim H` times the trace of the antipode, and a diagram of the 3-sphere with crossings of both
  signs gives `dim H`.
-/

namespace Export

open scoped TensorProduct
open Module
open scoped Manifold ContDiff

section General

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- Property. The value of a form `φ` at the trace vector is the trace of `x ↦ (φ ⊗ id) (Δ x)`,
whose transpose is left convolution by `φ`. -/
theorem apply_traceVector (b : Basis ι k H) (φ : H →ₗ[k] k) :
    φ (kuperbergBracket.traceVector b) =
      LinearMap.trace k H
        ((TensorProduct.lid k H).toLinearMap ∘ₗ φ.rTensor H ∘ₗ Coalgebra.comul) := by
  rw [LinearMap.trace_eq_matrix_trace k b, kuperbergBracket.traceVector, map_sum, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  generalize Coalgebra.comul (R := k) (b i) = x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp [mul_comm]
  | add p q hp hq =>
    simp only [map_add, Finsupp.coe_add, Pi.add_apply] at hp hq ⊢
    rw [hp, hq]

/-- Property. The trace vector does not depend on the basis. -/
theorem traceVector_basis_independent [Free k H] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (b : Basis ι k H) (b' : Basis ι' k H) :
    kuperbergBracket.traceVector b = kuperbergBracket.traceVector b' := by
  refine b.ext_elem fun i => ?_
  simpa only [Basis.coord_apply] using
    (apply_traceVector b (b.coord i)).trans (apply_traceVector b' (b.coord i)).symm

/-- Value. Its counit is the rank of `H`. -/
theorem counit_traceVector (b : Basis ι k H) :
    Coalgebra.counit (R := k) (kuperbergBracket.traceVector b) = (Fintype.card ι : k) := by
  have h : (TensorProduct.lid k H).toLinearMap ∘ₗ (Coalgebra.counit (R := k)).rTensor H ∘ₗ
      Coalgebra.comul = (LinearMap.id : H →ₗ[k] H) := LinearMap.ext fun x => by simp
  rw [apply_traceVector, h, LinearMap.trace_eq_matrix_trace k b, LinearMap.toMatrix_id,
    Matrix.trace_one]

/-- Value. A lower and an upper circle without crossings give `(dim H) * (dim H)`, and the diagram
without circles gives `1`. -/
theorem kuperbergBracket_no_crossing (b : Basis ι k H) (ε : Fin 0 → ℤˣ) :
    kuperbergBracket b ([] : List (List (Fin 0))) [] ε = 1 ∧
      kuperbergBracket b [([] : List (Fin 0))] [[]] ε =
        (Fintype.card ι : k) * (Fintype.card ι : k) := by
  refine ⟨Kuperberg.codeValue_empty b _ _ ε, ?_⟩
  rw [kuperbergBracket, Kuperberg.codeValue_no_crossing, counit_traceVector]
  congr 1
  have h : (LinearMap.mul k H) 1 = LinearMap.id := LinearMap.ext fun x => by simp
  rw [LinearMap.comp_apply, h, LinearMap.trace_eq_matrix_trace k b, LinearMap.toMatrix_id,
    Matrix.trace_one]

end General

section GroupAlgebra

variable {k : Type*} [CommRing k] {G : Type*} [Group G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
/-- Example. For a group algebra the trace vector is the sum of the group elements, the trace of
left convolution by `φ` being `∑ g, φ g`. -/
theorem traceVector_groupAlgebra :
    kuperbergBracket.traceVector (MonoidAlgebra.basis G k) = Hopf.groupSum k G := by
  rw [kuperbergBracket.traceVector, Hopf.groupSum]
  refine Finset.sum_congr rfl fun g _ => ?_
  have h : (MonoidAlgebra.basis G k).coord g (MonoidAlgebra.single g 1) = 1 := by
    rw [← MonoidAlgebra.basis_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same]
  simp only [MonoidAlgebra.basis_apply] at h ⊢
  simp [h]

/-- Value. For a group algebra the bracket of a code whose lower circles all meet a crossing is
`|G|` to the number of upper circles times the number of colourings of the lower circles by
elements of `G` for which the signed product along every upper circle is `1`. -/
theorem kuperbergBracket_groupAlgebra {X : Type*} [Fintype X] [DecidableEq X]
    (lower upper : List (List X)) (ε : X → ℤˣ) (hl : ∀ c ∈ lower, c ≠ []) :
    kuperbergBracket (MonoidAlgebra.basis G k) lower upper ε =
      (Fintype.card G : k) ^ upper.length *
        ((Finset.univ.filter fun a : X → G =>
          (∀ c ∈ lower, ∀ x ∈ c, ∀ y ∈ c, a x = a y) ∧
            ∀ c ∈ upper, (c.map fun x => a x ^ ((ε x : ℤˣ) : ℤ)).prod = 1).card : k) := by
  rw [kuperbergBracket, traceVector_groupAlgebra]
  exact Kuperberg.codeValue_groupAlgebra_trace lower upper ε hl

/-- Value. The diagram of genus one of the 3-sphere, one crossing, has the bracket `|G|`, and
that of `S¹ × S²`, no crossing, `|G| * |G|`: the division by `|G|` gives `1` and `|G|`. -/
theorem kuperbergBracket_groupAlgebra_sphere :
    kuperbergBracket (MonoidAlgebra.basis G k) [[(0 : Fin 1)]] [[0]] (fun _ => 1) =
        (Fintype.card G : k) ∧
      kuperbergBracket (MonoidAlgebra.basis G k) [([] : List (Fin 0))] [[]] (fun _ => 1) =
        (Fintype.card G : k) * (Fintype.card G : k) := by
  refine ⟨?_, (kuperbergBracket_no_crossing _ _).2⟩
  rw [kuperbergBracket_groupAlgebra _ _ _ (by simp)]
  have h : ∀ s : Finset (Fin 1 → G), (∀ a, a ∈ s ↔ a = fun _ => 1) → s.card = 1 := fun s hs => by
    rw [show s = {fun _ => 1} by ext a; simp [hs]]
    rfl
  rw [h _ fun a => by simp [funext_iff]]
  simp

/-- Value. The diagram of genus one of the lens space `L(3, 1)`, three crossings of sign `1`,
has the bracket `|G| * |G|` for the group with three elements, all of whose elements have cube
`1`, and with a crossing of sign `-1` in place of one of them only `|G|`. -/
theorem kuperbergBracket_groupAlgebra_lens :
    kuperbergBracket (MonoidAlgebra.basis (Multiplicative (ZMod 3)) k) [[(0 : Fin 3), 1, 2]]
        [[0, 1, 2]] (fun _ => 1) = (9 : k) ∧
      kuperbergBracket (MonoidAlgebra.basis (Multiplicative (ZMod 3)) k) [[(0 : Fin 3), 1, 2]]
        [[0, 1, 2]] ![1, 1, -1] = (3 : k) := by
  have h : ∀ (ε : Fin 3 → ℤˣ) (n : ℕ),
      (Finset.univ.filter fun a : Fin 3 → Multiplicative (ZMod 3) =>
        (∀ c ∈ [[(0 : Fin 3), 1, 2]], ∀ x ∈ c, ∀ y ∈ c, a x = a y) ∧
          ∀ c ∈ [[(0 : Fin 3), 1, 2]],
            (c.map fun x => a x ^ ((ε x : ℤˣ) : ℤ)).prod = 1).card = n →
      kuperbergBracket (MonoidAlgebra.basis (Multiplicative (ZMod 3)) k) [[(0 : Fin 3), 1, 2]]
        [[0, 1, 2]] ε = ((3 * n : ℕ) : k) := fun ε n hn => by
    rw [kuperbergBracket_groupAlgebra _ _ _ (by simp), ← hn, Nat.cast_mul]
    congr 1
    simp
  exact ⟨(h _ 3 (by decide)).trans (by norm_num), (h _ 1 (by decide)).trans (by norm_num)⟩

end GroupAlgebra

section Dual

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Free k H] [Module.Finite k H]
  {ι : Type*} [Fintype ι]

/-- Property. For the dual Hopf algebra the trace vector is the trace of left multiplication on
`H`, and the trace of left multiplication is the value at the trace vector of `H`. -/
theorem traceVector_dual (b : Basis ι k H) {κ : Type*} [Fintype κ]
    (b' : Basis κ k (Hopf.Dual k H)) :
    kuperbergBracket.traceVector b' =
        (Hopf.Dual.linearEquiv k H).symm (LinearMap.trace k H ∘ₗ LinearMap.mul k H) ∧
      LinearMap.trace k (Hopf.Dual k H) ∘ₗ LinearMap.mul k (Hopf.Dual k H) =
        Hopf.Dual.eval k H (kuperbergBracket.traceVector b) := by
  classical
  constructor
  · refine Hopf.Dual.ext fun x => ?_
    have h := apply_traceVector b' (Hopf.Dual.eval k H x)
    rw [Hopf.Dual.eval_apply] at h
    rw [h, Hopf.Dual.linearEquiv_symm_apply, LinearMap.comp_apply,
      ← LinearMap.trace_transpose' (LinearMap.mul k H x),
      ← LinearMap.trace_conj' _ (Hopf.Dual.linearEquiv k H)]
    refine congrArg _ (LinearMap.ext fun f => LinearMap.ext fun y => ?_)
    have hu : ∀ t : Hopf.Dual k H ⊗[k] Hopf.Dual k H,
        (TensorProduct.lid k (Hopf.Dual k H) ((Hopf.Dual.eval k H x).rTensor _ t)) y =
          Hopf.Dual.dualDistrib k H t (x ⊗ₜ y) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul p q => simp
      | add p q hp hq => simp only [map_add, Hopf.Dual.add_apply, LinearMap.add_apply, hp, hq]
    exact (hu _).trans (Hopf.Dual.dualDistrib_comul_tmul _ _ _ _ _)
  · refine LinearMap.ext fun φ => ?_
    rw [Hopf.Dual.eval_apply]
    have h := apply_traceVector b (Hopf.Dual.linearEquiv k H φ)
    refine Eq.trans ?_ h.symm
    rw [LinearMap.comp_apply, ← LinearMap.trace_transpose' (_ ∘ₗ _),
      ← LinearMap.trace_conj' _ (Hopf.Dual.linearEquiv k H)]
    refine congrArg _ (LinearMap.ext fun f => LinearMap.ext fun y => ?_)
    have hu : ∀ t : H ⊗[k] H,
        Hopf.Dual.dualDistrib k H (φ ⊗ₜ (Hopf.Dual.linearEquiv k H).symm f) t =
          f (TensorProduct.lid k H ((Hopf.Dual.linearEquiv k H φ).rTensor _ t)) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul p q => simp
      | add p q hp hq => simp only [map_add, hp, hq]
    exact (Hopf.Dual.mul_apply_eq_dualDistrib _ _ _).trans (hu _)

/-- Property (duality). For a code that lists every crossing once on a lower and once on an upper
circle, the bracket for the dual Hopf algebra is the bracket for `H` of the code with the lower and
the upper circles exchanged. -/
theorem kuperbergBracket_dual [DecidableEq ι] (b : Basis ι k H) {X : Type*} [Fintype X]
    [DecidableEq X] (lower upper : List (List X)) (ε : X → ℤˣ)
    (hl : ∀ x, lower.flatten.count x = 1) (hu : ∀ x, upper.flatten.count x = 1) :
    kuperbergBracket (b.dualBasis.map (Hopf.Dual.linearEquiv k H).symm) lower upper ε =
      kuperbergBracket b upper lower ε := by
  obtain ⟨hv, hm⟩ := traceVector_dual b (b.dualBasis.map (Hopf.Dual.linearEquiv k H).symm)
  rw [kuperbergBracket, hv, hm]
  exact Kuperberg.codeValue_dual b _ _ upper lower ε hu hl

end Dual

section Field

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] {ι ι' : Type*} [Fintype ι]
  [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] {X : Type*} [Fintype X] [DecidableEq X]

/-- Property. The bracket of a code in which every crossing lies once on a lower and once on an
upper circle does not depend on the basis. -/
theorem kuperbergBracket_basis_independent (b : Basis ι k H) (b' : Basis ι' k H)
    (lower upper : List (List X)) (ε : X → ℤˣ) (hl : ∀ x, lower.flatten.count x = 1)
    (hu : ∀ x, upper.flatten.count x = 1) :
    kuperbergBracket b lower upper ε = kuperbergBracket b' lower upper ε := by
  rw [kuperbergBracket, kuperbergBracket, traceVector_basis_independent b b']
  exact Kuperberg.codeValue_basis_independent b b' _ _ lower upper ε hl hu

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace F]
  {I : ModelWithCorners ℝ E F} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace F M]
  [IsManifold I ∞ M]

/-- Property. The brackets of a diagram do not depend on the basis. -/
theorem isKuperbergBracket_basis_independent (b : Basis ι k H) (b' : Basis ι' k H)
    (o : Manifold.Orientation I M) {g : ℕ} {U V : Set M} {α β : Fin g → Circle → M} {z : k}
    (h : IsKuperbergBracket b o U V α β z) : IsKuperbergBracket b' o U V α β z := by
  classical
  obtain ⟨n, lower, upper, ε, hc, rfl⟩ := h
  exact ⟨n, lower, upper, ε, hc,
    kuperbergBracket_basis_independent b b' _ _ ε hc.count_lower hc.count_upper⟩

omit [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] in
/-- Non-example. Two sets that miss a point are no splitting, so no diagram on them has a
bracket. -/
theorem not_isKuperbergBracket_empty [Nonempty M] (b : Basis ι k H)
    (o : Manifold.Orientation I M) (α β : Fin 0 → Circle → M) (z : k) :
    ¬ IsKuperbergBracket b o ∅ ∅ α β z := fun ⟨_, _, _, _, hc, _⟩ => by
  have h := hc.1.isHeegaardSplitting.union_eq_univ
  rw [Set.empty_union] at h
  exact Set.empty_ne_univ h

end Field

section Functions

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι]

/-- Value (functions on a group). For the dual of a group algebra, the functions on the group, the
bracket of a code whose upper circles all meet a crossing is `|G|` to the number of lower circles
times the number of colourings of the upper circles by elements of `G` for which the signed product
along every lower circle is `1`. -/
theorem kuperbergBracket_functions {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (b : Basis ι k (Hopf.Dual k (MonoidAlgebra k G))) {X : Type*} [Fintype X] [DecidableEq X]
    (lower upper : List (List X)) (ε : X → ℤˣ) (hl : ∀ x, lower.flatten.count x = 1)
    (hu : ∀ x, upper.flatten.count x = 1) (h0 : ∀ c ∈ upper, c ≠ []) :
    kuperbergBracket b lower upper ε = (Fintype.card G : k) ^ lower.length *
      ((Finset.univ.filter fun a : X → G =>
        (∀ c ∈ upper, ∀ x ∈ c, ∀ y ∈ c, a x = a y) ∧
          ∀ c ∈ lower, (c.map fun x => a x ^ ((ε x : ℤˣ) : ℤ)).prod = 1).card : k) := by
  classical
  rw [kuperbergBracket_basis_independent b ((MonoidAlgebra.basis G k).dualBasis.map
    (Hopf.Dual.linearEquiv k (MonoidAlgebra k G)).symm) _ _ _ hl hu,
    kuperbergBracket_dual _ _ _ _ hl hu, kuperbergBracket_groupAlgebra _ _ _ h0]

/-- Value (lens spaces, functions on a group). For the functions on the symmetric group on three
letters the codes of the diagrams of genus one of the lens spaces `L(2, 1)` and `L(3, 1)`, two and
three crossings of sign `1`, have the brackets `6 * 4` and `6 * 3`: four elements of the group have
square `1` and three have cube `1`. With a crossing of sign `-1` the latter code has the bracket
`6`. -/
theorem kuperbergBracket_functions_lens
    (b : Basis ι ℚ (Hopf.Dual ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))))) :
    kuperbergBracket b [[(0 : Fin 2), 1]] [[0, 1]] (fun _ => 1) = 24 ∧
      kuperbergBracket b [[(0 : Fin 3), 1, 2]] [[0, 1, 2]] (fun _ => 1) = 18 ∧
      kuperbergBracket b [[(0 : Fin 3), 1, 2]] [[0, 1, 2]] ![1, 1, -1] = 6 := by
  have h6 : (Fintype.card (Equiv.Perm (Fin 3)) : ℚ) = 6 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    norm_num [Nat.factorial]
  have h : ∀ {p : ℕ} (c : List (Fin p)) (ε : Fin p → ℤˣ) (m : ℕ), c ≠ [] → (∀ x, c.count x = 1) →
      (Finset.univ.filter fun a : Fin p → Equiv.Perm (Fin 3) =>
        (∀ d ∈ [c], ∀ x ∈ d, ∀ y ∈ d, a x = a y) ∧
          ∀ d ∈ [c], (d.map fun x => a x ^ ((ε x : ℤˣ) : ℤ)).prod = 1).card = m →
      kuperbergBracket b [c] [c] ε = 6 * m := fun c ε m h0 hc hm => by
    have hc' : ∀ x, [c].flatten.count x = 1 := by simpa using hc
    rw [kuperbergBracket_functions b _ _ ε hc' hc' (by simpa using h0), h6,
      List.length_singleton, pow_one, ← hm]
    congr
  exact ⟨(h _ _ 4 (by simp) (by decide) (by decide +kernel)).trans (by norm_num),
    (h _ _ 3 (by simp) (by decide) (by decide +kernel)).trans (by norm_num),
    (h _ _ 1 (by simp) (by decide) (by decide +kernel)).trans (by norm_num)⟩

/-- Example. The functions on the symmetric group on three letters are not cocommutative. -/
theorem not_isCocomm_functions :
    ¬ Coalgebra.IsCocomm ℚ (Hopf.Dual ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) := by
  intro h
  have hc : ∀ x y : MonoidAlgebra ℚ (Equiv.Perm (Fin 3)), x * y = y * x := fun x y =>
    Hopf.eq_of_forall_dual_apply_eq (k := ℚ) fun f => by
      set φ := (Hopf.Dual.linearEquiv ℚ _).symm f
      have h1 := Hopf.Dual.dualDistrib_comm_tmul ℚ _ (Coalgebra.comul (R := ℚ) φ) y x
      exact (Hopf.Dual.dualDistrib_comul_tmul ℚ _ φ x y).symm.trans (h1.symm.trans
        ((congrArg (fun t => Hopf.Dual.dualDistrib ℚ _ t (y ⊗ₜ x))
          (LinearMap.congr_fun h.comm_comp_comul φ)).trans
            (Hopf.Dual.dualDistrib_comul_tmul ℚ _ φ y x)))
  have h2 := hc (MonoidAlgebra.of ℚ _ (Equiv.swap 0 1)) (MonoidAlgebra.of ℚ _ (Equiv.swap 1 2))
  rw [← map_mul, ← map_mul] at h2
  exact absurd (MonoidAlgebra.of_injective h2) (by decide)

end Functions

section Involutory

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] {ι : Type*}
  [Fintype ι]

/-- Property. For an involutory Hopf algebra whose dimension is not zero in the field, the trace
vector and the trace of left multiplication are left integrals, and the trace takes the value
`dim H` at the trace vector. -/
theorem isLeftIntegral_traceVector (hS : Hopf.IsInvolutory k H)
    (hd : (finrank k H : k) ≠ 0) (b : Basis ι k H) :
    Hopf.IsLeftIntegral k (kuperbergBracket.traceVector b) ∧
      Hopf.IsLeftIntegralOn k (LinearMap.trace k H ∘ₗ LinearMap.mul k H) ∧
      (LinearMap.trace k H ∘ₗ LinearMap.mul k H) (kuperbergBracket.traceVector b) =
        (finrank k H : k) := by
  classical
  have hv : kuperbergBracket.traceVector b = Hopf.traceElement k H :=
    Hopf.eq_of_forall_dual_apply_eq (k := k) fun φ => by
      rw [apply_traceVector b φ, Hopf.apply_traceElement,
        Hopf.antipode_comp_antipode_of_involutive hS, LinearMap.comp_id]
      rfl
  have hm : LinearMap.trace k H ∘ₗ LinearMap.mul k H = Hopf.traceFunctional k H := by
    refine LinearMap.ext fun x => ?_
    rw [Hopf.traceFunctional_apply, Hopf.antipode_comp_antipode_of_involutive hS,
      LinearMap.comp_id]
    rfl
  rw [hv, hm]
  exact ⟨Hopf.mul_traceElement_of_field, Hopf.rid_lTensor_traceFunctional_comul_of_field,
    Hopf.traceFunctional_traceElement_of_involutive hS hd⟩

/-- Property (the source's normalisation). For an involutory Hopf algebra whose dimension is not
zero in the field the bracket of a code with `g` lower and `g` upper circles is `(dim H) ^ g` times
the contraction with integrals `Λ` and `μ` for which `μ Λ = 1`. -/
theorem kuperbergBracket_eq_codeValue (hS : Hopf.IsInvolutory k H)
    (hd : (finrank k H : k) ≠ 0) (b : Basis ι k H) {Λ : H} {μ : H →ₗ[k] k}
    (hΛ : Hopf.IsLeftIntegral k Λ) (hμ : Hopf.IsLeftIntegralOn k μ) (h1 : μ Λ = 1) {X : Type*}
    [Fintype X] [DecidableEq X] {g : ℕ} (lower upper : Fin g → List X) (ε : X → ℤˣ) :
    kuperbergBracket b (List.ofFn lower) (List.ofFn upper) ε = (finrank k H : k) ^ g *
      Kuperberg.IsValue.codeValue b Λ μ (List.ofFn lower) (List.ofFn upper) ε := by
  obtain ⟨hv, hm, hvm⟩ := isLeftIntegral_traceVector hS hd b
  have hΛ0 : Λ ≠ 0 := by
    rintro rfl
    simp at h1
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    simp at h1
  obtain ⟨c, hc⟩ := Hopf.leftIntegral_eq_smul hΛ0 hΛ hv
  obtain ⟨d, hd'⟩ := Hopf.leftIntegralOn_eq_smul hμ0 hμ hm
  rw [hc, hd', LinearMap.smul_apply, map_smul, h1, smul_eq_mul, smul_eq_mul, mul_one] at hvm
  rw [kuperbergBracket, hc, hd', Kuperberg.codeValue_smul, List.length_ofFn, List.length_ofFn,
    ← mul_pow, mul_comm c d, hvm]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace F]
  {I : ModelWithCorners ℝ E F} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace F M]
  [IsManifold I ∞ M]

/-- Link (the invariant). For an involutory Hopf algebra `H` whose dimension is not zero in the
field, the values of Kuperberg's invariant of a closed oriented 3-manifold are the brackets of its
diagrams divided by `(dim H) ^ g`, where `g` is the genus. -/
theorem isValue_iff_exists_isKuperbergBracket (hS : Hopf.IsInvolutory k H)
    (hd : (finrank k H : k) ≠ 0) (h3 : finrank ℝ E = 3) [CompactSpace M]
    [BoundarylessManifold I M] (b : Basis ι k H) (o : Manifold.Orientation I M) (z : k) :
    Kuperberg.IsValue k H o z ↔ ∃ (g : ℕ) (U V : Set M) (α β : Fin g → Circle → M),
      IsKuperbergBracket b o U V α β ((finrank k H : k) ^ g * z) := by
  classical
  obtain ⟨Λ, μ, hΛ, -, hμ, -, -, -, h1⟩ := Hopf.exists_integral_pair_of_involutive hS hd
  rw [Kuperberg.isValue_iff_of_integrals hS hd h3 hΛ hμ h1 (b.reindex (Fintype.equivFin ι)) o z]
  constructor
  · rintro ⟨g, U, V, α, β, n, lower, upper, ε, hc, rfl⟩
    refine ⟨g, U, V, α, β, n, lower, upper, ε, hc, ?_⟩
    rw [kuperbergBracket_eq_codeValue hS hd b hΛ hμ h1,
      Kuperberg.codeValue_eq_of_basis _ b _ _ _ _ _ hc.count_lower hc.count_upper]
  · rintro ⟨g, U, V, α, β, n, lower, upper, ε, hc, h⟩
    refine ⟨g, U, V, α, β, n, lower, upper, ε, hc, ?_⟩
    rw [kuperbergBracket_eq_codeValue hS hd b hΛ hμ h1] at h
    exact (mul_left_cancel₀ (pow_ne_zero g hd) h).trans
      (Kuperberg.codeValue_eq_of_basis _ _ _ _ _ _ _ hc.count_lower hc.count_upper)

end Involutory

section Invariant

variable {k : Type*} [Field k] {G : Type*} [Group G] [Fintype G]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace F]
  {I : ModelWithCorners ℝ E F} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace F M]
  [IsManifold I ∞ M]

/-- Property (the invariant). For the group algebra of a finite group whose order is not zero in
the field, a bracket of a diagram of genus `g` on a closed 3-manifold, divided by `|G| ^ g`, is a
value of Kuperberg's invariant. -/
theorem IsKuperbergBracket.isValue_groupAlgebra (hG : (Fintype.card G : k) ≠ 0)
    (h3 : finrank ℝ E = 3) [CompactSpace M] [BoundarylessManifold I M]
    {o : Manifold.Orientation I M} {g : ℕ} {U V : Set M} {α β : Fin g → Circle → M} {z : k}
    (h : IsKuperbergBracket (MonoidAlgebra.basis G k) o U V α β z) :
    Kuperberg.IsValue k (MonoidAlgebra k G) o (((Fintype.card G : k) ^ g)⁻¹ * z) := by
  have hd : (finrank k (MonoidAlgebra k G) : k) = Fintype.card G := by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis G k)]
  refine (isValue_iff_exists_isKuperbergBracket Hopf.isInvolutory_groupAlgebra (hd ▸ hG) h3
    (MonoidAlgebra.basis G k) o _).2 ⟨g, U, V, α, β, ?_⟩
  rwa [hd, mul_inv_cancel_left₀ (pow_ne_zero g hG)]

end Invariant

section Unique

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {ι : Type*} [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Property. A diagram has only one bracket: the choices which its code hides do not matter. -/
theorem IsKuperbergBracket.unique {b : Basis ι k H} {o : Manifold.Orientation 𝓘(ℝ, E) M} {g : ℕ}
    {U V : Set M} {α β : Fin g → Circle → M} {z z' : k} (h : IsKuperbergBracket b o U V α β z)
    (h' : IsKuperbergBracket b o U V α β z') : z = z' := by
  obtain ⟨n, lower, upper, ε, hc, rfl⟩ := h
  obtain ⟨n', lower', upper', ε', hc', rfl⟩ := h'
  exact Kuperberg.codeValue_eq_of_isHeegaardCode hc' hc b _ _

end Unique

section Diagrams

variable {k : Type*} [CommRing k] {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Value. The circles `u ↦ (u, -1) / √2` and `u ↦ (-1, u) / √2` of the 3-sphere, meridians of the
two solid tori of the Clifford torus that cross once, have for a group algebra the bracket `|G|` and
no other. -/
theorem isKuperbergBracket_clifford_iff
    {α β : Fin 1 → Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hα : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0])
    (hβ : ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2]) {z : k} :
    IsKuperbergBracket (MonoidAlgebra.basis G k) (Manifold.sphereOrientation 3)
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      α β z ↔ z = (Fintype.card G : k) := by
  have h : IsKuperbergBracket (MonoidAlgebra.basis G k) (Manifold.sphereOrientation 3) _ _ α β
      (Fintype.card G : k) :=
    ⟨1, _, _, _, Manifold3.isHeegaardCode_clifford_exp_pi hα hβ (X := Fin 1),
      by simpa [List.ofFn_succ] using kuperbergBracket_groupAlgebra_sphere.1.symm⟩
  exact ⟨fun hz => hz.unique h, fun hz => hz ▸ h⟩

/-- Example. The diagram of genus one of the 3-sphere, two meridians of the Clifford torus
crossing once, has the bracket `|G|` for a group algebra. -/
theorem isKuperbergBracket_sphere :
    ∃ (U V : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (α β : Fin 1 → Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsKuperbergBracket (MonoidAlgebra.basis G k) (Manifold.sphereOrientation 3) U V α β
        (Fintype.card G : k) := by
  obtain ⟨α, β, hα, hβ⟩ := Manifold3.exists_clifford_circles (Circle.exp Real.pi)
    (Circle.exp Real.pi)
  exact ⟨_, _, α, β, (isKuperbergBracket_clifford_iff (fun i u => by
    rw [hα, Manifold3.circle_exp_pi_re, Manifold3.circle_exp_pi_im, zero_div]) fun j u => by
    rw [hβ, Manifold3.circle_exp_pi_re, Manifold3.circle_exp_pi_im, zero_div]).2 rfl⟩

/-- Example. The diagram of genus one of `S² × S¹`, two parallel equators, has the bracket
`|G| * |G|` for a group algebra. -/
theorem isKuperbergBracket_sphereCircle
    (o : Manifold.Orientation ((𝓡 2).prod (𝓡 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)) :
    ∃ (U V : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle))
      (α β : Fin 1 → Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle),
      IsKuperbergBracket (MonoidAlgebra.basis G k) o U V α β
        ((Fintype.card G : k) * (Fintype.card G : k)) := by
  obtain ⟨α, hα₁, hα₂⟩ := Manifold3.exists_sphereCircle_equator 1
  obtain ⟨β, hβ₁, hβ₂⟩ := Manifold3.exists_sphereCircle_equator (Circle.exp Real.pi)
  have hab : (1 : Circle) ≠ Circle.exp Real.pi := fun h => by
    have h2 := congrArg (fun u : Circle => (u : ℂ)) h
    simp at h2
    norm_num at h2
  exact ⟨_, _, α, β, 0, _, _, fun _ => 1,
    Manifold3.isHeegaardCode_sphereCircle hab o hα₁ hα₂ hβ₁ hβ₂ _,
    by simpa [List.ofFn_succ] using
      ((kuperbergBracket_no_crossing (MonoidAlgebra.basis G k) (fun _ => 1)).2).symm⟩

end Diagrams

section Signs

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] {ι : Type*}
  [Fintype ι]

/-- Value. The diagram of genus one of real projective 3-space, whose two circles cross twice with
sign `1`, has the bracket `dim H` times the trace of the antipode. -/
theorem isKuperbergBracket_projectiveSpace (hS : Hopf.IsInvolutory k H)
    (hd : (finrank k H : k) ≠ 0) (b : Basis ι k H) :
    ∃ (U V : Set (Manifold3.SphereQuotient Quaternion.signSubgroup))
      (α β : Fin 1 → Circle → Manifold3.SphereQuotient Quaternion.signSubgroup),
      IsKuperbergBracket b Manifold3.projectiveOrientation U V α β
        ((finrank k H : k) * LinearMap.trace k H (HopfAlgebra.antipode k)) := by
  obtain ⟨Λ, μ, hΛ, -, hμ, -, -, -, h1⟩ := Hopf.exists_integral_pair_of_involutive hS hd
  refine ⟨_, _, _, _, 2, _, _, _, Manifold3.isHeegaardCode_projectiveCover, ?_⟩
  rw [kuperbergBracket_eq_codeValue hS hd b hΛ hμ h1, pow_one]
  exact congrArg _ (Kuperberg.codeValue_pair_eq_trace_antipode hS hd b hΛ hμ h1 1).symm

/-- Value (crossings of both signs). The diagram of the 3-sphere whose two circles cross three
times, with the signs `1`, `-1`, `1`, has the bracket `dim H` of the diagram with one crossing. -/
theorem isKuperbergBracket_finger (hS : Hopf.IsInvolutory k H)
    (hd : (finrank k H : k) ≠ 0) (b : Basis ι k H) :
    ∃ (U V : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (α β : Fin 1 → Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsKuperbergBracket b (Manifold.sphereOrientation 3) U V α β (finrank k H : k) := by
  obtain ⟨Λ, μ, hΛ, -, hμ, -, -, -, h1⟩ := Hopf.exists_integral_pair_of_involutive hS hd
  obtain ⟨α, β, hcode⟩ := Manifold3.exists_isHeegaardCode_finger
  refine ⟨_, _, α, β, 3, _, _, _, hcode, ?_⟩
  rw [kuperbergBracket_eq_codeValue hS hd b hΛ hμ h1, pow_one]
  refine (mul_one _).symm.trans (congrArg _ ?_)
  exact (h1.symm.trans (Kuperberg.codeValue_finger_of_isInvolutory hS b Λ μ).symm)

/-- Value (functions on a group). For the functions on the symmetric group on three letters the
diagram of genus one of real projective 3-space has the bracket `6 * 4`. -/
theorem isKuperbergBracket_projectiveSpace_functions
    (b : Basis ι ℚ (Hopf.Dual ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))))) :
    ∃ (U V : Set (Manifold3.SphereQuotient Quaternion.signSubgroup))
      (α β : Fin 1 → Circle → Manifold3.SphereQuotient Quaternion.signSubgroup),
      IsKuperbergBracket b Manifold3.projectiveOrientation U V α β 24 :=
  ⟨_, _, _, _, 2, _, _, _, Manifold3.isHeegaardCode_projectiveCover,
    (kuperbergBracket_functions_lens b).1.symm⟩

end Signs

end Export
