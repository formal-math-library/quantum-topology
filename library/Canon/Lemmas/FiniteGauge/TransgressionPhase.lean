/-
The transgression phases of a principal bundle form a cocycle.
-/
import Canon.FiniteGauge.Transgression
import Canon.Lemmas.FiniteGauge.Evaluation

/-!
# The transgression phase is a cocycle

Let `P` be a principal bundle over a space with a triangulation oriented in dimension `2` and
let `ω` be a `3`-cocycle of the structure group with values in the circle.  The transgression
phases `θ(S, S')` between the choices of a point in every fibre of `P` satisfy
`θ(S, S') * θ(S', S'') = θ(S, S'')`.

* `PathTransport.prismTerm_add_prismTerm`: the prism between a triangle and its gauge transform
  by `h`, followed by the prism between the latter and its gauge transform by `k`, differs from
  the prism for `h * k` by the alternating sum of terms attached to the three edges; this is the
  `3`-cocycle identity on the six `4`-simplices of the product of two triangles.
* `PathTransport.prism₃_add_prism₃_gauge`: the same for the singular prism cochains, the edge
  terms forming a singular coboundary.
* `TriangulationB.Orientation.sum_zsmul_singularCoboundary`: a singular coboundary sums to zero
  over the simplices of an oriented triangulation.
* `FiniteGauge.PrincipalBundleB.transgressionPhase_mul`, `transgressionPhase_self`,
  `transgressionPhase_symm`: the cocycle property of the transgression phases.
* `FiniteGauge.PrincipalBundleB.transgressionLineEquiv`, `finrank_transgressionLine`: for a
  `3`-cocycle the space `L_P` is a line, identified with `ℂ` by evaluation at any choice.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology

universe u v w

namespace PathTransport

section Algebra

variable {H : Type*} [Group H] {A : Type w} [CommGroup A]

/-- The `1`-cochain value attached to an edge with label `x` and two successive gauge
transformations with the vertex labels `h₀`, `h₁` and `k₀`, `k₁`: the alternating sum of the
values of `ω` on the three tetrahedra of the product of the edge with a triangle. -/
def prismEdgeTerm (ω : H → H → H → A) (x h₀ h₁ k₀ k₁ : H) : Additive A :=
  Additive.ofMul (ω h₀ k₀ (k₀⁻¹ * (h₀⁻¹ * x * h₁) * k₁)) -
    Additive.ofMul (ω h₀ (h₀⁻¹ * x * h₁) k₁) + Additive.ofMul (ω x h₁ k₁)

/-- The composition law of prisms for a `3`-cocycle `ω`: the prism term of a triangle for the
gauge transformation `h`, plus the prism term of the transformed triangle for `k`, is the prism
term of the triangle for `h * k` minus the alternating sum of the edge terms of its three
edges. -/
theorem prismTerm_add_prismTerm {ω : H → H → H → A}
    (hω : ∀ g₁ g₂ g₃ g₄ : H, ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) =
      ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ω g₂ g₃ g₄)
    (a b h₀ h₁ h₂ k₀ k₁ k₂ : H) :
    prismTerm ω a b h₀ h₁ h₂ +
        prismTerm ω (h₀⁻¹ * a * h₁) (h₁⁻¹ * b * h₂) k₀ k₁ k₂ =
      prismTerm ω a b (h₀ * k₀) (h₁ * k₁) (h₂ * k₂) -
        (prismEdgeTerm ω b h₁ h₂ k₁ k₂ - prismEdgeTerm ω (a * b) h₀ h₂ k₀ k₂ +
          prismEdgeTerm ω a h₀ h₁ k₀ k₁) := by
  have T0 := ofMul_cocycle hω a b h₂ k₂
  have T1 := ofMul_cocycle hω a h₁ (h₁⁻¹ * b * h₂) k₂
  have e11 : h₁ * (h₁⁻¹ * b * h₂) = b * h₂ := by group
  rw [e11] at T1
  have T2 := ofMul_cocycle hω a h₁ k₁ (k₁⁻¹ * (h₁⁻¹ * b * h₂) * k₂)
  have e22 : k₁ * (k₁⁻¹ * (h₁⁻¹ * b * h₂) * k₂) = h₁⁻¹ * b * h₂ * k₂ := by
    group
  rw [e22] at T2
  have T3 := ofMul_cocycle hω h₀ (h₀⁻¹ * a * h₁) (h₁⁻¹ * b * h₂) k₂
  have e30 : h₀ * (h₀⁻¹ * a * h₁) = a * h₁ := by group
  have e31 : h₀⁻¹ * a * h₁ * (h₁⁻¹ * b * h₂) = h₀⁻¹ * (a * b) * h₂ := by group
  rw [e30, e31] at T3
  have T4 :=
    ofMul_cocycle hω h₀ (h₀⁻¹ * a * h₁) k₁ (k₁⁻¹ * (h₁⁻¹ * b * h₂) * k₂)
  have e40 : h₀ * (h₀⁻¹ * a * h₁) = a * h₁ := by group
  have e42 : k₁ * (k₁⁻¹ * (h₁⁻¹ * b * h₂) * k₂) = h₁⁻¹ * b * h₂ * k₂ := by
    group
  rw [e40, e42] at T4
  have T5 := ofMul_cocycle hω h₀ k₀ (k₀⁻¹ * (h₀⁻¹ * a * h₁) * k₁)
    (k₁⁻¹ * (h₁⁻¹ * b * h₂) * k₂)
  have e51 : k₀ * (k₀⁻¹ * (h₀⁻¹ * a * h₁) * k₁) = h₀⁻¹ * a * h₁ * k₁ := by
    group
  have e52 :
      k₀⁻¹ * (h₀⁻¹ * a * h₁) * k₁ * (k₁⁻¹ * (h₁⁻¹ * b * h₂) * k₂) =
      k₀⁻¹ * (h₀⁻¹ * (a * b) * h₂) * k₂ := by group
  rw [e51, e52] at T5
  have f1 : (h₀ * k₀)⁻¹ * a * (h₁ * k₁) = k₀⁻¹ * (h₀⁻¹ * a * h₁) * k₁ := by
    group
  have f2 : (h₁ * k₁)⁻¹ * b * (h₂ * k₂) = k₁⁻¹ * (h₁⁻¹ * b * h₂) * k₂ := by
    group
  unfold prismTerm prismEdgeTerm
  rw [f1, f2]
  linear_combination (norm := abel) T0 - T1 + T2 + T3 - T4 + T5

end Algebra

section Cochain

open SingularSimplex

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G] (τ : PathTransport X G)
  {A : Type w} [CommGroup A]

/-- The singular `1`-cochain attached to a path transport and two successive gauge
transformations `h`, `k`: on a singular `1`-simplex with transport `x` it is the edge term of
`x` and the values of `h` and `k` at the two vertices. -/
noncomputable def prismEdge₃ (ω : G → G → G → A) (h k : X → G) :
    singularCochain X (Additive A) 1 :=
  fun s => prismEdgeTerm ω (τ.edgeValue s 0 1)
    (h (toMap s (stdSimplex.vertex 0))) (h (toMap s (stdSimplex.vertex 1)))
    (k (toMap s (stdSimplex.vertex 0))) (k (toMap s (stdSimplex.vertex 1)))

/-- The composition law of the prism cochains for a `3`-cocycle: the prism cochain of the gauge
transformation `h`, plus that of `k` for the transformed transport, is the prism cochain of the
product `h * k` minus a singular coboundary. -/
theorem prism₃_add_prism₃_gauge {ω : G → G → G → A}
    (hω : ∀ g₁ g₂ g₃ g₄ : G, ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) =
      ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ω g₂ g₃ g₄)
    (h k : X → G) :
    τ.prism₃ ω h + (τ.gauge h).prism₃ ω k =
      τ.prism₃ ω (fun x => h x * k x) -
        singularCoboundary ℤ X (Additive A) 1 (τ.prismEdge₃ ω h k) := by
  funext s
  rw [Pi.add_apply, Pi.sub_apply, singularCoboundary_apply_eq_sum, Fin.sum_univ_three]
  simp only [prism₃, prismEdge₃, edgeValue_gauge, edgeValue_δ, toMap_δ_vertex]
  have h00 : ((0 : Fin 3).succAbove (0 : Fin 2)) = 1 := rfl
  have h01 : ((0 : Fin 3).succAbove (1 : Fin 2)) = 2 := rfl
  have h10 : ((1 : Fin 3).succAbove (0 : Fin 2)) = 0 := rfl
  have h11 : ((1 : Fin 3).succAbove (1 : Fin 2)) = 2 := rfl
  have h20 : ((2 : Fin 3).succAbove (0 : Fin 2)) = 0 := rfl
  have h21 : ((2 : Fin 3).succAbove (1 : Fin 2)) = 1 := rfl
  rw [h00, h01, h10, h11, h20, h21, ← τ.edgeValue_mul s 0 1 2,
    prismTerm_add_prismTerm hω]
  have e2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  have p2 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul]
  rw [e2, p2, one_smul]
  abel

end Cochain

end PathTransport

namespace TriangulationB

variable {X : Type u} [TopologicalSpace X] {T : TriangulationB X} {d : ℕ}

/-- The values of a singular coboundary on the simplices of an oriented triangulation, taken
with the signs of the orientation, add up to zero. -/
theorem Orientation.sum_zsmul_singularCoboundary {A : Type w} [AddCommGroup A]
    (o : T.Orientation (d + 1)) (e : singularCochain X A d) :
    ∑ s : T.Simplex (d + 1),
      ((o.sign s : ℤˣ) : ℤ) • (singularCoboundary ℤ X A d e) s.toSSet = 0 := by
  have hmem : singularCoboundary ℤ X A d e ∈ singularCoboundariesB ℤ X A (d + 1) :=
    mem_singularCoboundaries_succ_iff.2 ⟨e, rfl⟩
  have h := kronecker_mk_fundamentalClass o
    ⟨_, mem_singularCocycles_of_mem_singularCoboundaries ℤ X A (d + 1) hmem⟩
  rw [singularCohomologyB.mk_eq_zero_iff.2 hmem, map_zero] at h
  exact h.symm

end TriangulationB

namespace FiniteGauge

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- The second of two choices of points is the first one moved by their difference. -/
theorem op_gaugeDiff_smul (P : PrincipalBundleB Γ X) (S S' : ∀ x, P.proj ⁻¹' {x}) (x : X) :
    MulOpposite.op (P.gaugeDiff S S' x) • (S x : P.TotalSpace) = S' x := by
  unfold gaugeDiff
  rw [MulOpposite.op_unop, P.isQuotientCoveringMap.fiberEquivGroup_smul_self]

/-- The second of two choices of points is the first one moved by their difference. -/
theorem eq_smul_gaugeDiff (P : PrincipalBundleB Γ X) (S S' : ∀ x, P.proj ⁻¹' {x}) :
    S' = fun x => ⟨MulOpposite.op (P.gaugeDiff S S' x) • (S x : P.TotalSpace),
      (P.isQuotientCoveringMap.map_smul _).trans (S x).2⟩ := by
  funext x
  exact Subtype.ext (P.op_gaugeDiff_smul S S' x).symm

/-- The difference of two choices of points is the unique function that moves the first to the
second. -/
theorem gaugeDiff_eq_iff (P : PrincipalBundleB Γ X) (S S' : ∀ x, P.proj ⁻¹' {x}) (x : X)
    (g : Γ) : P.gaugeDiff S S' x = g ↔ MulOpposite.op g • (S x : P.TotalSpace) = S' x := by
  constructor
  · rintro rfl
    exact P.op_gaugeDiff_smul S S' x
  · intro h
    have h' := P.op_gaugeDiff_smul S S' x
    rw [← h] at h'
    exact MulOpposite.op_injective (P.isQuotientCoveringMap.isCancelSMul.right_cancel' _ _ _ h')

/-- The differences of three choices of points multiply. -/
theorem gaugeDiff_mul (P : PrincipalBundleB Γ X) (S S' S'' : ∀ x, P.proj ⁻¹' {x}) (x : X) :
    P.gaugeDiff S S' x * P.gaugeDiff S' S'' x = P.gaugeDiff S S'' x := by
  symm
  rw [gaugeDiff_eq_iff, MulOpposite.op_mul, mul_smul, op_gaugeDiff_smul, op_gaugeDiff_smul]

/-- A choice of points does not differ from itself. -/
theorem gaugeDiff_self (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x}) (x : X) :
    P.gaugeDiff S S x = 1 := by
  rw [gaugeDiff_eq_iff, MulOpposite.op_one, one_smul]

/-- The path transport of a bundle relative to a second choice of points is the gauge transform
of the transport relative to the first by their difference. -/
theorem toPathTransport_eq_gauge (P : PrincipalBundleB Γ X) (S S' : ∀ x, P.proj ⁻¹' {x}) :
    P.toPathTransport S' = (P.toPathTransport S).gauge (P.gaugeDiff S S') := by
  conv_lhs => rw [P.eq_smul_gaugeDiff S S']
  exact P.toPathTransport_smul S (P.gaugeDiff S S')

/-- The prism weight is the value of the prism cochain of the path transport. -/
theorem prismWeight_eq (P : PrincipalBundleB Γ X) (ω : Γ → Γ → Γ → Circle)
    (S S' : ∀ x, P.proj ⁻¹' {x}) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) :
    P.prismWeight ω S S' σ =
      Additive.toMul ((P.toPathTransport S).prism₃ ω (P.gaugeDiff S S') σ) := by
  have h01 : P.transport S' (SingularSimplex.vertexPath σ 0 1) =
      (P.gaugeDiff S S' (SingularSimplex.toMap σ (stdSimplex.vertex 0)))⁻¹ *
        P.transport S (SingularSimplex.vertexPath σ 0 1) *
          P.gaugeDiff S S' (SingularSimplex.toMap σ (stdSimplex.vertex 1)) := by
    rw [← toPathTransport_toFun, P.toPathTransport_eq_gauge S S']
    rfl
  have h12 : P.transport S' (SingularSimplex.vertexPath σ 1 2) =
      (P.gaugeDiff S S' (SingularSimplex.toMap σ (stdSimplex.vertex 1)))⁻¹ *
        P.transport S (SingularSimplex.vertexPath σ 1 2) *
          P.gaugeDiff S S' (SingularSimplex.toMap σ (stdSimplex.vertex 2)) := by
    rw [← toPathTransport_toFun, P.toPathTransport_eq_gauge S S']
    rfl
  unfold prismWeight
  rw [h01, h12]
  rfl

/-- The transgression phase is the value of the prism cochain on the fundamental chain. -/
theorem transgressionPhase_eq (P : PrincipalBundleB Γ X) (ω : Γ → Γ → Γ → Circle)
    {T : TriangulationB X} (o : T.Orientation 2) (S S' : ∀ x, P.proj ⁻¹' {x}) :
    P.transgressionPhase ω o S S' =
      Additive.toMul (∑ s : T.Simplex 2, ((o.sign s : ℤˣ) : ℤ) •
        (P.toPathTransport S).prism₃ ω (P.gaugeDiff S S') s.toSSet) := by
  rw [transgressionPhase, finprod_eq_prod_of_fintype, toMul_sum]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [toMul_zsmul, prismWeight_eq]

/-- **The transgression phases form a cocycle**: for a `3`-cocycle `ω`, the phase between `S`
and `S'` times the phase between `S'` and `S''` is the phase between `S` and `S''`. -/
theorem transgressionPhase_mul (P : PrincipalBundleB Γ X) {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) {T : TriangulationB X} (o : T.Orientation 2)
    (S S' S'' : ∀ x, P.proj ⁻¹' {x}) :
    P.transgressionPhase ω o S S' * P.transgressionPhase ω o S' S'' =
      P.transgressionPhase ω o S S'' := by
  rw [transgressionPhase_eq, transgressionPhase_eq, transgressionPhase_eq, ← toMul_add,
    ← Finset.sum_add_distrib]
  congr 1
  have key := (P.toPathTransport S).prism₃_add_prism₃_gauge hω (P.gaugeDiff S S')
    (P.gaugeDiff S' S'')
  rw [← P.toPathTransport_eq_gauge S S',
    show (fun x => P.gaugeDiff S S' x * P.gaugeDiff S' S'' x) = P.gaugeDiff S S'' from
      funext fun x => P.gaugeDiff_mul S S' S'' x] at key
  set b := (P.toPathTransport S).prismEdge₃ ω (P.gaugeDiff S S') (P.gaugeDiff S' S'')
  have h0 := o.sum_zsmul_singularCoboundary b
  have : ∀ s : T.Simplex 2,
      ((o.sign s : ℤˣ) : ℤ) •
            (P.toPathTransport S).prism₃ ω (P.gaugeDiff S S') s.toSSet +
          ((o.sign s : ℤˣ) : ℤ) •
            (P.toPathTransport S').prism₃ ω (P.gaugeDiff S' S'') s.toSSet =
        ((o.sign s : ℤˣ) : ℤ) •
            (P.toPathTransport S).prism₃ ω (P.gaugeDiff S S'') s.toSSet -
          ((o.sign s : ℤˣ) : ℤ) •
            (singularCoboundary ℤ X (Additive Circle) 1 b) s.toSSet := by
    intro s
    rw [← smul_add, ← smul_sub]
    exact congrArg _ (congrFun key s.toSSet)
  rw [Finset.sum_congr rfl fun s _ => this s, Finset.sum_sub_distrib, h0, sub_zero]

/-- The transgression phase between a choice of points and itself is `1`. -/
theorem transgressionPhase_self (P : PrincipalBundleB Γ X) {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) {T : TriangulationB X} (o : T.Orientation 2)
    (S : ∀ x, P.proj ⁻¹' {x}) : P.transgressionPhase ω o S S = 1 :=
  mul_eq_left.mp (P.transgressionPhase_mul hω o S S S)

/-- Exchanging the two choices of points inverts the transgression phase. -/
theorem transgressionPhase_symm (P : PrincipalBundleB Γ X) {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) {T : TriangulationB X} (o : T.Orientation 2)
    (S S' : ∀ x, P.proj ⁻¹' {x}) :
    P.transgressionPhase ω o S' S = (P.transgressionPhase ω o S S')⁻¹ :=
  eq_inv_of_mul_eq_one_left
    ((P.transgressionPhase_mul hω o S' S S').trans (P.transgressionPhase_self hω o S'))

/-- For a `3`-cocycle, evaluation at a choice `S₀` of a point in every fibre identifies the
line `L_P` with the complex numbers; the inverse sends `z` to the function
`S ↦ θ(S₀, S) * z`. -/
noncomputable def transgressionLineEquiv (P : PrincipalBundleB Γ X)
    {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω) {T : TriangulationB X}
    (o : T.Orientation 2)
    (S₀ : ∀ x, P.proj ⁻¹' {x}) : P.transgressionLine ω o ≃ₗ[ℂ] ℂ where
  toFun l := l.1 S₀
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z := ⟨fun S => (P.transgressionPhase ω o S₀ S : ℂ) * z, fun S S' => by
    rw [← mul_assoc, ← Circle.coe_mul, mul_comm (P.transgressionPhase ω o S S'),
      P.transgressionPhase_mul hω]⟩
  left_inv l := Subtype.ext (funext fun S => (l.2 S₀ S).symm)
  right_inv z := by
    change (P.transgressionPhase ω o S₀ S₀ : ℂ) * z = z
    rw [P.transgressionPhase_self hω, Circle.coe_one, one_mul]

/-- The identification of `L_P` with the complex numbers is the evaluation at `S₀`. -/
@[simp]
theorem transgressionLineEquiv_apply (P : PrincipalBundleB Γ X) {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) {T : TriangulationB X} (o : T.Orientation 2)
    (S₀ : ∀ x, P.proj ⁻¹' {x}) (l : P.transgressionLine ω o) :
    P.transgressionLineEquiv hω o S₀ l = l.1 S₀ :=
  rfl

/-- The inverse of the evaluation at `S₀` sends `z` to the function `S ↦ θ(S₀, S) * z`. -/
theorem transgressionLineEquiv_symm_apply (P : PrincipalBundleB Γ X)
    {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω) {T : TriangulationB X}
    (o : T.Orientation 2)
    (S₀ : ∀ x, P.proj ⁻¹' {x}) (z : ℂ) (S : ∀ x, P.proj ⁻¹' {x}) :
    ((P.transgressionLineEquiv hω o S₀).symm z).1 S =
      (P.transgressionPhase ω o S₀ S : ℂ) * z :=
  rfl

/-- For a `3`-cocycle the space `L_P` is a line: it has dimension one. -/
theorem finrank_transgressionLine (P : PrincipalBundleB Γ X) {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) {T : TriangulationB X} (o : T.Orientation 2) :
    Module.finrank ℂ (P.transgressionLine ω o) = 1 := by
  obtain ⟨S₀⟩ := P.nonempty_points
  rw [(P.transgressionLineEquiv hω o S₀).finrank_eq, Module.finrank_self]

end PrincipalBundleB

end FiniteGauge
