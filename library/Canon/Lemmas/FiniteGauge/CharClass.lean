/-
Properties of the transport and of the characteristic class of a principal bundle.
-/
import Canon.FiniteGauge.CharClass
import Canon.GroupCohomology.Cocycle3
import Canon.Lemmas.Covering.TransportCochainDegree
import Canon.Lemmas.GroupCohomology.Cocycle
import Canon.Lemmas.SingularCohomology.Constant
import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# The transport and the characteristic class of a principal bundle

The transport of a principal bundle relative to a choice of points in its fibres is a path
transport in the sense of `PathTransport`; a change of the chosen points is a gauge
transformation, and morphisms of bundles preserve transports.  Hence the characteristic class
`FiniteGauge.PrincipalBundleB.charClass`, in every degree, does not depend on the choice made in
its definition and is the same for isomorphic bundles.  The cochain of a function of three
arguments, `FiniteGauge.PrincipalBundleB.charCochain`, is the cochain of degree three of the
function on triples.
-/

universe u v w

namespace FiniteGauge

namespace PrincipalBundleB

open AlgebraicTopology MulOpposite CategoryTheory Simplicial groupCohomology

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] {A : Type w}

/-- The transport of a principal bundle relative to a choice of a point in every fibre, as a
path transport with values in the structure group. -/
noncomputable def toPathTransport (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x}) :
    PathTransport X Γ :=
  (P.isQuotientCoveringMap.pathTransport S).map (MulEquiv.inv' Γ).symm.toMonoidHom

/-- The path transport of a principal bundle has the transports of the bundle as values. -/
theorem toPathTransport_toFun (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x}) {x y : X}
    (γ : Path x y) : (P.toPathTransport S).toFun γ = P.transport S γ :=
  rfl

/-- The cochain of a principal bundle is the cochain of its path transport. -/
theorem charCochain_eq_cochain₃ (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x})
    (ω : Γ → Γ → Γ → A) : P.charCochain S ω = (P.toPathTransport S).cochain₃ ω :=
  rfl

/-- The cochain of a principal bundle for a function of `n` group elements is the cochain of its
path transport. -/
theorem transportCochain_eq_cochain (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x}) {n : ℕ}
    (ω : (Fin n → Γ) → A) : P.transportCochain S ω = (P.toPathTransport S).cochain ω :=
  rfl

/-- The cochain of a principal bundle for a function of three arguments is its cochain of degree
three for the function on triples. -/
theorem charCochain_eq_transportCochain (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x})
    (ω : Γ → Γ → Γ → A) :
    P.charCochain S ω = P.transportCochain S fun g : Fin 3 → Γ => ω (g 0) (g 1) (g 2) :=
  rfl

/-- The cochain of degree three of a principal bundle for a function on triples is its cochain
for the function of three arguments. -/
theorem transportCochain_three (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x})
    (ω : (Fin 3 → Γ) → A) :
    P.transportCochain S ω = P.charCochain S fun a b c => ω ![a, b, c] := by
  rw [transportCochain_eq_cochain, charCochain_eq_cochain₃, PathTransport.cochain_three]

/-- The value of the cochain of a principal bundle on a singular simplex. -/
theorem transportCochain_apply (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x}) {n : ℕ}
    (ω : (Fin n → Γ) → A) (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    P.transportCochain S ω s = Additive.ofMul
      (ω fun i => P.transport S (SingularSimplex.vertexPath s i.castSucc i.succ)) :=
  rfl

/-- The defining property of the transport: the end of the lift of `γ` that starts at the chosen
point over the source, moved by the transport, is the chosen point over the target. -/
theorem op_transport_smul_monodromy (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x})
    {x y : X} (γ : Path x y) :
    op (P.transport S γ) •
        (P.isQuotientCoveringMap.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ) (S x) :
          P.TotalSpace) = S y := by
  have h := P.isQuotientCoveringMap.pathTransport_smul S γ
  rw [← h]
  change op (unop ((P.isQuotientCoveringMap.pathTransport S).toFun γ))⁻¹ • _ = _
  rw [MulOpposite.op_inv, op_unop, inv_smul_smul]

/-- The transport is the only group element with its defining property. -/
theorem transport_eq_iff (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x}) {x y : X}
    (γ : Path x y) (g : Γ) :
    P.transport S γ = g ↔
      op g • (P.isQuotientCoveringMap.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ)
        (S x) : P.TotalSpace) = S y := by
  constructor
  · rintro rfl
    exact P.op_transport_smul_monodromy S γ
  · intro h
    have h' := P.op_transport_smul_monodromy S γ
    rw [← h] at h'
    have := P.isQuotientCoveringMap.isCancelSMul.right_cancel' _ _ _ h'
    exact op_injective this

/-- The transport is multiplicative under concatenation of paths. -/
theorem transport_trans (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x}) {x y z : X}
    (γ : Path x y) (γ' : Path y z) :
    P.transport S (γ.trans γ') = P.transport S γ * P.transport S γ' :=
  (P.toPathTransport S).map_trans γ γ'

/-- The transport along a constant path is trivial. -/
theorem transport_refl (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x}) (x : X) :
    P.transport S (Path.refl x) = 1 :=
  (P.toPathTransport S).map_refl x

/-- Homotopic paths have the same transport. -/
theorem transport_eq_of_homotopic (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x})
    {x y : X} {γ γ' : Path x y} (h : γ.Homotopic γ') : P.transport S γ = P.transport S γ' :=
  (P.toPathTransport S).map_homotopic h

/-- Moving the chosen point over every `x` by the group element `h x` changes the path transport
of a principal bundle by the gauge transformation `h`. -/
theorem toPathTransport_smul (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x}) (h : X → Γ) :
    P.toPathTransport (fun x => ⟨op (h x) • (S x : P.TotalSpace),
        (P.isQuotientCoveringMap.map_smul _).trans (S x).2⟩) =
      (P.toPathTransport S).gauge h := by
  rw [toPathTransport, P.isQuotientCoveringMap.pathTransport_eq_gauge S, PathTransport.gauge_map]
  congr 1
  funext x
  have : P.isQuotientCoveringMap.fiberEquivGroup (S x)
      ⟨op (h x) • (S x : P.TotalSpace), (P.isQuotientCoveringMap.map_smul _).trans (S x).2⟩ =
      op (h x) := (P.isQuotientCoveringMap.fiberEquivGroup_eq_iff _ _ _).2 rfl
  rw [this]
  change (unop (op (h x))⁻¹)⁻¹ = h x
  rw [← MulOpposite.op_inv, unop_op, inv_inv]

/-- Moving the chosen point over every `x` by the group element `h x` conjugates the transport
along a path from `x` to `y`: it becomes `(h x)⁻¹ * g * h y`. -/
theorem transport_smul (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x}) (h : X → Γ)
    {x y : X} (γ : Path x y) :
    P.transport (fun x => ⟨op (h x) • (S x : P.TotalSpace),
        (P.isQuotientCoveringMap.map_smul _).trans (S x).2⟩) γ =
      (h x)⁻¹ * P.transport S γ * h y := by
  rw [← toPathTransport_toFun, P.toPathTransport_smul S h]
  rfl

/-- Any two choices of points in the fibres of a principal bundle differ by a function to the
structure group. -/
theorem exists_eq_smul (P : PrincipalBundleB Γ X) (S S' : ∀ x, P.proj ⁻¹' {x}) :
    ∃ h : X → Γ, S' = fun x => ⟨op (h x) • (S x : P.TotalSpace),
      (P.isQuotientCoveringMap.map_smul _).trans (S x).2⟩ := by
  refine ⟨fun x => unop (P.isQuotientCoveringMap.fiberEquivGroup (S x) (S' x)), ?_⟩
  funext x
  apply Subtype.ext
  change (S' x : P.TotalSpace) = op (unop _) • (S x : P.TotalSpace)
  rw [op_unop, P.isQuotientCoveringMap.fiberEquivGroup_smul_self]

/-- A morphism of principal bundles carries a choice of points in the fibres to a choice of
points with the same transports. -/
theorem transport_hom {P Q : PrincipalBundleB Γ X} (f : P ⟶ Q) (S : ∀ x, P.proj ⁻¹' {x})
    {x y : X} (γ : Path x y) :
    Q.transport (fun x => ⟨f.toFun (S x), (f.proj_toFun _).trans (S x).2⟩) γ =
      P.transport S γ := by
  have h := P.isQuotientCoveringMap.pathTransport_comp_eq Q.isQuotientCoveringMap
    f.continuous_toFun f.proj_toFun f.map_smul' S
  have h2 : Q.toPathTransport (fun x => ⟨f.toFun (S x), (f.proj_toFun _).trans (S x).2⟩) =
      P.toPathTransport S :=
    congrArg (fun τ => PathTransport.map τ (MulEquiv.inv' Γ).symm.toMonoidHom) h
  exact congrArg (fun τ : PathTransport X Γ => τ.toFun γ) h2

/-- A morphism of principal bundles carries a choice of points in the fibres to a choice of
points with the same cochain. -/
theorem charCochain_hom {P Q : PrincipalBundleB Γ X} (f : P ⟶ Q) (S : ∀ x, P.proj ⁻¹' {x})
    (ω : Γ → Γ → Γ → A) :
    Q.charCochain (fun x => ⟨f.toFun (S x), (f.proj_toFun _).trans (S x).2⟩) ω =
      P.charCochain S ω := by
  funext s
  simp only [charCochain, transport_hom f S]

/-- A morphism of principal bundles carries a choice of points in the fibres to a choice of
points with the same cochain, in every degree. -/
theorem transportCochain_hom {P Q : PrincipalBundleB Γ X} (f : P ⟶ Q)
    (S : ∀ x, P.proj ⁻¹' {x}) {n : ℕ} (ω : (Fin n → Γ) → A) :
    Q.transportCochain (fun x => ⟨f.toFun (S x), (f.proj_toFun _).trans (S x).2⟩) ω =
      P.transportCochain S ω := by
  funext s
  simp only [transportCochain, transport_hom f S]

/-- The transport of a principal bundle relative to the points of a continuous section is
trivial. -/
theorem transport_eq_one_of_continuous (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x})
    (hS : Continuous fun x => (S x : P.TotalSpace)) {x y : X} (γ : Path x y) :
    P.transport S γ = 1 := by
  change (unop ((P.isQuotientCoveringMap.pathTransport S).toFun γ))⁻¹ = 1
  rw [P.isQuotientCoveringMap.pathTransport_toFun_eq_one_of_continuous S hS γ, unop_one, inv_one]

/-- The transport of a principal bundle relative to the points of a continuous section moved by
a function `h` to the structure group: along a path from `x` to `y` it is `(h x)⁻¹ * h y`. -/
theorem transport_smul_of_continuous (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x})
    (hS : Continuous fun x => (S x : P.TotalSpace)) (h : X → Γ) {x y : X} (γ : Path x y) :
    P.transport (fun x => ⟨op (h x) • (S x : P.TotalSpace),
        (P.isQuotientCoveringMap.map_smul _).trans (S x).2⟩) γ = (h x)⁻¹ * h y := by
  rw [P.transport_smul S h γ, P.transport_eq_one_of_continuous S hS γ, mul_one]

/-- The cochain of a principal bundle relative to the points of a continuous section moved by a
function `h` to the structure group: on a singular simplex with vertices `x₀, x₁, x₂, x₃` it is
`ω ((h x₀)⁻¹ * h x₁) ((h x₁)⁻¹ * h x₂) ((h x₂)⁻¹ * h x₃)`. -/
theorem charCochain_smul_of_continuous (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x})
    (hS : Continuous fun x => (S x : P.TotalSpace)) (h : X → Γ) (ω : Γ → Γ → Γ → A)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋3⦌) :
    P.charCochain (fun x => ⟨op (h x) • (S x : P.TotalSpace),
        (P.isQuotientCoveringMap.map_smul _).trans (S x).2⟩) ω s =
      Additive.ofMul (ω
        ((h (SingularSimplex.toMap s (stdSimplex.vertex 0)))⁻¹ *
          h (SingularSimplex.toMap s (stdSimplex.vertex 1)))
        ((h (SingularSimplex.toMap s (stdSimplex.vertex 1)))⁻¹ *
          h (SingularSimplex.toMap s (stdSimplex.vertex 2)))
        ((h (SingularSimplex.toMap s (stdSimplex.vertex 2)))⁻¹ *
          h (SingularSimplex.toMap s (stdSimplex.vertex 3)))) := by
  simp only [charCochain, P.transport_smul_of_continuous S hS h]

/-- The cochain of a principal bundle relative to the points of a continuous section moved by a
function `h` to the structure group: on a singular simplex with vertices `x₀, …, xₙ` it is `ω`
at the quotients `(h xᵢ)⁻¹ * h xᵢ₊₁`. -/
theorem transportCochain_smul_of_continuous (P : PrincipalBundleB Γ X)
    (S : ∀ x, P.proj ⁻¹' {x}) (hS : Continuous fun x => (S x : P.TotalSpace)) (h : X → Γ)
    {n : ℕ} (ω : (Fin n → Γ) → A) (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    P.transportCochain (fun x => ⟨op (h x) • (S x : P.TotalSpace),
        (P.isQuotientCoveringMap.map_smul _).trans (S x).2⟩) ω s =
      Additive.ofMul (ω fun i =>
        (h (SingularSimplex.toMap s (stdSimplex.vertex i.castSucc)))⁻¹ *
          h (SingularSimplex.toMap s (stdSimplex.vertex i.succ))) := by
  simp only [transportCochain, P.transport_smul_of_continuous S hS h]

section Class

variable [CommGroup A]

/-- The cochain of a principal bundle for a group `3`-cocycle is a singular cocycle. -/
theorem charCochain_mem_singularCocycles (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x})
    {ω : Γ → Γ → Γ → A} (hω : groupCohomology.IsMulCocycle₃B ω) :
    P.charCochain S ω ∈ singularCocyclesB ℤ X (Additive A) 3 :=
  (P.toPathTransport S).cochain₃_mem_singularCocycles hω

/-- The cochains of a principal bundle for two choices of points in the fibres differ by a
singular coboundary. -/
theorem charCochain_sub_mem_singularCoboundaries (P : PrincipalBundleB Γ X)
    (S S' : ∀ x, P.proj ⁻¹' {x}) {ω : Γ → Γ → Γ → A} (hω : groupCohomology.IsMulCocycle₃B ω) :
    P.charCochain S' ω - P.charCochain S ω ∈ singularCoboundariesB ℤ X (Additive A) 3 := by
  obtain ⟨h, rfl⟩ := P.exists_eq_smul S S'
  rw [charCochain_eq_cochain₃, charCochain_eq_cochain₃, P.toPathTransport_smul S h]
  exact (P.toPathTransport S).cochain₃_gauge_sub_mem_singularCoboundaries hω h

/-- The cochain of a principal bundle for a group cocycle of degree `n`, with constant
coefficients, is a singular cocycle. -/
theorem transportCochain_mem_singularCocycles (P : PrincipalBundleB Γ X)
    (S : ∀ x, P.proj ⁻¹' {x}) {n : ℕ} {ω : (Fin n → Γ) → A}
    (hω : IsMulCocycleOf (1 : Γ →* MulAut A) ω) :
    P.transportCochain S ω ∈ singularCocyclesB ℤ X (Additive A) n :=
  (P.toPathTransport S).cochain_mem_singularCocycles hω

/-- The cochains of a principal bundle, for a group cocycle of degree `n` and two choices of
points in the fibres, differ by a singular coboundary. -/
theorem transportCochain_sub_mem_singularCoboundaries (P : PrincipalBundleB Γ X)
    (S S' : ∀ x, P.proj ⁻¹' {x}) {n : ℕ} {ω : (Fin n → Γ) → A}
    (hω : IsMulCocycleOf (1 : Γ →* MulAut A) ω) :
    P.transportCochain S' ω - P.transportCochain S ω ∈
      singularCoboundariesB ℤ X (Additive A) n := by
  obtain ⟨h, rfl⟩ := P.exists_eq_smul S S'
  rw [transportCochain_eq_cochain, transportCochain_eq_cochain, P.toPathTransport_smul S h]
  exact (P.toPathTransport S).cochain_gauge_sub_mem_singularCoboundaries hω h

/-- The characteristic class for a function whose cochains, for all choices of points in the
fibres, are singular cocycles with one class `c`, is `c`. -/
theorem charClass_eq_of_forall (P : PrincipalBundleB Γ X) {n : ℕ} {ω : (Fin n → Γ) → A}
    (c : singularCohomologyB ℤ X (Additive A) n)
    (h : ∀ S : ∀ x, P.proj ⁻¹' {x},
      ∃ hS : P.transportCochain S ω ∈ singularCocyclesB ℤ X (Additive A) n,
        c = Submodule.Quotient.mk ⟨P.transportCochain S ω, hS⟩) :
    P.charClass ω = c := by
  obtain ⟨S₀⟩ : Nonempty (∀ x, P.proj ⁻¹' {x}) :=
    ⟨fun x => ⟨(P.isQuotientCoveringMap.surjective x).choose,
      (P.isQuotientCoveringMap.surjective x).choose_spec⟩⟩
  have key : ∀ c' : singularCohomologyB ℤ X (Additive A) n,
      (∃ (S' : ∀ x, P.proj ⁻¹' {x})
        (hS' : P.transportCochain S' ω ∈ singularCocyclesB ℤ X (Additive A) n),
        c' = Submodule.Quotient.mk ⟨P.transportCochain S' ω, hS'⟩) → c' = c := by
    rintro c' ⟨S', hS', rfl⟩
    obtain ⟨_, h'⟩ := h S'
    exact h'.symm
  have hu : ∃! c' : singularCohomologyB ℤ X (Additive A) n,
      ∃ (S' : ∀ x, P.proj ⁻¹' {x})
        (hS' : P.transportCochain S' ω ∈ singularCocyclesB ℤ X (Additive A) n),
        c' = Submodule.Quotient.mk ⟨P.transportCochain S' ω, hS'⟩ :=
    ⟨c, ⟨S₀, (h S₀).1, (h S₀).2⟩, key⟩
  rw [charClass, dif_pos hu]
  exact key _ hu.choose_spec.1

/-- The characteristic class for a group cocycle of degree `n`, with constant coefficients, is
the class of the cochain for any choice of points in the fibres. -/
theorem charClass_eq_mk (P : PrincipalBundleB Γ X) {n : ℕ} {ω : (Fin n → Γ) → A}
    (hω : IsMulCocycleOf (1 : Γ →* MulAut A) ω) (S : ∀ x, P.proj ⁻¹' {x}) :
    P.charClass ω = Submodule.Quotient.mk
      ⟨P.transportCochain S ω, P.transportCochain_mem_singularCocycles S hω⟩ := by
  refine P.charClass_eq_of_forall _ fun S' =>
    ⟨P.transportCochain_mem_singularCocycles S' hω, ?_⟩
  rw [singularCohomologyB.mk_eq_mk_iff]
  exact P.transportCochain_sub_mem_singularCoboundaries S' S hω

/-- The characteristic class for a group `3`-cocycle, given as a function of three arguments,
is the class of its cochain for any choice of points in the fibres. -/
theorem charClass_eq_mk_charCochain (P : PrincipalBundleB Γ X) {ω : Γ → Γ → Γ → A}
    (hω : groupCohomology.IsMulCocycle₃B ω) (S : ∀ x, P.proj ⁻¹' {x}) :
    P.charClass (fun g : Fin 3 → Γ => ω (g 0) (g 1) (g 2)) =
      Submodule.Quotient.mk ⟨P.charCochain S ω, P.charCochain_mem_singularCocycles S hω⟩ :=
  P.charClass_eq_mk hω.isMulCocycleOf S

/-- Two principal bundles with a morphism between them have the same characteristic class. -/
theorem charClass_eq_of_hom {P Q : PrincipalBundleB Γ X} (f : P ⟶ Q) {n : ℕ}
    {ω : (Fin n → Γ) → A} (hω : IsMulCocycleOf (1 : Γ →* MulAut A) ω) :
    P.charClass ω = Q.charClass ω := by
  obtain ⟨x⟩ : Nonempty (∀ x, P.proj ⁻¹' {x}) :=
    ⟨fun x => ⟨(P.isQuotientCoveringMap.surjective x).choose,
      (P.isQuotientCoveringMap.surjective x).choose_spec⟩⟩
  rw [P.charClass_eq_mk hω x,
    Q.charClass_eq_mk hω (fun y => ⟨f.toFun (x y), (f.proj_toFun _).trans (x y).2⟩)]
  congr 1
  exact Subtype.ext (transportCochain_hom f x ω).symm

/-- Isomorphic principal bundles have the same characteristic class. -/
theorem charClass_eq_of_isIsomorphic {P Q : PrincipalBundleB Γ X} (h : IsIsomorphic P Q)
    {n : ℕ} {ω : (Fin n → Γ) → A} (hω : IsMulCocycleOf (1 : Γ →* MulAut A) ω) :
    P.charClass ω = Q.charClass ω :=
  h.elim fun e => charClass_eq_of_hom e.hom hω

/-- A principal bundle with a continuous section has trivial characteristic class in every
positive degree: the cochain for the points of the section is constant, and a constant cocycle
of positive degree is a coboundary. -/
theorem charClass_eq_zero_of_continuous (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x})
    (hS : Continuous fun x => (S x : P.TotalSpace)) {n : ℕ} {ω : (Fin (n + 1) → Γ) → A}
    (hω : IsMulCocycleOf (1 : Γ →* MulAut A) ω) : P.charClass ω = 0 := by
  rw [P.charClass_eq_mk hω S, singularCohomologyB.mk_eq_zero_iff]
  have h0 : P.transportCochain S ω = fun _ => Additive.ofMul (ω fun _ => 1) := by
    funext s
    simp only [transportCochain, P.transport_eq_one_of_continuous S hS]
  have hc := P.transportCochain_mem_singularCocycles S hω
  change P.transportCochain S ω ∈ _
  rw [h0] at hc ⊢
  exact const_mem_singularCoboundaries X (Additive A) n _ hc

/-- The characteristic class for the trivial cocycle vanishes. -/
theorem charClass_one (P : PrincipalBundleB Γ X) {n : ℕ} :
    P.charClass (fun _ : Fin n → Γ => (1 : A)) = 0 := by
  obtain ⟨S⟩ : Nonempty (∀ x, P.proj ⁻¹' {x}) :=
    ⟨fun x => ⟨(P.isQuotientCoveringMap.surjective x).choose,
      (P.isQuotientCoveringMap.surjective x).choose_spec⟩⟩
  rw [P.charClass_eq_mk (isMulCocycleOf_const_one 1 n) S, singularCohomologyB.mk_eq_zero_iff]
  exact Submodule.zero_mem _

/-- The characteristic class is multiplicative in the cocycle: the class of a product of
cocycles is the sum of the classes. -/
theorem charClass_mul (P : PrincipalBundleB Γ X) {n : ℕ} {ω ω' : (Fin n → Γ) → A}
    (hω : IsMulCocycleOf (1 : Γ →* MulAut A) ω) (hω' : IsMulCocycleOf (1 : Γ →* MulAut A) ω') :
    P.charClass (ω * ω') = P.charClass ω + P.charClass ω' := by
  obtain ⟨S⟩ : Nonempty (∀ x, P.proj ⁻¹' {x}) :=
    ⟨fun x => ⟨(P.isQuotientCoveringMap.surjective x).choose,
      (P.isQuotientCoveringMap.surjective x).choose_spec⟩⟩
  rw [P.charClass_eq_mk (hω.mul hω') S, P.charClass_eq_mk hω S, P.charClass_eq_mk hω' S]
  rfl

/-- The coboundary of a function of two group elements is a `3`-cocycle. -/
theorem isMulCocycle₃_coboundary (ψ : Γ → Γ → A) :
    groupCohomology.IsMulCocycle₃B
      fun a b c => ψ b c * (ψ (a * b) c)⁻¹ * ψ a (b * c) * (ψ a b)⁻¹ := by
  intro g₁ g₂ g₃ g₄
  apply Additive.ofMul.injective
  simp only [mul_assoc, ofMul_mul, ofMul_inv]
  abel

/-- The characteristic class of a principal bundle for the coboundary of a group cochain `β`
vanishes: the class depends only on the cohomology class of the cocycle. -/
theorem charClass_mulCoboundaryOf (P : PrincipalBundleB Γ X) {n : ℕ} (β : (Fin n → Γ) → A) :
    P.charClass (mulCoboundaryOf (1 : Γ →* MulAut A) β) = 0 := by
  refine P.charClass_eq_of_forall 0 fun S => ?_
  have hb := (P.toPathTransport S).cochain_mulCoboundaryOf_mem_singularCoboundaries β
  exact ⟨mem_singularCocycles_of_mem_singularCoboundaries ℤ X (Additive A) (n + 1) hb,
    (singularCohomologyB.mk_eq_zero_iff.2 hb).symm⟩

/-- The characteristic class of a principal bundle for the coboundary of a function `ψ` of two
group elements vanishes. -/
theorem charClass_coboundary (P : PrincipalBundleB Γ X) (ψ : Γ → Γ → A) :
    P.charClass (fun g : Fin 3 → Γ =>
      ψ (g 1) (g 2) * (ψ (g 0 * g 1) (g 2))⁻¹ * ψ (g 0) (g 1 * g 2) * (ψ (g 0) (g 1))⁻¹) = 0 := by
  obtain ⟨S⟩ : Nonempty (∀ x, P.proj ⁻¹' {x}) :=
    ⟨fun x => ⟨(P.isQuotientCoveringMap.surjective x).choose,
      (P.isQuotientCoveringMap.surjective x).choose_spec⟩⟩
  rw [P.charClass_eq_mk_charCochain (isMulCocycle₃_coboundary ψ) S,
    singularCohomologyB.mk_eq_zero_iff]
  exact mem_singularCoboundaries_succ_iff.2
    ⟨_, (P.toPathTransport S).singularCoboundary_cochain₂ ψ⟩

end Class

end PrincipalBundleB

end FiniteGauge
