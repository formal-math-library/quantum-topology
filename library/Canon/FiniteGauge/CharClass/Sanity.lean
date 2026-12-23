/-
Tests for the transport, the characteristic class and the action of a principal bundle.
-/
import Canon.FiniteGauge.CharClass
import Canon.Lemmas.Covering.Equivariant
import Canon.Lemmas.FiniteGauge.CharClass
import Canon.Lemmas.FiniteGauge.CharClassNaturality
import Canon.Lemmas.FiniteGauge.Evaluation
import Canon.Lemmas.FiniteGauge.LensSpace
import Canon.Lemmas.FiniteGauge.LowDegreeAction
import Canon.Lemmas.FiniteGauge.SimplyConnected
import Canon.Lemmas.FiniteGauge.TwistedBaseChange
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.GroupCohomology.Cocycle
import Canon.Lemmas.GroupCohomology.TuplePrism
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.SingularCohomology.Constant
import Canon.Lemmas.SingularCohomology.Kronecker
import Canon.Lemmas.Triangulation.FundamentalClassMap
import Canon.Lemmas.Triangulation.FundamentalCycleClass
import Canon.Triangulation.FundamentalClass.Sanity

/-!
# Tests for `FiniteGauge.PrincipalBundleB.action` and the characteristic class behind it

The action is defined for a cocycle of every degree `n` on an oriented triangulation of
dimension `n`; the tests are in every degree unless a dimension is named.

* The transport behind the class: it is multiplicative in the order of the paths, invariant
  under homotopy, trivial relative to a continuous section, and conjugated by a change of the
  chosen points.
* A computed value: relative to the points of a continuous section moved by a function `h`, the
  cochain behind the action is the pure gauge cochain of `h`, with the value of the cocycle on
  the quotients of the values of `h` at successive vertices, and the action is the value of its
  class; on the trivial bundle over the standard `3`-simplex this cochain is not zero.
* The class is the class of the cochain for every choice of points, is the same for isomorphic
  bundles, vanishes in positive degrees on a bundle with a continuous section, is natural under
  pull-back of bundles, and depends multiplicatively on the cocycle and only on its cohomology
  class.
* Its values on triangulated spaces: on the fundamental class of an oriented triangulation it
  is the product over the `n`-simplices of the values of the cocycle at the transports along
  the edges `01`, `12`, …, `(n-1)n`, raised to the signs; in dimension three, over the
  tetrahedra, of `ω (g₀₁, g₁₂, g₂₃)`.
* A non-zero class: a bundle with the cyclic group of order three over the lens space `L(3,1)`
  whose class takes the value `e^{2πi/3}` on the fundamental class.
* The value `⟨P^* ω, μ⟩` of the class on a homology class `μ` is additive in `μ`, natural under
  pull-back of bundles and under homeomorphisms, and multiplicative under disjoint unions.
* The action `⟨P^* ω, [X]⟩`, for an oriented triangulation with fundamental class `[X]`, can be
  computed with any choice of points in the fibres, and depends on the triangulation and its
  orientation only through the fundamental class.
* The action is multiplicative in the cocycle `ω`; it is `1` for the trivial cocycle and for
  coboundaries, so that it depends only on the cohomology class of `ω`; it is inverted (complex
  conjugated) when the orientation is reversed.  Isomorphic bundles have the same action, and
  in positive dimensions every action is `1` over a simply connected space, over the empty
  space, and on a bundle with a continuous section.
* The action is natural under maps that preserve the fundamental class and multiplicative under
  disjoint unions of bundles.  In particular it is unchanged when the bundle and the oriented
  triangulation are moved along a homeomorphism, and on the disjoint union of two oriented
  triangulations it is the product of the two actions.
* Dimension three: over a triangulated lens space a bundle with the cyclic group of order three
  has the action `exp (2 * π * I / 3)` for the cocycle of that group, a number that is neither
  `1` nor its own inverse.
* Dimension one: the action for a homomorphism `χ` to the circle is the product of the values
  of `χ` at the transports along the edges; on the circle `S¹` with its standard orientation
  there is a bundle with the cyclic group of order three whose action is `exp (2 * π * I / 3)`.
* Dimension zero: over a point with the sign `ε` the action for the constant `c` is `c ^ ε`,
  which is not `1` in general.
* On a closed oriented `n`-manifold the action is that of the manifold: when the chain of the
  oriented triangulation is a fundamental cycle of the manifold, the action of a bundle is the
  value of its cocycle on any fundamental cycle, and it is the same for all such triangulations.
  On the spheres `Sⁿ`, `n ≥ 2`, every bundle has the action `1`.
-/

namespace FiniteGauge

namespace PrincipalBundleB

section Transport

universe u v

open MulOpposite

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] (P : PrincipalBundleB Γ X)
  (S : ∀ x, P.proj ⁻¹' {x})

/-- The transport is defined by the lift: the lift of `γ` from the chosen point over its source
ends at a point which the transport of `γ` moves to the chosen point over its target. -/
theorem op_transport_smul_lift_end {x y : X} (γ : Path x y) :
    op (P.transport S γ) •
        (P.isQuotientCoveringMap.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ) (S x) :
          P.TotalSpace) = S y :=
  P.op_transport_smul_monodromy S γ

/-- The transport is multiplicative, in the order in which the paths are run through. -/
theorem transport_trans_eq_mul {x y z : X} (γ : Path x y) (γ' : Path y z) :
    P.transport S (γ.trans γ') = P.transport S γ * P.transport S γ' :=
  P.transport_trans S γ γ'

/-- The transport along a constant path is trivial. -/
theorem transport_refl_eq_one (x : X) : P.transport S (Path.refl x) = 1 :=
  P.transport_refl S x

/-- The transport along the reversed path is the inverse. -/
theorem transport_symm_eq_inv {x y : X} (γ : Path x y) :
    P.transport S γ.symm = (P.transport S γ)⁻¹ := by
  have h := P.transport_trans S γ γ.symm
  rw [P.transport_eq_of_homotopic S ⟨(Path.Homotopy.reflTransSymm γ).symm⟩,
    P.transport_refl S x] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- Homotopic paths have the same transport. -/
theorem transport_congr_homotopic {x y : X} {γ γ' : Path x y} (h : γ.Homotopic γ') :
    P.transport S γ = P.transport S γ' :=
  P.transport_eq_of_homotopic S h

/-- Relative to the points of a continuous section every transport is trivial. -/
theorem transport_continuous_section (hS : Continuous fun x => (S x : P.TotalSpace)) {x y : X}
    (γ : Path x y) : P.transport S γ = 1 :=
  P.transport_eq_one_of_continuous S hS γ

/-- Moving the chosen point over each `x` by `h x` conjugates the transports: along a path from
`x` to `y` the new transport is `(h x)⁻¹ * g * h y`. -/
theorem transport_move_points (h : X → Γ) {x y : X} (γ : Path x y) :
    P.transport (fun x => ⟨op (h x) • (S x : P.TotalSpace),
        (P.isQuotientCoveringMap.map_smul _).trans (S x).2⟩) γ =
      (h x)⁻¹ * P.transport S γ * h y :=
  P.transport_smul S h γ

/-- A morphism of bundles carries chosen points to chosen points with the same transports. -/
theorem transport_morphism {Q : PrincipalBundleB Γ X} (f : P ⟶ Q) {x y : X} (γ : Path x y) :
    Q.transport (fun x => ⟨f.toFun (S x), (f.proj_toFun _).trans (S x).2⟩) γ =
      P.transport S γ :=
  transport_hom f S γ

end Transport

section Value

universe u v w

open MulOpposite Simplicial CategoryTheory AlgebraicTopology

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] {A : Type w}
  (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x})

/-- The points of a family `S` moved by a function `h` into the group: over `x` the point
`S x · h x`. -/
def movedPoints (h : X → Γ) : ∀ x, P.proj ⁻¹' {x} :=
  fun x => ⟨op (h x) • (S x : P.TotalSpace),
    (P.isQuotientCoveringMap.map_smul _).trans (S x).2⟩

/-- The pure gauge cochain of a function `h` from `X` to the group and a function `ω` of `n`
group elements: on a singular simplex with vertices `x₀, …, xₙ` its value is `ω` at the
quotients `(h x₀)⁻¹ * h x₁`, …, `(h xₙ₋₁)⁻¹ * h xₙ`. -/
noncomputable def gaugeCochain (h : X → Γ) {n : ℕ} (ω : (Fin n → Γ) → A) :
    singularCochain X (Additive A) n :=
  fun s => Additive.ofMul (ω fun i =>
    (h (SingularSimplex.toMap s (stdSimplex.vertex i.castSucc)))⁻¹ *
      h (SingularSimplex.toMap s (stdSimplex.vertex i.succ)))

/-- The cocycle behind the action, computed.  Relative to the points of a continuous section
moved by a function `h` into the group, the cochain of the bundle is the pure gauge cochain of
`h`: on a singular simplex with vertices `x₀, …, xₙ` its value is `ω` at the quotients
`(h xᵢ)⁻¹ * h xᵢ₊₁`, for every function `ω` of `n` group elements.  For a circle-valued cocycle
`ω` of degree `n` this cochain is a cocycle, and the action of the bundle, for an oriented
triangulation of the base of dimension `n`, is the value of its class on the fundamental
class. -/
theorem action_eq_kronecker_gaugeCochain (hS : Continuous fun x => (S x : P.TotalSpace))
    (h : X → Γ) :
    (∀ {A : Type w} {n : ℕ} (ω : (Fin n → Γ) → A),
        P.transportCochain (P.movedPoints S h) ω = gaugeCochain h ω) ∧
      ∀ {n : ℕ} (ω : (Fin n → Γ) → Circle)
        (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω)
        {T : TriangulationB X} (o : T.Orientation n),
          ∃ hc : gaugeCochain h ω ∈ singularCocyclesB ℤ X (Additive Circle) n,
            P.action ω hω o = Additive.toMul (singularCohomologyB.kronecker ℤ X (Additive Circle) n
              (Submodule.Quotient.mk ⟨gaugeCochain h ω, hc⟩) (T.fundamentalClass o)) := by
  refine ⟨fun ω => funext fun s => P.transportCochain_smul_of_continuous S hS h ω s,
    fun ω hω T o => ?_⟩
  have key : P.transportCochain (P.movedPoints S h) ω = gaugeCochain h ω :=
    funext fun s => P.transportCochain_smul_of_continuous S hS h ω s
  have hc := P.transportCochain_mem_singularCocycles (P.movedPoints S h) hω
  rw [key] at hc
  have e : (⟨P.transportCochain (P.movedPoints S h) ω,
      P.transportCochain_mem_singularCocycles (P.movedPoints S h) hω⟩ :
      singularCocyclesB ℤ X (Additive Circle) _) = ⟨gaugeCochain h ω, hc⟩ := Subtype.ext key
  exact ⟨hc, by rw [PrincipalBundleB.action, PrincipalBundleB.charNumber,
    P.charClass_eq_mk hω (P.movedPoints S h), e]⟩

/-- The cochain for a function of three arguments is the cochain of degree three for the
function on triples. -/
theorem charCochain_eq_transportCochain_three (ω : Γ → Γ → Γ → A) :
    P.charCochain S ω = P.transportCochain S fun g : Fin 3 → Γ => ω (g 0) (g 1) (g 2) :=
  rfl

end Value

section Example

open MulOpposite Simplicial CategoryTheory

/-- The trivial principal bundle over `X`: the product `X × Γ`, the group `Γ` being discrete and
acting by right multiplication on the second factor, with the first projection. -/
def productBundle (Γ : Type) [Group Γ] (X : Type) [TopologicalSpace X] : PrincipalBundleB Γ X :=
  @PrincipalBundleB.mk Γ _ X _ (X × Γ) (@instTopologicalSpaceProd X Γ _ ⊥)
    (IsQuotientCoveringMap.prodRightMulAction X Γ) Prod.fst
    (IsQuotientCoveringMap.fst_prodRightMulAction X Γ)

/-- The points `(x, 1)` of the trivial bundle form a continuous section. -/
theorem continuous_productBundle_one (Γ : Type) [Group Γ] (X : Type) [TopologicalSpace X] :
    Continuous fun x : X => (show (productBundle Γ X).TotalSpace from (x, (1 : Γ))) := by
  let _ : TopologicalSpace Γ := ⊥
  exact continuous_id.prodMk continuous_const

/-- A computed value.  On the trivial bundle over a space `X`, choose the point `(x, h x)` over
each `x`, for any function `h` from `X` to the group.  Then the cochain takes on a singular
simplex with vertices `x₀, x₁, x₂, x₃` the value
`ω ((h x₀)⁻¹ * h x₁) ((h x₁)⁻¹ * h x₂) ((h x₂)⁻¹ * h x₃)`. -/
theorem charCochain_productBundle {Γ : Type} [Group Γ] {X : Type} [TopologicalSpace X]
    {A : Type} (h : X → Γ) (ω : Γ → Γ → Γ → A) (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋3⦌) :
    (productBundle Γ X).charCochain (fun x => ⟨(x, h x), rfl⟩) ω s =
      Additive.ofMul (ω
        ((h (SingularSimplex.toMap s (stdSimplex.vertex 0)))⁻¹ *
          h (SingularSimplex.toMap s (stdSimplex.vertex 1)))
        ((h (SingularSimplex.toMap s (stdSimplex.vertex 1)))⁻¹ *
          h (SingularSimplex.toMap s (stdSimplex.vertex 2)))
        ((h (SingularSimplex.toMap s (stdSimplex.vertex 2)))⁻¹ *
          h (SingularSimplex.toMap s (stdSimplex.vertex 3)))) := by
  have hS : (fun x => ⟨(x, h x), rfl⟩ : ∀ x, (productBundle Γ X).proj ⁻¹' {x}) =
      fun x => ⟨op (h x) • (show (productBundle Γ X).TotalSpace from (x, (1 : Γ))),
        ((productBundle Γ X).isQuotientCoveringMap.map_smul _).trans rfl⟩ := by
    funext x
    exact Subtype.ext (Prod.ext rfl (one_mul (h x)).symm)
  rw [hS]
  exact (productBundle Γ X).charCochain_smul_of_continuous (fun x => ⟨(x, 1), rfl⟩)
    (continuous_productBundle_one Γ X) h ω s

/-- The same value on the identity simplex of the standard `3`-simplex: the cochain is `ω` of
the quotients of the values of `h` at successive vertices. -/
theorem charCochain_productBundle_stdSimplex {Γ : Type} [Group Γ] {A : Type}
    (h : stdSimplex ℝ (Fin 4) → Γ) (ω : Γ → Γ → Γ → A) :
    (productBundle Γ (stdSimplex ℝ (Fin 4))).charCochain (fun x => ⟨(x, h x), rfl⟩) ω
        (SingularSimplex.ofMap (ContinuousMap.id _)) =
      Additive.ofMul (ω ((h (stdSimplex.vertex 0))⁻¹ * h (stdSimplex.vertex 1))
        ((h (stdSimplex.vertex 1))⁻¹ * h (stdSimplex.vertex 2))
        ((h (stdSimplex.vertex 2))⁻¹ * h (stdSimplex.vertex 3))) := by
  rw [charCochain_productBundle, SingularSimplex.toMap_ofMap]
  rfl


open Classical in
/-- A non-zero value.  For the group with two elements, the cocycle `(a, b, c) ↦ a b c` (the
product in the integers modulo `2`, written multiplicatively) and the chosen points moved by the
function that is the non-trivial element exactly where the coordinates `1` and `3` add up to
`1`, hence at the vertices `1` and `3` and not at the vertices `0` and `2`, the cochain does not
vanish on the identity simplex of the standard `3`-simplex. -/
theorem charCochain_productBundle_ne_zero :
    (productBundle (Multiplicative (ZMod 2)) (stdSimplex ℝ (Fin 4))).charCochain
        (fun x => ⟨(x, Multiplicative.ofAdd (if x 1 + x 3 = 1 then 1 else 0)), rfl⟩)
        (fun a b c : Multiplicative (ZMod 2) =>
          Multiplicative.ofAdd (a.toAdd * b.toAdd * c.toAdd))
        (SingularSimplex.ofMap (ContinuousMap.id _)) ≠ 0 := by
  rw [charCochain_productBundle_stdSimplex]
  have v : ∀ i j : Fin 4, (stdSimplex.vertex (S := ℝ) i : Fin 4 → ℝ) j = if j = i then 1 else 0 :=
    fun i j => by simp [Pi.single_apply]
  have e0 : ¬ ((stdSimplex.vertex (S := ℝ) (0 : Fin 4) : Fin 4 → ℝ) 1 +
      (stdSimplex.vertex (S := ℝ) (0 : Fin 4) : Fin 4 → ℝ) 3 = 1) := by
    rw [v, v, if_neg (by decide), if_neg (by decide)]; norm_num
  have e1 : ((stdSimplex.vertex (S := ℝ) (1 : Fin 4) : Fin 4 → ℝ) 1 +
      (stdSimplex.vertex (S := ℝ) (1 : Fin 4) : Fin 4 → ℝ) 3 = 1) := by
    rw [v, v, if_pos rfl, if_neg (by decide)]; norm_num
  have e2 : ¬ ((stdSimplex.vertex (S := ℝ) (2 : Fin 4) : Fin 4 → ℝ) 1 +
      (stdSimplex.vertex (S := ℝ) (2 : Fin 4) : Fin 4 → ℝ) 3 = 1) := by
    rw [v, v, if_neg (by decide), if_neg (by decide)]; norm_num
  have e3 : ((stdSimplex.vertex (S := ℝ) (3 : Fin 4) : Fin 4 → ℝ) 1 +
      (stdSimplex.vertex (S := ℝ) (3 : Fin 4) : Fin 4 → ℝ) 3 = 1) := by
    rw [v, v, if_neg (by decide), if_pos rfl]; norm_num
  rw [if_neg e0, if_pos e1, if_neg e2, if_pos e3]
  decide


/-- A computed value in degree one.  On the trivial bundle over the standard `1`-simplex, with
the point `(x, h x)` chosen over each `x`, the cochain of a function `ω` of one group element
takes on the identity simplex the value `ω ((h x₀)⁻¹ * h x₁)` at the two vertices. -/
theorem transportCochain_productBundle_stdSimplex_one {Γ : Type} [Group Γ] {A : Type}
    (h : stdSimplex ℝ (Fin 2) → Γ) (ω : Γ → A) :
    (productBundle Γ (stdSimplex ℝ (Fin 2))).transportCochain (fun x => ⟨(x, h x), rfl⟩)
        (fun g : Fin 1 → Γ => ω (g 0)) (SingularSimplex.ofMap (ContinuousMap.id _)) =
      Additive.ofMul (ω ((h (stdSimplex.vertex 0))⁻¹ * h (stdSimplex.vertex 1))) := by
  have hS : (fun x => ⟨(x, h x), rfl⟩ :
      ∀ x, (productBundle Γ (stdSimplex ℝ (Fin 2))).proj ⁻¹' {x}) =
      fun x => ⟨op (h x) • (show (productBundle Γ (stdSimplex ℝ (Fin 2))).TotalSpace from
        (x, (1 : Γ))), ((productBundle Γ _).isQuotientCoveringMap.map_smul _).trans rfl⟩ := by
    funext x
    exact Subtype.ext (Prod.ext rfl (one_mul (h x)).symm)
  rw [hS, (productBundle Γ _).transportCochain_smul_of_continuous (fun x => ⟨(x, 1), rfl⟩)
    (continuous_productBundle_one Γ _) h, SingularSimplex.toMap_ofMap]
  rfl

end Example

section Class

universe u v w

open MulOpposite CategoryTheory AlgebraicTopology

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] {A : Type w} [CommGroup A]
  (P : PrincipalBundleB Γ X) {n : ℕ} {ω : (Fin n → Γ) → A}
  (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut A) ω)

include hω

/-- For a group cocycle of degree `n` the cochain relative to any choice of points in the
fibres is a singular cocycle, and the characteristic class is its class: all choices give one
class, and the value `0` set for functions without such a class is not reached. -/
theorem charClass_eq_class_transportCochain (S : ∀ x, P.proj ⁻¹' {x}) :
    ∃ h : P.transportCochain S ω ∈ singularCocyclesB ℤ X (Additive A) n,
      P.charClass ω = Submodule.Quotient.mk ⟨P.transportCochain S ω, h⟩ :=
  ⟨P.transportCochain_mem_singularCocycles S hω, P.charClass_eq_mk hω S⟩

/-- Isomorphic bundles have the same characteristic class. -/
theorem charClass_eq_of_iso {Q : PrincipalBundleB Γ X} (e : P ≅ Q) :
    P.charClass ω = Q.charClass ω :=
  charClass_eq_of_hom e.hom hω

/-- The class of a product of cocycles is the sum of the classes. -/
theorem charClass_mul_cocycle {ω' : (Fin n → Γ) → A}
    (hω' : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut A) ω') :
    P.charClass (ω * ω') = P.charClass ω + P.charClass ω' :=
  P.charClass_mul hω hω'

/-- The values of the class on triangulated spaces.  Let `T` be a triangulation of the base
with an orientation `o` of dimension `n`, and choose points of the bundle over the vertices.
The transports of the bundle along the edges, from the smaller vertex to the larger one, form a
flat colouring of `T`, and the class takes on the fundamental class of `o` the value
`∏_Δ ω (g₀₁, g₁₂, …) ^ ε(Δ)`, the product over the `n`-simplices `Δ` of the values of the cocycle
at the colours of the edges `01`, `12`, …, `(n-1)n` of `Δ`, raised to the signs of the
simplices. -/
theorem charClass_kronecker_fundamentalClass (T : TriangulationB X) (o : T.Orientation n)
    (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}) :
    Additive.toMul (singularCohomologyB.kronecker ℤ X (Additive A) n (P.charClass ω)
        (T.fundamentalClass o)) =
      ∏ s : T.Simplex n,
        ω (fun i => P.colouring T t (s.edge i.castSucc i.succ Fin.castSucc_lt_succ)) ^
          ((o.sign s : ℤˣ) : ℤ) :=
  P.toMul_kronecker_charClass_fundamentalClass T o hω t

/-- The class is natural.  If a continuous map `F` of the total spaces of two bundles commutes
with the group and covers a map `f` of the bases, so that the source bundle `Q` is the
pull-back of `P` along `f`, then the class of `Q` is the pull-back along `f` of the class of
`P`. -/
theorem charClass_pullback {Y : Type u} [TopologicalSpace Y] (Q : PrincipalBundleB Γ Y)
    (f : C(Y, X)) {F : Q.TotalSpace → P.TotalSpace} (hF : Continuous F)
    (hFΓ : ∀ (g : Γᵐᵒᵖ) (e : Q.TotalSpace), F (g • e) = g • F e)
    (hFp : ∀ e, P.proj (F e) = f (Q.proj e)) :
    Q.charClass ω = singularCohomologyB.map ℤ (Additive A) n f (P.charClass ω) :=
  charClass_eq_map P Q f hF hFΓ hFp hω

omit hω

/-- A bundle with a continuous section, that is a trivial bundle, has trivial characteristic
class in every positive degree. -/
theorem charClass_eq_zero_of_continuous_section {ω : (Fin (n + 1) → Γ) → A}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut A) ω) (S : ∀ x, P.proj ⁻¹' {x})
    (hS : Continuous fun x => (S x : P.TotalSpace)) : P.charClass ω = 0 :=
  P.charClass_eq_zero_of_continuous S hS hω

/-- The characteristic class for the trivial cocycle vanishes. -/
theorem charClass_trivial_cocycle : P.charClass (fun _ : Fin n → Γ => (1 : A)) = 0 :=
  P.charClass_one

/-- The class depends only on the cohomology class of the cocycle: for the coboundary of a
function of `n` group elements it vanishes. -/
theorem charClass_group_coboundary (β : (Fin n → Γ) → A) :
    P.charClass (groupCohomology.mulCoboundaryOf (1 : Γ →* MulAut A) β) = 0 :=
  P.charClass_mulCoboundaryOf β

/-- In degree three, for a `3`-cocycle given as a function of three arguments, the class is the
class of the cochain whose value on a singular `3`-simplex is the cocycle at the transports
along the edges `01`, `12`, `23`. -/
theorem charClass_eq_class_charCochain {ω : Γ → Γ → Γ → A}
    (hω : groupCohomology.IsMulCocycle₃B ω) (S : ∀ x, P.proj ⁻¹' {x}) :
    ∃ h : P.charCochain S ω ∈ singularCocyclesB ℤ X (Additive A) 3,
      P.charClass (fun g : Fin 3 → Γ => ω (g 0) (g 1) (g 2)) =
        Submodule.Quotient.mk ⟨P.charCochain S ω, h⟩ :=
  ⟨P.charCochain_mem_singularCocycles S hω, P.charClass_eq_mk_charCochain hω S⟩

/-- In dimension three the class takes on the fundamental class of an oriented triangulation
the value `∏_Δ ω (g₀₁, g₁₂, g₂₃) ^ ε(Δ)`, the product over the tetrahedra `Δ` of the values of
the cocycle at the colours of the edges `01`, `12`, `23` of `Δ`, raised to the signs of the
tetrahedra. -/
theorem charClass_kronecker_fundamentalClass_three {ω : Γ → Γ → Γ → A}
    (hω : groupCohomology.IsMulCocycle₃B ω) (T : TriangulationB X) (o : T.Orientation 3)
    (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}) :
    Additive.toMul (singularCohomologyB.kronecker ℤ X (Additive A) 3
        (P.charClass fun g : Fin 3 → Γ => ω (g 0) (g 1) (g 2)) (T.fundamentalClass o)) =
      ∏ s : T.Simplex 3,
        ω (P.colouring T t (s.edge 0 1 (by decide))) (P.colouring T t (s.edge 1 2 (by decide)))
          (P.colouring T t (s.edge 2 3 (by decide))) ^ ((o.sign s : ℤˣ) : ℤ) :=
  P.toMul_kronecker_charClass_fundamentalClass₃ T o hω t

/-- In degree three the class vanishes for the coboundary of a function `ψ` of two group
elements, `(a, b, c) ↦ ψ (b, c) ψ (a b, c)⁻¹ ψ (a, b c) ψ (a, b)⁻¹`. -/
theorem charClass_group_coboundary_three (ψ : Γ → Γ → A) :
    P.charClass (fun g : Fin 3 → Γ =>
      ψ (g 1) (g 2) * (ψ (g 0 * g 1) (g 2))⁻¹ * ψ (g 0) (g 1 * g 2) * (ψ (g 0) (g 1))⁻¹) = 0 :=
  P.charClass_coboundary ψ

end Class

section Lens

open AlgebraicTopology

/-- A bundle with a non-trivial class.  Over the lens space `L(3,1)`, triangulated with `12`
vertices and `54` tetrahedra, there is a principal bundle with the cyclic group of order three
whose class for the cocycle `ω (a, b, c) = ζ ^ (a * ⌊(b + c) / 3⌋)`, with `ζ = e^{2πi/3}` and
`b`, `c` represented by `0, 1, 2`, takes the value `ζ` on the fundamental class. -/
theorem exists_kronecker_charClass_eq_exp :
    ∃ P : PrincipalBundleB (Multiplicative (ZMod 3)) LensThreeOne.complex.stdRealization,
      ((Additive.toMul (singularCohomologyB.kronecker ℤ LensThreeOne.complex.stdRealization
        (Additive Circle) 3
        (P.charClass fun g : Fin 3 → Multiplicative (ZMod 3) =>
          LensThreeOne.cocycle (g 0) (g 1) (g 2))
        (LensThreeOne.triangulation.fundamentalClass LensThreeOne.orientation)) : Circle) : ℂ) =
        Complex.exp (2 * Real.pi * Complex.I / 3) := by
  obtain ⟨P, h⟩ := LensThreeOne.exists_toMul_kronecker_charClass_eq
  exact ⟨P, by rw [h, LensThreeOne.coe_toCircle_one]⟩

/-- The characteristic class of a bundle need not vanish: that of the bundle over the lens
space above is not zero. -/
theorem exists_charClass_ne_zero :
    ∃ P : PrincipalBundleB (Multiplicative (ZMod 3)) LensThreeOne.complex.stdRealization,
      P.charClass (fun g : Fin 3 → Multiplicative (ZMod 3) =>
        LensThreeOne.cocycle (g 0) (g 1) (g 2)) ≠ 0 := by
  obtain ⟨P, h⟩ := LensThreeOne.exists_toMul_kronecker_charClass_eq
  refine ⟨P, fun h0 => LensThreeOne.toCircle_one_ne_one ?_⟩
  rw [← h, h0, map_zero]
  rfl

end Lens

end PrincipalBundleB

universe u v

open CategoryTheory AlgebraicTopology MulOpposite

section CharNumber

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] {n : ℕ}

/-- The value of the class of a bundle is additive in the homology class: a sum of classes gives
the product of the phases. -/
theorem charNumber_add (P : PrincipalBundleB Γ X) (ω : (Fin n → Γ) → Circle)
    (μ ν : singularHomology ℤ n X) :
    P.charNumber ω (μ + ν) = P.charNumber ω μ * P.charNumber ω ν :=
  congrArg Additive.toMul
    ((singularCohomologyB.kronecker ℤ X (Additive Circle) n (P.charClass ω)).map_add μ ν)

/-- The value of the class of a bundle on the zero class is `1`. -/
theorem charNumber_zero (P : PrincipalBundleB Γ X) (ω : (Fin n → Γ) → Circle) :
    P.charNumber ω (0 : singularHomology ℤ n X) = 1 :=
  congrArg Additive.toMul
    (singularCohomologyB.kronecker ℤ X (Additive Circle) n (P.charClass ω)).map_zero

/-- The value of the class of a bundle on the opposite homology class is the inverse. -/
theorem charNumber_neg (P : PrincipalBundleB Γ X) (ω : (Fin n → Γ) → Circle)
    (μ : singularHomology ℤ n X) : P.charNumber ω (-μ) = (P.charNumber ω μ)⁻¹ :=
  congrArg Additive.toMul
    ((singularCohomologyB.kronecker ℤ X (Additive Circle) n (P.charClass ω)).map_neg μ)

/-- A bundle moved along a homeomorphism of the base has, on the image of a homology class, the
value of the bundle on the class. -/
theorem charNumber_mapHomeomorph {Y : Type u} [TopologicalSpace Y] (φ : X ≃ₜ Y)
    (P : PrincipalBundleB Γ X) {ω : (Fin n → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω)
    (μ : singularHomology ℤ n X) :
    (P.mapHomeomorph φ).charNumber ω
        ((((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom (φ : C(X, Y)))).hom μ) =
      P.charNumber ω μ :=
  congrArg Additive.toMul (PrincipalBundleB.kronecker_charClass_mapHomeomorph φ P hω μ)

/-- The value of the class of a disjoint union of bundles, on the sum of the images of a class
of each part, is the product of the values of the two bundles. -/
theorem charNumber_sum {Y : Type u} [TopologicalSpace Y] (P : PrincipalBundleB Γ X)
    (Q : PrincipalBundleB Γ Y) {ω : (Fin n → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω)
    (μ : singularHomology ℤ n X) (ν : singularHomology ℤ n Y) :
    (P.sum Q).charNumber ω
        ((((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
            (TopCat.ofHom (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))).hom μ +
          (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
            (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))).hom ν) =
      P.charNumber ω μ * Q.charNumber ω ν :=
  congrArg Additive.toMul (PrincipalBundleB.kronecker_charClass_sum P Q hω μ ν)

/-- The value of the class is natural.  If a continuous map `F` of the total spaces of two
bundles commutes with the group and covers a map `f` of the bases, so that the source bundle
`Q` is the pull-back of `P` along `f`, then the value of `Q` on a class `ν` is the value of `P`
on the image of `ν` under `f`. -/
theorem charNumber_pullback {Y : Type u} [TopologicalSpace Y] (P : PrincipalBundleB Γ X)
    (Q : PrincipalBundleB Γ Y) (f : C(Y, X)) {F : Q.TotalSpace → P.TotalSpace}
    (hF : Continuous F) (hFΓ : ∀ (g : Γᵐᵒᵖ) (e : Q.TotalSpace), F (g • e) = g • F e)
    (hFp : ∀ e, P.proj (F e) = f (Q.proj e)) {ω : (Fin n → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω)
    (ν : singularHomology ℤ n Y) :
    Q.charNumber ω ν =
      P.charNumber ω ((((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)).hom ν) := by
  have h := PrincipalBundleB.charClass_eq_map P Q f hF hFΓ hFp hω
  change Additive.toMul (singularCohomologyB.kronecker ℤ Y (Additive Circle) n
      (Q.charClass ω) ν) = Additive.toMul (singularCohomologyB.kronecker ℤ X (Additive Circle) n
      (P.charClass ω) _)
  rw [h]
  exact congrArg Additive.toMul (singularCohomologyB.kronecker_map _ _ _ _)

end CharNumber

section Action

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] {T : TriangulationB X} {n : ℕ}

/-- In a positive dimension the action of a bundle is `1` when points can be chosen in its
fibres so that the transport along every path is trivial: the cochain is then constant, and a
constant cocycle of positive degree is a coboundary. -/
theorem action_eq_one_of_transport_eq_one (P : PrincipalBundleB Γ X)
    {ω : (Fin (n + 1) → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω) (o : T.Orientation (n + 1))
    (S : ∀ x, P.proj ⁻¹' {x}) (hS : ∀ (x y : X) (γ : Path x y), P.transport S γ = 1) :
    P.action ω hω o = 1 := by
  have h0 : P.transportCochain S ω = fun _ => Additive.ofMul (ω fun _ => 1) := by
    funext s
    simp only [PrincipalBundleB.transportCochain, hS]
  have hc := P.transportCochain_mem_singularCocycles S hω
  have hb : P.transportCochain S ω ∈ singularCoboundariesB ℤ X (Additive Circle) (n + 1) := by
    rw [h0] at hc ⊢
    exact const_mem_singularCoboundaries X (Additive Circle) n _ hc
  rw [PrincipalBundleB.action, PrincipalBundleB.charNumber, P.charClass_eq_mk hω S,
    singularCohomologyB.mk_eq_zero_iff.2 hb, map_zero]
  rfl

/-- The action does not depend on the points chosen in the fibres: for every choice `S` it is
the value, on the fundamental class of the oriented triangulation, of the class of the cocycle
that takes a singular simplex to the cocycle `ω` at the transports of `S` along its edges `01`,
`12`, …, `(n-1)n`. -/
theorem action_eq_toMul_kronecker_mk (P : PrincipalBundleB Γ X) {ω : (Fin n → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω) (S : ∀ x, P.proj ⁻¹' {x})
    (o : T.Orientation n) :
    P.action ω hω o =
      Additive.toMul (singularCohomologyB.kronecker ℤ X (Additive Circle) n
        (Submodule.Quotient.mk
          ⟨P.transportCochain S ω, P.transportCochain_mem_singularCocycles S hω⟩)
        (T.fundamentalClass o)) := by
  rw [PrincipalBundleB.action, PrincipalBundleB.charNumber, P.charClass_eq_mk hω S]

/-- The action depends on the triangulation and its orientation only through the fundamental
class: two oriented triangulations of a space with the same fundamental class give every bundle
the same action. -/
theorem action_eq_of_fundamentalClass_eq (P : PrincipalBundleB Γ X) {ω : (Fin n → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω) {T' : TriangulationB X}
    (o : T.Orientation n) (o' : T'.Orientation n)
    (h : T.fundamentalClass o = T'.fundamentalClass o') :
    P.action ω hω o = P.action ω hω o' := by
  rw [PrincipalBundleB.action, PrincipalBundleB.action, h]

/-- For the trivial cocycle the action of every bundle is `1`. -/
theorem action_one (P : PrincipalBundleB Γ X) (o : T.Orientation n) :
    P.action (fun _ : Fin n → Γ => (1 : Circle)) (groupCohomology.isMulCocycleOf_const_one 1 n)
      o = 1 := by
  rw [PrincipalBundleB.action, PrincipalBundleB.charNumber, P.charClass_one, map_zero]
  rfl

/-- The action is multiplicative in the cocycle. -/
theorem action_mul (P : PrincipalBundleB Γ X) {ω ω' : (Fin n → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω)
    (hω' : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω') (o : T.Orientation n) :
    P.action (ω * ω') (hω.mul hω') o = P.action ω hω o * P.action ω' hω' o := by
  rw [PrincipalBundleB.action, PrincipalBundleB.action, PrincipalBundleB.action,
    PrincipalBundleB.charNumber, PrincipalBundleB.charNumber, PrincipalBundleB.charNumber,
    P.charClass_mul hω hω', map_add]
  rfl

/-- The action for the coboundary of a function `β` of `n` group elements is `1`: together with
multiplicativity, the action depends only on the cohomology class of the cocycle. -/
theorem action_coboundary (P : PrincipalBundleB Γ X) (β : (Fin n → Γ) → Circle)
    (hβ : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle)
      (groupCohomology.mulCoboundaryOf (1 : Γ →* MulAut Circle) β))
    (o : T.Orientation (n + 1)) :
    P.action (groupCohomology.mulCoboundaryOf (1 : Γ →* MulAut Circle) β) hβ o = 1 := by
  rw [PrincipalBundleB.action, PrincipalBundleB.charNumber, P.charClass_mulCoboundaryOf β,
    map_zero]
  rfl

/-- Cohomologous cocycles give the same action: the action does not change when the cocycle is
multiplied by the coboundary of a function `β` of `n` group elements. -/
theorem action_eq_of_cohomologous (P : PrincipalBundleB Γ X) {ω ω' : (Fin (n + 1) → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω)
    (hω' : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω')
    (β : (Fin n → Γ) → Circle)
    (h : ω' = ω * groupCohomology.mulCoboundaryOf (1 : Γ →* MulAut Circle) β)
    (o : T.Orientation (n + 1)) : P.action ω' hω' o = P.action ω hω o := by
  subst h
  have hβ : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle)
      (groupCohomology.mulCoboundaryOf (1 : Γ →* MulAut Circle) β) := by
    have h1 := hω.inv.mul hω'
    rwa [inv_mul_cancel_left] at h1
  rw [action_mul P hω hβ, action_coboundary, mul_one]

/-- In dimension three the action for the coboundary of a function `β` of two group elements,
`(a, b, c) ↦ β (b, c) β (a b, c)⁻¹ β (a, b c) β (a, b)⁻¹`, is `1`. -/
theorem action_coboundary_three (P : PrincipalBundleB Γ X) (β : Γ → Γ → Circle)
    (o : T.Orientation 3) :
    P.action (fun g : Fin 3 → Γ =>
        β (g 1) (g 2) * (β (g 0 * g 1) (g 2))⁻¹ * β (g 0) (g 1 * g 2) * (β (g 0) (g 1))⁻¹)
      (PrincipalBundleB.isMulCocycle₃_coboundary β).isMulCocycleOf o = 1 := by
  rw [PrincipalBundleB.action, PrincipalBundleB.charNumber, P.charClass_coboundary β, map_zero]
  rfl

/-- Reversing the orientation inverts the action: for the orientation with the opposite signs
the action is the inverse. -/
theorem action_eq_inv_of_sign_eq_neg (P : PrincipalBundleB Γ X) {ω : (Fin n → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω) {o o' : T.Orientation n}
    (h : ∀ s, o'.sign s = -o.sign s) :
    P.action ω hω o' = (P.action ω hω o)⁻¹ := by
  rw [PrincipalBundleB.action, PrincipalBundleB.action,
    TriangulationB.fundamentalClass_eq_neg_of_sign_eq_neg h, charNumber_neg]

/-- Reversing the orientation replaces the action by its complex conjugate. -/
theorem coe_action_eq_conj_of_sign_eq_neg (P : PrincipalBundleB Γ X)
    {ω : (Fin n → Γ) → Circle} (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω)
    {o o' : T.Orientation n} (h : ∀ s, o'.sign s = -o.sign s) :
    (P.action ω hω o' : ℂ) = (starRingEnd ℂ) (P.action ω hω o : ℂ) := by
  rw [action_eq_inv_of_sign_eq_neg P hω h, Circle.coe_inv_eq_conj]

/-- Isomorphic bundles have the same action. -/
theorem action_eq_of_iso {P Q : PrincipalBundleB Γ X} (e : P ≅ Q) {ω : (Fin n → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω) (o : T.Orientation n) :
    P.action ω hω o = Q.action ω hω o := by
  rw [PrincipalBundleB.action, PrincipalBundleB.action, PrincipalBundleB.charNumber,
    PrincipalBundleB.charNumber, PrincipalBundleB.charClass_eq_of_hom e.hom hω]

/-- Over a simply connected space the action of every bundle is `1`, for every cocycle of
positive degree. -/
theorem action_of_simplyConnectedSpace [SimplyConnectedSpace X] (P : PrincipalBundleB Γ X)
    {ω : (Fin (n + 1) → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω)
    (o : T.Orientation (n + 1)) : P.action ω hω o = 1 := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨e₀, he₀⟩ := P.isQuotientCoveringMap.surjective x₀
  let e : P.proj ⁻¹' {x₀} := ⟨e₀, he₀⟩
  refine action_eq_one_of_transport_eq_one P hω o
    (fun x => P.isQuotientCoveringMap.isCoveringMap.monodromy
      (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x)) e) fun x y γ => ?_
  rw [PrincipalBundleB.transport_eq_iff, op_one, one_smul,
    ← IsCoveringMap.monodromy_trans_apply]
  congr 2
  exact Quotient.sound (SimplyConnectedSpace.paths_homotopic _ _)

/-- Over the empty space the action is `1`: the empty manifold has action zero. -/
theorem action_of_isEmpty [IsEmpty X] (P : PrincipalBundleB Γ X)
    {ω : (Fin (n + 1) → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω)
    (o : T.Orientation (n + 1)) : P.action ω hω o = 1 :=
  action_eq_one_of_transport_eq_one P hω o (fun x => isEmptyElim x) fun x => isEmptyElim x

/-- The action is the product, over the `n`-simplices of the oriented triangulation, of the
values of the cocycle at the colours of the edges `01`, `12`, …, `(n-1)n`, raised to the signs
of the simplices, for the flat colouring that the bundle has once points are chosen over the
vertices. -/
theorem action_eq_prod (o : T.Orientation n) (P : PrincipalBundleB Γ X)
    {ω : (Fin n → Γ) → Circle} (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω)
    (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}) :
    P.action ω hω o =
      ∏ s : T.Simplex n,
        ω (fun i => P.colouring T t (s.edge i.castSucc i.succ Fin.castSucc_lt_succ)) ^
          ((o.sign s : ℤˣ) : ℤ) :=
  PrincipalBundleB.toMul_kronecker_charClass_fundamentalClass T o P hω t

/-- In dimension three, for a `3`-cocycle given as a function of three arguments, the action is
the product over the tetrahedra of the oriented triangulation of the values of the cocycle at
the colours of the edges `01`, `12`, `23`, raised to the signs of the tetrahedra. -/
theorem action_eq_prod_three (o : T.Orientation 3) (P : PrincipalBundleB Γ X)
    {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω)
    (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}) :
    P.action (fun g : Fin 3 → Γ => ω (g 0) (g 1) (g 2)) hω.isMulCocycleOf o =
      ∏ s : T.Simplex 3,
        ω (P.colouring T t (s.edge 0 1 (by decide))) (P.colouring T t (s.edge 1 2 (by decide)))
          (P.colouring T t (s.edge 2 3 (by decide))) ^ ((o.sign s : ℤˣ) : ℤ) :=
  PrincipalBundleB.toMul_kronecker_charClass_fundamentalClass₃ T o P hω t

/-- The action is natural under homeomorphisms that preserve the orientation: a bundle moved
along a homeomorphism of the base that carries the fundamental class of one oriented
triangulation to that of another has the same action. -/
theorem action_mapHomeomorph {Y : Type u} [TopologicalSpace Y] (φ : X ≃ₜ Y)
    (P : PrincipalBundleB Γ X) {ω : (Fin n → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω)
    (o : T.Orientation n) {T' : TriangulationB Y} (o' : T'.Orientation n)
    (h : (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom (φ : C(X, Y)))).hom
        (T.fundamentalClass o) = T'.fundamentalClass o') :
    (P.mapHomeomorph φ).action ω hω o' = P.action ω hω o := by
  rw [PrincipalBundleB.action, PrincipalBundleB.action, ← h, charNumber_mapHomeomorph φ P hω]

/-- A bundle with a non-trivial action: over the triangulated lens space there is a principal
bundle with the cyclic group of order three whose action, for the cocycle of that group, is the
third root of unity `exp (2 * π * I / 3)`. -/
theorem exists_action_eq_toCircle_one :
    ∃ P : PrincipalBundleB (Multiplicative (ZMod 3)) LensThreeOne.complex.stdRealization,
      P.action (fun g : Fin 3 → Multiplicative (ZMod 3) => LensThreeOne.cocycle (g 0) (g 1) (g 2))
        LensThreeOne.isMulCocycle₃_cocycle.isMulCocycleOf
        LensThreeOne.orientation = ZMod.toCircle (1 : ZMod 3) :=
  LensThreeOne.exists_toMul_kronecker_charClass_eq

/-- A bundle with a continuous section, that is a trivial bundle, has action `1` in every
positive dimension. -/
theorem action_eq_one_of_continuous_section (P : PrincipalBundleB Γ X)
    (S : ∀ x, P.proj ⁻¹' {x}) (hS : Continuous fun x => (S x : P.TotalSpace))
    {ω : (Fin (n + 1) → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω)
    (o : T.Orientation (n + 1)) : P.action ω hω o = 1 :=
  action_eq_one_of_transport_eq_one P hω o S fun _ _ γ =>
    P.transport_eq_one_of_continuous S hS γ

/-- The action is natural.  If a continuous map `F` of the total spaces of two bundles commutes
with the group and covers a map `f` of the bases, so that the source bundle `Q` is the
pull-back of `P` along `f`, and if `f` carries the fundamental class of an oriented
triangulation of its source to that of its target, a map of degree one, then `Q` and `P` have
the same action. -/
theorem action_pullback {Y : Type u} [TopologicalSpace Y] (P : PrincipalBundleB Γ X)
    (Q : PrincipalBundleB Γ Y) (f : C(Y, X)) {F : Q.TotalSpace → P.TotalSpace}
    (hF : Continuous F) (hFΓ : ∀ (g : Γᵐᵒᵖ) (e : Q.TotalSpace), F (g • e) = g • F e)
    (hFp : ∀ e, P.proj (F e) = f (Q.proj e)) {ω : (Fin n → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω) (o : T.Orientation n)
    {T' : TriangulationB Y} (o' : T'.Orientation n)
    (h : (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)).hom (T'.fundamentalClass o') =
        T.fundamentalClass o) :
    Q.action ω hω o' = P.action ω hω o := by
  rw [PrincipalBundleB.action, PrincipalBundleB.action, ← h,
    charNumber_pullback P Q f hF hFΓ hFp hω]

/-- The action is multiplicative under disjoint unions: when the fundamental class of an
oriented triangulation of a disjoint union is the sum of the images of the fundamental classes
of oriented triangulations of the two parts, the action of a disjoint union of bundles is the
product of the actions of the two bundles. -/
theorem action_sum {Y : Type u} [TopologicalSpace Y] (P : PrincipalBundleB Γ X)
    (Q : PrincipalBundleB Γ Y) {ω : (Fin n → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω)
    (o : T.Orientation n) {T' : TriangulationB Y} (o' : T'.Orientation n)
    {T'' : TriangulationB (X ⊕ Y)} (o'' : T''.Orientation n)
    (h : T''.fundamentalClass o'' =
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
          (TopCat.ofHom (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))).hom (T.fundamentalClass o) +
        (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
          (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))).hom
            (T'.fundamentalClass o')) :
    (P.sum Q).action ω hω o'' = P.action ω hω o * Q.action ω hω o' := by
  rw [PrincipalBundleB.action, h, charNumber_sum P Q hω]
  rfl

/-- The opposite orientation, with all signs reversed, inverts the action. -/
theorem action_neg (P : PrincipalBundleB Γ X) {ω : (Fin n → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω) (o : T.Orientation n) :
    P.action ω hω o.neg = (P.action ω hω o)⁻¹ :=
  action_eq_inv_of_sign_eq_neg P hω fun _ => rfl

/-- A homeomorphism from `X` onto `Y` moves an oriented triangulation of `X` to an oriented
triangulation of `Y`, with the same simplicial complex and the same signs; the bundle moved
along the homeomorphism has the same action there. -/
theorem action_orientation_mapHomeomorph {Y : Type u} [TopologicalSpace Y] (φ : X ≃ₜ Y)
    (P : PrincipalBundleB Γ X) {ω : (Fin n → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω) (o : T.Orientation n) :
    (P.mapHomeomorph φ).action ω hω (o.mapHomeomorph φ) = P.action ω hω o :=
  action_mapHomeomorph φ P hω o _ (T.fundamentalClass_mapHomeomorph o φ).symm

/-- On the disjoint union of two oriented triangulations, which triangulates the disjoint union
of the two spaces, the action of a disjoint union of bundles is the product of the actions of
the two bundles. -/
theorem action_orientation_sum {Y : Type u} [TopologicalSpace Y] (P : PrincipalBundleB Γ X)
    (Q : PrincipalBundleB Γ Y) {ω : (Fin n → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω)
    (o : T.Orientation n) {T' : TriangulationB Y} (o' : T'.Orientation n) :
    (P.sum Q).action ω hω (o.sum o') = P.action ω hω o * Q.action ω hω o' :=
  action_sum P Q hω o o' _ (TriangulationB.fundamentalClass_sum o o')

end Action

section ActionLens

/-- The action is not always `1`, and its sign convention matters: the action of the bundle
over the lens space above, `exp (2 * π * I / 3)`, is neither `1` nor its own inverse. -/
theorem exists_action_ne_one_and_ne_inv :
    ∃ P : PrincipalBundleB (Multiplicative (ZMod 3)) LensThreeOne.complex.stdRealization,
      P.action (fun g : Fin 3 → Multiplicative (ZMod 3) => LensThreeOne.cocycle (g 0) (g 1) (g 2))
          LensThreeOne.isMulCocycle₃_cocycle.isMulCocycleOf LensThreeOne.orientation ≠ 1 ∧
        P.action (fun g : Fin 3 → Multiplicative (ZMod 3) =>
            LensThreeOne.cocycle (g 0) (g 1) (g 2))
            LensThreeOne.isMulCocycle₃_cocycle.isMulCocycleOf LensThreeOne.orientation ≠
          (P.action (fun g : Fin 3 → Multiplicative (ZMod 3) =>
            LensThreeOne.cocycle (g 0) (g 1) (g 2))
            LensThreeOne.isMulCocycle₃_cocycle.isMulCocycleOf LensThreeOne.orientation)⁻¹ := by
  obtain ⟨P, h⟩ := exists_action_eq_toCircle_one
  exact ⟨P, by rw [h]; exact LensThreeOne.toCircle_one_ne_one,
    by rw [h]; exact LensThreeOne.toCircle_one_ne_inv⟩

/-- The value of the action on a triangulated lens space in closed form.  The function
`ω (a, b, c) = ζ ^ (a * ⌊(b + c) / 3⌋)` on the cyclic group of order three, with
`ζ = exp (2 * π * I / 3)` and `b`, `c` taken in `{0, 1, 2}`, is a cocycle of degree three, and
over the lens space `L(3,1)`, triangulated with `12` vertices and `54` tetrahedra and oriented,
there is a principal bundle whose action for this cocycle is the complex number
`exp (2 * π * I / 3)`. -/
theorem exists_coe_action_eq_exp :
    ∃ hω : groupCohomology.IsMulCocycleOf (1 : Multiplicative (ZMod 3) →* MulAut Circle)
        (fun g : Fin 3 → Multiplicative (ZMod 3) => LensThreeOne.cocycle (g 0) (g 1) (g 2)),
      (∀ a b c : ZMod 3,
        LensThreeOne.cocycle (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)
            (Multiplicative.ofAdd c) =
          ZMod.toCircle (a * (((b.val + c.val) / 3 : ℕ) : ZMod 3))) ∧
      ∃ P : PrincipalBundleB (Multiplicative (ZMod 3)) LensThreeOne.complex.stdRealization,
        ((P.action (fun g : Fin 3 → Multiplicative (ZMod 3) =>
            LensThreeOne.cocycle (g 0) (g 1) (g 2)) hω LensThreeOne.orientation : Circle) : ℂ) =
          Complex.exp (2 * Real.pi * Complex.I / 3) := by
  refine ⟨LensThreeOne.isMulCocycle₃_cocycle.isMulCocycleOf, fun a b c => rfl, ?_⟩
  obtain ⟨P, h⟩ := exists_action_eq_toCircle_one
  exact ⟨P, by rw [h, LensThreeOne.coe_toCircle_one]⟩

end ActionLens

section LowDimension

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] {T : TriangulationB X}

/-- Dimension zero.  A cocycle of degree `0` for constant coefficients is an element `c` of the
circle, and the action of every bundle is the product of the factors `c ^ ε` over the vertices
with their signs `ε`. -/
theorem action_zero_eq_prod (P : PrincipalBundleB Γ X) (c : Circle) (o : T.Orientation 0) :
    P.action (fun _ : Fin 0 → Γ => c) (groupCohomology.isMulCocycleOf_one_degree_zero _) o =
      ∏ s : T.Simplex 0, c ^ ((o.sign s : ℤˣ) : ℤ) :=
  P.action_zero _ o

/-- Over a point with the sign `1` the action of a bundle for the constant `c` is `c`, and with
the sign `-1` it is `c⁻¹`: in dimension zero the action of a trivial bundle need not be `1`. -/
theorem action_point (P : PrincipalBundleB Γ PUnit.{u + 1}) (c : Circle) :
    P.action (fun _ : Fin 0 → Γ => c) (groupCohomology.isMulCocycleOf_one_degree_zero _)
        (TriangulationB.Orientation.ofSign TriangulationB.punit.{u} fun _ => 1) = c ∧
      P.action (fun _ : Fin 0 → Γ => c) (groupCohomology.isMulCocycleOf_one_degree_zero _)
        (TriangulationB.Orientation.ofSign TriangulationB.punit.{u} fun _ => -1) = c⁻¹ := by
  refine ⟨(P.action_punit c 1).trans ?_, (P.action_punit c (-1)).trans ?_⟩
  · simp
  · simp

/-- Dimension one.  A homomorphism `χ` from the group to the circle is a cocycle of degree `1`,
and the action of a bundle is the product over the edges of the oriented triangulation of the
values of `χ` at the transports along the edges, raised to the signs of the edges. -/
theorem action_one_eq_prod (P : PrincipalBundleB Γ X) (χ : Γ →* Circle) (o : T.Orientation 1)
    (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}) :
    P.action (fun x : Fin 1 → Γ => χ (x 0)) (groupCohomology.isMulCocycleOf_monoidHom χ) o =
      ∏ s : T.Simplex 1,
        χ (P.colouring T t (s.edge 0 1 (by decide))) ^ ((o.sign s : ℤˣ) : ℤ) :=
  P.action_monoidHom χ o t

/-- A bundle over the circle with a non-trivial action.  On the sphere `S¹`, triangulated by the
boundary of a triangle and oriented, every value `χ g` of a homomorphism `χ` from a finite
group to the circle is the action of a bundle. -/
theorem exists_action_circle_eq [Finite Γ] (χ : Γ →* Circle) (g : Γ) :
    ∃ P : PrincipalBundleB Γ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      P.action (fun x : Fin 1 → Γ => χ (x 0)) (groupCohomology.isMulCocycleOf_monoidHom χ)
        (Manifold.sphereTriangulationOrientation 1) = χ g := by
  obtain ⟨P, h⟩ := PrincipalBundleB.exists_action_simplexBoundary_eq χ g
  exact ⟨P.mapHomeomorph (Manifold.simplexBoundaryHomeomorphSphere 1),
    (action_orientation_mapHomeomorph _ P _ _).trans h⟩

/-- On the circle `S¹` with its standard orientation, of which the chain of the triangulation
by the boundary of a triangle is a fundamental cycle, there is a bundle with the cyclic group
of order three whose action, for the homomorphism `a ↦ exp (2 * π * I * a / 3)`, is
`exp (2 * π * I / 3)`, a number that is neither `1` nor its own inverse. -/
theorem exists_action_circle_eq_exp :
    Manifold.IsFundamentalCycle (Manifold.sphereOrientation 1)
        (∑ s : (Manifold.sphereTriangulation 1).Simplex 1,
          Finsupp.single s.toSSet (((Manifold.sphereTriangulationOrientation 1).sign s : ℤˣ) : ℤ)) ∧
      ∃ P : PrincipalBundleB (Multiplicative (ZMod 3))
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
        ((P.action (fun x : Fin 1 → Multiplicative (ZMod 3) =>
            (ZMod.toCircle (N := 3)).toMonoidHom (x 0))
          (groupCohomology.isMulCocycleOf_monoidHom _)
          (Manifold.sphereTriangulationOrientation 1) : Circle) : ℂ) =
          Complex.exp (2 * Real.pi * Complex.I / 3) := by
  refine ⟨Manifold.isFundamentalCycle_sphereTriangulation 1, ?_⟩
  obtain ⟨P, h⟩ := exists_action_circle_eq (ZMod.toCircle (N := 3)).toMonoidHom
    (Multiplicative.ofAdd 1)
  refine ⟨P, ?_⟩
  rw [h]
  exact LensThreeOne.coe_toCircle_one

end LowDimension

section ClosedManifold

open AlgebraicTopology
open scoped Manifold

variable {Γ : Type v} [Group Γ] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  [CompactSpace M] [BoundarylessManifold I M] {n : ℕ}

/-- **The action on a closed oriented manifold.**  Let the chain `∑ sign Δ • Δ` of the
oriented triangulation of dimension `n` be a fundamental cycle of the closed manifold `M` with
the orientation `oM`.  Then the action of a bundle `P` is `⟨P^*ω, [M]⟩`, computed on any
fundamental cycle `z` of the manifold: the value on `z` of the cochain that takes a singular
simplex to `ω` at the transports of `P` along its edges `01`, `12`, …, `(n-1)n`.  The
triangulation does not enter the right-hand side. -/
theorem action_eq_toMul_linearCombination_of_isFundamentalCycle (oM : Manifold.Orientation I M)
    {T : TriangulationB M} (o : T.Orientation n)
    (h : Manifold.IsFundamentalCycle oM
      (∑ s : T.Simplex n, Finsupp.single s.toSSet ((o.sign s : ℤˣ) : ℤ)))
    (P : PrincipalBundleB Γ M) {ω : (Fin n → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω)
    (S : ∀ x, P.proj ⁻¹' {x}) (z : singularChain M n)
    (hz : Manifold.IsFundamentalCycle oM z) :
    P.action ω hω o =
      Additive.toMul (Finsupp.linearCombination ℤ (P.transportCochain S ω) z) := by
  rw [action_eq_toMul_kronecker_mk P hω S o]
  exact congrArg Additive.toMul
    (TriangulationB.kronecker_mk_fundamentalClass_of_isFundamentalCycle_singularChain h hz
      ⟨P.transportCochain S ω, P.transportCochain_mem_singularCocycles S hω⟩)

/-- The action of a bundle over a closed oriented manifold does not depend on the
triangulation: two oriented triangulations whose chains are fundamental cycles of the manifold
for the same orientation give every bundle the same action. -/
theorem action_eq_of_isFundamentalCycle (oM : Manifold.Orientation I M)
    {T T' : TriangulationB M} (o : T.Orientation n) (o' : T'.Orientation n)
    (h : Manifold.IsFundamentalCycle oM
      (∑ s : T.Simplex n, Finsupp.single s.toSSet ((o.sign s : ℤˣ) : ℤ)))
    (h' : Manifold.IsFundamentalCycle oM
      (∑ s : T'.Simplex n, Finsupp.single s.toSSet ((o'.sign s : ℤˣ) : ℤ)))
    (P : PrincipalBundleB Γ M) {ω : (Fin n → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω) :
    P.action ω hω o = P.action ω hω o' :=
  action_eq_of_fundamentalClass_eq P hω o o'
    (TriangulationB.fundamentalClass_eq_of_isFundamentalCycle_singularChain h h')

/-- The sphere `Sⁿ`, `n ≥ 2`, the unit sphere of `ℝⁿ⁺¹` with its standard orientation, has an
oriented triangulation whose chain is a fundamental cycle, and on every oriented triangulation
of it every bundle has the action `1`, for every cocycle of degree `n`: the sphere is simply
connected. -/
theorem action_sphere (m : ℕ) :
    (∃ (T : TriangulationB (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2 + 1))) 1))
      (o : T.Orientation (m + 2)), Manifold.IsFundamentalCycle (Manifold.sphereOrientation (m + 2))
        (∑ s : T.Simplex (m + 2), Finsupp.single s.toSSet ((o.sign s : ℤˣ) : ℤ))) ∧
      ∀ (T : TriangulationB (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2 + 1))) 1))
        (o : T.Orientation (m + 2))
        (P : PrincipalBundleB Γ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2 + 1))) 1))
        (ω : (Fin (m + 2) → Γ) → Circle)
        (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω),
        P.action ω hω o = 1 := by
  refine ⟨⟨Manifold.sphereTriangulation (m + 2), Manifold.sphereTriangulationOrientation (m + 2),
    Manifold.isFundamentalCycle_sphereTriangulation (m + 2)⟩, fun T o P ω hω => ?_⟩
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2 + 1))) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := m + 2) (by omega)
  exact action_of_simplyConnectedSpace P hω o

end ClosedManifold

end FiniteGauge
