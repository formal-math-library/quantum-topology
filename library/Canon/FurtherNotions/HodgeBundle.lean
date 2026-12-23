/-
The Hodge bundle over the Deligne–Mumford spaces.
-/
import Canon.Lemmas.GromovWitten.Hodge.NearLimit
import Canon.FurtherNotions.ChernClass

/-!
# The Hodge bundle

The fibre of the Hodge bundle `E` over `M̄_{g,n}` at a stable curve `C` is the space `H⁰(C, ω_C)` of
regular differentials.  The points of its total space are the pairs `(C, ω)` up to isomorphism, and
its topology is that of converging pairs: the curves converge, and the coefficients of the
differentials converge off the nodes and marks.  The classes `λ_j` are the Chern classes of `E`.

## Main definitions

* `StableNodalCurve.HodgeBundle g n`: the total space of the Hodge bundle, with its topology and
  multiplication by complex numbers.
* `StableNodalCurve.HodgeBundle.proj`: the projection to `M̄_{g,n}`.
* `StableNodalCurve.IsHodgeClasses`: the classes `λ_j`.
-/

open Filter Set Topology GromovWitten RiemannSurface StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableNodalCurve

variable {g n : ℕ}

variable (g n) in
/-- The **total space of the Hodge bundle** over `M̄_{g,n}`: the stable curves with a regular
differential, up to isomorphisms of the curves that carry the differentials to each other. -/
def HodgeBundle : Type 1 :=
  Quot fun p q : Σ C : StableNodalCurve g n, regularOneForms C.node =>
    ∃ e, ∃ he : IsNodalIso p.1 q.1 e, regularMap e he p.2 = q.2

namespace HodgeBundle

/-- The point of the Hodge bundle given by a regular differential of a stable curve. -/
def mk (C : StableNodalCurve g n) (θ : regularOneForms C.node) : HodgeBundle g n :=
  Quot.mk _ ⟨C, θ⟩

/-- Differentials are multiplied by complex numbers. -/
instance : MulAction ℂ (HodgeBundle g n) where
  smul a := Quot.map (fun p => ⟨p.1, a • p.2⟩) (by
    rintro p q ⟨e, he, h⟩
    exact ⟨e, he, (map_smul (regularMap e he) a p.2).trans (congrArg (a • ·) h)⟩)
  one_smul := by
    rintro ⟨C, θ⟩
    exact congrArg (mk C) (one_smul ℂ θ)
  mul_smul a b := by
    rintro ⟨C, θ⟩
    exact congrArg (mk C) (mul_smul a b θ)

/-- The pairs `(D k, η k)` of stable curves and regular differentials **converge** to `(C, θ)`.  That
is, there are maps `h k` from `C` to the `D k` which are nearly conformal off smaller and smaller
discs at the nodes and marked points of `C`; and near any other point `x` of `C` there are charts
`φ k` of the `D k` which tend by these maps to a chart `z` of `C`, and in which the coefficients of
the `η k` at `h k x` tend to that of `θ` at `x`. -/
def Converges (C : StableNodalCurve g n) (θ : regularOneForms C.node)
    (D : ℕ → StableNodalCurve g n) (η : ∀ k, regularOneForms (D k).node) : Prop :=
  ∃ h : ∀ k, C.carrier → (D k).carrier,
    (∃ z, IsCoordinateSystem (Sum.elim (fun p : Fin C.nodes × Bool =>
        if p.2 then (C.node p.1).2 else (C.node p.1).1) C.mark) z ∧
      ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, IsNearlyWithinBy z r ε (D k) (h k)) ∧
    ∀ x ∉ C.branchSet ∪ range C.mark, ∃ z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.carrier, ∃ U ∈ 𝓝 x,
      ∃ φ : ∀ k, OpenPartialHomeomorph (D k).carrier ℂ, x ∈ z.source ∧
        (∀ᶠ k in atTop, φ k ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (D k).carrier ∧
          MapsTo (h k) U (φ k).source) ∧
        TendstoUniformlyOn (fun k y => φ k (h k y)) z atTop U ∧
        Tendsto (fun k => coefficient (φ k) (h k x) (η k).1) atTop (𝓝 (coefficient z x θ.1))

/-- The topology of the Hodge bundle: a set is open when it contains, with the limit `(C, θ)` of
converging pairs `(D k, η k)`, all these from some index on. -/
instance : TopologicalSpace (HodgeBundle g n) where
  IsOpen S := ∀ (C : StableNodalCurve g n) (θ : regularOneForms C.node), mk C θ ∈ S →
    ∀ D η, Converges C θ D η → ∀ᶠ k in atTop, mk (D k) (η k) ∈ S
  isOpen_univ _ _ _ _ _ _ := Eventually.of_forall fun _ => trivial
  isOpen_inter _ _ hS hT C θ hC D η h := (hS C θ hC.1 D η h).and (hT C θ hC.2 D η h)
  isOpen_sUnion _ h𝒮 C θ hC D η h := by
    obtain ⟨S, hS, hCS⟩ := hC
    exact (h𝒮 S hS C θ hCS D η h).mono fun k hk => ⟨S, hS, hk⟩

variable (g n) in
/-- The projection of the Hodge bundle to `M̄_{g,n}`. -/
def proj : C(HodgeBundle g n, Moduli g n) where
  toFun := Quot.lift (fun p => Moduli.mk p.1) fun _ _ ⟨e, he, _⟩ => mk_eq_mk_iff.2 ⟨e, he⟩
  continuous_toFun := continuous_def.2 fun _ hS _ _ hC _ _ ⟨_, hD, _⟩ =>
    IsNearLimit.tendsto_mk hD (hS.mem_nhds hC)

end HodgeBundle

/-- The classes `c j` are the **Hodge classes** `λ_j = c_j(E)` on `M̄_{g,n}`, the Chern classes of
the Hodge bundle `E`, whose fibre at a stable curve `C` is the space `H⁰(C, ω_C)` of dimension `g`.

See more: faber-pandharipande-hodge-integrals-gromov p.1
Convention: complex coefficients; `E` is a bundle over the orbifold, its total space here being that of the isomorphism classes of pairs `(C, ω)`. -/
def IsHodgeClasses (c : ℕ → ComplexCohomology (Moduli g n)) : Prop :=
  IsChernClasses (HodgeBundle.proj g n) g c

end StableNodalCurve

end
