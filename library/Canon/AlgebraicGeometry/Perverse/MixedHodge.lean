import Canon.AlgebraicGeometry.Perverse.ConstructibleComplex
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Kaehler.Basic

universe w

open CategoryTheory Limits Opposite
open scoped TensorProduct

noncomputable section

/-- Complex conjugation `a ⊗ v ↦ ā ⊗ v` on `V_ℂ = ℂ ⊗[ℚ] V`. -/
local notation "σ" =>
  TensorProduct.map (AlgHom.toLinearMap (RingHom.toRatAlgHom (starRingEnd ℂ))) LinearMap.id

/-- A mixed Hodge structure on a finite-dimensional `ℚ`-space `V`: a finite increasing weight
filtration `W` of `V` and a finite decreasing Hodge filtration `F` of `V_ℂ = ℂ ⊗[ℚ] V` such that
`F` induces on every `Gr^W_k V_ℂ` a pure Hodge structure of weight `k`, i.e.
`Gr^W_k V_ℂ = F^p ⊕ conj F^(k-p+1)` for all `p` (so `Gr^W_k V_ℂ = ⊕_{p+q=k} H^{p,q}`). Written in
`V_ℂ`: `F^p ∩ W_k + W_(k-1)` and `conj F^(k-p+1) ∩ W_k + W_(k-1)` add up to `W_k` and meet in
`W_(k-1)` (`W_k` complexified by `Submodule.baseChange`).
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §1.3, unnumbered, p. 7.
Catalogue: rt-def-mixed-hodge-structure. -/
structure MixedHodgeStructure (V : Type*) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    where
  /-- The weight filtration `W_k`. -/
  weight : ℤ → Submodule ℚ V
  weight_mono : Monotone weight
  weight_finite : ∃ a b, weight a = ⊥ ∧ weight b = ⊤
  /-- The Hodge filtration `F^p` of `ℂ ⊗[ℚ] V`. -/
  hodge : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)
  hodge_anti : Antitone hodge
  hodge_finite : ∃ a b, hodge a = ⊤ ∧ hodge b = ⊥
  opposed_sup : ∀ k p : ℤ,
    (hodge p ⊓ (weight k).baseChange ℂ ⊔ (weight (k - 1)).baseChange ℂ) ⊔
      (Submodule.span ℂ (σ '' (hodge (k - p + 1) : Set (ℂ ⊗[ℚ] V))) ⊓ (weight k).baseChange ℂ ⊔
        (weight (k - 1)).baseChange ℂ) = (weight k).baseChange ℂ
  opposed_inf : ∀ k p : ℤ,
    (hodge p ⊓ (weight k).baseChange ℂ ⊔ (weight (k - 1)).baseChange ℂ) ⊓
      (Submodule.span ℂ (σ '' (hodge (k - p + 1) : Set (ℂ ⊗[ℚ] V))) ⊓ (weight k).baseChange ℂ ⊔
        (weight (k - 1)).baseChange ℂ) = (weight (k - 1)).baseChange ℂ

/-- `F` is the monodromy weight filtration of an endomorphism `N` of an object `X` of an abelian
category: a finite increasing filtration of `X` by subobjects with `N F_l ⊆ F_(l-2)` such that
`N^l` induces `F_l / F_(l-1) ≅ F_(-l) / F_(-l-1)` for `l ≥ 0` (surjective:
`∃_{N^l} F_l ⊔ F_(-l-1) = F_(-l)`; injective: `F_l ⊓ (N^l)^* F_(-l-1) = F_(l-1)`, with `∃` the
image and `^*` the pullback of subobjects). For `N = T - I` on `Ψ^u_f(K)` in perverse sheaves.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, Remark 5.6.2.
Catalogue: rt-def-monodromy-weight-filtration. -/
def CategoryTheory.IsMonodromyWeightFiltration {C : Type*} [Category C] [Abelian C] {X : C}
    (N : X ⟶ X) (F : ℤ → Subobject X) : Prop :=
  Monotone F ∧ (∃ n : ℕ, F (-(n : ℤ) - 1) = ⊥ ∧ F n = ⊤) ∧
    (∀ l, (Subobject.exists N).obj (F l) ≤ F (l - 2)) ∧
    ∀ l : ℕ, (Subobject.exists ((show End X from N) ^ l)).obj (F l) ⊔ F (-(l : ℤ) - 1) =
        F (-(l : ℤ)) ∧
      F l ⊓ (Subobject.pullback ((show End X from N) ^ l)).obj (F (-(l : ℤ) - 1)) =
        F ((l : ℤ) - 1)

/-- The monodromy weight filtration for a module endomorphism, by submodules: the specialisation
of `CategoryTheory.IsMonodromyWeightFiltration` to `ModuleCat.of R M` (subobjects = submodules,
image = `Submodule.map`, pullback = `Submodule.comap`; the agreement is proved in the sanity file).
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, Remark 5.6.2.
Catalogue: rt-def-monodromy-weight-filtration. -/
def Module.End.IsMonodromyWeightFiltration {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (N : Module.End R M) (F : ℤ → Submodule R M) : Prop :=
  Monotone F ∧ (∃ n : ℕ, F (-(n : ℤ) - 1) = ⊥ ∧ F n = ⊤) ∧ (∀ l, (F l).map N ≤ F (l - 2)) ∧
    ∀ l : ℕ, (F l).map (N ^ l) ⊔ F (-(l : ℤ) - 1) = F (-(l : ℤ)) ∧
      F l ⊓ (F (-(l : ℤ) - 1)).comap (N ^ l) = F ((l : ℤ) - 1)

/-- The logarithmic derivative `d log u = u⁻¹ du` on the units of an `R`-algebra `S`, a
homomorphism `Sˣ → Ω[S⁄R]` from the multiplicative to the additive group.
See more: Miličić, Localization and representation theory of reductive Lie groups, §1.1,
unnumbered (p. 3, prose).
Catalogue: rt-not-logarithmic-derivative. -/
def KaehlerDifferential.dlogUnits (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] :
    Additive Sˣ →+ Ω[S⁄R] where
  toFun u := ((Additive.toMul u)⁻¹ : Sˣ).val • D R S (Additive.toMul u : Sˣ)
  map_zero' := by
    simp only [toMul_zero, inv_one, Units.val_one, one_smul, Derivation.map_one_eq_zero]
  map_add' u v := by
    simp only [toMul_add, mul_inv_rev, Units.val_mul, Derivation.leibniz, smul_add, smul_smul]
    rw [mul_assoc, Units.inv_mul, mul_one, mul_right_comm, Units.inv_mul, one_mul, add_comm]

/-- The mixed objects of an abelian category `A` with weights in `S`, for `P w` the objects
pointwise pure of weight `w`: the closure of the zero objects and the `P w` with `w ∈ S` under
extensions and isomorphisms (the objects with a finite filtration whose graded pieces are pure of
weights in `S`). Mixed sheaves: `S = univ`; mixed sheaves with pointwise weights `≤ w`:
`S = Iic w`.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, 5.1.5.
Catalogue: rt-def-category-mixed-complexes. -/
inductive CategoryTheory.IsMixedOfWeightsIn {A : Type*} [Category A] [Abelian A]
    (P : ℤ → ObjectProperty A) (S : Set ℤ) : A → Prop
  | zero {F : A} (hF : IsZero F) : IsMixedOfWeightsIn P S F
  | pure {F : A} {w : ℤ} (hw : w ∈ S) (hF : P w F) : IsMixedOfWeightsIn P S F
  | extension {T : ShortComplex A} (hT : T.ShortExact) (h₁ : IsMixedOfWeightsIn P S T.X₁)
      (h₃ : IsMixedOfWeightsIn P S T.X₃) : IsMixedOfWeightsIn P S T.X₂
  | ofIso {F G : A} (e : F ≅ G) (hF : IsMixedOfWeightsIn P S F) : IsMixedOfWeightsIn P S G

namespace DerivedCategory

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory.{w} A] (P : ℤ → ObjectProperty A)

/-- `D^b_m`: the complexes with finitely many nonzero cohomology objects, all mixed.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, 5.1.5.
Catalogue: rt-def-category-mixed-complexes. -/
def mixed : ObjectProperty (DerivedCategory A) :=
  boundedCohomologyIn (IsMixedOfWeightsIn P Set.univ)

/-- `D^{≤w}_m`: mixed complexes `K` whose `H^i K` have pointwise weights `≤ w + i` for every `i`.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, 5.1.8.
Catalogue: rt-def-complex-weight-w. -/
def weightLE (w : ℤ) : ObjectProperty (DerivedCategory A) := fun K =>
  mixed P K ∧ ∀ i, IsMixedOfWeightsIn P (Set.Iic (w + i)) ((homologyFunctor A i).obj K)

/-- `D^{≥w}_m`: mixed complexes `K` whose dual `D K` lies in `D^{≤-w}_m`, for a duality `D`.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, 5.1.8.
Catalogue: rt-def-complex-weight-w. -/
def weightGE (D : (DerivedCategory A)ᵒᵖ ⥤ DerivedCategory A) (w : ℤ) :
    ObjectProperty (DerivedCategory A) := fun K =>
  mixed P K ∧ weightLE P (-w) (D.obj (op K))

/-- The limit over a family `Q i` of constructibility conditions (stratifications): the complexes
lying in `D^b_{Q i}` for some `i`.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §3.3.4 (printed 3.33).
Catalogue: rt-con-extension-3-3-finite-type-schemes-field-passage-limit-algebr. -/
def boundedCohomologyInSome {ι : Type*} (Q : ι → ObjectProperty A) :
    ObjectProperty (DerivedCategory A) := fun K =>
  ∃ i, boundedCohomologyIn (Q i) K

end DerivedCategory

/-- A cocartesian section of `p : 𝒳 ⥤ 𝒮` (BBD's ⸢cartesian section⸣ of a cofibred category):
a section `s` (`s ⋙ p = 𝟭`) sending every arrow to a cocartesian arrow.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, 3.2.16.
Catalogue: rt-def-cartesian-objects-d. -/
def CategoryTheory.Functor.IsCocartesianSection {𝒮 𝒳 : Type*} [Category 𝒮] [Category 𝒳]
    (p : 𝒳 ⥤ 𝒮) (s : 𝒮 ⥤ 𝒳) : Prop :=
  s ⋙ p = 𝟭 𝒮 ∧ ∀ ⦃a b : 𝒮⦄ (f : a ⟶ b), p.IsCocartesian (p.map (s.map f)) (s.map f)
