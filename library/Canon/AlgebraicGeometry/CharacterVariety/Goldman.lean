import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Canon.Skein.CharacterVariety.Representation
import Canon.Geometry.Manifold.GeometricStructure.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
/-!
# Goldman's form and invariant functions

For a group `π` and a group `G` the homomorphisms from `π` to `G` up to conjugation, the functions
on them that a conjugation-invariant function of `G` and an element of `π` give, and the bilinear
form on the first cohomology of `π` with values in a representation of `G` that a two-cycle of `π`
and an invariant form give.
-/

universe u

open groupCohomology commutatorElement
noncomputable section

namespace CharacterVariety

section Quotient

variable (π G : Type*) [Group π] [Group G]

/-- The homomorphisms from `π` to `G` up to conjugation in `G`. -/
abbrev HomQuotient : Type _ := Skein.HomConjQuotient π G

variable {π G}

/-- The class of a homomorphism up to conjugation. -/
def repClass (φ : π →* G) : HomQuotient π G := Quotient.mk (Skein.homConjSetoid π G) φ

/-- The function on classes of homomorphisms that sends the class of `φ` to `f (φ α)`, where `f` is
invariant under conjugation. -/
def invariantFunction {R : Type*} (f : G → R) (hf : ∀ g x, f (g * x * g⁻¹) = f x) (α : π) :
    HomQuotient π G → R :=
  Quotient.lift (s := Skein.homConjSetoid π G) (fun φ => f (φ α)) fun _ _ ⟨g, h⟩ => by
    simp only [h, hf]

/-- The same function for a conjugacy class `α` of `π`. -/
def invariantFunctionOfConjClass {R : Type*} (f : G → R) (hf : ∀ g x, f (g * x * g⁻¹) = f x)
    (α : ConjClasses π) (x : HomQuotient π G) : R :=
  Quotient.liftOn' α (fun a => invariantFunction f hf a x) fun a b h => by
    obtain ⟨c, rfl⟩ := isConj_iff.1 h
    induction x using Quotient.inductionOn
    simp only [invariantFunction, Quotient.lift_mk, map_mul, map_inv, hf]

/-- The linear form on the free module over the conjugacy classes of `π` that sends each class `α`
to the value at `x` of the function that `f` and `α` give. -/
def characterMap {R : Type*} [CommSemiring R] (f : G → R) (hf : ∀ g x, f (g * x * g⁻¹) = f x)
    (x : HomQuotient π G) : Module.Dual R (ConjClasses π →₀ R) :=
  Finsupp.linearCombination R fun α => invariantFunctionOfConjClass f hf α x

end Quotient

section Trace

variable {π : Type*} [Group π]

/-- The linear form `characterMap` of a group of matrices for the function that sums the diagonal
entries. -/
def traceCharacterMap {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (G : Subgroup (Matrix.GeneralLinearGroup n R)) (x : HomQuotient π G) :
    Module.Dual R (ConjClasses π →₀ R) :=
  characterMap (fun g : G => Matrix.trace ((g : Matrix.GeneralLinearGroup n R) : Matrix n n R))
    (fun g x => Matrix.trace_units_conj (g : Matrix.GeneralLinearGroup n R)
      ((x : Matrix.GeneralLinearGroup n R) : Matrix n n R)) x

end Trace

section Tangent

variable {k 𝔤 : Type u} [CommRing k] {π G : Type u} [Group π] [Group G] [AddCommGroup 𝔤]
  [Module k 𝔤]

/-- The representation of `π` on `𝔤` through the homomorphism `φ` and the representation `Ad` of
`G`. -/
abbrev adRep (Ad : Representation k G 𝔤) (φ : π →* G) : Rep k π := Rep.of (Ad.comp φ)

/-- The first cohomology of `π` with coefficients in `adRep Ad φ`. -/
abbrev tangentSpace (Ad : Representation k G 𝔤) (φ : π →* G) : ModuleCat k := H1 (adRep Ad φ)

/-- The bilinear form on `1`-cocycles that sends `(u, v)` to the sum of
`r * B (u a) (Ad (φ a) (v b))` over the pairs `(a, b)`, with `r` the coefficient of the pair in the
chain `c`. -/
def goldmanCocycleForm (Ad : Representation k G 𝔤) (B : LinearMap.BilinForm k 𝔤) (φ : π →* G)
    (c : π × π →₀ k) : LinearMap.BilinForm k (cocycles₁ (adRep Ad φ)) :=
  c.sum fun ab r => r • B.compl₁₂ (LinearMap.proj ab.1 ∘ₗ (cocycles₁ (adRep Ad φ)).subtype)
    (Ad (φ ab.1) ∘ₗ LinearMap.proj ab.2 ∘ₗ (cocycles₁ (adRep Ad φ)).subtype)

/-- The bilinear form on the first cohomology of `π` that `goldmanCocycleForm` gives for an
invariant form `B` and a two-cycle `c`. -/
noncomputable def goldmanForm (Ad : Representation k G 𝔤) (B : LinearMap.BilinForm k 𝔤)
    (hB : ∀ g x y, B (Ad g x) (Ad g y) = B x y) (φ : π →* G)
    (c : groupHomology.cycles₂ (Rep.trivial k π k)) : LinearMap.BilinForm k (H1 (adRep Ad φ)) :=
  let K := LinearMap.ker (H1π (adRep Ad φ)).hom
  have hω : ∀ u v, goldmanCocycleForm Ad B φ c u v = Finsupp.linearCombination k
      (fun ab : π × π => B (u ab.1) (Ad (φ ab.1) (v ab.2))) (c : π × π →₀ k) := fun u v => by
    simp only [goldmanCocycleForm, Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.compl₁₂_apply, LinearMap.coe_comp, LinearMap.coe_proj, Submodule.coe_subtype,
      Function.comp_apply, Function.eval, cocycles₁.val_eq_coe, smul_eq_mul,
      Finsupp.linearCombination_apply]
  have hc : (groupHomology.d₂₁ (Rep.trivial k π k)).hom c = 0 := c.2
  have hcob : ∀ u : cocycles₁ (adRep Ad φ), u ∈ K → ∃ x : 𝔤, ∀ g, u g = Ad (φ g) x - x :=
    fun u hu => by
      obtain ⟨x, hx⟩ := (H1π_eq_zero_iff u).1 hu
      exact ⟨x, fun g => (congrFun hx g).symm.trans rfl⟩
  have hcoc : ∀ (u : cocycles₁ (adRep Ad φ)) a b, u (a * b) = Ad (φ a) (u b) + u a :=
    fun u => (mem_cocycles₁_iff (A := adRep Ad φ) u).1 u.2
  have h1 : ∀ u : cocycles₁ (adRep Ad φ), u ∈ K → ∀ v,
      goldmanCocycleForm Ad B φ c u v = 0 := fun u hu v => by
    obtain ⟨x, hx⟩ := hcob u hu
    rw [hω, show Finsupp.linearCombination k (fun ab : π × π => B (u ab.1) (Ad (φ ab.1) (v ab.2))) =
      Finsupp.linearCombination k (fun g => B x (v g)) ∘ₗ
        (groupHomology.d₂₁ (Rep.trivial k π k)).hom from
      Finsupp.lhom_ext fun ab r =>
        (by simp only [hx, map_sub, LinearMap.sub_apply, hB, Finsupp.linearCombination_single,
          smul_eq_mul, groupHomology.d₂₁, Representation.isTrivial_def, LinearMap.comp_id,
          CategoryTheory.ConcreteCategory.hom_ofHom, LinearMap.coe_comp, Finsupp.coe_lsum,
          Function.comp_apply, LinearMap.add_apply, Finsupp.lsingle_apply, Finsupp.single_zero,
          sub_self, add_zero, Finsupp.sum_single_index, map_add, hcoc v]; ring),
      LinearMap.comp_apply, hc, map_zero]
  have h2 : ∀ v : cocycles₁ (adRep Ad φ), v ∈ K → ∀ u,
      goldmanCocycleForm Ad B φ c u v = 0 := fun v hv u => by
    obtain ⟨y, hy⟩ := hcob v hv
    rw [hω, show Finsupp.linearCombination k (fun ab : π × π => B (u ab.1) (Ad (φ ab.1) (v ab.2))) =
      -(Finsupp.linearCombination k (fun g => B (u g) (Ad (φ g) y)) ∘ₗ
        (groupHomology.d₂₁ (Rep.trivial k π k)).hom) from
      Finsupp.lhom_ext fun ab r =>
        (by simp only [hy, map_sub, Finsupp.linearCombination_single, smul_eq_mul,
          groupHomology.d₂₁, Representation.isTrivial_def, LinearMap.comp_id,
          CategoryTheory.ConcreteCategory.hom_ofHom, LinearMap.neg_apply, LinearMap.coe_comp,
          Finsupp.coe_lsum, Function.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
          Finsupp.lsingle_apply, Finsupp.single_zero, sub_self, add_zero,
          Finsupp.sum_single_index, map_add, hcoc u, map_mul, Module.End.mul_apply, hB,
          neg_add_rev, neg_sub]; ring),
      LinearMap.neg_apply, LinearMap.comp_apply, hc, map_zero, neg_zero]
  let ω' := K.liftQ (K.liftQ (goldmanCocycleForm Ad B φ c).flip fun v hv =>
    LinearMap.ext fun u => h2 v hv u).flip fun u hu => LinearMap.ext fun q => by
      induction q using Submodule.Quotient.induction_on
      exact h1 u hu _
  let e := (H1π _).hom.quotKerEquivOfSurjective fun x => H1_induction_on x fun u => ⟨u, rfl⟩
  ω'.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap

end Tangent

section FundamentalCycle

variable (k : Type) [CommRing k]

/-- The chain `(p, w₁) + (p * w₁, w₂) + (p * w₁ * w₂, w₃) + …` of a list of group elements. -/
def barPrefixChain {π : Type*} [Group π] : π → List π → (π × π →₀ k)
  | _, [] => 0
  | p, w :: ws => Finsupp.single (p, w) 1 + barPrefixChain (p * w) ws

/-- The two-cycle of the surface group of genus `g` that its relation gives: the chain of the
product of commutators, letter by letter, with corrections for the inverse letters. -/
def surfaceFundamentalCycle (g : ℕ) : groupHomology.cycles₂ (Rep.trivial k (SurfaceGroup g) k) :=
  let a : Fin g → SurfaceGroup g := fun i => PresentedGroup.of (Sum.inl i)
  let b : Fin g → SurfaceGroup g := fun i => PresentedGroup.of (Sum.inr i)
  let w : List (SurfaceGroup g) := (List.ofFn fun i => [a i, b i, (a i)⁻¹, (b i)⁻¹]).flatten
  ⟨barPrefixChain k 1 w - ∑ i, (Finsupp.single (a i, (a i)⁻¹) 1 +
      Finsupp.single (b i, (b i)⁻¹) 1 + 2 • Finsupp.single (1, 1) 1), LinearMap.mem_ker.2 <| by
    have hd : ∀ x y : SurfaceGroup g, groupHomology.d₂₁ (Rep.trivial k (SurfaceGroup g) k)
        (Finsupp.single (x, y) 1) =
          Finsupp.single y 1 - Finsupp.single (x * y) 1 + Finsupp.single x 1 := fun x y => by
      rw [groupHomology.d₂₁_single]
      rfl
    have hpre : ∀ (ws : List (SurfaceGroup g)) (p : SurfaceGroup g),
        groupHomology.d₂₁ (Rep.trivial k (SurfaceGroup g) k) (barPrefixChain k p ws) =
          (ws.map fun x => Finsupp.single x (1 : k)).sum + Finsupp.single p 1 -
            Finsupp.single (p * ws.prod) 1 := by
      intro ws
      induction ws with
      | nil =>
        intro p
        simp only [barPrefixChain, map_zero, List.map_nil, List.sum_nil, List.prod_nil, mul_one,
          zero_add, sub_self]
      | cons x ws ih =>
        intro p
        rw [barPrefixChain, map_add, hd, ih, List.map_cons, List.sum_cons, List.prod_cons,
          mul_assoc]
        abel
    have hw : w.prod = 1 := by
      rw [← PresentedGroup.one_of_mem (Set.mem_singleton (SurfaceGroup.relator g))]
      show _ = PresentedGroup.mk _ (List.ofFn fun i : Fin g =>
        ⁅(FreeGroup.of (Sum.inl i) : FreeGroup (Fin g ⊕ Fin g)), FreeGroup.of (Sum.inr i)⁆).prod
      rw [map_list_prod, List.prod_flatten, List.map_ofFn, List.map_ofFn]
      congr 1
    show groupHomology.d₂₁ (Rep.trivial k (SurfaceGroup g) k) (barPrefixChain k 1 w - _) = 0
    rw [map_sub, hpre, hw, mul_one, add_sub_cancel_right, map_sum, List.map_flatten,
      List.sum_flatten, List.map_ofFn, List.map_ofFn, List.sum_ofFn, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      map_add, map_nsmul, hd, mul_inv_cancel, mul_one]
    abel⟩

/-- The form `goldmanForm` of a surface group for the cycle `surfaceFundamentalCycle`. -/
noncomputable def goldmanFormSurface {G 𝔤 : Type} [Group G] [AddCommGroup 𝔤] [Module k 𝔤]
    (g : ℕ) (Ad : Representation k G 𝔤) (B : LinearMap.BilinForm k 𝔤)
    (hB : ∀ h x y, B (Ad h x) (Ad h y) = B x y) (φ : SurfaceGroup g →* G) :
    LinearMap.BilinForm k (H1 (adRep Ad φ)) :=
  goldmanForm Ad B hB φ (surfaceFundamentalCycle k g)

end FundamentalCycle

end CharacterVariety

end
