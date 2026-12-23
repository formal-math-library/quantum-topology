import Canon.Bicategory.LinearRepresentation
import Canon.Bicategory.Shifted
import Canon.Crystal.WeightLattice
import Canon.GradedModule.Restriction
import Canon.KLR.ParameterPolynomials
import Canon.KLR.TensorProductAction
import Canon.KLR.TensorProductK0
import Canon.KacMoody.Grading
import Canon.KacMoody.ShiftedLinear
import Canon.KacMoody.TwoCategory
import Canon.QuantumGroup.CartanDatum
import Canon.QuantumGroup.IntegrableTensor
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Webster's tensor product algebras categorify tensor products: statement

For a list `lam = (λ₁, …, λ_ℓ)` of dominant weights, the finite-dimensional graded modules over
Webster's tensor product algebra `T^λ` carry an action of the 2-category of Khovanov and
Lauda, in which `F_i` acts by induction and `E_i` by restriction with a shift along the
homomorphism that adds a black strand, and the Grothendieck group of `T^λ` is the integral form
of the tensor product `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`, compatibly with `E_i` and `F_i`.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory

open scoped TensorProduct

namespace KLR

namespace TensorProductAlgebra

open QuantumGroup QuantumGroup.IntegrableModule KacMoody

/-- **Webster, Theorem B.** Let `C` be a Cartan datum with Cartan matrix `a i j`, pairing `i · j`
and symmetrizers `d_i`, and `W` a weight lattice for `C` on the group `X`, with simple roots
`α i`, which are linearly independent, and simple coroots `h i`. Let `k` be a field and `Q` a
choice of parameter polynomials for `C` over `k`, with leading coefficients `t i j`, the
coefficient of `u ^ (-a i j)` in `Q i j`, for `i ≠ j`; let `t i i = 1` and `c μ i` be units with
`c (μ + α j) i = t i j * c μ i`. Let `lam 1, …, lam ℓ` be dominant weights in `X`, and let the
tensor product algebra `T^λ` and the modules `V(lam m)` be formed with the numbers
`n m i = ⟨h i, lam m⟩`. For a multiset `ν` of labels, the block `T_ν` of `T^λ` has the grading
`𝒜 ν` and the weight `lam 1 + ⋯ + lam ℓ - ∑_{i ∈ ν} α i`; `F ν i` is the induction functor
from graded `T_ν`-modules to graded `T_{ν + i}`-modules, `E ν i` the restriction functor with
its shift in the other direction, and `ι ν` the inclusion of the finite-dimensional graded
`T_ν`-modules.

(1) There are a `k`-linear representation `Φ` of the `k`-linear 2-category of shifted
1-morphisms, with the 2-morphisms of degree zero, of the 2-category of Khovanov and Lauda for
`Q` and `c`, in which a scalar multiplies the underlying 2-morphism, and `k`-linear equivalences `e μ ν` of `Φ(μ)` with
the finite-dimensional graded `T_ν`-modules for each block `ν` of weight `μ`, such that: `Φ(μ)`
is equivalent to the one-morphism category if no block has weight `μ`; through the
equivalences, `F_i 1_μ` without shift acts as the induction functor and `E_i 1_μ` without shift
as the restriction functor with its shift; and the identity 1-morphism with shift `a` acts as
the grading shift `⟦a⟧`.

(2) There are additive maps `η ν` from the Grothendieck groups `K₀(T_ν)` of finitely generated
graded projective modules to the integral form of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` whose sum over `ν` is
bijective, with `η (T⁻¹ x) = q η x`; `F ν i` and `E ν i` preserve finitely generated projective
modules, `η [F ν i P] = F_i η [P]` and `η [E ν i P] = E_i η [P]`; `E_i` vanishes on the image of
`K₀(T_ν)` if `i` is not in `ν`; and the class of the projective module of the idempotent without
black strands goes to the tensor product of the highest weight vectors.

Catalogue: qt-thm-categorification-of-a-tensor-product-of-simple-representatio
Convention: left modules; `q` acts by the source's grading shift, which lowers degrees and is the inverse of the shift `T` of the Grothendieck group; `X` is any group with a weight lattice for `C`; its simple roots are linearly independent, so that a weight has at most one block.
First proved or stated (we believe): Webster (2017), Knot invariants and higher representation theory; Kang, Kashiwara (2012), Categorification of highest weight modules via Khovanov-Lauda-Rouquier algebras [single weight, K_0 and action, independently]; Brundan, Kleshchev (2009), Graded decomposition numbers for cyclotomic Hecke algebras [single weight, K_0, A_∞/affine A]. -/
theorem exists_strictPseudofunctor_and_bijective_k0 {I : Type u} [DecidableEq I] {X : Type w}
    [AddCommGroup X] (C : CartanDatum I) (W : WeightLattice C X)
    {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
    [hQ : Fact (IsParameterPolynomials C Q)] (t : I → I → kˣ) (c : X → I → kˣ) {l : ℕ}
    (lam : Fin l → X) (hW : LinearIndependent ℤ W.root)
    (ht : ∀ i j, i ≠ j →
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (Q i j) = (t i j : k))
    (ht₁ : ∀ i, t i i = 1) (hc : ∀ μ i j, c (μ + W.root j) i = t i j * c μ i)
    (hlam : ∀ m, W.IsDominant (lam m)) :
    let α := W.root
    let h := W.coroot
    haveI : Fact (IsBubbleCompatible α h Q c) :=
      ⟨isBubbleCompatible_of_scalars W.coroot_root ht ht₁ hc⟩
    letI := U.grading k α h Q c C W.coroot_root hQ.out.diag
      fun i j _ => hQ.out.isWeightedHomogeneous_pairing i j
    let n := fun (m : Fin l) (i : I) => (h i (lam m)).toNat
    let 𝒜 := fun ν : Multiset I => grading C.pairing (fun i => (C.d i : ℤ)) Q n ν
    let F := fun (ν : Multiset I) (i : I) => induction C.pairing (fun i => (C.d i : ℤ)) Q n ν i
    let E := fun (ν : Multiset I) (i : I) => restriction C.pairing (fun i => (C.d i : ℤ)) Q n ν i
    let ι := fun ν : Multiset I => (GradedModuleCatB.isFiniteDimensional k (𝒜 ν)).ι
    let O := fun μ : X =>
      (⟨U.obj k α h Q c μ⟩ : Shifted (KacMoody.U k α h Q c))
    let wt := fun ν : Multiset I => ∑ m, lam m - (ν.map α).sum
    let _ : ∀ a b : Shifted (KacMoody.U k α h Q c), Linear k (a ⟶ b) := fun a b =>
      { homModule := fun f g =>
          letI : SMul k (f ⟶ g) := ⟨fun r x => ⟨r • x.1, U.smul_mem_deg r x.2⟩⟩
          Function.Injective.module k (AddSubgroup.subtype _) Subtype.val_injective fun _ _ => rfl
        smul_comp := fun _ _ _ r x y => Subtype.ext (Linear.smul_comp _ _ _ r x.1 y.1)
        comp_smul := fun _ _ _ x r y => Subtype.ext (Linear.comp_smul _ _ _ x.1 r y.1) }
    (∃ Φ : Bicategory.LinearRepresentation.{_, _, _, max u v, max u v + 1} k
        (Shifted (KacMoody.U k α h Q c)),
      let V := fun μ : X => Φ.obj (O μ)
      ∃ e : ∀ (μ : X) (ν : Multiset I), wt ν = μ →
        (V μ ≌ (GradedModuleCatB.isFiniteDimensional k (𝒜 ν)).FullSubcategory),
      let R := fun (μ μ' : X) (f : O μ ⟶ O μ') (ν ν' : Multiset I) (hν : wt ν = μ)
          (hν' : wt ν' = μ') =>
        (e μ ν hν).inverse ⋙ (Φ.map f).toFunctor ⋙ (e μ' ν' hν').functor ⋙ ι ν'
      (∀ μ : X, (∀ ν : Multiset I, wt ν ≠ μ) → Nonempty (V μ ≌ Discrete PUnit.{1})) ∧
      (∀ (μ μ' : X) (i : I) (hμ : μ - α i = μ') (ν : Multiset I) (hν : wt ν = μ)
          (hν' : wt (ν + ({i} : Multiset I)) = μ'),
        Nonempty (R μ μ' (Shifted.shift (U.F k α h Q c i μ μ' hμ) 0) ν _ hν hν' ≅
          ι ν ⋙ F ν i)) ∧
      (∀ (μ μ' : X) (i : I) (hμ : μ + α i = μ') (ν : Multiset I)
          (hν : wt (ν + ({i} : Multiset I)) = μ) (hν' : wt ν = μ'),
        Nonempty (R μ μ' (Shifted.shift (U.E k α h Q c i μ μ' hμ) 0) _ ν hν hν' ≅
          ι (ν + ({i} : Multiset I)) ⋙ E ν i)) ∧
      (∀ (μ : X) (a : ℤ) (ν : Multiset I) (hν : wt ν = μ),
        Nonempty (R μ μ (Shifted.shift (𝟙 (U.obj k α h Q c μ)) a) ν ν hν hν ≅
          ι ν ⋙ shiftFunctor (GradedModuleCatB (𝒜 ν)) a)) ∧
      ∀ (μ : X) (ν : Multiset I) (hν : wt ν = μ),
        ∃ _ : (e μ ν hν).functor.Additive, (e μ ν hν).functor.Linear k) ∧
    ∃ η : ∀ ν, KTheory.GradedK0 (𝒜 ν) →+ piTensorIntegralForm W lam hlam,
      Function.Bijective (DirectSum.toAddMonoid η) ∧
      (∀ ν x, (η ν ((LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) • x) :
          ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) =
        (RatFunc.X : RatFunc ℚ) • (η ν x : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m))) ∧
      (∀ (ν : Multiset I) (i : I) (P : GradedModuleCatB (𝒜 ν))
          (hP : GradedModuleCatB.isFGProjective (𝒜 ν) P),
        ∃ hP' : GradedModuleCatB.isFGProjective (𝒜 (ν + ({i} : Multiset I))) ((F ν i).obj P),
          (η (ν + ({i} : Multiset I)) (KTheory.GradedK0.of _ hP') :
            ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) =
          piTensorF W lam hlam i (η ν (KTheory.GradedK0.of P hP))) ∧
      (∀ (ν : Multiset I) (i : I) (P : GradedModuleCatB (𝒜 (ν + ({i} : Multiset I))))
          (hP : GradedModuleCatB.isFGProjective (𝒜 (ν + ({i} : Multiset I))) P),
        ∃ hP' : GradedModuleCatB.isFGProjective (𝒜 ν) ((E ν i).obj P),
          (η ν (KTheory.GradedK0.of _ hP') : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) =
          piTensorE W lam hlam i (η (ν + ({i} : Multiset I)) (KTheory.GradedK0.of P hP))) ∧
      (∀ (ν : Multiset I) (i : I) (x : KTheory.GradedK0 (𝒜 ν)), i ∉ ν →
        piTensorE W lam hlam i (η ν x) = 0) ∧
      ∀ s : StendhalTriple n (0 : Multiset I),
        (η 0 (KTheory.SplitK0.of (projModule C.pairing (fun i => (C.d i : ℤ)) Q n s)) :
          ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) =
        PiTensorProduct.tprod (RatFunc ℚ) fun m => vector W (lam m) (hlam m) := sorry

end TensorProductAlgebra

end KLR
