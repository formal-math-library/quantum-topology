import Canon.CategoryTheory.Monoidal.Comon
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.RingTheory.Bialgebra.Basic
import Canon.Aliases.CategoryB
import Canon.Aliases.CategoryC
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.Algebra.Category.CoalgCat.ComonEquivalence
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

namespace CategoryTheory

open MonoidalCategory MonObj ComonObj

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The identity `𝟙 M` of a monoid object `(M, μ, η)` is a homomorphism of monoid objects, so it
satisfies both the unit square `η ≫ 𝟙 M = η` and the multiplication square
`μ ≫ 𝟙 M = (𝟙 M ⊗ₘ 𝟙 M) ≫ μ`.
See more: Kock, Frobenius algebras and 2D TQFTs (notes), §3.3.2.
See more: Lauda–Pfeiffer, Open-closed strings, Definition 2.1(3).
Catalogue: qt-def-homomorphism-of-monoid-objects. -/
theorem isMonHom_id_squares (M : C) [MonObj M] :
    η[M] ≫ 𝟙 M = η[M] ∧ μ[M] ≫ 𝟙 M = (𝟙 M ⊗ₘ 𝟙 M) ≫ μ[M] :=
  ⟨IsMonHom.one_hom (f := 𝟙 M), IsMonHom.mul_hom (f := 𝟙 M)⟩

/-- The identity of a comonoid object `(A, Δ, ε)` is a homomorphism of comonoid objects:
`𝟙 A ≫ ε = ε` and `𝟙 A ≫ Δ = Δ ≫ (𝟙 A ⊗ₘ 𝟙 A)`.
See more: Lauda–Pfeiffer, Open-closed strings, Definition 2.1(4).
See more: Kock, Frobenius algebras and 2D TQFTs (notes), §3.4.1.
Catalogue: qt-def-homomorphism-of-comonoid-objects. -/
theorem isComonHom_id_squares (A : C) [ComonObj A] :
    𝟙 A ≫ ε[A] = ε[A] ∧ 𝟙 A ≫ Δ[A] = Δ[A] ≫ (𝟙 A ⊗ₘ 𝟙 A) :=
  ⟨IsComonHom.hom_counit (f := 𝟙 A), IsComonHom.hom_comul (f := 𝟙 A)⟩

/-- The unit object `𝟙_ C` is a comonoid object with comultiplication `λ⁻¹ : 𝟙 ⟶ 𝟙 ⊗ 𝟙` and
counit `𝟙 (𝟙_ C)`; the comonoid laws are part of the structure `ComonObj.instTensorUnit`.
See more: Kock, Frobenius algebras and 2D TQFTs (notes), §3.4.1.
See more: Lauda–Pfeiffer, Open-closed strings, Definition 2.1(2).
Catalogue: qt-def-comonoid-object-in-a-monoidal-category. -/
theorem comonObj_tensorUnit_structure :
    (letI := ComonObj.instTensorUnit C
    Δ[𝟙_ C] = (λ_ (𝟙_ C)).inv ∧ ε[𝟙_ C] = 𝟙 (𝟙_ C)) :=
  ⟨rfl, rfl⟩

end General

section Vect

variable (k : Type u) [CommRing k]

/-- The unit object `k` of `Vect_k` (`ModuleCat k`). -/
abbrev unitModule : ModuleCat.{u} k := 𝟙_ (ModuleCat.{u} k)

/-- In `Vect_k` with `A = B = k` (monoid structure: multiplication of `k`), the tensor-product
multiplication on `k ⊗ k`, transported along `k ⊗ k ≅ k` (the unitor `λ`), is the ordinary
multiplication of `k`: `λ (μ_{k⊗k} (x ⊗ y)) = λ x * λ y`.
Both factors are the commutative ring `k`, where `(a * c) * (b * d) = (a * b) * (c * d)`, so this
equation does not detect the swap of the middle factors.
See more: Lauda–Pfeiffer, Open-closed strings, p. 7, formulas (2.10)–(2.11).
Catalogue: qt-con-tensor-product-of-algebra-monoid-objects. -/
theorem tensorObj_mul_unitModule (x y : (unitModule k ⊗ unitModule k : ModuleCat.{u} k)) :
    (λ_ (unitModule k)).hom.hom (μ[unitModule k ⊗ unitModule k].hom (x ⊗ₜ y)) =
      ((λ_ (unitModule k)).hom.hom x : k) * ((λ_ (unitModule k)).hom.hom y : k) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul c d =>
      change (a * c) * (b * d) = (a * b) * (c * d)
      ring
    | add y y' hy hy' => simp_all [TensorProduct.tmul_add, mul_add]
  | add x x' hx hx' => simp_all [TensorProduct.add_tmul, add_mul]

/-- The trivial bimonoid in `Vect_k` (the object `k`) has the structure maps of the bialgebra
`k`: comultiplication `Coalgebra.comul`, counit `Coalgebra.counit`, multiplication
`a ⊗ b ↦ a * b` and unit `algebraMap k k`. This is a case of the identification of
bimonoid objects of `Vect_k` with `k`-bialgebras.
See more: Kock, Frobenius algebras and 2D TQFTs (notes), §3.4.3.
Catalogue: qt-def-bimonoid-object. -/
theorem bimonTrivial_moduleCat_eq_bialgebra (a b r : k) :
    Δ[(Bimon.trivial (ModuleCat.{u} k)).X.X].hom a = Coalgebra.comul (R := k) a ∧
      ε[(Bimon.trivial (ModuleCat.{u} k)).X.X].hom a = Coalgebra.counit (R := k) a ∧
      μ[(Bimon.trivial (ModuleCat.{u} k)).X.X].hom (a ⊗ₜ b) = a * b ∧
      η[(Bimon.trivial (ModuleCat.{u} k)).X.X].hom r = algebraMap k k r := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Bimon.trivial, Comon.trivial, Coalgebra.comul]
    exact TensorProduct.lid_symm_apply (R := k) (M := k) a
  · simp [Bimon.trivial, Comon.trivial]
    rfl
  · rfl
  · simp [Bimon.trivial, Comon.trivial]
    rfl

end Vect

end CategoryTheory

namespace AliasAgreement.CategoryB
open CategoryTheory MonoidalCategory Opposite
universe v u v₂ u₂
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: qt-def-comonoid-object-in-a-monoidal-category. -/
theorem comon_agreement (M : C) :
    ((∃ A : Comon C, A.X = M) ↔ Nonempty (ComonObj M)) ∧
      (Nonempty (ComonObj M) ↔ ∃ (δ : M ⟶ M ⊗ M) (ε : M ⟶ 𝟙_ C),
        δ ≫ δ ▷ M ≫ (α_ M M M).hom = δ ≫ M ◁ δ ∧
          δ ≫ ε ▷ M ≫ (λ_ M).hom = 𝟙 M ∧ δ ≫ M ◁ ε ≫ (ρ_ M).hom = 𝟙 M) := by
  first
  | exact Aliases.CategoryB.comon_agreement
      (M := M)
  | exact Aliases.CategoryB.comon_agreement
      (M := M) ..
  | (apply Aliases.CategoryB.comon_agreement <;> assumption)

end AliasAgreement.CategoryB

namespace AliasAgreement.CategoryC
open CategoryTheory MonoidalCategory
universe v₁ v₂ u₁ u₂
open Opposite MonObj ComonObj
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: qt-def-cocommutative-comonoid-object. -/
theorem isCommComonObj_value :
    (let P := MonTypeEquivalenceMon.inverse.obj (MonCat.of (Equiv.Perm (Fin 3)));
      ∃ _ : ComonObj (op P.X), Δ[op P.X] = μ[P.X].op ∧ ε[op P.X] = η[P.X].op ∧
        IsEmpty (IsCommComonObj (op P.X))) ∧
    (let N := MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ);
      ∃ _ : ComonObj (op N.X), Δ[op N.X] = μ[N.X].op ∧ ε[op N.X] = η[N.X].op ∧
        Nonempty (IsCommComonObj (op N.X))) := by
  first
  | exact Aliases.CategoryC.isCommComonObj_value
  | exact Aliases.CategoryC.isCommComonObj_value ..
  | (apply Aliases.CategoryC.isCommComonObj_value <;> assumption)

end AliasAgreement.CategoryC

namespace AliasAgreement.CategoryC
open CategoryTheory MonoidalCategory
universe v₁ v₂ u₁ u₂
open Opposite MonObj ComonObj
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: qt-def-homomorphism-of-comonoid-objects. -/
theorem isComonHom_value :
    (let N := MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ);
    let g : N.X ⟶ N.X := TypeCat.ofHom fun n : ℕ => (if n = 2 then 3 else n : ℕ);
    let z : N.X ⟶ N.X := TypeCat.ofHom fun _ : ℕ => (0 : ℕ);
    let q : N.X ⟶ N.X := TypeCat.ofHom fun n : ℕ => (n ^ 2 : ℕ);
    ∃ _ : ComonObj (op N.X), Δ[op N.X] = μ[N.X].op ∧ ε[op N.X] = η[N.X].op ∧
      (g.op ≫ ε = ε ∧ ¬ IsComonHom g.op ∧ ¬ ∃ f : Comon.Hom ⟨op N.X⟩ ⟨op N.X⟩, f.hom = g.op) ∧
      (z.op ≫ Δ = Δ ≫ (z.op ⊗ₘ z.op) ∧ ¬ IsComonHom z.op ∧
        ¬ ∃ f : Comon.Hom ⟨op N.X⟩ ⟨op N.X⟩, f.hom = z.op) ∧
      (q.op ≫ ε = ε ∧ q.op ≫ Δ = Δ ≫ (q.op ⊗ₘ q.op) ∧ IsComonHom q.op ∧
        ∃ f : Comon.Hom ⟨op N.X⟩ ⟨op N.X⟩, f.hom = q.op)) := by
  first
  | exact Aliases.CategoryC.isComonHom_value
  | exact Aliases.CategoryC.isComonHom_value ..
  | (apply Aliases.CategoryC.isComonHom_value <;> assumption)

end AliasAgreement.CategoryC

namespace CategoryTheory

open MonoidalCategory MonObj ComonObj

section GroupAlgebra

universe w

/-- A bialgebra `A` over a commutative ring `k` is a bimonoid object of `Vect_k` (`ModuleCat k`):
the unit and multiplication of the algebra `A`, the counit and comultiplication of the coalgebra
`A`; the four compatibility laws are the bialgebra axioms. -/
@[instance_reducible]
noncomputable def bialgebraBimonObj (k : Type w) [CommRing k] (A : Type w) [Ring A]
    [Bialgebra k A] : BimonObj (ModuleCat.of k A) :=
  { ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k A) with
    counit := ModuleCat.ofHom Coalgebra.counit
    comul := ModuleCat.ofHom Coalgebra.comul
    counit_comul := ModuleCat.hom_ext <| by simpa using! Coalgebra.rTensor_counit_comp_comul
    comul_counit := ModuleCat.hom_ext <| by simpa using! Coalgebra.lTensor_counit_comp_comul
    comul_assoc := ModuleCat.hom_ext Coalgebra.coassoc.symm
    mul_comul := by
      ext : 1
      refine TensorProduct.ext' fun x y => ?_
      rw [ModuleCat.MonoidalCategory.tensorμ_eq_tensorTensorTensorComm]
      show Coalgebra.comul (R := k) (x * y) = TensorProduct.map (LinearMap.mul' k A)
        (LinearMap.mul' k A) (TensorProduct.tensorTensorTensorComm k A A A A
          (Coalgebra.comul (R := k) x ⊗ₜ Coalgebra.comul (R := k) y))
      rw [Bialgebra.comul_mul]
      generalize Coalgebra.comul (R := k) x = u
      generalize Coalgebra.comul (R := k) y = v
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        induction v using TensorProduct.induction_on with
        | zero => simp
        | tmul c d => simp [Algebra.TensorProduct.tmul_mul_tmul]
        | add v v' hv hv' => simp_all [mul_add, TensorProduct.tmul_add]
      | add u u' hu hu' => simp_all [add_mul, TensorProduct.add_tmul]
    one_comul := by
      ext : 1
      refine LinearMap.ext_ring ?_
      show Coalgebra.comul (R := k) (algebraMap k A 1) =
        algebraMap k A 1 ⊗ₜ[k] algebraMap k A 1
      simp [Algebra.TensorProduct.one_def]
    mul_counit := by
      ext : 1
      refine TensorProduct.ext' fun x y => ?_
      show Coalgebra.counit (R := k) (x * y) =
        Coalgebra.counit (R := k) x * Coalgebra.counit (R := k) y
      exact Bialgebra.counit_mul x y
    one_counit := by
      ext : 1
      refine LinearMap.ext_ring ?_
      show Coalgebra.counit (R := k) (algebraMap k A 1) = 1
      simp }

/-- The group algebra `ℚ[S₃]` of the symmetric group on three letters, an object of `Vect_ℚ`;
it is not commutative, since the transpositions `(0 1)` and `(1 2)` do not commute. -/
noncomputable abbrev symGroupAlgebra : ModuleCat.{0} ℚ :=
  ModuleCat.of ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))

/-- The group algebra `ℚ[S₃]` as a bimonoid object of `Vect_ℚ`: multiplication of group
elements, unit `1`, comultiplication `g ↦ g ⊗ g` and counit `g ↦ 1` (Kock's bialgebra example
read through the group algebra). -/
@[instance_reducible]
noncomputable def symGroupAlgebraBimonObj : BimonObj symGroupAlgebra :=
  bialgebraBimonObj ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))

/-- In `Vect_ℚ` with `A = B = ℚ[S₃]`, a noncommutative monoid, the tensor-product
multiplication on `A ⊗ B` is `(a ⊗ b) ⊗ (c ⊗ d) ↦ (a * c) ⊗ (b * d)`: the braiding swaps the
middle factors `b` and `c`. Two refusals at `s = (0 1)`, `t = (1 2)`: the value at
`(s ⊗ 1) ⊗ (t ⊗ 1)` is not the unswapped `(s * 1) ⊗ (t * 1)`, nor the reversed `(t * s) ⊗ 1`.
See more: Lauda–Pfeiffer, Open-closed strings, p. 7, formulas (2.10)–(2.11).
Catalogue: qt-con-tensor-product-of-algebra-monoid-objects. -/
theorem tensorObj_mul_symGroupAlgebra :
    (letI := symGroupAlgebraBimonObj
    (∀ a b c d : symGroupAlgebra,
      μ[symGroupAlgebra ⊗ symGroupAlgebra].hom ((a ⊗ₜ b) ⊗ₜ (c ⊗ₜ d)) = (a * c) ⊗ₜ (b * d)) ∧
    (let s : symGroupAlgebra := MonoidAlgebra.single (Equiv.swap 0 1) 1
     let t : symGroupAlgebra := MonoidAlgebra.single (Equiv.swap 1 2) 1
     μ[symGroupAlgebra ⊗ symGroupAlgebra].hom ((s ⊗ₜ 1) ⊗ₜ (t ⊗ₜ 1)) ≠ (s * 1) ⊗ₜ (t * 1) ∧
       μ[symGroupAlgebra ⊗ symGroupAlgebra].hom ((s ⊗ₜ 1) ⊗ₜ (t ⊗ₜ 1)) ≠
         (t * s) ⊗ₜ (1 * 1))) := by
  let _ := symGroupAlgebraBimonObj
  refine ⟨fun a b c d => rfl, ?_⟩
  intro s t
  let φ : MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) →ₗ[ℚ] ℚ :=
    (Finsupp.lapply (Equiv.swap 0 1 * Equiv.swap 1 2)) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap
  let ψ : MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) →ₗ[ℚ] ℚ :=
    (Finsupp.lapply 1) ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap
  let Φ := (TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ TensorProduct.map φ ψ
  have hmul : μ[symGroupAlgebra ⊗ symGroupAlgebra].hom ((s ⊗ₜ 1) ⊗ₜ (t ⊗ₜ 1)) =
      (s * t) ⊗ₜ (1 * 1) := rfl
  rw [hmul]
  constructor
  · intro h
    have := congrArg Φ h
    simp [Φ, φ, ψ, s, t] at this
  · intro h
    have := congrArg Φ h
    simp [Φ, φ, ψ, s, t, Finsupp.single_apply] at this
    exact absurd this (by decide)

/-- The group algebra `ℚ[S₃]` is a bimonoid of `Vect_ℚ` whose structure maps are those of the
bialgebra `ℚ[S₃]`: `Δ g = g ⊗ g`, `ε g = 1`, `μ (g ⊗ h) = g h`, and the right side of the law
`μ ≫ Δ = (Δ ⊗ Δ) ≫ tensorμ ≫ (μ ⊗ μ)` sends `g ⊗ h` to `g h ⊗ g h`. Three refusals at
`s = (0 1)`, `t = (1 2)`: the multiplication is not commutative; `Δ s` is not the primitive
`s ⊗ 1 + 1 ⊗ s`; and the law without the middle swap, `(Δ ⊗ Δ) ≫ (μ ⊗ μ)`, differs from
`μ ≫ Δ` at `s ⊗ t`.
See more: Kock, Frobenius algebras and 2D TQFTs (notes), §3.4.3.
Catalogue: qt-def-bimonoid-object. -/
theorem bimonObj_symGroupAlgebra :
    (letI := symGroupAlgebraBimonObj
    (∀ g h : Equiv.Perm (Fin 3),
      Δ[symGroupAlgebra].hom (MonoidAlgebra.single g 1) =
          MonoidAlgebra.single g 1 ⊗ₜ MonoidAlgebra.single g 1 ∧
        ε[symGroupAlgebra].hom (MonoidAlgebra.single g 1) = 1 ∧
        μ[symGroupAlgebra].hom (MonoidAlgebra.single g 1 ⊗ₜ MonoidAlgebra.single h 1) =
          MonoidAlgebra.single (g * h) 1 ∧
        ((Δ[symGroupAlgebra] ⊗ₘ Δ[symGroupAlgebra]) ≫
            tensorμ symGroupAlgebra symGroupAlgebra symGroupAlgebra symGroupAlgebra ≫
            (μ[symGroupAlgebra] ⊗ₘ μ[symGroupAlgebra])).hom
          (MonoidAlgebra.single g 1 ⊗ₜ MonoidAlgebra.single h 1) =
          MonoidAlgebra.single (g * h) 1 ⊗ₜ MonoidAlgebra.single (g * h) 1) ∧
    (let s : symGroupAlgebra := MonoidAlgebra.single (Equiv.swap 0 1) 1
     let t : symGroupAlgebra := MonoidAlgebra.single (Equiv.swap 1 2) 1
     μ[symGroupAlgebra].hom (s ⊗ₜ t) ≠ μ[symGroupAlgebra].hom (t ⊗ₜ s) ∧
       Δ[symGroupAlgebra].hom s ≠ s ⊗ₜ 1 + 1 ⊗ₜ s ∧
       ((Δ[symGroupAlgebra] ⊗ₘ Δ[symGroupAlgebra]) ≫
           (μ[symGroupAlgebra] ⊗ₘ μ[symGroupAlgebra])).hom (s ⊗ₜ t) ≠
         (μ[symGroupAlgebra] ≫ Δ[symGroupAlgebra]).hom (s ⊗ₜ t))) := by
  let _ := symGroupAlgebraBimonObj
  have hΔ : ∀ g : Equiv.Perm (Fin 3), Δ[symGroupAlgebra].hom (MonoidAlgebra.single g 1) =
      MonoidAlgebra.single g 1 ⊗ₜ MonoidAlgebra.single g 1 := fun g => by
    show Coalgebra.comul (R := ℚ) (MonoidAlgebra.single g (1 : ℚ)) = _
    simp
  refine ⟨fun g h => ⟨hΔ g, ?_, ?_, ?_⟩, ?_⟩
  · show Coalgebra.counit (R := ℚ) (MonoidAlgebra.single g (1 : ℚ)) = 1
    simp
  · show MonoidAlgebra.single g (1 : ℚ) * MonoidAlgebra.single h 1 = _
    simp
  · rw [← BimonObj.mul_comul]
    show Coalgebra.comul (R := ℚ)
      (MonoidAlgebra.single g (1 : ℚ) * MonoidAlgebra.single h 1) = _
    simp
  intro s t
  have hμ : ∀ x y : symGroupAlgebra, μ[symGroupAlgebra].hom (x ⊗ₜ y) = x * y :=
    fun _ _ => rfl
  let Φ : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) →
      TensorProduct ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))
        (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) →ₗ[ℚ] ℚ := fun p q =>
    (TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ TensorProduct.map
      ((Finsupp.lapply p) ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap)
      ((Finsupp.lapply q) ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap)
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [hμ, hμ] at h
    have := congrArg (fun x => x.coeff (Equiv.swap 0 1 * Equiv.swap 1 2)) h
    simp [s, t, Finsupp.single_apply] at this
    exact absurd this (by decide)
  · intro h
    simp only [s] at h
    rw [hΔ] at h
    have := congrArg (Φ (Equiv.swap 0 1) 1) h
    simp [Φ] at this
  · intro h
    have h' : μ[symGroupAlgebra].hom (Δ[symGroupAlgebra].hom s) ⊗ₜ
        μ[symGroupAlgebra].hom (Δ[symGroupAlgebra].hom t) = Δ[symGroupAlgebra].hom (s * t) := h
    simp only [s, t] at h'
    rw [hΔ, hΔ, hμ, hμ] at h'
    simp only [MonoidAlgebra.single_mul_single] at h'
    rw [show ((1 : ℚ) * 1) = 1 from mul_one 1, hΔ] at h'
    have := congrArg (Φ (Equiv.swap 0 1 * Equiv.swap 1 2) (Equiv.swap 0 1 * Equiv.swap 1 2)) h'
    simp [Φ, Finsupp.single_apply] at this
    exact absurd this (by decide)

/-- Homomorphisms of monoid objects at the noncommutative monoid `ℚ[S₃]` of `Vect_ℚ`. The map
induced by conjugation with `(0 1)` is a homomorphism, and it is not the identity. The linear
map induced by `g ↦ g⁻¹` keeps the unit square but is not a homomorphism (it reverses
products); the zero map keeps the multiplication square but is not a homomorphism.
See more: Kock, Frobenius algebras and 2D TQFTs (notes), §3.3.2.
Catalogue: qt-def-homomorphism-of-monoid-objects. -/
theorem isMonHom_symGroupAlgebra :
    (letI := symGroupAlgebraBimonObj
    let f : symGroupAlgebra ⟶ symGroupAlgebra := ModuleCat.ofHom
      (MonoidAlgebra.mapDomainAlgHom ℚ ℚ (MulAut.conj (Equiv.swap (0 : Fin 3) 1)).toMonoidHom
        ).toLinearMap
    let r : symGroupAlgebra ⟶ symGroupAlgebra := ModuleCat.ofHom
      (MonoidAlgebra.mapDomainLinearMap ℚ ℚ fun g : Equiv.Perm (Fin 3) => g⁻¹)
    (IsMonHom f ∧ f.hom (MonoidAlgebra.single (Equiv.swap 1 2) 1) ≠
        MonoidAlgebra.single (Equiv.swap 1 2) 1) ∧
      (η[symGroupAlgebra] ≫ r = η[symGroupAlgebra] ∧ ¬ IsMonHom r) ∧
      (μ[symGroupAlgebra] ≫ (0 : symGroupAlgebra ⟶ symGroupAlgebra) =
          ((0 : symGroupAlgebra ⟶ symGroupAlgebra) ⊗ₘ 0) ≫ μ[symGroupAlgebra] ∧
        ¬ IsMonHom (0 : symGroupAlgebra ⟶ symGroupAlgebra))) := by
  let _ := symGroupAlgebraBimonObj
  intro f r
  have hr1 : η[symGroupAlgebra] ≫ r = η[symGroupAlgebra] := by
    ext : 1
    refine LinearMap.ext_ring ?_
    show MonoidAlgebra.mapDomainLinearMap ℚ ℚ (fun g : Equiv.Perm (Fin 3) => g⁻¹)
      (algebraMap ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) 1) = algebraMap ℚ _ 1
    simp [MonoidAlgebra.mapDomainLinearMap_single]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨hr1, ?_⟩, ⟨?_, ?_⟩⟩
  · ext : 1
    refine LinearMap.ext_ring ?_
    exact (MonoidAlgebra.mapDomainAlgHom ℚ ℚ
      (MulAut.conj (Equiv.swap (0 : Fin 3) 1)).toMonoidHom).commutes 1
  · ext : 1
    refine TensorProduct.ext' fun x y => ?_
    exact map_mul (MonoidAlgebra.mapDomainAlgHom ℚ ℚ
      (MulAut.conj (Equiv.swap (0 : Fin 3) 1)).toMonoidHom) x y
  · intro h
    have h' : MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 *
        (Equiv.swap 0 1)⁻¹) (1 : ℚ) = MonoidAlgebra.single (Equiv.swap 1 2) 1 := by
      simpa [f] using h
    have := congrArg (fun x => x.coeff (Equiv.swap 1 2)) h'
    simp [Finsupp.single_apply] at this
    exact absurd this (by decide)
  · intro h
    have := congrArg (fun φ => φ.hom (MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : ℚ) ⊗ₜ
      MonoidAlgebra.single (Equiv.swap 1 2) (1 : ℚ))) h.mul_hom
    change MonoidAlgebra.mapDomainLinearMap ℚ ℚ (fun g : Equiv.Perm (Fin 3) => g⁻¹)
        (MonoidAlgebra.single (Equiv.swap 0 1) 1 * MonoidAlgebra.single (Equiv.swap 1 2) 1) =
      MonoidAlgebra.mapDomainLinearMap ℚ ℚ (fun g : Equiv.Perm (Fin 3) => g⁻¹)
          (MonoidAlgebra.single (Equiv.swap 0 1) 1) *
        MonoidAlgebra.mapDomainLinearMap ℚ ℚ (fun g : Equiv.Perm (Fin 3) => g⁻¹)
          (MonoidAlgebra.single (Equiv.swap 1 2) 1) at this
    simp only [MonoidAlgebra.single_mul_single, MonoidAlgebra.mapDomainLinearMap_single] at this
    have := congrArg (fun x => x.coeff (Equiv.swap 0 1 * Equiv.swap 1 2)) this
    simp [Finsupp.single_apply] at this
    exact absurd this (by decide)
  · ext : 1
    refine TensorProduct.ext' fun x y => ?_
    show (0 : MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) = μ[symGroupAlgebra].hom (0 ⊗ₜ 0)
    simp
  · intro h
    have := congrArg (fun φ => φ.hom (1 : ℚ)) h.one_hom
    change (0 : MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) = algebraMap ℚ _ 1 at this
    have := congrArg (fun x => x.coeff 1) this
    simp at this

/-- The comonoid `ℚ[S₃]` of `Vect_ℚ` (`Δ g = g ⊗ g`, `ε g = 1`) satisfies the left counit law
`Δ ≫ ε ▷ A = λ⁻¹` at every group element. Non-example: the functional
`ε'` that takes the coefficient of the identity element (the nearest wrong counit, `1` at the
identity and `0` at other elements) breaks the law at `s = (0 1)`.
See more: Kock, Frobenius algebras and 2D TQFTs (notes), §3.4.1.
Catalogue: qt-def-comonoid-object-in-a-monoidal-category. -/
theorem comonObj_symGroupAlgebra_counit :
    (letI := symGroupAlgebraBimonObj
    let e' : symGroupAlgebra ⟶ 𝟙_ (ModuleCat.{0} ℚ) := ModuleCat.ofHom
      ((Finsupp.lapply 1) ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap)
    (∀ g : Equiv.Perm (Fin 3),
      (Δ[symGroupAlgebra] ≫ ε[symGroupAlgebra] ▷ symGroupAlgebra).hom
          (MonoidAlgebra.single g 1) =
        (λ_ symGroupAlgebra).inv.hom (MonoidAlgebra.single g 1)) ∧
      (Δ[symGroupAlgebra] ≫ e' ▷ symGroupAlgebra).hom
          (MonoidAlgebra.single (Equiv.swap 0 1) 1) ≠
        (λ_ symGroupAlgebra).inv.hom (MonoidAlgebra.single (Equiv.swap 0 1) 1)) := by
  let _ := symGroupAlgebraBimonObj
  intro e'
  refine ⟨fun g => by rw [ComonObj.counit_comul], ?_⟩
  intro h
  have hs : Δ[symGroupAlgebra].hom (MonoidAlgebra.single (Equiv.swap 0 1) 1) =
      MonoidAlgebra.single (Equiv.swap 0 1) 1 ⊗ₜ MonoidAlgebra.single (Equiv.swap 0 1) 1 := by
    show Coalgebra.comul (R := ℚ) (MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : ℚ)) = _
    simp
  change (e' ▷ symGroupAlgebra).hom
      (Δ[symGroupAlgebra].hom (MonoidAlgebra.single (Equiv.swap 0 1) 1)) = _ at h
  rw [hs] at h
  change e'.hom (MonoidAlgebra.single (Equiv.swap 0 1) 1) ⊗ₜ
      MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : ℚ) =
    (1 : ℚ) ⊗ₜ MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : ℚ) at h
  have := congrArg (TensorProduct.lid ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) h
  simp [e'] at this
  have := congrArg (fun x => x.coeff (Equiv.swap (0 : Fin 3) 1)) this
  simp at this

end GroupAlgebra

section TensorMulBraided

universe v u

/-- In a braided monoidal category, the multiplication of the tensor product `M ⊗ N` of two
monoid objects is `tensorμ M N M N ≫ (μ ⊗ₘ μ)`, and `tensorμ M N M N` reassociates
`(M ⊗ N) ⊗ (M ⊗ N)` to `M ⊗ ((N ⊗ M) ⊗ N)`, swaps the middle factors by the braiding
`(β_ N M).hom` (not by `(β_ M N).inv`, which differs from it when the braiding is not
symmetric) and reassociates back to `(M ⊗ M) ⊗ (N ⊗ N)`.
See more: Lauda–Pfeiffer, Open-closed strings, p. 7, formulas (2.10)–(2.11).
Catalogue: qt-con-tensor-product-of-algebra-monoid-objects. -/
theorem tensorObj_mul_braided {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (M N : C) [MonObj M] [MonObj N] :
    μ[M ⊗ N] = tensorμ M N M N ≫ (μ[M] ⊗ₘ μ[N]) ∧
      tensorμ M N M N = (α_ M N (M ⊗ N)).hom ≫ M ◁ (α_ N M N).inv ≫
        M ◁ (β_ N M).hom ▷ N ≫ M ◁ (α_ M N N).hom ≫ (α_ M M (N ⊗ N)).inv :=
  ⟨rfl, rfl⟩

/-- The unfolded multiplication of the tensor product, at the monoid object of the category of
types given by the noncommutative group `S₃ = Equiv.Perm (Fin 3)`: the multiplication of
`S₃ ⊗ S₃` is the reassociation, the braiding `(β_ S₃ S₃).hom` on the middle factors, the
reassociation back and `μ ⊗ₘ μ`, so `((a, b), (c, d)) ↦ (a * c, b * d)`. The product in the
opposite order, `((a, b), (c, d)) ↦ (c * a, d * b)`, is also a monoid structure on `S₃ ⊗ S₃`,
and it differs from this one at `a = (0 1)`, `c = (1 2)`.
See more: Lauda–Pfeiffer, Open-closed strings, p. 7, formulas (2.10)–(2.11).
Catalogue: qt-con-tensor-product-of-algebra-monoid-objects. -/
theorem tensorObj_mul_permType_unfolded :
    (let P := MonTypeEquivalenceMon.inverse.obj (MonCat.of (Equiv.Perm (Fin 3)));
      μ[P.X ⊗ P.X] =
        (α_ P.X P.X (P.X ⊗ P.X)).hom ≫ P.X ◁ (α_ P.X P.X P.X).inv ≫
          P.X ◁ (β_ P.X P.X).hom ▷ P.X ≫ P.X ◁ (α_ P.X P.X P.X).hom ≫
          (α_ P.X P.X (P.X ⊗ P.X)).inv ≫ (μ[P.X] ⊗ₘ μ[P.X])) :=
  rfl

end TensorMulBraided

section ZeroModuleOneCounit

/-- The law `η ≫ ε = 𝟙 (𝟙_ C)` of a bimonoid object (Kock's `η ; ε = id_I`) does not follow
from the other three. On the zero module `Z` of `Vect_ℚ` (`ModuleCat ℚ`) the zero maps make a
monoid `(μ, η)` and a comonoid `(Δ, ε)` satisfying `mul_comul`, `one_comul` and `mul_counit`,
while `η ≫ ε` is the zero endomorphism of `ℚ`, not the identity; and `Z` carries no bimonoid
structure at all.
See more: Kock, Frobenius algebras and 2D TQFTs (notes), §3.4.3.
Catalogue: qt-def-bimonoid-object. -/
theorem bimonObj_zeroModule_one_counit :
    (let Z : ModuleCat.{0} ℚ := ModuleCat.of ℚ PUnit
    ∃ (_ : MonObj Z) (_ : ComonObj Z),
      μ[Z] ≫ Δ[Z] = (Δ[Z] ⊗ₘ Δ[Z]) ≫ tensorμ Z Z Z Z ≫ (μ[Z] ⊗ₘ μ[Z]) ∧
        η[Z] ≫ Δ[Z] = η[Z ⊗ Z] ∧
        μ[Z] ≫ ε[Z] = ε[Z ⊗ Z] ∧
        η[Z] ≫ ε[Z] ≠ 𝟙 (𝟙_ (ModuleCat.{0} ℚ))) ∧
    IsEmpty (BimonObj (ModuleCat.of ℚ PUnit : ModuleCat.{0} ℚ)) := by
  let Z : ModuleCat.{0} ℚ := ModuleCat.of ℚ PUnit
  have hZ : ∀ z : Z, z = 0 := fun z => Subsingleton.elim z 0
  have hZZ : ∀ z : (Z ⊗ Z : ModuleCat.{0} ℚ), z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul x y => rw [hZ x, TensorProduct.zero_tmul]
    | add a b ha hb => rw [ha, hb, add_zero]
  have into : ∀ {X : ModuleCat.{0} ℚ} (f g : X ⟶ Z), f = g := fun f g =>
    ModuleCat.hom_ext (LinearMap.ext fun x => (hZ _).trans (hZ _).symm)
  have intoZZ : ∀ {X : ModuleCat.{0} ℚ} (f g : X ⟶ Z ⊗ Z), f = g := fun f g =>
    ModuleCat.hom_ext (LinearMap.ext fun x => (hZZ _).trans (hZZ _).symm)
  have fromZZ : ∀ {X : ModuleCat.{0} ℚ} (f g : Z ⊗ Z ⟶ X), f = g := fun f g =>
    ModuleCat.hom_ext (LinearMap.ext fun x => by rw [hZZ x, map_zero, map_zero])
  have unit : ∀ (e : 𝟙_ (ModuleCat.{0} ℚ) ⟶ Z) (c : Z ⟶ 𝟙_ (ModuleCat.{0} ℚ)),
      e ≫ c ≠ 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) := fun e c h => by
    have h1 := congrArg (fun φ => φ.hom (1 : ℚ)) h
    change c.hom (e.hom (1 : ℚ)) = (1 : ℚ) at h1
    rw [hZ (e.hom (1 : ℚ)), map_zero] at h1
    exact (zero_ne_one : (0 : ℚ) ≠ 1) h1
  let hM : MonObj Z :=
    { one := 0
      mul := 0
      one_mul := into _ _
      mul_one := into _ _
      mul_assoc := into _ _ }
  let hC : ComonObj Z :=
    { counit := 0
      comul := 0
      counit_comul := ModuleCat.hom_ext (LinearMap.ext fun x => by
        rw [hZ x, map_zero, map_zero])
      comul_counit := ModuleCat.hom_ext (LinearMap.ext fun x => by
        rw [hZ x, map_zero, map_zero])
      comul_assoc := ModuleCat.hom_ext (LinearMap.ext fun x => by
        rw [hZ x, map_zero, map_zero]) }
  refine ⟨⟨hM, hC, intoZZ _ _, intoZZ _ _, fromZZ _ _, unit _ _⟩, ⟨fun B => ?_⟩⟩
  exact unit _ _ (BimonObj.one_counit (M := Z))

end ZeroModuleOneCounit

end CategoryTheory

namespace ComonAgreement

open CategoryTheory MonoidalCategory Opposite MonObj ComonObj

universe v u

/-- Agreement with Mathlib for homomorphisms of monoid objects: a morphism `f : A ⟶ B` of monoid
objects is a homomorphism (`CategoryTheory.IsMonHom f`) exactly when it satisfies Kock's unit
square `η ≫ f = η` and multiplication square `μ ≫ f = (f ⊗ₘ f) ≫ μ`, and a bundled morphism
`CategoryTheory.Mon.Hom A B` with underlying map `f` exists exactly when `f` is a homomorphism.
Node: qt-def-homomorphism-of-monoid-objects. -/
theorem isMonHom_agreement {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (A B : CategoryTheory.Mon C) (f : A.X ⟶ B.X) :
    (CategoryTheory.IsMonHom f ↔ η[A.X] ≫ f = η[B.X] ∧ μ[A.X] ≫ f = (f ⊗ₘ f) ≫ μ[B.X]) ∧
      ((∃ g : CategoryTheory.Mon.Hom A B, g.hom = f) ↔ CategoryTheory.IsMonHom f) := by
  refine ⟨⟨fun h => ⟨h.one_hom, h.mul_hom⟩, fun h => ⟨h.1, h.2⟩⟩, ⟨?_, fun h => ⟨⟨f⟩, rfl⟩⟩⟩
  rintro ⟨g, rfl⟩
  exact g.isMonHom_hom

/-- Agreement with Mathlib for the category of monoid objects `CategoryTheory.Mon C`: its objects
are the objects of `C` with a monoid structure, its morphisms are the bundled homomorphisms
`CategoryTheory.Mon.Hom`, and identities and composition are those of `C`.
Node: qt-con-category-of-monoid-objects. -/
theorem mon_agreement {C : Type u} [Category.{v} C] [MonoidalCategory C] :
    (∀ M : C, (∃ A : CategoryTheory.Mon C, A.X = M) ↔ Nonempty (MonObj M)) ∧
      (∀ A B : CategoryTheory.Mon C, (A ⟶ B) = CategoryTheory.Mon.Hom A B) ∧
      (∀ A : CategoryTheory.Mon C, (𝟙 A : CategoryTheory.Mon.Hom A A).hom = 𝟙 A.X) ∧
      ∀ {A B D : CategoryTheory.Mon C} (f : A ⟶ B) (g : B ⟶ D),
        (f ≫ g).hom = f.hom ≫ g.hom := by
  refine ⟨fun M => ⟨?_, ?_⟩, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  · rintro ⟨A, rfl⟩
    exact ⟨A.mon⟩
  · rintro ⟨i⟩
    exact ⟨@CategoryTheory.Mon.mk C _ _ M i, rfl⟩

/-- Agreement with Mathlib for the tensor product of two monoid objects in a braided category:
Mathlib's instance `CategoryTheory.MonObj.tensorObj.instTensorObj` on `M ⊗ N` has
multiplication `tensorμ M N M N ≫ (μ ⊗ₘ μ)` (Lauda–Pfeiffer's (2.10)) and unit
`λ⁻¹ ≫ (η ⊗ₘ η)` (their (2.11)), and the tensor product of the bundled objects
`CategoryTheory.Mon.mk M` and `CategoryTheory.Mon.mk N` lies over `M ⊗ N`.
Node: qt-con-tensor-product-of-algebra-monoid-objects. -/
theorem tensorObj_agreement {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (M N : C) [MonObj M] [MonObj N] :
    (letI : MonObj (M ⊗ N) := CategoryTheory.MonObj.tensorObj.instTensorObj
    μ[M ⊗ N] = tensorμ M N M N ≫ (μ[M] ⊗ₘ μ[N]) ∧
      η[M ⊗ N] = (λ_ (𝟙_ C)).inv ≫ (η[M] ⊗ₘ η[N])) ∧
    (CategoryTheory.Mon.mk M ⊗ CategoryTheory.Mon.mk N).X = M ⊗ N :=
  ⟨⟨rfl, rfl⟩, rfl⟩

/-- Agreement with Mathlib for homomorphisms of comonoid objects, restated beside the standing
row with the Mathlib notions named in the statement: in the opposite of the category of types,
at the comonoid given by the monoid `ℕ`, the map `n ↦ if n = 2 then 3 else n` keeps the counit
and is not a homomorphism (`CategoryTheory.IsComonHom`) nor the map of any bundled morphism
(`CategoryTheory.Comon.Hom`); the zero map keeps the comultiplication and is neither; the map
`n ↦ n ^ 2` is both.
Node: qt-def-homomorphism-of-comonoid-objects. -/
theorem isComonHom_value_agreement :
    (let N := MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ);
    let g : N.X ⟶ N.X := TypeCat.ofHom fun n : ℕ => (if n = 2 then 3 else n : ℕ);
    let z : N.X ⟶ N.X := TypeCat.ofHom fun _ : ℕ => (0 : ℕ);
    let q : N.X ⟶ N.X := TypeCat.ofHom fun n : ℕ => (n ^ 2 : ℕ);
    ∃ _ : ComonObj (op N.X), Δ[op N.X] = μ[N.X].op ∧ ε[op N.X] = η[N.X].op ∧
      (g.op ≫ ε = ε ∧ ¬ CategoryTheory.IsComonHom g.op ∧
        ¬ ∃ f : CategoryTheory.Comon.Hom ⟨op N.X⟩ ⟨op N.X⟩, f.hom = g.op) ∧
      (z.op ≫ Δ = Δ ≫ (z.op ⊗ₘ z.op) ∧ ¬ CategoryTheory.IsComonHom z.op ∧
        ¬ ∃ f : CategoryTheory.Comon.Hom ⟨op N.X⟩ ⟨op N.X⟩, f.hom = z.op) ∧
      (q.op ≫ ε = ε ∧ q.op ≫ Δ = Δ ≫ (q.op ⊗ₘ q.op) ∧ CategoryTheory.IsComonHom q.op ∧
        ∃ f : CategoryTheory.Comon.Hom ⟨op N.X⟩ ⟨op N.X⟩, f.hom = q.op)) :=
  AliasAgreement.CategoryC.isComonHom_value

/-- Agreement with Mathlib for the category of comonoid objects `CategoryTheory.Comon C`: its
morphisms are the bundled homomorphisms `CategoryTheory.Comon.Hom`, a morphism of `C` underlies
one exactly when it keeps the counit and the comultiplication, and identities and composition
are those of `C`.
Node: qt-con-category-of-comonoid-objects. -/
theorem comon_category_agreement {C : Type u} [Category.{v} C] [MonoidalCategory C] :
    (∀ A B : CategoryTheory.Comon C, (A ⟶ B) = CategoryTheory.Comon.Hom A B) ∧
      (∀ (A B : CategoryTheory.Comon C) (f : A.X ⟶ B.X),
        (∃ g : A ⟶ B, g.hom = f) ↔ f ≫ ε[B.X] = ε[A.X] ∧ f ≫ Δ[B.X] = Δ[A.X] ≫ (f ⊗ₘ f)) ∧
      (∀ A : CategoryTheory.Comon C, (𝟙 A : CategoryTheory.Comon.Hom A A).hom = 𝟙 A.X) ∧
      ∀ {A B D : CategoryTheory.Comon C} (f : A ⟶ B) (g : B ⟶ D),
        (f ≫ g).hom = f.hom ≫ g.hom := by
  refine ⟨fun _ _ => rfl, fun A B f => ⟨?_, ?_⟩, fun _ => rfl, fun _ _ => rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨IsComonHom.hom_counit _, IsComonHom.hom_comul _⟩
  · intro h
    exact ⟨CategoryTheory.Comon.Hom.mk' f h.1 h.2, rfl⟩

/-- Agreement with Mathlib for cocommutative comonoid objects, restated beside the standing row
with the Mathlib notion named in the statement: in the opposite of the category of types, the
comonoid given by the noncommutative monoid `Equiv.Perm (Fin 3)` is not cocommutative
(`CategoryTheory.IsCommComonObj`), and the comonoid given by the monoid `ℕ` is.
Node: qt-def-cocommutative-comonoid-object. -/
theorem isCommComonObj_value_agreement :
    (let P := MonTypeEquivalenceMon.inverse.obj (MonCat.of (Equiv.Perm (Fin 3)));
      ∃ _ : ComonObj (op P.X), Δ[op P.X] = μ[P.X].op ∧ ε[op P.X] = η[P.X].op ∧
        IsEmpty (CategoryTheory.IsCommComonObj (op P.X))) ∧
    (let N := MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ);
      ∃ _ : ComonObj (op N.X), Δ[op N.X] = μ[N.X].op ∧ ε[op N.X] = η[N.X].op ∧
        Nonempty (CategoryTheory.IsCommComonObj (op N.X))) :=
  AliasAgreement.CategoryC.isCommComonObj_value

/-- Agreement with Mathlib for the category of cocommutative comonoid objects
`CategoryTheory.CommComon C` in a braided category: its objects are the objects of `C` with a
cocommutative comonoid structure, and a morphism of `C` underlies a morphism of
`CategoryTheory.CommComon C` exactly when it is a homomorphism of comonoid objects (a full
subcategory of the comonoids).
Node: qt-con-category-of-cocommutative-comonoid-objects. -/
theorem commComon_agreement {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] :
    (∀ M : C, (∃ A : CategoryTheory.CommComon C, A.X = M) ↔
      ∃ _ : ComonObj M, Nonempty (CategoryTheory.IsCommComonObj M)) ∧
    ∀ (A B : CategoryTheory.CommComon C) (f : A.X ⟶ B.X),
      (∃ g : A ⟶ B, g.hom.hom = f) ↔ CategoryTheory.IsComonHom f := by
  refine ⟨fun M => ⟨?_, ?_⟩, fun A B f => ⟨?_, ?_⟩⟩
  · rintro ⟨A, rfl⟩
    exact ⟨A.comon, ⟨A.comm⟩⟩
  · rintro ⟨i, ⟨j⟩⟩
    exact ⟨@CategoryTheory.CommComon.mk C _ _ _ M i j, rfl⟩
  · rintro ⟨g, rfl⟩
    exact g.hom.isComonHom_hom
  · intro h
    exact ⟨⟨CategoryTheory.Comon.Hom.mk' f h.hom_counit h.hom_comul⟩, rfl⟩

/-- Agreement with Mathlib for bimonoid objects in a braided category: for a bimonoid object
`M` (`CategoryTheory.BimonObj M`) the comultiplication and the counit are homomorphisms of
monoid objects (Kock's reading of the four laws), and the bundled object
`CategoryTheory.Bimon.mk' M` of `CategoryTheory.Bimon C` lies over `M` with the same
comultiplication and counit.
Node: qt-def-bimonoid-object. -/
theorem bimon_agreement {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    (M : C) [CategoryTheory.BimonObj M] :
    CategoryTheory.IsMonHom Δ[M] ∧ CategoryTheory.IsMonHom ε[M] ∧
      (CategoryTheory.Bimon.mk' M).X.X = M ∧
      (ComonObj.comul (self := CategoryTheory.Comon.comon (CategoryTheory.Bimon.mk' M))).hom =
        Δ[M] ∧
      (ComonObj.counit (self := CategoryTheory.Comon.comon (CategoryTheory.Bimon.mk' M))).hom =
        ε[M] :=
  ⟨⟨BimonObj.one_comul M, BimonObj.mul_comul M⟩, ⟨BimonObj.one_counit M, BimonObj.mul_counit M⟩,
    rfl, rfl, rfl⟩

section MathlibNamesInStatement

/-- Agreement with Mathlib for the tensor product of two monoid objects in a braided category,
with Mathlib's instance `CategoryTheory.MonObj.tensorObj.instTensorObj` on `M ⊗ N` passed
explicitly: its multiplication is `tensorμ M N M N ≫ (μ ⊗ₘ μ)` (Lauda–Pfeiffer's (2.10)), its
unit is `λ⁻¹ ≫ (η ⊗ₘ η)` (their (2.11)), and the tensor product of the bundled objects
`CategoryTheory.Mon.mk M` and `CategoryTheory.Mon.mk N` lies over `M ⊗ N`. The same statement as
`tensorObj_agreement`, with its local instance unfolded.
Catalogue: qt-con-tensor-product-of-algebra-monoid-objects. -/
theorem tensorObj_instance_agreement {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (M N : C) [MonObj M] [MonObj N] :
    (@MonObj.mul C _ _ (M ⊗ N)
        (@CategoryTheory.MonObj.tensorObj.instTensorObj C _ _ _ M N _ _) =
        tensorμ M N M N ≫ (μ[M] ⊗ₘ μ[N]) ∧
      @MonObj.one C _ _ (M ⊗ N)
        (@CategoryTheory.MonObj.tensorObj.instTensorObj C _ _ _ M N _ _) =
        (λ_ (𝟙_ C)).inv ≫ (η[M] ⊗ₘ η[N])) ∧
    (CategoryTheory.Mon.mk M ⊗ CategoryTheory.Mon.mk N).X = M ⊗ N :=
  tensorObj_agreement M N

/-- The statement of `tensorObj_agreement`, with its local instance, follows from the form with
the instance passed explicitly. -/
example {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (M N : C) [MonObj M] [MonObj N] :
    (letI : MonObj (M ⊗ N) := CategoryTheory.MonObj.tensorObj.instTensorObj
    μ[M ⊗ N] = tensorμ M N M N ≫ (μ[M] ⊗ₘ μ[N]) ∧
      η[M ⊗ N] = (λ_ (𝟙_ C)).inv ≫ (η[M] ⊗ₘ η[N])) ∧
    (CategoryTheory.Mon.mk M ⊗ CategoryTheory.Mon.mk N).X = M ⊗ N :=
  tensorObj_instance_agreement M N

/-- Agreement with Mathlib for homomorphisms of comonoid objects, with the local names of the
definition unfolded: in the opposite of the category of types, at the comonoid given by the
monoid `ℕ`, the map `n ↦ if n = 2 then 3 else n` keeps the counit and is not a homomorphism
(`CategoryTheory.IsComonHom`) nor the map of any bundled morphism (`CategoryTheory.Comon.Hom`);
the zero map keeps the comultiplication and is neither; the map `n ↦ n ^ 2` is both.
Catalogue: qt-def-homomorphism-of-comonoid-objects. -/
theorem isComonHom_named_agreement :
    ∃ _ : ComonObj (op (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X),
      Δ[op (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X] =
          μ[(MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X].op ∧
        ε[op (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X] =
          η[(MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X].op ∧
      ((TypeCat.ofHom (fun n : ℕ => (if n = 2 then 3 else n : ℕ)) :
            (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X ⟶
              (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X).op ≫ ε = ε ∧
        ¬ CategoryTheory.IsComonHom
          (TypeCat.ofHom (fun n : ℕ => (if n = 2 then 3 else n : ℕ)) :
            (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X ⟶
              (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X).op ∧
        ¬ ∃ f : CategoryTheory.Comon.Hom ⟨op (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X⟩
            ⟨op (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X⟩,
          f.hom = (TypeCat.ofHom (fun n : ℕ => (if n = 2 then 3 else n : ℕ)) :
            (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X ⟶
              (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X).op) ∧
      ((TypeCat.ofHom (fun _ : ℕ => (0 : ℕ)) :
            (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X ⟶
              (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X).op ≫ Δ =
          Δ ≫ ((TypeCat.ofHom (fun _ : ℕ => (0 : ℕ)) :
            (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X ⟶
              (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X).op ⊗ₘ
            (TypeCat.ofHom (fun _ : ℕ => (0 : ℕ)) :
              (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X ⟶
                (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X).op) ∧
        ¬ CategoryTheory.IsComonHom
          (TypeCat.ofHom (fun _ : ℕ => (0 : ℕ)) :
            (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X ⟶
              (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X).op ∧
        ¬ ∃ f : CategoryTheory.Comon.Hom ⟨op (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X⟩
            ⟨op (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X⟩,
          f.hom = (TypeCat.ofHom (fun _ : ℕ => (0 : ℕ)) :
            (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X ⟶
              (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X).op) ∧
      ((TypeCat.ofHom (fun n : ℕ => (n ^ 2 : ℕ)) :
            (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X ⟶
              (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X).op ≫ ε = ε ∧
        (TypeCat.ofHom (fun n : ℕ => (n ^ 2 : ℕ)) :
            (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X ⟶
              (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X).op ≫ Δ =
          Δ ≫ ((TypeCat.ofHom (fun n : ℕ => (n ^ 2 : ℕ)) :
            (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X ⟶
              (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X).op ⊗ₘ
            (TypeCat.ofHom (fun n : ℕ => (n ^ 2 : ℕ)) :
              (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X ⟶
                (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X).op) ∧
        CategoryTheory.IsComonHom
          (TypeCat.ofHom (fun n : ℕ => (n ^ 2 : ℕ)) :
            (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X ⟶
              (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X).op ∧
        ∃ f : CategoryTheory.Comon.Hom ⟨op (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X⟩
            ⟨op (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X⟩,
          f.hom = (TypeCat.ofHom (fun n : ℕ => (n ^ 2 : ℕ)) :
            (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X ⟶
              (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X).op) :=
  AliasAgreement.CategoryC.isComonHom_value

/-- The statement of the standing row on homomorphisms of comonoid objects, with its local
names, follows from the unfolded form. -/
example :
    (let N := MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ);
    let g : N.X ⟶ N.X := TypeCat.ofHom fun n : ℕ => (if n = 2 then 3 else n : ℕ);
    let z : N.X ⟶ N.X := TypeCat.ofHom fun _ : ℕ => (0 : ℕ);
    let q : N.X ⟶ N.X := TypeCat.ofHom fun n : ℕ => (n ^ 2 : ℕ);
    ∃ _ : ComonObj (op N.X), Δ[op N.X] = μ[N.X].op ∧ ε[op N.X] = η[N.X].op ∧
      (g.op ≫ ε = ε ∧ ¬ IsComonHom g.op ∧ ¬ ∃ f : Comon.Hom ⟨op N.X⟩ ⟨op N.X⟩, f.hom = g.op) ∧
      (z.op ≫ Δ = Δ ≫ (z.op ⊗ₘ z.op) ∧ ¬ IsComonHom z.op ∧
        ¬ ∃ f : Comon.Hom ⟨op N.X⟩ ⟨op N.X⟩, f.hom = z.op) ∧
      (q.op ≫ ε = ε ∧ q.op ≫ Δ = Δ ≫ (q.op ⊗ₘ q.op) ∧ IsComonHom q.op ∧
        ∃ f : Comon.Hom ⟨op N.X⟩ ⟨op N.X⟩, f.hom = q.op)) :=
  isComonHom_named_agreement

/-- Agreement with Mathlib for cocommutative comonoid objects, with the local names of the
definition unfolded: in the opposite of the category of types, the comonoid given by the
noncommutative monoid `Equiv.Perm (Fin 3)` is not cocommutative
(`CategoryTheory.IsCommComonObj`), and the comonoid given by the monoid `ℕ` is.
Catalogue: qt-def-cocommutative-comonoid-object. -/
theorem isCommComonObj_named_agreement :
    (∃ _ : ComonObj
        (op (MonTypeEquivalenceMon.inverse.obj (MonCat.of (Equiv.Perm (Fin 3)))).X),
      Δ[op (MonTypeEquivalenceMon.inverse.obj (MonCat.of (Equiv.Perm (Fin 3)))).X] =
          μ[(MonTypeEquivalenceMon.inverse.obj (MonCat.of (Equiv.Perm (Fin 3)))).X].op ∧
        ε[op (MonTypeEquivalenceMon.inverse.obj (MonCat.of (Equiv.Perm (Fin 3)))).X] =
          η[(MonTypeEquivalenceMon.inverse.obj (MonCat.of (Equiv.Perm (Fin 3)))).X].op ∧
        IsEmpty (CategoryTheory.IsCommComonObj
          (op (MonTypeEquivalenceMon.inverse.obj (MonCat.of (Equiv.Perm (Fin 3)))).X))) ∧
    (∃ _ : ComonObj (op (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X),
      Δ[op (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X] =
          μ[(MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X].op ∧
        ε[op (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X] =
          η[(MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X].op ∧
        Nonempty (CategoryTheory.IsCommComonObj
          (op (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X))) :=
  AliasAgreement.CategoryC.isCommComonObj_value

/-- The statement of the standing row on cocommutative comonoid objects, with its local names,
follows from the unfolded form. -/
example :
    (let P := MonTypeEquivalenceMon.inverse.obj (MonCat.of (Equiv.Perm (Fin 3)));
      ∃ _ : ComonObj (op P.X), Δ[op P.X] = μ[P.X].op ∧ ε[op P.X] = η[P.X].op ∧
        IsEmpty (IsCommComonObj (op P.X))) ∧
    (let N := MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ);
      ∃ _ : ComonObj (op N.X), Δ[op N.X] = μ[N.X].op ∧ ε[op N.X] = η[N.X].op ∧
        Nonempty (IsCommComonObj (op N.X))) :=
  isCommComonObj_named_agreement

end MathlibNamesInStatement

end ComonAgreement
