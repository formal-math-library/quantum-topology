/-
The value of the complex orientation class on positive simplices.
-/
import Canon.Lemmas.Duality.RelativeRationalClasses
import Canon.Lemmas.GromovWitten.ChernClass.PlaneClass

/-!
# The complex orientation on positive simplices

The class of the origin of `ℂ^(m + 1)` over the complex numbers has the value one on positive
simplices round the origin.  It comes from the class over the integers, the complex orientation, so
this has the value one too.

## Main definitions

* `ComparisonTheorems.FramingNumber.complexCocycle`: an integral relative cocycle with complex values.

## Main results

* `ComparisonTheorems.FramingNumber.exists_mk_complexCocycle_originClass`: the change of coefficients.
* `ComparisonTheorems.FramingNumber.evalChain_complexGenerator_single`: the value one.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set OpenCochains ModuliIntersectionData
open AlgebraicTopology.relativeCohomology

noncomputable section

namespace ComparisonTheorems.FramingNumber

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {S : Set X} {T : Set Y} {m n : ℕ}

/-- The cochain with complex values of an integral cochain. -/
abbrev complexCochain (φ : singularCochain X ℤ n) : singularCochain X ℂ n :=
  (Int.castAddHom ℂ) ∘ φ

/-- The relative cocycle with complex values of an integral relative cocycle. -/
def complexCocycle (η : relativeCocycles ℤ X ℤ S n) : relativeCocycles ℂ X ℂ S n :=
  ⟨complexCochain η.1, mem_relativeCochains_iff_forall.2 fun σ hσ => by
    show ((η.1 σ : ℤ) : ℂ) = 0
    rw [mem_relativeCochains_iff_forall.1 η.2.1 σ hσ, Int.cast_zero], LinearMap.mem_ker.2 (by
      rw [singularCoboundary_comp_addMonoidHom_ringChange ℤ ℂ,
        show singularCoboundary ℤ X ℤ n η.1 = 0 from η.2.2]
      funext σ
      exact Int.cast_zero)⟩

/-- Over the complex numbers the class of the origin of the plane is that over the integers. -/
theorem mk_complexCocycle_complexClass (ψ : relativeCocycles ℤ ℂ ℤ ({0}ᶜ : Set ℂ) 2)
    (hψ : (Submodule.Quotient.mk ψ : relativeCohomology ℤ ℂ ℤ ({0}ᶜ : Set ℂ) 2) = complexClass ℤ) :
    (Submodule.Quotient.mk (complexCocycle ψ) : relativeCohomology ℂ ℂ ℂ ({0}ᶜ : Set ℂ) 2) =
      complexClass ℂ := by
  obtain ⟨r, hr⟩ := GromovWitten.exists_eq_smul_complexClass
    (Submodule.Quotient.mk (complexCocycle ψ) : relativeCohomology ℂ ℂ ℂ ({0}ᶜ : Set ℂ) 2)
  obtain ⟨ε, hε⟩ := Submodule.Quotient.mk_surjective _ (complexClass ℂ)
  have h1 := FloerTheory.NegativeDefinite.linearCombination_squareChain_eq_one ψ hψ
  have h2 := FloerTheory.NegativeDefinite.linearCombination_squareChain_eq_one ε hε
  have h3 := congrArg (evalChain ℂ ℂ _
    FloerTheory.NegativeDefinite.singularChainBoundary_squareChain_squareMap_mem) hr
  rw [map_smul, ← hε, evalChain_mk, evalChain_mk, h2, smul_eq_mul, mul_one] at h3
  have h4 : Finsupp.linearCombination ℤ (complexCocycle ψ).1
      (squareChain FloerTheory.NegativeDefinite.squareMap) = 1 := by
    refine (linearCombination_comp_addMonoidHom (Int.castAddHom ℂ) ψ.1 _).trans ?_
    rw [h1]
    exact Int.cast_one
  rw [hr, ← h3, h4, one_smul]

/-- The cross product commutes with the passage to complex values. -/
theorem exists_mk_complexCocycle_crossProduct
    (hS : IsOpen (Subtype.val ⁻¹' (Prod.fst ⁻¹' S) :
      Set ↥(Prod.fst ⁻¹' S ∪ Prod.snd ⁻¹' T : Set (X × Y))))
    (hT : IsOpen (Subtype.val ⁻¹' (Prod.snd ⁻¹' T) :
      Set ↥(Prod.fst ⁻¹' S ∪ Prod.snd ⁻¹' T : Set (X × Y))))
    (φ : relativeCocycles ℤ X ℤ S m) (ψ : relativeCocycles ℤ Y ℤ T (n + 1)) :
    ∃ χ : relativeCocycles ℤ (X × Y) ℤ (Prod.fst ⁻¹' S ∪ Prod.snd ⁻¹' T) (m + (n + 1)),
      Submodule.Quotient.mk χ = crossProduct ℤ hS hT (Submodule.Quotient.mk φ)
        (Submodule.Quotient.mk ψ) ∧
      Submodule.Quotient.mk (complexCocycle χ) = crossProduct ℂ hS hT
        (Submodule.Quotient.mk (complexCocycle φ)) (Submodule.Quotient.mk (complexCocycle ψ)) := by
  let φ₁ := relativeCocycleMap ℤ ℤ m (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X))
    (mapsTo_preimage Prod.fst S) φ
  let ψ₁ := relativeCocycleMap ℤ ℤ (n + 1) (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y))
    (mapsTo_preimage Prod.snd T) ψ
  obtain ⟨χ, hχ, θ, hθ, hd⟩ := exists_relativeCocycles_union_sub_eq_coboundaryTo hS hT
    (cochainCup_mem_relativeCochains_inf (LinearMap.mul ℤ ℤ) φ₁.2.1 ψ₁.2.1)
    (cochainCup_mem_singularCocycles_of_mem_relativeCocycles (LinearMap.mul ℤ ℤ) φ₁.2 ψ₁.2)
  refine ⟨⟨χ, hχ⟩, (triadCupProduct_mk (LinearMap.mul ℤ ℤ) hS hT φ₁ ψ₁ hχ hθ hd).symm, ?_⟩
  have hcast : ∀ {U : Set (X × Y)} {k : ℕ} {ζ : singularCochain (X × Y) ℤ k},
      ζ ∈ relativeCochains ℤ (X × Y) ℤ U k →
        complexCochain ζ ∈ relativeCochains ℂ (X × Y) ℂ U k := fun h =>
    mem_relativeCochains_iff_forall.2 fun σ hσ => by
      show ((_ : ℤ) : ℂ) = 0
      rw [mem_relativeCochains_iff_forall.1 h σ hσ, Int.cast_zero]
  refine (triadCupProduct_mk (LinearMap.mul ℂ ℂ) hS hT
    (relativeCocycleMap ℂ ℂ m (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X))
      (mapsTo_preimage Prod.fst S) (complexCocycle φ))
    (relativeCocycleMap ℂ ℂ (n + 1) (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y))
      (mapsTo_preimage Prod.snd T) (complexCocycle ψ)) (complexCocycle ⟨χ, hχ⟩).2
      (θ := complexCochain θ) ⟨hcast hθ.1, hcast hθ.2⟩ ?_).symm
  refine (singularCoboundary_comp_addMonoidHom_ringChange ℤ ℂ (Int.castAddHom ℂ) θ).trans ?_
  funext σ
  refine (congrArg (Int.cast : ℤ → ℂ) (congrFun hd σ)).trans ?_
  rw [Pi.sub_apply, Pi.sub_apply, Int.cast_sub, cochainCup_apply, cochainCup_apply]
  exact congrArg (_ - ·) (Int.cast_mul _ _)

/-- The class of the origin over the complex numbers is that over the integers. -/
theorem exists_mk_complexCocycle_originClass (m : ℕ) :
    ∃ η : relativeCocycles ℤ (Fin (m + 1) → ℂ) ℤ ({0}ᶜ : Set (Fin (m + 1) → ℂ)) (2 * (m + 1)),
      Submodule.Quotient.mk η = originClass ℤ m ∧
        Submodule.Quotient.mk (complexCocycle η) = originClass ℂ m := by
  obtain ⟨ψ, hψ⟩ := Submodule.Quotient.mk_surjective _ (complexClass ℤ)
  have hψ' := mk_complexCocycle_complexClass ψ hψ
  induction m with
  | zero =>
    exact ⟨relativeCocycleMap ℤ ℤ 2 oneCoord mapsTo_oneCoord ψ,
      congrArg (relativeCohomology.map ℤ ℤ 2 oneCoord mapsTo_oneCoord) hψ,
      congrArg (relativeCohomology.map ℂ ℂ 2 oneCoord mapsTo_oneCoord) hψ'⟩
  | succ m ih =>
    obtain ⟨φ, hφ, hφ'⟩ := ih
    obtain ⟨χ, hχ, hχ'⟩ := exists_mk_complexCocycle_crossProduct
      (isOpen_preimage_over isOpen_compl_singleton) (isOpen_preimage_off _) φ ψ
    rw [hφ, hψ] at hχ
    rw [hφ', hψ'] at hχ'
    exact ⟨relativeCocycleMap ℤ ℤ (2 * (m + 1 + 1)) (complexSplitLast (m + 1))
        (mapsTo_complexSplitLast (m + 1)) χ,
      congrArg (relativeCohomology.map ℤ ℤ (2 * (m + 1 + 1)) (complexSplitLast (m + 1))
        (mapsTo_complexSplitLast (m + 1))) hχ,
      congrArg (relativeCohomology.map ℂ ℂ (2 * (m + 1 + 1)) (complexSplitLast (m + 1))
        (mapsTo_complexSplitLast (m + 1))) hχ'⟩

/-- **The complex orientation has the value one on positive simplices.** -/
theorem evalChain_complexGenerator_single {m : ℕ} {p : Fin (2 * (m + 1) + 1) → (Fin (m + 1) → ℂ)}
    (hp : IsPositiveSimplexAtZero p)
    {s : (TopCat.toSSet.obj (TopCat.of (Fin (m + 1) → ℂ))) _⦋2 * (m + 1)⦌}
    (hs : ∀ t, SingularSimplex.toMap s t = SingularSimplex.affine p t)
    (h : singularChainBoundary (Fin (m + 1) → ℂ) (2 * (m + 1)) (Finsupp.single s 1) ∈
      singularChainsIn (Fin (m + 1) → ℂ) ({0}ᶜ : Set (Fin (m + 1) → ℂ)) (2 * (m + 1) - 1)) :
    evalChain ℤ ℤ (Finsupp.single s 1) h (complexGenerator (m + 1)) = 1 := by
  obtain ⟨η, hη, hη'⟩ := exists_mk_complexCocycle_originClass m
  rw [complexGenerator_succ, ← hη, evalChain_mk, Finsupp.linearCombination_single, one_smul]
  exact Int.cast_injective (α := ℂ)
    ((apply_eq_one_of_originClass (complexCocycle η) hη' hp hs).trans Int.cast_one.symm)

end ComparisonTheorems.FramingNumber
