/-
Tests for the relative cup product of an excisive pair.
-/
import Canon.AlgebraicTopology.RelativeCupProduct.Sanity
import Canon.Lemmas.RelativeCohomology.ExcisiveCupProduct
import Canon.Lemmas.SingularHomology.ExcisiveBands

/-!
# Tests for `AlgebraicTopology.excisiveCupProduct`

* The product on cocycles: the product of the classes of `φ` and `ψ` is the class of every relative
  cocycle of `(X, S ∪ T)` that differs from `φ ⌣ ψ` by the coboundary of a cochain vanishing on `S`
  and on `T`, and such a cocycle exists.
* Subsets that are open in their union form an excisive pair, and there the product is
  `AlgebraicTopology.triadCupProduct`.
* Forgetting the subsets gives the cup product of the cohomology of `X`; the product is natural.
* Example with closed subsets: in the plane, with `S = {|x| ≥ 1}` and `T = {|y| ≥ 1}`, neither open
  in `S ∪ T`, the product of the step classes of the two coordinates takes the value `1` on the
  square with vertices `(±1, ±1)`.
* The half-lines `(-∞, 0]` and `(0, ∞)` do not form an excisive pair.
-/

namespace AlgebraicTopology

universe u v w

section General

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X]
  {A B C : Type v} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] (m : A →ₗ[R] B →ₗ[R] C) {S T : Set X}
  (h : TopCat.IsExcisiveCouple S T) {p q : ℕ}

/-- The product of the classes of relative cocycles `φ` and `ψ` is the class of every relative
cocycle `χ` of `(X, S ∪ T)` such that `χ - φ ⌣ ψ` is the coboundary of a cochain vanishing on `S`
and on `T`. -/
theorem excisiveCupProduct_eq_mk (φ : relativeCocycles R X A S p) (ψ : relativeCocycles R X B T q)
    {χ : singularCochain X C (p + q)} (hχ : χ ∈ relativeCocycles R X C (S ∪ T) (p + q))
    {θ : singularCochain X C (p + q - 1)}
    (hθ : θ ∈ relativeCochains R X C S (p + q - 1) ⊓ relativeCochains R X C T (p + q - 1))
    (hd : singularCoboundaryTo R X C (p + q) θ = χ - cochainCup m p q φ.1 ψ.1) :
    excisiveCupProduct m h (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
      Submodule.Quotient.mk ⟨χ, hχ⟩ :=
  excisiveCupProduct_mk m h φ ψ hχ hθ hd

/-- Such a relative cocycle exists for all `φ` and `ψ`, so the preceding test determines the
product. -/
theorem excisiveCupProduct_exists_eq_mk (φ : relativeCocycles R X A S p)
    (ψ : relativeCocycles R X B T q) :
    ∃ (χ : singularCochain X C (p + q)) (hχ : χ ∈ relativeCocycles R X C (S ∪ T) (p + q)),
      (∃ θ ∈ relativeCochains R X C S (p + q - 1) ⊓ relativeCochains R X C T (p + q - 1),
        singularCoboundaryTo R X C (p + q) θ = χ - cochainCup m p q φ.1 ψ.1) ∧
      excisiveCupProduct m h (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
        Submodule.Quotient.mk ⟨χ, hχ⟩ :=
  exists_excisiveCupProduct_mk m h φ ψ

/-- **The open case.**  Subsets `S` and `T` that are open in `S ∪ T` form an excisive pair, and the
product is the relative cup product `triadCupProduct`. -/
theorem excisiveCupProduct_eq_triadCupProduct
    (hS : IsOpen (Subtype.val ⁻¹' S : Set ↥(S ∪ T)))
    (hT : IsOpen (Subtype.val ⁻¹' T : Set ↥(S ∪ T))) :
    ∃ h : TopCat.IsExcisiveCouple S T, ∀ (a : relativeCohomology R X A S p)
      (b : relativeCohomology R X B T q),
      excisiveCupProduct m h a b = triadCupProduct m hS hT a b :=
  ⟨isExcisiveCouple_of_isOpen_preimage hS hT, fun _ _ => rfl⟩

/-- Forgetting the subsets sends the product of two relative classes to the cup product of their
images in the cohomology of `X`. -/
theorem excisiveCupProduct_forget (a : relativeCohomology R X A S p)
    (b : relativeCohomology R X B T q) :
    relativeCohomology.forget R X C (S ∪ T) (p + q) (excisiveCupProduct m h a b) =
      cupProductB m (relativeCohomology.forget R X A S p a)
        (relativeCohomology.forget R X B T q b) :=
  forget_excisiveCupProduct m h a b

/-- Naturality: for a continuous map `f : X' → X` that maps `S'` into `S` and `T'` into `T`, the
pull-back of a product is the product of the pull-backs. -/
theorem excisiveCupProduct_map {X' : Type u} [TopologicalSpace X'] {S' T' : Set X'}
    (h' : TopCat.IsExcisiveCouple S' T') (f : C(X', X)) (hfS : Set.MapsTo f S' S)
    (hfT : Set.MapsTo f T' T) (a : relativeCohomology R X A S p)
    (b : relativeCohomology R X B T q) :
    relativeCohomology.map R C (p + q) f (hfS.union_union hfT) (excisiveCupProduct m h a b) =
      excisiveCupProduct m h' (relativeCohomology.map R A p f hfS a)
        (relativeCohomology.map R B q f hfT b) :=
  map_excisiveCupProduct m h h' f hfS hfT a b

end General

section Plane

/-- **Example with closed subsets.**  In the plane let `S = {|x| ≥ 1}` and `T = {|y| ≥ 1}`; they
form an excisive pair, and `S` is not open in `S ∪ T`.  The product of the step classes of the two
coordinates takes the value `1` on the square with vertices `(±1, ±1)`. -/
theorem excisiveCupProduct_stepClass_square (R : Type w) [CommRing R] :
    relativeCohomology.evalChain R R (squareChain (ContinuousMap.id (ℝ × ℝ)))
        (singularChainsIn_sup_le_union _ _ _ singularChainBoundary_squareChain_closedBands)
        (excisiveCupProduct (LinearMap.mul R R) isExcisiveCouple_closedBands
          (relativeCohomology.stepClass R continuous_fst fst_ne_zero_of_mem_closedBandFst)
          (relativeCohomology.stepClass R continuous_snd snd_ne_zero_of_mem_closedBandSnd)) = 1 :=
  (evalChain_excisiveCupProduct_mk _ _ _ _ _ singularChainBoundary_squareChain_closedBands).trans
    (linearCombination_cochainCup_stepCochain_squareChain R Prod.fst Prod.snd
      (ContinuousMap.id _) (fun _ => rfl) fun _ => rfl)

/-- The first subset of the example is not open in the union, so that `triadCupProduct` does not
apply. -/
theorem excisiveCupProduct_not_isOpen :
    ¬ IsOpen (Subtype.val ⁻¹' closedBandFst : Set ↥(closedBandFst ∪ closedBandSnd)) :=
  not_isOpen_preimage_closedBand

end Plane

/-- The half-lines `(-∞, 0]` and `(0, ∞)` do not form an excisive pair. -/
theorem not_isExcisiveCouple_Iic_Ioi :
    ¬ TopCat.IsExcisiveCouple (Set.Iic (0 : ℝ)) (Set.Ioi 0) := fun h =>
  triadCupProduct_not_surjective_ofUnion
    (triadCohomology.bijective_ofUnion_of_isExcisiveCouple h 1).2

end AlgebraicTopology
