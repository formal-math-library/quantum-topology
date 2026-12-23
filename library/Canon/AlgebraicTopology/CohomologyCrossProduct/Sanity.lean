/-
Tests for the cohomology cross product.
-/
import Canon.AlgebraicTopology.CohomologyCrossProduct
import Canon.AlgebraicTopology.CupProduct
import Canon.Lemmas.RelativeCohomology.CrossProduct

/-!
# Tests for `AlgebraicTopology.relativeCohomology.crossProduct`

* The domain of the source: the hypotheses hold when `A` and `B` are open, when `B` is empty and
  when `A` is empty.
* The cross product on cocycles: the product of the classes of `φ` and `ψ` is the class of every
  relative cocycle of the product pair that differs from `p₁^* φ ⌣ p₂^* ψ` by the coboundary of a
  cochain vanishing on `A × Y` and on `X × B`.
* Properties: naturality in the two factors; for `B` empty the cross product with the unit class
  is the pull-back along the first projection, and for `A` empty, in degree `1`, the pull-back
  along the second projection; in the cohomology of `X × Y` the cross product is the cup product
  `AlgebraicTopology.cupProductB` of the pull-backs.
* Example: the cross product of the step class of the line with itself, a class of the plane
  relative to the complement of the origin, takes the value `1` on the square with vertices
  `(±1, ±1)`, so it is not zero, and the value `-1` on the square read through the exchange of
  the two coordinates.
-/

namespace AlgebraicTopology

universe u w

open relativeCohomology

section Domain

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The source's main case: for open subsets `A` and `B`, the subsets `A × Y` and `X × B` are
open in their union, so the cross product is defined. -/
theorem crossProduct_hypotheses_of_isOpen {A : Set X} {B : Set Y} (hA : IsOpen A)
    (hB : IsOpen B) :
    IsOpen (Subtype.val ⁻¹' (Prod.fst ⁻¹' A) :
        Set ↥(Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B : Set (X × Y))) ∧
      IsOpen (Subtype.val ⁻¹' (Prod.snd ⁻¹' B) :
        Set ↥(Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B : Set (X × Y))) :=
  ⟨isOpen_preimage_fst_of_isOpen hA B, isOpen_preimage_snd_of_isOpen A hB⟩

/-- The source's relaxation: for `B` empty and any subset `A`, the cross product is defined. -/
theorem crossProduct_hypotheses_of_right_eq_empty (A : Set X) {B : Set Y} (hB : B = ∅) :
    IsOpen (Subtype.val ⁻¹' (Prod.fst ⁻¹' A) :
        Set ↥(Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B : Set (X × Y))) ∧
      IsOpen (Subtype.val ⁻¹' (Prod.snd ⁻¹' B) :
        Set ↥(Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B : Set (X × Y))) :=
  ⟨isOpen_preimage_fst_of_right_eq_empty A hB, isOpen_preimage_snd_of_right_eq_empty A hB⟩

/-- The source's relaxation: for `A` empty and any subset `B`, the cross product is defined. -/
theorem crossProduct_hypotheses_of_left_eq_empty {A : Set X} (hA : A = ∅) (B : Set Y) :
    IsOpen (Subtype.val ⁻¹' (Prod.fst ⁻¹' A) :
        Set ↥(Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B : Set (X × Y))) ∧
      IsOpen (Subtype.val ⁻¹' (Prod.snd ⁻¹' B) :
        Set ↥(Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B : Set (X × Y))) :=
  ⟨isOpen_preimage_fst_of_left_eq_empty hA B, isOpen_preimage_snd_of_left_eq_empty hA B⟩

end Domain

section Properties

variable (R : Type w) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Set X} {B : Set Y}
  (hA : IsOpen (Subtype.val ⁻¹' (Prod.fst ⁻¹' A) :
    Set ↥(Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B : Set (X × Y))))
  (hB : IsOpen (Subtype.val ⁻¹' (Prod.snd ⁻¹' B) :
    Set ↥(Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B : Set (X × Y)))) {m n : ℕ}

/-- **The cross product on cocycles.**  The cross product of the classes of relative cocycles
`φ` of `(X, A)` and `ψ` of `(Y, B)` is the class of every relative cocycle `χ` of
`(X × Y, A × Y ∪ X × B)` such that `χ - p₁^* φ ⌣ p₂^* ψ` is the coboundary of a cochain
vanishing on `A × Y` and on `X × B`; here `p₁^* φ ⌣ p₂^* ψ` takes, on a singular simplex of the
product, the product of the value of `φ` on the first projection of the front face and the value
of `ψ` on the second projection of the back face. -/
theorem crossProduct_eq_mk (φ : relativeCocycles R X R A m) (ψ : relativeCocycles R Y R B n)
    {χ : singularCochain (X × Y) R (m + n)}
    (hχ : χ ∈ relativeCocycles R (X × Y) R (Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B) (m + n))
    {θ : singularCochain (X × Y) R (m + n - 1)}
    (hθ : θ ∈ relativeCochains R (X × Y) R (Prod.fst ⁻¹' A) (m + n - 1) ⊓
      relativeCochains R (X × Y) R (Prod.snd ⁻¹' B) (m + n - 1))
    (h : singularCoboundaryTo R (X × Y) R (m + n) θ =
      χ - cochainCup (LinearMap.mul R R) m n
        (singularCochainMap R R m ⟨Prod.fst, continuous_fst⟩ φ.1)
        (singularCochainMap R R n ⟨Prod.snd, continuous_snd⟩ ψ.1)) :
    crossProduct R hA hB (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
      Submodule.Quotient.mk ⟨χ, hχ⟩ :=
  triadCupProduct_mk (LinearMap.mul R R) hA hB
    (relativeCocycleMap R R m ⟨Prod.fst, continuous_fst⟩ (Set.mapsTo_preimage Prod.fst A) φ)
    (relativeCocycleMap R R n ⟨Prod.snd, continuous_snd⟩ (Set.mapsTo_preimage Prod.snd B) ψ)
    hχ hθ h

/-- **Naturality.**  For maps of pairs `f : (X', A') → (X, A)` and `g : (Y', B') → (Y, B)`, the
pull-back of `a × b` along `f × g` is `f^* a × g^* b`. -/
theorem crossProduct_map {X' Y' : Type u} [TopologicalSpace X'] [TopologicalSpace Y']
    {A' : Set X'} {B' : Set Y'}
    (hA' : IsOpen (Subtype.val ⁻¹' (Prod.fst ⁻¹' A') :
      Set ↥(Prod.fst ⁻¹' A' ∪ Prod.snd ⁻¹' B' : Set (X' × Y'))))
    (hB' : IsOpen (Subtype.val ⁻¹' (Prod.snd ⁻¹' B') :
      Set ↥(Prod.fst ⁻¹' A' ∪ Prod.snd ⁻¹' B' : Set (X' × Y'))))
    (f : C(X', X)) (g : C(Y', Y)) (hf : Set.MapsTo f A' A) (hg : Set.MapsTo g B' B)
    (a : relativeCohomology R X R A m) (b : relativeCohomology R Y R B n) :
    map R R (m + n) (ContinuousMap.prodMap f g)
        ((mapsTo_prodMap_preimage_fst f g hf).union_union (mapsTo_prodMap_preimage_snd f g hg))
        (crossProduct R hA hB a b) =
      crossProduct R hA' hB' (map R R m f hf a) (map R R n g hg b) :=
  map_crossProduct R hA hB hA' hB' f g hf hg a b

/-- **The unit on the right**, in the source's case of an empty `B` and an arbitrary subset `A`:
the cross product of a class `a` of `(X, A)` with the unit class of `H^0(Y)` is the pull-back of
`a` along the projection to `X`. -/
theorem crossProduct_unit_right (A : Set X) {B : Set Y} (hB0 : B = ∅)
    (a : relativeCohomology R X R A m) :
    crossProduct R (isOpen_preimage_fst_of_right_eq_empty A hB0)
        (isOpen_preimage_snd_of_right_eq_empty A hB0) a (unitClass R hB0) =
      map R R m ⟨Prod.fst, continuous_fst⟩ (mapsTo_fst_union_of_right_eq_empty A hB0) a :=
  crossProduct_unitClass_right R _ _ hB0 a

/-- **The unit on the left**, in the source's case of an empty `A` and an arbitrary subset `B`,
in degree `1`: the cross product of the unit class of `H^0(X)` with a class `b` of `(Y, B)` is
the pull-back of `b` along the projection to `Y`. -/
theorem crossProduct_unit_left {A : Set X} (hA0 : A = ∅) (B : Set Y)
    (b : relativeCohomology R Y R B 1) :
    crossProduct R (isOpen_preimage_fst_of_left_eq_empty hA0 B)
        (isOpen_preimage_snd_of_left_eq_empty hA0 B) (unitClass R hA0) b =
      map R R 1 ⟨Prod.snd, continuous_snd⟩ (mapsTo_snd_union_of_left_eq_empty hA0 B) b :=
  crossProduct_unitClass_left R _ _ hA0 b

/-- Link with the cup product of the cohomology of `X × Y`: forgetting the subsets sends `a × b`
to the cup product `cupProductB` of the images of the pull-backs of `a` and `b` along the
projections. -/
theorem crossProduct_forget (a : relativeCohomology R X R A m)
    (b : relativeCohomology R Y R B n) :
    forget R (X × Y) R (Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B) (m + n) (crossProduct R hA hB a b) =
      cupProductB (LinearMap.mul R R)
        (forget R (X × Y) R (Prod.fst ⁻¹' A) m
          (map R R m ⟨Prod.fst, continuous_fst⟩ (Set.mapsTo_preimage Prod.fst A) a))
        (forget R (X × Y) R (Prod.snd ⁻¹' B) n
          (map R R n ⟨Prod.snd, continuous_snd⟩ (Set.mapsTo_preimage Prod.snd B) b)) :=
  forget_triadCupProduct (LinearMap.mul R R) hA hB _ _

end Properties

section Plane

variable (R : Type w) [CommRing R]

/-- **Example**, with `A` and `B` the complement of the origin of the line, which is open.  The
cross product of the step class of the line with itself, a class of the plane relative to the
complement of the origin, takes the value `1` on the square with vertices `(±1, ±1)`. -/
theorem crossProduct_stepClass_square :
    evalChain R R (squareChain (ContinuousMap.id (ℝ × ℝ)))
        (singularChainsIn_sup_le_union _ _ _ singularChainBoundary_squareChain_id_mem)
        (crossProduct R (isOpen_preimage_fst_of_isOpen isOpen_compl_singleton _)
          (isOpen_preimage_snd_of_isOpen _ isOpen_compl_singleton)
          (stepClass R continuous_id id_ne_zero_of_mem_compl_zero)
          (stepClass R continuous_id id_ne_zero_of_mem_compl_zero)) = 1 :=
  evalChain_crossProduct_stepClass R _ _

/-- The cross product of the example is not zero, over a ring that is not zero. -/
theorem crossProduct_stepClass_ne_zero [Nontrivial R] :
    crossProduct R (isOpen_preimage_fst_of_isOpen isOpen_compl_singleton _)
        (isOpen_preimage_snd_of_isOpen _ isOpen_compl_singleton)
        (stepClass R continuous_id id_ne_zero_of_mem_compl_zero)
        (stepClass R continuous_id id_ne_zero_of_mem_compl_zero) ≠ 0 := by
  intro h
  have h1 := crossProduct_stepClass_square R
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- **The order of the factors.**  On the square read through the exchange of the two
coordinates the same cross product takes the value `-1`: exchanging the factors of a cross
product of classes of degree `1` changes its sign. -/
theorem crossProduct_stepClass_square_swap :
    evalChain R R (squareChain (⟨Prod.swap, continuous_swap⟩ : C(ℝ × ℝ, ℝ × ℝ)))
        (singularChainsIn_sup_le_union _ _ _ singularChainBoundary_squareChain_swap_mem)
        (crossProduct R (isOpen_preimage_fst_of_isOpen isOpen_compl_singleton _)
          (isOpen_preimage_snd_of_isOpen _ isOpen_compl_singleton)
          (stepClass R continuous_id id_ne_zero_of_mem_compl_zero)
          (stepClass R continuous_id id_ne_zero_of_mem_compl_zero)) = -1 :=
  evalChain_crossProduct_stepClass_swap R _ _

end Plane

end AlgebraicTopology
