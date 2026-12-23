/-
Tests for the relative cup product.
-/
import Canon.AlgebraicTopology.CupProduct
import Canon.AlgebraicTopology.RelativeCupProduct.Excisive
import Canon.Lemmas.AlgebraicTopology.RelativeCup
import Canon.Lemmas.RelativeCohomology.RelativeCupProduct
import Canon.Lemmas.RelativeCohomology.StepClass
import Canon.Lemmas.RelativeCohomology.TwoPoints
import Canon.Lemmas.SingularHomology.ExcisiveNeighbourhood

/-!
# Tests for `AlgebraicTopology.triadCupProduct`, the relative cup product

* The product on cocycles: the product of the classes of `φ` and `ψ` is the class of every
  relative cocycle of `(X, S ∪ T)` that differs from `φ ⌣ ψ` by the coboundary of a cochain
  vanishing on `S` and on `T`, and such a cocycle exists; when `φ ⌣ ψ` itself vanishes on
  `S ∪ T`, for instance when `S = T`, the product is its class, and for `S = T` the product is
  the cup product `AlgebraicTopology.relativeCupProduct` of the relative cohomology of one pair.
* Excisive pairs: wherever the map on which the product rests is bijective, one bilinear map
  alone is compatible with it; for `S` and `T` open in `S ∪ T` it is the relative cup product.
  Such `S` and `T` form an excisive pair, and the relative cup product is the one that
  `AlgebraicTopology.excisiveCupProduct` gives for every excisive pair.
* Properties: forgetting the subsets gives the cup product `AlgebraicTopology.cupProductB` of the
  cohomology of `X`; the product is natural; the unit class is a right unit, and a left unit in
  degree `1`.
* Example: in the plane, with `S` the complement of the vertical axis and `T` the complement of
  the horizontal axis, the product of the step classes of the two coordinates takes the value `1`
  on the square with vertices `(±1, ±1)`, so it is not zero; the product in the other order takes
  the value `-1`.
* The hypothesis: for `S = (-∞, 0]` and `T = (0, ∞)` in the real line, where `S` is not open in
  `S ∪ T`, the map on which the product rests is not surjective.
-/

namespace AlgebraicTopology

universe u v w

section Cocycles

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X]
  {A B C : Type v} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] (m : A →ₗ[R] B →ₗ[R] C) {S T : Set X}
  (hS : IsOpen (Subtype.val ⁻¹' S : Set ↥(S ∪ T)))
  (hT : IsOpen (Subtype.val ⁻¹' T : Set ↥(S ∪ T))) {p q : ℕ}

/-- The relative cup product of the classes of relative cocycles `φ` and `ψ` is the class of
every relative cocycle `χ` of `(X, S ∪ T)` such that `χ - φ ⌣ ψ` is the coboundary of a cochain
vanishing on `S` and on `T`. -/
theorem triadCupProduct_eq_mk (φ : relativeCocycles R X A S p)
    (ψ : relativeCocycles R X B T q) {χ : singularCochain X C (p + q)}
    (hχ : χ ∈ relativeCocycles R X C (S ∪ T) (p + q)) {θ : singularCochain X C (p + q - 1)}
    (hθ : θ ∈ relativeCochains R X C S (p + q - 1) ⊓ relativeCochains R X C T (p + q - 1))
    (h : singularCoboundaryTo R X C (p + q) θ = χ - cochainCup m p q φ.1 ψ.1) :
    triadCupProduct m hS hT (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
      Submodule.Quotient.mk ⟨χ, hχ⟩ :=
  triadCupProduct_mk m hS hT φ ψ hχ hθ h

/-- Such a relative cocycle exists for all `φ` and `ψ`, so the preceding test determines the
relative cup product. -/
theorem triadCupProduct_exists_eq_mk (φ : relativeCocycles R X A S p)
    (ψ : relativeCocycles R X B T q) :
    ∃ (χ : singularCochain X C (p + q)) (hχ : χ ∈ relativeCocycles R X C (S ∪ T) (p + q)),
      (∃ θ ∈ relativeCochains R X C S (p + q - 1) ⊓ relativeCochains R X C T (p + q - 1),
        singularCoboundaryTo R X C (p + q) θ = χ - cochainCup m p q φ.1 ψ.1) ∧
      triadCupProduct m hS hT (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
        Submodule.Quotient.mk ⟨χ, hχ⟩ :=
  exists_triadCupProduct_mk m hS hT φ ψ

/-- When the cup product of the cocycles vanishes on `S ∪ T`, the relative cup product of their
classes is its class. -/
theorem triadCupProduct_eq_mk_cochainCup (φ : relativeCocycles R X A S p)
    (ψ : relativeCocycles R X B T q)
    (h : cochainCup m p q φ.1 ψ.1 ∈ relativeCochains R X C (S ∪ T) (p + q)) :
    triadCupProduct m hS hT (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
      Submodule.Quotient.mk
        ⟨cochainCup m p q φ.1 ψ.1, cochainCup_mem_relativeCocycles_union m φ.2 ψ.2 h⟩ :=
  triadCupProduct_mk_of_mem m hS hT φ ψ h

/-- **One subset.**  For `S = T` the hypotheses hold, and the relative cup product
`H^p(X, S) × H^q(X, S) → H^(p+q)(X, S)` sends the classes of `φ` and `ψ` to the class of
`φ ⌣ ψ`. -/
theorem triadCupProduct_self (S : Set X) (φ : relativeCocycles R X A S p)
    (ψ : relativeCocycles R X B S q) :
    ∃ (hS : IsOpen (Subtype.val ⁻¹' S : Set ↥(S ∪ S)))
      (h : cochainCup m p q φ.1 ψ.1 ∈ relativeCocycles R X C (S ∪ S) (p + q)),
      triadCupProduct m hS hS (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
        Submodule.Quotient.mk ⟨cochainCup m p q φ.1 ψ.1, h⟩ := by
  have hS : IsOpen (Subtype.val ⁻¹' S : Set ↥(S ∪ S)) := by
    have h : (Subtype.val ⁻¹' S : Set ↥(S ∪ S)) = Set.univ :=
      Set.eq_univ_of_forall fun x => x.2.elim id id
    rw [h]
    exact isOpen_univ
  have hmem : cochainCup m p q φ.1 ψ.1 ∈ relativeCochains R X C (S ∪ S) (p + q) := by
    rw [Set.union_self]
    exact cochainCup_mem_relativeCochains_left m q
      (mem_relativeCocycles_iff.1 φ.2).1 ψ.1
  exact ⟨hS, _, triadCupProduct_mk_of_mem m hS hS φ ψ hmem⟩

/-- **Excisive pairs.**  Let `S` and `T` be subsets such that the cohomology of `(X, S ∪ T)` maps
bijectively to the cohomology of the cochains vanishing on `S` and on `T`, as it does for every
excisive pair.  Then exactly one bilinear map `H^p(X, S) × H^q(X, T) → H^(p+q)(X, S ∪ T)` goes
over, under this bijection, into the class of the cup product of cocycles, and whenever `S` and
`T` are open in `S ∪ T` this map is the relative cup product. -/
theorem triadCupProduct_excisive {S T : Set X}
    (h : Function.Bijective (triadCohomology.ofUnion R X C S T (p + q))) :
    ∃ μ : relativeCohomology R X A S p →ₗ[R] relativeCohomology R X B T q →ₗ[R]
        relativeCohomology R X C (S ∪ T) (p + q),
      (∀ ν : relativeCohomology R X A S p →ₗ[R] relativeCohomology R X B T q →ₗ[R]
          relativeCohomology R X C (S ∪ T) (p + q),
        (∀ a b, triadCohomology.ofUnion R X C S T (p + q) (ν a b) =
          triadCohomology.cup m S T p q a b) ↔ ν = μ) ∧
      ∀ hS hT, triadCupProduct m hS hT = μ := by
  let e := LinearEquiv.ofBijective (triadCohomology.ofUnion R X C S T (p + q)) h
  refine ⟨(triadCohomology.cup m S T p q).compr₂ e.symm.toLinearMap, fun ν => ⟨fun hν => ?_, ?_⟩,
    fun _ _ => rfl⟩
  · refine LinearMap.ext fun a => LinearMap.ext fun b => e.injective ?_
    exact (hν a b).trans (e.apply_symm_apply _).symm
  · rintro rfl a b
    exact e.apply_symm_apply _

/-- **Link with the relative cup product for an excisive pair.**  Subsets `S` and `T` that are open
in `S ∪ T` form an excisive pair, and the relative cup product is the product `excisiveCupProduct`
that every excisive pair has. -/
theorem triadCupProduct_eq_excisiveCupProduct :
    ∃ h : TopCat.IsExcisiveCouple S T, ∀ (a : relativeCohomology R X A S p)
      (b : relativeCohomology R X B T q),
      triadCupProduct m hS hT a b = excisiveCupProduct m h a b :=
  ⟨isExcisiveCouple_of_isOpen_preimage hS hT, fun _ _ => rfl⟩

/-- Link with the cup product `relativeCupProduct` of the relative cohomology of one pair: for
`S = T` the two products agree, a class of `(X, S)` being read as a class of `(X, S ∪ S)`. -/
theorem triadCupProduct_self_eq_relativeCupProduct (S : Set X)
    (hS : IsOpen (Subtype.val ⁻¹' S : Set ↥(S ∪ S)))
    (h : Set.MapsTo (ContinuousMap.id X) (S ∪ S) S) (a : relativeCohomology R X A S p)
    (b : relativeCohomology R X B S q) :
    triadCupProduct m hS hS a b =
      relativeCohomology.map R C (p + q) (ContinuousMap.id X) h (relativeCupProduct m a b) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  have hmem : cochainCup m p q φ.1 ψ.1 ∈ relativeCochains R X C (S ∪ S) (p + q) := by
    rw [Set.union_self]
    exact cochainCup_mem_relativeCochains_left m q (mem_relativeCocycles_iff.1 φ.2).1 ψ.1
  rw [triadCupProduct_mk_of_mem m hS hS φ ψ hmem, relativeCupProduct_mk_mk,
    relativeCohomology.map_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change _ = singularCochainMap R C (p + q) (ContinuousMap.id X) (cochainCup m p q φ.1 ψ.1)
  rw [singularCochainMap_id, LinearMap.id_apply]

/-- The value of a relative cup product on a chain whose boundary is the sum of a chain carried
by `S` and a chain carried by `T` is the value of the cup product of the cocycles: the pairing
of the values on the front faces and on the back faces. -/
theorem triadCupProduct_evalChain (φ : relativeCocycles R X A S p)
    (ψ : relativeCocycles R X B T q) (z : singularChain X (p + q))
    (hz : singularChainBoundary X (p + q) z ∈
      singularChainsIn X S (p + q - 1) ⊔ singularChainsIn X T (p + q - 1)) :
    relativeCohomology.evalChain R C z (singularChainsIn_sup_le_union S T _ hz)
        (triadCupProduct m hS hT (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ)) =
      Finsupp.linearCombination ℤ (cochainCup m p q φ.1 ψ.1) z :=
  evalChain_triadCupProduct_mk m hS hT φ ψ z hz

end Cocycles

section Properties

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X]
  {A B C : Type v} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] (m : A →ₗ[R] B →ₗ[R] C) {S T : Set X}
  (hS : IsOpen (Subtype.val ⁻¹' S : Set ↥(S ∪ T)))
  (hT : IsOpen (Subtype.val ⁻¹' T : Set ↥(S ∪ T))) {p q : ℕ}

/-- Link with the cup product of the cohomology of `X`: forgetting the subsets sends the
relative cup product of two classes to the cup product `cupProductB` of their images. -/
theorem triadCupProduct_forget (a : relativeCohomology R X A S p)
    (b : relativeCohomology R X B T q) :
    relativeCohomology.forget R X C (S ∪ T) (p + q) (triadCupProduct m hS hT a b) =
      cupProductB m (relativeCohomology.forget R X A S p a)
        (relativeCohomology.forget R X B T q b) :=
  forget_triadCupProduct m hS hT a b

/-- Naturality: for a continuous map `f : X' → X` that maps `S'` into `S` and `T'` into `T`,
the pull-back of a relative cup product is the relative cup product of the pull-backs. -/
theorem triadCupProduct_map {X' : Type u} [TopologicalSpace X'] {S' T' : Set X'}
    (hS' : IsOpen (Subtype.val ⁻¹' S' : Set ↥(S' ∪ T')))
    (hT' : IsOpen (Subtype.val ⁻¹' T' : Set ↥(S' ∪ T'))) (f : C(X', X))
    (hfS : Set.MapsTo f S' S) (hfT : Set.MapsTo f T' T) (a : relativeCohomology R X A S p)
    (b : relativeCohomology R X B T q) :
    relativeCohomology.map R C (p + q) f (hfS.union_union hfT)
        (triadCupProduct m hS hT a b) =
      triadCupProduct m hS' hT' (relativeCohomology.map R A p f hfS a)
        (relativeCohomology.map R B q f hfT b) :=
  map_triadCupProduct m hS hT hS' hT' f hfS hfT a b

/-- Ring coefficients, the unit on the right: for `T` empty the hypotheses hold, and the product
of a class `a` of `(X, S)` with the unit class of `H^0(X)` is `a`. -/
theorem triadCupProduct_unit_right (S : Set X) {T : Set X} (hT0 : T = ∅) {p : ℕ}
    (a : relativeCohomology R X R S p) :
    triadCupProduct (LinearMap.mul R R) (isOpen_preimage_val_union_empty_left S hT0)
        (isOpen_preimage_val_union_empty_right S hT0) a (relativeCohomology.unitClass R hT0) =
      relativeCohomology.map R R p (ContinuousMap.id X)
        (mapsTo_id_union_of_eq_empty_right S hT0) a :=
  triadCupProduct_unitClass_right hT0 _ _ a

/-- Ring coefficients, the unit on the left, in degree `1`: the product of the unit class of
`H^0(X)` with a class `b` of `(X, T)` is `b`. -/
theorem triadCupProduct_unit_left {S : Set X} (hS0 : S = ∅) (T : Set X)
    (hS : IsOpen (Subtype.val ⁻¹' S : Set ↥(S ∪ T)))
    (hT : IsOpen (Subtype.val ⁻¹' T : Set ↥(S ∪ T))) (b : relativeCohomology R X R T 1) :
    triadCupProduct (LinearMap.mul R R) hS hT (relativeCohomology.unitClass R hS0) b =
      relativeCohomology.map R R 1 (ContinuousMap.id X)
        (mapsTo_id_union_of_eq_empty_left hS0 T) b :=
  triadCupProduct_unitClass_left hS0 hS hT b

end Properties

section Plane

variable (R : Type w) [CommRing R]

/-- **Example.**  In the plane let `S` be the complement of the vertical axis and `T` the
complement of the horizontal axis, both open.  The relative cup product of the step classes of
the two coordinates, a class of the plane relative to the complement of the origin, takes the
value `1` on the square with vertices `(±1, ±1)`. -/
theorem triadCupProduct_stepClass_square :
    relativeCohomology.evalChain R R (squareChain (ContinuousMap.id (ℝ × ℝ)))
        (singularChainsIn_sup_le_union _ _ _ singularChainBoundary_squareChain_id_mem)
        (triadCupProduct (LinearMap.mul R R)
          (isOpen_preimage_val_of_isOpen isOpen_preimage_fst_compl_zero _)
          (isOpen_preimage_val_of_isOpen isOpen_preimage_snd_compl_zero _)
          (relativeCohomology.stepClass R continuous_fst fst_ne_zero_of_mem_preimage)
          (relativeCohomology.stepClass R continuous_snd snd_ne_zero_of_mem_preimage)) = 1 :=
  (evalChain_triadCupProduct_mk _ _ _ _ _ _ singularChainBoundary_squareChain_id_mem).trans
    (linearCombination_cochainCup_stepCochain_squareChain R Prod.fst Prod.snd
      (ContinuousMap.id _) (fun _ => rfl) fun _ => rfl)

/-- The product of the example is not zero, over a ring that is not zero. -/
theorem triadCupProduct_stepClass_ne_zero [Nontrivial R] :
    triadCupProduct (LinearMap.mul R R)
        (isOpen_preimage_val_of_isOpen isOpen_preimage_fst_compl_zero _)
        (isOpen_preimage_val_of_isOpen isOpen_preimage_snd_compl_zero _)
        (relativeCohomology.stepClass R continuous_fst fst_ne_zero_of_mem_preimage)
        (relativeCohomology.stepClass R continuous_snd snd_ne_zero_of_mem_preimage) ≠ 0 := by
  intro h
  have h1 := triadCupProduct_stepClass_square R
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- **The order of the factors.**  The product of the two step classes in the other order takes
the value `-1` on the same square: on classes of degree `1` the relative cup product
anticommutes here, and the front face belongs to the first factor. -/
theorem triadCupProduct_stepClass_square_swap :
    relativeCohomology.evalChain R R (squareChain (ContinuousMap.id (ℝ × ℝ)))
        (singularChainsIn_sup_le_union _ _ _ singularChainBoundary_squareChain_id_mem_swap)
        (triadCupProduct (LinearMap.mul R R)
          (isOpen_preimage_val_of_isOpen isOpen_preimage_snd_compl_zero _)
          (isOpen_preimage_val_of_isOpen isOpen_preimage_fst_compl_zero _)
          (relativeCohomology.stepClass R continuous_snd snd_ne_zero_of_mem_preimage)
          (relativeCohomology.stepClass R continuous_fst fst_ne_zero_of_mem_preimage)) = -1 :=
  (evalChain_triadCupProduct_mk _ _ _ _ _ _
      singularChainBoundary_squareChain_id_mem_swap).trans
    (linearCombination_cochainCup_stepCochain_squareChain_swap R Prod.fst Prod.snd
      (ContinuousMap.id _) (fun _ => rfl) fun _ => rfl)

end Plane

section Hypothesis

/-- **The hypothesis is needed.**  In the real line take `S = (-∞, 0]` and `T = (0, ∞)`; then
`S` is not open in `S ∪ T`.  The coboundary of the step cochain of the identity vanishes on `S`
and on `T` and is not the coboundary of a cochain vanishing on `S` and on `T`, while
`H^1(ℝ, S ∪ T)` is zero: the map from `H^1(ℝ, S ∪ T)` to the cohomology of the cochains
vanishing on `S` and on `T`, whose inverse enters the relative cup product, is not
surjective. -/
theorem triadCupProduct_not_surjective_ofUnion :
    ¬ Function.Surjective (triadCohomology.ofUnion ℤ ℝ ℤ (Set.Iic 0) (Set.Ioi 0) 1) := by
  intro hsurj
  have hsub : Subsingleton (relativeCohomology ℤ ℝ ℤ (Set.Iic 0 ∪ Set.Ioi 0) 1) :=
    relativeCohomology.subsingleton_of_forall_mem ℤ ℤ
      (fun x => (le_or_gt x 0).elim Or.inl Or.inr) 1
  -- the coboundary of the step cochain vanishes on `S` and on `T`
  have hvan : ∀ U : Set ℝ, (∀ x ∈ U, ∀ y ∈ U, (0 < x ↔ 0 < y)) →
      singularCoboundary ℤ ℝ ℤ 0 (stepCochain ℤ id) ∈ relativeCochains ℤ ℝ ℤ U 1 := by
    intro U hU
    refine mem_relativeCochains_iff_forall.2 fun σ hσ => ?_
    rw [← SingularSimplex.ofPath_edgePath σ, singularCoboundary_zero_ofPath,
      stepCochain_vertexAt, stepCochain_vertexAt]
    have h := hU _ (hσ (stdSimplex.vertex 0)) _ (hσ (stdSimplex.vertex 1))
    simp only [id]
    rw [if_congr h rfl rfl, sub_self]
  have hmem : singularCoboundary ℤ ℝ ℤ 0 (stepCochain ℤ id) ∈
      triadCocycles ℤ ℝ ℤ (Set.Iic 0) (Set.Ioi 0) 1 :=
    ⟨⟨hvan _ fun x hx y hy => iff_of_false (not_lt.2 hx) (not_lt.2 hy),
      hvan _ fun x hx y hy => iff_of_true hx hy⟩,
      singularCoboundary_sq_apply ℤ ℝ ℤ 0 _⟩
  obtain ⟨c, hc⟩ := hsurj (Submodule.Quotient.mk ⟨_, hmem⟩)
  rw [Subsingleton.elim c 0, map_zero] at hc
  have hb : (⟨_, hmem⟩ : triadCocycles ℤ ℝ ℤ (Set.Iic 0) (Set.Ioi 0) 1) ∈
      (triadCoboundaries ℤ ℝ ℤ (Set.Iic 0) (Set.Ioi 0) 1).submoduleOf
        (triadCocycles ℤ ℝ ℤ (Set.Iic 0) (Set.Ioi 0) 1) :=
    (Submodule.Quotient.mk_eq_zero _).1 hc.symm
  obtain ⟨θ, hθ, h⟩ := mem_triadCoboundaries_iff.1
    (show singularCoboundary ℤ ℝ ℤ 0 (stepCochain ℤ id) ∈
      triadCoboundaries ℤ ℝ ℤ (Set.Iic 0) (Set.Ioi 0) 1 from hb)
  have hθ0 : θ = 0 := by
    funext v
    obtain ⟨a, rfl⟩ := SingularSimplex.exists_vertexAt v
    rcases le_or_gt a 0 with ha | ha
    · exact relativeCochains_zero_vertexAt hθ.1 ha
    · exact relativeCochains_zero_vertexAt hθ.2 ha
  rw [hθ0, map_zero] at h
  let γ : Path (-1 : ℝ) 1 :=
    ⟨⟨fun t => 2 * (t : ℝ) - 1, by fun_prop⟩, by norm_num, by norm_num⟩
  have h2 := congrFun h (SingularSimplex.ofPath γ)
  rw [singularCoboundary_zero_ofPath, stepCochain_vertexAt, stepCochain_vertexAt] at h2
  norm_num at h2

end Hypothesis

end AlgebraicTopology
