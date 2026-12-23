/-
Tests for the quantum cluster X-variety.
-/
import Canon.Cluster.QuantumXVariety
import Canon.Cluster.QuantumTorusCat.Sanity
import Canon.Cluster.QuantumXMutation
import Canon.Cluster.SaturatedCoordinateGroupoid.Sanity
import Canon.Lemmas.Cluster.ExchangeType
import Canon.Lemmas.Cluster.QuantumTorusCat
import Canon.Lemmas.Cluster.SeedCoordinates

/-!
# Tests for `Cluster.IsQuantumXVariety`

* The formula: the factors `Cluster.IsQuantumXVariety.mutationFactor` of the quantum mutation
  formula for `ε j k = 0, ±1, ±2` and for every `ε j k`, values in `ℚ`, the formula of the
  cluster X-mutation at `q = 1`, and the images of the generators for feeds of type `B₂`, where
  `q_0 = q` and `q_1 = q ^ (1 / 2)`.
* The groupoid: every morphism of the saturated coordinate groupoid is a composite of the
  morphisms given by feed isomorphisms and by mutations (`hom_induction`), so that a feed has at
  most one quantum cluster X-variety (`eq_of_isQuantumXVariety`).
* The values: the images of the generators under the homomorphisms of a quantum cluster
  X-variety (`torusMap_isoHom`, `torusMap_mutationHom`), in the form of the source; these
  homomorphisms are bijective, and a quantum mutation followed by the quantum mutation of the
  mutated feed in the same direction is the identity; the multipliers of the feed are integers
  (`not_isQuantumXVariety_halfPointFeed`).
* The link with `Cluster.IsQuantumXMutation`: for any multipliers, with least common multiple
  `N`, the homomorphism of a mutation is the quantum mutation of cluster X-coordinates for the
  form with values in `(1 / N) ℤ` and the root `q_k = q ^ (1 / d k)`
  (`exists_isQuantumXMutation_torusMap`).
* The quantum mutation as a morphism of `QTor*`: for feeds with multipliers `1` and any matrix
  `ε`, the formula gives an isomorphism of `QTor*` (`exists_iso_mutationImage`); for the feed of
  type `A₂`, where `X 0 * X 1 = q ^ 2 * (X 1 * X 0)`, its right-hand sides satisfy the relation
  of the mutated feed (`mutationImage_a2_mul`), the exponent of `q` is forced
  (`hom_X_eq_mutationImage_a2`), and the variants with the factor on the other side, with the
  inverse of `q` or with the transposed matrix are not morphisms
  (`not_exists_hom_X_eq_mutationFactor_mul`, `not_exists_hom_X_eq_mutationImage_inv_qRoot`,
  `not_exists_hom_X_eq_mutationFactor_transpose`).
* An example: a feed on one index has a quantum cluster X-variety, and exactly one, in which a
  mutation inverts the generator (`existsUnique_isQuantumXVariety_pointFeed`,
  `exists_isQuantumXVariety_punit`); the functor that sends the mutations to relabellings is not
  one (`not_isQuantumXVariety_pointRelabelFunctor`).
* Existence for `ε ≠ 0`: a feed is free of polygons (`IsPolygonFree`) if the feeds equivalent to
  it have multipliers `1` and no two distinct indices `a`, `b` with `|ε a b| ≤ 1`; such a feed
  has a quantum cluster X-variety, and exactly one
  (`existsUnique_isQuantumXVariety_of_isPolygonFree`): the relabellings and the quantum
  mutations (`relabelHom`, `mutationTorusHom`) satisfy the relations of the groupoid that do not
  come from a polygon, among them `mutationTorusHom_comp_mutationTorusHom`. The feed of
  Kronecker type, with `ε 0 1 = 2`, is an example
  (`existsUnique_isQuantumXVariety_kroneckerFeed`), with the values
  `torusMap_mutationHom_kroneckerFeed`.
* Multipliers other than `1`: for the feed of type `B₂`, with `d = (1, 2)` and `N = 2`, the
  quantum mutations in both directions are isomorphisms of `QTor*` with the values of the
  formula (`exists_iso_mutationImage_b2_one`, where `q_1 = q ^ (1 / 2)` and the image has two
  factors, and `exists_iso_mutationImage_b2_zero`, where `q_0 = q`), both from
  `exists_iso_mutationFactor`.
* The pentagon: for the feed of type `A₂` the morphisms of `QTor*` with the values of the
  formula compose along the five mutations of the pentagon to the exchange of the two
  generators (`mutationImage_a2_pentagon`, `exists_hom_mutationImage_a2_pentagon`).
* Existence where the groupoid has polygons: the feed of type `A₂`, with `ε 0 1 = 1`, has a
  quantum cluster X-variety, and exactly one (`existsUnique_isQuantumXVariety_a2Feed`), with
  the values `torusMap_mutationHom_a2Feed`: the functor `pathFunctor` sends the pentagons of
  the groupoid to identities (`pathFunctor_of_isPentagonWalk`), because the quantum mutation
  followed by the exchange of the two indices has order five (`comp_five_eq_id`).
-/

namespace Cluster

namespace QuantumXVarietySanity

open CategoryTheory Opposite SaturatedCoordinateGroupoid IsQuantumXVariety Feed Feed.SkewField

/-! ### The quantum mutation formula -/

section Formula

variable {D : Type*} [DivisionRing D]

/-- For `e = 0` the factor of the quantum mutation formula is `1`. -/
theorem mutationFactor_zero (qk x : D) : mutationFactor qk x 0 = 1 := by
  simp [mutationFactor]

/-- For `e = 1` the factor is `(1 + q_k * x⁻¹)⁻¹`. -/
theorem mutationFactor_one (qk x : D) :
    mutationFactor qk x 1 = (1 + qk * x⁻¹)⁻¹ := by
  simp [mutationFactor]

/-- For `e = -1` the factor is `1 + q_k * x`. -/
theorem mutationFactor_neg_one (qk x : D) :
    mutationFactor qk x (-1) = 1 + qk * x := by
  simp [mutationFactor]

/-- For `e = 2` the factor is `(1 + q_k * x⁻¹)⁻¹ * (1 + q_k ^ 3 * x⁻¹)⁻¹`. -/
theorem mutationFactor_two (qk x : D) :
    mutationFactor qk x 2 = (1 + qk * x⁻¹)⁻¹ * (1 + qk ^ 3 * x⁻¹)⁻¹ := by
  simp [mutationFactor, List.range', show Int.sign 2 = 1 from rfl]

/-- For `e = -2` the factor is `(1 + q_k * x) * (1 + q_k ^ 3 * x)`. -/
theorem mutationFactor_neg_two (qk x : D) :
    mutationFactor qk x (-2) = (1 + qk * x) * (1 + qk ^ 3 * x) := by
  simp [mutationFactor, List.range', show Int.sign 2 = 1 from rfl]

/-- For a negative `e = -n` the factor is the product of the `n` elements
`1 + q_k ^ (2 * a - 1) * x`, for `a = 1, …, n`. -/
theorem mutationFactor_neg_natCast (qk x : D) (n : ℕ) :
    mutationFactor qk x (-(n : ℤ)) =
      ((List.range' 1 n).map fun a : ℕ => 1 + qk ^ (2 * a - 1) * x).prod := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [mutationFactor]
  · have hs : (-(n : ℤ)).sign = -1 := Int.sign_eq_neg_one_of_neg (by omega)
    simp [mutationFactor, hs]

/-- For a positive `e = n` the factor is the product of the inverses of the `n` elements
`1 + q_k ^ (2 * a - 1) * x⁻¹`, for `a = 1, …, n`. -/
theorem mutationFactor_natCast (qk x : D) (n : ℕ) :
    mutationFactor qk x (n : ℤ) =
      ((List.range' 1 n).map fun a : ℕ => (1 + qk ^ (2 * a - 1) * x⁻¹)⁻¹).prod := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [mutationFactor]
  · have hs : (n : ℤ).sign = 1 := Int.sign_eq_one_of_pos (by omega)
    simp [mutationFactor, hs]

/-- Setting `q = 1` gives the factor `(1 + x ^ (-sgn e)) ^ (-e)` of the cluster X-mutation. -/
theorem mutationFactor_one_left (x : D) (e : ℤ) :
    mutationFactor 1 x e = (1 + x ^ (-e.sign)) ^ (-e) := by
  simp only [mutationFactor, one_pow, one_mul, List.map_const', List.length_range',
    List.prod_replicate]
  rw [← zpow_natCast, ← zpow_mul, neg_mul, Int.sign_mul_natAbs]

/-- A value of the factor: for `q_k = 2`, `x = 3` and `e = 2` it is
`((1 + 2 / 3) * (1 + 8 / 3))⁻¹ = 9 / 55`. -/
theorem mutationFactor_two_three_two : mutationFactor (2 : ℚ) 3 2 = 9 / 55 := by
  rw [mutationFactor_two]
  norm_num

/-- A value of the factor: for `q_k = 2`, `x = 3` and `e = -3` it is
`(1 + 2 * 3) * (1 + 8 * 3) * (1 + 32 * 3) = 16975`. -/
theorem mutationFactor_two_three_neg_three :
    mutationFactor (2 : ℚ) 3 (-3) = 16975 := by
  rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, mutationFactor_neg_natCast]
  norm_num [List.range']

/-- The image of the generator of the direction of the mutation is its inverse. -/
theorem mutationImage_self {I : Type*} [Finite I] (f : Feed I) (t : D) (X : I → D)
    (k : I) : mutationImage f t X k k = (X k)⁻¹ := by
  simp [mutationImage]

/-- The image of another generator `X j` is `X j` times the factor for `q_k`, `X k` and
`ε j k`. -/
theorem mutationImage_of_ne {I : Type*} [Finite I] (f : Feed I) (t : D) (X : I → D)
    {k j : I} (h : j ≠ k) : mutationImage f t X k j =
      X j * mutationFactor (t ^ (QuantumTorus.lcmD f / f.d k)) (X k) (f.ε j k) := by
  simp [mutationImage, h]

/-- Setting `q = 1` in the formula gives the cluster X-mutation: the image of `X j`, for
`j ≠ k`, is `X j * (1 + (X k) ^ (-sgn (ε j k))) ^ (-ε j k)`. -/
theorem mutationImage_one_of_ne {I : Type*} [Finite I] (f : Feed I) (X : I → D)
    {k j : I} (h : j ≠ k) : mutationImage f 1 X k j =
      X j * (1 + X k ^ (-(f.ε j k).sign)) ^ (-f.ε j k) := by
  rw [mutationImage_of_ne f 1 X h, one_pow, mutationFactor_one_left]

/-- The factors for `x`, `e` and for `x⁻¹`, `-e` are inverse to each other, in a field in which
no element `1 + q_k ^ (2 * a - 1) * x ^ (-sgn e)` vanishes: the quantum mutation in a direction
`k`, followed by that of the mutated feed in the same direction, fixes the generators. -/
theorem mutationFactor_mul_inv_neg {K : Type*} [Field K] (qk x : K) (e : ℤ)
    (h : ∀ a : ℕ, 1 + qk ^ (2 * a - 1) * x ^ (-e.sign) ≠ 0) :
    mutationFactor qk x e * mutationFactor qk x⁻¹ (-e) = 1 := by
  simp only [mutationFactor, Int.natAbs_neg, Int.sign_neg, neg_neg, ← List.prod_map_mul]
  refine List.prod_eq_one fun y hy => ?_
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy
  rw [inv_zpow', ← zpow_add₀ (h a), neg_add_cancel, zpow_zero]

/-- For a feed on two indices with `d = (1, 2)` the least common multiple `N` is `2`. -/
theorem lcmD_of_d (f : Feed (Fin 2)) (h0 : f.d 0 = 1) (h1 : f.d 1 = 2) :
    QuantumTorus.lcmD f = 2 := by
  rw [QuantumTorus.lcmD_eq_univ_lcm]
  simp [Fin.univ_succ, h0, h1]

/-- The quantum mutation of a feed of type `B₂`, with the matrix of rows `0, 2` and `-1, 0` and
`d = (1, 2)`, so that `N = 2`, in the direction `0`, where `q_0 = q`: for `q ^ (1 / 2) = 2` and
`X = (3, 5)` the image of `X' 1` is `X 1 * (1 + q * X 0) = 5 * 13`. -/
theorem mutationImage_zero_one (f : Feed (Fin 2)) (hε : f.ε 1 0 = -1) (h0 : f.d 0 = 1)
    (h1 : f.d 1 = 2) : mutationImage f (2 : ℚ) ![3, 5] 0 1 = 65 := by
  rw [mutationImage_of_ne _ _ _ (by decide), lcmD_of_d f h0 h1, hε, h0,
    mutationFactor_neg_one]
  norm_num

/-- In the direction `1`, where `q_1 = q ^ (1 / 2)`: for `q ^ (1 / 2) = 2` and `X = (3, 5)` the
image of `X' 0` is `X 0 * ((1 + q_1 / X 1) * (1 + q_1 ^ 3 / X 1))⁻¹ = 75 / 91`. -/
theorem mutationImage_one_zero (f : Feed (Fin 2)) (hε : f.ε 0 1 = 2) (h0 : f.d 0 = 1)
    (h1 : f.d 1 = 2) : mutationImage f (2 : ℚ) ![3, 5] 1 0 = 75 / 91 := by
  rw [mutationImage_of_ne _ _ _ (by decide), lcmD_of_d f h0 h1, hε, h1,
    mutationFactor_two]
  norm_num

/-- The images of the generators of the directions, for `X = (3, 5)`: `(X 0)⁻¹ = 1 / 3` and
`(X 1)⁻¹ = 1 / 5`. -/
theorem mutationImage_zero_zero (f : Feed (Fin 2)) :
    mutationImage f (2 : ℚ) ![3, 5] 0 0 = 1 / 3 ∧
      mutationImage f (2 : ℚ) ![3, 5] 1 1 = 1 / 5 := by
  rw [mutationImage_self, mutationImage_self]
  norm_num

end Formula

/-! ### The morphisms of the saturated coordinate groupoid -/

section Groupoid

variable {i : IndexedFeed.{0}}

/-- The morphism of the saturated coordinate groupoid given by a formal composite of letters
between two feeds and feed isomorphisms from and to the representatives of two classes. -/
noncomputable def conjHom (c c' : SaturatedCoordinateGroupoid i) {f g : IndexedFeed.{0}}
    (p : (Paths.of IndexedFeed.{0}).obj f ⟶ (Paths.of IndexedFeed.{0}).obj g)
    (σ : (representative c).1 ≃ f.1) (hσ : (representative c).2.IsIsomorphism f.2 σ)
    (τ : g.1 ≃ (representative c').1) (hτ : g.2.IsIsomorphism (representative c').2 τ) :
    c ⟶ c' :=
  InducedCategory.homMk (SaturatedTests.isoHom σ hσ ≫
    (Quotient.functor SaturatedRel).map p ≫ SaturatedTests.isoHom τ hτ)

/-- Every morphism of the saturated coordinate groupoid is a composite of the morphisms given
by feed isomorphisms and by mutations between the representatives of the classes: a property of
morphisms that holds for these and is stable under composition holds for every morphism. -/
theorem hom_induction {P : ∀ {c c' : SaturatedCoordinateGroupoid i}, (c ⟶ c') → Prop}
    (comp : ∀ {c c' c'' : SaturatedCoordinateGroupoid i} (w : c ⟶ c') (w' : c' ⟶ c''),
      P w → P w' → P (w ≫ w'))
    (iso : ∀ (c c' : SaturatedCoordinateGroupoid i)
      (σ : (representative c).1 ≃ (representative c').1)
      (h : (representative c).2.IsIsomorphism (representative c').2 σ), P (isoHom c c' σ h))
    (mutation : ∀ (c c' : SaturatedCoordinateGroupoid i) (k : (representative c).1)
      (μ : (representative c).1 ≃ (representative c').1)
      (h : (representative c).2.IsMutation (representative c').2 k μ), P (mutationHom c c' k μ h))
    {c c' : SaturatedCoordinateGroupoid i} (w : c ⟶ c') : P w := by
  have key : ∀ {a b : Paths IndexedFeed.{0}} (p : a ⟶ b)
      (c c' : SaturatedCoordinateGroupoid i) (σ : (representative c).1 ≃ (a : IndexedFeed.{0}).1)
      (hσ : (representative c).2.IsIsomorphism (a : IndexedFeed.{0}).2 σ)
      (τ : (b : IndexedFeed.{0}).1 ≃ (representative c').1)
      (hτ : (b : IndexedFeed.{0}).2.IsIsomorphism (representative c').2 τ),
      P (conjHom c c' (f := a) (g := b) p σ hσ τ hτ) := by
    intro a b p
    induction p using Paths.induction with
    | id =>
      intro c c' σ hσ τ hτ
      have e : conjHom c c' (𝟙 _) σ hσ τ hτ =
          isoHom c c' (σ.trans τ) (SaturatedTests.isIsomorphism_trans hσ hτ) := by
        apply InducedCategory.hom_ext
        change SaturatedTests.isoHom σ hσ ≫ (Quotient.functor SaturatedRel).map (𝟙 _) ≫
          SaturatedTests.isoHom τ hτ = SaturatedTests.isoHom (σ.trans τ) _
        rw [CategoryTheory.Functor.map_id, Category.id_comp]
        exact SaturatedTests.isoHom_comp_isoHom σ τ hσ hτ _
      exact e ▸ iso c c' _ _
    | @comp f g h p e ih =>
      intro c c' σ hσ τ hτ
      have hg : IsEquivalent i g :=
        IsEquivalent.trans
          (isEquivalent_of_isIsomorphism (isEquivalent_representative c) σ hσ) ⟨p⟩
      obtain ⟨ρ, hρ⟩ := representative_mk hg
      have hid : SaturatedTests.isoHom ρ.symm (SaturatedTests.isIsomorphism_symm hρ) ≫
          SaturatedTests.isoHom ρ hρ = 𝟙 _ := by
        have := SaturatedTests.isoHom_comp_isoHom_symm ρ.symm
          (SaturatedTests.isIsomorphism_symm hρ) (by simpa using hρ)
        simpa using this
      have split : conjHom c c' (p ≫ (Paths.of IndexedFeed.{0}).map e) σ hσ τ hτ =
          conjHom c (mk i g hg) p σ hσ ρ.symm (SaturatedTests.isIsomorphism_symm hρ) ≫
            conjHom (mk i g hg) c' ((Paths.of IndexedFeed.{0}).map e) ρ hρ τ hτ := by
        apply InducedCategory.hom_ext
        change SaturatedTests.isoHom σ hσ ≫
          (Quotient.functor SaturatedRel).map (p ≫ (Paths.of IndexedFeed.{0}).map e) ≫
          SaturatedTests.isoHom τ hτ =
          (SaturatedTests.isoHom σ hσ ≫ (Quotient.functor SaturatedRel).map p ≫
            SaturatedTests.isoHom ρ.symm (SaturatedTests.isIsomorphism_symm hρ)) ≫
          (SaturatedTests.isoHom ρ hρ ≫
            (Quotient.functor SaturatedRel).map ((Paths.of IndexedFeed.{0}).map e) ≫
            SaturatedTests.isoHom τ hτ)
        simp only [Category.assoc]
        rw [reassoc_of% hid]
        exact congrArg (fun t => SaturatedTests.isoHom σ hσ ≫ t)
          ((congrArg (· ≫ SaturatedTests.isoHom τ hτ)
            ((Quotient.functor SaturatedRel).map_comp p _)).trans (Category.assoc _ _ _))
      have hP1 := ih c (mk i g hg) σ hσ ρ.symm (SaturatedTests.isIsomorphism_symm hρ)
      have hP2 : P (conjHom (mk i g hg) c' ((Paths.of IndexedFeed.{0}).map e) ρ hρ τ hτ) := by
        rcases e with ⟨ν, hν⟩ | ⟨⟨k, μ⟩, hμ⟩
        · have e1 : conjHom (mk i g hg) c' ((Paths.of IndexedFeed.{0}).map (Sum.inl ⟨ν, hν⟩))
              ρ hρ τ hτ = isoHom _ _ ((ρ.trans ν).trans τ)
                (SaturatedTests.isIsomorphism_trans
                  (SaturatedTests.isIsomorphism_trans hρ hν) hτ) := by
            apply InducedCategory.hom_ext
            change SaturatedTests.isoHom ρ hρ ≫ SaturatedTests.isoHom ν hν ≫
              SaturatedTests.isoHom τ hτ = SaturatedTests.isoHom ((ρ.trans ν).trans τ) _
            rw [← Category.assoc, SaturatedTests.isoHom_comp_isoHom ρ ν hρ hν
              (SaturatedTests.isIsomorphism_trans hρ hν)]
            exact SaturatedTests.isoHom_comp_isoHom _ τ _ hτ _
          exact e1 ▸ iso _ _ _ _
        · have hm1 := SaturatedTests.isMutation_of_isIsomorphism_of_isMutation hρ hμ
          have hm2 := SaturatedTests.isMutation_of_isMutation_of_isIsomorphism hm1 hτ
          have e1 : conjHom (mk i g hg) c'
              ((Paths.of IndexedFeed.{0}).map (Sum.inr ⟨(k, μ), hμ⟩)) ρ hρ τ hτ =
              mutationHom _ _ (ρ.symm k) ((ρ.trans μ).trans τ) hm2 := by
            apply InducedCategory.hom_ext
            change SaturatedTests.isoHom ρ hρ ≫ SaturatedTests.mutationHom k μ hμ ≫
              SaturatedTests.isoHom τ hτ =
              SaturatedTests.mutationHom (ρ.symm k) ((ρ.trans μ).trans τ) hm2
            rw [← Category.assoc, SaturatedTests.isoHom_comp_mutationHom ρ k μ hρ hμ hm1]
            exact SaturatedTests.mutationHom_comp_isoHom _ _ τ hm1 hτ _
          exact e1 ▸ mutation _ _ _ _ _
      exact split ▸ comp _ _ hP1 hP2
  obtain ⟨p, hp⟩ := Functor.map_surjective (Quotient.functor SaturatedRel) w.hom
  have hw : w = conjHom c c' p (Equiv.refl _) (SaturatedTests.isIsomorphism_refl _)
      (Equiv.refl _) (SaturatedTests.isIsomorphism_refl _) := by
    apply InducedCategory.hom_ext
    change w.hom = SaturatedTests.isoHom (Equiv.refl _) (SaturatedTests.isIsomorphism_refl _) ≫
        (Quotient.functor SaturatedRel).map p ≫
        SaturatedTests.isoHom (Equiv.refl _) (SaturatedTests.isIsomorphism_refl _)
    rw [SaturatedTests.isoHom_refl, SaturatedTests.isoHom_refl, Category.id_comp,
      Category.comp_id, hp]
  exact hw ▸ key p c c' _ _ _ _

/-- The morphism given by the identity bijection of the representative of a class is the
identity. -/
theorem isoHom_refl (c : SaturatedCoordinateGroupoid i)
    (h : (representative c).2.IsIsomorphism (representative c).2 (Equiv.refl _)) :
    isoHom c c (Equiv.refl _) h = 𝟙 c :=
  InducedCategory.hom_ext (SaturatedTests.isoHom_refl _ h)

/-- The morphism given by a mutation followed by the morphism given by the mutation of the
mutated feed in the same direction is the identity. -/
theorem mutationHom_comp_mutationHom (c c' : SaturatedCoordinateGroupoid i)
    (k : (representative c).1) (μ : (representative c).1 ≃ (representative c').1)
    (h : (representative c).2.IsMutation (representative c').2 k μ)
    (h' : (representative c').2.IsMutation (representative c).2 (μ k) μ.symm) :
    mutationHom c c' k μ h ≫ mutationHom c' c (μ k) μ.symm h' = 𝟙 c :=
  InducedCategory.hom_ext (SaturatedTests.mutationHom_comp_mutationHom_symm k μ h h')

end Groupoid

/-! ### The homomorphisms of a functor and the uniqueness of the quantum cluster X-variety -/

section Functor

variable {i : IndexedFeed.{0}} {F : SaturatedCoordinateGroupoid i ⥤ QuantumTorusCatᵒᵖ}
  {t : ∀ c : SaturatedCoordinateGroupoid i, Feed (representative c).1}

/-- A feed with integer multipliers is determined by its matrix and its multipliers. -/
theorem toRationalFeed_injective {I : Type*} [Finite I] :
    Function.Injective (toRationalFeed : Feed I → RationalFeed I) := by
  intro f g h
  cases f with
  | mk ε d _ _ =>
    cases g with
    | mk ε' d' _ _ =>
      simp only [toRationalFeed, RationalFeed.mk.injEq] at h
      obtain ⟨rfl, hd⟩ := h
      obtain rfl : d = d' := funext fun k => Nat.cast_injective (congrFun hd k)
      rfl

/-- The homomorphism of skew fields of the identity of a class is the identity. -/
theorem torusMap_id (hobj : ∀ c, F.obj c = op ⟨(representative c).1, t c⟩)
    (c : SaturatedCoordinateGroupoid i) : torusMap F t hobj (𝟙 c) = RingHom.id _ := by
  have h : eqToHom (hobj c).symm ≫ F.map (𝟙 c) ≫ eqToHom (hobj c) = 𝟙 _ := by simp
  unfold torusMap
  rw [h]
  rfl

/-- The homomorphism of skew fields of a composite `w ≫ w'` is that of `w'` followed by that
of `w`: the functor is contravariant on skew fields. -/
theorem torusMap_comp (hobj : ∀ c, F.obj c = op ⟨(representative c).1, t c⟩)
    {c c' c'' : SaturatedCoordinateGroupoid i} (w : c ⟶ c') (w' : c' ⟶ c'') :
    torusMap F t hobj (w ≫ w') = (torusMap F t hobj w).comp (torusMap F t hobj w') := by
  have h : eqToHom (hobj c).symm ≫ F.map (w ≫ w') ≫ eqToHom (hobj c'') =
      (eqToHom (hobj c).symm ≫ F.map w ≫ eqToHom (hobj c')) ≫
        (eqToHom (hobj c').symm ≫ F.map w' ≫ eqToHom (hobj c'')) := by simp
  unfold torusMap
  rw [h]
  rfl

/-- The quantum cluster X-variety of a feed is unique: two functors that satisfy the definition
are equal. -/
theorem eq_of_isQuantumXVariety {F G : SaturatedCoordinateGroupoid i ⥤ QuantumTorusCatᵒᵖ}
    (hF : IsQuantumXVariety i F) (hG : IsQuantumXVariety i G) : F = G := by
  obtain ⟨t, ht, hobj, hiso, hmut⟩ := hF
  obtain ⟨t', ht', hobj', hiso', hmut'⟩ := hG
  obtain rfl : t = t' := funext fun c => toRationalFeed_injective ((ht c).trans (ht' c).symm)
  have key : ∀ {c c' : SaturatedCoordinateGroupoid i} (w : c ⟶ c'),
      eqToHom (hobj c).symm ≫ F.map w ≫ eqToHom (hobj c') =
        eqToHom (hobj' c).symm ≫ G.map w ≫ eqToHom (hobj' c') := by
    intro c c' w
    induction w using hom_induction with
    | @comp c c' c'' w w' hw hw' =>
      have h1 : eqToHom (hobj c).symm ≫ F.map (w ≫ w') ≫ eqToHom (hobj c'') =
          (eqToHom (hobj c).symm ≫ F.map w ≫ eqToHom (hobj c')) ≫
            (eqToHom (hobj c').symm ≫ F.map w' ≫ eqToHom (hobj c'')) := by simp
      have h2 : eqToHom (hobj' c).symm ≫ G.map (w ≫ w') ≫ eqToHom (hobj' c'') =
          (eqToHom (hobj' c).symm ≫ G.map w ≫ eqToHom (hobj' c')) ≫
            (eqToHom (hobj' c').symm ≫ G.map w' ≫ eqToHom (hobj' c'')) := by simp
      rw [h1, h2, hw, hw']
    | iso c c' σ h =>
      apply Quiver.Hom.unop_inj
      refine QuantumTorusCatSanity.hom_ext (fun k => ?_) ?_
      · obtain ⟨j, rfl⟩ := σ.surjective k
        exact ((hiso c c' σ h).2 j).trans ((hiso' c c' σ h).2 j).symm
      · exact (hiso c c' σ h).1.trans (hiso' c c' σ h).1.symm
    | mutation c c' k μ h =>
      apply Quiver.Hom.unop_inj
      refine QuantumTorusCatSanity.hom_ext (fun l => ?_) ?_
      · obtain ⟨j, rfl⟩ := μ.surjective l
        exact ((hmut c c' k μ h).2 j).trans ((hmut' c c' k μ h).2 j).symm
      · exact (hmut c c' k μ h).1.trans (hmut' c c' k μ h).1.symm
  refine CategoryTheory.Functor.ext (fun c => (hobj c).trans (hobj' c).symm) fun c c' w => ?_
  have h1 : F.map w = eqToHom (hobj c) ≫
      (eqToHom (hobj c).symm ≫ F.map w ≫ eqToHom (hobj c')) ≫ eqToHom (hobj c').symm := by
    simp
  rw [h1, key w]
  simp

end Functor

/-! ### The values of the quantum cluster X-variety -/

section Values

variable {i : IndexedFeed.{0}} {F : SaturatedCoordinateGroupoid i ⥤ QuantumTorusCatᵒᵖ}
  {t : ∀ c : SaturatedCoordinateGroupoid i, Feed (representative c).1}

/-- The family of feeds with integer multipliers in the definition is the family of the
representatives, so the rules hold for every such family `t` with `F.obj c` the quantum torus
algebra of `t c`. A feed isomorphism `σ` goes to the relabelling: its homomorphism fixes
`q ^ (1 / N)` and sends `X' (σ j)` to `X j`. -/
theorem torusMap_isoHom (hF : IsQuantumXVariety i F)
    (ht : ∀ c, (t c).toRationalFeed = (representative c).2)
    (hobj : ∀ c, F.obj c = op ⟨(representative c).1, t c⟩)
    (c c' : SaturatedCoordinateGroupoid i) (σ : (representative c).1 ≃ (representative c').1)
    (h : (representative c).2.IsIsomorphism (representative c').2 σ) :
    torusMap F t hobj (isoHom c c' σ h) (qRoot (t c')) = qRoot (t c) ∧
      ∀ j, torusMap F t hobj (isoHom c c' σ h) (X (t c') (σ j)) = X (t c) j := by
  obtain ⟨t', ht', hobj', hiso, -⟩ := hF
  obtain rfl : t' = t := funext fun c => toRationalFeed_injective ((ht' c).trans (ht c).symm)
  exact hiso c c' σ h

/-- A mutation `μ` in a direction `k` goes to the quantum mutation: its homomorphism fixes
`q ^ (1 / N)` and sends `X' (μ j)` to the value of the quantum mutation formula. -/
theorem torusMap_mutationHom (hF : IsQuantumXVariety i F)
    (ht : ∀ c, (t c).toRationalFeed = (representative c).2)
    (hobj : ∀ c, F.obj c = op ⟨(representative c).1, t c⟩)
    (c c' : SaturatedCoordinateGroupoid i)
    (k : (representative c).1) (μ : (representative c).1 ≃ (representative c').1)
    (h : (representative c).2.IsMutation (representative c').2 k μ) :
    torusMap F t hobj (mutationHom c c' k μ h) (qRoot (t c')) = qRoot (t c) ∧
      ∀ j, torusMap F t hobj (mutationHom c c' k μ h) (X (t c') (μ j)) =
        mutationImage (t c) (qRoot (t c)) (X (t c)) k j := by
  obtain ⟨t', ht', hobj', -, hmut⟩ := hF
  obtain rfl : t' = t := funext fun c => toRationalFeed_injective ((ht' c).trans (ht c).symm)
  exact hmut c c' k μ h

/-- The quantum mutation sends the generator of the direction `k` to the inverse of the
generator `X k`: `X' k ↦ (X k)⁻¹`. -/
theorem torusMap_mutationHom_X_self (hF : IsQuantumXVariety i F)
    (ht : ∀ c, (t c).toRationalFeed = (representative c).2)
    (hobj : ∀ c, F.obj c = op ⟨(representative c).1, t c⟩)
    (c c' : SaturatedCoordinateGroupoid i)
    (k : (representative c).1) (μ : (representative c).1 ≃ (representative c').1)
    (h : (representative c).2.IsMutation (representative c').2 k μ) :
    torusMap F t hobj (mutationHom c c' k μ h) (X (t c') (μ k)) = (X (t c) k)⁻¹ := by
  rw [(torusMap_mutationHom hF ht hobj c c' k μ h).2 k, mutationImage_self]

/-- The quantum mutation in a direction `k` fixes the generators `X j` with `ε j k = 0`:
`X' j ↦ X j`. -/
theorem torusMap_mutationHom_X_of_eq_zero (hF : IsQuantumXVariety i F)
    (ht : ∀ c, (t c).toRationalFeed = (representative c).2)
    (hobj : ∀ c, F.obj c = op ⟨(representative c).1, t c⟩)
    (c c' : SaturatedCoordinateGroupoid i)
    (k : (representative c).1) (μ : (representative c).1 ≃ (representative c').1)
    (h : (representative c).2.IsMutation (representative c').2 k μ) {j : (representative c).1}
    (hj : j ≠ k) (hε : (t c).ε j k = 0) :
    torusMap F t hobj (mutationHom c c' k μ h) (X (t c') (μ j)) = X (t c) j := by
  rw [(torusMap_mutationHom hF ht hobj c c' k μ h).2 j,
    mutationImage_of_ne _ _ _ hj, hε, mutationFactor_zero, mul_one]

/-- The quantum mutation in a direction `k` for `ε j k ≤ 0`, in the form of the source:
`X' j ↦ X j * ((1 + q_k * X k) * (1 + q_k ^ 3 * X k) * ⋯ * (1 + q_k ^ (2 * n - 1) * X k))` for
`n = |ε j k|`, where `q_k = q ^ (1 / d k)` is the power of `q ^ (1 / N)` of exponent
`N / d k`. -/
theorem torusMap_mutationHom_X_of_nonpos (hF : IsQuantumXVariety i F)
    (ht : ∀ c, (t c).toRationalFeed = (representative c).2)
    (hobj : ∀ c, F.obj c = op ⟨(representative c).1, t c⟩)
    (c c' : SaturatedCoordinateGroupoid i)
    (k : (representative c).1) (μ : (representative c).1 ≃ (representative c').1)
    (h : (representative c).2.IsMutation (representative c').2 k μ) {j : (representative c).1}
    (hj : j ≠ k) (hε : (t c).ε j k ≤ 0) :
    torusMap F t hobj (mutationHom c c' k μ h) (X (t c') (μ j)) = X (t c) j *
      ((List.range' 1 ((t c).ε j k).natAbs).map fun a : ℕ =>
        1 + (qRoot (t c) ^ (QuantumTorus.lcmD (t c) / (t c).d k)) ^ (2 * a - 1) *
          X (t c) k).prod := by
  rw [(torusMap_mutationHom hF ht hobj c c' k μ h).2 j,
    mutationImage_of_ne _ _ _ hj]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (t c).ε j k = -(n : ℤ) :=
    ⟨((t c).ε j k).natAbs, by omega⟩
  rw [hn, mutationFactor_neg_natCast, Int.natAbs_neg, Int.natAbs_natCast]

/-- The quantum mutation in a direction `k` for `ε j k ≥ 0`, in the form of the source: `X' j`
goes to `X j` times the inverse of
`(1 + q_k / X k) * (1 + q_k ^ 3 / X k) * ⋯ * (1 + q_k ^ (2 * n - 1) / X k)` for `n = |ε j k|`,
given as the product of the inverses of the factors. -/
theorem torusMap_mutationHom_X_of_nonneg (hF : IsQuantumXVariety i F)
    (ht : ∀ c, (t c).toRationalFeed = (representative c).2)
    (hobj : ∀ c, F.obj c = op ⟨(representative c).1, t c⟩)
    (c c' : SaturatedCoordinateGroupoid i)
    (k : (representative c).1) (μ : (representative c).1 ≃ (representative c').1)
    (h : (representative c).2.IsMutation (representative c').2 k μ) {j : (representative c).1}
    (hj : j ≠ k) (hε : 0 ≤ (t c).ε j k) :
    torusMap F t hobj (mutationHom c c' k μ h) (X (t c') (μ j)) = X (t c) j *
      ((List.range' 1 ((t c).ε j k).natAbs).map fun a : ℕ =>
        (1 + (qRoot (t c) ^ (QuantumTorus.lcmD (t c) / (t c).d k)) ^ (2 * a - 1) *
          (X (t c) k)⁻¹)⁻¹).prod := by
  rw [(torusMap_mutationHom hF ht hobj c c' k μ h).2 j,
    mutationImage_of_ne _ _ _ hj]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (t c).ε j k = (n : ℤ) :=
    ⟨((t c).ε j k).natAbs, by omega⟩
  rw [hn, mutationFactor_natCast, Int.natAbs_natCast]

/-- For `ε j k = -1` the quantum mutation sends `X' j` to `X j * (1 + q_k * X k)`. -/
theorem torusMap_mutationHom_X_of_eq_neg_one (hF : IsQuantumXVariety i F)
    (ht : ∀ c, (t c).toRationalFeed = (representative c).2)
    (hobj : ∀ c, F.obj c = op ⟨(representative c).1, t c⟩)
    (c c' : SaturatedCoordinateGroupoid i)
    (k : (representative c).1) (μ : (representative c).1 ≃ (representative c').1)
    (h : (representative c).2.IsMutation (representative c').2 k μ) {j : (representative c).1}
    (hj : j ≠ k) (hε : (t c).ε j k = -1) :
    torusMap F t hobj (mutationHom c c' k μ h) (X (t c') (μ j)) =
      X (t c) j * (1 + qRoot (t c) ^ (QuantumTorus.lcmD (t c) / (t c).d k) * X (t c) k) := by
  rw [(torusMap_mutationHom hF ht hobj c c' k μ h).2 j,
    mutationImage_of_ne _ _ _ hj, hε, mutationFactor_neg_one]

/-- For `ε j k = 1` the quantum mutation sends `X' j` to `X j * (1 + q_k * (X k)⁻¹)⁻¹`. -/
theorem torusMap_mutationHom_X_of_eq_one (hF : IsQuantumXVariety i F)
    (ht : ∀ c, (t c).toRationalFeed = (representative c).2)
    (hobj : ∀ c, F.obj c = op ⟨(representative c).1, t c⟩)
    (c c' : SaturatedCoordinateGroupoid i)
    (k : (representative c).1) (μ : (representative c).1 ≃ (representative c').1)
    (h : (representative c).2.IsMutation (representative c').2 k μ) {j : (representative c).1}
    (hj : j ≠ k) (hε : (t c).ε j k = 1) :
    torusMap F t hobj (mutationHom c c' k μ h) (X (t c') (μ j)) =
      X (t c) j *
        (1 + qRoot (t c) ^ (QuantumTorus.lcmD (t c) / (t c).d k) * (X (t c) k)⁻¹)⁻¹ := by
  rw [(torusMap_mutationHom hF ht hobj c c' k μ h).2 j,
    mutationImage_of_ne _ _ _ hj, hε, mutationFactor_one]

/-- The square of a quantum mutation is the identity: the quantum mutation in a direction `k`
composed with that of the mutated feed in the same direction is the identity of the skew
field. -/
theorem torusMap_mutationHom_comp_mutationHom
    (hobj : ∀ c, F.obj c = op ⟨(representative c).1, t c⟩)
    (c c' : SaturatedCoordinateGroupoid i)
    (k : (representative c).1) (μ : (representative c).1 ≃ (representative c').1)
    (h : (representative c).2.IsMutation (representative c').2 k μ)
    (h' : (representative c').2.IsMutation (representative c).2 (μ k) μ.symm) :
    (torusMap F t hobj (mutationHom c c' k μ h)).comp
      (torusMap F t hobj (mutationHom c' c (μ k) μ.symm h')) = RingHom.id _ := by
  rw [← torusMap_comp, mutationHom_comp_mutationHom, torusMap_id]

/-- The functor sends the morphism of the identity bijection of a representative to the
identity of its skew field. -/
theorem torusMap_isoHom_refl (hobj : ∀ c, F.obj c = op ⟨(representative c).1, t c⟩)
    (c : SaturatedCoordinateGroupoid i)
    (h : (representative c).2.IsIsomorphism (representative c).2 (Equiv.refl _)) :
    torusMap F t hobj (isoHom c c (Equiv.refl _) h) = RingHom.id _ := by
  rw [isoHom_refl, torusMap_id]

/-- The homomorphisms of skew fields of a functor on the saturated coordinate groupoid are
isomorphisms: every morphism of the groupoid is invertible. -/
theorem torusMap_bijective (hobj : ∀ c, F.obj c = op ⟨(representative c).1, t c⟩)
    {c c' : SaturatedCoordinateGroupoid i} (w : c ⟶ c') :
    Function.Bijective (torusMap F t hobj w) := by
  have hw : IsIso w := isIso_hom_of_saturatedCoordinateGroupoid w
  have h1 : (torusMap F t hobj w).comp (torusMap F t hobj (inv w)) = RingHom.id _ := by
    rw [← torusMap_comp, IsIso.hom_inv_id, torusMap_id]
  have h2 : (torusMap F t hobj (inv w)).comp (torusMap F t hobj w) = RingHom.id _ := by
    rw [← torusMap_comp, IsIso.inv_hom_id, torusMap_id]
  exact ⟨fun x y hxy => by
      have := congrArg (torusMap F t hobj (inv w)) hxy
      rwa [← RingHom.comp_apply, ← RingHom.comp_apply, h2] at this,
    fun y => ⟨torusMap F t hobj (inv w) y, by rw [← RingHom.comp_apply, h1]; rfl⟩⟩

/-- The multipliers of a feed with a quantum cluster X-variety are positive integers. -/
theorem exists_nat_of_isQuantumXVariety (hF : IsQuantumXVariety i F) (a : i.1) :
    ∃ n : ℕ, i.2.d a = n := by
  obtain ⟨t, ht, -⟩ := hF
  obtain ⟨σ, hσ⟩ := representative_mk (isEquivalent_refl i)
  refine ⟨(t (base i)).d (σ.symm a), ?_⟩
  have h1 : (representative (base i)).2.d (σ.symm a) = ((t (base i)).d (σ.symm a) : ℚ) :=
    (congrArg (fun f => f.d (σ.symm a)) (ht (base i))).symm
  have h2 : i.2.d (σ (σ.symm a)) = (representative (base i)).2.d (σ.symm a) :=
    hσ.2 (σ.symm a)
  rw [σ.apply_symm_apply] at h2
  exact h2.trans h1

/-- The feed on one point with the multiplier `1 / 2`. -/
def halfPointFeed : IndexedFeed.{0} :=
  ⟨FintypeCat.of PUnit,
    { ε := 0
      d := fun _ => 1 / 2
      d_pos := fun _ => by norm_num
      skew := fun _ _ => by simp }⟩

/-- A feed with a multiplier that is not an integer has no quantum cluster X-variety. -/
theorem not_isQuantumXVariety_halfPointFeed
    (F : SaturatedCoordinateGroupoid halfPointFeed ⥤ QuantumTorusCatᵒᵖ) :
    ¬IsQuantumXVariety halfPointFeed F := by
  intro hF
  obtain ⟨n, hn⟩ := exists_nat_of_isQuantumXVariety hF PUnit.unit
  have h : (1 / 2 : ℚ) = n := hn
  have h2 : ((2 * n : ℕ) : ℚ) = ((1 : ℕ) : ℚ) := by
    push_cast
    linarith
  have h3 : 2 * n = 1 := Nat.cast_injective h2
  omega

end Values

/-! ### The link with the quantum mutation of cluster X-coordinates -/

section Link

open LaurentPolynomial

variable {i : IndexedFeed.{0}} {F : SaturatedCoordinateGroupoid i ⥤ QuantumTorusCatᵒᵖ}
  {t : ∀ c : SaturatedCoordinateGroupoid i, Feed (representative c).1}

/-- The matrix of a mutation of a feed in a direction `k` is the mutation of its matrix in the
direction `k`, up to the bijection of the index sets. -/
theorem matrixMutation_of_isMutation {I I' : Type} [Finite I] [Finite I'] [DecidableEq I]
    {f : RationalFeed I} {g : RationalFeed I'} {k : I} {μ : I ≃ I'} (h : f.IsMutation g k μ)
    (a b : I) : g.ε (μ a) (μ b) = matrixMutation id f.ε k a b := by
  obtain ⟨-, h1, h2, h3⟩ := h
  by_cases hab : a = k ∨ b = k
  · rw [matrixMutation_of_eq id _ k a b hab, h1 a b hab]
  · rw [not_or] at hab
    rw [matrixMutation_of_ne id _ k a b hab.1 hab.2]
    simp only [id]
    rcases le_or_gt (f.ε a k * f.ε k b) 0 with hle | hlt
    · rw [h2 a b hab.1 hab.2 hle]
      rcases le_total 0 (f.ε a k) with hx | hx <;> rcases le_total 0 (f.ε k b) with hy | hy
      · rw [max_eq_left hx, max_eq_right (neg_nonpos.2 hy)]
        nlinarith
      · rw [max_eq_left hx, max_eq_left (neg_nonneg.2 hy)]
        ring
      · rw [max_eq_right hx, max_eq_right (neg_nonpos.2 hy)]
        ring
      · rw [max_eq_right hx, max_eq_left (neg_nonneg.2 hy)]
        nlinarith
    · rw [h3 a b hab.1 hab.2 hlt]
      rcases le_total 0 (f.ε a k) with hx | hx <;> rcases le_total 0 (f.ε k b) with hy | hy
      · rw [max_eq_left hx, max_eq_right (neg_nonpos.2 hy), abs_of_nonneg hx]
        ring
      · rw [max_eq_left hx, max_eq_left (neg_nonneg.2 hy), abs_of_nonneg hx]
        nlinarith
      · rw [max_eq_right hx, max_eq_right (neg_nonpos.2 hy), abs_of_nonpos hx]
        nlinarith
      · rw [max_eq_right hx, max_eq_left (neg_nonneg.2 hy), abs_of_nonpos hx]
        ring

/-- The product of the inverses of pairwise commuting elements of a division ring is the
inverse of their product. -/
theorem prod_map_inv_of_commute {D : Type*} [DivisionRing D] (g : ℕ → D)
    (hg : ∀ a b, Commute (g a) (g b)) (l : List ℕ) :
    (l.map fun a => (g a)⁻¹).prod = ((l.map g).prod)⁻¹ := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hc : Commute (g a) (l.map g).prod := Commute.list_prod_right _ _ fun x hx => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      exact hg a b
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih, hc.eq, mul_inv_rev]

/-- A homomorphism of skew fields over the Laurent polynomials in `q ^ (1 / N)` that fixes
`q ^ (1 / N)` fixes the scalars. -/
theorem map_algebraMap_of_map_qRoot {I I' : Type} [Finite I] [Finite I'] (f : Feed I)
    (g : Feed I') (ψ : g.SkewField →+* f.SkewField) (hψ : ψ (qRoot g) = qRoot f)
    (r : ℚ[T;T⁻¹]) :
    ψ (algebraMap ℚ[T;T⁻¹] g.SkewField r) = algebraMap ℚ[T;T⁻¹] f.SkewField r := by
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T n a =>
    rw [map_mul, map_mul, map_mul, LaurentSkewField.algebraMap_C, LaurentSkewField.algebraMap_C,
      map_ratCast, LaurentSkewField.algebraMap_T (D := g.SkewField) n,
      LaurentSkewField.algebraMap_T (D := f.SkewField) n, map_zpow₀]
    exact congrArg (fun y => (a : f.SkewField) * y ^ n) hψ

open Classical in
/-- Link with `Cluster.IsQuantumXMutation`: the homomorphism of skew fields that the quantum
cluster X-variety attaches to a mutation `μ` in a direction `k` is an isomorphism over the
Laurent polynomials in `q ^ (1 / N)`, for the least common multiple `N` of the multipliers of the
feed of the class `c`, and it is the quantum mutation of cluster X-coordinates in the direction
`k`, from the cluster coordinates `X' (μ j)` of the mutated feed to the cluster coordinates
`X j`, for the form with values in `(1 / N) ℤ` and the root `q_k = (q ^ (1 / N)) ^ (N / d k)`
of `q`. -/
theorem exists_isQuantumXMutation_torusMap (hF : IsQuantumXVariety i F)
    (ht : ∀ c, (t c).toRationalFeed = (representative c).2)
    (hobj : ∀ c, F.obj c = op ⟨(representative c).1, t c⟩)
    (c c' : SaturatedCoordinateGroupoid i) (k : (representative c).1)
    (μ : (representative c).1 ≃ (representative c').1)
    (h : (representative c).2.IsMutation (representative c').2 k μ) :
    ∃ φ : (t c').SkewField ≃ₐ[ℚ[T;T⁻¹]] (t c).SkewField,
      (φ : (t c').SkewField →+* (t c).SkewField) =
          torusMap F t hobj (mutationHom c c' k μ h) ∧
        IsQuantumXMutation (QuantumTorus.lcmD (t c)) laurentRoot (t c).d (t c).ε k
          (laurentRoot ^ (QuantumTorus.lcmD (t c) / (t c).d k)) (X (t c)) (X (t c') ∘ μ) φ := by
  let : Fintype (representative c).1 := Fintype.ofFinite _
  let : Fintype (representative c').1 := Fintype.ofFinite _
  have hmut := torusMap_mutationHom hF ht hobj c c' k μ h
  have hd' : ∀ a, (t c').d (μ a) = (t c).d a := fun a => by
    have h1 : (representative c').2.d (μ a) = (representative c).2.d a := h.1 a
    rw [← ht c, ← ht c'] at h1
    have h2 : (((t c').d (μ a) : ℕ) : ℚ) = (((t c).d a : ℕ) : ℚ) := h1
    exact Nat.cast_injective h2
  have hlcm : QuantumTorus.lcmD (t c') = QuantumTorus.lcmD (t c) := by
    unfold QuantumTorus.lcmD
    congr 1
    ext n
    simp only [Set.Finite.mem_toFinset, Set.mem_range]
    exact ⟨fun ⟨a, ha⟩ => ⟨μ.symm a, by rw [← hd', μ.apply_symm_apply, ha]⟩,
      fun ⟨a, ha⟩ => ⟨μ a, by rw [hd', ha]⟩⟩
  have hε' : ∀ a b, (t c').ε (μ a) (μ b) = matrixMutation id (t c).ε k a b := fun a b => by
    have h1 := matrixMutation_of_isMutation h a b
    rw [← ht c, ← ht c'] at h1
    exact h1
  have hN : 0 < QuantumTorus.lcmD (t c) := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    obtain ⟨n, hn, hn0⟩ := Finset.lcm_eq_zero_iff.1 h0
    obtain ⟨a, rfl⟩ := (Set.finite_range (t c).d).mem_toFinset.1 hn
    exact ((t c).d_pos a).ne' hn0
  have hmul : ∀ {I : Type} [Finite I] (f : Feed I) (a b : I),
      QuantumTorus.scaledSkew f a b * (f.d b : ℤ) = QuantumTorus.lcmD f * f.ε a b := by
    intro I _ f a b
    rw [QuantumTorus.scaledSkew, mul_assoc, ← Nat.cast_mul,
      Nat.div_mul_cancel (QuantumTorus.d_dvd_lcmD f b), mul_comm]
  let φ : (t c').SkewField ≃ₐ[ℚ[T;T⁻¹]] (t c).SkewField :=
    AlgEquiv.ofBijective ⟨torusMap F t hobj (mutationHom c c' k μ h),
      map_algebraMap_of_map_qRoot _ _ _ hmut.1⟩ (torusMap_bijective hobj _)
  have hsmul : ∀ (n : ℕ) (y : (t c).SkewField),
      ((laurentRoot ^ (QuantumTorus.lcmD (t c) / (t c).d k) : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) ^ n • y =
        (qRoot (t c) ^ (QuantumTorus.lcmD (t c) / (t c).d k)) ^ n * y := by
    intro n y
    rw [Algebra.smul_def, Units.val_pow_eq_pow_val, map_pow, map_pow]
    rfl
  refine ⟨φ, rfl, hN, (t c).d_pos, fun a b hab => ?_, fun a b => ?_, ?_, ?_,
    torusMap_mutationHom_X_self hF ht hobj c c' k μ h,
    fun j hj => ⟨fun hε => ?_, fun hε => ?_⟩⟩
  · rw [← pow_mul]
    refine congrArg (laurentRoot ^ ·) (Nat.eq_of_mul_eq_mul_right ((t c).d_pos k) ?_)
    rw [mul_right_comm, Nat.div_mul_cancel (QuantumTorus.d_dvd_lcmD _ k), mul_comm, hab]
  · refine mul_left_cancel₀ (a := (QuantumTorus.lcmD (t c) : ℤ))
      (Int.natCast_ne_zero.2 hN.ne') ?_
    rw [mul_neg, ← mul_assoc, ← mul_assoc, ← hmul, ← hmul, QuantumTorus.scaledSkew_antisymm _ a b]
    ring
  · exact isSeedCoordinates_xCoord laurentRoot (t c).d
      (G := Matrix.of (QuantumTorus.scaledSkew (t c))) fun a b => by
        rw [Matrix.of_apply, hmul, Matrix.smul_apply, nsmul_eq_mul]
  · refine ⟨inferInstance, (Pi.basisFun ℤ (representative c').1).reindex μ.symm,
      fun a b => ?_, fun a => ?_⟩
    · rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
        Pi.basisFun_apply, Pi.basisFun_apply, Matrix.smul_apply, nsmul_eq_mul, ← hlcm, ← hε',
        ← hmul, ← hd' b]
      refine congrArg (· * ((t c').d (μ b) : ℤ)) ?_
      exact TorusModel.form_single _ _ _
    · rw [Module.Basis.reindex_apply, Equiv.symm_symm, Pi.basisFun_apply]
      rfl
  · refine (torusMap_mutationHom_X_of_nonpos hF ht hobj c c' k μ h hj hε).trans ?_
    rw [List.range'_eq_map_range, List.map_map]
    refine congrArg (fun l : List (t c).SkewField => X (t c) j * l.prod)
      (List.map_congr_left fun a _ => ?_)
    rw [Function.comp_apply, hsmul, show 2 * (1 + a) - 1 = 2 * a + 1 by omega]
  · refine (torusMap_mutationHom_X_of_nonneg hF ht hobj c c' k μ h hj hε).trans ?_
    rw [prod_map_inv_of_commute
      (fun a : ℕ => 1 + (qRoot (t c) ^ (QuantumTorus.lcmD (t c) / (t c).d k)) ^ (2 * a - 1) *
        (X (t c) k)⁻¹) fun a b => ?_, List.range'_eq_map_range, List.map_map]
    · refine congrArg (fun l : List (t c).SkewField => X (t c) j * l.prod⁻¹)
        (List.map_congr_left fun a _ => ?_)
      rw [Function.comp_apply, hsmul, show 2 * (1 + a) - 1 = 2 * a + 1 by omega]
    · have hcen : ∀ (n : ℕ) (y : (t c).SkewField),
          Commute ((qRoot (t c) ^ (QuantumTorus.lcmD (t c) / (t c).d k)) ^ n) y := fun n y =>
        ((show Commute (qRoot (t c)) y from
          QuantumTorusCatSanity.qRoot_central (t c) y).pow_left _).pow_left n
      exact (Commute.one_left _).add_left ((Commute.one_right _).add_right
        ((hcen _ _).mul_left ((hcen _ _).symm.mul_right (Commute.refl _))))

end Link

/-! ### The quantum mutation as a morphism of `QTor*` -/

section Morphism

open QuantumTorusCatSanity (a2 a2')

/-- The quantum mutation is an isomorphism of `QTor*`, for every matrix `ε`: for feeds `f` and
`f'` on the same index set with all multipliers `1`, so that `q_k = q`, such that the matrix of
`f'` is the mutation of the matrix of `f` in the direction `k`, there is an isomorphism from
the quantum torus algebra of `f'` to that of `f` that fixes `q` and sends every generator
`X' j` to the right-hand side of the quantum mutation formula. -/
theorem exists_iso_mutationImage {I : Type} [Finite I] [DecidableEq I] (f f' : Feed I) (k : I)
    (hd : ∀ l, f.d l = 1) (hd' : ∀ l, f'.d l = 1) (hε : f'.ε = matrixMutation id f.ε k) :
    ∃ μ : QuantumTorusCat.of f' ≅ QuantumTorusCat.of f,
      TorusHom.toRingHom μ.hom (qRoot f') = qRoot f ∧
        ∀ j, TorusHom.toRingHom μ.hom (X f' j) = mutationImage f (qRoot f) (X f) k j := by
  obtain ⟨μ, hq, hk, hne⟩ := QuantumTorusCatSanity.exists_iso_mutation f f' k hd hd' hε
  refine ⟨μ, hq, fun j => ?_⟩
  by_cases hj : j = k
  · rw [hj, hk, mutationImage_self]
  · have hN : QuantumTorus.lcmD f / f.d k = 1 := by
      rw [QuantumTorus.lcmD_eq_one _ hd, hd k]
    rw [mutationImage_of_ne f _ _ hj, hN, pow_one]
    rcases le_total (f.ε j k) 0 with h | h
    · rw [(hne j hj).1 h]
      obtain ⟨n, hn⟩ : ∃ n : ℕ, f.ε j k = -(n : ℤ) := ⟨(f.ε j k).natAbs, by omega⟩
      rw [hn, mutationFactor_neg_natCast, Int.natAbs_neg, Int.natAbs_natCast,
        List.range'_eq_map_range, List.map_map]
      refine congrArg (fun l : List f.SkewField => X f j * l.prod)
        (List.map_congr_left fun a _ => ?_)
      rw [Function.comp_apply, show 2 * (1 + a) - 1 = 2 * a + 1 by omega]
    · rw [(hne j hj).2 h]
      obtain ⟨n, hn⟩ : ∃ n : ℕ, f.ε j k = (n : ℤ) := ⟨(f.ε j k).natAbs, by omega⟩
      rw [hn, mutationFactor_natCast, Int.natAbs_natCast,
        prod_map_inv_of_commute (fun a : ℕ => 1 + qRoot f ^ (2 * a - 1) * (X f k)⁻¹)
          fun a b => ?_, List.range'_eq_map_range, List.map_map]
      · refine congrArg (fun l : List f.SkewField => X f j * l.prod⁻¹)
          (List.map_congr_left fun a _ => ?_)
        rw [Function.comp_apply, show 2 * (1 + a) - 1 = 2 * a + 1 by omega]
      · have hcen : ∀ (n : ℕ) (y : f.SkewField), Commute (qRoot f ^ n) y := fun n y =>
          (show Commute (qRoot f) y from QuantumTorusCatSanity.qRoot_central f y).pow_left n
        exact (Commute.one_left _).add_left ((Commute.one_right _).add_right
          ((hcen _ _).mul_left ((hcen _ _).symm.mul_right (Commute.refl _))))

/-- The multipliers of the feed of type `A₂` are `1`. -/
theorem a2_d (l : Fin 2) : a2.d l = 1 := by fin_cases l <;> rfl

/-- The multipliers of the mutated feed of type `A₂` are `1`. -/
theorem a2'_d (l : Fin 2) : a2'.d l = 1 := by fin_cases l <;> rfl

/-- In the quantum torus algebra of the feed of type `A₂`, with `ε 0 1 = 1` and multipliers
`1`, the generators do not commute: `X 0 * X 1 = q ^ 2 * (X 1 * X 0)`. -/
theorem a2_X_mul_X : X a2 0 * X a2 1 = qRoot a2 ^ (2 : ℤ) * (X a2 1 * X a2 0) := by
  rw [QuantumTorusCatSanity.X_mul_X, QuantumTorus.scaledSkew_eq_of_d_eq_one _ a2_d]
  rfl

/-- In the quantum torus algebra of the mutated feed, with `ε 0 1 = -1`, the relation is
`X' 0 * X' 1 = q ^ (-2) * (X' 1 * X' 0)`. -/
theorem a2'_X_mul_X : X a2' 0 * X a2' 1 = qRoot a2' ^ (-2 : ℤ) * (X a2' 1 * X a2' 0) := by
  rw [QuantumTorusCatSanity.X_mul_X, QuantumTorus.scaledSkew_eq_of_d_eq_one _ a2'_d]
  rfl

/-- The right-hand sides of the quantum mutation formula for the feed of type `A₂` and the
direction `0`: `(X 0)⁻¹` and, as `ε 1 0 = -1`, `X 1 * (1 + q * X 0)`. -/
theorem mutationImage_a2 :
    mutationImage a2 (qRoot a2) (X a2) 0 0 = (X a2 0)⁻¹ ∧
      mutationImage a2 (qRoot a2) (X a2) 0 1 = X a2 1 * (1 + qRoot a2 * X a2 0) := by
  refine ⟨mutationImage_self _ _ _ _, ?_⟩
  rw [mutationImage_of_ne a2 _ _ (show (1 : Fin 2) ≠ 0 by decide),
    QuantumTorus.lcmD_eq_one _ a2_d, a2_d, show a2.ε 1 0 = -1 from rfl, mutationFactor_neg_one,
    Nat.div_one, pow_one]

/-- The quantum mutation of the feed of type `A₂` in the direction `0` is an isomorphism of
`QTor*`, from the quantum torus algebra of the mutated feed: it fixes `q` and sends `X' 0` to
`(X 0)⁻¹` and `X' 1` to `X 1 * (1 + q * X 0)`, the right-hand sides of the quantum mutation
formula. -/
theorem exists_iso_mutationImage_a2 :
    ∃ μ : QuantumTorusCat.of a2' ≅ QuantumTorusCat.of a2,
      TorusHom.toRingHom μ.hom (qRoot a2') = qRoot a2 ∧
        ∀ j, TorusHom.toRingHom μ.hom (X a2' j) = mutationImage a2 (qRoot a2) (X a2) 0 j :=
  exists_iso_mutationImage a2 a2' 0 a2_d a2'_d (by
    ext k l
    fin_cases k <;> fin_cases l <;> simp [a2, a2', matrixMutation])

/-- The generators of the quantum torus algebra of the feed of type `A₂` do not commute,
`X 0 * X 1 = q ^ 2 * (X 1 * X 0)`, and the right-hand sides `Y 0`, `Y 1` of the quantum mutation
formula for the direction `0` satisfy the relation of the generators of the mutated feed,
`Y 0 * Y 1 = q ^ (-2) * (Y 1 * Y 0)`. -/
theorem mutationImage_a2_mul :
    X a2 0 * X a2 1 = qRoot a2 ^ (2 : ℤ) * (X a2 1 * X a2 0) ∧
      mutationImage a2 (qRoot a2) (X a2) 0 0 * mutationImage a2 (qRoot a2) (X a2) 0 1 =
        qRoot a2 ^ (-2 : ℤ) * (mutationImage a2 (qRoot a2) (X a2) 0 1 *
          mutationImage a2 (qRoot a2) (X a2) 0 0) := by
  obtain ⟨μ, hq, hμ⟩ := exists_iso_mutationImage_a2
  refine ⟨a2_X_mul_X, ?_⟩
  rw [← hμ 0, ← hμ 1, ← map_mul, a2'_X_mul_X, map_mul, map_zpow₀, hq, map_mul]

/-- The involution of the quantum torus algebra of the feed of type `A₂` sends
`X 1 * (1 + q ^ n * X 0)` to `X 1 * (1 + q ^ (2 - n) * X 0)`. -/
theorem star_a2_X_mul (n : ℤ) :
    (star a2 (X a2 1 * (1 + qRoot a2 ^ n * X a2 0))).unop =
      X a2 1 * (1 + qRoot a2 ^ (2 - n) * X a2 0) := by
  have hq : ∀ (m : ℤ) (y : a2.SkewField), qRoot a2 ^ m * y = y * qRoot a2 ^ m := fun m y =>
    ((show Commute (qRoot a2) y from QuantumTorusCatSanity.qRoot_central a2 y).zpow_left₀ m).eq
  rw [QuantumTorusCatSanity.star_mul, map_add, map_one, MulOpposite.unop_add,
    MulOpposite.unop_one, QuantumTorusCatSanity.star_mul, QuantumTorusCatSanity.star_X,
    MulOpposite.unop_op, map_zpow₀, QuantumTorusCatSanity.star_qRoot,
    QuantumTorusCatSanity.star_X, MulOpposite.unop_op, ← MulOpposite.op_zpow,
    MulOpposite.unop_op, add_mul, one_mul, mul_add, mul_one, inv_zpow', ← hq, mul_assoc,
    a2_X_mul_X, ← mul_assoc, ← zpow_add₀ (QuantumTorusCatSanity.qRoot_ne_zero a2),
    neg_add_eq_sub, ← mul_assoc, hq _ (X a2 1), mul_assoc]

/-- The involution fixes `X 1 * (1 + q ^ n * X 0)` only if `n = 1`. -/
theorem eq_one_of_star_a2 (n : ℤ)
    (h : star a2 (X a2 1 * (1 + qRoot a2 ^ n * X a2 0)) =
      MulOpposite.op (X a2 1 * (1 + qRoot a2 ^ n * X a2 0))) : n = 1 := by
  have h1 := congrArg MulOpposite.unop h
  rw [star_a2_X_mul, MulOpposite.unop_op] at h1
  have h2 : qRoot a2 ^ (2 - n) = qRoot a2 ^ n := by
    have h3 := mul_left_cancel₀ (QuantumTorusCatSanity.X_ne_zero a2 1) h1
    exact mul_right_cancel₀ (QuantumTorusCatSanity.X_ne_zero a2 0) (add_left_cancel h3)
  have h4 := QuantumTorusCatSanity.qRoot_zpow_injective a2 h2
  omega

/-- The exponent of `q` in the quantum mutation formula is forced. If a morphism of `QTor*`
from the quantum torus algebra of the mutated feed of type `A₂` to that of the feed sends
`X' 1` to `X 1 * (1 + q ^ n * X 0)`, for an integer `n`, then `n = 1`: the image is the
right-hand side of the quantum mutation formula. -/
theorem hom_X_eq_mutationImage_a2
    (φ : QuantumTorusCat.of a2' ⟶ QuantumTorusCat.of a2) (n : ℤ)
    (h : TorusHom.toRingHom φ (X a2' 1) = X a2 1 * (1 + qRoot a2 ^ n * X a2 0)) :
    TorusHom.toRingHom φ (X a2' 1) = mutationImage a2 (qRoot a2) (X a2) 0 1 := by
  have h1 := (QuantumTorusCatSanity.hom_X_mem_subtractionFree φ (1 : Fin 2)).2
  change star a2 (TorusHom.toRingHom φ (X a2' 1)) =
    MulOpposite.op (TorusHom.toRingHom φ (X a2' 1)) at h1
  rw [h] at h1
  rw [h, eq_one_of_star_a2 n h1, zpow_one, mutationImage_a2.2]

/-- The factor of the quantum mutation formula on the other side: no morphism of `QTor*` from
the quantum torus algebra of the mutated feed of type `A₂` to that of the feed sends `X' 1` to
`(1 + q * X 0) * X 1`, the product of the factor for `ε 1 0 = -1` and of `X 1` in the other
order. -/
theorem not_exists_hom_X_eq_mutationFactor_mul :
    ¬∃ φ : QuantumTorusCat.of a2' ⟶ QuantumTorusCat.of a2,
      TorusHom.toRingHom φ (X a2' 1) =
        mutationFactor (qRoot a2) (X a2 0) (a2.ε 1 0) * X a2 1 := by
  rintro ⟨φ, h⟩
  rw [show a2.ε 1 0 = -1 from rfl, mutationFactor_neg_one] at h
  have h3 : (1 + qRoot a2 * X a2 0) * X a2 1 =
      X a2 1 * (1 + qRoot a2 ^ (3 : ℤ) * X a2 0) := by
    rw [add_mul, one_mul, mul_add, mul_one, mul_assoc, a2_X_mul_X, ← mul_assoc,
      ← zpow_one_add₀ (QuantumTorusCatSanity.qRoot_ne_zero a2), ← mul_assoc,
      ((show Commute (qRoot a2) (X a2 1) from
        QuantumTorusCatSanity.qRoot_central a2 _).zpow_left₀ _).eq, mul_assoc]
    rfl
  have h1 := (QuantumTorusCatSanity.hom_X_mem_subtractionFree φ (1 : Fin 2)).2
  change star a2 (TorusHom.toRingHom φ (X a2' 1)) =
    MulOpposite.op (TorusHom.toRingHom φ (X a2' 1)) at h1
  rw [h, h3] at h1
  exact absurd (eq_one_of_star_a2 3 h1) (by norm_num)

/-- The opposite sign of the exponent of `q`: no morphism of `QTor*` from the quantum torus
algebra of the mutated feed of type `A₂` to that of the feed sends `X' 1` to
`X 1 * (1 + q⁻¹ * X 0)`, the right-hand side of the formula with `q⁻¹` in the place of `q`. -/
theorem not_exists_hom_X_eq_mutationImage_inv_qRoot :
    ¬∃ φ : QuantumTorusCat.of a2' ⟶ QuantumTorusCat.of a2,
      TorusHom.toRingHom φ (X a2' 1) = mutationImage a2 (qRoot a2)⁻¹ (X a2) 0 1 := by
  rintro ⟨φ, h⟩
  rw [mutationImage_of_ne a2 _ _ (show (1 : Fin 2) ≠ 0 by decide),
    QuantumTorus.lcmD_eq_one _ a2_d, a2_d, show a2.ε 1 0 = -1 from rfl, mutationFactor_neg_one,
    Nat.div_one, pow_one] at h
  have h1 := (QuantumTorusCatSanity.hom_X_mem_subtractionFree φ (1 : Fin 2)).2
  change star a2 (TorusHom.toRingHom φ (X a2' 1)) =
    MulOpposite.op (TorusHom.toRingHom φ (X a2' 1)) at h1
  rw [h, ← zpow_neg_one] at h1
  exact absurd (eq_one_of_star_a2 (-1) h1) (by norm_num)

/-- The elements `1 + q ^ m * (X 0)⁻¹` of the skew field of the feed of type `A₂` are not
zero. -/
theorem one_add_zpow_mul_inv_a2_ne_zero (m : ℤ) : 1 + qRoot a2 ^ m * (X a2 0)⁻¹ ≠ 0 := by
  intro h
  have hx : (X a2 0)⁻¹ = -(qRoot a2 ^ m)⁻¹ := by
    have h1 : qRoot a2 ^ m * (X a2 0)⁻¹ = -1 := eq_neg_of_add_eq_zero_right h
    rw [← mul_neg_one, ← h1, ← mul_assoc,
      inv_mul_cancel₀ (zpow_ne_zero _ (QuantumTorusCatSanity.qRoot_ne_zero a2)), one_mul]
  have hc : Commute (X a2 0) (X a2 1) := by
    have h2 : Commute (X a2 0)⁻¹ (X a2 1) := by
      rw [hx]
      exact ((show Commute (qRoot a2) (X a2 1) from
        QuantumTorusCatSanity.qRoot_central a2 _).zpow_left₀ m).inv_left₀.neg_left
    simpa using h2.inv_left₀
  have h3 : qRoot a2 ^ (2 : ℤ) = qRoot a2 ^ (0 : ℤ) := by
    rw [zpow_zero]
    refine mul_right_cancel₀ (mul_ne_zero (QuantumTorusCatSanity.X_ne_zero a2 1)
      (QuantumTorusCatSanity.X_ne_zero a2 0)) ?_
    rw [← a2_X_mul_X, one_mul, hc.eq]
  exact absurd (QuantumTorusCatSanity.qRoot_zpow_injective a2 h3) (by norm_num)

/-- The transposed matrix: no morphism of `QTor*` from the quantum torus algebra of the mutated
feed of type `A₂` to that of the feed sends `X' 1` to `X 1 * (1 + q * (X 0)⁻¹)⁻¹`, the
right-hand side of the formula for `ε 0 1 = 1` in the place of `ε 1 0 = -1`. -/
theorem not_exists_hom_X_eq_mutationFactor_transpose :
    ¬∃ φ : QuantumTorusCat.of a2' ⟶ QuantumTorusCat.of a2,
      TorusHom.toRingHom φ (X a2' 1) =
        X a2 1 * mutationFactor (qRoot a2) (X a2 0) (a2.ε 0 1) := by
  rintro ⟨φ, h⟩
  rw [show a2.ε 0 1 = 1 from rfl, mutationFactor_one, ← zpow_one (qRoot a2)] at h
  have hq : ∀ (m : ℤ) (y : a2.SkewField), qRoot a2 ^ m * y = y * qRoot a2 ^ m := fun m y =>
    ((show Commute (qRoot a2) y from QuantumTorusCatSanity.qRoot_central a2 y).zpow_left₀ m).eq
  have hx := QuantumTorusCatSanity.X_ne_zero a2 0
  have h1 := congrArg MulOpposite.unop
    (QuantumTorusCatSanity.hom_X_mem_subtractionFree φ (1 : Fin 2)).2
  change (star a2 (TorusHom.toRingHom φ (X a2' 1))).unop = TorusHom.toRingHom φ (X a2' 1) at h1
  rw [h, QuantumTorusCatSanity.star_mul, map_inv₀, MulOpposite.unop_inv, map_add, map_one,
    MulOpposite.unop_add, MulOpposite.unop_one, QuantumTorusCatSanity.star_mul, map_inv₀,
    MulOpposite.unop_inv, QuantumTorusCatSanity.star_X, MulOpposite.unop_op,
    QuantumTorusCatSanity.star_X, MulOpposite.unop_op, map_zpow₀,
    QuantumTorusCatSanity.star_qRoot, ← MulOpposite.op_zpow, MulOpposite.unop_op, inv_zpow',
    ← hq] at h1
  have hA := one_add_zpow_mul_inv_a2_ne_zero (-1)
  have hB := one_add_zpow_mul_inv_a2_ne_zero 1
  have h2 : X a2 1 * (1 + qRoot a2 ^ (1 : ℤ) * (X a2 0)⁻¹) =
      (1 + qRoot a2 ^ (-1 : ℤ) * (X a2 0)⁻¹) * X a2 1 := by
    have h3 : (1 + qRoot a2 ^ (-1 : ℤ) * (X a2 0)⁻¹) *
        ((1 + qRoot a2 ^ (-1 : ℤ) * (X a2 0)⁻¹)⁻¹ * X a2 1) *
          (1 + qRoot a2 ^ (1 : ℤ) * (X a2 0)⁻¹) =
        (1 + qRoot a2 ^ (-1 : ℤ) * (X a2 0)⁻¹) *
          (X a2 1 * (1 + qRoot a2 ^ (1 : ℤ) * (X a2 0)⁻¹)⁻¹) *
            (1 + qRoot a2 ^ (1 : ℤ) * (X a2 0)⁻¹) := by
      rw [h1]
    rw [← mul_assoc, mul_inv_cancel₀ hA, one_mul, mul_assoc, mul_assoc,
      inv_mul_cancel₀ hB, mul_one] at h3
    exact h3
  have h4 : X a2 1 * (X a2 0)⁻¹ = qRoot a2 ^ (2 : ℤ) * ((X a2 0)⁻¹ * X a2 1) := by
    have h5 : (X a2 0)⁻¹ * (X a2 0 * X a2 1) * (X a2 0)⁻¹ =
        (X a2 0)⁻¹ * (qRoot a2 ^ (2 : ℤ) * (X a2 1 * X a2 0)) * (X a2 0)⁻¹ := by
      rw [a2_X_mul_X]
    rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul, ← mul_assoc, ← hq, mul_assoc, mul_assoc,
      mul_assoc, mul_inv_cancel₀ hx, mul_one] at h5
    exact h5
  rw [mul_add, mul_one, add_mul, one_mul, ← mul_assoc, ← hq, mul_assoc, h4, ← mul_assoc,
    ← zpow_add₀ (QuantumTorusCatSanity.qRoot_ne_zero a2), mul_assoc] at h2
  have h6 : qRoot a2 ^ ((1 : ℤ) + 2) = qRoot a2 ^ (-1 : ℤ) :=
    mul_right_cancel₀ (mul_ne_zero (inv_ne_zero hx) (QuantumTorusCatSanity.X_ne_zero a2 1))
      (add_left_cancel h2)
  exact absurd (QuantumTorusCatSanity.qRoot_zpow_injective a2 h6) (by norm_num)

end Morphism

/-! ### The quantum cluster X-variety of a one-point feed -/

section PointFeed

open SaturatedTests (pointFeed parity)

/-- The weight of a composite is the product of the weights. -/
theorem parity_comp {x y z : SaturatedModularGroupoid.{0}} (φ : x ⟶ y) (ψ : y ⟶ z) :
    parity (φ ≫ ψ) = parity φ * parity ψ :=
  ((CategoryTheory.Quotient.lift SaturatedRel SaturatedTests.pathParityFunctor
    SaturatedTests.pathParity_eq_of_saturatedRel).map_comp φ ψ).trans
      (mul_comm (parity ψ) (parity φ))

/-- The class of a feed isomorphism has weight zero. -/
theorem parity_isoHom {f g : IndexedFeed.{0}} (σ : f.1 ≃ g.1) (h : f.2.IsIsomorphism g.2 σ) :
    parity (SaturatedTests.isoHom σ h) = 1 :=
  SaturatedTests.pathParity_isoPath σ h

/-- A functor on the saturated coordinate groupoid of a one-point feed, from a family of objects
`O c`, a compatible family of morphisms `R c c'` between them and involutions `S c` that commute
with the `R c c'`: a morphism with an even number of mutations goes to `R c c'`, one with an odd
number of mutations to `S c ≫ R c c'`. -/
noncomputable def pointFunctor {C : Type*} [Category C] (n : ℕ)
    (O : SaturatedCoordinateGroupoid (pointFeed n) → C) (R : ∀ c c', O c ⟶ O c')
    (S : ∀ c, O c ⟶ O c) (hR : ∀ c, R c c = 𝟙 _)
    (hRR : ∀ c c' c'', R c c' ≫ R c' c'' = R c c'')
    (hSS : ∀ c, S c ≫ S c = 𝟙 _) (hSR : ∀ c c', S c ≫ R c c' = R c c' ≫ S c') :
    SaturatedCoordinateGroupoid (pointFeed n) ⥤ C where
  obj := O
  map {c c'} w := if parity w.hom = 1 then R c c' else S c ≫ R c c'
  map_id c := by
    have h : parity (𝟙 c : c ⟶ c).hom = 1 := SaturatedTests.parity_id _
    rw [if_pos h, hR]
  map_comp {c c' c''} w w' := by
    have h : parity (w ≫ w').hom = parity w.hom * parity w'.hom := parity_comp _ _
    have two : ∀ a : Multiplicative (ZMod 2), a ≠ 1 → a = Multiplicative.ofAdd 1 := by decide
    by_cases h1 : parity w.hom = 1 <;> by_cases h2 : parity w'.hom = 1
    · rw [if_pos h1, if_pos h2, if_pos (by rw [h, h1, h2, one_mul]), hRR]
    · rw [if_pos h1, if_neg h2, if_neg (by rw [h, h1, one_mul]; exact h2), ← Category.assoc,
        ← hSR, Category.assoc, hRR]
    · rw [if_neg h1, if_pos h2, if_neg (by rw [h, h2, mul_one]; exact h1), Category.assoc, hRR]
    · rw [if_neg h1, if_neg h2, if_pos (by rw [h, two _ h1, two _ h2]; decide), Category.assoc,
        ← Category.assoc (R c c'), ← hSR, Category.assoc, hRR, ← Category.assoc, hSS,
        Category.id_comp]

variable (n : ℕ)

/-- The representative of a class of feeds equivalent to a one-point feed is isomorphic to
it. -/
theorem exists_equiv_punit (c : SaturatedCoordinateGroupoid (pointFeed n)) :
    ∃ σ : (representative c).1 ≃ PUnit,
      (representative c).2.IsIsomorphism (pointFeed n).2 σ := by
  obtain rfl : c = base (pointFeed n) := eq_base_pointFeed n c
  exact representative_mk (isEquivalent_refl _)

/-- The representative of a class of feeds equivalent to a one-point feed has one index. -/
theorem subsingleton_representative (c : SaturatedCoordinateGroupoid (pointFeed n)) :
    Subsingleton (representative c).1 :=
  (exists_equiv_punit n c).choose.subsingleton

/-- The feed with integer multipliers of the representative of a class of feeds equivalent to
the one-point feed with multiplier `n + 1`. -/
def pointTorusFeed (c : SaturatedCoordinateGroupoid (pointFeed n)) :
    Feed (representative c).1 where
  ε := 0
  d _ := n + 1
  d_pos _ := Nat.succ_pos n
  skew _ _ := by simp

/-- It is the representative, as a feed with rational multipliers. -/
theorem toRationalFeed_pointTorusFeed (c : SaturatedCoordinateGroupoid (pointFeed n)) :
    (pointTorusFeed n c).toRationalFeed = (representative c).2 := by
  obtain ⟨σ, hσ⟩ := exists_equiv_punit n c
  refine RationalFeed.ext (Matrix.ext fun a b => hσ.1 a b) (funext fun a => ?_)
  refine Eq.trans ?_ (hσ.2 a)
  change (((n + 1 : ℕ)) : ℚ) = (n : ℚ) + 1
  push_cast
  rfl

/-- The relabelling between the skew fields of two classes: it sends the generator to the
generator. -/
theorem exists_pointHom (c c' : SaturatedCoordinateGroupoid (pointFeed n)) :
    ∃ φ : QuantumTorusCat.of (pointTorusFeed n c') ⟶ QuantumTorusCat.of (pointTorusFeed n c),
      TorusHom.toRingHom φ (qRoot (pointTorusFeed n c')) = qRoot (pointTorusFeed n c) ∧
        ∀ a b, TorusHom.toRingHom φ (X (pointTorusFeed n c') b) = X (pointTorusFeed n c) a := by
  obtain ⟨σ, -⟩ := exists_equiv_punit n c
  obtain ⟨σ', -⟩ := exists_equiv_punit n c'
  have := subsingleton_representative n c'
  obtain ⟨φ, hq, -, hX⟩ := QuantumTorusCat.exists_hom_relabel_inv (pointTorusFeed n c)
    (pointTorusFeed n c') (σ.trans σ'.symm) (fun _ _ => rfl) (fun _ _ => rfl) ∅
  exact ⟨φ, hq, fun a b => by
    rw [Subsingleton.elim b ((σ.trans σ'.symm) a)]
    exact hX a (Set.notMem_empty a)⟩

/-- The inversion of the skew field of a class: it sends the generator to its inverse. -/
theorem exists_pointInv (c : SaturatedCoordinateGroupoid (pointFeed n)) :
    ∃ ψ : QuantumTorusCat.of (pointTorusFeed n c) ⟶ QuantumTorusCat.of (pointTorusFeed n c),
      TorusHom.toRingHom ψ (qRoot (pointTorusFeed n c)) = qRoot (pointTorusFeed n c) ∧
        ∀ a, TorusHom.toRingHom ψ (X (pointTorusFeed n c) a) =
          (X (pointTorusFeed n c) a)⁻¹ := by
  obtain ⟨ψ, hq, hX, -⟩ := QuantumTorusCat.exists_hom_relabel_inv (pointTorusFeed n c)
    (pointTorusFeed n c) (Equiv.refl _) (fun _ _ => rfl) (fun _ _ => rfl) Set.univ
  exact ⟨ψ, hq, fun a => hX a (Set.mem_univ a)⟩

/-- The images of the morphisms given by a feed isomorphism under the functors `pointFunctor`:
the morphisms `R c c'`. -/
theorem pointFunctor_map_isoHom {C : Type*} [Category C]
    (O : SaturatedCoordinateGroupoid (pointFeed n) → C) (R : ∀ c c', O c ⟶ O c')
    (S : ∀ c, O c ⟶ O c) (hR : ∀ c, R c c = 𝟙 _)
    (hRR : ∀ c c' c'', R c c' ≫ R c' c'' = R c c'')
    (hSS : ∀ c, S c ≫ S c = 𝟙 _) (hSR : ∀ c c', S c ≫ R c c' = R c c' ≫ S c')
    (c c' : SaturatedCoordinateGroupoid (pointFeed n))
    (σ : (representative c).1 ≃ (representative c').1)
    (h : (representative c).2.IsIsomorphism (representative c').2 σ) :
    (pointFunctor n O R S hR hRR hSS hSR).map (isoHom c c' σ h) = R c c' := by
  change (if parity (isoHom c c' σ h).hom = 1 then R c c' else S c ≫ R c c') = R c c'
  exact if_pos (parity_isoHom σ h)

/-- The images of the morphisms given by a mutation under the functors `pointFunctor`: the
morphisms `S c ≫ R c c'`. -/
theorem pointFunctor_map_mutationHom {C : Type*} [Category C]
    (O : SaturatedCoordinateGroupoid (pointFeed n) → C) (R : ∀ c c', O c ⟶ O c')
    (S : ∀ c, O c ⟶ O c) (hR : ∀ c, R c c = 𝟙 _)
    (hRR : ∀ c c' c'', R c c' ≫ R c' c'' = R c c'')
    (hSS : ∀ c, S c ≫ S c = 𝟙 _) (hSR : ∀ c c', S c ≫ R c c' = R c c' ≫ S c')
    (c c' : SaturatedCoordinateGroupoid (pointFeed n)) (k : (representative c).1)
    (μ : (representative c).1 ≃ (representative c').1)
    (h : (representative c).2.IsMutation (representative c').2 k μ) :
    (pointFunctor n O R S hR hRR hSS hSR).map (mutationHom c c' k μ h) = S c ≫ R c c' := by
  obtain ⟨σ, -⟩ := exists_equiv_punit n c
  have hcard : Nat.card (representative c).1 = 1 := by
    rw [Nat.card_congr σ, Nat.card_unique]
  have hp : parity (mutationHom c c' k μ h).hom = Multiplicative.ofAdd (1 : ZMod 2) :=
    SaturatedTests.parity_mutationHom k μ h hcard
  change (if parity (mutationHom c c' k μ h).hom = 1 then R c c' else S c ≫ R c c') = _
  exact if_neg (by rw [hp]; decide)

/-- Two morphisms of `QPos*` are equal if the homomorphisms of skew fields under them agree on
the generators and on `q ^ (1 / N)`. -/
theorem op_hom_ext {A B : QuantumTorusCat} {f g : op A ⟶ op B}
    (hX : ∀ k, TorusHom.toRingHom f.unop (X B.2 k) = TorusHom.toRingHom g.unop (X B.2 k))
    (hq : TorusHom.toRingHom f.unop (qRoot B.2) = TorusHom.toRingHom g.unop (qRoot B.2)) :
    f = g :=
  Quiver.Hom.unop_inj (QuantumTorusCatSanity.hom_ext hX hq)

/-- The relabelling of the skew fields of two classes of feeds equivalent to a one-point feed,
as a morphism of `QPos*`. -/
noncomputable def pointRelabel (c c' : SaturatedCoordinateGroupoid (pointFeed n)) :
    op (QuantumTorusCat.of (pointTorusFeed n c)) ⟶
      op (QuantumTorusCat.of (pointTorusFeed n c')) :=
  (Classical.choose (exists_pointHom n c c')).op

/-- The relabelling fixes `q ^ (1 / N)`. -/
theorem pointRelabel_qRoot (c c' : SaturatedCoordinateGroupoid (pointFeed n)) :
    TorusHom.toRingHom (pointRelabel n c c').unop (qRoot (pointTorusFeed n c')) =
      qRoot (pointTorusFeed n c) :=
  (Classical.choose_spec (exists_pointHom n c c')).1

/-- The relabelling sends the generator to the generator. -/
theorem pointRelabel_X (c c' : SaturatedCoordinateGroupoid (pointFeed n))
    (a : (representative c).1) (b : (representative c').1) :
    TorusHom.toRingHom (pointRelabel n c c').unop (X (pointTorusFeed n c') b) =
      X (pointTorusFeed n c) a :=
  (Classical.choose_spec (exists_pointHom n c c')).2 a b

/-- The inversion of the skew field of a class of feeds equivalent to a one-point feed, as a
morphism of `QPos*`. -/
noncomputable def pointInv (c : SaturatedCoordinateGroupoid (pointFeed n)) :
    op (QuantumTorusCat.of (pointTorusFeed n c)) ⟶ op (QuantumTorusCat.of (pointTorusFeed n c)) :=
  (Classical.choose (exists_pointInv n c)).op

/-- The inversion fixes `q ^ (1 / N)`. -/
theorem pointInv_qRoot (c : SaturatedCoordinateGroupoid (pointFeed n)) :
    TorusHom.toRingHom (pointInv n c).unop (qRoot (pointTorusFeed n c)) =
      qRoot (pointTorusFeed n c) :=
  (Classical.choose_spec (exists_pointInv n c)).1

/-- The inversion sends the generator to its inverse. -/
theorem pointInv_X (c : SaturatedCoordinateGroupoid (pointFeed n)) (a : (representative c).1) :
    TorusHom.toRingHom (pointInv n c).unop (X (pointTorusFeed n c) a) =
      (X (pointTorusFeed n c) a)⁻¹ :=
  (Classical.choose_spec (exists_pointInv n c)).2 a

/-- The relabelling of a class with itself is the identity. -/
theorem pointRelabel_self (c : SaturatedCoordinateGroupoid (pointFeed n)) :
    pointRelabel n c c = 𝟙 _ :=
  op_hom_ext (fun k => pointRelabel_X n c c k k) (pointRelabel_qRoot n c c)

/-- The relabellings compose. -/
theorem pointRelabel_comp (c c' c'' : SaturatedCoordinateGroupoid (pointFeed n)) :
    pointRelabel n c c' ≫ pointRelabel n c' c'' = pointRelabel n c c'' := by
  obtain ⟨σ, -⟩ := exists_equiv_punit n c
  obtain ⟨σ', -⟩ := exists_equiv_punit n c'
  refine op_hom_ext (fun k => ?_) ?_
  · change TorusHom.toRingHom (pointRelabel n c c').unop
      (TorusHom.toRingHom (pointRelabel n c' c'').unop (X (pointTorusFeed n c'') k)) = _
    rw [pointRelabel_X n c' c'' (σ'.symm PUnit.unit) k,
      pointRelabel_X n c c' (σ.symm PUnit.unit) (σ'.symm PUnit.unit),
      pointRelabel_X n c c'' (σ.symm PUnit.unit) k]
  · change TorusHom.toRingHom (pointRelabel n c c').unop
      (TorusHom.toRingHom (pointRelabel n c' c'').unop (qRoot (pointTorusFeed n c''))) = _
    rw [pointRelabel_qRoot, pointRelabel_qRoot, pointRelabel_qRoot]

/-- The inversion is an involution. -/
theorem pointInv_comp_self (c : SaturatedCoordinateGroupoid (pointFeed n)) :
    pointInv n c ≫ pointInv n c = 𝟙 _ := by
  refine op_hom_ext (fun k => ?_) ?_
  · change TorusHom.toRingHom (pointInv n c).unop
      (TorusHom.toRingHom (pointInv n c).unop (X (pointTorusFeed n c) k)) = X (pointTorusFeed n c) k
    rw [pointInv_X, map_inv₀, pointInv_X, inv_inv]
  · change TorusHom.toRingHom (pointInv n c).unop
      (TorusHom.toRingHom (pointInv n c).unop (qRoot (pointTorusFeed n c))) =
        qRoot (pointTorusFeed n c)
    rw [pointInv_qRoot, pointInv_qRoot]

/-- The inversions commute with the relabellings. -/
theorem pointInv_comp_pointRelabel (c c' : SaturatedCoordinateGroupoid (pointFeed n)) :
    pointInv n c ≫ pointRelabel n c c' = pointRelabel n c c' ≫ pointInv n c' := by
  obtain ⟨σ, -⟩ := exists_equiv_punit n c
  refine op_hom_ext (fun k => ?_) ?_
  · change TorusHom.toRingHom (pointInv n c).unop
        (TorusHom.toRingHom (pointRelabel n c c').unop (X (pointTorusFeed n c') k)) =
      TorusHom.toRingHom (pointRelabel n c c').unop
        (TorusHom.toRingHom (pointInv n c').unop (X (pointTorusFeed n c') k))
    rw [pointRelabel_X n c c' (σ.symm PUnit.unit) k, pointInv_X n c, pointInv_X n c',
      map_inv₀ (TorusHom.toRingHom (pointRelabel n c c').unop),
      pointRelabel_X n c c' (σ.symm PUnit.unit) k]
  · change TorusHom.toRingHom (pointInv n c).unop
        (TorusHom.toRingHom (pointRelabel n c c').unop (qRoot (pointTorusFeed n c'))) =
      TorusHom.toRingHom (pointRelabel n c c').unop
        (TorusHom.toRingHom (pointInv n c').unop (qRoot (pointTorusFeed n c')))
    rw [pointRelabel_qRoot, pointInv_qRoot, pointInv_qRoot, pointRelabel_qRoot]

/-- The quantum cluster X-variety of the one-point feed with multiplier `n + 1`: a class goes
to the quantum torus algebra in one generator `X` of its representative, a feed isomorphism to
the relabelling and a mutation to the inversion `X ↦ X⁻¹`. -/
noncomputable def pointXVariety :
    SaturatedCoordinateGroupoid (pointFeed n) ⥤ QuantumTorusCatᵒᵖ :=
  pointFunctor n (fun c => op (QuantumTorusCat.of (pointTorusFeed n c))) (pointRelabel n)
    (pointInv n) (pointRelabel_self n) (pointRelabel_comp n) (pointInv_comp_self n)
    (pointInv_comp_pointRelabel n)

/-- The homomorphism of skew fields that a functor attaches to a morphism, from the image of
the morphism. -/
theorem torusMap_eq_of_eq {i : IndexedFeed.{0}}
    {F : SaturatedCoordinateGroupoid i ⥤ QuantumTorusCatᵒᵖ}
    {t : ∀ c : SaturatedCoordinateGroupoid i, Feed (representative c).1}
    (hobj : ∀ c, F.obj c = op ⟨(representative c).1, t c⟩)
    {c c' : SaturatedCoordinateGroupoid i} (w : c ⟶ c')
    {m : (op ⟨(representative c).1, t c⟩ : QuantumTorusCatᵒᵖ) ⟶
      op ⟨(representative c').1, t c'⟩}
    (e : eqToHom (hobj c).symm ≫ F.map w ≫ eqToHom (hobj c') = m) :
    torusMap F t hobj w = TorusHom.toRingHom m.unop := by
  subst e
  rfl

/-- The one-point feeds have a quantum cluster X-variety: the functor `pointXVariety`. -/
theorem isQuantumXVariety_pointXVariety : IsQuantumXVariety (pointFeed n) (pointXVariety n) := by
  refine ⟨pointTorusFeed n, toRationalFeed_pointTorusFeed n, fun c => rfl,
    fun c c' σ h => ?_, fun c c' k μ h => ?_⟩
  · have e : torusMap (pointXVariety n) (pointTorusFeed n) (fun c => rfl) (isoHom c c' σ h) =
        TorusHom.toRingHom (pointRelabel n c c').unop :=
      torusMap_eq_of_eq _ _ ((Category.id_comp _).trans ((Category.comp_id _).trans
        (pointFunctor_map_isoHom n _ _ _ _ _ _ _ c c' σ h)))
    exact ⟨(DFunLike.congr_fun e _).trans (pointRelabel_qRoot n c c'),
      fun j => (DFunLike.congr_fun e _).trans (pointRelabel_X n c c' j (σ j))⟩
  · have e : torusMap (pointXVariety n) (pointTorusFeed n) (fun c => rfl)
        (mutationHom c c' k μ h) =
        TorusHom.toRingHom (pointInv n c ≫ pointRelabel n c c').unop :=
      torusMap_eq_of_eq _ _ ((Category.id_comp _).trans ((Category.comp_id _).trans
        (pointFunctor_map_mutationHom n _ _ _ _ _ _ _ c c' k μ h)))
    have := subsingleton_representative n c
    refine ⟨(DFunLike.congr_fun e _).trans ?_, fun j => (DFunLike.congr_fun e _).trans ?_⟩
    · change TorusHom.toRingHom (pointInv n c).unop
        (TorusHom.toRingHom (pointRelabel n c c').unop (qRoot (pointTorusFeed n c'))) = _
      rw [pointRelabel_qRoot, pointInv_qRoot]
    · rw [Subsingleton.elim j k, mutationImage_self]
      change TorusHom.toRingHom (pointInv n c).unop
        (TorusHom.toRingHom (pointRelabel n c c').unop (X (pointTorusFeed n c') (μ k))) = _
      rw [pointRelabel_X n c c' k (μ k), pointInv_X]

/-- A one-point feed has a quantum cluster X-variety, and exactly one. -/
theorem existsUnique_isQuantumXVariety_pointFeed :
    ∃! F : SaturatedCoordinateGroupoid (pointFeed n) ⥤ QuantumTorusCatᵒᵖ,
      IsQuantumXVariety (pointFeed n) F :=
  ⟨pointXVariety n, isQuantumXVariety_pointXVariety n,
    fun _ hG => eq_of_isQuantumXVariety hG (isQuantumXVariety_pointXVariety n)⟩

/-- In the skew field of a feed with one index the generator is not its own inverse. -/
theorem X_ne_inv {I : Type} [Finite I] [Subsingleton I] (f : Feed I) (k : I) :
    X f k ≠ (X f k)⁻¹ := by
  intro h
  have hl := QuantumTorusCatSanity.linearIndependent_prod_zpow_X f (l := [k])
    (List.nodup_singleton k)
    (fun j => by rw [Subsingleton.elim j k]; exact List.mem_singleton_self k)
  have h2 : (fun a : I → ℤ => ([k].map fun j => X f j ^ a j).prod) (fun _ => 1) =
      (fun a : I → ℤ => ([k].map fun j => X f j ^ a j).prod) (fun _ => -1) := by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_one,
      zpow_neg_one]
    exact h
  have h3 := congrFun (hl.injective h2) k
  norm_num at h3

/-- The functor on the saturated coordinate groupoid of a one-point feed that sends every
class to the quantum torus algebra of its representative and every morphism, the mutations
too, to the relabelling. -/
noncomputable def pointRelabelFunctor :
    SaturatedCoordinateGroupoid (pointFeed n) ⥤ QuantumTorusCatᵒᵖ :=
  pointFunctor n (fun c => op (QuantumTorusCat.of (pointTorusFeed n c))) (pointRelabel n)
    (fun _ => 𝟙 _) (pointRelabel_self n) (pointRelabel_comp n) (fun _ => Category.id_comp _)
    (fun _ _ => (Category.id_comp _).trans (Category.comp_id _).symm)

/-- The representative of the class of a one-point feed has a mutation, with itself as
value. -/
theorem exists_isMutation_representative (c : SaturatedCoordinateGroupoid (pointFeed n)) :
    ∃ (k : (representative c).1) (μ : (representative c).1 ≃ (representative c).1),
      (representative c).2.IsMutation (representative c).2 k μ := by
  obtain ⟨σ, hσ⟩ := exists_equiv_punit n c
  exact ⟨_, _, SaturatedTests.isMutation_of_isMutation_of_isIsomorphism
    (SaturatedTests.isMutation_of_isIsomorphism_of_isMutation hσ
      (SaturatedTests.isMutation_pointFeed n)) (SaturatedTests.isIsomorphism_symm hσ)⟩

/-- The functor that sends the mutations to relabellings is not the quantum cluster
X-variety: a mutation must invert the generator, which is not its own inverse. -/
theorem not_isQuantumXVariety_pointRelabelFunctor :
    ¬IsQuantumXVariety (pointFeed n) (pointRelabelFunctor n) := by
  intro hF
  obtain ⟨k, μ, hμ⟩ := exists_isMutation_representative n (base (pointFeed n))
  have := subsingleton_representative n (base (pointFeed n))
  have h1 := torusMap_mutationHom_X_self hF (toRationalFeed_pointTorusFeed n) (fun c => rfl)
    (base (pointFeed n)) (base (pointFeed n)) k μ hμ
  have e : torusMap (pointRelabelFunctor n) (pointTorusFeed n) (fun c => rfl)
      (mutationHom (base (pointFeed n)) (base (pointFeed n)) k μ hμ) =
      TorusHom.toRingHom
        (𝟙 _ ≫ pointRelabel n (base (pointFeed n)) (base (pointFeed n))).unop :=
    torusMap_eq_of_eq _ _ ((Category.id_comp _).trans ((Category.comp_id _).trans
      (pointFunctor_map_mutationHom n _ _ _ _ _ _ _ _ _ k μ hμ)))
  rw [Category.id_comp] at e
  exact X_ne_inv (pointTorusFeed n (base (pointFeed n))) k
    (((pointRelabel_X n _ _ k (μ k)).symm.trans (DFunLike.congr_fun e _).symm).trans h1)

/-- A feed on one index whose multiplier is a positive integer has a quantum cluster
X-variety. -/
theorem exists_isQuantumXVariety_punit (f : RationalFeed PUnit.{1}) (n : ℕ)
    (hd : f.d PUnit.unit = n + 1) :
    ∃ F : SaturatedCoordinateGroupoid ⟨FintypeCat.of PUnit, f⟩ ⥤ QuantumTorusCatᵒᵖ,
      IsQuantumXVariety ⟨FintypeCat.of PUnit, f⟩ F := by
  obtain rfl : f = (pointFeed n).2 :=
    RationalFeed.ext (Matrix.ext fun a _ => SaturatedTests.ε_self f a) (funext fun _ => hd)
  exact ⟨pointXVariety n, isQuantumXVariety_pointXVariety n⟩

end PointFeed

/-! ### Quantum mutations of feeds with multipliers `1` -/

section UnitMultipliers

open LaurentPolynomial

variable {I I' : Type} [Finite I] [Finite I']

/-- A homomorphism of division rings carries the factors of the quantum mutation formula to the
factors of the images. -/
theorem map_mutationFactor {D D' : Type*} [DivisionRing D] [DivisionRing D'] (ψ : D →+* D')
    (qk x : D) (e : ℤ) : ψ (mutationFactor qk x e) = mutationFactor (ψ qk) (ψ x) e := by
  simp only [mutationFactor, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun a _ => ?_)
  simp only [Function.comp_apply, map_zpow₀, map_add, map_one, map_mul, map_pow]

/-- The products of the powers of exponents `m` and `-m` of pairwise commuting non-zero
elements of a division ring are inverse to each other. -/
theorem prod_map_zpow_mul_prod_map_zpow_neg {D : Type*} [DivisionRing D] (g : ℕ → D)
    (hg : ∀ a b, Commute (g a) (g b)) (h0 : ∀ a, g a ≠ 0) (m : ℤ) (l : List ℕ) :
    (l.map fun a => g a ^ m).prod * (l.map fun a => g a ^ (-m)).prod = 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hc : Commute (l.map fun b => g b ^ m).prod (g a ^ (-m)) :=
      Commute.list_prod_left _ _ fun x hx => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
        exact (hg b a).zpow_zpow₀ m (-m)
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_assoc,
      ← mul_assoc _ (g a ^ (-m)), hc.eq, mul_assoc, ih, mul_one, ← zpow_add₀ (h0 a),
      add_neg_cancel, zpow_zero]

/-- The factors of the quantum mutation formula for `x`, `e` and for `x⁻¹`, `-e` are inverse
to each other, in a division ring in which `q_k` commutes with `x` and, if `e ≠ 0`, no element
`1 + q_k ^ (2 * a - 1) * x ^ (-sgn e)` vanishes. -/
theorem mutationFactor_mul_mutationFactor_inv {D : Type*} [DivisionRing D] (qk x : D) (e : ℤ)
    (hc : Commute qk x) (h : e ≠ 0 → ∀ a : ℕ, 1 + qk ^ (2 * a - 1) * x ^ (-e.sign) ≠ 0) :
    mutationFactor qk x e * mutationFactor qk x⁻¹ (-e) = 1 := by
  rcases eq_or_ne e 0 with rfl | he
  · rw [neg_zero, mutationFactor_zero, mutationFactor_zero, one_mul]
  have hg : ∀ a b : ℕ, Commute (1 + qk ^ (2 * a - 1) * x ^ (-e.sign))
      (1 + qk ^ (2 * b - 1) * x ^ (-e.sign)) := fun a b =>
    (Commute.one_left _).add_left ((Commute.one_right _).add_right
      ((((Commute.refl qk).pow_pow _ _).mul_right ((hc.pow_left _).zpow_right₀ _)).mul_left
        (((hc.pow_left _).zpow_right₀ _).symm.mul_right (Commute.refl _))))
  have h1 := prod_map_zpow_mul_prod_map_zpow_neg
    (fun a : ℕ => 1 + qk ^ (2 * a - 1) * x ^ (-e.sign)) hg (h he) (-e.sign)
    (List.range' 1 e.natAbs)
  simp only [neg_neg] at h1
  simpa only [mutationFactor, Int.natAbs_neg, Int.sign_neg, neg_neg, inv_zpow', neg_neg] using h1

/-- The elements `1 + q ^ (m / N) * X k` of the skew field of a feed are not zero. -/
theorem one_add_qRoot_zpow_mul_X_ne_zero (f : Feed I) (k : I) (m : ℤ) :
    1 + qRoot f ^ m * X f k ≠ 0 := by
  classical
  rw [qRoot, ← LaurentSkewField.algebraMap_T, ← Algebra.smul_def, X, ← map_smul,
    ← map_one (Skein.QuantumTorus.toFractionField laurentRoot f.torusForm), ← map_add]
  refine Skein.QuantumTorus.toFractionField_ne_zero
    (Skein.QuantumTorus.one_add_smul_e_ne_zero _ fun h => ?_)
  have h1 := congrFun h k
  simp at h1

/-- The elements `1 + q ^ (m / N) * (X k)⁻¹` of the skew field of a feed are not zero. -/
theorem one_add_qRoot_zpow_mul_inv_X_ne_zero (f : Feed I) (k : I) (m : ℤ) :
    1 + qRoot f ^ m * (X f k)⁻¹ ≠ 0 := by
  let : Fintype I := Fintype.ofFinite I
  classical
  have hinv : (X f k)⁻¹ = Skein.QuantumTorus.toFractionField laurentRoot f.torusForm
      (Skein.QuantumTorus.e laurentRoot f.torusForm (-Pi.single k 1)) :=
    XMutationModel.inv_xCoord (R := ℚ[T;T⁻¹]) laurentRoot
      (ε := Matrix.of (QuantumTorus.scaledSkew f)) (QuantumTorus.scaledSkew_antisymm f) k
  rw [qRoot, ← LaurentSkewField.algebraMap_T, ← Algebra.smul_def, hinv, ← map_smul,
    ← map_one (Skein.QuantumTorus.toFractionField laurentRoot f.torusForm), ← map_add]
  refine Skein.QuantumTorus.toFractionField_ne_zero
    (Skein.QuantumTorus.one_add_smul_e_ne_zero _ fun h => ?_)
  have h1 := congrFun h k
  simp at h1

/-- The factors of the quantum mutation formula of a feed for `X k`, `e` and for `(X k)⁻¹`,
`-e` are inverse to each other. -/
theorem mutationFactor_X_mul_mutationFactor_inv_X (f : Feed I) (k : I) (n : ℕ) (e : ℤ) :
    mutationFactor (qRoot f ^ n) (X f k) e * mutationFactor (qRoot f ^ n) (X f k)⁻¹ (-e) =
      1 := by
  refine mutationFactor_mul_mutationFactor_inv _ _ _
    ((show Commute (qRoot f) (X f k) from QuantumTorusCatSanity.qRoot_central f _).pow_left n)
    fun he a => ?_
  rw [← pow_mul, ← zpow_natCast]
  rcases lt_or_gt_of_ne he with h | h
  · rw [Int.sign_eq_neg_one_of_neg h, neg_neg, zpow_one]
    exact one_add_qRoot_zpow_mul_X_ne_zero f k _
  · rw [Int.sign_eq_one_of_pos h, zpow_neg_one]
    exact one_add_qRoot_zpow_mul_inv_X_ne_zero f k _

/-- For a feed with multipliers `1`, the exponent `N / d k` of `q_k` is `1`. -/
theorem lcmD_div_d_of_d_eq_one (f : Feed I) (hd : ∀ l, f.d l = 1) (k : I) :
    QuantumTorus.lcmD f / f.d k = 1 := by
  rw [QuantumTorus.lcmD_eq_one _ hd, hd k]

open Classical in
/-- The quantum mutation between feeds with multipliers `1` on two index sets: if a bijection
`μ` of the index sets carries the mutation of the matrix of `f` in the direction `k` to the
matrix of `f'`, there is a morphism of `QTor*` from the quantum torus algebra of `f'` to that
of `f` that fixes `q` and sends `X' (μ j)` to the right-hand side of the quantum mutation
formula. -/
theorem exists_hom_mutationImage (f : Feed I) (f' : Feed I') (k : I) (μ : I ≃ I')
    (hd : ∀ l, f.d l = 1) (hd' : ∀ l, f'.d l = 1)
    (hε : ∀ a b, f'.ε (μ a) (μ b) = matrixMutation id f.ε k a b) :
    ∃ φ : QuantumTorusCat.of f' ⟶ QuantumTorusCat.of f,
      TorusHom.toRingHom φ (qRoot f') = qRoot f ∧
        ∀ j, TorusHom.toRingHom φ (X f' (μ j)) = mutationImage f (qRoot f) (X f) k j := by
  let : Fintype I := Fintype.ofFinite I
  have hskew : ∀ a b, f.ε a b = -f.ε b a := fun a b => by
    rw [← QuantumTorus.scaledSkew_eq_of_d_eq_one f hd,
      ← QuantumTorus.scaledSkew_eq_of_d_eq_one f hd]
    exact QuantumTorus.scaledSkew_antisymm f a b
  let f'' : Feed I :=
    { ε := matrixMutation id f.ε k
      d := fun _ => 1
      d_pos := fun _ => Nat.one_pos
      skew := fun a b => by
        rw [XMutationModel.matrixMutation_skew hskew k a b]
        push_cast
        ring }
  obtain ⟨ν, hq, hν⟩ := exists_iso_mutationImage f f'' k hd (fun _ => rfl) rfl
  obtain ⟨ψ, hq', hψ⟩ := QuantumTorusCat.exists_hom_relabel f'' f' μ hε fun a => hd' (μ a)
  refine ⟨ψ ≫ ν.hom, ?_, fun j => ?_⟩
  · rw [QuantumTorusCatSanity.comp_apply]
    exact (congrArg _ hq').trans hq
  · rw [QuantumTorusCatSanity.comp_apply]
    exact (congrArg _ (hψ j)).trans (hν j)

end UnitMultipliers

section UnitFeed

open Classical in
/-- The feed with multipliers `1` on the index set of a feed with rational multipliers: its
matrix is that of the feed if all the multipliers of the feed are `1`, and zero if not. -/
noncomputable def unitFeed (g : IndexedFeed.{0}) : Feed g.1 where
  ε := if ∀ a, g.2.d a = 1 then g.2.ε else 0
  d _ := 1
  d_pos _ := Nat.one_pos
  skew k l := by
    split_ifs with h
    · have h1 := g.2.skew k l
      rw [h k, h l] at h1
      simpa using h1
    · simp

/-- The matrix of `unitFeed g` is the matrix of `g`, if the multipliers of `g` are `1`. -/
theorem unitFeed_ε {g : IndexedFeed.{0}} (hd : ∀ a, g.2.d a = 1) : (unitFeed g).ε = g.2.ε :=
  if_pos hd

/-- The feed `unitFeed g` is `g`, as a feed with rational multipliers, if the multipliers of
`g` are `1`. -/
theorem toRationalFeed_unitFeed {g : IndexedFeed.{0}} (hd : ∀ a, g.2.d a = 1) :
    (unitFeed g).toRationalFeed = g.2 :=
  RationalFeed.ext (unitFeed_ε hd) (funext fun a => by
    rw [hd a]
    exact Nat.cast_one)

variable {x g y : IndexedFeed.{0}}

/-- The relabelling of the generators along a feed isomorphism, as a morphism of `QTor*`. -/
theorem exists_relabelHom (σ : x.1 ≃ g.1) (h : x.2.IsIsomorphism g.2 σ) :
    ∃ φ : QuantumTorusCat.of (unitFeed g) ⟶ QuantumTorusCat.of (unitFeed x),
      TorusHom.toRingHom φ (qRoot (unitFeed g)) = qRoot (unitFeed x) ∧
        ∀ a, TorusHom.toRingHom φ (X (unitFeed g) (σ a)) = X (unitFeed x) a := by
  refine QuantumTorusCat.exists_hom_relabel (unitFeed x) (unitFeed g) σ (fun a b => ?_)
    fun _ => rfl
  by_cases hd : ∀ a, x.2.d a = 1
  · have hd' : ∀ a, g.2.d a = 1 := fun a => by
      rw [← σ.apply_symm_apply a, h.2, hd]
    rw [unitFeed_ε hd, unitFeed_ε hd', h.1]
  · have hd' : ¬∀ a, g.2.d a = 1 := fun h' => hd fun a => by rw [← h.2, h']
    simp [unitFeed, hd, hd']

/-- The relabelling of the generators along a feed isomorphism `σ`: the morphism of `QTor*`
that fixes `q` and sends `X' (σ a)` to `X a`. -/
noncomputable def relabelHom (σ : x.1 ≃ g.1) (h : x.2.IsIsomorphism g.2 σ) :
    QuantumTorusCat.of (unitFeed g) ⟶ QuantumTorusCat.of (unitFeed x) :=
  (exists_relabelHom σ h).choose

/-- The relabelling fixes `q`. -/
theorem relabelHom_qRoot (σ : x.1 ≃ g.1) (h : x.2.IsIsomorphism g.2 σ) :
    TorusHom.toRingHom (relabelHom σ h) (qRoot (unitFeed g)) = qRoot (unitFeed x) :=
  (exists_relabelHom σ h).choose_spec.1

/-- The relabelling along `σ` sends `X' (σ a)` to `X a`. -/
theorem relabelHom_X (σ : x.1 ≃ g.1) (h : x.2.IsIsomorphism g.2 σ) (a : x.1) :
    TorusHom.toRingHom (relabelHom σ h) (X (unitFeed g) (σ a)) = X (unitFeed x) a :=
  (exists_relabelHom σ h).choose_spec.2 a

open Classical in
/-- The quantum mutation along a mutation of feeds, as a morphism of `QTor*`, for feeds with
multipliers `1`. -/
theorem exists_mutationTorusHom (k : x.1) (μ : x.1 ≃ g.1) (h : x.2.IsMutation g.2 k μ) :
    ∃ φ : QuantumTorusCat.of (unitFeed g) ⟶ QuantumTorusCat.of (unitFeed x),
      (∀ a, x.2.d a = 1) → TorusHom.toRingHom φ (qRoot (unitFeed g)) = qRoot (unitFeed x) ∧
        ∀ j, TorusHom.toRingHom φ (X (unitFeed g) (μ j)) =
          mutationImage (unitFeed x) (qRoot (unitFeed x)) (X (unitFeed x)) k j := by
  by_cases hd : ∀ a, x.2.d a = 1
  · have hd' : ∀ a, g.2.d a = 1 := fun a => by
      rw [← μ.apply_symm_apply a, h.1, hd]
    obtain ⟨φ, hφ⟩ := exists_hom_mutationImage (unitFeed x) (unitFeed g) k μ (fun _ => rfl)
      (fun _ => rfl) fun a b => by
        rw [unitFeed_ε hd, unitFeed_ε hd']
        exact matrixMutation_of_isMutation h a b
    exact ⟨φ, fun _ => hφ⟩
  · have hd' : ¬∀ a, g.2.d a = 1 := fun h' => hd fun a => by rw [← h.1, h']
    obtain ⟨φ, -⟩ := QuantumTorusCat.exists_hom_relabel (unitFeed x) (unitFeed g) μ
      (fun a b => by simp [unitFeed, hd, hd']) fun _ => rfl
    exact ⟨φ, fun h' => absurd h' hd⟩

/-- The quantum mutation along a mutation `μ` of feeds in a direction `k`: a morphism of
`QTor*` that, for feeds with multipliers `1`, fixes `q` and sends `X' (μ j)` to the right-hand
side of the quantum mutation formula. -/
noncomputable def mutationTorusHom (k : x.1) (μ : x.1 ≃ g.1) (h : x.2.IsMutation g.2 k μ) :
    QuantumTorusCat.of (unitFeed g) ⟶ QuantumTorusCat.of (unitFeed x) :=
  (exists_mutationTorusHom k μ h).choose

/-- The quantum mutation fixes `q`. -/
theorem mutationTorusHom_qRoot (hd : ∀ a, x.2.d a = 1) (k : x.1) (μ : x.1 ≃ g.1)
    (h : x.2.IsMutation g.2 k μ) :
    TorusHom.toRingHom (mutationTorusHom k μ h) (qRoot (unitFeed g)) = qRoot (unitFeed x) :=
  ((exists_mutationTorusHom k μ h).choose_spec hd).1

/-- The quantum mutation along `μ` in the direction `k` sends `X' (μ j)` to the right-hand side
of the quantum mutation formula. -/
theorem mutationTorusHom_X (hd : ∀ a, x.2.d a = 1) (k : x.1) (μ : x.1 ≃ g.1)
    (h : x.2.IsMutation g.2 k μ) (j : x.1) :
    TorusHom.toRingHom (mutationTorusHom k μ h) (X (unitFeed g) (μ j)) =
      mutationImage (unitFeed x) (qRoot (unitFeed x)) (X (unitFeed x)) k j :=
  ((exists_mutationTorusHom k μ h).choose_spec hd).2 j

/-- Relabellings compose. -/
theorem relabelHom_comp (σ : x.1 ≃ g.1) (τ : g.1 ≃ y.1) (hσ : x.2.IsIsomorphism g.2 σ)
    (hτ : g.2.IsIsomorphism y.2 τ) (hστ : x.2.IsIsomorphism y.2 (σ.trans τ)) :
    relabelHom τ hτ ≫ relabelHom σ hσ = relabelHom (σ.trans τ) hστ := by
  refine QuantumTorusCatSanity.hom_ext (fun k => ?_) ?_
  · obtain ⟨a, rfl⟩ := (σ.trans τ).surjective k
    rw [QuantumTorusCatSanity.comp_apply, relabelHom_X (σ.trans τ) hστ a]
    exact (congrArg _ (relabelHom_X τ hτ (σ a))).trans (relabelHom_X σ hσ a)
  · rw [QuantumTorusCatSanity.comp_apply, relabelHom_qRoot (σ.trans τ) hστ]
    exact (congrArg _ (relabelHom_qRoot τ hτ)).trans (relabelHom_qRoot σ hσ)

/-- The relabelling along the identity is the identity. -/
theorem relabelHom_refl (h : x.2.IsIsomorphism x.2 (Equiv.refl x.1)) :
    relabelHom (Equiv.refl x.1) h = 𝟙 _ := by
  refine QuantumTorusCatSanity.hom_ext (fun k => ?_) ?_
  · exact relabelHom_X (Equiv.refl x.1) h k
  · exact relabelHom_qRoot (Equiv.refl x.1) h

/-- A relabelling carries the right-hand sides of the quantum mutation formula of a feed to
those of the relabelled feed. -/
theorem relabelHom_mutationImage (hd : ∀ a, x.2.d a = 1) (σ : x.1 ≃ g.1)
    (hσ : x.2.IsIsomorphism g.2 σ) (k : g.1) (a : x.1) :
    TorusHom.toRingHom (relabelHom σ hσ)
        (mutationImage (unitFeed g) (qRoot (unitFeed g)) (X (unitFeed g)) k (σ a)) =
      mutationImage (unitFeed x) (qRoot (unitFeed x)) (X (unitFeed x)) (σ.symm k) a := by
  have hd' : ∀ a, g.2.d a = 1 := fun a => by
    rw [← σ.apply_symm_apply a, hσ.2, hd]
  have hk : TorusHom.toRingHom (relabelHom σ hσ) (X (unitFeed g) k) =
      X (unitFeed x) (σ.symm k) := by
    have h := relabelHom_X σ hσ (σ.symm k)
    rwa [σ.apply_symm_apply] at h
  by_cases ha : σ a = k
  · have ha' : a = σ.symm k := by rw [← ha, σ.symm_apply_apply]
    rw [ha, ha', mutationImage_self, mutationImage_self, map_inv₀, hk]
  · have ha' : a ≠ σ.symm k := fun h => ha (by rw [h, σ.apply_symm_apply])
    have hε : (unitFeed g).ε (σ a) k = (unitFeed x).ε a (σ.symm k) := by
      rw [unitFeed_ε hd, unitFeed_ε hd', ← hσ.1, σ.apply_symm_apply]
    rw [mutationImage_of_ne _ _ _ ha, mutationImage_of_ne _ _ _ ha', map_mul,
      map_mutationFactor, map_pow, relabelHom_qRoot, relabelHom_X, hk, hε,
      lcmD_div_d_of_d_eq_one _ (fun _ => rfl), lcmD_div_d_of_d_eq_one _ (fun _ => rfl)]

/-- A relabelling followed by a quantum mutation is the quantum mutation along the composite
bijection. -/
theorem mutationTorusHom_comp_relabelHom (hd : ∀ a, x.2.d a = 1) (σ : x.1 ≃ g.1) (k : g.1)
    (μ : g.1 ≃ y.1) (hσ : x.2.IsIsomorphism g.2 σ) (hμ : g.2.IsMutation y.2 k μ)
    (hσμ : x.2.IsMutation y.2 (σ.symm k) (σ.trans μ)) :
    mutationTorusHom k μ hμ ≫ relabelHom σ hσ =
      mutationTorusHom (σ.symm k) (σ.trans μ) hσμ := by
  have hd' : ∀ a, g.2.d a = 1 := fun a => by
    rw [← σ.apply_symm_apply a, hσ.2, hd]
  refine QuantumTorusCatSanity.hom_ext (fun j => ?_) ?_
  · obtain ⟨a, rfl⟩ := (σ.trans μ).surjective j
    rw [QuantumTorusCatSanity.comp_apply, mutationTorusHom_X hd (σ.symm k) (σ.trans μ) hσμ a]
    exact (congrArg _ (mutationTorusHom_X hd' k μ hμ (σ a))).trans
      (relabelHom_mutationImage hd σ hσ k a)
  · rw [QuantumTorusCatSanity.comp_apply,
      mutationTorusHom_qRoot hd (σ.symm k) (σ.trans μ) hσμ]
    exact (congrArg _ (mutationTorusHom_qRoot hd' k μ hμ)).trans (relabelHom_qRoot σ hσ)

/-- A quantum mutation followed by a relabelling is the quantum mutation along the composite
bijection. -/
theorem relabelHom_comp_mutationTorusHom (hd : ∀ a, x.2.d a = 1) (k : x.1) (μ : x.1 ≃ g.1)
    (σ : g.1 ≃ y.1) (hμ : x.2.IsMutation g.2 k μ) (hσ : g.2.IsIsomorphism y.2 σ)
    (hμσ : x.2.IsMutation y.2 k (μ.trans σ)) :
    relabelHom σ hσ ≫ mutationTorusHom k μ hμ = mutationTorusHom k (μ.trans σ) hμσ := by
  refine QuantumTorusCatSanity.hom_ext (fun j => ?_) ?_
  · obtain ⟨a, rfl⟩ := (μ.trans σ).surjective j
    rw [QuantumTorusCatSanity.comp_apply, mutationTorusHom_X hd k (μ.trans σ) hμσ a]
    exact (congrArg _ (relabelHom_X σ hσ (μ a))).trans (mutationTorusHom_X hd k μ hμ a)
  · rw [QuantumTorusCatSanity.comp_apply, mutationTorusHom_qRoot hd k (μ.trans σ) hμσ]
    exact (congrArg _ (relabelHom_qRoot σ hσ)).trans (mutationTorusHom_qRoot hd k μ hμ)

/-- A quantum mutation followed by the quantum mutation of the mutated feed in the same
direction is the identity. -/
theorem mutationTorusHom_comp_mutationTorusHom (hd : ∀ a, x.2.d a = 1) (k : x.1)
    (μ : x.1 ≃ g.1) (hμ : x.2.IsMutation g.2 k μ) (hμ' : g.2.IsMutation x.2 (μ k) μ.symm) :
    mutationTorusHom (μ k) μ.symm hμ' ≫ mutationTorusHom k μ hμ = 𝟙 _ := by
  have hd' : ∀ a, g.2.d a = 1 := fun a => by
    rw [← μ.apply_symm_apply a, hμ.1, hd]
  have hk : TorusHom.toRingHom (mutationTorusHom k μ hμ) (X (unitFeed g) (μ k)) =
      (X (unitFeed x) k)⁻¹ :=
    (mutationTorusHom_X hd k μ hμ k).trans (mutationImage_self _ _ _ _)
  refine QuantumTorusCatSanity.hom_ext (fun j => ?_) ?_
  · have h1 := mutationTorusHom_X hd' (μ k) μ.symm hμ' (μ j)
    rw [μ.symm_apply_apply] at h1
    rw [QuantumTorusCatSanity.comp_apply]
    refine (congrArg _ h1).trans ?_
    by_cases hj : j = k
    · rw [hj, mutationImage_self, map_inv₀, hk, inv_inv]
      rfl
    · have hε : (unitFeed g).ε (μ j) (μ k) = -(unitFeed x).ε j k := by
        rw [unitFeed_ε hd, unitFeed_ε hd']
        exact hμ.2.1 j k (Or.inr rfl)
      rw [mutationImage_of_ne _ _ _ (fun h => hj (μ.injective h)), map_mul, map_mutationFactor,
        map_pow, mutationTorusHom_qRoot hd k μ hμ, mutationTorusHom_X hd k μ hμ j, hk, hε,
        mutationImage_of_ne _ _ _ hj, mul_assoc,
        lcmD_div_d_of_d_eq_one _ (fun _ => rfl), lcmD_div_d_of_d_eq_one _ (fun _ => rfl),
        mutationFactor_X_mul_mutationFactor_inv_X, mul_one]
      rfl
  · rw [QuantumTorusCatSanity.comp_apply]
    exact (congrArg _ (mutationTorusHom_qRoot hd' (μ k) μ.symm hμ')).trans
      (mutationTorusHom_qRoot hd k μ hμ)

end UnitFeed

/-! ### The quantum cluster X-variety of a feed free of polygons -/

section PathFunctor

/-- The morphism of `QTor*` of a letter: the relabelling for a feed isomorphism, and the quantum
mutation for a mutation. -/
noncomputable def letterHom {g g' : IndexedFeed.{0}} (e : g ⟶ g') :
    QuantumTorusCat.of (unitFeed g') ⟶ QuantumTorusCat.of (unitFeed g) :=
  Sum.elim (fun σ => relabelHom σ.1 σ.2) (fun kμ => mutationTorusHom kμ.1.1 kμ.1.2 kμ.2)
    (e : FeedStep g g')

/-- The functor from the formal composites of mutations and feed isomorphisms to `QPos*` that
sends a feed to the quantum torus algebra of `unitFeed` and a letter to its morphism. -/
noncomputable def pathFunctor : Paths IndexedFeed.{0} ⥤ QuantumTorusCatᵒᵖ :=
  Paths.lift
    { obj := fun g => op (QuantumTorusCat.of (unitFeed g))
      map := fun e => (letterHom e).op }

/-- The functor `pathFunctor` sends a feed isomorphism to the relabelling. -/
theorem pathFunctor_isoPath {f g : IndexedFeed.{0}} (σ : f.1 ≃ g.1)
    (h : f.2.IsIsomorphism g.2 σ) : pathFunctor.map (isoPath σ h) = (relabelHom σ h).op :=
  Paths.lift_toPath _ _

/-- The functor `pathFunctor` sends a mutation to the quantum mutation. -/
theorem pathFunctor_mutationPath {f g : IndexedFeed.{0}} (k : f.1) (μ : f.1 ≃ g.1)
    (h : f.2.IsMutation g.2 k μ) :
    pathFunctor.map (mutationPath k μ h) = (mutationTorusHom k μ h).op :=
  Paths.lift_toPath _ _

/-- Two mutations of a feed in the same direction with the same bijection have the same
value. -/
theorem isMutation_unique {I I' : Type} [Finite I] [Finite I'] {f : RationalFeed I}
    {g g' : RationalFeed I'} {k : I} {μ : I ≃ I'} (h : f.IsMutation g k μ)
    (h' : f.IsMutation g' k μ) : g = g' := by
  refine RationalFeed.ext (Matrix.ext fun a b => ?_) (funext fun a => ?_)
  · obtain ⟨a, rfl⟩ := μ.surjective a
    obtain ⟨b, rfl⟩ := μ.surjective b
    by_cases hab : a = k ∨ b = k
    · rw [h.2.1 a b hab, h'.2.1 a b hab]
    · rw [not_or] at hab
      rcases le_or_gt (f.ε a k * f.ε k b) 0 with hle | hlt
      · rw [h.2.2.1 a b hab.1 hab.2 hle, h'.2.2.1 a b hab.1 hab.2 hle]
      · rw [h.2.2.2 a b hab.1 hab.2 hlt, h'.2.2.2 a b hab.1 hab.2 hlt]
  · obtain ⟨a, rfl⟩ := μ.surjective a
    rw [h.1, h'.1]

/-- A feed isomorphism along the identity bijection is an equality of feeds. -/
theorem eq_of_isIsomorphism_refl {I : Type} [Finite I] {f g : RationalFeed I} {σ : I ≃ I}
    (hσ : σ = Equiv.refl I) (h : f.IsIsomorphism g σ) : g = f := by
  subst hσ
  exact RationalFeed.ext (Matrix.ext fun a b => h.1 a b) (funext fun a => h.2 a)

/-- The relabelling along a bijection equal to the identity is the identity. -/
theorem relabelHom_eq_id {x : IndexedFeed.{0}} {σ : x.1 ≃ x.1} (hσ : σ = Equiv.refl x.1)
    (h : x.2.IsIsomorphism x.2 σ) : relabelHom σ h = 𝟙 _ := by
  subst hσ
  exact relabelHom_refl h

/-- The functor `pathFunctor` sends a composite `(σ ∘ μ) ^ (2 * n)` with `i = j`, on a feed with
multipliers `1`, to an identity: the composite is a loop, the transposition is the identity and
the quantum mutations cancel in pairs. -/
theorem pathFunctor_of_isPolygonWalk {I : FintypeCat.{0}} [DecidableEq I] (i : I) :
    ∀ (n : ℕ) (f g : RationalFeed I)
      (w : (Paths.of IndexedFeed.{0}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{0}).obj ⟨I, g⟩),
      (∀ a, f.d a = 1) → IsPolygonWalk i i (n + n) f g w →
        ∃ h : f = g, pathFunctor.map w = eqToHom
          (congrArg (fun a => pathFunctor.obj ((Paths.of IndexedFeed.{0}).obj ⟨I, a⟩)) h)
  | 0, f, g, w, _, hw => by
    obtain ⟨rfl, rfl⟩ := hw
    exact ⟨rfl, by simp⟩
  | n + 1, f, g, w, hd, hw => by
    have hw' : IsPolygonWalk i i (n + n + 1 + 1) f g w := by
      rwa [show n + 1 + (n + 1) = n + n + 1 + 1 by omega] at hw
    obtain ⟨f', f'', hμ, hσ, r, hr, rfl⟩ := hw'
    obtain ⟨f₃, f₄, hμ', hσ', r', hr', rfl⟩ := hr
    obtain rfl : f' = f'' := (eq_of_isIsomorphism_refl (Equiv.swap_self i) hσ).symm
    obtain rfl : f₃ = f₄ := (eq_of_isIsomorphism_refl (Equiv.swap_self i) hσ').symm
    obtain rfl : f = f₃ := isMutation_unique (SaturatedTests.isMutation_symm hμ) hμ'
    obtain ⟨h, hr''⟩ := pathFunctor_of_isPolygonWalk i n f g r' hd hr'
    refine ⟨h, ?_⟩
    have h1 : mutationTorusHom (x := ⟨I, f'⟩) (g := ⟨I, f⟩) i (Equiv.refl I) hμ' ≫
        mutationTorusHom (x := ⟨I, f⟩) (g := ⟨I, f'⟩) i (Equiv.refl I) hμ = 𝟙 _ :=
      mutationTorusHom_comp_mutationTorusHom (x := ⟨I, f⟩) (g := ⟨I, f'⟩) hd i
        (Equiv.refl I) hμ hμ'
    have hA : pathFunctor.map (isoPath (f := ⟨I, f'⟩) (g := ⟨I, f'⟩) (Equiv.swap i i) hσ) =
        𝟙 _ := by
      rw [pathFunctor_isoPath, relabelHom_eq_id (x := ⟨I, f'⟩) (Equiv.swap_self i) hσ]
      rfl
    have hA' : pathFunctor.map (isoPath (f := ⟨I, f⟩) (g := ⟨I, f⟩) (Equiv.swap i i) hσ') =
        𝟙 _ := by
      rw [pathFunctor_isoPath, relabelHom_eq_id (x := ⟨I, f⟩) (Equiv.swap_self i) hσ']
      rfl
    have hB :
        pathFunctor.map (mutationPath (f := ⟨I, f⟩) (g := ⟨I, f'⟩) i (Equiv.refl I) hμ) ≫
          pathFunctor.map
            (mutationPath (f := ⟨I, f'⟩) (g := ⟨I, f⟩) i (Equiv.refl I) hμ') = 𝟙 _ := by
      rw [pathFunctor_mutationPath, pathFunctor_mutationPath]
      exact op_comp.symm.trans (congrArg Quiver.Hom.op h1)
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, hA, hA',
      Category.id_comp, Category.id_comp, ← Category.assoc, hB, Category.id_comp, hr'']

/-- Two formal composites from a feed `x` that are identified in the groupoid have the same
image under `pathFunctor`, if the multipliers of `x` are `1` and no two distinct indices `a`,
`b` of `x` have `|ε a b| ≤ 1`: then the only polygon relations at `x` are those with `i = j`. -/
theorem pathFunctor_eq_of_saturatedRel (x y : IndexedFeed.{0})
    (p q : (Paths.of IndexedFeed.{0}).obj x ⟶ (Paths.of IndexedFeed.{0}).obj y)
    (h : SaturatedRel (X := x) (Y := y) p q) (hd : ∀ a, x.2.d a = 1)
    (hε : ∀ a b : x.1, a ≠ b → 2 ≤ |x.2.ε a b|) :
    pathFunctor.map p = pathFunctor.map q := by
  rcases h with ⟨g, σ, τ, hσ, hτ, hστ, rfl, rfl⟩ | ⟨rfl, h, rfl, rfl⟩ |
    ⟨g, σ, k, μ, hσ, hμ, hσμ, rfl, rfl⟩ | ⟨g, k, μ, σ, hμ, hσ, hμσ, rfl, rfl⟩ |
    ⟨rfl, g, k, μ, hμ, hμ', rfl, rfl⟩ | ⟨rfl, _, i, j, p', p, ⟨h1, h2⟩, hw, rfl, rfl⟩
  · rw [Functor.map_comp, pathFunctor_isoPath, pathFunctor_isoPath, pathFunctor_isoPath]
    exact op_comp.symm.trans (congrArg Quiver.Hom.op (relabelHom_comp σ τ hσ hτ hστ))
  · rw [Functor.map_comp, pathFunctor_isoPath, relabelHom_refl]
    exact Category.id_comp _
  · rw [Functor.map_comp, pathFunctor_isoPath, pathFunctor_mutationPath,
      pathFunctor_mutationPath]
    exact op_comp.symm.trans
      (congrArg Quiver.Hom.op (mutationTorusHom_comp_relabelHom hd σ k μ hσ hμ hσμ))
  · rw [Functor.map_comp, pathFunctor_mutationPath, pathFunctor_isoPath,
      pathFunctor_mutationPath]
    exact op_comp.symm.trans
      (congrArg Quiver.Hom.op (relabelHom_comp_mutationTorusHom hd k μ σ hμ hσ hμσ))
  · have hB : pathFunctor.map (mutationPath k μ hμ) ≫
        pathFunctor.map (mutationPath (μ k) μ.symm hμ') = 𝟙 _ := by
      rw [pathFunctor_mutationPath, pathFunctor_mutationPath]
      exact op_comp.symm.trans
        (congrArg Quiver.Hom.op (mutationTorusHom_comp_mutationTorusHom hd k μ hμ hμ'))
    rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, hB, Category.id_comp]
  · by_cases hij : i = j
    · subst hij
      have hp' : p' = 0 := by
        have h0 : x.2.ε i i = 0 := SaturatedTests.ε_self x.2 i
        rw [h0] at h2
        exact Fin.ext (by simpa using h2)
      subst hp'
      obtain ⟨h, hw'⟩ := pathFunctor_of_isPolygonWalk i 2 x.2 x.2 p hd hw
      rw [hw']
      simp
    · exfalso
      have hskew : x.2.ε j i = -x.2.ε i j := by
        have h3 := x.2.skew j i
        rw [hd i, hd j, div_one, div_one] at h3
        exact_mod_cast h3
      have h4 := hε i j hij
      rw [hskew] at h1
      rw [h2] at h1 h4
      have h5 : ((p' : ℕ) : ℤ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.1 p'.2
      have h6 : (0 : ℤ) ≤ ((p' : ℕ) : ℤ) := Int.natCast_nonneg _
      rw [abs_neg, abs_of_nonneg h6] at h4
      nlinarith

end PathFunctor

section Existence

/-- The feed `i` is free of polygons: every feed equivalent to `i` has multipliers `1` and no
two distinct indices `a`, `b` with `|ε a b| ≤ 1`. Then the mutations of the feeds equivalent to
`i` satisfy no relations of the groupoid but the general ones: those of the feed isomorphisms,
and the involutivity of the mutations. -/
def IsPolygonFree (i : IndexedFeed.{0}) : Prop :=
  ∀ g : IndexedFeed.{0}, IsEquivalent i g →
    (∀ a, g.2.d a = 1) ∧ ∀ a b : g.1, a ≠ b → 2 ≤ |g.2.ε a b|

variable {i : IndexedFeed.{0}}

/-- Two formal composites from a feed equivalent to a feed free of polygons that give the same
morphism of the groupoid have the same image under `pathFunctor`. -/
theorem pathFunctor_eq_of_compClosure (hi : IsPolygonFree i) {x y : IndexedFeed.{0}}
    (hx : IsEquivalent i x)
    (p q : (Paths.of IndexedFeed.{0}).obj x ⟶ (Paths.of IndexedFeed.{0}).obj y)
    (h : HomRel.CompClosure SaturatedRel p q) : pathFunctor.map p = pathFunctor.map q := by
  cases h with
  | intro a b u m₁ m₂ v hr =>
    have ha : IsEquivalent i a := IsEquivalent.trans hx ⟨u⟩
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
    exact congrArg (fun t => pathFunctor.map u ≫ t ≫ pathFunctor.map v)
      (pathFunctor_eq_of_saturatedRel a b m₁ m₂ hr (hi a ha).1 (hi a ha).2)

/-- The quantum cluster X-variety of a feed free of polygons: a class goes to the quantum
torus algebra of its representative, and the class of a formal composite of mutations and feed
isomorphisms to the composite of the quantum mutations and the relabellings. -/
noncomputable def xVariety (hi : IsPolygonFree i) :
    SaturatedCoordinateGroupoid i ⥤ QuantumTorusCatᵒᵖ where
  obj c := op (QuantumTorusCat.of (unitFeed (representative c)))
  map {c c'} w := Quot.liftOn w.hom
    (fun p : (Paths.of IndexedFeed.{0}).obj (representative c) ⟶
      (Paths.of IndexedFeed.{0}).obj (representative c') => pathFunctor.map p)
    fun p q h => pathFunctor_eq_of_compClosure hi (isEquivalent_representative c) p q h
  map_id c := pathFunctor.map_id _
  map_comp := by
    rintro c c' c'' ⟨⟨p⟩⟩ ⟨⟨q⟩⟩
    exact pathFunctor.map_comp p q

/-- The functor `xVariety` sends the morphism of a feed isomorphism to the relabelling. -/
theorem xVariety_map_isoHom (hi : IsPolygonFree i) (c c' : SaturatedCoordinateGroupoid i)
    (σ : (representative c).1 ≃ (representative c').1)
    (h : (representative c).2.IsIsomorphism (representative c').2 σ) :
    (xVariety hi).map (isoHom c c' σ h) = (relabelHom σ h).op :=
  pathFunctor_isoPath σ h

/-- The functor `xVariety` sends the morphism of a mutation to the quantum mutation. -/
theorem xVariety_map_mutationHom (hi : IsPolygonFree i) (c c' : SaturatedCoordinateGroupoid i)
    (k : (representative c).1) (μ : (representative c).1 ≃ (representative c').1)
    (h : (representative c).2.IsMutation (representative c').2 k μ) :
    (xVariety hi).map (mutationHom c c' k μ h) = (mutationTorusHom k μ h).op :=
  pathFunctor_mutationPath k μ h

/-- A feed free of polygons has a quantum cluster X-variety: the functor `xVariety`. -/
theorem isQuantumXVariety_xVariety (hi : IsPolygonFree i) :
    IsQuantumXVariety i (xVariety hi) := by
  have hd : ∀ c : SaturatedCoordinateGroupoid i, ∀ a, (representative c).2.d a = 1 := fun c =>
    (hi _ (isEquivalent_representative c)).1
  refine ⟨fun c => unitFeed (representative c), fun c => toRationalFeed_unitFeed (hd c),
    fun c => rfl, fun c c' σ h => ?_, fun c c' k μ h => ?_⟩
  · have e : torusMap (xVariety hi) (fun c => unitFeed (representative c)) (fun c => rfl)
        (isoHom c c' σ h) = TorusHom.toRingHom (relabelHom σ h) :=
      torusMap_eq_of_eq (F := xVariety hi) (t := fun c => unitFeed (representative c))
        (fun c => rfl) (isoHom c c' σ h) (m := (relabelHom σ h).op)
        ((Category.id_comp _).trans ((Category.comp_id _).trans
          (xVariety_map_isoHom hi c c' σ h)))
    rw [e]
    exact ⟨relabelHom_qRoot σ h, relabelHom_X σ h⟩
  · have e : torusMap (xVariety hi) (fun c => unitFeed (representative c)) (fun c => rfl)
        (mutationHom c c' k μ h) = TorusHom.toRingHom (mutationTorusHom k μ h) :=
      torusMap_eq_of_eq (F := xVariety hi) (t := fun c => unitFeed (representative c))
        (fun c => rfl) (mutationHom c c' k μ h) (m := (mutationTorusHom k μ h).op)
        ((Category.id_comp _).trans ((Category.comp_id _).trans
          (xVariety_map_mutationHom hi c c' k μ h)))
    rw [e]
    exact ⟨mutationTorusHom_qRoot (hd c) k μ h, mutationTorusHom_X (hd c) k μ h⟩

/-- A feed free of polygons has exactly one quantum cluster X-variety. -/
theorem existsUnique_isQuantumXVariety_of_isPolygonFree (hi : IsPolygonFree i) :
    ∃! F : SaturatedCoordinateGroupoid i ⥤ QuantumTorusCatᵒᵖ, IsQuantumXVariety i F :=
  ⟨xVariety hi, isQuantumXVariety_xVariety hi, fun _ hF =>
    eq_of_isQuantumXVariety hF (isQuantumXVariety_xVariety hi)⟩

end Existence

/-! ### The quantum cluster X-variety of the feed of Kronecker type -/

section Kronecker

/-- The feed of Kronecker type: two indices, the matrix `ε` with rows `0, 2` and `-2, 0`, and
multipliers `1`. -/
def kroneckerFeed : IndexedFeed.{0} :=
  ⟨FintypeCat.of (Fin 2),
    { ε := !![0, 2; -2, 0]
      d := fun _ => 1
      d_pos := fun _ => one_pos
      skew := fun a b => by fin_cases a <;> fin_cases b <;> simp }⟩

/-- A feed like the feed of Kronecker type: two indices, multipliers `1` and `|ε a b| = 2` for
distinct indices `a` and `b`. -/
def IsKronecker (g : IndexedFeed.{0}) : Prop :=
  Nat.card g.1 = 2 ∧ (∀ a, g.2.d a = 1) ∧ ∀ a b : g.1, a ≠ b → |g.2.ε a b| = 2

/-- The feed of Kronecker type is like itself. -/
theorem isKronecker_kroneckerFeed : IsKronecker kroneckerFeed := by
  refine ⟨?_, fun _ => rfl, fun a b hab => ?_⟩
  · change Nat.card (Fin 2) = 2
    simp
  · have key : ∀ a b : Fin 2, a ≠ b →
        |(!![0, 2; -2, 0] : Matrix (Fin 2) (Fin 2) ℤ) a b| = 2 := by
      decide
    exact key a b hab

/-- A mutation or a feed isomorphism of a feed like the feed of Kronecker type gives such a
feed. -/
theorem isKronecker_of_letter {g g' : IndexedFeed.{0}} (e : g ⟶ g') (h : IsKronecker g) :
    IsKronecker g' := by
  obtain ⟨hc, hd, hε⟩ := h
  rcases e with ⟨σ, hσ⟩ | ⟨⟨k, μ⟩, hμ⟩
  · refine ⟨(Nat.card_congr σ).symm.trans hc, fun b => ?_, fun b b' hbb' => ?_⟩
    · obtain ⟨a, rfl⟩ := σ.surjective b
      rw [hσ.2, hd]
    · obtain ⟨a, rfl⟩ := σ.surjective b
      obtain ⟨a', rfl⟩ := σ.surjective b'
      rw [hσ.1]
      exact hε a a' fun e => hbb' (by rw [e])
  · refine ⟨(Nat.card_congr μ).symm.trans hc, fun b => ?_, fun b b' hbb' => ?_⟩
    · obtain ⟨a, rfl⟩ := μ.surjective b
      rw [hμ.1, hd]
    · obtain ⟨a, rfl⟩ := μ.surjective b
      obtain ⟨a', rfl⟩ := μ.surjective b'
      have haa' : a ≠ a' := fun e => hbb' (by rw [e])
      obtain ⟨x, y, -, hxy⟩ := Nat.card_eq_two_iff.1 hc
      have hx : ∀ z : g.1, z = x ∨ z = y := fun z => by
        have hz : z ∈ ({x, y} : Set g.1) := hxy ▸ Set.mem_univ z
        exact hz
      have key : a = k ∨ a' = k := by
        rcases hx a with ha | ha <;> rcases hx a' with ha' | ha' <;> rcases hx k with hk | hk
        · exact Or.inl (ha.trans hk.symm)
        · exact absurd (ha.trans ha'.symm) haa'
        · exact Or.inl (ha.trans hk.symm)
        · exact Or.inr (ha'.trans hk.symm)
        · exact Or.inr (ha'.trans hk.symm)
        · exact Or.inl (ha.trans hk.symm)
        · exact absurd (ha.trans ha'.symm) haa'
        · exact Or.inl (ha.trans hk.symm)
      rw [hμ.2.1 a a' key, abs_neg]
      exact hε a a' haa'

/-- A feed reached from a feed like the feed of Kronecker type by mutations and feed
isomorphisms is such a feed. -/
theorem isKronecker_of_path {a b : Paths IndexedFeed.{0}} (p : a ⟶ b) :
    IsKronecker a → IsKronecker b := by
  induction p using Paths.induction with
  | id => exact id
  | comp p e ih => exact fun h => isKronecker_of_letter e (ih h)

/-- A feed equivalent to the feed of Kronecker type has two indices, multipliers `1` and
`|ε a b| = 2` for distinct indices `a` and `b`. -/
theorem isKronecker_of_isEquivalent {g : IndexedFeed.{0}} (hg : IsEquivalent kroneckerFeed g) :
    IsKronecker g :=
  hg.elim fun p => isKronecker_of_path p isKronecker_kroneckerFeed

/-- The feed of Kronecker type is free of polygons. -/
theorem isPolygonFree_kroneckerFeed : IsPolygonFree kroneckerFeed := fun g hg => by
  obtain ⟨-, hd, hε⟩ := isKronecker_of_isEquivalent hg
  exact ⟨hd, fun a b hab => (hε a b hab).ge⟩

/-- An example with `ε ≠ 0`: the feed of Kronecker type, with `ε 0 1 = 2`, has a quantum
cluster X-variety, and exactly one. -/
theorem existsUnique_isQuantumXVariety_kroneckerFeed :
    ∃! F : SaturatedCoordinateGroupoid kroneckerFeed ⥤ QuantumTorusCatᵒᵖ,
      IsQuantumXVariety kroneckerFeed F :=
  existsUnique_isQuantumXVariety_of_isPolygonFree isPolygonFree_kroneckerFeed

/-- The values of the quantum cluster X-variety of the feed of Kronecker type, where
`ε j k = ±2` for `j ≠ k` and `q_k = q`: the quantum mutation in a direction `k` sends
`X' (μ j)`, for `j ≠ k`, to `X j * ((1 + q * X k) * (1 + q ^ 3 * X k))` if `ε j k = -2`, and to
`X j * ((1 + q * (X k)⁻¹)⁻¹ * (1 + q ^ 3 * (X k)⁻¹)⁻¹)` if `ε j k = 2`. -/
theorem torusMap_mutationHom_kroneckerFeed
    {F : SaturatedCoordinateGroupoid kroneckerFeed ⥤ QuantumTorusCatᵒᵖ}
    {t : ∀ c : SaturatedCoordinateGroupoid kroneckerFeed, Feed (representative c).1}
    (hF : IsQuantumXVariety kroneckerFeed F)
    (ht : ∀ c, (t c).toRationalFeed = (representative c).2)
    (hobj : ∀ c, F.obj c = op ⟨(representative c).1, t c⟩)
    (c c' : SaturatedCoordinateGroupoid kroneckerFeed) (k : (representative c).1)
    (μ : (representative c).1 ≃ (representative c').1)
    (h : (representative c).2.IsMutation (representative c').2 k μ) {j : (representative c).1}
    (hj : j ≠ k) :
    ((t c).ε j k = -2 ∧ torusMap F t hobj (mutationHom c c' k μ h) (X (t c') (μ j)) =
        X (t c) j * ((1 + qRoot (t c) * X (t c) k) * (1 + qRoot (t c) ^ 3 * X (t c) k))) ∨
      ((t c).ε j k = 2 ∧ torusMap F t hobj (mutationHom c c' k μ h) (X (t c') (μ j)) =
        X (t c) j * ((1 + qRoot (t c) * (X (t c) k)⁻¹)⁻¹ *
          (1 + qRoot (t c) ^ 3 * (X (t c) k)⁻¹)⁻¹)) := by
  obtain ⟨-, hd, hε⟩ := isKronecker_of_isEquivalent (isEquivalent_representative c)
  have hd' : ∀ a, (t c).d a = 1 := fun a => by
    have h1 : (((t c).d a : ℕ) : ℚ) = (representative c).2.d a :=
      congrFun (congrArg RationalFeed.d (ht c)) a
    rw [hd a] at h1
    exact_mod_cast h1
  have hε' : |(t c).ε j k| = 2 := by
    have h1 : (t c).ε = (representative c).2.ε := congrArg RationalFeed.ε (ht c)
    rw [h1]
    exact hε j k hj
  have hm := (torusMap_mutationHom hF ht hobj c c' k μ h).2 j
  rw [mutationImage_of_ne _ _ _ hj, lcmD_div_d_of_d_eq_one _ hd', pow_one] at hm
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 2)).1 hε' with h2 | h2
  · exact Or.inr ⟨h2, by rw [hm, h2, mutationFactor_two]⟩
  · exact Or.inl ⟨h2, by rw [hm, h2, mutationFactor_neg_two]⟩

end Kronecker

/-! ### The quantum mutation for multipliers other than `1` -/

section Multipliers

open LaurentPolynomial

/-- The quantum mutation is an isomorphism of `QTor*` for multipliers other than `1` too. Let
`f` and `f'` be feeds on the same index set, `m` a natural number and `G` a skew-symmetric
integer matrix such that the matrix `N * ε̂` of `f` is `m * G` and that of `f'` is `m` times the
mutation of `G` in the direction `k`. Then there is an isomorphism from the quantum torus
algebra of `f'` to that of `f` that fixes `q ^ (1 / N)`, sends `X' k` to `(X k)⁻¹` and every
other `X' l` to `X l` times the factor of the quantum mutation formula for the parameter
`(q ^ (1 / N)) ^ m` and the exponent `G l k`. For a feed on two indices and `m = N / d k` this
is the quantum mutation in the direction `k`, with `q_k = q ^ (1 / d k)`. -/
theorem exists_iso_mutationFactor {I : Type} [Finite I] [DecidableEq I] (f f' : Feed I) (k : I)
    (m : ℕ) (G : Matrix I I ℤ) (hG : ∀ a b, G a b = -G b a)
    (hS : ∀ a b, QuantumTorus.scaledSkew f a b = m * G a b)
    (hS' : ∀ a b, QuantumTorus.scaledSkew f' a b = m * matrixMutation id G k a b) :
    ∃ (μ : QuantumTorusCat.of f' ≅ QuantumTorusCat.of f)
      (ν : f'.SkewField ≃ₐ[ℚ[T;T⁻¹]] f.SkewField),
      (∀ y, TorusHom.toRingHom μ.hom y = ν y) ∧
        IsXChartMutation (laurentRoot ^ m) G k (X f) (X f') ν ∧
        TorusHom.toRingHom μ.hom (qRoot f') = qRoot f ∧
        TorusHom.toRingHom μ.hom (X f' k) = (X f k)⁻¹ ∧
        ∀ l, l ≠ k → TorusHom.toRingHom μ.hom (X f' l) =
          X f l * mutationFactor (qRoot f ^ m) (X f k) (G l k) := by
  let : Fintype I := Fintype.ofFinite I
  obtain rfl : ‹DecidableEq I› = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  classical
  have hpow : ∀ e : ℤ, (laurentRoot ^ m) ^ (2 * e) = laurentRoot ^ (2 * ((m : ℤ) * e)) :=
    fun e => by
      rw [← zpow_natCast, ← zpow_mul]
      congr 1
      ring
  have hX₀ := XChart.isXChart_xCoord (R := ℚ[T;T⁻¹]) laurentRoot
    (QuantumTorus.scaledSkew_antisymm f)
  have hX₀' := XChart.isXChart_xCoord (R := ℚ[T;T⁻¹]) laurentRoot
    (QuantumTorus.scaledSkew_antisymm f')
  have hX : IsXChart (laurentRoot ^ m) G (X f) := by
    refine ⟨fun a b => ?_, hX₀.2⟩
    rw [hpow, ← hS a b]
    exact hX₀.1 a b
  have hX' : IsXChart (laurentRoot ^ m) (matrixMutation id G k) (X f') := by
    refine ⟨fun a b => ?_, hX₀'.2⟩
    rw [hpow, ← hS' a b]
    exact hX₀'.1 a b
  obtain ⟨μ, hμ, -⟩ := XChart.existsUnique_isXChartMutation (laurentRoot ^ m) hG k hX hX'
  have hσ : ((invert : ℚ[T;T⁻¹] ≃ₐ[ℚ] ℚ[T;T⁻¹]) : ℚ[T;T⁻¹] →+* ℚ[T;T⁻¹])
      ((laurentRoot ^ m : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) =
      (((laurentRoot ^ m)⁻¹ : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) := by
    rw [Units.val_pow_eq_pow_val, map_pow, ← inv_pow, Units.val_pow_eq_pow_val]
    exact congrArg (· ^ m) (invert_T 1)
  have hstar : ∀ y, star f (μ y) = MulOpposite.op (μ (star f' y).unop) :=
    XChart.star_comm hμ _ hσ (star f) (star f')
      (fun r x => Skein.QuantumTorus.FractionField.antiHom_smul _ _ _ _ r x)
      (fun r x => Skein.QuantumTorus.FractionField.antiHom_smul _ _ _ _ r x)
      (QuantumTorusCatSanity.star_X f) (QuantumTorusCatSanity.star_X f')
  have hstar' : ∀ x, star f' (μ.symm x) = MulOpposite.op (μ.symm (star f x).unop) :=
      fun x => by
    have h := hstar (μ.symm x)
    rw [AlgEquiv.apply_symm_apply] at h
    rw [h, MulOpposite.unop_op, AlgEquiv.symm_apply_apply, MulOpposite.op_unop]
  have hq : μ (qRoot f') = qRoot f := μ.commutes (T 1)
  have hq' : μ.symm (qRoot f) = qRoot f' := μ.symm.commutes (T 1)
  have hqm : ∀ g : Feed I, algebraMap ℚ[T;T⁻¹] g.SkewField
      ((laurentRoot ^ m : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) = qRoot g ^ m := fun g => by
    rw [Units.val_pow_eq_pow_val, map_pow]
    rfl
  have hpowmem : ∀ (g : Feed I) (n : ℕ), qRoot g ^ n ∈ subtractionFree g := fun g n => by
    induction n with
    | zero =>
      rw [pow_zero]
      exact QuantumTorusCatSanity.one_mem_subtractionFree g
    | succ n ih =>
      rw [pow_succ]
      exact QuantumTorusCatSanity.mul_mem_subtractionFree g ih
        (QuantumTorusCatSanity.qRoot_mem_subtractionFree g)
  have hsub : ∀ g : Feed I, DivisionRing.subtractionFreeClosure (Set.range (X g) ∪
      {algebraMap ℚ[T;T⁻¹] g.SkewField ((laurentRoot ^ m : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹])}) ⊆
      subtractionFree g := fun g => by
    refine DivisionRing.subtractionFreeClosure_subset ?_
      (fun x hx y hy => QuantumTorusCatSanity.add_mem_subtractionFree g hx hy)
      (fun x hx y hy => QuantumTorusCatSanity.mul_mem_subtractionFree g hx hy)
      (fun x hx => QuantumTorusCatSanity.inv_mem_subtractionFree g hx)
    rintro _ (⟨l, rfl⟩ | rfl)
    · exact QuantumTorusCatSanity.X_mem_subtractionFree g l
    · rw [hqm]
      exact hpowmem g m
  have hsf : Set.MapsTo (μ : f'.SkewField →+* f.SkewField) (subtractionFree f')
      (subtractionFree f) := by
    refine DivisionRing.mapsTo_subtractionFreeClosure _ ?_
    rintro _ (⟨l, rfl⟩ | rfl)
    · exact hsub f (LaurentSkewField.isXChartMutation_apply_mem_subtractionFreeClosure hμ l)
    · change μ (qRoot f') ∈ subtractionFree f
      rw [hq]
      exact QuantumTorusCatSanity.qRoot_mem_subtractionFree f
  have hsf' : Set.MapsTo (μ.symm : f.SkewField →+* f'.SkewField) (subtractionFree f)
      (subtractionFree f') := by
    refine DivisionRing.mapsTo_subtractionFreeClosure _ ?_
    rintro _ (⟨l, rfl⟩ | rfl)
    · exact hsub f' (LaurentSkewField.isXChartMutation_apply_mem_subtractionFreeClosure
        (XChart.symm hμ) l)
    · change μ.symm (qRoot f) ∈ subtractionFree f'
      rw [hq']
      exact QuantumTorusCatSanity.qRoot_mem_subtractionFree f'
  have hsmul : ∀ (n : ℕ) (y : f.SkewField),
      ((laurentRoot ^ m : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) ^ n • y = (qRoot f ^ m) ^ n * y := by
    intro n y
    rw [Algebra.smul_def, map_pow, hqm]
  refine ⟨⟨⟨(μ : f'.SkewField →+* f.SkewField), hstar, hsf⟩,
    ⟨(μ.symm : f.SkewField →+* f'.SkewField), hstar', hsf'⟩,
    Subtype.ext (RingHom.ext fun x => μ.symm_apply_apply x),
    Subtype.ext (RingHom.ext fun x => μ.apply_symm_apply x)⟩, μ, fun _ => rfl, hμ, hq,
    hμ.2.2.2.1, fun l hl => ?_⟩
  rcases le_total (G l k) 0 with h | h
  · refine ((hμ.2.2.2.2 l hl).1 h).trans ?_
    obtain ⟨n, hn⟩ : ∃ n : ℕ, G l k = -(n : ℤ) := ⟨(G l k).natAbs, by omega⟩
    rw [hn, mutationFactor_neg_natCast, Int.natAbs_neg, Int.natAbs_natCast,
      List.range'_eq_map_range, List.map_map]
    refine congrArg (fun l' : List f.SkewField => X f l * l'.prod)
      (List.map_congr_left fun a _ => ?_)
    rw [Function.comp_apply, show 2 * (1 + a) - 1 = 2 * a + 1 by omega, hsmul]
  · refine ((hμ.2.2.2.2 l hl).2 h).trans ?_
    obtain ⟨n, hn⟩ : ∃ n : ℕ, G l k = (n : ℤ) := ⟨(G l k).natAbs, by omega⟩
    rw [hn, mutationFactor_natCast, Int.natAbs_natCast,
      prod_map_inv_of_commute (fun a : ℕ => 1 + (qRoot f ^ m) ^ (2 * a - 1) * (X f k)⁻¹)
        fun a b => ?_, List.range'_eq_map_range, List.map_map]
    · refine congrArg (fun l' : List f.SkewField => X f l * l'.prod⁻¹)
        (List.map_congr_left fun a _ => ?_)
      rw [Function.comp_apply, show 2 * (1 + a) - 1 = 2 * a + 1 by omega, hsmul]
    · have hcen : ∀ (n : ℕ) (y : f.SkewField), Commute ((qRoot f ^ m) ^ n) y := fun n y =>
        ((show Commute (qRoot f) y from QuantumTorusCatSanity.qRoot_central f y).pow_left
          m).pow_left n
      exact (Commute.one_left _).add_left ((Commute.one_right _).add_right
        ((hcen _ _).mul_left ((hcen _ _).symm.mul_right (Commute.refl _))))

/-- The feed obtained from the feed of type `B₂` by a mutation, in either direction: the matrix
`ε` with rows `0, -2` and `1, 0`, with `d = (1, 2)`, so that `N = 2`. -/
def b2' : Feed (Fin 2) where
  ε := !![0, -2; 1, 0]
  d := ![1, 2]
  d_pos k := by fin_cases k <;> simp
  skew k l := by fin_cases k <;> fin_cases l <;> simp

/-- The matrix of the feed `b2'` is the mutation of the matrix of the feed of type `B₂`, in
the direction `0` and in the direction `1`. -/
theorem b2'_ε (k : Fin 2) : b2'.ε = matrixMutation id QuantumTorus.b2.ε k := by
  ext a b
  fin_cases k <;> fin_cases a <;> fin_cases b <;> simp [b2', QuantumTorus.b2, matrixMutation]

/-- The right-hand sides of the quantum mutation formula for the feed of type `B₂` and the
direction `1`, whose multiplier is `2`, so that `q_1 = q ^ (1 / 2)` is the generator
`q ^ (1 / N)` itself: `(X 1)⁻¹` and, as `ε 0 1 = 2`, the product
`X 0 * ((1 + q ^ (1 / 2) * (X 1)⁻¹)⁻¹ * (1 + q ^ (3 / 2) * (X 1)⁻¹)⁻¹)` with two factors. -/
theorem mutationImage_b2_one :
    mutationImage QuantumTorus.b2 (qRoot QuantumTorus.b2) (X QuantumTorus.b2) 1 1 =
        (X QuantumTorus.b2 1)⁻¹ ∧
      mutationImage QuantumTorus.b2 (qRoot QuantumTorus.b2) (X QuantumTorus.b2) 1 0 =
        X QuantumTorus.b2 0 * ((1 + qRoot QuantumTorus.b2 * (X QuantumTorus.b2 1)⁻¹)⁻¹ *
          (1 + qRoot QuantumTorus.b2 ^ 3 * (X QuantumTorus.b2 1)⁻¹)⁻¹) := by
  refine ⟨mutationImage_self _ _ _ _, ?_⟩
  rw [mutationImage_of_ne QuantumTorus.b2 _ _ (show (0 : Fin 2) ≠ 1 by decide),
    QuantumTorus.lcmD_b2, show QuantumTorus.b2.d 1 = 2 from rfl,
    show QuantumTorus.b2.ε 0 1 = 2 from rfl, mutationFactor_two, Nat.div_self two_pos, pow_one]

/-- The right-hand sides of the quantum mutation formula for the feed of type `B₂` and the
direction `0`, whose multiplier is `1`, so that `q_0 = q` is the square of the generator
`q ^ (1 / N)`: `(X 0)⁻¹` and, as `ε 1 0 = -1`, the product `X 1 * (1 + q * X 0)`. -/
theorem mutationImage_b2_zero :
    mutationImage QuantumTorus.b2 (qRoot QuantumTorus.b2) (X QuantumTorus.b2) 0 0 =
        (X QuantumTorus.b2 0)⁻¹ ∧
      mutationImage QuantumTorus.b2 (qRoot QuantumTorus.b2) (X QuantumTorus.b2) 0 1 =
        X QuantumTorus.b2 1 * (1 + qRoot QuantumTorus.b2 ^ 2 * X QuantumTorus.b2 0) := by
  refine ⟨mutationImage_self _ _ _ _, ?_⟩
  rw [mutationImage_of_ne QuantumTorus.b2 _ _ (show (1 : Fin 2) ≠ 0 by decide),
    QuantumTorus.lcmD_b2, show QuantumTorus.b2.d 0 = 1 from rfl,
    show QuantumTorus.b2.ε 1 0 = -1 from rfl, mutationFactor_neg_one, Nat.div_one]

/-- A quantum mutation with a multiplier other than `1` is an isomorphism of `QTor*`: for the
feed of type `B₂` and the direction `1`, where `d 1 = 2` and `q_1 = q ^ (1 / 2)`, there is an
isomorphism from the quantum torus algebra of the mutated feed to that of the feed that fixes
`q ^ (1 / 2)` and sends every generator `X' j` to the right-hand side of the quantum mutation
formula: `X' 1` to `(X 1)⁻¹` and `X' 0` to
`X 0 * ((1 + q ^ (1 / 2) * (X 1)⁻¹)⁻¹ * (1 + q ^ (3 / 2) * (X 1)⁻¹)⁻¹)`. -/
theorem exists_iso_mutationImage_b2_one :
    ∃ μ : QuantumTorusCat.of b2' ≅ QuantumTorusCat.of QuantumTorus.b2,
      TorusHom.toRingHom μ.hom (qRoot b2') = qRoot QuantumTorus.b2 ∧
        ∀ j, TorusHom.toRingHom μ.hom (X b2' j) =
          mutationImage QuantumTorus.b2 (qRoot QuantumTorus.b2) (X QuantumTorus.b2) 1 j := by
  obtain ⟨μ, -, -, -, hq, h1, h0⟩ :=
    exists_iso_mutationFactor QuantumTorus.b2 b2' 1 1 !![0, 2; -2, 0]
    (fun a b => by fin_cases a <;> fin_cases b <;> simp)
    (fun a b => by
      rw [QuantumTorus.scaledSkew, QuantumTorus.lcmD_b2]
      fin_cases a <;> fin_cases b <;> simp [QuantumTorus.b2])
    (fun a b => by
      rw [QuantumTorus.scaledSkew, lcmD_of_d b2' rfl rfl]
      fin_cases a <;> fin_cases b <;> simp [b2', matrixMutation])
  refine ⟨μ, hq, fun j => ?_⟩
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl | rfl
  · refine (h0 0 (by decide)).trans ?_
    rw [mutationImage_b2_one.2, pow_one,
      show (!![0, 2; -2, 0] : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 2 from rfl, mutationFactor_two]
  · exact h1.trans mutationImage_b2_one.1.symm

/-- The quantum mutation of the feed of type `B₂` in the direction `0`, where `d 0 = 1` and
`q_0 = q`, is an isomorphism of `QTor*` too: it fixes `q ^ (1 / 2)` and sends `X' 0` to
`(X 0)⁻¹` and `X' 1` to `X 1 * (1 + q * X 0)`, the right-hand sides of the quantum mutation
formula, with one factor in `q` and not two factors in `q ^ (1 / 2)`. -/
theorem exists_iso_mutationImage_b2_zero :
    ∃ μ : QuantumTorusCat.of b2' ≅ QuantumTorusCat.of QuantumTorus.b2,
      TorusHom.toRingHom μ.hom (qRoot b2') = qRoot QuantumTorus.b2 ∧
        ∀ j, TorusHom.toRingHom μ.hom (X b2' j) =
          mutationImage QuantumTorus.b2 (qRoot QuantumTorus.b2) (X QuantumTorus.b2) 0 j := by
  obtain ⟨μ, -, -, -, hq, h0, h1⟩ :=
    exists_iso_mutationFactor QuantumTorus.b2 b2' 0 2 !![0, 1; -1, 0]
    (fun a b => by fin_cases a <;> fin_cases b <;> simp)
    (fun a b => by
      rw [QuantumTorus.scaledSkew, QuantumTorus.lcmD_b2]
      fin_cases a <;> fin_cases b <;> simp [QuantumTorus.b2])
    (fun a b => by
      rw [QuantumTorus.scaledSkew, lcmD_of_d b2' rfl rfl]
      fin_cases a <;> fin_cases b <;> simp [b2', matrixMutation])
  refine ⟨μ, hq, fun j => ?_⟩
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl | rfl
  · exact h0.trans mutationImage_b2_zero.1.symm
  · refine (h1 1 (by decide)).trans ?_
    rw [mutationImage_b2_zero.2,
      show (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = -1 from rfl,
      mutationFactor_neg_one]

end Multipliers

/-! ### The pentagon relation of the quantum mutations of type `A₂` -/

section Pentagon

open LaurentPolynomial

open QuantumTorusCatSanity (a2 a2')

/-- A morphism of `QTor*` with the values of the quantum mutation formula is the quantum
mutation of cluster coordinates: for feeds `f` and `f'` with multipliers `1` such that the
matrix of `f'` is the mutation of the matrix of `f` in the direction `k`, a morphism from the
quantum torus algebra of `f'` to that of `f` that fixes `q` and sends every generator `X' j` to
the right-hand side of the quantum mutation formula is an isomorphism of the skew fields over
the Laurent polynomials in `q`, the quantum mutation `Cluster.IsXChartMutation`. -/
theorem exists_algEquiv_isXChartMutation {I : Type} [Finite I] [DecidableEq I] (f f' : Feed I)
    (k : I) (hd : ∀ l, f.d l = 1) (hd' : ∀ l, f'.d l = 1)
    (hε : f'.ε = matrixMutation id f.ε k) (φ : QuantumTorusCat.of f' ⟶ QuantumTorusCat.of f)
    (hq : TorusHom.toRingHom φ (qRoot f') = qRoot f)
    (hφ : ∀ j, TorusHom.toRingHom φ (X f' j) = mutationImage f (qRoot f) (X f) k j) :
    ∃ ν : f'.SkewField ≃ₐ[ℚ[T;T⁻¹]] f.SkewField, (∀ y, ν y = TorusHom.toRingHom φ y) ∧
      IsXChartMutation (laurentRoot ^ 1) f.ε k (X f) (X f') ν := by
  have hskew : ∀ a b, f.ε a b = -f.ε b a := fun a b => by
    rw [← QuantumTorus.scaledSkew_eq_of_d_eq_one f hd,
      ← QuantumTorus.scaledSkew_eq_of_d_eq_one f hd]
    exact QuantumTorus.scaledSkew_antisymm f a b
  obtain ⟨μ, ν, hμν, hν, hμq, hμk, hμl⟩ := exists_iso_mutationFactor f f' k 1 f.ε hskew
    (fun a b => by rw [QuantumTorus.scaledSkew_eq_of_d_eq_one f hd, Nat.cast_one, one_mul])
    (fun a b => by
      rw [QuantumTorus.scaledSkew_eq_of_d_eq_one f' hd', Nat.cast_one, one_mul, hε])
  have hφμ : φ = μ.hom := QuantumTorusCatSanity.hom_ext (fun j => by
    by_cases hj : j = k
    · rw [hj, hφ, hμk, mutationImage_self]
    · rw [hφ, hμl j hj, mutationImage_of_ne f _ _ hj, lcmD_div_d_of_d_eq_one f hd])
    (hq.trans hμq.symm)
  exact ⟨ν, fun y => by rw [hφμ, hμν], hν⟩

/-- The pentagon relation, in the case of a polygon of the groupoid: for the feed of type `A₂`
the quantum mutation `φ` in the direction `0` and the quantum mutation `ψ` of the mutated feed
in the direction `1`, any two morphisms of `QTor*` with the values of the quantum mutation
formula, compose along the five mutations of the pentagon to the exchange of the two
generators: `φ ∘ ψ ∘ φ ∘ ψ ∘ φ` sends `X' 0` to `X 1` and `X' 1` to `X 0`. The mutated feed is
the feed of type `A₂` with the two indices exchanged, so this is the relabelling that the
source's pentagon relation asks for. -/
theorem mutationImage_a2_pentagon (φ : QuantumTorusCat.of a2' ⟶ QuantumTorusCat.of a2)
    (ψ : QuantumTorusCat.of a2 ⟶ QuantumTorusCat.of a2')
    (hφq : TorusHom.toRingHom φ (qRoot a2') = qRoot a2)
    (hφ : ∀ j, TorusHom.toRingHom φ (X a2' j) = mutationImage a2 (qRoot a2) (X a2) 0 j)
    (hψq : TorusHom.toRingHom ψ (qRoot a2) = qRoot a2')
    (hψ : ∀ j, TorusHom.toRingHom ψ (X a2 j) = mutationImage a2' (qRoot a2') (X a2') 1 j) :
    TorusHom.toRingHom (φ ≫ ψ ≫ φ ≫ ψ ≫ φ) (X a2' 0) = X a2 1 ∧
      TorusHom.toRingHom (φ ≫ ψ ≫ φ ≫ ψ ≫ φ) (X a2' 1) = X a2 0 := by
  have hε : a2'.ε = matrixMutation id a2.ε 0 := by
    ext k l
    fin_cases k <;> fin_cases l <;> simp [a2, a2', matrixMutation]
  have hε' : a2.ε = matrixMutation id a2'.ε 1 := by
    ext k l
    fin_cases k <;> fin_cases l <;> simp [a2, a2', matrixMutation]
  obtain ⟨ν, hν, h⟩ := exists_algEquiv_isXChartMutation a2 a2' 0 a2_d a2'_d hε φ hφq hφ
  obtain ⟨ν', hν', h'⟩ := exists_algEquiv_isXChartMutation a2' a2 1 a2'_d a2_d hε' ψ hψq hψ
  have e0 : XChart.pentagonMatrix 0 = a2.ε := rfl
  have e1 : XChart.pentagonMatrix 1 = a2'.ε := XChart.pentagonMatrix_eq.1
  have e2 : XChart.pentagonMatrix 2 = a2.ε := XChart.pentagonMatrix_eq.2.1
  have e3 : XChart.pentagonMatrix 3 = a2'.ε := XChart.pentagonMatrix_eq.2.2.1
  have e4 : XChart.pentagonMatrix 4 = a2.ε := XChart.pentagonMatrix_eq.2.2.2.1
  have key := XChart.pentagon (laurentRoot ^ 1) (μ₀ := ν) (μ₁ := ν') (μ₂ := ν) (μ₃ := ν')
    (μ₄ := ν) (e0 ▸ h) (e1 ▸ h') (e2 ▸ h) (e3 ▸ h') (e4 ▸ h)
  simp only [hν, hν'] at key
  exact key

/-- The pentagon relation holds for the quantum mutations of type `A₂`: there are morphisms
`φ`, from the quantum torus algebra of the mutated feed to that of the feed of type `A₂`, and
`ψ`, in the other direction, with the values of the quantum mutation formula for the
directions `0` and `1`, and their composite along the pentagon exchanges the generators. -/
theorem exists_hom_mutationImage_a2_pentagon :
    ∃ (φ : QuantumTorusCat.of a2' ⟶ QuantumTorusCat.of a2)
      (ψ : QuantumTorusCat.of a2 ⟶ QuantumTorusCat.of a2'),
      (TorusHom.toRingHom φ (qRoot a2') = qRoot a2 ∧
        ∀ j, TorusHom.toRingHom φ (X a2' j) = mutationImage a2 (qRoot a2) (X a2) 0 j) ∧
      (TorusHom.toRingHom ψ (qRoot a2) = qRoot a2' ∧
        ∀ j, TorusHom.toRingHom ψ (X a2 j) = mutationImage a2' (qRoot a2') (X a2') 1 j) ∧
      TorusHom.toRingHom (φ ≫ ψ ≫ φ ≫ ψ ≫ φ) (X a2' 0) = X a2 1 ∧
      TorusHom.toRingHom (φ ≫ ψ ≫ φ ≫ ψ ≫ φ) (X a2' 1) = X a2 0 := by
  obtain ⟨μ, hq, hμ⟩ := exists_iso_mutationImage a2 a2' 0 a2_d a2'_d (by
    ext k l
    fin_cases k <;> fin_cases l <;> simp [a2, a2', matrixMutation])
  obtain ⟨μ', hq', hμ'⟩ := exists_iso_mutationImage a2' a2 1 a2'_d a2_d (by
    ext k l
    fin_cases k <;> fin_cases l <;> simp [a2, a2', matrixMutation])
  exact ⟨μ.hom, μ'.hom, ⟨hq, hμ⟩, ⟨hq', hμ'⟩,
    mutationImage_a2_pentagon μ.hom μ'.hom hq hμ hq' hμ'⟩

end Pentagon

/-! ### The quantum cluster X-variety of the feed of type `A₂` -/

section TypeA2

open LaurentPolynomial

/-- The pentagon relation for one endomorphism. Let `F` be a feed with the two indices `i` and
`j` in which `X j * X i = t ^ 2 * (X i * X j)`, for `t = q ^ (1 / N)`. An endomorphism of its
quantum torus algebra that fixes `t` and sends `X i` to `X j * (1 + t * (X i)⁻¹)⁻¹` and `X j`
to `(X i)⁻¹`, the values, if the multipliers are `1`, of a quantum mutation in the direction
`i` followed by the exchange of the two indices, composed five times with itself is the
identity. -/
theorem comp_five_eq_id {I : Type} [Finite I] (F : Feed I) {i j : I} (hI : ∀ c, c = i ∨ c = j)
    (hrel : X F j * X F i = qRoot F ^ 2 * (X F i * X F j))
    (Θ : QuantumTorusCat.of F ⟶ QuantumTorusCat.of F)
    (hq : TorusHom.toRingHom Θ (qRoot F) = qRoot F)
    (hi : TorusHom.toRingHom Θ (X F i) = X F j * (1 + qRoot F * (X F i)⁻¹)⁻¹)
    (hj : TorusHom.toRingHom Θ (X F j) = (X F i)⁻¹) :
    Θ ≫ Θ ≫ Θ ≫ Θ ≫ Θ = 𝟙 _ := by
  set θ : F.SkewField →+* F.SkewField := TorusHom.toRingHom Θ with hθ
  have hsm : ∀ y : F.SkewField, (T 1 : ℚ[T;T⁻¹]) • y = qRoot F * y := fun y => by
    rw [Algebra.smul_def]
    rfl
  have hqk : ∀ k : ℕ, (θ ^ k) (qRoot F) = qRoot F := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, RingHom.mul_def, RingHom.comp_apply, hq, ih]
  have hq0 : qRoot F ≠ 0 := QuantumTorusCatSanity.qRoot_ne_zero F
  have hc : ∀ y : F.SkewField, Commute (qRoot F ^ 2) y := fun y =>
    (show Commute (qRoot F) y from QuantumTorusCatSanity.qRoot_central F y).pow_left 2
  have h0 : (X F j)⁻¹ * (X F i)⁻¹ = qRoot F ^ 2 * ((X F i)⁻¹ * (X F j)⁻¹) := by
    have e1 : (X F i)⁻¹ * (X F j)⁻¹ = (X F i * X F j)⁻¹ * (qRoot F ^ 2)⁻¹ := by
      rw [← mul_inv_rev (X F j) (X F i), hrel, mul_inv_rev]
    rw [e1, ← mul_assoc, (hc _).eq, mul_inv_cancel_right₀ (pow_ne_zero 2 hq0), mul_inv_rev]
  have key := Skein.pentagon_period (K := ℚ[T;T⁻¹]) (q := T 1)
    (fun n => (θ ^ n) (X F i)⁻¹) (fun n => (θ ^ n) (X F j)⁻¹)
    (fun k _ => (map_ne_zero (θ ^ k)).2 (inv_ne_zero (QuantumTorusCatSanity.X_ne_zero F i)))
    (by
      change (X F j)⁻¹ * (X F i)⁻¹ = (T 1 * T 1 : ℚ[T;T⁻¹]) • ((X F i)⁻¹ * (X F j)⁻¹)
      rw [mul_smul, hsm, hsm, ← mul_assoc, ← sq]
      exact h0)
    (fun k _ => by
      change (θ ^ (k + 1)) (X F i)⁻¹ =
        (1 + (T 1 : ℚ[T;T⁻¹]) • (θ ^ k) (X F i)⁻¹) * (θ ^ k) (X F j)⁻¹
      rw [pow_succ, RingHom.mul_def, RingHom.comp_apply, map_inv₀ θ, hi, mul_inv_rev, inv_inv,
        map_mul, map_add, map_one, map_mul, hqk, hsm])
    (fun k _ => by
      change (θ ^ (k + 1)) (X F j)⁻¹ = ((θ ^ k) (X F i)⁻¹)⁻¹
      rw [pow_succ, RingHom.mul_def, RingHom.comp_apply, map_inv₀ θ, hj, ← map_inv₀ (θ ^ k)])
  have h5 : ∀ y, (θ ^ 5) y = θ (θ (θ (θ (θ y)))) := fun y => by
    simp only [pow_succ, pow_zero, RingHom.mul_def, RingHom.one_def, RingHom.comp_apply,
      RingHom.id_apply]
  have hXi : θ (θ (θ (θ (θ (X F i))))) = X F i := by
    have h := key.1
    change (θ ^ 5) (X F i)⁻¹ = (X F i)⁻¹ at h
    rw [map_inv₀, inv_inj, h5] at h
    exact h
  have hXj : θ (θ (θ (θ (θ (X F j))))) = X F j := by
    have h := key.2
    change (θ ^ 5) (X F j)⁻¹ = (X F j)⁻¹ at h
    rw [map_inv₀, inv_inj, h5] at h
    exact h
  refine QuantumTorusCatSanity.hom_ext (fun k => ?_) ?_
  · change θ (θ (θ (θ (θ (X F k))))) = X F k
    rcases hI k with rfl | rfl
    · exact hXi
    · exact hXj
  · change θ (θ (θ (θ (θ (qRoot F))))) = qRoot F
    rw [hq, hq, hq, hq, hq]

/-- An endomorphism whose fifth power is the identity, in the opposite category: the composite
of five copies of its opposite with an identity is an identity. -/
theorem iterate_op_comp_eq_id {C : Type*} [Category C] {A : C} (a : A ⟶ A)
    (h : a ≫ a ≫ a ≫ a ≫ a = 𝟙 A) : (fun t : op A ⟶ op A => a.op ≫ t)^[5] (𝟙 (op A)) = 𝟙 _ := by
  have h' := congrArg Quiver.Hom.op h
  simp only [op_comp, Category.assoc, op_id] at h'
  simpa only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    Category.comp_id] using h'

/-- One side of the pentagon returns to the feed: for a feed with multipliers `1` on two
indices `i`, `j` with `ε i j = -1` and `ε j i = 1`, the mutation in the direction `i` followed
by the feed isomorphism of the transposition of `i` and `j` gives the feed back. -/
theorem eq_of_isMutation_of_isIsomorphism_swap {I : Type} [Finite I] [DecidableEq I] {i j : I}
    (hI : ∀ c : I, c = i ∨ c = j) {f f' f'' : RationalFeed I} (hd : ∀ a, f.d a = 1)
    (hε : f.ε i j = -1) (hε' : f.ε j i = 1) (hμ : f.IsMutation f' i (Equiv.refl I))
    (hσ : f'.IsIsomorphism f'' (Equiv.swap i j)) : f'' = f := by
  have h0 : ∀ a, f.ε a a = 0 := SaturatedTests.ε_self f
  have hij : i ≠ j := fun h => by
    rw [h, h0] at hε
    norm_num at hε
  have hjj : f'.ε j j = f.ε j j :=
    hμ.2.2.1 j j hij.symm hij.symm (by rw [hε', hε]; norm_num)
  have hji : f'.ε j i = -f.ε j i := hμ.2.1 j i (Or.inr rfl)
  have hij' : f'.ε i j = -f.ε i j := hμ.2.1 i j (Or.inl rfl)
  have hii : f'.ε i i = -f.ε i i := hμ.2.1 i i (Or.inl rfl)
  refine RationalFeed.ext (Matrix.ext fun a b => ?_) (funext fun a => ?_)
  · have ha := hσ.1 (Equiv.swap i j a) (Equiv.swap i j b)
    rw [Equiv.swap_apply_self, Equiv.swap_apply_self] at ha
    rw [ha]
    rcases hI a with rfl | rfl <;> rcases hI b with rfl | rfl
    · rw [Equiv.swap_apply_left, hjj, h0, h0]
    · rw [Equiv.swap_apply_left, Equiv.swap_apply_right, hji, hε', hε]
    · rw [Equiv.swap_apply_left, Equiv.swap_apply_right, hij', hε, hε', neg_neg]
    · rw [Equiv.swap_apply_right, hii, h0, h0, neg_zero]
  · have ha := hσ.2 (Equiv.swap i j a)
    rw [Equiv.swap_apply_self] at ha
    have hb : f'.d (Equiv.swap i j a) = f.d (Equiv.swap i j a) := hμ.1 (Equiv.swap i j a)
    rw [ha, hb, hd, hd]

/-- The functor `pathFunctor` on a composite `(σ ∘ μ) ^ n` from a feed of type `A₂` to itself:
for a feed with multipliers `1` on two indices `i`, `j` with `ε i j = -1` and `ε j i = 1`, the
image is the `n`-th power of the image of one side `σ ∘ μ` of the pentagon. -/
theorem pathFunctor_of_isPolygonWalk_swap {I : FintypeCat.{0}} [DecidableEq I] {i j : I}
    (hI : ∀ c : I, c = i ∨ c = j) {f f₁ : RationalFeed I} (hd : ∀ a, f.d a = 1)
    (hε : f.ε i j = -1) (hε' : f.ε j i = 1) (hμ₀ : f.IsMutation f₁ i (Equiv.refl I))
    (hσ₀ : f₁.IsIsomorphism f (Equiv.swap i j)) :
    ∀ (n : ℕ) (w : (Paths.of IndexedFeed.{0}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{0}).obj ⟨I, f⟩),
      IsPolygonWalk i j n f f w → pathFunctor.map w =
        (fun t => (relabelHom (x := ⟨I, f₁⟩) (g := ⟨I, f⟩) (Equiv.swap i j) hσ₀ ≫
          mutationTorusHom (x := ⟨I, f⟩) (g := ⟨I, f₁⟩) i (Equiv.refl I) hμ₀).op ≫ t)^[n]
          (𝟙 _)
  | 0, w, hw => by
    obtain ⟨-, rfl⟩ := hw
    simp only [eqToHom_refl, Function.iterate_zero, id_eq]
    exact pathFunctor.map_id _
  | n + 1, w, hw => by
    obtain ⟨f', f'', hμ, hσ, r, hr, rfl⟩ := hw
    obtain rfl : f'' = f := eq_of_isMutation_of_isIsomorphism_swap hI hd hε hε' hμ hσ
    obtain rfl : f' = f₁ := isMutation_unique hμ hμ₀
    rw [Functor.map_comp, Functor.map_comp, pathFunctor_mutationPath, pathFunctor_isoPath,
      pathFunctor_of_isPolygonWalk_swap hI hd hε hε' hμ₀ hσ₀ n r hr,
      Function.iterate_succ_apply']
    exact (Category.assoc _ _ _).symm

/-- The functor `pathFunctor` sends the pentagon to an identity: for a feed with multipliers
`1` on two indices `i`, `j` with `ε i j = -1` and `ε j i = 1`, the composite `(σ ∘ μ) ^ 5` of
the mutations in the direction `i` and the transpositions of `i` and `j` goes to the identity
of the quantum torus algebra. This is the pentagon relation of the quantum mutations. -/
theorem pathFunctor_of_isPentagonWalk {I : FintypeCat.{0}} [DecidableEq I] {i j : I}
    (hI : ∀ c : I, c = i ∨ c = j) {f : RationalFeed I} (hd : ∀ a, f.d a = 1)
    (hε : f.ε i j = -1) (hε' : f.ε j i = 1)
    (w : (Paths.of IndexedFeed.{0}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{0}).obj ⟨I, f⟩)
    (hw : IsPolygonWalk i j 5 f f w) : pathFunctor.map w = 𝟙 _ := by
  have hw' := hw
  obtain ⟨f₁, f₂, hμ₀, hσ₀, -, -, -⟩ := hw'
  obtain rfl : f₂ = f := eq_of_isMutation_of_isIsomorphism_swap hI hd hε hε' hμ₀ hσ₀
  have hij : j ≠ i := fun h => by
    rw [h, SaturatedTests.ε_self] at hε
    norm_num at hε
  have hq : TorusHom.toRingHom (relabelHom (x := ⟨I, f₁⟩) (g := ⟨I, f₂⟩) (Equiv.swap i j) hσ₀ ≫
      mutationTorusHom (x := ⟨I, f₂⟩) (g := ⟨I, f₁⟩) i (Equiv.refl I) hμ₀)
      (qRoot (unitFeed ⟨I, f₂⟩)) = qRoot (unitFeed ⟨I, f₂⟩) := by
    rw [QuantumTorusCatSanity.comp_apply]
    exact (congrArg _ (relabelHom_qRoot (x := ⟨I, f₁⟩) (g := ⟨I, f₂⟩) (Equiv.swap i j)
      hσ₀)).trans (mutationTorusHom_qRoot (x := ⟨I, f₂⟩) (g := ⟨I, f₁⟩) hd i (Equiv.refl I)
        hμ₀)
  have hXi : TorusHom.toRingHom (relabelHom (x := ⟨I, f₁⟩) (g := ⟨I, f₂⟩) (Equiv.swap i j) hσ₀ ≫
      mutationTorusHom (x := ⟨I, f₂⟩) (g := ⟨I, f₁⟩) i (Equiv.refl I) hμ₀)
      (X (unitFeed ⟨I, f₂⟩) i) = X (unitFeed ⟨I, f₂⟩) j *
        (1 + qRoot (unitFeed ⟨I, f₂⟩) * (X (unitFeed ⟨I, f₂⟩) i)⁻¹)⁻¹ := by
    have h1 := relabelHom_X (x := ⟨I, f₁⟩) (g := ⟨I, f₂⟩) (Equiv.swap i j) hσ₀ j
    rw [Equiv.swap_apply_right] at h1
    have h2 := mutationTorusHom_X (x := ⟨I, f₂⟩) (g := ⟨I, f₁⟩) hd i (Equiv.refl I) hμ₀ j
    rw [QuantumTorusCatSanity.comp_apply]
    refine (congrArg _ h1).trans (h2.trans ?_)
    rw [mutationImage_of_ne _ _ _ hij, lcmD_div_d_of_d_eq_one _ (fun _ => rfl), pow_one,
      unitFeed_ε (g := ⟨I, f₂⟩) hd, hε', mutationFactor_one]
  have hXj : TorusHom.toRingHom (relabelHom (x := ⟨I, f₁⟩) (g := ⟨I, f₂⟩) (Equiv.swap i j) hσ₀ ≫
      mutationTorusHom (x := ⟨I, f₂⟩) (g := ⟨I, f₁⟩) i (Equiv.refl I) hμ₀)
      (X (unitFeed ⟨I, f₂⟩) j) = (X (unitFeed ⟨I, f₂⟩) i)⁻¹ := by
    have h1 := relabelHom_X (x := ⟨I, f₁⟩) (g := ⟨I, f₂⟩) (Equiv.swap i j) hσ₀ i
    rw [Equiv.swap_apply_left] at h1
    have h2 := mutationTorusHom_X (x := ⟨I, f₂⟩) (g := ⟨I, f₁⟩) hd i (Equiv.refl I) hμ₀ i
    rw [QuantumTorusCatSanity.comp_apply]
    exact (congrArg _ h1).trans (h2.trans (mutationImage_self _ _ _ _))
  have hrel : X (unitFeed ⟨I, f₂⟩) j * X (unitFeed ⟨I, f₂⟩) i =
      qRoot (unitFeed ⟨I, f₂⟩) ^ 2 * (X (unitFeed ⟨I, f₂⟩) i * X (unitFeed ⟨I, f₂⟩) j) := by
    rw [QuantumTorusCatSanity.X_mul_X, QuantumTorus.scaledSkew_eq_of_d_eq_one _ (fun _ => rfl),
      unitFeed_ε (g := ⟨I, f₂⟩) hd, hε', mul_one, zpow_ofNat]
  exact (pathFunctor_of_isPolygonWalk_swap hI hd hε hε' hμ₀ hσ₀ 5 w hw).trans
    (iterate_op_comp_eq_id _ (comp_five_eq_id (unitFeed ⟨I, f₂⟩) hI hrel _ hq hXi hXj))

/-- A feed like the feed of type `A₂`: two indices, multipliers `1` and `|ε a b| = 1` for
distinct indices `a` and `b`. -/
def IsTypeA2 (g : IndexedFeed.{0}) : Prop :=
  Nat.card g.1 = 2 ∧ (∀ a, g.2.d a = 1) ∧ ∀ a b : g.1, a ≠ b → |g.2.ε a b| = 1

/-- Two formal composites from a feed like the feed of type `A₂` that are identified in the
groupoid have the same image under `pathFunctor`: the only polygons at such a feed are the
pentagons, and the quantum mutations satisfy the pentagon relation. -/
theorem pathFunctor_eq_of_saturatedRel_of_isTypeA2 (x y : IndexedFeed.{0})
    (p q : (Paths.of IndexedFeed.{0}).obj x ⟶ (Paths.of IndexedFeed.{0}).obj y)
    (h : SaturatedRel (X := x) (Y := y) p q) (hx : IsTypeA2 x) :
    pathFunctor.map p = pathFunctor.map q := by
  obtain ⟨hc, hd, hε⟩ := hx
  rcases h with ⟨g, σ, τ, hσ, hτ, hστ, rfl, rfl⟩ | ⟨rfl, h, rfl, rfl⟩ |
    ⟨g, σ, k, μ, hσ, hμ, hσμ, rfl, rfl⟩ | ⟨g, k, μ, σ, hμ, hσ, hμσ, rfl, rfl⟩ |
    ⟨rfl, g, k, μ, hμ, hμ', rfl, rfl⟩ | ⟨rfl, _, i, j, p', p, ⟨h1, h2⟩, hw, rfl, rfl⟩
  · rw [Functor.map_comp, pathFunctor_isoPath, pathFunctor_isoPath, pathFunctor_isoPath]
    exact op_comp.symm.trans (congrArg Quiver.Hom.op (relabelHom_comp σ τ hσ hτ hστ))
  · rw [Functor.map_comp, pathFunctor_isoPath, relabelHom_refl]
    exact Category.id_comp _
  · rw [Functor.map_comp, pathFunctor_isoPath, pathFunctor_mutationPath,
      pathFunctor_mutationPath]
    exact op_comp.symm.trans
      (congrArg Quiver.Hom.op (mutationTorusHom_comp_relabelHom hd σ k μ hσ hμ hσμ))
  · rw [Functor.map_comp, pathFunctor_mutationPath, pathFunctor_isoPath,
      pathFunctor_mutationPath]
    exact op_comp.symm.trans
      (congrArg Quiver.Hom.op (relabelHom_comp_mutationTorusHom hd k μ σ hμ hσ hμσ))
  · have hB : pathFunctor.map (mutationPath k μ hμ) ≫
        pathFunctor.map (mutationPath (μ k) μ.symm hμ') = 𝟙 _ := by
      rw [pathFunctor_mutationPath, pathFunctor_mutationPath]
      exact op_comp.symm.trans
        (congrArg Quiver.Hom.op (mutationTorusHom_comp_mutationTorusHom hd k μ hμ hμ'))
    rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, hB, Category.id_comp]
  · by_cases hij : i = j
    · subst hij
      have hp' : p' = 0 := by
        have h0 : x.2.ε i i = 0 := SaturatedTests.ε_self x.2 i
        rw [h0] at h2
        exact Fin.ext (by simpa using h2)
      subst hp'
      obtain ⟨h, hw'⟩ := pathFunctor_of_isPolygonWalk i 2 x.2 x.2 p hd hw
      rw [hw']
      simp
    · have h3 := hε i j hij
      rw [h2, abs_neg, abs_of_nonneg (Int.natCast_nonneg _)] at h3
      have hp' : p' = 1 := Fin.ext (by exact_mod_cast h3)
      subst hp'
      have hεij : x.2.ε i j = -1 := by simpa using h2
      have hεji : x.2.ε j i = 1 := by
        rw [hεij] at h1
        have h4 : (1 : ℤ) = x.2.ε j i := by simpa using h1
        exact h4.symm
      have hI : ∀ c : x.1, c = i ∨ c = j := fun c => by
        obtain ⟨z, -, hz⟩ := (Nat.card_eq_two_iff' i).1 hc
        by_cases hci : c = i
        · exact Or.inl hci
        · exact Or.inr ((hz c hci).trans (hz j (Ne.symm hij)).symm)
      have hw5 : IsPolygonWalk i j 5 x.2 x.2 p := hw
      rw [pathFunctor_of_isPentagonWalk hI hd hεij hεji p hw5]
      simp

/-- The feed of type `A₂`: two indices, the matrix `ε` with rows `0, 1` and `-1, 0`, and
multipliers `1`. -/
def a2Feed : IndexedFeed.{0} :=
  ⟨FintypeCat.of (Fin 2),
    { ε := !![0, 1; -1, 0]
      d := fun _ => 1
      d_pos := fun _ => one_pos
      skew := fun a b => by fin_cases a <;> fin_cases b <;> simp }⟩

/-- The feed of type `A₂` is like itself. -/
theorem isTypeA2_a2Feed : IsTypeA2 a2Feed := by
  refine ⟨?_, fun _ => rfl, fun a b hab => ?_⟩
  · change Nat.card (Fin 2) = 2
    simp
  · have key : ∀ a b : Fin 2, a ≠ b →
        |(!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) a b| = 1 := by
      decide
    exact key a b hab

/-- A mutation or a feed isomorphism of a feed like the feed of type `A₂` gives such a
feed. -/
theorem isTypeA2_of_letter {g g' : IndexedFeed.{0}} (e : g ⟶ g') (h : IsTypeA2 g) :
    IsTypeA2 g' := by
  obtain ⟨hc, hd, hε⟩ := h
  rcases e with ⟨σ, hσ⟩ | ⟨⟨k, μ⟩, hμ⟩
  · refine ⟨(Nat.card_congr σ).symm.trans hc, fun b => ?_, fun b b' hbb' => ?_⟩
    · obtain ⟨a, rfl⟩ := σ.surjective b
      rw [hσ.2, hd]
    · obtain ⟨a, rfl⟩ := σ.surjective b
      obtain ⟨a', rfl⟩ := σ.surjective b'
      rw [hσ.1]
      exact hε a a' fun e => hbb' (by rw [e])
  · refine ⟨(Nat.card_congr μ).symm.trans hc, fun b => ?_, fun b b' hbb' => ?_⟩
    · obtain ⟨a, rfl⟩ := μ.surjective b
      rw [hμ.1, hd]
    · obtain ⟨a, rfl⟩ := μ.surjective b
      obtain ⟨a', rfl⟩ := μ.surjective b'
      have haa' : a ≠ a' := fun e => hbb' (by rw [e])
      have key : a = k ∨ a' = k := by
        obtain ⟨z, -, hz⟩ := (Nat.card_eq_two_iff' a).1 hc
        by_cases hak : a = k
        · exact Or.inl hak
        · exact Or.inr ((hz a' (Ne.symm haa')).trans (hz k (Ne.symm hak)).symm)
      rw [hμ.2.1 a a' key, abs_neg]
      exact hε a a' haa'

/-- A feed reached from a feed like the feed of type `A₂` by mutations and feed isomorphisms
is such a feed. -/
theorem isTypeA2_of_path {a b : Paths IndexedFeed.{0}} (p : a ⟶ b) :
    IsTypeA2 a → IsTypeA2 b := by
  induction p using Paths.induction with
  | id => exact id
  | comp p e ih => exact fun h => isTypeA2_of_letter e (ih h)

/-- A feed equivalent to the feed of type `A₂` has two indices, multipliers `1` and
`|ε a b| = 1` for distinct indices `a` and `b`. -/
theorem isTypeA2_of_isEquivalent {g : IndexedFeed.{0}} (hg : IsEquivalent a2Feed g) :
    IsTypeA2 g :=
  hg.elim fun p => isTypeA2_of_path p isTypeA2_a2Feed

/-- Two formal composites from a feed equivalent to the feed of type `A₂` that give the same
morphism of the groupoid have the same image under `pathFunctor`. -/
theorem pathFunctor_eq_of_compClosure_a2Feed {x y : IndexedFeed.{0}}
    (hx : IsEquivalent a2Feed x)
    (p q : (Paths.of IndexedFeed.{0}).obj x ⟶ (Paths.of IndexedFeed.{0}).obj y)
    (h : HomRel.CompClosure SaturatedRel p q) : pathFunctor.map p = pathFunctor.map q := by
  cases h with
  | intro a b u m₁ m₂ v hr =>
    have ha : IsEquivalent a2Feed a := IsEquivalent.trans hx ⟨u⟩
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
    exact congrArg (fun t => pathFunctor.map u ≫ t ≫ pathFunctor.map v)
      (pathFunctor_eq_of_saturatedRel_of_isTypeA2 a b m₁ m₂ hr (isTypeA2_of_isEquivalent ha))

/-- The quantum cluster X-variety of the feed of type `A₂`: a class goes to the quantum torus
algebra of its representative, and the class of a formal composite of mutations and feed
isomorphisms to the composite of the quantum mutations and the relabellings. It respects the
pentagons of the groupoid by the pentagon relation of the quantum mutations. -/
noncomputable def a2XVariety : SaturatedCoordinateGroupoid a2Feed ⥤ QuantumTorusCatᵒᵖ where
  obj c := op (QuantumTorusCat.of (unitFeed (representative c)))
  map {c c'} w := Quot.liftOn w.hom
    (fun p : (Paths.of IndexedFeed.{0}).obj (representative c) ⟶
      (Paths.of IndexedFeed.{0}).obj (representative c') => pathFunctor.map p)
    fun p q h => pathFunctor_eq_of_compClosure_a2Feed (isEquivalent_representative c) p q h
  map_id c := pathFunctor.map_id _
  map_comp := by
    rintro c c' c'' ⟨⟨p⟩⟩ ⟨⟨q⟩⟩
    exact pathFunctor.map_comp p q

/-- The feed of type `A₂`, whose groupoid has pentagons, has a quantum cluster X-variety: the
functor `a2XVariety`. -/
theorem isQuantumXVariety_a2XVariety : IsQuantumXVariety a2Feed a2XVariety := by
  have hd : ∀ c : SaturatedCoordinateGroupoid a2Feed, ∀ a, (representative c).2.d a = 1 :=
    fun c => (isTypeA2_of_isEquivalent (isEquivalent_representative c)).2.1
  refine ⟨fun c => unitFeed (representative c), fun c => toRationalFeed_unitFeed (hd c),
    fun c => rfl, fun c c' σ h => ?_, fun c c' k μ h => ?_⟩
  · have e : torusMap a2XVariety (fun c => unitFeed (representative c)) (fun c => rfl)
        (isoHom c c' σ h) = TorusHom.toRingHom (relabelHom σ h) :=
      torusMap_eq_of_eq (F := a2XVariety) (t := fun c => unitFeed (representative c))
        (fun c => rfl) (isoHom c c' σ h) (m := (relabelHom σ h).op)
        ((Category.id_comp _).trans ((Category.comp_id _).trans (pathFunctor_isoPath σ h)))
    rw [e]
    exact ⟨relabelHom_qRoot σ h, relabelHom_X σ h⟩
  · have e : torusMap a2XVariety (fun c => unitFeed (representative c)) (fun c => rfl)
        (mutationHom c c' k μ h) = TorusHom.toRingHom (mutationTorusHom k μ h) :=
      torusMap_eq_of_eq (F := a2XVariety) (t := fun c => unitFeed (representative c))
        (fun c => rfl) (mutationHom c c' k μ h) (m := (mutationTorusHom k μ h).op)
        ((Category.id_comp _).trans ((Category.comp_id _).trans
          (pathFunctor_mutationPath k μ h)))
    rw [e]
    exact ⟨mutationTorusHom_qRoot (hd c) k μ h, mutationTorusHom_X (hd c) k μ h⟩

/-- Existence where the groupoid has polygons: the feed of type `A₂`, with `ε 0 1 = 1`, has a
quantum cluster X-variety, and exactly one. -/
theorem existsUnique_isQuantumXVariety_a2Feed :
    ∃! F : SaturatedCoordinateGroupoid a2Feed ⥤ QuantumTorusCatᵒᵖ,
      IsQuantumXVariety a2Feed F :=
  ⟨a2XVariety, isQuantumXVariety_a2XVariety, fun _ hF =>
    eq_of_isQuantumXVariety hF isQuantumXVariety_a2XVariety⟩

/-- The values of the quantum cluster X-variety of the feed of type `A₂`, where `ε j k = ±1`
for `j ≠ k` and `q_k = q`: the quantum mutation in a direction `k` sends `X' (μ j)`, for
`j ≠ k`, to `X j * (1 + q * X k)` if `ε j k = -1`, and to `X j * (1 + q * (X k)⁻¹)⁻¹` if
`ε j k = 1`. -/
theorem torusMap_mutationHom_a2Feed
    {F : SaturatedCoordinateGroupoid a2Feed ⥤ QuantumTorusCatᵒᵖ}
    {t : ∀ c : SaturatedCoordinateGroupoid a2Feed, Feed (representative c).1}
    (hF : IsQuantumXVariety a2Feed F)
    (ht : ∀ c, (t c).toRationalFeed = (representative c).2)
    (hobj : ∀ c, F.obj c = op ⟨(representative c).1, t c⟩)
    (c c' : SaturatedCoordinateGroupoid a2Feed) (k : (representative c).1)
    (μ : (representative c).1 ≃ (representative c').1)
    (h : (representative c).2.IsMutation (representative c').2 k μ) {j : (representative c).1}
    (hj : j ≠ k) :
    ((t c).ε j k = -1 ∧ torusMap F t hobj (mutationHom c c' k μ h) (X (t c') (μ j)) =
        X (t c) j * (1 + qRoot (t c) * X (t c) k)) ∨
      ((t c).ε j k = 1 ∧ torusMap F t hobj (mutationHom c c' k μ h) (X (t c') (μ j)) =
        X (t c) j * (1 + qRoot (t c) * (X (t c) k)⁻¹)⁻¹) := by
  obtain ⟨-, hd, hε⟩ := isTypeA2_of_isEquivalent (isEquivalent_representative c)
  have hd' : ∀ a, (t c).d a = 1 := fun a => by
    have h1 : (((t c).d a : ℕ) : ℚ) = (representative c).2.d a :=
      congrFun (congrArg RationalFeed.d (ht c)) a
    rw [hd a] at h1
    exact_mod_cast h1
  have hε' : |(t c).ε j k| = 1 := by
    have h1 : (t c).ε = (representative c).2.ε := congrArg RationalFeed.ε (ht c)
    rw [h1]
    exact hε j k hj
  have hm := (torusMap_mutationHom hF ht hobj c c' k μ h).2 j
  rw [mutationImage_of_ne _ _ _ hj, lcmD_div_d_of_d_eq_one _ hd', pow_one] at hm
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).1 hε' with h2 | h2
  · exact Or.inr ⟨h2, by rw [hm, h2, mutationFactor_one]⟩
  · exact Or.inl ⟨h2, by rw [hm, h2, mutationFactor_neg_one]⟩

end TypeA2

end QuantumXVarietySanity

end Cluster
