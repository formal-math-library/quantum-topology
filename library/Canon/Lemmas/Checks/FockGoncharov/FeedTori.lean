/-
The maps of the feed tori that feed cluster transformations give.
-/
import Canon.Cluster.FeedPoints
import Canon.Cluster.IndexedFeedTransformation
import Canon.Lemmas.Cluster.QuantumIntertwiner.Phase
import Canon.Lemmas.QuantumTeichmuller.Dilog.Mutation
import Mathlib.CategoryTheory.Types.Basic

/-!
# Feed cluster transformations as maps of the feed tori

Feed isomorphisms and mutations act on the points of the feed `X`-tori and of the feed `A`-tori
with values in a semifield, by the formulas (17) and (18) of Fock and Goncharov, and so do their
formal composites. The map `p` of the feed tori commutes with all of them.

## Main results

* `Checks.FeedTori.mapX`, `Checks.FeedTori.mapA`: the maps of a transformation.
* `Checks.FeedTori.monomialPoint_mapA`: the map `p` commutes with them.
-/

open CategoryTheory Cluster ClusterAlgebra RationalFeed RationalFeed.ensemblePoints

namespace Checks.FeedTori

universe u v

variable {P : Type v} [CoefficientSemifield P]

/-- The points of the feed `X`-tori of all feeds with values in a semifield, as a functor on the
formal composites: a feed isomorphism permutes the coordinates and a mutation acts by (17). -/
noncomputable def torusX (P : Type v) [CoefficientSemifield P] :
    Paths IndexedFeed.{u} ⥤ Type (max u v) :=
  Paths.lift
    { obj := fun f => f.1 → P
      map := fun {f _} e => match e with
        | .inl σ => TypeCat.ofHom fun x => x ∘ σ.1.symm
        | .inr μ => TypeCat.ofHom fun x => mutateXPoint f.2 μ.1.1 x ∘ μ.1.2.symm }

/-- The points of the feed `A`-tori of all feeds with values in a semifield, as a functor on the
formal composites: a feed isomorphism permutes the coordinates and a mutation acts by (18). -/
noncomputable def torusA (P : Type v) [CoefficientSemifield P] :
    Paths IndexedFeed.{u} ⥤ Type (max u v) :=
  Paths.lift
    { obj := fun f => f.1 → P
      map := fun {f _} e => match e with
        | .inl σ => TypeCat.ofHom fun a => a ∘ σ.1.symm
        | .inr μ => TypeCat.ofHom fun a => mutateAPoint f.2 μ.1.1 a ∘ μ.1.2.symm }

/-- The map of the feed `X`-tori of a transformation. -/
noncomputable def mapX (P : Type v) [CoefficientSemifield P] {f g : IndexedFeed.{u}}
    (w : (Paths.of IndexedFeed.{u}).obj f ⟶ (Paths.of IndexedFeed.{u}).obj g) :
    (f.1 → P) → (g.1 → P) :=
  fun x => (torusX P).map w x

/-- The map of the feed `A`-tori of a transformation. -/
noncomputable def mapA (P : Type v) [CoefficientSemifield P] {f g : IndexedFeed.{u}}
    (w : (Paths.of IndexedFeed.{u}).obj f ⟶ (Paths.of IndexedFeed.{u}).obj g) :
    (f.1 → P) → (g.1 → P) :=
  fun a => (torusA P).map w a

variable {f g h : IndexedFeed.{u}}

/-- The map of `X`-tori of a composite of two transformations is the composite of their maps. -/
theorem mapX_comp (c : (Paths.of IndexedFeed.{u}).obj f ⟶ (Paths.of IndexedFeed.{u}).obj g)
    (d : (Paths.of IndexedFeed.{u}).obj g ⟶ (Paths.of IndexedFeed.{u}).obj h) (x : f.1 → P) :
    mapX P (c ≫ d) x = mapX P d (mapX P c x) :=
  (torusX P).map_comp_apply c d x

/-- The map of `A`-tori of a composite of two transformations is the composite of their maps. -/
theorem mapA_comp (c : (Paths.of IndexedFeed.{u}).obj f ⟶ (Paths.of IndexedFeed.{u}).obj g)
    (d : (Paths.of IndexedFeed.{u}).obj g ⟶ (Paths.of IndexedFeed.{u}).obj h) (x : f.1 → P) :
    mapA P (c ≫ d) x = mapA P d (mapA P c x) :=
  (torusA P).map_comp_apply c d x

/-- The identity transformation acts as the identity on the `X`-torus. -/
theorem mapX_id (x : f.1 → P) : mapX P (𝟙 ((Paths.of IndexedFeed.{u}).obj f)) x = x :=
  (torusX P).map_id_apply _ x

/-- The identity transformation acts as the identity on the `A`-torus. -/
theorem mapA_id (x : f.1 → P) : mapA P (𝟙 ((Paths.of IndexedFeed.{u}).obj f)) x = x :=
  (torusA P).map_id_apply _ x

/-- An isomorphism of feeds acts on the `X`-tori by relabelling the coordinates. -/
theorem mapX_isoPath (σ : f.1 ≃ g.1) (hσ : f.2.IsIsomorphism g.2 σ) (x : f.1 → P) :
    mapX P (isoPath σ hσ) x = x ∘ σ.symm :=
  rfl

/-- A mutation acts on the `X`-tori by the formula (17), up to relabelling the coordinates. -/
theorem mapX_mutationPath (k : f.1) (μ : f.1 ≃ g.1) (hμ : f.2.IsMutation g.2 k μ) (x : f.1 → P) :
    mapX P (mutationPath k μ hμ) x = mutateXPoint f.2 k x ∘ μ.symm :=
  rfl

/-- An isomorphism of feeds acts on the `A`-tori by relabelling the coordinates. -/
theorem mapA_isoPath (σ : f.1 ≃ g.1) (hσ : f.2.IsIsomorphism g.2 σ) (x : f.1 → P) :
    mapA P (isoPath σ hσ) x = x ∘ σ.symm :=
  rfl

/-- A mutation acts on the `A`-tori by the formula (18), up to relabelling the coordinates. -/
theorem mapA_mutationPath (k : f.1) (μ : f.1 ≃ g.1) (hμ : f.2.IsMutation g.2 k μ) (x : f.1 → P) :
    mapA P (mutationPath k μ hμ) x = mutateAPoint f.2 k x ∘ μ.symm :=
  rfl

/-- Induction on the letters of a transformation. -/
theorem transformation_induction
    {M : ∀ f g : IndexedFeed.{u},
      ((Paths.of IndexedFeed.{u}).obj f ⟶ (Paths.of IndexedFeed.{u}).obj g) → Prop}
    (hid : ∀ f, M f f (𝟙 _))
    (hiso : ∀ {f g l : IndexedFeed.{u}}
      (w : (Paths.of IndexedFeed.{u}).obj f ⟶ (Paths.of IndexedFeed.{u}).obj g) (σ : g.1 ≃ l.1)
      (hσ : g.2.IsIsomorphism l.2 σ), M f g w → M f l (w ≫ isoPath σ hσ))
    (hmut : ∀ {f g l : IndexedFeed.{u}}
      (w : (Paths.of IndexedFeed.{u}).obj f ⟶ (Paths.of IndexedFeed.{u}).obj g) (k : g.1)
      (μ : g.1 ≃ l.1) (hμ : g.2.IsMutation l.2 k μ), M f g w → M f l (w ≫ mutationPath k μ hμ))
    {f g : IndexedFeed.{u}}
    (w : (Paths.of IndexedFeed.{u}).obj f ⟶ (Paths.of IndexedFeed.{u}).obj g) : M f g w := by
  refine Paths.induction (P := fun {f g} w => M f g w) (fun {f} => hid f)
    (fun {f g l} p q ih => ?_) w
  rcases q with ⟨σ, hσ⟩ | ⟨⟨k, μ⟩, hμ⟩
  · exact hiso p σ hσ ih
  · exact hmut p k μ hμ ih

/-- In a semifield the inverse plus one. -/
theorem inv_add_one (a : P) : a⁻¹ + 1 = (a + 1) * a⁻¹ := by
  rw [CoefficientSemifield.add_mul, mul_inv_cancel, one_mul, add_comm]

/-- The formula (17) for both signs of the exponent. -/
theorem mutateXPoint_of_ne {J : Type*} [Finite J] (g : RationalFeed J) {k l : J} (h : l ≠ k)
    (x : J → P) :
    mutateXPoint g k x l = x l * x k ^ max (g.ε l k) 0 * (x k + 1) ^ (-g.ε l k) := by
  simp only [mutateXPoint, if_neg h]
  rcases lt_trichotomy (g.ε l k) 0 with hε | hε | hε
  · rw [Int.sign_eq_neg_one_of_neg hε, neg_neg, zpow_one, max_eq_right hε.le, zpow_zero, mul_one,
      add_comm]
  · simp [hε]
  · rw [Int.sign_eq_one_of_pos hε, zpow_neg_one, max_eq_left hε.le, add_comm, inv_add_one,
      mul_zpow, inv_zpow', neg_neg, mul_assoc, mul_comm (x k ^ _)]

/-- The map `p^* X_k = ∏ A_i ^ ε_ki` carries the mutation (18) to the mutation (17). -/
theorem monomialPoint_mutation {J : Type*} [Finite J] (g : RationalFeed J) (k : J) (a : J → P) :
    monomialPoint (ClusterTransformation.mutation g k) (mutateAPoint g k a) =
      mutateXPoint g k (monomialPoint g a) := by
  classical
  cases nonempty_fintype J
  set M : P := ∏ j, a j ^ (g.ε k j).toNat with hM
  set N : P := ∏ j, a j ^ (-g.ε k j).toNat with hN
  have hk : mutateAPoint g k a k = (a k)⁻¹ * (M + N) := by
    simp [mutateAPoint, finprod_eq_prod_of_fintype, hM, hN]
  have hne : ∀ j, j ≠ k → mutateAPoint g k a j = a j := fun j hj => by
    rw [mutateAPoint, Function.update_of_ne hj]
  have hy : monomialPoint g a k = M * N⁻¹ := by
    rw [monomialPoint, finprod_eq_prod_of_fintype, hM, hN, ← Finset.prod_inv_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add]
    congr 1
    omega
  funext l
  rcases eq_or_ne l k with rfl | hl
  · rw [mutateXPoint, if_pos rfl, monomialPoint, monomialPoint, finprod_eq_prod_of_fintype,
      finprod_eq_prod_of_fintype, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mutation_ε_eq_neg g (Or.inl rfl), zpow_neg]
    rcases eq_or_ne j l with rfl | hj
    · rw [ε_self_eq_zero, zpow_zero, zpow_zero]
    · rw [hne j hj]
  · have hy1 : M * N⁻¹ + 1 = (M + N) * N⁻¹ := by
      rw [CoefficientSemifield.add_mul, mul_inv_cancel]
    have hN' : N = ∏ j, a j ^ max (-g.ε k j) 0 :=
      Finset.prod_congr rfl fun j _ => by rw [← zpow_natCast, Int.toNat_eq_max]
    have h : ∀ j, mutateAPoint g k a j ^ (ClusterTransformation.mutation g k).ε l j =
        (a j ^ g.ε l j * (a j ^ g.ε k j) ^ max (g.ε l k) 0 *
          (a j ^ max (-g.ε k j) 0) ^ g.ε l k) *
            (Pi.mulSingle k ((M + N) ^ (-g.ε l k)) : J → P) j := fun j => by
      rcases eq_or_ne j k with rfl | hj
      · rw [hk, mutation_ε_eq_neg g (Or.inr rfl), Pi.mulSingle_eq_same, ε_self_eq_zero, mul_zpow,
          inv_zpow', neg_neg]
        simp
      · have e : (ClusterTransformation.mutation g k).ε l j =
            g.ε l j + g.ε k j * max (g.ε l k) 0 + max (-g.ε k j) 0 * g.ε l k := by
          rw [mutation_ε, QuantumTeichmuller.matrixMutation_apply_of_ne g.ε (t := 1) (Or.inl rfl)
            hl hj, one_mul, one_mul]
          ring
        rw [hne j hj, Pi.mulSingle_eq_of_ne hj, mul_one, e, zpow_add, zpow_add, zpow_mul, zpow_mul]
    rw [mutateXPoint_of_ne g hl, hy, hy1, mul_zpow (M + N), inv_zpow', neg_neg, ← hy,
      monomialPoint, finprod_eq_prod_of_fintype, Finset.prod_congr rfl fun j _ => h j,
      Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_zpow, Finset.prod_zpow, ← hN', Finset.prod_pi_mulSingle']
    simp only [monomialPoint, finprod_eq_prod_of_fintype, Finset.mem_univ, if_true]
    rw [mul_assoc, mul_comm (N ^ _)]

/-- A bijection that carries one matrix to another carries the maps (17) to each other. -/
theorem mutateXPoint_comp_symm {I J : Type*} [Finite I] [Finite J] {f : RationalFeed I}
    {g : RationalFeed J} (σ : I ≃ J) (h : ∀ a b, g.ε (σ a) (σ b) = f.ε a b) (k : I) (x : I → P) :
    mutateXPoint g (σ k) (x ∘ σ.symm) = mutateXPoint f k x ∘ σ.symm := by
  funext l
  obtain ⟨l, rfl⟩ := σ.surjective l
  rw [Function.comp_apply, σ.symm_apply_apply]
  rcases eq_or_ne l k with rfl | hl
  · simp [mutateXPoint]
  · simp [mutateXPoint, h, hl, σ.injective.ne hl]

/-- A bijection that carries one matrix to another carries the maps (18) to each other. -/
theorem mutateAPoint_comp_symm {I J : Type*} [Finite I] [Finite J] {f : RationalFeed I}
    {g : RationalFeed J} (σ : I ≃ J) (h : ∀ a b, g.ε (σ a) (σ b) = f.ε a b) (k : I) (x : I → P) :
    mutateAPoint g (σ k) (x ∘ σ.symm) = mutateAPoint f k x ∘ σ.symm := by
  funext l
  obtain ⟨l, rfl⟩ := σ.surjective l
  have e : ∀ s : ℤ, ∏ᶠ j, (x ∘ σ.symm) j ^ (s * g.ε (σ k) j).toNat =
      ∏ᶠ j, x j ^ (s * f.ε k j).toNat := fun s =>
    (finprod_comp_equiv σ).symm.trans (finprod_congr fun j => by simp [h])
  have e1 := e 1
  have e2 := e (-1)
  simp only [one_mul, neg_mul] at e1 e2
  rcases eq_or_ne l k with rfl | hl
  · simp only [mutateAPoint, Function.update_self, Function.comp_apply, Equiv.symm_apply_apply]
    rw [← e1, ← e2]
    rfl
  · simp [mutateAPoint, Function.update_of_ne, hl]

/-- A bijection that carries one matrix to another carries the monomial maps to each other. -/
theorem monomialPoint_comp_symm {I J : Type*} [Finite I] [Finite J] {f : RationalFeed I}
    {g : RationalFeed J} (σ : I ≃ J) (h : ∀ a b, g.ε (σ a) (σ b) = f.ε a b) (x : I → P) :
    monomialPoint g (x ∘ σ.symm) = monomialPoint f x ∘ σ.symm := by
  funext l
  obtain ⟨l, rfl⟩ := σ.surjective l
  exact (finprod_comp_equiv σ).symm.trans (finprod_congr fun j => by simp [h])

/-- **The map `p` of the feed tori commutes with the cluster transformations.** -/
theorem monomialPoint_mapA (w : (Paths.of IndexedFeed.{u}).obj f ⟶ (Paths.of IndexedFeed.{u}).obj g)
    (a : f.1 → P) : monomialPoint g.2 (mapA P w a) = mapX P w (monomialPoint f.2 a) := by
  refine transformation_induction
    (M := fun f g w => ∀ a : f.1 → P,
      monomialPoint g.2 (mapA P w a) = mapX P w (monomialPoint f.2 a))
    (fun f a => ?_) (fun w σ hσ ih a => ?_) (fun w k μ hμ ih a => ?_) w a
  · rw [mapA_id, mapX_id]
  · rw [mapA_comp, mapX_comp, ← ih]
    exact monomialPoint_comp_symm σ hσ.1 _
  · rw [mapA_comp, mapX_comp, ← ih]
    exact (monomialPoint_comp_symm μ hμ.exchange_eq _).trans
      (congrArg (· ∘ μ.symm) (monomialPoint_mutation _ k _))

end Checks.FeedTori
