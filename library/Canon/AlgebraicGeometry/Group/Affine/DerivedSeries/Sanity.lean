/-
Tests of the commutator subgroup, the derived series and solvability of affine algebraic groups.
-/
import Canon.AlgebraicGeometry.Group.Affine.DerivedSeries
import Canon.Lemmas.AlgebraicGroup.BorelCommutator
import Canon.Lemmas.AlgebraicGroup.DerivedSeries
import Canon.Lemmas.AlgebraicGroup.MuTwo
import Canon.Models.GeneralLinearCorep
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Tests of the commutator subgroup, the derived series and solvability

* The scheme-theoretic image: a closed subgroup contains the commutators of all points exactly
  when it contains the commutator of the two universal points over `O(H) ⊗ O(H)`, that is, when
  its ideal lies in the kernel of the map of coordinate rings of the commutator morphism.
* Properties: the commutator subgroup is normal and unique, its points contain the commutator
  subgroup of the group of points, and it is trivial exactly for commutative groups; the terms
  of a derived series decrease, each is normal in the one before, and they are closed subgroups
  and algebraic groups; the derived series is unique, so that solvability does not depend on
  its choice; the groups of points of a solvable group, over algebraically closed fields for
  instance, are solvable.
* Examples: the additive group `𝔾_a` with derived series `𝔾_a ▷ 1 ▷ 1 ▷ ⋯`; the group `B` of
  invertible upper triangular `2 × 2` matrices with `[B, B] = 𝔾_a` and derived series
  `B ▷ 𝔾_a ▷ 1 ▷ ⋯`; both are solvable.
* Non-examples: `𝔾_a` and `B` are not their own commutator subgroups; the lower central series
  `B ▷ 𝔾_a ▷ 𝔾_a ▷ ⋯` is not the derived series of `B`; `μ_2` over `𝔽_2`, which is not smooth,
  and `GL_5`, whose points contain the symmetric group on five letters, are not solvable.
-/

namespace AlgebraicGeometry.AffineGroupScheme.DerivedSeriesSanity

open CategoryTheory TensorProduct AlgebraicGeometry.FunctorOfPoints
open AlgebraicGeometry.AffineGroupScheme.TrivialGroupScheme AlgebraicGroup

universe u

section Image

variable {K : Type u} [Field K] {H : CommAlgCat.{u} K ⥤ GrpCat.{u}} {A : CommAlgCat.{u} K}

/-- The commutator `p₁ p₂ p₁⁻¹ p₂⁻¹` of the two universal points of `H` over `A ⊗ A`, for an
algebra `A` that corepresents `H`: the images of the universal point of `H` under the two maps
`A → A ⊗ A`. Its algebra map `A → A ⊗ A` is the map of coordinate rings of the commutator
morphism `H × H → H`. -/
noncomputable def universalCommutator (e : (H ⋙ forget GrpCat).CorepresentableBy A) :
    H.obj (CommAlgCat.of K (A ⊗[K] A)) :=
  (H.map (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft)).hom (e.homEquiv (𝟙 A)) *
    (H.map (CommAlgCat.ofHom Algebra.TensorProduct.includeRight)).hom (e.homEquiv (𝟙 A)) *
    ((H.map (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft)).hom (e.homEquiv (𝟙 A)))⁻¹ *
    ((H.map (CommAlgCat.ofHom Algebra.TensorProduct.includeRight)).hom (e.homEquiv (𝟙 A)))⁻¹

/-- Every commutator of two points of `H` is a specialisation of the universal commutator. -/
theorem exists_map_universalCommutator (e : (H ⋙ forget GrpCat).CorepresentableBy A)
    {R : CommAlgCat.{u} K} (g h : H.obj R) :
    ∃ φ : CommAlgCat.of K (A ⊗[K] A) ⟶ R,
      (H.map φ).hom (universalCommutator e) = g * h * g⁻¹ * h⁻¹ := by
  have hg : (H.map (e.homEquiv.symm g)).hom (e.homEquiv (𝟙 A)) = g :=
    (e.homEquiv_eq (e.homEquiv.symm g)).symm.trans (e.homEquiv.apply_symm_apply g)
  have hh : (H.map (e.homEquiv.symm h)).hom (e.homEquiv (𝟙 A)) = h :=
    (e.homEquiv_eq (e.homEquiv.symm h)).symm.trans (e.homEquiv.apply_symm_apply h)
  refine ⟨CommAlgCat.ofHom (Algebra.TensorProduct.productMap (e.homEquiv.symm g).hom
    (e.homEquiv.symm h).hom), ?_⟩
  have e1 : CommAlgCat.ofHom Algebra.TensorProduct.includeLeft ≫
      CommAlgCat.ofHom (Algebra.TensorProduct.productMap (e.homEquiv.symm g).hom
        (e.homEquiv.symm h).hom) = e.homEquiv.symm g :=
    CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_left _ _)
  have e2 : CommAlgCat.ofHom Algebra.TensorProduct.includeRight ≫
      CommAlgCat.ofHom (Algebra.TensorProduct.productMap (e.homEquiv.symm g).hom
        (e.homEquiv.symm h).hom) = e.homEquiv.symm h :=
    CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_right _ _)
  have k1 : (H.map (CommAlgCat.ofHom (Algebra.TensorProduct.productMap (e.homEquiv.symm g).hom
      (e.homEquiv.symm h).hom))).hom
      ((H.map (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft)).hom (e.homEquiv (𝟙 A))) =
      g := by
    refine Eq.trans ?_ hg
    exact congrArg (fun f => f.hom (e.homEquiv (𝟙 A)))
      ((H.map_comp _ _).symm.trans (congrArg H.map e1))
  have k2 : (H.map (CommAlgCat.ofHom (Algebra.TensorProduct.productMap (e.homEquiv.symm g).hom
      (e.homEquiv.symm h).hom))).hom
      ((H.map (CommAlgCat.ofHom Algebra.TensorProduct.includeRight)).hom (e.homEquiv (𝟙 A))) =
      h := by
    refine Eq.trans ?_ hh
    exact congrArg (fun f => f.hom (e.homEquiv (𝟙 A)))
      ((H.map_comp _ _).symm.trans (congrArg H.map e2))
  rw [universalCommutator, map_mul, map_mul, map_mul, map_inv, map_inv, k1, k2]

variable {D : CommAlgCat.{u} K ⥤ GrpCat.{u}}

/-- The commutators of all points of `H` are points of `D` exactly when the universal
commutator is: the commutator morphism `H × H → H` factors through `D`. -/
theorem forall_commutator_mem_range_iff (e : (H ⋙ forget GrpCat).CorepresentableBy A)
    (ι : D ⟶ H) :
    (∀ (R : CommAlgCat.{u} K) (g h : H.obj R), g * h * g⁻¹ * h⁻¹ ∈ (ι.app R).hom.range) ↔
      universalCommutator e ∈ (ι.app (CommAlgCat.of K (A ⊗[K] A))).hom.range := by
  constructor
  · intro h
    exact h _ _ _
  · intro hu R g h
    obtain ⟨φ, hφ⟩ := exists_map_universalCommutator e g h
    rw [← hφ]
    exact map_mem_range φ hu

/-- A closed subgroup `D` of `H` contains the commutators of all points of `H` exactly when its
ideal, the kernel of `O(H) → O(D)`, lies in the kernel of the map `O(H) → O(H) ⊗ O(H)` of
coordinate rings of the commutator morphism: when `D` contains the scheme-theoretic image of
the commutator morphism, the closed subscheme cut out by that kernel. -/
theorem forall_commutator_mem_range_iff_ker_le [(D ⋙ forget GrpCat).IsCorepresentable]
    [(H ⋙ forget GrpCat).IsCorepresentable] {ι : D ⟶ H} (hι : IsClosedEmbedding ι) :
    (∀ (R : CommAlgCat.{u} K) (g h : H.obj R), g * h * g⁻¹ * h⁻¹ ∈ (ι.app R).hom.range) ↔
      RingHom.ker (comorphism (Functor.whiskerRight ι (forget GrpCat))).hom ≤
        RingHom.ker ((H ⋙ forget GrpCat).corepresentableBy.homEquiv.symm
          (universalCommutator (H ⋙ forget GrpCat).corepresentableBy)).hom := by
  rw [forall_commutator_mem_range_iff (H ⋙ forget GrpCat).corepresentableBy, hι.mem_range_iff]

end Image

section CommutatorSubgroup

variable {K : Type u} [Field K] {D D' H : CommAlgCat.{u} K ⥤ GrpCat.{u}}
  [(D ⋙ forget GrpCat).IsCorepresentable] [(D' ⋙ forget GrpCat).IsCorepresentable]
  [(H ⋙ forget GrpCat).IsCorepresentable]

/-- The commutator subgroup is a normal subgroup: its points over every algebra `R` form a
normal subgroup of `H(R)`. -/
theorem normal_range_of_isCommutatorSubgroup {ι : D ⟶ H} (h : IsCommutatorSubgroup ι)
    (R : CommAlgCat.{u} K) : (ι.app R).hom.range.Normal :=
  h.normal R

/-- The points of `[H, H]` over `R` contain the commutator subgroup of the abstract group
`H(R)`. -/
theorem commutator_le_range_of_isCommutatorSubgroup {ι : D ⟶ H} (h : IsCommutatorSubgroup ι)
    (R : CommAlgCat.{u} K) : commutator (H.obj R) ≤ (ι.app R).hom.range :=
  h.commutator_le R

/-- The commutator subgroup is unique: two commutator subgroups of `H` have the same points over
every algebra. -/
theorem range_eq_of_isCommutatorSubgroup {ι : D ⟶ H} {ι' : D' ⟶ H}
    (h : IsCommutatorSubgroup ι) (h' : IsCommutatorSubgroup ι') (R : CommAlgCat.{u} K) :
    (ι.app R).hom.range = (ι'.app R).hom.range :=
  h.range_eq h' R

/-- The commutator subgroup of `H` is trivial exactly when `H` is commutative. -/
theorem isCommutatorSubgroup_unitHom_iff :
    IsCommutatorSubgroup (unitHom K H) ↔
      ∀ (R : CommAlgCat.{u} K) (g h : H.obj R), g * h = h * g := by
  refine ⟨fun hu R g h => ?_, isCommutatorSubgroup_unitHom⟩
  have hmem := hu.2.1 R g h
  rw [show ((unitHom K H).app R).hom.range = ⊥ from MonoidHom.range_one, Subgroup.mem_bot,
    mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at hmem
  exact hmem

/-- A group that is its own commutator subgroup and is commutative has only trivial groups of
points. -/
theorem subsingleton_of_isCommutatorSubgroup_id (h : IsCommutatorSubgroup (𝟙 H))
    (hc : ∀ (R : CommAlgCat.{u} K) (g h : H.obj R), g * h = h * g) (R : CommAlgCat.{u} K) :
    Subsingleton (H.obj R) := by
  have e := h.range_eq (isCommutatorSubgroup_unitHom hc) R
  rw [show ((unitHom K H).app R).hom.range = ⊥ from MonoidHom.range_one] at e
  refine ⟨fun x y => ?_⟩
  have hx : x ∈ ((𝟙 H : H ⟶ H).app R).hom.range := ⟨x, rfl⟩
  have hy : y ∈ ((𝟙 H : H ⟶ H).app R).hom.range := ⟨y, rfl⟩
  rw [e, Subgroup.mem_bot] at hx hy
  rw [hx, hy]

end CommutatorSubgroup

section DerivedSeries

variable {K : Type u} [Field K] {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
  [(G ⋙ forget GrpCat).IsCorepresentable] {H : ℕ → CommAlgCat.{u} K ⥤ GrpCat.{u}}
  [∀ n, (H n ⋙ forget GrpCat).IsCorepresentable] {i : ∀ n, H n ⟶ G}

/-- The terms of a derived series decrease: the points of `G_{n+1}` are points of `G_n`. -/
theorem range_succ_le_of_isDerivedSeries (h : IsDerivedSeries i) (n : ℕ)
    (R : CommAlgCat.{u} K) : ((i (n + 1)).app R).hom.range ≤ ((i n).app R).hom.range := by
  obtain ⟨j, -, hji⟩ := h.2.2 n
  rw [← hji, NatTrans.comp_app, GrpCat.hom_comp, MonoidHom.range_comp]
  exact Subgroup.map_le_range _ _

/-- Each term of a derived series is normal in the one before: over every algebra, the points
of `G_{n+1}` form a normal subgroup of the group of points of `G_n`. -/
theorem normal_subgroupOf_of_isDerivedSeries (h : IsDerivedSeries i) (n : ℕ)
    (R : CommAlgCat.{u} K) :
    (((i (n + 1)).app R).hom.range.subgroupOf ((i n).app R).hom.range).Normal := by
  obtain ⟨j, hj, hji⟩ := h.2.2 n
  have hn := hj.normal R
  refine ⟨fun x hx g => ?_⟩
  obtain ⟨y, hy⟩ := g.2
  rw [Subgroup.mem_subgroupOf] at hx ⊢
  rw [← hji, NatTrans.comp_app, GrpCat.hom_comp, MonoidHom.range_comp] at hx ⊢
  obtain ⟨z, hz, hzx⟩ := hx
  refine ⟨y * z * y⁻¹, hn.conj_mem z hz y, ?_⟩
  rw [map_mul, map_mul, map_inv, hzx]
  change _ = (g : G.obj R) * (x : G.obj R) * (g : G.obj R)⁻¹
  rw [← hy]

/-- The points over `R` of the `n`-th term of the derived series of `G` contain the `n`-th term
of the derived series of the abstract group `G(R)`. -/
theorem derivedSeries_le_range_of_isDerivedSeries (h : IsDerivedSeries i) (n : ℕ)
    (R : CommAlgCat.{u} K) : derivedSeries (G.obj R) n ≤ ((i n).app R).hom.range :=
  h.derivedSeries_le_range n R

/-- The terms of a derived series are algebraic subgroups of the group: each morphism to the
group is a closed embedding. -/
theorem isClosedEmbedding_of_isDerivedSeries (h : IsDerivedSeries i) (n : ℕ) :
    IsClosedEmbedding (i n) :=
  h.isClosedEmbedding n

/-- The terms of a derived series are affine algebraic groups: their coordinate rings are
finitely generated algebras. -/
theorem isAlgebraicGroup_of_isDerivedSeries (h : IsDerivedSeries i) (n : ℕ) :
    IsAlgebraicGroup (H n) :=
  (h.isClosedEmbedding n).isAlgebraicGroup h.1.1

/-- The derived series of a group is unique: the terms of two derived series have the same
points in the group, over every algebra. -/
theorem range_eq_of_isDerivedSeries {H' : ℕ → CommAlgCat.{u} K ⥤ GrpCat.{u}}
    [∀ n, (H' n ⋙ forget GrpCat).IsCorepresentable] {i' : ∀ n, H' n ⟶ G}
    (h : IsDerivedSeries i) (h' : IsDerivedSeries i') (n : ℕ) (R : CommAlgCat.{u} K) :
    ((i n).app R).hom.range = ((i' n).app R).hom.range :=
  h.range_eq h' n R

/-- A solvable affine group scheme is a smooth affine algebraic group. -/
theorem isSmooth_of_isSolvable (h : IsSolvable G) : IsSmooth G :=
  h.isSmooth

/-- Solvability does not depend on the choice of a derived series: every derived series of a
solvable group has a trivial term. -/
theorem exists_range_eq_bot_of_isSolvable (hG : IsSolvable G) (h : IsDerivedSeries i) :
    ∃ n, ∀ R : CommAlgCat.{u} K, ((i n).app R).hom.range = ⊥ := by
  obtain ⟨-, H', _, i', hi', n, hn⟩ := hG
  exact ⟨n, fun R => (h.range_eq hi' n R).trans (hn R)⟩

/-- The groups of points of a solvable affine group scheme over the algebraically closed fields
that contain the base field are solvable abstract groups. -/
theorem isSolvable_points_of_isSolvable (h : IsSolvable G) (F : Type u) [Field F] [Algebra K F]
    [IsAlgClosed F] : Group.IsSolvable (G.obj (CommAlgCat.of K F)) :=
  h.isSolvable_points _

end DerivedSeries

section Examples

variable (K : Type) [Field K]

/-- The commutator subgroup of the additive group is trivial: `[𝔾_a, 𝔾_a] = 1`. -/
theorem isCommutatorSubgroup_unitHom_additiveGroup :
    IsCommutatorSubgroup (unitHom K (Ga.functor K)) :=
  isCommutatorSubgroup_unitHom fun R g h => mul_comm (G := Multiplicative R) g h

/-- The additive group is not its own commutator subgroup. -/
theorem not_isCommutatorSubgroup_id_additiveGroup :
    ¬ IsCommutatorSubgroup (𝟙 (Ga.functor K)) := fun h => by
  have hs := subsingleton_of_isCommutatorSubgroup_id h
    (fun R g h => mul_comm (G := Multiplicative R) g h) (CommAlgCat.of K K)
  have h01 : Multiplicative.ofAdd (1 : K) = Multiplicative.ofAdd (0 : K) := hs.elim _ _
  exact one_ne_zero (Multiplicative.ofAdd.injective h01)

/-- The commutator subgroup of the group `B` of invertible upper triangular `2 × 2` matrices is
the additive group of the matrices `(1 x; 0 1)`: `[B, B] = 𝔾_a`. -/
theorem isCommutatorSubgroup_shearHom : IsCommutatorSubgroup (Borel.shearHom K) :=
  ⟨Borel.isClosedEmbedding_shearHom K, fun _ g h => Borel.commutator_mem_range_shear g h,
    fun _ _ ι' h₁ h₂ R => Borel.range_shearHom_le K ι' h₁ h₂ R⟩

/-- The commutator subgroup of `B` is not trivial: `B` is not commutative. -/
theorem not_isCommutatorSubgroup_unitHom_borel :
    ¬ IsCommutatorSubgroup (unitHom K (Borel.functor K)) := fun h => by
  obtain ⟨g, k, hgk⟩ := Borel.exists_commutator_ne_one K
  have hmem := h.2.1 (CommAlgCat.of K (RatFunc K)) g k
  rw [show ((unitHom K (Borel.functor K)).app (CommAlgCat.of K (RatFunc K))).hom.range = ⊥ from
    MonoidHom.range_one, Subgroup.mem_bot] at hmem
  exact hgk hmem

/-- The group `B` is not its own commutator subgroup: the diagonal matrix `(1 + T 0; 0 1)` over
the rational functions is not a matrix `(1 x; 0 1)`. -/
theorem not_isCommutatorSubgroup_id_borel : ¬ IsCommutatorSubgroup (𝟙 (Borel.functor K)) :=
  fun h => by
  have e := h.range_eq (isCommutatorSubgroup_shearHom K) (CommAlgCat.of K (RatFunc K))
  have hmem : Borel.diag (RatFunc K) (Units.mk0 _ (Borel.one_add_X_ne_zero K)) ∈
      ((𝟙 (Borel.functor K) : Borel.functor K ⟶ Borel.functor K).app
        (CommAlgCat.of K (RatFunc K))).hom.range := ⟨_, rfl⟩
  rw [e] at hmem
  exact Borel.diag_notMem_range_shear K hmem

/-- The derived series of the additive group is `𝔾_a ▷ 1 ▷ 1 ▷ ⋯`. -/
theorem isDerivedSeries_unitSeriesHom_additiveGroup :
    IsDerivedSeries (unitSeriesHom K (Ga.functor K)) :=
  isDerivedSeries_unitSeriesHom (Ga.isSmooth_functor K)
    fun R g h => mul_comm (G := Multiplicative R) g h

/-- The derived series of the group `B` of invertible upper triangular `2 × 2` matrices is
`B ▷ 𝔾_a ▷ 1 ▷ 1 ▷ ⋯`. -/
theorem isDerivedSeries_seriesHom : IsDerivedSeries (Borel.seriesHom K) :=
  ⟨Borel.isSmooth_functor K, inferInstanceAs (IsIso (𝟙 (Borel.functor K))), fun
    | 0 => ⟨Borel.shearHom K, isCommutatorSubgroup_shearHom K, Category.comp_id _⟩
    | 1 => ⟨unitHom K (Ga.functor K), isCommutatorSubgroup_unitHom_additiveGroup K,
        NatTrans.ext (funext fun _ => GrpCat.hom_ext (MonoidHom.ext fun _ => map_one _))⟩
    | _ + 2 => ⟨𝟙 _, isCommutatorSubgroup_id fun _ => inferInstanceAs (Subsingleton PUnit),
        Category.id_comp _⟩⟩

/-- The lower central series `B ▷ 𝔾_a ▷ 𝔾_a ▷ ⋯` of `B` is not its derived series: the
commutator subgroup of `𝔾_a` is trivial. -/
theorem not_isDerivedSeries_centralSeriesHom : ¬ IsDerivedSeries (Borel.centralSeriesHom K) :=
  fun h => by
  have key : ∀ j : Ga.functor K ⟶ Ga.functor K, IsCommutatorSubgroup j →
      j ≫ Borel.shearHom K = Borel.shearHom K → False := by
    intro j hj hji
    have e : (j.app (CommAlgCat.of K K)).hom.range = ⊥ :=
      (hj.range_eq (isCommutatorSubgroup_unitHom_additiveGroup K) (CommAlgCat.of K K)).trans
        MonoidHom.range_one
    refine Borel.range_shearHom_ne_bot K ?_
    rw [← hji, NatTrans.comp_app, GrpCat.hom_comp, MonoidHom.range_comp, e, Subgroup.map_bot]
  obtain ⟨j, hj, hji⟩ := h.2.2 1
  exact key j hj hji

/-- The constant series `𝔾_a, 𝔾_a, …` is not the derived series of the additive group. -/
theorem not_isDerivedSeries_id_additiveGroup :
    ¬ IsDerivedSeries (H := fun _ => Ga.functor K) (fun _ => 𝟙 (Ga.functor K)) := fun h => by
  obtain ⟨j, hj, hji⟩ := h.2.2 0
  have hj' : j = 𝟙 (Ga.functor K) := (Category.comp_id j).symm.trans hji
  exact not_isCommutatorSubgroup_id_additiveGroup K (hj' ▸ hj)

/-- The constant series `1, 1, …` is not the derived series of the additive group: its first
term is not the whole group. -/
theorem not_isDerivedSeries_unitHom_additiveGroup :
    ¬ IsDerivedSeries (H := fun _ => trivialGroup K) (fun _ => unitHom K (Ga.functor K)) :=
  fun h => by
  have := h.2.1
  have hs : Function.Surjective ((unitHom K (Ga.functor K)).app (CommAlgCat.of K K)).hom :=
    (ConcreteCategory.bijective_of_isIso ((unitHom K (Ga.functor K)).app (CommAlgCat.of K K))).2
  obtain ⟨x, hx⟩ := hs (show Multiplicative K from Multiplicative.ofAdd 1)
  have h1 : (1 : Multiplicative K) = Multiplicative.ofAdd 1 := (map_one _).symm.trans hx
  exact one_ne_zero (Multiplicative.ofAdd.injective h1.symm)

/-- The additive group is solvable. -/
theorem isSolvable_additiveGroup : IsSolvable (Ga.functor K) :=
  isSolvable_of_comm (Ga.isSmooth_functor K)
    fun R g h => mul_comm (G := Multiplicative R) g h

/-- The trivial group is solvable. -/
theorem isSolvable_trivialGroup : IsSolvable (trivialGroup K) :=
  isSolvable_of_comm (isSmooth_trivialGroup K) fun _ _ _ => Subsingleton.elim (α := PUnit) _ _

/-- The group `B` of invertible upper triangular `2 × 2` matrices is solvable: the third term
of its derived series `B ▷ 𝔾_a ▷ 1` is trivial. -/
theorem isSolvable_borel : IsSolvable (Borel.functor K) :=
  ⟨Borel.isSmooth_functor K, Borel.series K, inferInstance, Borel.seriesHom K,
    isDerivedSeries_seriesHom K, 2, fun _ => MonoidHom.range_one⟩

/-- The second term of the derived series of `B` is not trivial. -/
theorem range_seriesHom_one_ne_bot :
    ((Borel.seriesHom K 1).app (CommAlgCat.of K K)).hom.range ≠ ⊥ :=
  Borel.range_shearHom_ne_bot K

/-- The second term of every derived series of `B` is not trivial: `B` is not commutative. -/
theorem range_one_ne_bot_of_isDerivedSeries_borel {H : ℕ → CommAlgCat.{0} K ⥤ GrpCat.{0}}
    [∀ n, (H n ⋙ forget GrpCat).IsCorepresentable] {i : ∀ n, H n ⟶ Borel.functor K}
    (h : IsDerivedSeries i) : ((i 1).app (CommAlgCat.of K K)).hom.range ≠ ⊥ := by
  rw [h.range_eq (isDerivedSeries_seriesHom K) 1]
  exact range_seriesHom_one_ne_bot K

/-- The series `B ▷ 1 ▷ 1 ▷ ⋯` is not the derived series of `B`: the group `B` is not
commutative, and the trivial subgroup does not contain its commutators. -/
theorem not_isDerivedSeries_unitSeriesHom_borel :
    ¬ IsDerivedSeries (unitSeriesHom K (Borel.functor K)) :=
  fun h => range_one_ne_bot_of_isDerivedSeries_borel K h MonoidHom.range_one

/-- The series `μ_2 ▷ 1 ▷ 1 ▷ ⋯` of the commutative group `μ_2` of square roots of unity over
`𝔽_2` is not a derived series in this sense: `μ_2` is not smooth. -/
theorem not_isDerivedSeries_unitSeriesHom_muTwo :
    ¬ IsDerivedSeries (unitSeriesHom (ZMod 2) SmoothAdditiveExample.muTwo) :=
  fun h => SmoothAdditiveExample.not_isSmooth_muTwo h.1

/-- The group `μ_2` of square roots of unity over `𝔽_2` is not solvable in this sense: it is
commutative but not smooth. -/
theorem not_isSolvable_muTwo : ¬ IsSolvable SmoothAdditiveExample.muTwo :=
  fun h => SmoothAdditiveExample.not_isSmooth_muTwo h.isSmooth

/-- The general linear group `GL_5` is not solvable: its group of points over the base field
contains the permutation matrices, a copy of the symmetric group on five letters. -/
theorem not_isSolvable_generalLinearGroup :
    ¬ IsSolvable (Module.generalLinearGroupFunctor K (Fin 5 → K)) := fun h => by
  have hs := h.isSolvable_points (CommAlgCat.of K K)
  let f : Equiv.Perm (Fin 5) →* (Module.End K (K ⊗[K] (Fin 5 → K)))ˣ :=
    (GeneralLinearCorep.glMatEquiv K 5 K).symm.toMonoidHom.comp
      (Matrix.permMatrixHom (R := K) (n := Fin 5)).toHomUnits
  have hf : Function.Injective f := by
    refine (GeneralLinearCorep.glMatEquiv K 5 K).symm.injective.comp fun σ τ hστ => ?_
    have h1 : (σ⁻¹).permMatrix K = (τ⁻¹).permMatrix K := congrArg Units.val hστ
    have h2 : (σ⁻¹).toPEquiv = (τ⁻¹).toPEquiv := PEquiv.toMatrix_injective h1
    refine inv_injective (Equiv.ext fun x => Option.some_injective _ ?_)
    rw [← Equiv.toPEquiv_apply, ← Equiv.toPEquiv_apply, h2]
  have : Group.IsSolvable (Equiv.Perm (Fin 5)) :=
    @Group.isSolvable_of_isSolvable_injective _ _ _ _ f hf hs
  exact Equiv.Perm.not_isSolvable_fin_5 this

end Examples

end AlgebraicGeometry.AffineGroupScheme.DerivedSeriesSanity
