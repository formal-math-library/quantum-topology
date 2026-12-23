import Canon.AlgebraicTopology.EllipticCohomology.Equivariant.AbelianIsotropy
import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.Algebra.Module.PUnit
import Mathlib.Data.Fintype.Perm
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.GroupTheory.GroupAction.Quotient

universe w u

open scoped Manifold ContDiff Topology

namespace EllipticCohomologyAbelianIsotropySanity

/-- `S₃ = Perm (Fin 3)` as a type carrying the discrete topology. -/
def S3 : Type := Equiv.Perm (Fin 3)

instance : Group S3 := inferInstanceAs (Group (Equiv.Perm (Fin 3)))
instance : TopologicalSpace S3 := ⊥
instance : DiscreteTopology S3 := ⟨rfl⟩
instance : Finite S3 := inferInstanceAs (Finite (Equiv.Perm (Fin 3)))
instance : ChartedSpace (EuclideanSpace ℝ (Fin 0)) S3 := ChartedSpace.ofDiscreteTopology

/-- Discrete `S₃` is an analytic Lie group on the `0`-dimensional model. -/
instance : LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) ω S3 where
  toIsManifold := IsManifold.of_discreteTopology _
  contMDiff_mul := contMDiff_of_discreteTopology
  contMDiff_inv := contMDiff_of_discreteTopology

/-- Any monoid acts continuously on the point. -/
instance instContinuousSMulPUnit (M : Type*) [Monoid M] [TopologicalSpace M] :
    ContinuousSMul M PUnit.{w + 1} :=
  ⟨continuous_of_const fun _ _ => Subsingleton.elim _ _⟩

/-- `S₃` is not abelian: `(0 1)(1 2) ≠ (1 2)(0 1)`. -/
lemma not_isMulCommutative_top : ¬ IsMulCommutative (⊤ : Subgroup S3) := fun h => by
  have := congrArg Subtype.val (isMulCommutative_iff.1 h
    ⟨(Equiv.swap 0 1 : Equiv.Perm (Fin 3)), Subgroup.mem_top _⟩
    ⟨(Equiv.swap 1 2 : Equiv.Perm (Fin 3)), Subgroup.mem_top _⟩)
  change (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) =
    Equiv.swap 1 2 * Equiv.swap 0 1 at this
  exact absurd this (by decide)

/-- Every homotopy group of a subsingleton space is trivial. -/
lemma subsingleton_pi (Y : Type*) [TopologicalSpace Y] [Subsingleton Y] (n : ℕ) (y : Y) :
    Subsingleton (π_ n Y y) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun f g => by
    have : f = g := Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _)
    subst this
    rfl⟩

/-- The point, with the trivial action, is `E^ab S¹`: every subgroup of `S¹` is abelian and every
fixed-point set of the point is the point.
Catalogue: ht-con-e-ab-g-the-classifying-space-for-abelian-isotropy. -/
theorem punit_isClassifyingSpaceAbelianIsotropy_circle :
    MulAction.IsClassifyingSpaceAbelianIsotropy (EuclideanSpace ℝ (Fin 1)) Circle PUnit.{1} := by
  intro H _
  have : Subsingleton (MulAction.fixedPoints H PUnit.{1}) :=
    ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  exact ⟨fun _ => ⟨⟨⟨PUnit.unit, MulAction.mem_fixedPoints.2 fun _ => Subsingleton.elim _ _⟩⟩,
    fun n x => subsingleton_pi _ n x⟩, fun h => (h inferInstance).elim⟩

/-- The empty `G`-space is never `E^ab G` (`G` a compact Lie group with closed points): its
fixed points for the abelian subgroup `⊥` are empty, not weakly contractible.
Catalogue: ht-con-e-ab-g-the-classifying-space-for-abelian-isotropy. -/
theorem not_isClassifyingSpaceAbelianIsotropy_of_isEmpty (V : Type u) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (G : Type u) [Group G] [TopologicalSpace G]
    [ChartedSpace V G] [LieGroup 𝓘(ℝ, V) ω G] [CompactSpace G] [T1Space G] (X : Type w)
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [IsEmpty X] :
    ¬ MulAction.IsClassifyingSpaceAbelianIsotropy V G X := fun h => by
  have hc : IsMulCommutative (⊥ : Subgroup G) := isMulCommutative_iff.2 fun a b => by
    obtain rfl : a = b := Subtype.ext ((Subgroup.mem_bot.1 a.2).trans (Subgroup.mem_bot.1 b.2).symm)
    rfl
  obtain ⟨⟨x, _⟩⟩ := ((h ⊥ (by rw [Subgroup.coe_bot]; exact isClosed_singleton)).1 hc).1
  exact isEmptyElim x

/-- The point is not `E^ab S₃`: its `S₃`-fixed points are the point, but `S₃` is nonabelian.
Catalogue: ht-con-e-ab-g-the-classifying-space-for-abelian-isotropy. -/
theorem punit_not_isClassifyingSpaceAbelianIsotropy_s3 :
    ¬ MulAction.IsClassifyingSpaceAbelianIsotropy (EuclideanSpace ℝ (Fin 0)) S3 PUnit.{1} :=
  fun h => ((h ⊤ (isClosed_discrete _)).2 not_isMulCommutative_top).false
    ⟨PUnit.unit, MulAction.mem_fixedPoints.2 fun _ => Subsingleton.elim _ _⟩

/-- `E^ab S¹` exists: the point, bundled.
Catalogue: ht-con-e-ab-g-the-classifying-space-for-abelian-isotropy. -/
theorem nonempty_classifyingSpaceAbelianIsotropy_circle :
    Nonempty (ClassifyingSpaceAbelianIsotropy.{0} (EuclideanSpace ℝ (Fin 1)) Circle) :=
  ⟨{ carrier := PUnit.{1}, isClassifying := punit_isClassifyingSpaceAbelianIsotropy_circle }⟩

/-- No `E^ab S₃` has an `S₃`-fixed point.
Catalogue: ht-con-e-ab-g-the-classifying-space-for-abelian-isotropy. -/
theorem isEmpty_fixedPoints_s3
    (E : ClassifyingSpaceAbelianIsotropy.{w} (EuclideanSpace ℝ (Fin 0)) S3) :
    IsEmpty (MulAction.fixedPoints S3 E) :=
  ⟨fun x => ((E.isClassifying ⊤ (isClosed_discrete _)).2 not_isMulCommutative_top).false
    ⟨x.1, MulAction.mem_fixedPoints.2 fun h => MulAction.mem_fixedPoints.1 x.2 h⟩⟩

/-- Every `E^ab G` is nonempty (`G` a compact Lie group with closed points).
Catalogue: ht-con-e-ab-g-the-classifying-space-for-abelian-isotropy. -/
theorem nonempty_of_classifyingSpaceAbelianIsotropy (V : Type u) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (G : Type u) [Group G] [TopologicalSpace G]
    [ChartedSpace V G] [LieGroup 𝓘(ℝ, V) ω G] [CompactSpace G] [T1Space G]
    (E : ClassifyingSpaceAbelianIsotropy.{w} V G) : Nonempty E := by
  by_contra hE
  rw [not_nonempty_iff] at hE
  exact not_isClassifyingSpaceAbelianIsotropy_of_isEmpty V G E E.isClassifying

/-- The abelian subgroups of `G`. -/
def AbelianSubgroup (G : Type u) [Group G] : Type u := {A : Subgroup G // IsMulCommutative A}

/-- The `G`-set `⊔_{A abelian} G/A` of cosets of abelian subgroups. -/
def AbelianCosets (G : Type u) [Group G] : Type u :=
  Σ A : AbelianSubgroup G, G ⧸ (A.1 : Subgroup G)

instance (G : Type u) [Group G] : MulAction G (AbelianCosets G) :=
  inferInstanceAs (MulAction G (Σ A : AbelianSubgroup G, G ⧸ (A.1 : Subgroup G)))

/-- The indiscrete topology on `⊔_{A abelian} G/A`. -/
instance (G : Type u) [Group G] : TopologicalSpace (AbelianCosets G) := ⊤

instance (G : Type u) [Group G] [TopologicalSpace G] : ContinuousSMul G (AbelianCosets G) :=
  ⟨continuous_top⟩

/-- Every map into a subspace of the indiscrete `⊔_{A abelian} G/A` is continuous. -/
lemma continuous_into_abelianCosets (G : Type u) [Group G] {Z : Type*} [TopologicalSpace Z]
    (s : Set (AbelianCosets G)) (f : Z → s) : Continuous f :=
  continuous_induced_rng.2 continuous_top

/-- Every homotopy group of a subspace of `⊔_{A abelian} G/A` is trivial. -/
lemma subsingleton_pi_abelianCosets (G : Type u) [Group G] (s : Set (AbelianCosets G)) (n : ℕ)
    (y : s) : Subsingleton (π_ n s y) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun f g => Quotient.sound
    ⟨{ toFun := fun p => if (p.1 : ℝ) = 0 then f.1 p.2 else g.1 p.2
       continuous_toFun := continuous_into_abelianCosets G s _
       map_zero_left := fun x => by simp
       map_one_left := fun x => by simp
       prop' := fun t x hx => by
         change (if (t : ℝ) = 0 then f.1 x else g.1 x) = f.1 x
         split_ifs
         · rfl
         · rw [f.2 x hx, g.2 x hx] }⟩⟩

/-- The fixed points of an abelian subgroup `H` contain the coset `1·H ∈ G/H`. -/
lemma nonempty_fixedPoints_abelianCosets (G : Type u) [Group G] (H : Subgroup G)
    (hH : IsMulCommutative H) : Nonempty (MulAction.fixedPoints H (AbelianCosets G)) :=
  ⟨⟨⟨⟨H, hH⟩, QuotientGroup.mk 1⟩, MulAction.mem_fixedPoints.2 fun h => by
    change (⟨⟨H, hH⟩, (h : G) • (QuotientGroup.mk 1 : G ⧸ H)⟩ : AbelianCosets G) = _
    congr 1
    rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
    simp⟩⟩

/-- A subgroup with a fixed point in `⊔_{A abelian} G/A` is abelian (it is subconjugate
to an abelian subgroup). -/
lemma isMulCommutative_of_fixedPoint_abelianCosets (G : Type u) [Group G] (H : Subgroup G)
    (p : MulAction.fixedPoints H (AbelianCosets G)) : IsMulCommutative H := by
  obtain ⟨⟨⟨A, hA⟩, q⟩, hp⟩ := p
  induction q using QuotientGroup.induction_on with
  | H g =>
  have hconj : ∀ h : H, g⁻¹ * (h : G) * g ∈ A := fun h => by
    have h1 := MulAction.mem_fixedPoints.1 hp h⁻¹
    change (⟨⟨A, hA⟩, ((h⁻¹ : H) : G) • (QuotientGroup.mk g : G ⧸ A)⟩ : AbelianCosets G) =
      ⟨⟨A, hA⟩, QuotientGroup.mk g⟩ at h1
    have := eq_of_heq (Sigma.mk.inj_iff.1 h1).2
    rw [MulAction.Quotient.smul_mk, QuotientGroup.eq] at this
    simpa [mul_assoc] using this
  refine isMulCommutative_iff.2 fun a b => Subtype.ext ?_
  have := congrArg Subtype.val
    ((isMulCommutative_iff.1 hA) ⟨_, hconj a⟩ ⟨_, hconj b⟩)
  simp only [Subgroup.coe_mul] at this ⊢
  have h2 : g⁻¹ * ((a : G) * b) * g = g⁻¹ * ((b : G) * a) * g := by
    simpa [mul_assoc] using this
  simpa using h2

/-- `⊔_{A abelian} G/A` with the indiscrete topology is `E^ab G`, for every compact Lie group `G`.
Catalogue: ht-con-e-ab-g-the-classifying-space-for-abelian-isotropy. -/
theorem abelianCosets_isClassifyingSpaceAbelianIsotropy (V : Type u) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (G : Type u) [Group G] [TopologicalSpace G]
    [ChartedSpace V G] [LieGroup 𝓘(ℝ, V) ω G] [CompactSpace G] :
    MulAction.IsClassifyingSpaceAbelianIsotropy V G (AbelianCosets G) := fun H _ =>
  ⟨fun hH => ⟨nonempty_fixedPoints_abelianCosets G H hH,
      fun n x => subsingleton_pi_abelianCosets G _ n x⟩,
    fun hH => ⟨fun p => hH (isMulCommutative_of_fixedPoint_abelianCosets G H p)⟩⟩

end EllipticCohomologyAbelianIsotropySanity

/-- `E^ab S₃` for the nonabelian group `S₃` (discrete, a compact `0`-dimensional Lie group): the
`S₃`-set `⊔_{A abelian} S₃/A` of cosets of the abelian subgroups (`1`, the three `C₂`, `C₃`),
indiscrete topology. Its `H`-fixed points are empty for `H` nonabelian (`S₃`) and nonempty, hence
(being indiscrete) weakly contractible, for `H` abelian. It is `S₃`-weakly equivalent, fixed point
by fixed point, to the `S₃`-CW classifying space for the family of abelian subgroups, which is
all the source's definition determines (Lurie, A survey of elliptic cohomology, Prop. 3.3(5),
p. 26). Catalogue: ht-con-e-ab-g-the-classifying-space-for-abelian-isotropy. -/
def ClassifyingSpaceAbelianIsotropy.s3 :
    ClassifyingSpaceAbelianIsotropy.{0} (EuclideanSpace ℝ (Fin 0))
      EllipticCohomologyAbelianIsotropySanity.S3 where
  carrier := EllipticCohomologyAbelianIsotropySanity.AbelianCosets
    EllipticCohomologyAbelianIsotropySanity.S3
  isClassifying :=
    EllipticCohomologyAbelianIsotropySanity.abelianCosets_isClassifyingSpaceAbelianIsotropy _ _

namespace EllipticCohomologyAbelianIsotropySanity

/-- The point is not `E^ab S₃`, for any compact Lie group structure on `S₃ = Perm (Fin 3)` (on
the `0`-dimensional model) and any continuous action on the point: its `S₃`-fixed points are the
point, but `S₃` is nonabelian.
Catalogue: ht-con-e-ab-g-the-classifying-space-for-abelian-isotropy. -/
theorem punit_not_isClassifyingSpaceAbelianIsotropy_perm3
    [TopologicalSpace (Equiv.Perm (Fin 3))]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) (Equiv.Perm (Fin 3))]
    [LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) ω (Equiv.Perm (Fin 3))]
    [CompactSpace (Equiv.Perm (Fin 3))] [MulAction (Equiv.Perm (Fin 3)) PUnit.{1}]
    [ContinuousSMul (Equiv.Perm (Fin 3)) PUnit.{1}] :
    ¬ MulAction.IsClassifyingSpaceAbelianIsotropy (EuclideanSpace ℝ (Fin 0))
      (Equiv.Perm (Fin 3)) PUnit.{1} :=
  fun h => ((h ⊤ (by rw [Subgroup.coe_top]; exact isClosed_univ)).2
    not_isMulCommutative_top).false
    ⟨PUnit.unit, MulAction.mem_fixedPoints.2 fun _ => Subsingleton.elim _ _⟩

/-- No `E^ab S₃` has an `S₃`-fixed point, for any compact Lie group structure on
`S₃ = Perm (Fin 3)` (on the `0`-dimensional model).
Catalogue: ht-con-e-ab-g-the-classifying-space-for-abelian-isotropy. -/
theorem isEmpty_fixedPoints_perm3
    [TopologicalSpace (Equiv.Perm (Fin 3))]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) (Equiv.Perm (Fin 3))]
    [LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) ω (Equiv.Perm (Fin 3))]
    [CompactSpace (Equiv.Perm (Fin 3))]
    (E : ClassifyingSpaceAbelianIsotropy.{w} (EuclideanSpace ℝ (Fin 0)) (Equiv.Perm (Fin 3))) :
    IsEmpty (MulAction.fixedPoints (Equiv.Perm (Fin 3)) E) :=
  ⟨fun x => ((E.isClassifying ⊤ (by rw [Subgroup.coe_top]; exact isClosed_univ)).2
    not_isMulCommutative_top).false
    ⟨x.1, MulAction.mem_fixedPoints.2 fun h => MulAction.mem_fixedPoints.1 x.2 h⟩⟩

end EllipticCohomologyAbelianIsotropySanity
