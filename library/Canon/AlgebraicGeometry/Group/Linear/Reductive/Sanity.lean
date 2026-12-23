import Canon.AlgebraicGeometry.Group.Linear.Reductive
import Canon.AlgebraicGeometry.Group.Affine.Basic.Sanity
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.Tactic.NoncommRing
import Canon.Models.GeneralLinearCorep

universe u

open CategoryTheory TensorProduct AlgebraicGeometry.FunctorOfPoints
open AlgebraicGeometry.AffineGroupScheme.Example

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.ReductiveExample

variable {k : Type u} [CommRing k]

/-- A closed embedding is injective on `R`-points. -/
theorem injective_app_of_isClosedEmbedding {H G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    [(H ⋙ forget GrpCat).IsCorepresentable] [(G ⋙ forget GrpCat).IsCorepresentable]
    {f : H ⟶ G} (hf : IsClosedEmbedding f) (R : CommAlgCat.{u} k) :
    Function.Injective (f.app R).hom := by
  have key : ∀ c : ringOfFunctions (H ⋙ forget GrpCat) ⟶ R,
      comorphism (Functor.whiskerRight f (forget GrpCat)) ≫ c =
        (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm
          ((f.app R).hom ((H ⋙ forget GrpCat).corepresentableBy.homEquiv c)) := by
    intro c
    have h1 : (H ⋙ forget GrpCat).corepresentableBy.homEquiv c =
        (H ⋙ forget GrpCat).map c (H ⋙ forget GrpCat).coreprx := by
      rw [Functor.coreprx, ← Functor.CorepresentableBy.homEquiv_comp, Category.id_comp]
    rw [comorphism, Functor.CorepresentableBy.homEquiv_symm_comp, h1]
    congr 1
    exact (NatTrans.naturality_apply (Functor.whiskerRight f (forget GrpCat)) c _).symm
  intro a b hab
  obtain ⟨a', rfl⟩ := (H ⋙ forget GrpCat).corepresentableBy.homEquiv.surjective a
  obtain ⟨b', rfl⟩ := (H ⋙ forget GrpCat).corepresentableBy.homEquiv.surjective b
  have h3 : comorphism (Functor.whiskerRight f (forget GrpCat)) ≫ a' =
      comorphism (Functor.whiskerRight f (forget GrpCat)) ≫ b' := by
    rw [key, key, hab]
  have h4 : a' = b' := CommAlgCat.hom_ext (AlgHom.ext fun x => by
    obtain ⟨y, rfl⟩ := hf x
    exact congrArg (fun φ => φ.hom y) h3)
  rw [h4]

/-- Every element of `R ⊗_k 0` is zero. -/
theorem tensor_punit_eq_zero (R : CommAlgCat.{u} k) (z : R ⊗[k] PUnit.{u + 1}) : z = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => rfl
  | tmul r p => rw [Subsingleton.elim p 0, tmul_zero]
  | add a b ha hb => rw [ha, hb, add_zero]

/-- The constant group functor `R ↦ ℤ/2`. -/
def constGroup (k : Type u) [CommRing k] : CommAlgCat.{u} k ⥤ GrpCat.{u} :=
  (Functor.const _).obj (GrpCat.of (Multiplicative (ULift.{u} (ZMod 2))))

variable (K : Type u) [Field K]

/-- `𝔾_a` is smooth: `K̄ ⊗_K K[X] ≅ K̄[X]` is reduced. -/
theorem isSmooth_additiveGroup : IsSmooth (additiveGroup K) := by
  refine ⟨isAlgebraicGroup_additiveGroup K, ?_⟩
  have : Algebra.IsGeometricallyReduced K (Polynomial K) := by
    rw [Algebra.isGeometricallyReduced_field_iff]
    exact isReduced_of_injective (polyEquivTensor K (AlgebraicClosure K)).symm
      (polyEquivTensor K (AlgebraicClosure K)).symm.injective
  let e := CommAlgCat.algEquivOfIso (additiveGroupCorep K).isoCoreprX
  exact Algebra.IsGeometricallyReduced.of_injective e.symm.toAlgHom e.symm.injective

/-- `𝔾_a` is connected: `Spec K[X]` is irreducible. -/
theorem isConnected_additiveGroup : IsConnected (additiveGroup K) := by
  let e := PrimeSpectrum.homeomorphOfRingEquiv
    (CommAlgCat.algEquivOfIso (additiveGroupCorep K).isoCoreprX).toRingEquiv
  exact e.connectedSpace_iff.mp inferInstance

/-- The unit subgroup `1 → G` as a smooth connected normal subgroup. -/
def unitSubgroup (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable] :
    SmoothConnectedNormalSubgroup G where
  group := trivialGroup K
  ι := unitHom K G
  isClosedEmbedding := isClosedEmbedding_unitHom K G
  isSmooth := isSmooth_trivialGroup K
  isConnected := isConnected_trivialGroup K
  normal R := by
    have : ((unitHom K G).app R).hom.range = ⊥ := MonoidHom.range_one
    rw [this]
    infer_instance

/-- A smooth connected `G` as a smooth connected normal subgroup of itself. -/
def selfSubgroup (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable]
    (hs : IsSmooth G) (hc : IsConnected G) : SmoothConnectedNormalSubgroup G where
  group := G
  ι := 𝟙 G
  isClosedEmbedding := isClosedEmbedding_id G
  isSmooth := hs
  isConnected := hc
  normal R := by
    have : ((𝟙 G : G ⟶ G).app R).hom.range = ⊤ :=
      MonoidHom.range_eq_top.mpr fun x => ⟨x, rfl⟩
    rw [this]
    infer_instance

/-- `ofAdd 1 ∈ 𝔾_a(K)`, which is not the identity. -/
theorem ofAdd_one_ne_one :
    (show (additiveGroup K).obj (.of K K) from Multiplicative.ofAdd (α := K) 1) ≠ 1 := fun h =>
  one_ne_zero (congrArg (Multiplicative.toAdd (α := K)) h : (1 : K) = 0)

/-- A subgroup of `𝔾_a` with trivial `K`-points cannot contain `𝔾_a`. -/
theorem not_range_le_of_bot (N : SmoothConnectedNormalSubgroup (additiveGroup K))
    (hN : (N.ι.app (.of K K)).hom.range = ⊥) :
    ¬ ((selfSubgroup K _ (isSmooth_additiveGroup K) (isConnected_additiveGroup K)).ι.app
      (.of K K)).hom.range ≤ (N.ι.app (.of K K)).hom.range := by
  intro hle
  have hx := hle (MonoidHom.mem_range.mpr ⟨Multiplicative.ofAdd (α := K) 1, rfl⟩)
  rw [hN, Subgroup.mem_bot] at hx
  exact ofAdd_one_ne_one K hx

/-- `𝔾_a(K̄)` is commutative, hence solvable. -/
theorem isSolvable_additiveGroup :
    Group.IsSolvable ((additiveGroup K).obj (.of K (AlgebraicClosure K))) :=
  Group.isSolvable_of_comm fun a b => @mul_comm (Multiplicative (AlgebraicClosure K)) _ a b

/-- The comorphism of a composite is the composite of the comorphisms. -/
theorem comorphism_comp {H G G' : CommAlgCat.{u} k ⥤ Type u} [H.IsCorepresentable]
    [G.IsCorepresentable] [G'.IsCorepresentable] (f : H ⟶ G) (g : G ⟶ G') :
    comorphism (f ≫ g) = comorphism g ≫ comorphism f := by
  rw [comorphism, comorphism, comorphism, Functor.CorepresentableBy.homEquiv_symm_comp]
  congr 1
  have h1 : G.corepresentableBy.homEquiv (comorphism f) = f.app _ H.coreprx :=
    G.corepresentableBy.homEquiv.apply_symm_apply _
  have h2 : G.corepresentableBy.homEquiv (comorphism f) = G.map (comorphism f) G.coreprx := by
    rw [Functor.coreprx, ← Functor.CorepresentableBy.homEquiv_comp, Category.id_comp]
  rw [← NatTrans.naturality_apply g]
  change _ = g.app _ (G.map (comorphism f) G.coreprx)
  rw [← h2, h1]
  rfl

/-- The comorphism of the identity is the identity. -/
theorem comorphism_id {G : CommAlgCat.{u} k ⥤ Type u} [G.IsCorepresentable] :
    comorphism (𝟙 G) = 𝟙 _ :=
  G.corepresentableBy.homEquiv.symm_apply_apply (𝟙 _)

/-- A morphism with a retraction is a closed embedding: its comorphism has a section. -/
theorem isClosedEmbedding_of_comp_eq_id {H G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    [(H ⋙ forget GrpCat).IsCorepresentable] [(G ⋙ forget GrpCat).IsCorepresentable]
    (f : H ⟶ G) (g : G ⟶ H) (h : f ≫ g = 𝟙 H) : IsClosedEmbedding f := by
  have key : comorphism (Functor.whiskerRight g (forget GrpCat)) ≫
      comorphism (Functor.whiskerRight f (forget GrpCat)) = 𝟙 _ := by
    rw [← comorphism_comp, ← Functor.whiskerRight_comp, h, Functor.whiskerRight_id',
      comorphism_id]
  intro b
  exact ⟨(comorphism (Functor.whiskerRight g (forget GrpCat))).hom b,
    congrArg (fun φ => φ.hom b) key⟩

variable (k) in
/-- The additive group `𝔾_a²(R) = R²` (written multiplicatively) over `k`. -/
def additiveGroupSq : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Multiplicative (Fin 2 → R))
  map φ := GrpCat.ofHom (AddMonoidHom.toMultiplicative
    (φ.hom.toRingHom.toAddMonoidHom.compLeft (Fin 2)))
  map_id _ := rfl
  map_comp _ _ := rfl

variable (k) in
/-- `Spec k[X, Y]` corepresents `𝔾_a²`: `Hom_k(k[X, Y], R) ≃ R²`, `f ↦ (f(X), f(Y))`. -/
def additiveGroupSqCorep :
    (additiveGroupSq k ⋙ forget GrpCat).CorepresentableBy
      (CommAlgCat.of k (MvPolynomial (Fin 2) k)) where
  homEquiv {Y} :=
    { toFun := fun f => (Multiplicative.ofAdd (fun i => f.hom (MvPolynomial.X i)) :
        Multiplicative (Fin 2 → Y))
      invFun := fun y => CommAlgCat.ofHom
        (MvPolynomial.aeval (Multiplicative.toAdd (y : Multiplicative (Fin 2 → Y))))
      left_inv := fun f => CommAlgCat.hom_ext (MvPolynomial.algHom_ext (by simp))
      right_inv := fun y => by simp; rfl }
  homEquiv_comp _ _ := rfl

instance : (additiveGroupSq k ⋙ forget GrpCat).IsCorepresentable :=
  (additiveGroupSqCorep k).isCorepresentable

variable (k) in
/-- The first-factor inclusion `𝔾_a → 𝔾_a²`, `x ↦ (x, 0)`. -/
def inlAdditiveGroup : additiveGroup k ⟶ additiveGroupSq k where
  app R := GrpCat.ofHom
    (AddMonoidHom.toMultiplicative (AddMonoidHom.single (fun _ : Fin 2 => R) 0))
  naturality R S φ := by
    ext x
    funext i
    change Pi.single (M := fun _ : Fin 2 => S) 0 (φ.hom (Multiplicative.toAdd x)) i =
      φ.hom (Pi.single (M := fun _ : Fin 2 => R) 0 (Multiplicative.toAdd x) i)
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi]

variable (k) in
/-- The first projection `𝔾_a² → 𝔾_a`, `(x, y) ↦ x`. -/
def fstAdditiveGroup : additiveGroupSq k ⟶ additiveGroup k where
  app R := GrpCat.ofHom
    (AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ : Fin 2 => R) 0))
  naturality _ _ _ := rfl

/-- `(x, y) ↦ x` retracts `x ↦ (x, 0)`. -/
theorem inlAdditiveGroup_comp_fst : inlAdditiveGroup k ≫ fstAdditiveGroup k = 𝟙 _ := by
  ext R x
  exact Pi.single_eq_same (M := fun _ : Fin 2 => R) 0 (Multiplicative.toAdd x)

/-- `x ↦ (x, 0)` is a closed embedding `𝔾_a → 𝔾_a²`. -/
theorem isClosedEmbedding_inlAdditiveGroup : IsClosedEmbedding (inlAdditiveGroup k) :=
  isClosedEmbedding_of_comp_eq_id _ _ inlAdditiveGroup_comp_fst

/-- `𝔾_a²` is smooth: `K̄ ⊗_K K[X, Y] ≅ K̄[X, Y]` is reduced. -/
theorem isSmooth_additiveGroupSq : IsSmooth (additiveGroupSq K) := by
  let e := CommAlgCat.algEquivOfIso (additiveGroupSqCorep K).isoCoreprX
  refine ⟨Algebra.FiniteType.equiv
    (inferInstanceAs (Algebra.FiniteType K (MvPolynomial (Fin 2) K))) e, ?_⟩
  have : Algebra.IsGeometricallyReduced K (MvPolynomial (Fin 2) K) := by
    rw [Algebra.isGeometricallyReduced_field_iff]
    exact isReduced_of_injective (MvPolynomial.algebraTensorAlgEquiv K (AlgebraicClosure K))
      (MvPolynomial.algebraTensorAlgEquiv K (AlgebraicClosure K)).injective
  exact Algebra.IsGeometricallyReduced.of_injective e.symm.toAlgHom e.symm.injective

/-- `𝔾_a²` is connected: `Spec K[X, Y]` is irreducible. -/
theorem isConnected_additiveGroupSq : IsConnected (additiveGroupSq K) := by
  let e := PrimeSpectrum.homeomorphOfRingEquiv
    (CommAlgCat.algEquivOfIso (additiveGroupSqCorep K).isoCoreprX).toRingEquiv
  exact e.connectedSpace_iff.mp inferInstance

/-- In a ring with `2 = 0`, an involution `x` has `(x - 1)² = 0`. -/
theorem sub_one_sq_eq_zero {A : Type*} [Ring A] {x : A} (hx : x * x = 1) (h2 : (2 : A) = 0) :
    (x - 1) ^ 2 = 0 := by
  rw [show (x - 1) ^ 2 = x * x - 2 * x + 1 by noncomm_ring, hx, h2, zero_mul, sub_zero,
    one_add_one_eq_two, h2]

/-- Nilpotent matrices are Mathlib's `IsNilpotent`: `E₁₂ ∈ M_2(ℚ)` squares to `0`.
Catalogue: nt-def-semisimple-nilpotent-unipotent-element. -/
theorem isNilpotent_single_zero_one :
    IsNilpotent (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ) :=
  ⟨2, by simp [sq]⟩

/-- The identity matrix of `M_2(ℚ)` is not nilpotent.
Catalogue: nt-def-semisimple-nilpotent-unipotent-element. -/
theorem not_isNilpotent_one_matrix : ¬ IsNilpotent (1 : Matrix (Fin 2) (Fin 2) ℚ) :=
  not_isNilpotent_one

/-- The unit subgroup `1 → 𝔾_a` is a smooth connected normal subgroup, though `𝔾_a(K) ≠ 1`.
Catalogue: nt-def-unipotent-radical. -/
theorem nonempty_smoothConnectedNormalSubgroup_additiveGroup :
    Nonempty (SmoothConnectedNormalSubgroup (additiveGroup K)) :=
  ⟨{ group := trivialGroup K
     ι := unitHom K _
     isClosedEmbedding := isClosedEmbedding_unitHom K _
     isSmooth := isSmooth_trivialGroup K
     isConnected := isConnected_trivialGroup K
     normal := fun R => by
       have : ((unitHom K (additiveGroup K)).app R).hom.range = ⊥ := MonoidHom.range_one
       rw [this]
       infer_instance }⟩

/-- Every smooth connected group is a smooth connected normal subgroup of itself.
Catalogue: nt-def-unipotent-radical. -/
theorem nonempty_smoothConnectedNormalSubgroup_self (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] (hs : IsSmooth G) (hc : IsConnected G) :
    Nonempty (SmoothConnectedNormalSubgroup G) :=
  ⟨selfSubgroup K G hs hc⟩

/-- `𝔾_a` over `ℚ` as a smooth connected normal subgroup of itself, through the identity
`ι = 𝟙`: degenerate (the whole group).
Catalogue: nt-def-unipotent-radical. -/
def additiveGroupSelfRat :
    SmoothConnectedNormalSubgroup (additiveGroup ℚ) :=
  selfSubgroup ℚ _ (isSmooth_additiveGroup ℚ) (isConnected_additiveGroup ℚ)

/-- The first factor `𝔾_a → 𝔾_a²`, `x ↦ (x, 0)`, as a smooth connected normal subgroup of the
commutative `𝔾_a²`.
Catalogue: nt-def-unipotent-radical. -/
def inlSubgroup : SmoothConnectedNormalSubgroup (additiveGroupSq K) where
  group := additiveGroup K
  ι := inlAdditiveGroup K
  isClosedEmbedding := isClosedEmbedding_inlAdditiveGroup
  isSmooth := isSmooth_additiveGroup K
  isConnected := isConnected_additiveGroup K
  normal R := by
    have : IsMulCommutative ((additiveGroupSq K).obj R) :=
      ⟨⟨fun a b => @mul_comm (Multiplicative (Fin 2 → R)) _ a b⟩⟩
    exact Subgroup.normal_of_isMulCommutative _

/-- `𝔾_a ⊂ 𝔾_a²` over `ℚ`, `x ↦ (x, 0)`: a proper, nontrivial closed normal subgroup, smooth and
connected, through a closed embedding that is not the identity.
Catalogue: nt-def-unipotent-radical. -/
def inlSubgroupRat : SmoothConnectedNormalSubgroup (additiveGroupSq ℚ) :=
  inlSubgroup ℚ

/-- The image of `𝔾_a ⊂ 𝔾_a²` at `K`-points is a proper nontrivial subgroup: it contains `(1, 0)`
and misses `(0, 1)`.
Catalogue: nt-def-unipotent-radical. -/
theorem range_inlSubgroup_ne_bot_ne_top :
    ((inlSubgroup K).ι.app (.of K K)).hom.range ≠ ⊥ ∧
      ((inlSubgroup K).ι.app (.of K K)).hom.range ≠ ⊤ := by
  constructor
  · intro h
    have hx := (MonoidHom.mem_range (f := ((inlSubgroup K).ι.app (.of K K)).hom)).mpr
      ⟨Multiplicative.ofAdd (α := K) 1, rfl⟩
    rw [h, Subgroup.mem_bot] at hx
    have h0 := congrFun (congrArg (Multiplicative.toAdd (α := Fin 2 → K)) hx) 0
    exact one_ne_zero (h0.symm.trans (Pi.single_eq_same (M := fun _ : Fin 2 => K) 0 1)).symm
  · intro h
    obtain ⟨x, hx⟩ := (MonoidHom.mem_range (f := ((inlSubgroup K).ι.app (.of K K)).hom)).mp
      (h ▸ Subgroup.mem_top (Multiplicative.ofAdd (α := Fin 2 → K) (Pi.single 1 1)))
    have h1 := congrFun (congrArg (Multiplicative.toAdd (α := Fin 2 → K)) hx) 1
    change Pi.single (M := fun _ : Fin 2 => K) 0 (Multiplicative.toAdd x) 1 =
      Pi.single (M := fun _ : Fin 2 => K) 1 1 1 at h1
    rw [Pi.single_eq_of_ne (by decide), Pi.single_eq_same] at h1
    exact zero_ne_one h1

/-- `𝔾_a^der = 1`: the unit subgroup is the derived subgroup of the commutative `𝔾_a`.
Catalogue: nt-con-derived-subgroup. -/
theorem isDerivedSubgroup_unitHom_additiveGroup :
    IsDerivedSubgroup (unitHom K (additiveGroup K)) := by
  refine ⟨isClosedEmbedding_unitHom K _, isSmooth_trivialGroup K, ?_⟩
  rw [show ((unitHom K (additiveGroup K)).app (.of K (AlgebraicClosure K))).hom.range = ⊥ from
    MonoidHom.range_one]
  exact ((commutator_eq_bot_iff _).mpr
    ⟨⟨fun a b => @mul_comm (Multiplicative (AlgebraicClosure K)) _ a b⟩⟩).symm

/-- `𝔾_a` is not its own derived subgroup (its `K̄`-points are not all commutators).
Catalogue: nt-con-derived-subgroup. -/
theorem not_isDerivedSubgroup_id_additiveGroup :
    ¬ IsDerivedSubgroup (𝟙 (additiveGroup K)) := by
  rintro ⟨-, -, h⟩
  have hc : commutator ((additiveGroup K).obj (.of K (AlgebraicClosure K))) = ⊥ :=
    (commutator_eq_bot_iff _).mpr
      ⟨⟨fun a b => @mul_comm (Multiplicative (AlgebraicClosure K)) _ a b⟩⟩
  have hx := (MonoidHom.mem_range (f := ((𝟙 (additiveGroup K) :
    additiveGroup K ⟶ additiveGroup K).app
    (.of K (AlgebraicClosure K))).hom)).mpr ⟨Multiplicative.ofAdd (α := AlgebraicClosure K) 1, rfl⟩
  rw [h, hc, Subgroup.mem_bot] at hx
  exact one_ne_zero
    (congrArg (Multiplicative.toAdd (α := AlgebraicClosure K)) hx : (1 : AlgebraicClosure K) = 0)

/-- Degenerate case: the trivial group is its own derived subgroup.
Catalogue: nt-con-derived-subgroup. -/
theorem isDerivedSubgroup_id_trivialGroup : IsDerivedSubgroup (𝟙 (trivialGroup K)) := by
  refine ⟨isClosedEmbedding_id _, isSmooth_trivialGroup K, ?_⟩
  have : Subsingleton ((trivialGroup K).obj (.of K (AlgebraicClosure K))) :=
    inferInstanceAs (Subsingleton PUnit)
  exact (Subgroup.eq_bot_of_subsingleton (H := _)).trans
    (Subgroup.eq_bot_of_subsingleton (H := _)).symm

/-- Degenerate case: the trivial group is a linear algebraic group, over every `k`.
Catalogue: nt-not-categories-of-linear-algebraic-groups-and-lie-algebras-over. -/
theorem isLinearAlgebraicGroup_trivialGroup : IsLinearAlgebraicGroup (trivialGroup k) :=
  ⟨inferInstance, isLinear_trivialGroup k⟩

/-- The constant group functor `ℤ/2` is not a linear algebraic group: it is not even affine, as
an affine scheme has exactly one point in the zero ring, and it has two.
Catalogue: nt-not-categories-of-linear-algebraic-groups-and-lie-algebras-over. -/
theorem not_isLinearAlgebraicGroup_constGroup : ¬ IsLinearAlgebraicGroup (constGroup k) := by
  rintro ⟨_, -⟩
  have : Subsingleton (ringOfFunctions (constGroup k ⋙ forget GrpCat) ⟶
      CommAlgCat.of k PUnit.{u + 1}) :=
    ⟨fun _ _ => CommAlgCat.hom_ext (AlgHom.ext fun _ => Subsingleton.elim _ _)⟩
  have hs := ((constGroup k ⋙ forget GrpCat).corepresentableBy.homEquiv
    (Y := CommAlgCat.of k PUnit.{u + 1})).symm.injective.subsingleton
  have h := hs.elim
    (Multiplicative.ofAdd (α := ULift.{u} (ZMod 2)) (ULift.up 0))
    (Multiplicative.ofAdd (α := ULift.{u} (ZMod 2)) (ULift.up 1))
  have h' : (0 : ZMod 2) = 1 :=
    congrArg (fun x : Multiplicative (ULift.{u} (ZMod 2)) => (Multiplicative.toAdd x).down) h
  exact absurd h' (by decide)

/-- The constant group `ℤ/2` is not an object of `LAG_k`, while the trivial group is.
Catalogue: nt-not-categories-of-linear-algebraic-groups-and-lie-algebras-over. -/
theorem linearAlgebraicGroupCat_objects :
    (∃ X : LinearAlgebraicGroupCat k, X.obj = trivialGroup k) ∧
      ¬ ∃ X : LinearAlgebraicGroupCat k, X.obj = constGroup k :=
  ⟨⟨⟨_, isLinearAlgebraicGroup_trivialGroup⟩, rfl⟩, fun ⟨X, hX⟩ =>
    not_isLinearAlgebraicGroup_constGroup (hX ▸ X.property)⟩

section Gl2Rat

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `gl_2(ℚ) = End_ℚ(ℚ²)` with the commutator bracket `[X, Y] = XY - YX`, an object of `LieAlg_ℚ`.
Catalogue: nt-not-categories-of-linear-algebraic-groups-and-lie-algebras-over. -/
abbrev gl2Rat : LieAlgCat.{0, 0} ℚ := LieAlgCat.of ℚ (Module.End ℚ (Fin 2 → ℚ))

/-- The abelian Lie algebra `ℚ` (bracket `ab - ba = 0`), an object of `LieAlg_ℚ`. -/
abbrev ratLie : LieAlgCat.{0, 0} ℚ := LieAlgCat.of ℚ ℚ

/-- `E₁₂ ∈ gl_2(ℚ)`, `(x, y) ↦ (y, 0)`. -/
def e12 : Module.End ℚ (Fin 2 → ℚ) := LinearMap.single ℚ (fun _ => ℚ) 0 ∘ₗ LinearMap.proj 1

/-- `E₂₁ ∈ gl_2(ℚ)`, `(x, y) ↦ (0, x)`. -/
def e21 : Module.End ℚ (Fin 2 → ℚ) := LinearMap.single ℚ (fun _ => ℚ) 1 ∘ₗ LinearMap.proj 0

/-- `[E₁₂, E₂₁] = E₁₁ - E₂₂` sends `(1, 0)` to `(1, 0)`. -/
theorem lie_e12_e21_apply :
    (⁅e12, e21⁆ : Module.End ℚ (Fin 2 → ℚ)) (Pi.single 0 1) 0 = 1 := by
  simp [Ring.lie_def, e12, e21]

/-- The trace `gl_2(ℚ) → ℚ` is a morphism of `LieAlg_ℚ` to the abelian `ℚ`: `tr(XY - YX) = 0`.
Catalogue: nt-not-categories-of-linear-algebraic-groups-and-lie-algebras-over. -/
theorem exists_hom_gl2Rat_trace :
    ∃ f : gl2Rat ⟶ ratLie, ∀ x : Module.End ℚ (Fin 2 → ℚ), f.hom x = LinearMap.trace ℚ _ x :=
  ⟨LieAlgCat.ofHom (R := ℚ) (A := Module.End ℚ (Fin 2 → ℚ)) (B := ℚ)
    { LinearMap.trace ℚ (Fin 2 → ℚ) with
      map_lie' := fun {x y} => by
        have h : ∀ x y : Module.End ℚ (Fin 2 → ℚ), LinearMap.trace ℚ _ (x * y - y * x) = 0 :=
          fun x y => by rw [map_sub, LinearMap.trace_mul_comm, sub_self]
        exact (h x y).trans (sub_eq_zero.mpr (mul_comm _ _)).symm },
    fun _ => rfl⟩

/-- `gl_2(ℚ)` is not abelian: `[E₁₂, E₂₁] ≠ 0`.
Catalogue: nt-not-categories-of-linear-algebraic-groups-and-lie-algebras-over. -/
theorem not_isLieAbelian_gl2Rat : ¬ IsLieAbelian gl2Rat.carrier := fun h => by
  have h0 := congrArg (fun f : Module.End ℚ (Fin 2 → ℚ) => f (Pi.single 0 1) 0)
    (h.trivial (show gl2Rat.carrier from e12) (show gl2Rat.carrier from e21))
  have := lie_e12_e21_apply
  simp only at h0
  rw [show (⁅(show gl2Rat.carrier from e12), (show gl2Rat.carrier from e21)⁆ : gl2Rat.carrier) =
    (⁅e12, e21⁆ : Module.End ℚ (Fin 2 → ℚ)) from rfl] at h0
  rw [h0] at this
  exact zero_ne_one this

/-- The `ℚ`-linear map `X ↦ 2X` of `gl_2(ℚ)` is not a morphism of `LieAlg_ℚ`:
`2[X, Y] ≠ [2X, 2Y] = 4[X, Y]` at `X = E₁₂`, `Y = E₂₁`.
Catalogue: nt-not-categories-of-linear-algebraic-groups-and-lie-algebras-over. -/
theorem not_exists_hom_gl2Rat_two_smul :
    ¬ ∃ f : gl2Rat ⟶ gl2Rat, ∀ x : Module.End ℚ (Fin 2 → ℚ), f.hom x = (2 : ℚ) • x := by
  rintro ⟨f, hf⟩
  have H : (2 : ℚ) • ⁅e12, e21⁆ = (4 : ℚ) • (⁅e12, e21⁆ : Module.End ℚ (Fin 2 → ℚ)) :=
    calc (2 : ℚ) • ⁅e12, e21⁆ = f.hom ⁅e12, e21⁆ := (hf _).symm
      _ = ⁅f.hom e12, f.hom e21⁆ := f.hom.map_lie e12 e21
      _ = ⁅(2 : ℚ) • e12, (2 : ℚ) • e21⁆ := by rw [← hf e12, ← hf e21]
      _ = (4 : ℚ) • ⁅e12, e21⁆ := by
        rw [Ring.lie_def, Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm, smul_sub]
        norm_num
  have h0 := congrArg (fun g : Module.End ℚ (Fin 2 → ℚ) => g (Pi.single 0 1) 0) H
  simp only [LinearMap.smul_apply, Pi.smul_apply, lie_e12_e21_apply, smul_eq_mul] at h0
  norm_num at h0

end Gl2Rat

/-- Morphisms of `LieAlg_k` preserve the bracket.
Catalogue: nt-not-categories-of-linear-algebraic-groups-and-lie-algebras-over. -/
theorem lieAlgCat_hom_map_lie {A B : LieAlgCat.{u, u} k} (f : A ⟶ B) (x y : A.carrier) :
    f.hom ⁅x, y⁆ = ⁅f.hom x, f.hom y⁆ :=
  LieHom.map_lie _ x y

/-- Composition in `LieAlg_k` is in diagrammatic order: `f ≫ g` is `g ∘ f`.
Catalogue: nt-not-categories-of-linear-algebraic-groups-and-lie-algebras-over. -/
theorem lieAlgCat_comp_apply {A B C : LieAlgCat.{u, u} k} (f : A ⟶ B) (g : B ⟶ C)
    (x : A.carrier) : (f ≫ g).hom x = g.hom (f.hom x) :=
  rfl

/-- `ε ∈ 𝔾_a(k[ε])` lies in `Lie(𝔾_a)`.
Catalogue: nt-con-lie-algebra-of-an-algebraic-group-2. -/
theorem ofAdd_eps_mem_lieAlgebra_additiveGroup :
    (show (additiveGroup k).obj (.of k (DualNumber k)) from
      Multiplicative.ofAdd (α := DualNumber k) DualNumber.eps) ∈
      lieAlgebra (additiveGroup k) :=
  MonoidHom.mem_ker.mpr rfl

/-- `1 ∈ k ⊆ k[ε]` does not lie in `Lie(𝔾_a)` (for `k ≠ 0`): it survives reduction `ε ↦ 0`.
Catalogue: nt-con-lie-algebra-of-an-algebraic-group-2. -/
theorem ofAdd_one_notMem_lieAlgebra_additiveGroup [Nontrivial k] :
    (show (additiveGroup k).obj (.of k (DualNumber k)) from
      Multiplicative.ofAdd (α := DualNumber k) 1) ∉ lieAlgebra (additiveGroup k) := fun h =>
  one_ne_zero (congrArg (Multiplicative.toAdd (α := k)) (MonoidHom.mem_ker.mp h) : (1 : k) = 0)

/-- The `k`-action on `Lie(𝔾_a)`: `c • ε = cε`, through `ε ↦ cε`.
Catalogue: nt-con-lie-algebra-of-an-algebraic-group-2. -/
theorem coe_smul_ofAdd_eps_additiveGroup (c : k) :
    ((c • ⟨_, ofAdd_eps_mem_lieAlgebra_additiveGroup⟩ : lieAlgebra (additiveGroup k)) :
      (additiveGroup k).obj (.of k (DualNumber k))) =
      Multiplicative.ofAdd (α := DualNumber k) (c • DualNumber.eps) := by
  change Multiplicative.ofAdd (TrivSqZeroExt.map (c • LinearMap.id (R := k) (M := k))
    DualNumber.eps) = _
  congr 1
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [TrivSqZeroExt.fst_map, TrivSqZeroExt.fst_smul, DualNumber.eps, TrivSqZeroExt.fst_inr,
      smul_zero]
  · rw [TrivSqZeroExt.snd_map, TrivSqZeroExt.snd_smul]
    rfl

variable (V : Type u) [AddCommGroup V] [Module k V]

/-- `(ε X) (ε X) = 0` in `End_{k[ε]}(k[ε] ⊗ V)`. -/
theorem eps_smul_mul_self (X : Module.End k V) :
    ((DualNumber.eps : DualNumber k) • X.baseChange (DualNumber k)) *
      ((DualNumber.eps : DualNumber k) • X.baseChange (DualNumber k)) = 0 := by
  rw [smul_mul_smul_comm, DualNumber.eps_mul_eps]
  exact zero_smul (DualNumber k) (X.baseChange (DualNumber k) * X.baseChange (DualNumber k))

/-- `εX` is nilpotent in `End_{k[ε]}(k[ε] ⊗ V)`. -/
theorem isNilpotent_eps_smul (X : Module.End k V) :
    IsNilpotent ((DualNumber.eps : DualNumber k) • X.baseChange (DualNumber k)) :=
  ⟨2, by rw [pow_two, eps_smul_mul_self]⟩

/-- `1 + εX ∈ GL_{k[ε]}(k[ε] ⊗ V)`, a unit as `εX` is nilpotent. -/
def glDual (X : Module.End k V) :
    LinearMap.GeneralLinearGroup (DualNumber k) (DualNumber k ⊗[k] V) :=
  (IsNilpotent.isUnit_one_add (R := Module.End (DualNumber k) (DualNumber k ⊗[k] V))
    (isNilpotent_eps_smul V X)).unit

/-- `1 + εX` lies in `Lie(GL_V)`. -/
theorem glDual_mem_lieAlgebra (X : Module.End k V) :
    (glDual V X : (Module.generalLinearGroupFunctor k V).obj (.of k (DualNumber k))) ∈
      lieAlgebra (Module.generalLinearGroupFunctor k V) := by
  refine MonoidHom.mem_ker.mpr (Units.ext (α := Module.End k (k ⊗[k] V)) ?_)
  refine LinearMap.ext fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul s v =>
    change Module.End.baseChangeAlgHom (TrivSqZeroExt.fstHom k k k)
      (1 + (DualNumber.eps : DualNumber k) • X.baseChange (DualNumber k)) (s ⊗ₜ v) = s ⊗ₜ v
    simp [Module.End.baseChangeAlgHom, LinearMap.smul_apply, smul_tmul']
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- `ρ(1) = 1 + ε·0`: every representation sends `1 ∈ Lie(G)` to `0 ∈ gl(V)`.
Catalogue: nt-con-ad-hoc-lie-bracket-on-lie-g-via-a-faithful-representation. -/
theorem lieAlgebraToEnd_one {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (ρ : Representation G V) :
    ρ.lieAlgebraToEnd 1 = 0 := by
  ext v
  have h1 : (ρ.app (.of k (DualNumber k))).hom ((1 : lieAlgebra G) : G.obj (.of k (DualNumber k)))
      = 1 := by
    rw [Subgroup.coe_one, map_one]
  simp only [Representation.lieAlgebraToEnd, LinearMap.comp_apply, h1]
  change (TensorProduct.lid k V) ((TrivSqZeroExt.sndHom k k).rTensor V ((1 : DualNumber k) ⊗ₜ v))
    = 0
  simp

/-- For the standard representation of `GL_V`, `1 + εX ∈ Lie(GL_V)` goes to `X ∈ gl(V)`.
Catalogue: nt-con-ad-hoc-lie-bracket-on-lie-g-via-a-faithful-representation. -/
theorem lieAlgebraToEnd_glDual (X : Module.End k V) :
    Representation.lieAlgebraToEnd (G := Module.generalLinearGroupFunctor k V) (𝟙 _)
      ⟨_, glDual_mem_lieAlgebra V X⟩ = X := by
  ext v
  change (TensorProduct.lid k V) ((TrivSqZeroExt.sndHom k k).rTensor V
    ((1 + (DualNumber.eps : DualNumber k) • X.baseChange (DualNumber k) :
      Module.End (DualNumber k) (DualNumber k ⊗[k] V)) (1 ⊗ₜ v))) = X v
  simp [LinearMap.smul_apply, smul_tmul']

/-- The ad hoc bracket on `Lie(GL_V)` through the standard representation exists:
`[1 + εX, 1 + εY] = 1 + ε(XY - YX)`.
Catalogue: nt-con-ad-hoc-lie-bracket-on-lie-g-via-a-faithful-representation. -/
theorem isAdHocLieBracket_generalLinearGroupFunctor [Module.Free k V] [Module.Finite k V]
    [(Module.generalLinearGroupFunctor k V ⋙ forget GrpCat).IsCorepresentable] :
    Representation.IsAdHocLieBracket (G := Module.generalLinearGroupFunctor k V) (𝟙 _)
      (fun x y => ⟨_, glDual_mem_lieAlgebra V
        ⁅Representation.lieAlgebraToEnd (G := Module.generalLinearGroupFunctor k V) (𝟙 _) x,
          Representation.lieAlgebraToEnd (G := Module.generalLinearGroupFunctor k V) (𝟙 _) y⁆⟩) :=
  ⟨isFaithful_id k, fun _ _ => lieAlgebraToEnd_glDual V _⟩

/-- Degenerate case: on `Lie(1) = 1` the constant operation is the ad hoc bracket of every
representation of the trivial group.
Catalogue: nt-con-ad-hoc-lie-bracket-on-lie-g-via-a-faithful-representation. -/
theorem isAdHocLieBracket_trivialGroup [Module.Free k V] [Module.Finite k V]
    [(Module.generalLinearGroupFunctor k V ⋙ forget GrpCat).IsCorepresentable]
    (ρ : Representation (trivialGroup k) V) : ρ.IsAdHocLieBracket fun _ _ => 1 := by
  refine ⟨isFaithful_of_trivialGroup k ρ, fun x y => ?_⟩
  have hx : x = 1 := Subtype.ext (@Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit)) _ _)
  have hy : y = 1 := Subtype.ext (@Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit)) _ _)
  simp only [hx, hy, lieAlgebraToEnd_one]
  rw [Ring.lie_def, mul_zero, sub_zero]

/-- `GL_2` over `ℚ` is a linear algebraic group (affine, by `glRing`, and faithful on
`ℚ²` through the identity), while the constant group functor `ℤ/2` over `ℚ` is not (it is not
affine: it has two points in the zero ring). A predicate true of every group functor, or one
that asked for the trivial group alone, fails one of the two halves.
Catalogue: nt-not-categories-of-linear-algebraic-groups-and-lie-algebras-over. -/
theorem isLinearAlgebraicGroup_glTwoRat :
    IsLinearAlgebraicGroup (Module.generalLinearGroupFunctor ℚ (Fin 2 → ℚ)) ∧
      ¬ IsLinearAlgebraicGroup (constGroup ℚ) :=
  ⟨⟨inferInstance, Fin 2 → ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, 𝟙 _, isFaithful_id ℚ⟩, not_isLinearAlgebraicGroup_constGroup⟩

open GeneralLinearCorep in
/-- The representation `𝔾_a → GL_2` over `ℚ`, `x ↦ [[1, x], [0, 1]]`. -/
def additiveToGlTwoRat : additiveGroup ℚ ⟶ Module.generalLinearGroupFunctor ℚ (Fin 2 → ℚ) where
  app R := GrpCat.ofHom (((glMatEquiv ℚ 2 R).symm.toMonoidHom).comp (unipotentHom R))
  naturality R S φ := by
    ext x
    apply (glMatEquiv ℚ 2 S).injective
    change glMatEquiv ℚ 2 S ((glMatEquiv ℚ 2 S).symm (unipotentHom S
        (Multiplicative.ofAdd (φ.hom (Multiplicative.toAdd x))))) =
      glMatEquiv ℚ 2 S (Units.map (Module.End.baseChangeAlgHom φ.hom)
        ((glMatEquiv ℚ 2 R).symm (unipotentHom R x)))
    rw [glMatEquiv_map, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    exact (map_unipotentHom φ.hom.toRingHom x).symm

open GeneralLinearCorep in
/-- `x ↦ [[1, x], [0, 1]]` is faithful: the comorphism `O(GL_2) → ℚ[X]` sends the entry `x₁₂` to
`X`, so it is surjective. -/
theorem isFaithful_additiveToGlTwoRat : Representation.IsFaithful additiveToGlTwoRat := by
  refine isClosedEmbedding_of_corep (additiveGroupCorep ℚ) (glCorep ℚ 2) _ ?_
  intro p
  refine ⟨Polynomial.aeval (Ideal.Quotient.mk (Ideal.span (glRel ℚ 2))
    (MvPolynomial.X (false, 0, 1))) p, ?_⟩
  change ((glPoints ℚ 2 (Polynomial ℚ)).symm (glMatEquiv ℚ 2 (Polynomial ℚ)
    ((glMatEquiv ℚ 2 (Polynomial ℚ)).symm (unipotentHom (Polynomial ℚ)
      (Multiplicative.ofAdd Polynomial.X))))) (Polynomial.aeval (Ideal.Quotient.mk
        (Ideal.span (glRel ℚ 2)) (MvPolynomial.X (false, 0, 1))) p) = p
  rw [MulEquiv.apply_symm_apply, ← Polynomial.aeval_algHom_apply]
  have hX : (glPoints ℚ 2 (Polynomial ℚ)).symm (unipotentHom (Polynomial ℚ)
      (Multiplicative.ofAdd Polynomial.X)) (Ideal.Quotient.mk (Ideal.span (glRel ℚ 2))
        (MvPolynomial.X (false, 0, 1))) = Polynomial.X := by
    change glEval ℚ 2 (unipotentHom (Polynomial ℚ) (Multiplicative.ofAdd Polynomial.X))
      (MvPolynomial.X (false, 0, 1)) = _
    simp [glEval, unipotentHom]
  rw [hX, Polynomial.aeval_X_left_apply]

open GeneralLinearCorep in
/-- On `𝔾_a` and `GL_2` over `ℚ`: the unit subgroup is the derived subgroup of the
commutative `𝔾_a` (`[𝔾_a(ℚ̄), 𝔾_a(ℚ̄)] = 1`), but not of `GL_2`: `GL_2(ℚ̄)` is not commutative,
as `[[1, 1], [0, 1]]` and `[[0, 1], [1, 0]]` have products with `(1, 1)` entries `1` and `0`.
Catalogue: nt-con-derived-subgroup. -/
theorem isDerivedSubgroup_unitHom_additiveGroupRat :
    IsDerivedSubgroup (unitHom ℚ (additiveGroup ℚ)) ∧
      ¬ IsDerivedSubgroup (unitHom ℚ (Module.generalLinearGroupFunctor ℚ (Fin 2 → ℚ))) := by
  refine ⟨isDerivedSubgroup_unitHom_additiveGroup ℚ, ?_⟩
  rintro ⟨-, -, h⟩
  rw [show ((unitHom ℚ (Module.generalLinearGroupFunctor ℚ (Fin 2 → ℚ))).app
    (.of ℚ (AlgebraicClosure ℚ))).hom.range = ⊥ from MonoidHom.range_one] at h
  have hc := (commutator_eq_bot_iff _).mp h.symm
  let s : (Matrix (Fin 2) (Fin 2) (AlgebraicClosure ℚ))ˣ :=
    ⟨!![0, 1; 1, 0], !![0, 1; 1, 0],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩
  let u := unipotentHom (AlgebraicClosure ℚ) (Multiplicative.ofAdd 1)
  have hcomm : (glMatEquiv ℚ 2 (AlgebraicClosure ℚ)).symm u *
      (glMatEquiv ℚ 2 (AlgebraicClosure ℚ)).symm s =
      (glMatEquiv ℚ 2 (AlgebraicClosure ℚ)).symm s *
      (glMatEquiv ℚ 2 (AlgebraicClosure ℚ)).symm u :=
    hc.is_comm.comm (α := (Module.generalLinearGroupFunctor ℚ (Fin 2 → ℚ)).obj
      (.of ℚ (AlgebraicClosure ℚ))) _ _
  rw [← map_mul, ← map_mul] at hcomm
  have hus : u * s = s * u := (glMatEquiv ℚ 2 (AlgebraicClosure ℚ)).symm.injective hcomm
  have hm := congrArg
    (fun g : (Matrix (Fin 2) (Fin 2) (AlgebraicClosure ℚ))ˣ =>
      (g : Matrix (Fin 2) (Fin 2) (AlgebraicClosure ℚ)) 0 0) hus
  simp [u, s, unipotentHom, Matrix.mul_apply] at hm

/-- On `LAG_ℚ`: `𝔾_a` and `GL_2` over `ℚ` are objects, joined by a morphism `𝔾_a → GL_2`
(`x ↦ [[1, x], [0, 1]]`) that is injective on `ℚ`-points, so `𝔾_a(ℚ) = ℚ`, which has more than
one point, embeds in `GL_2(ℚ)`; the constant group functor `ℤ/2` over `ℚ` is no object: it is not
affine, having two points in the zero ring. An empty category, or one with a single object whose
morphisms collapse, fails the first half; the full subcategory on all group functors fails the
second.
Catalogue: nt-not-categories-of-linear-algebraic-groups-and-lie-algebras-over. -/
theorem linearAlgebraicGroupCat_additiveToGlTwoRat :
    (∃ (X Y : LinearAlgebraicGroupCat ℚ) (hX : X.obj = additiveGroup ℚ)
      (hY : Y.obj = Module.generalLinearGroupFunctor ℚ (Fin 2 → ℚ)) (f : X ⟶ Y),
      Function.Injective ((eqToHom hX.symm ≫ f.hom ≫ eqToHom hY).app (.of ℚ ℚ)).hom) ∧
    ¬ ∃ Z : LinearAlgebraicGroupCat ℚ, Z.obj = constGroup ℚ := by
  refine ⟨⟨⟨additiveGroup ℚ, ⟨inferInstance, Fin 2 → ℚ, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, additiveToGlTwoRat,
      isFaithful_additiveToGlTwoRat⟩⟩, ⟨_, isLinearAlgebraicGroup_glTwoRat.1⟩, rfl, rfl,
    ⟨additiveToGlTwoRat⟩, ?_⟩, fun ⟨Z, hZ⟩ =>
      not_isLinearAlgebraicGroup_constGroup (hZ ▸ Z.property)⟩
  exact AlgebraicGeometry.AffineGroupScheme.ReductiveExample.injective_app_of_isClosedEmbedding
    isFaithful_additiveToGlTwoRat (.of ℚ ℚ)

/-- On `GL_2` and `𝔾_a` over `ℚ`: `Lie(G)` is the kernel of reduction `ε ↦ 0` on
`G(ℚ[ε])`. So `1 + εE₁₂ ∈ GL_2(ℚ[ε])`, which reduces to `1`, lies in `Lie(GL_2)`; `2ε ∈ 𝔾_a(ℚ[ε])`
(written multiplicatively), which reduces to `0`, lies in `Lie(𝔾_a)`; and `2 ∈ 𝔾_a(ℚ[ε])`, which
reduces to `2 ≠ 0`, does not. The trivial subgroup fails the second clause (`2ε ≠ 0`), the whole
group the third; the image of `𝔾_a(ℚ) → 𝔾_a(ℚ[ε])` fails both.
Catalogue: nt-con-lie-algebra-of-an-algebraic-group-2. -/
theorem mem_lieAlgebra_glTwoRat_additiveRat :
    ((glDual (Fin 2 → ℚ) e12 :
        (Module.generalLinearGroupFunctor ℚ (Fin 2 → ℚ)).obj (.of ℚ (DualNumber ℚ))) ∈
      lieAlgebra (Module.generalLinearGroupFunctor ℚ (Fin 2 → ℚ))) ∧
    ((Multiplicative.ofAdd (α := DualNumber ℚ) ((2 : ℚ) • DualNumber.eps) :
        (additiveGroup ℚ).obj (.of ℚ (DualNumber ℚ))) ∈ lieAlgebra (additiveGroup ℚ)) ∧
    (Multiplicative.ofAdd (α := DualNumber ℚ) (TrivSqZeroExt.inl 2) :
        (additiveGroup ℚ).obj (.of ℚ (DualNumber ℚ))) ∉ lieAlgebra (additiveGroup ℚ) := by
  refine ⟨glDual_mem_lieAlgebra (Fin 2 → ℚ) e12, MonoidHom.mem_ker.mpr ?_, fun h => ?_⟩
  · change Multiplicative.ofAdd (TrivSqZeroExt.fst ((2 : ℚ) • (DualNumber.eps : DualNumber ℚ))) =
      Multiplicative.ofAdd (0 : ℚ)
    simp only [TrivSqZeroExt.fst_smul, DualNumber.fst_eps, smul_eq_mul, mul_zero, ofAdd_zero]
  · exact two_ne_zero
      (congrArg (Multiplicative.toAdd (α := ℚ)) (MonoidHom.mem_ker.mp h) : (2 : ℚ) = 0)

/-- On `𝔾_a → GL_2` over `ℚ`, `x ↦ [[1, x], [0, 1]]`: the point `ε ∈ Lie(𝔾_a)` goes to
`[[1, ε], [0, 1]] = 1 + εE₁₂`, so its image in `gl_2(ℚ)` is `E₁₂`, which sends `(0, 1)` to
`(1, 0)`. The zero map and the identity both send `(0, 1)` to something else; so does the constant
coefficient of `ρ(x)` (the identity here).
Catalogue: nt-con-ad-hoc-lie-bracket-on-lie-g-via-a-faithful-representation. -/
theorem lieAlgebraToEnd_additiveToGlTwoRat_eps :
    Representation.lieAlgebraToEnd additiveToGlTwoRat
      ⟨_, ofAdd_eps_mem_lieAlgebra_additiveGroup⟩ (Pi.single 1 1) = Pi.single 0 1 := by
  have hw : (((GeneralLinearCorep.glMatEquiv ℚ 2 (DualNumber ℚ)).symm
      (GeneralLinearCorep.unipotentHom (DualNumber ℚ) (Multiplicative.ofAdd DualNumber.eps)) :
        (Module.End (DualNumber ℚ) (DualNumber ℚ ⊗[ℚ] (Fin 2 → ℚ)))ˣ) :
      Module.End (DualNumber ℚ) (DualNumber ℚ ⊗[ℚ] (Fin 2 → ℚ)))
      ((1 : DualNumber ℚ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ)) =
      DualNumber.eps ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ) +
        (1 : DualNumber ℚ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ) := by
    apply (GeneralLinearCorep.stdEquiv ℚ 2 (DualNumber ℚ)).injective
    funext i
    rw [← GeneralLinearCorep.glMatEquiv_apply, MulEquiv.apply_symm_apply]
    fin_cases i <;> simp [GeneralLinearCorep.unipotentHom, GeneralLinearCorep.stdEquiv,
      TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  change TensorProduct.lid ℚ (Fin 2 → ℚ) ((TrivSqZeroExt.sndHom ℚ ℚ).rTensor (Fin 2 → ℚ)
    ((((GeneralLinearCorep.glMatEquiv ℚ 2 (DualNumber ℚ)).symm
      (GeneralLinearCorep.unipotentHom (DualNumber ℚ) (Multiplicative.ofAdd DualNumber.eps)) :
        (Module.End (DualNumber ℚ) (DualNumber ℚ ⊗[ℚ] (Fin 2 → ℚ)))ˣ) :
      Module.End (DualNumber ℚ) (DualNumber ℚ ⊗[ℚ] (Fin 2 → ℚ)))
      ((1 : DualNumber ℚ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ)))) = Pi.single 0 1
  rw [hw]
  simp only [map_add, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
  change TrivSqZeroExt.snd (DualNumber.eps : DualNumber ℚ) • (Pi.single 0 1 : Fin 2 → ℚ) +
    TrivSqZeroExt.snd (1 : DualNumber ℚ) • (Pi.single 1 1 : Fin 2 → ℚ) = Pi.single 0 1
  simp only [DualNumber.snd_eps, one_smul, TrivSqZeroExt.snd_one, zero_smul, add_zero]

/-- Example on `GL_2` over `ℚ`, standard representation (faithful): the operation
`(1 + εX, 1 + εY) ↦ 1 + ε(XY - YX)` on `Lie(GL_2)` is the ad hoc bracket; the operation
`(1 + εX, 1 + εY) ↦ 1 + εXY` is not, as at `X = E₁₂`, `Y = E₂₁` the product `E₁₂E₂₁ = E₁₁` sends
`(0, 1)` to `(0, 0)` while `[E₁₂, E₂₁] = E₁₁ - E₂₂` sends it to `(0, -1)`. A predicate that read
the bracket as the product fails both halves; one that asked nothing fails the second.
Catalogue: nt-con-ad-hoc-lie-bracket-on-lie-g-via-a-faithful-representation. -/
theorem isAdHocLieBracket_glTwoRat :
    Representation.IsAdHocLieBracket (G := Module.generalLinearGroupFunctor ℚ (Fin 2 → ℚ)) (𝟙 _)
      (fun x y => ⟨_, glDual_mem_lieAlgebra (Fin 2 → ℚ)
        ⁅Representation.lieAlgebraToEnd (G := Module.generalLinearGroupFunctor ℚ (Fin 2 → ℚ))
          (𝟙 _) x, Representation.lieAlgebraToEnd (𝟙 _) y⁆⟩) ∧
    ¬ Representation.IsAdHocLieBracket (G := Module.generalLinearGroupFunctor ℚ (Fin 2 → ℚ))
      (𝟙 _) (fun x y => ⟨_, glDual_mem_lieAlgebra (Fin 2 → ℚ)
        (Representation.lieAlgebraToEnd (G := Module.generalLinearGroupFunctor ℚ (Fin 2 → ℚ))
          (𝟙 _) x * Representation.lieAlgebraToEnd (𝟙 _) y)⟩) := by
  refine ⟨isAdHocLieBracket_generalLinearGroupFunctor (Fin 2 → ℚ), fun hb => ?_⟩
  have hxy := hb.2 ⟨_, glDual_mem_lieAlgebra (Fin 2 → ℚ) e12⟩
    ⟨_, glDual_mem_lieAlgebra (Fin 2 → ℚ) e21⟩
  simp only [lieAlgebraToEnd_glDual] at hxy
  have h1 := congrArg (fun f : Module.End ℚ (Fin 2 → ℚ) => f (Pi.single 1 1) 1) hxy
  simp [Ring.lie_def, e12, e21] at h1

end AlgebraicGeometry.AffineGroupScheme.ReductiveExample
