import Canon.AlgebraicTopology.HomologyOrientation
import Canon.AlgebraicTopology.HomologyOrientationB
import Canon.Lemmas.CWComplex.Circle
import Canon.Lemmas.CWComplex.EulerPoincare
import Canon.Lemmas.SingularHomology.CokernelIso
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Lemmas.Topology.LowSpheres
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.CWComplex.Classical.Subcomplex

open Set DirectSum Topology CategoryTheory Limits

noncomputable section

namespace HomologyOrientationSanity

/-- The empty subcomplex of a finite CW space: carrier `∅`, no cells. -/
def emptySubcomplex (X : Type) [TopologicalSpace X] [FiniteCWSpace X] :
    RelCWComplex.Subcomplex (univ : Set X) :=
  CWComplex.Subcomplex.mk' (univ : Set X) ∅ (fun _ ↦ ∅)
    (fun _ i ↦ ((Set.mem_empty_iff_false _).1 i.2).elim) (by simp)

/-- The carrier of the empty subcomplex is `∅`. -/
theorem coe_emptySubcomplex (X : Type) [TopologicalSpace X] [FiniteCWSpace X] :
    (emptySubcomplex X : Set X) = ∅ := rfl

/-- The whole complex as a subcomplex: carrier `univ`, all cells. -/
def topSubcomplex (X : Type) [TopologicalSpace X] [FiniteCWSpace X] :
    RelCWComplex.Subcomplex (univ : Set X) :=
  RelCWComplex.skeletonLT (univ : Set X) ⊤

/-- The carrier of the whole complex as a subcomplex is `univ`. -/
theorem coe_topSubcomplex (X : Type) [TopologicalSpace X] [FiniteCWSpace X] :
    (topSubcomplex X : Set X) = univ := by
  unfold topSubcomplex
  exact RelCWComplex.skeletonLT_top

/-- The two-point space `Fin 2`, with Mathlib's discrete topology, is a finite CW complex with
two `0`-cells and no other cells. -/
instance finiteCWSpaceFin2 : FiniteCWSpace (Fin 2) :=
  let _ : CWComplex (univ : Set (Fin 2)) := CWComplex.ofDiscreteTopology
  have : RelCWComplex.FiniteDimensional (univ : Set (Fin 2)) :=
    ⟨Filter.eventually_atTop.2 ⟨1, fun m hm ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
      exact (inferInstance : IsEmpty PEmpty)⟩⟩
  have : RelCWComplex.FiniteType (univ : Set (Fin 2)) :=
    ⟨fun m ↦ by
      cases m with
      | zero => exact (Set.finite_univ (α := Fin 2)).to_subtype
      | succ k =>
        exact Finite.intro (n := 0)
          ⟨fun i ↦ PEmpty.elim i, Fin.elim0, fun i ↦ PEmpty.elim i, fun i ↦ Fin.elim0 i⟩⟩
  have := RelCWComplex.finite_of_finiteDimensional_finiteType (univ : Set (Fin 2))
  { }

/-- `H_n(X, X; ℝ) = 0`: the inclusion of `X` into itself is an isomorphism, so the quotient
complex vanishes. -/
theorem relativeHomology_isZero_of_eq_univ (X : TopCat.{0}) (A : Set X) (hA : A = Set.univ)
    (n : ℕ) : IsZero (X.relativeHomology ℝ A n) := by
  subst hA
  let f : TopCat.of (Set.univ : Set X) ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have : IsIso f :=
    ⟨TopCat.ofHom ⟨fun x => ⟨x, Set.mem_univ x⟩, continuous_id.subtype_mk _⟩, by ext; rfl,
      by ext; rfl⟩
  exact (HomologicalComplex.homologyFunctor _ _ n).map_isZero (isZero_cokernel_of_epi
    (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℝ)).obj
      (ModuleCat.of ℝ ℝ)).map f))

/-- `H_n(X, ∅; ℝ) ≅ H_n(X; ℝ)`: the singular chain complex of `∅` is zero. -/
def relativeHomologyEmptyIso (X : TopCat.{0}) (n : ℕ) :
    X.relativeHomology ℝ ∅ n ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
        (ModuleCat.of ℝ ℝ)).obj X := by
  have hZ : IsZero (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℝ)).obj
      (ModuleCat.of ℝ ℝ)).obj (TopCat.of (∅ : Set X))) := by
    refine IsZero.of_iso ?_
      (AlgebraicTopology.singularChainComplexFunctorIsoOfTotallyDisconnectedSpace _ _ _)
    rw [IsZero.iff_id_eq_zero]
    ext n : 1
    exact Sigma.hom_ext _ _ fun b => b.2.elim
  exact (HomologicalComplex.homologyFunctor _ _ n).mapIso
    (cokernelIsoOfEq (hZ.eq_of_src _ 0) ≪≫ cokernelZeroIsoTarget)

/-- A direct sum over `ℕ` whose summands vanish away from degree `0` is its summand in degree
`0`. -/
def directSumEquivZero (β : ℕ → Type) [∀ i, AddCommGroup (β i)] [∀ i, Module ℝ (β i)]
    (h : ∀ i, i ≠ 0 → Subsingleton (β i)) : (⨁ i, β i) ≃ₗ[ℝ] β 0 :=
  LinearEquiv.ofLinearMap (DirectSum.component ℝ ℕ β 0) (DirectSum.lof ℝ ℕ β 0)
    (LinearMap.ext fun x ↦ by simp)
    (DirectSum.linearMap_ext ℝ fun i ↦ LinearMap.ext fun x ↦ by
      rcases eq_or_ne i 0 with rfl | hi
      · simp
      · have := h i hi
        rw [Subsingleton.elim x 0]
        simp)

/-- `H_n(S⁰, ∅; ℝ) = 0` for `n ≠ 0`: `S⁰ = Fin 2` is totally disconnected. -/
theorem isZero_fin2_empty (n : ℕ) (hn : n ≠ 0) :
    IsZero ((TopCat.of (Fin 2)).relativeHomology ℝ (emptySubcomplex (Fin 2) : Set (Fin 2)) n) :=
  haveI : TotallyDisconnectedSpace (TopCat.of (Fin 2)) :=
    inferInstanceAs (TotallyDisconnectedSpace (Fin 2))
  (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (C := ModuleCat.{0} ℝ) (n := n) (R := ModuleCat.of ℝ ℝ) (X := TopCat.of (Fin 2)) hn).of_iso
    (relativeHomologyEmptyIso (TopCat.of (Fin 2)) n)

/-- `H_0(S⁰, ∅; ℝ) ≅ ℝ²`, the free module on the two points. -/
def fin2HZeroIso :
    (TopCat.of (Fin 2)).relativeHomology ℝ (emptySubcomplex (Fin 2) : Set (Fin 2)) 0 ≅
      ModuleCat.of ℝ (Fin 2 → ℝ) :=
  haveI : TotallyDisconnectedSpace (TopCat.of (Fin 2)) :=
    inferInstanceAs (TotallyDisconnectedSpace (Fin 2))
  haveI : Finite (TopCat.of (Fin 2)) := inferInstanceAs (Finite (Fin 2))
  relativeHomologyEmptyIso (TopCat.of (Fin 2)) 0 ≪≫
    AlgebraicTopology.singularHomologyFunctorZeroOfTotallyDisconnectedSpace
      (C := ModuleCat.{0} ℝ) (ModuleCat.of ℝ ℝ) (TopCat.of (Fin 2)) ≪≫
    (biproduct.isoCoproduct _).symm ≪≫ ModuleCat.biproductIsoPi _

/-- `H_∗(S⁰, ∅; ℝ) ≅ ℝ²`: only degree `0` survives. -/
def fin2Equiv :
    (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of (Fin 2))
      (emptySubcomplex (Fin 2) : Set (Fin 2)) i) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
  directSumEquivZero _ (fun i hi ↦ ModuleCat.subsingleton_of_isZero (isZero_fin2_empty i hi)) ≪≫ₗ
    fin2HZeroIso.toLinearEquiv

/-- `H_∗(S⁰, ∅; ℝ)` is finite-dimensional. -/
instance fin2_finite :
    Module.Finite ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of (Fin 2))
      (emptySubcomplex (Fin 2) : Set (Fin 2)) i) :=
  Module.Finite.equiv fin2Equiv.symm

/-- `H_∗(S⁰, ∅; ℝ)` has dimension `2`. -/
theorem finrank_fin2 :
    Module.finrank ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of (Fin 2))
      (emptySubcomplex (Fin 2) : Set (Fin 2)) i) = 2 := by
  rw [fin2Equiv.finrank_eq]
  simp

/-- The basis `(p₀, p₁)` of `H_∗(S⁰, ∅; ℝ)`, one vector for each point. -/
def fin2Basis :
    Module.Basis (Fin 2) ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of (Fin 2))
      (emptySubcomplex (Fin 2) : Set (Fin 2)) i) :=
  (Pi.basisFun ℝ (Fin 2)).map fin2Equiv.symm

/-- The basis `(p₁, p₀)`: the two points in the other order. -/
def fin2BasisSwap :
    Module.Basis (Fin 2) ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of (Fin 2))
      (emptySubcomplex (Fin 2) : Set (Fin 2)) i) :=
  fin2Basis.reindex (Equiv.swap 0 1)

/-- `Fin 2 ≃ Fin (finrank ℝ V)` at `S⁰`, from `finrank ℝ V = 2`. -/
def fin2Index :
    Fin 2 ≃ Fin (Module.finrank ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of (Fin 2))
      (emptySubcomplex (Fin 2) : Set (Fin 2)) i)) :=
  finCongr finrank_fin2.symm

/-- Swapping the two vectors of `(p₀, p₁)` reverses the orientation: the change of basis is the
swap matrix, of determinant `−1`. -/
theorem fin2BasisSwap_orientation : fin2BasisSwap.orientation = -fin2Basis.orientation := by
  rw [← Module.Basis.orientation_ne_iff_eq_neg, Ne, Module.Basis.orientation_eq_iff_det_pos,
    not_lt, Module.Basis.det_apply, Matrix.det_fin_two]
  simp [fin2BasisSwap, Module.Basis.toMatrix_apply]

/-- `H_n(Fin 2, Fin 2; ℝ) = 0`. -/
theorem isZero_fin2_top (n : ℕ) :
    IsZero ((TopCat.of (Fin 2)).relativeHomology ℝ (topSubcomplex (Fin 2) : Set (Fin 2)) n) :=
  relativeHomology_isZero_of_eq_univ _ _ (coe_topSubcomplex (Fin 2)) n

/-- `H_∗(Fin 2, Fin 2; ℝ) = 0`. -/
instance fin2Top_subsingleton :
    Subsingleton (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of (Fin 2))
      (topSubcomplex (Fin 2) : Set (Fin 2)) i) :=
  ⟨fun _ _ ↦ DirectSum.ext fun i ↦
    (ModuleCat.subsingleton_of_isZero (isZero_fin2_top i)).elim _ _⟩

/-- `H_∗(Fin 2, Fin 2; ℝ)` is finite-dimensional. -/
instance fin2Top_finite :
    Module.Finite ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of (Fin 2))
      (topSubcomplex (Fin 2) : Set (Fin 2)) i) :=
  inferInstance

/-- `H_∗(Fin 2, Fin 2; ℝ)` has dimension `0`. -/
theorem finrank_fin2Top :
    Module.finrank ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of (Fin 2))
      (topSubcomplex (Fin 2) : Set (Fin 2)) i) = 0 :=
  Module.finrank_zero_of_subsingleton

/-- `Fin (finrank ℝ V)` is empty for `V = H_∗(Fin 2, Fin 2; ℝ)`; it is not `Fin 0` by
definition, so the instance comes from `finrank_fin2Top`. -/
instance fin2Top_isEmpty :
    IsEmpty (Fin (Module.finrank ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of (Fin 2))
      (topSubcomplex (Fin 2) : Set (Fin 2)) i))) := by
  rw [finrank_fin2Top]
  infer_instance

/-- For every finite CW-pair with finite-dimensional `V`, `ω ≠ −ω`; this covers `V = 0`. -/
theorem ne_neg (X : Type) [TopologicalSpace X] [FiniteCWSpace X]
    (Y : RelCWComplex.Subcomplex (univ : Set X))
    [Module.Finite ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of X) (Y : Set X) i)]
    (ω : Topology.HomologyOrientation X Y) : ω ≠ -ω :=
  Module.Ray.ne_neg_self ω

/-- Every finite CW-pair with finite-dimensional `V` has exactly two homology orientations,
`ω₀` (from `Module.finBasis`) and `−ω₀`; when `V = 0` these are `±positiveOrientation`. -/
theorem natCard_eq_two (X : Type) [TopologicalSpace X] [FiniteCWSpace X]
    (Y : RelCWComplex.Subcomplex (univ : Set X))
    [Module.Finite ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of X) (Y : Set X) i)] :
    Nat.card (Topology.HomologyOrientation X Y) = 2 := by
  let ω₀ : Topology.HomologyOrientation X Y :=
    (Module.finBasis ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of X) (Y : Set X) i)).orientation
  refine Nat.card_eq_two_iff.2 ⟨ω₀, -ω₀, ne_neg X Y ω₀, ?_⟩
  ext ω
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  exact Orientation.eq_or_eq_neg ω ω₀ (Fintype.card_fin _)

/-- Two CW structures `c₁, c₂` on `X` and subcomplexes `Y₁` (of `c₁`) and `Y₂` (of `c₂`) with the
same carrier give the same type of homology orientations. -/
theorem type_eq_of_coe_eq (X : Type) [TopologicalSpace X] (c₁ c₂ : FiniteCWSpace X)
    (Y₁ : letI := c₁; RelCWComplex.Subcomplex (univ : Set X))
    (Y₂ : letI := c₂; RelCWComplex.Subcomplex (univ : Set X))
    [letI := c₁; Module.Finite ℝ
      (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of X) (Y₁ : Set X) i)]
    [letI := c₂; Module.Finite ℝ
      (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of X) (Y₂ : Set X) i)]
    (h : (letI := c₁; (Y₁ : Set X)) = (letI := c₂; (Y₂ : Set X))) :
    (letI := c₁; Topology.HomologyOrientation X Y₁) =
      (letI := c₂; Topology.HomologyOrientation X Y₂) :=
  congrArg (fun A : Set X ↦
    Orientation ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of X) A i)
      (Fin (Module.finrank ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of X) A i)))) h

/-- The homology orientations of a finite CW space `X`: those of the pair `(X, ∅)`. -/
abbrev absolute (X : Type) [TopologicalSpace X] [FiniteCWSpace X]
    [Module.Finite ℝ
      (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of X) (emptySubcomplex X : Set X) i)] :
    Type :=
  Topology.HomologyOrientation X (emptySubcomplex X)

/-- The absolute case is the pair with the empty subcomplex, whose carrier is `∅`. -/
theorem absolute_eq (X : Type) [TopologicalSpace X] [FiniteCWSpace X]
    [Module.Finite ℝ
      (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of X) (emptySubcomplex X : Set X) i)] :
    absolute X = Topology.HomologyOrientation X (emptySubcomplex X) ∧
      (emptySubcomplex X : Set X) = ∅ :=
  ⟨rfl, rfl⟩

/-- At `S⁰`, the basis `(p₁, p₀)` gives the orientation opposite to `(p₀, p₁)`. -/
theorem orientation_swap_eq_neg :
    @Eq (Topology.HomologyOrientation (Fin 2) (emptySubcomplex (Fin 2)))
      (fin2BasisSwap.reindex fin2Index).orientation
      (-(fin2Basis.reindex fin2Index).orientation) := by
  rw [Module.Basis.orientation_reindex, Module.Basis.orientation_reindex,
    fin2BasisSwap_orientation, Orientation.reindex_neg]

/-- At `S⁰`, the bases `(p₁, p₀)` and `(p₀, p₁)` give different homology orientations. -/
theorem orientation_swap_ne :
    @Ne (Topology.HomologyOrientation (Fin 2) (emptySubcomplex (Fin 2)))
      (fin2BasisSwap.reindex fin2Index).orientation
      (fin2Basis.reindex fin2Index).orientation := fun h ↦
  ne_neg (Fin 2) (emptySubcomplex (Fin 2)) _ (h.symm.trans orientation_swap_eq_neg)

/-- At `S⁰`, negating `p₁` negates the homology orientation (an instance of the source's rule
for how `ω_L` changes sign). -/
theorem orientation_neg_second :
    @Eq (Topology.HomologyOrientation (Fin 2) (emptySubcomplex (Fin 2)))
      ((fin2Basis.reindex fin2Index).unitsSMul (Function.update 1 (fin2Index 1) (-1))).orientation
      (-(fin2Basis.reindex fin2Index).orientation) :=
  Module.Basis.orientation_neg_single _ _

/-- At `S⁰`, the orientation of `(p₀, p₁)` reindexed to `Fin (finrank ℝ V)` is a homology
orientation, and it is the reindexed orientation of `(p₀, p₁)`. -/
theorem fin2_orientation_reindex :
    @Eq (Topology.HomologyOrientation (Fin 2) (emptySubcomplex (Fin 2)))
      (fin2Basis.reindex fin2Index).orientation
      (Orientation.reindex ℝ _ fin2Index fin2Basis.orientation) :=
  Module.Basis.orientation_reindex _ _

/-- For every finite CW-pair and every finite basis `b` of `V`, the orientation of `b`
reindexed to `Fin (finrank ℝ V)` is a homology orientation, and negating one vector of `b`
gives its negative. -/
theorem basis_orientation_neg_single (X : Type) [TopologicalSpace X] [FiniteCWSpace X]
    (Y : RelCWComplex.Subcomplex (univ : Set X))
    [Module.Finite ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of X) (Y : Set X) i)]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of X) (Y : Set X) i))
    (j : ι) :
    @Eq (Topology.HomologyOrientation X Y)
      ((b.unitsSMul (Function.update 1 j (-1))).reindex
        (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm)).orientation
      (-(b.reindex (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm)).orientation) := by
  rw [Module.Basis.orientation_reindex, Module.Basis.orientation_reindex,
    Module.Basis.orientation_neg_single, Orientation.reindex_neg]

/-- The pair `(Fin 2, Fin 2)`, with `V = 0`, has two homology orientations. -/
theorem natCard_fin2Top :
    Nat.card (Topology.HomologyOrientation (Fin 2) (topSubcomplex (Fin 2))) = 2 :=
  natCard_eq_two (Fin 2) (topSubcomplex (Fin 2))

/-- At `(Fin 2, Fin 2)`, the empty basis gives `positiveOrientation`. -/
theorem fin2Top_empty_basis_orientation :
    @Eq (Topology.HomologyOrientation (Fin 2) (topSubcomplex (Fin 2)))
      (Module.Basis.empty _ :
        Module.Basis _ ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of (Fin 2))
          (topSubcomplex (Fin 2) : Set (Fin 2)) i)).orientation
      positiveOrientation :=
  Module.Basis.orientation_isEmpty _

/-- At `(Fin 2, Fin 2)`, `positiveOrientation ≠ −positiveOrientation`. -/
theorem fin2Top_positive_ne_neg :
    @Ne (Topology.HomologyOrientation (Fin 2) (topSubcomplex (Fin 2)))
      positiveOrientation (-positiveOrientation) :=
  ne_neg (Fin 2) (topSubcomplex (Fin 2)) _

/-- For every finite CW-pair, a representative form `f` of a homology orientation is homogeneous
of degree `dim V = dim H_∗(X, Y; ℝ)`: `f (c • v) = c ^ dim V • f v`. The family `v` is typed by
the orientation itself, so the degree is that of the space the type orients. At `(Fin 2, Fin 2)`,
where `V = 0`, this says `f (0 • v) = f v`; an orientation of `H_∗(Fin 2, ∅; ℝ) = ℝ²` fails it. -/
theorem someVector_smul (X : Type) [TopologicalSpace X] [FiniteCWSpace X]
    (Y : RelCWComplex.Subcomplex (univ : Set X))
    [Module.Finite ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of X) (Y : Set X) i)]
    (ω : Topology.HomologyOrientation X Y) (v : _) (c : ℝ) :
    Module.Ray.someVector ω (c • v) =
      c ^ Module.finrank ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of X) (Y : Set X) i) •
        Module.Ray.someVector ω v := by
  have h := (Module.Ray.someVector ω).toMultilinearMap.map_smul_univ (fun _ ↦ c) v
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  exact h

/-- The one-point space `Fin 1`, with Mathlib's discrete topology, is a finite CW complex with
one `0`-cell and no other cells. -/
instance finiteCWSpaceFin1 : FiniteCWSpace (Fin 1) :=
  let _ : CWComplex (univ : Set (Fin 1)) := CWComplex.ofDiscreteTopology
  have : RelCWComplex.FiniteDimensional (univ : Set (Fin 1)) :=
    ⟨Filter.eventually_atTop.2 ⟨1, fun m hm ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
      exact (inferInstance : IsEmpty PEmpty)⟩⟩
  have : RelCWComplex.FiniteType (univ : Set (Fin 1)) :=
    ⟨fun m ↦ by
      cases m with
      | zero => exact (Set.finite_univ (α := Fin 1)).to_subtype
      | succ k =>
        exact Finite.intro (n := 0)
          ⟨fun i ↦ PEmpty.elim i, Fin.elim0, fun i ↦ PEmpty.elim i, fun i ↦ Fin.elim0 i⟩⟩
  have := RelCWComplex.finite_of_finiteDimensional_finiteType (univ : Set (Fin 1))
  { }

/-- `H_n(pt, ∅; ℝ) = 0` for `n ≠ 0`: the point is totally disconnected. -/
theorem isZero_fin1_empty (n : ℕ) (hn : n ≠ 0) :
    IsZero ((TopCat.of (Fin 1)).relativeHomology ℝ (emptySubcomplex (Fin 1) : Set (Fin 1)) n) :=
  haveI : TotallyDisconnectedSpace (TopCat.of (Fin 1)) :=
    inferInstanceAs (TotallyDisconnectedSpace (Fin 1))
  (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (C := ModuleCat.{0} ℝ) (n := n) (R := ModuleCat.of ℝ ℝ) (X := TopCat.of (Fin 1)) hn).of_iso
    (relativeHomologyEmptyIso (TopCat.of (Fin 1)) n)

/-- `H_0(pt, ∅; ℝ) ≅ ℝ`, the free module on the one point. -/
def fin1HZeroIso :
    (TopCat.of (Fin 1)).relativeHomology ℝ (emptySubcomplex (Fin 1) : Set (Fin 1)) 0 ≅
      ModuleCat.of ℝ (Fin 1 → ℝ) :=
  haveI : TotallyDisconnectedSpace (TopCat.of (Fin 1)) :=
    inferInstanceAs (TotallyDisconnectedSpace (Fin 1))
  haveI : Finite (TopCat.of (Fin 1)) := inferInstanceAs (Finite (Fin 1))
  relativeHomologyEmptyIso (TopCat.of (Fin 1)) 0 ≪≫
    AlgebraicTopology.singularHomologyFunctorZeroOfTotallyDisconnectedSpace
      (C := ModuleCat.{0} ℝ) (ModuleCat.of ℝ ℝ) (TopCat.of (Fin 1)) ≪≫
    (biproduct.isoCoproduct _).symm ≪≫ ModuleCat.biproductIsoPi _

/-- `H_∗(pt, ∅; ℝ) ≅ ℝ`: only degree `0` survives. -/
def fin1Equiv :
    (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of (Fin 1))
      (emptySubcomplex (Fin 1) : Set (Fin 1)) i) ≃ₗ[ℝ] (Fin 1 → ℝ) :=
  directSumEquivZero _ (fun i hi ↦ ModuleCat.subsingleton_of_isZero (isZero_fin1_empty i hi)) ≪≫ₗ
    fin1HZeroIso.toLinearEquiv

/-- `H_∗(pt, ∅; ℝ)` is finite-dimensional. -/
instance fin1_finite :
    Module.Finite ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of (Fin 1))
      (emptySubcomplex (Fin 1) : Set (Fin 1)) i) :=
  Module.Finite.equiv fin1Equiv.symm

/-- A basis of `H_∗(pt, ∅; ℝ)`: the standard basis carried along `fin1Equiv.symm`; that it is
the class of the point is not shown here. -/
def fin1Basis :
    Module.Basis (Fin 1) ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of (Fin 1))
      (emptySubcomplex (Fin 1) : Set (Fin 1)) i) :=
  (Pi.basisFun ℝ (Fin 1)).map fin1Equiv.symm

/-- The point with the empty subcomplex is a finite CW-pair whose real homology
`V = H_∗(pt, ∅; ℝ)` has dimension `1`: a pair on the domain with `V ≠ 0`. -/
theorem finrank_point :
    Module.finrank ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of (Fin 1))
      (emptySubcomplex (Fin 1) : Set (Fin 1)) i) = 1 := by
  rw [fin1Equiv.finrank_eq]
  simp

/-- `Fin 1 ≃ Fin (finrank ℝ V)` at the point, from `finrank ℝ V = 1`. -/
def fin1Index :
    Fin 1 ≃ Fin (Module.finrank ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of (Fin 1))
      (emptySubcomplex (Fin 1) : Set (Fin 1)) i)) :=
  finCongr finrank_point.symm

/-- At the point with the empty subcomplex, negating the basis vector negates the
homology orientation that it gives. -/
theorem point_orientation_neg :
    @Eq (Topology.HomologyOrientation (Fin 1) (emptySubcomplex (Fin 1)))
      ((fin1Basis.reindex fin1Index).unitsSMul (Function.update 1 (fin1Index 0) (-1))).orientation
      (-(fin1Basis.reindex fin1Index).orientation) :=
  Module.Basis.orientation_neg_single _ _

/-- The point with the empty subcomplex has exactly two homology orientations. -/
theorem natCard_point :
    Nat.card (Topology.HomologyOrientation (Fin 1) (emptySubcomplex (Fin 1))) = 2 :=
  natCard_eq_two (Fin 1) (emptySubcomplex (Fin 1))

/-- The circle `ℝ / ℤ`, with one vertex and one edge, is a finite CW complex. -/
instance finiteCWSpaceCircle : FiniteCWSpace UnitAddCircle :=
  letI : CWComplex (univ : Set UnitAddCircle) := UnitAddCircle.cwComplex
  haveI : RelCWComplex.Finite (univ : Set UnitAddCircle) := UnitAddCircle.finite_cwComplex
  { }

/-- The circle `ℝ / ℤ` is the unit sphere of the Euclidean plane. -/
def circleHomeo : UnitAddCircle ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 :=
  (AddCircle.homeomorphCircle one_ne_zero).trans Circle.homeomorphSphere

/-- `H_n(S¹, ∅; ℝ)` is the singular homology of the unit sphere of the Euclidean plane. -/
def circleHIso (n : ℕ) :
    (TopCat.of UnitAddCircle).relativeHomology ℝ
        (emptySubcomplex UnitAddCircle : Set UnitAddCircle) n ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
        (ModuleCat.of ℝ ℝ)).obj
          (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1)) :=
  relativeHomologyEmptyIso (TopCat.of UnitAddCircle) n ≪≫
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
      (ModuleCat.of ℝ ℝ)).mapIso (TopCat.isoOfHomeo circleHomeo)

/-- The summand of degree `i` has no component in a degree `j ≠ i`. -/
theorem component_lof_of_ne (β : ℕ → Type) [∀ i, AddCommGroup (β i)] [∀ i, Module ℝ (β i)]
    {i j : ℕ} (h : j ≠ i) (x : β i) :
    DirectSum.component ℝ ℕ β j (DirectSum.lof ℝ ℕ β i x) = 0 :=
  DirectSum.of_eq_of_ne i j x h

/-- A direct sum over `ℕ` whose summands vanish away from the degrees `0` and `1` is the product
of its summands in degrees `0` and `1`. -/
def directSumEquivProd (β : ℕ → Type) [∀ i, AddCommGroup (β i)] [∀ i, Module ℝ (β i)]
    (h : ∀ i, i ≠ 0 → i ≠ 1 → Subsingleton (β i)) : (⨁ i, β i) ≃ₗ[ℝ] β 0 × β 1 :=
  have h01 (x : β 1) : DirectSum.component ℝ ℕ β 0 (DirectSum.lof ℝ ℕ β 1 x) = 0 :=
    component_lof_of_ne β zero_ne_one x
  have h10 (x : β 0) : DirectSum.component ℝ ℕ β 1 (DirectSum.lof ℝ ℕ β 0 x) = 0 :=
    component_lof_of_ne β one_ne_zero x
  LinearEquiv.ofLinearMap
    ((DirectSum.component ℝ ℕ β 0).prod (DirectSum.component ℝ ℕ β 1))
    ((DirectSum.lof ℝ ℕ β 0).coprod (DirectSum.lof ℝ ℕ β 1))
    (LinearMap.ext fun x ↦ by simp [h01, h10])
    (DirectSum.linearMap_ext ℝ fun i ↦ LinearMap.ext fun x ↦ by
      rcases eq_or_ne i 0 with rfl | h0
      · simp [h10]
      rcases eq_or_ne i 1 with rfl | h1
      · simp [h01]
      · have := h i h0 h1
        rw [Subsingleton.elim x 0]
        simp)

/-- `H_n(S¹, ∅; ℝ) = 0` for `n ≠ 0, 1`. -/
theorem isZero_circle_empty (n : ℕ) (h0 : n ≠ 0) (h1 : n ≠ 1) :
    IsZero ((TopCat.of UnitAddCircle).relativeHomology ℝ
      (emptySubcomplex UnitAddCircle : Set UnitAddCircle) n) :=
  (AlgebraicTopology.isZero_singularHomologyFunctor_sphere h0 h1).of_iso (circleHIso n)

/-- `H_1(S¹, ∅; ℝ) ≅ ℝ`. -/
theorem nonempty_circleHOne :
    Nonempty ((TopCat.of UnitAddCircle).relativeHomology ℝ
      (emptySubcomplex UnitAddCircle : Set UnitAddCircle) 1 ≃ₗ[ℝ] ℝ) := by
  obtain ⟨e⟩ := AlgebraicTopology.nonempty_singularHomology_sphere_linearEquiv
    (ModuleCat.of ℝ ℝ) (d := 1) one_ne_zero
  exact ⟨(circleHIso 1).toLinearEquiv ≪≫ₗ e⟩

/-- `H_0(S¹, ∅; ℝ) ≅ ℝ`. -/
theorem nonempty_circleHZero :
    Nonempty ((TopCat.of UnitAddCircle).relativeHomology ℝ
      (emptySubcomplex UnitAddCircle : Set UnitAddCircle) 0 ≃ₗ[ℝ] ℝ) := by
  obtain ⟨e⟩ := AlgebraicTopology.nonempty_singularHomology_zero_sphere_linearEquiv
    (ModuleCat.of ℝ ℝ) (d := 1) one_ne_zero
  exact ⟨(circleHIso 0).toLinearEquiv ≪≫ₗ e⟩

/-- `H_∗(S¹, ∅; ℝ) ≅ H_0 × H_1`. -/
def circleEquiv :
    (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of UnitAddCircle)
      (emptySubcomplex UnitAddCircle : Set UnitAddCircle) i) ≃ₗ[ℝ]
      TopCat.relativeHomology ℝ (TopCat.of UnitAddCircle)
          (emptySubcomplex UnitAddCircle : Set UnitAddCircle) 0 ×
        TopCat.relativeHomology ℝ (TopCat.of UnitAddCircle)
          (emptySubcomplex UnitAddCircle : Set UnitAddCircle) 1 :=
  directSumEquivProd _ fun i h0 h1 ↦
    ModuleCat.subsingleton_of_isZero (isZero_circle_empty i h0 h1)

/-- `H_∗(S¹, ∅; ℝ)` is finite-dimensional. -/
instance circle_finite :
    Module.Finite ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of UnitAddCircle)
      (emptySubcomplex UnitAddCircle : Set UnitAddCircle) i) := by
  obtain ⟨e₀⟩ := nonempty_circleHZero
  obtain ⟨e₁⟩ := nonempty_circleHOne
  exact Module.Finite.equiv (circleEquiv ≪≫ₗ e₀.prodCongr e₁).symm

/-- The circle has homology in a positive degree: `H_1(S¹, ∅; ℝ)` has dimension `1`, and so has
`H_0(S¹, ∅; ℝ)`. -/
theorem finrank_circle_degree :
    Module.finrank ℝ (TopCat.relativeHomology ℝ (TopCat.of UnitAddCircle)
      (emptySubcomplex UnitAddCircle : Set UnitAddCircle) 0) = 1 ∧
    Module.finrank ℝ (TopCat.relativeHomology ℝ (TopCat.of UnitAddCircle)
      (emptySubcomplex UnitAddCircle : Set UnitAddCircle) 1) = 1 := by
  obtain ⟨e₀⟩ := nonempty_circleHZero
  obtain ⟨e₁⟩ := nonempty_circleHOne
  exact ⟨by rw [e₀.finrank_eq, Module.finrank_self], by rw [e₁.finrank_eq, Module.finrank_self]⟩

/-- The space `V = H_∗(S¹, ∅; ℝ)` that a homology orientation of the circle orients has
dimension `2`: it is the sum over all degrees, `H_0 ⊕ H_1`, and not `H_0` alone, of dimension
`1`. -/
theorem finrank_circle :
    Module.finrank ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of UnitAddCircle)
      (emptySubcomplex UnitAddCircle : Set UnitAddCircle) i) = 2 := by
  obtain ⟨e₀⟩ := nonempty_circleHZero
  obtain ⟨e₁⟩ := nonempty_circleHOne
  rw [(circleEquiv ≪≫ₗ e₀.prodCongr e₁).finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- `Fin 2 ≃ Fin (finrank ℝ V)` at the circle, from `finrank ℝ V = 2`. -/
def circleIndex :
    Fin 2 ≃ Fin (Module.finrank ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of UnitAddCircle)
      (emptySubcomplex UnitAddCircle : Set UnitAddCircle) i)) :=
  finCongr finrank_circle.symm

/-- At the circle, a nonzero class `h₀` of degree `0` and a nonzero class `h₁` of degree `1`
form a basis `(h₀, h₁)` of `V = H_∗(S¹, ∅; ℝ)`. -/
def circleBasis
    (h₀ : TopCat.relativeHomology ℝ (TopCat.of UnitAddCircle)
      (emptySubcomplex UnitAddCircle : Set UnitAddCircle) 0)
    (h₁ : TopCat.relativeHomology ℝ (TopCat.of UnitAddCircle)
      (emptySubcomplex UnitAddCircle : Set UnitAddCircle) 1) (hh₀ : h₀ ≠ 0) (hh₁ : h₁ ≠ 0) :
    Module.Basis (Fin 2) ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of UnitAddCircle)
      (emptySubcomplex UnitAddCircle : Set UnitAddCircle) i) :=
  basisOfLinearIndependentOfCardEqFinrank
    (b := ![DirectSum.lof ℝ ℕ _ 0 h₀, DirectSum.lof ℝ ℕ _ 1 h₁])
    (LinearIndependent.pair_iff.2 fun s t hst ↦ by
      have e0 := congrArg (DirectSum.component ℝ ℕ _ 0) hst
      have e1 := congrArg (DirectSum.component ℝ ℕ _ 1) hst
      have h01 := component_lof_of_ne (fun i ↦ TopCat.relativeHomology ℝ
        (TopCat.of UnitAddCircle) (emptySubcomplex UnitAddCircle : Set UnitAddCircle) i)
        zero_ne_one h₁
      have h10 := component_lof_of_ne (fun i ↦ TopCat.relativeHomology ℝ
        (TopCat.of UnitAddCircle) (emptySubcomplex UnitAddCircle : Set UnitAddCircle) i)
        one_ne_zero h₀
      simp only [map_add, map_smul, map_zero, DirectSum.component.lof_self, h01, h10, smul_zero,
        add_zero, zero_add] at e0 e1
      exact ⟨(smul_eq_zero.1 e0).resolve_right hh₀, (smul_eq_zero.1 e1).resolve_right hh₁⟩)
    (by rw [finrank_circle, Fintype.card_fin])

/-- The two vectors of `circleBasis h₀ h₁`: the class `h₀` in degree `0` and the class `h₁` in
degree `1`. -/
theorem circleBasis_apply
    (h₀ : TopCat.relativeHomology ℝ (TopCat.of UnitAddCircle)
      (emptySubcomplex UnitAddCircle : Set UnitAddCircle) 0)
    (h₁ : TopCat.relativeHomology ℝ (TopCat.of UnitAddCircle)
      (emptySubcomplex UnitAddCircle : Set UnitAddCircle) 1) (hh₀ : h₀ ≠ 0) (hh₁ : h₁ ≠ 0) :
    ⇑(circleBasis h₀ h₁ hh₀ hh₁) = ![DirectSum.lof ℝ ℕ _ 0 h₀, DirectSum.lof ℝ ℕ _ 1 h₁] :=
  coe_basisOfLinearIndependentOfCardEqFinrank _ _

/-- At the circle, the basis `circleBasis h₀ h₁` of `V` consists of the class `h₀` of degree `0`
and the class `h₁` of degree `1`, and the homology orientation that it gives is reversed when
the class of degree `1` is negated: the degree `1` part of `V` takes part in the orientation. -/
theorem circle_orientation_neg_degree_one
    (h₀ : TopCat.relativeHomology ℝ (TopCat.of UnitAddCircle)
      (emptySubcomplex UnitAddCircle : Set UnitAddCircle) 0)
    (h₁ : TopCat.relativeHomology ℝ (TopCat.of UnitAddCircle)
      (emptySubcomplex UnitAddCircle : Set UnitAddCircle) 1) (hh₀ : h₀ ≠ 0) (hh₁ : h₁ ≠ 0) :
    ⇑(circleBasis h₀ h₁ hh₀ hh₁) = ![DirectSum.lof ℝ ℕ _ 0 h₀, DirectSum.lof ℝ ℕ _ 1 h₁] ∧
    @Eq (Topology.HomologyOrientation UnitAddCircle (emptySubcomplex UnitAddCircle))
      ((circleBasis h₀ (-h₁) hh₀ (neg_ne_zero.2 hh₁)).reindex circleIndex).orientation
      (-((circleBasis h₀ h₁ hh₀ hh₁).reindex circleIndex).orientation) := by
  refine ⟨circleBasis_apply h₀ h₁ hh₀ hh₁, ?_⟩
  rw [Module.Basis.orientation_reindex, Module.Basis.orientation_reindex,
    show circleBasis h₀ (-h₁) hh₀ (neg_ne_zero.2 hh₁) =
      (circleBasis h₀ h₁ hh₀ hh₁).unitsSMul (Function.update 1 1 (-1)) from
      Module.Basis.eq_of_apply_eq fun i ↦ by
        fin_cases i <;> simp [circleBasis_apply, Module.Basis.unitsSMul_apply],
    Module.Basis.orientation_neg_single, Orientation.reindex_neg]

/-- The circle has homology in a positive degree: `H_0(S¹, ∅; ℝ)` and `H_1(S¹, ∅; ℝ)` are lines,
`V = H_0 ⊕ H_1` is a plane, and the circle has exactly two homology orientations. -/
theorem natCard_circle :
    Module.finrank ℝ (TopCat.relativeHomology ℝ (TopCat.of UnitAddCircle)
      (emptySubcomplex UnitAddCircle : Set UnitAddCircle) 0) = 1 ∧
    Module.finrank ℝ (TopCat.relativeHomology ℝ (TopCat.of UnitAddCircle)
      (emptySubcomplex UnitAddCircle : Set UnitAddCircle) 1) = 1 ∧
    Module.finrank ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of UnitAddCircle)
      (emptySubcomplex UnitAddCircle : Set UnitAddCircle) i) = 2 ∧
    Nat.card (Topology.HomologyOrientation UnitAddCircle (emptySubcomplex UnitAddCircle)) = 2 :=
  ⟨finrank_circle_degree.1, finrank_circle_degree.2, finrank_circle,
    natCard_eq_two UnitAddCircle (emptySubcomplex UnitAddCircle)⟩

/-- At the circle, a representative form of a homology orientation is homogeneous of degree
`2 = dim H_0 + dim H_1`. -/
theorem circle_someVector_smul
    (ω : Topology.HomologyOrientation UnitAddCircle (emptySubcomplex UnitAddCircle)) (v : _)
    (c : ℝ) : Module.Ray.someVector ω (c • v) = c ^ 2 • Module.Ray.someVector ω v :=
  (someVector_smul UnitAddCircle (emptySubcomplex UnitAddCircle) ω v c).trans
    (congrArg (fun n : ℕ ↦ c ^ n • Module.Ray.someVector ω v) finrank_circle)

/-- For every finite CW-pair, two bases of `V` indexed by `Fin (dim V)` give the same homology
orientation exactly when the determinant of the second in the first is positive. -/
theorem basis_orientation_eq_iff_det_pos (X : Type) [TopologicalSpace X] [FiniteCWSpace X]
    (Y : RelCWComplex.Subcomplex (univ : Set X))
    [Module.Finite ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of X) (Y : Set X) i)]
    (e f : Module.Basis
      (Fin (Module.finrank ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of X) (Y : Set X) i)))
      ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of X) (Y : Set X) i)) :
    @Eq (Topology.HomologyOrientation X Y) e.orientation f.orientation ↔ 0 < e.det f :=
  Module.Basis.orientation_eq_iff_det_pos e f

/-- For every finite CW-pair with `V ≠ 0`, every homology orientation is the orientation of a
basis of `V`. -/
theorem exists_basis_orientation_eq (X : Type) [TopologicalSpace X] [FiniteCWSpace X]
    (Y : RelCWComplex.Subcomplex (univ : Set X))
    [Module.Finite ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of X) (Y : Set X) i)]
    [Nontrivial (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of X) (Y : Set X) i)]
    (ω : Topology.HomologyOrientation X Y) :
    ∃ e : Module.Basis
        (Fin (Module.finrank ℝ
          (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of X) (Y : Set X) i)))
        ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of X) (Y : Set X) i),
      e.orientation = ω :=
  haveI : Nonempty (Fin (Module.finrank ℝ
      (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of X) (Y : Set X) i))) :=
    ⟨⟨0, Module.finrank_pos⟩⟩
  ⟨(Module.finBasis ℝ _).adjustToOrientation ω, Module.Basis.orientation_adjustToOrientation _ _⟩

/-- A direct sum over `ℕ` of finite-dimensional real vector spaces that vanish from some degree
on is finite-dimensional. -/
theorem finite_directSum_of_subsingleton (β : ℕ → Type) [∀ i, AddCommGroup (β i)]
    [∀ i, Module ℝ (β i)] (N : ℕ) (hfin : ∀ i, Module.Finite ℝ (β i))
    (hz : ∀ i, N ≤ i → Subsingleton (β i)) : Module.Finite ℝ (⨁ i, β i) := by
  refine Module.Finite.of_injective
    (LinearMap.pi fun i : Fin N ↦ DirectSum.component ℝ ℕ β i) fun x y hxy ↦ ?_
  refine DirectSum.ext_component ℝ fun i ↦ ?_
  by_cases hi : i < N
  · exact congrFun hxy ⟨i, hi⟩
  · exact (hz i (not_lt.1 hi)).elim _ _

/-- The middle term of an exact sequence `M₁ → M₂ → M₃` of real vector spaces with
finite-dimensional ends is finite-dimensional. -/
theorem finite_of_exact {M₁ M₂ M₃ : Type} [AddCommGroup M₁] [Module ℝ M₁] [AddCommGroup M₂]
    [Module ℝ M₂] [AddCommGroup M₃] [Module ℝ M₃] [Module.Finite ℝ M₁] [Module.Finite ℝ M₃]
    (f : M₁ →ₗ[ℝ] M₂) (g : M₂ →ₗ[ℝ] M₃) (h : ∀ z, g z = 0 → ∃ x, f x = z) :
    Module.Finite ℝ M₂ := by
  have hle : LinearMap.ker g ≤ LinearMap.range f := fun z hz ↦ h z hz
  have h1 : Module.Finite ℝ (LinearMap.ker g) :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have h2 : Module.Finite ℝ (M₂ ⧸ LinearMap.ker g) :=
    Module.Finite.equiv g.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g)

/-- `H_k(X, A; ℝ)` is the relative homology of the pair of subsets `A ⊆ univ` of `X`, in the
form for which the exact sequence of a pair is proved. -/
def pairIso (X : Type) [TopologicalSpace X] (A : Set X) (k : ℕ) :
    (TopCat.of X).relativeHomology ℝ A k ≅
      AlgebraicTopology.relativeHomology ℝ Set.univ A (Set.subset_univ A) k :=
  AlgebraicTopology.homologyCokernelIsoOfIso
    (ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso
    (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X)))
    (TopCat.ofHom (AlgebraicTopology.restrictPair (ContinuousMap.id X)
      fun _ hx => Set.subset_univ A hx))
    (Iso.refl _) (TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of ↥(Set.univ : Set X))
      (Homeomorph.Set.univ X).symm) rfl k

open AlgebraicTopology in
/-- The map from absolute to relative homology is surjective in degree `0`. -/
theorem surjective_fromAbsolute_zero {X : Type} [TopologicalSpace X] (A B : Set X) (h : B ⊆ A) :
    Function.Surjective (relativeHomology.fromAbsolute ℝ A B h 0).hom := fun z ↦ by
  obtain ⟨c, -, rfl⟩ := exists_cycleClass ℝ 0 z
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((toRelativeChainComplex ℝ A B h).f 0)).1 inferInstance c
  exact ⟨_, relativeHomology.fromAbsolute_cycleClass ℝ A B h 0 x (isCycle_zero ℝ x)⟩

open AlgebraicTopology in
/-- The relative homology of a pair `B ⊆ A` is finite-dimensional in every degree when the
homology of `A` and of `B` is. -/
theorem finite_relativeHomology {X : Type} [TopologicalSpace X] (A B : Set X) (h : B ⊆ A)
    (hA : ∀ k, Module.Finite ℝ ((singularChainComplexB ℝ A).homology k))
    (hB : ∀ k, Module.Finite ℝ ((singularChainComplexB ℝ B).homology k)) (k : ℕ) :
    Module.Finite ℝ (AlgebraicTopology.relativeHomology ℝ A B h k) := by
  have := hA k
  cases k with
  | zero =>
    exact Module.Finite.of_surjective (relativeHomology.fromAbsolute ℝ A B h 0).hom
      (surjective_fromAbsolute_zero A B h)
  | succ n =>
    have := hB n
    exact finite_of_exact (relativeHomology.fromAbsolute ℝ A B h (n + 1)).hom
      (relativeHomology.boundary ℝ A B h n).hom
      fun z hz ↦ (relativeHomology.boundary_eq_zero_iff ℝ A B h n z).1 hz

open AlgebraicTopology in
/-- The relative homology of a pair `B ⊆ A` vanishes in the degrees above `N` when the homology
of `A` and of `B` vanishes from degree `N` on. -/
theorem subsingleton_relativeHomology {X : Type} [TopologicalSpace X] (A B : Set X) (h : B ⊆ A)
    (N : ℕ) (hA : ∀ k, N ≤ k → Subsingleton ((singularChainComplexB ℝ A).homology k))
    (hB : ∀ k, N ≤ k → Subsingleton ((singularChainComplexB ℝ B).homology k)) (k : ℕ)
    (hk : N + 1 ≤ k) : Subsingleton (AlgebraicTopology.relativeHomology ℝ A B h k) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have := hA (n + 1) (by omega)
  have := hB n (by omega)
  refine ⟨fun z w ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (relativeHomology.boundary_eq_zero_iff ℝ A B h n z).1 (Subsingleton.elim _ _)
  obtain ⟨y, rfl⟩ := (relativeHomology.boundary_eq_zero_iff ℝ A B h n w).1 (Subsingleton.elim _ _)
  rw [Subsingleton.elim x y]

/-- For every finite CW-pair, the relative homology is finite-dimensional in each degree. -/
theorem finite_degree (X : Type) [TopologicalSpace X] [FiniteCWSpace X]
    (Y : RelCWComplex.Subcomplex (univ : Set X)) (k : ℕ) :
    Module.Finite ℝ (TopCat.relativeHomology ℝ (TopCat.of X) (Y : Set X) k) :=
  have := finite_relativeHomology (univ : Set X) (Y : Set X) (Set.subset_univ _)
    (Topology.CWComplex.finite_homology ℝ (univ : Set X))
    (Topology.CWComplex.finite_homology ℝ (Y : Set X)) k
  Module.Finite.equiv (pairIso X (Y : Set X) k).toLinearEquiv.symm

/-- **Finiteness.** For every finite CW-pair `(X, Y)`, the total relative homology
`H_∗(X, Y; ℝ)` is finite-dimensional: the finiteness binder of `HomologyOrientation` holds on
the whole domain. -/
instance pair_finite (X : Type) [TopologicalSpace X] [FiniteCWSpace X]
    (Y : RelCWComplex.Subcomplex (univ : Set X)) :
    Module.Finite ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of X) (Y : Set X) i) := by
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set X)) (D := ∅))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (Y : Set X)) (D := ∅))
  refine finite_directSum_of_subsingleton _ (max N₁ N₂ + 1) (finite_degree X Y) fun k hk ↦ ?_
  have := subsingleton_relativeHomology (univ : Set X) (Y : Set X) (Set.subset_univ _)
    (max N₁ N₂)
    (fun j hj ↦ Topology.CWComplex.subsingleton_homology_of_isEmpty_cell ℝ (univ : Set X) j
      fun i hi ↦ hN₁ i ((le_max_left _ _).trans (hj.trans hi)))
    (fun j hj ↦ Topology.CWComplex.subsingleton_homology_of_isEmpty_cell ℝ (Y : Set X) j
      fun i hi ↦ hN₂ i ((le_max_right _ _).trans (hj.trans hi))) k hk
  exact (pairIso X (Y : Set X) k).toLinearEquiv.injective.subsingleton

/-- For every finite CW-pair `(X, Y)` the space `V = H_∗(X, Y; ℝ)` is finite-dimensional, so the
pair has homology orientations with no hypothesis beyond the pair itself, and exactly two of
them. -/
theorem finite_and_natCard_pair (X : Type) [TopologicalSpace X] [FiniteCWSpace X]
    (Y : RelCWComplex.Subcomplex (univ : Set X)) :
    Module.Finite ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of X) (Y : Set X) i) ∧
      Nat.card (Topology.HomologyOrientation X Y) = 2 :=
  ⟨inferInstance, natCard_eq_two X Y⟩

/-- `H_k(X, ∅; ℝ)` is the singular homology of the subspace `univ` of `X`, in the form used for
the exact sequence of a pair. -/
def absoluteEquiv (X : Type) [TopologicalSpace X] (k : ℕ) :
    (TopCat.of X).relativeHomology ℝ ∅ k ≃ₗ[ℝ]
      (AlgebraicTopology.singularChainComplexB ℝ (univ : Set X)).homology k :=
  (relativeHomologyEmptyIso (TopCat.of X) k).toLinearEquiv ≪≫ₗ
    AlgebraicTopology.singularHomologyLinearEquivOfCoefficients
      (ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm k X ≪≫ₗ
    AlgebraicTopology.singularHomologyLinearEquivOfHomeomorph _ k (Homeomorph.Set.univ X).symm

open AlgebraicTopology in
/-- The inclusion of a retract is injective on homology. -/
theorem injective_inclusionHomologyMap {X : Type} [TopologicalSpace X] (A B : Set X) (h : B ⊆ A)
    (r : C(A, B)) (hr : ∀ b : B, r ⟨b, h b.2⟩ = b) (n : ℕ) :
    Function.Injective (inclusionHomologyMap ℝ A B h n).hom := by
  have hcomp : inclusionChainMap ℝ A B h ≫ singularChainMap ℝ r = 𝟙 _ := by
    rw [inclusionChainMap, ← singularChainMap_comp, ← singularChainMap_id]
    congr 1
    exact ContinuousMap.ext hr
  have h2 : inclusionHomologyMap ℝ A B h n ≫
      HomologicalComplex.homologyMap (singularChainMap ℝ r) n = 𝟙 _ := by
    rw [inclusionHomologyMap, ← HomologicalComplex.homologyMap_comp, hcomp,
      HomologicalComplex.homologyMap_id]
  exact Function.LeftInverse.injective
    (g := (HomologicalComplex.homologyMap (singularChainMap ℝ r) n).hom)
    fun x ↦ congrArg (fun f ↦ f.hom x) h2

open AlgebraicTopology in
/-- For a retract `B` of `A`, the map from absolute to relative homology is surjective in every
degree. -/
theorem surjective_fromAbsolute {X : Type} [TopologicalSpace X] (A B : Set X) (h : B ⊆ A)
    (r : C(A, B)) (hr : ∀ b : B, r ⟨b, h b.2⟩ = b) (k : ℕ) :
    Function.Surjective (relativeHomology.fromAbsolute ℝ A B h k).hom := by
  cases k with
  | zero => exact surjective_fromAbsolute_zero A B h
  | succ n =>
    intro z
    refine (relativeHomology.boundary_eq_zero_iff ℝ A B h n z).1
      (injective_inclusionHomologyMap A B h r hr n ?_)
    rw [map_zero]
    exact (relativeHomology.inclusionHomologyMap_eq_zero_iff ℝ A B h n _).2 ⟨z, rfl⟩

open AlgebraicTopology in
/-- For a retract `B` of `A` the ranks of homology add up:
`dim H_k(A, B) + dim H_k(B) = dim H_k(A)`. -/
theorem finrank_relativeHomology_add {X : Type} [TopologicalSpace X] (A B : Set X) (h : B ⊆ A)
    (r : C(A, B)) (hr : ∀ b : B, r ⟨b, h b.2⟩ = b) (k : ℕ)
    [Module.Finite ℝ ((singularChainComplexB ℝ A).homology k)] :
    Module.finrank ℝ (AlgebraicTopology.relativeHomology ℝ A B h k) +
        Module.finrank ℝ ((singularChainComplexB ℝ B).homology k) =
      Module.finrank ℝ ((singularChainComplexB ℝ A).homology k) := by
  have hsurj := surjective_fromAbsolute A B h r hr k
  have hinj := injective_inclusionHomologyMap A B h r hr k
  have hker : LinearMap.ker (relativeHomology.fromAbsolute ℝ A B h k).hom =
      LinearMap.range (inclusionHomologyMap ℝ A B h k).hom := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    exact relativeHomology.fromAbsolute_eq_zero_iff ℝ A B h k x
  rw [← LinearMap.finrank_range_add_finrank_ker (relativeHomology.fromAbsolute ℝ A B h k).hom,
    LinearMap.range_eq_top.2 hsurj, finrank_top, hker, LinearMap.finrank_range_of_inj hinj]

open AlgebraicTopology in
/-- The homology of a one-point subspace: a line in degree `0`, zero in the other degrees. -/
theorem finrank_homology_singleton {X : Type} [TopologicalSpace X] (x₀ : X) (k : ℕ) :
    Module.finrank ℝ ((singularChainComplexB ℝ ({x₀} : Set X)).homology k) =
      if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    have e : (singularChainComplexB ℝ ({x₀} : Set X)).homology 0 ≃ₗ[ℝ] ℝ :=
      singularHomologyZeroLinearEquiv (ModuleCat.of ℝ (ULift.{0} ℝ)) ({x₀} : Set X) ≪≫ₗ
        Finsupp.uniqueLinearEquiv ℝ (ULift.{0} ℝ)
          (Quotient.mk _ ⟨x₀, rfl⟩ : ZerothHomotopy ({x₀} : Set X)) ≪≫ₗ
        ULift.moduleEquiv
    rw [e.finrank_eq, Module.finrank_self]
  · have : TotallyDisconnectedSpace (TopCat.of ({x₀} : Set X)) :=
      inferInstanceAs (TotallyDisconnectedSpace ({x₀} : Set X))
    have : Subsingleton ((singularChainComplexB ℝ ({x₀} : Set X)).homology k) :=
      ModuleCat.subsingleton_of_isZero
        (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
          (C := ModuleCat.{0} ℝ) (n := k) (R := ModuleCat.of ℝ (ULift.{0} ℝ))
          (X := TopCat.of ({x₀} : Set X)) hk)
    exact Module.finrank_zero_of_subsingleton

/-- **Homology relative to a point.** For a point `x₀` of `X`, the relative homology
`H_k(X, {x₀}; ℝ)` has the dimension of `H_k(X; ℝ)` for `k ≠ 0`, and one less for `k = 0`. -/
theorem finrank_relativeHomology_singleton (X : Type) [TopologicalSpace X] (x₀ : X) (B : Set X)
    (hB : B = {x₀}) (k : ℕ) [hfin : Module.Finite ℝ ((TopCat.of X).relativeHomology ℝ ∅ k)] :
    Module.finrank ℝ ((TopCat.of X).relativeHomology ℝ B k) + (if k = 0 then 1 else 0) =
      Module.finrank ℝ ((TopCat.of X).relativeHomology ℝ ∅ k) := by
  subst hB
  have : Module.Finite ℝ ((AlgebraicTopology.singularChainComplexB ℝ (univ : Set X)).homology k) :=
    Module.Finite.equiv (absoluteEquiv X k)
  have h := finrank_relativeHomology_add (univ : Set X) {x₀} (subset_univ _)
    (ContinuousMap.const _ ⟨x₀, rfl⟩) (fun b ↦ Subtype.ext b.2.symm) k
  rw [finrank_homology_singleton, ← (absoluteEquiv X k).finrank_eq,
    ← (pairIso X {x₀} k).toLinearEquiv.finrank_eq] at h
  exact h

/-- The vertex of the circle as a subcomplex: the cells of dimension less than `1`. -/
def circleVertex : RelCWComplex.Subcomplex (univ : Set UnitAddCircle) :=
  RelCWComplex.skeletonLT (univ : Set UnitAddCircle) 1

/-- The carrier of the vertex subcomplex is the point `0`: a proper nonempty subcomplex. -/
theorem coe_circleVertex : (circleVertex : Set UnitAddCircle) = {0} :=
  UnitAddCircle.skeletonLT_one

/-- The homology of the circle relative to its vertex: zero in degree `0`, a line in degree
`1`. -/
theorem finrank_circleVertex_degree :
    Module.finrank ℝ (TopCat.relativeHomology ℝ (TopCat.of UnitAddCircle)
      (circleVertex : Set UnitAddCircle) 0) = 0 ∧
    Module.finrank ℝ (TopCat.relativeHomology ℝ (TopCat.of UnitAddCircle)
      (circleVertex : Set UnitAddCircle) 1) = 1 := by
  have h0 := finrank_relativeHomology_singleton UnitAddCircle 0 _ coe_circleVertex 0
    (hfin := finite_degree UnitAddCircle (emptySubcomplex UnitAddCircle) 0)
  have h1 := finrank_relativeHomology_singleton UnitAddCircle 0 _ coe_circleVertex 1
    (hfin := finite_degree UnitAddCircle (emptySubcomplex UnitAddCircle) 1)
  have hc0 : Module.finrank ℝ ((TopCat.of UnitAddCircle).relativeHomology ℝ ∅ 0) = 1 :=
    finrank_circle_degree.1
  have hc1 : Module.finrank ℝ ((TopCat.of UnitAddCircle).relativeHomology ℝ ∅ 1) = 1 :=
    finrank_circle_degree.2
  rw [hc0] at h0
  rw [hc1] at h1
  exact ⟨by simpa using h0, by simpa using h1⟩

/-- `H_n(S¹, {0}; ℝ) = 0` for `n ≠ 0, 1`. -/
theorem subsingleton_circleVertex (n : ℕ) (h0 : n ≠ 0) (h1 : n ≠ 1) :
    Subsingleton (TopCat.relativeHomology ℝ (TopCat.of UnitAddCircle)
      (circleVertex : Set UnitAddCircle) n) := by
  have h := finrank_relativeHomology_singleton UnitAddCircle 0 _ coe_circleVertex n
    (hfin := finite_degree UnitAddCircle (emptySubcomplex UnitAddCircle) n)
  have : Subsingleton ((TopCat.of UnitAddCircle).relativeHomology ℝ ∅ n) :=
    ModuleCat.subsingleton_of_isZero (isZero_circle_empty n h0 h1)
  have := finite_degree UnitAddCircle circleVertex n
  have hz : Module.finrank ℝ ((TopCat.of UnitAddCircle).relativeHomology ℝ ∅ n) = 0 :=
    Module.finrank_zero_of_subsingleton
  rw [if_neg h0, add_zero, hz] at h
  exact Module.finrank_zero_iff.1 h

/-- `H_∗(S¹, {0}; ℝ) ≅ H_0 × H_1`. -/
def circleVertexEquiv :
    (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of UnitAddCircle)
      (circleVertex : Set UnitAddCircle) i) ≃ₗ[ℝ]
      TopCat.relativeHomology ℝ (TopCat.of UnitAddCircle) (circleVertex : Set UnitAddCircle) 0 ×
        TopCat.relativeHomology ℝ (TopCat.of UnitAddCircle) (circleVertex : Set UnitAddCircle) 1 :=
  directSumEquivProd _ fun i h0 h1 ↦ subsingleton_circleVertex i h0 h1

/-- The space `V = H_∗(S¹, {0}; ℝ)` of the circle relative to its vertex is a line, all of it in
degree `1`. -/
theorem finrank_circleVertex :
    Module.finrank ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of UnitAddCircle)
      (circleVertex : Set UnitAddCircle) i) = 1 := by
  have := finite_degree UnitAddCircle circleVertex 0
  have := finite_degree UnitAddCircle circleVertex 1
  rw [circleVertexEquiv.finrank_eq, Module.finrank_prod, finrank_circleVertex_degree.1,
    finrank_circleVertex_degree.2]

/-- The circle relative to its vertex, a proper nonempty subcomplex: the relative homology
vanishes in degree `0` and is a line in degree `1`, so `V` is a line, all of it in degree `1`;
the pair has exactly two homology orientations. -/
theorem natCard_circleVertex :
    (circleVertex : Set UnitAddCircle) = {0} ∧
    Module.finrank ℝ (TopCat.relativeHomology ℝ (TopCat.of UnitAddCircle)
      (circleVertex : Set UnitAddCircle) 0) = 0 ∧
    Module.finrank ℝ (TopCat.relativeHomology ℝ (TopCat.of UnitAddCircle)
      (circleVertex : Set UnitAddCircle) 1) = 1 ∧
    Module.finrank ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of UnitAddCircle)
      (circleVertex : Set UnitAddCircle) i) = 1 ∧
    Nat.card (Topology.HomologyOrientation UnitAddCircle circleVertex) = 2 :=
  ⟨coe_circleVertex, finrank_circleVertex_degree.1, finrank_circleVertex_degree.2,
    finrank_circleVertex, natCard_eq_two UnitAddCircle circleVertex⟩

/-- The total relative homology `H_∗(X, A; ℝ)` in the two forms of relative homology that the
library has: degree by degree along `pairIso`. -/
def totalEquiv (X : Type) [TopologicalSpace X] (A : Set X) :
    (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of X) A i) ≃ₗ[ℝ]
      ⨁ i : ℕ, AlgebraicTopology.relativeHomology ℝ (Set.univ : Set X) A (Set.subset_univ A) i :=
  DFinsupp.mapRange.linearEquiv fun i ↦ (pairIso X A i).toLinearEquiv

/-- For a finite CW-pair `(X, Y)` the two index types of top-degree forms on `H_∗(X, Y; ℝ)` are
in bijection: `Fin (dim V)` and the pairs `(i, j)` with `j < dim H_i(X, Y; ℝ)`. -/
theorem nonempty_indexEquiv (X : Type) [TopologicalSpace X] [FiniteCWSpace X]
    (Y : RelCWComplex.Subcomplex (univ : Set X)) :
    Nonempty (Fin (Module.finrank ℝ
        (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of X) (Y : Set X) i)) ≃
      Σ i : ℕ, Fin (Module.finrank ℝ (AlgebraicTopology.relativeHomology ℝ (Set.univ : Set X)
        (Y : Set X) (Set.subset_univ _) i))) := by
  have hfin := finite_relativeHomology (univ : Set X) (Y : Set X) (Set.subset_univ _)
    (Topology.CWComplex.finite_homology ℝ (univ : Set X))
    (Topology.CWComplex.finite_homology ℝ (Y : Set X))
  exact ⟨((Module.finBasis ℝ _).map (totalEquiv X (Y : Set X))).indexEquiv
    (DFinsupp.basis fun i ↦ Module.finBasis ℝ _)⟩

/-- The homology orientations of a finite CW-pair `(X, Y)` and the homology orientations
`AlgebraicTopology.HomologyOrientation X Y` of the space `X` with the subset `Y` correspond:
along the isomorphism `totalEquiv` of the two forms of `H_∗(X, Y; ℝ)` and a bijection `e` of
the index types. -/
def twinEquiv (X : Type) [TopologicalSpace X] [FiniteCWSpace X]
    (Y : RelCWComplex.Subcomplex (univ : Set X))
    (e : Fin (Module.finrank ℝ
        (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of X) (Y : Set X) i)) ≃
      Σ i : ℕ, Fin (Module.finrank ℝ (AlgebraicTopology.relativeHomology ℝ (Set.univ : Set X)
        (Y : Set X) (Set.subset_univ _) i))) :
    Topology.HomologyOrientation X Y ≃ AlgebraicTopology.HomologyOrientation X (Y : Set X) :=
  (Orientation.map _ (totalEquiv X (Y : Set X))).trans (Orientation.reindex ℝ _ e)

/-- **The two notions of homology orientation agree.** For a finite CW-pair `(X, Y)`, the type
`Topology.HomologyOrientation X Y` and the type `AlgebraicTopology.HomologyOrientation X Y` of
the space `X` with the subset `Y` (forms indexed by the pairs `(i, j)`, `j < dim H_i`) have
index types in bijection, and along every such bijection `e` the correspondence `twinEquiv` is
bijective (every orientation of the second kind comes from exactly one of the first), carries
`−ω` to `−ω`, and carries the orientation of a basis `b` of `V` to the orientation of `b`
carried along `totalEquiv` and `e`. -/
theorem twinEquiv_bijective_and_neg (X : Type) [TopologicalSpace X] [FiniteCWSpace X]
    (Y : RelCWComplex.Subcomplex (univ : Set X)) :
    Nonempty (Fin (Module.finrank ℝ
        (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of X) (Y : Set X) i)) ≃
      Σ i : ℕ, Fin (Module.finrank ℝ (AlgebraicTopology.relativeHomology ℝ (Set.univ : Set X)
        (Y : Set X) (Set.subset_univ _) i))) ∧
    ∀ e, (∀ ω' : AlgebraicTopology.HomologyOrientation X (Y : Set X),
        ∃! ω : Topology.HomologyOrientation X Y, twinEquiv X Y e ω = ω') ∧
      (∀ ω : Topology.HomologyOrientation X Y, twinEquiv X Y e (-ω) = -twinEquiv X Y e ω) ∧
      ∀ [Fintype (Σ i : ℕ, Fin (Module.finrank ℝ (AlgebraicTopology.relativeHomology ℝ
          (Set.univ : Set X) (Y : Set X) (Set.subset_univ _) i)))]
        (b : Module.Basis (Fin (Module.finrank ℝ
          (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of X) (Y : Set X) i))) ℝ
          (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of X) (Y : Set X) i)),
        twinEquiv X Y e b.orientation =
          ((b.map (totalEquiv X (Y : Set X))).reindex e).orientation :=
  ⟨nonempty_indexEquiv X Y, fun e ↦ ⟨fun ω' ↦ (twinEquiv X Y e).bijective.existsUnique ω',
    fun ω ↦ by simp [twinEquiv],
    fun b ↦ by
      rw [Module.Basis.orientation_reindex, Module.Basis.orientation_map]
      rfl⟩⟩

end HomologyOrientationSanity
