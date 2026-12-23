/-
The skein algebra of a marked surface is the module presented by the skein relations.
-/
import Canon.Lemmas.MarkedSurface.Basis.Irreducible
import Mathlib.GroupTheory.FreeAbelianGroup

/-!
# The skein algebra of a marked surface as a quotient of the module of diagrams

Thurston (*A positive basis for surface skein algebras*, Definition 3.2) defines the skein algebra
of a marked surface in two steps.  First comes the quotient of the free abelian group on the curve
diagrams, taken up to ambient isotopy, by the four relations (C), (U), (P) and (M); here it is
`Checks.MarkedSurface.SkeinModule`.  The product is defined afterwards, by the union of two diagrams
in transverse position (Proposition 3.4).  The library presents the algebra in one step as a
commutative ring, `MarkedSurface.SkeinAlgebra`, where the product of transverse diagrams is one more
relation.  That relation identifies nothing new: the two agree.

## Main results

* `Checks.MarkedSurface.SkeinModule.bijective_toSkeinAlgebra`: on a compact marked surface no
  component of which is a sphere with exactly one marked point, the skein module is the additive
  group of the skein algebra, the class of a diagram being its `SkeinAlgebra.mk`.
* `Checks.MarkedSurface.SkeinModule.existsUnique_mul`,
  `Checks.MarkedSurface.SkeinModule.toSkeinAlgebra_mul`: there is exactly one biadditive product on
  the skein module for which the product of two transverse diagrams is their union, and it is the
  product of the skein algebra.
-/

open MarkedSurface
open scoped Manifold ContDiff

namespace Checks.MarkedSurface

section Basic

variable {S : Type*} [TopologicalSpace S]

/-- The elements of the free abelian group on the curve diagrams that the source sets to zero: the
differences of two ambient isotopic diagrams, and the differences of the two sides of the
relations (C), (U), (P) and (M).  No relation mentions a product. -/
def moduleRelators (M : Set S) : Set (FreeAbelianGroup (Diagram M)) :=
  {x | ∃ K K' : Diagram M, AmbientIsotopic M K K' ∧
    x = FreeAbelianGroup.of K - FreeAbelianGroup.of K'} ∪
  {x | ∃ (K K₁ K₂ : Diagram M) (p : S), IsResolution M K p K₁ K₂ ∧
    x = FreeAbelianGroup.of K - (FreeAbelianGroup.of K₁ + FreeAbelianGroup.of K₂)} ∪
  {x | ∃ K K' : Diagram M, IsLoopRemoval M K K' ∅ ∧
    x = FreeAbelianGroup.of K - (-2 : ℤ) • FreeAbelianGroup.of K'} ∪
  {x | ∃ (K K' : Diagram M) (p : S), IsLoopRemoval M K K' {p} ∧
    x = FreeAbelianGroup.of K - (2 : ℤ) • FreeAbelianGroup.of K'} ∪
  {x | ∃ K : Diagram M, HasMonogon M K ∧ x = FreeAbelianGroup.of K}

/-- The skein module of the source: the free abelian group on the curve diagrams modulo ambient
isotopy and the relations (C), (U), (P) and (M). -/
abbrev SkeinModule (M : Set S) : Type _ :=
  FreeAbelianGroup (Diagram M) ⧸ AddSubgroup.closure (moduleRelators M)

namespace SkeinModule

variable {M : Set S}

/-- The class of a curve diagram in the skein module. -/
def of (K : Diagram M) : SkeinModule M :=
  QuotientAddGroup.mk (FreeAbelianGroup.of K)

/-- Two sums of diagrams whose difference is a relator have the same class in the skein module. -/
theorem mk_eq_mk_of_mem {x y : FreeAbelianGroup (Diagram M)} (h : x - y ∈ moduleRelators M) :
    (QuotientAddGroup.mk x : SkeinModule M) = QuotientAddGroup.mk y :=
  QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.subset_closure h)

/-- Ambient isotopic diagrams have the same class. -/
theorem of_eq_of_ambientIsotopic {K K' : Diagram M} (h : AmbientIsotopic M (K : Set S) K') :
    of K = of K' :=
  mk_eq_mk_of_mem (Or.inl (Or.inl (Or.inl (Or.inl ⟨K, K', h, rfl⟩))))

/-- Relation (C): a diagram is the sum of its two resolutions at a crossing. -/
theorem of_eq_add {K K₁ K₂ : Diagram M} {p : S} (h : IsResolution M (K : Set S) p K₁ K₂) :
    of K = of K₁ + of K₂ :=
  mk_eq_mk_of_mem (Or.inl (Or.inl (Or.inl (Or.inr ⟨K, K₁, K₂, p, h, rfl⟩))))

/-- Relation (U): a loop that bounds an empty disc is `-2`. -/
theorem of_eq_neg_two_smul {K K' : Diagram M} (h : IsLoopRemoval M (K : Set S) K' ∅) :
    of K = (-2 : ℤ) • of K' :=
  mk_eq_mk_of_mem (Or.inl (Or.inl (Or.inr ⟨K, K', h, rfl⟩)))

/-- Relation (P): a loop around one marked point is `2`. -/
theorem of_eq_two_smul {K K' : Diagram M} {p : S} (h : IsLoopRemoval M (K : Set S) K' {p}) :
    of K = (2 : ℤ) • of K' :=
  mk_eq_mk_of_mem (Or.inl (Or.inr ⟨K, K', p, h, rfl⟩))

/-- Relation (M): a diagram with a monogon at a marked point is `0`. -/
theorem of_eq_zero {K : Diagram M} (h : HasMonogon M (K : Set S)) : of K = 0 :=
  mk_eq_mk_of_mem (y := 0) (Or.inr ⟨K, h, sub_zero _⟩)

/-- Two additive maps from the skein module that agree on the classes of diagrams are equal. -/
theorem hom_ext {N : Type*} [AddCommGroup N] {f g : SkeinModule M →+ N}
    (h : ∀ K : Diagram M, f (of K) = g (of K)) : f = g :=
  QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ h)

/-- The additive map from the skein module to the skein algebra that sends the class of a diagram
in the one to its class in the other. -/
noncomputable def toSkeinAlgebra (M : Set S) : SkeinModule M →+ SkeinAlgebra M :=
  QuotientAddGroup.lift _
    (FreeAbelianGroup.lift fun K : Diagram M => SkeinAlgebra.mk M (K : Set S)) <| by
    rw [AddSubgroup.closure_le]
    rintro x ((((⟨K, K', h, rfl⟩ | ⟨K, K₁, K₂, p, h, rfl⟩) | ⟨K, K', h, rfl⟩) |
      ⟨K, K', p, h, rfl⟩) | ⟨K, h, rfl⟩) <;> rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
    · simp [SkeinAlgebra.mk_eq_of_ambientIsotopic K.2 K'.2 h]
    · simp [SkeinAlgebra.mk_eq_add_of_isResolution K.2 K₁.2 K₂.2 h]
    · simp [SkeinAlgebra.mk_eq_neg_two_mul_of_isLoopRemoval K.2 K'.2 h]
    · simp [SkeinAlgebra.mk_eq_two_mul_of_isLoopRemoval K.2 K'.2 h]
    · simp [SkeinAlgebra.mk_eq_zero_of_hasMonogon K.2 h]

/-- The class of a diagram in the skein module goes to its class in the skein algebra. -/
theorem toSkeinAlgebra_of (K : Diagram M) :
    toSkeinAlgebra M (of K) = SkeinAlgebra.mk M (K : Set S) :=
  FreeAbelianGroup.lift_apply_of _ _

/-- The map from the free `ℤ`-module on the isotopy classes of irreducible diagrams to the skein
module that sends the class of an irreducible diagram to its class. -/
noncomputable def ofStateModule (M : Set S) : StateModule M →ₗ[ℤ] SkeinModule M :=
  Finsupp.linearCombination ℤ (Quot.lift
    (fun K : {K : Set S // IsIrreducible M K} => of (⟨K, K.2.1⟩ : Diagram M))
    fun _ _ h => of_eq_of_ambientIsotopic h)

/-- The generator of an irreducible diagram goes to the class of the diagram. -/
theorem ofStateModule_of {K : Set S} (h : IsIrreducible M K) :
    ofStateModule M (StateModule.of M h) = of ⟨K, h.1⟩ :=
  (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)

end SkeinModule

end Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [T2Space S]
  [SecondCountableTopology S] [CompactSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

/-- **The skein algebra is the skein module of the source.**  On a compact marked surface no
component of which is a sphere with exactly one marked point, the map that sends the class of a
diagram in the quotient by isotopy, (C), (U), (P) and (M) to its class in the skein algebra is
bijective. -/
theorem SkeinModule.bijective_toSkeinAlgebra (hSM : IsMarkedSurface I S M)
    (hS : ∀ x : S,
      Nonempty (connectedComponent x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        (connectedComponent x ∩ M).ncard ≠ 1) :
    Function.Bijective (SkeinModule.toSkeinAlgebra M) := by
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_stateModule hSM hS
  constructor
  · have key : ∀ K : Set S, IsCurveDiagram M K → ∀ hK : IsCurveDiagram M K,
        SkeinModule.ofStateModule M (Φ (SkeinAlgebra.mk M K)) = SkeinModule.of ⟨K, hK⟩ := by
      refine IsCurveDiagram.induction_reduction hSM.finite.isClosed ?_ ?_ ?_ ?_
      · intro K h hK
        rw [hΦ K h, SkeinModule.ofStateModule_of]
      · intro K K₁ K₂ p hK hK₁ hK₂ h h₁ h₂ _
        rw [SkeinAlgebra.mk_eq_add_of_isResolution hK hK₁ hK₂ h, map_add, map_add, h₁ hK₁, h₂ hK₂]
        exact (SkeinModule.of_eq_add h).symm
      · rintro K K' Q hK hK' h (rfl | ⟨p, rfl⟩) h' _
        · have h2 : (-2 : SkeinAlgebra M) * SkeinAlgebra.mk M K' =
              (-2 : ℤ) • SkeinAlgebra.mk M K' := by simp
          rw [SkeinAlgebra.mk_eq_neg_two_mul_of_isLoopRemoval hK hK' h, h2, map_smul, map_smul,
            h' hK']
          exact (SkeinModule.of_eq_neg_two_smul h).symm
        · have h2 : (2 : SkeinAlgebra M) * SkeinAlgebra.mk M K' =
              (2 : ℤ) • SkeinAlgebra.mk M K' := by simp
          rw [SkeinAlgebra.mk_eq_two_mul_of_isLoopRemoval hK hK' h, h2, map_smul, map_smul, h' hK']
          exact (SkeinModule.of_eq_two_smul h).symm
      · intro K hK h _
        rw [SkeinAlgebra.mk_eq_zero_of_hasMonogon hK h, map_zero, map_zero]
        exact (SkeinModule.of_eq_zero h).symm
    have hcomp : ((SkeinModule.ofStateModule M).toAddMonoidHom.comp Φ.toAddMonoidHom).comp
        (SkeinModule.toSkeinAlgebra M) = AddMonoidHom.id _ :=
      SkeinModule.hom_ext fun K =>
        (congrArg (fun x => SkeinModule.ofStateModule M (Φ x))
          (SkeinModule.toSkeinAlgebra_of K)).trans (key K K.2 K.2)
    exact Function.LeftInverse.injective (g := fun x => SkeinModule.ofStateModule M (Φ x))
      fun x => DFunLike.congr_fun hcomp x
  · intro x
    have hx : x ∈ Submodule.span ℤ (SkeinAlgebra.mk M '' {K | IsIrreducible M K}) := by
      rw [(irreducible_basis hSM hS).2.1]
      exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨K, hK, rfl⟩ := hx
      exact ⟨_, SkeinModule.toSkeinAlgebra_of ⟨K, hK.1⟩⟩
    | zero => exact ⟨0, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
    | smul n x _ hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨n • a, (map_zsmul _ n a).trans (int_smul_eq_zsmul _ n _).symm⟩

omit [CompactSpace S] in
/-- A biadditive product on the skein module for which two transverse diagrams have their union as
product is the product of the skein algebra. -/
theorem SkeinModule.toSkeinAlgebra_mul (hSM : IsMarkedSurface I S M)
    {μ : SkeinModule M →+ SkeinModule M →+ SkeinModule M}
    (hμ : ∀ K L U : Diagram M, Transverse M (K : Set S) L → (U : Set S) = (K : Set S) ∪ L →
      μ (of K) (of L) = of U) (x y : SkeinModule M) :
    toSkeinAlgebra M (μ x y) = toSkeinAlgebra M x * toSkeinAlgebra M y := by
  have key : ∀ K L : Diagram M, toSkeinAlgebra M (μ (of K) (of L)) =
      toSkeinAlgebra M (of K) * toSkeinAlgebra M (of L) := by
    intro K L
    obtain ⟨L', hLL', hKL'⟩ := exists_ambientIsotopic_inGeneralPosition hSM.finite K.2 L.2
    have hL' : IsCurveDiagram M L' := hLL'.isCurveDiagram L.2
    have hof : of L = of ⟨L', hL'⟩ := of_eq_of_ambientIsotopic hLL'
    rw [hof, hμ K ⟨L', hL'⟩ ⟨K ∪ L', hKL'.2⟩ hKL'.1 rfl, toSkeinAlgebra_of, toSkeinAlgebra_of,
      toSkeinAlgebra_of]
    exact SkeinAlgebra.mk_union_of_transverse K.2 hL' hKL'.2 hKL'.1
  have h1 : ∀ K : Diagram M, (toSkeinAlgebra M).comp (μ (of K)) =
      (AddMonoidHom.mulLeft (toSkeinAlgebra M (of K))).comp (toSkeinAlgebra M) :=
    fun K => hom_ext (key K)
  have h2 : (toSkeinAlgebra M).comp (μ.flip y) =
      (AddMonoidHom.mulRight (toSkeinAlgebra M y)).comp (toSkeinAlgebra M) :=
    hom_ext fun K => DFunLike.congr_fun (h1 K) y
  exact DFunLike.congr_fun h2 x

/-- **The product of the source.**  On a compact marked surface no component of which is a sphere
with exactly one marked point, there is exactly one biadditive product on the skein module for
which the product of two transverse diagrams is their union. -/
theorem SkeinModule.existsUnique_mul (hSM : IsMarkedSurface I S M)
    (hS : ∀ x : S,
      Nonempty (connectedComponent x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        (connectedComponent x ∩ M).ncard ≠ 1) :
    ∃! μ : SkeinModule M →+ SkeinModule M →+ SkeinModule M, ∀ K L U : Diagram M,
      Transverse M (K : Set S) L → (U : Set S) = (K : Set S) ∪ L → μ (of K) (of L) = of U := by
  have hbij := bijective_toSkeinAlgebra hSM hS
  let e : SkeinModule M ≃+ SkeinAlgebra M := AddEquiv.ofBijective (toSkeinAlgebra M) hbij
  refine ⟨AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => e.symm (e x * e y))
    fun y z => by rw [map_add, mul_add, map_add]) fun x y => AddMonoidHom.ext fun z => ?_, ?_, ?_⟩
  · change e.symm (e (x + y) * e z) = e.symm (e x * e z) + e.symm (e y * e z)
    rw [map_add, add_mul, map_add]
  · intro K L U hKL hU
    change e.symm (e (of K) * e (of L)) = of U
    rw [AddEquiv.symm_apply_eq]
    change toSkeinAlgebra M (of K) * toSkeinAlgebra M (of L) = toSkeinAlgebra M (of U)
    rw [toSkeinAlgebra_of, toSkeinAlgebra_of, toSkeinAlgebra_of, hU]
    exact (SkeinAlgebra.mk_union_of_transverse K.2 L.2 (hU ▸ U.2) hKL).symm
  · intro μ hμ
    refine AddMonoidHom.ext fun x => AddMonoidHom.ext fun y => ?_
    change μ x y = e.symm (e x * e y)
    rw [AddEquiv.eq_symm_apply]
    exact toSkeinAlgebra_mul hSM hμ x y

end Checks.MarkedSurface
