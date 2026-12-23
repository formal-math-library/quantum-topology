import Canon.AlgebraicGeometry.Perverse.Semismall
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible

universe u

open CategoryTheory Limits TopologicalSpace Polynomial

section Dim

variable {T : Type*} [TopologicalSpace T]

lemma AlgebraicGeometry_Perverse_Semismall_Sanity.dim_eq_bot [IsEmpty T] : topologicalKrullDim T = ⊥ := by
  have : IsEmpty (IrreducibleCloseds T) := ⟨fun Z => isEmptyElim Z.isIrreducible'.nonempty.some⟩
  exact Order.krullDim_eq_bot

lemma AlgebraicGeometry_Perverse_Semismall_Sanity.dim_ne_bot [h : Nonempty T] : topologicalKrullDim T ≠ ⊥ := by
  obtain ⟨x⟩ := h
  have : Nonempty (IrreducibleCloseds T) :=
    ⟨⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  exact fun h => not_isEmpty_of_nonempty (IrreducibleCloseds T) (Order.krullDim_eq_bot_iff.mp h)

lemma AlgebraicGeometry_Perverse_Semismall_Sanity.dim_eq_zero [Subsingleton T] [Nonempty T] : topologicalKrullDim T = 0 :=
  le_antisymm (topologicalKrullDim_zero_of_discreteTopology T) <| by
    have := AlgebraicGeometry_Perverse_Semismall_Sanity.dim_ne_bot (T := T)
    revert this
    induction topologicalKrullDim T using WithBot.recBotCoe with
    | bot => exact fun h => (h rfl).elim
    | coe n => exact fun _ => by exact_mod_cast (zero_le : (0 : ℕ∞) ≤ n)

end Dim

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- An isomorphism (a finite map, all `d_k = 0`) is semismall. Catches a strict inequality
`dim (X ×_Y X) < dim X`. Catalogue: rt-def-semismall-map. -/
theorem isSemismall_of_isIso [IsIso f] : f.IsSemismall :=
  ⟨inferInstance, inferInstance,
    (IsHomeomorph.topologicalKrullDim_eq _ (pullback.fst f f).homeomorph.isHomeomorph).le⟩

/-- A map from the empty scheme to a nonempty scheme is not semismall, although it is proper and
`dim (X ×_Y X) ≤ dim X`. Catches a definition without surjectivity.
Catalogue: rt-def-semismall-map. -/
theorem not_isSemismall_of_isEmpty [IsEmpty X] [Nonempty Y] : ¬ f.IsSemismall := by
  rintro ⟨-, hs, -⟩
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨x, -⟩ := hs.surj y
  exact isEmptyElim x

/-- A proper surjective map is semismall exactly when its defect of semismallness is `0`.
Catches the reversed subtraction `dim X − dim (X ×_Y X)`.
Catalogue: rt-def-defect-semismallness. -/
theorem isSemismall_iff_semismallDefect_eq_zero :
    f.IsSemismall ↔ IsProper f ∧ Surjective f ∧ f.semismallDefect = 0 := by
  have hle : topologicalKrullDim X ≤ topologicalKrullDim ↥(pullback f f : Scheme.{u}) :=
    (pullback.diagonal f).isEmbedding.isInducing.topologicalKrullDim_le
  have key : topologicalKrullDim ↥(pullback f f : Scheme.{u}) ≤ topologicalKrullDim X ↔
      f.semismallDefect = 0 := by
    unfold semismallDefect
    rw [tsub_eq_zero_iff_le]
    rcases isEmpty_or_nonempty X with hX | hX
    · have : IsEmpty ↥(pullback f f : Scheme.{u}) := ⟨fun p => isEmptyElim (pullback.fst f f p)⟩
      simp [AlgebraicGeometry_Perverse_Semismall_Sanity.dim_eq_bot]
    · obtain ⟨b, hb⟩ := WithBot.ne_bot_iff_exists.mp (AlgebraicGeometry_Perverse_Semismall_Sanity.dim_ne_bot (T := X))
      obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_le_ne_bot (AlgebraicGeometry_Perverse_Semismall_Sanity.dim_ne_bot (T := X)) hle)
      rw [← ha, ← hb, WithBot.unbotD_coe, WithBot.unbotD_coe, WithBot.coe_le_coe]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, key.mp h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, key.mpr h3⟩⟩

/-- An isomorphism (a finite map) has defect of semismallness `0`. Catches a defect measured by
`dim (X ×_Y X)` alone. Catalogue: rt-def-defect-semismallness. -/
theorem semismallDefect_of_isIso [IsIso f] : f.semismallDefect = 0 :=
  ((isSemismall_iff_semismallDefect_eq_zero f).mp (isSemismall_of_isIso f)).2.2

/-- For the identity of a point `Spec K`, the whole base is a relevant stratum (`d = 0`,
`dim S = dim X = 0`). Catches a definition requiring `d > 0`.
Catalogue: rt-def-relevant-stratum. -/
theorem isRelevantStratum_id_spec (K : Type u) [Field K] :
    Scheme.Hom.IsRelevantStratum (𝟙 (Spec (.of K))) Set.univ := by
  refine ⟨isClosed_univ.isLocallyClosed, Set.univ_nonempty, 0, fun y _ => ?_, ?_⟩
  · have : Nonempty ↥((𝟙 (Spec (.of K)) : Spec (.of K) ⟶ _) ⁻¹' {y}) := ⟨⟨y, rfl⟩⟩
    simpa using AlgebraicGeometry_Perverse_Semismall_Sanity.dim_eq_zero
  · simp [AlgebraicGeometry_Perverse_Semismall_Sanity.dim_eq_zero]

/-- The structure map `𝔸¹_K → Spec K` has a single stratum, the point, with fibre the line of
dimension `d = 1`; it is not relevant, since `0 + 2·1 ≠ 1 = dim 𝔸¹`. Catches `dim S + d = dim X`
(a missing factor `2`). Catalogue: rt-def-relevant-stratum. -/
theorem not_isRelevantStratum_affineLine (K : Type u) [Field K] :
    ¬ (Spec.map (CommRingCat.ofHom (C : K →+* K[X]))).IsRelevantStratum Set.univ := by
  rintro ⟨-, -, d, hd, hS⟩
  have hX : topologicalKrullDim ↥(Spec (.of K[X])) = 1 := by
    rw [← IsPrincipalIdealRing.ringKrullDim_eq_one K[X] (Polynomial.not_isField K)]
    exact PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim K[X]
  obtain ⟨y⟩ : Nonempty ↥(Spec (.of K)) := inferInstance
  have hfib := hd y trivial
  have huniv : (Spec.map (CommRingCat.ofHom (C : K →+* K[X]))) ⁻¹' {y} = Set.univ :=
    Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _
  rw [huniv, IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ _).isHomeomorph,
    hX] at hfib
  have hd1 : d = 1 := by exact_mod_cast hfib.symm
  subst hd1
  rw [hX, AlgebraicGeometry_Perverse_Semismall_Sanity.dim_eq_zero, zero_add] at hS
  have h2 : (2 * 1 : ℕ) = 1 := by exact_mod_cast hS
  omega

end AlgebraicGeometry.Scheme.Hom

namespace TransversalSlice

variable {Y : Type*} [TopologicalSpace Y]

/-- A transversal slice to the open stratum `S = Y` is the point itself. Catches a slice that
need only lie in `S` (a neighbourhood in the stratum instead of a normal slice).
Catalogue: rt-con-transversal-slice. -/
theorem slice_eq_singleton_of_univ {y : Y} (T : TransversalSlice Set.univ (Set.mem_univ y)) :
    T.slice = {y} := by
  simpa using T.slice_inter

/-- A transversal slice to a point stratum `S = {y}` is the whole neighbourhood. Catches a chart
not required to restrict to the inclusion of the slice. Catalogue: rt-con-transversal-slice. -/
theorem slice_eq_nbhd_of_singleton {y : Y} (T : TransversalSlice {y} (Set.mem_singleton y)) :
    T.slice = T.nbhd := by
  refine le_antisymm T.slice_subset fun x hx => ?_
  obtain ⟨s, z⟩ := T.chart ⟨x, hx⟩
  have hs : s = ⟨y, rfl, T.mem_nbhd⟩ := Subtype.ext s.2.1
  have hx' : (T.chart.symm (T.chart ⟨x, hx⟩) : Y) = x := by simp
  rcases h : T.chart ⟨x, hx⟩ with ⟨s', z'⟩
  have hs' : s' = ⟨y, rfl, T.mem_nbhd⟩ := Subtype.ext s'.2.1
  rw [h, hs', T.chart_symm_slice] at hx'
  exact hx' ▸ z'.2

/-- Every point of every space has a transversal slice to the open stratum `S = Y`: the point
itself, with the identity chart. Catches unsatisfiable laws. Catalogue: rt-con-transversal-slice. -/
theorem nonempty_univ (y : Y) : Nonempty (TransversalSlice Set.univ (Set.mem_univ y)) :=
  ⟨{ nbhd := Set.univ, isOpen_nbhd := isOpen_univ, mem_nbhd := trivial, slice := {y},
     mem_slice := rfl, slice_subset := Set.subset_univ _, slice_inter := by simp,
     contractible := inferInstance,
     chart :=
      { toFun := fun x => (⟨x.1, trivial, trivial⟩, ⟨y, rfl⟩)
        invFun := fun p => ⟨p.1.1, trivial⟩
        left_inv := fun _ => rfl
        right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
     chart_symm_stratum := fun _ => rfl
     chart_symm_slice := fun z => z.2.symm }⟩

end TransversalSlice

namespace TopCat

variable {k : Type u} [Field k] {E X : TopCat.{u}}

/-- With empty total space, the local system of every stratum is zero. Catches the fibre
cohomology of the base in place of that of `f`.
Catalogue: rt-con-monodromy-local-system-relevant-stratum. -/
theorem isZero_relevantStratumLocalSystem_of_isEmpty [IsEmpty E] (f : E ⟶ X) (S : Set X)
    (d : ℕ) : IsZero (relevantStratumLocalSystem k f S d) := by
  have hH : ∀ U : Opens X, IsZero (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{u} k) (2 * d)).obj (ModuleCat.of k k)).obj
        (TopCat.of ((Opens.map f).obj U))) := by
    intro U
    rcases Nat.eq_zero_or_pos (2 * d) with h0 | hj
    · rw [h0]
      have : IsEmpty (ZerothHomotopy ((Opens.map f).obj U)) :=
        ⟨fun z => Quotient.inductionOn z fun y => isEmptyElim y⟩
      exact (TopCat.singularHomology₀Iso _ _).isZero_iff.mpr
        (isColimitEquivIsInitialOfIsEmpty _ (colimit.cocone _) (colimit.isColimit _)).isZero
    · exact AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ _ _ _
        hj.ne'
  have hP : IsZero (fiberCohomologyPresheaf k f (2 * d)) := Functor.isZero _ fun U => by
    have : Subsingleton ((fiberCohomologyPresheaf k f (2 * d)).obj U) :=
      ⟨fun a b => (hH U.unop).eq_of_src a b⟩
    exact ModuleCat.isZero_of_subsingleton _
  exact Functor.map_isZero _
    ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).map_isZero hP)

/-- With totally disconnected total space (for instance a discrete one, the source of a finite
map), the local system of fibre dimension `d ≥ 1` is zero, its degree `2d` being positive. Catches
a local system in degree `0`. Catalogue: rt-con-monodromy-local-system-relevant-stratum. -/
theorem isZero_relevantStratumLocalSystem_of_totallyDisconnectedSpace
    [TotallyDisconnectedSpace E] (f : E ⟶ X) (S : Set X) {d : ℕ} (hd : 1 ≤ d) :
    IsZero (relevantStratumLocalSystem k f S d) := by
  have hH : ∀ U : Opens X, IsZero (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{u} k) (2 * d)).obj (ModuleCat.of k k)).obj
        (TopCat.of ((Opens.map f).obj U))) := fun _ =>
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ _ _ _
      (by omega)
  have hP : IsZero (fiberCohomologyPresheaf k f (2 * d)) := Functor.isZero _ fun U => by
    have : Subsingleton ((fiberCohomologyPresheaf k f (2 * d)).obj U) :=
      ⟨fun a b => (hH U.unop).eq_of_src a b⟩
    exact ModuleCat.isZero_of_subsingleton _
  exact Functor.map_isZero _
    ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).map_isZero hP)

end TopCat

namespace LieAlgebra

variable (L : Type u) [LieRing L] [LieAlgebra ℂ L] [LieAlgebra ℚ L]

/-- The adjoint group of an abelian Lie algebra is trivial (`exp (ad x) = exp 0 = 1`). Catches
the full group `GL(𝔤)` or `Aut(𝔤)` in place of the adjoint group.
Catalogue: rt-con-monodromy-representation-adjoint-quotient-fibration. -/
theorem adjointGroup_eq_bot [IsLieAbelian L] : adjointGroup L = ⊥ := by
  rw [adjointGroup, Subgroup.closure_eq_bot_iff]
  rintro e ⟨x, h, rfl⟩
  have hD : (LieDerivation.ad ℂ L x).toLinearMap = 0 := by
    ext z
    rw [LinearMap.zero_apply, LieDerivation.coe_ad_apply_eq_ad_apply, LieAlgebra.ad_apply]
    exact trivial_lie_zero L L x z
  ext z
  change IsNilpotent.exp (LieDerivation.ad ℂ L x).toLinearMap z = z
  rw [hD, IsNilpotent.exp_zero, Module.End.one_apply]

/-- For an abelian Lie algebra the adjoint-quotient map is injective (its fibre `G / T` is a
point). Catches a quotient by a relation coarser than adjoint conjugacy.
Catalogue: rt-con-monodromy-representation-adjoint-quotient-fibration. -/
theorem adjointQuotientMap_injective [Module.Finite ℂ L] [IsLieAbelian L] [TopologicalSpace L] :
    Function.Injective (adjointQuotientMap L) := by
  intro x y hxy
  have := Quot.eqvGen_exact hxy
  clear hxy
  induction this with
  | rel a b h =>
    obtain ⟨g, hg, hab⟩ := h
    rw [adjointGroup_eq_bot, Subgroup.mem_bot] at hg
    subst hg
    exact Subtype.ext hab
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit [LieAlgebra ℚ L] in
/-- An element of `𝔤_rs` with nilpotent `ad x` has `ad x = 0`: a nonzero ad-nilpotent element
(a regular nilpotent, or a non-central element of the Heisenberg algebra) is not regular
semisimple. Catches a locus dropping the semisimplicity of `ad x`.
Catalogue: rt-con-monodromy-representation-adjoint-quotient-fibration. -/
theorem ad_eq_zero_of_mem_regularSemisimpleLocus_of_isNilpotent [Module.Finite ℂ L] {x : L}
    (hx : x ∈ regularSemisimpleLocus L) (hn : IsNilpotent (ad ℂ L x)) : ad ℂ L x = 0 :=
  Module.End.eq_zero_of_isNilpotent_isSemisimple hn hx.2

end LieAlgebra

namespace RT.Witnesses.AlgebraicGeometry.Perverse.Semismall

/-- The line stratum `S = ℂ × {0}` of `ℂ²`. -/
def lineStratum : Set (ℂ × ℂ) := {p | p.2 = 0}

/-- The hyperplane section `Σ = {0} × ℂ` of `ℂ²` through the origin. -/
def hyperplaneSection : Set (ℂ × ℂ) := {p | p.1 = 0}

lemma zero_mem_lineStratum : ((0, 0) : ℂ × ℂ) ∈ lineStratum := rfl

lemma convex_hyperplaneSection : Convex ℝ hyperplaneSection := by
  intro p hp q hq a b _ _ _
  simp only [hyperplaneSection, Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst] at hp hq ⊢
  rw [hp, hq, smul_zero, smul_zero, add_zero]

instance : ContractibleSpace hyperplaneSection :=
  convex_hyperplaneSection.contractibleSpace ⟨0, rfl⟩

/-- The transversal slice `{0} × ℂ` at the origin to the line stratum `ℂ × {0}` of `ℂ²`, with
the product chart `ℂ² ≃ (ℂ × {0}) × ({0} × ℂ)`.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §4.2.1, prose (a Euclidean neighbourhood cut by `dim S` hyperplanes through `y`).
Catalogue: rt-con-transversal-slice. -/
def line : TransversalSlice lineStratum zero_mem_lineStratum where
  nbhd := Set.univ
  isOpen_nbhd := isOpen_univ
  mem_nbhd := trivial
  slice := hyperplaneSection
  mem_slice := rfl
  slice_subset := Set.subset_univ _
  slice_inter := by
    ext ⟨a, b⟩
    simp [hyperplaneSection, lineStratum, Prod.ext_iff]
  contractible := inferInstance
  chart :=
    { toFun := fun p => (⟨(p.1.1, 0), rfl, trivial⟩, ⟨(0, p.1.2), rfl⟩)
      invFun := fun q => ⟨(q.1.1.1, q.2.1.2), trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨⟨a, b⟩, hb, _⟩, ⟨⟨c, d⟩, hc⟩⟩ => by
        simp only [lineStratum, hyperplaneSection, Set.mem_ofPred_eq] at hb hc
        subst hb hc
        rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  chart_symm_stratum := fun ⟨⟨a, b⟩, hb, _⟩ => by
    simp only [lineStratum, Set.mem_ofPred_eq] at hb
    subst hb
    rfl
  chart_symm_slice := fun ⟨⟨c, d⟩, hc⟩ => by
    simp only [hyperplaneSection, Set.mem_ofPred_eq] at hc
    subst hc
    rfl

end RT.Witnesses.AlgebraicGeometry.Perverse.Semismall
