/-
Convergence and smoothness of the fibre integrals of collapsing subgraphs.
-/
import Canon.Lemmas.Analysis.ParametricSetIntegral
import Canon.Lemmas.Analysis.TriangularSectors
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.ConfigurationScales
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Normalise
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Fibre integrals in triangular sectors

The relative positions of a collapsing subgraph, completed by the scale of the first point, are
covered by triangular sectors in which the heights and the differences along the edges are
monomials times units.  In such coordinates every factor of the product, pulled back at scale
zero, extends smoothly to the closed sector, as the two-point extension may be taken along any
lift.  So the fibre integral converges and depends smoothly on the point of the boundary, without
a compactification of the configuration spaces.

## Main definitions

* `BVBFV.FaceGraph.sectorMap`: relative positions with given sector coordinates.

## Main results

* `BVBFV.FaceGraph.exists_sectorPiece`: the pulled-back product extends smoothly to a sector.
* `BVBFV.FaceGraph.exists_fibreIntegral`: the fibre integral converges and is smooth.
-/

open Set Filter MeasureTheory Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k' m N : ℕ} {P : PolarisedManifold n}

/-- Pulling back forms is smooth in the form and the linear map together. -/
theorem contDiffOn_compContinuousLinearMap {X E E' : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {q : ℕ} {s : Set X} {a : X → E [⋀^Fin q]→L[ℝ] ℝ}
    {A : X → E' →L[ℝ] E} (ha : ContDiffOn ℝ ∞ a s) (hA : ContDiffOn ℝ ∞ A s) :
    ContDiffOn ℝ ∞ (fun x => (a x).compContinuousLinearMap (A x)) s :=
  Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn (ha.prodMk hA)

section Coordinates

variable (b : Basis (Fin N) ℝ (ConfigurationVector n k' m))

/-- Relative positions with given coordinates. -/
def relativeCoordinates : (Fin N → ℝ) ≃L[ℝ] ConfigurationVector n k' m :=
  b.equivFun.symm.toContinuousLinearEquiv

theorem relativeCoordinates_single (i : Fin N) :
    relativeCoordinates b (Pi.single i 1) = b i := by
  simp [relativeCoordinates]

/-- The position of a point, homogeneous in the scale and the relative positions. -/
def homogeneousPosition (a : FacePoint k' m) :
    (Fin (N + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) => ℝ) 0).smulRight
      (pointPosition a 0) +
    (pointLinear a).comp ((relativeCoordinates b : (Fin N → ℝ) →L[ℝ] _).comp
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ))

theorem homogeneousPosition_apply (a : FacePoint k' m) (x : Fin (N + 1) → ℝ) :
    homogeneousPosition b a x =
      x 0 • pointPosition a 0 + pointLinear a (relativeCoordinates b (Fin.tail x)) :=
  rfl

theorem homogeneousPosition_eq_smul (a : FacePoint k' m) {x : Fin (N + 1) → ℝ} (hx : x 0 ≠ 0) :
    homogeneousPosition b a x =
      x 0 • pointPosition a (relativeCoordinates b ((x 0)⁻¹ • Fin.tail x)) := by
  rw [homogeneousPosition_apply, pointPosition_eq_add a (relativeCoordinates b _), smul_add,
    map_smul, map_smul, smul_smul, mul_inv_cancel₀ hx, one_smul]

theorem homogeneousPosition_inl_zero (x : Fin (N + 1) → ℝ) :
    homogeneousPosition b (Sum.inl 0) x = x 0 • EuclideanSpace.single 0 1 := by
  simp [homogeneousPosition_apply, pointPosition, pointLinear, boundaryRelative]

end Coordinates

namespace FaceGraph

variable (Γ : FaceGraph k' m P) (b : Basis (Fin N) ℝ (ConfigurationVector n k' m))

/-- The linear maps to resolve: the heights of the bulk points and the edges. -/
abbrev SectorIndex : Type :=
  Fin (k' + 1) ⊕ Fin Γ.edgeCount

/-- A height, as a vertical vector, or the difference along an edge. -/
def sectorLinear : Γ.SectorIndex → (Fin (N + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))
  | Sum.inl v => ((EuclideanSpace.proj (0 : Fin (n + 1))).comp
      (homogeneousPosition b (Sum.inl v))).smulRight (EuclideanSpace.single 0 1)
  | Sum.inr e => homogeneousPosition b (Γ.ends e).2 - homogeneousPosition b (Γ.ends e).1

theorem sectorLinear_inl_apply (v : Fin (k' + 1)) (x : Fin (N + 1) → ℝ) :
    Γ.sectorLinear b (Sum.inl v) x 0 = homogeneousPosition b (Sum.inl v) x 0 := by
  simp [sectorLinear]

/-- None of the maps vanishes. -/
theorem sectorLinear_ne_zero (i : Γ.SectorIndex) : Γ.sectorLinear b i ≠ 0 := by
  let z₁ : ConfigurationVector n k' m :=
    (fun v => EuclideanSpace.single 0 ((v : ℕ) + 2 : ℝ), 0)
  have hh : ∀ a : FacePoint k' m, pointPosition a z₁ 0 =
      Sum.elim (fun v : Fin (k' + 1) => ((v : ℕ) + 1 : ℝ)) (fun _ => 0) a := by
    rintro (v | b')
    · refine Fin.cases ?_ (fun v => ?_) v
      · simp [pointPosition, boundaryRelative]
      · simp [pointPosition, boundaryRelative, z₁]
        ring
    · simp [pointPosition, z₁]
  have hval : ∀ a, homogeneousPosition b a (Fin.cons 1 ((relativeCoordinates b).symm z₁)) 0 =
      Sum.elim (fun v : Fin (k' + 1) => ((v : ℕ) + 1 : ℝ)) (fun _ => 0) a := fun a => by
    rw [homogeneousPosition_eq_smul b a (by simp)]
    simp [hh]
  intro hi
  have h0 := congrArg
    (fun f : (Fin (N + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) =>
      f (Fin.cons 1 ((relativeCoordinates b).symm z₁)) 0) hi
  simp only [zero_apply, PiLp.zero_apply] at h0
  rcases i with v | e
  · rw [sectorLinear_inl_apply, hval] at h0
    simp only [Sum.elim_inl] at h0
    linarith [(v : ℕ).cast_nonneg (α := ℝ)]
  · simp only [sectorLinear, sub_apply, PiLp.sub_apply, hval, sub_eq_zero] at h0
    have hne := Γ.edge_ne e
    have hbulk := Γ.edge_bulk e
    revert h0 hne hbulk
    obtain ⟨a, a'⟩ := Γ.ends e
    intro h0 hne hbulk
    rcases a with v | b₁ <;> rcases a' with v' | b₂ <;> simp only [Sum.elim_inl, Sum.elim_inr] at h0
    · refine hne (congrArg Sum.inl (Fin.ext ?_))
      have h1 : ((v : ℕ) : ℝ) = (v' : ℕ) := by linarith
      exact_mod_cast h1
    · linarith [(v : ℕ).cast_nonneg (α := ℝ)]
    · linarith [(v' : ℕ).cast_nonneg (α := ℝ)]
    · exact hbulk b₁ b₂ rfl

/-- A triangular sector on which the maps are monomials times units. -/
structure IsSector (θ : Fin (N + 1) → Fin (N + 1) → ℝ) (rank : Γ.SectorIndex → Fin (N + 1))
    (unit : Γ.SectorIndex → (Fin (N + 1) → ℝ) → EuclideanSpace ℝ (Fin (n + 1))) : Prop where
  /-- The coordinates are unique where positive. -/
  injOn : InjOn (TriangularSectors.point θ) {ρ | ∀ i, 0 < ρ i}
  /-- The units are smooth. -/
  smooth : ∀ i, ContDiff ℝ ∞ (unit i)
  /-- The maps are monomials times units. -/
  eq : ∀ i ρ, Γ.sectorLinear b i (TriangularSectors.point θ ρ) =
    TriangularSectors.monomial (rank i) ρ • unit i ρ

variable (θ : Fin (N + 1) → Fin (N + 1) → ℝ)
  (rank : Γ.SectorIndex → Fin (N + 1))
  (unit : Γ.SectorIndex → (Fin (N + 1) → ℝ) → EuclideanSpace ℝ (Fin (n + 1)))

/-- The point with leading coordinate one and the other sector coordinates `ρ`. -/
def sectorPoint (ρ : Fin N → ℝ) : Fin (N + 1) → ℝ :=
  TriangularSectors.point θ (Fin.cons 1 ρ)

/-- The relative positions with sector coordinates `ρ`. -/
def sectorMap (ρ : Fin N → ℝ) : Fin N → ℝ :=
  (sectorPoint θ ρ 0)⁻¹ • Fin.tail (sectorPoint θ ρ)

/-- The coordinates at which the units do not degenerate. -/
def unitRegion : Set (Fin N → ℝ) :=
  {ρ | (∀ v, 0 < unit (Sum.inl v) (Fin.cons 1 ρ) 0) ∧
    ∀ e, unit (Sum.inr e) (Fin.cons 1 ρ) ≠ 0}

/-- The closed sector away from the degeneration of the units. -/
def sectorDomain : Set (Fin N → ℝ) :=
  (univ.pi fun _ => Ici 0) ∩ Γ.unitRegion unit

/-- The open sector away from the degeneration of the units. -/
def positiveDomain : Set (Fin N → ℝ) :=
  (univ.pi fun _ => Ioi 0) ∩ Γ.unitRegion unit

theorem contDiff_cons_one :
    ContDiff ℝ ∞ (fun ρ : Fin N → ℝ => (Fin.cons 1 ρ : Fin (N + 1) → ℝ)) :=
  contDiff_pi.2 fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using contDiff_const
    · simpa using contDiff_apply ℝ ℝ j

theorem cons_one_pos {ρ : Fin N → ℝ} (h : ∀ i, 0 < ρ i) :
    ∀ i, 0 < (Fin.cons 1 ρ : Fin (N + 1) → ℝ) i :=
  fun i => Fin.cases (by simp) (fun j => by simpa using h j) i

theorem cons_one_nonneg {ρ : Fin N → ℝ} (h : ∀ i, 0 ≤ ρ i) :
    ∀ i, 0 ≤ (Fin.cons 1 ρ : Fin (N + 1) → ℝ) i :=
  fun i => Fin.cases (by simp) (fun j => by simpa using h j) i

theorem contDiff_sectorPoint : ContDiff ℝ ∞ (sectorPoint θ) :=
  (TriangularSectors.contDiff_point θ).comp contDiff_cons_one

theorem measurable_sectorMap : Measurable (sectorMap θ) := by
  have h : Continuous (sectorPoint θ) := (contDiff_sectorPoint θ).continuous
  exact ((continuous_apply _).comp h).measurable.inv.smul
    (TriangularSectors.contDiff_tail.continuous.comp h).measurable

variable {Γ b θ rank unit}

theorem isOpen_unitRegion (hu : ∀ i, ContDiff ℝ ∞ (unit i)) : IsOpen (Γ.unitRegion unit) := by
  have hc : ∀ i, Continuous fun ρ : Fin N → ℝ => unit i (Fin.cons 1 ρ) := fun i =>
    ((hu i).comp contDiff_cons_one).continuous
  rw [unitRegion, ofPred_and, ofPred_forall, ofPred_forall]
  exact (isOpen_iInter_of_finite fun v => isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 _ 0).comp (hc _))).inter
      (isOpen_iInter_of_finite fun e => isOpen_ne_fun (hc _) continuous_const)

theorem isOpen_positiveDomain (hu : ∀ i, ContDiff ℝ ∞ (unit i)) :
    IsOpen (Γ.positiveDomain unit) :=
  (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi).inter (isOpen_unitRegion hu)

theorem positiveDomain_subset : Γ.positiveDomain unit ⊆ Γ.sectorDomain unit :=
  fun _ h => ⟨fun i hi => (h.1 i hi).out.le, h.2⟩

theorem uniqueDiffOn_sectorDomain (hu : ∀ i, ContDiff ℝ ∞ (unit i)) :
    UniqueDiffOn ℝ (Γ.sectorDomain unit) :=
  (UniqueDiffOn.univ_pi fun _ => uniqueDiffOn_Ici 0).inter (isOpen_unitRegion hu)

/-- A continuous function non-negative on the open sector is so on the closed one. -/
theorem nonneg_of_nonneg_positiveDomain (hu : ∀ i, ContDiff ℝ ∞ (unit i)) {f : (Fin N → ℝ) → ℝ}
    (hf : Continuous f) (h : ∀ ρ ∈ Γ.positiveDomain unit, 0 ≤ f ρ) {ρ : Fin N → ℝ}
    (hρ : ρ ∈ Γ.sectorDomain unit) : 0 ≤ f ρ := by
  have ht : Tendsto (fun ε : ℝ => fun i => ρ i + ε) (𝓝[>] 0) (𝓝 ρ) :=
    ((continuous_pi fun i => continuous_const.add continuous_id).tendsto' (0 : ℝ) ρ
      (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ((hf.tendsto ρ).comp ht) ?_
  filter_upwards [self_mem_nhdsWithin,
    ht.eventually ((isOpen_unitRegion hu).mem_nhds hρ.2)] with ε (hε : 0 < ε) h'
  exact h _ ⟨fun i hi => show 0 < ρ i + ε from
    add_pos_of_nonneg_of_pos (hρ.1 i hi) hε, h'⟩

section Sector

variable (S : Γ.IsSector b θ rank unit)
include S

theorem height_eq (v : Fin (k' + 1)) (ρ : Fin N → ℝ) :
    homogeneousPosition b (Sum.inl v) (sectorPoint θ ρ) 0 =
      TriangularSectors.monomial (rank (Sum.inl v)) (Fin.cons 1 ρ) *
        unit (Sum.inl v) (Fin.cons 1 ρ) 0 := by
  rw [← sectorLinear_inl_apply, sectorPoint, S.eq]
  rfl

theorem scale_pos {ρ : Fin N → ℝ} (hρ : ρ ∈ Γ.positiveDomain unit) : 0 < sectorPoint θ ρ 0 := by
  have h := height_eq S 0 ρ
  rw [homogeneousPosition_inl_zero] at h
  simp at h
  rw [h]
  exact mul_pos (TriangularSectors.monomial_pos _ (cons_one_pos fun i => hρ.1 i (mem_univ i)))
    (hρ.2.1 0)

theorem homogeneousPosition_sectorPoint {ρ : Fin N → ℝ} (hρ : ρ ∈ Γ.positiveDomain unit)
    (a : FacePoint k' m) : homogeneousPosition b a (sectorPoint θ ρ) =
      sectorPoint θ ρ 0 • pointPosition a (relativeCoordinates b (sectorMap θ ρ)) :=
  homogeneousPosition_eq_smul b a (scale_pos S hρ).ne'

theorem pointPosition_sectorMap_zero_pos {ρ : Fin N → ℝ} (hρ : ρ ∈ Γ.positiveDomain unit)
    (v : Fin (k' + 1)) :
    0 < pointPosition (Sum.inl v) (relativeCoordinates b (sectorMap θ ρ)) 0 := by
  have h := height_eq S v ρ
  rw [homogeneousPosition_sectorPoint S hρ, PiLp.smul_apply, smul_eq_mul] at h
  exact pos_of_mul_pos_right (h ▸ mul_pos (TriangularSectors.monomial_pos _
    (cons_one_pos fun i => hρ.1 i (mem_univ i))) (hρ.2.1 v)) (scale_pos S hρ).le

theorem pointPosition_sectorMap_zero_nonneg {ρ : Fin N → ℝ} (hρ : ρ ∈ Γ.positiveDomain unit)
    (a : FacePoint k' m) :
    0 ≤ pointPosition a (relativeCoordinates b (sectorMap θ ρ)) 0 := by
  rcases a with v | b'
  · exact (pointPosition_sectorMap_zero_pos S hρ v).le
  · simp [pointPosition]

theorem contDiffAt_sectorMap {ρ : Fin N → ℝ} (hρ : ρ ∈ Γ.positiveDomain unit) :
    ContDiffAt ℝ ∞ (sectorMap θ) ρ :=
  (((contDiff_apply ℝ ℝ (0 : Fin (N + 1))).comp (contDiff_sectorPoint θ)).contDiffAt.inv
      (scale_pos S hρ).ne').smul
    (TriangularSectors.contDiff_tail.comp (contDiff_sectorPoint θ)).contDiffAt

theorem injOn_sectorMap : InjOn (sectorMap θ) (Γ.positiveDomain unit) := by
  intro ρ hρ ρ' hρ' h
  have hs := scale_pos S hρ
  have hs' := scale_pos S hρ'
  have hsmul : ∀ (t : ℝ) (σ : Fin N → ℝ),
      TriangularSectors.point θ (Fin.cons t σ) = t • sectorPoint θ σ := fun t σ => by
    simp [sectorPoint, TriangularSectors.point_succ]
  have hx : sectorPoint θ ρ' 0 • sectorPoint θ ρ = sectorPoint θ ρ 0 • sectorPoint θ ρ' := by
    ext i
    refine Fin.cases (mul_comm _ _) (fun j => ?_) i
    have hj := congrFun h j
    simp only [sectorMap, Pi.smul_apply, Fin.tail, smul_eq_mul] at hj
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp at hj
    linarith
  rw [← hsmul, ← hsmul] at hx
  have h1 := S.injOn (fun i => Fin.cases (by simpa using hs')
    (fun j => by simpa using (hρ.1 j (mem_univ j)).out) i)
    (fun i => Fin.cases (by simpa using hs)
      (fun j => by simpa using (hρ'.1 j (mem_univ j)).out) i) hx
  exact funext fun j => by simpa using congrFun h1 j.succ

/-- The first end and the difference of an edge have a common monomial, on which the lift to
nearby pairs rests. -/
theorem exists_edgeScales (e : Fin Γ.edgeCount) :
    ∃ M h r : (Fin N → ℝ) → ℝ, ContDiff ℝ ∞ M ∧ ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ r ∧
      (∀ ρ ∈ Γ.sectorDomain unit, 0 ≤ h ρ ∧ 0 ≤ r ρ ∧ (0 < h ρ ∨ 0 < r ρ)) ∧
      ∀ ρ ∈ Γ.positiveDomain unit, 0 < M ρ ∧ 0 < r ρ ∧
        homogeneousPosition b (Γ.ends e).1 (sectorPoint θ ρ) 0 = M ρ * h ρ ∧
        homogeneousPosition b (Γ.ends e).2 (sectorPoint θ ρ) -
            homogeneousPosition b (Γ.ends e).1 (sectorPoint θ ρ) =
          (M ρ * r ρ) • unit (Sum.inr e) (Fin.cons 1 ρ) := by
  set j := rank (Sum.inr e)
  have hM : ∀ i, ContDiff ℝ ∞ fun ρ : Fin N → ℝ =>
      TriangularSectors.monomial i (Fin.cons 1 ρ) :=
    fun i => (TriangularSectors.contDiff_monomial i).comp contDiff_cons_one
  have hdiff : ∀ ρ, homogeneousPosition b (Γ.ends e).2 (sectorPoint θ ρ) -
      homogeneousPosition b (Γ.ends e).1 (sectorPoint θ ρ) =
        TriangularSectors.monomial j (Fin.cons 1 ρ) • unit (Sum.inr e) (Fin.cons 1 ρ) :=
    fun ρ => S.eq (Sum.inr e) (Fin.cons 1 ρ)
  have hpos : ∀ ρ ∈ Γ.positiveDomain unit, ∀ i, 0 < (Fin.cons 1 ρ : Fin (N + 1) → ℝ) i :=
    fun ρ hρ => cons_one_pos fun i => hρ.1 i (mem_univ i)
  have hunit0 : ∀ v, ContDiff ℝ ∞ fun ρ : Fin N → ℝ => unit (Sum.inl v) (Fin.cons 1 ρ) 0 :=
    fun v => contDiff_euclidean.1 ((S.smooth (Sum.inl v)).comp contDiff_cons_one) 0
  rcases ha : (Γ.ends e).1 with v | b'
  · rcases le_total (rank (Sum.inl v)) j with hle | hle
    · obtain ⟨q, hq, hq0, hq1, hqe⟩ := TriangularSectors.exists_monomial_eq_mul _ _ hle
      refine ⟨fun ρ => TriangularSectors.monomial (rank (Sum.inl v)) (Fin.cons 1 ρ),
        fun ρ => unit (Sum.inl v) (Fin.cons 1 ρ) 0, fun ρ => q (Fin.cons 1 ρ), hM _,
        hunit0 v, hq.comp contDiff_cons_one, fun ρ hρ => ⟨(hρ.2.1 v).le,
          hq0 _ (cons_one_nonneg fun i => hρ.1 i (mem_univ i)), Or.inl (hρ.2.1 v)⟩,
        fun ρ hρ => ⟨TriangularSectors.monomial_pos _ (hpos ρ hρ), hq1 _ (hpos ρ hρ),
          height_eq S v ρ, ?_⟩⟩
      rw [← ha, hdiff, hqe]
    · obtain ⟨q, hq, hq0, -, hqe⟩ := TriangularSectors.exists_monomial_eq_mul _ _ hle
      refine ⟨fun ρ => TriangularSectors.monomial j (Fin.cons 1 ρ),
        fun ρ => q (Fin.cons 1 ρ) * unit (Sum.inl v) (Fin.cons 1 ρ) 0, fun _ => 1, hM _,
        (hq.comp contDiff_cons_one).mul (hunit0 v),
        contDiff_const, fun ρ hρ => ⟨mul_nonneg
          (hq0 _ (cons_one_nonneg fun i => hρ.1 i (mem_univ i))) (hρ.2.1 v).le,
          zero_le_one, Or.inr one_pos⟩,
        fun ρ hρ => ⟨TriangularSectors.monomial_pos _ (hpos ρ hρ), one_pos, ?_, ?_⟩⟩
      · rw [height_eq S v ρ, hqe, mul_assoc]
      · rw [← ha, hdiff, mul_one]
  · refine ⟨fun ρ => TriangularSectors.monomial j (Fin.cons 1 ρ), fun _ => 0, fun _ => 1, hM _,
      contDiff_const, contDiff_const, fun ρ hρ => ⟨le_rfl, zero_le_one, Or.inr one_pos⟩,
      fun ρ hρ => ⟨TriangularSectors.monomial_pos _ (hpos ρ hρ), one_pos, ?_, ?_⟩⟩
    · rw [mul_zero, homogeneousPosition_sectorPoint S hρ]
      simp [pointPosition]
    · rw [← ha, hdiff, mul_one]

variable {y₀ : P.N} {F : ∀ e, NearbyPair n → NearbyPair n [⋀^Fin (Γ.edgeDeg e)]→L[ℝ] ℝ}

/-- At scale zero the propagator on an edge, read in a sector, extends smoothly to the closed
sector. -/
theorem exists_edgeFactor (hF : Γ.IsExtension F y₀) (e : Fin Γ.edgeCount) :
    ∃ φ : EuclideanSpace ℝ (Fin n) × (Fin N → ℝ) →
        (EuclideanSpace ℝ (Fin n) × (Fin N → ℝ)) [⋀^Fin (Γ.edgeDeg e)]→L[ℝ] ℝ,
      ContDiffOn ℝ ∞ φ (boundaryCoordRange P y₀ ×ˢ Γ.sectorDomain unit) ∧
      ∀ x ∈ boundaryCoordRange P y₀ ×ˢ Γ.positiveDomain unit,
        φ x = nearbyPull (F e) (fun x => masterPair (Γ.ends e).1 (Γ.ends e).2
          (0, (x.1, relativeCoordinates b (sectorMap θ x.2)))) x := by
  obtain ⟨M, h, r, hM, hh, hr, hdom, hpos⟩ := exists_edgeScales S e
  set a := (Γ.ends e).1
  set a' := (Γ.ends e).2
  set u : (Fin N → ℝ) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun ρ => unit (Sum.inr e) (Fin.cons 1 ρ)
  have hu : ContDiff ℝ ∞ u := (S.smooth _).comp contDiff_cons_one
  let c₀ : EuclideanSpace ℝ (Fin n) × (Fin N → ℝ) → NearbyPair n := fun x =>
    (x.1, 0, h x.2 • EuclideanSpace.single 0 1, r x.2, u x.2)
  have hc₀ : ContDiff ℝ ∞ c₀ :=
    contDiff_fst.prodMk (contDiff_const.prodMk (((hh.comp contDiff_snd).smul contDiff_const).prodMk
      ((hr.comp contDiff_snd).prodMk (hu.comp contDiff_snd))))
  let C : ℝ × EuclideanSpace ℝ (Fin n) × (Fin N → ℝ) → NearbyPair n := fun y =>
    masterPair a a' (y.1, (y.2.1, relativeCoordinates b (sectorMap θ y.2.2)))
  let C' : ℝ × EuclideanSpace ℝ (Fin n) × (Fin N → ℝ) → NearbyPair n := fun y =>
    (y.2.1 + y.1 • horizontalPart (pointPosition a (relativeCoordinates b (sectorMap θ y.2.2))),
      y.1 * (M y.2.2 / sectorPoint θ y.2.2 0), h y.2.2 • EuclideanSpace.single 0 1, r y.2.2,
      u y.2.2)
  have hsecond : ∀ ρ ∈ Γ.sectorDomain unit,
      0 ≤ (h ρ • EuclideanSpace.single 0 1 + r ρ • u ρ : EuclideanSpace ℝ (Fin (n + 1))) 0 := by
    intro ρ hρ
    refine nonneg_of_nonneg_positiveDomain S.smooth
      ((PiLp.continuous_apply 2 _ 0).comp ((hh.continuous.smul continuous_const).add
        (hr.continuous.smul hu.continuous))) (fun ρ' hρ' => ?_) hρ
    obtain ⟨hMp, -, h1, h2⟩ := hpos ρ' hρ'
    have h3 := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) => z 0) h2
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h1,
      homogeneousPosition_sectorPoint S hρ' a'] at h3
    have h4 := mul_nonneg (scale_pos S hρ').le
      (pointPosition_sectorMap_zero_nonneg S hρ' a')
    refine nonneg_of_mul_nonneg_right ?_ hMp
    simp [u] at h3 ⊢
    nlinarith
  have hc₀dom : ∀ x ∈ boundaryCoordRange P y₀ ×ˢ Γ.sectorDomain unit,
      c₀ x ∈ nearbyPairDomain P (P.incl y₀) := by
    rintro ⟨p, ρ⟩ ⟨hp, hρ⟩
    obtain ⟨h1, h2, h3⟩ := hdom ρ hρ
    have hlift : (WithLp.toLp 2 (Fin.cons 0 fun i => p i) : EuclideanSpace ℝ (Fin (n + 1))) =
        horizontalLift n p := by
      ext l; refine Fin.cases ?_ (fun i => ?_) l <;> simp
    have hmap : nearbyPairMap (c₀ (p, ρ)) = (horizontalLift n p, horizontalLift n p) := by
      simp [nearbyPairMap, c₀, hlift]
    refine ⟨le_rfl, h2, hρ.2.2 e, ?_, hsecond ρ hρ, ?_, ?_, ?_⟩
    · simpa [c₀] using h1
    · simpa [c₀] using h3
    · rw [hmap]; exact hp
    · rw [hmap]; exact hp
  refine ⟨nearbyPull (F e) c₀, ?_, ?_⟩
  · exact contDiffOn_compContinuousLinearMap ((hF e).1.comp hc₀.contDiffOn hc₀dom)
      (hc₀.fderiv_right (m := ∞) (by simp)).contDiffOn
  rintro ⟨p, ρ⟩ ⟨hp, hρ⟩
  have hρ2 : ContDiff ℝ ∞ fun y : ℝ × EuclideanSpace ℝ (Fin n) × (Fin N → ℝ) => y.2.2 :=
    contDiff_snd.comp contDiff_snd
  have hσ : ContDiffAt ℝ ∞ (fun y : ℝ × EuclideanSpace ℝ (Fin n) × (Fin N → ℝ) =>
      relativeCoordinates b (sectorMap θ y.2.2)) (0, (p, ρ)) :=
    (relativeCoordinates b).contDiff.contDiffAt.comp _
      (ContDiffAt.comp (f := fun y : ℝ × EuclideanSpace ℝ (Fin n) × (Fin N → ℝ) => y.2.2)
        (0, (p, ρ)) (contDiffAt_sectorMap S hρ) hρ2.contDiffAt)
  have hC : ContDiffAt ℝ ∞ C (0, (p, ρ)) :=
    (contDiff_masterPair a a').contDiffAt.comp _
      (contDiffAt_fst.prodMk ((contDiff_fst.comp contDiff_snd).contDiffAt.prodMk hσ))
  have hC' : ContDiffAt ℝ ∞ C' (0, (p, ρ)) := by
    refine ((contDiff_fst.comp contDiff_snd).contDiffAt.add (contDiffAt_fst.smul
      ((horizontalProj n).contDiff.contDiffAt.comp _
        ((contDiff_pointPosition a).contDiffAt.comp _ hσ)))).prodMk ?_
    have hden : ContDiff ℝ ∞ fun y : ℝ × EuclideanSpace ℝ (Fin n) × (Fin N → ℝ) =>
        sectorPoint θ y.2.2 0 :=
      (contDiff_apply ℝ ℝ (0 : Fin (N + 1))).comp ((contDiff_sectorPoint θ).comp hρ2)
    refine (contDiffAt_fst.mul ((hM.comp hρ2).contDiffAt.div hden.contDiffAt
      (show sectorPoint θ ρ 0 ≠ 0 from (scale_pos S hρ).ne'))).prodMk ?_
    exact (((hh.comp hρ2).smul contDiff_const).prodMk
      ((hr.comp hρ2).prodMk (hu.comp hρ2))).contDiffAt
  -- the same pairs of points
  have heq : ∀ y : ℝ × EuclideanSpace ℝ (Fin n) × (Fin N → ℝ),
      y.2.2 ∈ Γ.positiveDomain unit → nearbyPairMap (C y) = nearbyPairMap (C' y) := by
    rintro ⟨t, p', ρ'⟩ (hρ' : ρ' ∈ Γ.positiveDomain unit)
    obtain ⟨-, -, h1, h2⟩ := hpos ρ' hρ'
    have hs := scale_pos S hρ'
    rw [homogeneousPosition_sectorPoint S hρ'] at h1 h2
    rw [homogeneousPosition_sectorPoint S hρ'] at h2
    set z := relativeCoordinates b (sectorMap θ ρ')
    set s := sectorPoint θ ρ' 0
    have hz : pointPosition a z 0 = M ρ' * h ρ' / s := by
      rw [eq_div_iff hs.ne', mul_comm]
      simpa using h1
    have hd : pointPosition a' z = pointPosition a z + (M ρ' * r ρ' / s) • u ρ' := by
      rw [← smul_sub] at h2
      rw [← sub_eq_iff_eq_add', div_eq_inv_mul, mul_smul, ← h2, inv_smul_smul₀ hs.ne']
    have key : horizontalLift n (horizontalPart (pointPosition a z)) +
        pointPosition a z 0 • EuclideanSpace.single 0 1 = pointPosition a z := by
      ext l; refine Fin.cases ?_ (fun i => ?_) l <;> simp [horizontalPart, Fin.succ_ne_zero]
    have hlift : ∀ v : EuclideanSpace ℝ (Fin n),
        (WithLp.toLp 2 (Fin.cons 0 fun i => v i) : EuclideanSpace ℝ (Fin (n + 1))) =
          horizontalLift n v := fun v => by
      ext l; refine Fin.cases ?_ (fun i => ?_) l <;> simp
    change nearbyPairMap (masterPair a a' (t, (p', z))) = _
    rw [nearbyPairMap_masterPair]
    simp only [masterPoint, nearbyPairMap, C', hlift, map_add, map_smul]
    rw [hz] at key
    rw [hd]
    generalize horizontalPart (pointPosition a z) = w at key ⊢
    rw [← key]
    refine Prod.ext ?_ ?_ <;> · simp only [s]; module
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (C (t, (p, ρ)) ∈ nearbyPairDomain P (P.incl y₀) ∧ 0 < (C (t, (p, ρ))).2.1 ∧
        0 < (C (t, (p, ρ))).2.2.2.1) ∧
      C' (t, (p, ρ)) ∈ nearbyPairDomain P (P.incl y₀) ∧ 0 < (C' (t, (p, ρ))).2.1 ∧
        0 < (C' (t, (p, ρ))).2.2.2.1 := by
    obtain ⟨hMp, hrp, h1, h2⟩ := hpos ρ hρ
    set z := relativeCoordinates b (sectorMap θ ρ)
    have hne : pointPosition a' z - pointPosition a z ≠ 0 := by
      intro h0
      rw [homogeneousPosition_sectorPoint S hρ, homogeneousPosition_sectorPoint S hρ,
        ← smul_sub, h0, smul_zero] at h2
      exact smul_ne_zero (mul_pos hMp hrp).ne' (hρ.2.2 e) h2.symm
    have htgt : ∀ c, ∀ᶠ t : ℝ in 𝓝[>] 0, masterPoint c (t, (p, z)) ∈
        (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).target := fun c => by
      have ht : Tendsto (fun t : ℝ => masterPoint c (t, (p, z))) (𝓝[>] 0)
          (𝓝[range (𝓡∂ (n + 1))] horizontalLift n p) := by
        refine tendsto_nhdsWithin_iff.2 ⟨(((contDiff_masterPoint (r := ∞) c).continuous.comp
          (continuous_id.prodMk continuous_const)).tendsto' (0 : ℝ) _
            (by simp [masterPoint])).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [range_modelWithCornersEuclideanHalfSpace]
        simpa [masterPoint] using
          mul_nonneg ht.le (pointPosition_sectorMap_zero_nonneg S hρ c)
      exact ht (extChartAt_target_mem_nhdsWithin_of_mem hp)
    filter_upwards [self_mem_nhdsWithin, htgt a, htgt a'] with t (ht : 0 < t) hta hta'
    refine ⟨⟨⟨ht.le, zero_le_one, hne, ?_, ?_, Or.inr one_pos, ?_, ?_⟩, ht, one_pos⟩,
      ⟨(mul_pos ht (div_pos hMp (scale_pos S hρ))).le, hrp.le, hρ.2.2 e, ?_,
        hsecond ρ (positiveDomain_subset hρ), Or.inr hrp, ?_, ?_⟩,
      mul_pos ht (div_pos hMp (scale_pos S hρ)), hrp⟩
    · simpa [C, masterPair] using pointPosition_sectorMap_zero_nonneg S hρ a
    · simpa [C, masterPair] using pointPosition_sectorMap_zero_nonneg S hρ a'
    · rw [show C (t, (p, ρ)) = masterPair a a' (t, (p, z)) from rfl, nearbyPairMap_masterPair]
      exact hta
    · rw [show C (t, (p, ρ)) = masterPair a a' (t, (p, z)) from rfl, nearbyPairMap_masterPair]
      exact hta'
    · simpa [C'] using (hdom ρ (positiveDomain_subset hρ)).1
    · rw [← heq (t, (p, ρ)) hρ, show C (t, (p, ρ)) = masterPair a a' (t, (p, z)) from rfl,
        nearbyPairMap_masterPair]
      exact hta
    · rw [← heq (t, (p, ρ)) hρ, show C (t, (p, ρ)) = masterPair a a' (t, (p, z)) from rfl,
        nearbyPairMap_masterPair]
      exact hta'
  have hdomC : C (0, (p, ρ)) ∈ nearbyPairDomain P (P.incl y₀) := by
    refine ⟨le_rfl, zero_le_one, ?_, ?_, ?_, Or.inr one_pos, ?_, ?_⟩
    · obtain ⟨t, ht⟩ := hev.exists
      exact ht.1.1.2.2.1
    · simpa [C, masterPair] using pointPosition_sectorMap_zero_nonneg S hρ a
    · simpa [C, masterPair] using pointPosition_sectorMap_zero_nonneg S hρ a'
    · rw [show C (0, (p, ρ)) = masterPair a a' (0, (p, _)) from rfl, nearbyPairMap_masterPair,
        show masterPoint a (0, (p, relativeCoordinates b (sectorMap θ ρ))) = horizontalLift n p
          by simp [masterPoint]]
      exact hp
    · rw [show C (0, (p, ρ)) = masterPair a a' (0, (p, _)) from rfl, nearbyPairMap_masterPair,
        show masterPoint a' (0, (p, relativeCoordinates b (sectorMap θ ρ))) = horizontalLift n p
          by simp [masterPoint]]
      exact hp
  have hc' : (fun x : EuclideanSpace ℝ (Fin n) × (Fin N → ℝ) => C' (0, x)) = c₀ :=
    funext fun x => by simp [C', c₀]
  have huniq : nearbyPull (F e) C (0, (p, ρ)) = nearbyPull (F e) C' (0, (p, ρ)) := by
    refine nearbyPull_unique (hF e) (hC.of_le (by simp)) (hC'.of_le (by simp)) hdomC ?_ hev ?_
    · rw [show C' (0, (p, ρ)) = c₀ (p, ρ) from congrFun hc' (p, ρ)]
      exact hc₀dom _ ⟨hp, positiveDomain_subset hρ⟩
    · filter_upwards [(continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds
        ((isOpen_positiveDomain S.smooth).mem_nhds hρ)] with y hy _ using heq y hy
  have hin : DifferentiableAt ℝ
      (fun x : EuclideanSpace ℝ (Fin n) × (Fin N → ℝ) => ((0 : ℝ), x)) (p, ρ) :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have e1 := nearbyPull_comp (F := F e) C
    (fun x : EuclideanSpace ℝ (Fin n) × (Fin N → ℝ) => ((0 : ℝ), x)) (y := (p, ρ))
    (hC.differentiableAt (by simp)) hin
  have e2 := nearbyPull_comp (F := F e) C'
    (fun x : EuclideanSpace ℝ (Fin n) × (Fin N → ℝ) => ((0 : ℝ), x)) (y := (p, ρ))
    (hC'.differentiableAt (by simp)) hin
  rw [huniq, ← e2, show C' ∘ (fun x : EuclideanSpace ℝ (Fin n) × (Fin N → ℝ) => ((0 : ℝ), x)) =
    c₀ from hc'] at e1
  exact e1.symm

/-- **The product pulled back to a sector extends smoothly to the closed sector.** -/
theorem exists_sectorPiece (hF : Γ.IsExtension F y₀) (q : ℕ) :
    ∃ G : EuclideanSpace ℝ (Fin n) × (Fin N → ℝ) → EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ,
      ContDiffOn ℝ ∞ G (boundaryCoordRange P y₀ ×ˢ Γ.sectorDomain unit) ∧
      ∀ p ∈ boundaryCoordRange P y₀, ∀ ρ ∈ Γ.positiveDomain unit, ∀ v,
        G (p, ρ) v = (fderiv ℝ (sectorMap θ) ρ).det *
          Γ.product y₀ F (q + N) (0, (p, relativeCoordinates b (sectorMap θ ρ)))
            (Fin.append (fun i => (0, (v i, 0))) (fun i => (0, (0, b i)))) := by
  classical
  let A := boundaryCoordRange P y₀ ×ˢ Γ.sectorDomain unit
  let A' := boundaryCoordRange P y₀ ×ˢ Γ.positiveDomain unit
  let Λ : EuclideanSpace ℝ (Fin n) × (Fin N → ℝ) → ℝ × FaceSpace n k' m := fun x =>
    (0, (x.1, relativeCoordinates b (sectorMap θ x.2)))
  have hΛ : ∀ x ∈ A', DifferentiableAt ℝ Λ x := fun x hx =>
    (differentiableAt_const _).prodMk (differentiableAt_fst.prodMk
      (((relativeCoordinates b).differentiableAt).comp x
        (((contDiffAt_sectorMap S hx.2).differentiableAt (by simp)).comp x differentiableAt_snd)))
  have hfac : ∀ j ∈ Γ.indexList, ∃ φ : EuclideanSpace ℝ (Fin n) × (Fin N → ℝ) →
      (EuclideanSpace ℝ (Fin n) × (Fin N → ℝ)) [⋀^Fin (Γ.degree j)]→L[ℝ] ℝ,
      ContDiffOn ℝ ∞ φ A ∧ ∀ x ∈ A', φ x =
        (Γ.modelForm y₀ F j (Λ x)).compContinuousLinearMap (fderiv ℝ Λ x) := by
    intro j hj
    rcases j with v | b' | e
    · refine ⟨fun x => (Manifold.formInChartB (𝓡∂ (n + 1)) (P.incl y₀) (Γ.coeff v)
        (horizontalLift n x.1)).compContinuousLinearMap
          ((horizontalLift n).comp (ContinuousLinearMap.fst ℝ _ _)), ?_, fun x hx => ?_⟩
      · exact contDiffOn_compContinuousLinearMap
          ((Γ.smooth_coeff v (P.incl y₀)).comp
            ((horizontalLift n).contDiff.comp contDiff_fst).contDiffOn fun x hx => hx.1)
          contDiffOn_const
      · have h0 : masterPoint (Sum.inl v) ∘ Λ = fun x => horizontalLift n x.1 :=
          funext fun x => by simp [masterPoint, Λ]
        have hd := fderiv_comp x
          ((contDiff_masterPoint (r := 1) (Sum.inl v)).differentiable one_ne_zero _) (hΛ x hx)
        rw [h0, show (fun x : EuclideanSpace ℝ (Fin n) × (Fin N → ℝ) => horizontalLift n x.1) =
          ⇑((horizontalLift n).comp (ContinuousLinearMap.fst ℝ _ _)) from rfl,
          ContinuousLinearMap.fderiv] at hd
        simp only [modelForm, show masterPoint (Sum.inl v) (Λ x) = horizontalLift n x.1 from
          congrFun h0 x]
        rw [hd]
        rfl
    · refine ⟨fun x => (paramForm P y₀ (Γ.field b') x.1).compContinuousLinearMap
        (ContinuousLinearMap.fst ℝ _ _), ?_, fun x hx => ?_⟩
      · exact contDiffOn_compContinuousLinearMap
          ((contDiffOn_paramForm P y₀ (Γ.smooth_field b')).comp contDiff_fst.contDiffOn
            fun x hx => hx.1) contDiffOn_const
      · have h0 : boundaryPosition b' ∘ Λ =
            ⇑(ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (Fin N → ℝ)) :=
          funext fun x => by simp [boundaryPosition, Λ]
        have hd := fderiv_comp x
          ((contDiff_boundaryPosition (r := 1) b').differentiable one_ne_zero _) (hΛ x hx)
        rw [h0, ContinuousLinearMap.fderiv] at hd
        simp only [modelForm, show boundaryPosition b' (Λ x) = x.1 from congrFun h0 x]
        rw [hd]
        rfl
    · obtain ⟨φ, hφ, hφ'⟩ := exists_edgeFactor S hF e
      refine ⟨φ, hφ, fun x hx => (hφ' x hx).trans ?_⟩
      exact nearbyPull_comp (F := F e) (masterPair (Γ.ends e).1 (Γ.ends e).2) Λ
        ((contDiff_masterPair (r := 1) _ _).differentiable one_ne_zero _) (hΛ x hx)
  choose! φ hφ hφ' using hfac
  let fr : Fin N → EuclideanSpace ℝ (Fin n) × (Fin N → ℝ) := fun i => (0, Pi.single i 1)
  refine ⟨fun x => ContinuousAlternatingMap.compContinuousLinearMapCLM
    (ContinuousLinearMap.inl ℝ _ _)
      (frameContraction fr (wedgeForm (q + N) (Γ.indexList.map fun j => ⟨Γ.degree j, φ j x⟩))),
    ?_, fun p hp ρ hρ v => ?_⟩
  · exact (ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (F := ℝ) (ι := Fin q)
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (Fin N → ℝ))).contDiff.comp_contDiffOn
        ((frameContraction fr).contDiff.comp_contDiffOn
          (contDiffOn_wedgeForm Γ.degree φ Γ.indexList hφ))
  set T := fderiv ℝ (sectorMap θ) ρ
  have hDΛ : fderiv ℝ Λ (p, ρ) = ((0 : _ →L[ℝ] ℝ)).prod
      ((ContinuousLinearMap.fst ℝ _ _).prod
        ((relativeCoordinates b : _ →L[ℝ] _).comp (T.comp (ContinuousLinearMap.snd ℝ _ _)))) :=
    ((hasFDerivAt_const (0 : ℝ) _).prodMk (hasFDerivAt_fst.prodMk
      ((relativeCoordinates b).hasFDerivAt.comp (p, ρ)
        (((contDiffAt_sectorMap S hρ).differentiableAt (by simp)).hasFDerivAt.comp (p, ρ)
          hasFDerivAt_snd)))).fderiv
  let emb : ConfigurationVector n k' m →ₗ[ℝ] ℝ × FaceSpace n k' m :=
    (LinearMap.inr ℝ ℝ _).comp (LinearMap.inr ℝ _ _)
  let Tl : (Fin N → ℝ) →ₗ[ℝ] Fin N → ℝ := T.toLinearMap
  let eb : (Fin N → ℝ) ≃ₗ[ℝ] ConfigurationVector n k' m := (relativeCoordinates b).toLinearEquiv
  let Mz : ConfigurationVector n k' m →ₗ[ℝ] ConfigurationVector n k' m :=
    ((eb : (Fin N → ℝ) →ₗ[ℝ] _).comp Tl).comp (eb.symm : _ →ₗ[ℝ] (Fin N → ℝ))
  have hdet : LinearMap.det Mz = LinearMap.det Tl := by
    simp only [Mz, LinearMap.comp_assoc]
    exact LinearMap.det_conj Tl eb
  have hkey := apply_append_eq_det_mul (Γ.product y₀ F (q + N) (Λ (p, ρ)))
    (fun i => ((0 : ℝ), (v i, (0 : ConfigurationVector n k' m)))) emb b Mz
  rw [hdet] at hkey
  refine Eq.trans ?_ hkey
  have hvec : Fin.append (fun i => ((0 : ℝ), (v i, (0 : ConfigurationVector n k' m))))
      (emb ∘ Mz ∘ b) = fderiv ℝ Λ (p, ρ) ∘
        Fin.append (ContinuousLinearMap.inl ℝ _ (Fin N → ℝ) ∘ v) fr := by
    funext l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · simp [hDΛ]
    · have hb : (relativeCoordinates b).symm (b i) = Pi.single i 1 := by
        rw [← relativeCoordinates_single b i]; simp
      simp [hDΛ, fr, emb, Mz, Tl, eb, hb]
  have hlist : (Γ.indexList.map fun j =>
      (⟨Γ.degree j, φ j (p, ρ)⟩ : HomForm (EuclideanSpace ℝ (Fin n) × (Fin N → ℝ)))) =
      (Γ.indexList.map fun j => (⟨Γ.degree j, Γ.modelForm y₀ F j (Λ (p, ρ))⟩ :
        HomForm (ℝ × FaceSpace n k' m))).map (fun a => HomForm.comp a (fderiv ℝ Λ (p, ρ))) := by
    rw [List.map_map]
    exact List.map_congr_left fun j hj => by rw [hφ' j hj (p, ρ) ⟨hp, hρ⟩]; rfl
  rw [hvec, FaceGraph.product, wedgeForm_apply, ← wedgeValue_map_comp, ← hlist,
    ← wedgeForm_apply]
  rfl

end Sector

variable (Γ) {y₀ : P.N} {F : ∀ e, NearbyPair n → NearbyPair n [⋀^Fin (Γ.edgeDeg e)]→L[ℝ] ℝ}

/-- **Convergence and smoothness of the fibre integral** of a collapsing subgraph over relative
positions with bulk points off the boundary and the ends of edges apart. -/
theorem exists_fibreIntegral (hF : Γ.IsExtension F y₀)
    {p₀ : EuclideanSpace ℝ (Fin n)} (hp₀ : p₀ ∈ boundaryCoordRange P y₀) (q : ℕ)
    (b : Basis (Fin N) ℝ (ConfigurationVector n k' m))
    {D : Set (ConfigurationVector n k' m)} (hD : MeasurableSet D)
    (hD' : ∀ z ∈ D, (∀ v, 0 < z.1 v 0) ∧
      ∀ e, pointPosition (Γ.ends e).1 z ≠ pointPosition (Γ.ends e).2 z) :
    ∃ W, IsOpen W ∧ p₀ ∈ W ∧ W ⊆ boundaryCoordRange P y₀ ∧
      ∃ J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ,
        ContDiffOn ℝ ∞ J W ∧ ∀ p ∈ W, ∀ v,
          IntegrableOn (fun z => Γ.product y₀ F (q + N) (0, (p, z))
            (Fin.append (fun i => (0, (v i, 0))) (fun i => (0, (0, b i))))) D ∧
          J p v = ∫ z in D, Γ.product y₀ F (q + N) (0, (p, z))
            (Fin.append (fun i => (0, (v i, 0))) (fun i => (0, (0, b i)))) := by
  classical
  obtain ⟨Dt, _, θ, j, u, c, B, Z, hc, hZ, hZ0, hinj, hu, heq, hcov⟩ :=
    TriangularSectors.exists_cover (Γ.sectorLinear b) (Γ.sectorLinear_ne_zero b) 1
  have S : ∀ d, Γ.IsSector b (θ d) (j d) (u d) := fun d => ⟨hinj d, hu d, heq d⟩
  choose G hG hG' using fun d => exists_sectorPiece (S d) hF q
  -- compact boxes
  let K : Dt → Set (Fin N → ℝ) := fun d => (univ.pi fun _ => Icc 0 B) ∩
    {ρ | (∀ v, c ≤ u d (Sum.inl v) (Fin.cons 1 ρ) 0) ∧
      ∀ e, c ≤ ‖u d (Sum.inr e) (Fin.cons 1 ρ)‖}
  have hcu : ∀ d i, Continuous fun ρ : Fin N → ℝ => u d i (Fin.cons 1 ρ) := fun d i =>
    ((hu d i).comp contDiff_cons_one).continuous
  have hKc : ∀ d, IsCompact (K d) := fun d => by
    refine (isCompact_univ_pi fun _ => isCompact_Icc).inter_right ?_
    rw [ofPred_and, ofPred_forall, ofPred_forall]
    exact (isClosed_iInter fun v => isClosed_le continuous_const
      ((PiLp.continuous_apply 2 _ 0).comp (hcu d _))).inter
        (isClosed_iInter fun e => isClosed_le continuous_const (hcu d _).norm)
  have hKsub : ∀ d, K d ⊆ Γ.sectorDomain (u d) := fun d ρ hρ =>
    ⟨fun i hi => (hρ.1 i hi).1, fun v => hc.trans_le (hρ.2.1 v),
      fun e h0 => absurd ((hρ.2.2 e).trans_eq (by rw [h0, norm_zero])) (not_le.2 hc)⟩
  let Kp : Dt → Set (Fin N → ℝ) := fun d => K d ∩ univ.pi fun _ => Ioi 0
  have hKp : ∀ d, Kp d ⊆ Γ.positiveDomain (u d) := fun d ρ hρ => ⟨hρ.2, (hKsub d hρ.1).2⟩
  have hKpm : ∀ d, MeasurableSet (Kp d) := fun d =>
    (hKc d).measurableSet.inter (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi).measurableSet
  let D' : Set (Fin N → ℝ) := relativeCoordinates b ⁻¹' D
  have hD'm : MeasurableSet D' := (relativeCoordinates b).continuous.measurable hD
  have hcoverage : ∀ᵐ y ∂(volume : Measure (Fin N → ℝ)), y ∈ D' →
      ∃ d, ∃ ρ ∈ Kp d, sectorMap (θ d) ρ = y := by
    have hnull : ∀ f ∈ Z, ∀ᵐ y ∂(volume : Measure (Fin N → ℝ)), f (Fin.cons 1 y) ≠ 0 := by
      intro f hf
      let g : (Fin N → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun y => f (Fin.cons 0 y)
          map_add' := fun y y' => by
            rw [← map_add]; congr 1; ext i; refine Fin.cases ?_ (fun l => ?_) i <;> simp
          map_smul' := fun t y => by
            rw [RingHom.id_apply, ← map_smul]; congr 1; ext i
            refine Fin.cases ?_ (fun l => ?_) i <;> simp }
      have hf1 : ∀ y, f (Fin.cons 1 y) = f (Fin.cons 1 0) + g y := fun y => by
        show _ = _ + f (Fin.cons 0 y)
        rw [← map_add]; congr 1; ext i; refine Fin.cases ?_ (fun l => ?_) i <;> simp
      by_cases hg : g = 0
      · refine Eventually.of_forall fun y h0 => hZ0 f hf (ContinuousLinearMap.ext fun x => ?_)
        rw [hf1, hg] at h0
        simp only [LinearMap.zero_apply, add_zero] at h0
        have hx : x = x 0 • (Fin.cons 1 0 : Fin (N + 1) → ℝ) + Fin.cons 0 (Fin.tail x) := by
          ext i; refine Fin.cases ?_ (fun l => ?_) i <;> simp [Fin.tail]
        rw [zero_apply, hx, map_add, map_smul, h0, smul_zero, zero_add]
        exact LinearMap.congr_fun hg (Fin.tail x)
      · obtain ⟨y₁, hy₁⟩ := LinearMap.surjective hg (-f (Fin.cons 1 0))
        rw [ae_iff]
        refine le_antisymm ((measure_mono (t := (fun y => y + -y₁) ⁻¹'
          (LinearMap.ker g : Set (Fin N → ℝ))) fun y hy => ?_).trans_eq ?_) bot_le
        · have hy' := hf1 y
          rw [not_not.1 (show ¬ f (Fin.cons 1 y) ≠ 0 from hy)] at hy'
          simp only [mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, map_add, map_neg, hy₁]
          linarith
        · rw [measure_preimage_add_right]
          exact Measure.addHaar_submodule volume _ fun h => hg (LinearMap.ker_eq_top.1 h)
    filter_upwards [(ae_ball_iff hZ.countable).2 hnull] with y hy hyD
    set x₀ : Fin (N + 1) → ℝ := Fin.cons 1 y
    have hnorm : 1 ≤ ‖x₀‖ := by
      simpa [x₀] using norm_le_pi_norm x₀ 0
    have hr : 0 < ‖x₀‖ := one_pos.trans_le hnorm
    obtain ⟨d, ρ, hρ, hρc, hρx⟩ := hcov (‖x₀‖⁻¹ • x₀)
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne'])
      fun f hf => by
        rw [map_smul]
        exact smul_ne_zero (inv_ne_zero hr.ne') (hy f hf)
    have hρpos : ∀ i, 0 < ρ i := fun i => (hρ i).1
    set σ := Fin.tail ρ
    have hσpos : ∀ i, 0 < (Fin.cons 1 σ : Fin (N + 1) → ℝ) i :=
      cons_one_pos fun i => hρpos i.succ
    have hpt : TriangularSectors.point (θ d) ρ = ρ 0 • sectorPoint (θ d) σ := by
      simp [sectorPoint, TriangularSectors.point_succ, σ]
    have hmono : ∀ l, TriangularSectors.monomial l ρ =
        ρ 0 * TriangularSectors.monomial l (Fin.cons 1 σ) := fun l => by
      refine Fin.cases ?_ (fun l => ?_) l <;> simp [σ]
    have hunit : ∀ i, u d i (Fin.cons 1 σ) = u d i ρ := fun i => by
      have h1 := heq d i ρ
      rw [hpt, map_smul, sectorPoint, heq d i, smul_smul, ← hmono] at h1
      exact smul_right_injective _ (TriangularSectors.monomial_pos _ hρpos).ne' h1
    have hmap : sectorMap (θ d) σ = y := by
      have hx : sectorPoint (θ d) σ = ((ρ 0)⁻¹ * ‖x₀‖⁻¹) • x₀ := by
        rw [mul_smul, ← hρx, hpt, inv_smul_smul₀ (hρpos 0).ne']
      rw [sectorMap, hx]
      ext i
      simp [x₀, Fin.tail]
      field_simp
      exact mul_div_cancel_left₀ _ (mul_ne_zero hr.ne' (hρpos 0).ne')
    refine ⟨d, σ, ⟨⟨fun i _ => ⟨(hρpos i.succ).le, (hρ i.succ).2⟩, fun v => ?_, fun e => ?_⟩,
      fun i _ => hρpos i.succ⟩, hmap⟩
    · rw [hunit]
      have h1 := heq d (Sum.inl v) ρ
      rw [hρx] at h1
      set M := TriangularSectors.monomial (j d (Sum.inl v)) ρ
      have hM : 0 < M := TriangularSectors.monomial_pos _ hρpos
      set hv := homogeneousPosition b (Sum.inl v) (‖x₀‖⁻¹ • x₀) 0
      have hvpos : 0 < hv := by
        simp only [hv, map_smul, PiLp.smul_apply, smul_eq_mul]
        refine mul_pos (inv_pos.2 hr) ?_
        rw [homogeneousPosition_eq_smul b _ (by simp [x₀])]
        have h2 := hD' _ hyD
        refine Fin.cases ?_ (fun v => ?_) v
        · simp [x₀, pointPosition, boundaryRelative]
        · simpa [x₀, pointPosition, boundaryRelative] using h2.1 v
      have hue : u d (Sum.inl v) ρ = (hv / M) • EuclideanSpace.single 0 1 := by
        rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ hM.ne', ← h1]
        rfl
      have h3 := hρc (Sum.inl v)
      rw [hue, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hvpos hM)] at h3
      rw [hue]
      simpa using h3
    · rw [hunit]
      exact hρc _
  -- a disjoint family of pieces
  let ord := Fintype.equivFin Dt
  let img : Dt → Set (Fin N → ℝ) := fun d => sectorMap (θ d) '' Kp d
  have hcontσ : ∀ d, ContinuousOn (sectorMap (θ d)) (Kp d) := fun d ρ hρ =>
    (contDiffAt_sectorMap (S d) (hKp d hρ)).continuousAt.continuousWithinAt
  have himgm : ∀ d, MeasurableSet (img d) := fun d =>
    (hKpm d).image_of_continuousOn_injOn (hcontσ d) ((injOn_sectorMap (S d)).mono (hKp d))
  let piece : Dt → Set (Fin N → ℝ) := fun d => (img d ∩ D') \ ⋃ d', ⋃ (_ : ord d' < ord d), img d'
  have hpiecem : ∀ d, MeasurableSet (piece d) := fun d => ((himgm d).inter hD'm).diff
    (MeasurableSet.iUnion fun d' => MeasurableSet.iUnion fun _ => himgm d')
  have hdisj : Pairwise (Function.onFun Disjoint piece) := fun d d' hne => by
    refine Set.disjoint_left.2 fun y hy hy' => ?_
    rcases lt_or_gt_of_ne (ord.injective.ne hne) with h | h
    · exact hy'.2 (mem_iUnion₂.2 ⟨d, h, hy.1.1⟩)
    · exact hy.2 (mem_iUnion₂.2 ⟨d', h, hy'.1.1⟩)
  have hunion : D' =ᵐ[volume] ⋃ d, piece d := by
    filter_upwards [hcoverage] with y hy
    refine propext ⟨fun hyD => ?_, fun hyU => ?_⟩
    · obtain ⟨d, ρ, hρ, hρy⟩ := hy hyD
      obtain ⟨d₀, hd₀, hmin⟩ := Finset.exists_min_image
        (Finset.univ.filter fun d => y ∈ img d) ord
        ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, ρ, hρ, hρy⟩⟩
      refine mem_iUnion.2 ⟨d₀, ⟨(Finset.mem_filter.1 hd₀).2, hyD⟩, fun h => ?_⟩
      obtain ⟨d', hlt, hd'⟩ := mem_iUnion₂.1 h
      exact absurd (hmin d' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hd'⟩)) (not_le.2 hlt)
    · obtain ⟨d, hd⟩ := mem_iUnion.1 hyU
      exact hd.1.2
  let T : Dt → Set (Fin N → ℝ) := fun d => Kp d ∩ sectorMap (θ d) ⁻¹' piece d
  have hTm : ∀ d, MeasurableSet (T d) := fun d =>
    (hKpm d).inter (measurable_sectorMap (θ d) (hpiecem d))
  have hTimg : ∀ d, sectorMap (θ d) '' T d = piece d := fun d => by
    rw [image_inter_preimage]
    exact inter_eq_right.2 fun y hy => hy.1.1
  have hdetm : ∀ d, Measurable fun ρ => (fderiv ℝ (sectorMap (θ d)) ρ).det := fun d =>
    (ContinuousLinearMap.continuous_det).measurable.comp (measurable_fderiv ℝ _)
  let Tpos : Dt → Set (Fin N → ℝ) := fun d =>
    T d ∩ {ρ | 0 < (fderiv ℝ (sectorMap (θ d)) ρ).det}
  let Tneg : Dt → Set (Fin N → ℝ) := fun d =>
    T d ∩ {ρ | (fderiv ℝ (sectorMap (θ d)) ρ).det < 0}
  have hTposm : ∀ d, MeasurableSet (Tpos d) := fun d =>
    (hTm d).inter (measurableSet_lt measurable_const (hdetm d))
  have hTnegm : ∀ d, MeasurableSet (Tneg d) := fun d =>
    (hTm d).inter (measurableSet_lt (hdetm d) measurable_const)
  -- Lebesgue measure in the coordinates of relative positions
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := k') (m := m)
  let e := (relativeCoordinates b).toHomeomorph.toMeasurableEquiv
  have hmap : (Measure.map e volume).IsAddHaarMeasure :=
    (relativeCoordinates b).isAddHaarMeasure_map volume
  obtain ⟨s, hs⟩ : ∃ s : NNReal, (volume : Measure (ConfigurationVector n k' m)) =
      s • Measure.map e volume := ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  refine ⟨boundaryCoordRange P y₀, isOpen_boundaryCoordRange P y₀, hp₀, subset_rfl,
    fun p => (s : ℝ) • ∑ d, ((∫ ρ in K d, (1 : ℝ) • G d (p, ρ) ∂(volume.restrict (Tpos d))) -
      ∫ ρ in K d, (1 : ℝ) • G d (p, ρ) ∂(volume.restrict (Tneg d))), ?_, ?_⟩
  · refine (ContDiffOn.sum fun d _ => ?_).const_smul _
    exact (ParametricSetIntegral.contDiffOn_setIntegral (isOpen_boundaryCoordRange P y₀)
      (uniqueDiffOn_sectorDomain (hu d)) (hKc d) (hKsub d) continuousOn_const (hG d)).sub
        (ParametricSetIntegral.contDiffOn_setIntegral (isOpen_boundaryCoordRange P y₀)
          (uniqueDiffOn_sectorDomain (hu d)) (hKc d) (hKsub d) continuousOn_const (hG d))
  intro p hp v
  let f : ConfigurationVector n k' m → ℝ := fun z => Γ.product y₀ F (q + N) (0, (p, z))
    (Fin.append (fun i => (0, (v i, 0))) (fun i => (0, (0, b i))))
  let g : (Fin N → ℝ) → ℝ := fun y => f (relativeCoordinates b y)
  change IntegrableOn f D ∧ _ = ∫ z in D, f z
  have hGint : ∀ d, IntegrableOn (fun ρ => G d (p, ρ)) (K d) := fun d =>
    (((hG d).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun ρ hρ => ⟨hp, hKsub d hρ⟩)).integrableOn_compact (hKc d)
  have hTK : ∀ d, T d ⊆ K d := fun d ρ hρ => hρ.1.1
  -- the pulled-back integrand of a piece
  have habs : ∀ d, ∀ ρ ∈ T d, |(fderiv ℝ (sectorMap (θ d)) ρ).det| • g (sectorMap (θ d) ρ) =
      (Tpos d).indicator (fun ρ => G d (p, ρ) v) ρ -
        (Tneg d).indicator (fun ρ => G d (p, ρ) v) ρ := by
    intro d ρ hρ
    have h1 := hG' d p hp ρ (hKp d hρ.1) v
    rcases lt_trichotomy (fderiv ℝ (sectorMap (θ d)) ρ).det 0 with h | h | h
    · rw [indicator_of_notMem (fun h' => lt_asymm h h'.2), indicator_of_mem (show ρ ∈ Tneg d from ⟨hρ, h⟩), abs_of_neg h,
        h1, smul_eq_mul]
      ring
    · rw [indicator_of_notMem (fun h' => h'.2.ne' h), indicator_of_notMem (fun h' => h'.2.ne h),
        h, abs_zero, zero_smul, sub_zero]
    · rw [indicator_of_mem (show ρ ∈ Tpos d from ⟨hρ, h⟩),
        indicator_of_notMem (fun h' => lt_asymm h h'.2), abs_of_pos h, h1, smul_eq_mul, sub_zero]
  have hev : ∀ d, IntegrableOn (fun ρ => G d (p, ρ) v) (K d) := fun d =>
    (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ℝ v).integrable_comp (hGint d)
  have hIpos : ∀ d, IntegrableOn ((Tpos d).indicator fun ρ => G d (p, ρ) v) (T d) := fun d =>
    ((hev d).mono_set (hTK d)).indicator (hTposm d)
  have hIneg : ∀ d, IntegrableOn ((Tneg d).indicator fun ρ => G d (p, ρ) v) (T d) := fun d =>
    ((hev d).mono_set (hTK d)).indicator (hTnegm d)
  have hderiv : ∀ d, ∀ ρ ∈ T d,
      HasFDerivWithinAt (sectorMap (θ d)) (fderiv ℝ (sectorMap (θ d)) ρ) (T d) ρ := fun d ρ hρ =>
    ((contDiffAt_sectorMap (S d) (hKp d hρ.1)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hinjT : ∀ d, InjOn (sectorMap (θ d)) (T d) := fun d =>
    (injOn_sectorMap (S d)).mono (inter_subset_left.trans (hKp d))
  have hgint : ∀ d, IntegrableOn g (piece d) := fun d => by
    rw [← hTimg d, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (hTm d)
      (hderiv d) (hinjT d)]
    exact IntegrableOn.congr_fun ((hIpos d).sub (hIneg d)) (fun ρ hρ => (habs d ρ hρ).symm) (hTm d)
  have hgD : IntegrableOn g D' := by
    refine IntegrableOn.congr_set_ae ?_ hunion
    exact integrableOn_finite_iUnion.2 hgint
  have hfD : IntegrableOn f D := by
    rw [IntegrableOn, hs, Measure.restrict_smul]
    refine Integrable.smul_measure ?_ ENNReal.coe_ne_top
    exact (integrableOn_map_equiv e).2 hgD
  refine ⟨hfD, ?_⟩
  have hpieceint : ∀ d, ∫ y in piece d, g y =
      ((∫ ρ in K d, (1 : ℝ) • G d (p, ρ) ∂(volume.restrict (Tpos d))) -
        ∫ ρ in K d, (1 : ℝ) • G d (p, ρ) ∂(volume.restrict (Tneg d))) v := by
    intro d
    rw [← hTimg d, integral_image_eq_integral_abs_det_fderiv_smul volume (hTm d) (hderiv d)
      (hinjT d), setIntegral_congr_fun (hTm d) (habs d), integral_sub (hIpos d) (hIneg d),
      setIntegral_indicator (hTposm d), setIntegral_indicator (hTnegm d),
      inter_eq_right.2 (inter_subset_left : Tpos d ⊆ T d),
      inter_eq_right.2 (inter_subset_left : Tneg d ⊆ T d)]
    have hres : ∀ T' : Set (Fin N → ℝ), T' ⊆ K d →
        ∫ ρ in T', G d (p, ρ) v =
          (∫ ρ in K d, (1 : ℝ) • G d (p, ρ) ∂(volume.restrict T')) v := fun T' hT' => by
      simp only [one_smul]
      rw [Measure.restrict_restrict (hKc d).measurableSet, inter_eq_right.2 hT']
      exact (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ℝ v).integral_comp_comm
        ((hGint d).mono_set hT')
    rw [hres _ (inter_subset_left.trans (hTK d)), hres _ (inter_subset_left.trans (hTK d))]
    rfl
  have hz : ∫ z in D, f z = (s : ℝ) * ∫ y in D', g y := by
    conv_lhs => rw [hs]
    rw [Measure.restrict_smul, integral_smul_nnreal_measure, setIntegral_map_equiv]
    rfl
  rw [hz, setIntegral_congr_set hunion,
    integral_iUnion_fintype (fun d => hpiecem d) hdisj (fun d => hgint d)]
  simp [hpieceint, ContinuousAlternatingMap.sum_apply]

end FaceGraph

end BVBFV
