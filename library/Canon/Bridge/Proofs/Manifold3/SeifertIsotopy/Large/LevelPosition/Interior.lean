import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.Setting
import Canon.Lemmas.Manifold3.SeifertFibred.TubeOfFibred
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Interior points of tubes and bands

A point of a subset of a manifold is an interior point of the subset as a manifold exactly when
the subset is a neighbourhood of it. So a point of the boundary torus of a fibred tube is interior
neither to the tube nor to the outside, and the middle of a band outside a tube meets the tube in
the rims alone; the band between the rims is an open chart of the manifold.

## Main results

* `Manifold3.SeifertIsotopy.mem_manifoldInterior_subtype_iff`
* `Manifold3.SeifertIsotopy.range_notMem_nhds`,
  `Manifold3.SeifertIsotopy.openPart_compl_notMem_nhds`
* `Manifold3.SeifertIsotopy.band_notMem_range_iff`
* `Manifold3.SeifertIsotopy.isOpenEmbedding_openBand`
-/

noncomputable section

open Set Function Topology Metric
open scoped unitInterval

namespace Manifold3.SeifertIsotopy

open NormalSurfaces.AnnulusCut (IsBand)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An open embedding into a part of a space whose image lies in an open set of the space inside
the part is an open embedding into the space. -/
theorem isOpenEmbedding_val_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {V O : Set X} {f : Y → V} (hf : IsOpenEmbedding f) (hO : IsOpen O) (hOV : O ⊆ V)
    (hfO : ∀ y, (f y : X) ∈ O) : IsOpenEmbedding fun y => (f y : X) := by
  refine ⟨IsEmbedding.subtypeVal.comp hf.isEmbedding, ?_⟩
  obtain ⟨W, hW, hWr⟩ := isOpen_induced_iff.1 hf.isOpen_range
  rw [show range (fun y => (f y : X)) = W ∩ O from ?_]
  · exact hW.inter hO
  ext x
  refine ⟨?_, fun ⟨hxW, hxO⟩ => ?_⟩
  · rintro ⟨y, rfl⟩
    exact ⟨(hWr.ge (mem_range_self y) : f y ∈ Subtype.val ⁻¹' W), hfO y⟩
  · obtain ⟨y, hy⟩ := hWr.le (show (⟨x, hOV hxO⟩ : V) ∈ Subtype.val ⁻¹' W from hxW)
    exact ⟨y, congrArg Subtype.val hy⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M]

/-- A point is interior to a subset of a manifold as a manifold when the subset is its
neighbourhood. -/
theorem mem_manifoldInterior_subtype_iff {V : Set M} (x : V) :
    x ∈ Canon.manifoldInterior 3 V ↔ V ∈ 𝓝 (x : M) := by
  constructor
  · rintro ⟨e, he⟩
    refine Filter.mem_of_superset ((Canon.isOpen_image_of_injOn_of_chartedSpace (M := M) (n := 3)
      (finrank_euclideanSpace_fin) e.open_target (f := fun v => (e.symm v : M))
      (continuous_subtype_val.comp_continuousOn e.continuousOn_symm)
      fun a ha b hb h => e.symm.injOn ha hb (Subtype.ext h)).mem_nhds
        ⟨e x, e.map_source he, congrArg Subtype.val (e.left_inv he)⟩) ?_
    rintro _ ⟨v, -, rfl⟩
    exact (e.symm v).2
  · intro h
    let U : TopologicalSpace.Opens M := ⟨interior V, isOpen_interior⟩
    have hx : (x : M) ∈ U := mem_interior_iff_mem_nhds.2 h
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    let j : U → V := fun z => ⟨z, interior_subset z.2⟩
    have hj : IsOpenEmbedding j := by
      refine IsOpenEmbedding.of_continuous_injective_isOpenMap (by fun_prop)
        (fun a b h => Subtype.ext (congrArg (fun v : V => (v : M)) h)) fun W hW => ?_
      rw [show j '' W = Subtype.val ⁻¹' (Subtype.val '' W) from ?_]
      · exact (U.isOpen.isOpenMap_subtype_val W hW).preimage continuous_subtype_val
      ext v
      exact ⟨fun ⟨w, hw, h⟩ => ⟨w, hw, congrArg Subtype.val h⟩,
        fun ⟨w, hw, h⟩ => ⟨w, hw, Subtype.ext h⟩⟩
    refine ⟨(hj.toOpenPartialHomeomorph j).symm.trans (chartAt E3 (⟨x, hx⟩ : U)), ?_⟩
    have hjx : j ⟨x, hx⟩ = x := Subtype.ext rfl
    have hl : (hj.toOpenPartialHomeomorph j).symm x = ⟨x, hx⟩ := by
      conv_lhs => rw [← hjx]
      exact hj.toOpenPartialHomeomorph_left_inv j
    simp only [mfld_simps, hl]
    exact ⟨⟨x, hx⟩, hjx⟩

variable {S : SeifertFibration M}

/-- A fibred tube is not a neighbourhood of the points of its boundary torus. -/
theorem range_notMem_nhds (V : S.FibredTube) {x : M} (hx : x ∈ range V.toFun \ V.openPart) :
    range V.toFun ∉ 𝓝 x := by
  intro hn
  obtain ⟨⟨a, rfl⟩, ha⟩ := hx
  have hnorm : ‖(a.1 : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 a.1.2)
    (not_lt.1 fun h => ha ⟨a, h, rfl⟩)
  set e := V.isClosedEmbedding.isEmbedding.toHomeomorph
  let U : TopologicalSpace.Opens M := ⟨interior (range V.toFun), isOpen_interior⟩
  let g : U → ℂ × Circle := fun y =>
    ((e.symm ⟨y, interior_subset y.2⟩).1.1, (e.symm ⟨y, interior_subset y.2⟩).2)
  have hgc : Continuous g := by fun_prop
  have hgi : Injective g := fun y z h => by
    have := e.symm.injective (a₁ := ⟨y, interior_subset y.2⟩) (a₂ := ⟨z, interior_subset z.2⟩)
      (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg Prod.snd h :))
    exact Subtype.ext (congrArg Subtype.val this :)
  have hopen : IsOpen (range g) :=
    (Brouwer.isOpenMap_of_continuous_of_injective (E := E3)
      (F := EuclideanSpace ℝ (Fin (2 + 1))) rfl continuous_id Function.injective_id
      (fun y => ⟨chartAt E3 y, mem_chart_source _ _⟩)
      (fun q => TopManifold.exists_chart_prod
        ⟨Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, trivial⟩
        (TopManifold.exists_chart_circle q.2)) hgc hgi).isOpen_range
  have hmem : ((a.1 : ℂ), a.2) ∈ range g := by
    refine ⟨⟨V.toFun a, mem_interior_iff_mem_nhds.2 hn⟩, ?_⟩
    have : e.symm ⟨V.toFun a, mem_range_self a⟩ = a :=
      e.symm_apply_eq.2 (Subtype.ext rfl)
    exact Prod.ext (congrArg (fun b => (b.1 : ℂ)) this :) (congrArg Prod.snd this :)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (hopen.preimage (f := fun c : ℝ => (c • (a.1 : ℂ), a.2)) (by fun_prop)) 1 (by simpa using hmem)
  obtain ⟨y, hy⟩ := hball (show 1 + ε / 2 ∈ ball (1 : ℝ) ε by
    rw [Real.ball_eq_Ioo]; constructor <;> linarith)
  have h1 : ((e.symm ⟨y, interior_subset y.2⟩).1 : ℂ) = (1 + ε / 2) • (a.1 : ℂ) :=
    congrArg Prod.fst hy
  have h2 := mem_closedBall_zero_iff.1 (e.symm ⟨y, interior_subset y.2⟩).1.2
  rw [h1, norm_smul, hnorm, mul_one, Real.norm_of_nonneg (by linarith)] at h2
  linarith

omit [ChartedSpace E3 M] in
/-- The outside of a fibred tube is not a neighbourhood of the points of its boundary torus. -/
theorem openPart_compl_notMem_nhds (V : S.FibredTube) {x : M}
    (hx : x ∈ range V.toFun \ V.openPart) : V.openPartᶜ ∉ 𝓝 x := by
  intro hn
  obtain ⟨⟨a, rfl⟩, -⟩ := hx
  let f : ℝ → closedBall (0 : ℂ) 1 × Circle := fun c =>
    (⟨(projIcc 0 1 zero_le_one c : ℝ) • (a.1 : ℂ), mem_closedBall_zero_iff.2 (by
      rw [norm_smul, Real.norm_of_nonneg (projIcc 0 1 zero_le_one c).2.1]
      exact mul_le_one₀ (projIcc 0 1 zero_le_one c).2.2 (norm_nonneg _)
        (mem_closedBall_zero_iff.1 a.1.2))⟩, a.2)
  have hf : Continuous f := by fun_prop
  have hf1 : f 1 = a := Prod.ext (Subtype.ext (by simp [f])) rfl
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    ((V.isClosedEmbedding.continuous.comp hf).continuousAt.preimage_mem_nhds
      (show V.openPartᶜ ∈ 𝓝 (V.toFun (f 1)) by rwa [hf1]))
  set δ := min ε 1 / 2
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by simp only [δ]; linarith [min_le_right ε 1]
  refine hball (show 1 - δ ∈ ball (1 : ℝ) ε by
    rw [Real.ball_eq_Ioo]
    constructor <;> simp only [δ] at * <;> linarith [min_le_left ε 1]) ⟨_, ?_, rfl⟩
  show ‖(projIcc 0 1 zero_le_one (1 - δ) : ℝ) • (a.1 : ℂ)‖ < 1
  rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩, norm_smul,
    Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - δ)]
  nlinarith [mem_closedBall_zero_iff.1 a.1.2, norm_nonneg (a.1 : ℂ)]

/-- A band outside a tube meets the tube over the rims alone. -/
theorem band_notMem_range_iff (T : S.FibredTube) {c : (Circle × I) × ℝ → (T.openPartᶜ : Set M)}
    (hc : IsBand c) (q : (Circle × I) × ℝ) :
    (c q : M) ∉ range T.toFun ↔ q.1.2 ≠ 0 ∧ q.1.2 ≠ 1 := by
  rw [← not_or, ← hc.mem_boundary q, Canon.manifoldBoundary, mem_compl_iff, not_not,
    mem_manifoldInterior_subtype_iff]
  refine ⟨fun h => Filter.mem_of_superset
    (T.isClosedEmbedding.isClosed_range.isOpen_compl.mem_nhds h)
      (compl_subset_compl.2 (image_subset_range _ _)), fun h hr => ?_⟩
  exact openPart_compl_notMem_nhds T ⟨hr, (c q).2⟩ h

/-- The line as the open interval inside the unit interval, increasingly. -/
def openUnit (t : ℝ) : I :=
  ⟨1 / 2 + Real.arctan t / Real.pi, by
    have h1 := Real.neg_pi_div_two_lt_arctan t
    have h2 := Real.arctan_lt_pi_div_two t
    have hp := Real.pi_pos
    constructor
    · have : -(1 / 2) ≤ Real.arctan t / Real.pi := by rw [le_div_iff₀ hp]; linarith
      linarith
    · have : Real.arctan t / Real.pi ≤ 1 / 2 := by rw [div_le_iff₀ hp]; linarith
      linarith⟩

theorem strictMono_openUnit : StrictMono openUnit := fun a b h =>
  Subtype.coe_lt_coe.1 (by
    simp only [openUnit]
    gcongr)

theorem range_openUnit : range openUnit = {t | t ≠ 0 ∧ t ≠ 1} := by
  have hp := Real.pi_pos
  ext t
  constructor
  · rintro ⟨a, rfl⟩
    have h1 := Real.neg_pi_div_two_lt_arctan a
    have h2 := Real.arctan_lt_pi_div_two a
    refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      · have h' := congrArg (fun x : I => (x : ℝ)) h
        simp only [openUnit, Set.Icc.coe_zero, Set.Icc.coe_one] at h'
        field_simp at h'
        linarith
  · rintro ⟨h0, h1⟩
    have h0' : (0 : ℝ) < t := t.2.1.lt_of_ne fun h => h0 (Subtype.ext h.symm)
    have h1' : (t : ℝ) < 1 := t.2.2.lt_of_ne fun h => h1 (Subtype.ext h)
    refine ⟨Real.tan (((t : ℝ) - 1 / 2) * Real.pi), Subtype.ext ?_⟩
    show 1 / 2 + Real.arctan _ / Real.pi = t
    rw [Real.arctan_tan (by nlinarith) (by nlinarith)]
    field_simp
    ring

theorem continuous_openUnit : Continuous openUnit := by unfold openUnit; fun_prop

theorem isOpenEmbedding_openUnit : IsOpenEmbedding openUnit := by
  refine ⟨strictMono_openUnit.isEmbedding_of_ordConnected ?_, ?_⟩ <;> rw [range_openUnit]
  · refine ⟨fun a ha b hb x hx => ⟨fun h => ha.1 ?_, fun h => hb.2 ?_⟩⟩
    · exact le_antisymm (h ▸ hx.1) unitInterval.nonneg'
    · exact le_antisymm unitInterval.le_one' (h ▸ hx.2)
  · exact isOpen_ne.inter isOpen_ne

/-- The band between the rims, as a chart of the manifold. -/
def openBand {V : Set M} (c : (Circle × I) × ℝ → V) (q : (Circle × ℝ) × ℝ) : M :=
  c ((q.1.1, openUnit q.1.2), q.2)

/-- The band between the rims is an open embedding that misses the tube. -/
theorem isOpenEmbedding_openBand (T : S.FibredTube)
    {c : (Circle × I) × ℝ → (T.openPartᶜ : Set M)} (hc : IsBand c) :
    IsOpenEmbedding (openBand c) ∧ ∀ q, openBand c q ∉ range T.toFun := by
  have hout : ∀ q, openBand c q ∉ range T.toFun := fun q =>
    (band_notMem_range_iff T hc _).2 (range_openUnit.le (mem_range_self q.1.2))
  exact ⟨isOpenEmbedding_val_comp
    (f := fun q : (Circle × ℝ) × ℝ => c ((q.1.1, openUnit q.1.2), q.2))
    (hc.isOpenEmbedding.comp
      ((IsOpenEmbedding.id.prodMap isOpenEmbedding_openUnit).prodMap IsOpenEmbedding.id))
    T.isClosedEmbedding.isClosed_range.isOpen_compl
    (compl_subset_compl.2 (image_subset_range _ _)) hout, hout⟩

end Manifold3.SeifertIsotopy
