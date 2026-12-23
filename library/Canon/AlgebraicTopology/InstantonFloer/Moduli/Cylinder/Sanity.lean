import Canon.AlgebraicTopology.InstantonFloer.Moduli.Cylinder
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.WeakFrameDeriv
import Canon.Lemmas.Manifold.FrameCommutator
import Canon.Lemmas.Manifold.DerivativeAlongField
import Canon.Lemmas.Manifold.FrameCoeff
import Canon.Lemmas.Manifold.FrameChange
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Canon.Lemmas.Manifold.Divergence.CompactSupport
import Canon.Lemmas.FurtherProofs.PropertyP.Index.CylinderFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Index.CylinderVolume
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic

/-!
# Tests for gauge theory on the cylinder over a three-manifold

The example is the cylinder over the flat three-torus, with the empty link and the trivial
bundle: constant connections, their constant trajectories, constant gauge transformations, and a
reference connection whose component along the time is not square integrable.
-/

noncomputable section

namespace InstantonFloer

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set MeasureTheory Manifold Manifold.FlatTorus

/-- Three-space, the model of the three-torus. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- The flat three-torus. -/
abbrev T3 := FlatTorus 3

/-- The model of the cylinder over the three-torus. -/
abbrev torusCyl : ModelWithCorners ℝ (ℝ × R3) (ModelProd ℝ R3) :=
  ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ R3)

/-- The coordinate fields are a frame of the three-torus. -/
theorem torusIsFrame : IsLocalFrameOn (𝓡 3) R3 ∞ (torusFrame (d := 3)) univ :=
  isLocalFrameOn_torusFrame

theorem mlieBracket_cylinderFrame_torus (a b : Fin 4) (p : ℝ × T3) :
    VectorField.mlieBracket torusCyl (cylinderFrame (torusFrame (d := 3)) a)
      (cylinderFrame (torusFrame (d := 3)) b) p = 0 := by
  obtain ⟨z, hz⟩ := proj_surjective p.2
  set φ : ℝ × R3 → ℝ × T3 := fun q => (q.1, proj q.2) with hφ
  have hd : ∀ q : ℝ × R3, mfderiv 𝓘(ℝ, ℝ × R3) torusCyl φ q =
      ContinuousLinearMap.id ℝ (ℝ × R3) := by
    intro q
    have h2 : HasMFDerivAt (𝓡 3) (𝓡 3) (proj : R3 → T3) q.2 (ContinuousLinearMap.id ℝ R3) := by
      have := ((contMDiff_proj (d := 3) 1).mdifferentiableAt one_ne_zero (x := q.2)).hasMFDerivAt
      rwa [mfderiv_proj] at this
    exact ((hasFDerivAt_fst (p := q)).hasMFDerivAt.prodMk
      (h2.comp q (hasFDerivAt_snd (p := q)).hasMFDerivAt)).mfderiv
  have hs : ContMDiff 𝓘(ℝ, ℝ × R3) torusCyl ∞ φ :=
    contDiff_fst.contMDiff.prodMk ((contMDiff_proj ∞).comp contDiff_snd.contMDiff)
  have hp : φ (p.1, z) = p := Prod.ext rfl hz
  have hV : ∀ c, MDifferentiableAt torusCyl (torusCyl).tangent
      (fun q => (⟨q, cylinderFrame torusFrame c q⟩ : TangentBundle torusCyl (ℝ × T3)))
      (φ (p.1, z)) :=
    fun c => (contMDiff_cylinderFrame isLocalFrameOn_torusFrame c (φ (p.1, z))).mdifferentiableAt
      (by simp)
  have h2 : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    decide
  have h := VectorField.mpullback_mlieBracket (I := 𝓘(ℝ, ℝ × R3)) (I' := torusCyl)
    (n := ∞) (f := φ)
    (hV a) (hV b) (hs (p.1, z)) h2
  have hinv : ∀ q (v : ℝ × R3), (mfderiv 𝓘(ℝ, ℝ × R3) torusCyl φ q).inverse v = v := by
    intro q v
    rw [hd]
    show (ContinuousLinearMap.id ℝ (ℝ × R3)).inverse v = v
    rw [ContinuousLinearMap.inverse_id]
    rfl
  have hc : ∀ c (q : ℝ × R3), VectorField.mpullback 𝓘(ℝ, ℝ × R3) torusCyl φ
      (cylinderFrame torusFrame c) q = (cylinderFrame torusFrame c p : ℝ × R3) := by
    intro c q
    refine (hinv q _).trans ?_
    exact Fin.cases rfl (fun i => rfl) c
  have hl : VectorField.mpullback 𝓘(ℝ, ℝ × R3) torusCyl φ (VectorField.mlieBracket torusCyl
      (cylinderFrame torusFrame a) (cylinderFrame torusFrame b)) (p.1, z) =
      VectorField.mlieBracket torusCyl (cylinderFrame torusFrame a)
        (cylinderFrame torusFrame b) p :=
    (hinv (p.1, z) _).trans (by rw [hp])
  rw [← hl, h]
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
  have key : ∀ (V' W' : ℝ × R3 → ℝ × R3) (v w : ℝ × R3), (∀ x, V' x = v) → (∀ x, W' x = w) →
      VectorField.lieBracketWithin ℝ V' W' univ (p.1, z) = 0 := by
    intro V' W' v w hV' hW'
    obtain rfl : V' = fun _ => v := funext hV'
    obtain rfl : W' = fun _ => w := funext hW'
    rw [VectorField.lieBracketWithin_univ, VectorField.lieBracket_eq]
    simp
  exact key _ _ _ _ (hc a) (hc b)

theorem structureFunction_cylinderFrame_torus (a b c : Fin 4) (p : ℝ × T3) :
    structureFunction (isLocalFrameOn_cylinderFrame torusIsFrame) a b c p
      = 0 := by
  rw [structureFunction, mlieBracket_cylinderFrame_torus, map_zero]

open Filter Topology

theorem tangentCoordChange_cylinder_torus {x y z : ℝ × T3} 
    (hx : z ∈ (extChartAt torusCyl x).source)
    (hy : z ∈ (extChartAt torusCyl y).source) :
    tangentCoordChange torusCyl x y z = ContinuousLinearMap.id ℝ (ℝ × R3) := by
  rw [extChartAt_prod, PartialEquiv.prod_source, mem_prod] at hx hy
  rw [tangentCoordChange_def]
  simp only [ModelWithCorners.range_prod, modelWithCornersSelf_coe, range_id, univ_prod_univ,
    fderivWithin_univ]
  have hp : proj (extChartAt (𝓡 3) x.2 z.2) = z.2 := proj_extChartAt x.2 hx.2
  have hev : (extChartAt torusCyl y ∘ (extChartAt torusCyl x).symm) =ᶠ[𝓝 (extChartAt torusCyl x z)]
      fun w => w +
      ((0 : ℝ), extChartAt (𝓡 3) y.2 (proj (extChartAt (𝓡 3) x.2 z.2)) -
        extChartAt (𝓡 3) x.2 z.2) := by
    have hc := eventually_extChartAt_proj y.2 (w₀ := extChartAt (𝓡 3) x.2 z.2)
      (by rw [hp]; exact hy.2)
    have hsnd : Tendsto Prod.snd (𝓝 (extChartAt torusCyl x z)) 
        (𝓝 (extChartAt (𝓡 3) x.2 z.2)) := by
      simpa [extChartAt_prod] using (continuous_snd (X := ℝ) (Y := R3)).tendsto
        (extChartAt torusCyl x z)
    filter_upwards [hsnd.eventually hc] with w hw
    rw [extChartAt_prod, extChartAt_prod]
    simp only [Function.comp_apply, PartialEquiv.prod_coe, PartialEquiv.prod_coe_symm,
      extChartAt_symm_apply, hw, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, id_eq]
    exact Prod.ext (add_zero _).symm rfl
  rw [hev.fderiv_eq]
  simp

theorem frameVolume_cylinder_torus_univ :
    frameVolume (cylinderFrame (torusFrame (d := 3))) univ = ⊤ := by
  set p₀ : ℝ × T3 := (0, proj 0) with hp₀
  have hle : chartVolume (cylinderFrame (torusFrame (d := 3))) p₀ ≤
      frameVolume (cylinderFrame (torusFrame (d := 3))) :=
    le_iSup (fun x => chartVolume (cylinderFrame (torusFrame (d := 3))) x) p₀
  refine eq_top_iff.2 (le_trans ?_ (hle univ))
  set μ := (Module.finBasis ℝ (ℝ × R3)).addHaar with hμ
  set v : Fin 4 → ℝ × R3 := Fin.cons (1, 0) fun i => (0, EuclideanSpace.single i 1) with hv
  set U := (extChartAt (𝓡 3) p₀.2).target with hU
  have htar : (extChartAt torusCyl p₀).target = univ ×ˢ U := by
    rw [extChartAt_prod, PartialEquiv.prod_target, extChartAt_model_space_eq_id,
      PartialEquiv.refl_target]
  have hm : MeasurableSet (extChartAt torusCyl p₀).target :=
    (isOpen_extChartAt_target p₀).measurableSet
  have hUne : U.Nonempty := ⟨_, (extChartAt (𝓡 3) p₀.2).map_source (mem_extChartAt_source p₀.2)⟩
  have htop : μ (univ ×ˢ U) = ⊤ := by
    have hbox : ∀ n : ℤ, μ (Ioo (n : ℝ) (n + 1) ×ˢ U) = μ (Ioo (0 : ℝ) 1 ×ˢ U) := by
      intro n
      have := measure_preimage_add μ (((n : ℝ), 0) : ℝ × R3) (Ioo (n : ℝ) (n + 1) ×ˢ U)
      rw [← this]
      congr 1
      ext w
      simp
    have hpos : 0 < μ (Ioo (0 : ℝ) 1 ×ˢ U) :=
      (isOpen_Ioo.prod (isOpen_extChartAt_target p₀.2)).measure_pos μ
        ((nonempty_Ioo.2 zero_lt_one).prod hUne)
    have hd : Pairwise (Function.onFun Disjoint fun n : ℤ => Ioo (n : ℝ) (n + 1) ×ˢ U) := by
      intro m n hmn
      exact disjoint_prod.2 (Or.inl (by simpa using pairwise_disjoint_Ioo_intCast ℝ hmn))
    refine eq_top_iff.2 (le_trans ?_ (measure_mono (s := ⋃ n : ℤ, Ioo (n : ℝ) (n + 1) ×ˢ U)
      (iUnion_subset fun n => prod_mono (subset_univ _) subset_rfl)))
    rw [measure_iUnion hd fun n => measurableSet_Ioo.prod
        (isOpen_extChartAt_target p₀.2).measurableSet]
    simp only [hbox]
    simp [ENNReal.tsum_const_eq_top_of_ne_zero hpos.ne']
  have hdens : ∀ y ∈ (extChartAt torusCyl p₀).target,
      (μ (parallelepiped fun i => tangentCoordChange torusCyl ((extChartAt torusCyl p₀).symm y)
        p₀ ((extChartAt torusCyl p₀).symm y)
        (cylinderFrame torusFrame i ((extChartAt torusCyl p₀).symm y))))⁻¹ =
      (μ (parallelepiped v))⁻¹ := by
    intro y hy
    rw [tangentCoordChange_cylinder_torus (mem_extChartAt_source _)
      ((extChartAt torusCyl p₀).map_target hy)]
    congr 3
  have hcne : (μ (parallelepiped v))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.2 (isCompact_Icc.image (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).smul continuous_const)).measure_lt_top.ne
  have hmu : (extChartAt torusCyl p₀).symm ⁻¹' univ = univ := preimage_univ
  rw [chartVolume, Measure.map_apply_of_aemeasurable ?_ MeasurableSet.univ, hmu,
    withDensity_congr_ae ((ae_restrict_iff' hm).2 (ae_of_all _ hdens)), withDensity_const,
    Measure.smul_apply, Measure.restrict_apply_univ, htar, htop, smul_eq_mul,
    ENNReal.mul_top hcne]
  exact (continuousOn_extChartAt_symm p₀).aemeasurable hm |>.mono_ac
    (withDensity_absolutelyContinuous _ _)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SecondCountableTopology M] [T2Space M]
  {e : Fin 3 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
  {B₁ B₀ : Fin 3 → M → ℍ[ℝ]}

/-- The zero tensor field is of every Sobolev class. -/
theorem memCovariantL2Sobolev_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
    [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X] [MeasurableSpace X]
    [BorelSpace X] [BoundarylessManifold I' X] {f : ι → (x : X) → TangentSpace I' x}
    (hf : IsLocalFrameOn I' E' ∞ f univ) (A : ι → X → ℍ[ℝ]) :
    ∀ (k : ℕ) {j : ℕ}, MemCovariantL2Sobolev hf A k (fun _ : Fin j → ι => (0 : X → ℍ[ℝ]))
  | 0, _ => fun _ => MemLp.zero
  | k + 1, j => ⟨fun _ => MemLp.zero, fun _ => 0, fun a J w hw hc => by simp [Ring.lie_def],
      memCovariantL2Sobolev_zero hf A k⟩

/-- The classes `L²_{k,A}` decrease with the order. -/
theorem memCovariantL2Sobolev_of_succ {ι : Type*} [Fintype ι] [DecidableEq ι] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
    [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X] [MeasurableSpace X]
    [BorelSpace X] [BoundarylessManifold I' X] {f : ι → (x : X) → TangentSpace I' x}
    {hf : IsLocalFrameOn I' E' ∞ f univ} (A : ι → X → ℍ[ℝ]) :
    ∀ (k : ℕ) {j : ℕ} {T : (Fin j → ι) → X → ℍ[ℝ]},
      MemCovariantL2Sobolev hf A (k + 1) T → MemCovariantL2Sobolev hf A k T
  | 0, _, _, h => h.1
  | k + 1, _, _, ⟨h, S, hS, hk⟩ => ⟨h, S, hS, memCovariantL2Sobolev_of_succ A k hk⟩

omit [T2Space M] in
/-- The interpolating connection lies in the affine space of connections that it defines. -/
theorem isCylinderConnection_form (A₀ : InterpolatingCylinderConnection e B₁ B₀) (k : ℕ) :
    IsCylinderConnection he A₀ k A₀.form := by
  refine ⟨fun a => ae_of_all _ (A₀.2.2.1 a), ?_⟩
  simpa using memCovariantL2Sobolev_zero (isLocalFrameOn_cylinderFrame he) A₀.form k (j := 1)

/-- The class of the interpolating connection in the configuration space. -/
def referenceClass (A₀ : InterpolatingCylinderConnection e B₁ B₀) (k : ℕ) :
    CylinderConfigurationSpace he A₀ k :=
  Quot.mk _ ⟨A₀.form, isCylinderConnection_form he A₀ k⟩

include he in
omit [BoundarylessManifold I M] [T2Space M] in
/-- Continuous functions on the cylinder are locally integrable for the volume of the frame. -/
theorem locallyIntegrable_of_continuous {f : ℝ × M → ℍ[ℝ]} (hf : Continuous f) :
    LocallyIntegrable f (frameVolume (cylinderFrame e)) :=
  have := isLocallyFiniteMeasure_frameVolume (isLocalFrameOn_cylinderFrame he)
  hf.locallyIntegrable

/-- Smooth functions on the cylinder are locally of every Sobolev class. -/
theorem memFrameL2Sobolev_smul_of_contMDiff {g : ℝ × M → ℍ[ℝ]}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ g) (k : ℕ) (w : ℝ × M → ℝ)
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ w) (hc : HasCompactSupport w) :
    MemFrameL2Sobolev (isLocalFrameOn_cylinderFrame he) k fun p => w p • g p := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have hf := isLocalFrameOn_cylinderFrame he
  have := isLocallyFiniteMeasure_frameVolume hf
  have key : ∀ (k : ℕ) {u : ℝ × M → ℍ[ℝ]}, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ u →
      HasCompactSupport u → MemFrameL2Sobolev hf k u := by
    intro k
    induction k with
    | zero => exact fun hu hc => hu.continuous.memLp_of_hasCompactSupport hc
    | succ k ih =>
      exact fun hu hc => ⟨hu.continuous.memLp_of_hasCompactSupport hc, _, fun i =>
        ⟨isWeakFrameDeriv_frameDeriv hf i (hu.of_le (by simp)),
          ih (contMDiff_frameDeriv (contMDiff_cylinderFrame he i) hu)
            (hasCompactSupport_frameDeriv _ i hc)⟩⟩
  exact key k (hw.smul hg) hc.smul_right

/-- The pull-back of a continuous connection to the cylinder joins it to itself. -/
def stationary (B : Fin 3 → M → ℍ[ℝ]) (hB : ∀ i, Continuous (B i))
    (hre : ∀ i x, (B i x).re = 0) : InterpolatingCylinderConnection e B B :=
  ⟨Fin.cons 0 fun i p => B i p.2,
    Fin.cases (locallyIntegrable_of_continuous he continuous_const)
      fun i => locallyIntegrable_of_continuous he ((hB i).comp continuous_snd),
    Fin.cases (fun _ => rfl) fun i p => hre i p.2,
    ⟨0, fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩, ⟨0, fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩⟩

/-- Two continuous connections are joined on the cylinder by a smooth cut-off. -/
def joining (hB₁ : ∀ i, Continuous (B₁ i)) (h₁ : ∀ i x, (B₁ i x).re = 0)
    (hB₀ : ∀ i, Continuous (B₀ i)) (h₀ : ∀ i x, (B₀ i x).re = 0) :
    InterpolatingCylinderConnection e B₁ B₀ :=
  ⟨Fin.cons 0 fun i p =>
    (1 - Real.smoothTransition p.1) • B₁ i p.2 + Real.smoothTransition p.1 • B₀ i p.2,
  Fin.cases (locallyIntegrable_of_continuous he continuous_const) (fun i =>
    locallyIntegrable_of_continuous he
      ((((continuous_const.sub Real.smoothTransition.continuous).comp continuous_fst).smul
        ((hB₁ i).comp continuous_snd)).add
      ((Real.smoothTransition.continuous.comp continuous_fst).smul
        ((hB₀ i).comp continuous_snd)))),
  Fin.cases (fun _ => rfl) fun i p => by simp [h₁, h₀],
  ⟨0, fun t ht x => ⟨rfl, fun i => by
    simp [Real.smoothTransition.zero_of_nonpos ht]⟩⟩,
  ⟨1, fun t ht x => ⟨rfl, fun i => by
    simp [Real.smoothTransition.one_of_one_le ht]⟩⟩⟩

omit [BoundarylessManifold I M] [SecondCountableTopology M]
  [T2Space M] in
/-- The end points of an interpolating connection are determined by it. -/
theorem endpoints_unique {B₁' B₀' : Fin 3 → M → ℍ[ℝ]}
    (A : InterpolatingCylinderConnection e B₁ B₀) (A' : InterpolatingCylinderConnection e B₁' B₀')
    (h : A.1 = A'.1) : B₁ = B₁' ∧ B₀ = B₀' := by
  obtain ⟨S, hS⟩ := A.2.2.2.1
  obtain ⟨S', hS'⟩ := A'.2.2.2.1
  obtain ⟨T, hT⟩ := A.2.2.2.2
  obtain ⟨T', hT'⟩ := A'.2.2.2.2
  constructor <;> funext i x
  · rw [← (hS (min S S') (min_le_left _ _) x).2 i, h]
    exact (hS' (min S S') (min_le_right _ _) x).2 i
  · rw [← (hT (max T T') (le_max_left _ _) x).2 i, h]
    exact (hT' (max T T') (le_max_right _ _) x).2 i

/-- The self-dual part of `dt ∧ v` has electric components `v / 2`. -/
theorem selfDualComponent_dtWedge (v : Fin 3 → ℍ[ℝ]) (k : Fin 3) :
    selfDualComponent (dtWedge v) k = (2⁻¹ : ℝ) • v k := by
  simp [selfDualComponent, dtWedge]

/-- The form `dt ∧ e₀ - e₁ ∧ e₂` is anti-self-dual and `dt ∧ e₀ + e₁ ∧ e₂` is not. -/
theorem selfDualComponent_orientation (q : ℍ[ℝ]) (hq : q ≠ 0) :
    let θ : ℍ[ℝ] → Fin 4 → Fin 4 → ℍ[ℝ] := fun s a b =>
      if a = 0 ∧ b = 1 then q else if a = 1 ∧ b = 0 then -q
      else if a = 2 ∧ b = 3 then s else if a = 3 ∧ b = 2 then -s else 0
    selfDualComponent (θ (-q)) = 0 ∧ selfDualComponent (θ q) 0 ≠ 0 := by
  intro θ
  constructor
  · funext k
    fin_cases k <;> simp [θ, selfDualComponent]
  · have : selfDualComponent (θ q) 0 = q := by
      simp [θ, selfDualComponent, ← two_smul ℝ q, smul_smul]
    rwa [this]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] in
/-- The brackets of the fields of the cylinder have no component along `∂/∂t`. -/
theorem structureFunction_cylinderFrame_dt (a b : Fin 4) (p : ℝ × M) :
    structureFunction (isLocalFrameOn_cylinderFrame he) a b 0 p = 0 := by
  have hd : ∀ c, frameDeriv (cylinderFrame e) c (Prod.fst : ℝ × M → ℝ) =
      fun _ => if c = 0 then (1 : ℝ) else 0 := by
    intro c
    funext q
    rw [frameDeriv, mfderiv_fst]
    exact Fin.cases rfl (fun i => by simp [Fin.succ_ne_zero]; rfl) c
  have h := frameDeriv_frameDeriv_sub (isLocalFrameOn_cylinderFrame he) a b
    (f := (Prod.fst : ℝ × M → ℝ)) contMDiff_fst p
  simp only [hd] at h
  simp only [frameDeriv, mfderiv_const, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  exact h.symm.trans (sub_self _)

/-- **Exact forms are flat.**  For a smooth function `F` on the cylinder the connection with
values `(e_a F) • q`, a pure gauge, has weak first derivatives for which every component of the
curvature vanishes, so that it is anti-self-dual. -/
theorem exists_curvature_exact_eq_zero {F : ℝ × M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ F) (q : ℍ[ℝ]) :
    ∃ D : Fin 4 → Fin 4 → ℝ × M → ℍ[ℝ],
      (∀ a b, IsWeakFrameDeriv (isLocalFrameOn_cylinderFrame he) a
        (fun p => frameDeriv (cylinderFrame e) b F p • q) (D a b)) ∧
      ∀ p a b, cylinderCurvature he (fun a p => frameDeriv (cylinderFrame e) a F p • q) D p a b
        = 0 := by
  have hG : ∀ a, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (frameDeriv (cylinderFrame e) a F) :=
    fun a => contMDiff_frameDeriv (contMDiff_cylinderFrame he a) hF
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  refine ⟨fun a b p => frameDeriv (cylinderFrame e) a (frameDeriv (cylinderFrame e) b F) p • q,
    fun a b => ?_, fun p a b => ?_⟩
  · exact (isWeakFrameDeriv_frameDeriv (isLocalFrameOn_cylinderFrame he) a
      ((hG b).of_le (by simp))).clm_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight q)
  · have h := frameDeriv_frameDeriv_sub (isLocalFrameOn_cylinderFrame he) a b hF p
    simp only [smul_eq_mul] at h
    simp only [cylinderCurvature, smul_smul, ← Finset.sum_smul, ← sub_smul]
    rw [h]
    simp [Ring.lie_def, mul_comm, smul_smul]

end General

section Torus

instance : SecondCountableTopology T3 :=
  isOpenQuotientMap_proj.isQuotientMap.secondCountableTopology isOpenQuotientMap_proj.isOpenMap

/-- A constant connection on the three-torus. -/
def constForm (b : Fin 3 → ℍ[ℝ]) : Fin 3 → T3 → ℍ[ℝ] := fun i _ => b i

/-- The constant trajectory at a constant connection. -/
def constTrajectory (b : Fin 3 → ℍ[ℝ]) (hb : ∀ i, (b i).re = 0) :
    InterpolatingCylinderConnection torusFrame (constForm b) (constForm b) :=
  stationary torusIsFrame (constForm b) (fun _ => continuous_const) fun i _ => hb i

theorem constTrajectory_zero (a : Fin 4) :
    (constTrajectory 0 fun _ => rfl).form a = 0 := by
  exact Fin.cases rfl (fun i => rfl) a

theorem weakDeriv_const (a : Fin 4) (q : ℍ[ℝ]) :
    IsWeakFrameDeriv (isLocalFrameOn_cylinderFrame torusIsFrame) a (fun _ : ℝ × T3 => q) 0 := by
  refine (isWeakFrameDeriv_frameDeriv _ a (contMDiff_const (c := q))).congr (ae_eq_refl _)
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [frameDeriv, mfderiv_const]
  rfl

instance : (ae (frameVolume (cylinderFrame torusFrame))).NeBot :=
  ae_neBot.2 fun h => by simpa [h] using frameVolume_cylinder_torus_univ

theorem constTrajectory_component (b : Fin 3 → ℍ[ℝ]) (hb : ∀ i, (b i).re = 0) (a : Fin 4) :
    (constTrajectory b hb).form a = fun _ => (Fin.cons 0 b : Fin 4 → ℍ[ℝ]) a := by
  exact Fin.cases rfl (fun i => rfl) a

theorem contMDiff_constTrajectory (b : Fin 3 → ℍ[ℝ]) (hb : ∀ i, (b i).re = 0) (a : Fin 4) :
    ContMDiff torusCyl 𝓘(ℝ, ℍ[ℝ]) ∞ ((constTrajectory b hb).form a) := by
  rw [constTrajectory_component]
  exact contMDiff_const

/-- **Degenerate case.**  The weak derivatives of a constant trajectory on the torus vanish and
the electric components of the self-dual part of its curvature are the halves of the commutators
of the connection. -/
theorem selfDualComponent_curvature_constTrajectory (b : Fin 3 → ℍ[ℝ]) (hb : ∀ i, (b i).re = 0) :
    (∀ a c, IsWeakFrameDeriv (isLocalFrameOn_cylinderFrame torusIsFrame) a
      ((constTrajectory b hb).form c) 0) ∧
    ∀ p k, selfDualComponent
        (cylinderCurvature torusIsFrame (constTrajectory b hb).form (fun _ _ => 0) p) k =
      (2⁻¹ : ℝ) • ⁅b (k + 1), b (k + 2)⁆ := by
  refine ⟨fun a c => ?_, fun p k => ?_⟩
  · rw [constTrajectory_component]
    exact weakDeriv_const a _
  · simp [selfDualComponent, cylinderCurvature, structureFunction_cylinderFrame_torus,
      constTrajectory_component, Ring.lie_def]

/-- A constant connection with two non-commuting components is not anti-self-dual. -/
theorem selfDualComponent_curvature_noncommuting :
    ∀ p, selfDualComponent (cylinderCurvature torusIsFrame
      (constTrajectory ![0, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩] (fun i => by fin_cases i <;> rfl)).form
        (fun _ _ => 0) p) 0 ≠ 0 := by
  intro p h
  rw [(selfDualComponent_curvature_constTrajectory _ _).2] at h
  have := congrArg QuaternionAlgebra.imK ((smul_eq_zero_iff_right (by norm_num)).1 h)
  change ((⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ - ⟨0, 0, 1, 0⟩ * ⟨0, 1, 0, 0⟩).imK = 0 at this
  norm_num at this

/-- Constant gauge transformations are in the gauge group of the trivial reference connection,
though they are not square integrable on the cylinder. -/
theorem isGaugeTransformationWithDeriv_const (q : ℍ[ℝ]) (hq : ‖q‖ = 1) (k : ℕ) :
    IsGaugeTransformationWithDeriv torusIsFrame (constTrajectory 0 fun _ => rfl) k (fun _ => q) 0 ∧
      ¬ MemLp (fun _ : ℝ × T3 => q) 2 (frameVolume (cylinderFrame torusFrame)) := by
  refine ⟨⟨ae_of_all _ fun _ => hq, fun a J => ?_, memCovariantL2Sobolev_zero _ _ k⟩, ?_⟩
  · simp only [constTrajectory_zero, Pi.zero_apply]
    simpa [Ring.lie_def, Pi.zero_def] using weakDeriv_const a q
  · rw [memLp_const_iff two_ne_zero ENNReal.ofNat_ne_top]
    rintro (h | h)
    · simp [h] at hq
    · simp [frameVolume_cylinder_torus_univ] at h

/-- The constant function two is no gauge transformation. -/
theorem not_isGaugeTransformationWithDeriv_two (k : ℕ) (G : Fin 4 → ℝ × T3 → ℍ[ℝ]) :
    ¬ IsGaugeTransformationWithDeriv torusIsFrame (constTrajectory 0 fun _ => rfl) k
      (fun _ => 2) G := by
  rintro ⟨h, -⟩
  obtain ⟨p, hp⟩ := h.exists
  have : ‖((2 : ℝ) : ℍ[ℝ])‖ = 1 := hp
  rw [Quaternion.norm_coe] at this
  norm_num at this

/-- Gauge transformations act by `g⁻¹ A g + g⁻¹ dg`: a constant one conjugates. -/
theorem isGaugeTransform_conj (q : ℍ[ℝ]) (hq : ‖q‖ = 1) (k : ℕ)
    (A : Fin 4 → ℝ × T3 → ℍ[ℝ]) :
    IsGaugeTransform torusIsFrame (constTrajectory 0 fun _ => rfl) k A
      fun a p => q⁻¹ * A a p * q := by
  have h := (isGaugeTransformationWithDeriv_const q hq k).1
  refine ⟨_, ⟨memFrameL2Sobolev_smul_of_contMDiff torusIsFrame contMDiff_const (k + 1), 0, h⟩, _, h,
    fun a => ae_of_all _ fun p => ?_⟩
  simp [constTrajectory_zero, Ring.lie_def]

/-- The zero connection and its conjugate are one class of the configuration space. -/
theorem referenceClass_eq_conj (q : ℍ[ℝ]) (hq : ‖q‖ = 1) (k : ℕ)
    (A : {A // IsCylinderConnection torusIsFrame (constTrajectory 0 fun _ => rfl) k A})
    (A' : {A // IsCylinderConnection torusIsFrame (constTrajectory 0 fun _ => rfl) k A})
    (h : A'.1 = fun a p => q⁻¹ * A.1 a p * q) :
    (Quot.mk _ A : CylinderConfigurationSpace torusIsFrame _ k) = Quot.mk _ A' :=
  Quot.sound (show IsGaugeTransform _ _ _ _ _ by rw [h]; exact isGaugeTransform_conj q hq k A.1)

/-- A constant non-zero form is not in the affine space of the trivial connection: it is not
square integrable on the cylinder. -/
theorem not_isCylinderConnection_const (q : ℍ[ℝ]) (hq : q ≠ 0) (k : ℕ) :
    ¬ IsCylinderConnection torusIsFrame (constTrajectory 0 fun _ => rfl) k fun _ _ => q := by
  rintro ⟨-, h⟩
  have h' : MemLp (fun _ : ℝ × T3 => q) 2 (frameVolume (cylinderFrame torusFrame)) := by
    cases k with
    | zero => simpa [constTrajectory_zero] using h fun _ => 0
    | succ k => simpa [constTrajectory_zero] using h.1 fun _ => 0
  rw [memLp_const_iff two_ne_zero ENNReal.ofNat_ne_top] at h'
  simp [hq, frameVolume_cylinder_torus_univ] at h'

/-- The constant trajectory at zero does not interpolate to a non-zero connection. -/
theorem not_interpolates_constTrajectory_zero (b : Fin 3 → ℍ[ℝ]) (hb : b ≠ 0) :
    ¬ ∃ A : InterpolatingCylinderConnection torusFrame (constForm 0) (constForm b),
      A.form = fun _ _ => 0 := by
  rintro ⟨A, hA⟩
  change A.1 = _ at hA
  obtain ⟨T, hT⟩ := A.2.2.2.2
  refine hb (funext fun i => ?_)
  have := (hT T le_rfl (proj 0)).2 i
  rw [hA] at this
  exact this.symm

/-- The constant trajectory at a constant connection is in its own affine space, though it is not
square integrable. -/
theorem isCylinderConnection_constTrajectory (b : Fin 3 → ℍ[ℝ]) (hb : ∀ i, (b i).re = 0) (k : ℕ) :
    IsCylinderConnection torusIsFrame (constTrajectory b hb) k (constTrajectory b hb).form :=
  isCylinderConnection_form torusIsFrame _ k

/-- A pure gauge connection on the cylinder over the torus is flat. -/
theorem exists_curvature_exact_torus_eq_zero (F : ℝ × T3 → ℝ)
    (hF : ContMDiff torusCyl 𝓘(ℝ, ℝ) ∞ F) (q : ℍ[ℝ]) :
    ∃ D : Fin 4 → Fin 4 → ℝ × T3 → ℍ[ℝ],
      (∀ a b, IsWeakFrameDeriv (isLocalFrameOn_cylinderFrame torusIsFrame) a
        (fun p => frameDeriv (cylinderFrame torusFrame) b F p • q) (D a b)) ∧
      ∀ p a b, cylinderCurvature torusIsFrame
        (fun a p => frameDeriv (cylinderFrame torusFrame) a F p • q) D p a b = 0 :=
  exists_curvature_exact_eq_zero torusIsFrame hF q

/-- Any two constant connections on the torus are joined on the cylinder. -/
theorem exists_interpolating (b₁ b₀ : Fin 3 → ℍ[ℝ]) (h₁ : ∀ i, (b₁ i).re = 0)
    (h₀ : ∀ i, (b₀ i).re = 0) :
    Nonempty (InterpolatingCylinderConnection torusFrame (constForm b₁) (constForm b₀)) :=
  ⟨joining torusIsFrame (fun _ => continuous_const) (fun i _ => h₁ i) (fun _ => continuous_const)
    fun i _ => h₀ i⟩

/-- A constant connection is joined to itself by its constant trajectory. -/
theorem exists_constant_interpolating (b : Fin 3 → ℍ[ℝ]) (hb : ∀ i, (b i).re = 0) :
    ∃ A : InterpolatingCylinderConnection torusFrame (constForm b) (constForm b),
      A.form = fun a _ => (Fin.cons 0 b : Fin 4 → ℍ[ℝ]) a :=
  ⟨constTrajectory b hb, funext (constTrajectory_component b hb)⟩

end Torus

section Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → (x : X) → TangentSpace I x}

omit [DecidableEq ι] in
theorem contMDiff_frameLeviCivitaCoeff (hf : IsLocalFrameOn I E ∞ f univ) (a b c : ι) :
    ContMDiff I 𝓘(ℝ) ∞ (frameLeviCivitaCoeff hf a b c) := by
  have := FiniteDimensional.complete ℝ E
  have hs : ∀ a b c, ContMDiff I 𝓘(ℝ) ∞ (structureFunction hf a b c) := fun a b c =>
    contMDiff_frame_coeff_apply hf (contMDiff_mlieBracket
      (fun x => hf.contMDiffAt isOpen_univ (mem_univ x) a)
      (fun x => hf.contMDiffAt isOpen_univ (mem_univ x) b)) c
  exact ((((hs a b c).sub (hs b c a)).add (hs c a b)).div_const 2)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ X] [Fintype ι] [DecidableEq ι] in
theorem contMDiff_lie {u v : X → ℍ[ℝ]} (hu : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u)
    (hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v) : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => ⁅u x, v x⁆ :=
  (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hu hv).sub
    (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hv hu)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]
  [BoundarylessManifold I X] [T2Space X] [SecondCountableTopology X]

omit [DecidableEq ι] in
/-- Smooth compactly supported tensor fields are of every Sobolev class. -/
theorem memCovariantL2Sobolev_of_hasCompactSupport (hf : IsLocalFrameOn I E ∞ f univ)
    {A : ι → X → ℍ[ℝ]} (hA : ∀ a, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A a)) :
    ∀ (k : ℕ) {j : ℕ} {T : (Fin j → ι) → X → ℍ[ℝ]},
      (∀ J, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (T J) ∧ HasCompactSupport (T J)) →
        MemCovariantL2Sobolev hf A k T := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := X)
  have := isLocallyFiniteMeasure_frameVolume hf
  intro k
  induction k with
  | zero => exact fun hT J => (hT J).1.continuous.memLp_of_hasCompactSupport (hT J).2
  | succ k ih =>
    intro j T hT
    refine ⟨fun J => (hT J).1.continuous.memLp_of_hasCompactSupport (hT J).2,
      fun K x => frameDeriv f (K 0) (T (Fin.tail K)) x + ⁅A (K 0) x, T (Fin.tail K) x⁆ -
        ∑ r, ∑ l, frameLeviCivitaCoeff hf (K 0) (Fin.tail K r) l x •
          T (Function.update (Fin.tail K) r l) x, fun a J => ?_, ih fun K => ⟨?_, ?_⟩⟩
    · refine (isWeakFrameDeriv_frameDeriv hf a ((hT J).1.of_le (by simp))).congr (ae_eq_refl _)
        (ae_of_all _ fun x => ?_)
      simp
      abel
    · exact ((contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn hf (K 0))
        (hT _).1).add (contMDiff_lie (hA _) (hT _).1)).sub (contMDiff_finsetSum fun r _ =>
          contMDiff_finsetSum fun l _ => (contMDiff_frameLeviCivitaCoeff hf _ _ _).smul (hT _).1)
    · refine HasCompactSupport.intro
        ((isCompact_iUnion fun J => (hT J).2.isCompact).union
          (isCompact_iUnion fun J => (hasCompactSupport_frameDeriv f (K 0) (hT J).2).isCompact))
        fun x hx => ?_
      simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hx
      have h0 : ∀ J, T J x = 0 := fun J => image_eq_zero_of_notMem_tsupport (hx.1 J)
      simp [h0, image_eq_zero_of_notMem_tsupport (hx.2 (Fin.tail K)), Ring.lie_def]

omit [T2Space X] [SecondCountableTopology X] [DecidableEq ι] in
/-- A linear map which commutes with the connection preserves the Sobolev classes. -/
theorem memCovariantL2Sobolev_map (hf : IsLocalFrameOn I E ∞ f univ) {A : ι → X → ℍ[ℝ]}
    (L : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (hL : ∀ a x v, L ⁅A a x, v⁆ = ⁅A a x, L v⁆) :
    ∀ (k : ℕ) {j : ℕ} {T : (Fin j → ι) → X → ℍ[ℝ]}, MemCovariantL2Sobolev hf A k T →
      MemCovariantL2Sobolev hf A k fun J x => L (T J x)
  | 0, _, _, h => fun J => L.comp_memLp' (h J)
  | k + 1, _, _, ⟨h, S, hS, hk⟩ => ⟨fun J => L.comp_memLp' (h J), fun K x => L (S K x),
      fun a J => ((hS a J).clm_comp L).congr (ae_eq_refl _) (ae_of_all _ fun x => by
        simp [map_sum, hL]), memCovariantL2Sobolev_map hf L hL k hk⟩

omit [DecidableEq ι] [T2Space X] [SecondCountableTopology X] in
/-- The bracket with a smooth function, times a test function, is a combination of brackets with
constants times test functions. -/
theorem memFrameL2Sobolev_smul_lie (hf : IsLocalFrameOn I E ∞ f univ) {k : ℕ} {u : X → ℍ[ℝ]}
    (hu : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u) {T : X → ℍ[ℝ]}
    (hT : ∀ w : X → ℝ, ContMDiff I 𝓘(ℝ) ∞ w → HasCompactSupport w →
      MemFrameL2Sobolev hf k fun x => w x • T x)
    (w : X → ℝ) (hw : ContMDiff I 𝓘(ℝ) ∞ w) (hc : HasCompactSupport w) :
    MemFrameL2Sobolev hf k fun x => w x • ⁅u x, T x⁆ := by
  set b := Module.finBasis ℝ ℍ[ℝ]
  have hterm : ∀ i, MemFrameL2Sobolev hf k fun x => (w x * b.coord i (u x)) • ⁅b i, T x⁆ := by
    intro i
    have h := (hT (fun x => w x * b.coord i (u x))
      (hw.mul ((LinearMap.toContinuousLinearMap (b.coord i)).contMDiff.comp hu))
      hc.mul_right).clm_comp
      (ContinuousLinearMap.mul ℝ ℍ[ℝ] (b i) - (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (b i))
    simpa [Ring.lie_def, smul_sub, mul_smul_comm, smul_mul_assoc] using h
  refine (MemFrameL2Sobolev.sum Finset.univ fun i _ => hterm i).congr_ae (ae_of_all _ fun x => ?_)
  show ∑ i, (w x * b.repr (u x) i) • ⁅b i, T x⁆ = w x • ⁅u x, T x⁆
  conv_rhs => rw [← b.sum_repr (u x)]
  simp only [mul_smul, Finset.smul_sum, Ring.lie_def, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, smul_sub, smul_mul_assoc, mul_smul_comm]

omit [SecondCountableTopology X] in
/-- For a smooth connection, the tensor fields of class `L²_{k,A}` are locally of class `L²_k`. -/
theorem memFrameL2Sobolev_smul_of_memCovariantL2Sobolev (hf : IsLocalFrameOn I E ∞ f univ)
    {A : ι → X → ℍ[ℝ]} (hA : ∀ a, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A a)) :
    ∀ (k : ℕ) {j : ℕ} {T : (Fin j → ι) → X → ℍ[ℝ]}, MemCovariantL2Sobolev hf A k T →
      ∀ J, ∀ w : X → ℝ, ContMDiff I 𝓘(ℝ) ∞ w → HasCompactSupport w →
        MemFrameL2Sobolev hf k fun x => w x • T J x := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := X)
  have := isLocallyFiniteMeasure_frameVolume hf
  have hL : ∀ {w : X → ℝ} {v : X → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ) ∞ w → HasCompactSupport w →
      MemLp v 2 (frameVolume f) → MemLp (fun x => w x • v x) 2 (frameVolume f) := by
    intro w v hw hc hv
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hw.continuous
    refine hv.of_le_mul (c := C) (hw.continuous.aestronglyMeasurable.smul hv.1)
      (ae_of_all _ fun x => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  intro k
  induction k with
  | zero => exact fun hT J w hw hc => hL hw hc (hT J)
  | succ k ih =>
    intro j T h J w hw hc
    obtain ⟨h0, S, hS, hk⟩ := h
    have hT := ih (memCovariantL2Sobolev_of_succ A k ⟨h0, S, hS, hk⟩)
    refine ⟨hL hw hc (h0 J), _, fun a => ⟨(hS a J).smul_left hw
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn hf a) hw).continuous
      ((h0 J).locallyIntegrable one_le_two), ?_⟩⟩
    have h1 := ih hk (Fin.cons a J) w hw hc
    have h2 := (memFrameL2Sobolev_smul_lie hf (hA a) (hT J) w hw hc).const_smul (-1)
    have h3 : MemFrameL2Sobolev hf k fun x => ∑ r, ∑ l,
        (w x * frameLeviCivitaCoeff hf a (J r) l x) • T (Function.update J r l) x :=
      MemFrameL2Sobolev.sum Finset.univ fun r _ => MemFrameL2Sobolev.sum Finset.univ fun l _ =>
        hT _ _ (hw.mul (contMDiff_frameLeviCivitaCoeff hf _ _ _)) hc.mul_right
    have h4 := hT J (frameDeriv f a w)
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn hf a) hw)
      (hasCompactSupport_frameDeriv f a hc)
    refine ((h1.add h2).add h3).add h4 |>.congr_ae (ae_of_all _ fun x => ?_)
    simp only [smul_add, smul_sub, Finset.smul_sum, smul_smul, neg_one_mul, neg_smul,
      ← sub_eq_add_neg]

end Sobolev

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SecondCountableTopology M] [T2Space M]
  {e : Fin 3 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
  {B₁ B₀ : Fin 3 → M → ℍ[ℝ]}

/-- The constant one is in the gauge group, for every reference connection. -/
theorem isGaugeTransformationWithDeriv_one (A₀ : InterpolatingCylinderConnection e B₁ B₀)
    (k : ℕ) : IsGaugeTransformationWithDeriv he A₀ k (fun _ => 1) 0 := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  refine ⟨ae_of_all _ fun _ => by simp, fun a J => ?_, memCovariantL2Sobolev_zero _ _ k⟩
  refine (isWeakFrameDeriv_frameDeriv (isLocalFrameOn_cylinderFrame he) a
    (contMDiff_const (c := (1 : ℍ[ℝ])))).congr (ae_eq_refl _) (ae_of_all _ fun p => ?_)
  simp only [frameDeriv, mfderiv_const]
  simp [Ring.lie_def]
  rfl

/-- Conjugation of quaternions. -/
def conjugation : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := star, map_add' := star_add, map_smul' := fun r v => Quaternion.star_smul r v }

theorem conjugation_apply (v : ℍ[ℝ]) : conjugation v = star v := rfl

/-- The gauge relation is reflexive. -/
theorem isGaugeTransform_refl (A₀ : InterpolatingCylinderConnection e B₁ B₀) (k : ℕ)
    (A : Fin 4 → ℝ × M → ℍ[ℝ]) : IsGaugeTransform he A₀ k A A :=
  ⟨_, ⟨memFrameL2Sobolev_smul_of_contMDiff he contMDiff_const (k + 1), 0,
    isGaugeTransformationWithDeriv_one he A₀ k⟩, _, isGaugeTransformationWithDeriv_one he A₀ k,
    fun a => ae_of_all _ fun p => by simp [Ring.lie_def]⟩

omit [T2Space M] in
/-- The inverse of a gauge transformation is one, with the conjugate derivative. -/
theorem isGaugeTransformationWithDeriv_star (A₀ : InterpolatingCylinderConnection e B₁ B₀)
    {k : ℕ} {g : ℝ × M → ℍ[ℝ]} {G : Fin 4 → ℝ × M → ℍ[ℝ]}
    (h : IsGaugeTransformationWithDeriv he A₀ k g G) :
    IsGaugeTransformationWithDeriv he A₀ k (fun p => star (g p)) fun a p => star (G a p) := by
  have hL : ∀ a p v, conjugation ⁅A₀.form a p, v⁆ =
      ⁅A₀.form a p, conjugation v⁆ := fun a p v => by
    simp only [conjugation_apply, Ring.lie_def, star_sub, star_mul,
      (Quaternion.star_eq_neg (a := A₀.form a p)).2 (A₀.2.2.1 a p), neg_mul, mul_neg]
    abel
  refine ⟨h.1.mono fun p hp => by simpa using hp, fun a J => ?_,
    memCovariantL2Sobolev_map _ conjugation
      hL k h.2.2⟩
  refine ((h.2.1 a J).clm_comp conjugation).congr
    (ae_eq_refl _) (ae_of_all _ fun p => ?_)
  simpa [conjugation_apply] using hL a p (g p)

omit [T2Space M] [SecondCountableTopology M] in
/-- The gauge groups decrease with the order. -/
theorem isGaugeTransformationWithDeriv_of_succ (A₀ : InterpolatingCylinderConnection e B₁ B₀)
    {k : ℕ} {g : ℝ × M → ℍ[ℝ]} {G : Fin 4 → ℝ × M → ℍ[ℝ]}
    (h : IsGaugeTransformationWithDeriv he A₀ (k + 1) g G) :
    IsGaugeTransformationWithDeriv he A₀ k g G := by
  exact ⟨h.1, h.2.1, memCovariantL2Sobolev_of_succ _ k h.2.2⟩

omit [T2Space M] in
/-- In `G_{k+2}` the covariant derivatives of the orders one and two are square integrable. -/
theorem exists_secondDerivative (A₀ : InterpolatingCylinderConnection e B₁ B₀)
    {k : ℕ} {g : ℝ × M → ℍ[ℝ]} {G : Fin 4 → ℝ × M → ℍ[ℝ]}
    (h : IsGaugeTransformationWithDeriv he A₀ (k + 1) g G) :
    ∃ S : (Fin 2 → Fin 4) → ℝ × M → ℍ[ℝ],
      IsWeakCovariantDeriv (isLocalFrameOn_cylinderFrame he) A₀.form (fun J => G (J 0)) S ∧
      ∀ J, MemLp (S J) 2 (frameVolume (cylinderFrame e)) := by
  obtain ⟨-, -, -, S, hS, hk⟩ := h
  refine ⟨S, hS, ?_⟩
  cases k with
  | zero => exact hk
  | succ k => exact hk.1

/-- The covariant derivative is `dg + [A₀, g]`. -/
theorem ae_eq_of_isGaugeTransformationWithDeriv (A₀ : InterpolatingCylinderConnection e B₁ B₀)
    {k : ℕ} {g : ℝ × M → ℍ[ℝ]} {G : Fin 4 → ℝ × M → ℍ[ℝ]}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ g)
    (h : IsGaugeTransformationWithDeriv he A₀ k g G) (a : Fin 4) :
    G a =ᵐ[frameVolume (cylinderFrame e)] fun p =>
      frameDeriv (cylinderFrame e) a g p + ⁅A₀.form a p, g p⁆ := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  filter_upwards [(h.2.1 a Fin.elim0).ae_eq (isWeakFrameDeriv_frameDeriv
    (isLocalFrameOn_cylinderFrame he) a (hg.of_le (by simp)))] with p hp
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.cons_zero] at hp
  exact sub_eq_iff_eq_add.1 hp

/-- Smooth unit maps whose covariant derivative has compact support are gauge transformations of
every order. -/
theorem isGaugeTransformationWithDeriv_of_hasCompactSupport
    (A₀ : InterpolatingCylinderConnection e B₁ B₀)
    (hA : ∀ a, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ (A₀.form a)) (k : ℕ) {g : ℝ × M → ℍ[ℝ]}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ g) (h1 : ∀ p, ‖g p‖ = 1)
    (hc : ∀ a, HasCompactSupport fun p =>
      frameDeriv (cylinderFrame e) a g p + ⁅A₀.form a p, g p⁆) :
    IsGaugeTransformationWithDeriv he A₀ k g fun a p =>
      frameDeriv (cylinderFrame e) a g p + ⁅A₀.form a p, g p⁆ := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  refine ⟨ae_of_all _ h1, fun a J => ?_,
    memCovariantL2Sobolev_of_hasCompactSupport _ hA k fun J => ⟨?_, hc (J 0)⟩⟩
  · refine (isWeakFrameDeriv_frameDeriv (isLocalFrameOn_cylinderFrame he) a
      (hg.of_le (by simp))).congr (ae_eq_refl _) (ae_of_all _ fun p => ?_)
    simp
  · exact (contMDiff_frameDeriv (contMDiff_cylinderFrame he (J 0)) hg).add
      (contMDiff_lie (hA _) hg)

end General

section Torus

/-- The quaternion `i`. -/
def cylUnitI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- The quaternion `j`. -/
def cylUnitJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

@[simp] theorem re_cylUnitI : cylUnitI.re = 0 := rfl
@[simp] theorem imI_cylUnitI : cylUnitI.imI = 1 := rfl
@[simp] theorem imJ_cylUnitI : cylUnitI.imJ = 0 := rfl
@[simp] theorem imK_cylUnitI : cylUnitI.imK = 0 := rfl
@[simp] theorem re_cylUnitJ : cylUnitJ.re = 0 := rfl
@[simp] theorem imI_cylUnitJ : cylUnitJ.imI = 0 := rfl
@[simp] theorem imJ_cylUnitJ : cylUnitJ.imJ = 1 := rfl
@[simp] theorem imK_cylUnitJ : cylUnitJ.imK = 0 := rfl

/-- A non-constant gauge transformation of the cylinder over the torus: `exp (i θ (t))`, with
`θ` a cut-off which is `π / 2` near zero. -/
def twist : ℝ × T3 → ℍ[ℝ] := fun p =>
  ⟨Real.cos (Real.pi / 2 * (default : ContDiffBump (0 : ℝ)) p.1),
    Real.sin (Real.pi / 2 * (default : ContDiffBump (0 : ℝ)) p.1), 0, 0⟩

theorem twist_eq (p : ℝ × T3) : twist p =
    Real.cos (Real.pi / 2 * (default : ContDiffBump (0 : ℝ)) p.1) • (1 : ℍ[ℝ]) +
      Real.sin (Real.pi / 2 * (default : ContDiffBump (0 : ℝ)) p.1) • cylUnitI := by
  ext <;> simp [twist]

theorem contMDiff_twist : ContMDiff torusCyl 𝓘(ℝ, ℍ[ℝ]) ∞ twist := by
  have hθ : ContDiff ℝ ∞ fun t : ℝ => Real.pi / 2 * (default : ContDiffBump (0 : ℝ)) t :=
    contDiff_const.mul (ContDiffBump.contDiff _)
  rw [funext twist_eq]
  exact ((((Real.contDiff_cos.comp hθ).smul contDiff_const).add
    ((Real.contDiff_sin.comp hθ).smul contDiff_const)).contMDiff).comp contMDiff_fst

theorem norm_twist (p : ℝ × T3) : ‖twist p‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_def']
  simp [twist, Real.cos_sq_add_sin_sq]

/-- A non-constant gauge transformation equal to `i` at time zero and to one at the ends, over
the reference connection with component `j` along the first field; there its covariant
derivative is `[j, i]`. -/
theorem exists_isGaugeTransformationWithDeriv_twist (k : ℕ) (x : T3) :
    ∃ g G, IsGaugeTransformationWithDeriv torusIsFrame
        (constTrajectory ![cylUnitJ, 0, 0] fun i => by fin_cases i <;> rfl) k g G ∧
      g (0, x) = cylUnitI ∧ g (3, x) = 1 ∧ G 1 (0, x) = ⟨0, 0, 0, -2⟩ := by
  have hcst : ∀ i, (![cylUnitJ, 0, 0] i).re = 0 := fun i => by fin_cases i <;> rfl
  set b : Fin 3 → ℍ[ℝ] := ![cylUnitJ, 0, 0]
  set A₀ := constTrajectory b hcst
  set φ : ContDiffBump (0 : ℝ) := default
  have hφ : φ.rOut = 2 := rfl
  have hout : ∀ t : ℝ, 2 ≤ |t| → φ t = 0 := fun t ht =>
    φ.zero_of_le_dist (by simpa [Real.dist_eq, hφ] using ht)
  have h1 : ∀ p : ℝ × T3, 2 ≤ |p.1| → twist p = 1 := fun p hp => by
    ext <;> simp [twist, φ, hout p.1 hp]
  refine ⟨twist, _, isGaugeTransformationWithDeriv_of_hasCompactSupport torusIsFrame A₀
    (contMDiff_constTrajectory b hcst) k contMDiff_twist norm_twist (fun a => ?_), ?_, h1 _ (by norm_num), ?_⟩
  · refine HasCompactSupport.intro ((isCompact_Icc (a := (-2 : ℝ)) (b := 2)).prod
      (isCompact_univ (X := T3))) fun p hp => ?_
    have hp' : 2 < |p.1| := by
      by_contra hle
      exact hp ⟨abs_le.1 (not_lt.1 hle), mem_univ _⟩
    have hev : twist =ᶠ[𝓝 p] fun _ => 1 :=
      ((isOpen_lt continuous_const (continuous_abs.comp continuous_fst)).eventually_mem hp').mono
        fun q hq => h1 q hq.le
    simp only [frameDeriv, hev.mfderiv_eq, mfderiv_const, h1 p hp'.le, Ring.lie_def, mul_one,
      one_mul, sub_self]
    exact add_zero _
  · ext <;> simp [twist, φ, φ.eventuallyEq_one.eq_of_nhds]
  · have hz : frameDeriv (cylinderFrame (torusFrame (d := 3))) 1 twist (0, x) = 0 := by
      have hev : twist =ᶠ[𝓝 ((0 : ℝ), x)] fun _ => cylUnitI :=
        ((φ.eventuallyEq_one.comp_tendsto
          (continuous_fst.tendsto ((0 : ℝ), x))).mono fun q hq => by
            ext <;> simp_all [twist, φ])
      simp only [frameDeriv, hev.mfderiv_eq, mfderiv_const]
      rfl
    have ht : twist (0, x) = cylUnitI := by ext <;> simp [twist, φ, φ.eventuallyEq_one.eq_of_nhds]
    simp only [hz, ht, A₀, constTrajectory_component]
    ext <;> simp [b, Ring.lie_def]; norm_num

/-- A constant is a gauge transformation exactly when it commutes with the reference
connection. -/
theorem isGaugeTransformationWithDeriv_const_iff (b : Fin 3 → ℍ[ℝ]) (hb : ∀ i, (b i).re = 0)
    (q : ℍ[ℝ]) (hq : ‖q‖ = 1) (k : ℕ) :
    (∃ G, IsGaugeTransformationWithDeriv torusIsFrame (constTrajectory b hb) k (fun _ => q) G) ↔
      ∀ i, ⁅b i, q⁆ = 0 := by
  constructor
  · rintro ⟨G, h⟩ i
    have hG := ae_eq_of_isGaugeTransformationWithDeriv torusIsFrame _ contMDiff_const h i.succ
    have hL : MemLp (G i.succ) 2 (frameVolume (cylinderFrame (torusFrame (d := 3)))) := by
      cases k with
      | zero => exact h.2.2 fun _ => i.succ
      | succ k => exact h.2.2.1 fun _ => i.succ
    have hc := hL.ae_eq hG
    simp only [frameDeriv, mfderiv_const, constTrajectory_component, Fin.cons_succ] at hc
    by_contra hne
    simp [memLp_const_iff two_ne_zero ENNReal.ofNat_ne_top,
      frameVolume_cylinder_torus_univ] at hc
    exact hne ((zero_add _).symm.trans hc)
  · intro h
    have h0 : ∀ a, ⁅(Fin.cons 0 b : Fin 4 → ℍ[ℝ]) a, q⁆ = 0 := Fin.cases (by simp [Ring.lie_def]) h
    refine ⟨0, ae_of_all _ fun _ => hq, fun a J => ?_, memCovariantL2Sobolev_zero _ _ k⟩
    simpa [constTrajectory_component, h0, Pi.zero_def] using weakDeriv_const a q

/-- A constant which does not commute with the reference connection is no gauge transformation. -/
theorem not_isGaugeTransformationWithDeriv_noncommuting (k : ℕ)
    (G : Fin 4 → ℝ × T3 → ℍ[ℝ]) :
    ¬ IsGaugeTransformationWithDeriv torusIsFrame
      (constTrajectory ![cylUnitJ, 0, 0] fun i => by fin_cases i <;> rfl) k
      (fun _ => cylUnitI) G := by
  intro h
  have hq : ‖cylUnitI‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def']
    norm_num
  have := congrArg QuaternionAlgebra.imK
    ((isGaugeTransformationWithDeriv_const_iff _ _ _ hq k).1 ⟨G, h⟩ 0)
  change (cylUnitJ * cylUnitI - cylUnitI * cylUnitJ).imK = 0 at this
  norm_num at this

/-- Constants multiply gauge transformations when the reference connection is trivial. -/
theorem isGaugeTransformationWithDeriv_const_mul (q : ℍ[ℝ]) (hq : ‖q‖ = 1) {k : ℕ}
    {g : ℝ × T3 → ℍ[ℝ]} {G : Fin 4 → ℝ × T3 → ℍ[ℝ]}
    (h : IsGaugeTransformationWithDeriv torusIsFrame (constTrajectory 0 fun _ => rfl) k g G) :
    IsGaugeTransformationWithDeriv torusIsFrame (constTrajectory 0 fun _ => rfl) k
      (fun p => q * g p) fun a p => q * G a p := by
  have hL : ∀ a p v, (ContinuousLinearMap.mul ℝ ℍ[ℝ] q)
      ⁅(constTrajectory 0 fun _ => rfl).form a p, v⁆ =
      ⁅(constTrajectory 0 fun _ => rfl).form a p, (ContinuousLinearMap.mul ℝ ℍ[ℝ] q) v⁆ := by
    intro a p v
    simp [constTrajectory_zero, Ring.lie_def]
  refine ⟨h.1.mono fun p hp => by simp [hq, hp], fun a J => ?_,
    memCovariantL2Sobolev_map _ _ hL k h.2.2⟩
  refine ((h.2.1 a J).clm_comp (ContinuousLinearMap.mul ℝ ℍ[ℝ] q)).congr
    (ae_eq_refl _) (ae_of_all _ fun p => ?_)
  simp [constTrajectory_zero, Ring.lie_def]

/-- Gauge transformations act: conjugation by `q` and then by `r` is conjugation by `q * r`. -/
theorem isGaugeTransform_conj_conj (q r : ℍ[ℝ]) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) (k : ℕ)
    (A : Fin 4 → ℝ × T3 → ℍ[ℝ]) :
    IsGaugeTransform torusIsFrame (constTrajectory 0 fun _ => rfl) k A
      fun a p => r⁻¹ * (q⁻¹ * A a p * q) * r := by
  convert isGaugeTransform_conj (q * r) (by simp [hq, hr]) k A using 3
  simp [mul_inv_rev, mul_assoc]

/-- Ends need not be continuous: a connection supported at one point of the torus is joined to
itself on the cylinder. -/
theorem exists_interpolating_point :
    ∃ B : Fin 3 → T3 → ℍ[ℝ], ¬ Continuous (B 0) ∧
      Nonempty (InterpolatingCylinderConnection torusFrame B B) := by
  classical
  set s : Set T3 := {proj 0}
  refine ⟨fun _ => s.indicator fun _ => cylUnitI, fun h => ?_,
    ⟨⟨Fin.cons 0 fun _ p => s.indicator (fun _ => cylUnitI) p.2,
      Fin.cases (locallyIntegrable_of_continuous torusIsFrame continuous_const) fun _ => ?_,
      Fin.cases (fun _ => rfl) fun _ p => by by_cases hp : p.2 ∈ s <;> simp [hp],
      ⟨0, fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩, ⟨0, fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩⟩⟩⟩
  · have hne : cylUnitI ≠ 0 := fun h0 => by simpa using congrArg QuaternionAlgebra.imI h0
    have hs : IsOpen s := by
      convert isOpen_ne_fun h (continuous_const (y := (0 : ℍ[ℝ]))) using 1
      ext x
      by_cases hx : x ∈ s <;> simp [hx, hne]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hs.preimage continuous_proj) 0 rfl
    set v : R3 := EuclideanSpace.single 0 (min (ε / 2) (1 / 2)) with hv
    have hv' : v ∈ Metric.ball (0 : R3) ε := by
      simp only [Metric.mem_ball, dist_zero_right, hv, PiLp.norm_single,
        Real.norm_eq_abs, abs_of_pos (lt_min (half_pos hε) one_half_pos)]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 (hball hv' : proj v = proj 0) 0
    simp only [hv, PiLp.single_apply, if_true, PiLp.zero_apply, zero_sub] at hn
    have h1 : (n : ℝ) < 0 := by linarith [lt_min (half_pos hε) (one_half_pos (α := ℝ))]
    have h2 : (-1 : ℝ) < n := by linarith [min_le_right (ε / 2) (1 / 2 : ℝ)]
    norm_cast at h1 h2
    omega
  · have : (fun p : ℝ × T3 => s.indicator (fun _ => cylUnitI) p.2) =
        (Prod.snd ⁻¹' s).indicator fun _ => cylUnitI := rfl
    rw [this]
    exact (locallyIntegrable_of_continuous torusIsFrame continuous_const).indicator
      (measurable_snd (measurableSet_singleton _))

end Torus

section GaugeGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SecondCountableTopology M] [T2Space M]
  {e : Fin 3 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
  {B₁ B₀ : Fin 3 → M → ℍ[ℝ]}

/-- The gauge group contains the identity and the inverse of each of its members. -/
theorem cylinderGaugeGroup_one_star (A₀ : InterpolatingCylinderConnection e B₁ B₀) (k : ℕ) :
    (fun _ => 1) ∈ cylinderGaugeGroup he A₀ k ∧
      ∀ g ∈ cylinderGaugeGroup he A₀ k, (fun p => star (g p)) ∈ cylinderGaugeGroup he A₀ k :=
  ⟨⟨memFrameL2Sobolev_smul_of_contMDiff he contMDiff_const (k + 1), 0,
      isGaugeTransformationWithDeriv_one he A₀ k⟩,
    fun _ ⟨hl, _, hG⟩ => ⟨fun w hw hc => by
      simpa [conjugation_apply, Quaternion.star_smul] using (hl w hw hc).clm_comp conjugation,
      _, isGaugeTransformationWithDeriv_star he A₀ hG⟩⟩

omit [T2Space M] [SecondCountableTopology M] in
/-- The gauge groups decrease with the order. -/
theorem cylinderGaugeGroup_antitone (A₀ : InterpolatingCylinderConnection e B₁ B₀) :
    Antitone (cylinderGaugeGroup he A₀) :=
  antitone_nat_of_succ_le fun _ _ ⟨hl, G, hG⟩ => ⟨fun w hw hc => (hl w hw hc).of_succ, G,
    isGaugeTransformationWithDeriv_of_succ he A₀ hG⟩

/-- For a smooth reference connection the condition that the members of `G_{k+1}` are locally of
class `L²_{k+1}` follows from the others. -/
theorem mem_cylinderGaugeGroup_iff_of_contMDiff (A₀ : InterpolatingCylinderConnection e B₁ B₀)
    (hA : ∀ a, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ (A₀.form a)) (k : ℕ) {g : ℝ × M → ℍ[ℝ]} :
    g ∈ cylinderGaugeGroup he A₀ k ↔ ∃ G, IsGaugeTransformationWithDeriv he A₀ k g G := by
  refine ⟨And.right, ?_⟩
  rintro ⟨G, hG⟩
  refine ⟨?_, G, hG⟩
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have hf := isLocalFrameOn_cylinderFrame he
  have := isLocallyFiniteMeasure_frameVolume hf
  have hloc : ∀ {g : ℝ × M → ℍ[ℝ]} {G : Fin 4 → ℝ × M → ℍ[ℝ]} {k : ℕ},
      IsGaugeTransformationWithDeriv he A₀ k g G →
        LocallyIntegrable g (frameVolume (cylinderFrame e)) := by
    intro g G k h x
    obtain ⟨φ⟩ := (inferInstance : Nonempty (SmoothBumpFunction (𝓘(ℝ, ℝ).prod I) x))
    set w : ℝ × M → ℝ := ⇑φ
    have hw : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ w := φ.contMDiff
    have hc : HasCompactSupport w := φ.hasCompactSupport
    obtain ⟨-, h1, -⟩ := h.2.1 0 Fin.elim0 (fun p => p.1 * w p) (contMDiff_fst.mul hw) hc.mul_left
    obtain ⟨-, h2, -⟩ := h.2.1 0 Fin.elim0 w hw hc
    have hd : ∀ p, frameDeriv (cylinderFrame e) 0 (fun p => p.1 * w p) p =
        w p + p.1 * frameDeriv (cylinderFrame e) 0 w p := by
      intro p
      rw [frameDeriv_mul_of_contMDiff contMDiff_fst hw]
      have : frameDeriv (cylinderFrame e) 0 (Prod.fst : ℝ × M → ℝ) p = 1 := by
        rw [frameDeriv, mfderiv_fst]
        rfl
      rw [this]
      ring
    have hm : AEStronglyMeasurable (fun p => w p • g p) (frameVolume (cylinderFrame e)) := by
      refine (h1.1.sub (continuous_fst.aestronglyMeasurable.smul h2.1)).congr
        (ae_of_all _ fun p => ?_)
      show _ - p.1 • ((frameDeriv (cylinderFrame e) 0 w p + _ * w p) • g p) = _
      simp only [hd, smul_smul, ← sub_smul]
      congr 1
      ring
    have hi : Integrable (fun p => w p • g p) (frameVolume (cylinderFrame e)) :=
      (hw.continuous.integrable_of_hasCompactSupport hc).mono hm (h.1.mono fun p hp => by
        rw [norm_smul, hp, mul_one])
    obtain ⟨s, hs, h1⟩ := Filter.eventually_iff_exists_mem.1 φ.eventuallyEq_one
    obtain ⟨U, hUs, hU, hx⟩ := mem_nhds_iff.1 hs
    refine ⟨U, hU.mem_nhds hx, ?_⟩
    refine hi.integrableOn.congr_fun (fun p hp => ?_) hU.measurableSet
    simp [w, h1 p (hUs hp)]
  have hL2 : ∀ {g : ℝ × M → ℍ[ℝ]} {G : Fin 4 → ℝ × M → ℍ[ℝ]} {k : ℕ},
      IsGaugeTransformationWithDeriv he A₀ k g G → ∀ w : ℝ × M → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ w → HasCompactSupport w →
        MemLp (fun p => w p • g p) 2 (frameVolume (cylinderFrame e)) := by
    intro g G k h w hw hc
    refine (hw.continuous.memLp_of_hasCompactSupport hc).of_le
      (hw.continuous.aestronglyMeasurable.smul (hloc h).aestronglyMeasurable)
      (h.1.mono fun p hp => ?_)
    rw [norm_smul, hp, mul_one]
  have hstep : ∀ {g : ℝ × M → ℍ[ℝ]} {G : Fin 4 → ℝ × M → ℍ[ℝ]} {k : ℕ},
      IsGaugeTransformationWithDeriv he A₀ k g G →
      (∀ w : ℝ × M → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ w → HasCompactSupport w →
        MemFrameL2Sobolev hf k fun p => w p • g p) →
      ∀ w : ℝ × M → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ w → HasCompactSupport w →
        MemFrameL2Sobolev hf (k + 1) fun p => w p • g p := by
    intro g G k h hg w hw hc
    refine ⟨hL2 h w hw hc, _, fun a => ⟨(h.2.1 a Fin.elim0).smul_left hw
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn hf a) hw).continuous
      (hloc h), ?_⟩⟩
    have h1 := memFrameL2Sobolev_smul_of_memCovariantL2Sobolev hf hA k h.2.2 (fun _ => a) w hw hc
    have h2 := (memFrameL2Sobolev_smul_lie hf (hA a) hg w hw hc).const_smul (-1)
    have h3 := hg (frameDeriv (cylinderFrame e) a w)
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn hf a) hw)
      (hasCompactSupport_frameDeriv _ a hc)
    refine ((h1.add h2).add h3).congr_ae (ae_of_all _ fun p => ?_)
    simp [sub_eq_add_neg]
  induction k with
  | zero => exact hstep hG (hL2 hG)
  | succ k ih => exact hstep hG (ih (isGaugeTransformationWithDeriv_of_succ he A₀ hG))

/-- A constant is in the gauge group exactly when it is a unit quaternion commuting with the
reference connection. -/
theorem const_mem_cylinderGaugeGroup_iff (b : Fin 3 → ℍ[ℝ]) (hb : ∀ i, (b i).re = 0) (q : ℍ[ℝ])
    (k : ℕ) :
    (fun _ => q) ∈ cylinderGaugeGroup torusIsFrame (constTrajectory b hb) k ↔
      ‖q‖ = 1 ∧ ∀ i, ⁅b i, q⁆ = 0 := by
  rw [mem_cylinderGaugeGroup_iff_of_contMDiff _ _ (contMDiff_constTrajectory b hb)]
  constructor
  · rintro ⟨G, hG⟩
    obtain ⟨_, hq⟩ := hG.1.exists
    exact ⟨hq, (isGaugeTransformationWithDeriv_const_iff b hb q hq k).1 ⟨G, hG⟩⟩
  · exact fun ⟨hq, h⟩ => (isGaugeTransformationWithDeriv_const_iff b hb q hq k).2 h

/-- The gauge group depends on the reference connection: `i` is in the group of the trivial one
and not in that of the connection with first component `j`. -/
theorem cylinderGaugeGroup_ne (k : ℕ) :
    (fun _ => cylUnitI) ∈ cylinderGaugeGroup torusIsFrame (constTrajectory 0 fun _ => rfl) k ∧
      (fun _ => cylUnitI) ∉ cylinderGaugeGroup torusIsFrame
        (constTrajectory ![cylUnitJ, 0, 0] fun i => by fin_cases i <;> rfl) k := by
  refine ⟨(const_mem_cylinderGaugeGroup_iff 0 (fun _ => rfl) cylUnitI k).2 ⟨?_, fun i => ?_⟩,
    fun ⟨_, G, hG⟩ => not_isGaugeTransformationWithDeriv_noncommuting k G hG⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def']
    norm_num
  · simp [Ring.lie_def]

/-- The gauge group has non-constant members and is not all maps. -/
theorem cylinderGaugeGroup_nonconstant (k : ℕ) (x : T3) :
    (∃ g ∈ cylinderGaugeGroup torusIsFrame
        (constTrajectory ![cylUnitJ, 0, 0] fun i => by fin_cases i <;> rfl) k,
      g (0, x) = cylUnitI ∧ g (3, x) = 1) ∧
      (fun _ => 2) ∉ cylinderGaugeGroup torusIsFrame (constTrajectory 0 fun _ => rfl) k := by
  obtain ⟨g, G, hG, h0, h3, -⟩ := exists_isGaugeTransformationWithDeriv_twist k x
  exact ⟨⟨g, (mem_cylinderGaugeGroup_iff_of_contMDiff _ _ (contMDiff_constTrajectory _ _) k).2
    ⟨G, hG⟩, h0, h3⟩, fun ⟨_, G, hG⟩ => not_isGaugeTransformationWithDeriv_two k G hG⟩

end GaugeGroup

/-! ### A reference connection that is not smooth -/

section Time

open FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SecondCountableTopology M] [T2Space M]
  [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)

include he

omit [T2Space M] in
/-- The volume of the cylinder is the product measure. -/
theorem frameVolume_cylinderFrame :
    frameVolume (cylinderFrame e) = volume.prod (frameVolume e) := by
  have h := map_restrict_cylinder (j := OpenPartialHomeomorph.refl (ℝ × M)) he
    (isLocalFrameOn_cylinderFrame he) (A := fun _ => 1) (by simp) (fun p _ => mdifferentiableAt_id)
      fun p _ i => (congrArg (fun L : TangentSpace (𝓘(ℝ, ℝ).prod I) p →L[ℝ]
        TangentSpace (𝓘(ℝ, ℝ).prod I) p => L (cylinderFrame e i p)) mfderiv_id).trans
          (by simp [Matrix.one_apply]; rfl)
  simpa using h.symm

/-- A function of the time with an integrable derivative off a countable set has this weak
derivative on the cylinder over a closed manifold. -/
theorem isWeakFrameDeriv_time {h h' : ℝ → ℍ[ℝ]} (hh : Continuous h) (hi : Integrable h')
    {s : Set ℝ} (hs : s.Countable) (hd : ∀ t ∉ s, HasDerivAt h (h' t) t) (a : Fin 4) :
    IsWeakFrameDeriv (isLocalFrameOn_cylinderFrame he) a (fun p : ℝ × M => h p.1)
      fun p => if a = 0 then h' p.1 else 0 := by
  have hf := isLocalFrameOn_cylinderFrame he
  have := isLocallyFiniteMeasure_frameVolume he
  have := isLocallyFiniteMeasure_frameVolume hf
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  intro w hw hc
  have h1 : Integrable (fun p : ℝ × M => w p • h' p.1) (frameVolume (cylinderFrame e)) := by
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hw.continuous
    rw [frameVolume_cylinderFrame he]
    exact (hi.comp_fst _).bdd_smul C hw.continuous.aestronglyMeasurable (ae_of_all _ hC)
  have hD : Continuous fun p => frameDeriv (cylinderFrame e) a w p + frameDivergence hf a p * w p :=
    ((contMDiff_frameDeriv (contMDiff_cylinderFrame he a) hw).continuous).add
      ((continuous_frameDivergence hf a).mul hw.continuous)
  have h2 : Integrable (fun p : ℝ × M => (frameDeriv (cylinderFrame e) a w p +
      frameDivergence hf a p * w p) • h p.1) (frameVolume (cylinderFrame e)) :=
    (hD.smul (hh.comp continuous_fst)).integrable_of_hasCompactSupport
      ((hasCompactSupport_frameDeriv _ a hc).add hc.mul_left).smul_right
  refine ⟨?_, h2, ?_⟩
  · by_cases ha : a = 0
    · simpa [ha] using h1
    · simp [ha]
  rw [frameVolume_cylinderFrame he] at h1 h2 ⊢
  have hwd : ∀ p, MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) w p := fun p =>
    (hw p).mdifferentiableAt (by simp)
  revert h2
  refine Fin.cases (fun h2 => ?_) (fun i h2 => ?_) a
  · have hdiv : ∀ p : ℝ × M, frameDivergence hf 0 p = 0 := frameDivergence_cylinderFrame he 0
    simp only [if_true, hdiv, zero_mul, add_zero, frameDeriv_cylinderFrame_zero (hwd _)] at h2 ⊢
    rw [integral_prod_symm _ h1, integral_prod_symm _ h2, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [h1.swap.prod_right_ae, h2.swap.prod_right_ae] with x hx1 hx2
    set v : ℝ → ℝ := fun t => w (t, x)
    have hv : ContDiff ℝ ∞ v := contMDiff_iff_contDiff.1
      (hw.comp (contMDiff_id.prodMk contMDiff_const))
    obtain ⟨R, hR⟩ := (hc.isCompact.image continuous_fst).isBounded.subset_closedBall 0
    have hvR : ∀ t ∉ Icc (-R) R, v t = 0 ∧ deriv v t = 0 := by
      have h0 : tsupport v ⊆ Metric.closedBall 0 R :=
        closure_minimal (fun t ht => hR ⟨(t, x), subset_tsupport _ ht, rfl⟩)
          Metric.isClosed_closedBall
      rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at h0
      exact fun t ht => ⟨image_eq_zero_of_notMem_tsupport fun h => ht (h0 h),
        image_eq_zero_of_notMem_tsupport fun h => ht (h0 (tsupport_deriv_subset h))⟩
    have hi1 : Integrable (fun t => v t • h' t) := hx1
    have hi2 : Integrable (fun t => deriv v t • h t) := hx2
    rw [eq_neg_iff_add_eq_zero]
    change (∫ t, v t • h' t) + ∫ t, deriv v t • h t = 0
    rw [← integral_add hi1 hi2, ← intervalIntegral.integral_eq_integral_of_support_subset
      (a := -(R + 1)) (b := R + 1), integral_eq_of_hasDerivAt_off_countable (fun t => v t • h t) _ hs]
    · rw [(hvR (R + 1) fun h => by linarith [h.2]).1,
        (hvR (-(R + 1)) fun h => by linarith [h.1]).1, zero_smul, zero_smul, sub_zero]
    · exact (hv.continuous.smul hh).continuousOn
    · exact fun t ht => (hv.differentiable (by simp) t).hasDerivAt.smul (hd t ht.2)
    · exact (hi1.add hi2).intervalIntegrable
    · intro t ht
      by_contra hn
      have h0 := hvR t fun h => hn ⟨by linarith [h.1], by linarith [h.2]⟩
      simp [h0] at ht
  · simp only [Fin.succ_ne_zero, if_false, smul_zero, integral_zero]
    rw [integral_prod _ h2]
    refine (neg_eq_zero.2 (integral_eq_zero_of_ae (ae_of_all _ fun t => ?_))).symm
    have hwt : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun y => w (t, y) :=
      hw.comp (contMDiff_const.prodMk contMDiff_id)
    have h0 := integral_frameDeriv_add_frameDivergence_smul_of_hasCompactSupport he i
      (hwt.of_le (by simp)) (.of_compactSpace _)
    have hdiv : ∀ y, frameDivergence hf i.succ (t, y) = frameDivergence he i y := fun y =>
      frameDivergence_cylinderFrame he i.succ (t, y)
    simp only [integral_smul_const, frameDeriv_cylinderFrame_succ (hwd _), hdiv]
    simp only [smul_eq_mul] at h0
    simp [h0]

end Time

section Rough

/-- The root of the time, from `0` at time zero to `1` at time one. -/
def rootTime (t : ℝ) : ℝ := √(max 0 (min t 1))

/-- Its derivative off these two times. -/
def rootSpeed : ℝ → ℝ := (Ioo 0 1).indicator fun t => 1 / (2 * √t)

theorem hasDerivAt_rootTime {t : ℝ} (ht : t ∉ ({0, 1} : Set ℝ)) :
    HasDerivAt rootTime (rootSpeed t) t := by
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at ht
  rcases lt_or_gt_of_ne ht.1 with h0 | h0
  · rw [rootSpeed, indicator_of_notMem fun h => h.1.not_gt h0]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      ((eventually_lt_nhds h0).mono fun s hs => ?_)
    simp [rootTime, hs.le]
  rcases lt_or_gt_of_ne ht.2 with h1 | h1
  · rw [rootSpeed, indicator_of_mem (show t ∈ Ioo 0 1 from ⟨h0, h1⟩)]
    refine (Real.hasDerivAt_sqrt h0.ne').congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioo_mem_nhds h0 h1) fun s hs => ?_)
    simp [rootTime, hs.1.le, hs.2.le]
  · rw [rootSpeed, indicator_of_notMem fun h => h.2.not_gt h1]
    refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
      ((eventually_gt_nhds h1).mono fun s hs => ?_)
    simp [rootTime, hs.le]

theorem continuous_rootTime : Continuous rootTime := by
  unfold rootTime
  fun_prop

/-- The speed is integrable, its square is not. -/
theorem integrable_rootSpeed :
    Integrable rootSpeed ∧ ¬ Integrable fun t => rootSpeed t ^ 2 := by
  constructor
  · rw [rootSpeed, integrable_indicator_iff measurableSet_Ioo]
    exact (intervalIntegral.integrableOn_deriv_of_nonneg Real.continuous_sqrt.continuousOn
      (fun t ht => Real.hasDerivAt_sqrt ht.1.ne') fun t _ => by positivity).mono_set
        Ioo_subset_Ioc_self
  · intro h
    have h1 : IntegrableOn (fun t : ℝ => t⁻¹) (Ioo 0 1) := by
      refine ((h.const_mul 4).integrableOn (s := Ioo 0 1)).congr_fun (fun t ht => ?_)
        measurableSet_Ioo
      have h0 : √t ≠ 0 := (Real.sqrt_pos.2 ht.1).ne'
      simp only [rootSpeed, indicator_of_mem ht]
      rw [← Real.sq_sqrt ht.1.le, Real.sqrt_sq (Real.sqrt_nonneg t)]
      field_simp
      norm_num
    have h2 := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 h1
    simp at h2

/-- The quaternion `-k / 2`. -/
def rootAxis : ℍ[ℝ] := ⟨0, 0, 0, -2⁻¹⟩

theorem rootAxis_apply : rootAxis.re = 0 ∧ rootAxis.imI = 0 ∧ rootAxis.imJ = 0 ∧
    rootAxis.imK = -2⁻¹ := ⟨rfl, rfl, rfl, rfl⟩

/-- The connection `-(rootSpeed / 2) k dt` on the cylinder over the torus. -/
def rootConnection : InterpolatingCylinderConnection torusFrame (constForm 0) (constForm 0) :=
  ⟨Fin.cons (fun p => rootSpeed p.1 • rootAxis) fun _ => 0, by
    have := isLocallyFiniteMeasure_frameVolume torusIsFrame
    have : IsFiniteMeasure (frameVolume (torusFrame (d := 3))) := CompactSpace.isFiniteMeasure
    refine Fin.cases ?_ fun _ => locallyIntegrable_zero
    rw [frameVolume_cylinderFrame torusIsFrame]
    exact ((integrable_rootSpeed.1.comp_fst _).smul_const rootAxis).locallyIntegrable,
    Fin.cases (fun _ => mul_zero _) fun _ _ => rfl,
    ⟨0, fun t ht _ => ⟨by simp [rootSpeed, ht.not_gt], fun _ => rfl⟩⟩,
    ⟨1, fun t ht _ => ⟨by simp [rootSpeed, ht.not_gt], fun _ => rfl⟩⟩⟩

/-- The quaternion `i`, turned about `k` by the angle `rootTime`. -/
def rootTurn (t : ℝ) : ℍ[ℝ] := Real.cos (rootTime t) • cylUnitI + Real.sin (rootTime t) • cylUnitJ

/-- **The local class is no consequence of the other conditions** for a reference connection that is
only locally integrable: a continuous map whose covariant derivative is zero, but whose derivative
is not square integrable. -/
theorem exists_not_mem_cylinderGaugeGroup :
    ∃ (A₀ : InterpolatingCylinderConnection torusFrame (constForm 0) (constForm 0))
      (g : ℝ × T3 → ℍ[ℝ]), Continuous g ∧
      (∃ G, IsGaugeTransformationWithDeriv torusIsFrame A₀ 0 g G) ∧
        g ∉ cylinderGaugeGroup torusIsFrame A₀ 0 := by
  have hc : Continuous rootTurn := by
    unfold rootTurn
    have := continuous_rootTime
    fun_prop
  set h' : ℝ → ℍ[ℝ] := fun t => rootSpeed t •
    (Real.cos (rootTime t) • cylUnitJ - Real.sin (rootTime t) • cylUnitI)
  have hd : ∀ t ∉ ({0, 1} : Set ℝ), HasDerivAt rootTurn (h' t) t := by
    intro t ht
    have h := hasDerivAt_rootTime ht
    refine ((h.cos.smul_const cylUnitI).add (h.sin.smul_const cylUnitJ)).congr_deriv ?_
    ext <;> simp [h', mul_comm]
  have hq : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → ‖a • cylUnitI + b • cylUnitJ‖ = 1 := fun a b h => by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def']
    simp [h]
  have hn : ∀ t, ‖h' t‖ = ‖rootSpeed t‖ := fun t => by
    have := hq (-Real.sin (rootTime t)) (Real.cos (rootTime t)) (by simp)
    rw [neg_smul, neg_add_eq_sub] at this
    rw [norm_smul, this, mul_one]
  have hi : Integrable h' := integrable_rootSpeed.1.mono (integrable_rootSpeed.1.1.smul
    (Continuous.aestronglyMeasurable (by have := continuous_rootTime; fun_prop)))
    (ae_of_all _ fun t => (hn t).le)
  have hw := isWeakFrameDeriv_time torusIsFrame hc hi (to_countable {0, 1}) hd
  refine ⟨rootConnection, fun p => rootTurn p.1, hc.comp continuous_fst, ⟨0,
    ae_of_all _ fun p => hq _ _ (by simp), fun a J => (hw a).congr (ae_eq_refl _)
      (ae_of_all _ fun p => ?_), memCovariantL2Sobolev_zero _ _ 0⟩, fun hg => ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) a
    · have h0 : rootConnection.form 0 p = rootSpeed p.1 • rootAxis := rfl
      ext <;> simp [h', h0, rootAxis_apply, rootTurn, Ring.lie_def] <;> ring
    · have h0 : rootConnection.form i.succ p = 0 := rfl
      simp [h0, Ring.lie_def]
  · set φ : ContDiffBump (0 : ℝ) := default
    have hf := isLocalFrameOn_cylinderFrame torusIsFrame
    have := isLocallyFiniteMeasure_frameVolume hf
    have := isLocallyFiniteMeasure_frameVolume torusIsFrame
    have : IsFiniteMeasure (frameVolume (torusFrame (d := 3))) := CompactSpace.isFiniteMeasure
    have hφ : ContMDiff torusCyl 𝓘(ℝ, ℝ) ∞ fun p : ℝ × T3 => φ p.1 :=
      φ.contDiff.contMDiff.comp contMDiff_fst
    have hφc : HasCompactSupport fun p : ℝ × T3 => φ p.1 :=
      HasCompactSupport.intro ((isCompact_closedBall (0 : ℝ) 2).prod (isCompact_univ (X := T3)))
        fun p hp => φ.zero_of_le_dist (not_lt.1 fun h => hp ⟨h.le, mem_univ _⟩)
    have hdφ := (contMDiff_frameDeriv (contMDiff_cylinderFrame torusIsFrame 0) hφ).continuous
    obtain ⟨-, G, hG⟩ := hg.1 _ hφ hφc
    have h1 := (hG 0).1.ae_eq ((hw 0).smul_left hφ hdφ
      (hc.comp continuous_fst).locallyIntegrable)
    have h2 : MemLp (fun p : ℝ × T3 => h' p.1) 2 (frameVolume (cylinderFrame torusFrame)) := by
      refine (MemLp.sub (hG 0).2 ((hdφ.smul (hc.comp continuous_fst)).memLp_of_hasCompactSupport
        (hasCompactSupport_frameDeriv _ 0 hφc).smul_right)).ae_eq (h1.mono fun p hp => ?_)
      have h0 : φ p.1 • h' p.1 = h' p.1 := by
        have hr : φ.rIn = 1 := rfl
        by_cases ht : p.1 ∈ Ioo (0 : ℝ) 1
        · rw [φ.one_of_mem_closedBall (by simp [hr, abs_of_pos ht.1, ht.2.le]), one_smul]
        · simp [h', rootSpeed, indicator_of_notMem ht]
      rw [Pi.sub_apply, hp]
      simp only [if_true, h0]
      exact add_sub_cancel_right _ _
    have h3 := h2.norm.integrable_sq
    simp only [hn, Real.norm_eq_abs, sq_abs] at h3
    rw [frameVolume_cylinderFrame torusIsFrame] at h3
    refine integrable_rootSpeed.2 (Integrable.of_comp_fst (f := fun t => rootSpeed t ^ 2) h3 ?_)
    intro h0
    have := frameVolume_cylinder_torus_univ
    rw [frameVolume_cylinderFrame torusIsFrame, h0, Measure.prod_zero] at this
    simp at this

end Rough

end InstantonFloer

end
