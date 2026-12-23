import Canon.Geometry.Hyperbolic.Kleinian.Nodes
import Canon.Lemmas.ComplementaryLemmas.HyperbolicArea
import Canon.Lemmas.ComplementaryLemmas.Orbifold.Suborbifold
import Canon.Lemmas.ComplementaryLemmas.Pinching.Convergence
import Canon.Lemmas.ComplementaryLemmas.Pinching.Rigidity
import Canon.Lemmas.ComplementaryLemmas.Pinching.SpaceConvergence

noncomputable section

open Set Topology Filter MeasureTheory Matrix Hyperboloid UpperHalfPlane Orbifold
  OrbifoldWithBoundary
open scoped MatrixGroups ENNReal

namespace KleinianNodesSanity

variable {X : Type*} [TopologicalSpace X]

local notation "𝕄" => Matrix (Fin (3 + 1)) (Fin (3 + 1)) ℝ
local notation "𝔾" => GL (Fin (3 + 1)) ℝ

/-- The empty orbifold atlas on `Empty`. -/
def emptyAtlas {H : Type*} [TopologicalSpace H] (P : StructureGroupoid H) :
    OrbifoldAtlas P Empty where
  atlas := ∅
  t2Space := inferInstance
  covers x := x.elim
  compatible c hc := absurd hc (by simp)

/-- The empty 2-orbifold. -/
abbrev emptyOrbifold2 : Orbifold 2 Empty := emptyAtlas _

/-- The empty 3-orbifold with boundary. -/
abbrev emptyOrbifold3 : OrbifoldWithBoundary 3 Empty := emptyAtlas _

/-- The empty hyperbolic structure (no nodes, no components) on the empty 2-orbifold. -/
def emptyStructure : HyperbolicStructureWithNodes emptyOrbifold2 where
  nodes := ∅
  isSuborbifold_nodes := ⟨by norm_num, fun x _ => x.elim⟩
  isCompact_nodes := isCompact_empty
  ι := Empty
  finite_ι := inferInstance
  group i := i.elim
  properlyDiscontinuousSMul i := i.elim
  finite_area i := i.elim
  homeo := @Homeomorph.empty _ _ _ _ ⟨fun a => a.1.elim⟩ ⟨fun a => a.1.elim⟩
  isotropy i := i.elim

/-- The horoball law of `KleinianStructureWithNodes`, for a node set `N`, groups `Γ` and maps `f i`
from the cones of the `Γ i` (the field `horoball` is this law at `f i v = homeo ⟨i, [v]⟩`). -/
def HoroballLaw {ι : Type} (N : Set X) (Γ : ι → Subgroup 𝔾)
    (f : ∀ i, kleinianCone ((Γ i).subgroupOf (isometryGroup 3)) → X) : Prop :=
  ∀ x ∈ frontier N, ∃ i u, ∃ γ ∈ Γ i, γ ≠ 1 ∧
    IsNilpotent ((γ : 𝕄) - 1) ∧ (γ : 𝕄) *ᵥ u = u ∧ minkowskiForm u u = 0 ∧ 0 < u 0 ∧
    ∀ U ∈ 𝓝ˢ (connectedComponentIn N x), ∃ h > (0 : ℝ), ∀ v, v.1 ∈ upperSheet 3 →
      -minkowskiForm v.1 u < h → f i v ∈ U

/-- The null vector `u = e₀ + e₃`: the cusp point `∞` of the upper half-space model. -/
def cuspVec : Fin (3 + 1) → ℝ := ![1, 0, 0, 1]

/-- The parabolic fixing `e₀ + e₃` that translates the horospheres at `∞` by `1` along `x₁`. -/
def parabolicMat₁ : 𝕄 := !![3/2, 1, 0, -1/2; 1, 1, 0, -1; 0, 0, 1, 0; 1/2, 1, 0, 1/2]

/-- The inverse of `parabolicMat₁` (translation by `-1` along `x₁`). -/
def parabolicMat₁' : 𝕄 := !![3/2, -1, 0, -1/2; -1, 1, 0, 1; 0, 0, 1, 0; 1/2, -1, 0, 1/2]

/-- The parabolic fixing `e₀ + e₃` that translates the horospheres at `∞` by `1` along `x₂`. -/
def parabolicMat₂ : 𝕄 := !![3/2, 0, 1, -1/2; 0, 1, 0, 0; 1, 0, 1, -1; 1/2, 0, 1, 1/2]

/-- The inverse of `parabolicMat₂` (translation by `-1` along `x₂`). -/
def parabolicMat₂' : 𝕄 := !![3/2, 0, -1, -1/2; 0, 1, 0, 0; -1, 0, 1, 1; 1/2, 0, -1, 1/2]

/-- The first parabolic generator as an element of `GL(4, ℝ)`. -/
def parabolic₁ : 𝔾 := ⟨parabolicMat₁, parabolicMat₁',
  by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [parabolicMat₁, parabolicMat₁', Matrix.mul_apply, Fin.sum_univ_succ],
  by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [parabolicMat₁, parabolicMat₁', Matrix.mul_apply, Fin.sum_univ_succ]⟩

/-- The second parabolic generator as an element of `GL(4, ℝ)`. -/
def parabolic₂ : 𝔾 := ⟨parabolicMat₂, parabolicMat₂',
  by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [parabolicMat₂, parabolicMat₂', Matrix.mul_apply, Fin.sum_univ_succ],
  by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [parabolicMat₂, parabolicMat₂', Matrix.mul_apply, Fin.sum_univ_succ]⟩

/-- The rank-two parabolic group `ℤ²` fixing the cusp `e₀ + e₃`. -/
def cuspGroup : Subgroup 𝔾 := Subgroup.closure {parabolic₁, parabolic₂}

/-- `T² × ℝ`: the torus of horizontal positions and the horofunction coordinate. -/
abbrev CuspSpace := (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) × ℝ

/-- The horofunction coordinate `b(v) = -⟪v, e₀ + e₃⟫ = v₀ - v₃` (`1 / height` on `H³`). -/
def cuspHeight (v : Fin (3 + 1) → ℝ) : ℝ := -minkowskiForm v cuspVec

/-- The cusp map `v ↦ ((v₁ / b, v₂ / b) mod ℤ², b)`: horizontal position on the torus and the
horofunction; the horoball `{-⟪v, u⟫ < h}` goes to `T² × (0, h)`. -/
def cuspMap (v : Fin (3 + 1) → ℝ) : CuspSpace :=
  ((((v 1 / cuspHeight v : ℝ) : AddCircle (1 : ℝ)),
    ((v 2 / cuspHeight v : ℝ) : AddCircle (1 : ℝ))), cuspHeight v)

/-- The node of the cusp: the torus `T² × {0}` at the end of the cusp (`height = ∞`). -/
def cuspNodes : Set CuspSpace := univ ×ˢ {0}

/-- The hyperbolic plane has infinite area. -/
theorem volume_univ_upperHalfPlane : (volume : Measure ℍ) univ = ∞ := by
  set S : Set ℂ := {z | 0 < z.im ∧ z.im < 1}
  have hSo : MeasurableSet S :=
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)).measurableSet
  have hS : S ⊆ (↑) '' (univ : Set ℍ) := fun z hz => ⟨⟨z, hz.1⟩, trivial, rfl⟩
  have hvol : volume S = ∞ := by
    have e : S = Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ Ioo 0 1) := by
      ext z; simp [S, Complex.measurableEquivRealProd]
    rw [e, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (MeasurableSet.univ.prod measurableSet_Ioo).nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_univ, Real.volume_Ioo]
    simp
  rw [UpperHalfPlane.volume_eq_lintegral, ← top_le_iff, ← hvol, ← setLIntegral_one]
  refine le_trans (setLIntegral_mono' hSo fun z hz => ?_) (lintegral_mono_set hS)
  have h0 : (0 : ℝ) < ‖z.im‖ := norm_pos_iff.mpr hz.1.ne'
  have h1 : ‖z.im‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_pos hz.1]; exact hz.2.le
  rw [ENNReal.one_le_coe_iff, ← NNReal.coe_le_coe]
  push_cast
  exact one_le_pow₀ (by rw [le_div_iff₀ h0]; simpa using h1)

/-- `e₀ = (c, 0, 0, 0)`, `c ≠ 0`, lies in the cone over `H³ ∪ D_Γ`. -/
theorem single_mem_kleinianCone (Γ : Subgroup (isometryGroup 3)) {c : ℝ} (hc : c ≠ 0) :
    (Pi.single 0 c : Fin (3 + 1) → ℝ) ∈ kleinianCone Γ := by
  left
  have : minkowskiForm (Pi.single 0 c : Fin (3 + 1) → ℝ) (Pi.single 0 c) = -(c * c) := by
    simp [minkowskiForm, Fin.succ_ne_zero]
  rw [this, neg_lt_zero]
  exact mul_self_pos.mpr hc

/-- A sigma type over `Unit` is its fibre. -/
def sigmaUnitHomeo (Q : Type) [TopologicalSpace Q] : (Σ _ : Unit, Q) ≃ₜ Q where
  toFun p := p.2
  invFun q := ⟨(), q⟩
  left_inv := fun ⟨(), _⟩ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := continuous_sigma fun _ => continuous_id
  continuous_invFun := @continuous_sigmaMk Unit (fun _ => Q) _ ()

/-- Relabelling the summands of a sigma type by `ULift`. -/
def uliftSigmaHomeo {ι : Type} (Q : ι → Type) [∀ i, TopologicalSpace (Q i)] :
    (Σ j : ULift ι, Q j.down) ≃ₜ Σ i, Q i where
  toFun p := ⟨p.1.down, p.2⟩
  invFun p := ⟨⟨p.1⟩, p.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := continuous_sigma fun j => continuous_sigmaMk (σ := Q) (i := j.down)
  continuous_invFun := continuous_sigma fun i =>
    continuous_sigmaMk (σ := fun j : ULift ι => Q j.down) (i := ⟨i⟩)

/-- The scalar matrix `2 · 1` as an element of `GL(4, ℝ)`. -/
def twoScalar : 𝔾 :=
  ⟨(2 : ℝ) • (1 : 𝕄), (2⁻¹ : ℝ) • (1 : 𝕄),
    by rw [smul_mul_smul_comm, mul_inv_cancel₀ two_ne_zero, mul_one, one_smul],
    by rw [smul_mul_smul_comm, inv_mul_cancel₀ two_ne_zero, mul_one, one_smul]⟩

/-- The Minkowski form on `ℝ⁴` in coordinates. -/
theorem minkowskiForm_eq (a b : Fin (3 + 1) → ℝ) :
    minkowskiForm a b = -(a 0 * b 0) + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 := by
  simp only [minkowskiForm, Fin.sum_univ_succ, Fin.sum_univ_zero]
  have h3 : (Fin.succ 2 : Fin (3 + 1)) = 3 := rfl
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h3]
  ring

/-- The identity of `ℝ⁴ˣ⁴` as a literal matrix. -/
theorem one_eq_fin_four : (1 : 𝕄) = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The horofunction is positive on `H³`. -/
theorem cuspHeight_pos {v : Fin (3 + 1) → ℝ} (hv : v ∈ upperSheet 3) : 0 < cuspHeight v := by
  obtain ⟨h1, h0⟩ := hv
  rw [minkowskiForm_eq] at h1
  simp only [cuspHeight, minkowskiForm_eq, cuspVec]
  simp
  nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 0 - v 3)]

/-- The cusp map is invariant under the first generator. -/
theorem cuspMap_parabolic₁ (v : Fin (3 + 1) → ℝ) :
    cuspMap ((parabolic₁ : 𝕄) *ᵥ v) = cuspMap v := by
  have hb : cuspHeight ((parabolic₁ : 𝕄) *ᵥ v) = cuspHeight v := by
    simp [cuspHeight, minkowskiForm_eq, cuspVec, parabolic₁, parabolicMat₁, dotProduct,
      Fin.sum_univ_succ]
    ring
  have h1 : ((parabolic₁ : 𝕄) *ᵥ v) 1 = v 1 + cuspHeight v := by
    simp [cuspHeight, minkowskiForm_eq, cuspVec, parabolic₁, parabolicMat₁, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ]
    ring
  have h2 : ((parabolic₁ : 𝕄) *ᵥ v) 2 = v 2 := by
    simp [parabolic₁, parabolicMat₁, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  rcases eq_or_ne (cuspHeight v) 0 with h0 | h0
  · simp [cuspMap, hb, h1, h2, h0]
  · simp only [cuspMap, hb, h1, h2, add_div, div_self h0, AddCircle.coe_add_period]

/-- The cusp map is invariant under the second generator. -/
theorem cuspMap_parabolic₂ (v : Fin (3 + 1) → ℝ) :
    cuspMap ((parabolic₂ : 𝕄) *ᵥ v) = cuspMap v := by
  have hb : cuspHeight ((parabolic₂ : 𝕄) *ᵥ v) = cuspHeight v := by
    simp [cuspHeight, minkowskiForm_eq, cuspVec, parabolic₂, parabolicMat₂, dotProduct,
      Fin.sum_univ_succ]
    ring
  have h1 : ((parabolic₂ : 𝕄) *ᵥ v) 1 = v 1 := by
    simp [parabolic₂, parabolicMat₂, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have h2 : ((parabolic₂ : 𝕄) *ᵥ v) 2 = v 2 + cuspHeight v := by
    simp [cuspHeight, minkowskiForm_eq, cuspVec, parabolic₂, parabolicMat₂, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ]
    ring
  rcases eq_or_ne (cuspHeight v) 0 with h0 | h0
  · simp [cuspMap, hb, h1, h2, h0]
  · simp only [cuspMap, hb, h1, h2, add_div, div_self h0, AddCircle.coe_add_period]

/-- The cusp map is `ℤ²`-invariant: it is a map on the cusp quotient. -/
theorem cuspMap_mulVec {γ : 𝔾} (hγ : γ ∈ cuspGroup) (v : Fin (3 + 1) → ℝ) :
    cuspMap ((γ : 𝕄) *ᵥ v) = cuspMap v := by
  induction hγ using Subgroup.closure_induction generalizing v with
  | mem g hg =>
    rcases hg with rfl | rfl
    · exact cuspMap_parabolic₁ v
    · exact cuspMap_parabolic₂ v
  | one => simp
  | mul g g' _ _ hg hg' => rw [Units.val_mul, ← mulVec_mulVec, hg, hg']
  | inv g _ hg =>
    have h := hg (((g⁻¹ : 𝔾) : 𝕄) *ᵥ v)
    rwa [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec,
      eq_comm] at h

/-- The cusp node `T² × {0}` has empty interior: it is its own frontier. -/
theorem frontier_cuspNodes : frontier cuspNodes = cuspNodes := by
  unfold cuspNodes
  rw [(isClosed_univ.prod isClosed_singleton).frontier_eq, interior_prod_eq,
    interior_singleton, prod_empty, sdiff_empty]

/-- At the cusp `e₀ + e₃` the pointwise law fails at the node point `((0, 0), 0)`: every horoball
image meets the horizontal position `x₁ = 1/2`, so it lies in no small ball around the point. -/
theorem not_pointwise_cuspNodes :
    ¬ ∀ U ∈ 𝓝 (((0 : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))), (0 : ℝ)), ∃ h > (0 : ℝ),
      ∀ v ∈ upperSheet 3, cuspHeight v < h → cuspMap v ∈ U := by
  have hne : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
    rw [Ne, AddCircle.coe_eq_zero_iff]
    rintro ⟨n, hn⟩
    have h1 : (n : ℝ) = 1 / 2 := by simpa using hn
    have h2 : (2 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * n : ℝ) = 1)
    omega
  intro hpt
  obtain ⟨h, hh, hH⟩ := hpt {p | p.1.1 ≠ ((1 / 2 : ℝ) : AddCircle (1 : ℝ))}
    ((isOpen_compl_singleton.preimage (continuous_fst.comp continuous_fst)).mem_nhds hne.symm)
  set b := h / 2 with hb
  have hb0 : 0 < b := by positivity
  let v : Fin (3 + 1) → ℝ := ![(b + (1 + (b / 2) ^ 2) / b) / 2, b / 2, 0,
    ((1 + (b / 2) ^ 2) / b - b) / 2]
  have hvb : cuspHeight v = b := by
    simp [cuspHeight, minkowskiForm_eq, cuspVec, v]; ring
  have hv : v ∈ upperSheet 3 := by
    refine ⟨?_, ?_⟩
    · rw [minkowskiForm_eq]; simp [v]; field_simp; ring
    · simp [v]; positivity
  have := hH v hv (by rw [hvb]; linarith)
  apply this
  simp only [cuspMap, hvb]
  congr 1
  simp [v]; field_simp

/-- The identity is isotopic to the identity (constant isotopy). -/
theorem isIsotopicToId_id {H : Type*} [TopologicalSpace H] {P : StructureGroupoid H}
    (A : OrbifoldAtlas P X) : A.IsIsotopicToId id :=
  ⟨ContinuousMap.snd, fun _ => rfl, fun _ => rfl,
    fun _ => ⟨⟨Homeomorph.refl X, fun _ => rfl⟩, fun _ => ⟨MulEquiv.refl _⟩⟩⟩

/-- On the discrete two-point space, the swap is not isotopic to the identity. -/
theorem not_isIsotopicToId_not {H : Type*} [TopologicalSpace H] {P : StructureGroupoid H}
    (A : OrbifoldAtlas P Bool) : ¬ A.IsIsotopicToId not := by
  rintro ⟨F, h0, h1, -⟩
  have hc : Continuous fun t : unitInterval => F (t, true) := by fun_prop
  have := PreconnectedSpace.constant inferInstance hc (x := 0) (y := 1)
  simp [h0, h1] at this

/-- The empty 2-orbifold carries a hyperbolic structure with nodes. -/
theorem nonempty_hyperbolicStructureWithNodes_empty :
    Nonempty (HyperbolicStructureWithNodes emptyOrbifold2) :=
  ⟨emptyStructure⟩

/-- The components have finite volume for Mathlib's invariant measure on the half-plane. -/
theorem exists_volume_ne_top {A : Orbifold 2 X} (m : A.HyperbolicStructureWithNodes) (i : m.ι) :
    ∃ F : Set ℍ, IsFundamentalDomain (m.group i) F ∧ volume F ≠ ∞ := by
  obtain ⟨F, hF, h⟩ := m.finite_area i
  exact ⟨F, hF, by rwa [← ComplementaryLemmas.lintegral_inv_im_sq]⟩

/-- Finite area: no component of a hyperbolic structure with nodes is `ℍ` itself (`Γ_i ≠ 1`). -/
theorem group_ne_bot {A : Orbifold 2 X} (m : A.HyperbolicStructureWithNodes) (i : m.ι) :
    m.group i ≠ ⊥ := by
  intro h
  obtain ⟨F, hF, hfin⟩ := exists_volume_ne_top m i
  have hae : ∀ᵐ x ∂(volume : Measure ℍ), x ∈ F := hF.ae_covers.mono fun x ⟨g, hg⟩ => by
    have hg1 : (g : PGL(2, ℝ)) = 1 := Subgroup.mem_bot.mp (h ▸ g.2)
    rwa [Subgroup.smul_def, hg1, one_smul] at hg
  have hle : (volume : Measure ℍ) univ ≤ volume F := measure_mono_ae (hae.mono fun x hx _ => hx)
  exact hfin (top_le_iff.mp (volume_univ_upperHalfPlane ▸ hle))

/-- A structure on the empty orbifold has no components. -/
theorem isEmpty_ι (m : HyperbolicStructureWithNodes emptyOrbifold2) : IsEmpty m.ι :=
  ⟨fun i => (m.homeo ⟨i, Quotient.mk _ UpperHalfPlane.I⟩).1.elim⟩

/-- `N(∅)` has at most one point: any two structures on the empty orbifold are isotopic. -/
theorem nodalHyperbolicSpace_empty_subsingleton :
    Subsingleton (nodalHyperbolicSpace emptyOrbifold2) := by
  constructor
  rintro ⟨m₁⟩ ⟨m₂⟩
  have := isEmpty_ι m₁
  have := isEmpty_ι m₂
  exact Quot.sound ⟨id, isIsotopicToId_id _, Equiv.equivOfIsEmpty _ _, fun i => isEmptyElim i,
    fun i => isEmptyElim i⟩

/-- `N(∅)` is nonempty (the class of the empty structure). -/
theorem nodalHyperbolicSpace_empty_nonempty : Nonempty (nodalHyperbolicSpace emptyOrbifold2) :=
  ⟨Quot.mk _ emptyStructure⟩

/-- With `Γ = 1`, the quotient distance on `ℍ/Γ` is the hyperbolic distance of `ℍ`. -/
theorem quotientEDist_bot (z w : ℍ) :
    quotientEDist (fun _ : Unit => (⊥ : Subgroup PGL(2, ℝ))) ⟨(), Quotient.mk _ z⟩
      ⟨(), Quotient.mk _ w⟩ = edist z w := by
  apply le_antisymm
  · exact iInf_le_of_le () (iInf_le_of_le z (iInf_le_of_le w (iInf_le_of_le ⟨rfl, rfl⟩ le_rfl)))
  · refine le_iInf fun i => le_iInf fun z' => le_iInf fun w' => le_iInf fun h => ?_
    cases i
    have key : ∀ a b : ℍ, (Quotient.mk (MulAction.orbitRel (⊥ : Subgroup PGL(2, ℝ)) ℍ) a =
        Quotient.mk _ b) → a = b := fun a b hab => by
      obtain ⟨g, hg⟩ := Quotient.exact hab
      have hg' : g • b = a := hg
      rw [← hg', Subgroup.smul_def, Subgroup.mem_bot.mp g.2, one_smul]
    rw [key _ _ (eq_of_heq (Sigma.mk.inj_iff.mp h.1).2),
      key _ _ (eq_of_heq (Sigma.mk.inj_iff.mp h.2).2)]

/-- Lifts in one `Γ_i`-orbit are at distance zero. -/
theorem quotientEDist_mk_smul {ι : Type*} (Γ : ι → Subgroup PGL(2, ℝ)) (i : ι) (z : ℍ)
    (γ : Γ i) : quotientEDist Γ ⟨i, Quotient.mk _ z⟩ ⟨i, Quotient.mk _ (γ • z)⟩ = 0 := by
  have h : (Quotient.mk (MulAction.orbitRel (Γ i) ℍ) (γ • z)) = Quotient.mk _ z :=
    Quotient.sound ⟨γ, rfl⟩
  rw [h]
  exact nonpos_iff_eq_zero.mp (iInf_le_of_le i (iInf_le_of_le z (iInf_le_of_le z
    (iInf_le_of_le ⟨rfl, rfl⟩ (edist_self z).le))))

/-- Points of different components are at distance `∞`. -/
theorem quotientEDist_of_ne {ι : Type*} (Γ : ι → Subgroup PGL(2, ℝ)) {i j : ι} (hij : i ≠ j)
    (a : Quotient (MulAction.orbitRel (Γ i) ℍ)) (b : Quotient (MulAction.orbitRel (Γ j) ℍ)) :
    quotientEDist Γ ⟨i, a⟩ ⟨j, b⟩ = ∞ :=
  eq_top_iff.mpr (le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun h => by
    have e1 := congrArg Sigma.fst h.1
    have e2 := congrArg Sigma.fst h.2
    exact absurd (e1.symm.trans e2) hij)

/-- With `Γ = 1` every point is thick, for every `ε`. -/
theorem quotientThickPart_bot (ε : ℝ) :
    quotientThickPart (fun _ : Unit => (⊥ : Subgroup PGL(2, ℝ))) ε = univ := by
  refine eq_univ_of_forall fun a i z _ => @Finite.of_subsingleton _ ⟨fun x y => ?_⟩
  exact Subtype.ext (Subtype.ext
    ((Subgroup.mem_bot.mp x.1.2).trans (Subgroup.mem_bot.mp y.1.2).symm))

/-- The thick part shrinks as `ε` grows. -/
theorem quotientThickPart_anti {ι : Type*} (Γ : ι → Subgroup PGL(2, ℝ)) {ε₁ ε₂ : ℝ}
    (h : ε₁ ≤ ε₂) : quotientThickPart Γ ε₂ ⊆ quotientThickPart Γ ε₁ := by
  intro a ha i z hz
  exact @Finite.of_injective _ _ (ha i z hz) _ (Subgroup.inclusion_injective
    (Subgroup.closure_mono fun γ (hγ : dist (γ • z) z < ε₁) => lt_of_lt_of_le hγ h))

/-- Every structure is `ε`-close to itself, `ε ≥ 0` (identity map, constant isotopy). -/
theorem isClose_refl {A : Orbifold 2 X} (m : A.HyperbolicStructureWithNodes) (ε' : ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) : m.IsClose ε' ε m := by
  refine ⟨id, isIsotopicToId_id A, fun a ha => ⟨a, ha, rfl⟩, fun b hb => ⟨b, hb, rfl⟩,
    fun _ _ => ⟨univ, univ_mem, fun a _ a' _ b b' hb hb' => ?_⟩⟩
  obtain rfl : b = a := m.homeo.injective (Subtype.ext hb)
  obtain rfl : b' = a' := m.homeo.injective (Subtype.ext hb')
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) :=
    ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε)
  exact ⟨le_mul_of_one_le_left' h1, le_mul_of_one_le_left' h1⟩

/-- The empty structure is `0`-close to itself. -/
theorem isClose_emptyStructure : emptyStructure.IsClose 1 0 emptyStructure :=
  isClose_refl _ _ le_rfl

/-- `ε`-closeness is monotone in `ε`. -/
theorem isClose_mono {A : Orbifold 2 X} {m₁ m₂ : A.HyperbolicStructureWithNodes} {ε' ε₁ ε₂ : ℝ}
    (h : ε₁ ≤ ε₂) (hc : m₁.IsClose ε' ε₁ m₂) : m₁.IsClose ε' ε₂ m₂ := by
  obtain ⟨φ, hφ, h1, h2, h3⟩ := hc
  have hle : ENNReal.ofReal (Real.exp ε₁) ≤ ENNReal.ofReal (Real.exp ε₂) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)
  refine ⟨φ, hφ, h1, h2, fun a₀ ha₀ => ?_⟩
  obtain ⟨U, hU, h3⟩ := h3 a₀ ha₀
  refine ⟨U, hU, fun a ha a' ha' b b' hb hb' => ?_⟩
  obtain ⟨k1, k2⟩ := h3 a ha a' ha' b b' hb hb'
  exact ⟨k1.trans (by gcongr), k2.trans (by gcongr)⟩

/-- Non-closeness: for `ε < 0` no structure is `ε`-close to `m₁` once every neighbourhood of some
thick point of `m₁` has two thick points at finite positive distance (`d ≤ e^{2ε} d` forces
`d ∈ {0, ∞}`). -/
theorem not_isClose_of_neg {A : Orbifold 2 X} (m₁ m₂ : A.HyperbolicStructureWithNodes)
    {ε' ε : ℝ} (hε : ε < 0) {a₀ : Σ i, Quotient (MulAction.orbitRel (m₁.group i) ℍ)}
    (ha₀ : a₀ ∈ quotientThickPart m₁.group ε')
    (h : ∀ U ∈ 𝓝 a₀, ∃ a ∈ U ∩ quotientThickPart m₁.group ε',
      ∃ a' ∈ U ∩ quotientThickPart m₁.group ε',
        quotientEDist m₁.group a a' ≠ 0 ∧ quotientEDist m₁.group a a' ≠ ∞) :
    ¬ m₁.IsClose ε' ε m₂ := by
  rintro ⟨φ, -, h1, -, h3⟩
  obtain ⟨U, hU, h3⟩ := h3 a₀ ha₀
  obtain ⟨a, ha, a', ha', h0, htop⟩ := h U hU
  obtain ⟨b, -, hb⟩ := h1 a ha.2
  obtain ⟨b', -, hb'⟩ := h1 a' ha'.2
  obtain ⟨k1, k2⟩ := h3 a ha a' ha' b b' hb hb'
  have hq : ENNReal.ofReal (Real.exp ε) < 1 := by
    rw [ENNReal.ofReal_lt_one]; simpa using Real.exp_lt_exp.mpr hε
  have hqq : ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (Real.exp ε) < 1 :=
    calc ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (Real.exp ε)
        ≤ ENNReal.ofReal (Real.exp ε) * 1 := by gcongr
      _ < 1 := by rwa [mul_one]
  have hle : quotientEDist m₁.group a a' ≤
      ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (Real.exp ε) * quotientEDist m₁.group a a' :=
    k2.trans (by rw [mul_assoc]; gcongr)
  have hlt := ENNReal.mul_lt_mul_right h0 htop hqq
  rw [mul_one, mul_comm] at hlt
  exact absurd hle (not_le.mpr hlt)

/-- The topology of `N(O)`: `s` is open iff it contains, around each of its points, the classes
`ε`-close to it for some `ε > 0`. -/
theorem nodalHyperbolicSpace_isOpen_iff (A : Orbifold 2 X) (ε' : ℝ)
    (s : Set (nodalHyperbolicSpace A)) :
    IsOpen[nodalHyperbolicSpace.topology A ε'] s ↔ ∀ a ∈ s, ∃ ε > 0,
      {b | ∃ m₁ m₂, Quot.mk _ m₁ = a ∧ Quot.mk _ m₂ = b ∧ m₁.IsClose ε' ε m₂} ⊆ s := by
  refine forall₂_congr fun a _ => ?_
  refine (Filter.mem_biInf_of_directed (s := Ioi (0 : ℝ)) (f := fun ε => 𝓟 {b | ∃ m₁ m₂,
    Quot.mk _ m₁ = a ∧ Quot.mk _ m₂ = b ∧ m₁.IsClose ε' ε m₂}) ?_ nonempty_Ioi).trans ?_
  · intro x hx y hy
    refine ⟨min x y, mem_Ioi.mpr (lt_min hx hy), ?_, ?_⟩ <;> refine principal_mono.mpr ?_ <;>
      rintro b ⟨m₁, m₂, h1, h2, h3⟩
    · exact ⟨m₁, m₂, h1, h2, isClose_mono (min_le_left x y) h3⟩
    · exact ⟨m₁, m₂, h1, h2, isClose_mono (min_le_right x y) h3⟩
  · simp only [mem_principal, mem_Ioi]

/-- The nodes of a hyperbolic structure form a compact set. -/
theorem isCompact_nodes {A : Orbifold 2 X} (m : A.HyperbolicStructureWithNodes) :
    IsCompact m.nodes :=
  m.isCompact_nodes

/-- The nodes of a hyperbolic structure are curves: they have no interior. -/
theorem interior_nodes_eq_empty {A : Orbifold 2 X} (m : A.HyperbolicStructureWithNodes) :
    interior m.nodes = ∅ :=
  ComplementaryLemmas.Suborbifold.interior_eq_empty m.isSuborbifold_nodes one_lt_two

section Pinching

open ComplementaryLemmas.Pinching

/-- **A short separating arc.** Ideal quadrilaterals in which the arc between two opposite sides is
short enough are `ε`-close to the structure that consists of two ideal triangles and has this arc as
its node. -/
theorem exists_isClose_pinched {ε' ε : ℝ} (hε' : 0 < ε') (hσ : 0 < Real.sinh (ε' / 2))
    (hσ' : Real.sinh (ε' / 2) ≤ 1 / 4) (hε : 0 < ε) : ∃ k₀ > 0, ∀ (k : ℝ) (hk : 0 < k), k ≤ k₀ →
      ∀ (e : Quad k ≃ₜ Region) (he : IsMarking (Real.sinh (ε' / 2)) k e),
        pinched.IsClose ε' ε (unpinched hσ hk hσ' he) :=
  exists_isClose hε' hσ hσ' hε

/-- **Pinching a separating arc.** Structures without nodes converge to the structure that consists
of two ideal triangles, although the node separates the orbifold. -/
theorem exists_tendsto_twoTriangles {ε' : ℝ} (hε' : 0 < ε') (hσ' : Real.sinh (ε' / 2) ≤ 1 / 4) :
    ∃ m : ℕ → Square.orbifold.HyperbolicStructureWithNodes, (∀ n, (m n).nodes = ∅) ∧
      Tendsto (fun n => (Quot.mk _ (m n) : nodalHyperbolicSpace Square.orbifold)) atTop
        (@nhds _ (nodalHyperbolicSpace.topology Square.orbifold ε') (Quot.mk _ pinched)) :=
  exists_tendsto_pinched hε' hσ'

end Pinching

/-- Square orbifold: its two diagonals are vertices, and they cross (`PL(P) = S⁰`). -/
theorem laminationComplex_four :
    ({(0, 2)} : Finset (Fin 4 × Fin 4)) ∈ PolygonOrbifold.laminationComplex 4 ∧
      ({(0, 2), (1, 3)} : Finset (Fin 4 × Fin 4)) ∉ PolygonOrbifold.laminationComplex 4 := by
  constructor
  · show _ ∈ (PolygonOrbifold.laminationComplex 4).faces
    simp only [PolygonOrbifold.laminationComplex]; decide
  · show _ ∉ (PolygonOrbifold.laminationComplex 4).faces
    simp only [PolygonOrbifold.laminationComplex]; decide

/-- Pentagon orbifold: the fan `{(0,2), (0,3)}` is an edge; sides `0` and `4` are adjacent. -/
theorem laminationComplex_five :
    ({(0, 2), (0, 3)} : Finset (Fin 5 × Fin 5)) ∈ PolygonOrbifold.laminationComplex 5 ∧
      ({(0, 4)} : Finset (Fin 5 × Fin 5)) ∉ PolygonOrbifold.laminationComplex 5 := by
  constructor
  · show _ ∈ (PolygonOrbifold.laminationComplex 5).faces
    simp only [PolygonOrbifold.laminationComplex]; decide
  · show _ ∉ (PolygonOrbifold.laminationComplex 5).faces
    simp only [PolygonOrbifold.laminationComplex]; decide

/-- In `(H³ ∪ D_Γ)/Γ`, `[e₀] = [2 e₀]`: the quotient is projective. -/
theorem kleinianQuotient_bot_scale :
    (Quot.mk _ ⟨Pi.single 0 1, single_mem_kleinianCone _ one_ne_zero⟩ :
      kleinianQuotient (⊥ : Subgroup (GL (Fin (3 + 1)) ℝ))) =
      Quot.mk _ ⟨Pi.single 0 2, single_mem_kleinianCone _ two_ne_zero⟩ := by
  refine Quot.sound ⟨1, Subgroup.one_mem _, 1 / 2, by norm_num, ?_⟩
  simp only [Units.val_one, Matrix.one_mulVec]
  ext j
  by_cases hj : j = 0 <;> simp [hj]

/-- The empty orbifold has no Kleinian structure. -/
theorem nonempty_of_kleinianStructure {A : OrbifoldWithBoundary 3 X} (K : KleinianStructure A) :
    Nonempty X :=
  ⟨K.homeo.symm (Quot.mk _ ⟨Pi.single 0 1, single_mem_kleinianCone _ one_ne_zero⟩)⟩

/-- The scalar `2` stabilises the ray through `e₀` without fixing `e₀`: ray stabilisers are
taken up to nonzero scalars. -/
theorem twoScalar_mem_rayStabilizer :
    (⟨twoScalar, Subgroup.mem_top _⟩ : (⊤ : Subgroup 𝔾)) ∈ rayStabilizer ⊤ (Pi.single 0 1) :=
  ⟨2, two_ne_zero, by ext j; by_cases hj : j = 0 <;> simp [twoScalar, hj]⟩

/-- The isotropy law: a Kleinian structure with trivial group is a manifold (every local group
is isomorphic to a trivial ray stabiliser). -/
theorem isManifold_of_group_eq_bot {A : OrbifoldWithBoundary 3 X} (K : KleinianStructure A)
    (h : K.group = ⊥) : A.IsManifold := by
  refine eq_empty_of_forall_notMem fun x hx => hx ?_
  obtain ⟨v, hv⟩ := Quot.exists_rep (K.homeo x)
  have hx' : K.homeo.symm (Quot.mk _ v) = x := by rw [hv, Homeomorph.symm_apply_apply]
  obtain ⟨e⟩ := K.isotropy v
  subst hx'
  have : Subsingleton (rayStabilizer K.group v.1) := ⟨fun a b => by
    have ha := Subgroup.mem_bot.mp (h ▸ (a : K.group).2 : ((a : K.group) : 𝔾) ∈ (⊥ : Subgroup 𝔾))
    have hb := Subgroup.mem_bot.mp (h ▸ (b : K.group).2 : ((b : K.group) : 𝔾) ∈ (⊥ : Subgroup 𝔾))
    exact Subtype.ext (Subtype.ext (ha.trans hb.symm))⟩
  have := e.symm.toEquiv.subsingleton
  exact Subgroup.eq_bot_of_subsingleton _

/-- A Kleinian structure with nodes lives on a nonempty orbifold. -/
theorem nonempty_of_kleinianStructureWithNodes {A : OrbifoldWithBoundary 3 X}
    (K : KleinianStructureWithNodes A) : Nonempty X :=
  let ⟨i⟩ := K.nonempty_ι
  ⟨(K.homeo ⟨i, Quot.mk _ ⟨Pi.single 0 1, single_mem_kleinianCone _ one_ne_zero⟩⟩).1⟩

/-- The nodes are not the whole orbifold. -/
theorem nodes_ne_univ {A : OrbifoldWithBoundary 3 X} (K : KleinianStructureWithNodes A) :
    K.nodes ≠ univ := by
  obtain ⟨i⟩ := K.nonempty_ι
  intro h
  have hx := (K.homeo ⟨i, Quot.mk _ ⟨Pi.single 0 1, single_mem_kleinianCone _ one_ne_zero⟩⟩).2
  exact hx (Set.eq_univ_iff_forall.mp h _)

/-- `N(∅)` for Kleinian structures is empty. -/
theorem nodalKleinianSpace_empty : IsEmpty (nodalKleinianSpace emptyOrbifold3) :=
  ⟨by rintro ⟨K⟩; obtain ⟨x⟩ := nonempty_of_kleinianStructureWithNodes K; exact x.elim⟩

/-- Every Kleinian structure with nodes is `ε`-close to itself, `ε ≥ 0`. -/
theorem kleinian_isClose_refl {A : OrbifoldWithBoundary 3 X} (K : KleinianStructureWithNodes A)
    {ε : ℝ} (hε : 0 ≤ ε) : K.IsClose ε K := by
  refine ⟨id, isIsotopicToId_id A, fun a _ => ⟨a, rfl⟩, fun _ _ => ⟨univ, univ_mem, ?_⟩⟩
  intro a _ a' _ b b' hb hb'
  obtain rfl : b = a := K.homeo.injective (Subtype.ext hb)
  obtain rfl : b' = a' := K.homeo.injective (Subtype.ext hb')
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) :=
    ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε)
  exact ⟨le_mul_of_one_le_left' h1, le_mul_of_one_le_left' h1⟩

/-- The distance `d` of `KleinianStructureWithNodes.IsClose`: the infimum of `d_{H³}` over lifts in
`H³` to one component (`∞` between components). -/
def kleinianEDist {A : OrbifoldWithBoundary 3 X} (K : KleinianStructureWithNodes A)
    (a b : Σ i, kleinianQuotient (K.group i)) : ℝ≥0∞ :=
  ⨅ (i : K.ι) (v : kleinianCone ((K.group i).subgroupOf (isometryGroup 3)))
    (w : kleinianCone ((K.group i).subgroupOf (isometryGroup 3)))
    (_ : v.1 ∈ upperSheet 3 ∧ w.1 ∈ upperSheet 3 ∧ ⟨i, Quot.mk _ v⟩ = a ∧ ⟨i, Quot.mk _ w⟩ = b),
      ENNReal.ofReal (hyperbolicDist v.1 w.1)

/-- The set `T = K_[ε,∞) ∩ H(L_Γ)` of `KleinianStructureWithNodes.IsClose`. -/
def kleinianThickHull {A : OrbifoldWithBoundary 3 X} (K : KleinianStructureWithNodes A) (ε : ℝ) :
    Set (Σ i, kleinianQuotient (K.group i)) :=
  {a | ∃ i v, ⟨i, Quot.mk _ v⟩ = a ∧ v.1 ∈ upperSheet 3 ∧ kleinProjection v.1 ∈
    convexHull ℝ (limitSet ((K.group i).subgroupOf (isometryGroup 3))) ∧ Finite
      (Subgroup.closure {γ : K.group i | hyperbolicDist (((γ : 𝔾) : 𝕄) *ᵥ v.1) v.1 < ε})}

/-- The thick part over the hull shrinks as `ε` grows. -/
theorem kleinianThickHull_anti {A : OrbifoldWithBoundary 3 X} (K : KleinianStructureWithNodes A)
    {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) : kleinianThickHull K ε₂ ⊆ kleinianThickHull K ε₁ := by
  rintro _ ⟨i, v, rfl, h1, h2, h3⟩
  exact ⟨i, v, rfl, h1, h2, @Finite.of_injective _ _ h3 _ (Subgroup.inclusion_injective
    (Subgroup.closure_mono fun γ (hγ : hyperbolicDist _ _ < ε₁) => lt_of_lt_of_le hγ h))⟩

/-- Kleinian `ε`-closeness is monotone in `ε` (the thick part shrinks, the constant grows). -/
theorem kleinian_isClose_mono {A : OrbifoldWithBoundary 3 X}
    {K₁ K₂ : KleinianStructureWithNodes A} {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) (hc : K₁.IsClose ε₁ K₂) :
    K₁.IsClose ε₂ K₂ := by
  obtain ⟨φ, hφ, hT, hd⟩ := hc
  have hle : ENNReal.ofReal (Real.exp ε₁) ≤ ENNReal.ofReal (Real.exp ε₂) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)
  have hsub := kleinianThickHull_anti K₁ h
  refine ⟨φ, hφ, fun a ha => hT a (hsub ha), fun a₀ ha₀ => ?_⟩
  obtain ⟨U, hU, hd⟩ := hd a₀ (hsub ha₀)
  refine ⟨U, hU, fun a ha a' ha' b b' hb hb' => ?_⟩
  obtain ⟨k1, k2⟩ := hd a ⟨ha.1, hsub ha.2⟩ a' ⟨ha'.1, hsub ha'.2⟩ b b' hb hb'
  exact ⟨k1.trans (by gcongr), k2.trans (by gcongr)⟩

/-- Non-closeness: for `ε < 0` no Kleinian structure is `ε`-close to `K₁` once every neighbourhood
of some point of `T` has two points of `T` at finite positive distance (`d ≤ e^{2ε} d` forces `d ∈
{0, ∞}`). Fails if `φ` may send `T` into the nodes `N₂`: then there are no `b, b'` to compare. -/
theorem kleinian_not_isClose_of_neg {A : OrbifoldWithBoundary 3 X}
    (K₁ K₂ : KleinianStructureWithNodes A) {ε : ℝ} (hε : ε < 0)
    {a₀ : Σ i, kleinianQuotient (K₁.group i)} (ha₀ : a₀ ∈ kleinianThickHull K₁ ε)
    (h : ∀ U ∈ 𝓝 a₀, ∃ a ∈ U ∩ kleinianThickHull K₁ ε, ∃ a' ∈ U ∩ kleinianThickHull K₁ ε,
      kleinianEDist K₁ a a' ≠ 0 ∧ kleinianEDist K₁ a a' ≠ ∞) : ¬ K₁.IsClose ε K₂ := by
  rintro ⟨φ, -, hT, hd⟩
  obtain ⟨U, hU, hd⟩ := hd a₀ ha₀
  obtain ⟨a, ha, a', ha', h0, htop⟩ := h U hU
  obtain ⟨b, hb⟩ := hT a ha.2
  obtain ⟨b', hb'⟩ := hT a' ha'.2
  obtain ⟨k1, k2⟩ := hd a ha a' ha' b b' hb hb'
  change kleinianEDist K₂ b b' ≤ _ * kleinianEDist K₁ a a' at k1
  change kleinianEDist K₁ a a' ≤ _ * kleinianEDist K₂ b b' at k2
  have hq : ENNReal.ofReal (Real.exp ε) < 1 := by
    rw [ENNReal.ofReal_lt_one]; simpa using Real.exp_lt_exp.mpr hε
  have hqq : ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (Real.exp ε) < 1 :=
    calc ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (Real.exp ε)
        ≤ ENNReal.ofReal (Real.exp ε) * 1 := by gcongr
      _ < 1 := by rwa [mul_one]
  have hle : kleinianEDist K₁ a a' ≤
      ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (Real.exp ε) * kleinianEDist K₁ a a' :=
    k2.trans (by rw [mul_assoc]; gcongr)
  have hlt := ENNReal.mul_lt_mul_right h0 htop hqq
  rw [mul_one, mul_comm] at hlt
  exact absurd hle (not_le.mpr hlt)

/-- The topology of the Kleinian `N(O)`: `s` is open iff it contains, around each of its points,
the classes `ε`-close to it for some `ε > 0`. -/
theorem nodalKleinianSpace_isOpen_iff (A : OrbifoldWithBoundary 3 X)
    (s : Set (nodalKleinianSpace A)) :
    IsOpen[nodalKleinianSpace.topology A] s ↔ ∀ a ∈ s, ∃ ε > 0,
      {b | ∃ K₁ K₂, Quot.mk _ K₁ = a ∧ Quot.mk _ K₂ = b ∧ K₁.IsClose ε K₂} ⊆ s := by
  refine forall₂_congr fun a _ => ?_
  refine (Filter.mem_biInf_of_directed (s := Ioi (0 : ℝ)) (f := fun ε => 𝓟 {b | ∃ K₁ K₂,
    Quot.mk _ K₁ = a ∧ Quot.mk _ K₂ = b ∧ K₁.IsClose ε K₂}) ?_ nonempty_Ioi).trans ?_
  · intro x hx y hy
    refine ⟨min x y, mem_Ioi.mpr (lt_min hx hy), ?_, ?_⟩ <;> refine principal_mono.mpr ?_ <;>
      rintro b ⟨K₁, K₂, h1, h2, h3⟩
    · exact ⟨K₁, K₂, h1, h2, kleinian_isClose_mono (min_le_left x y) h3⟩
    · exact ⟨K₁, K₂, h1, h2, kleinian_isClose_mono (min_le_right x y) h3⟩
  · simp only [mem_principal, mem_Ioi]

/-- A Kleinian structure as a Kleinian structure with nodes: `N = ∅`, one component. -/
def kleinianToWithNodes {A : OrbifoldWithBoundary 3 X} (K : KleinianStructure A) :
    KleinianStructureWithNodes A where
  ι := Unit
  nonempty_ι := inferInstance
  finite_ι := inferInstance
  nodes := ∅
  isNode x hx := absurd hx (notMem_empty x)
  group _ := K.group
  isometry _ := K.isometry
  discreteTopology _ := K.discreteTopology
  homeo := ((sigmaUnitHomeo _).trans K.homeo.symm).trans
    ((Homeomorph.Set.univ X).symm.trans (Homeomorph.setCongr compl_empty.symm))
  isotropy _ v := K.isotropy v
  horoball x hx := absurd hx (by rw [frontier_empty]; exact notMem_empty x)

/-- Kleinian structures are the Kleinian structures with nodes with `N = ∅` and one group. -/
theorem kleinian_as_nodes {A : OrbifoldWithBoundary 3 X} (K : KleinianStructure A) :
    ∃ K' : KleinianStructureWithNodes A, K'.nodes = ∅ ∧ ∀ i, K'.group i = K.group :=
  ⟨kleinianToWithNodes K, rfl, fun _ => rfl⟩

/-- A clopen node set (interior `N = N`, e.g. a whole 3-dimensional node component): the
horoball law, imposed at frontier points only, asks nothing. -/
def ofIsClopen {A : OrbifoldWithBoundary 3 X} (N : Set X) (hN : IsClopen N)
    (hnode : ∀ x ∈ N, ComplementaryLemmas.OrbifoldNode.IsNode A (connectedComponentIn N x)) (ι : Type)
    [Finite ι] [Nonempty ι] (Γ : ι → Subgroup 𝔾)
    (hiso : ∀ i, ∀ g ∈ Γ i, ∀ x, (g : 𝕄) *ᵥ x ∈ upperSheet 3 ↔ x ∈ upperSheet 3)
    (hdisc : ∀ i, DiscreteTopology (Γ i)) (e : (Σ i, kleinianQuotient (Γ i)) ≃ₜ (Nᶜ : Set X))
    (hstab : ∀ i v, Nonempty (rayStabilizer (Γ i) v.1 ≃* A.isotropyGroup (e ⟨i, Quot.mk _ v⟩).1)) :
    KleinianStructureWithNodes A where
  ι := ι
  nonempty_ι := inferInstance
  finite_ι := inferInstance
  nodes := N
  isNode := hnode
  group := Γ
  isometry := hiso
  discreteTopology := hdisc
  homeo := e
  isotropy := hstab
  horoball x hx := absurd hx (by rw [hN.frontier_eq]; exact notMem_empty x)

/-- The node set of `ofIsClopen` has interior `N`. -/
theorem interior_nodes_ofIsClopen {A : OrbifoldWithBoundary 3 X} (N : Set X) (hN : IsClopen N)
    (hnode : ∀ x ∈ N, ComplementaryLemmas.OrbifoldNode.IsNode A (connectedComponentIn N x))
    (ι : Type) [Finite ι] [Nonempty ι] (Γ : ι → Subgroup 𝔾)
    (hiso : ∀ i, ∀ g ∈ Γ i, ∀ x, (g : 𝕄) *ᵥ x ∈ upperSheet 3 ↔ x ∈ upperSheet 3)
    (hdisc : ∀ i, DiscreteTopology (Γ i)) (e : (Σ i, kleinianQuotient (Γ i)) ≃ₜ (Nᶜ : Set X))
    (hstab : ∀ i v, Nonempty (rayStabilizer (Γ i) v.1 ≃* A.isotropyGroup (e ⟨i, Quot.mk _ v⟩).1)) :
    interior (ofIsClopen (A := A) N hN hnode ι Γ hiso hdisc e hstab).nodes = N :=
  hN.isOpen.interior_eq

/-- Horoballs are not empty. -/
theorem exists_mem_horoball {u : Fin (3 + 1) → ℝ} (hu0 : minkowskiForm u u = 0) (hu : 0 < u 0)
    {h : ℝ} (hh : 0 < h) : ∃ v ∈ upperSheet 3, -minkowskiForm v u < h := by
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = 1 / h := ⟨_, rfl⟩
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = 1 / (4 * s * u 0 ^ 2) := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hs_def]; positivity
  have hr : 0 < r := by rw [hr_def]; positivity
  let v : Fin (3 + 1) → ℝ := ![s * u 0 + r * u 0, s * u 1 - r * u 1, s * u 2 - r * u 2,
    s * u 3 - r * u 3]
  have hq : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = u 0 ^ 2 := by
    rw [minkowskiForm_eq] at hu0; linear_combination hu0
  have h4 : 4 * s * r * u 0 ^ 2 = 1 := by
    have := hs.ne'; have := hu.ne'
    rw [hr_def]; field_simp
  have hvv : minkowskiForm v v = -1 := by
    rw [minkowskiForm_eq, ← h4]
    simp only [v, Matrix.cons_val]
    linear_combination (s - r) ^ 2 * hq
  have hvu : -minkowskiForm v u = 2 * r * u 0 ^ 2 := by
    rw [minkowskiForm_eq]
    simp only [v, Matrix.cons_val]
    linear_combination (-(s - r)) * hq
  refine ⟨v, ⟨hvv, ?_⟩, ?_⟩
  · simp only [v, Matrix.cons_val]
    positivity
  · have e : 2 * r * u 0 ^ 2 = h / 2 := by
      have := hu.ne'; have := hh.ne'
      rw [hr_def, hs_def]; field_simp; ring
    rw [hvu, e]; linarith

/-- Points of the hyperboloid lie in the cone of a group. -/
theorem mem_kleinianCone_of_mem_upperSheet (Γ : Subgroup (isometryGroup 3))
    {v : Fin (3 + 1) → ℝ} (hv : v ∈ upperSheet 3) : v ∈ kleinianCone Γ :=
  Or.inl (by rw [hv.1]; norm_num)

/-- **The union of the nodes is closed.** -/
theorem isClosed_nodes {A : OrbifoldWithBoundary 3 X} (K : KleinianStructureWithNodes A) :
    IsClosed K.nodes := by
  refine frontier_subset_iff_isClosed.1 fun x hx => ?_
  by_contra hxN
  obtain ⟨i, u, γ, -, -, -, -, hu0, hu, hU⟩ := K.horoball x hx
  obtain ⟨h, hh, hH⟩ := hU ∅ (by rw [connectedComponentIn_eq_empty hxN, nhdsSet_empty]; trivial)
  obtain ⟨v, hv, hvu⟩ := exists_mem_horoball hu0 hu hh
  exact hH ⟨v, mem_kleinianCone_of_mem_upperSheet _ hv⟩ hv hvu

/-- The horoball law imposed at every node point (not only at frontier points) forces the node
set to have empty interior: it would exclude the 3-dimensional nodes `P_{2k} × ℝ`. -/
theorem interior_nodes_eq_empty_of_pointwise {A : OrbifoldWithBoundary 3 X}
    (K : KleinianStructureWithNodes A)
    (hpt : ∀ x ∈ K.nodes, ∀ U ∈ 𝓝 x, ∃ i u, ∃ γ ∈ K.group i, γ ≠ 1 ∧
      IsNilpotent ((γ : 𝕄) - 1) ∧ (γ : 𝕄) *ᵥ u = u ∧
      minkowskiForm u u = 0 ∧ 0 < u 0 ∧ ∃ h > (0 : ℝ), ∀ v, v.1 ∈ upperSheet 3 →
        -minkowskiForm v.1 u < h → (K.homeo ⟨i, Quot.mk _ v⟩ : X) ∈ U) :
    interior K.nodes = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨i, u, γ, -, -, -, -, hu0, hu, h, hh, hH⟩ :=
    hpt x (interior_subset hx) _ (isOpen_interior.mem_nhds hx)
  obtain ⟨v, hv, hvu⟩ := exists_mem_horoball hu0 hu hh
  have hin := hH ⟨v, mem_kleinianCone_of_mem_upperSheet _ hv⟩ hv hvu
  exact (K.homeo ⟨i, Quot.mk _ ⟨v, mem_kleinianCone_of_mem_upperSheet _ hv⟩⟩).2
    (interior_subset hin)

/-- Separation of the two laws: under the pointwise law an open node set is empty, while
`ofIsClopen` admits every clopen node set under the frontier law. -/
theorem nodes_eq_empty_of_pointwise_of_isOpen {A : OrbifoldWithBoundary 3 X}
    (K : KleinianStructureWithNodes A) (hN : IsOpen K.nodes)
    (hpt : ∀ x ∈ K.nodes, ∀ U ∈ 𝓝 x, ∃ i u, ∃ γ ∈ K.group i, γ ≠ 1 ∧
      IsNilpotent ((γ : 𝕄) - 1) ∧ (γ : 𝕄) *ᵥ u = u ∧
      minkowskiForm u u = 0 ∧ 0 < u 0 ∧ ∃ h > (0 : ℝ), ∀ v, v.1 ∈ upperSheet 3 →
        -minkowskiForm v.1 u < h → (K.homeo ⟨i, Quot.mk _ v⟩ : X) ∈ U) :
    K.nodes = ∅ := by
  rw [← hN.interior_eq]; exact interior_nodes_eq_empty_of_pointwise K hpt

/-- The horoball field is the per-component law `HoroballLaw` at `f i v = homeo ⟨i, [v]⟩`. -/
theorem horoballLaw {A : OrbifoldWithBoundary 3 X} (K : KleinianStructureWithNodes A) :
    HoroballLaw K.nodes K.group fun i v => (K.homeo ⟨i, Quot.mk _ v⟩ : X) :=
  K.horoball

/-- A genuine cusp node: for the rank-two parabolic group `ℤ²` fixing `e₀ + e₃` and its invariant
cusp map to `T² × ℝ`, the horoball law holds at the NONEMPTY node frontier `T² × {0}` (the whole
torus is one node component), while the pointwise law fails there. -/
theorem cuspNodes_horoballLaw :
    (frontier cuspNodes).Nonempty ∧ (∀ γ ∈ cuspGroup, ∀ v, cuspMap ((γ : 𝕄) *ᵥ v) = cuspMap v) ∧
      HoroballLaw cuspNodes (fun _ : Unit => cuspGroup) (fun _ v => cuspMap v.1) ∧
      ¬ ∀ U ∈ 𝓝 (((0 : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))), (0 : ℝ)), ∃ h > (0 : ℝ),
        ∀ v ∈ upperSheet 3, cuspHeight v < h → cuspMap v ∈ U := by
  refine ⟨⟨((0, 0), 0), by rw [frontier_cuspNodes]; exact ⟨mem_univ _, rfl⟩⟩,
    fun γ hγ v => cuspMap_mulVec hγ v, ?_, not_pointwise_cuspNodes⟩
  intro x hx
  rw [frontier_cuspNodes] at hx
  refine ⟨(), cuspVec, parabolic₁, Subgroup.subset_closure (by simp), ?_, ⟨3, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun g : 𝔾 => (g : 𝕄) 1 0) h
    norm_num [parabolic₁, parabolicMat₁] at this
  · rw [one_eq_fin_four]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [parabolic₁, parabolicMat₁, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i; fin_cases i <;>
      norm_num [parabolic₁, parabolicMat₁, cuspVec, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · simp [minkowskiForm_eq, cuspVec]
  · simp [cuspVec]
  intro U hU
  have hN : cuspNodes ⊆ connectedComponentIn cuspNodes x :=
    (isPreconnected_univ.prod isPreconnected_singleton).subset_connectedComponentIn hx le_rfl
  obtain ⟨W, hWo, hNW, hWU⟩ := mem_nhdsSet_iff_exists.mp (nhdsSet_mono hN hU)
  obtain ⟨a, b, -, hbo, ha, hb0, hab⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hWo hNW
  obtain ⟨ε, hε, hεb⟩ := Metric.isOpen_iff.mp hbo 0 (hb0 rfl)
  refine ⟨ε, hε, fun v hv hlt => hWU (hab ⟨ha (mem_univ _), hεb ?_⟩)⟩
  have := cuspHeight_pos hv
  simp only [cuspMap, Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos this]
  exact hlt

/-- `K` with its components relabelled by `ULift K.ι`. -/
def kleinianULift {A : OrbifoldWithBoundary 3 X} (K : KleinianStructureWithNodes A) :
    KleinianStructureWithNodes A where
  ι := ULift K.ι
  nonempty_ι := let ⟨i⟩ := K.nonempty_ι; ⟨⟨i⟩⟩
  finite_ι := by have := K.finite_ι; exact Finite.of_equiv _ Equiv.ulift.symm
  nodes := K.nodes
  isNode := K.isNode
  group j := K.group j.down
  isometry j := K.isometry j.down
  discreteTopology j := K.discreteTopology j.down
  homeo := (uliftSigmaHomeo fun i => kleinianQuotient (K.group i)).trans K.homeo
  isotropy j v := K.isotropy j.down v
  horoball x hx := by
    obtain ⟨i, u, γ, hγ, h⟩ := K.horoball x hx
    exact ⟨⟨i⟩, u, γ, hγ, h⟩

/-- Relabelling the components does not change the point of `N(O)` (`φ = id`, `g_i = 1`, `σ` the
relabelling); fails for the quotient by equality of structures. -/
theorem nodalKleinianSpace_mk_ulift {A : OrbifoldWithBoundary 3 X}
    (K : KleinianStructureWithNodes A) :
    (Quot.mk _ K : nodalKleinianSpace A) = Quot.mk _ (kleinianULift K) :=
  Quot.sound ⟨id, isIsotopicToId_id A, Equiv.ulift.symm, fun _ => 1,
    fun _ => ⟨fun _ => by simp, fun v => ⟨v, by simp, rfl⟩⟩⟩

section SpacePinching

open ComplementaryLemmas.Pinching

/-- **A node.** The slab carries a Kleinian structure with a node, which separates it into two
quotients by the group of an ideal triangle. -/
theorem exists_node :
    ∃ K : Slab.orbifold.KleinianStructureWithNodes, (frontier K.nodes).Nonempty := by
  refine ⟨spacePinched, nonempty_iff_ne_empty.2 fun h => ?_⟩
  obtain ⟨-, -, -, -, h0, hpos⟩ := cuspTranslation_spec
  obtain ⟨r, hr, hU⟩ := exists_horoball true
    ((isClopen_iff_frontier_eq_empty.2 h).isOpen.mem_nhdsSet.2 subset_rfl)
  obtain ⟨v, hv, hvr⟩ := exists_mem_horoball h0 hpos hr
  exact (spacePinched.homeo ⟨true, Quot.mk _ ⟨v, mem_kleinianCone_of_mem_upperSheet _ hv⟩⟩).2
    (hU ⟨v, mem_kleinianCone_of_mem_upperSheet _ hv⟩ hv hvr)

/-- **A narrow separating strip.** Slabs in which the strip between two opposite mirrors is narrow
enough are close to the structure that has this strip as its node. -/
theorem exists_isClose_spacePinched {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hσ : 0 < Real.sinh (ε₀ / 2))
    (hσ' : Real.sinh (ε₀ / 2) ≤ 1 / 4) : ∃ k₀ > 0, ∀ (k : ℝ) (hk : 0 < k), k ≤ k₀ →
      ∀ (e : Quad k ≃ₜ Region) (he : IsMarking (Real.sinh (ε₀ / 2)) k e), ∀ ε, ε₀ ≤ ε →
        spacePinched.IsClose ε (spaceUnpinched hσ hk hσ' he) :=
  exists_space_isClose hε₀ hσ hσ'

/-- **Pinching a separating strip.** Kleinian structures without nodes converge to one whose node
separates the orbifold. -/
theorem exists_tendsto_twoSlabs :
    ∃ K : ℕ → Slab.orbifold.KleinianStructureWithNodes, (∀ n, (K n).nodes = ∅) ∧
      Tendsto (fun n => (Quot.mk _ (K n) : nodalKleinianSpace Slab.orbifold)) atTop
        (@nhds _ (nodalKleinianSpace.topology Slab.orbifold) (Quot.mk _ spacePinched)) :=
  exists_tendsto_spacePinched

/-- A line of points over the hull in the pinched slab. -/
def middleLine (t : ℝ) : Σ i, kleinianQuotient (spacePinched.group i) :=
  ⟨true, isIdealPolygon_triangle.hullPoint
    (middlePoint (2 + |t|) (le_add_of_nonneg_right (abs_nonneg t)))⟩

/-- The line is continuous. -/
theorem continuous_middleLine : Continuous middleLine := by
  have h : Continuous fun t : ℝ => isIdealPolygon_triangle.quotHomeo.symm
      (middlePoint (2 + |t|) (le_add_of_nonneg_right (abs_nonneg t)),
        (⟨0, by norm_num⟩ : Icc (-1 : ℝ) 1)) :=
    isIdealPolygon_triangle.quotHomeo.symm.continuous.comp (Continuous.prodMk
      ((continuous_planePoint continuous_const (by fun_prop) _).subtype_mk _) continuous_const)
  exact (continuous_sigmaMk (σ := fun _ : Bool => triangle.SpaceOrbits)).comp h

/-- The line lies in the `0`-thick part over the hull. -/
theorem middleLine_mem_kleinianThickHull (t : ℝ) :
    middleLine t ∈ kleinianThickHull spacePinched 0 := by
  have h := (isIdealPolygon_triangle.exists_finite_closure_iff le_rfl (middleLine t)).2
    ⟨true, _, rfl, fun i _ _ => Or.inl (by
      rw [zero_div, Real.sinh_zero]
      exact (middlePoint (2 + |t|) (le_add_of_nonneg_right (abs_nonneg t))).2 i)⟩
  exact h

/-- **Distances matter**: the pinched slab is at distance `ε` from itself for no negative `ε`. -/
theorem isClose_spacePinched_iff {ε : ℝ} : spacePinched.IsClose ε spacePinched ↔ 0 ≤ ε := by
  refine ⟨fun h => not_lt.1 fun hε => ?_, kleinian_isClose_refl _⟩
  have hT := fun t => kleinianThickHull_anti _ hε.le (middleLine_mem_kleinianThickHull t)
  refine kleinian_not_isClose_of_neg spacePinched spacePinched hε (hT 0) (fun U hU => ?_) h
  have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), middleLine t ∈ U :=
    nhdsWithin_le_nhds (continuous_middleLine.continuousAt.preimage_mem_nhds hU)
  obtain ⟨t, ht, ht0⟩ := (h1.and self_mem_nhdsWithin).exists
  have h2 : kleinianEDist spacePinched (middleLine 0) (middleLine t) = edist _ _ :=
    isIdealPolygon_triangle.iInf_hyperbolicDist_eq true _ _
  refine ⟨_, ⟨mem_of_mem_nhds hU, hT 0⟩, _, ⟨ht, hT t⟩, ?_, ?_⟩ <;> rw [h2]
  · refine (edist_pos.2 fun h3 => ht0 ?_).ne'
    have h4 := congrArg UpperHalfPlane.im h3
    simpa [middlePoint] using h4
  · exact edist_ne_top _ _

end SpacePinching

end KleinianNodesSanity
