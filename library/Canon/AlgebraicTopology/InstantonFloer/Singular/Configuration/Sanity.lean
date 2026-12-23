import Canon.AlgebraicTopology.InstantonFloer.Singular.Configuration
import Canon.Lemmas.InstantonFloer.FibreSphere
import Canon.Lemmas.InstantonFloer.ProductTube
import Canon.Lemmas.InstantonFloer.SphereCollar
import Canon.Lemmas.InstantonFloer.TorusBundleSingular
import Canon.Lemmas.InstantonFloer.TransverseSurface
import Canon.Lemmas.InstantonFloer.TwoTori
import Canon.Lemmas.Topology.FiberBundle.PrincipalPullback
import Canon.Lemmas.Topology.TwoPointFibres
import Canon.Lemmas.Manifold3.MappingTorus.Thickening
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Order.MonotoneContinuity

open MeasureTheory Topology MulOpposite
open scoped Manifold

namespace InstantonFloer.Sanity

open InstantonFloer

/-- The clutching is never the identity: the frames over the two sheets of `K_Δ` always differ. -/
theorem clutchingMap_ne_one (z : ℂ) : clutchingMap z ≠ 1 := by
  intro h
  have := congrArg (fun g : SO3 => (g : Matrix (Fin 3) (Fin 3) ℝ) 0 0) h
  norm_num [clutchingMap] at this

/-- The clutching is an involution (`ρ(v) ρ(τ v) = 1`). -/
theorem clutchingMap_mul_self (z : ℂ) : clutchingMap z * clutchingMap z = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clutchingMap] <;>
    nlinarith [Real.cos_sq_add_sin_sq z.arg]

/-- The clutching is not constant: it differs at `z = -1` and `z = 1`. -/
theorem clutchingMap_neg_one_ne : clutchingMap (-1) ≠ clutchingMap 1 := by
  intro h
  have := congrArg (fun g : SO3 => (g : Matrix (Fin 3) (Fin 3) ℝ) 1 1) h
  norm_num [clutchingMap, Complex.arg_neg_one] at this

/-- Off `0` the clutching is the reflection of the plane in the direction of the normal
coordinate: its first column there is `z / |z|`, so it turns once round as `z` does. -/
theorem clutchingMap_apply_eq_div (z : ℂ) (hz : z ≠ 0) :
    (((clutchingMap z : Matrix (Fin 3) (Fin 3) ℝ) 1 1 : ℝ) : ℂ) +
      ((clutchingMap z : Matrix (Fin 3) (Fin 3) ℝ) 2 1 : ℝ) * Complex.I = z / ‖z‖ := by
  rw [eq_div_iff (by simpa using hz)]
  simp [clutchingMap]
  linear_combination Complex.norm_mul_cos_add_sin_mul_I z

/-- At `z = i` the clutching exchanges the two vectors of the plane. -/
theorem clutchingMap_I :
    (clutchingMap Complex.I : Matrix (Fin 3) (Fin 3) ℝ) = !![-1, 0, 0; 0, 0, 1; 0, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [clutchingMap]

/-- The clutching takes values in `O(2)`, the centraliser of the rotation by `π` about `ξ`. -/
theorem clutchingMap_mem_lineStabilizer (z : ℂ) : clutchingMap z ∈ lineStabilizer := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clutchingMap, rotationPi, Matrix.vecMul_diagonal]

/-- The cyclic permutation of axes `e₀ ↦ e₁ ↦ e₂ ↦ e₀`, an element of `SO(3)`. -/
def cyclePerm : SO3 :=
  ⟨!![0, 0, 1; 1, 0, 0; 0, 1, 0], Matrix.mem_specialUnitaryGroup_iff.2
    ⟨Matrix.mem_unitaryGroup_iff.2 (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]),
      by simp [Matrix.det_fin_three]⟩⟩

/-- A rotation moving the axis `ξ` is not in `O(2)`. -/
theorem cyclePerm_not_mem_lineStabilizer : cyclePerm ∉ lineStabilizer := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  intro h
  have := congrArg (fun g : SO3 => (g : Matrix (Fin 3) (Fin 3) ℝ) 1 0) h
  norm_num [cyclePerm, rotationPi, Matrix.vecMul_diagonal, Matrix.diagonal_apply] at this

/-- The product `SO(3)` bundle `B × SO(3)`, `SO(3)` acting by right multiplication. -/
def prodBundle (B : Type) [TopologicalSpace B] : SO3Bundle B :=
  letI : MulAction SO3ᵐᵒᵖ (B × SO3) :=
    { smul := fun k x => (x.1, x.2 * k.unop)
      one_smul := fun _ => Prod.ext rfl (mul_one _)
      mul_smul := fun _ _ _ => Prod.ext rfl (mul_assoc _ _ _).symm }
  { E := B × SO3
    continuousSMul :=
      ⟨continuous_snd.fst.prodMk (continuous_snd.snd.mul (continuous_unop.comp continuous_fst))⟩
    proj := Prod.fst
    proj_smul := fun _ _ => rfl
    exists_trivialization := fun _ =>
      ⟨{ toOpenPartialHomeomorph := (Homeomorph.refl (B × SO3)).toOpenPartialHomeomorph
         baseSet := Set.univ
         open_baseSet := isOpen_univ
         source_eq := by simp
         target_eq := by simp
         proj_toFun := fun _ _ => rfl }, trivial, fun _ _ _ => rfl⟩ }

variable {Y : Type} [TopologicalSpace Y]

/-- The empty double cover of `K = ∅`. -/
def emptyCover : Empty → (∅ : Set Y) := Empty.elim

/-- The product bundle `Y_Δ × SO(3)` as singular bundle data on `(Y, ∅)`. -/
noncomputable def trivialData (Y : Type) [TopologicalSpace Y] : SingularBundleData Y ∅ where
  E := Empty
  cover := emptyCover
  isDoubleCover := ⟨fun x => (Set.notMem_empty _ x.2).elim,
    fun x => (Set.notMem_empty _ x.2).elim⟩
  bundle := prodBundle _
  reduction := ∅
  isOpen_proj_reduction := by simp
  smul_mem_reduction_iff x hx := (Set.notMem_empty _ hx).elim
  locallyTrivial_reduction x hx := (Set.notMem_empty _ hx).elim
  localForm x hx := (Set.notMem_empty _ hx).elim

/-- Degenerate case `K = ∅`: singular bundle data is an ordinary `SO(3)` bundle, and the product
bundle qualifies. -/
theorem nonempty_singularBundleData_empty : Nonempty (SingularBundleData Y ∅) :=
  ⟨trivialData Y⟩

/-- Along `K`, the frames of `P_Δ` over the two sheets of `K_Δ` lie over the same points of
`Y ∖ K` but never agree there: singular bundle data is not pulled back from `Y`. -/
theorem exists_sheetFrames_ne {K : Set Y} (P : SingularBundleData Y K) (x : Y) (hx : x ∈ K) :
    ∃ (φ : ℝ × ℂ → Y) (τ : Bool → (ℝ × ℂ) × SO3 → P.bundle.E), φ 0 = x ∧
      (∀ b q g, (P.bundle.proj (τ b (q, g))).proj = φ q) ∧
      ∀ q g, q.2 ≠ 0 → τ true (q, g) ≠ τ false (q, g) := by
  obtain ⟨φ, -, hφ0, hφ, s, -, -, hs, τ, hτ, hproj, -, -, hcl⟩ := P.localForm x hx
  refine ⟨φ, τ, hφ0, fun b q g => ?_, fun q g hq h => ?_⟩
  · rw [hproj]
    unfold sheetChart
    split_ifs with h
    · simp only [NonHausdorffDouble.proj, Sum.elim_inr, hs]
      exact congrArg φ (Prod.ext rfl h.symm)
    · rfl
  · rw [hcl q g hq] at h
    have h' := congrArg Prod.snd ((hτ true).injective h)
    exact clutchingMap_ne_one q.2 (by simpa using h'.symm)

/-- Every point of `K` has exactly two lifts in `K_Δ`. -/
theorem natCard_cover_fibre {X : Type} [TopologicalSpace X] {L : Set X}
    (P : SingularBundleData X L) (k : L) : Nat.card (P.cover ⁻¹' {k}) = 2 :=
  P.isDoubleCover.2 k

/-- `K_Δ` has a deck involution: a self-homeomorphism over `K` with no fixed point that exchanges
the two sheets, so that any two lifts of a point of `K` are equal or exchanged by it. -/
theorem exists_deck_involution {X : Type} [TopologicalSpace X] {L : Set X}
    (P : SingularBundleData X L) :
    ∃ σ : P.E ≃ₜ P.E, ∀ e, σ e ≠ e ∧ P.cover (σ e) = P.cover e ∧ σ (σ e) = e ∧
      ∀ e', P.cover e' = P.cover e → e' = e ∨ e' = σ e := by
  have hc : ∀ b, (P.cover ⁻¹' {b}).ncard = 2 := fun b =>
    (Nat.card_coe_set_eq _).symm.trans (natCard_cover_fibre P b)
  choose σ hσ using fun e => (Set.existsUnique_ne_of_ncard_preimage_eq_two hc e).exists
  have hσσ : ∀ e, σ (σ e) = e := fun e =>
    Set.eq_of_ne_of_ncard_preimage_eq_two hc (hσ (σ e)).1 (hσ (σ e)).2 (hσ e).1.symm (hσ e).2.symm
  have hcont : Continuous σ :=
    P.isDoubleCover.1.continuous_of_ne_of_comp_eq hc (fun e => (hσ e).1) fun e => (hσ e).2
  refine ⟨⟨⟨σ, σ, hσσ, hσσ⟩, hcont, hcont⟩, fun e => ⟨(hσ e).1, (hσ e).2, hσσ e, fun e' he' => ?_⟩⟩
  by_cases h : e' = e
  · exact Or.inl h
  · exact Or.inr (Set.eq_of_ne_of_ncard_preimage_eq_two hc h he' (hσ e).1 (hσ e).2)

/-- About every point of `K` the change between frames over the two sheets has no continuous
extension across `K`: it changes sign when the normal coordinate crosses `0`, so the bundle on
`Y_Δ` is twisted and is not a bundle on `Y` pulled back. -/
theorem exists_sheetFrames_not_extend {X : Type} [TopologicalSpace X] {L : Set X}
    (P : SingularBundleData X L) (x : X) (hx : x ∈ L) :
    ∃ τ : Bool → (ℝ × ℂ) × SO3 → P.bundle.E, (∀ b, Continuous (τ b)) ∧
      (∀ b q g k, τ b (q, g * k) = op k • τ b (q, g)) ∧
      (∀ q g, q.2 ≠ 0 → P.bundle.proj (τ true (q, g)) = P.bundle.proj (τ false (q, g))) ∧
      ¬ ∃ c : ℝ × ℂ → SO3, Continuous c ∧
        ∀ q g, q.2 ≠ 0 → τ false (q, g) = τ true (q, c q * g) := by
  obtain ⟨φ, -, -, hφ, s, -, -, -, τ, hτ, hproj, heq, -, hcl⟩ := P.localForm x hx
  refine ⟨τ, fun b => (hτ b).continuous, heq, fun q g hq => ?_, ?_⟩
  · simp [hproj, sheetChart, hq]
  · rintro ⟨c, hc, hglue⟩
    have hval : ∀ z : ℂ, z ≠ 0 → c (0, z) = clutchingMap z := fun z hz => by
      have h := congrArg Prod.snd
        ((hτ true).injective ((hglue (0, z) 1 hz).symm.trans (hcl (0, z) 1 hz)))
      simpa using h
    have hd : Continuous fun t : ℝ => (c (0, (t : ℂ)) : Matrix (Fin 3) (Fin 3) ℝ) 1 1 :=
      ((show Continuous fun g : SO3 => (g : Matrix (Fin 3) (Fin 3) ℝ) 1 1 from
        (continuous_apply_apply 1 1).comp continuous_subtype_val).comp
          (hc.comp (continuous_const.prodMk Complex.continuous_ofReal)))
    have hpos : ∀ t : ℝ, 0 < t →
        (c (0, (t : ℂ)) : Matrix (Fin 3) (Fin 3) ℝ) 1 1 = 1 := fun t ht => by
      rw [hval _ (Complex.ofReal_ne_zero.2 ht.ne')]
      simp [clutchingMap, Complex.arg_ofReal_of_nonneg ht.le]
    have hneg : ∀ t : ℝ, t < 0 →
        (c (0, (t : ℂ)) : Matrix (Fin 3) (Fin 3) ℝ) 1 1 = -1 := fun t ht => by
      rw [hval _ (Complex.ofReal_ne_zero.2 ht.ne)]
      simp [clutchingMap, Complex.arg_ofReal_of_neg ht]
    have h1 := tendsto_nhds_unique ((hd.tendsto 0).mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (Filter.eventually_of_mem
        (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))) fun t ht => (hpos t ht).symm))
    have h2 := tendsto_nhds_unique ((hd.tendsto 0).mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (Filter.eventually_of_mem
        (self_mem_nhdsWithin (s := Set.Iio (0 : ℝ))) fun t ht => (hneg t ht).symm))
    exact absurd (h1.symm.trans h2) (by norm_num)

/-- Over each point of `K_Δ` the reduction to `O(2)` has a frame, and the frames of it there
form one coset of `O(2)`. -/
theorem exists_reduction_frame {X : Type} [TopologicalSpace X] {L : Set X}
    (P : SingularBundleData X L) (e : P.E) :
    ∃ y ∈ P.reduction, (P.bundle.proj y).toSum = Sum.inr e ∧
      ∀ k : SO3, op k • y ∈ P.reduction ↔ k ∈ lineStabilizer := by
  obtain ⟨φ, -, hφ0, hφ, s, -, hne, hs, τ, -, hproj, -, hred, -⟩ :=
    P.localForm (P.cover e) (P.cover e).2
  have hlift : ∀ b, P.cover (s b 0) = P.cover e := fun b =>
    Subtype.ext ((hs b 0).trans hφ0)
  have hb : ∃ b, s b 0 = e := by
    by_contra h
    push Not at h
    have hfin : Set.Finite (P.cover ⁻¹' {P.cover e}) :=
      Set.finite_coe_iff.1 (Nat.finite_of_card_ne_zero (by rw [natCard_cover_fibre]; norm_num))
    have hsub : ({s true 0, s false 0, e} : Set P.E) ⊆ P.cover ⁻¹' {P.cover e} := by
      simp [Set.insert_subset_iff, hlift]
    have h3 := Set.ncard_le_ncard hsub hfin
    rw [← Nat.card_coe_set_eq (P.cover ⁻¹' {P.cover e}), natCard_cover_fibre,
      Set.ncard_eq_three.2 ⟨_, _, _, hne 0, h true, h false, rfl⟩] at h3
    omega
  obtain ⟨b, hb⟩ := hb
  have hmem : τ b ((0, 0), 1) ∈ P.reduction := (hred b _ 1).2 (one_mem _)
  refine ⟨_, hmem, ?_, fun k => P.smul_mem_reduction_iff _ hmem k⟩
  rw [hproj]
  simp [sheetChart, hb]

/-- The `O(2)`-reduction is closed in the part of `P_Δ` over its domain: a frame there that does
not belong to it has none of its frames nearby. -/
theorem isClosed_reduction {X : Type} [TopologicalSpace X] {L : Set X}
    (P : SingularBundleData X L) :
    closure P.reduction ∩ P.bundle.proj ⁻¹' (P.bundle.proj '' P.reduction) = P.reduction := by
  refine Set.Subset.antisymm ?_ fun y hy => ⟨subset_closure hy, y, hy, rfl⟩
  rintro y ⟨hy, x, hx, hxy⟩
  obtain ⟨W, hW, τ, hτ, -, -, hrange, hred⟩ := P.locallyTrivial_reduction x hx
  obtain ⟨⟨w, g⟩, rfl⟩ := hrange y (hxy ▸ mem_of_mem_nhds hW)
  by_contra hg
  have hO : IsOpen {q : W × SO3 | q.2 ∉ lineStabilizer} :=
    ((Set.isClosed_centralizer {rotationPi}).preimage continuous_snd).isOpen_compl
  obtain ⟨_, ⟨⟨v, k⟩, hk, rfl⟩, hmem⟩ := mem_closure_iff.1 hy _ (hτ.isOpenMap _ hO)
    ⟨(w, g), mt (hred w g).2 hg, rfl⟩
  exact hk ((hred v k).1 hmem)

/-- Points of `Y_Δ` are determined by their underlying point of `Y ⊕ K_Δ`. -/
theorem nonHausdorffDouble_ext {X E : Type} {S : Set X} {p : E → S}
    {a b : NonHausdorffDouble S p} (h : a.toSum = b.toSum) : a = b := by
  cases a; cases b; cases h; rfl

/-- The knot `K = ℝ × 0 ⊆ ℝ × ℂ`. -/
abbrev lineK : Set (ℝ × ℂ) := {q | q.2 = 0}

/-- The trivial double cover `K_Δ = K × {±}`. -/
def lineCover : lineK × Bool → lineK := Prod.fst

/-- `Y_Δ` for the model. -/
abbrev LineDouble := NonHausdorffDouble lineK lineCover

open Classical in
/-- The chart `ℝ × ℂ → Y_Δ` through the sheet `b` of `K_Δ`. -/
noncomputable def modelChart (b : Bool) (q : ℝ × ℂ) : LineDouble :=
  if h : q.2 = 0 then ⟨.inr (⟨(q.1, 0), rfl⟩, b), fun _ hy => absurd hy Sum.inr_ne_inl⟩
  else ⟨.inl q, fun _ hy => Sum.inl_injective hy ▸ h⟩

theorem modelChart_toSum_of_eq {b : Bool} {q : ℝ × ℂ} (hq : q.2 = 0) :
    (modelChart b q).toSum = .inr (⟨(q.1, 0), rfl⟩, b) := by
  simp [modelChart, hq]

theorem modelChart_toSum_of_ne {b : Bool} {q : ℝ × ℂ} (hq : q.2 ≠ 0) :
    (modelChart b q).toSum = .inl q := by
  simp [modelChart, hq]

theorem modelChart_eq_modelChart {b c : Bool} {q q' : ℝ × ℂ}
    (h : modelChart b q = modelChart c q') : q = q' ∧ (b = c ∨ q.2 ≠ 0) := by
  have h' := congrArg NonHausdorffDouble.toSum h
  by_cases hq : q.2 = 0 <;> by_cases hq' : q'.2 = 0
  · rw [modelChart_toSum_of_eq hq, modelChart_toSum_of_eq hq'] at h'
    simp only [Sum.inr.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h'
    exact ⟨Prod.ext h'.1.1 (hq.trans hq'.symm), Or.inl h'.2⟩
  · rw [modelChart_toSum_of_eq hq, modelChart_toSum_of_ne hq'] at h'
    exact (Sum.inr_ne_inl h').elim
  · rw [modelChart_toSum_of_ne hq, modelChart_toSum_of_eq hq'] at h'
    exact (Sum.inl_ne_inr h').elim
  · rw [modelChart_toSum_of_ne hq, modelChart_toSum_of_ne hq'] at h'
    exact ⟨Sum.inl_injective h', Or.inr hq⟩

theorem modelChart_injective (b : Bool) : Function.Injective (modelChart b) :=
  fun _ _ h => (modelChart_eq_modelChart h).1

theorem modelChart_of_ne {b c : Bool} {q : ℝ × ℂ} (hq : q.2 ≠ 0) :
    modelChart b q = modelChart c q :=
  nonHausdorffDouble_ext <| by rw [modelChart_toSum_of_ne hq, modelChart_toSum_of_ne hq]

theorem isClosed_lineK : IsClosed lineK := isClosed_eq continuous_snd continuous_const

theorem continuous_modelChart (b : Bool) : Continuous (modelChart b) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨U, V, hU, hV, hpV, rfl⟩
  have hA : IsOpen {q : ℝ × ℂ | ((⟨(q.1, 0), rfl⟩ : lineK), b) ∈ V} :=
    hV.preimage ((Continuous.subtype_mk (continuous_fst.prodMk continuous_const) _).prodMk
      continuous_const)
  suffices h : modelChart b ⁻¹' {y | Sum.elim (· ∈ U) (· ∈ V) y.toSum} =
      (U ∩ lineKᶜ) ∪ (U ∩ {q : ℝ × ℂ | ((⟨(q.1, 0), rfl⟩ : lineK), b) ∈ V}) from
    h ▸ (hU.inter isClosed_lineK.isOpen_compl).union (hU.inter hA)
  ext q
  by_cases hq : q.2 = 0
  · have hqU : ((⟨(q.1, 0), rfl⟩ : lineK), b) ∈ V → q ∈ U := fun h => by
      have : (⟨(q.1, 0), rfl⟩ : lineK) ∈ Subtype.val ⁻¹' U := hpV ▸ ⟨_, h, rfl⟩
      simpa [← hq] using this
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, modelChart_toSum_of_eq hq, Sum.elim_inr,
      Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, hq, not_true_eq_false, and_false,
      false_or]
    exact ⟨fun h => ⟨hqU h, h⟩, And.right⟩
  · simp only [Set.mem_preimage, Set.mem_ofPred_eq, modelChart_toSum_of_ne hq, Sum.elim_inl,
      Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, hq, not_false_eq_true, and_true]
    exact ⟨Or.inl, fun h => h.elim id And.left⟩

theorem isOpenMap_modelChart (b : Bool) : IsOpenMap (modelChart b) := by
  intro O hO
  refine TopologicalSpace.isOpen_generateFrom_of_mem
    ⟨O, {e : lineK × Bool | e.2 = b ∧ (e.1 : ℝ × ℂ) ∈ O}, hO, ?_, ?_, ?_⟩
  · have : {e : lineK × Bool | e.2 = b ∧ (e.1 : ℝ × ℂ) ∈ O} =
        (fun e : lineK × Bool => ((e.1 : ℝ × ℂ), e.2)) ⁻¹' (O ×ˢ {b}) := by
      ext e; simp [and_comm]
    rw [this]
    exact (hO.prod (isOpen_discrete _)).preimage
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · ext k
    exact ⟨fun ⟨e, he, hek⟩ => hek ▸ he.2, fun hk => ⟨(k, b), ⟨rfl, hk⟩, rfl⟩⟩
  · ext y
    constructor
    · rintro ⟨q, hqO, rfl⟩
      by_cases hq : q.2 = 0
      · simp only [Set.mem_ofPred_eq, modelChart_toSum_of_eq hq, Sum.elim_inr, true_and]
        convert hqO using 1
        exact Prod.ext rfl hq.symm
      · simpa only [Set.mem_ofPred_eq, modelChart_toSum_of_ne hq, Sum.elim_inl] using hqO
    · rcases y with ⟨z | ⟨k, c⟩, hz⟩ <;> intro hy
      · have hz' : z.2 ≠ 0 := hz z rfl
        exact ⟨z, hy, nonHausdorffDouble_ext (modelChart_toSum_of_ne hz')⟩
      · obtain ⟨rfl, hk⟩ := hy
        refine ⟨k, hk, nonHausdorffDouble_ext ?_⟩
        rw [modelChart_toSum_of_eq k.2]
        exact congrArg (fun k' => Sum.inr (k', _)) (Subtype.ext (Prod.ext rfl k.2.symm))

theorem isOpenEmbedding_modelChart (b : Bool) : IsOpenEmbedding (modelChart b) :=
  .of_continuous_injective_isOpenMap (continuous_modelChart b) (modelChart_injective b)
    (isOpenMap_modelChart b)

theorem exists_mem_range_modelChart (y : LineDouble) : ∃ b, y ∈ Set.range (modelChart b) := by
  rcases y with ⟨z | ⟨k, c⟩, hz⟩
  · exact ⟨true, z, nonHausdorffDouble_ext (modelChart_toSum_of_ne (hz z rfl))⟩
  · refine ⟨c, k, nonHausdorffDouble_ext ?_⟩
    rw [modelChart_toSum_of_eq k.2]
    exact congrArg (fun k' => Sum.inr (k', c)) (Subtype.ext (Prod.ext rfl k.2.symm))

/-- The frame twist: `1` over the sheet `true`, `ρ(s₁)` over the sheet `false`. -/
noncomputable def modelTwist : Bool → ℂ → SO3
  | true, _ => 1
  | false, z => clutchingMap z

theorem modelTwist_mem (b : Bool) (z : ℂ) : modelTwist b z ∈ lineStabilizer := by
  cases b
  exacts [clutchingMap_mem_lineStabilizer z, one_mem _]

/-- The total space of the model `P_Δ`: a point of `Y_Δ` and a frame. -/
@[ext] structure ModelP where
  /-- The base point. -/
  pt : LineDouble
  /-- The frame. -/
  fr : SO3

/-- The frames of `P_Δ` over the two sheet charts; off `K` they differ by `ρ(s₁)`. -/
noncomputable def modelFrame (b : Bool) (qg : (ℝ × ℂ) × SO3) : ModelP :=
  ⟨modelChart b qg.1, modelTwist b qg.1.2 * qg.2⟩

/-- `P_Δ` is glued from the two frames: the finest topology making both continuous. -/
noncomputable instance : TopologicalSpace ModelP :=
  .coinduced (modelFrame true) inferInstance ⊔ .coinduced (modelFrame false) inferInstance

instance : MulAction SO3ᵐᵒᵖ ModelP where
  smul k x := ⟨x.pt, x.fr * k.unop⟩
  one_smul _ := ModelP.ext rfl (mul_one _)
  mul_smul _ _ _ := ModelP.ext rfl (mul_assoc _ _ _).symm

theorem smul_modelFrame (b : Bool) (k : SO3) (qg : (ℝ × ℂ) × SO3) :
    op k • modelFrame b qg = modelFrame b (qg.1, qg.2 * k) :=
  ModelP.ext rfl (mul_assoc _ _ _)

theorem modelFrame_injective (b : Bool) : Function.Injective (modelFrame b) := by
  intro x y h
  have h1 := modelChart_injective b (congrArg ModelP.pt h)
  have h2 := congrArg ModelP.fr h
  simp only [modelFrame, h1] at h2
  exact Prod.ext h1 (mul_left_cancel h2)

/-- The change of frame `(q, h) ↦ (q, ρ(q₂) h)`. -/
noncomputable def clutchShift (qh : (ℝ × ℂ) × SO3) : (ℝ × ℂ) × SO3 :=
  (qh.1, clutchingMap qh.1.2 * qh.2)

theorem preimage_modelFrame_image {b c : Bool} (hbc : b ≠ c) (U : Set ((ℝ × ℂ) × SO3)) :
    modelFrame c ⁻¹' (modelFrame b '' U) = {qh | qh.1.2 ≠ 0} ∩ clutchShift ⁻¹' U := by
  ext ⟨q, h⟩
  constructor
  · rintro ⟨⟨q', g⟩, hU, heq⟩
    obtain ⟨rfl, hq⟩ := modelChart_eq_modelChart (congrArg ModelP.pt heq)
    have hq : q'.2 ≠ 0 := hq.resolve_left hbc
    have hfr := congrArg ModelP.fr heq
    refine ⟨hq, ?_⟩
    show clutchShift (q', h) ∈ U
    convert hU using 1
    refine Prod.ext rfl ?_
    change clutchingMap q'.2 * h = g
    cases b <;> cases c <;> simp only [ne_eq, not_true_eq_false] at hbc
    · change clutchingMap q'.2 * g = 1 * h at hfr
      rw [one_mul] at hfr
      rw [← hfr, ← mul_assoc, clutchingMap_mul_self, one_mul]
    · change 1 * g = clutchingMap q'.2 * h at hfr
      rw [one_mul] at hfr
      exact hfr.symm
  · rintro ⟨hq, hU⟩
    refine ⟨_, hU, ModelP.ext (modelChart_of_ne hq) ?_⟩
    simp only [modelFrame, clutchShift]
    cases b <;> cases c <;> simp only [ne_eq, not_true_eq_false] at hbc <;>
      simp [modelTwist, ← mul_assoc, clutchingMap_mul_self]

theorem isOpen_modelP_iff {s : Set ModelP} :
    IsOpen s ↔ IsOpen (modelFrame true ⁻¹' s) ∧ IsOpen (modelFrame false ⁻¹' s) :=
  isOpen_sup

theorem continuousOn_clutchShift : ContinuousOn clutchShift {qh | qh.1.2 ≠ 0} :=
  continuousOn_fst.prodMk ((continuousOn_clutchingMap.comp
    (continuous_snd.comp continuous_fst).continuousOn fun _ h => h).mul continuousOn_snd)

theorem isOpenEmbedding_modelFrame (b : Bool) : IsOpenEmbedding (modelFrame b) := by
  refine .of_continuous_injective_isOpenMap ?_ (modelFrame_injective b) fun U hU => ?_
  · refine continuous_iff_coinduced_le.2 ?_
    cases b
    exacts [le_sup_right, le_sup_left]
  · have hsame : modelFrame b ⁻¹' (modelFrame b '' U) = U :=
      (modelFrame_injective b).preimage_image U
    have hother := preimage_modelFrame_image (b := b) (c := !b) (by cases b <;> simp) U
    have ho : IsOpen (modelFrame (!b) ⁻¹' (modelFrame b '' U)) := hother ▸
      continuousOn_clutchShift.isOpen_inter_preimage
        (isOpen_ne_fun (continuous_snd.comp continuous_fst) continuous_const) hU
    rw [isOpen_modelP_iff]
    cases b
    · exact ⟨ho, by rw [hsame]; exact hU⟩
    · exact ⟨by rw [hsame]; exact hU, ho⟩

theorem exists_modelFrame (x : ModelP) : ∃ b q g, modelFrame b (q, g) = x := by
  obtain ⟨b, q, hq⟩ := exists_mem_range_modelChart x.pt
  exact ⟨b, q, (modelTwist b q.2)⁻¹ * x.fr, ModelP.ext hq (mul_inv_cancel_left _ _)⟩

/-- The frame of the model over the open set `range ψ_b ⊆ Y_Δ`. -/
noncomputable def rangeFrame (b : Bool) : Set.range (modelChart b) × SO3 → ModelP :=
  modelFrame b ∘ ((isOpenEmbedding_modelChart b).toIsEmbedding.toHomeomorph.symm.prodCongr
    (Homeomorph.refl SO3))

theorem rangeFrame_spec (b : Bool) :
    IsOpenEmbedding (rangeFrame b) ∧ (∀ w g, (rangeFrame b (w, g)).pt = w) ∧
      (∀ w g k, rangeFrame b (w, g * k) = op k • rangeFrame b (w, g)) ∧
      (∀ y : ModelP, y.pt ∈ Set.range (modelChart b) → y ∈ Set.range (rangeFrame b)) ∧
      ∀ w g, (rangeFrame b (w, g)).fr ∈ lineStabilizer ↔ g ∈ lineStabilizer := by
  set e := (isOpenEmbedding_modelChart b).toIsEmbedding.toHomeomorph
  refine ⟨(isOpenEmbedding_modelFrame b).comp
    (e.symm.prodCongr (Homeomorph.refl SO3)).isOpenEmbedding, fun w g => ?_,
    fun w g k => (smul_modelFrame b k (e.symm w, g)).symm, fun y ⟨q, hq⟩ => ?_,
    fun w g => ?_⟩
  · change modelChart b (e.symm w) = w
    conv_rhs => rw [← e.apply_symm_apply w]
    rfl
  · have : e.symm ⟨y.pt, q, hq⟩ = q := by
      rw [Homeomorph.symm_apply_eq]; exact Subtype.ext hq.symm
    refine ⟨(⟨y.pt, q, hq⟩, (modelTwist b q.2)⁻¹ * y.fr), ModelP.ext ?_ ?_⟩
    · change modelChart b (e.symm ⟨y.pt, q, hq⟩) = y.pt
      rw [this, hq]
    · change modelTwist b (e.symm ⟨y.pt, q, hq⟩).2 * ((modelTwist b q.2)⁻¹ * y.fr) = y.fr
      rw [this, mul_inv_cancel_left]
  · exact Subgroup.mul_mem_cancel_left _ (modelTwist_mem b _)

theorem mem_range_modelFrame {b : Bool} {x : ModelP} :
    x ∈ Set.range (modelFrame b) ↔ x.pt ∈ Set.range (modelChart b) := by
  refine ⟨fun ⟨qg, hqg⟩ => ⟨qg.1, congrArg ModelP.pt hqg⟩, fun ⟨q, hq⟩ => ?_⟩
  exact ⟨(q, (modelTwist b q.2)⁻¹ * x.fr), ModelP.ext hq (mul_inv_cancel_left _ _)⟩

/-- The trivialization of the model `P_Δ` over the sheet chart `range ψ_b ⊆ Y_Δ`: the inverse of
the frame `modelFrame b`, followed by `ψ_b × id`. -/
noncomputable def modelTrivialization (b : Bool) : Bundle.Trivialization SO3 ModelP.pt where
  toOpenPartialHomeomorph :=
    ((isOpenEmbedding_modelFrame b).toOpenPartialHomeomorph _).symm.trans
      (((isOpenEmbedding_modelChart b).prodMap IsOpenEmbedding.id).toOpenPartialHomeomorph _)
  baseSet := Set.range (modelChart b)
  open_baseSet := (isOpenEmbedding_modelChart b).isOpen_range
  source_eq := by
    ext x
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target,
      IsOpenEmbedding.toOpenPartialHomeomorph_source, Set.preimage_univ, Set.inter_univ,
      Set.mem_preimage]
    exact mem_range_modelFrame
  target_eq := by
    ext x
    simp [Set.range_prodMap]
  proj_toFun x hx := by
    obtain ⟨qg, rfl⟩ : x ∈ Set.range (modelFrame b) := by simpa using hx.1
    change modelChart b ((IsOpenEmbedding.toOpenPartialHomeomorph (modelFrame b)
      (isOpenEmbedding_modelFrame b)).symm (modelFrame b qg)).1 = _
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    rfl

theorem modelTrivialization_modelFrame (b : Bool) (qg : (ℝ × ℂ) × SO3) :
    modelTrivialization b (modelFrame b qg) = (modelChart b qg.1, qg.2) := by
  change Prod.map (modelChart b) id ((IsOpenEmbedding.toOpenPartialHomeomorph (modelFrame b)
    (isOpenEmbedding_modelFrame b)).symm (modelFrame b qg)) = _
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  rfl

/-- The model `P_Δ` as an `SO(3)` bundle over `Y_Δ`. -/
noncomputable def modelBundle : SO3Bundle LineDouble where
  E := ModelP
  continuousSMul := by
    refine ⟨continuous_iff_continuousAt.2 fun ⟨k, x⟩ => ?_⟩
    obtain ⟨b, q, g, rfl⟩ := exists_modelFrame x
    have hΦ : IsOpenEmbedding (Prod.map id (modelFrame b) : SO3ᵐᵒᵖ × _ → SO3ᵐᵒᵖ × ModelP) :=
      IsOpenEmbedding.id.prodMap (isOpenEmbedding_modelFrame b)
    refine (hΦ.continuousAt_iff (x := (k, (q, g)))).1 ?_
    have : ((fun x : SO3ᵐᵒᵖ × ModelP => x.1 • x.2) ∘ Prod.map id (modelFrame b)) =
        fun y : SO3ᵐᵒᵖ × ((ℝ × ℂ) × SO3) => modelFrame b (y.2.1, y.2.2 * y.1.unop) := by
      funext y; exact smul_modelFrame b y.1.unop y.2
    rw [this]
    exact ((isOpenEmbedding_modelFrame b).continuous.comp
      (continuous_snd.fst.prodMk
        (continuous_snd.snd.mul (continuous_unop.comp continuous_fst)))).continuousAt
  proj := ModelP.pt
  proj_smul _ _ := rfl
  exists_trivialization y := by
    obtain ⟨b, hb⟩ := exists_mem_range_modelChart y
    refine ⟨modelTrivialization b, hb, fun x hx g => ?_⟩
    rw [(modelTrivialization b).source_eq] at hx
    obtain ⟨qg, rfl⟩ := mem_range_modelFrame.2 hx
    rw [smul_modelFrame, modelTrivialization_modelFrame, modelTrivialization_modelFrame]

/-- The translated sheet `t ↦ (t + x₁, 0)` of `K_Δ`. -/
def lineSheet (x : ℝ × ℂ) (b : Bool) (t : ℝ) : lineK × Bool := (⟨(t + x.1, 0), rfl⟩, b)

theorem translate_mem_iff {x : ℝ × ℂ} (hx : x ∈ lineK) (q : ℝ × ℂ) :
    q + x ∈ lineK ↔ q.2 = 0 := by
  simp only [Set.mem_ofPred_eq, Prod.snd_add] at hx ⊢
  rw [hx, add_zero]

theorem sheetChart_translate {x : ℝ × ℂ} (hx : x ∈ lineK) (b : Bool) (q : ℝ × ℂ) :
    sheetChart lineCover (· + x) (translate_mem_iff hx) (lineSheet x b) q =
      modelChart b (q + x) := by
  have hx' : x.2 = 0 := hx
  refine nonHausdorffDouble_ext ?_
  by_cases hq : q.2 = 0
  · have hqx : (q + x).2 = 0 := by simp [hq, hx']
    rw [modelChart_toSum_of_eq hqx]
    simp [sheetChart, hq, lineSheet]
  · have hqx : (q + x).2 ≠ 0 := by simpa [hx'] using hq
    rw [modelChart_toSum_of_ne hqx]
    simp [sheetChart, hq]

/-- Singular bundle data on `(ℝ × ℂ, ℝ × 0)`: the two-chart glued model, `K_Δ = K × {±}`, the
frames over the two sheets glued off `K` by `ρ(s₁)`. -/
noncomputable def modelData : SingularBundleData (ℝ × ℂ) lineK where
  E := lineK × Bool
  cover := lineCover
  isDoubleCover := by
    have h : ∀ k, IsEvenlyCovered lineCover k Bool := fun k =>
      ⟨inferInstance, Set.univ, trivial, isOpen_univ, isOpen_univ,
        (Homeomorph.Set.univ _).trans
          ((Homeomorph.Set.univ lineK).symm.prodCongr (Homeomorph.refl Bool)), fun _ => rfl⟩
    refine ⟨fun k => (h k).to_isEvenlyCovered_preimage, fun k => ?_⟩
    rw [← Nat.card_congr (h k).fiberHomeomorph.toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_bool]
  bundle := modelBundle
  reduction := {x | x.fr ∈ lineStabilizer}
  isOpen_proj_reduction := by
    convert isOpen_univ
    exact Set.eq_univ_of_forall fun y =>
      ⟨⟨y, 1⟩, show (1 : SO3) ∈ lineStabilizer from one_mem _, rfl⟩
  smul_mem_reduction_iff x hx k :=
    show x.fr * k ∈ lineStabilizer ↔ _ from Subgroup.mul_mem_cancel_left _ hx
  locallyTrivial_reduction x _ := by
    obtain ⟨b, hb⟩ := exists_mem_range_modelChart x.pt
    obtain ⟨h1, h2, h3, h4, h5⟩ := rangeFrame_spec b
    exact ⟨_, (isOpenEmbedding_modelChart b).isOpen_range.mem_nhds hb, rangeFrame b, h1, h2, h3,
      h4, h5⟩
  localForm x hx := by
    have hx' : x.2 = 0 := hx
    refine ⟨(· + x), (Homeomorph.addRight x).isOpenEmbedding, zero_add x, translate_mem_iff hx,
      lineSheet x, fun b => ?_, fun t => by simp [lineSheet], fun b t => ?_,
      fun b qg => modelFrame b (qg.1 + x, qg.2), fun b => ?_, fun b q g => ?_,
      fun b q g k => (smul_modelFrame b k (q + x, g)).symm, fun b q g => ?_, fun q g hq => ?_⟩
    · exact (Continuous.subtype_mk ((continuous_id.add continuous_const).prodMk
        continuous_const) _).prodMk continuous_const
    · exact Prod.ext rfl (by simp [lineCover, lineSheet, hx'])
    · exact (isOpenEmbedding_modelFrame b).comp
        ((Homeomorph.addRight x).prodCongr (Homeomorph.refl SO3)).isOpenEmbedding
    · exact (sheetChart_translate hx b q).symm
    · exact Subgroup.mul_mem_cancel_left _ (modelTwist_mem b _)
    · have hqx : (q + x).2 = q.2 := by simp [hx']
      refine ModelP.ext (modelChart_of_ne (hqx ▸ hq)) ?_
      simp [modelFrame, modelTwist, hqx]

/-- The local form is satisfiable for `K ≠ ∅`: the two-chart glued model on `(ℝ × ℂ, ℝ × 0)` is
singular bundle data. -/
theorem nonempty_singularBundleData_line :
    Nonempty (SingularBundleData (ℝ × ℂ) {q | q.2 = 0}) :=
  ⟨modelData⟩

section Hausdorff

variable {E : Type} [TopologicalSpace E] {K : Set Y} {N : TubularNbhd K} {p : E → K}

/-- The bundle of singular bundle data, pulled back to the Hausdorff doubled space, is odd on the
fibre spheres of every closed tubular neighbourhood of the link. -/
theorem isOddOnFibreSpheres_pullback (P : SingularBundleData Y K) :
    HausdorffDouble.IsOddOnFibreSpheres (P.bundle.pullback
      ⟨HausdorffDouble.collapse N P.cover, HausdorffDouble.continuous_collapse⟩) :=
  ⟨P.isDoubleCover, fun x h => P.not_exists_section_fibreSphere x
    ((P.bundle.pullback_exists_section_iff _ ⟨_, continuous_subtype_val⟩).1 h)⟩

/-- The fibre spheres of a closed tubular neighbourhood and a double cover are two-spheres. -/
theorem nonempty_homeomorph_fibreSphere [T2Space Y] (hp : IsDoubleCover p) (x : K) :
    Nonempty (HausdorffDouble.fibreSphere (N := N) (p := p) x ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  HausdorffDouble.nonempty_homeomorph_fibreSphere hp x

/-- A bundle can only be odd on fibre spheres that are two-spheres. -/
theorem nonempty_homeomorph_of_isOddOnFibreSpheres [T2Space Y] {Q : SO3Bundle (HausdorffDouble N p)}
    (h : HausdorffDouble.IsOddOnFibreSpheres Q) (x : K) :
    Nonempty (HausdorffDouble.fibreSphere (N := N) (p := p) x ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  nonempty_homeomorph_fibreSphere h.1 x

/-- Degenerate case `K = ∅`: there are no fibre spheres, so every bundle qualifies. -/
theorem isOddOnFibreSpheres_of_isEmpty [IsEmpty K] (Q : SO3Bundle (HausdorffDouble N p)) :
    HausdorffDouble.IsOddOnFibreSpheres Q :=
  ⟨⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩, fun x => isEmptyElim x⟩

/-- The product bundle `Y_Δ^h × SO(3)` is not odd on the fibre spheres when `K ≠ ∅`. -/
theorem not_isOddOnFibreSpheres_prod (x : K) :
    ¬ HausdorffDouble.IsOddOnFibreSpheres (prodBundle (HausdorffDouble N p)) :=
  fun h => h.2 x
    ⟨fun y => (y.1, 1), continuous_subtype_val.prodMk continuous_const, fun _ => rfl⟩

omit [TopologicalSpace E] in
/-- The fibre sphere `S²_x` lies in the sphere bundle `D = π⁻¹(ν)`. -/
theorem fibreSphere_subset_sphereBundle (x : K) :
    HausdorffDouble.fibreSphere (N := N) (p := p) x ⊆ HausdorffDouble.sphereBundle := by
  rintro _ ⟨n, -, rfl⟩
  exact n.1.2.2

omit [TopologicalSpace E] in
/-- For a surjective `p` (e.g. a double cover), `S²_x` lies over exactly the retraction fibre
`r⁻¹(x) ⊆ ν`: the fibre sphere is neither empty nor spread beyond `r⁻¹(x)`. -/
theorem proj_image_fibreSphere (hp : Function.Surjective p) (x : K) :
    HausdorffDouble.proj '' HausdorffDouble.fibreSphere (N := N) (p := p) x =
      {y | ∃ h : y ∈ N.carrier, N.retract ⟨y, h⟩ = x} := by
  ext y
  constructor
  · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    exact ⟨n.1.2.2, n.2.symm.trans hn⟩
  · rintro ⟨h, hr⟩
    obtain ⟨e, he⟩ := hp x
    exact ⟨_, ⟨⟨(e, ⟨y, h⟩), he.trans hr.symm⟩, he, rfl⟩, rfl⟩

open Classical in
/-- The sheet of `K_Δ` carrying a point of `Y_Δ^h` over `int ν`, `none` elsewhere. -/
noncomputable def sheetOf : HausdorffDouble N p → Option E :=
  Quot.lift (Sum.elim (fun n => if (n.1.2 : Y) ∈ interior N.carrier then some n.1.1 else none)
    fun _ => none) <| by
    rintro (n | x) (m | y) h <;> simp only [HausdorffDouble.Rel] at h
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [if_neg (h ▸ y.2)]

omit [TopologicalSpace E] in
/-- Both lifts of `x` are present in `S²_x`: over a point `y ∈ int ν` of the retraction fibre,
the points on two distinct sheets `e ≠ e'` over `x` are distinct points of `fibreSphere x`. -/
theorem mk_ne_mk_mem_fibreSphere {x : K} {e e' : E} (hee' : e ≠ e') (he : p e = x)
    (he' : p e' = x) (y : N.carrier) (hy : (y : Y) ∈ interior N.carrier)
    (hyx : N.retract y = x) :
    Quot.mk _ (.inl ⟨(e, y), he.trans hyx.symm⟩) ∈ HausdorffDouble.fibreSphere (N := N) x ∧
      Quot.mk _ (.inl ⟨(e', y), he'.trans hyx.symm⟩) ∈ HausdorffDouble.fibreSphere (N := N) x ∧
      (Quot.mk _ (.inl ⟨(e, y), he.trans hyx.symm⟩) : HausdorffDouble N p) ≠
        Quot.mk _ (.inl ⟨(e', y), he'.trans hyx.symm⟩) := by
  refine ⟨⟨_, he, rfl⟩, ⟨_, he', rfl⟩, fun h => hee' ?_⟩
  have := congrArg sheetOf h
  simpa [sheetOf, hy] using this

end Hausdorff

/-- Degenerate case: the product bundle on `(Y, ∅)` satisfies no non-integral condition. -/
theorem not_nonIntegralCondition_trivialData : ¬ NonIntegralCondition (trivialData Y) := by
  rintro ⟨S, F, ⟨-, -, -, c, -, -, hcK⟩, h⟩
  have hF : F = ∅ := Finset.eq_empty_of_forall_notMem fun f hf => by
    have : (f, (0 : ℝ)) ∈ c ⁻¹' (∅ : Set Y) := hcK ▸ ⟨hf, trivial⟩
    exact this
  rcases h with ⟨-, hodd⟩ | hodd
  ·
    suffices hS : {c : ConnectedComponents S | ¬ ∃ σ : ConnectedComponents.mk ⁻¹' {c} →
        (trivialData Y).bundle.E, Continuous σ ∧
          ∀ x, ((trivialData Y).bundle.proj (σ x)).proj = (x.1 : Y)} = ∅ by
      rw [hS, Set.ncard_empty] at hodd
      exact Nat.not_odd_zero hodd
    refine Set.eq_empty_of_forall_notMem fun c hc => hc ⟨fun x =>
      (NonHausdorffDouble.ofSection (fun b => (Set.notMem_empty _ b.2).elim) (x.1 : Y), 1),
      ?_, fun x => ?_⟩
    · exact ((NonHausdorffDouble.continuous_ofSection isClosed_empty
        (continuous_of_discreteTopology) fun b => (Set.notMem_empty _ b.2).elim).comp
          (continuous_subtype_val.comp continuous_subtype_val)).prodMk continuous_const
    · simp [trivialData, prodBundle, NonHausdorffDouble.ofSection, NonHausdorffDouble.proj]
  · simp [hF] at hodd

/-- Euclidean 3-space. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere in `ℝ³` is a closed oriented bicollared surface missing `K = ∅`, so the
surfaces of Definition 3.1 exist (and, by the previous lemma, the product bundle has no
non-integral one). -/
theorem isTransverseSurface_sphere :
    IsTransverseSurface (∅ : Set R3) (Metric.sphere 0 1) ∅ := by
  have : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨isCompact_sphere 0 1, nonempty_rOrientation_sphere, fun x => ?_,
    fun q => Real.exp q.2 • (q.1 : R3), ?_,
    fun x => by simp, by simp⟩
  · refine ⟨(stereographic' 2 (-x)).symm, (stereographic' 2 (-x)).symm.isOpenEmbedding
      (by simp), stereographic' 2 (-x) x, (stereographic' 2 (-x)).left_inv ?_⟩
    simpa using ne_neg_of_mem_unit_sphere ℝ x
  · have h := isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
      ((homeomorphUnitSphereProd R3).symm.isOpenEmbedding.comp
        ((Homeomorph.refl _).prodCongr Real.expOrderIso.toHomeomorph).isOpenEmbedding)
    have hc : (fun q : Metric.sphere (0 : R3) 1 × ℝ => Real.exp q.2 • (q.1 : R3)) =
        Subtype.val ∘ (homeomorphUnitSphereProd R3).symm ∘
          ((Homeomorph.refl _).prodCongr Real.expOrderIso.toHomeomorph) := by
      funext q
      simp [homeomorphUnitSphereProd_symm_apply_coe, Real.coe_expOrderIso_apply]
    rw [hc]
    exact h

/-- The points that are singled out on a transverse surface are those where it meets `K`. -/
theorem isTransverseSurface_mem_iff : ∀ (Y : Type) [TopologicalSpace Y] (K S : Set Y)
    (F : Finset S), IsTransverseSurface K S F → ∀ x : S, x ∈ F ↔ (x : Y) ∈ K :=
  fun _ _ _ _ _ h => h.mem_iff

/-- The zero section of `Klein bottle × ℝ` is compact, locally a plane and bicollared, but it is
not orientable, so it is no surface of Definition 3.1. -/
theorem not_isTransverseSurface_klein :
    ¬ IsTransverseSurface (∅ : Set (Manifold.KleinSurface × ℝ)) {y | y.2 = 0} ∅ := by
  intro h
  let e : Manifold.KleinSurface ≃ₜ {y : Manifold.KleinSurface × ℝ | y.2 = 0} :=
    { toFun := fun w => ⟨(w, 0), rfl⟩
      invFun := fun y => y.1.1
      left_inv := fun _ => rfl
      right_inv := fun y => Subtype.ext (Prod.ext rfl y.2.symm)
      continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _
      continuous_invFun := continuous_fst.comp continuous_subtype_val }
  have hν := nonempty_rOrientation_of_homeomorph e h.2.1
  refine Manifold.KleinSurface.not_isOrientable
    (Manifold.isOrientableB_iff_nonempty_rOrientation.2 ?_)
  rwa [Manifold.KleinSurface.finrank_model]

/-- The plane `{0} × ℂ` meets `ℝ × 0` once and transversely and has a collar, but it is not
compact, so it is no closed surface. -/
theorem not_isTransverseSurface_openPlane :
    ¬ IsTransverseSurface lineK {q : ℝ × ℂ | q.1 = 0} {⟨0, rfl⟩} := by
  intro h
  have hu : Prod.snd '' {q : ℝ × ℂ | q.1 = 0} = Set.univ :=
    Set.eq_univ_of_forall fun z => ⟨(0, z), rfl, rfl⟩
  exact noncompact_univ ℂ (hu ▸ h.1.image continuous_snd)

/-- The zero section of `S² × ℂ` is no transverse surface: in a four-manifold no collar of a surface
is open, as removing the surface does not separate its neighbourhoods into two sides. -/
theorem not_isTransverseSurface_codimTwo :
    ¬ IsTransverseSurface (∅ : Set (Metric.sphere (0 : R3) 1 × ℂ)) {y | y.2 = 0} ∅ := by
  rintro ⟨-, -, -, c, hc, hc0, -⟩
  have hS : PreconnectedSpace (Metric.sphere (0 : R3) 1) :=
    Subtype.preconnectedSpace <| isPreconnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1
  obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma
    (isCompact_univ (X := Metric.sphere (0 : R3) 1)) (isCompact_singleton (x := (0 : ℂ)))
    hc.isOpen_range fun y hy => ⟨(⟨y, hy.2⟩, 0), hc0 _⟩
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
  let W : Set (Metric.sphere (0 : R3) 1 × ℂ) :=
    (fun q : _ × ℝ × ℝ => (q.1, q.2.1 * Complex.exp (q.2.2 * Complex.I))) ''
      (Set.univ ×ˢ Set.Ioo 0 ε ×ˢ Set.univ)
  have hW : IsPreconnected W := (isPreconnected_univ.prod
    (isPreconnected_Ioo.prod isPreconnected_univ)).image _ (by fun_prop)
  have hmem {y : Metric.sphere (0 : R3) 1 × ℂ} (h : ‖y.2‖ < ε) (hy : y.2 ≠ 0) : y ∈ W :=
    ⟨(y.1, ‖y.2‖, y.2.arg), ⟨trivial, ⟨norm_pos_iff.2 hy, h⟩, trivial⟩,
      Prod.ext rfl (Complex.norm_mul_exp_arg_mul_I _)⟩
  have hne {q : {y : Metric.sphere (0 : R3) 1 × ℂ | y.2 = 0} × ℝ} (h : q.2 ≠ 0) :
      (c q).2 ≠ 0 := fun e =>
    h (congrArg Prod.snd (hc.injective (hc0 ⟨c q, e⟩))).symm
  have hsub : W ⊆ c '' {q | 0 < q.2} ∪ c '' {q | q.2 < 0} := by
    rintro _ ⟨⟨p, r, θ⟩, ⟨-, ⟨hr, hrε⟩, -⟩, rfl⟩
    obtain ⟨q, hq⟩ := huv (⟨hu trivial, hb (by simpa [abs_of_pos hr] using hrε)⟩ :
      (p, (r : ℂ) * Complex.exp (θ * Complex.I)) ∈ u ×ˢ v)
    rcases lt_trichotomy q.2 0 with h | h | h
    · exact .inr ⟨q, h, hq⟩
    · have h2 : c q = q.1 := by rw [← hc0, ← h]
      have h3 := (congrArg Prod.snd hq).symm.trans ((congrArg Prod.snd h2).trans q.1.2)
      simp [hr.ne'] at h3
    · exact .inl ⟨q, h, hq⟩
  have hdisj : Disjoint (c '' {q | 0 < q.2}) (c '' {q | q.2 < 0}) :=
    (Set.disjoint_image_iff hc.injective).2 <| Set.disjoint_left.2 fun q (h : 0 < q.2) h' =>
      h.not_gt h'
  let p : {y : Metric.sphere (0 : R3) 1 × ℂ | y.2 = 0} :=
    ⟨(⟨EuclideanSpace.single 0 1, by simp⟩, 0), rfl⟩
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ‖(c (p, t)).2‖ < ε := by
    have hcont : Continuous fun t : ℝ => ‖(c (p, t)).2‖ := by
      have := hc.continuous
      fun_prop
    refine hcont.continuousAt.eventually_lt continuousAt_const ?_
    rw [hc0]
    simpa [p] using hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  have hside {t : ℝ} (ht : |t| < δ) (ht0 : t ≠ 0) : c (p, t) ∈ W :=
    hmem (hball (by simpa using ht)) (hne ht0)
  have hpos := hside (t := δ / 2) (by rw [abs_of_pos] <;> linarith) (by positivity)
  have hneg := hside (t := -(δ / 2)) (by rw [abs_neg, abs_of_pos] <;> linarith)
    (neg_ne_zero.2 (by positivity))
  rcases hW.subset_or_subset (hc.isOpenMap _ (isOpen_lt continuous_const continuous_snd))
    (hc.isOpenMap _ (isOpen_lt continuous_snd continuous_const)) hdisj hsub with h | h
  · obtain ⟨q, hq, e⟩ := h hneg
    rw [hc.injective e] at hq
    exact absurd hq (by simpa using (half_pos hδ).le)
  · obtain ⟨q, hq, e⟩ := h hpos
    rw [hc.injective e] at hq
    exact absurd hq (by simpa using (half_pos hδ).le)

/-- The tangent line to the unit sphere at `(1, 0, 0)`. -/
def tangentLine : Set R3 := {y | y 0 = 1 ∧ y 2 = 0}

/-- The point of tangency. -/
noncomputable def tangencyPoint : Metric.sphere (0 : R3) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- A sphere touched by a line at one point is not transverse to it: a collar would carry part of
the line to the inside of the sphere. -/
theorem not_isTransverseSurface_tangent :
    ¬ IsTransverseSurface tangentLine (Metric.sphere (0 : R3) 1) {tangencyPoint} := by
  rintro ⟨-, -, -, c, hc, hc0, hK⟩
  have hline : ∀ t : ℝ, c (tangencyPoint, t) ∈ tangentLine := fun t => by
    have : (tangencyPoint, t) ∈ c ⁻¹' tangentLine := by rw [hK]; simp
    exact this
  have hne : ∀ (q : Metric.sphere (0 : R3) 1) (t : ℝ), t ≠ 0 → ‖c (q, t)‖ ≠ 1 := by
    intro q t ht h
    have hq := hc.injective (hc0 ⟨c (q, t), by simpa using h⟩)
    exact ht (congrArg Prod.snd hq).symm
  have hge : ∀ t, 1 ≤ ‖c (tangencyPoint, t)‖ := fun t => by
    have := PiLp.norm_apply_le (c (tangencyPoint, t)) 0
    rwa [(hline t).1, norm_one] at this
  have hrank : 1 < Module.rank ℝ R3 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have : ConnectedSpace (Metric.sphere (0 : R3) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere hrank 0 zero_le_one)
  have hout : ∀ s : Set ℝ, IsPreconnected s → (0 : ℝ) ∉ s →
      ∀ (q : Metric.sphere (0 : R3) 1) (t : ℝ), t ∈ s → 1 ≤ ‖c (q, t)‖ := by
    intro s hs h0 q t ht
    by_contra hlt
    have h1 : (1 : ℝ) ∈ (fun p => ‖c p‖) '' (Set.univ ×ˢ s) :=
      (isPreconnected_univ.prod hs).intermediate_value (a := (q, t)) (b := (tangencyPoint, t))
        ⟨trivial, ht⟩ ⟨trivial, ht⟩ (hc.continuous.norm).continuousOn ⟨(not_le.1 hlt).le, hge t⟩
    obtain ⟨⟨q', t'⟩, ⟨-, ht'⟩, h'⟩ := h1
    exact hne q' t' (fun h => h0 (h ▸ ht')) h'
  have hall : ∀ p, 1 ≤ ‖c p‖ := by
    rintro ⟨q, t⟩
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact hout (Set.Iio 0) isPreconnected_Iio (lt_irrefl (0 : ℝ)) q t ht
    · rw [hc0]
      simp
    · exact hout (Set.Ioi 0) isPreconnected_Ioi (lt_irrefl (0 : ℝ)) q t ht
  have hp : ∀ᶠ d in 𝓝 (0 : ℝ), (1 - d) • (tangencyPoint : R3) ∈ Set.range c := by
    refine (Continuous.tendsto ?_ 0).eventually (hc.isOpen_range.mem_nhds ?_)
    · fun_prop
    · exact ⟨(tangencyPoint, 0), by simp [hc0]⟩
  have hsmall : ∀ᶠ d in 𝓝 (0 : ℝ), d < 1 := eventually_lt_nhds one_pos
  obtain ⟨d, ⟨⟨p, hp⟩, hd1⟩, hd⟩ := (((hp.and hsmall).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have hd' : (0 : ℝ) < d := hd
  have := hall p
  rw [hp, norm_smul, mem_sphere_zero_iff_norm.1 tangencyPoint.2,
    Real.norm_of_nonneg (by linarith)] at this
  linarith

/-- The unit sphere `S²` in `ℝ³`. -/
abbrev S2 := Metric.sphere (0 : R3) 1

/-- The slice `{0} × S² ⊆ ℝ × S²` is homeomorphic to `S²`. -/
def sliceHomeomorph : {q : ℝ × S2 | q.1 = 0} ≃ₜ S2 where
  toFun s := s.1.2
  invFun w := ⟨(0, w), rfl⟩
  left_inv s := Subtype.ext (Prod.ext s.2.symm rfl)
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _

/-- Case (b) of Definition 3.1 occurs: for `K = ℝ × {v} ⊆ ℝ × S²`, the sphere `Σ = {0} × S²`
meets `K` once, transversely (`F = {(0, v)}`, collar `((0, w), t) ↦ (t, w)`), so it is a
non-integral surface for every singular bundle data on `(ℝ × S², K)`. -/
theorem isNonIntegralSurface_slice (v : S2) (P : SingularBundleData (ℝ × S2) {q | q.2 = v}) :
    IsNonIntegralSurface P {q | q.1 = 0} := by
  have : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨{⟨(0, v), rfl⟩}, ⟨?_,
    nonempty_rOrientation_of_homeomorph sliceHomeomorph nonempty_rOrientation_sphere, fun x => ?_,
    fun p => (p.2, p.1.1.2), ?_, fun x => ?_, ?_⟩,
    Or.inr (by simp)⟩
  · have hS : {q : ℝ × S2 | q.1 = 0} = {0} ×ˢ Set.univ := by ext; simp
    rw [hS]
    exact isCompact_singleton.prod isCompact_univ
  · set w := sliceHomeomorph x
    refine ⟨sliceHomeomorph.symm ∘ (stereographic' 2 (-w)).symm,
      sliceHomeomorph.symm.isOpenEmbedding.comp ((stereographic' 2 (-w)).symm.isOpenEmbedding
        (by simp)), stereographic' 2 (-w) w, ?_⟩
    rw [Function.comp_apply, (stereographic' 2 (-w)).left_inv
      (by simpa using ne_neg_of_mem_unit_sphere ℝ w), Homeomorph.symm_apply_apply]
  · exact ((sliceHomeomorph.prodCongr (Homeomorph.refl ℝ)).trans
      (Homeomorph.prodComm _ _)).isOpenEmbedding
  · exact Prod.ext x.2.symm rfl
  · ext ⟨s, t⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Finset.coe_singleton,
      Set.mem_singleton_iff, Set.mem_univ, and_true]
    exact ⟨fun h => Subtype.ext (Prod.ext s.2 h), fun h => h ▸ rfl⟩

/-- A surface that meets `K` in two points is not non-integral, whatever the bundle. -/
theorem not_isNonIntegralSurface_of_ncard_eq_two {X : Type} [TopologicalSpace X] {L S : Set X}
    (P : SingularBundleData X L) (h : (S ∩ L).ncard = 2) : ¬ IsNonIntegralSurface P S := by
  rintro ⟨F, ⟨-, -, -, c, -, hc0, hcK⟩, hF⟩
  have hmem : ∀ x : S, (x : X) ∈ L ↔ x ∈ F := fun x => by
    have := Set.ext_iff.1 hcK (x, 0)
    simpa [hc0] using this
  have hinter : S ∩ L = Subtype.val '' (F : Set S) := Set.ext fun y =>
    ⟨fun hy => ⟨⟨y, hy.1⟩, (hmem ⟨y, hy.1⟩).1 hy.2, rfl⟩,
      fun ⟨x, hx, hxy⟩ => hxy ▸ ⟨x.2, (hmem x).2 hx⟩⟩
  rw [hinter, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset] at h
  rcases hF with ⟨rfl, -⟩ | hodd
  · simp at h
  · rw [h] at hodd
    exact absurd hodd (by decide)

/-- The sphere about the origin meets the line of the local model twice, transversely, and is no
non-integral surface for it. -/
theorem lineSphere_transverse_not_nonIntegral :
    (∃ F, IsTransverseSurface lineK lineSphere F ∧ F.card = 2) ∧
      ¬ IsNonIntegralSurface modelData lineSphere := by
  obtain ⟨h1, h2, h3, F, c, hF, hc, hc0, hcK⟩ := lineSphere_spec
  refine ⟨⟨F, ⟨h1, h2, h3, c, hc, hc0, hcK⟩, hF⟩,
    not_isNonIntegralSurface_of_ncard_eq_two _ ?_⟩
  have hinter : lineSphere ∩ lineK = Subtype.val '' (F : Set lineSphere) := by
    have hmem : ∀ x : lineSphere, (x : ℝ × ℂ) ∈ lineK ↔ x ∈ F := fun x => by
      have := Set.ext_iff.1 hcK (x, 0)
      simpa [hc0] using this
    exact Set.ext fun y => ⟨fun hy => ⟨⟨y, hy.1⟩, (hmem ⟨y, hy.1⟩).1 hy.2, rfl⟩,
      fun ⟨x, hx, hxy⟩ => hxy ▸ ⟨x.2, (hmem x).2 hx⟩⟩
  rw [hinter, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset, hF]

/-- Case (a) of Definition 3.1 occurs on a closed three-manifold: for the empty link in the flat
three-torus and the flat `SO(3)` bundle whose holonomies along the three coordinate circles are
the rotations by `π` about the three axes, the coordinate two-torus `{q | q 2 = 0}` misses the
link and the bundle has no section over it, so it is a non-integral surface. -/
theorem isNonIntegralSurface_torus :
    IsNonIntegralSurface TorusBundle.singularData {q : Manifold.FlatTorus 3 | q 2 = 0} :=
  TorusBundle.isNonIntegralSurface_singularData

/-- The coordinate two-torus `{q | q 0 = 0}` of the flat three-torus is a closed bicollared
surface missing the empty link, like the two-torus `{q | q 2 = 0}`. -/
theorem isTransverseSurface_torus :
    IsTransverseSurface (∅ : Set (Manifold.FlatTorus 3)) {q | q 0 = 0} ∅ :=
  TorusSlice.isTransverseSurface 0 0 (r := 1 / 2) (by norm_num) le_rfl ∅ ∅ fun y s _ _ => by simp

/-- Two tori side by side form one transverse surface: it need not be connected. -/
theorem isTransverseSurface_twoTori :
    IsTransverseSurface
      (∅ : Set (ℝ × ((Fin 2 → AddCircle (1 : ℝ)) ⊕ (Fin 2 → AddCircle (1 : ℝ))))) {q | q.1 = 0} ∅ :=
  TorusSlice.isTransverseSurface_sum.1

/-- Case (a) of Definition 3.1 decides: over the two-torus `{q | q 0 = 0}`, a closed bicollared
surface missing the link as well, the same bundle has a section (the holonomy along the circle
that the surface does not contain is not seen), so this surface is not non-integral. -/
theorem not_isNonIntegralSurface_torus :
    ¬ IsNonIntegralSurface TorusBundle.singularData {q : Manifold.FlatTorus 3 | q 0 = 0} :=
  TorusBundle.not_isNonIntegralSurface_singularData

/-- The non-integral condition holds for singular bundle data with the empty link on a closed
three-manifold: the flat bundle over the three-torus above.  The product bundle with the empty
link satisfies no such condition (`not_nonIntegralCondition_trivialData`). -/
theorem nonIntegralCondition_torus : NonIntegralCondition TorusBundle.singularData :=
  ⟨_, isNonIntegralSurface_torus⟩

/-- A connection pulled back from `Y` (no `dt` part) is in temporal gauge. -/
theorem isTemporalGauge_pullback {EY HY M : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
    [TopologicalSpace HY] (I : ModelWithCorners ℝ EY HY) [TopologicalSpace M] [ChartedSpace HY M]
    {𝔤 : M → Type} [∀ y, NormedAddCommGroup (𝔤 y)] [∀ y, NormedSpace ℝ (𝔤 y)]
    (B : ∀ y : M, TangentSpace I y →L[ℝ] 𝔤 y) :
    IsTemporalGauge I (fun _ y => (B y).comp (ContinuousLinearMap.snd ℝ ℝ _)) :=
  fun _ y => by simp

/-- `A = t dt` on `ℝ × ℝ` is not in temporal gauge, although its `dt`-part vanishes at `t = 0`. -/
theorem not_isTemporalGauge_t_dt :
    ¬ IsTemporalGauge 𝓘(ℝ, ℝ) (𝔤 := fun _ => ℝ)
      (fun t (y : ℝ) => t • ContinuousLinearMap.fst ℝ ℝ (TangentSpace 𝓘(ℝ, ℝ) y)) := by
  intro h
  have := h 1 0
  simp at this

/-- Characterisation: temporal gauge means `A(s ∂_t + v) = A(v)`, i.e. `A = B` with `c = 0`. -/
theorem isTemporalGauge_iff {EY HY M : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
    [TopologicalSpace HY] (I : ModelWithCorners ℝ EY HY) [TopologicalSpace M] [ChartedSpace HY M]
    {𝔤 : M → Type} [∀ y, NormedAddCommGroup (𝔤 y)] [∀ y, NormedSpace ℝ (𝔤 y)]
    (A : ℝ → ∀ y : M, ℝ × TangentSpace I y →L[ℝ] 𝔤 y) :
    IsTemporalGauge I A ↔ ∀ t y s v, A t y (s, v) = A t y (0, v) := by
  refine ⟨fun h t y s v => ?_, fun h t y => (h t y 1 0).trans (A t y).map_zero⟩
  have : ((s, v) : ℝ × TangentSpace I y) = s • ((1 : ℝ), (0 : TangentSpace I y)) + (0, v) := by
    ext <;> simp
  rw [this, map_add, map_smul, h t y, smul_zero, zero_add]

/-! ### The rotation by `π` about `ξ` and its centraliser -/

/-- The rotation by `π` about `ξ = ℝe₀` fixes the vector `e₀`. -/
theorem rotationPi_mulVec_axis :
    (rotationPi : Matrix (Fin 3) (Fin 3) ℝ).mulVec ![1, 0, 0] = ![1, 0, 0] := by
  ext i
  fin_cases i <;> simp [rotationPi, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The rotation by `π` about `ξ` is minus the identity on the plane `⟨e₁, e₂⟩` orthogonal to
`ξ`. -/
theorem rotationPi_mulVec_plane (a b : ℝ) :
    (rotationPi : Matrix (Fin 3) (Fin 3) ℝ).mulVec ![0, a, b] = ![0, -a, -b] := by
  ext i
  fin_cases i <;> simp [rotationPi, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The rotation by `π` is an involution. -/
theorem rotationPi_mul_self : rotationPi * rotationPi = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotationPi]

/-- The rotation by `π` is not the identity: its trace is `1 + 2 cos π = -1`. -/
theorem trace_rotationPi : Matrix.trace (rotationPi : Matrix (Fin 3) (Fin 3) ℝ) = -1 := by
  simp [rotationPi, Matrix.trace, Fin.sum_univ_three]

/-- The clutching at `z = 1` is the rotation by `π` about the axis `e₁`, another half-turn: it
is conjugate to `rotationPi` by the cyclic permutation of the axes, and is not `rotationPi`. -/
theorem clutchingMap_one_eq_conj :
    clutchingMap 1 = cyclePerm * rotationPi * cyclePerm⁻¹ ∧ clutchingMap 1 ≠ rotationPi := by
  constructor
  · rw [eq_mul_inv_iff_mul_eq]
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [clutchingMap, cyclePerm, rotationPi, Matrix.vecMul_diagonal]
  · intro h
    have := congrArg (fun g : SO3 => (g : Matrix (Fin 3) (Fin 3) ℝ) 0 0) h
    norm_num [clutchingMap, rotationPi] at this

/-- The rotation by `π` about `ξ` lies in `O(2)`, and so does every element that fixes or
reverses `e₀` and preserves the plane `⟨e₁, e₂⟩`: here the rotation by `π` about `e₂`. -/
theorem rotationPi_mem_lineStabilizer :
    rotationPi ∈ lineStabilizer ∧ cyclePerm * rotationPi * cyclePerm⁻¹ ∈ lineStabilizer := by
  refine ⟨Subgroup.mem_centralizer_singleton_iff.2 rfl, ?_⟩
  rw [← clutchingMap_one_eq_conj.1]
  exact clutchingMap_mem_lineStabilizer 1

/-! ### The group `SO(3)` -/

/-- A matrix lies in `SO(3)` exactly when it is orthogonal of determinant one. -/
theorem mem_SO3_iff (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A ∈ SO3 ↔ A * A.transpose = 1 ∧ A.det = 1 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]

/-- The rotation by the angle `θ` about the axis `e₀` lies in `SO(3)`. -/
theorem rotation_mem_SO3 (θ : ℝ) :
    !![1, 0, 0; 0, Real.cos θ, -Real.sin θ; 0, Real.sin θ, Real.cos θ] ∈ SO3 := by
  rw [mem_SO3_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [Real.cos_sq_add_sin_sq θ]
  · simp [Matrix.det_fin_three]
    nlinarith [Real.cos_sq_add_sin_sq θ]

/-- Minus the identity is orthogonal of determinant `-1`: it is not in `SO(3)`. -/
theorem neg_one_not_mem_SO3 : (-1 : Matrix (Fin 3) (Fin 3) ℝ) ∉ SO3 := by
  rw [mem_SO3_iff]
  rintro ⟨-, h⟩
  norm_num [Matrix.det_neg] at h

/-- The reflection in the plane `⟨e₁, e₂⟩` is not in `SO(3)`. -/
theorem reflection_not_mem_SO3 :
    (Matrix.diagonal ![-1, 1, 1] : Matrix (Fin 3) (Fin 3) ℝ) ∉ SO3 := by
  rw [mem_SO3_iff]
  rintro ⟨-, h⟩
  simp [Matrix.det_diagonal, Fin.prod_univ_three] at h
  norm_num at h

/-- A matrix of determinant one that is not orthogonal is not in `SO(3)`. -/
theorem shear_not_mem_SO3 : (!![1, 1, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) ∉ SO3 := by
  rw [mem_SO3_iff]
  rintro ⟨h, -⟩
  have := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_three] at this

/-- The elements of `SO(3)` preserve the scalar product of `ℝ³`. -/
theorem SO3_dotProduct (g : SO3) (v w : Fin 3 → ℝ) :
    (g : Matrix (Fin 3) (Fin 3) ℝ).mulVec v ⬝ᵥ (g : Matrix (Fin 3) (Fin 3) ℝ).mulVec w =
      v ⬝ᵥ w := by
  have h := ((mem_SO3_iff _).1 g.2).1
  have h' : (g : Matrix (Fin 3) (Fin 3) ℝ).transpose * g = 1 := mul_eq_one_comm.1 h
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, h', Matrix.vecMul_one]

/-- The inverse of an element of `SO(3)` is its transpose. -/
theorem SO3_inv (g : SO3) :
    ((g⁻¹ : SO3) : Matrix (Fin 3) (Fin 3) ℝ) = (g : Matrix (Fin 3) (Fin 3) ℝ).transpose :=
  rfl

/-- Euler's theorem: every element of `SO(3)` fixes a nonzero vector, its axis. -/
theorem SO3_exists_axis (g : SO3) :
    ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ (g : Matrix (Fin 3) (Fin 3) ℝ).mulVec v = v := by
  obtain ⟨h, hd⟩ := (mem_SO3_iff _).1 g.2
  set A : Matrix (Fin 3) (Fin 3) ℝ := (g : Matrix (Fin 3) (Fin 3) ℝ) with hA
  have h0 : (A - 1).det = 0 := by
    have e : A - 1 = A * (-(A - 1)).transpose := by
      rw [Matrix.transpose_neg, Matrix.transpose_sub, Matrix.transpose_one, neg_sub, mul_sub,
        mul_one, h]
    have h1 : (A - 1).det = -(A - 1).det := by
      conv_lhs => rw [e, Matrix.det_mul, hd, one_mul, Matrix.det_transpose, Matrix.det_neg]
      norm_num
    linarith
  obtain ⟨v, hv, hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv'
  exact hv'

/-- `SO(3)` is not commutative. -/
theorem SO3_not_commutative : ∃ g h : SO3, g * h ≠ h * g := by
  refine ⟨rotationPi, cyclePerm, fun h => cyclePerm_not_mem_lineStabilizer ?_⟩
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact h.symm

/-! ### `SO(3)` bundles -/

section SO3Bundle

variable {B : Type} [TopologicalSpace B]

/-- The projection of an `SO(3)` bundle is continuous. -/
theorem so3Bundle_continuous_proj (P : SO3Bundle B) : Continuous P.proj := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨e, hb, -⟩ := P.exists_trivialization (P.proj x)
  exact e.continuousAt_proj (e.mem_source.2 hb)

/-- The projection of an `SO(3)` bundle is onto the base. -/
theorem so3Bundle_surjective_proj (P : SO3Bundle B) : Function.Surjective P.proj := by
  intro b
  obtain ⟨e, hb, -⟩ := P.exists_trivialization b
  exact ⟨e.toOpenPartialHomeomorph.symm (b, 1), e.proj_symm_apply' hb⟩

/-- The fibres of an `SO(3)` bundle are the orbits of `SO(3)`. -/
theorem so3Bundle_proj_eq_iff (P : SO3Bundle B) (x y : P.E) :
    P.proj x = P.proj y ↔ ∃ g : SO3, op g • x = y := by
  constructor
  · intro h
    obtain ⟨e, hb, he⟩ := P.exists_trivialization (P.proj x)
    have hx : x ∈ e.source := e.mem_source.2 hb
    have hy : y ∈ e.source := e.mem_source.2 (h ▸ hb)
    refine ⟨(e x).2⁻¹ * (e y).2, e.injOn ?_ hy ?_⟩
    · rw [e.mem_source, P.proj_smul]
      exact hb
    · have hs : op ((e x).2⁻¹ * (e y).2) • x ∈ e.source := by
        rw [e.mem_source, P.proj_smul]
        exact hb
      refine Prod.ext ?_ ?_
      · exact (e.coe_fst hs).trans ((P.proj_smul _ _).trans (h.trans (e.coe_fst hy).symm))
      · exact (he x hx _).trans (mul_inv_cancel_left _ _)
  · rintro ⟨g, rfl⟩
    exact (P.proj_smul _ _).symm

/-- `SO(3)` acts freely on the total space of an `SO(3)` bundle. -/
theorem so3Bundle_smul_eq_self_iff (P : SO3Bundle B) (x : P.E) (g : SO3) :
    op g • x = x ↔ g = 1 := by
  constructor
  · intro h
    obtain ⟨e, hb, he⟩ := P.exists_trivialization (P.proj x)
    have hx : x ∈ e.source := e.mem_source.2 hb
    have h2 := he x hx g
    rw [h] at h2
    exact (mul_eq_left).1 h2.symm
  · rintro rfl
    rw [op_one, one_smul]

end SO3Bundle

/-- The rotations about the axis `e₀`. -/
noncomputable def axisRotation (θ : ℝ) : SO3 :=
  ⟨!![1, 0, 0; 0, Real.cos θ, -Real.sin θ; 0, Real.sin θ, Real.cos θ], rotation_mem_SO3 θ⟩

/-- `SO(3)` is not a discrete group: the rotations about an axis by small angles tend to the
identity and differ from it. -/
theorem not_discreteTopology_SO3 : ¬ DiscreteTopology SO3 := by
  intro h
  have hc : Continuous axisRotation := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  have ho : IsOpen (axisRotation ⁻¹' {1}) := (isOpen_discrete _).preimage hc
  have h0 : (0 : ℝ) ∈ axisRotation ⁻¹' {1} := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [axisRotation]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho 0 h0
  have hmem : min (ε / 2) 1 ∈ axisRotation ⁻¹' {1} := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h1 := congrArg (fun g : SO3 => (g : Matrix (Fin 3) (Fin 3) ℝ) 2 1) hmem
  simp [axisRotation] at h1
  have hpos : 0 < Real.sin (min (ε / 2) 1) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.two_le_pi]))
  linarith

/-- The rotations about the axis `ξ` lie in `O(2)`: it contains the circle `SO(2)`. -/
theorem axisRotation_mem_lineStabilizer (θ : ℝ) : axisRotation θ ∈ lineStabilizer := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axisRotation, rotationPi, Matrix.vecMul_diagonal]

/-- `O(2)` is the group of the rotations that preserve the line `ξ = ℝe₀`: a rotation commutes
with the rotation by `π` about `ξ` exactly when it carries `e₀` to `e₀` or to `-e₀`. -/
theorem mem_lineStabilizer_iff (g : SO3) :
    g ∈ lineStabilizer ↔ (g : Matrix (Fin 3) (Fin 3) ℝ).mulVec ![1, 0, 0] = ![1, 0, 0] ∨
      (g : Matrix (Fin 3) (Fin 3) ℝ).mulVec ![1, 0, 0] = ![-1, 0, 0] := by
  set G : Matrix (Fin 3) (Fin 3) ℝ := (g : Matrix (Fin 3) (Fin 3) ℝ) with hG
  have hcol : G.mulVec ![1, 0, 0] = ![G 0 0, G 1 0, G 2 0] := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hmem := Matrix.mem_specialOrthogonalGroup_iff.1 g.2
  have ho : G * G.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 hmem.1
  have ho' : G.transpose * G = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 hmem.1
  -- the first row and the first column are unit vectors
  have hrow : G 0 0 * G 0 0 + G 0 1 * G 0 1 + G 0 2 * G 0 2 = 1 := by
    have h := congrFun (congrFun ho 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using h
  have hcol0 : G 0 0 * G 0 0 + G 1 0 * G 1 0 + G 2 0 * G 2 0 = 1 := by
    have h := congrFun (congrFun ho' 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using h
  have ha : (rotationPi : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal ![1, -1, -1] := rfl
  rw [Subgroup.mem_centralizer_singleton_iff, hcol]
  constructor
  · intro h
    have hm : G * (rotationPi : Matrix (Fin 3) (Fin 3) ℝ) =
        (rotationPi : Matrix (Fin 3) (Fin 3) ℝ) * G := congrArg Subtype.val h
    rw [ha] at hm
    have hd0 : (![1, -1, -1] : Fin 3 → ℝ) 0 = 1 := rfl
    have hd1 : (![1, -1, -1] : Fin 3 → ℝ) 1 = -1 := rfl
    have hd2 : (![1, -1, -1] : Fin 3 → ℝ) 2 = -1 := rfl
    have h10 : G 1 0 = 0 := by
      have h := congrFun (congrFun hm 1) 0
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal, hd0, hd1] at h
      linarith
    have h20 : G 2 0 = 0 := by
      have h := congrFun (congrFun hm 2) 0
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal, hd0, hd2] at h
      linarith
    rw [h10, h20] at hcol0 ⊢
    have h00 : G 0 0 = 1 ∨ G 0 0 = -1 := by
      have : (G 0 0 - 1) * (G 0 0 + 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases h00 with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])
  · intro h
    have hc : (G 0 0 = 1 ∨ G 0 0 = -1) ∧ G 1 0 = 0 ∧ G 2 0 = 0 := by
      rcases h with h | h
      · exact ⟨Or.inl (by simpa using congrFun h 0), by simpa using congrFun h 1,
          by simpa using congrFun h 2⟩
      · exact ⟨Or.inr (by simpa using congrFun h 0), by simpa using congrFun h 1,
          by simpa using congrFun h 2⟩
    obtain ⟨h00, h10, h20⟩ := hc
    have hsq : G 0 0 * G 0 0 = 1 := by rcases h00 with h | h <;> rw [h] <;> norm_num
    have h01 : G 0 1 = 0 := by nlinarith [mul_self_nonneg (G 0 1), mul_self_nonneg (G 0 2)]
    have h02 : G 0 2 = 0 := by nlinarith [mul_self_nonneg (G 0 1), mul_self_nonneg (G 0 2)]
    apply Subtype.ext
    change G * (rotationPi : Matrix (Fin 3) (Fin 3) ℝ) = (rotationPi : Matrix (Fin 3) (Fin 3) ℝ) * G
    rw [ha]
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp [h10, h20, h01, h02]

/-- An `SO(3)` bundle over a point whose total space is not discrete: the fibre is `SO(3)` with
its topology of matrices. -/
theorem exists_so3Bundle_not_discrete : ∃ P : SO3Bundle Unit, ¬ DiscreteTopology P.E := by
  refine ⟨prodBundle Unit, fun h => not_discreteTopology_SO3 ?_⟩
  have he : Topology.IsEmbedding (fun g : SO3 => (((), g) : Unit × SO3)) :=
    (Homeomorph.punitProd SO3).symm.isEmbedding
  have : DiscreteTopology (Unit × SO3) := h
  exact he.discreteTopology

/-- Over every base there is an `SO(3)` bundle: the product `B × SO(3)`, on which `SO(3)` acts
by right multiplication on the second factor. -/
theorem nonempty_so3Bundle (B : Type) [TopologicalSpace B] : Nonempty (SO3Bundle B) :=
  ⟨prodBundle B⟩

/-- Something that is not an `SO(3)` bundle: `SO(3)` acting on itself by conjugation, over a
point. No total space of an `SO(3)` bundle over a point is carried injectively and equivariantly
to it: conjugation fixes the identity rotation, and an `SO(3)` bundle has a free action. -/
theorem not_exists_so3Bundle_conjugation :
    ¬ ∃ (P : SO3Bundle Unit) (f : P.E → SO3), Function.Injective f ∧
      ∀ (g : SO3) (x : P.E), f (op g • x) = g⁻¹ * f x * g := by
  rintro ⟨P, f, hf, hconj⟩
  obtain ⟨x, -⟩ := so3Bundle_surjective_proj P ()
  -- the rotation `f x` fixes `x`, so it is the identity
  have h1 : f x = 1 := by
    refine (so3Bundle_smul_eq_self_iff P x (f x)).1 (hf ?_)
    rw [hconj, inv_mul_cancel, one_mul]
  -- so every rotation fixes `x`
  have h2 : op rotationPi • x = x := hf (by rw [hconj, h1, mul_one, inv_mul_cancel])
  have h3 := (so3Bundle_smul_eq_self_iff P x rotationPi).1 h2
  have h4 := congrArg (fun g : SO3 => (g : Matrix (Fin 3) (Fin 3) ℝ) 1 1) h3
  norm_num [rotationPi] at h4

/-- An `SO(3)` bundle over the line with a continuous section. -/
theorem exists_so3Bundle_section :
    ∃ P : SO3Bundle ℝ, ∃ σ : ℝ → P.E, Continuous σ ∧ ∀ b, P.proj (σ b) = b :=
  ⟨prodBundle ℝ, fun b => (b, 1), by fun_prop, fun _ => rfl⟩

section OddBundle

/-- The tube of radius one about `ℝ × 0`, retracted along the normal discs. -/
noncomputable def lineTube : TubularNbhd lineK :=
  .ofProduct (Φ := id) .id (fun _ => Iff.rfl) (fun q _ => ⟨q, rfl⟩)
    (by simpa using isClosed_univ.prod Metric.isClosed_closedBall)

/-- For `K = ℝ × 0 ⊆ ℝ × ℂ` the bundle of the local model, pulled back to `Y_Δ^h`, is odd on the
fibre spheres, and these are two-spheres. -/
theorem isOddOnFibreSpheres_model :
    HausdorffDouble.IsOddOnFibreSpheres (modelData.bundle.pullback
      ⟨HausdorffDouble.collapse lineTube modelData.cover, HausdorffDouble.continuous_collapse⟩) ∧
      ∀ x, Nonempty (HausdorffDouble.fibreSphere (N := lineTube) (p := modelData.cover) x ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨isOddOnFibreSpheres_pullback _, nonempty_homeomorph_fibreSphere modelData.isDoubleCover⟩

end OddBundle

end InstantonFloer.Sanity
