/-
Homomorphisms of the group of a space from a cocycle under a projection with tubes.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.Orbifold
import Canon.Lemmas.FundamentalGroup.PunctureLoops
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Homomorphisms from tubes

Let a map `pr` of a space send finitely many disjoint open solid tori to charts by the models
`z ^ q w ^ (-p)`, so that outside their cores it takes its values in a set with a cocycle that
kills small loops and the `q`-th power of the turn in each chart.  The loops off the cores give
all of the fundamental group, so the cocycle gives a homomorphism of it.

## Main results

* `SmithConjecture.exists_homotopic_mem_of_tubes`: paths are pushed off the cores.
* `SmithConjecture.exists_monoidHom_of_tubes`: the homomorphism.
-/

open Set Topology unitInterval VanKampen Manifold3
open scoped Real

noncomputable section

namespace SmithConjecture

/-- The circle without one point, as an image of the line. -/
def slitCircle (θ : ℝ) (t : ℝ) : Circle := Circle.exp (θ + 2 * Real.arctan t)

/-- The line is openly embedded in the circle. -/
theorem isOpenEmbedding_slitCircle (θ : ℝ) : IsOpenEmbedding (slitCircle θ) := by
  have harctan : IsOpenEmbedding Real.arctan := by
    rw [← Real.coe_tanPartialHomeomorph_symm]
    exact Real.tanPartialHomeomorph.symm.isOpenEmbedding rfl
  refine .of_continuous_injective_isOpenMap
    (Circle.exp.continuous.comp (by fun_prop)) (fun s t h => ?_) ?_
  · obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
    have h1 := Real.arctan_mem_Ioo s
    have h2 := Real.arctan_mem_Ioo t
    rcases lt_trichotomy n 0 with h0 | h0 | h0
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      nlinarith [Real.pi_pos, h1.1, h2.2]
    · exact Real.arctan_injective (by subst h0; simpa using hn)
    · have : (1 : ℝ) ≤ n := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
      nlinarith [Real.pi_pos, h1.2, h2.1]
  · exact isLocalHomeomorph_circleExp.isOpenMap.comp (((Homeomorph.addLeft θ).isOpenMap.comp
      (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).isOpenMap).comp harctan.isOpenMap)

/-- The missing point. -/
theorem mem_range_slitCircle (θ : ℝ) (w : Circle) :
    w ∈ range (slitCircle θ) ↔ w ≠ Circle.exp (θ + π) := by
  constructor
  · rintro ⟨t, rfl⟩ h
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
    have h1 := Real.arctan_mem_Ioo t
    rcases le_or_gt n (-1) with h0 | h0
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast h0
      nlinarith [Real.pi_pos, h1.1]
    · have : (0 : ℝ) ≤ n := by exact_mod_cast (show (0 : ℤ) ≤ n by omega)
      nlinarith [Real.pi_pos, h1.2]
  · intro h
    set α := Complex.arg ((w / Circle.exp θ : Circle) : ℂ)
    have hα : Circle.exp α = w / Circle.exp θ := Circle.exp_arg _
    have hπ : α ≠ π := fun e => h (by rw [Circle.exp_add, ← e, hα, mul_div_cancel])
    refine ⟨Real.tan (α / 2), ?_⟩
    have h1 := Complex.neg_pi_lt_arg ((w / Circle.exp θ : Circle) : ℂ)
    have h2 := (Complex.arg_le_pi ((w / Circle.exp θ : Circle) : ℂ)).lt_of_ne hπ
    rw [slitCircle, Real.arctan_tan (by linarith) (by linarith),
      show 2 * (α / 2) = α by ring, Circle.exp_add, hα, mul_div_cancel]

/-- A tube without a meridian disc. -/
def slitTube {M : Type*} (φ : ℂ × Circle → M) (θ : ℝ) (a : ℂ × ℝ) : M :=
  φ (a.1, slitCircle θ a.2)

variable {M : Type*} [TopologicalSpace M]

/-- A tube without a meridian disc is an open cell. -/
theorem isOpenEmbedding_slitTube {φ : ℂ × Circle → M} (hφ : IsOpenEmbedding φ) (θ : ℝ) :
    IsOpenEmbedding (slitTube φ θ) :=
  hφ.comp (IsOpenEmbedding.id.prodMap (isOpenEmbedding_slitCircle θ))

/-- An open cell is simply connected. -/
theorem isSimplyConnected_range_slitTube {φ : ℂ × Circle → M} (hφ : IsOpenEmbedding φ) (θ : ℝ) :
    IsSimplyConnected (range (slitTube φ θ)) := by
  rw [← image_univ, (isOpenEmbedding_slitTube hφ θ).isEmbedding.isSimplyConnected_image]
  have : ContractibleSpace (univ : Set (ℂ × ℝ)) :=
    (Homeomorph.Set.univ (ℂ × ℝ)).contractibleSpace
  exact SimplyConnectedSpace.ofContractible _

variable {n : ℕ} {φ : Fin n → ℂ × Circle → M} {U : Set M}

/-- **Pushing paths off the cores of tubes.** -/
theorem exists_homotopic_mem_of_tubes (hφ : ∀ i, IsOpenEmbedding (φ i))
    (hd : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j))) (hU : IsOpen U)
    (hoff : ∀ i a, φ i a ∈ U ↔ a.1 ≠ 0) (hcov : ∀ x ∉ U, ∃ i, x ∈ range (φ i))
    {a b : M} (ha : a ∈ U) (hb : b ∈ U) (γ : Path a b) :
    ∃ q : Path a b, (∀ t, q t ∈ U) ∧ γ.Homotopic q := by
  set U' : Set M := U ∪ ⋃ i, range (slitTube (φ i) 0)
  have hU' : IsOpen U' :=
    hU.union (isOpen_iUnion fun i => (isOpenEmbedding_slitTube (hφ i) 0).isOpen_range)
  have hmem : ∀ i z w, φ i (z, w) ∈ U' ↔ z ≠ 0 ∨ w ≠ Circle.exp (0 + π) := by
    intro i z w
    constructor
    · rintro (h | h)
      · exact Or.inl ((hoff i _).1 h)
      · obtain ⟨j, ⟨z', t⟩, h⟩ := mem_iUnion.1 h
        obtain rfl : j = i := by_contra fun hji =>
          disjoint_left.1 (hd hji) ⟨_, rfl⟩ ⟨(z, w), h.symm⟩
        obtain ⟨-, rfl⟩ := Prod.mk.inj ((hφ j).injective h)
        exact Or.inr ((mem_range_slitCircle 0 _).1 ⟨t, rfl⟩)
    · rintro (h | h)
      · exact Or.inl ((hoff i _).2 h)
      · obtain ⟨t, rfl⟩ := (mem_range_slitCircle 0 w).2 h
        exact Or.inr (mem_iUnion.2 ⟨i, (z, t), rfl⟩)
  have hdB : ∀ θ : ℝ, Pairwise fun i j =>
      Disjoint (range (slitTube (φ i) θ)) (range (slitTube (φ j) θ)) := fun θ i j h =>
    (hd h).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)
  -- first off the points opposite to the first slit
  have hsing : ∀ i, slitTube (φ i) π ⁻¹' U' = {((0 : ℂ), (0 : ℝ))}ᶜ := by
    intro i
    ext ⟨z, t⟩
    have ht : slitCircle π t = Circle.exp (0 + π) ↔ t = 0 := by
      rw [show Circle.exp (0 + π) = slitCircle π 0 by simp [slitCircle]]
      exact (isOpenEmbedding_slitCircle π).injective.eq_iff
    simp only [mem_preimage, slitTube, hmem, mem_compl_iff, mem_singleton_iff, Prod.mk.injEq, ne_eq,
      ht, not_and_or]
  obtain ⟨q, hq, hγq⟩ := FundamentalGroup.exists_homotopic_forall_mem (X := M) (A := U')
    (B := fun i => range (slitTube (φ i) π)) hU'
    (fun i => (isOpenEmbedding_slitTube (hφ i) π).isOpen_range) (hdB π)
    (fun x => by
      refine or_iff_not_imp_left.2 fun hx => ?_
      obtain ⟨i, ⟨z, w⟩, rfl⟩ := hcov x fun h => hx (Or.inl h)
      simp only [hmem, not_or, not_not] at hx
      refine ⟨i, (z, 0), congrArg (φ i) (Prod.ext rfl ?_)⟩
      rw [hx.2]
      simp [slitCircle])
    (fun i => isSimplyConnected_range_slitTube (hφ i) π)
    (fun i => by
      rw [inter_comm, ← image_preimage_eq_range_inter, hsing]
      refine IsPathConnected.image ?_ (isOpenEmbedding_slitTube (hφ i) π).continuous
      exact Set.Countable.isPathConnected_compl_of_one_lt_rank (by
        rw [rank_prod', Complex.rank_real_complex, Module.rank_self]
        norm_num) (countable_singleton _))
    (Or.inl ha) (Or.inl hb) γ
  -- then off the rest of the cores, inside what is left
  let q' : Path (⟨a, Or.inl ha⟩ : U') ⟨b, Or.inl hb⟩ := q.subtypeMk hq
  have hz : ∀ i, slitTube (φ i) 0 ⁻¹' U = ({0}ᶜ : Set ℂ) ×ˢ univ := fun i => by
    ext ⟨z, t⟩
    simp [slitTube, hoff]
  have hsub : ∀ i, range (slitTube (φ i) 0) ⊆ U' := fun i x hx =>
    Or.inr (mem_iUnion.2 ⟨i, hx⟩)
  have hval : IsEmbedding (Subtype.val : U' → M) := IsEmbedding.subtypeVal
  have himg : ∀ {V : Set M}, V ⊆ U' → Subtype.val '' (Subtype.val ⁻¹' V : Set U') = V :=
    fun hV => by rw [Subtype.image_preimage_coe, inter_eq_right.2 hV]
  obtain ⟨r, hr, hqr⟩ := FundamentalGroup.exists_homotopic_forall_mem (X := U')
    (A := Subtype.val ⁻¹' U) (B := fun i => Subtype.val ⁻¹' range (slitTube (φ i) 0))
    (hU.preimage continuous_subtype_val)
    (fun i => (isOpenEmbedding_slitTube (hφ i) 0).isOpen_range.preimage continuous_subtype_val)
    (fun i j h => Disjoint.preimage _ (hdB 0 h))
    (fun x => by
      rcases (show (x : M) ∈ U ∪ _ from x.2) with h | h
      · exact Or.inl h
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact Or.inr ⟨i, hi⟩)
    (fun i => by
      rw [← hval.isSimplyConnected_image, himg (hsub i)]
      exact isSimplyConnected_range_slitTube (hφ i) 0)
    (fun i => by
      rw [← preimage_inter, hval.toIsInducing.isPathConnected_iff,
        himg (inter_subset_right.trans (hsub i)), inter_comm, ← image_preimage_eq_range_inter, hz]
      refine IsPathConnected.image ?_ (isOpenEmbedding_slitTube (hφ i) 0).continuous
      exact Complex.isPathConnected_compl_zero.prod
        (pathConnectedSpace_iff_univ.1 inferInstance))
    (show (⟨a, Or.inl ha⟩ : U').1 ∈ U from ha) (show (⟨b, Or.inl hb⟩ : U').1 ∈ U from hb) q'
  refine ⟨r.map continuous_subtype_val, hr, hγq.trans ?_⟩
  exact Path.Homotopic.of_forall_eq (p' := q'.map continuous_subtype_val)
    (q' := r.map continuous_subtype_val) (fun t => rfl) (fun t => rfl)
    (hqr.map ⟨Subtype.val, continuous_subtype_val⟩)

variable {Y G : Type*} [TopologicalSpace Y] [Group G] {s : Set Y} {Φ : ∀ a b : Y, Path a b → G}
  {pr : C(M, Y)} {p : Fin n → ℤ} {q : Fin n → ℕ} {C : Fin n → ℂ → Y}

/-- A closed path near a point of a tube has, under the projection, the value of a power of the
`q`-th power of the turn, so is killed. -/
theorem exists_nhds_eq_one_of_tube (hΦ : IsCocycleOn s Φ) (hφ : ∀ i, IsOpenEmbedding (φ i))
    (hq : ∀ i, q i ≠ 0) (hC : ∀ i, IsOpenEmbedding (C i))
    (hpr : ∀ i a, pr (φ i a) = C i (tubeProj (p i) (q i) a))
    (hCs : ∀ i z, z ≠ 0 → C i z ∈ s) (hoff : ∀ i a, pr (φ i a) ∈ s ↔ a.1 ≠ 0)
    (hturn : ∀ i, (Φ _ _ ((Path.segment 0 (0 + 2 * π * Complex.I)).map
      (chartExp (hC i).continuous).continuous)) ^ q i = 1)
    (i : Fin n) (z₀ : ℂ) (w₀ : Circle) :
    ∃ V ∈ 𝓝 (φ i (z₀, w₀)), ∀ (a : M) (l : Path a a), (∀ t, pr (l t) ∈ s) → (∀ t, l t ∈ V) →
      Φ _ _ (l.map pr.continuous) = 1 := by
  let B : Set Circle := {w | 0 < ((w / w₀ : Circle) : ℂ).re}
  have hB : IsOpen B := isOpen_lt continuous_const
    (Complex.continuous_re.comp (continuous_circleCoe.comp
      (continuous_id.div' continuous_const)))
  refine ⟨φ i '' (univ ×ˢ B), ((hφ i).isOpenMap _
    (isOpen_univ.prod hB)).mem_nhds ⟨(z₀, w₀), ⟨trivial, by simp [B]⟩, rfl⟩,
    fun a l hls hl => ?_⟩
  choose v hv hvl using hl
  have hvc : Continuous v := (hφ i).isEmbedding.continuous_iff.2 (by
    rw [show φ i ∘ v = fun t => l t from funext hvl]
    exact l.continuous)
  have hv0 : ∀ t, (v t).1 ≠ 0 := fun t => (hoff i _).1 (by rw [hvl]; exact hls t)
  have hvloop : v 0 = v 1 := (hφ i).injective (by rw [hvl, hvl, l.source, l.target])
  -- a root of the coordinate of the base
  obtain ⟨κ, hκ⟩ := IsAlgClosed.exists_pow_nat_eq (((w₀ ^ (-(p i)) : Circle)) : ℂ)
    (Nat.pos_of_ne_zero (hq i))
  have hκ0 : κ ≠ 0 := fun e =>
    Circle.coe_ne_zero _ (by rw [← hκ, e, zero_pow (hq i)])
  let r : I → ℂ := fun t => (v t).1 * κ *
    Complex.exp (-((p i : ℂ) / (q i : ℂ)) * (Complex.arg (((v t).2 / w₀ : Circle) : ℂ) *
      Complex.I))
  have hrc : Continuous r := by
    refine ((continuous_fst.comp hvc).mul continuous_const).mul (Complex.continuous_exp.comp
      (continuous_const.mul ((Complex.continuous_ofReal.comp ?_).mul continuous_const)))
    refine continuous_iff_continuousAt.2 fun t => ContinuousAt.comp
      (g := Complex.arg) (Complex.continuousAt_arg (Or.inl (hv t).2)) ?_
    exact (continuous_circleCoe.comp
      ((continuous_snd.comp hvc).div' continuous_const)).continuousAt
  have hrq : ∀ t, r t ^ q i = tubeProj (p i) (q i) (v t) := by
    intro t
    have hqc : (q i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hq i)
    simp only [r, mul_pow, hκ, tubeProj, ← Complex.exp_nat_mul, mul_assoc]
    congr 1
    conv_rhs => rw [show (v t).2 = w₀ * ((v t).2 / w₀) by simp,
      ← Circle.exp_arg ((v t).2 / w₀)]
    rw [mul_zpow, Circle.coe_mul, ← Circle.exp_zsmul, Circle.coe_exp]
    congr 1
    congr 1
    field_simp
    simp
  obtain ⟨L, hL, hexp⟩ := Complex.exists_continuous_log_of_ne_zero hrc fun t =>
    mul_ne_zero (mul_ne_zero (hv0 t) hκ0) (Complex.exp_ne_zero _)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (show Complex.exp (L 1) = Complex.exp (L 0) by rw [hexp, hexp]; simp only [r, hvloop])
  let P : Path ((q i : ℂ) * L 0)
      ((q i : ℂ) * L 0 + (((q i : ℤ) * k : ℤ) : ℂ) * (2 * π * Complex.I)) :=
    ⟨⟨fun t => (q i : ℂ) * L t, continuous_const.mul hL⟩, rfl, by
      show (q i : ℂ) * L 1 = _
      rw [hk]; push_cast; ring⟩
  rw [congr_of_forall_eq Φ _ (P.map (chartExp (hC i).continuous).continuous) fun t => ?_,
    hΦ.map_eq _ (fun z => hCs i _ (Complex.exp_ne_zero _)) P (Path.segment _ _),
    hΦ.segment_int_period (fun z => hCs i _ (Complex.exp_ne_zero _)) (fun z => by
      simp [Complex.exp_add, Complex.exp_two_pi_mul_I]) _ 0]
  · rw [zpow_mul, zpow_natCast, hturn i, one_zpow, mul_one, mul_inv_cancel]
  · change pr (l t) = C i (Complex.exp ((q i : ℂ) * L t))
    rw [← hvl, hpr, ← hrq, Complex.exp_nat_mul, hexp]

variable [LocallyPathConnectedSpace M] [PathConnectedSpace M]

/-- **The homomorphism of a projection with tubes.** -/
theorem exists_monoidHom_of_tubes (hs : IsOpen s) (hΦ : IsCocycleOn s Φ)
    (hφ : ∀ i, IsOpenEmbedding (φ i))
    (hd : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j))) (hq : ∀ i, q i ≠ 0)
    (hC : ∀ i, IsOpenEmbedding (C i))
    (hpr : ∀ i a, pr (φ i a) = C i (tubeProj (p i) (q i) a)) (hC0 : ∀ i, C i 0 ∉ s)
    (hCs : ∀ i z, z ≠ 0 → C i z ∈ s) (hcov : ∀ x, pr x ∉ s → ∃ i, x ∈ range (φ i))
    (hsmall : ∀ y ∈ s, ∃ V ∈ 𝓝 y, ∀ (a : Y) (l : Path a a), (∀ t, l t ∈ V) → Φ _ _ l = 1)
    (hturn : ∀ i, (Φ _ _ ((Path.segment 0 (0 + 2 * π * Complex.I)).map
      (chartExp (hC i).continuous).continuous)) ^ q i = 1)
    {x₀ : M} (hx₀ : pr x₀ ∈ s) :
    ∃ χ : FundamentalGroup M x₀ →* G,
      (∀ l : Path x₀ x₀, (∀ t, pr (l t) ∈ s) →
        χ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
          (Φ _ _ (l.map pr.continuous))⁻¹) ∧
      ∀ a : M, pr a ∈ s → ∃ (c : Path x₀ a) (u : G), ∀ l : Path a a, (∀ t, pr (l t) ∈ s) →
        χ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((c.trans l).trans c.symm))) =
          u * (Φ _ _ (l.map pr.continuous))⁻¹ * u⁻¹ := by
  set U : Set M := pr ⁻¹' s with hU
  have hUo : IsOpen U := hs.preimage pr.continuous
  have hoff : ∀ i a, φ i a ∈ U ↔ a.1 ≠ 0 := fun i a => by
    rw [hU, mem_preimage, hpr, ne_eq, ← tubeProj_eq_zero_iff (p := p i) (hq i)]
    exact ⟨fun h e => hC0 i (by rwa [e] at h), hCs i _⟩
  have push : ∀ {a b : M}, a ∈ U → b ∈ U → ∀ γ : Path a b,
      ∃ r : Path a b, (∀ t, r t ∈ U) ∧ γ.Homotopic r := fun ha hb γ =>
    exists_homotopic_mem_of_tubes hφ hd hUo hoff hcov ha hb γ
  have : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.1
    ⟨x₀, hx₀, fun {a} ha => by
      obtain ⟨r, hr, -⟩ := push hx₀ ha (PathConnectedSpace.somePath x₀ a)
      exact ⟨r, hr⟩⟩
  let f : C(U, Y) := pr.comp ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨ψ, hψ⟩ := Manifold3.exists_hom_of_isCocycleOn hΦ f (fun y => y.2) ⟨x₀, hx₀⟩
  -- small loops are killed
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : FundamentalGroup M x₀ →* Equiv.Perm G, ∀ γ,
      Ψ (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (⟨x₀, hx₀⟩ : U) γ) =
        Equiv.mulRight (ψ γ)⁻¹ := by
    refine Canon.exists_perm_extending ψ hUo (fun x hx V hV => ?_) fun x => ?_
    · obtain ⟨i, ⟨z, w₀⟩, rfl⟩ := hcov x hx
      obtain rfl : z = 0 := not_not.1 fun h => hx ((hoff i _).2 h)
      obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective w₀
      have hV' : φ i ⁻¹' V ∈ 𝓝 ((0 : ℂ), Circle.exp θ₀) :=
        (hφ i).continuous.continuousAt.preimage_mem_nhds hV
      obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hV'
      obtain ⟨δ, hδ, hδA⟩ := Metric.mem_nhds_iff.1 hA
      obtain ⟨η, hη, hηB⟩ := Metric.mem_nhds_iff.1
        (Circle.exp.continuous.continuousAt.preimage_mem_nhds hB)
      refine ⟨φ i '' (range (discMap 0 δ) ×ˢ (Circle.exp '' Metric.ball θ₀ η)),
        (hφ i).isOpenMap _ ((isOpenEmbedding_discMap _ hδ).isOpen_range.prod
          (isLocalHomeomorph_circleExp.isOpenMap _ Metric.isOpen_ball)),
        ⟨_, ⟨⟨0, discMap_zero 0 δ⟩, θ₀, Metric.mem_ball_self hη, rfl⟩, rfl⟩, ?_, ?_⟩
      · rintro _ ⟨⟨_, _⟩, ⟨⟨z, rfl⟩, θ, hθ, rfl⟩, rfl⟩
        exact hAB ⟨hδA (discMap_mem_ball 0 hδ z), hηB hθ⟩
      · rw [IsEmbedding.subtypeVal.isInducing.isPathConnected_iff, Subtype.image_preimage_coe]
        have heq : U ∩ φ i '' (range (discMap 0 δ) ×ˢ (Circle.exp '' Metric.ball θ₀ η)) =
            φ i '' ((discMap 0 δ '' {0}ᶜ) ×ˢ (Circle.exp '' Metric.ball θ₀ η)) := by
          ext y
          constructor
          · rintro ⟨hy, ⟨_, θ⟩, ⟨⟨z, rfl⟩, hθ⟩, rfl⟩
            exact ⟨_, ⟨⟨z, fun h0 => (hoff i _).1 hy
              (by simp [show z = 0 from h0, discMap_zero]), rfl⟩, hθ⟩, rfl⟩
          · rintro ⟨⟨_, θ⟩, ⟨⟨z, hz, rfl⟩, hθ⟩, rfl⟩
            exact ⟨(hoff i _).2 fun h0 => hz ((isOpenEmbedding_discMap _ hδ).injective
              (h0.trans (discMap_zero 0 δ).symm)), _, ⟨mem_range_self z, hθ⟩, rfl⟩
        rw [heq]
        exact ((Complex.isPathConnected_compl_zero.image
          (isOpenEmbedding_discMap _ hδ).continuous).prod (((convex_ball θ₀ η).isPathConnected
            ⟨θ₀, Metric.mem_ball_self hη⟩).image Circle.exp.continuous)).image (hφ i).continuous
    · -- conjugates of trivial values are trivial
      suffices H : ∃ V ∈ 𝓝 x, ∀ (a : M) (l : Path a a), (∀ t, pr (l t) ∈ s) → (∀ t, l t ∈ V) →
          Φ _ _ (l.map pr.continuous) = 1 by
        obtain ⟨V, hV, hH⟩ := H
        refine ⟨V, hV, fun a c l hl => ?_⟩
        have hs' : ∀ y : U, f y ∈ s := fun y => y.2
        have h1 : Φ _ _ (l.map f.continuous) = 1 := by
          rw [← hH a (l.map continuous_subtype_val) (fun t => hs' _) hl]
          exact congr_of_forall_eq Φ _ _ fun t => rfl
        have hcc : Φ _ _ (c.map f.continuous) * Φ _ _ (c.symm.map f.continuous) = 1 := by
          rw [← hΦ.1 _ _ (fun t => hs' _) fun t => hs' _]
          refine (hΦ.2 _ (Path.refl _) (Path.trans_mem (fun t => hs' _) fun t => hs' _)
            (fun t => hs' _) ?_).trans (hΦ.refl (hs' _))
          let g : C(U, s) := ⟨fun y => ⟨f y, hs' y⟩, f.continuous.subtype_mk _⟩
          exact Path.Homotopic.of_forall_eq (p' := (c.trans c.symm).map g.continuous)
            (q' := (Path.refl _).map g.continuous)
            (fun t => Subtype.ext
              (DFunLike.congr_fun (Path.map_trans c c.symm f.continuous) t).symm)
            (fun t => rfl) ((Path.Homotopic.trans_symm c).map g)
        rw [hψ, inv_eq_one, Path.map_trans, Path.map_trans,
          hΦ.1 _ _ (Path.trans_mem (fun t => hs' _) fun t => hs' _) (fun t => hs' _),
          hΦ.1 _ _ (fun t => hs' _) (fun t => hs' _), h1, mul_one, hcc]
      by_cases hx : x ∈ U
      · obtain ⟨V, hV, hV1⟩ := hsmall _ hx
        exact ⟨pr ⁻¹' V, pr.continuous.continuousAt.preimage_mem_nhds hV,
          fun a l _ hl => hV1 _ _ hl⟩
      · obtain ⟨i, ⟨z₀, w₀⟩, rfl⟩ := hcov x hx
        exact exists_nhds_eq_one_of_tube hΦ hφ hq hC hpr hCs hoff hturn i z₀ w₀
  -- the permutations are translations
  have hsurj : ∀ g, ∃ c : G, Ψ g = Equiv.mulRight c := fun g => by
    induction g using Path.Homotopic.Quotient.ind with
    | mk γ =>
      obtain ⟨r, hr, hγr⟩ := push hx₀ hx₀ γ
      refine ⟨_, Eq.trans ?_ (hΨ (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (r.subtypeMk hr))))⟩
      exact congrArg Ψ (Path.Homotopic.Quotient.eq.2 hγr)
  let χ : FundamentalGroup M x₀ →* G := MonoidHom.mk' (fun g => (Ψ g 1)⁻¹) fun g g' => by
    obtain ⟨c, hc⟩ := hsurj g
    obtain ⟨c', hc'⟩ := hsurj g'
    change (Ψ (g * g') 1)⁻¹ = (Ψ g 1)⁻¹ * (Ψ g' 1)⁻¹
    rw [map_mul, Equiv.Perm.mul_apply, hc, hc']
    simp
  have hval : ∀ l : Path x₀ x₀, (∀ t, pr (l t) ∈ s) →
      χ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
        (Φ _ _ (l.map pr.continuous))⁻¹ := fun l hl => by
    have h := hΨ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (l.subtypeMk (s := U) hl)))
    show (Ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) 1)⁻¹ = _
    rw [show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l) =
      FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (⟨x₀, hx₀⟩ : U)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (l.subtypeMk (s := U) hl))) from
      congrArg Path.Homotopic.Quotient.mk (Path.ext rfl), h, hψ]
    simp only [inv_inv, Equiv.coe_mulRight, one_mul, inv_inj]
    exact congr_of_forall_eq Φ _ _ fun t => rfl
  refine ⟨χ, hval, fun a ha => ?_⟩
  obtain ⟨c, hc, -⟩ := push hx₀ ha (PathConnectedSpace.somePath x₀ a)
  refine ⟨c, Φ _ _ (c.map pr.continuous), fun l hl => ?_⟩
  have hcl : ∀ t, (c.trans l) t ∈ U := Path.trans_mem hc hl
  have hcs : ∀ t, c.symm t ∈ U := fun t => hc _
  rw [hval _ (Path.trans_mem hcl hcs)]
  have hcc : Φ _ _ (c.map pr.continuous) * Φ _ _ (c.symm.map pr.continuous) = 1 := by
    rw [← hΦ.1 _ _ hc hcs]
    refine (hΦ.2 _ (Path.refl (pr x₀)) (Path.trans_mem hc hcs) (fun _ => hx₀) ?_).trans
      (hΦ.refl hx₀)
    let g : C(U, s) := ⟨fun y => ⟨f y, y.2⟩, f.continuous.subtype_mk _⟩
    exact Path.Homotopic.of_forall_eq
      (p' := (((c.subtypeMk (s := U) hc).trans (c.subtypeMk (s := U) hc).symm)).map g.continuous)
      (q' := (Path.refl _).map g.continuous)
      (fun t => Subtype.ext (DFunLike.congr_fun (Path.map_trans (c.subtypeMk (s := U) hc)
        (c.subtypeMk (s := U) hc).symm f.continuous) t).symm)
      (fun t => rfl) ((Path.Homotopic.trans_symm _).map g)
  rw [Path.map_trans, Path.map_trans, hΦ.1 _ _ (Path.trans_mem hc hl) hcs, hΦ.1 _ _ hc hl,
    eq_inv_of_mul_eq_one_right hcc]
  group

end SmithConjecture
