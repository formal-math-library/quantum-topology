/-
When the first Betti number is at most one, every bicollared torus separates.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.CutManifold
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Manifold3.Hyperbolisation.ClassVanishingOnTorus
import Canon.Lemmas.Topology.CircleCollapse
import Mathlib.Topology.Homotopy.Lifting

/-!
# Bicollared tori separate

The collapse of the collar of a bicollared torus is a map to the circle which is constant on the
boundary.  If the manifold is bounded by one torus and any two elements of its group are dependent
modulo commutators, a class that is not zero on the boundary torus makes this map trivial on the
group.  Its lift to the line cuts the manifold along the torus.

## Main definitions

* `Manifold3.CyclicSurgery.SeparatesTori`

## Main results

* `Manifold3.CyclicSurgery.separatesTori_of_zpow_mem_commutator`
* `Manifold3.CyclicSurgery.IsTorusCut.separatesTori_right`: the sides inherit the property.
-/

noncomputable section

open Set Topology Function AlgebraicTopology Module Real
open scoped Manifold ContDiff

namespace Manifold3.CyclicSurgery

/-- Every bicollared torus of the space cuts it into two sides. -/
def SeparatesTori (M : Type) [TopologicalSpace M] : Prop :=
  ∀ e : (Circle × Circle) × ℝ → M, IsOpenEmbedding e → ∃ A B : Set M, IsTorusCut e A B

/-- The profile that is the height cut off at `-1` and `1`. -/
private def clamp (t : ℝ) : ℝ := max (-1) (min 1 t)

private theorem isSaturatingProfile_clamp : IsSaturatingProfile clamp where
  continuous := by unfold clamp; fun_prop
  eq_one t ht := by simp [clamp, min_eq_left ht]
  eq_neg_one t ht := by simp [clamp, min_eq_right (ht.trans (by norm_num : (-1 : ℝ) ≤ 1)), ht]

/-- A lift of the collapse of a collar to the line gives the two sides of the torus. -/
private theorem exists_isTorusCut_of_lift {M : Type} [TopologicalSpace M]
    {e : (Circle × Circle) × ℝ → M} (he : IsOpenEmbedding e) {L : M → ℝ} (hL : Continuous L)
    (hexp : ∀ y, Circle.exp (L y) = collapseCircle clamp e y) :
    ∃ A B : Set M, IsTorusCut e A B := by
  have : Nonempty ((Circle × Circle) × ℝ) := ⟨((1, 1), 0)⟩
  have : PreconnectedSpace Circle :=
    (Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace
  have hlift : ∀ p, ∃ m : ℤ, L (e p) = π * clamp p.2 + m * (2 * π) := fun p =>
    Circle.exp_eq_exp.1 ((hexp _).trans (collapseCircle_apply he.injective p))
  choose m hm using hlift
  have hcont : Continuous fun p => L (e p) - π * clamp p.2 :=
    (hL.comp he.continuous).sub (continuous_const.mul
      (isSaturatingProfile_clamp.continuous.comp continuous_snd))
  have hml : IsLocallyConstant m := IsLocallyConstant.iff_continuous _ |>.2 <| by
    refine (Int.isClosedEmbedding_coe_real.isInducing.continuous_iff).2 ?_
    convert hcont.div_const (2 * π) using 1
    funext p
    simp [hm p, pi_ne_zero]
  set m₀ := m ((1, 1), 0)
  have hkey : ∀ p, L (e p) = π * clamp p.2 + m₀ * (2 * π) := fun p => by
    rw [hm p, hml.apply_eq_of_preconnectedSpace p ((1, 1), 0)]
  have hzero : ∀ p : (Circle × Circle) × ℝ, L (e p) = m₀ * (2 * π) ↔ p.2 = 0 := fun p => by
    simp only [hkey, add_eq_right, mul_eq_zero, pi_ne_zero, false_or, clamp]
    rcases le_total p.2 0 with h | h
    · rw [min_eq_right (h.trans zero_le_one)]
      constructor
      · intro h0; by_contra hne
        exact (max_lt (show (-1 : ℝ) < 0 by norm_num) (h.lt_of_ne hne)).ne h0
      · rintro h0; rw [h0]; norm_num
    · rw [max_eq_right (le_trans (by norm_num : (-1 : ℝ) ≤ 0) (le_min zero_le_one h))]
      rcases le_total 1 p.2 with h' | h'
      · rw [min_eq_left h']
        exact iff_of_false one_ne_zero (zero_lt_one.trans_le h').ne'
      · rw [min_eq_right h']
  refine ⟨{y | L y ≤ m₀ * (2 * π)}, {y | m₀ * (2 * π) ≤ L y},
    { isOpenEmbedding := he
      isClosed_left := isClosed_le hL continuous_const
      isClosed_right := isClosed_le continuous_const hL
      union_eq := eq_univ_of_forall fun y => le_total (L y) _
      inter_eq := ?_
      mem_left_iff := fun p => ?_
      mem_right_iff := fun p => ?_ }⟩
  · refine Subset.antisymm (fun y hy => ?_) (range_subset_iff.2 fun x =>
      ⟨((hzero (x, 0)).2 rfl).le, ((hzero (x, 0)).2 rfl).ge⟩)
    have hy0 : L y = m₀ * (2 * π) := le_antisymm hy.1 hy.2
    have hone : collapseCircle clamp e y = 1 := by
      rw [← hexp, hy0]
      exact Circle.exp_eq_one.2 ⟨m₀, rfl⟩
    by_cases hr : y ∈ range e
    · obtain ⟨⟨x, t⟩, rfl⟩ := hr
      obtain rfl : t = 0 := (hzero (x, t)).1 hy0
      exact ⟨x, rfl⟩
    · rw [collapseCircle_of_notMem hr, Circle.exp_eq_one] at hone
      obtain ⟨n, hn⟩ := hone
      have h2 : ((2 * n : ℤ) : ℝ) = 1 := mul_right_cancel₀ pi_ne_zero (by push_cast; linarith)
      have : 2 * n = 1 := Int.cast_eq_one.1 h2
      omega
  all_goals
    show (_ : ℝ) ≤ _ ↔ _
    rw [hkey]
    have hπ := pi_pos
    rcases le_total p.2 0 with h | h
    · rcases le_total (-1) p.2 with h' | h' <;>
        simp only [clamp, min_eq_right (h.trans zero_le_one)] <;>
        first
          | (rw [max_eq_right h']; constructor <;> intro hh <;> nlinarith)
          | (rw [max_eq_left h']; constructor <;> intro hh <;> nlinarith)
    · rcases le_total 1 p.2 with h' | h' <;>
        first
          | (simp only [clamp, min_eq_left h']; norm_num; constructor <;> intro hh <;> nlinarith)
          | (simp only [clamp, min_eq_right h',
              max_eq_right ((by norm_num : (-1 : ℝ) ≤ 0).trans h)]
             constructor <;> intro hh <;> nlinarith)

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- Some homomorphism to `ℤ` is not trivial on the loops of a single boundary torus. -/
theorem exists_hom_ne_one_on_boundaryTorus (o : Manifold.Orientation (𝓡∂ 3) M)
    (TM : BoundaryTori M 1) :
    ∃ (ψ : FundamentalGroup M (TM.torus 0 (1, 1)) →* Multiplicative ℤ)
      (δ : FundamentalGroup (Circle × Circle) (1, 1)),
      ψ (FundamentalGroup.map ⟨TM.torus 0, (TM.isEmbedding 0).continuous⟩ (1, 1) δ) ≠ 1 := by
  have hM : TopManifold.IsTopologicalManifold 3 M :=
    TopManifold.IsTopologicalManifold.of_chartedSpace
  have := hM.pathConnectedSpace
  have := hM.locallyPathConnectedSpace
  set x := TM.torus 0 (1, 1)
  have : Group.FG (FundamentalGroup M x) := hM.semilocallySimplyConnected.fundamentalGroup_fg _
  obtain ⟨hhalf, hfd⟩ := TM.finrank_le_two_mul_finrank_range_restrict o
  let p : C(Fin 1 × (Circle × Circle), Circle × Circle) := ⟨Prod.snd, continuous_snd⟩
  have hp : Injective (singularCohomologyB.map ℚ ℚ 1 p) :=
    LeftInverse.injective (g := singularCohomologyB.map ℚ ℚ 1 (finTorusIncl 0)) fun c => by
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
        show p.comp (finTorusIncl 0) = ContinuousMap.id _ from rfl, singularCohomologyB.map_id]
      rfl
  have htwo : finrank ℚ (singularCohomologyB ℚ (Circle × Circle) ℚ 1) = 2 := by
    rw [(singularCohomologyOneTorusEquiv ℚ ℚ).finrank_eq, finrank_prod, finrank_self]
  have h2 := LinearMap.finrank_le_finrank_of_injective hp
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ : ∃ z ∈ LinearMap.range (singularCohomologyB.map ℚ ℚ 1 TM.toriMap),
      z ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun hbot => ?_
    rw [hbot, finrank_bot] at hhalf
    omega
  obtain ⟨N, g, hN, hg⟩ := (singularCohomologyOneEquivHom ℚ M ℚ x c).exists_int_of_rat
  let τ : C(Circle × Circle, M) := ⟨TM.torus 0, (TM.isEmbedding 0).continuous⟩
  refine ⟨g.toMultiplicativeRight, ?_⟩
  by_contra hall
  push Not at hall
  refine hc (eq_zero_of_forall_map_finTorusIncl fun i => ?_)
  obtain rfl := Fin.fin_one_eq_zero i
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
  refine (singularCohomologyOneEquivHom ℚ (Circle × Circle) ℚ (1, 1)).map_eq_zero_iff.1
    (AddMonoidHom.ext fun z => ?_)
  rw [show TM.toriMap.comp (finTorusIncl 0) = τ from rfl, singularCohomologyOneEquivHom_map]
  have hgz : g (Additive.ofMul (FundamentalGroup.map τ (1, 1) z.toMul)) = 0 :=
    congrArg Multiplicative.toAdd (hall z.toMul)
  have h0 := hg (Additive.ofMul (FundamentalGroup.map τ (1, 1) z.toMul))
  rw [hgz, Int.cast_zero, eq_comm, mul_eq_zero] at h0
  exact h0.resolve_left (Nat.cast_ne_zero.2 hN)

/-- **Bicollared tori separate** a compact oriented manifold bounded by one torus in whose group
any two elements are dependent modulo commutators. -/
theorem separatesTori_of_zpow_mem_commutator (hor : Manifold.IsOrientableB (𝓡∂ 3) M)
    (TM : BoundaryTori M 1)
    (hrank : ∀ a b : FundamentalGroup M (TM.torus 0 (1, 1)), ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧
      a ^ m * b ^ n ∈ commutator (FundamentalGroup M (TM.torus 0 (1, 1)))) :
    SeparatesTori M := by
  intro e he
  obtain ⟨o⟩ := hor
  have hM : TopManifold.IsTopologicalManifold 3 M :=
    TopManifold.IsTopologicalManifold.of_chartedSpace
  have := hM.pathConnectedSpace
  have := hM.locallyPathConnectedSpace
  let θ : C(M, Circle) :=
    ⟨collapseCircle clamp e, continuous_collapseCircle isSaturatingProfile_clamp he⟩
  set x := TM.torus 0 (1, 1)
  let φ : FundamentalGroup M x →* Multiplicative ℤ :=
    (Circle.fundamentalGroupEquiv (θ x)).toMonoidHom.comp (FundamentalGroup.map θ x)
  -- the collapse is constant on the boundary torus
  let τ : C(Circle × Circle, M) := ⟨TM.torus 0, (TM.isEmbedding 0).continuous⟩
  have hθτ : θ.comp τ = ContinuousMap.const _ (Circle.exp π) := ContinuousMap.ext fun v =>
    collapseCircle_of_notMem fun ⟨p, hp⟩ => notMem_boundary_band he p <| by
      rw [TM.boundary_eq_range]
      exact ⟨v, hp.symm⟩
  obtain ⟨ψ, δ, hψ⟩ := exists_hom_ne_one_on_boundaryTorus o TM
  set b := FundamentalGroup.map τ (1, 1) δ
  have hφb : φ b = 1 := by
    have h : FundamentalGroup.map (θ.comp τ) (1, 1) δ = 1 :=
      FundamentalGroup.map_eq_one_of_nullhomotopic _
        ⟨Circle.exp π, hθτ ▸ ContinuousMap.Homotopic.refl _⟩ _ _
    rw [FundamentalGroup.map_comp_apply] at h
    show Circle.fundamentalGroupEquiv (θ x) (FundamentalGroup.map θ x b) = 1
    exact (congrArg (Circle.fundamentalGroupEquiv (θ x)) h).trans (map_one _)
  -- so it is trivial on the group
  have hφ : ∀ a, φ a = 1 := fun a => by
    obtain ⟨m, n, hmn, hmem⟩ := hrank a b
    have hf : ∀ f : FundamentalGroup M x →* Multiplicative ℤ,
        m * (f a).toAdd + n * (f b).toAdd = 0 := fun f => by
      have h : f (a ^ m * b ^ n) = 1 :=
        MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker f hmem)
      rw [map_mul, map_zpow, map_zpow] at h
      have h' := congrArg Multiplicative.toAdd h
      rwa [toAdd_mul, toAdd_zpow, toAdd_zpow, smul_eq_mul, smul_eq_mul, toAdd_one] at h'
    have hψn : n ≠ 0 → (φ a).toAdd = 0 := fun hn => by
      rcases eq_or_ne m 0 with rfl | hm
      · have := hf ψ
        rw [zero_mul, zero_add, mul_eq_zero] at this
        exact absurd (toAdd_eq_zero.1 (this.resolve_left hn)) hψ
      · have := hf φ
        rw [hφb, toAdd_one, mul_zero, add_zero, mul_eq_zero] at this
        exact this.resolve_left hm
    refine toAdd_eq_zero.1 ?_
    rcases eq_or_ne n 0 with rfl | hn
    · have := hf φ
      rw [zero_mul, add_zero, mul_eq_zero] at this
      exact this.resolve_left (hmn.resolve_right (not_ne_iff.2 rfl))
    · exact hψn hn
  -- and lifts
  obtain ⟨r, hr⟩ := Circle.exp_surjective (θ x)
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts_of_range_le
    (f := θ) (a₀ := x) (e₀ := r) hr <| by
      rintro _ ⟨a, rfl⟩
      rw [(Circle.fundamentalGroupEquiv (θ x)).map_eq_one_iff.1 (hφ a)]
      exact one_mem _
  exact exists_isTorusCut_of_lift he L.continuous (congrFun hL)

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The far side of a cut inherits that bicollared tori separate. -/
theorem IsTorusCut.separatesTori_right (h : SeparatesTori M) {e : (Circle × Circle) × ℝ → M}
    {A B : Set M} (hc : IsTorusCut e A B) : SeparatesTori B := by
  intro b hb
  have hsub : ∀ p, (b p : M) ∈ Aᶜ := fun p hpA => notMem_boundary_band hb p <| by
    obtain ⟨y, hy⟩ := hc.inter_eq.subset ⟨hpA, (b p).2⟩
    rw [hc.symm.boundary_left]
    exact Or.inr ⟨y, Subtype.ext (show e (y, -0) = b p by rw [neg_zero]; exact hy)⟩
  have hbM : IsOpenEmbedding fun p => (b p : M) := by
    refine ⟨IsEmbedding.subtypeVal.comp hb.isEmbedding, ?_⟩
    obtain ⟨O, hO, hOb⟩ := isOpen_induced_iff.1 hb.isOpen_range
    convert hO.inter hc.isClosed_left.isOpen_compl using 1
    ext y
    refine ⟨?_, fun ⟨hyO, hyA⟩ => ?_⟩
    · rintro ⟨p, rfl⟩
      exact ⟨hOb.superset (mem_range_self p), hsub p⟩
    · have hyB : y ∈ B := (eq_univ_iff_forall.1 hc.union_eq y).resolve_left hyA
      obtain ⟨p, hp⟩ := hOb.subset (show (⟨y, hyB⟩ : B) ∈ Subtype.val ⁻¹' O from hyO)
      exact ⟨p, congrArg Subtype.val hp⟩
  obtain ⟨A', B', hc'⟩ := h _ hbM
  refine ⟨Subtype.val ⁻¹' A', Subtype.val ⁻¹' B',
    { isOpenEmbedding := hb
      isClosed_left := hc'.isClosed_left.preimage continuous_subtype_val
      isClosed_right := hc'.isClosed_right.preimage continuous_subtype_val
      union_eq := by rw [← preimage_union, hc'.union_eq, preimage_univ]
      inter_eq := ?_
      mem_left_iff := hc'.mem_left_iff
      mem_right_iff := hc'.mem_right_iff }⟩
  rw [← preimage_inter, hc'.inter_eq]
  ext y
  exact ⟨fun ⟨q, hq⟩ => ⟨q, Subtype.ext hq⟩, fun ⟨q, hq⟩ => ⟨q, congrArg Subtype.val hq⟩⟩

end Manifold3.CyclicSurgery

end
