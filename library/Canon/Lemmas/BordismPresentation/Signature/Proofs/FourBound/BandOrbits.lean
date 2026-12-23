/-
The orbits of a band of saddles between two slices of a flow.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Double
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.BandFoot
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeChange

/-!
# The orbits of a band of saddles

Two invariant parts of a flow, left through two slices, differ by the cocores of finitely many
boxes whose sides are crossed by the orbits of the first slice. Every orbit of the first slice
reaches the second or ends at the centre of a box; the feet of the sides are tubes in the two
slices and the orbit map between the slices is defined off the cores.

## Main definitions

* `BordismPresentation.Signature.IsFlowBand`: the hypotheses.
* `BordismPresentation.Signature.exitTime`, `exitMap`: from the first slice to the second.

## Main results

* `BordismPresentation.Signature.IsFlowBand.mem_range_exit_iff`: the points which reach it.
* `BordismPresentation.Signature.IsFlowBand.exitMap_tube`: the exit map on a tube.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function
open Canon
open Canon.FlowHandle (boxFlow boxDomain boxOrbits boxExtend IsFlowBox)
open Canon.BorromeanTubes (squeeze)
open Canon.Link (discFlip)

noncomputable section

attribute [local instance] finrank_real_complex_fact'

namespace BordismPresentation.Signature

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] {o : Manifold.Orientation (𝓡 4) X}
  {V : X → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → X → X} {A K A' K' : Set X}
  {Y Y' : BordismB.ClosedOrientedManifold 3} {κ : Y.carrier → X} {κ' : Y'.carrier → X}
  {J : Type} {c : J → ℂ × ℂ → X}

namespace IsFlowEnd

variable (h : IsFlowEnd φ V o A K κ)
include h

/-- The orbit map is an injective local diffeomorphism. -/
theorem isLocalDiffeomorph_orbitPoint :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (orbitPoint φ κ) :=
  isLocalDiffeomorph_orbits h.isFlow h.slice

/-- The orbits lie in the part. -/
theorem range_orbitPoint_subset : range (orbitPoint φ κ) ⊆ A :=
  range_subset_iff.2 fun p => h.flow_mem _ (h.mem p.2) p.1

/-- The orbits are invariant. -/
theorem flow_mem_range_orbitPoint {x : X} (hx : x ∈ range (orbitPoint φ κ)) (t : ℝ) :
    φ t x ∈ range (orbitPoint φ κ) := by
  obtain ⟨p, rfl⟩ := hx
  exact ⟨(t + p.1, p.2), h.isFlow.map_add _ _ _⟩

/-- Being on the orbits does not change along an orbit. -/
theorem flow_mem_range_orbitPoint_iff {x : X} (t : ℝ) :
    φ t x ∈ range (orbitPoint φ κ) ↔ x ∈ range (orbitPoint φ κ) :=
  ⟨fun hx => h.isFlow.neg_apply t x ▸ h.flow_mem_range_orbitPoint hx (-t),
    fun hx => h.flow_mem_range_orbitPoint hx t⟩

/-- A fixed point is on no orbit. -/
theorem notMem_range_of_fixed {x : X} (hx : ∀ t, φ t x = x) :
    x ∉ range (orbitPoint φ κ) := by
  rintro ⟨⟨s, y⟩, rfl⟩
  have := h.injective (a₁ := (1 + s, y)) (a₂ := (s, y))
    ((h.isFlow.map_add _ _ _).trans (hx 1))
  simpa using congrArg Prod.fst this

/-- An orbit which tends to a fixed point of the part does not leave the compact part. -/
theorem notMem_range_of_tendsto {x p : X} (hp : p ∈ A) (hfix : ∀ t, φ t p = p)
    (hlim : Tendsto (fun t => φ t x) atTop (𝓝 p)) : x ∉ range (orbitPoint φ κ) := by
  rintro ⟨⟨s, y⟩, rfl⟩
  have hev : ∀ᶠ t in atTop, φ t (orbitPoint φ κ (s, y)) ∈ (K \ range κ)ᶜ := by
    filter_upwards [eventually_ge_atTop (-s)] with t ht
    have hm : orbitPoint φ κ (t + s, y) ∈
        (fun p : ℝ × Y.carrier => φ p.1 (κ p.2)) '' {p | 0 ≤ p.1} :=
      mem_image_of_mem _ (show (0 : ℝ) ≤ t + s by linarith)
    rw [h.image_ge 0, neg_zero] at hm
    have hm2 := hm.2
    rw [mem_preimage, h.isFlow.map_zero] at hm2
    exact (h.isFlow.map_add t s (κ y)) ▸ hm2
  have hpS := h.isOpen_diff.isClosed_compl.mem_of_tendsto hlim hev
  have hm : p ∈ A ∩ φ (-0) ⁻¹' (K \ range κ)ᶜ :=
    ⟨hp, by simpa [h.isFlow.map_zero] using hpS⟩
  rw [← h.image_ge 0] at hm
  obtain ⟨q, -, hq⟩ := hm
  exact h.notMem_range_of_fixed hfix ⟨q, hq⟩

/-- The points of the part off the orbits form a compact set. -/
theorem isCompact_diff_range [T2Space X] : IsCompact (A \ range (orbitPoint φ κ)) := by
  have e : A \ range (orbitPoint φ κ) = K \ range (orbitPoint φ κ) := by
    refine Subset.antisymm (fun x hx => ⟨?_, hx.2⟩) fun x hx => ⟨h.subset hx.1, hx.2⟩
    by_contra hn
    exact hx.2 (h.mem_range hx.1 (t := 0) (by rwa [h.isFlow.map_zero]))
  exact e ▸ h.isCompact.diff h.isLocalDiffeomorph_orbitPoint.isOpen_range

/-- An invariant compact set of the part meets no orbit. -/
theorem notMem_range_of_isCompact [T2Space X] {S : Set X} (hS : IsCompact S) (hSA : S ⊆ A)
    (hinv : ∀ x ∈ S, ∀ t, φ t x ∈ S) {x : X} (hx : x ∈ S) :
    x ∉ range (orbitPoint φ κ) := by
  rintro ⟨⟨s, y⟩, rfl⟩
  let F : ℕ → Set X := fun n => S ∩ φ (-(n : ℝ)) ⁻¹' (K \ range κ)ᶜ
  have hF : ∀ n, F n = S ∩ (fun p : ℝ × Y.carrier => φ p.1 (κ p.2)) '' {p | (n : ℝ) ≤ p.1} :=
    fun n => by rw [h.image_ge, ← inter_assoc, inter_eq_left.2 hSA]
  have hcl : ∀ n, IsClosed (F n) := fun n => hS.isClosed.inter
    (h.isOpen_diff.isClosed_compl.preimage (h.isFlow.contMDiff_time _).continuous)
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
    (fun n => by
      rw [hF, hF]
      exact inter_subset_inter_right _ (image_mono fun p hp =>
        show (n : ℝ) ≤ p.1 from (Nat.cast_le.2 n.le_succ).trans hp))
    (fun n => by
      rw [hF]
      refine ⟨orbitPoint φ κ (n, y), ?_, (n, y), le_refl (n : ℝ), rfl⟩
      have := hinv _ hx (n - s)
      rwa [orbitPoint, ← h.isFlow.map_add, sub_add_cancel] at this)
    (hS.inter_right ((h.isOpen_diff.isClosed_compl.preimage
      (h.isFlow.contMDiff_time _).continuous))) hcl
  obtain ⟨q, -, hq⟩ := ((hF 0).subset (mem_iInter.1 hz 0)).2
  obtain ⟨n, hn⟩ := exists_nat_gt q.1
  obtain ⟨q', hq', he⟩ := ((hF n).subset (mem_iInter.1 hz n)).2
  rw [h.injective (he.trans hq.symm)] at hq'
  exact not_le.2 hn hq'

end IsFlowEnd

/-- The part `A'` is the part `A` with the cocores of the boxes `c`, whose sides are crossed once
by the orbits of the slice `κ`; an orbit of `κ` reaches the slice `κ'` or ends at a centre, and
the cocores reach `κ'`. -/
structure IsFlowBand (φ : ℝ → X → X) (A A' : Set X) (κ : Y.carrier → X) (κ' : Y'.carrier → X)
    (c : J → ℂ × ℂ → X) : Prop where
  isFlowBox : ∀ j, IsFlowBox φ (c j)
  disjoint : Pairwise fun i j => Disjoint (c i '' boxDomain) (c j '' boxDomain)
  subset : A ⊆ A'
  diff_eq : A' \ A = ⋃ j, range fun y : ℂ => boxExtend φ (c j) (0, y)
  side_mem : ∀ j u w, ‖u‖ = 1 → ‖w‖ < 2 → ∃ t y, φ t (κ y) = c j (u, w)
  side_once : ∀ i j, ∀ p p' : ℂ × ℂ, ‖p.1‖ = 1 → ‖p.2‖ ≤ 1 → ‖p'.1‖ = 1 → ‖p'.2‖ ≤ 1 →
    ∀ t, φ t (c i p) = c j p' → i = j ∧ p = p'
  reach : ∀ y, (∃ t y', φ t (κ y) = κ' y') ∨ ∃ j u, ‖u‖ = 1 ∧ ∃ t, φ t (κ y) = c j (u, 0)
  cocore : ∀ j u, ‖u‖ = 1 → ∃ t y', φ t (c j (0, u)) = κ' y'

/-- The time in which the orbit of a point of the first slice reaches the second. -/
def exitTime [Nonempty Y'.carrier] (φ : ℝ → X → X) (κ : Y.carrier → X) (κ' : Y'.carrier → X)
    (y : Y.carrier) : ℝ :=
  -(invFun (orbitPoint φ κ') (κ y)).1

/-- The point of the second slice which the orbit of a point of the first reaches. -/
def exitMap [Nonempty Y'.carrier] (φ : ℝ → X → X) (κ : Y.carrier → X) (κ' : Y'.carrier → X)
    (y : Y.carrier) : Y'.carrier :=
  (invFun (orbitPoint φ κ') (κ y)).2

/-- The coordinates of the feet of the other sides, the time reversed. -/
def cofootCoord [Nonempty Y'.carrier] (φ : ℝ → X → X) (κ' : Y'.carrier → X) (c : ℂ × ℂ → X)
    (q : Circle × ℂ) : ℝ × Y'.carrier :=
  sideCoord (fun t => φ (-t)) κ' (c ∘ Prod.swap) q

omit [IsManifold (𝓡 4) ∞ X] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] in
/-- The orbits of the reversed flow are those of the flow. -/
theorem range_orbitPoint_reverse :
    range (orbitPoint (fun t => φ (-t)) κ') = range (orbitPoint φ κ') := by
  ext x
  constructor
  · rintro ⟨⟨t, y⟩, rfl⟩
    exact ⟨(-t, y), rfl⟩
  · rintro ⟨⟨t, y⟩, rfl⟩
    exact ⟨(-t, y), congrArg (fun s => φ s (κ' y)) (neg_neg t)⟩

omit [IsManifold (𝓡 4) ∞ X] in
/-- The orbit map of the reversed flow is a local diffeomorphism when that of the flow is. -/
theorem isLocalDiffeomorph_orbitPoint_reverse
    (hE : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (orbitPoint φ κ')) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (orbitPoint (fun t => φ (-t)) κ') :=
  fun p => IsLocalDiffeomorphAt.comp (𝓡 4) X (Filling.isLocalDiffeomorph_flip p) (hE _)

namespace IsFlowBand

variable (hA : IsFlowEnd φ V o A K κ) (hA' : IsFlowEnd φ V o A' K' κ')
  (h : IsFlowBand φ A A' κ κ' c)

include h in
/-- The flow on a cocore is the dilation. -/
theorem flow_cocore (hφ : IsFlowOf φ V) (j : J) (y : ℂ) (t : ℝ) :
    φ t (boxExtend φ (c j) (0, y)) = boxExtend φ (c j) (0, Real.exp t • y) := by
  rw [(h.isFlowBox j).flow_boxExtend hφ (by simp [boxOrbits])]
  simp

include h in
/-- A centre is fixed. -/
theorem flow_centre (hφ : IsFlowOf φ V) (j : J) (t : ℝ) : φ t (c j 0) = c j 0 := by
  have e : boxExtend φ (c j) (0, 0) = c j 0 :=
    (h.isFlowBox j).boxExtend_of_mem hφ (by simp [boxOrbits]) (by simp [boxDomain])
  rw [← e, h.flow_cocore hφ, smul_zero]

omit [IsManifold (𝓡 4) ∞ X] in
include h in
/-- The cocores lie outside the first part and inside the second. -/
theorem cocore_mem (j : J) (y : ℂ) : boxExtend φ (c j) (0, y) ∈ A' \ A :=
  h.diff_eq.symm.subset (mem_iUnion.2 ⟨j, y, rfl⟩)

include h in
/-- The cocores are embedded and disjoint. -/
theorem cocore_injective (hφ : IsFlowOf φ V) {i j : J} {y y' : ℂ}
    (he : boxExtend φ (c i) (0, y) = boxExtend φ (c j) (0, y')) : i = j ∧ y = y' := by
  obtain ⟨a, ha, ha'⟩ : ∃ a : ℝ, ‖Real.exp a • y‖ < 2 ∧ ‖Real.exp a • y'‖ < 2 := by
    refine ⟨-Real.log (‖y‖ + ‖y'‖ + 1), ?_, ?_⟩ <;>
    · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg,
        Real.exp_log (by positivity), inv_mul_lt_iff₀ (by positivity)]
      linarith [norm_nonneg y, norm_nonneg y']
  have hm : ∀ {z : ℂ}, ‖z‖ < 2 → ((0, z) : ℂ × ℂ) ∈ boxDomain := fun hz => ⟨by simp, hz⟩
  have he' : c i (0, Real.exp a • y) = c j (0, Real.exp a • y') := by
    rw [← (h.isFlowBox i).boxExtend_of_mem hφ (by simp [boxOrbits]) (hm ha),
      ← (h.isFlowBox j).boxExtend_of_mem hφ (by simp [boxOrbits]) (hm ha'),
      ← h.flow_cocore hφ, ← h.flow_cocore hφ, he]
  obtain rfl : i = j := by
    by_contra hne
    exact disjoint_left.1 (h.disjoint hne) (mem_image_of_mem _ (hm ha)) ⟨_, hm ha', he'.symm⟩
  exact ⟨rfl, smul_right_injective ℂ (Real.exp_pos a).ne'
    (congrArg Prod.snd ((h.isFlowBox i).injOn (hm ha) (hm ha') he'))⟩

include hA h in
/-- A cocore is on no orbit of the first slice. -/
theorem cocore_notMem_range (j : J) (y : ℂ) :
    boxExtend φ (c j) (0, y) ∉ range (orbitPoint φ κ) :=
  fun hm => (h.cocore_mem j y).2 (hA.range_orbitPoint_subset hm)

omit [IsManifold (𝓡 4) ∞ X] in
include h in
/-- The sides are crossed by the orbits of the first slice. -/
theorem sidePoint_mem_range (j : J) (q : Circle × ℂ) :
    c j (sidePoint q) ∈ range (orbitPoint φ κ) := by
  obtain ⟨t, y, he⟩ := h.side_mem j _ _ (norm_sidePoint q).1
    ((norm_sidePoint q).2.trans one_lt_two)
  exact ⟨(t, y), he⟩

variable [Nonempty Y.carrier]

omit [IsManifold (𝓡 4) ∞ X] in
include h in
/-- The foot of a side, moved for its time, is at the side. -/
theorem flow_foot (j : J) (q : Circle × ℂ) :
    φ (sideCoord φ κ (c j) q).1 (κ (sideCoord φ κ (c j) q).2) = c j (sidePoint q) :=
  orbitPoint_sideCoord (h.sidePoint_mem_range j q)

include hA h in
/-- The feet of the sides are embedded and disjoint. -/
theorem foot_injective {i j : J} {q q' : Circle × ℂ}
    (he : (sideCoord φ κ (c i) q).2 = (sideCoord φ κ (c j) q').2) : i = j ∧ q = q' := by
  have e : φ ((sideCoord φ κ (c j) q').1 + -(sideCoord φ κ (c i) q).1) (c i (sidePoint q)) =
      c j (sidePoint q') := by
    rw [← h.flow_foot i q, hA.isFlow.map_add, hA.isFlow.neg_apply, he]
    exact h.flow_foot j q'
  obtain ⟨h₁, h₂⟩ := h.side_once i j _ _ (norm_sidePoint q).1 (norm_sidePoint q).2.le
    (norm_sidePoint q').1 (norm_sidePoint q').2.le _ e
  exact ⟨h₁, injective_sidePoint h₂⟩

include hA h in
/-- The feet of a side are an open tube. -/
theorem isLocalDiffeomorph_foot (j : J) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ fun q => (sideCoord φ κ (c j) q).2 :=
  isLocalDiffeomorph_sideCoord_snd hA.isFlow hA.isLocalDiffeomorph_orbitPoint hA.injective
    (h.isFlowBox j) (h.sidePoint_mem_range j)

include hA h in
/-- The feet of a side are an open embedding. -/
theorem isOpenEmbedding_foot (j : J) :
    Topology.IsOpenEmbedding fun q => (sideCoord φ κ (c j) q).2 :=
  .of_continuous_injective_isOpenMap (h.isLocalDiffeomorph_foot hA j).isLocalHomeomorph.continuous
    (fun _ _ he => (h.foot_injective hA he).2)
    (h.isLocalDiffeomorph_foot hA j).isLocalHomeomorph.isOpenMap

variable (φ κ c) in
/-- The cores: the feet of the points which flow into the centres. -/
def cores : Set Y.carrier := ⋃ j, coreCircle fun q => (sideCoord φ κ (c j) q).2

include hA h in
/-- A foot is on a core only when it is one of a core. -/
theorem foot_mem_cores_iff {j : J} {q : Circle × ℂ} :
    (sideCoord φ κ (c j) q).2 ∈ cores φ κ c ↔ q.2 = 0 := by
  refine ⟨fun hm => ?_, fun hq => mem_iUnion.2 ⟨j, q.1, ?_⟩⟩
  · obtain ⟨i, z, hz⟩ := mem_iUnion.1 hm
    exact ((Prod.ext_iff.1 (h.foot_injective hA hz).2).2).symm
  · show (sideCoord φ κ (c j) (q.1, 0)).2 = _
    rw [show ((q.1, 0) : Circle × ℂ) = q from Prod.ext rfl hq.symm]

include hA hA' h in
/-- Exactly the points off the cores reach the second slice. -/
theorem mem_range_exit_iff (y : Y.carrier) :
    κ y ∈ range (orbitPoint φ κ') ↔ y ∉ cores φ κ c := by
  have hφ := hA.isFlow
  constructor
  · intro hy hm
    obtain ⟨j, z, rfl⟩ := mem_iUnion.1 hm
    rw [← hA'.flow_mem_range_orbitPoint_iff (sideCoord φ κ (c j) (z, 0)).1, h.flow_foot] at hy
    have hd : ((0 : ℂ × ℂ)) ∈ boxDomain := by simp [boxDomain]
    refine hA'.notMem_range_of_tendsto (p := c j 0) ?_ (h.flow_centre hφ j) ?_ hy
    · have e : boxExtend φ (c j) (0, 0) = c j 0 :=
        (h.isFlowBox j).boxExtend_of_mem hφ (by simp [boxOrbits]) hd
      exact e ▸ (h.cocore_mem j 0).1
    · have := (h.isFlowBox j)
      have hz0 : sidePoint (z, 0) = ((z : ℂ), 0) :=
        Prod.ext rfl (Canon.BorromeanTubes.squeeze_zero 1)
      rw [hz0]
      have hcont : ContinuousAt (c j) 0 :=
        (this.isLocalDiffeomorphAt 0 hd).contMDiffAt.continuousAt
      have hlin : Tendsto (fun t : ℝ => boxFlow t ((z : ℂ), (0 : ℂ))) atTop (𝓝 0) := by
        simp only [Canon.FlowHandle.boxFlow_apply, smul_zero]
        exact Tendsto.prodMk_nhds
          (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.smul_const (z : ℂ))
          tendsto_const_nhds
      refine (hcont.tendsto.comp hlin).congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      refine (this.flow_eq _ (hz0 ▸ sidePoint_mem _) t ⟨?_, by simp⟩).symm
      simp only [Canon.FlowHandle.boxFlow_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Circle.norm_coe, mul_one]
      exact (Real.exp_le_one_iff.2 (neg_nonpos.2 ht)).trans_lt one_lt_two
  · intro hy
    rcases h.reach y with ⟨t, y', he⟩ | ⟨j, u, hu, t, he⟩
    · exact ⟨(-t, y'), (congrArg (φ (-t)) he).symm.trans (hφ.neg_apply _ _)⟩
    · refine absurd ?_ hy
      let z : Circle := ⟨u, mem_sphere_zero_iff_norm.2 hu⟩
      have e : orbitPoint φ κ (t, y) = orbitPoint φ κ (sideCoord φ κ (c j) (z, 0)) := by
        refine Eq.trans ?_ (h.flow_foot j (z, 0)).symm
        rw [orbitPoint, he]
        exact congrArg (c j) (Prod.ext rfl (Canon.BorromeanTubes.squeeze_zero 1).symm)
      exact mem_iUnion.2 ⟨j, z, (Prod.ext_iff.1 (hA.injective e)).2.symm⟩

variable [Nonempty Y'.carrier]

include hA hA' h in
/-- The exit map and time. -/
theorem flow_exit {y : Y.carrier} (hy : y ∉ cores φ κ c) :
    φ (exitTime φ κ κ' y) (κ y) = κ' (exitMap φ κ κ' y) := by
  have e : orbitPoint φ κ' (invFun (orbitPoint φ κ') (κ y)) = κ y :=
    invFun_eq ((h.mem_range_exit_iff hA hA' y).2 hy)
  conv_lhs => rw [← e]
  exact hA.isFlow.neg_apply _ _

omit [Nonempty Y'.carrier] in
include hA hA' h in
/-- The other sides are crossed by the orbits of the second slice. -/
theorem coside_mem_range (j : J) (q : Circle × ℂ) :
    c j (sidePoint q).swap ∈ range (orbitPoint φ κ') := by
  by_cases hq : q.2 = 0
  · obtain ⟨t, y', he⟩ := h.cocore j q.1 (Circle.norm_coe _)
    refine (hA'.flow_mem_range_orbitPoint_iff t).1 ?_
    rw [show (sidePoint q).swap = (0, (q.1 : ℂ)) by
      simp [sidePoint, hq, Canon.BorromeanTubes.squeeze_zero]]
    exact ⟨(0, y'), (hA.isFlow.map_zero _).trans he.symm⟩
  · have hq' := exchangeCircles_snd_ne_zero hq
    have e := flow_sidePoint (φ := φ) (h.isFlowBox j) hq'
    rw [exchangeCircles_exchangeCircles hq] at e
    rw [← e, hA'.flow_mem_range_orbitPoint_iff, ← h.flow_foot,
      hA'.flow_mem_range_orbitPoint_iff, h.mem_range_exit_iff hA hA',
      h.foot_mem_cores_iff hA]
    exact hq'

include hA hA' h in
/-- The other side, moved for its time, is at its foot. -/
theorem flow_cofoot (j : J) (q : Circle × ℂ) :
    φ (cofootCoord φ κ' (c j) q).1 (c j (sidePoint q).swap) =
      κ' (cofootCoord φ κ' (c j) q).2 := by
  have e := orbitPoint_sideCoord (φ := fun t => φ (-t)) (c := c j ∘ Prod.swap) (q := q) (κ := κ')
    (range_orbitPoint_reverse.symm ▸ h.coside_mem_range hA hA' j q)
  conv_lhs => rw [← show _ = c j (sidePoint q).swap from e]
  show φ _ (φ (-_) _) = _
  rw [← hA.isFlow.map_add, cofootCoord, add_neg_cancel, hA.isFlow.map_zero]

include hA hA' h in
/-- The exit map and time on a tube off its core. -/
theorem exitMap_tube (j : J) {q : Circle × ℂ} (hq : q.2 ≠ 0) :
    exitMap φ κ κ' (sideCoord φ κ (c j) q).2 = (cofootCoord φ κ' (c j) (exchangeCircles q)).2 ∧
      exitTime φ κ κ' (sideCoord φ κ (c j) q).2 = (sideCoord φ κ (c j) q).1 + crossTime q +
        (cofootCoord φ κ' (c j) (exchangeCircles q)).1 := by
  set y := (sideCoord φ κ (c j) q).2
  set a := (sideCoord φ κ (c j) q).1 + crossTime q +
    (cofootCoord φ κ' (c j) (exchangeCircles q)).1 with ha
  have e : κ' (cofootCoord φ κ' (c j) (exchangeCircles q)).2 = φ a (κ y) := by
    rw [← h.flow_cofoot hA hA', ← flow_sidePoint (φ := φ) (h.isFlowBox j) hq, ← h.flow_foot,
      ← hA.isFlow.map_add, ← hA.isFlow.map_add, ha]
    congr 1
    ring
  have hy : orbitPoint φ κ' (-a, (cofootCoord φ κ' (c j) (exchangeCircles q)).2) = κ y := by
    rw [orbitPoint, e, hA.isFlow.neg_apply]
  have hinv : invFun (orbitPoint φ κ') (orbitPoint φ κ'
      (-a, (cofootCoord φ κ' (c j) (exchangeCircles q)).2)) =
        (-a, (cofootCoord φ κ' (c j) (exchangeCircles q)).2) :=
    leftInverse_invFun hA'.injective _
  constructor
  · rw [exitMap, ← hy]
    exact (congrArg Prod.snd hinv :)
  · rw [exitTime, ← hy]
    exact (congrArg (fun p : ℝ × Y'.carrier => -p.1) hinv).trans (neg_neg a)

omit [IsManifold (𝓡 4) ∞ X] [Nonempty Y.carrier] [Nonempty Y'.carrier] in
include h in
/-- Conjugating the second planes of some boxes gives a band again. -/
theorem comp_discFlip (b : J → Bool) :
    IsFlowBand φ A A' κ κ' fun j p => c j (p.1, discFlip (b j) p.2) := by
  have hn : ∀ j z, ‖discFlip (b j) z‖ = ‖z‖ := fun j z => by
    cases b j <;> simp [discFlip]
  have hd : ∀ j p, p ∈ boxDomain → ((p.1, discFlip (b j) p.2) : ℂ × ℂ) ∈ boxDomain :=
    fun j p hp => ⟨hp.1, (hn j p.2).trans_lt hp.2⟩
  have hbox : ∀ j, IsFlowBox φ fun p => c j (p.1, discFlip (b j) p.2) := fun j =>
    { isLocalDiffeomorphAt := fun p hp =>
        (((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr (discFlip (b j))).toDiffeomorph
          |>.isLocalDiffeomorph p).comp (𝓡 4) X ((h.isFlowBox j).isLocalDiffeomorphAt _ (hd j p hp))
      injOn := fun p hp q hq he => by
        have := (h.isFlowBox j).injOn (hd j p hp) (hd j q hq) he
        exact Prod.ext (Prod.ext_iff.1 this).1 ((discFlip (b j)).injective (Prod.ext_iff.1 this).2)
      flow_eq := fun p hp t ht => by
        have e : boxFlow t ((p.1, discFlip (b j) p.2) : ℂ × ℂ) =
            ((boxFlow t p).1, discFlip (b j) (boxFlow t p).2) := by
          simp only [Canon.FlowHandle.boxFlow_apply, map_smul]
        rw [(h.isFlowBox j).flow_eq _ (hd j p hp) t (e ▸ hd j _ ht), e] }
  have hext : ∀ j y, boxExtend φ (fun p => c j (p.1, discFlip (b j) p.2)) (0, y) =
      boxExtend φ (c j) (0, discFlip (b j) y) := fun j y => by
    simp only [boxExtend, Canon.FlowHandle.boxShift, hn, Canon.FlowHandle.boxFlow_apply, map_smul]
  refine ⟨hbox, fun i j hij => (h.disjoint hij).mono ?_ ?_, h.subset, ?_, fun j u w hu hw =>
    h.side_mem j u _ hu ((hn j w).trans_lt hw), fun i j p p' h₁ h₂ h₃ h₄ t he => ?_, fun y => ?_,
    fun j u hu => h.cocore j _ ((hn j u).trans hu)⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact mem_image_of_mem _ (hd i p hp)
  · rintro _ ⟨p, hp, rfl⟩
    exact mem_image_of_mem _ (hd j p hp)
  · rw [h.diff_eq]
    refine iUnion_congr fun j => ?_
    simp only [hext]
    exact ((discFlip (b j)).surjective.range_comp fun y => boxExtend φ (c j) (0, y)).symm
  · obtain ⟨rfl, e⟩ := h.side_once i j (p.1, discFlip (b i) p.2) (p'.1, discFlip (b j) p'.2)
      h₁ (by rwa [hn]) h₃ (by rwa [hn]) t he
    exact ⟨rfl, Prod.ext (Prod.ext_iff.1 e).1
      ((discFlip (b i)).injective (Prod.ext_iff.1 e).2)⟩
  · rcases h.reach y with hy | ⟨j, u, hu, hy⟩
    · exact .inl hy
    · refine .inr ⟨j, u, hu, ?_⟩
      simpa using hy

end IsFlowBand

end BordismPresentation.Signature

end
