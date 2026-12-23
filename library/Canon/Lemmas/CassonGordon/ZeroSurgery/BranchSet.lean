import Canon.Knot.Complement
import Canon.Knot.SmoothCyclicBranchedCover
import Canon.Lemmas.Covering.FibreIndex
import Canon.Lemmas.SingularHomology.KnotComplement
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.GroupTheory.Index

/-!
# The preimage of the branch knot in a smooth cyclic branched cover

An `n`-fold smooth cyclic branched cover has `n` points over a point off the knot, and one point
over each point of the knot: near two different points over the same point of the knot there
would be `2 n` preimages of a nearby point off the knot.

## Main results

* `Knot.IsSmoothCyclicBranchedCover.ncard_fiber`: the number of sheets.
* `Knot.IsSmoothCyclicBranchedCover.injOn_preimage_carrier`: one point over each point of the knot.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter

noncomputable section

namespace CassonGordon

/-- If the abelianisation is infinite cyclic, the classes that are `n`-th powers form a subgroup
of index `n`. -/
theorem index_kerModPow {G : Type*} [Group G] (φ : Abelianization G ≃* Multiplicative ℤ) (n : ℕ) :
    (Abelianization.kerModPow G n).index = n := by
  have hr : (powMonoidHom n : Abelianization G →* Abelianization G).range.map φ.toMonoidHom =
      AddSubgroup.toSubgroup (AddSubgroup.zmultiples (n : ℤ)) := by
    ext m
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨Multiplicative.toAdd (φ a), by simp [mul_comm]⟩
    · rintro ⟨k, hk⟩
      refine ⟨_, ⟨φ.symm (Multiplicative.ofAdd k), rfl⟩, ?_⟩
      apply Multiplicative.toAdd.injective
      simpa [mul_comm] using hk
  rw [Abelianization.kerModPow, Subgroup.index_comap_of_surjective _
    (QuotientGroup.mk_surjective (s := commutator G)),
    ← Subgroup.index_map_equiv _ φ,
    show (φ : Abelianization G →* Multiplicative ℤ) = φ.toMonoidHom from rfl, hr,
    AddSubgroup.index_toSubgroup, Int.index_zmultiples,
    Int.natAbs_natCast]

section BranchingChart

variable {E E' H H' M X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace X] [ChartedSpace H' X]
  [IsManifold J ∞ X] {p : M → X} {B : Set X} {x : M}
  {n : ℕ}

/-- Arbitrarily near a point of branching index `n`, the points near its image that lie off the
branch set have `n` preimages. -/
theorem eventually_exists_finset_preimage (h : HasSmoothBranchingIndex ℝ I J p B x n) {U : Set M}
    (hU : U ∈ 𝓝 x) :
    ∀ᶠ z in 𝓝 (p x), z ∉ B → ∃ s : Finset M, s.card = n ∧ ∀ m ∈ s, m ∈ U ∧ p m = z := by
  obtain ⟨hn, e, e', hx, he, he', hmaps, he0, hform, hB⟩ := h
  have hx' : p x ∈ e'.source := hmaps hx
  have h0 : e' (p x) = (0, 0) := by rw [hform x hx, he0, zero_pow hn.ne']
  have hct : e.target ∈ 𝓝 ((0 : ℂ), (0 : ℝ)) := by
    rw [← he0]; exact e.open_target.mem_nhds (e.map_source' hx)
  have hpre : e.target ∩ e.invFun ⁻¹' U ∈ 𝓝 ((0 : ℂ), (0 : ℝ)) := by
    refine inter_mem hct ?_
    have hc : ContinuousAt e.invFun ((0 : ℂ), (0 : ℝ)) :=
      e.contMDiffOn_invFun.continuousOn.continuousAt hct
    exact hc.preimage_mem_nhds (by rw [← he0, e.left_inv' hx]; exact hU)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hpre
  have hc' : ContinuousAt e' (p x) :=
    e'.contMDiffOn_toFun.continuousOn.continuousAt (e'.open_source.mem_nhds hx')
  filter_upwards [e'.open_source.mem_nhds hx',
    hc'.preimage_mem_nhds (t := ball (0 : ℂ) (ε ^ n) ×ˢ ball (0 : ℝ) ε) (by
      rw [h0]
      exact prod_mem_nhds (ball_mem_nhds _ (pow_pos hε n)) (ball_mem_nhds _ hε))]
    with z hz hzb hzB
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (e' z).1 hn
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hzB ((hB z hz).2 (by rw [← hw, zero_pow hn.ne']))
  have hwε : ‖w‖ < ε := by
    refine lt_of_pow_lt_pow_left₀ n hε.le ?_
    rw [← norm_pow, hw]
    exact mem_ball_zero_iff.1 hzb.1
  have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
  set ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hnorm : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hn.ne'
  let g : Fin n → ℂ × ℝ := fun k => (w * ζ ^ (k : ℕ), (e' z).2)
  have hg : ∀ k, g k ∈ e.target ∩ e.invFun ⁻¹' U := fun k => hball (by
    have hd : ‖g k‖ < ε := by
      rw [Prod.norm_def]
      refine max_lt ?_ (mem_ball_zero_iff.1 hzb.2)
      simpa [g, hnorm] using hwε
    exact mem_ball_zero_iff.2 hd)
  have hinj : Function.Injective fun k => e.invFun (g k) := fun a b hab => by
    have h1 : g a = g b := by
      rw [← e.right_inv' (hg a).1, ← e.right_inv' (hg b).1]
      exact congrArg _ hab
    exact Fin.ext (hζ.pow_inj a.2 b.2 (mul_left_cancel₀ hw0 (congrArg Prod.fst h1)))
  classical
  refine ⟨Finset.univ.image fun k => e.invFun (g k),
    by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin], ?_⟩
  intro m hm
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hm
  have hs := e.map_target' (hg k).1
  refine ⟨(hg k).2, e'.injOn (hmaps hs) hz ?_⟩
  have hr : e (e.invFun (g k)) = g k := e.right_inv' (hg k).1
  rw [hform _ hs, hr]
  exact Prod.ext (by simp [g, mul_pow, pow_right_comm _ (k : ℕ) n, hζ.pow_eq_one, hw]) rfl

/-- Points off the branch set come arbitrarily near the image of a point with a branching
index. -/
theorem frequently_notMem (h : HasSmoothBranchingIndex ℝ I J p B x n) :
    ∃ᶠ z in 𝓝 (p x), z ∉ B := by
  obtain ⟨hn, e, e', hx, he, he', hmaps, he0, hform, hB⟩ := h
  have hx' : p x ∈ e'.source := hmaps hx
  have h0 : e' (p x) = (0, 0) := by rw [hform x hx, he0, zero_pow hn.ne']
  refine Filter.frequently_iff.2 fun {W} hW => ?_
  have ht : e'.target ∈ 𝓝 (e' (p x)) := e'.open_target.mem_nhds (e'.map_source' hx')
  have hc : ContinuousAt e'.invFun (e' (p x)) :=
    e'.contMDiffOn_invFun.continuousOn.continuousAt ht
  have hinv : e'.invFun (e' (p x)) = p x := e'.left_inv' hx'
  have hV := inter_mem ht (hc.preimage_mem_nhds (hinv.symm ▸ hW))
  rw [h0] at hV
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
  have hd : dist (((ε / 2 : ℝ) : ℂ), (0 : ℝ)) ((0 : ℂ), (0 : ℝ)) < ε := by
    simp [Prod.dist_eq, abs_of_pos hε, hε]
  have hmem := hball hd
  refine ⟨_, hmem.2, fun hb => ?_⟩
  have h1 := (hB _ (e'.map_target' hmem.1)).1 hb
  have h2 : e' (e'.invFun (((ε / 2 : ℝ) : ℂ), (0 : ℝ))) = (((ε / 2 : ℝ) : ℂ), (0 : ℝ)) :=
    e'.right_inv' hmem.1
  rw [h2] at h1
  exact absurd (Complex.ofReal_eq_zero.1 h1) (by positivity)

end BranchingChart

end CassonGordon

namespace Knot

/-- The carrier of a knot is the range of its parametrisation. -/
theorem Link.carrier_fin_one {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    (K : Link I X 1) : K.carrier = range (K 0) :=
  subset_antisymm (iUnion_subset fun i => by rw [Subsingleton.elim i 0])
    (subset_iUnion (fun i => range (K i)) 0)

/-- The complement of a smooth knot in the sphere has infinite cyclic first homology. -/
theorem Link.nonempty_mulEquiv_abelianization
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x : ↥K.carrierᶜ) :
    Nonempty (Abelianization (FundamentalGroup ↥K.carrierᶜ x) ≃* Multiplicative ℤ) := by
  revert x
  rw [K.carrier_fin_one]
  intro x
  obtain ⟨φ⟩ :=
    SingularHomology.nonempty_abelianization_fundamentalGroup_compl_range_addEquiv_of_periodic
    (Homeomorph.refl _) (K.periodic 0) (K.contMDiff 0).continuous
    (fun s t h => (K.injective h).2) x
  exact ⟨AddEquiv.toMultiplicativeRight φ⟩

namespace IsSmoothCyclicBranchedCover

variable {n : ℕ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **The number of sheets**: a point off the knot has `n` preimages. -/
theorem ncard_fiber (h : IsSmoothCyclicBranchedCover n K o p) {x : M} (hx : p x ∉ K.carrier) :
    (p ⁻¹' {p x}).ncard = n := by
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  obtain ⟨φ⟩ := K.nonempty_mulEquiv_abelianization ⟨p x, hx⟩
  rw [h.1.isCoveringMapOn.ncard_preimage_eq_index_range_map K.isClosed_carrier.isOpen_compl
    h.1.continuous h.1.isConnected_preimage_compl ⟨x, hx⟩, h.1.range_map ⟨x, hx⟩]
  exact CassonGordon.index_kerModPow φ n

/-- **One point lies over each point of the knot.** -/
theorem injOn_preimage_carrier (h : IsSmoothCyclicBranchedCover n K o p) :
    InjOn p (p ⁻¹' K.carrier) := by
  intro x hx x' hx' heq
  by_contra hne
  have := h.1.t2Space
  obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ := t2_separation hne
  obtain ⟨hn, -⟩ := h.2.2.1 x hx
  have h1 := CassonGordon.eventually_exists_finset_preimage (h.2.2.1 x hx) (hU.mem_nhds hxU)
  have h2 := CassonGordon.eventually_exists_finset_preimage (h.2.2.1 x' hx') (hV.mem_nhds hxV)
  rw [← heq] at h2
  obtain ⟨z, hzK, hz1, hz2⟩ :=
    ((CassonGordon.frequently_notMem (h.2.2.1 x hx)).and_eventually (h1.and h2)).exists
  obtain ⟨s, hs, hs'⟩ := hz1 hzK
  obtain ⟨t, ht, ht'⟩ := hz2 hzK
  obtain ⟨m, hm⟩ := Finset.card_pos.1 (hs ▸ hn)
  have hcard := h.ncard_fiber (x := m) ((hs' m hm).2.symm ▸ hzK)
  rw [(hs' m hm).2] at hcard
  classical
  have hdisj : Disjoint s t := Finset.disjoint_left.2 fun a ha ha' =>
    Set.disjoint_left.1 hUV (hs' a ha).1 (ht' a ha').1
  have hsub : (↑(s ∪ t) : Set M) ⊆ p ⁻¹' {z} := fun a ha => by
    rcases Finset.mem_union.1 (Finset.mem_coe.1 ha) with ha | ha
    · exact (hs' a ha).2
    · exact (ht' a ha).2
  have hle := Set.ncard_le_ncard hsub (Set.finite_of_ncard_pos (hcard.symm ▸ hn))
  rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj, hs, ht, hcard] at hle
  omega

end IsSmoothCyclicBranchedCover

end Knot
