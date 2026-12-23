/-
Tests for cobordisms of links and split cobordisms.
-/
import Canon.InstantonFloer.SplitCobordism
import Canon.Lemmas.InstantonFloer.CircleCylinder
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.CutSurgeryModel
import Canon.Lemmas.Manifold3.ConnectedSum.MapsInto
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Tests for split cobordisms

* Cobordisms of links: the cylinder over a circle, the disc that caps a circle, the empty one and
  disjoint unions are cobordisms; a point outside the slab, an empty surface with non-empty ends,
  an isolated point, an open disc in the middle of the slab and a cylinder with a kink are none.
  Images under injective local diffeomorphisms are cobordisms.
* The balls: the connected sum along them is `Manifold3.IsConnectedSum` with orientations added;
  it is connected, and compact when the summands are; the sphere is the sum of two spheres along
  two hemispheres; a disjoint union and 3-space are no such sums.
* Split cobordisms: each is a cobordism between the two links in the sum, its links avoid the
  balls and it avoids the sphere that separates the summands.  In the sum of two 3-spheres the
  cylinder over a small circle is split, and so is a capping disc in one summand next to a
  cylinder in the other; the cylinder over a circle in the separating sphere is not, and a link
  that meets a ball has no split cobordism.
-/

noncomputable section

namespace SingularInstanton

namespace SplitCobordismSanity

open scoped Manifold ContDiff
open Metric
open CircleCylinder (circleSet)

/-- Euclidean 3-space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-! ### Cobordisms of links -/

section Surface

/-- The cylinder over a circle is a cobordism from it to itself. -/
theorem isLinkSurface_cylinder {r : ℝ} (hr : 0 < r) :
    IsLinkSurface (circleSet r) (circleSet r) (Set.Icc (0 : ℝ) 1 ×ˢ circleSet r) := by
  obtain ⟨L, hL⟩ := CircleCylinder.exists_link_circle hr
  refine ⟨⟨1, L, hL⟩, ⟨1, L, hL⟩, isCompact_Icc.prod (CircleCylinder.isCompact_circleSet r),
    fun p hp => hp.1, ⟨1, one_pos, fun t ht x => ⟨fun _ => ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩,
      fun _ => ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩⟩⟩, fun p hp ht => ?_⟩
  obtain ⟨Φ, hpΦ, hΦ, hΦs, hval⟩ := CircleCylinder.exists_chart hr hp.2
  let U : Set (ℝ × Space) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  refine ⟨Φ.restrOpen U hU, ⟨hpΦ, ht, trivial⟩, hΦ.mono Set.inter_subset_left,
    hΦs.mono Set.inter_subset_left, fun q hq => ?_⟩
  exact Iff.trans ⟨fun h => h.2, fun h => ⟨Set.Ioo_subset_Icc_self hq.2.1, h⟩⟩ (hval q hq.1)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y]

/-- With no links the empty surface is a cobordism. -/
theorem isLinkSurface_empty [IsManifold (𝓡 3) ∞ Y] [T2Space Y] :
    IsLinkSurface (∅ : Set Y) ∅ ∅ := by
  have L : Knot.Link (𝓡 3) Y 0 :=
    { toFun := Fin.elim0, contMDiff' := fun i => i.elim0, periodic' := fun i => i.elim0
      mfderiv_ne_zero' := fun i => i.elim0, injective' := fun i => i.elim0 }
  have hL : L.carrier = ∅ := by simp [Knot.Link.carrier]
  refine ⟨⟨0, L, hL⟩, ⟨0, L, hL⟩, isCompact_empty, fun p hp => hp.elim,
    ⟨1, one_pos, fun t _ x => ⟨fun _ => ⟨fun h => h.elim, fun h => h.elim⟩,
      fun _ => ⟨fun h => h.elim, fun h => h.elim⟩⟩⟩, fun p hp => hp.elim⟩

/-- **The slab.**  A point at the time `2` is no cobordism. -/
theorem not_isLinkSurface_outside :
    ¬ IsLinkSurface (∅ : Set Space) ∅ {((2 : ℝ), (0 : Space))} := fun h => by
  have h1 := h.2.2.2.1 _ rfl
  norm_num at h1

/-- **The ends.**  The empty surface is a cobordism of no circle to none only: neither the
incoming nor the outgoing end may be a circle. -/
theorem not_isLinkSurface_circle_empty :
    ¬ IsLinkSurface (circleSet 1) ∅ ∅ ∧ ¬ IsLinkSurface ∅ (circleSet 1) ∅ := by
  constructor <;> intro h <;> obtain ⟨ε, hε, he⟩ := h.2.2.2.2.1
  · exact ((he 0 ⟨le_rfl, zero_le_one⟩ (EuclideanSpace.single 0 1)).1 hε).2 (by simp [circleSet])
  · exact ((he 1 ⟨zero_le_one, le_rfl⟩ (EuclideanSpace.single 0 1)).2 (by linarith)).2
      (by simp [circleSet])

/-- **The interior.**  An isolated point in the middle of the slab is no surface. -/
theorem not_isLinkSurface_point :
    ¬ IsLinkSurface (∅ : Set Space) ∅ {((1 / 2 : ℝ), (0 : Space))} := fun h => by
  obtain ⟨Φ, hp, -, -, hval⟩ := h.2.2.2.2.2 _ rfl ⟨by norm_num, by norm_num⟩
  generalize ((1 / 2 : ℝ), (0 : Space)) = c at hp hval
  set u : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.single 0 1, 0)
  have hev : ∀ᶠ s : ℝ in nhds 0, Φ c + s • u ∈ Φ.target :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 (Φ c) (by simp))
      (Φ.open_target.mem_nhds (Φ.map_source hp))
  obtain ⟨s, hs, hs0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ)))).exists
  have ha := (hval _ hp).1 rfl
  have hv : Φ.symm (Φ c + s • u) = c := by
    refine (hval _ (Φ.map_target hs)).2 ?_
    rw [Φ.right_inv hs]
    simp [u, ha]
  have h1 := congrArg (fun w => w.1 0) (congrArg Φ hv)
  rw [Φ.right_inv hs] at h1
  simp [u] at h1
  exact hs0 h1

/-- **Compactness.**  An open disc in the middle of the slab is no cobordism. -/
theorem not_isLinkSurface_disc :
    ¬ IsLinkSurface (∅ : Set Space) ∅
      {p | p.1 = 1 / 2 ∧ p.2 0 ^ 2 + p.2 1 ^ 2 < 1 ∧ p.2 2 = 0} := fun h => by
  have hc := h.2.2.1.isClosed
  have hlim : Filter.Tendsto (fun s : ℝ => ((1 / 2 : ℝ), s • EuclideanSpace.single (0 : Fin 3) 1))
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds ((1 / 2 : ℝ), (EuclideanSpace.single 0 1 : Space))) :=
    ((continuous_const.prodMk (continuous_id.smul continuous_const)).tendsto' 1 _
      (by simp)).mono_left nhdsWithin_le_nhds
  have : (nhdsWithin (1 : ℝ) (Set.Ioo 0 1)).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]
    infer_instance
  have h1 := hc.mem_of_tendsto hlim (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    refine ⟨rfl, ?_, by simp⟩
    simp
    rw [abs_lt]
    exact ⟨by linarith [hs.1], hs.2⟩)
  simp at h1

/-- The union of two disjoint links is a link. -/
theorem exists_link_union {n m : ℕ} (L : Knot.Link (𝓡 3) Y n) (M : Knot.Link (𝓡 3) Y m)
    (hne : ∀ x, x ∈ L.carrier → x ∉ M.carrier) :
    ∃ (k : ℕ) (N : Knot.Link (𝓡 3) Y k), N.carrier = L.carrier ∪ M.carrier := by
  have hL : ∀ i t, L i t ∈ L.carrier := fun i t => Set.mem_iUnion.2 ⟨i, t, rfl⟩
  have hM : ∀ i t, M i t ∈ M.carrier := fun i t => Set.mem_iUnion.2 ⟨i, t, rfl⟩
  have := L.isManifold
  have := L.t2Space
  refine ⟨n + m,
    { toFun := Fin.append (fun i => L i) (fun i => M i)
      contMDiff' := fun i => by
        induction i using Fin.addCases with
        | left i => simpa using L.contMDiff i
        | right i => simpa using M.contMDiff i
      periodic' := fun i => by
        induction i using Fin.addCases with
        | left i => simpa using L.periodic i
        | right i => simpa using M.periodic i
      mfderiv_ne_zero' := fun i => by
        induction i using Fin.addCases with
        | left i => rw [Fin.append_left]; exact L.mfderiv_ne_zero' i
        | right i => rw [Fin.append_right]; exact M.mfderiv_ne_zero' i
      injective' := fun i j s t h => by
        induction i using Fin.addCases with
        | left i =>
          induction j using Fin.addCases with
          | left j =>
            simp at h
            obtain ⟨rfl, hk⟩ := L.injective' _ _ _ _ h
            exact ⟨rfl, hk⟩
          | right j =>
            simp at h
            exact absurd (hM j t) (hne _ (h ▸ hL i s))
        | right i =>
          induction j using Fin.addCases with
          | left j =>
            simp at h
            exact absurd (hM i s) (hne _ (h ▸ hL j t))
          | right j =>
            simp at h
            obtain ⟨rfl, hk⟩ := M.injective' _ _ _ _ h
            exact ⟨rfl, hk⟩ }, ?_⟩
  ext x
  simp only [Knot.Link.carrier, Set.mem_iUnion, Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨i, t, rfl⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, t, by simp⟩
    | right i => exact Or.inr ⟨i, t, by simp⟩
  · rintro (⟨i, t, rfl⟩ | ⟨i, t, rfl⟩)
    · exact ⟨Fin.castAdd m i, t, by simp⟩
    · exact ⟨Fin.natAdd n i, t, by simp⟩

/-- The disjoint union of cobordisms that lie over disjoint open sets is a cobordism of the unions
of the links. -/
theorem isLinkSurface_union {U₁ U₂ : Set Y} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hd : Disjoint U₁ U₂) {K₁ K₁' K₂ K₂' : Set Y} {S₁ S₂ : Set (ℝ × Y)}
    (h₁ : IsLinkSurface K₁ K₁' S₁) (h₂ : IsLinkSurface K₂ K₂' S₂)
    (hS₁ : ∀ p ∈ S₁, p.2 ∈ U₁) (hS₂ : ∀ p ∈ S₂, p.2 ∈ U₂) :
    IsLinkSurface (K₁ ∪ K₂) (K₁' ∪ K₂') (S₁ ∪ S₂) := by
  obtain ⟨⟨n, L, rfl⟩, ⟨n', L', rfl⟩, hc, hI, ⟨ε, hε, he⟩, hchart⟩ := h₁
  obtain ⟨⟨m, M, rfl⟩, ⟨m', M', rfl⟩, hc₂, hI₂, ⟨δ, hδ, hd₂⟩, hchart₂⟩ := h₂
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hne : ∀ x, x ∈ L.carrier → x ∉ M.carrier := fun x hx hx' =>
    Set.disjoint_left.1 hd (hS₁ _ (((he 0 h0 x).1 hε).2 hx)) (hS₂ _ (((hd₂ 0 h0 x).1 hδ).2 hx'))
  have hne' : ∀ x, x ∈ L'.carrier → x ∉ M'.carrier := fun x hx hx' =>
    Set.disjoint_left.1 hd (hS₁ _ (((he 1 h1 x).2 (by linarith)).2 hx))
      (hS₂ _ (((hd₂ 1 h1 x).2 (by linarith)).2 hx'))
  refine ⟨exists_link_union L M hne, exists_link_union L' M' hne', hc.union hc₂,
    fun p hp => hp.elim (hI p) (hI₂ p), ⟨min ε δ, lt_min hε hδ, fun t ht x => ⟨fun hlt => ?_,
      fun hlt => ?_⟩⟩, ?_⟩
  · exact or_congr ((he t ht x).1 (hlt.trans_le (min_le_left _ _)))
      ((hd₂ t ht x).1 (hlt.trans_le (min_le_right _ _)))
  · exact or_congr ((he t ht x).2 (by linarith [min_le_left ε δ]))
      ((hd₂ t ht x).2 (by linarith [min_le_right ε δ]))
  · rintro p (hp | hp) ht
    · obtain ⟨Φ, hpΦ, hΦ, hΦs, hval⟩ := hchart p hp ht
      refine ⟨Φ.restrOpen (Prod.snd ⁻¹' U₁) (hU₁.preimage continuous_snd), ⟨hpΦ, hS₁ p hp⟩,
        hΦ.mono Set.inter_subset_left, hΦs.mono Set.inter_subset_left, fun q hq => ?_⟩
      refine Iff.trans ⟨fun h => h.resolve_right fun h' => ?_, Or.inl⟩ (hval q hq.1)
      exact Set.disjoint_left.1 hd hq.2 (hS₂ q h')
    · obtain ⟨Φ, hpΦ, hΦ, hΦs, hval⟩ := hchart₂ p hp ht
      refine ⟨Φ.restrOpen (Prod.snd ⁻¹' U₂) (hU₂.preimage continuous_snd), ⟨hpΦ, hS₂ p hp⟩,
        hΦ.mono Set.inter_subset_left, hΦs.mono Set.inter_subset_left, fun q hq => ?_⟩
      refine Iff.trans ⟨fun h => h.resolve_left fun h' => ?_, Or.inr⟩ (hval q hq.1)
      exact Set.disjoint_right.1 hd hq.2 (hS₁ q h')

/-- **A disc.**  The unit circle bounds a disc pushed into the slab: a cobordism from the unknot to
the empty link, at whose tip the time has a maximum. -/
theorem isLinkSurface_cap :
    IsLinkSurface (circleSet 1) ∅ {q | q.1 ∈ Set.Icc (0 : ℝ) 1 ∧
      q ∈ CircleCylinder.revolution CircleCylinder.cap} := by
  obtain ⟨hs, hle, h0, h1, hpos⟩ := CircleCylinder.cap_spec
  obtain ⟨L, hL⟩ := CircleCylinder.exists_link_circle one_pos
  refine ⟨⟨1, L, hL⟩, (isLinkSurface_empty (Y := Space)).1,
    CircleCylinder.isCompact_revolution hs.continuous fun t ht => hle t ht.1, fun p hp => hp.1,
    ⟨1 / 8, by norm_num, fun t ht x => ⟨fun hlt => CircleCylinder.mem_slice_iff ht
      (h0 t hlt.le) x, fun hlt => ⟨fun h => ?_, fun h => h.elim⟩⟩⟩, fun p hp ht => ?_⟩
  · obtain ⟨-, h, -⟩ := h
    simp only at h
    rw [h1 t (by linarith)] at h
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  let U : Set (ℝ × Space) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hchart : ∃ Φ : OpenPartialHomeomorph (ℝ × Space) CircleCylinder.Target, p ∈ Φ.source ∧
      ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓡 3)) 𝓘(ℝ, CircleCylinder.Target) ∞ Φ Φ.source ∧
      ContMDiffOn 𝓘(ℝ, CircleCylinder.Target) ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ∞ Φ.symm Φ.target ∧
      ∀ q ∈ Φ.source, q ∈ CircleCylinder.revolution CircleCylinder.cap ↔ (Φ q).2 = 0 := by
    rcases lt_or_ge p.1 (1 / 2) with hlt | hge
    · obtain ⟨Φ, h, hΦ, hv⟩ :=
        CircleCylinder.exists_chart_revolution hs.continuous (hpos p.1 ht.1.le hlt) hp.2
      exact ⟨Φ, h, (hΦ hs).1, (hΦ hs).2, hv⟩
    · exact CircleCylinder.exists_chart_tip h1 (by linarith)
  obtain ⟨Φ, hpΦ, hΦ, hΦs, hval⟩ := hchart
  refine ⟨Φ.restrOpen U hU, ⟨hpΦ, ht, trivial⟩, hΦ.mono Set.inter_subset_left,
    hΦs.mono Set.inter_subset_left, fun q hq => ?_⟩
  exact Iff.trans ⟨fun h => h.2, fun h => ⟨Set.Ioo_subset_Icc_self hq.2.1, h⟩⟩ (hval q hq.1)

/-- **Smoothness.**  A cylinder with a kink is no cobordism: at the kink it has three independent
tangent directions. -/
theorem not_isLinkSurface_tent :
    ¬ IsLinkSurface (circleSet 1) (circleSet 1) {q | q.1 ∈ Set.Icc (0 : ℝ) 1 ∧
      q ∈ CircleCylinder.revolution CircleCylinder.tent} := fun h => by
  set p : ℝ × Space := (1 / 2, !₂[5 / 4, 0, 0]) with hp_def
  have hmem : ∀ t : ℝ, |t - 1 / 2| ≤ 1 / 4 → ∀ a b : ℝ,
      a ^ 2 + b ^ 2 = (5 / 4 - |t - 1 / 2|) ^ 2 →
      ((t, !₂[a, b, 0]) : ℝ × Space) ∈ {q : ℝ × Space | q.1 ∈ Set.Icc (0 : ℝ) 1 ∧
        q ∈ CircleCylinder.revolution CircleCylinder.tent} := by
    intro t ht a b hab
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    refine ⟨⟨by linarith, by linarith⟩, ?_, by simp⟩
    show (!₂[a, b, 0] : Space) 0 ^ 2 + (!₂[a, b, 0] : Space) 1 ^ 2 = CircleCylinder.tent t
    rw [CircleCylinder.tent, min_eq_left ht]
    simpa using hab
  have hp : p ∈ {q : ℝ × Space | q.1 ∈ Set.Icc (0 : ℝ) 1 ∧
      q ∈ CircleCylinder.revolution CircleCylinder.tent} :=
    hmem (1 / 2) (by norm_num) _ _ (by norm_num)
  obtain ⟨Φ, hpΦ, hΦ, hΦs, hval⟩ := h.2.2.2.2.2 p hp ⟨by norm_num [hp_def], by norm_num [hp_def]⟩
  rw [chartedSpaceSelf_prod (H := ℝ) (H' := Space), ← modelWithCornersSelf_prod] at hΦ hΦs
  have hA := ((hΦ.contDiffOn).contDiffAt (Φ.open_source.mem_nhds hpΦ)).differentiableAt
    (by simp) |>.hasFDerivAt
  have hB := ((hΦs.contDiffOn).contDiffAt (Φ.open_target.mem_nhds (Φ.map_source hpΦ)))
    |>.differentiableAt (by simp) |>.hasFDerivAt
  set A := fderiv ℝ Φ p
  have hinj : ∀ v, A v = 0 → v = 0 := fun v hv => by
    have h1 := hB.comp p hA
    have h2 : HasFDerivAt (Φ.symm ∘ Φ) (ContinuousLinearMap.id ℝ (ℝ × Space)) p :=
      (hasFDerivAt_id p).congr_of_eventuallyEq (Filter.eventually_of_mem
        (Φ.open_source.mem_nhds hpΦ) fun q hq => Φ.left_inv hq)
    have h3 := DFunLike.congr_fun (h1.unique h2) v
    simp [hv] at h3
    exact h3.symm
  have hkill : ∀ (γ : ℝ → ℝ × Space) (d : ℝ × Space), γ 0 = p →
      HasDerivWithinAt γ d (Set.Ici 0) 0 →
      (∀ᶠ s in nhdsWithin 0 (Set.Ici 0), γ s ∈ {q : ℝ × Space | q.1 ∈ Set.Icc (0 : ℝ) 1 ∧
        q ∈ CircleCylinder.revolution CircleCylinder.tent}) → (A d).2 = 0 := by
    intro γ d h0 hγ hmem'
    rw [← h0] at hA
    have h1 := hA.comp_hasDerivWithinAt 0 hγ
    have h2 := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2))).hasFDerivAt.comp_hasDerivWithinAt 0 h1
    have hsrc : ∀ᶠ s in nhdsWithin 0 (Set.Ici 0), γ s ∈ Φ.source :=
      hγ.continuousWithinAt.eventually_mem (Φ.open_source.mem_nhds (h0 ▸ hpΦ))
    have h3 := (hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ))
      (0 : EuclideanSpace ℝ (Fin 2))).congr_of_eventuallyEq (f₁ := fun s => (Φ (γ s)).2)
      (by filter_upwards [hsrc, hmem'] with s hs hs' using (hval _ hs).1 hs')
      ((hval _ (h0 ▸ hpΦ)).1 (h0 ▸ hp))
    exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h2 h3
  set dp : ℝ × Space := (1, !₂[-1, 0, 0]) with hdp
  set dm : ℝ × Space := (-1, !₂[-1, 0, 0]) with hdm
  set dc : ℝ × Space := (0, !₂[0, 5 / 4, 0]) with hdc
  have hnear : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ici 0), 0 ≤ s ∧ s ≤ 1 / 4 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with s h1 h2
    exact ⟨h1, h2⟩
  have hline : ∀ d : ℝ × Space, HasDerivWithinAt (fun s : ℝ => p + s • d) d (Set.Ici 0) 0 :=
    fun d => by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const d).const_add p).hasDerivWithinAt
  have h1 : (A dp).2 = 0 := hkill _ _ (by simp) (hline dp) (by
    filter_upwards [hnear] with s ⟨hs, hs'⟩
    have : p + s • dp = (1 / 2 + s, !₂[5 / 4 - s, 0, 0]) := by
      refine Prod.ext (by simp [hp_def, hdp]) ?_
      ext i
      fin_cases i <;> simp [hp_def, hdp, sub_eq_add_neg]
    rw [this]
    refine hmem _ ?_ _ _ ?_ <;> norm_num [abs_of_nonneg hs]
    linarith)
  have h2 : (A dm).2 = 0 := hkill _ _ (by simp) (hline dm) (by
    filter_upwards [hnear] with s ⟨hs, hs'⟩
    have : p + s • dm = (1 / 2 - s, !₂[5 / 4 - s, 0, 0]) := by
      refine Prod.ext (by simp [hp_def, hdm, sub_eq_add_neg]) ?_
      ext i
      fin_cases i <;> simp [hp_def, hdm, sub_eq_add_neg]
    rw [this]
    refine hmem _ ?_ _ _ ?_ <;> norm_num [abs_of_nonneg hs]
    linarith)
  have h3 : (A dc).2 = 0 := by
    refine hkill (fun s => ((1 / 2 : ℝ), !₂[5 / 4 * Real.cos s, 5 / 4 * Real.sin s, 0])) dc
      (by simp [hp_def]) ?_ (Filter.Eventually.of_forall fun s => hmem _ (by norm_num) _ _ (by
        simp
        linear_combination (25 / 16 : ℝ) * Real.cos_sq_add_sin_sq s))
    have hv : HasDerivAt (fun s : ℝ => ![5 / 4 * Real.cos s, 5 / 4 * Real.sin s, 0])
        ![0, 5 / 4, 0] 0 := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i <;> simp
      · simpa using (Real.hasDerivAt_cos 0).const_mul (5 / 4 : ℝ)
      · simpa using (Real.hasDerivAt_sin 0).const_mul (5 / 4 : ℝ)
      · exact hasDerivAt_const 0 0
    exact ((hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).prodMk
      ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt 0
        hv)).hasDerivWithinAt
  let ι : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun a => (A (a 0 • dp + a 1 • dm + a 2 • dc)).1
      map_add' := fun a b => by
        simp only [Pi.add_apply, add_smul, map_add, Prod.fst_add]
        abel
      map_smul' := fun r a => by
        simp [map_add, map_smul, smul_smul, smul_add] }
  have hι : Function.Injective ι := by
    refine (injective_iff_map_eq_zero ι).2 fun a ha => ?_
    have hz : A (a 0 • dp + a 1 • dm + a 2 • dc) = 0 := Prod.ext ha (by simp [h1, h2, h3])
    have hv := hinj _ hz
    have e0 := congrArg (fun v : ℝ × Space => v.1) hv
    have e1 := congrArg (fun v : ℝ × Space => v.2 0) hv
    have e2 := congrArg (fun v : ℝ × Space => v.2 1) hv
    simp [hdp, hdm, hdc] at e0 e1 e2
    ext i
    fin_cases i <;> simp <;> linarith
  have := LinearMap.finrank_le_finrank_of_injective hι
  simp at this

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace Space Z] [IsManifold (𝓡 3) ∞ Z] [T2Space Z]
  {f : Y → Z} {U : Set Y}

/-- **Images.**  An injective local diffeomorphism on an open set that contains a cobordism carries
it to a cobordism of the images of the links. -/
theorem isLinkSurface_image (hU : IsOpen U) (hf : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ f U)
    (hinj : Set.InjOn f U) {K K' : Set Y} {S : Set (ℝ × Y)} (h : IsLinkSurface K K' S)
    (hS : ∀ p ∈ S, p.2 ∈ U) : IsLinkSurface (f '' K) (f '' K') (Prod.map id f '' S) := by
  obtain ⟨⟨n, L, rfl⟩, ⟨n', L', rfl⟩, hc, hI, ⟨ε, hε, he⟩, hchart⟩ := h
  have hK : L.carrier ⊆ U := fun x hx =>
    hS ((0 : ℝ), x) (((he 0 ⟨le_rfl, zero_le_one⟩ x).1 hε).2 hx)
  have hK' : L'.carrier ⊆ U := fun x hx =>
    hS ((1 : ℝ), x) (((he 1 ⟨zero_le_one, le_rfl⟩ x).2 (by linarith)).2 hx)
  obtain ⟨M, hM⟩ := CircleCylinder.exists_link_image hf hinj L hK
  obtain ⟨M', hM'⟩ := CircleCylinder.exists_link_image hf hinj L' hK'
  refine ⟨⟨n, M, hM⟩, ⟨n', M', hM'⟩, ?_, ?_, ⟨ε, hε, fun t ht z => ⟨?_, ?_⟩⟩, ?_⟩
  · exact hc.image_of_continuousOn (continuous_fst.continuousOn.prodMk
      (hf.contMDiffOn.continuousOn.comp continuous_snd.continuousOn fun p hp => hS p hp))
  · rintro _ ⟨p, hp, rfl⟩
    exact hI p hp
  · intro hlt
    constructor
    · rintro ⟨⟨u, x⟩, hp, he'⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
      exact ⟨x, ((he u ht x).1 hlt).1 hp, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(t, x), ((he t ht x).1 hlt).2 hx, rfl⟩
  · intro hlt
    constructor
    · rintro ⟨⟨u, x⟩, hp, he'⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
      exact ⟨x, ((he u ht x).2 hlt).1 hp, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(t, x), ((he t ht x).2 hlt).2 hx, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩ ht
    exact CircleCylinder.exists_chart_image hU hf hinj hS hp (hchart p hp ht)

end Surface

/-! ### Sums along balls and split cobordisms -/

section Sum

variable {Y₁ Y₂ P : Type*} [TopologicalSpace Y₁] [T2Space Y₁] [ConnectedSpace Y₁]
  [ChartedSpace Space Y₁] [IsManifold (𝓡 3) ∞ Y₁] [TopologicalSpace Y₂] [T2Space Y₂]
  [ConnectedSpace Y₂] [ChartedSpace Space Y₂] [IsManifold (𝓡 3) ∞ Y₂] [TopologicalSpace P]
  [T2Space P] [ChartedSpace Space P] [IsManifold (𝓡 3) ∞ P] {i₁ : Space → Y₁} {i₂ : Space → Y₂}
  {j₁ : Y₁ → P} {j₂ : Y₂ → P} {K K' : Set (Y₁ ⊕ Y₂)} {S' : Set (ℝ × P)}

omit [T2Space Y₁] [ConnectedSpace Y₁] [T2Space Y₂] [ConnectedSpace Y₂] [T2Space P] in
/-- **The balls present a connected sum.**  An oriented connected sum is a sum along two balls
that preserve and reverse orientation, with pieces that keep it, and conversely. -/
theorem isConnectedSum_iff (oM : Manifold.Orientation (𝓡 3) Y₁)
    (oN : Manifold.Orientation (𝓡 3) Y₂) (oP : Manifold.Orientation (𝓡 3) P) :
    Manifold3.IsConnectedSum oM oN oP ↔ ∃ i₁ i₂ j₁ j₂, IsSumAlongBalls i₁ i₂ j₁ j₂ ∧
      (∃ oE : Orientation ℝ Space (Fin (Module.finrank ℝ Space)),
        (Manifold.Orientation.ofModel 𝓘(ℝ, Space) oE).Preserves oM i₁ ∧
          (Manifold.Orientation.ofModel 𝓘(ℝ, Space) oE).Reverses oN i₂) ∧
      (∀ x, x ≠ i₁ 0 → oM.PreservesAt oP j₁ x) ∧
      ∀ y, y ≠ i₂ 0 → oN.PreservesAt oP j₂ y := by
  rw [Manifold3.isConnectedSum_iff_mapsInto]
  constructor
  · rintro ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, hE, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    exact ⟨i₁, i₂, j₁, j₂, ⟨h1, h2, h3, h4, h6, h7, h8, h9, h12, h13, h14⟩, hE, h10, h11⟩
  · rintro ⟨i₁, i₂, j₁, j₂, ⟨h1, h2, h3, h4, h6, h7, h8, h9, h12, h13, h14⟩, hE, h10, h11⟩
    exact ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, hE, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- The inversion of a point outside the unit ball lies inside it. -/
theorem norm_inversion_le_one {x : Space} (hx : 1 ≤ ‖x‖) :
    ‖EuclideanGeometry.inversion (0 : Space) 1 x‖ ≤ 1 := by
  rw [← dist_zero_right, EuclideanGeometry.dist_inversion_center, dist_zero_right, one_pow]
  exact (div_le_one (by linarith)).2 hx

omit [TopologicalSpace Y₁] [T2Space Y₁] [ConnectedSpace Y₁] [ChartedSpace Space Y₁]
  [IsManifold (𝓡 3) ∞ Y₁] [TopologicalSpace Y₂] [T2Space Y₂] [ConnectedSpace Y₂]
  [ChartedSpace Space Y₂] [IsManifold (𝓡 3) ∞ Y₂] [T2Space P] [IsManifold (𝓡 3) ∞ P] in
/-- When a point of the disjoint union is off the balls. -/
theorem notMem_balls_iff {x : Y₁ ⊕ Y₂} :
    x ∉ balls i₁ i₂ ↔ (∀ m, x = Sum.inl m → m ∉ i₁ '' closedBall 0 1) ∧
      ∀ m, x = Sum.inr m → m ∉ i₂ '' closedBall 0 1 := by
  rcases x with m | m <;> simp [balls]

omit [ConnectedSpace Y₁] [IsManifold (𝓡 3) ∞ Y₁] [ConnectedSpace Y₂] [IsManifold (𝓡 3) ∞ Y₂]
  [T2Space P] [IsManifold (𝓡 3) ∞ P] in
/-- **The embedding.**  The complement of the two balls is open and the two pieces embed it in the
sum. -/
theorem embedding_compl_balls (h : IsSumAlongBalls i₁ i₂ j₁ j₂) :
    IsOpen (balls i₁ i₂)ᶜ ∧
      IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (Sum.elim j₁ j₂) (balls i₁ i₂)ᶜ ∧
      Set.InjOn (Sum.elim j₁ j₂) (balls i₁ i₂)ᶜ := by
  obtain ⟨h1, h2, h3, h4, h6, h7, h8, h9, -, h13, h14⟩ := h
  have hB₁ : IsCompact (i₁ '' closedBall (0 : Space) 1) :=
    (isCompact_closedBall _ _).image h1.contMDiff.continuous
  have hB₂ : IsCompact (i₂ '' closedBall (0 : Space) 1) :=
    (isCompact_closedBall _ _).image h3.contMDiff.continuous
  have hc₁ : ∀ m, m ∉ i₁ '' closedBall (0 : Space) 1 → m ∈ ({i₁ 0}ᶜ : Set Y₁) := fun m hm e =>
    hm ⟨0, mem_closedBall_self zero_le_one, e.symm⟩
  have hc₂ : ∀ m, m ∉ i₂ '' closedBall (0 : Space) 1 → m ∈ ({i₂ 0}ᶜ : Set Y₂) := fun m hm e =>
    hm ⟨0, mem_closedBall_self zero_le_one, e.symm⟩
  have hcross : ∀ m m', m ∉ i₁ '' closedBall (0 : Space) 1 → m' ∉ i₂ '' closedBall (0 : Space) 1 →
      j₁ m ≠ j₂ m' := by
    intro m m' hm hm' e
    obtain ⟨_, ⟨x, hx, rfl⟩, hxm⟩ : j₁ m ∈ j₁ '' (i₁ '' {0}ᶜ) :=
      h13.subset ⟨⟨m, hc₁ m hm, rfl⟩, ⟨m', hc₂ m' hm', e.symm⟩⟩
    have hm1 : i₁ x = m := h7 (fun e' => hx (h2 e')) (hc₁ m hm) hxm
    have hne : EuclideanGeometry.inversion (0 : Space) 1 x ≠ 0 := by
      simpa [EuclideanGeometry.inversion_eq_center'] using hx
    have hm2 : i₂ (EuclideanGeometry.inversion 0 1 x) = m' :=
      h9 (fun e' => hne (h4 e')) (hc₂ m' hm') (by rw [← h14 x hx, hxm, e])
    by_cases hle : 1 ≤ ‖x‖
    · exact hm' ⟨_, mem_closedBall_zero_iff.2 (norm_inversion_le_one hle), hm2⟩
    · exact hm ⟨x, mem_closedBall_zero_iff.2 (le_of_not_ge hle), hm1⟩
  refine ⟨((hB₁.image continuous_inl).union (hB₂.image continuous_inr)).isClosed.isOpen_compl,
    fun ⟨x, hx⟩ => ?_, fun x hx y hy e => ?_⟩
  · rcases x with m | m
    · exact isLocalDiffeomorphAt_comp_inl_iff.1
        (h6 ⟨m, hc₁ m ((notMem_balls_iff.1 hx).1 m rfl)⟩)
    · exact isLocalDiffeomorphAt_comp_inr_iff.1
        (h8 ⟨m, hc₂ m ((notMem_balls_iff.1 hx).2 m rfl)⟩)
  · rcases x with m | m <;> rcases y with m' | m'
    · exact congrArg _ (h7 (hc₁ m ((notMem_balls_iff.1 hx).1 m rfl))
        (hc₁ m' ((notMem_balls_iff.1 hy).1 m' rfl)) e)
    · exact absurd e (hcross m m' ((notMem_balls_iff.1 hx).1 m rfl)
        ((notMem_balls_iff.1 hy).2 m' rfl))
    · exact absurd e.symm (hcross m' m ((notMem_balls_iff.1 hy).1 m' rfl)
        ((notMem_balls_iff.1 hx).2 m rfl))
    · exact congrArg _ (h9 (hc₂ m ((notMem_balls_iff.1 hx).2 m rfl))
        (hc₂ m' ((notMem_balls_iff.1 hy).2 m' rfl)) e)

/-- **The links avoid the balls.** -/
theorem disjoint_balls (h : IsSplitCobordism i₁ i₂ j₁ j₂ K K' S') :
    Disjoint K (balls i₁ i₂) ∧ Disjoint K' (balls i₁ i₂) := by
  obtain ⟨-, S, ⟨-, -, -, -, ⟨ε, hε, he⟩, -⟩, hS, -⟩ := h
  exact ⟨Set.disjoint_left.2 fun x hx =>
      hS ((0 : ℝ), x) (((he 0 ⟨le_rfl, zero_le_one⟩ x).1 hε).2 hx),
    Set.disjoint_left.2 fun x hx =>
      hS ((1 : ℝ), x) (((he 1 ⟨zero_le_one, le_rfl⟩ x).2 (by linarith)).2 hx)⟩

/-- **A split cobordism is a cobordism in the sum** between the corresponding links. -/
theorem isLinkSurface_sum (h : IsSplitCobordism i₁ i₂ j₁ j₂ K K' S') :
    IsLinkSurface (Sum.elim j₁ j₂ '' K) (Sum.elim j₁ j₂ '' K') S' := by
  obtain ⟨hsum, S, hS, hB, rfl⟩ := h
  obtain ⟨ho, hf, hi⟩ := embedding_compl_balls hsum
  exact isLinkSurface_image ho hf hi hS hB

/-- **It avoids the separating sphere.** -/
theorem notMem_separating_sphere (h : IsSplitCobordism i₁ i₂ j₁ j₂ K K' S') :
    ∀ p ∈ S', p.2 ∉ j₁ '' (i₁ '' sphere 0 1) := by
  obtain ⟨⟨-, h2, -, h4, -, h7, -, h9, -, -, h14⟩, S, -, hB, rfl⟩ := h
  rintro _ ⟨⟨t, x⟩, hp, rfl⟩ ⟨_, ⟨u, hu, rfl⟩, he⟩
  have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
  have hu0 : u ≠ 0 := fun e => by simp [e] at hu1
  have hne : EuclideanGeometry.inversion (0 : Space) 1 u ≠ 0 := by
    simpa [EuclideanGeometry.inversion_eq_center'] using hu0
  have hx := notMem_balls_iff.1 (hB _ hp)
  rcases x with m | m
  · refine hx.1 m rfl ⟨u, mem_closedBall_zero_iff.2 hu1.le, h7 (fun e => hu0 (h2 e)) ?_ he⟩
    exact fun e => hx.1 m rfl ⟨0, mem_closedBall_self zero_le_one, e.symm⟩
  · refine hx.2 m rfl ⟨_, mem_closedBall_zero_iff.2 (norm_inversion_le_one hu1.ge),
      h9 (fun e => hne (h4 e)) ?_ ((h14 u hu0).symm.trans he)⟩
    exact fun e => hx.2 m rfl ⟨0, mem_closedBall_self zero_le_one, e.symm⟩

omit [T2Space Y₁] [ConnectedSpace Y₁] [IsManifold (𝓡 3) ∞ Y₁] in
/-- A connected 3-manifold stays connected when the centre of an embedded chart is removed. -/
theorem isPreconnected_compl_centre [T1Space Y₁] [PreconnectedSpace Y₁]
    (hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i₁) (hinj : Function.Injective i₁) :
    IsPreconnected ({i₁ 0}ᶜ : Set Y₁) := by
  have hV : IsPreconnected (i₁ '' {0}ᶜ) :=
    ((isConnected_compl_singleton_of_one_lt_rank (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) (0 : Space)).image i₁ hi.contMDiff.continuous.continuousOn).isPreconnected
  have hVs : i₁ '' {0}ᶜ ⊆ {i₁ 0}ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ h
    exact hx (hinj h)
  intro u v hu hv hcov hnu hnv
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  wlog hside : i₁ '' {0}ᶜ ⊆ u generalizing u v
  · refine this v u hv hu (by rwa [Set.union_comm]) hnv hnu (by rwa [Set.inter_comm v u]) ?_
    intro z hz
    refine (hcov (hVs hz)).resolve_left fun hzu => ?_
    refine hside fun w hw => (hcov (hVs hw)).resolve_right fun hwv => ?_
    obtain ⟨z', hz', hzu', hzv'⟩ := hV u v hu hv (hVs.trans hcov) ⟨z, hz, hzu⟩ ⟨w, hw, hwv⟩
    exact hne.subset ⟨hVs hz', hzu', hzv'⟩
  · obtain ⟨w, hws, hwv⟩ := hnv
    have huniv : (Set.univ : Set Y₁) ⊆
        u ∩ {i₁ 0}ᶜ ∪ Set.range i₁ ∪ v ∩ {i₁ 0}ᶜ := fun z _ => by
      rcases eq_or_ne z (i₁ 0) with rfl | hz
      · exact Or.inl (Or.inr ⟨0, rfl⟩)
      · exact (hcov hz).imp (fun h => Or.inl ⟨h, hz⟩) fun h => ⟨h, hz⟩
    obtain ⟨z, -, hzu, hzv⟩ := PreconnectedSpace.isPreconnected_univ
      (u ∩ {i₁ 0}ᶜ ∪ Set.range i₁) (v ∩ {i₁ 0}ᶜ)
      ((hu.inter isOpen_compl_singleton).union hi.isOpen_range)
      (hv.inter isOpen_compl_singleton) huniv
      ⟨i₁ 0, trivial, Or.inr ⟨0, rfl⟩⟩ ⟨w, trivial, hwv, hws⟩
    rcases hzu with hzu | ⟨x, rfl⟩
    · exact hne.subset ⟨hzv.2, hzu.1, hzv.1⟩
    · exact hne.subset ⟨hzv.2, hside ⟨x, fun h => hzv.2 (by rw [h]; rfl), rfl⟩, hzv.1⟩

omit [T2Space P] [IsManifold (𝓡 3) ∞ P] [IsManifold (𝓡 3) ∞ Y₁] [IsManifold (𝓡 3) ∞ Y₂] in
/-- **A sum of connected manifolds is connected.** -/
theorem connectedSpace_sum (h : IsSumAlongBalls i₁ i₂ j₁ j₂) : ConnectedSpace P := by
  obtain ⟨h1, h2, h3, h4, h6, h7, h8, h9, hcov, h13, h14⟩ := h
  set x : Space := EuclideanSpace.single 0 1 with hx
  have hx0 : x ≠ 0 := by simp [hx]
  have hA := (isPreconnected_compl_centre h1 h2).image j₁ h6.contMDiffOn.continuousOn
  have hB := (isPreconnected_compl_centre (Y₁ := Y₂) h3 h4).image j₂ h8.contMDiffOn.continuousOn
  have hm : j₁ (i₁ x) ∈ j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ := by
    rw [h13]
    exact ⟨_, ⟨x, hx0, rfl⟩, rfl⟩
  refine connectedSpace_iff_univ.2 ⟨⟨j₁ (i₁ x), trivial⟩, ?_⟩
  rw [← hcov]
  exact hA.union (j₁ (i₁ x)) hm.1 hm.2 hB

omit [T2Space Y₁] [ConnectedSpace Y₁] [IsManifold (𝓡 3) ∞ Y₁] [T2Space Y₂] [ConnectedSpace Y₂]
  [IsManifold (𝓡 3) ∞ Y₂] [T2Space P] [IsManifold (𝓡 3) ∞ P] in
/-- **A sum of closed manifolds is compact**: it is the union of the two complements of the open
balls. -/
theorem compactSpace_sum [CompactSpace Y₁] [CompactSpace Y₂] (h : IsSumAlongBalls i₁ i₂ j₁ j₂) :
    CompactSpace P := by
  obtain ⟨h1, h2, h3, h4, h6, h7, h8, h9, hcov, h13, h14⟩ := h
  let A : Set Y₁ := (i₁ '' ball 0 1)ᶜ
  let B : Set Y₂ := (i₂ '' ball 0 1)ᶜ
  have hA : IsCompact A := (h1.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
  have hB : IsCompact B := (h3.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
  have hA' : A ⊆ {i₁ 0}ᶜ := fun y hy e => hy ⟨0, by simp, e.symm⟩
  have hB' : B ⊆ {i₂ 0}ᶜ := fun y hy e => hy ⟨0, by simp, e.symm⟩
  have hu : (Set.univ : Set P) = j₁ '' A ∪ j₂ '' B := by
    refine (Set.eq_univ_of_forall fun z => ?_).symm
    rcases hcov.symm.subset (Set.mem_univ z) with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · by_cases hy' : y ∈ A
      · exact Or.inl ⟨y, hy', rfl⟩
      obtain ⟨x, hx, rfl⟩ := not_not.1 hy'
      have hx0 : x ≠ 0 := fun e => hy (by rw [e]; rfl)
      refine Or.inr ⟨_, ?_, (h14 x hx0).symm⟩
      rintro ⟨w, hw, e⟩
      rw [mem_ball_zero_iff] at hx hw
      rw [h4 e, ← dist_zero_right, EuclideanGeometry.dist_inversion_center, dist_zero_right,
        one_pow, div_lt_one (norm_pos_iff.2 hx0)] at hw
      linarith
    · by_cases hy' : y ∈ B
      · exact Or.inr ⟨y, hy', rfl⟩
      obtain ⟨x, hx, rfl⟩ := not_not.1 hy'
      have hx0 : x ≠ 0 := fun e => hy (by rw [e]; rfl)
      have hi0 : EuclideanGeometry.inversion (0 : Space) 1 x ≠ 0 := by
        simpa [EuclideanGeometry.inversion] using hx0
      refine Or.inl ⟨i₁ (EuclideanGeometry.inversion 0 1 x), ?_, ?_⟩
      · rintro ⟨w, hw, e⟩
        rw [mem_ball_zero_iff] at hx hw
        rw [h2 e, ← dist_zero_right, EuclideanGeometry.dist_inversion_center, dist_zero_right,
          one_pow, div_lt_one (norm_pos_iff.2 hx0)] at hw
        linarith
      · rw [h14 _ hi0, EuclideanGeometry.inversion_inversion _ one_ne_zero]
  refine ⟨?_⟩
  rw [hu]
  exact (hA.image_of_continuousOn (h6.contMDiffOn.continuousOn.mono hA')).union
    (hB.image_of_continuousOn (h8.contMDiffOn.continuousOn.mono hB'))

omit [T2Space Y₁] [ConnectedSpace Y₁] [IsManifold (𝓡 3) ∞ Y₁] [T2Space Y₂] [ConnectedSpace Y₂]
  [IsManifold (𝓡 3) ∞ Y₂] in
/-- **No sum: a disjoint union.**  The two inclusions in the disjoint union do not present it as a
sum, as they do not overlap. -/
theorem not_isSumAlongBalls_disjointUnion :
    ¬ IsSumAlongBalls i₁ i₂ (Sum.inl : Y₁ → Y₁ ⊕ Y₂) Sum.inr := fun h => by
  obtain ⟨w, hw⟩ : ∃ w : Space, w ≠ 0 := ⟨EuclideanSpace.single 0 1, by simp⟩
  exact Sum.inl_ne_inr (h.2.2.2.2.2.2.2.2.2.2 w hw)

omit [T2Space Y₁] [ConnectedSpace Y₁] [IsManifold (𝓡 3) ∞ Y₁] [T2Space Y₂] [ConnectedSpace Y₂]
  [IsManifold (𝓡 3) ∞ Y₂] in
/-- **No sum: 3-space.**  Euclidean 3-space is no sum of two compact manifolds. -/
theorem not_isSumAlongBalls_space [CompactSpace Y₁] [CompactSpace Y₂] (k₁ : Y₁ → Space)
    (k₂ : Y₂ → Space) : ¬ IsSumAlongBalls i₁ i₂ k₁ k₂ := fun h => by
  have := compactSpace_sum h
  exact not_compactSpace_iff.2 (inferInstance : NoncompactSpace Space) this

end Sum

/-! ### The sum of two 3-spheres -/

section Sphere

/-- The 3-sphere. -/
abbrev ThreeSphere : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The ambient space of the 3-sphere has dimension four. -/
local instance factFinrank : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The 3-sphere is connected. -/
local instance connectedThreeSphere : ConnectedSpace ThreeSphere :=
  isConnected_iff_connectedSpace.1 (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num) 0 zero_le_one)

/-- The sphere is the sum of two spheres along two complementary hemispheres. -/
theorem isSumAlongBalls_sphere (v : ThreeSphere) :
    IsSumAlongBalls (Manifold.sphereBall (n := 3) v) (Manifold.sphereBall' (n := 3) v)
      (id : ThreeSphere → ThreeSphere) id := by
  have hid : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (id : ThreeSphere → ThreeSphere) :=
    (Diffeomorph.refl (𝓡 3) ThreeSphere ∞).isLocalDiffeomorph
  refine ⟨Manifold.isLocalDiffeomorph_sphereBall v, Manifold.injective_sphereBall v,
    Manifold.isLocalDiffeomorph_sphereBall' v, Manifold.injective_sphereBall' v,
    hid.isLocalDiffeomorphOn _, Set.injOn_id _, hid.isLocalDiffeomorphOn _, Set.injOn_id _, ?_,
    ?_, fun x hx => Manifold.sphereBall_eq_sphereBall'_inversion v hx⟩
  · rw [Set.image_id, Set.image_id]
    exact Manifold.compl_sphereBall_zero_union v
  · rw [Set.image_id, Set.image_id, Set.image_id]
    exact Manifold.compl_sphereBall_zero_inter v

/-- **An example.**  In the sum of two 3-spheres the product cobordism over a circle outside the
first ball is split, and it is the cylinder over the circle in the sum. -/
theorem isSplitCobordism_circle (v : ThreeSphere) :
    IsSplitCobordism (Manifold.sphereBall (n := 3) v) (Manifold.sphereBall' (n := 3) v) id id
      (Sum.inl '' (Manifold.sphereBall v '' circleSet 2))
      (Sum.inl '' (Manifold.sphereBall v '' circleSet 2) : Set (ThreeSphere ⊕ ThreeSphere))
      (Set.Icc (0 : ℝ) 1 ×ˢ (Manifold.sphereBall v '' circleSet 2)) := by
  let f : Space → ThreeSphere ⊕ ThreeSphere := fun x => Sum.inl (Manifold.sphereBall v x)
  have hf : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ f Set.univ := fun x =>
    (Manifold.isLocalDiffeomorph_sphereBall (n := 3) v (x : Space)).comp (𝓡 3) _
      (isLocalDiffeomorphAt_inl _)
  have hi : Function.Injective f := Sum.inl_injective.comp (Manifold.injective_sphereBall v)
  refine ⟨isSumAlongBalls_sphere v, Prod.map id f '' (Set.Icc (0 : ℝ) 1 ×ˢ circleSet 2), ?_, ?_,
    ?_⟩
  · rw [Set.image_image]
    exact isLinkSurface_image isOpen_univ hf hi.injOn (isLinkSurface_cylinder two_pos)
      fun _ _ => trivial
  · rintro _ ⟨⟨t, x⟩, ⟨-, hx⟩, rfl⟩
    rw [Prod.map_snd, notMem_balls_iff]
    refine ⟨fun m hm => ?_, fun m hm => by simp [f] at hm⟩
    rintro ⟨y, hy, rfl⟩
    rw [Manifold.injective_sphereBall v (Sum.inl_injective hm)] at hx
    have h2 := CircleCylinder.norm_of_mem_circleSet zero_le_two hx
    rw [mem_closedBall_zero_iff] at hy
    linarith
  · rw [Set.image_image]
    ext ⟨t, z⟩
    constructor
    · rintro ⟨ht, x, hx, rfl⟩
      exact ⟨(t, x), ⟨ht, hx⟩, rfl⟩
    · rintro ⟨⟨u, x⟩, ⟨hu, hx⟩, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨hu, x, hx, rfl⟩

/-- **Two summands.**  In the sum of two 3-spheres a disc in the first summand that caps its
circle, together with the product cylinder in the second, is a split cobordism from the split link
of two circles to one circle: neither summand contains it. -/
theorem exists_isSplitCobordism_cap_cylinder (v : ThreeSphere) :
    ∃ (A : Set ThreeSphere) (S' : Set (ℝ × ThreeSphere)), A.Nonempty ∧
      IsSplitCobordism (Manifold.sphereBall (n := 3) v) (Manifold.sphereBall' (n := 3) v) id id
        (Sum.inl '' A ∪ Sum.inr '' (Manifold.sphereBall' v '' circleSet 2))
        (Sum.inr '' (Manifold.sphereBall' v '' circleSet 2) : Set (ThreeSphere ⊕ ThreeSphere))
        S' := by
  set c : Space := EuclideanSpace.single 0 4 with hc
  let τ : Space → Space := fun x => x + c
  have hτ : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ τ Set.univ :=
    (Diffeomorph.isLocalDiffeomorph ⟨Equiv.addRight c,
      (contDiff_id.add contDiff_const).contMDiff,
      (contDiff_id.add contDiff_const).contMDiff⟩).isLocalDiffeomorphOn _
  let Sc : Set (ℝ × Space) := Prod.map id τ ''
    {q | q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q ∈ CircleCylinder.revolution CircleCylinder.cap}
  have hcap : IsLinkSurface (τ '' circleSet 1) ∅ Sc := by
    simpa [Sc] using isLinkSurface_image isOpen_univ hτ (add_left_injective c).injOn
      isLinkSurface_cap fun _ _ => trivial
  let U₁ : Set Space := {x | 5 / 2 < ‖x‖}
  let U₂ : Set Space := {x | ‖x‖ < 5 / 2}
  have hU₁ : IsOpen U₁ := isOpen_lt continuous_const continuous_norm
  have hU₂ : IsOpen U₂ := isOpen_lt continuous_norm continuous_const
  have hS₁ : ∀ p ∈ Sc, p.2 ∈ U₁ := by
    rintro _ ⟨⟨t, x⟩, ⟨ht, hx, hx'⟩, rfl⟩
    have h1 : x 0 ^ 2 ≤ 1 := by
      have := CircleCylinder.cap_spec.2.1 t ht.1
      nlinarith [sq_nonneg (x 1)]
    have h2 := PiLp.norm_apply_le (x + c) 0
    simp [hc] at h2
    show 5 / 2 < ‖x + c‖
    rw [hc]
    have : x 0 + 4 ≤ |x 0 + 4| := le_abs_self _
    nlinarith [sq_nonneg (x 0 + 1)]
  have hS₂ : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ circleSet 2, p.2 ∈ U₂ := fun p hp => by
    show ‖p.2‖ < 5 / 2
    rw [CircleCylinder.norm_of_mem_circleSet zero_le_two hp.2]
    norm_num
  have hS := isLinkSurface_union hU₁ hU₂ (Set.disjoint_left.2 fun x hx hx' => lt_asymm
    (show 5 / 2 < ‖x‖ from hx) hx') hcap (isLinkSurface_cylinder two_pos) hS₁ hS₂
  classical
  let f : Space → ThreeSphere ⊕ ThreeSphere := fun x =>
    if 5 / 2 < ‖x‖ then Sum.inl (Manifold.sphereBall v x) else Sum.inr (Manifold.sphereBall' v x)
  have hf₁ : ∀ x ∈ U₁, f x = Sum.inl (Manifold.sphereBall v x) := fun x hx => if_pos hx
  have hf₂ : ∀ x ∈ U₂, f x = Sum.inr (Manifold.sphereBall' v x) := fun x hx =>
    if_neg (lt_asymm (show ‖x‖ < 5 / 2 from hx))
  have hf : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ f (U₁ ∪ U₂) := by
    rintro ⟨x, hx | hx⟩
    · exact IsLocalDiffeomorphAt.congr_of_eventuallyEq
        ((Manifold.isLocalDiffeomorph_sphereBall (n := 3) v x).comp (𝓡 3) _
          (isLocalDiffeomorphAt_inl _)) (Filter.eventually_of_mem (hU₁.mem_nhds hx) hf₁)
    · exact IsLocalDiffeomorphAt.congr_of_eventuallyEq
        ((Manifold.isLocalDiffeomorph_sphereBall' (n := 3) v x).comp (𝓡 3) _
          (isLocalDiffeomorphAt_inr _)) (Filter.eventually_of_mem (hU₂.mem_nhds hx) hf₂)
  have hinj : Set.InjOn f (U₁ ∪ U₂) := by
    rintro x (hx | hx) y (hy | hy) h <;> simp [hx, hy, hf₁, hf₂] at h
    · exact Manifold.injective_sphereBall v h
    · exact Manifold.injective_sphereBall' v h
  have hSU : ∀ p ∈ Sc ∪ Set.Icc (0 : ℝ) 1 ×ˢ circleSet 2, p.2 ∈ U₁ ∪ U₂ := fun p hp =>
    hp.elim (fun h => Or.inl (hS₁ p h)) fun h => Or.inr (hS₂ p h)
  have hout : ∀ p ∈ Sc ∪ Set.Icc (0 : ℝ) 1 ×ˢ circleSet 2, 1 < ‖p.2‖ := by
    rintro p (hp | hp)
    · exact lt_trans (by norm_num) (show 5 / 2 < ‖p.2‖ from hS₁ p hp)
    · rw [CircleCylinder.norm_of_mem_circleSet zero_le_two hp.2]
      norm_num
  refine ⟨Manifold.sphereBall v '' (τ '' circleSet 1), _,
    ⟨_, _, ⟨_, (show (EuclideanSpace.single 0 1 : Space) ∈ circleSet 1 by simp [circleSet]), rfl⟩,
      rfl⟩,
    isSumAlongBalls_sphere v, Prod.map id f '' (Sc ∪ Set.Icc (0 : ℝ) 1 ×ˢ circleSet 2), ?_, ?_,
    rfl⟩
  · have h := isLinkSurface_image (hU₁.union hU₂) hf hinj hS hSU
    have e₂ : f '' circleSet 2 = Sum.inr '' (Manifold.sphereBall' v '' circleSet 2) := by
      rw [Set.image_image]
      exact Set.image_congr fun x hx => hf₂ x (hS₂ (0, x) ⟨⟨le_rfl, zero_le_one⟩, hx⟩)
    have e₁ : f '' (τ '' circleSet 1) = Sum.inl '' (Manifold.sphereBall v '' (τ '' circleSet 1)) := by
      rw [Set.image_image Sum.inl]
      refine Set.image_congr fun x hx => hf₁ x ?_
      obtain ⟨ε, hε, he⟩ := hcap.2.2.2.2.1
      exact hS₁ (0, x) (((he 0 ⟨le_rfl, zero_le_one⟩ x).1 hε).2 hx)
    rw [Set.image_union, Set.empty_union, e₁, e₂] at h
    exact h
  · rintro _ ⟨p, hp, rfl⟩
    rw [Prod.map_snd, notMem_balls_iff]
    refine ⟨fun m hm => ?_, fun m hm => ?_⟩ <;> rintro ⟨y, hy, rfl⟩ <;>
      rw [mem_closedBall_zero_iff] at hy <;> rcases hSU p hp with hx | hx <;>
      simp [hx, hf₁, hf₂] at hm
    · rw [← Manifold.injective_sphereBall v hm] at hy
      exact absurd (hout p hp) (not_lt.2 hy)
    · rw [← Manifold.injective_sphereBall' v hm] at hy
      exact absurd (hout p hp) (not_lt.2 hy)

/-- **Not split.**  The product cobordism over a circle in the separating sphere is not split. -/
theorem not_isSplitCobordism_equator (v : ThreeSphere)
    (K K' : Set (ThreeSphere ⊕ ThreeSphere)) :
    ¬ IsSplitCobordism (Manifold.sphereBall (n := 3) v) (Manifold.sphereBall' (n := 3) v) id id
      K K' (Set.Icc (0 : ℝ) 1 ×ˢ (Manifold.sphereBall v '' circleSet 1)) := fun h => by
  have hx : (EuclideanSpace.single 0 1 : Space) ∈ circleSet 1 := by simp [circleSet]
  refine notMem_separating_sphere h ((0 : ℝ), Manifold.sphereBall v (EuclideanSpace.single 0 1))
    ⟨⟨le_rfl, zero_le_one⟩, _, hx, rfl⟩ ⟨_, ⟨_, ?_, rfl⟩, rfl⟩
  simp

/-- **Not split.**  A link through a ball has no split cobordism. -/
theorem not_isSplitCobordism_inside (v : ThreeSphere) (K' : Set (ThreeSphere ⊕ ThreeSphere))
    (S' : Set (ℝ × ThreeSphere)) :
    ¬ IsSplitCobordism (Manifold.sphereBall (n := 3) v) (Manifold.sphereBall' (n := 3) v) id id
      (Sum.inl '' (Manifold.sphereBall v '' circleSet (1 / 2))) K' S' := fun h => by
  have hx : (EuclideanSpace.single 0 (1 / 2) : Space) ∈ circleSet (1 / 2) := by simp [circleSet]
  refine Set.disjoint_left.1 (disjoint_balls h).1 ⟨_, ⟨_, hx, rfl⟩, rfl⟩
    (Or.inl ⟨_, ⟨_, ?_, rfl⟩, rfl⟩)
  rw [mem_closedBall_zero_iff]
  norm_num

end Sphere

end SplitCobordismSanity

end SingularInstanton

end
