/-
Homeomorphisms of collared sides of smooth three-manifolds made smooth.
-/
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.IsotopicRegular
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph
import Canon.Other.Proofs.Lemmas.Topology.CollarUniqueness
import Canon.Other.Proofs.Lemmas.Topology.Shrinking

/-!
# Sides with smooth bicollars

A closed subset of a smooth three-manifold has a smooth bicollar when its frontier is the middle
of a smoothly embedded product of a closed surface and the line, which it meets in the non-positive
heights.  A homeomorphism carrying one such side onto another is changed to one which still does so
and is a local diffeomorphism on a given compact set: its restriction to the surface is isotopic to
a diffeomorphism, bicollars are unique up to isotopy, and away from the surface the map is
straightened by an isotopy.

## Main results

* `Bridge.IsSideBicollar`: sides with smooth bicollars.
* `Bridge.exists_homeomorph_regular_of_sides`: the change of the homeomorphism.
* `Bridge.exists_diffeomorph_of_sides`: homeomorphic sides of compact manifolds are carried onto
  one another by a diffeomorphism.
-/

open Set Function Topology Filter Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Bridge

open Canon

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {S S' : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace E2 S]
  [IsManifold (𝓡 2) ∞ S] [TopologicalSpace S'] [T2Space S'] [CompactSpace S']
  [ChartedSpace E2 S'] [IsManifold (𝓡 2) ∞ S']
  {P P' : Type*} [TopologicalSpace P] [T2Space P] [ChartedSpace E3 P] [IsManifold (𝓡 3) ∞ P]
  [TopologicalSpace P'] [T2Space P'] [ChartedSpace E3 P'] [IsManifold (𝓡 3) ∞ P']

/-- The map `u` is a smooth bicollar of the frontier of the closed set `A`, with the non-positive
heights in `A`. -/
structure IsSideBicollar (A : Set P) (u : S × ℝ → P) : Prop where
  /-- The set is closed. -/
  isClosed : IsClosed A
  /-- The bicollar is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u
  /-- The bicollar is injective. -/
  injective : Injective u
  /-- It meets the set in the non-positive heights. -/
  mem_iff : ∀ p t, u (p, t) ∈ A ↔ t ≤ 0
  /-- Its middle is the frontier. -/
  frontier_eq : frontier A = range fun p => u (p, 0)

namespace IsSideBicollar

variable {A : Set P} {u : S × ℝ → P}

omit [T2Space S] [CompactSpace S] [IsManifold (𝓡 2) ∞ S] [T2Space P] [IsManifold (𝓡 3) ∞ P] in
/-- A bicollar is an open embedding. -/
theorem isOpenEmbedding (h : IsSideBicollar A u) : IsOpenEmbedding u :=
  .of_continuous_injective_isOpenMap h.isLocalDiffeomorph.contMDiff.continuous h.injective
    h.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap

omit [T2Space S] [CompactSpace S] [IsManifold (𝓡 2) ∞ S] [T2Space P] [IsManifold (𝓡 3) ∞ P] in
/-- A map of the manifold that keeps the middle and the sides of the bicollar and is the identity
off it keeps the set. -/
theorem image_eq (h : IsSideBicollar A u) (T : P ≃ₜ P) {r : S × ℝ ≃ₜ S × ℝ}
    (hT : ∀ z, T (u z) = u (r z)) (hout : ∀ y ∉ range u, T y = y)
    (hr : ∀ z, (r z).2 ≤ 0 ↔ z.2 ≤ 0) : T '' A = A := by
  have key : ∀ y, T y ∈ A ↔ y ∈ A := fun y => by
    by_cases hy : y ∈ range u
    · obtain ⟨⟨p, t⟩, rfl⟩ := hy
      rw [hT, ← Prod.mk.eta (p := r (p, t)), h.mem_iff, h.mem_iff]
      exact hr (p, t)
    · rw [hout y hy]
  ext y
  refine ⟨fun ⟨x, hx, e⟩ => e ▸ (key x).2 hx, fun hy => ⟨T.symm y, ?_, T.apply_symm_apply y⟩⟩
  rw [← key, T.apply_symm_apply]
  exact hy

end IsSideBicollar

/-- A homeomorphism of `C × ℝ` which fixes the middle and the points outside a compact set keeps
the two sides. -/
theorem snd_le_zero_iff_of_fix {C : Type*} [TopologicalSpace C] (r : C × ℝ ≃ₜ C × ℝ)
    {K : Set (C × ℝ)} (hK : IsCompact K) (hr : ∀ z ∉ K, r z = z)
    (h0 : ∀ x, r (x, 0) = (x, 0)) (z : C × ℝ) : (r z).2 ≤ 0 ↔ z.2 ≤ 0 := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ y ∈ K, |y.2| ≤ B := by
    obtain ⟨B, hB⟩ := (hK.image (continuous_abs.comp continuous_snd)).bddAbove
    exact ⟨B, fun y hy => hB (mem_image_of_mem _ hy)⟩
  obtain ⟨p, t⟩ := z
  let g : ℝ → ℝ := fun s => (r (p, s)).2
  have hg : Continuous g := continuous_snd.comp (r.continuous.comp (Continuous.prodMk_right p))
  have hg0 : ∀ s, g s = 0 ↔ s = 0 := fun s => by
    refine ⟨fun hs => ?_, fun hs => by simp [g, hs, h0]⟩
    have : r (p, s) = r ((r (p, s)).1, 0) := by rw [h0]; exact Prod.ext rfl hs
    exact congrArg Prod.snd (r.injective this)
  have hfar : ∀ s, max B 0 < |s| → g s = s := fun s hs => by
    show (r (p, s)).2 = s
    rw [hr (p, s) fun h => ((hB _ h).trans (le_max_left B 0)).not_gt hs]
  set L := max B 0 + 1
  have hL : 0 < L := by positivity
  have hpos : ∀ s, 0 < s → 0 < g s := fun s hs => by
    by_contra! hle
    rcases hle.eq_or_lt with h | h
    · exact hs.ne' ((hg0 s).1 h)
    · have hend : 0 < g (max s L) := by
        rw [hfar _ (by rw [abs_of_pos (lt_max_of_lt_left hs)]; linarith [le_max_right s L])]
        exact lt_max_of_lt_left hs
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc (le_max_left s L) hg.continuousOn
        (show (0 : ℝ) ∈ Icc (g s) (g (max s L)) from ⟨h.le, hend.le⟩)
      linarith [hc.1, (hg0 c).1 hc0]
  have hneg : ∀ s, s < 0 → g s < 0 := fun s hs => by
    by_contra! hle
    rcases hle.eq_or_lt with h | h
    · exact hs.ne ((hg0 s).1 h.symm)
    · have hend : g (min s (-L)) < 0 := by
        rw [hfar _ (by rw [abs_of_neg (min_lt_of_left_lt hs)]; linarith [min_le_right s (-L)])]
        exact min_lt_of_left_lt hs
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc (min_le_left s (-L)) hg.continuousOn
        (show (0 : ℝ) ∈ Icc (g (min s (-L))) (g s) from ⟨hend.le, h.le⟩)
      linarith [hc.2, (hg0 c).1 hc0]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact iff_of_true (hneg t ht).le ht.le
  · simp [h0]
  · exact iff_of_false (hpos t ht).not_ge ht.not_ge

/-- An isotopy of the middle, run down to the identity along the heights, is a homeomorphism of
the product with the line which keeps the heights. -/
theorem exists_homeomorph_heights {C : Type*} [TopologicalSpace C] (G : I × C ≃ₜ I × C)
    (hG : ∀ p, (G p).1 = p.1) (hG0 : ∀ x, G (0, x) = (0, x)) :
    ∃ r : C × ℝ ≃ₜ C × ℝ, (∀ z, (r z).2 = z.2) ∧ (∀ x, r (x, 0) = ((G (1, x)).2, 0)) ∧
      ∀ z, 1 ≤ |z.2| → r z = z := by
  let ρ : ℝ → I := fun t => projIcc 0 1 zero_le_one (1 - |t|)
  have hρ : Continuous ρ := continuous_projIcc.comp (by fun_prop)
  have hG' : ∀ p, (G.symm p).1 = p.1 := fun p => by
    rw [← hG (G.symm p), G.apply_symm_apply]
  have hmk : ∀ (K : I × C ≃ₜ I × C), (∀ p, (K p).1 = p.1) → ∀ s x, K (s, x) = (s, (K (s, x)).2) :=
    fun K hK s x => Prod.ext (hK _) rfl
  let r : C × ℝ ≃ₜ C × ℝ :=
    { toFun := fun z => ((G (ρ z.2, z.1)).2, z.2)
      invFun := fun z => ((G.symm (ρ z.2, z.1)).2, z.2)
      left_inv := fun z => by
        refine Prod.ext ?_ rfl
        show (G.symm (ρ z.2, (G (ρ z.2, z.1)).2)).2 = z.1
        rw [← hmk G hG, G.symm_apply_apply]
      right_inv := fun z => by
        refine Prod.ext ?_ rfl
        show (G (ρ z.2, (G.symm (ρ z.2, z.1)).2)).2 = z.1
        rw [← hmk G.symm hG', G.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hρ0 : ρ 0 = 1 := by simp [ρ]
  refine ⟨r, fun z => rfl, fun x => ?_, fun z hz => Prod.ext ?_ rfl⟩
  · show ((G (ρ 0, x)).2, (0 : ℝ)) = _
    rw [hρ0]
  · show (G (ρ z.2, z.1)).2 = z.1
    rw [show ρ z.2 = 0 from projIcc_of_le_left _ (by linarith), hG0]

omit [T2Space P] [IsManifold (𝓡 3) ∞ P] [IsManifold (𝓡 3) ∞ P'] in
/-- The homeomorphism of surfaces that a homeomorphism of sides gives on their frontiers is isotopic
to a diffeomorphism, so the homeomorphism can be changed in the bicollar to be one on the surface. -/
theorem exists_homeomorph_middle {A : Set P} {u : S × ℝ → P} (hu : IsSideBicollar A u)
    {A' : Set P'} {u' : S' × ℝ → P'} (hu' : IsSideBicollar A' u') (F : P ≃ₜ P')
    (hF : F '' A = A') :
    ∃ (F₁ : P ≃ₜ P') (Φ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S'),
      F₁ '' A = A' ∧ ∀ p, F₁ (u (p, 0)) = u' (Φ p, 0) := by
  have hfr : F '' frontier A = frontier A' := by rw [F.image_frontier, hF]
  have hs₁ : ∀ p, ∃ q, u' (q, 0) = F (u (p, 0)) := fun p => by
    have : F (u (p, 0)) ∈ frontier A' :=
      hfr ▸ mem_image_of_mem F (hu.frontier_eq ▸ mem_range_self p)
    rw [hu'.frontier_eq] at this
    exact this
  choose s₁ hs₁ using hs₁
  have hs₁c : Continuous s₁ := by
    have h : IsEmbedding fun q : S' => u' (q, 0) :=
      hu'.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft 0)
    rw [h.continuous_iff, show (fun q : S' => u' (q, 0)) ∘ s₁ = fun p => F (u (p, 0)) from funext hs₁]
    exact F.continuous.comp (hu.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const))
  have hs₁b : Bijective s₁ := by
    refine ⟨fun p p' h => ?_, fun q => ?_⟩
    · have := congrArg (fun q => u' (q, (0 : ℝ))) h
      rw [hs₁, hs₁] at this
      exact congrArg Prod.fst (hu.injective (F.injective this))
    · obtain ⟨y, hy, hyq⟩ : u' (q, 0) ∈ F '' frontier A := by
        rw [hfr, hu'.frontier_eq]; exact mem_range_self q
      rw [hu.frontier_eq] at hy
      obtain ⟨p, rfl⟩ := hy
      exact ⟨p, congrArg Prod.fst (hu'.injective ((hs₁ p).trans hyq))⟩
  let b : S ≃ₜ S' := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective s₁ hs₁b) hs₁c
  obtain ⟨Φ, G, hG, hG0, hG1⟩ := exists_diffeomorph_areIsotopic b
  let G' : I × S' ≃ₜ I × S' := ((Homeomorph.refl I).prodCongr b.symm).trans G
  obtain ⟨r, hr2, hr0, hrfar⟩ := exists_homeomorph_heights G' (fun p => hG _)
    fun q => (hG0 _).trans (Prod.ext rfl (b.apply_symm_apply q))
  obtain ⟨T, hT, hTout⟩ := exists_homeomorph_extend hu'.isOpenEmbedding r
    (isCompact_univ.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))) fun z hz => hrfar z <| by
      by_contra! h
      exact hz ⟨mem_univ _, abs_le.1 h.le⟩
  have hTA := hu'.image_eq T hT (fun y hy => hTout y fun h => hy (image_subset_range _ _ h))
    fun z => by rw [hr2]
  refine ⟨F.trans T, Φ, ?_, fun p => ?_⟩
  · rw [show ⇑(F.trans T) = ⇑T ∘ ⇑F from rfl, image_comp, hF, hTA]
  · show T (F (u (p, 0))) = _
    rw [← hs₁ p, hT, hr0]
    show u' ((G (1, b.symm (s₁ p))).2, 0) = _
    rw [show s₁ p = b p from rfl, b.symm_apply_apply, hG1]
    rfl

omit [T2Space S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S] [T2Space P] [ChartedSpace E3 P]
  [IsManifold (𝓡 3) ∞ P] in
/-- Near the middle a bicollar of a compact surface is read in any open set about the middle. -/
theorem exists_band_subset {u : S × ℝ → P} (hu : Continuous u) {W : Set P} (hW : IsOpen W)
    (h0 : ∀ p, u (p, 0) ∈ W) : ∃ δ > 0, ∀ p t, |t| < δ → u (p, t) ∈ W := by
  obtain ⟨v, w, -, hw, hv, hw0, hvw⟩ := generalized_tube_lemma (isCompact_univ (X := S))
    (isCompact_singleton (x := (0 : ℝ))) (hW.preimage hu) (by
      rintro ⟨p, t⟩ ⟨-, rfl : t = 0⟩
      exact h0 p)
  obtain ⟨δ, hδ, hδw⟩ := Metric.isOpen_iff.1 hw 0 (hw0 rfl)
  exact ⟨δ, hδ, fun p t ht => hvw (a := (p, t)) ⟨hv (mem_univ p), hδw (by simpa using ht)⟩⟩

/-- The line is carried into an interval about zero by a smooth map with a smooth inverse which
keeps zero and the signs. -/
theorem exists_squash {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℝ → ℝ, IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ q ∧ Injective q ∧ q 0 = 0 ∧
      (∀ t, |q t| < δ) ∧ ∀ t, (q t ≤ 0 ↔ t ≤ 0) := by
  let e := OpenPartialHomeomorph.univBall (0 : ℝ) δ
  have hes : e.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have het : e.target = ball 0 δ := OpenPartialHomeomorph.univBall_target _ hδ
  have hform : ∀ t, e t = δ * ((√(1 + t ^ 2))⁻¹ * t) := fun t => by
    simp [e, OpenPartialHomeomorph.univBall, hδ, OpenPartialHomeomorph.univUnitBall]
  refine ⟨e, fun t => ?_, fun a b h => e.injOn (hes ▸ mem_univ a) (hes ▸ mem_univ b) h,
    OpenPartialHomeomorph.univBall_apply_zero _ _, fun t => ?_, fun t => ?_⟩
  · exact ⟨{ toPartialEquiv := e.toPartialEquiv
             open_source := e.open_source
             open_target := e.open_target
             contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
             contMDiffOn_invFun := het ▸
               OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn },
      hes ▸ mem_univ t, fun _ _ => rfl⟩
  · simpa [het] using e.map_source (hes ▸ mem_univ t)
  · have hs : (0 : ℝ) < (√(1 + t ^ 2))⁻¹ := by positivity
    rw [hform, ← mul_assoc]
    exact mul_nonpos_iff_pos_imp_nonpos.trans ⟨fun h => h.1 (mul_pos hδ hs), fun h =>
      ⟨fun _ => h, fun _ => (mul_pos hδ hs).le⟩⟩

omit [T2Space S] [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 2) ∞ S'] [T2Space P] [IsManifold (𝓡 3) ∞ P]
  [IsManifold (𝓡 3) ∞ P'] in
/-- A homeomorphism that carries one middle onto the other by a diffeomorphism is changed in the
second bicollar to be a local diffeomorphism about the first middle. -/
theorem exists_homeomorph_regular_middle {A : Set P} {u : S × ℝ → P} (hu : IsSideBicollar A u)
    {A' : Set P'} {u' : S' × ℝ → P'} (hu' : IsSideBicollar A' u') (F : P ≃ₜ P')
    (hF : F '' A = A') (Φ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S') (hΦ : ∀ p, F (u (p, 0)) = u' (Φ p, 0)) :
    ∃ F₂ : P ≃ₜ P', F₂ '' A = A' ∧ range (fun p => u (p, 0)) ⊆ Smoothing.regularSet F₂ := by
  obtain ⟨δ, hδ, hδW⟩ := exists_band_subset (hu.isOpenEmbedding.continuous)
    (hu'.isOpenEmbedding.isOpen_range.preimage F.continuous)
    fun p => ⟨_, (hΦ p).symm⟩
  obtain ⟨q, hq, hqi, hq0, hqδ, hqs⟩ := exists_squash hδ
  let a : S' × ℝ → P := u ∘ Prod.map Φ.symm q
  have hqo : IsOpenEmbedding q := .of_continuous_injective_isOpenMap hq.contMDiff.continuous hqi
    hq.isLocalHomeomorph.isOpenMap
  have ha : IsOpenEmbedding a :=
    hu.isOpenEmbedding.comp (Φ.symm.toHomeomorph.isOpenEmbedding.prodMap hqo)
  have hw : ∀ z, ∃ y, u' y = F (a z) := fun z => hδW _ _ (hqδ z.2)
  choose w hw using hw
  have hwo : IsOpenEmbedding w := by
    refine IsOpenEmbedding.of_comp w hu'.isOpenEmbedding ?_
    rw [show u' ∘ w = F ∘ a from funext hw]
    exact F.isOpenEmbedding.comp ha
  have hw0 : ∀ x, w (x, 0) = (x, 0) := fun x => hu'.injective <| by
    rw [hw]
    show F (u (Φ.symm x, q 0)) = _
    rw [hq0, hΦ, Φ.apply_symm_apply]
  have hwsgn : ∀ z, (w z).2 ≤ 0 ↔ z.2 ≤ 0 := fun z => by
    rw [← hu'.mem_iff (w z).1, Prod.mk.eta, hw, ← hF, F.injective.mem_set_image]
    show u (Φ.symm z.1, q z.2) ∈ A ↔ _
    rw [hu.mem_iff, hqs]
  have hne : ∀ z, z.2 ≠ 0 → (w z).2 ≠ 0 := fun z hz h => hz <| by
    have e : w z = w ((w z).1, 0) := by rw [hw0]; exact Prod.ext rfl h
    exact congrArg Prod.snd (hwo.injective e)
  obtain ⟨J, hJ, -, ⟨K, hK, hKJ⟩, hJmid, hJw⟩ := exists_isotopy_bicollar hwo hw0
    (fun x t ht => lt_of_not_ge fun h => ht.not_ge ((hwsgn (x, t)).1 h))
    fun x t ht => lt_of_le_of_ne ((hwsgn (x, t)).2 ht.le) (hne (x, t) ht.ne)
  let r : S' × ℝ ≃ₜ S' × ℝ :=
    { toFun := fun z => (J (1, z)).2
      invFun := fun z => (J.symm (1, z)).2
      left_inv := fun z => by
        show (J.symm (1, (J (1, z)).2)).2 = z
        rw [show ((1 : I), (J (1, z)).2) = J (1, z) from Prod.ext (hJ (1, z)).symm rfl,
          J.symm_apply_apply]
      right_inv := fun z => by
        have h1 : (J.symm (1, z)).1 = 1 := by rw [← hJ (J.symm (1, z)), J.apply_symm_apply]
        show (J (1, (J.symm (1, z)).2)).2 = z
        rw [show ((1 : I), (J.symm (1, z)).2) = J.symm (1, z) from Prod.ext h1.symm rfl,
          J.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hrK : ∀ z ∉ K, r z = z := fun z hz => congrArg Prod.snd (hKJ 1 z hz)
  have hr0 : ∀ x, r (x, 0) = (x, 0) := fun x => congrArg Prod.snd (hJmid 1 x)
  obtain ⟨T, hT, hTout⟩ := exists_homeomorph_extend hu'.isOpenEmbedding r hK hrK
  have hTA := hu'.image_eq T hT (fun y hy => hTout y fun h => hy (image_subset_range _ _ h))
    (snd_le_zero_iff_of_fix r hK hrK hr0)
  refine ⟨F.trans T, by rw [show ⇑(F.trans T) = ⇑T ∘ ⇑F from rfl, image_comp, hF, hTA], ?_⟩
  rintro _ ⟨p, rfl⟩
  have hnear : (F.trans T) ∘ a =ᶠ[𝓝 (Φ p, (0 : ℝ))] u' := by
    filter_upwards [(isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds
      (show |((Φ p, (0 : ℝ)) : S' × ℝ).2| < 1 / 8 by simp)] with z (hz : |z.2| < 1 / 8)
    show T (F (a z)) = u' z
    rw [← hw, hT]
    exact congrArg u' (congrArg Prod.snd (hJw z.1 z.2 hz.le))
  have ha' : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ a (Φ p, 0) :=
    ((Φ.symm.isLocalDiffeomorph _).prodMap (hq 0)).comp (K := 𝓡 3) (P := P) (hu.isLocalDiffeomorph _)
  have := ha'.of_comp_right (h := F.trans T)
    ((hu'.isLocalDiffeomorph _).congr_of_eventuallyEq hnear)
  rwa [show a (Φ p, 0) = u (p, 0) by simp [a, hq0]] at this

/-- An isotopy that fixes the frontier of a closed set keeps it. -/
theorem image_eq_of_isIsotopicToIdRel {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsClosed A) {K : Set X} (hK : frontier A ⊆ K) {f : X ≃ₜ X}
    (hf : IsIsotopicToIdRel K f) : f '' A = A := by
  obtain ⟨F, hF, hF0, hF1, hFK⟩ := hf
  have key : ∀ x, f x ∈ A ↔ x ∈ A := fun x => by
    by_cases hx : x ∈ frontier A
    · have : f x = x := congrArg Prod.snd ((hF1 x).symm.trans (hFK 1 x (hK hx)))
      rw [this]
    let c : I → X := fun s => (F (s, x)).2
    have hc : Continuous c := continuous_snd.comp (F.continuous.comp (Continuous.prodMk_left x))
    have hmiss : ∀ s, c s ∉ frontier A := fun s hs => hx <| by
      have e : F (s, x) = F (s, c s) := by rw [hFK s _ (hK hs)]; exact Prod.ext (hF _) rfl
      rw [show x = c s from congrArg Prod.snd (F.injective e)]
      exact hs
    have hpre : IsClopen (c ⁻¹' A) := by
      refine ⟨hA.preimage hc, ?_⟩
      have : c ⁻¹' A = c ⁻¹' interior A := by
        ext s
        refine ⟨fun hs => by_contra fun h => hmiss s ?_, fun hs => interior_subset (s := A) hs⟩
        rw [hA.frontier_eq]
        exact ⟨hs, h⟩
      rw [this]
      exact isOpen_interior.preimage hc
    have h0 : c 0 = x := congrArg Prod.snd (hF0 x)
    have h1 : c 1 = f x := congrArg Prod.snd (hF1 x)
    rcases isClopen_iff.1 hpre with h | h
    · exact iff_of_false (fun hx' => (eq_empty_iff_forall_notMem.1 h) 1 (by rwa [mem_preimage, h1]))
        fun hx' => (eq_empty_iff_forall_notMem.1 h) 0 (by rwa [mem_preimage, h0])
    · exact iff_of_true (h1 ▸ h.ge (mem_univ 1)) (h0 ▸ h.ge (mem_univ 0))
  ext y
  refine ⟨fun ⟨x, hx, e⟩ => e ▸ (key x).2 hx, fun hy => ⟨f.symm y, ?_, f.apply_symm_apply y⟩⟩
  rw [← key, f.apply_symm_apply]
  exact hy

/-- A homeomorphism carrying a side with a bicollar onto another one is changed to one which still
does so and is a local diffeomorphism at the points of a given compact set. -/
theorem exists_homeomorph_regular_of_sides {A : Set P} {u : S × ℝ → P} (hu : IsSideBicollar A u)
    {A' : Set P'} {u' : S' × ℝ → P'} (hu' : IsSideBicollar A' u') (F : P ≃ₜ P')
    (hF : F '' A = A') {C : Set P} (hC : IsCompact C) :
    ∃ F' : P ≃ₜ P', F' '' A = A' ∧ C ⊆ Smoothing.regularSet F' := by
  obtain ⟨F₁, Φ, hF₁, hΦ⟩ := exists_homeomorph_middle hu hu' F hF
  obtain ⟨F₂, hF₂, hreg⟩ := exists_homeomorph_regular_middle hu hu' F₁ hF₁ Φ hΦ
  have hm : IsCompact (range fun p => u (p, (0 : ℝ))) := isCompact_range
    (hu.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨φ, hφ, -, hφr⟩ := Smoothing.exists_isIsotopicToIdRel_regular F₂ hC hm.isClosed hreg
    isOpen_univ (subset_univ C)
  refine ⟨φ.trans F₂, ?_, fun x hx => hφr (.inl hx)⟩
  rw [show ⇑(φ.trans F₂) = ⇑F₂ ∘ ⇑φ from rfl, image_comp,
    image_eq_of_isIsotopicToIdRel hu.isClosed (K := univᶜ ∪ range fun p => u (p, (0 : ℝ)))
      (hu.frontier_eq ▸ subset_union_right) hφ, hF₂]

/-- If a homeomorphism of compact manifolds carries a side with a bicollar onto another one, so
does a diffeomorphism. -/
theorem exists_diffeomorph_of_sides [CompactSpace P] {A : Set P} {u : S × ℝ → P}
    (hu : IsSideBicollar A u) {A' : Set P'} {u' : S' × ℝ → P'} (hu' : IsSideBicollar A' u')
    (F : P ≃ₜ P') (hF : F '' A = A') : ∃ D : P ≃ₘ⟮𝓡 3, 𝓡 3⟯ P', D '' A = A' := by
  obtain ⟨F', hF', hr⟩ := exists_homeomorph_regular_of_sides hu hu' F hF isCompact_univ
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ F' := fun x => hr (mem_univ x)
  exact ⟨hloc.diffeomorphOfBijective F'.bijective, hF'⟩

end Bridge

end
