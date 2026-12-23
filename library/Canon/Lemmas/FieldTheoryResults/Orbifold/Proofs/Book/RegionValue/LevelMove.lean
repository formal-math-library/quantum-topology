/-
Paths of maps that keep the heights, extended to moves of diagrams.
-/
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.RibbonGraph.Cutoff
import Canon.Lemmas.RibbonGraph.Surface.CubeMap
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.BesideLines

/-!
# Moves along paths that keep the heights

A diagram that is the image of a figure under an injective local diffeomorphism of an open set
keeps its value when this map follows a path of such maps that keep the heights, keep the inner
points of the diagram in the open cube and rest near the points of the bottom and the top.

Route: the motion read back on the image, cut off inside the open cube, is an isotopy of space.

## Main results

* `FieldTheoryResults.Orbifold.exists_levelMoved`: the moved diagram, with the same value.
-/

open CategoryTheory MonoidalCategory Set Filter Function Topology RibbonGraphB
open scoped ContDiff

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- A linear map of space under which the standard basis has nonzero determinant is injective. -/
theorem injective_of_det3_ne_zero (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)
    (h : det3 (L (1, 0, 0)) (L (0, 1, 0)) (L (0, 0, 1)) ≠ 0) : Injective L := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hpos : 0 < det3 ((-L) (1, 0, 0)) ((-L) (0, 1, 0)) ((-L) (0, 0, 1)) := by
      simp only [det3, neg_apply, Prod.fst_neg, Prod.snd_neg] at hlt ⊢
      linarith
    exact fun x y e => injective_of_det3_pos _ hpos (by simp [e])
  · exact injective_of_det3_pos _ hgt

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C]

/-- **Paths that keep the heights move diagrams without changing their values.** -/
theorem exists_levelMoved {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {A B : Boundary C}
    (hA : A.IsCentred) (hB : B.IsCentred) (D : Diagram A B) {O : Set (ℝ × ℝ × ℝ)}
    (hO : IsOpen O) {F : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ O))
    (hlev : ∀ l ∈ Icc (0 : ℝ) 1, ∀ x ∈ O, (F l x).2.2 = (F 0 x).2.2)
    (hinj : ∀ l ∈ Icc (0 : ℝ) 1, InjOn (F l) O)
    (hdet : ∀ l ∈ Icc (0 : ℝ) 1, ∀ x ∈ O, det3 (fderiv ℝ (F l) x (1, 0, 0))
      (fderiv ℝ (F l) x (0, 1, 0)) (fderiv ℝ (F l) x (0, 0, 1)) ≠ 0)
    {T : Figure C} {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hKO : K ⊆ O) (hT : LiesIn T K)
    (hD : D.figure = T.map (F 0))
    (hmem : ∀ l ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, F 0 x ∈ openCube → F l x ∈ openCube)
    (hfix : ∀ top, ∀ a ∈ (if top then B else A).pts, ∀ e ∈ K,
      F 0 e = (a.1.1, a.1.2, level top) → ∀ᶠ x in 𝓝 e, ∀ l ∈ Icc (0 : ℝ) 1, F l x = F 0 x) :
    ∃ D' : Diagram A B, D'.figure = T.map (F 1) ∧
      D'.presentedVal hθ hA hB = D.presentedVal hθ hA hB := by
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hFl : ∀ l, ContDiffOn ℝ ∞ (F l) O := fun l =>
    hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x hx => ⟨mem_univ l, hx⟩
  have hFd : ∀ l, ∀ x ∈ O, HasFDerivAt (F l) (fderiv ℝ (F l) x) x := fun l x hx =>
    (((hFl l).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  set G := invFunOn (F 0) O
  obtain ⟨hR, hG⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv hO (hFl 0) (hinj 0 h0I)
    fun x hx => ⟨injective_of_det3_ne_zero _ (hdet 0 h0I x hx),
      LinearMap.surjective_of_injective (f := (fderiv ℝ (F 0) x).toLinearMap)
        (injective_of_det3_ne_zero _ (hdet 0 h0I x hx))⟩
  have hGF : ∀ x ∈ O, G (F 0 x) = x := fun x hx => (hinj 0 h0I).leftInvOn_invFunOn hx
  -- the part of the figure that moves
  set K' := {x ∈ K | F 0 x ∈ D.support} \
    interior {x | ∀ l ∈ Icc (0 : ℝ) 1, F l x = F 0 x}
  have hK₀ : IsCompact {x ∈ K | F 0 x ∈ D.support} := by
    have h := ((hFl 0).continuousOn.mono hKO).preimage_isClosed_of_isClosed hK.isClosed
      D.isCompact_support.isClosed
    exact hK.of_isClosed_subset h inter_subset_left
  have hK' : IsCompact K' := hK₀.diff isOpen_interior
  have hK'c : F 0 '' K' ⊆ openCube ∩ F 0 '' O := by
    rintro _ ⟨x, ⟨⟨hxK, hxs⟩, hxW⟩, rfl⟩
    refine ⟨?_, mem_image_of_mem _ (hKO hxK)⟩
    rcases D.mem_support_iff_figure.1 hxs with ⟨z, hz, hzx⟩ | ⟨_, ⟨c, rfl⟩, q, hq⟩
    · rcases D.mem_openCube_or_of_mem_figure hz with h | ⟨top, a, ha, h⟩
      · exact hzx ▸ h
      · exact absurd (mem_interior_iff_mem_nhds.2 (hfix top a ha x hxK (hzx.symm.trans h))) hxW
    · exact hq ▸ D.plaque_mem_openCube c _ q.2
  have hopen : IsOpen (openCube : Set (ℝ × ℝ × ℝ)) := by
    have hI : IsOpen (Ioo (0 : ℝ) 1) := isOpen_Ioo
    have h₁ : IsOpen ((fun p : ℝ × ℝ × ℝ => p.1) ⁻¹' Ioo (0 : ℝ) 1) :=
      hI.preimage (by fun_prop)
    have h₂ : IsOpen ((fun p : ℝ × ℝ × ℝ => p.2.1) ⁻¹' Ioo (0 : ℝ) 1) :=
      hI.preimage (by fun_prop)
    have h₃ : IsOpen ((fun p : ℝ × ℝ × ℝ => p.2.2) ⁻¹' Ioo (0 : ℝ) 1) :=
      hI.preimage (by fun_prop)
    have h := (h₁.inter h₂).inter h₃
    exact h
  obtain ⟨L, hL, hK'L, hLc⟩ := exists_compact_between
    (hK'.image_of_continuousOn ((hFl 0).continuousOn.mono (sdiff_subset.trans
      ((sep_subset _ _).trans hKO)))) (hopen.inter hR) hK'c
  obtain ⟨χ, hχ, -, hχ1, hχ0⟩ :=
    exists_contDiff_one_nhds_of_subset_interior (t := L)
      (hK'.image_of_continuousOn ((hFl 0).continuousOn.mono (sdiff_subset.trans
        ((sep_subset _ _).trans hKO)))).isClosed hK'L
  set H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t y => y + χ y • (F t (G y) - y)
  have hHout : ∀ t, ∀ y ∉ L, H t y = y := fun t y hy => by simp [H, hχ0 y hy]
  have hH : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => H z.1 z.2 := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨t, y⟩
    by_cases hy : y ∈ L
    · have hyR := (hLc hy).2
      have hg : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => G z.2) (t, y) :=
        ContDiffAt.comp (g := G) (t, y) (hG.contDiffAt (hR.mem_nhds hyR)) contDiffAt_snd
      have hFy : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => F z.1 (G z.2)) (t, y) :=
        ContDiffAt.comp (g := uncurry F) (f := fun z : ℝ × ℝ × ℝ × ℝ => (z.1, G z.2)) (t, y)
          (hF.contDiffAt ((isOpen_univ.prod hO).mem_nhds ⟨mem_univ t, invFunOn_mem hyR⟩))
          (contDiffAt_fst.prodMk hg)
      exact contDiffAt_snd.add (((hχ.comp contDiff_snd).contDiffAt).smul
        (hFy.sub contDiffAt_snd))
    · refine contDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [(hL.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hy] with z hz
        using hHout z.1 z.2 hz
  have h0 : ∀ y, H 0 y = y := fun y => by
    by_cases hy : y ∈ L
    · simp [H, show F 0 (G y) = y from invFunOn_eq (hLc hy).2]
    · exact hHout 0 y hy
  -- near the diagram the motion is the path read back
  have hnear : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, F 0 x ∈ D.support →
      (fun x' => H t (F 0 x')) =ᶠ[𝓝 x] F t := fun t ht x hx hxs => by
    by_cases hxW : x ∈ interior {x | ∀ l ∈ Icc (0 : ℝ) 1, F l x = F 0 x}
    · filter_upwards [isOpen_interior.mem_nhds hxW, hO.mem_nhds (hKO hx)] with x' hx' hxO
      simp [H, hGF x' hxO, (interior_subset hx' :) t ht]
    · have hev : ∀ᶠ x' in 𝓝 x, χ (F 0 x') = 1 :=
        (((hFl 0).continuousOn.continuousAt (hO.mem_nhds (hKO hx))).tendsto).eventually
          (hχ1.filter_mono
          (nhds_le_nhdsSet (mem_image_of_mem _ (show x ∈ K' from ⟨⟨hx, hxs⟩, hxW⟩))))
      filter_upwards [hev, hO.mem_nhds (hKO hx)] with x' hx' hxO
      simp [H, hx', hGF x' hxO]
  have hHd : ∀ t y, HasFDerivAt (H t) (fderiv ℝ (H t) y) y := fun t y =>
    ((hH.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) y).hasFDerivAt
  have hcomp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, F 0 x ∈ D.support → ∀ v,
      fderiv ℝ (H t) (F 0 x) (fderiv ℝ (F 0) x v) = fderiv ℝ (F t) x v := fun t ht x hx hxs v => by
    rw [← ((((hHd t _).comp x (hFd 0 x (hKO hx))).congr_of_eventuallyEq
      (hnear t ht x hx hxs).symm).unique (hFd t x (hKO hx)))]
    rfl
  have hlevel : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, (H t y).2.2 = y.2.2 := fun t ht y => by
    by_cases hy : y ∈ L
    · have hm : (F t (G y)).2.2 = y.2.2 :=
        (hlev t ht _ (invFunOn_mem (hLc hy).2)).trans
          (congrArg (fun z => z.2.2) (invFunOn_eq (hLc hy).2))
      simp [H, hm]
    · rw [hHout t y hy]
  -- the points of the diagram
  have hpts : ∀ p ∈ D.support, ∃ x ∈ K, F 0 x = p := fun p hp => by
    rw [D.mem_support_iff_figure, hD] at hp
    rcases hp with ⟨_, ⟨z, hz, rfl⟩, rfl⟩ | ⟨_, ⟨w, hw, rfl⟩, q, rfl⟩
    · exact ⟨_, hT.1 z hz, rfl⟩
    · exact ⟨_, hT.2 w hw q, rfl⟩
  obtain ⟨p₀, q₀, hp₀, -, hq₀, hLh⟩ := exists_heightBounds hL fun y hy => (hLc hy).1
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ D.support, 0 < det3 (fderiv ℝ (H t) p (1, 0, 0))
      (fderiv ℝ (H t) p (0, 1, 0)) (fderiv ℝ (H t) p (0, 0, 1)) := fun t ht p hp => by
    obtain ⟨x, hx, rfl⟩ := hpts p hp
    set δ : ℝ → ℝ := fun s => det3 (fderiv ℝ (H s) (F 0 x) (1, 0, 0))
      (fderiv ℝ (H s) (F 0 x) (0, 1, 0)) (fderiv ℝ (H s) (F 0 x) (0, 0, 1))
    have hne : ∀ s ∈ Icc (0 : ℝ) 1, δ s ≠ 0 := fun s hs e => hdet s hs x (hKO hx) (by
      rw [← hcomp s hs x hx hp, ← hcomp s hs x hx hp, ← hcomp s hs x hx hp, det3_map]
      exact mul_eq_zero_of_left e _)
    have hc : Continuous δ := by
      have hd : Continuous fun s => fderiv ℝ (H s) (F 0 x) :=
        ((ContDiff.fderiv (n := ∞) (m := ∞) (g := fun _ : ℝ => F 0 x) hH contDiff_const
          (by simp)).continuous)
      unfold δ det3
      fun_prop
    have h1 : δ 0 = 1 := by
      have : fderiv ℝ (H 0) (F 0 x) = ContinuousLinearMap.id ℝ _ := by
        rw [show H 0 = id from funext h0, fderiv_id]
      simp [δ, this, det3]
    by_contra hle
    obtain ⟨s, hs, hs0⟩ :=
      intermediate_value_Icc' ht.1 hc.continuousOn ⟨not_lt.1 hle, by rw [h1]; exact zero_le_one⟩
    exact hne s ⟨hs.1, hs.2.trans ht.2⟩ hs0
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (H t) D.support ∧
      (∃ η > 0, ∀ p : ℝ × ℝ × ℝ, (p.2.2 ≤ η ∨ 1 - η ≤ p.2.2) → H t p = p) ∧
      (∀ p ∈ D.support, p ∈ openCube → H t p ∈ openCube) ∧
      (∀ z ∈ D.figure.1, LinearIndependent ℝ ![fderiv ℝ (H t) z.1 z.2.1,
        fderiv ℝ (H t) z.1 z.2.2.1]) ∧
      (∀ c, ∀ q ∈ unitSquare, 0 < det3 (fderiv ℝ (H t) (D.plaque c q) (1, 0, 0))
        (fderiv ℝ (H t) (D.plaque c q) (0, 1, 0)) (fderiv ℝ (H t) (D.plaque c q) (0, 0, 1))) ∧
      ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (H t) (D.plaque c q)
        (fderiv ℝ (D.plaque c) q (0, 1))).2.2 := fun t ht => by
    refine ⟨fun p hp p' hp' e => ?_, ⟨min p₀ (1 - q₀), lt_min hp₀ (sub_pos.2 hq₀), fun p hp =>
      hHout t p fun hpL => ?_⟩, fun p hp hpc => ?_, fun z hz => ?_,
      fun c q hq => hpos t ht _ (D.plaque_mem_support c hq), fun c q hq => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := hpts p hp
      obtain ⟨x', hx', rfl⟩ := hpts p' hp'
      rw [(hnear t ht x hx hp).eq_of_nhds, (hnear t ht x' hx' hp').eq_of_nhds] at e
      rw [hinj t ht (hKO hx) (hKO hx') e]
    · obtain ⟨h₁, h₂⟩ := hLh p hpL
      rcases hp with h | h <;> linarith [min_le_left p₀ (1 - q₀), min_le_right p₀ (1 - q₀)]
    · obtain ⟨x, hx, rfl⟩ := hpts p hp
      rw [(hnear t ht x hx hp).eq_of_nhds]
      exact hmem t ht x hx hpc
    · obtain ⟨h2, h3⟩ := D.ne_of_mem_figure hz
      have h := ((LinearIndependent.pair_iff' h2).2 fun a ha => h3 a ha.symm).map'
        (fderiv ℝ (H t) z.1).toLinearMap (LinearMap.ker_eq_bot.2
          (injective_of_det3_pos _ (hpos t ht _ (D.fst_mem_support_of_mem_figure hz))))
      rw [linearIndependent_fin2] at h
      exact linearIndependent_fin2.2 (by simpa using h)
    · set L₃ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
      have e : HasFDerivAt (fun y => (H t y).2.2) L₃ (D.plaque c q) := by
        simp only [hlevel t ht]
        exact L₃.hasFDerivAt
      rw [show (fderiv ℝ (H t) (D.plaque c q) (fderiv ℝ (D.plaque c) q (0, 1))).2.2 =
        L₃ (fderiv ℝ (D.plaque c) q (0, 1)) from
        DFunLike.congr_fun ((L₃.hasFDerivAt.comp _ (hHd t _)).unique e) _]
      exact D.plaque_upward c q hq
  have hout : ∀ t, ∀ p ∉ openCube, H t p = p := fun t p hp =>
    hHout t p fun hpL => hp (hLc hpL).1
  obtain ⟨hinjH, hface, hcube, hstrand, hdetH, hup⟩ := hd 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨E, hE⟩ := D.exists_map (contDiff_slice hH 1) hinjH hface hcube hstrand hdetH hup
  refine ⟨E, hE.trans ?_, ((Diagram.isotopic_of_maps hH h0 hout hd hE).presentedVal_eq hθ hA
    hB).symm⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hz : ∀ z ∈ T.1, F 0 z.1 ∈ D.support := fun z hz => by
    rw [D.mem_support_iff_figure, hD]
    exact Or.inl ⟨_, mem_image_of_mem _ hz, rfl⟩
  have hw : ∀ w ∈ T.2, ∀ q, F 0 (w.1 q) ∈ D.support := fun w hw q => by
    rw [D.mem_support_iff_figure, hD]
    exact Or.inr ⟨_, mem_image_of_mem _ hw, q, rfl⟩
  rw [hD]
  refine Prod.ext ((image_image _ _ _).trans (image_congr fun z hz' => ?_))
    ((image_image _ _ _).trans (image_congr fun w hw' => ?_))
  · have hzK := hT.1 z hz'
    simp [(hnear 1 h1I z.1 hzK (hz z hz')).eq_of_nhds, hcomp 1 h1I z.1 hzK (hz z hz')]
  · exact Prod.ext (funext fun q =>
      (hnear 1 h1I _ (hT.2 w hw' q) (hw w hw' q)).eq_of_nhds) rfl

end FieldTheoryResults.Orbifold

end
