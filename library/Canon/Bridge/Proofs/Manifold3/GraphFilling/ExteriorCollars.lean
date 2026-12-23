/-
Collared tori in a manifold from a cut of the exterior of a tube.
-/
import Canon.Bridge.Proofs.Manifold3.CompressibleTorus.Region
import Canon.Manifold3.CutAlong
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior

/-!
# The pieces of the exterior of a tube in the manifold

Let the exterior of a tube in a closed 3-manifold be cut along finitely many disjoint tori.  The
tori, with their collars shrunk, and one torus inside the tube make a family of disjointly
collared tori in the manifold; the complement of the open bands about them is the cut exterior
and a smaller solid torus.

## Main results

* `Manifold3.GraphFilling.exists_collars_of_exterior`
-/

noncomputable section

open Set Function Topology Metric
open Canon (SolidTorus IsTube knotExterior)

namespace Manifold3.GraphFilling

/-- A map of the line onto the interval `(-3, 3)` fixing `1` and `-1`. -/
private def squeeze (t : ℝ) : ℝ := 3 * t / (2 + |t|)

private theorem continuous_squeeze : Continuous squeeze :=
  (continuous_const.mul continuous_id).div (continuous_const.add continuous_abs)
    fun t => by positivity

private theorem squeeze_one : squeeze 1 = 1 := by norm_num [squeeze]

private theorem squeeze_neg_one : squeeze (-1) = -1 := by norm_num [squeeze]

private theorem abs_squeeze_lt (t : ℝ) : |squeeze t| < 3 := by
  rw [squeeze, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 + |t|),
    div_lt_iff₀ (by positivity)]
  norm_num

private theorem strictMono_squeeze : StrictMono squeeze := fun a b hab => by
  rw [squeeze, squeeze, div_lt_div_iff₀ (by positivity) (by positivity)]
  rcases abs_cases a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
    rcases abs_cases b with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;> rw [ha, hb] <;> nlinarith

private theorem squeeze_mem_iff (t : ℝ) :
    squeeze t ∈ Ioo (-1 : ℝ) 1 ↔ t ∈ Ioo (-1 : ℝ) 1 := by
  have h1 := strictMono_squeeze.lt_iff_lt (a := -1) (b := t)
  have h2 := strictMono_squeeze.lt_iff_lt (a := t) (b := 1)
  rw [squeeze_neg_one] at h1
  rw [squeeze_one] at h2
  exact and_congr h1 h2

private theorem exists_squeeze_eq {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    ∃ t ∈ Ioo (-1 : ℝ) 1, squeeze t = s :=
  intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 1) continuous_squeeze.continuousOn
    (squeeze_one.symm ▸ squeeze_neg_one.symm ▸ hs)

/-- An embedding carries the components of a set to those of its image. -/
private theorem image_connectedComponentIn_eq {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hf : IsEmbedding f) {Z : Set α} {z : α} (hz : z ∈ Z) :
    f '' connectedComponentIn Z z = connectedComponentIn (f '' Z) (f z) := by
  refine Subset.antisymm ((isPreconnected_connectedComponentIn.image f
    hf.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem f (mem_connectedComponentIn hz))
      (image_mono (connectedComponentIn_subset _ _))) ?_
  intro y hy
  obtain ⟨x, hx, rfl⟩ := connectedComponentIn_subset _ _ hy
  have hsub : connectedComponentIn (f '' Z) (f z) ⊆ f '' Z := connectedComponentIn_subset _ _
  have hpre : IsPreconnected (f ⁻¹' connectedComponentIn (f '' Z) (f z)) := by
    rw [← hf.isInducing.isPreconnected_image,
      image_preimage_eq_of_subset (hsub.trans (image_subset_range _ _))]
    exact isPreconnected_connectedComponentIn
  refine mem_image_of_mem f (hpre.subset_connectedComponentIn
    (mem_connectedComponentIn (mem_image_of_mem f hz)) (fun w hw => ?_) hy)
  obtain ⟨v, hv, hvw⟩ := hsub hw
  exact hf.injective hvw ▸ hv

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]

/-- **The collars of the pieces of an exterior.**  A cut of the exterior of a tube along disjoint
tori gives collared tori in the manifold whose cut has as components solid tori and copies of the
components of the cut exterior. -/
theorem exists_collars_of_exterior {τ : SolidTorus → X} (hτ : IsTube τ) {N : Type}
    [TopologicalSpace N] (η : knotExterior τ ≃ₜ N) {𝒯 : Set (Set N)} (hfin : 𝒯.Finite)
    (hdis : 𝒯.PairwiseDisjoint id) (htor : ∀ T ∈ 𝒯, Nonempty (Canon.Torus ≃ₜ T)) {Z : Set N}
    (hZ : IsCutAlong (⋃₀ 𝒯) Z) :
    ∃ (ι : Type) (_ : Finite ι) (e : ι → Canon.Torus × ℝ → X),
      (∀ i, IsOpenEmbedding (e i)) ∧ (Pairwise (Disjoint on fun i => range (e i))) ∧
      ∀ y ∈ (⋃ i, e i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ,
        (∃ z ∈ Z, Nonempty (↥(connectedComponentIn Z z) ≃ₜ
          ↥(connectedComponentIn (⋃ i, e i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y))) ∨
        Nonempty (closedBall (0 : ℂ) 1 × Circle ≃ₜ
          ↥(connectedComponentIn (⋃ i, e i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y)) := by
  classical
  obtain ⟨f, hf, hτf⟩ := id hτ
  obtain ⟨c, hc, -, -, hZeq⟩ := hZ
  have : Finite 𝒯 := hfin.to_subtype
  have hNc : CompactSpace (knotExterior τ) :=
    isCompact_iff_compactSpace.1 hτ.isClosed_knotExterior.isCompact
  have hext : ∀ x, x ∈ knotExterior τ ↔ x ∉ f '' {p : Circle × ℂ | ‖p.2‖ < 1} := fun x => by
    simp only [Canon.tubeExterior, iUnion_const, mem_compl_iff]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, by simpa [SolidTorus.openPart] using hp, (hτf p).symm⟩
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      exact ⟨(z, ⟨w, mem_closedBall_zero_iff.2 (le_of_lt hw)⟩),
        by simpa [SolidTorus.openPart] using hw, hτf _⟩
  -- the collars in the manifold
  let κ : N → X := fun z => (η.symm z : knotExterior τ)
  have hκ : IsEmbedding κ := IsEmbedding.subtypeVal.comp η.symm.isEmbedding
  have hκm : ∀ z, κ z ∈ knotExterior τ := fun z => (η.symm z).2
  let ψ : ∀ T : 𝒯, Canon.Torus ≃ₜ (T : Set N) := fun T => (htor T T.2).some
  let pt : ∀ T : 𝒯, Canon.Torus → ↥(⋃₀ 𝒯) := fun T x => ⟨ψ T x, T, T.2, (ψ T x).2⟩
  have hpt : ∀ T, Continuous (pt T) := fun T => by fun_prop
  have hptd : ∀ T T' x x', pt T x = pt T' x' → T = T' := fun T T' x x' h =>
    Subtype.ext (hdis.elim_set T.2 T'.2 _ (ψ T x).2 ((congrArg Subtype.val h).symm ▸ (ψ T' x').2))
  have hpts : ∀ s : ↥(⋃₀ 𝒯), ∃ T x, pt T x = s := fun ⟨s, T, hT, hs⟩ =>
    ⟨⟨T, hT⟩, (ψ ⟨T, hT⟩).symm ⟨s, hs⟩, Subtype.ext (by simp [pt])⟩
  let b : 𝒯 → Canon.Torus × ℝ → X := fun T p => κ (c (pt T p.1, p.2))
  have hb : ∀ T, Continuous (b T) := fun T =>
    hκ.continuous.comp (hc.continuous.comp (((hpt T).comp continuous_fst).prodMk continuous_snd))
  have hbi : ∀ T, Injective (b T) := fun T p q h => by
    have h' := hc.injective (hκ.injective h)
    exact Prod.ext ((ψ T).injective (Subtype.ext (congrArg (fun w => (w.1 : N)) h')))
      (congrArg (fun w => w.2) h')
  have hbe : ∀ T, range (b T) ⊆ knotExterior τ := fun T => range_subset_iff.2 fun p => hκm _
  have hbτ : ∀ T (p : Circle × ℂ), ‖p.2‖ ≤ 1 → f p ∉ range (b T) := by
    intro T p hp hpb
    have hO : IsOpen (f ⁻¹' range (b T)) :=
      (CompressibleTorus.isOpenEmbedding_collar (hb T) (hbi T)).isOpen_range.preimage hf.continuous
    obtain ⟨O, O', hO1, hO2, h1, h2, hOO⟩ := isOpen_prod_iff.1 hO p.1 p.2 hpb
    obtain ⟨w, hwO, hw⟩ := mem_closure_iff.1
      (by rwa [closure_ball _ one_ne_zero, mem_closedBall_zero_iff] :
        p.2 ∈ closure (ball (0 : ℂ) 1)) O' hO2 h2
    exact (hext _).1 (hbe T (hOO (mk_mem_prod h1 hwO)))
      ⟨(p.1, w), mem_ball_zero_iff.1 hw, rfl⟩
  -- the room left by the collars round the tube
  let K : Set X := ⋃ T, b T '' univ ×ˢ Icc (-3) 3
  have hKc : IsCompact K := isCompact_iUnion fun T =>
    (isCompact_univ.prod isCompact_Icc).image (hb T)
  obtain ⟨U, V, -, hVo, hU, hV, hUV⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_closedBall (0 : ℂ) 1) (hKc.isClosed.isOpen_compl.preimage hf.continuous)
    fun p hp hpK => by
      obtain ⟨T, q, -, hq⟩ := mem_iUnion.1 hpK
      exact hbτ T p (mem_closedBall_zero_iff.1 hp.2) ⟨q, hq⟩
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hVo hV
  rw [thickening_closedBall hδ zero_le_one] at hthick
  set δ' := min δ 1 with hδ'
  have hδ0 : 0 < δ' := lt_min hδ one_pos
  let v : ℝ → ℝ := fun t => 3 / 4 + squeeze t / 4
  let r : ℝ → ℝ := fun t => min (v t) (1 + δ' * (v t - 1))
  have hv : ∀ t, 0 < v t ∧ v t < 3 / 2 := fun t => by
    have := abs_lt.1 (abs_squeeze_lt t)
    constructor <;> simp only [v] <;> linarith
  have hrc : Continuous r := by
    have := continuous_squeeze
    fun_prop
  have hrm : StrictMono r := fun x y hxy => by
    have := strictMono_squeeze hxy
    refine min_lt_min ?_ ?_ <;> simp only [v] <;> nlinarith
  have hr0 : ∀ t, 0 < r t := fun t =>
    lt_min (hv t).1 (by nlinarith [(hv t).1, min_le_right δ 1])
  have hrδ : ∀ t, r t < δ + 1 := fun t =>
    (min_le_right _ _).trans_lt (by nlinarith [(hv t).2, min_le_left δ 1])
  have hr1 : r 1 = 1 := by norm_num [r, v, squeeze_one]
  have hrn : r (-1) = 1 / 2 := by
    simp only [r, v, squeeze_neg_one]
    rw [min_eq_left (by nlinarith [min_le_right δ 1])]
    norm_num
  let t₀ : Canon.Torus × ℝ → X := fun p => f (p.1.1, r p.2 • (p.1.2 : ℂ))
  have hnorm : ∀ p : Canon.Torus × ℝ, ‖r p.2 • (p.1.2 : ℂ)‖ = r p.2 := fun p => by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (hr0 _).le]
  have ht₀i : Injective t₀ := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hf.injective h)
    have h3 : p.2 = q.2 := hrm.injective ((hnorm p).symm.trans ((congrArg norm h2).trans (hnorm q)))
    refine Prod.ext (Prod.ext h1 (Circle.ext ?_)) h3
    dsimp only at h2
    rw [h3] at h2
    exact smul_right_injective ℂ (hr0 q.2).ne' h2
  let e : Option 𝒯 → Canon.Torus × ℝ → X := fun i =>
    i.elim t₀ fun T p => b T (p.1, squeeze p.2)
  have he : ∀ i, IsOpenEmbedding (e i) := by
    rintro (_ | T)
    · exact CompressibleTorus.isOpenEmbedding_collar
        (hf.continuous.comp (by fun_prop)) ht₀i
    · refine CompressibleTorus.isOpenEmbedding_collar
        ((hb T).comp (continuous_fst.prodMk (continuous_squeeze.comp continuous_snd)))
        fun p q h => ?_
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hbi T h)
      exact Prod.ext h1 (strictMono_squeeze.injective h2)
  have hout : ∀ T, Disjoint (range t₀) (range (e (some T))) := fun T => by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact hUV (mk_mem_prod (hU (mem_univ p.1.1))
      (hthick (mem_ball_zero_iff.2 ((hnorm p).trans_lt (hrδ _)))))
      (mem_iUnion.2 ⟨T, (q.1, squeeze q.2), ⟨mem_univ _,
        (abs_lt.1 (abs_squeeze_lt q.2)).1.le, (abs_lt.1 (abs_squeeze_lt q.2)).2.le⟩, hq⟩)
  refine ⟨Option 𝒯, inferInstance, e, he, ?_, fun y hy => ?_⟩
  · rintro (_ | T) (_ | T') hne
    · exact absurd rfl hne
    · exact hout T'
    · exact (hout T).symm
    · refine disjoint_left.2 ?_
      rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
      exact hne (congrArg some
        (hptd T T' _ _ (congrArg Prod.fst (hc.injective (hκ.injective hq))).symm))
  -- the cut is the cut exterior and the smaller solid torus
  let B : Set X := f '' univ ×ˢ closedBall 0 (1 / 2)
  have hcut : (⋃ i, e i '' {p : Canon.Torus × ℝ | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ = κ '' Z ∪ B := by
    refine Subset.antisymm (fun x hx => ?_) ?_
    · by_cases hxe : x ∈ knotExterior τ
      · refine Or.inl ⟨η ⟨x, hxe⟩, ?_, by simp [κ]⟩
        rw [hZeq]
        rintro ⟨⟨s, t⟩, ht, hst⟩
        obtain ⟨T, u, rfl⟩ := hpts s
        obtain ⟨t', ht', rfl⟩ := exists_squeeze_eq ht
        exact hx (mem_iUnion.2 ⟨some T, (u, t'), ht', by
          show κ (c (pt T u, squeeze t')) = x
          rw [hst]; simp [κ]⟩)
      · obtain ⟨⟨z, w⟩, hw, rfl⟩ := not_not.1 ((hext x).not.1 hxe)
        rcases le_or_gt ‖w‖ (1 / 2) with hle | hgt
        · exact Or.inr ⟨(z, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hle⟩, rfl⟩
        · obtain ⟨t, ht, htr⟩ := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 1)
            hrc.continuousOn (show ‖w‖ ∈ Ioo (r (-1)) (r 1) by rw [hr1, hrn]; exact ⟨hgt, hw⟩)
          have hw0 : (0 : ℝ) < ‖w‖ := by linarith
          let u : Circle := ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.2 (by
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne'])⟩
          have hue : e none ((z, u), t) = f (z, w) := by
            show f (z, r t • ‖w‖⁻¹ • w) = f (z, w)
            rw [htr, smul_inv_smul₀ hw0.ne']
          exact absurd (mem_iUnion.2 ⟨none, mem_image_of_mem (e none)
            (show ((z, u), t) ∈ {p : Canon.Torus × ℝ | p.2 ∈ Ioo (-1 : ℝ) 1} from ht)⟩) (hue ▸ hx)
    · rintro x hx hxu
      obtain ⟨_ | T, p, hp, rfl⟩ := mem_iUnion.1 hxu
      · have hlt : r p.2 < 1 ∧ 1 / 2 < r p.2 := ⟨hr1 ▸ hrm hp.2, hrn ▸ hrm hp.1⟩
        rcases hx with ⟨z, -, hz⟩ | ⟨q, hq, hqp⟩
        · have hk : e none p ∈ knotExterior τ := hz ▸ hκm z
          exact (hext _).1 hk
            ⟨(p.1.1, r p.2 • (p.1.2 : ℂ)), (hnorm p).trans_lt hlt.1, rfl⟩
        · have := mem_closedBall_zero_iff.1 hq.2
          rw [show q = (p.1.1, r p.2 • (p.1.2 : ℂ)) from hf.injective hqp, hnorm p] at this
          linarith
      · rcases hx with ⟨z, hz, hzp⟩ | ⟨q, hq, hqp⟩
        · rw [hZeq] at hz
          exact hz ⟨_, (squeeze_mem_iff _).2 hp, (hκ.injective hzp).symm⟩
        · exact hbτ T q (by linarith [mem_closedBall_zero_iff.1 hq.2]) ⟨_, hqp.symm⟩
  have hκZ : IsClosed (κ '' Z) := by
    have : CompactSpace N := η.compactSpace
    have hZc : IsClosed Z := hZeq ▸
      (hc.isOpenMap _ (isOpen_Ioo.preimage continuous_snd)).isClosed_compl
    exact (hZc.isCompact.image hκ.continuous).isClosed
  have hBc : IsClosed B :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hf.continuous).isClosed
  have hAB : κ '' Z ∩ B = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro x ⟨⟨z, -, rfl⟩, q, hq, hqz⟩
    exact (hext _).1 (hκm z)
      ⟨q, (mem_closedBall_zero_iff.1 hq.2).trans_lt (by norm_num), hqz⟩
  have hBp : IsPreconnected B := by
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    exact (isPreconnected_univ.prod (convex_closedBall (0 : ℂ) _).isPreconnected).image f
      hf.continuous.continuousOn
  rw [hcut] at hy ⊢
  set C := connectedComponentIn (κ '' Z ∪ B) y with hC
  have hside : C ⊆ κ '' Z ∨ C ⊆ B := isPreconnected_iff_subset_of_disjoint_closed.1
    isPreconnected_connectedComponentIn _ _ hκZ hBc (connectedComponentIn_subset _ _)
    (by rw [hAB, inter_empty])
  rcases hy with ⟨z, hz, rfl⟩ | hyB
  · refine Or.inl ⟨z, hz, ⟨?_⟩⟩
    have hCeq : C = κ '' connectedComponentIn Z z := by
      rw [image_connectedComponentIn_eq hκ hz]
      refine Subset.antisymm ?_ (connectedComponentIn_mono _ subset_union_left)
      refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (Or.inl (mem_image_of_mem κ hz)))
        (hside.resolve_right fun h => ?_)
      exact hAB.subset ⟨mem_image_of_mem κ hz,
        h (mem_connectedComponentIn (Or.inl (mem_image_of_mem κ hz)))⟩
    exact (hκ.homeomorphImage _).trans (Homeomorph.setCongr hCeq.symm)
  · refine Or.inr ?_
    have hCeq : C = B := Subset.antisymm
      (hside.resolve_left fun h => hAB.subset ⟨h (mem_connectedComponentIn (Or.inr hyB)), hyB⟩)
      (hBp.subset_connectedComponentIn hyB subset_union_right)
    let g : closedBall (0 : ℂ) 1 × Circle → X := fun p => f (p.2, (1 / 2 : ℝ) • (p.1 : ℂ))
    have hg : IsEmbedding g := ((hf.continuous.comp (by fun_prop)).isClosedEmbedding
      fun p q h => by
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hf.injective h)
        exact Prod.ext (Subtype.ext (smul_right_injective ℂ (by norm_num : (1 / 2 : ℝ) ≠ 0) h2))
          h1).isEmbedding
    have hgr : range g = B := by
      refine Subset.antisymm (range_subset_iff.2 fun p => ⟨_, ⟨mem_univ _, ?_⟩, rfl⟩) ?_
      · rw [mem_closedBall_zero_iff, norm_smul]
        have := mem_closedBall_zero_iff.1 p.1.2
        norm_num
        linarith
      · rintro _ ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
        refine ⟨(⟨(2 : ℝ) • w, ?_⟩, z), ?_⟩
        · rw [mem_closedBall_zero_iff, norm_smul]
          have := mem_closedBall_zero_iff.1 hw
          norm_num
          linarith
        · show f (z, (1 / 2 : ℝ) • (2 : ℝ) • w) = f (z, w)
          rw [smul_smul]
          norm_num
    exact ⟨hg.toHomeomorph.trans (Homeomorph.setCongr (hgr.trans hCeq.symm))⟩

end Manifold3.GraphFilling

end
