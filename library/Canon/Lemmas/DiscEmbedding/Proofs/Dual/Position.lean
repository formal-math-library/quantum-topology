import Canon.Lemmas.DiscEmbedding.Generic.Push
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.WhitneyPosition
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# General position of an immersed Whitney disc

An immersed Whitney disc whose edge is in position to two families of surfaces is pushed, without
a change near the edge, into general position to them: inside it then has finitely many double
points and finitely many intersections with each family, and no point is two of these.

## Main results

* `DiscEmbedding.exists_isWhitneyPosition`: the position.
-/

open Set Function Filter MeasureTheory Module Manifold HandleCalculus.Wall
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} {M : Type*}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M] [T2Space M]
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  {HX : Type*} [TopologicalSpace HX] {J : ModelWithCorners ℝ EX HX} [J.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold J ∞ X] [T2Space X]
  [SecondCountableTopology X]
  {q : ℂ × ℂ → M} {N : Set (ℂ × ℂ)} {χ : ℂ → ℝ}

section Family

variable (hM : finrank ℝ EM = 4) (hX : finrank ℝ EX = 2) (hN : IsOpen N)
  (hq : ∀ p ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) I ∞ q p) (hχ : ContDiff ℝ ∞ χ)
  {α : Type*} [Finite α] {sX OX : Set X} {f : α → X → M}

include hM hX hN hq hχ

omit [T2Space M] [T2Space X] in
/-- Almost every push meets a family of surfaces at isolated points, none double. -/
private theorem ae_family (hOX : IsOpen OX) (hOXs : OX ⊆ sX)
    (hf : ∀ a, ContMDiffOn J I ∞ (f a) sX) :
    ∀ᵐ A ∂(Measure.addHaar : Measure (Fin 6 → ℂ × ℂ)), ∀ a, ∀ x : ℂ, χ x ≠ 0 →
      push χ A x ∈ N → ∀ s ∈ OX, q (push χ A x) = f a s →
        (∀ᶠ z in 𝓝 (x, s), q (push χ A z.1) = f a z.2 → z = (x, s)) ∧
        ∀ y : ℂ, x ≠ y → χ y ≠ 0 → push χ A y ∈ N → q (push χ A y) ≠ f a s := by
  obtain ⟨C, hC, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun i : X => (chartAt HX i).source) fun i => (chartAt HX i).open_source
  have : Countable C := hC.to_subtype
  have hU : ∀ i : X, IsOpen ((extChartAt J i).target ∩ (extChartAt J i).symm ⁻¹' OX) := fun i =>
    (continuousOn_extChartAt_symm i).isOpen_inter_preimage (isOpen_extChartAt_target i) hOX
  have hc : ∀ a (i : X), ContMDiffOn 𝓘(ℝ, EX) I 1 (f a ∘ (extChartAt J i).symm)
      ((extChartAt J i).target ∩ (extChartAt J i).symm ⁻¹' OX) := fun a i =>
    ((hf a).of_le (by simp)).comp ((contMDiffOn_extChartAt_symm i).mono inter_subset_left)
      fun u hu => hOXs hu.2
  have hall : ∀ᵐ A ∂(Measure.addHaar : Measure (Fin 6 → ℂ × ℂ)), ∀ p : α × C,
      (∀ x : ℂ, χ x ≠ 0 → push χ A x ∈ N →
        ∀ u ∈ (extChartAt J (p.2 : X)).target ∩ (extChartAt J (p.2 : X)).symm ⁻¹' OX,
          q (push χ A x) = (f p.1 ∘ (extChartAt J (p.2 : X)).symm) u →
          ∀ (v : ℂ) (w : EX),
            (show EM from mfderiv 𝓘(ℝ, ℂ) I (fun z => q (push χ A z)) x v) =
              mfderiv 𝓘(ℝ, EX) I (f p.1 ∘ (extChartAt J (p.2 : X)).symm) u w → v = 0 ∧ w = 0) ∧
      ∀ x y : ℂ, x ≠ y → χ x ≠ 0 → χ y ≠ 0 → push χ A x ∈ N → push χ A y ∈ N →
        ∀ u ∈ (extChartAt J (p.2 : X)).target ∩ (extChartAt J (p.2 : X)).symm ⁻¹' OX,
          q (push χ A x) = (f p.1 ∘ (extChartAt J (p.2 : X)).symm) u →
            q (push χ A y) ≠ (f p.1 ∘ (extChartAt J (p.2 : X)).symm) u :=
    (ae_all_iff (ι := α × C)).2 fun p =>
      (ae_transverse_surface hN hq hM (hχ.of_le (by simp)) Measure.addHaar (hU _) (hc p.1 _) hX).and
        (ae_not_double_on_surface hN hq hM (hχ.of_le (by simp)) Measure.addHaar (hU _) (hc p.1 _)
          hX.le)
  filter_upwards [hall] with A hA a x hx hxN s hs heq
  obtain ⟨i, hi, hsi⟩ : ∃ i ∈ C, s ∈ (chartAt HX i).source := by
    have h : s ∈ ⋃ i ∈ C, (chartAt HX i).source := by
      rw [hcov]; exact mem_iUnion.2 ⟨s, mem_chart_source HX s⟩
    simpa using h
  have hse : s ∈ (extChartAt J i).source := by rwa [extChartAt_source]
  have hu : extChartAt J i s ∈ (extChartAt J i).target ∩ (extChartAt J i).symm ⁻¹' OX :=
    ⟨(extChartAt J i).map_source hse, by
      rw [mem_preimage, (extChartAt J i).left_inv hse]; exact hs⟩
  have hval : (f a ∘ (extChartAt J i).symm) (extChartAt J i s) = f a s := by
    rw [comp_apply, (extChartAt J i).left_inv hse]
  obtain ⟨htr, hd⟩ := hA (a, ⟨i, hi⟩)
  refine ⟨?_, fun y hxy hy hyN h => hd x y hxy hx hy hxN hyN _ hu (heq.trans hval.symm)
    (h.trans hval.symm)⟩
  have hdx : MDifferentiableAt 𝓘(ℝ, ℂ) I (fun z => q (push χ A z)) x :=
    ((hq _ hxN).contMDiffAt.mdifferentiableAt (by simp)).comp x
      ((contDiff_push hχ A).differentiable (by simp) x).mdifferentiableAt
  have hiso := eventually_eq_of_transverse hdx
    (((hc a i).contMDiffAt ((hU i).mem_nhds hu)).mdifferentiableAt one_ne_zero)
    (heq.trans hval.symm) (htr x hx hxN _ hu (heq.trans hval.symm))
  have hcont : ContinuousAt (fun z : ℂ × X => (z.1, extChartAt J i z.2)) (x, s) :=
    continuousAt_fst.prodMk ((continuousAt_extChartAt' hse).comp continuousAt_snd)
  filter_upwards [hcont.eventually hiso,
    continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds' hse)] with z hz hzs hzeq
  have hz2 : z.2 ∈ (extChartAt J i).source := hzs
  have h := hz (by rw [comp_apply, (extChartAt J i).left_inv hz2]; exact hzeq)
  exact Prod.ext (Prod.ext_iff.1 h).1 ((extChartAt J i).injOn hz2 hse (Prod.ext_iff.1 h).2)

omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] [FiniteDimensional ℝ EX] [J.Boundaryless]
  [IsManifold J ∞ X] [SecondCountableTopology X] hM hX hN in
/-- Isolated meetings with a family in a compact part are finitely many. -/
private theorem finite_family {D : Set ℂ} (hD : IsCompact D) (hcX : IsCompact sX)
    (hf : ∀ a, ContMDiffOn J I ∞ (f a) sX) (hrim : ∀ a, ∀ s ∈ sX \ OX, f a s ∉ q '' N)
    {A : Fin 6 → ℂ × ℂ} (hDN : ∀ x ∈ D, push χ A x ∈ N)
    (hiso : ∀ a, ∀ x ∈ D, ∀ s ∈ OX, q (push χ A x) = f a s →
      ∀ᶠ z in 𝓝 (x, s), q (push χ A z.1) = f a z.2 → z = (x, s)) :
    {x | x ∈ D ∧ q (push χ A x) ∈ ⋃ a, f a '' sX}.Finite ∧
      ∀ a, {s | s ∈ sX ∧ f a s ∈ (fun x => q (push χ A x)) '' D}.Finite := by
  have hfin : ∀ a, {z : ℂ × X | z ∈ D ×ˢ sX ∧ q (push χ A z.1) = f a z.2}.Finite := fun a => by
    have hcl : IsCompact {z : ℂ × X | z ∈ D ×ˢ sX ∧ q (push χ A z.1) = f a z.2} := by
      refine (hD.prod hcX).of_isClosed_subset ?_ fun z hz => hz.1
      refine ContinuousOn.preimage_isClosed_of_isClosed
        (f := fun z : ℂ × X => (q (push χ A z.1), f a z.2)) (ContinuousOn.prodMk
          (fun z hz => ?_) ((hf a).continuousOn.comp continuousOn_snd fun z hz => hz.2))
        (hD.prod hcX).isClosed isClosed_diagonal
      exact ((hq _ (hDN _ hz.1)).contMDiffAt.continuousAt.comp_of_eq
        ((contDiff_push hχ A).continuous.comp continuous_fst).continuousAt
          rfl).continuousWithinAt
    have h := finite_inter_of_eventually
      (P := {z : ℂ × X | q (push χ A z.1) = f a z.2}) hcl fun z hz => ?_
    · exact h.subset fun z hz => ⟨hz, hz.2⟩
    · obtain ⟨⟨hzD, hzs⟩, hzeq⟩ := hz
      refine hiso a z.1 hzD z.2 ?_ hzeq
      by_contra hns
      exact hrim a z.2 ⟨hzs, hns⟩ ⟨_, hDN _ hzD, hzeq⟩
  refine ⟨(Set.finite_iUnion fun a => (hfin a).image Prod.fst).subset ?_, fun a =>
    ((hfin a).image Prod.snd).subset ?_⟩
  · rintro x ⟨hx, hxF⟩
    obtain ⟨a, s, hs, hsx⟩ := mem_iUnion.1 hxF
    exact mem_iUnion.2 ⟨a, (x, s), ⟨⟨hx, hs⟩, hsx.symm⟩, rfl⟩
  · rintro s ⟨hs, x, hx, hxs⟩
    exact ⟨(x, s), ⟨⟨hx, hs⟩, hxs⟩, rfl⟩

end Family

variable {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY]
  {HY : Type*} [TopologicalSpace HY] {J' : ModelWithCorners ℝ EY HY} [J'.Boundaryless]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold J' ∞ Y] [T2Space Y]
  [SecondCountableTopology Y] {α β : Type*} [Finite α] [Finite β]
  {sX OX : Set X} {sY OY : Set Y}

/-- The two edges form a compact set. -/
private theorem isCompact_edges : IsCompact (bottomEdge ∪ topEdge) :=
  (isCompact_whitneyDisc.inter_right (isClosed_eq Complex.continuous_im continuous_const)).union
    (isCompact_whitneyDisc.inter_right
      (isClosed_eq Complex.continuous_im (continuous_const.sub (Complex.continuous_re.pow 2))))

omit [IsManifold I ∞ M] [FiniteDimensional ℝ EM] [T2Space M] in
/-- Near the edges a closed set which holds one sheet meets the disc only in its edge. -/
private theorem eventually_mem_edge {F : Set M} (hF : IsClosed F) {e : Set ℂ} {sh : Set (ℂ × ℂ)}
    (hsh : ∀ w ∈ whitneyDisc, ((w, 0) : ℂ × ℂ) ∈ sh → w ∈ e)
    (hsheet : ∀ w ∈ e, ∀ᶠ p in 𝓝 ((w, 0) : ℂ × ℂ), q p ∈ F → p ∈ sh)
    {w : ℂ} (hqw : ContinuousAt q (w, 0)) (hcorner : q (w, 0) ∈ F → w ∈ e) :
    ∀ᶠ u in 𝓝 w, u ∈ whitneyDisc → q (u, 0) ∈ F → u ∈ e := by
  have hi : ContinuousAt (fun u : ℂ => ((u, 0) : ℂ × ℂ)) w :=
    (continuous_id.prodMk continuous_const).continuousAt
  by_cases hwF : q (w, 0) ∈ F
  · filter_upwards [hi.eventually (hsheet w (hcorner hwF))] with u hu hud huF
    exact hsh u hud (hu huF)
  · filter_upwards [(hqw.comp_of_eq hi rfl).preimage_mem_nhds (hF.isOpen_compl.mem_nhds hwF)]
      with u hu _ huF
    exact absurd huF hu

omit [TopologicalSpace M] [T2Space M] in
/-- The points of a surface over the inside of a disc, when all of these are over a part `D`. -/
private theorem finite_stray {Z : Type*} {sZ OZ : Set Z} {k : Z → M} {h : ℂ → M} {D : Set ℂ}
    {S : Set M} (hint : ∀ w ∈ interior whitneyDisc, h w ∈ S → w ∈ D) (hk : k '' sZ ⊆ S)
    (hout : ∀ z ∈ sZ \ OZ, ∀ w ∈ interior whitneyDisc, k z ≠ h w)
    (hfin : {z | z ∈ sZ ∧ k z ∈ h '' D}.Finite) :
    {z | z ∈ sZ ∧ k z ∈ h '' interior whitneyDisc}.Finite ∧
      {z | z ∈ sZ ∧ k z ∈ h '' interior whitneyDisc} ⊆ OZ := by
  refine ⟨hfin.subset ?_, ?_⟩
  · rintro z ⟨hz, w, hw, hwz⟩
    exact ⟨hz, w, hint w hw (hwz.symm ▸ hk ⟨z, hz, rfl⟩), hwz⟩
  · rintro z ⟨hz, w, hw, hwz⟩
    by_contra hn
    exact hout z ⟨hz, hn⟩ w hw hwz.symm

/-- **General position of an immersed Whitney disc.** -/
theorem exists_isWhitneyPosition (hM : finrank ℝ EM = 4) (hX : finrank ℝ EX = 2)
    (hY : finrank ℝ EY = 2) (hN : IsOpen N)
    (hq : ∀ p ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) I ∞ q p) (hpl : whitneyPlate ⊆ N)
    (hcX : IsCompact sX) (hOX : IsOpen OX) (hOXs : OX ⊆ sX) (hcY : IsCompact sY)
    (hOY : IsOpen OY) (hOYs : OY ⊆ sY) {f : α → X → M} {g : β → Y → M}
    (hf : ∀ a, ContMDiffOn J I ∞ (f a) sX) (hg : ∀ b, ContMDiffOn J' I ∞ (g b) sY)
    (hfrim : ∀ a, ∀ x ∈ sX \ OX, f a x ∉ q '' N) (hgrim : ∀ b, ∀ y ∈ sY \ OY, g b y ∉ q '' N)
    (hmeet : ((⋃ a, f a '' sX) ∩ ⋃ b, g b '' sY).Finite)
    (hbm : ∀ w ∈ bottomEdge, q (w, 0) ∈ ⋃ a, f a '' sX)
    (hbs : ∀ w ∈ bottomEdge, ∀ᶠ p in 𝓝 ((w, 0) : ℂ × ℂ), q p ∈ ⋃ a, f a '' sX → p ∈ sheet)
    (hbc : ∀ w ∈ bottomEdge, q (w, 0) ∈ ⋃ b, g b '' sY → w ∈ topEdge)
    (htm : ∀ w ∈ topEdge, q (w, 0) ∈ ⋃ b, g b '' sY)
    (hts : ∀ w ∈ topEdge, ∀ᶠ p in 𝓝 ((w, 0) : ℂ × ℂ), q p ∈ ⋃ b, g b '' sY → p ∈ sheet')
    (htc : ∀ w ∈ topEdge, q (w, 0) ∈ ⋃ a, f a '' sX → w ∈ bottomEdge)
    (hinj : InjOn (fun w => q (w, 0)) (bottomEdge ∪ topEdge)) :
    ∃ (q' : ℂ × ℂ → M) (N' : Set (ℂ × ℂ)),
      (∀ᶠ p in 𝓝ˢ ((bottomEdge ∪ topEdge) ×ˢ ({0} : Set ℂ)), q' p = q p) ∧
      q' '' N' ⊆ q '' N ∧
      IsWhitneyPosition I q' N' (⋃ a, f a '' sX) (⋃ b, g b '' sY) ∧
      (∀ a, {x | x ∈ sX ∧ f a x ∈ (fun w => q' (w, 0)) '' interior whitneyDisc}.Finite ∧
        {x | x ∈ sX ∧ f a x ∈ (fun w => q' (w, 0)) '' interior whitneyDisc} ⊆ OX) ∧
      ∀ b, {y | y ∈ sY ∧ g b y ∈ (fun w => q' (w, 0)) '' interior whitneyDisc}.Finite ∧
        {y | y ∈ sY ∧ g b y ∈ (fun w => q' (w, 0)) '' interior whitneyDisc} ⊆ OY := by
  classical
  set F := ⋃ a, f a '' sX
  set G := ⋃ b, g b '' sY
  have hF : IsClosed F := isClosed_iUnion_of_finite fun a =>
    (hcX.image_of_continuousOn (hf a).continuousOn).isClosed
  have hG : IsClosed G := isClosed_iUnion_of_finite fun b =>
    (hcY.image_of_continuousOn (hg b).continuousOn).isClosed
  set K₀ := bottomEdge ∪ topEdge
  have hK₀ : IsCompact K₀ := isCompact_edges
  have hK₀W : K₀ ⊆ whitneyDisc := union_subset (fun w h => h.1) fun w h => h.1
  have hzero : Continuous fun u : ℂ => ((u, 0) : ℂ × ℂ) := continuous_id.prodMk continuous_const
  have hmemN : ∀ w ∈ whitneyDisc, ((w, 0) : ℂ × ℂ) ∈ N := fun w hw => hpl ⟨hw, rfl⟩
  -- `q` is injective near the edges
  obtain ⟨V, hV, hK₀V, hVinj⟩ : ∃ V, IsOpen V ∧ (∀ w ∈ K₀, ((w, 0) : ℂ × ℂ) ∈ V) ∧
      InjOn q (V ∩ N) := by
    have hi : InjOn q ((fun w : ℂ => ((w, 0) : ℂ × ℂ)) '' K₀) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
      rw [hinj ha hb h]
    obtain ⟨t, ht, htinj⟩ := hi.exists_mem_nhdsSet (hK₀.image hzero)
      (fun x ⟨w, hw, hwx⟩ => hwx ▸ (hq _ (hmemN w (hK₀W hw))).contMDiffAt.continuousAt)
      fun x ⟨w, hw, hwx⟩ => hwx ▸ (hq _ (hmemN w (hK₀W hw))).exists_injOn
    obtain ⟨V, hV, hKV, hVt⟩ := mem_nhdsSet_iff_exists.1 ht
    exact ⟨V, hV, fun w hw => hKV ⟨w, hw, rfl⟩, htinj.mono (inter_subset_left.trans hVt)⟩
  -- the part of the plane near the edges where nothing happens
  obtain ⟨R, hR, hK₀R, hRgood⟩ : ∃ R, IsOpen R ∧ K₀ ⊆ R ∧ ∀ u ∈ R, ((u, 0) : ℂ × ℂ) ∈ V ∧
      (u ∈ whitneyDisc → (q (u, 0) ∈ F → u ∈ bottomEdge) ∧ (q (u, 0) ∈ G → u ∈ topEdge)) := by
    set P : Set ℂ := {u | ((u, 0) : ℂ × ℂ) ∈ V ∧ (u ∈ whitneyDisc →
      (q (u, 0) ∈ F → u ∈ bottomEdge) ∧ (q (u, 0) ∈ G → u ∈ topEdge))}
    refine ⟨interior P, isOpen_interior, fun w hw => mem_interior_iff_mem_nhds.2 ?_,
      fun u hu => (interior_subset hu : u ∈ P)⟩
    have hqw := (hq _ (hmemN w (hK₀W hw))).contMDiffAt.continuousAt
    filter_upwards [hzero.continuousAt.preimage_mem_nhds (hV.mem_nhds (hK₀V w hw)),
      eventually_mem_edge hF (e := bottomEdge) (sh := sheet)
        (fun u hu h => ⟨hu, h.1⟩) hbs hqw (fun h => hw.elim id fun ht => htc w ht h),
      eventually_mem_edge hG (e := topEdge) (sh := sheet')
        (fun u hu h => ⟨hu, h.1⟩) hts hqw (fun h => hw.elim (fun hb => hbc w hb h) id)]
      with u hu1 hu2 hu3 using ⟨hu1, fun hud => ⟨hu2 hud, hu3 hud⟩⟩
  obtain ⟨W, hW, hK₀W', hWR⟩ := normal_exists_closure_subset hK₀.isClosed hR hK₀R
  obtain ⟨W₂, hW₂, hK₀W₂, hW₂W⟩ := normal_exists_closure_subset hK₀.isClosed hW hK₀W'
  obtain ⟨χ, hχs, hχ, -⟩ :=
    (isClosed_closure (s := W₂)).isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have hχ0 : ∀ x ∈ W₂, χ x = 0 := fun x hx => by
    by_contra h
    exact (hχs.subset (mem_support.2 h)) (subset_closure hx)
  have hχ1 : ∀ x ∉ W, χ x ≠ 0 := fun x hx =>
    mem_support.1 (hχs.symm.subset fun h => hx (hW₂W h))
  set D := whitneyDisc \ W
  set B := whitneyDisc ∩ closure W
  have hD : IsCompact D := isCompact_whitneyDisc.diff hW
  have hB : IsCompact B := isCompact_whitneyDisc.inter_right isClosed_closure
  have hDB : ∀ x ∈ whitneyDisc, x ∈ D ∨ x ∈ B := fun x hx => by
    by_cases h : x ∈ W
    exacts [Or.inr ⟨hx, subset_closure h⟩, Or.inl ⟨hx, h⟩]
  -- the curves and points to be missed
  have hedge₁ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ × ℂ) ∞ fun t : ℝ => (((t : ℂ)), (0 : ℂ)) :=
    (Complex.ofRealCLM.contDiff.prodMk contDiff_const).contMDiff
  have hedge₂ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ × ℂ) ∞
      fun t : ℝ => ((t : ℂ) + ((1 - t ^ 2 : ℝ) : ℂ) * Complex.I, (0 : ℂ)) :=
    ((Complex.ofRealCLM.contDiff.add ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.sub (contDiff_id.pow 2))).mul contDiff_const)).prodMk
        contDiff_const).contMDiff
  have hcurve : ∀ e : ℝ → ℂ × ℂ, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ × ℂ) ∞ e →
      ∀ᵐ A ∂(Measure.addHaar : Measure (Fin 6 → ℂ × ℂ)), ∀ x : ℂ, χ x ≠ 0 →
        push χ A x ∈ N → ∀ t ∈ e ⁻¹' N, q (push χ A x) ≠ q (e t) := fun e he =>
    ae_ne_of_finrank_lt hN hq hM (hχ.of_le (by simp)) Measure.addHaar
      (hN.preimage he.continuous)
      (fun t ht => (((hq _ ht).contMDiffAt.comp t (he t)).of_le (by simp)).contMDiffWithinAt)
      (by simp)
  have : Countable ↑(F ∩ G) := hmeet.countable.to_subtype
  have hpts : ∀ᵐ A ∂(Measure.addHaar : Measure (Fin 6 → ℂ × ℂ)), ∀ p : ↑(F ∩ G),
      ∀ x : ℂ, χ x ≠ 0 → push χ A x ∈ N → q (push χ A x) ≠ p :=
    ae_all_iff.2 fun p => (ae_ne_of_finrank_lt hN hq hM (hχ.of_le (by simp)) Measure.addHaar
      (U := (univ : Set ℝ)) (c := fun _ => (p : M)) isOpen_univ contMDiffOn_const (by simp)).mono
        fun A hA x hx hxN => hA x hx hxN 0 trivial
  -- choose the coefficient
  have hsmall : ∀ᶠ A in 𝓝 (0 : Fin 6 → ℂ × ℂ),
      (∀ z ∈ whitneyDisc, push χ A z ∈ N) ∧ (∀ z ∈ B, push χ A z ∈ V ∩ N) ∧ InjOn (push χ A) B ∧
      (∀ z ∈ B \ W₂, push χ A z ∈ N ∩ q ⁻¹' (Fᶜ ∩ Gᶜ)) ∧
      ∀ z ∈ whitneyDisc, Bijective (fderiv ℝ (pushMap χ A) (z, 0)) := by
    have hc : Continuous χ := hχ.continuous
    refine (eventually_push_mem hc isCompact_whitneyDisc hN hmemN).and <|
      (eventually_push_mem hc hB (hV.inter hN) fun z hz =>
        ⟨(hRgood z (hWR hz.2)).1, hmemN z hz.1⟩).and <|
      (eventually_injOn_push (hχ.of_le (by simp)) hB).and <|
      (eventually_push_mem hc (hB.diff hW₂) (ContinuousOn.isOpen_inter_preimage
        (fun p hp => (hq p hp).contMDiffAt.continuousAt.continuousWithinAt) hN
        (hF.isOpen_compl.inter hG.isOpen_compl)) fun z hz => ⟨hmemN z hz.1.1, ?_⟩).and <|
      eventually_bijective_fderiv_pushMap (hχ.of_le (by simp)) isCompact_whitneyDisc
    have hg' := (hRgood z (hWR hz.1.2)).2 hz.1.1
    exact ⟨fun h => hz.2 (hK₀W₂ (Or.inl (hg'.1 h))), fun h => hz.2 (hK₀W₂ (Or.inr (hg'.2 h)))⟩
  obtain ⟨A, ⟨hAN, hAV, hAinj, hAB, hAb⟩, hAf, hAg, hAd, hA₁, hA₂, hAp⟩ :=
    exists_of_eventually_of_ae hsmall
      ((ae_family hM hX hN hq hχ hOX hOXs hf).and <|
        (ae_family hM hY hN hq hχ hOY hOYs hg).and <|
        (ae_transverse_double hN hq hM (hχ.of_le (by simp)) Measure.addHaar).and <|
        (hcurve _ hedge₁).and <| (hcurve _ hedge₂).and hpts)
  set q' : ℂ × ℂ → M := fun p => q (pushMap χ A p)
  set N' : Set (ℂ × ℂ) := pushMap χ A ⁻¹' N ∩
    {p | IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (pushMap χ A) p}
  have hN' : IsOpen N' := by
    refine (hN.preimage (contDiff_pushMap hχ A).continuous).inter (isOpen_iff_mem_nhds.2 ?_)
    rintro p ⟨Φ, hp, heq⟩
    exact mem_of_superset (Φ.open_source.mem_nhds hp) fun x hx => ⟨Φ, hx, heq⟩
  have hq' : ∀ p ∈ N', IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) I ∞ q' p := fun p hp =>
    IsLocalDiffeomorphAt.comp (g := q) (f := pushMap χ A) _ _ hp.2 (hq _ hp.1)
  have hnear : ∀ p : ℂ × ℂ, p.1 ∈ W₂ → q' p = q p := fun p hp => by
    simp only [q', pushMap_eq_of_eq_zero A (hχ0 _ hp)]
  have hedgeq : ∀ w ∈ K₀, q' (w, 0) = q (w, 0) := fun w hw => hnear _ (hK₀W₂ hw)
  have hedgeev : ∀ w ∈ K₀, ∀ᶠ p in 𝓝 ((w, 0) : ℂ × ℂ), q' p = q p := fun w hw =>
    mem_of_superset ((hW₂.preimage continuous_fst).mem_nhds (x := ((w, 0) : ℂ × ℂ)) (hK₀W₂ hw))
      hnear
  -- near the edges the pushed disc meets the families only in its edges
  have hband : ∀ x ∈ B, (q (push χ A x) ∈ F → x ∈ bottomEdge) ∧
      (q (push χ A x) ∈ G → x ∈ topEdge) := fun x hx => by
    by_cases hx₂ : x ∈ W₂
    · rw [push_eq_of_eq_zero A (hχ0 x hx₂)]
      exact (hRgood x (hWR hx.2)).2 hx.1
    · exact ⟨fun h => absurd h (hAB x ⟨hx, hx₂⟩).2.1, fun h => absurd h (hAB x ⟨hx, hx₂⟩).2.2⟩
  have hBinj : ∀ x ∈ B, ∀ y ∈ B, q (push χ A x) = q (push χ A y) → x = y := fun x hx y hy h =>
    hAinj hx hy (hVinj (hAV x hx) (hAV y hy) h)
  have hD1 : ∀ x ∈ D, χ x ≠ 0 := fun x hx => hχ1 x hx.2
  have hmiss : ∀ x ∈ D, ∀ w ∈ K₀, q (push χ A x) ≠ q (w, 0) := fun x hx w hw => by
    rcases hw with hw | hw
    · have hwe : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [hw.2])
      rw [hwe]
      exact hA₁ x (hD1 x hx) (hAN x hx.1) w.re (by rw [mem_preimage, ← hwe]; exact hmemN w hw.1)
    · have hwe : w = (w.re : ℂ) + ((1 - w.re ^ 2 : ℝ) : ℂ) * Complex.I :=
        Complex.ext (by simp [-Complex.ofReal_pow]) (by simp [-Complex.ofReal_pow, hw.2])
      rw [hwe]
      exact hA₂ x (hD1 x hx) (hAN x hx.1) w.re (by rw [mem_preimage, ← hwe]; exact hmemN w hw.1)
  have hinner : ∀ x ∈ interior whitneyDisc, q (push χ A x) ∈ F ∪ G → x ∈ D := fun x hx h =>
    (hDB x (interior_subset hx)).resolve_right fun hxB => notMem_interior_of_mem_edge
      (h.imp (hband x hxB).1 (hband x hxB).2) hx
  obtain ⟨hfinF, hfinf⟩ := finite_family hq hχ hD hcX hf hfrim (fun x hx => hAN x hx.1)
    fun a x hx s hs h => (hAf a x (hD1 x hx) (hAN x hx.1) s hs h).1
  obtain ⟨hfinG, hfing⟩ := finite_family hq hχ hD hcY hg hgrim (fun x hx => hAN x hx.1)
    fun b x hx s hs h => (hAg b x (hD1 x hx) (hAN x hx.1) s hs h).1
  have hsingleF : ∀ x ∈ D, q (push χ A x) ∈ F → ∀ y ∈ D, q (push χ A y) = q (push χ A x) →
      y = x := fun x hx hxF y hy hyx => by
    obtain ⟨a, s, hs, hsx⟩ := mem_iUnion.1 hxF
    by_cases hsO : s ∈ OX
    · by_contra hne
      exact (hAf a x (hD1 x hx) (hAN x hx.1) s hsO hsx.symm).2 y (Ne.symm hne) (hD1 y hy)
        (hAN y hy.1) (hyx.trans hsx.symm)
    · exact absurd ⟨_, hAN x hx.1, hsx.symm⟩ (hfrim a s ⟨hs, hsO⟩)
  have hsingleG : ∀ x ∈ D, q (push χ A x) ∈ G → ∀ y ∈ D, q (push χ A y) = q (push χ A x) →
      y = x := fun x hx hxG y hy hyx => by
    obtain ⟨b, s, hs, hsx⟩ := mem_iUnion.1 hxG
    by_cases hsO : s ∈ OY
    · by_contra hne
      exact (hAg b x (hD1 x hx) (hAN x hx.1) s hsO hsx.symm).2 y (Ne.symm hne) (hD1 y hy)
        (hAN y hy.1) (hyx.trans hsx.symm)
    · exact absurd ⟨_, hAN x hx.1, hsx.symm⟩ (hgrim b s ⟨hs, hsO⟩)
  -- finitely many double points
  have hdouble : {z : ℂ × ℂ | z ∈ D ×ˢ whitneyDisc ∧
      q (push χ A z.1) = q (push χ A z.2) ∧ z.1 ≠ z.2}.Finite := by
    refine (finite_inter_of_eventually (hD.prod isCompact_whitneyDisc)
      (P := {z : ℂ × ℂ | q (push χ A z.1) = q (push χ A z.2) ∧ z.1 ≠ z.2}) ?_)
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hdiff : ∀ z ∈ whitneyDisc, MDifferentiableAt 𝓘(ℝ, ℂ) I (fun u => q (push χ A u)) z :=
      fun z hz => ((hq _ (hAN z hz)).contMDiffAt.mdifferentiableAt (by simp)).comp z
        ((contDiff_push hχ A).differentiable (by simp) z).mdifferentiableAt
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨U, hU, hUinj⟩ := (hq' (x, 0) ⟨by simpa [pushMap_apply_zero] using hAN x hy,
        isLocalDiffeomorphAt_pushMap hχ A (hAb x hy)⟩).exists_injOn
      have hU' := hzero.continuousAt.preimage_mem_nhds hU
      filter_upwards [prod_mem_nhds hU' hU'] with z hz hP
      exact absurd (congrArg Prod.fst (hUinj hz.1 hz.2 hP.1)) hP.2
    · by_cases hxy' : q (push χ A x) = q (push χ A y)
      · exact (eventually_eq_of_transverse (hdiff x hx.1) (hdiff y hy) hxy'
          (hAd x y hxy (hD1 x hx) (hAN x hx.1) (hAN y hy) hxy')).mono fun z hz hP => hz hP.1
      · have hc : ContinuousAt (fun z : ℂ × ℂ => (q (push χ A z.1), q (push χ A z.2))) (x, y) :=
          ((hdiff x hx.1).continuousAt.comp_of_eq continuousAt_fst rfl).prodMk
            ((hdiff y hy).continuousAt.comp_of_eq continuousAt_snd rfl)
        filter_upwards [hc.preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds hxy')]
          with z hz hP
        exact absurd hP.1 hz
  refine ⟨q', N', eventually_nhdsSet_iff_forall.2 ?_, ?_, ?_,
    fun a => finite_stray hinner (fun p hp => Or.inl (mem_iUnion.2 ⟨a, hp⟩))
      (fun z hz w hw h => hfrim a z hz ⟨_, hAN w (interior_subset hw), h.symm⟩) (hfinf a),
    fun b => finite_stray hinner (fun p hp => Or.inr (mem_iUnion.2 ⟨b, hp⟩))
      (fun z hz w hw h => hgrim b z hz ⟨_, hAN w (interior_subset hw), h.symm⟩) (hfing b)⟩
  · rintro ⟨w, z⟩ ⟨hw, rfl : z = 0⟩
    exact hedgeev w hw
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, hp.1, rfl⟩
  refine
    { isOpen := hN'
      isLocalDiffeomorphAt := hq'
      plate_subset := ?_
      bottom_mem := fun w hw => by rw [hedgeq w (Or.inl hw)]; exact hbm w hw
      bottom_sheet := fun w hw => by
        filter_upwards [hedgeev w (Or.inl hw), hbs w hw] with p hp hp' h using hp' (hp ▸ h)
      bottom_corner := fun w hw h => hbc w hw (hedgeq w (Or.inl hw) ▸ h)
      top_mem := fun w hw => by rw [hedgeq w (Or.inr hw)]; exact htm w hw
      top_sheet := fun w hw => by
        filter_upwards [hedgeev w (Or.inr hw), hts w hw] with p hp hp' h using hp' (hp ▸ h)
      top_corner := fun w hw h => htc w hw (hedgeq w (Or.inr hw) ▸ h)
      edge_single := ?_
      finite_left := hfinF.subset fun x hx => ⟨hinner x hx.1 (Or.inl hx.2), hx.2⟩
      finite_right := hfinG.subset fun x hx => ⟨hinner x hx.1 (Or.inr hx.2), hx.2⟩
      finite_double := ?_
      notMem_both := fun x hx hxF hxG => hAp ⟨_, hxF, hxG⟩ x
        (hD1 x (hinner x hx (Or.inl hxF))) (hAN x (interior_subset hx)) rfl
      single := ?_ }
  · rintro ⟨w, z⟩ ⟨hw, rfl : z = 0⟩
    exact ⟨by simpa [pushMap_apply_zero] using hAN w hw,
      isLocalDiffeomorphAt_pushMap hχ A (hAb w hw)⟩
  · rintro w hw ⟨y, z⟩ ⟨hy, rfl : z = 0⟩ heq
    have heq' : q (push χ A y) = q (w, 0) := heq.trans (hedgeq w hw)
    rcases hDB y hy with hyD | hyB
    · exact absurd heq' (hmiss y hyD w hw)
    · rw [hBinj y hyB w ⟨hK₀W hw, subset_closure (hK₀W' hw)⟩ heq]
  · refine ((hdouble.image Prod.fst).union (hdouble.image Prod.snd)).subset ?_
    rintro x ⟨hx, ⟨y, z⟩, ⟨hy, rfl : z = 0⟩, heq, hne⟩
    have hxy : x ≠ y := fun h => hne (by rw [h])
    rcases hDB x (interior_subset hx) with hxD | hxB
    · exact Or.inl ⟨(x, y), ⟨⟨hxD, hy⟩, heq.symm, hxy⟩, rfl⟩
    · rcases hDB y hy with hyD | hyB
      · exact Or.inr ⟨(y, x), ⟨⟨hyD, interior_subset hx⟩, heq, hxy.symm⟩, rfl⟩
      · exact absurd (hBinj x hxB y hyB heq.symm) hxy
  · rintro x hx hxFG ⟨y, z⟩ ⟨hy, rfl : z = 0⟩ heq
    have hxD := hinner x hx hxFG
    rcases hDB y hy with hyD | hyB
    · exact Prod.ext (hxFG.elim (fun h => hsingleF x hxD h y hyD heq)
        fun h => hsingleG x hxD h y hyD heq) rfl
    · have heq' : q (push χ A y) = q (push χ A x) := heq
      have hye : y ∈ K₀ := hxFG.imp (fun h => (hband y hyB).1 (heq'.symm ▸ h))
        fun h => (hband y hyB).2 (heq'.symm ▸ h)
      exact absurd (heq.symm.trans (hedgeq y hye)) (hmiss x hxD y hye)

end DiscEmbedding
