/-
String links in a thickened surface: isotopy and composition in the two parts of the library.
-/
import Canon.Bridge.Proofs.Clasper.StringLink.Basic
import Canon.Bridge.Proofs.Clasper.StringLink.Graph
import Canon.Bridge.Proofs.Clasper.StringLink.Straight
import Canon.Bridge.Proofs.Clasper.StringLink.Translation
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.Composite

/-!
# Isotopy and composition of string links in the two parts of the library

An ambient isotopy that keeps the levels makes the arcs of a string link vertical near both ends,
so every string link of `Clasper.CylinderLink` is equivalent to one that is straight there.  Hence
isotopic string links of `Canon.SurfaceStringLink` are equivalent by ambient isotopies, and a
composition of string links in the sense of halves of the cylinder is a composite there.

## Main results

* `Clasper.CylinderLink.exists_equivalent_straight`: straight representatives.
* `Clasper.CylinderLink.equivalent_of_isIsotopic`: isotopic string links are equivalent.
* `Clasper.CylinderLink.isComposite_toSurface`: compositions are composites.
* `Clasper.CylinderLink.exists_composable`: any two classes have composable members.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ} {x : Fin n → S}

variable (I) in
/-- Windows at the end points with disjoint ranges. -/
theorem exists_windows [IsManifold I ∞ S] [T2Space S] (hx : ∀ i, I.IsInteriorPoint (x i))
    (hxi : Injective x) :
    ∃ φ : Fin n → EuclideanSpace ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) → S,
        (∀ i, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) I ∞
        (φ i)) ∧
      (∀ i, Topology.IsOpenEmbedding (φ i)) ∧
      (∀ i q, Bijective (mfderiv
          𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) I (φ i) q)) ∧
          (∀ i, φ i 0 = x i) ∧
      Pairwise fun i j => Disjoint (range (φ i)) (range (φ j)) := by
  obtain ⟨U, hU, hUd⟩ := (Set.finite_range x).t2_separation
  choose φ h1 h2 h3 h4 h5 _ using fun i =>
    Canon.exists_window (hx i) ((hU (x i)).2.mem_nhds (hU (x i)).1)
  exact ⟨φ, h1, h2, h3, h4, fun i j hij =>
    (hUd (mem_range_self i) (mem_range_self j) fun e => hij (hxi e)).mono (h5 i) (h5 j)⟩

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_forall_le (ε : Fin n → ℝ) (hε : ∀ i, 0 < ε i) :
    ∃ e > 0, e ≤ 1 / 6 ∧ ∀ i, e ≤ ε i := by
  rcases isEmpty_or_nonempty (Fin n) with h | h
  · exact ⟨1 / 6, by norm_num, le_rfl, fun i => isEmptyElim i⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min ε
    exact ⟨min (ε i) (1 / 6), lt_min (hε i) (by norm_num), min_le_right _ _,
      fun j => (min_le_left _ _).trans (hi j)⟩

/-- Coordinates given near the levels `0`, `1 / 2` and `1` are those of one path of tuples of
vectors on the interval, small near these levels. -/
theorem exists_verticalisingPath {e r : ℝ} (he : 0 < e) (he6 : e ≤ 1 / 6) (hr : 0 < r)
    {f₀ fm f₁ : Fin n → ℝ → EuclideanSpace ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))}
    (h₀ : ∀ i, ContDiffOn ℝ ∞ (f₀ i) (Icc 0 e))
    (h₀' : ∀ i, f₀ i 0 = 0)
    (hm : ∀ i, ContDiffOn ℝ ∞ (fm i) (Icc (1 / 2 - e) (1 / 2 + e)))
    (hm' : ∀ i, fm i (1 / 2) = 0) (h₁ : ∀ i, ContDiffOn ℝ ∞ (f₁ i) (Icc (1 - e) 1))
    (h₁' : ∀ i, f₁ i 1 = 0) :
    ∃ (W : ℝ → Fin n → EuclideanSpace ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) (δ : ℝ), 0 <
        δ ∧ δ ≤ e ∧ ContDiffOn ℝ ∞ W (Icc 0 1) ∧ W 0 = 0 ∧
      W (1 / 2) = 0 ∧ W 1 = 0 ∧ ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
        (s ≤ δ → W s i = f₀ i s ∧ ‖W s i‖ < r) ∧
        (|s - 1 / 2| ≤ δ → W s i = fm i s ∧ ‖W s i‖ < r) ∧
        (1 - δ ≤ s → W s i = f₁ i s ∧ ‖W s i‖ < r) := by
  choose A hA hA' hA'' using fun i => exists_contDiffOn_cutoff (ℓ := 0) he ((h₀ i).mono
    fun s hs => ⟨hs.2.1, by linarith [hs.1.2]⟩)
  choose B hB hB' hB'' using fun i => exists_contDiffOn_cutoff (ℓ := 1 / 2) he
    ((hm i).mono inter_subset_left)
  choose C hC hC' hC'' using fun i => exists_contDiffOn_cutoff (ℓ := 1) he ((h₁ i).mono
    fun s hs => ⟨hs.1.1, hs.2.2⟩)
  set W : ℝ → Fin n → EuclideanSpace ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := fun s i => A
      i s + B i s + C i s with hW
  have hWs : ContDiffOn ℝ ∞ W (Icc 0 1) :=
    contDiffOn_pi.2 fun i => ((hA i).add (hB i)).add (hC i)
  have hv0 : ∀ i s, |s| ≤ e / 3 → W s i = f₀ i s := fun i s hs => by
    have hs' := abs_le.1 hs
    simp only [hW]
    rw [hA' i s (by simpa using hs), hB'' i s (le_abs.2 (.inr (by linarith))),
      hC'' i s (le_abs.2 (.inr (by linarith))), add_zero, add_zero]
  have hvm : ∀ i s, |s - 1 / 2| ≤ e / 3 → W s i = fm i s := fun i s hs => by
    have hs' := abs_le.1 hs
    simp only [hW]
    rw [hA'' i s (le_abs.2 (.inl (by linarith))), hB' i s hs,
      hC'' i s (le_abs.2 (.inr (by linarith))), zero_add, add_zero]
  have hv1 : ∀ i s, |s - 1| ≤ e / 3 → W s i = f₁ i s := fun i s hs => by
    have hs' := abs_le.1 hs
    simp only [hW]
    rw [hA'' i s (le_abs.2 (.inl (by linarith))), hB'' i s (le_abs.2 (.inl (by linarith))),
      hC' i s hs, add_zero, zero_add]
  have hW0 : W 0 = 0 := funext fun i => (hv0 i 0 (by simp; linarith)).trans (h₀' i)
  have hWm : W (1 / 2) = 0 := funext fun i => (hvm i _ (by simp; linarith)).trans (hm' i)
  have hW1 : W 1 = 0 := funext fun i => (hv1 i 1 (by simp; linarith)).trans (h₁' i)
  have hsmall : ∀ ℓ ∈ Icc (0 : ℝ) 1, W ℓ = 0 →
      ∃ b > 0, ∀ s ∈ Icc (0 : ℝ) 1, |s - ℓ| < b → ∀ i, ‖W s i‖ < r := fun ℓ hℓ hℓ0 => by
    obtain ⟨b, hb, hb'⟩ := Metric.mem_nhdsWithin_iff.1
      ((hWs.continuousOn ℓ hℓ).norm.eventually (gt_mem_nhds (by simpa [hℓ0] using hr)))
    exact ⟨b, hb, fun s hs hd i =>
      (norm_le_pi_norm (W s) i).trans_lt (hb' ⟨by rwa [Metric.mem_ball, Real.dist_eq], hs⟩)⟩
  obtain ⟨b₀, hb₀, hb₀'⟩ := hsmall 0 (by norm_num) hW0
  obtain ⟨bm, hbm, hbm'⟩ := hsmall (1 / 2) (by norm_num) hWm
  obtain ⟨b₁, hb₁, hb₁'⟩ := hsmall 1 (by norm_num) hW1
  set δ := min (min (b₀ / 2) (bm / 2)) (min (b₁ / 2) (e / 3))
  have d0 : δ ≤ b₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have dm : δ ≤ bm / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have d1 : δ ≤ b₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have de : δ ≤ e / 3 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨W, δ, lt_min (lt_min (half_pos hb₀) (half_pos hbm)) (lt_min (half_pos hb₁) (by linarith)),
    by linarith, hWs, hW0, hWm, hW1, fun i s hs => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
  · have ha : |s| ≤ δ := abs_le.2 ⟨by linarith [hs.1], h⟩
    exact ⟨hv0 i s (by linarith), hb₀' s hs (by rw [sub_zero]; linarith) i⟩
  · exact ⟨hvm i s (by linarith), hbm' s hs (by linarith) i⟩
  · have ha : |s - 1| ≤ δ := abs_le.2 ⟨by linarith, by linarith [hs.2]⟩
    exact ⟨hv1 i s (by linarith), hb₁' s hs (by linarith) i⟩

omit [TopologicalSpace S] in
/-- The two maps onto the lower half of the cylinder agree. -/
theorem lowerHalf_eq (q : S × unitInterval) :
    Canon.SurfaceStringLink.lowerHalf q = lowerHalf q :=
  Prod.ext rfl (projIcc_of_mem zero_le_one (lowerHalf q).2.2)

omit [TopologicalSpace S] in
/-- The two maps onto the upper half of the cylinder agree. -/
theorem upperHalf_eq (q : S × unitInterval) :
    Canon.SurfaceStringLink.upperHalf q = upperHalf q := by
  refine Prod.ext rfl (Subtype.ext ?_)
  show ((projIcc (0 : ℝ) 1 zero_le_one ((1 + (q.2 : ℝ)) / 2) : unitInterval) : ℝ) = _
  rw [projIcc_of_mem _ ⟨by linarith [q.2.2.1], by linarith [q.2.2.2]⟩]
  show (1 + (q.2 : ℝ)) / 2 = 1 / 2 + (q.2 : ℝ) / 2
  ring

variable [IsManifold I ∞ S] [T2Space S]

namespace CylinderLink

variable (hx : ∀ i, I.IsInteriorPoint (x i))
    {φ : Fin n → EuclideanSpace ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) → S}
  (hφ : ∀ i, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) I ∞
      (φ i)) (hemb : ∀ i, Topology.IsOpenEmbedding (φ i))
  (hbij : ∀ i q, Bijective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) I (φ i) q))
      (hφ0 : ∀ i, φ i 0 = x i)

include hx in
/-- Shadow and height of an arc, as functions of the real parameter. -/
theorem isProfile_toSurface (γ : CylinderLink I x) :
    Canon.SurfaceStringLink.IsProfile I x (fun i t => (γ.toSurface.toProperLink.arc i t).1)
      fun i t => ((γ.toSurface.toProperLink.arc i t).2 : ℝ) :=
  Canon.SurfaceStringLink.isProfile_of_isProperLinkFamily hx
    γ.toSurface.toProperLink.isProperLinkFamily γ.toSurface.arc_zero γ.toSurface.arc_one

include hx hφ hemb hbij hφ0 in
/-- At small and at great heights a string link is a graph over the height in the windows. -/
theorem exists_graphs (γ : CylinderLink I x) :
    ∃ (e : ℝ) (f₀ f₁ : Fin n → ℝ → EuclideanSpace ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))),
        0 < e ∧ e ≤ 1 / 6 ∧
      (∀ i, ContDiffOn ℝ ∞ (f₀ i) (Icc 0 e) ∧ f₀ i 0 = 0 ∧
        ContDiffOn ℝ ∞ (f₁ i) (Icc (1 - e) 1) ∧ f₁ i 1 = 0) ∧
      ∀ i, ∀ q ∈ range (γ.arc i), ((q.2 : ℝ) ≤ e → q.1 = φ i (f₀ i q.2)) ∧
        (1 - e ≤ (q.2 : ℝ) → q.1 = φ i (f₁ i q.2)) := by
  have P := γ.isProfile_toSurface hx
  choose a ha f₀ hf₀ hf₀0 he₀ using fun i => exists_graph_zero (hφ i) (hemb i) (hbij i)
    (P.shadow_smooth i) (P.height_smooth i) (P.height_zero i)
    ((P.shadow_zero i).trans (hφ0 i).symm)
    (fun t ht => by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact (P.height_one i).symm ▸ one_pos
      · exact (P.height_mem i t ⟨ht.1, hlt⟩).1) (P.height_deriv_zero_pos i)
  choose b hb f₁ hf₁ hf₁1 he₁ using fun i => exists_graph_one (hφ i) (hemb i) (hbij i)
    (P.shadow_smooth i) (P.height_smooth i) (P.height_one i)
    ((P.shadow_one i).trans (hφ0 i).symm)
    (fun t ht => by
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · exact (P.height_zero i).symm ▸ one_pos
      · exact (P.height_mem i t ⟨hlt, ht.2⟩).2) (P.height_deriv_one i)
  obtain ⟨e, he, he6, hle⟩ :=
    exists_pos_forall_le (fun i => min (a i) (b i)) fun i => lt_min (ha i) (hb i)
  have hlea := fun i => (hle i).trans (min_le_left _ _)
  have hleb := fun i => (hle i).trans (min_le_right _ _)
  refine ⟨e, f₀, f₁, he, he6, fun i => ⟨(hf₀ i).mono (Icc_subset_Icc le_rfl (hlea i)), hf₀0 i,
    (hf₁ i).mono (Icc_subset_Icc (by linarith [hleb i]) le_rfl), hf₁1 i⟩, fun i q hq => ?_⟩
  obtain ⟨t, rfl⟩ := hq
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa using he₀ i t t.2 (by simpa using h.trans (hlea i))
  · have h' : 1 - b i ≤ ((γ.arc i t).2 : ℝ) := le_trans (by linarith [hleb i]) h
    simpa using he₁ i t t.2 (by simpa using h')

/-- A string link moved by a level-preserving motion of the cylinder. -/
theorem exists_equivalent_levelMap {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U T : G → S → S} (hT : ContMDiff (𝓘(ℝ, G).prod I) I ∞ fun p : G × S => T p.1 p.2)
    (hU : ContMDiff (𝓘(ℝ, G).prod I) I ∞ fun p : G × S => U p.1 p.2)
    (hUT : ∀ v y, U v (T v y) = y) (hTU : ∀ v y, T v (U v y) = y) (hT0 : ∀ y, T 0 y = y)
    {w : ℝ → G} (hw : ContDiffOn ℝ ∞ w (Icc 0 1)) (hw0 : w 0 = 0) (hw1 : w 1 = 0)
    (γ : CylinderLink I x) :
    ∃ γ₁ : CylinderLink I x, γ.Equivalent γ₁ ∧
      ∀ i, range (γ₁.arc i) = (fun q => (T (w q.2) q.1, q.2)) '' range (γ.arc i) := by
  obtain ⟨ψ, hψ, hψ0, hψfix, hψ1⟩ := exists_shear hT hU hUT hTU hT0 hw hw0 hw1
  have hK : ∀ {f : S × unitInterval → S × unitInterval},
      ContMDiff (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) ∞ f →
        ContMDiff (Canon.surfaceCylinderModel I) (Canon.surfaceCylinderModel I) ∞ f := fun hf =>
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left _).2
      ((ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_right _).2 hf)
  have hid : ContMDiff (Canon.surfaceCylinderModel I) (I.prod (𝓡∂ 1)) ∞
      (id : S × unitInterval → S × unitInterval) :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left _).2 contMDiff_id
  let ψ' : ℝ → (S × unitInterval) ≃ₘ⟮Canon.surfaceCylinderModel I, Canon.surfaceCylinderModel I⟯
      (S × unitInterval) :=
    fun u => ⟨(ψ u).toEquiv, hK (ψ u).contMDiff, hK (ψ u).symm.contMDiff⟩
  have hfix : ∀ u (e : Fin n × Bool), ψ' u (x e.1, if e.2 then 1 else 0) =
      (x e.1, if e.2 then 1 else 0) := fun u e => by
    obtain ⟨i, b⟩ := e
    cases b
    · exact (hψfix u (x i)).1
    · exact (hψfix u (x i)).2
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod (Canon.surfaceCylinderModel I))
      (Canon.surfaceCylinderModel I) ∞ fun p : ℝ × S × unitInterval => ψ' p.1 p.2 :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_right _).2
      (hψ.comp (contMDiff_fst.prodMk (hid.comp contMDiff_snd)))
  refine ⟨γ.mapDiffeomorph (ψ' 1) (hfix 1),
    Link.Equivalent.of_range_eq ψ' hsm (Diffeomorph.ext fun q => ?_) hfix fun i => ?_, fun i => ?_⟩
  · exact DFunLike.congr_fun hψ0 q
  · rw [← range_comp]
    rfl
  · rw [← range_comp]
    exact congrArg range (funext fun t => hψ1 (γ.arc i t).1 (γ.arc i t).2)

include hx in
/-- A string link whose points of small and of great height lie over the end points is equivalent
to one that is straight near both ends, with the same points. -/
theorem exists_straight_of_vertical (γ : CylinderLink I x) {δ : ℝ} (hδ : 0 < δ)
    (hv : ∀ i, ∀ q ∈ range (γ.arc i), (q.2 : ℝ) ≤ δ ∨ 1 - δ ≤ (q.2 : ℝ) → q.1 = x i) :
    ∃ g : Canon.SurfaceStringLink I x, g.IsStraightNearEnds ∧
      ∀ i, g.toProperLink.arc i '' Icc 0 1 = range (γ.arc i) := by
  obtain ⟨g, hg, himg⟩ := exists_isStraightNearEnds_image_eq hx γ.toSurface hδ
    fun i t _ h => hv i _ (mem_range_self _) h
  exact ⟨g, hg, fun i => (himg i).trans (γ.image_toSurface_arc i)⟩

include hx in
/-- Every string link is equivalent to one that is straight near both ends. -/
theorem exists_equivalent_straight (hxi : Injective x) (γ : CylinderLink I x) :
    ∃ g : Canon.SurfaceStringLink I x, g.IsStraightNearEnds ∧
      γ.Equivalent (ofSurface hx g) := by
  obtain ⟨φ, hφ, hemb, hbij, hφ0, hdisj⟩ := exists_windows I hx hxi
  obtain ⟨T, U, r, hr, hT, hU, hUT, hTU, hT0, hTv⟩ := exists_translations φ hφ hemb hbij hdisj
  obtain ⟨e, f₀, f₁, he, he6, hf, hg⟩ := γ.exists_graphs hx hφ hemb hbij hφ0
  obtain ⟨W, δ, hδ, hδe, hW, hW0, -, hW1, hWv⟩ := exists_verticalisingPath he he6 hr
    (fun i => (hf i).1) (fun i => (hf i).2.1) (fm := fun _ _ => 0) (fun _ => contDiffOn_const)
    (fun _ => rfl) (fun i => (hf i).2.2.1) (fun i => (hf i).2.2.2)
  obtain ⟨γ₁, h₁, hr₁⟩ := γ.exists_equivalent_levelMap hT hU hUT hTU hT0 hW hW0 hW1
  obtain ⟨g, hgs, himg⟩ := γ₁.exists_straight_of_vertical hx hδ fun i q hq h => by
    rw [hr₁] at hq
    obtain ⟨q', hq', rfl⟩ := hq
    show T (W q'.2) q'.1 = x i
    rcases h with h | h
    · obtain ⟨e1, e2⟩ := (hWv i _ q'.2.2).1 h
      rw [(hg i q' hq').1 (h.trans hδe), ← e1, hTv _ i e2, hφ0]
    · obtain ⟨e1, e2⟩ := (hWv i _ q'.2.2).2.2 h
      rw [(hg i q' hq').2 (le_trans (by linarith) h), ← e1, hTv _ i e2, hφ0]
  exact ⟨g, hgs, h₁.trans (equivalent_of_range_eq fun i =>
    (himg i).symm.trans (range_ofSurface_arc hx g i).symm)⟩

include hx in
/-- Isotopic string links are equivalent by ambient isotopies. -/
theorem equivalent_of_isIsotopic (hxi : Injective x) {γ γ' : CylinderLink I x}
    (h : γ.toSurface.IsIsotopic γ'.toSurface) : γ.Equivalent γ' := by
  obtain ⟨g, hg, he⟩ := γ.exists_equivalent_straight hx hxi
  obtain ⟨g', hg', he'⟩ := γ'.exists_equivalent_straight hx hxi
  refine he.trans (.trans (equivalent_of_straightJoined hx ?_) he'.symm)
  have hj := Canon.SurfaceStringLink.joined_of_isIsotopic
    ((Relation.EqvGen.symm _ _ (isIsotopic_toSurface he)).trans _ _ _
      (h.trans _ _ _ (isIsotopic_toSurface he')))
  obtain ⟨η, hη, hη2, hb, ht⟩ :=
    Canon.SurfaceStringLink.exists_straight_of_isStraightNearEnds (γ := g.arcs) hg
  obtain ⟨η', hη', -, hb', ht'⟩ :=
    Canon.SurfaceStringLink.exists_straight_of_isStraightNearEnds (γ := g'.arcs) hg'
  have hm : min η η' ≤ 1 := (min_le_left _ _).trans (by linarith)
  have hc : ∀ L : Canon.SurfaceStringLink I x, ∀ i,
      EqOn (L.arcs i) ((ofSurface hx L).toSurface.arcs i) (Icc 0 1) := fun L i t ht => by
    simp [Canon.SurfaceStringLink.arcs, projIcc_of_mem _ ht]
  exact Canon.SurfaceStringLink.straightJoined_of_joined hx hxi hj (lt_min hη hη')
    ((min_le_left _ _).trans hη2)
    ((Canon.SurfaceStringLink.straightBottom_top_congr hm (hc g)).1 (hb.mono (min_le_left _ _)))
    ((Canon.SurfaceStringLink.straightBottom_top_congr hm (hc g)).2 (ht.mono (min_le_left _ _)))
    ((Canon.SurfaceStringLink.straightBottom_top_congr hm (hc g')).1
      (hb'.mono (min_le_right _ _)))
    ((Canon.SurfaceStringLink.straightBottom_top_congr hm (hc g')).2
      (ht'.mono (min_le_right _ _)))

include hx hφ hemb hbij in
/-- Near the middle level a composition is a graph over the height in the windows. -/
theorem exists_graph_middle_of_composition {γ γ' γ'' : CylinderLink I x}
    (h : ∀ i, range (γ''.arc i) =
      lowerHalf '' range (γ.arc i) ∪ upperHalf '' range (γ'.arc i))
    {e : ℝ} (he : 0 < e) {f₁ f₀ : Fin n → ℝ → EuclideanSpace ℝ
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))}
    (hf₁ : ∀ i, ContDiffOn ℝ ∞ (f₁ i) (Icc (1 - e) 1) ∧ f₁ i 1 = 0)
    (hf₀ : ∀ i, ContDiffOn ℝ ∞ (f₀ i) (Icc 0 e) ∧ f₀ i 0 = 0)
    (hg : ∀ i, ∀ q ∈ range (γ.arc i), 1 - e ≤ (q.2 : ℝ) → q.1 = φ i (f₁ i q.2))
    (hg' : ∀ i, ∀ q ∈ range (γ'.arc i), (q.2 : ℝ) ≤ e → q.1 = φ i (f₀ i q.2)) :
    ∃ (d : ℝ) (fm : Fin n → ℝ → EuclideanSpace ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))), 0 <
        d ∧ d ≤ 1 / 6 ∧
      (∀ i, ContDiffOn ℝ ∞ (fm i) (Icc (1 / 2 - d) (1 / 2 + d)) ∧ fm i (1 / 2) = 0) ∧
      ∀ i, ∀ q ∈ range (γ''.arc i), |(q.2 : ℝ) - 1 / 2| ≤ d → q.1 = φ i (fm i q.2) := by
  have P := γ''.isProfile_toSurface hx
  choose d hd fm hfm hfm0 hfme using fun i => exists_graph_middle (hφ i) (hemb i)
    (P.shadow_smooth i) (P.height_smooth i) (P.height_zero i) (P.height_one i) (P.velocity i)
    (hbij i) (half_pos he) (f₁ := fun s => f₁ i (2 * s)) (f₂ := fun s => f₀ i (2 * s - 1))
    ((hf₁ i).1.comp (contDiff_const.mul contDiff_id).contDiffOn fun s hs =>
      ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (by simp [(hf₁ i).2])
    ((hf₀ i).1.comp ((contDiff_const.mul contDiff_id).sub contDiff_const).contDiffOn fun s hs =>
      ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (by simp [(hf₀ i).2])
    (fun t _ hb => by
      rcases (h i).subset (mem_range_self (projIcc 0 1 zero_le_one t)) with
          ⟨q, hq, hq'⟩ | ⟨q, hq, hq'⟩ <;>
        rw [toSurface_arc, ← hq'] at hb ⊢
      · show q.1 = φ i (f₁ i (2 * ((q.2 : ℝ) / 2)))
        rw [mul_div_cancel₀ _ two_ne_zero]
        refine hg i q hq ?_
        have : (1 / 2 - e / 2 : ℝ) ≤ (q.2 : ℝ) / 2 := hb.1
        linarith
      · show q.1 = φ i (f₁ i (2 * (1 / 2 + (q.2 : ℝ) / 2)))
        have h2 : (1 / 2 + (q.2 : ℝ) / 2) ≤ 1 / 2 := hb.2
        have hz : (q.2 : ℝ) = 0 := le_antisymm (by linarith) q.2.2.1
        rw [hg' i q hq (by linarith), hz, (hf₀ i).2]
        norm_num [(hf₁ i).2])
    (fun t _ hb => by
      rcases (h i).subset (mem_range_self (projIcc 0 1 zero_le_one t)) with
          ⟨q, hq, hq'⟩ | ⟨q, hq, hq'⟩ <;>
        rw [toSurface_arc, ← hq'] at hb ⊢
      · show q.1 = φ i (f₀ i (2 * ((q.2 : ℝ) / 2) - 1))
        have h1 : (1 / 2 : ℝ) ≤ (q.2 : ℝ) / 2 := hb.1
        have hz : (q.2 : ℝ) = 1 := le_antisymm q.2.2.2 (by linarith)
        rw [hg i q hq (by linarith), hz, (hf₁ i).2]
        norm_num [(hf₀ i).2]
      · show q.1 = φ i (f₀ i (2 * (1 / 2 + (q.2 : ℝ) / 2) - 1))
        rw [show 2 * (1 / 2 + (q.2 : ℝ) / 2) - 1 = (q.2 : ℝ) by ring]
        refine hg' i q hq ?_
        have : (1 / 2 + (q.2 : ℝ) / 2) ≤ 1 / 2 + e / 2 := hb.2
        linarith)
  obtain ⟨d₀, hd₀, hd6, hle⟩ := exists_pos_forall_le d hd
  refine ⟨d₀, fm, hd₀, hd6, fun i => ⟨(hfm i).mono
    (Icc_subset_Icc (by linarith [hle i]) (by linarith [hle i])), hfm0 i⟩, fun i q hq habs => ?_⟩
  obtain ⟨t, rfl⟩ := hq
  have ha := abs_le.1 habs
  have hm : ((γ''.toSurface.toProperLink.arc i t).2 : ℝ) ∈ Icc (1 / 2 - d i) (1 / 2 + d i) := by
    rw [toSurface_arc, projIcc_val]
    exact ⟨by linarith [hle i], by linarith [hle i]⟩
  simpa using hfme i t t.2 hm

include hx in
/-- A composition of string links is, for the string links of `Canon.SurfaceStringLink`, a
composite. -/
theorem isComposite_toSurface (hxi : Injective x) {γ γ' γ'' : CylinderLink I x}
    (h : ∀ i, range (γ''.arc i) =
      lowerHalf '' range (γ.arc i) ∪ upperHalf '' range (γ'.arc i)) :
    γ.toSurface.IsComposite γ'.toSurface γ''.toSurface := by
  obtain ⟨φ, hφ, hemb, hbij, hφ0, hdisj⟩ := exists_windows I hx hxi
  obtain ⟨T, U, r, hr, hT, hU, hUT, hTU, hT0, hTv⟩ := exists_translations φ hφ hemb hbij hdisj
  obtain ⟨e, f₀, f₁, he, he6, hf, hg⟩ := γ.exists_graphs hx hφ hemb hbij hφ0
  obtain ⟨e', f₀', f₁', he', -, hf', hg'⟩ := γ'.exists_graphs hx hφ hemb hbij hφ0
  obtain ⟨e'', F₀, F₁, he'', he6'', hF, hG⟩ := γ''.exists_graphs hx hφ hemb hbij hφ0
  have hmin : 0 < min e e' := lt_min he he'
  obtain ⟨d, fm, hd, hd6, hfm, hfmg⟩ := exists_graph_middle_of_composition hx hφ hemb hbij h hmin
    (f₁ := f₁) (f₀ := f₀')
    (fun i => ⟨(hf i).2.2.1.mono (Icc_subset_Icc (by linarith [min_le_left e e']) le_rfl),
      (hf i).2.2.2⟩)
    (fun i => ⟨(hf' i).1.mono (Icc_subset_Icc le_rfl (min_le_right _ _)), (hf' i).2.1⟩)
    (fun i q hq hle => (hg i q hq).2 (le_trans (by linarith [min_le_left e e']) hle))
    fun i q hq hle => (hg' i q hq).1 (hle.trans (min_le_right _ _))
  set ε := min e'' d
  obtain ⟨W, δ, hδ, hδε, hW, hW0, hWm, hW1, hWv⟩ := exists_verticalisingPath
    (show 0 < ε from lt_min he'' hd) ((min_le_left _ _).trans he6'') hr
    (fun i => (hF i).1.mono (Icc_subset_Icc le_rfl (min_le_left _ _))) (fun i => (hF i).2.1)
    (fun i => (hfm i).1.mono (Icc_subset_Icc (by linarith [min_le_right e'' d])
      (by linarith [min_le_right e'' d]))) (fun i => (hfm i).2)
    (fun i => (hF i).2.2.1.mono (Icc_subset_Icc (by linarith [min_le_left e'' d]) le_rfl))
    fun i => (hF i).2.2.2
  have hvert : ∀ i, ∀ q ∈ range (γ''.arc i),
      (q.2 : ℝ) ≤ δ ∨ |(q.2 : ℝ) - 1 / 2| ≤ δ ∨ 1 - δ ≤ (q.2 : ℝ) → T (W q.2) q.1 = x i := by
    intro i q hq hc
    have h1 := min_le_left e'' d
    have h2 := min_le_right e'' d
    rcases hc with hc | hc | hc
    · obtain ⟨e1, e2⟩ := (hWv i _ q.2.2).1 hc
      rw [(hG i q hq).1 (by linarith), ← e1, hTv _ i e2, hφ0]
    · obtain ⟨e1, e2⟩ := (hWv i _ q.2.2).2.1 hc
      rw [hfmg i q hq (by linarith), ← e1, hTv _ i e2, hφ0]
    · obtain ⟨e1, e2⟩ := (hWv i _ q.2.2).2.2 hc
      rw [(hG i q hq).2 (by linarith), ← e1, hTv _ i e2, hφ0]
  obtain ⟨γ₁, k₁, r₁⟩ := γ.exists_equivalent_levelMap hT hU hUT hTU hT0
    (w := fun s => W (s / 2)) (hW.comp (contDiff_id.div_const 2).contDiffOn fun s hs =>
      ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (by simp [hW0]) (by simpa using hWm)
  obtain ⟨γ₁', k₁', r₁'⟩ := γ'.exists_equivalent_levelMap hT hU hUT hTU hT0
    (w := fun s => W (1 / 2 + s / 2))
    (hW.comp (contDiff_const.add (contDiff_id.div_const 2)).contDiffOn fun s hs =>
      ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (by simpa using hWm) (by norm_num [hW1])
  obtain ⟨γ₁'', k₁'', r₁''⟩ := γ''.exists_equivalent_levelMap hT hU hUT hTU hT0 hW hW0 hW1
  obtain ⟨g, hgs, hgi⟩ := γ₁.exists_straight_of_vertical hx hδ fun i q hq hc => by
    rw [r₁] at hq
    obtain ⟨q', hq', rfl⟩ := hq
    refine hvert i (lowerHalf q') ((h i).symm.subset (.inl (mem_image_of_mem _ hq'))) ?_
    rcases hc with hc | hc
    · left
      show (q'.2 : ℝ) / 2 ≤ δ
      linarith [q'.2.2.1, (show (q'.2 : ℝ) ≤ δ from hc)]
    · right; left
      show |(q'.2 : ℝ) / 2 - 1 / 2| ≤ δ
      exact abs_le.2 ⟨by linarith [(show 1 - δ ≤ (q'.2 : ℝ) from hc)], by linarith [q'.2.2.2]⟩
  obtain ⟨g', hgs', hgi'⟩ := γ₁'.exists_straight_of_vertical hx hδ fun i q hq hc => by
    rw [r₁'] at hq
    obtain ⟨q', hq', rfl⟩ := hq
    refine hvert i (upperHalf q') ((h i).symm.subset (.inr (mem_image_of_mem _ hq'))) ?_
    rcases hc with hc | hc
    · right; left
      show |(1 / 2 + (q'.2 : ℝ) / 2) - 1 / 2| ≤ δ
      exact abs_le.2 ⟨by linarith [q'.2.2.1], by linarith [(show (q'.2 : ℝ) ≤ δ from hc)]⟩
    · right; right
      show 1 - δ ≤ 1 / 2 + (q'.2 : ℝ) / 2
      linarith [(show 1 - δ ≤ (q'.2 : ℝ) from hc)]
  have hiso : ∀ {β β₁ : CylinderLink I x}, β.Equivalent β₁ →
      ∀ L : Canon.SurfaceStringLink I x,
        (∀ i, L.toProperLink.arc i '' Icc 0 1 = range (β₁.arc i)) →
          β.toSurface.IsIsotopic L := fun {β β₁} hβ L hL =>
    (isIsotopic_toSurface hβ).trans _ _ _ (Canon.ProperLink.isIsotopic_of_range_eq
      (fun j => j.elim0) fun i => ⟨(β₁.image_toSurface_arc i).trans (hL i).symm,
        (β₁.toSurface.arc_zero i).trans (L.arc_zero i).symm,
        (β₁.toSurface.arc_one i).trans (L.arc_one i).symm⟩)
  refine ⟨g, g', γ₁''.toSurface, hiso k₁ g hgi, hiso k₁' g' hgi',
    isIsotopic_toSurface k₁'', hgs, hgs', fun i => ?_⟩
  rw [image_toSurface_arc, hgi, hgi', r₁, r₁', r₁'', h, image_union, image_image, image_image,
    image_image, image_image]
  congr 1 <;> refine image_congr fun q _ => ?_
  · rw [lowerHalf_eq]; rfl
  · rw [upperHalf_eq]; rfl

include hx in
/-- Any two string links are equivalent to two that can be composed. -/
theorem exists_composable (hxi : Injective x) (γ γ' : CylinderLink I x) :
    ∃ γ₁ γ₁' γ₁'' : CylinderLink I x, γ.Equivalent γ₁ ∧ γ'.Equivalent γ₁' ∧
      ∀ i, range (γ₁''.arc i) =
        lowerHalf '' range (γ₁.arc i) ∪ upperHalf '' range (γ₁'.arc i) := by
  obtain ⟨g, hg, he⟩ := γ.exists_equivalent_straight hx hxi
  obtain ⟨g', hg', he'⟩ := γ'.exists_equivalent_straight hx hxi
  obtain ⟨G, -, hG⟩ := Canon.SurfaceStringLink.exists_stack hx g g' hg hg'
  refine ⟨_, _, ofSurface hx G, he, he', fun i => ?_⟩
  rw [range_ofSurface_arc, range_ofSurface_arc, range_ofSurface_arc, hG i]
  congr 1
  · exact image_congr fun q _ => lowerHalf_eq q
  · exact image_congr fun q _ => upperHalf_eq q

end CylinderLink

end Clasper
