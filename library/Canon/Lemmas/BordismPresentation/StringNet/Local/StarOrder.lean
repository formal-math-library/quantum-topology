/-
The legs of a vertex in any disc are counterclockwise in their order.
-/
import Canon.BordismPresentation.StringNet.Graph
import Canon.Lemmas.BordismPresentation.StringNet.Local.RayMap

/-!
# The order of the legs of a star

At an interior point of an embedded disc the disc is, in a positive chart, a map of rays which
keeps their cyclic order.  So wherever a vertex of a coloured graph is seen as a star with
straight legs, these legs are counterclockwise in the order of the half-edges.

## Main results

* `BordismPresentation.StringNets.exists_discRayMap`: an embedded disc at an interior point.
* `BordismPresentation.StringNets.isCcwList_of_isStar`: the legs of a star.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology CategoryTheory MonoidalCategory
open BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}

/-- The open square is open. -/
theorem isOpen_openUnitSquare : IsOpen openUnitSquare :=
  isOpen_Ioo.reProdIm isOpen_Ioo

/-- The open square lies in the closed one. -/
theorem openUnitSquare_subset : openUnitSquare ⊆ unitSquare :=
  fun _ hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩

/-- An embedded disc is continuous on the square. -/
theorem continuousOn_disc (hd : IsEmbeddedDisc σ U h) : ContinuousOn h unitSquare :=
  continuousOn_iff_continuous_domRestrict.2 hd.isPLMap.1

/-- **An embedded disc at an interior point**, read in a positive chart there, is a translate of a
positively homogeneous map which keeps the counterclockwise order. -/
theorem exists_discRayMap (hd : IsEmbeddedDisc σ U h) {m : ℂ} (hm : m ∈ openUnitSquare)
    {e : OpenPartialHomeomorph S ℂ} (he : e ∈ σ.charts) (hme : h m ∈ e.source) :
    ∃ (ε : ℝ) (F : ℂ → ℂ), 0 < ε ∧
      (∀ z ∈ Metric.ball m ε, z ∈ openUnitSquare ∧ h z ∈ e.source) ∧
      (∀ v, ∀ t : ℝ, 0 < t → F (t • v) = t • F v) ∧
      (∀ v, ‖v‖ < ε → e (h (m + v)) = e (h m) + F v) ∧ Continuous F ∧
      ∀ u v w, CcwVec u v w → CcwVec (F u) (F v) (F w) := by
  have hc := (continuousOn_disc hd).mono openUnitSquare_subset
  have hopen : IsOpen (openUnitSquare ∩ h ⁻¹' e.source) :=
    hc.isOpen_inter_preimage isOpen_openUnitSquare e.open_source
  obtain ⟨ε, F, hε, hball, hF⟩ := exists_rayMap_ccwVec (f := e ∘ h) (hd.positive m hm e he hme)
    (hopen.mem_nhds ⟨hm, hme⟩)
    (e.continuousOn.comp (hc.mono inter_subset_left) fun z hz => hz.2)
    (e.injOn.comp (hd.injOn.mono fun z hz => openUnitSquare_subset hz.1) fun z hz => hz.2)
  exact ⟨ε, F, hε, fun z hz => hball hz, hF⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The points on the bottom side are counterclockwise seen from the centre. -/
theorem isCcwList_bottom (n : ℕ) : IsCcwList (⟨1 / 2, 1 / 2⟩ : ℂ) id
    ((List.range n).map fun i : ℕ => (⟨(i + 1 : ℝ) / (n + 1), 0⟩ : ℂ)) := by
  rw [IsCcwList, List.triplewise_map]
  refine List.triplewise_iff_getElem.2 fun i j k hij hjk hk => ?_
  simp only [List.getElem_range, id]
  rw [List.length_range] at hk
  have key : ∀ a b : ℕ, a < b → 0 < cross
      ((⟨(a + 1 : ℝ) / (n + 1), 0⟩ : ℂ) - ⟨1 / 2, 1 / 2⟩)
      ((⟨(b + 1 : ℝ) / (n + 1), 0⟩ : ℂ) - ⟨1 / 2, 1 / 2⟩) := by
    intro a b hab
    have : (a + 1 : ℝ) / (n + 1) < (b + 1) / (n + 1) := by gcongr
    simp only [cross, Complex.sub_re, Complex.sub_im]
    linarith
  exact ccw_of_cross (key i j hij) (key j k hjk)

/-- **The legs of a star are counterclockwise** in the order of the half-edges of the vertex. -/
theorem isCcwList_of_isStar (G : ColouredGraph C σ U) (hd : IsEmbeddedDisc σ U h) {Q : Set ℂ}
    {v : Fin G.numVertices} {m : ℂ} {q : List ℂ} (hm : m ∈ openUnitSquare)
    (hst : G.toGraphData.IsStar h Q v m q) : IsCcwList m id q := by
  obtain ⟨h₀, hd₀, hst₀⟩ := G.star v
  -- the model star lists the points by a cast of the range
  simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map,
    Function.comp_def] at hst₀
  obtain ⟨-, -, hlen₀, hv₀, hleg₀, -, -⟩ := hst₀
  obtain ⟨-, -, hlen, hv, hleg, -, -⟩ := hst
  set c : ℂ := ⟨1 / 2, 1 / 2⟩ with hc
  have hc' : c ∈ openUnitSquare := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [hc]
  obtain ⟨e, he, hev⟩ := σ.exists_chart (G.vertex v)
  obtain ⟨ε, F, hε, -, hhom, hF, -, hccw⟩ := exists_discRayMap hd hm he (hv ▸ hev)
  obtain ⟨ε₀, F₀, hε₀, -, hhom₀, hF₀, -, hccw₀⟩ := exists_discRayMap hd₀ hc' he (hv₀ ▸ hev)
  -- each leg is the image of a leg at the bottom
  have hdir : ∀ (i : ℕ) (hi : i < q.length), ∃ r : ℝ, 0 < r ∧
      F (q[i] - m) = r • F₀ ((⟨(i + 1 : ℝ) / ((G.halfEdges v).length + 1), 0⟩ : ℂ) - c) := by
    intro i hi
    set z : ℂ := ⟨(i + 1 : ℝ) / ((G.halfEdges v).length + 1), 0⟩
    have hi' : i < (G.halfEdges v).length := hlen ▸ hi
    obtain ⟨ψ, hψ0, hψm, hψc, -, hψ⟩ := hleg i _ _ (List.getElem?_eq_getElem hi')
      (List.getElem?_eq_getElem hi)
    obtain ⟨ψ₀, hψ₀0, hψ₀m, hψ₀c, -, hψ₀⟩ := hleg₀ i _ z (List.getElem?_eq_getElem hi')
      (by simp [List.getElem?_range hi', z])
    obtain ⟨δ, hδ, hδ1, hδz⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ * ‖z - c‖ < ε₀ :=
      ⟨min 1 (ε₀ / (‖z - c‖ + 1)), lt_min one_pos (by positivity), min_le_left _ _,
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)) (by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg (z - c)])⟩
    have hs : ψ 0 < ψ₀ δ := by
      rw [hψ0, ← hψ₀0]
      exact hψ₀m (left_mem_Icc.2 zero_le_one) ⟨hδ.le, hδ1⟩ hδ
    obtain ⟨t, ht, ht1, hts, htq⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ψ t < ψ₀ δ ∧ t * ‖q[i] - m‖ < ε := by
      have h1 : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 0, ψ t < ψ₀ δ :=
        (hψc 0 (left_mem_Icc.2 zero_le_one)).eventually (eventually_lt_nhds hs)
      have h2 : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 0, t * ‖q[i] - m‖ < ε :=
        nhdsWithin_le_nhds (((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).eventually
          (eventually_lt_nhds hε))
      obtain ⟨d, hd', hball⟩ := Metric.mem_nhdsWithin_iff.1 (h1.and h2)
      have hd1 : 0 < min 1 (d / 2) := lt_min one_pos (half_pos hd')
      exact ⟨_, hd1, min_le_left _ _, hball ⟨by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hd1]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hd'), hd1.le, min_le_left _ _⟩⟩
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.le, ht1⟩
    obtain ⟨t₀, ht₀, e₀⟩ := intermediate_value_Icc hδ.le
      (hψ₀c.mono (Icc_subset_Icc_right hδ1))
      (show ψ t ∈ Icc (ψ₀ 0) (ψ₀ δ) from ⟨by
        rw [hψ₀0, ← hψ0]; exact (hψm (left_mem_Icc.2 zero_le_one) htI ht).le, hts.le⟩)
    have ht₀I : t₀ ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hδ1 ht₀
    have ht₀pos : 0 < t₀ := by
      refine ht₀.1.lt_of_ne fun e' => ?_
      rw [← e', hψ₀0, ← hψ0] at e₀
      exact ht.ne ((hψm.injOn (left_mem_Icc.2 zero_le_one) htI e₀))
    have key := (hψ t htI).symm.trans ((congrArg _ e₀.symm).trans (hψ₀ t₀ ht₀I))
    rw [show ((1 - t : ℝ) : ℂ) * m + (t : ℂ) * q[i] = m + t • (q[i] - m) by
        rw [Complex.real_smul]; push_cast; ring,
      show ((1 - t₀ : ℝ) : ℂ) * c + (t₀ : ℂ) * z = c + t₀ • (z - c) by
        rw [Complex.real_smul]; push_cast; ring] at key
    have n₁ : ‖t • (q[i] - m)‖ < ε := by rwa [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have n₀ : ‖t₀ • (z - c)‖ < ε₀ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht₀pos]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht₀.2 (norm_nonneg _)) hδz
    have key' := congrArg e key
    rw [hF _ n₁, hF₀ _ n₀, ← hv, ← hv₀, add_right_inj, hhom _ _ ht, hhom₀ _ _ ht₀pos] at key'
    refine ⟨t₀ / t, div_pos ht₀pos ht, ?_⟩
    rw [div_eq_inv_mul, mul_smul, ← key', smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  refine List.triplewise_iff_getElem.2 fun i j k hij hjk hk => ?_
  obtain ⟨ri, hri, ei⟩ := hdir i (hij.trans (hjk.trans hk))
  obtain ⟨rj, hrj, ej⟩ := hdir j (hjk.trans hk)
  obtain ⟨rk, hrk, ek⟩ := hdir k hk
  have hk' : k < (G.halfEdges v).length := hlen ▸ hk
  have hb := List.triplewise_iff_getElem.1 (isCcwList_bottom (G.halfEdges v).length) i j k hij hjk
    (by simpa using hk')
  simp only [List.getElem_map, List.getElem_range, id] at hb
  have h3 : CcwVec (F (q[i] - m)) (F (q[j] - m)) (F (q[k] - m)) := by
    rw [ei, ej, ek, ccwVec_smul_iff hri hrj hrk]
    exact hccw₀ _ _ _ hb
  -- the directions are distinct, so the map reflects the order
  have hF0 : F 0 = 0 := by
    have := hF 0 (by simpa using hε)
    simpa using this.symm
  have hne : ∀ x y : ℂ, SameRay ℝ x y → SameRay ℝ (F x) (F y) := by
    rintro x y (rfl | rfl | ⟨a, b, ha, hb', hab⟩)
    · rw [hF0]; exact SameRay.zero_left _
    · rw [hF0]; exact SameRay.zero_right _
    · exact .inr (.inr ⟨a, b, ha, hb', by rw [← hhom _ _ ha, ← hhom _ _ hb', hab]⟩)
  rcases CcwVec.total (u := q[i] - m) (v := q[j] - m) (w := q[k] - m)
      (fun hs => h3.ne (hne _ _ hs)) (fun hs => h3.rotate.ne (hne _ _ hs))
      (fun hs => h3.rotate.rotate.ne (hne _ _ hs).symm) with hq | hq
  · exact hq
  · exact absurd (hccw _ _ _ hq) h3.asymm

end BordismPresentation.StringNets
