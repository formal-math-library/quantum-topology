/-
An annulus cut off a little above the boundary.
-/
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Collar
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.InteriorChart
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The inner part of a level annulus

Let `h` be a boundary function: smooth, non-negative, zero exactly on the boundary and regular
there. Let an annulus be a smooth two-sided surface that meets the boundary in exactly its rims.
In a collar that keeps the surface the pair of the projection and `h` is a chart at the rims, so
`h` increases along the collar near them and is a coordinate independent of the defining function
of the surface. Thus for every small positive height the part of the annulus above that height is
an annulus, whose rims are close to the old ones and homotopic to them in the annulus.

## Main results

* `Canon.exists_collarChart`
* `Canon.exists_innerAnnulus`
-/

noncomputable section

open Set Filter Function Topology unitInterval
open scoped Manifold ContDiff

namespace Canon

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 3) Y]

/-- At a boundary point the projection of a collar and a boundary function make a chart: the
function is the first coordinate and the others are those of the projection. -/
theorem exists_collarChart {S : Set Y} {col : manifoldBoundary 3 Y × Ico (0 : ℝ) 1 → Y}
    {ρ : Y → Y} {τ : Y → ℝ} (hc : IsSurfaceCollar S col ρ τ) {h : Y → ℝ}
    (hh : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ h) (hnn : ∀ y, 0 ≤ h y)
    (hzero : ∀ y, h y = 0 ↔ y ∈ manifoldBoundary 3 Y) {s : Y} (hs : s ∈ manifoldBoundary 3 Y)
    (hd : ∃ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) h s v ≠ (0 : ℝ))
    {e : OpenPartialHomeomorph Y (EuclideanHalfSpace 3)}
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ Y) (hse : s ∈ e.source) :
    ∃ C ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ Y, s ∈ C.source ∧ C.source ⊆ range col ∧
      MapsTo ρ C.source e.source ∧ ∀ y ∈ C.source,
        (C y).val =
          coordProj 0 (e (ρ y)).val + h y • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  have hret : IsRetractionOn (manifoldBoundary 3 Y) (fun _ _ => True) ρ (range col) :=
    { isOpen := hc.isOpenEmbedding.isOpen_range
      smooth := hc.smooth_proj
      mem := by
        rintro _ ⟨p, rfl⟩
        rw [hc.proj_apply]
        exact p.1.2
      eq_self := fun z hz => by
        have h0 := hc.apply_zero ⟨z, hz.2⟩
        conv_lhs => rw [← show col (⟨z, hz.2⟩, ⟨0, by simp⟩) = z from h0]
        rw [hc.proj_apply]
      cond := fun _ _ => trivial }
  have hsN : s ∈ range col := ⟨_, hc.apply_zero ⟨s, hs⟩⟩
  have hbd : ∀ z ∈ e.source, (z ∈ manifoldBoundary 3 Y ↔ (e z).val 0 = 0) := fun z hz => by
    rw [manifoldBoundary_eq_boundary, mem_boundary_iff_chart_zero e hz]
  set W : Set (EuclideanSpace ℝ (Fin 3)) := (𝓡∂ 3).symm ⁻¹' (e.target ∩ e.symm ⁻¹' univ)
  have hW : IsOpen W :=
    (e.isOpen_inter_preimage_symm isOpen_univ).preimage (𝓡∂ 3).continuous_symm
  set back : EuclideanSpace ℝ (Fin 3) → Y := e.symm ∘ (𝓡∂ 3).symm
  have hread : ∀ z ∈ e.source, (e z).val ∈ W ∩ upperHalf ∧ back (e z).val = z := fun z hz => by
    have hsy : (𝓡∂ 3).symm (e z).val = e z := (𝓡∂ 3).left_inv _
    refine ⟨⟨?_, (e z).2⟩, ?_⟩
    · show (𝓡∂ 3).symm (e z).val ∈ e.target ∩ e.symm ⁻¹' univ
      rw [hsy]
      exact ⟨e.map_source hz, mem_univ _⟩
    · show e.symm ((𝓡∂ 3).symm (e z).val) = z
      rw [hsy, e.left_inv hz]
  obtain ⟨L, hL⟩ : ∃ L, HasFDerivWithinAt (h ∘ back) L (W ∩ upperHalf) (e s).val :=
    ⟨_, (((hh.comp_contMDiffOn ((contMDiffOn_chart_symm_model he).mono fun q hq =>
      ⟨hq.1.1, hq.2⟩)).contDiffOn).differentiableOn (by simp) _ (hread s hse).1).hasFDerivWithinAt⟩
  have hs0 : (e s).val 0 = 0 := (hbd s hse).1 hs
  have hLP : L.comp (coordProj 0) = 0 :=
    hasFDerivWithinAt_comp_coordProj hW (hread s hse).1.1 hs0 (fun q hq hq0 => by
      show h (back q) = h (back (e s).val)
      rw [(hread s hse).2, (hzero s).2 hs, hzero,
        show back q = e.symm ((𝓡∂ 3).symm q) from rfl, hbd _ (e.map_target hq.1.1)]
      show (e (e.symm ((𝓡∂ 3).symm q))).val 0 = 0
      rw [chart_symm_model_symm hq.2 hq.1.1, hq0]) hL
  -- the differential is not zero, as the function is regular
  have hval : ∀ v : EuclideanSpace ℝ (Fin 3),
      L v = v 0 * L (EuclideanSpace.single 0 1) := fun v => by
    conv_lhs => rw [show v = coordProj 0 v + v 0 • EuclideanSpace.single 0 1 by
      ext k; fin_cases k <;> simp [coordProj_apply]]
    rw [map_add, map_smul, show L (coordProj 0 v) = 0 from DFunLike.congr_fun hLP v, zero_add,
      smul_eq_mul]
  have hne : L (EuclideanSpace.single 0 1) ≠ 0 := fun h0 => by
    obtain ⟨v, hv⟩ := hd
    refine hv ?_
    have hE : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fun z => (e z).val) s :=
      ((𝓡∂ 3).contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas he)).contMDiffAt
        (e.open_source.mem_nhds hse)
    have h1 := (hL.hasMFDerivWithinAt).comp s
      ((hE.mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt (s := e.source))
      (fun z hz => (hread z hz).1)
    have h2 := ((h1.hasMFDerivAt (e.open_source.mem_nhds hse)).congr_of_eventuallyEq
      (f₁ := h) (eventuallyEq_of_mem (e.open_source.mem_nhds hse) fun z hz =>
        (congrArg h (hread z hz).2).symm)).mfderiv
    rw [h2]
    exact (hval _).trans (by rw [h0, mul_zero])
  obtain ⟨C, hC, hsC, hCsub, hρC, hcoord⟩ := hret.exists_chart he (coordProj 0)
    (fun q => coordProj_eq_self_iff.2 (coordProj_self 0 q))
    (fun q _ => (coordProj_self 0 q).ge)
    (fun z hz => (hbd z hz).trans coordProj_eq_self_iff.symm)
    (EuclideanSpace.single 0 1) (EuclideanSpace.proj 0) (coordProj_self 0) (by simp)
    isOpen_univ hh.contMDiffOn hse hs hsN (mem_univ s) hL
    (fun v hv => coordProj_eq_self_iff.2
      ((mul_eq_zero.1 ((hval v).symm.trans hv)).resolve_right hne))
    fun y hy _ => by
      rw [show (coordProj 0 (e (ρ y)).val +
        h y • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = h y by simp [coordProj_self],
        hzero, hbd y hy.1.1]
      exact ⟨hnn y, Iff.rfl⟩
  exact ⟨C, hC, hsC, fun y hy => (hCsub hy).2, hρC, hcoord⟩

variable [IsManifold (𝓡∂ 3) ∞ Y] [T2Space Y] [CompactSpace Y]

/-- **The inner part of a level annulus.** Below some height `c₀` the part above any positive
height `c` of an annulus given by `f` is an annulus with its rims at that height, near the old
ones and homotopic to them in the annulus, and there `f` and the height are independent. -/
theorem exists_innerAnnulus {h : Y → ℝ} (hh : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ h)
    (hnn : ∀ y, 0 ≤ h y) (hzero : ∀ y, h y = 0 ↔ y ∈ manifoldBoundary 3 Y)
    (hdh : ∀ y ∈ manifoldBoundary 3 Y,
      ∃ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) h y v ≠ (0 : ℝ))
    {U A : Set Y} {f : Y → ℝ} (hU : IsOpen U) (hf : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f U)
    (hA : IsClosed A) (hAf : A = {x ∈ U | f x = 0})
    (hreg : ∀ x ∈ A, ∃ v : EuclideanSpace ℝ (Fin 3), (x ∈ (𝓡∂ 3).boundary Y → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f x v ≠ (0 : ℝ))
    (E : Circle × I ≃ₜ ↥A)
    (hE : ∀ q, (E q : Y) ∈ manifoldBoundary 3 Y ↔ q.2 = 0 ∨ q.2 = 1)
    {N₀ N₁ : Set Y} (hN₀ : IsOpen N₀) (hN₁ : IsOpen N₁)
    (hE₀ : ∀ u, (E (u, 0) : Y) ∈ N₀) (hE₁ : ∀ u, (E (u, 1) : Y) ∈ N₁) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c ∈ Ioo 0 c₀,
      (∃ E' : Circle × I ≃ₜ ↥(A ∩ {x | c ≤ h x}),
        (∀ q, h (E' q : Y) = c ↔ q.2 = 0 ∨ q.2 = 1) ∧
        (∀ u, (E' (u, 0) : Y) ∈ N₀ ∧ (E' (u, 1) : Y) ∈ N₁) ∧
        ∀ t : I, t = 0 ∨ t = 1 → ∃ H : ContinuousMap.Homotopy
          (⟨fun u => ⟨E' (u, t), (E' (u, t)).2.1⟩, by fun_prop⟩ : C(Circle, ↥A))
          ⟨fun u => E (u, t), by fun_prop⟩,
          ∀ p, (t = 0 → (H p : Y) ∈ N₀) ∧ (t = 1 → (H p : Y) ∈ N₁)) ∧
      ∀ x ∈ A, h x = c → ∃ v : EuclideanSpace ℝ (Fin 3),
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) h x v = (0 : ℝ) ∧
          mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f x v ≠ (0 : ℝ) := by
  classical
  obtain ⟨col, ρ, τ, W, hc, -, hW, hRW, hWU, hfρ⟩ :=
    IsSmoothTwoSidedSurface.exists_boundaryCollar hA hU hf hAf hreg
  have hB : IsClosed (manifoldBoundary 3 Y) := by
    rw [show manifoldBoundary 3 Y = h ⁻¹' {0} from ext fun y => (hzero y).symm]
    exact isClosed_singleton.preimage hh.continuous
  let R : Set Y := A ∩ manifoldBoundary 3 Y
  have : CompactSpace R := isCompact_iff_compactSpace.1 (hA.inter hB).isCompact
  have : CompactSpace ↥A := isCompact_iff_compactSpace.1 hA.isCompact
  let inc : R → manifoldBoundary 3 Y := fun a => ⟨a, a.2.2⟩
  let O := range col
  have hO : IsOpen O := hc.isOpenEmbedding.isOpen_range
  have hmemR : ∀ p, col p ∈ A → (p.1 : Y) ∈ R := fun p hp => ⟨(hc.mem_iff p).1 hp, p.1.2⟩
  -- charts at the rim
  have hch : ∀ a : R, ∃ e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ Y, ∃ C ∈
      IsManifold.maximalAtlas (𝓡∂ 3) ∞ Y, (a : Y) ∈ C.source ∧ C.source ⊆ O ∧
      MapsTo ρ C.source e.source ∧ (∀ y ∈ e.source, (e y).val 2 = f y) ∧ ∀ y ∈ C.source,
        (C y).val = coordProj 0 (e (ρ y)).val + h y • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) :=
    fun a => by
      obtain ⟨e, he, hae, -, hef⟩ := exists_levelChart hU hf (hAf.le a.2.1).1 (hreg a a.2.1)
      obtain ⟨C, hC, haC, hCO, hρC, hCc⟩ :=
        exists_collarChart hc hh hnn hzero a.2.2 (hdh a a.2.2) he hae
      exact ⟨e, he, C, hC, haC, hCO, hρC, hef, hCc⟩
  choose e he C hC haC hCO hρC hef hcoord using hch
  -- the projection and the height are injective near the rim
  have hρc : ∀ {y}, y ∈ O → ContinuousAt ρ y := fun {y} hy =>
    hc.smooth_proj.continuousOn.continuousAt (hO.mem_nhds hy)
  have hρR : ∀ a : R, ρ a = a := fun a => by
    conv_lhs => rw [← show col (inc a, ⟨0, by simp⟩) = a from hc.apply_zero (inc a)]
    rw [hc.proj_apply]
  obtain ⟨V, hV, hVinj⟩ := InjOn.exists_mem_nhdsSet (f := fun y => (ρ y, h y)) (s := R)
    (fun x hx y hy hxy => by
      simpa [hρR ⟨x, hx⟩, hρR ⟨y, hy⟩] using congrArg Prod.fst hxy)
    (hA.inter hB).isCompact
    (fun x hx => (hρc (hCO _ (haC ⟨x, hx⟩))).prodMk hh.continuous.continuousAt)
    fun x hx => ⟨(C ⟨x, hx⟩).source, (C ⟨x, hx⟩).open_source.mem_nhds (haC _),
      fun y hy y' hy' hyy => (C ⟨x, hx⟩).injOn hy hy' (Subtype.ext (by
        rw [hcoord _ y hy, hcoord _ y' hy', show ρ y = ρ y' from congrArg Prod.fst hyy,
          show h y = h y' from congrArg Prod.snd hyy]))⟩
  obtain ⟨V', hV', hRV', hV'V⟩ := mem_nhdsSet_iff_exists.1 hV
  let Q : Set Y := V' ∩ (W ∩ ⋃ a : R, (C a).source)
  have hQ : IsOpen Q := hV'.inter (hW.inter (isOpen_iUnion fun a => (C a).open_source))
  -- a depth of the collar
  have hev : ∀ {K : Set R} {N : Set Y}, IsCompact K → IsOpen N → (∀ a ∈ K, (a : Y) ∈ N) →
      ∀ᶠ t : Ico (0 : ℝ) 1 in 𝓝 ⟨0, by simp⟩, ∀ a ∈ K, col (inc a, t) ∈ N := fun {K N} hK hN hKN =>
    hK.eventually_forall_of_forall_eventually fun a ha => by
      have hcont : Continuous fun p : Ico (0 : ℝ) 1 × R => col (inc p.2, p.1) :=
        hc.isOpenEmbedding.continuous.comp (by fun_prop)
      refine hcont.continuousAt.preimage_mem_nhds (hN.mem_nhds ?_)
      rw [hc.apply_zero]
      exact hKN a ha
  let r : I → Circle → R := fun t u => if ht : t = 0 ∨ t = 1 then
    ⟨E (u, t), (E (u, t)).2, (hE _).2 ht⟩ else ⟨E (u, 0), (E (u, 0)).2, (hE _).2 (.inl rfl)⟩
  have hr : ∀ t : I, (t = 0 ∨ t = 1) → ∀ u, (r t u : Y) = E (u, t) := fun t ht u => by
    simp [r, dif_pos ht]
  have hrc : ∀ t : I, Continuous (r t) := fun t => by
    by_cases ht : t = 0 ∨ t = 1 <;> simp only [r, dif_pos, dif_neg, ht, not_false_eq_true] <;>
      fun_prop
  have hall := (hev isCompact_univ hQ fun a _ =>
      ⟨hRV' a.2, hRW a.2, mem_iUnion.2 ⟨a, haC a⟩⟩).and <|
    (hev (isCompact_range (hrc 0)) hN₀ (by
      rintro _ ⟨u, rfl⟩; rw [hr 0 (.inl rfl)]; exact hE₀ u)).and
    (hev (isCompact_range (hrc 1)) hN₁ (by
      rintro _ ⟨u, rfl⟩; rw [hr 1 (.inr rfl)]; exact hE₁ u))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hall
  set δ := min ε 1 / 2 with hδd
  have hδ : 0 < δ := by rw [hδd]; positivity
  have hδε : δ < ε := lt_of_lt_of_le (half_lt_self (lt_min hε one_pos)) (min_le_left _ _)
  have hδ1 : δ < 1 := lt_of_lt_of_le (half_lt_self (lt_min hε one_pos)) (min_le_right _ _)
  let k : ℝ → Ico (0 : ℝ) 1 := fun t => ⟨max 0 (min t δ), le_max_left _ _,
    max_lt one_pos ((min_le_right _ _).trans_lt hδ1)⟩
  have hk : ∀ {t}, t ∈ Icc 0 δ → (k t : ℝ) = t := fun {t} ht => by
    simp [k, ht.1, ht.2]
  have hkball : ∀ t, dist (k t) (⟨0, by simp⟩ : Ico (0 : ℝ) 1) < ε := fun t => by
    rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg (k t).2.1]
    exact (max_le hδ.le (min_le_right _ _)).trans_lt hδε
  let z : R → ℝ → Y := fun a t => col (inc a, k t)
  have hz : Continuous fun p : R × ℝ => z p.1 p.2 :=
    hc.isOpenEmbedding.continuous.comp (by fun_prop)
  have hzA : ∀ a t, z a t ∈ A := fun a t => (hc.mem_iff _).2 a.2.1
  have hzQ : ∀ a t, z a t ∈ Q := fun a t => (hball (hkball t)).1 a (mem_univ a)
  have hz0 : ∀ a, z a 0 = a := fun a => by
    show col (inc a, k 0) = _
    rw [show k 0 = ⟨0, by simp⟩ from Subtype.ext (hk ⟨le_rfl, hδ.le⟩)]
    exact hc.apply_zero _
  have hzinj : ∀ {a a' t t'}, t ∈ Icc 0 δ → t' ∈ Icc 0 δ → z a t = z a' t' → a = a' ∧ t = t' :=
    fun {a a' t t'} ht ht' hzz => by
      have h' := hc.isOpenEmbedding.injective hzz
      refine ⟨Subtype.ext (congrArg (fun p => (p.1 : Y)) h'), ?_⟩
      rw [← hk ht, ← hk ht']
      exact congrArg (fun p => (p.2 : ℝ)) h'
  -- the height increases along the collar
  have hmono : ∀ a, StrictMonoOn (fun t => h (z a t)) (Icc 0 δ) := fun a => by
    refine ContinuousOn.strictMonoOn_of_injOn_Icc hδ.le ?_
      (hh.continuous.comp (hz.comp (by fun_prop : Continuous fun t : ℝ => (a, t)))).continuousOn ?_
    · show h (z a 0) ≤ h (z a δ)
      rw [hz0, (hzero _).2 a.2.2]
      exact hnn _
    · intro t ht t' ht' htt
      refine (hzinj ht ht' (hVinj (hV'V (hzQ a t).1) (hV'V (hzQ a t').1) ?_)).2
      refine Prod.ext ?_ htt
      simp only [z, hc.proj_apply]
  -- the outer part
  let P : Set Y := A \ col '' {p | (p.2 : ℝ) < δ}
  have hPo : IsOpen (col '' {p | (p.2 : ℝ) < δ}) :=
    hc.isOpenEmbedding.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
  have hP : ∀ x ∈ P, 0 < h x := fun x hx => by
    refine (hnn x).lt_of_ne fun h0 => hx.2 ?_
    exact ⟨(⟨x, (hzero x).1 h0.symm⟩, ⟨0, by simp⟩), hδ, hc.apply_zero _⟩
  obtain ⟨c₀, hc₀, hc₀P⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x ∈ P, c₀ ≤ h x :=
    (P.eq_empty_or_nonempty).elim (fun he => ⟨1, one_pos, by simp [he]⟩) fun hne => by
      obtain ⟨x, hx, hmin⟩ :=
        (hA.sdiff hPo).isCompact.exists_isMinOn hne hh.continuous.continuousOn
      exact ⟨h x, hP x hx, fun y hy => hmin hy⟩
  have hzP : ∀ a, z a δ ∈ P := fun a => ⟨hzA a δ, fun ⟨p, hp, hpe⟩ => by
    have := congrArg (fun p => (p.2 : ℝ)) (hc.isOpenEmbedding.injective hpe)
    simp only [hk ⟨hδ.le, le_rfl⟩] at this
    exact (this ▸ (show (p.2 : ℝ) < δ from hp)).false⟩
  refine ⟨c₀, hc₀, fun c hcm => ⟨?_, fun x hx hxc => ?_⟩⟩
  -- the points of height `c`
  swap
  · obtain ⟨p, hp, rfl⟩ : x ∈ col '' {p | (p.2 : ℝ) < δ} := by
      by_contra hp
      exact (hc₀P x ⟨hx, hp⟩).not_gt (hxc ▸ hcm.2)
    have hxz : z ⟨p.1, hmemR p hx⟩ (p.2 : ℝ) = col p :=
      congrArg col (Prod.ext rfl (Subtype.ext (hk ⟨p.2.2.1, le_of_lt hp⟩)))
    have hxQ : col p ∈ Q := hxz ▸ hzQ _ _
    obtain ⟨-, hxW, hxu⟩ := hxQ
    obtain ⟨a, hxa⟩ := mem_iUnion.1 hxu
    have hxi : col p ∈ (𝓡∂ 3).interior Y := by
      rw [← ModelWithCorners.compl_boundary, mem_compl_iff, ← manifoldBoundary_eq_boundary,
        ← hzero, hxc]
      exact hcm.1.ne'
    obtain ⟨hd₀, hsurj⟩ := exists_fderiv_chart (hC a) (f := h)
      (h := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) hxa hxi
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt (by
        filter_upwards [(C a).open_source.mem_nhds hxa] with y hy
        simp [hcoord a y hy, coordProj_self])
    obtain ⟨hd₂, -⟩ := exists_fderiv_chart (hC a) (f := f)
      (h := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) hxa hxi
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt (by
        filter_upwards [(C a).open_source.mem_nhds hxa, hW.mem_nhds hxW] with y hy hyW
        rw [← hfρ y ⟨hCO a hy, hyW⟩, ← hef a _ (hρC a hy)]
        simp [hcoord a y hy, coordProj_apply])
    obtain ⟨v, hv⟩ := hsurj (EuclideanSpace.single 2 1)
    refine ⟨v, ?_, ?_⟩
    · rw [hd₀ v, hv, ContinuousLinearMap.fderiv]
      simp
      rfl
    · rw [hd₂ v, hv, ContinuousLinearMap.fderiv]
      simp
      exact (one_ne_zero : (1 : ℝ) ≠ 0)
  -- the height `c` along the collar
  have hex : ∀ a : R, ∃ t ∈ Icc 0 δ, h (z a t) = c := fun a =>
    intermediate_value_Icc hδ.le
      (hh.continuous.comp (hz.comp (by fun_prop : Continuous fun t : ℝ => (a, t)))).continuousOn
      ⟨le_of_eq_of_le (show h (z a 0) = 0 by rw [hz0, (hzero _).2 a.2.2]) hcm.1.le,
        hcm.2.le.trans (hc₀P _ (hzP a))⟩
  choose T hT hTc using hex
  have hTδ : ∀ a, T a < δ := fun a => (hT a).2.lt_of_ne fun he => by
    have := hc₀P _ (hzP a)
    rw [← he, hTc] at this
    exact this.not_gt hcm.2
  have hle : ∀ a t, t ∈ Icc 0 δ → (c ≤ h (z a t) ↔ T a ≤ t) := fun a t ht => by
    rw [← hTc a]
    exact (hmono a).le_iff_le (hT a) ht
  have hTcont : Continuous T := by
    let G : Set (R × Icc 0 δ) := {p | h (z p.1 p.2) = c}
    have hG : IsClosed G :=
      isClosed_eq (hh.continuous.comp (hz.comp (by fun_prop :
        Continuous fun p : R × Icc 0 δ => (p.1, (p.2 : ℝ))))) continuous_const
    have : CompactSpace G := isCompact_iff_compactSpace.1 hG.isCompact
    let π : G → R := fun p => p.1.1
    have hπ : Bijective π := by
      refine ⟨fun p q hpq => ?_, fun a => ⟨⟨(a, ⟨T a, hT a⟩), hTc a⟩, rfl⟩⟩
      obtain ⟨⟨a, t⟩, hp⟩ := p
      obtain ⟨⟨b, t'⟩, hq⟩ := q
      obtain rfl : a = b := hpq
      obtain rfl : t = t' := Subtype.ext ((hmono a).injOn t.2 t'.2 (hp.trans hq.symm))
      rfl
    let φ : G ≃ₜ R := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective π hπ)
      (show Continuous π from continuous_fst.comp continuous_subtype_val)
    refine (continuous_subtype_val.comp
      (continuous_snd.comp (continuous_subtype_val.comp φ.symm.continuous))).congr fun a => ?_
    have hφ : φ.symm a = ⟨(a, ⟨T a, hT a⟩), hTc a⟩ := φ.symm_apply_eq.2 rfl
    show ((φ.symm a).1.2 : ℝ) = T a
    rw [hφ]
  -- the collar is squeezed
  let sq : R → ℝ → ℝ := fun a t => T a + t * (1 - T a / δ)
  have hlam : ∀ a, 0 < 1 - T a / δ := fun a => sub_pos.2 ((div_lt_one hδ).2 (hTδ a))
  have hsq : ∀ a t, t ∈ Icc 0 δ → T a ≤ sq a t ∧ sq a t ≤ δ := fun a t ht => by
    refine ⟨le_add_of_nonneg_right (mul_nonneg ht.1 (hlam a).le), ?_⟩
    have := mul_le_mul_of_nonneg_right ht.2 (hlam a).le
    simp only [sq]
    rw [mul_sub δ, mul_one, mul_div_cancel₀ _ hδ.ne'] at this
    linarith
  have hsqI : ∀ a t, t ∈ Icc 0 δ → sq a t ∈ Icc 0 δ := fun a t ht =>
    ⟨(hT a).1.trans (hsq a t ht).1, (hsq a t ht).2⟩
  let K : Set Y := (fun p : R × ℝ => z p.1 p.2) '' (univ ×ˢ Icc 0 δ)
  have hK : IsClosed K := ((isCompact_univ.prod isCompact_Icc).image hz).isClosed
  have hKmem : ∀ a t, t ∈ Icc 0 δ → z a t ∈ K := fun a t ht => ⟨(a, t), ⟨trivial, ht⟩, rfl⟩
  let ψ : A → Y := fun y => if hy : (y : Y) ∈ K then z hy.choose.1 (sq hy.choose.1 hy.choose.2)
    else y
  have hψz : ∀ a t (ht : t ∈ Icc 0 δ), ψ ⟨z a t, hzA a t⟩ = z a (sq a t) := fun a t ht => by
    have hy : z a t ∈ K := hKmem a t ht
    refine (dif_pos (c := z a t ∈ K) hy).trans ?_
    obtain ⟨h1, h2⟩ := hzinj hy.choose_spec.1.2 ht hy.choose_spec.2
    simp only [h1, h2]
  have hψout : ∀ y : A, (y : Y) ∉ K → ψ y = y ∧ (y : Y) ∈ P := fun y hy => by
    refine ⟨dif_neg hy, y.2, fun ⟨p, hp, hpe⟩ => hy ?_⟩
    refine ⟨(⟨p.1, hmemR p (by rw [hpe]; exact y.2)⟩, (p.2 : ℝ)), ⟨trivial, p.2.2.1, le_of_lt hp⟩,
      Eq.trans ?_ hpe⟩
    show col (inc _, k (p.2 : ℝ)) = col p
    rw [show k (p.2 : ℝ) = p.2 from Subtype.ext (hk ⟨p.2.2.1, le_of_lt hp⟩)]
  have hψmem : ∀ y : A, ψ y ∈ A ∩ {x | c ≤ h x} := fun y => by
    by_cases hy : (y : Y) ∈ K
    · obtain ⟨⟨a, t⟩, ⟨-, ht⟩, hzt⟩ := hy
      obtain rfl : y = ⟨z a t, hzA a t⟩ := Subtype.ext hzt.symm
      rw [hψz a t ht]
      exact ⟨hzA _ _, (hle a _ (hsqI a t ht)).2 (hsq a t ht).1⟩
    · rw [(hψout y hy).1]
      exact ⟨y.2, hcm.2.le.trans (hc₀P _ (hψout y hy).2)⟩
  have hψK : ∀ y : A, (y : Y) ∈ K ↔ ψ y ∈ K := fun y => by
    refine ⟨fun hy => ?_, fun hy => by_contra fun h' => h' ((hψout y h').1 ▸ hy)⟩
    obtain ⟨⟨a, t⟩, ⟨-, ht⟩, hzt⟩ := hy
    obtain rfl : y = ⟨z a t, hzA a t⟩ := Subtype.ext hzt.symm
    rw [hψz a t ht]
    exact hKmem _ _ (hsqI a t ht)
  have hψc : Continuous ψ := by
    let K' : Set A := Subtype.val ⁻¹' K
    let P' : Set A := Subtype.val ⁻¹' P
    have hK' : IsClosed K' := hK.preimage continuous_subtype_val
    have hP' : IsClosed P' := (hA.sdiff hPo).preimage continuous_subtype_val
    have hcov : K' ∪ P' = univ := eq_univ_of_forall fun y =>
      (em ((y : Y) ∈ K)).imp id fun hy => (hψout y hy).2
    refine continuousOn_univ.1 (hcov ▸ ContinuousOn.union_of_isClosed ?_ ?_ hK' hP')
    · have hKO : K ⊆ O := by
        rintro _ ⟨p, -, rfl⟩
        exact mem_range_self _
      have hpt : ∀ y : K', (ρ (y.1 : Y)) ∈ R := fun y => by
        obtain ⟨q, hq⟩ := hKO y.2
        rw [← hq, hc.proj_apply]
        exact hmemR q (by rw [hq]; exact y.1.2)
      have hρ' : Continuous fun y : K' => (⟨ρ (y.1 : Y), hpt y⟩ : R) :=
        (hc.smooth_proj.continuousOn.comp_continuous (by fun_prop) fun y => hKO y.2).subtype_mk _
      have hτ' : Continuous fun y : K' => τ (y.1 : Y) :=
        hc.smooth_height.continuousOn.comp_continuous (by fun_prop) fun y => hKO y.2
      have hsq' : Continuous fun p : R × ℝ => (p.1, sq p.1 p.2) := by fun_prop
      refine continuousOn_iff_continuous_domRestrict.2
        (((hz.comp hsq').comp (hρ'.prodMk hτ')).congr fun y => ?_)
      obtain ⟨⟨a, t⟩, ⟨-, ht⟩, hzt⟩ := y.2
      obtain rfl : y = ⟨⟨z a t, hzA a t⟩, hKmem a t ht⟩ := Subtype.ext (Subtype.ext hzt.symm)
      refine Eq.trans ?_ (hψz a t ht).symm
      show z _ (sq _ (τ (z a t))) = _
      have e1 : (⟨ρ (z a t), hpt ⟨⟨z a t, hzA a t⟩, hKmem a t ht⟩⟩ : R) = a :=
        Subtype.ext (hc.proj_apply _)
      have e2 : τ (z a t) = t := (hc.height_apply _).trans (hk ht)
      dsimp only
      rw [e2]
      exact congrArg (fun b : R => z b (sq b t)) e1
    · refine continuous_subtype_val.continuousOn.congr fun y hy => ?_
      by_cases h' : (y : Y) ∈ K
      · obtain ⟨⟨a, t⟩, ⟨-, ht⟩, hzt⟩ := h'
        obtain rfl : y = ⟨z a t, hzA a t⟩ := Subtype.ext hzt.symm
        have htd : t = δ := le_antisymm ht.2 (not_lt.1 fun hlt =>
          (hy : z a t ∈ P).2 ⟨(inc a, k t), (hk ht).trans_lt hlt, rfl⟩)
        rw [hψz a t ht]
        show z a _ = z a t
        congr 1
        simp only [sq, htd]
        field_simp
        ring
      · exact (hψout y h').1
  let Ψ : A → ↥(A ∩ {x | c ≤ h x}) := fun y => ⟨ψ y, hψmem y⟩
  have hΨinj : Injective Ψ := fun y y' hyy => by
    replace hyy : ψ y = ψ y' := congrArg Subtype.val hyy
    have hiff : (y : Y) ∈ K ↔ (y' : Y) ∈ K := by rw [hψK y, hψK y', hyy]
    by_cases hy : (y : Y) ∈ K
    · obtain ⟨⟨a, t⟩, ⟨-, ht⟩, hzt⟩ := hy
      obtain ⟨⟨a', t'⟩, ⟨-, ht'⟩, hzt'⟩ := hiff.1 ⟨(a, t), ⟨trivial, ht⟩, hzt⟩
      obtain rfl : y = ⟨z a t, hzA a t⟩ := Subtype.ext hzt.symm
      obtain rfl : y' = ⟨z a' t', hzA a' t'⟩ := Subtype.ext hzt'.symm
      rw [hψz a t ht, hψz a' t' ht'] at hyy
      obtain ⟨rfl, hs⟩ := hzinj (hsqI a t ht) (hsqI a' t' ht') hyy
      exact Subtype.ext (congrArg (z a) (mul_right_cancel₀ (hlam a).ne' (add_left_cancel hs)))
    · rw [(hψout y hy).1, (hψout y' fun h' => hy (hiff.2 h')).1] at hyy
      exact Subtype.ext hyy
  have hΨsurj : Surjective Ψ := fun ⟨x, hxA, hxc⟩ => by
    by_cases hx : x ∈ K
    · obtain ⟨⟨a, t⟩, ⟨-, ht⟩, rfl⟩ := hx
      have hTt : T a ≤ t := (hle a t ht).1 hxc
      have hs : (t - T a) / (1 - T a / δ) ∈ Icc 0 δ := by
        refine ⟨div_nonneg (sub_nonneg.2 hTt) (hlam a).le, (div_le_iff₀ (hlam a)).2 ?_⟩
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hδ.ne']
        linarith [ht.2]
      refine ⟨⟨_, hzA a _⟩, Subtype.ext ((hψz a _ hs).trans (congrArg (z a) ?_))⟩
      simp only [sq]
      rw [div_mul_cancel₀ _ (hlam a).ne']
      ring
    · exact ⟨⟨x, hxA⟩, Subtype.ext (hψout ⟨x, hxA⟩ hx).1⟩
  let e₁ : A ≃ₜ ↥(A ∩ {x | c ≤ h x}) := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective Ψ ⟨hΨinj, hΨsurj⟩) (hψc.subtype_mk _)
  have hrim : ∀ t : I, (t = 0 ∨ t = 1) → ∀ u, ψ (E (u, t)) = z (r t u) (T (r t u)) :=
    fun t ht u => by
      rw [show E (u, t) = ⟨z (r t u) 0, hzA _ _⟩ from
        Subtype.ext ((hz0 _).trans (hr t ht u)).symm, hψz _ 0 ⟨le_rfl, hδ.le⟩]
      simp [sq]
  refine ⟨E.trans e₁, fun q => ?_, fun u => ⟨?_, ?_⟩, fun t ht => ?_⟩
  · show h (ψ (E q)) = c ↔ _
    rw [← hE]
    refine ⟨fun hq => ?_, fun hq => ?_⟩
    · by_cases hy : (E q : Y) ∈ K
      · obtain ⟨⟨a, t⟩, ⟨-, ht⟩, hzt⟩ := hy
        rw [show E q = ⟨z a t, hzA a t⟩ from Subtype.ext hzt.symm, hψz a t ht] at hq
        have := (hmono a).injOn (hsqI a t ht) (hT a) (hq.trans (hTc a).symm)
        obtain rfl : t = 0 := (mul_eq_zero.1 (add_left_cancel (a := T a) (b := t * (1 - T a / δ))
          (this.trans (add_zero _).symm))).resolve_right (hlam a).ne'
        rw [← show z a 0 = (E q : Y) from hzt, hz0]
        exact a.2.2
      · rw [(hψout _ hy).1] at hq
        exact absurd (hc₀P _ (hψout _ hy).2) (hq ▸ hcm.2.not_ge)
    · let a : R := ⟨E q, (E q).2, hq⟩
      rw [show E q = ⟨z a 0, hzA _ _⟩ from Subtype.ext (hz0 a).symm, hψz _ 0 ⟨le_rfl, hδ.le⟩]
      simpa [sq] using hTc _
  · show ψ (E (u, 0)) ∈ N₀
    rw [hrim 0 (.inl rfl)]
    exact (hball (hkball _)).2.1 _ (mem_range_self u)
  · show ψ (E (u, 1)) ∈ N₁
    rw [hrim 1 (.inr rfl)]
    exact (hball (hkball _)).2.2 _ (mem_range_self u)
  · let F : C(I × Circle, ↥A) :=
      ⟨fun p => ⟨z (r t p.2) ((1 - (p.1 : ℝ)) * T (r t p.2)), hzA _ _⟩, by
        have := hrc t
        exact (hz.comp (by fun_prop : Continuous fun p : I × Circle =>
          (r t p.2, (1 - (p.1 : ℝ)) * T (r t p.2)))).subtype_mk _⟩
    refine ⟨{ toContinuousMap := F
              map_zero_left := fun u => Subtype.ext (by
                show z (r t u) ((1 - ((0 : I) : ℝ)) * T (r t u)) = ψ (E (u, t))
                rw [hrim t ht]; simp)
              map_one_left := fun u => Subtype.ext (by
                show z (r t u) ((1 - ((1 : I) : ℝ)) * T (r t u)) = (E (u, t) : Y)
                simp [hz0, hr t ht]) }, fun p => ⟨?_, ?_⟩⟩
    · rintro rfl
      exact (hball (hkball _)).2.1 _ (mem_range_self p.2)
    · rintro rfl
      exact (hball (hkball _)).2.2 _ (mem_range_self p.2)

end Canon

end
