/-
Uniformising maps from coverings of a surface by the two regions of a Jordan curve.
-/
import Canon.Hyperbolic.SimultaneousUniformisation.Proofs.Coefficient
import Canon.Lemmas.Kleinian.Uniformisation.Unique.FromSolution
import Canon.Lemmas.Kleinian.Uniformisation.Unique.PlaneLift

/-!
# The uniformising map of two coverings

Let `q` be a covering of a surface by the upper half-plane, holomorphic for the complex structure
`X`, with a real Möbius action `α` preserving its fibres, and let two regions of a Jordan curve
cover the surface, holomorphically for `X` and for `Y`, with deck transformations `ρ` marked as
`α`.  The lifts of `z ↦ q z` above the line and of `z ↦ q (conj z)` below it form a uniformising
map of `ρ`, with dilatation `0` above and that of `Y`, pulled back, below.

## Main results

* `Kleinian.Uniformisation.isSimplyConnected_of_jordan`: the regions are simply connected.
* `Kleinian.Uniformisation.exists_isUniformisingMap_of_coverings`: the uniformising map.
-/

open Complex Filter Set Topology Hyperbolic
open scoped Manifold ContDiff MatrixGroups ComplexConjugate

noncomputable section

attribute [local instance] Complex.finrank_real_complex_fact

namespace Kleinian.Uniformisation

/-- Two non-empty disjoint open sets of the plane that make up the complement of a Jordan curve
of the sphere are simply connected. -/
theorem isSimplyConnected_of_jordan {J : Set (OnePoint ℂ)} (hJ : Surface.IsSimpleClosedCurve J)
    {W W' : Set ℂ} (hW : IsOpen W) (hW' : IsOpen W') (hdisj : Disjoint W W')
    (hcompl : (((↑) '' W : Set (OnePoint ℂ)) ∪ (↑) '' W')ᶜ = J) (hne : W.Nonempty)
    (hne' : W'.Nonempty) : IsSimplyConnected W ∧ IsSimplyConnected W' := by
  set A : Set (OnePoint ℂ) := (↑) '' W
  set B : Set (OnePoint ℂ) := (↑) '' W'
  have hA : IsOpen A := OnePoint.isOpen_image_coe.2 hW
  have hB : IsOpen B := OnePoint.isOpen_image_coe.2 hW'
  have hAB : Disjoint A B := (disjoint_image_iff OnePoint.coe_injective).2 hdisj
  obtain ⟨U, V, -, -, hUs, hVs, hUV, hcov, -, -⟩ := exists_jordan_pair hJ
  rw [← hcompl, compl_compl] at hcov
  suffices IsSimplyConnected A ∧ IsSimplyConnected B from
    ⟨(OnePoint.isOpenEmbedding_coe.isEmbedding.isSimplyConnected_image).1 this.1,
      (OnePoint.isOpenEmbedding_coe.isEmbedding.isSimplyConnected_image).1 this.2⟩
  have hside : ∀ {C : Set (OnePoint ℂ)}, IsSimplyConnected C → C ⊆ A ∪ B → C ⊆ A ∨ C ⊆ B :=
    fun hC hsub => isPreconnected_iff_subset_of_disjoint.1
      hC.isPathConnected.isConnected.isPreconnected A B hA hB hsub
      (by rw [hAB.inter_eq, inter_empty])
  obtain ⟨a, ha⟩ : A.Nonempty := hne.image _
  obtain ⟨b, hb⟩ : B.Nonempty := hne'.image _
  have key : ∀ U V : Set (OnePoint ℂ), IsSimplyConnected U → IsSimplyConnected V →
      Disjoint U V → U ∪ V = A ∪ B → U ⊆ A →
      IsSimplyConnected A ∧ IsSimplyConnected B := by
    intro U V hUs hVs hUV hcov hUA
    have hVB : V ⊆ B := (hside hVs (hcov ▸ subset_union_right)).resolve_left fun hVA => by
      rcases (hcov.symm ▸ Or.inr hb : b ∈ U ∪ V) with h | h
      exacts [disjoint_left.1 hAB (hUA h) hb, disjoint_left.1 hAB (hVA h) hb]
    have hAU : A ⊆ U := fun x hx =>
      (hcov.symm ▸ Or.inl hx : x ∈ U ∪ V).resolve_right fun h => disjoint_left.1 hAB hx (hVB h)
    have hBV : B ⊆ V := fun x hx =>
      (hcov.symm ▸ Or.inr hx : x ∈ U ∪ V).resolve_left fun h => disjoint_left.1 hAB (hUA h) hx
    exact ⟨hAU.antisymm hUA ▸ hUs, hBV.antisymm hVB ▸ hVs⟩
  rcases hside hUs (hcov ▸ subset_union_left) with h | h
  · exact key U V hUs hVs hUV hcov h
  · refine key V U hVs hUs hUV.symm (by rw [union_comm, hcov]) ?_
    refine (hside hVs (hcov ▸ subset_union_right)).resolve_right fun hVB => ?_
    rcases (hcov.symm ▸ Or.inl ha : a ∈ U ∪ V) with h' | h'
    exacts [disjoint_left.1 hAB ha (h h'), disjoint_left.1 hAB ha (hVB h')]

/-- A convex non-empty set of the plane is simply connected. -/
theorem isSimplyConnected_of_convex {V : Set ℂ} (hV : Convex ℝ V) (hne : V.Nonempty) :
    IsSimplyConnected V := by
  have := hV.contractibleSpace hne
  exact SimplyConnectedSpace.ofContractible _

variable {S : Type*} [TopologicalSpace S]

/-- A Möbius transformation that preserves the fibres of a covering by a simply connected region
preserves that region in both directions. -/
theorem moebius_mem_iff_of_deck {p : ℂ → S} {W : Set ℂ} (hW : IsOpen W)
    (hWs : IsSimplyConnected W) (hpc : IsCoveringMap (W.domRestrict p)) {M : SL(2, ℂ)}
    (hM : ∀ z ∈ W, ∃ w ∈ W, moebiusAtInfinity M z = (w : OnePoint ℂ) ∧ p w = p z)
    (x : OnePoint ℂ) :
    moebiusAtInfinity M x ∈ ((↑) '' W : Set (OnePoint ℂ)) ↔
      x ∈ ((↑) '' W : Set (OnePoint ℂ)) := by
  have := hWs.simplyConnectedSpace
  have := hW.locallyPathConnectedSpace
  choose t ht htM htp using hM
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, he⟩
    have htc : Continuous fun a : W => (⟨t a a.2, ht a a.2⟩ : W) := by
      refine Continuous.subtype_mk
        (OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.2 ?_) _
      exact ((continuous_moebiusAtInfinity M).comp (OnePoint.continuous_coe.comp
        continuous_subtype_val)).congr fun a => htM a a.2
    obtain ⟨φ, hφ, hφ0⟩ := hpc.exists_homeomorph_of_simplyConnected hpc ⟨w, hw⟩
      ⟨t w hw, ht w hw⟩ (htp w hw).symm
    have heq := hpc.eq_of_comp_eq htc φ.continuous (funext fun a => by
      rw [hφ]; exact htp a a.2) ⟨w, hw⟩ hφ0.symm
    have hsur := congrFun heq (φ.symm ⟨w, hw⟩)
    rw [φ.apply_symm_apply] at hsur
    refine ⟨_, (φ.symm ⟨w, hw⟩).2, (moebiusHomeomorph M).injective ?_⟩
    refine (htM _ (φ.symm ⟨w, hw⟩).2).trans (Eq.trans ?_ he)
    exact congrArg _ (congrArg Subtype.val hsur)
  · rintro ⟨z, hz, rfl⟩
    exact ⟨t z hz, ht z hz, (htM z hz).symm⟩

variable [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]

/-- **The uniformising map.**  Two coverings of a surface by the regions of a Jordan curve,
holomorphic for `X` and for `Y`, with deck transformations `ρ` marked as the real action `α` on
a covering `q` by the upper half-plane that is holomorphic for `X`, give a uniformising map of
`ρ` with the dilatation `μ`. -/
theorem exists_isUniformisingMap_of_coverings {G : Type*} {X Y : Surface.ComplexStructure ℂ S}
    {q : ℂ → S} {μ : ℂ → ℂ} {α ρ : G → SL(2, ℂ)}
    (hq : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q {z | 0 < z.im})
    (hqb : ∀ z : ℂ, 0 < z.im → Function.Bijective (planeDeriv q z))
    (hqc : IsCoveringMap ({z : ℂ | 0 < z.im}.domRestrict q))
    (hqX : ∀ z : ℂ, 0 < z.im → ∀ u, pullTensor X q z u = I * u)
    (hqY : ∀ z : ℂ, z.im < 0 → 0 < (pullTensor Y (fun w => q (conj w)) z 1).im)
    (hreal : ∀ γ i j, conj (α γ i j) = α γ i j)
    (hqα : ∀ γ, ∀ z : ℂ, 0 < z.im → ∃ w : ℂ, 0 < w.im ∧
      moebiusAtInfinity (α γ) z = (w : OnePoint ℂ) ∧ q w = q z)
    (hμ : ∀ z : ℂ, 0 < z.im → μ z = 0)
    (hμ' : ∀ z : ℂ, z.im < 0 → μ z = tensorDilatation (pullTensor Y (fun w => q (conj w)) z))
    {J : Set (OnePoint ℂ)} (hJ : Surface.IsSimpleClosedCurve J) {W W' : Set ℂ}
    (hW : IsOpen W) (hW' : IsOpen W') (hdisj : Disjoint W W')
    (hcompl : (((↑) '' W : Set (OnePoint ℂ)) ∪ (↑) '' W')ᶜ = J) {p p' : ℂ → S}
    (hp : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ p W)
    (hpb : ∀ w ∈ W, Function.Bijective (planeDeriv p w))
    (hpX : ∀ w ∈ W, ∀ u, planeDeriv p w (I * u) = structureAt X (p w) (planeDeriv p w u))
    (hpc : IsCoveringMap (W.domRestrict p))
    (hp' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ p' W')
    (hpb' : ∀ w ∈ W', Function.Bijective (planeDeriv p' w))
    (hpY : ∀ w ∈ W', ∀ u, planeDeriv p' w (I * u) = structureAt Y (p' w) (planeDeriv p' w u))
    (hpc' : IsCoveringMap (W'.domRestrict p'))
    (hdeck : ∀ γ, ∀ z ∈ W, ∃ w ∈ W, moebiusAtInfinity (ρ γ) z = (w : OnePoint ℂ) ∧ p w = p z)
    (hdeck' : ∀ γ, ∀ z ∈ W', ∃ w ∈ W',
      moebiusAtInfinity (ρ γ) z = (w : OnePoint ℂ) ∧ p' w = p' z)
    {z₀ w₀ w₀' : ℂ} (hz₀ : 0 < z₀.im) (hw₀ : w₀ ∈ W) (hw₀' : w₀' ∈ W') (h₀ : p w₀ = q z₀)
    (h₀' : p' w₀' = q z₀)
    (hmark : ∀ F : ℂ → ℂ, ContinuousOn F {z | 0 < z.im} → MapsTo F {z | 0 < z.im} W →
      (∀ z : ℂ, 0 < z.im → p (F z) = q z) → F z₀ = w₀ → ∀ γ (w : ℂ),
        moebiusAtInfinity (α γ) z₀ = (w : OnePoint ℂ) →
          moebiusAtInfinity (ρ γ) w₀ = (F w : OnePoint ℂ))
    (hmark' : ∀ F : ℂ → ℂ, ContinuousOn F {z | 0 < z.im} → MapsTo F {z | 0 < z.im} W' →
      (∀ z : ℂ, 0 < z.im → p' (F z) = q z) → F z₀ = w₀' → ∀ γ (w : ℂ),
        moebiusAtInfinity (α γ) z₀ = (w : OnePoint ℂ) →
          moebiusAtInfinity (ρ γ) w₀' = (F w : OnePoint ℂ))
    (hproper : ∀ γ : ℕ → G, Tendsto γ atTop cofinite →
      Tendsto (fun n => ρ (γ n)) atTop (cocompact SL(2, ℂ))) :
    ∃ u f, IsUniformisingMap α ρ μ u f := by
  classical
  obtain ⟨hWs, hWs'⟩ := isSimplyConnected_of_jordan hJ hW hW' hdisj hcompl ⟨w₀, hw₀⟩ ⟨w₀', hw₀'⟩
  set U : Set ℂ := {z | 0 < z.im}
  set L : Set ℂ := {z | z.im < 0}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_im
  have hL : IsOpen L := isOpen_lt continuous_im continuous_const
  have hUs : IsSimplyConnected U := isSimplyConnected_of_convex (convex_halfSpace_im_gt 0) ⟨z₀, hz₀⟩
  have hLs : IsSimplyConnected L :=
    isSimplyConnected_of_convex (convex_halfSpace_im_lt 0) ⟨conj z₀, by simpa [L] using hz₀⟩
  have hconjU : ∀ {z : ℂ}, z ∈ L → conj z ∈ U := fun {z} hz => by simpa [L, U] using hz
  have hconjL : ∀ {z : ℂ}, z ∈ U → conj z ∈ L := fun {z} hz => by simpa [L, U] using hz
  -- the lift above the line
  obtain ⟨R, hR0, hRb, hRc, hRe, hRd⟩ := exists_lift_dilatation hU hW hUs hWs hq hqb
    (fun z hz => by rw [hqX z hz]; simp) hqc hp hpb hpX hpc
    hz₀ hw₀ h₀.symm
  -- the covering below the line
  set q' : ℂ → S := fun w => q (conj w)
  have hqd : ∀ z ∈ L, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q (conj z) := fun z hz =>
    (hq.contMDiffAt (hU.mem_nhds (hconjU hz))).mdifferentiableAt (by simp)
  have hq' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q' L :=
    hq.comp conjCLE.contDiff.contMDiff.contMDiffOn fun z hz => hconjU hz
  have hqb' : ∀ z ∈ L, Function.Bijective (planeDeriv q' z) := fun z hz => by
    rw [show (planeDeriv q' z : ℂ → ℂ) = planeDeriv q (conj z) ∘ conjCLE from
      funext fun v => planeDeriv_comp_conj (hqd z hz) v]
    exact (hqb _ (hconjU hz)).comp conjCLE.bijective
  have hqc' : IsCoveringMap (L.domRestrict q') := by
    let e : L ≃ₜ U := conjCLE.toHomeomorph.subtype fun z => by simp [L, U]
    exact hqc.comp_homeomorph e
  obtain ⟨R', hR0', hRb', hRc', hRe', hRd'⟩ := exists_lift_dilatation hL hW' hLs hWs' hq' hqb'
    hqY hqc' hp' hpb' hpY hpc' (hconjL hz₀) hw₀' (by simp [q', h₀'])
  -- the map off the line
  set u : ℂ → ℂ := fun z => if 0 < z.im then R z else R' z
  have huU : EqOn u R U := fun z hz => if_pos hz
  have huL : EqOn u R' L := fun z hz => if_neg (not_lt.2 (le_of_lt hz))
  have hud : IsDilatationOn μ u offLine := isDilatationOn_of_forall_exists fun z hz => by
    rcases lt_or_gt_of_ne hz with h | h
    · exact ⟨L, hL, h, (hRd'.congr fun w hw => (hμ' w hw).symm).congr_fun hL huL⟩
    · refine ⟨U, hU, h, (hRd.congr fun w hw => ?_).congr_fun hU huU⟩
      rw [hμ w hw]
      exact tensorDilatation_eq_zero_of_eq_I_mul (hqX w hw)
  -- the real action below the line
  have hαL : ∀ γ, ∀ z ∈ L, ∃ w ∈ L, moebiusAtInfinity (α γ) z = (w : OnePoint ℂ) ∧ q' w = q' z := by
    intro γ z hz
    obtain ⟨v, hv, hv', hvq⟩ := hqα γ (conj z) (hconjU hz)
    refine ⟨conj v, hconjL hv, ?_, by simpa [q'] using hvq⟩
    rw [← conjSphere_coe, ← hv', conjSphere_moebiusAtInfinity (hreal γ), conjSphere_coe,
      Complex.conj_conj]
  have heq : ∀ γ, ∀ z ∈ offLine, ∀ w : ℂ, moebiusAtInfinity (α γ) z = (w : OnePoint ℂ) →
      moebiusAtInfinity (ρ γ) (u z : ℂ) = (u w : ℂ) := by
    intro γ z hz w hw
    obtain ⟨v, hv, hv', -⟩ := hqα γ z₀ hz₀
    rcases lt_or_gt_of_ne hz with h | h
    · obtain ⟨w', hw', hw'', -⟩ := hαL γ z h
      obtain rfl : w' = w := OnePoint.coe_injective (hw''.symm.trans hw)
      rw [huL h, huL hw']
      refine lift_moebius_commute hLs.isPathConnected.isConnected.isPreconnected hpc' hRc'
        hRb'.mapsTo hRe' (hαL γ) (hdeck' γ) (hconjL hz₀) (w₀ := conj v) ?_ ?_ h hw
      · rw [← conjSphere_coe, ← conjSphere_moebiusAtInfinity (hreal γ), hv', conjSphere_coe]
      · rw [hR0']
        exact hmark' (fun x => R' (conj x))
          (hRc'.comp conjCLE.continuous.continuousOn fun x hx => hconjL hx)
          (fun x hx => hRb'.mapsTo (hconjL hx))
          (fun x hx => by simpa [q'] using hRe' _ (hconjL hx)) hR0' γ v hv'
    · obtain ⟨w', hw', hw'', -⟩ := hqα γ z h
      obtain rfl : w' = w := OnePoint.coe_injective (hw''.symm.trans hw)
      rw [huU h, huU hw']
      exact lift_moebius_commute hUs.isPathConnected.isConnected.isPreconnected hpc hRc
        hRb.mapsTo hRe (hqα γ) (hdeck γ) hz₀ hv'
        (by rw [hR0]; exact hmark R hRc hRb.mapsTo hRe hR0 γ v hv') h hw
  obtain ⟨f, hf⟩ := exists_isUniformisingMap hJ hW hW' hdisj hcompl hud hμ (hRb.congr huU.symm)
    (hRb'.congr huL.symm) heq (fun γ => moebius_mem_iff_of_deck hW hWs hpc (hdeck γ))
    (fun γ => moebius_mem_iff_of_deck hW' hWs' hpc' (hdeck' γ)) hproper
  exact ⟨u, f, hf⟩

end Kleinian.Uniformisation
