import Canon.Bridge.Proofs.Waldhausen.Sweep.EssentialLevel
import Canon.Bridge.Proofs.Waldhausen.Sweep.Generic
import Canon.Bridge.Proofs.Waldhausen.Sweep.PlaneLevel
import Canon.Bridge.Proofs.Waldhausen.Sweep.SliceMotion
import Canon.Other.Proofs.Lemmas.Analysis.RegularParameter
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve

/-!
# The labels of a sweep

A height on a surface in space is labelled by a side when a curve of one of its regular levels is
essential in the surface and spans a disc in the side.  Labels persist under small changes of the
height and of the level, and a generic height with plane levels has a label.  So a sweep between
heights with the two labels has a height with both, on two disjoint curves.

## Main results

* `WaldhausenSphere.Sweep.exists_hasLabel`
* `WaldhausenSphere.Sweep.eventually_hasLabel`
* `WaldhausenSphere.Sweep.exists_disjoint_loops`
-/

open Set Filter Topology Function Metric Module Canon Manifold3.Sweep
open scoped ContDiff

noncomputable section

namespace WaldhausenSphere.Sweep

variable {G : RegularFunction}

/-- The level `a` of `g` on the surface is regular and has a loop, essential in the surface, that
spans a disc in `S`. -/
def HasLabelAt (G : RegularFunction) (g : (EuclideanSpace ℝ (Fin 3)) → ℝ) (a : ℝ) (S : Set
    (EuclideanSpace ℝ (Fin 3))) : Prop :=
  (∀ x, G.toFun x = 0 → g x = a → Surjective ((fderiv ℝ G.toFun x).prod (fderiv ℝ g x))) ∧
    ∃ u : ℂ → (EuclideanSpace ℝ (Fin 3)), ContinuousOn u (sphere 0 1) ∧ InjOn u (sphere 0 1) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, G.toFun (u z) = 0 ∧ g (u z) = a) ∧
      ¬SpansIn u {x | G.toFun x = 0} ∧ SpansIn u S

/-- Some level of `g` has the label `S`. -/
def HasLabel (G : RegularFunction) (g : (EuclideanSpace ℝ (Fin 3)) → ℝ) (S : Set
    (EuclideanSpace ℝ (Fin 3))) : Prop := ∃ a, HasLabelAt G g a S

/-- The joint differential of the defining function and a member of a family is continuous. -/
theorem continuous_prod_fderiv {Ψ : ℝ × (EuclideanSpace ℝ (Fin 3)) → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) :
    Continuous fun p : ℝ × (EuclideanSpace ℝ (Fin 3)) =>
      (fderiv ℝ G.toFun p.2).prod (fderiv ℝ (fun y => Ψ (p.1, y)) p.2) := by
  have h : ∀ p : ℝ × (EuclideanSpace ℝ (Fin 3)),
      fderiv ℝ (fun y => Ψ (p.1, y)) p.2 = (fderiv ℝ Ψ p).comp (.inr ℝ ℝ
          (EuclideanSpace ℝ (Fin 3))) :=
    fun p => (HasFDerivAt.comp (g := Ψ) p.2 ((hΨ.differentiable (by simp)) p).hasFDerivAt
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).fderiv
  simp only [h]
  refine continuous_clm_apply.2 fun v => ?_
  exact (((G.contDiff.continuous_fderiv (by simp)).comp continuous_snd).clm_apply
    continuous_const).prodMk ((hΨ.continuous_fderiv (by simp)).clm_apply continuous_const)

/-- Where a level is regular, nearby levels of nearby heights are. -/
theorem eventually_regular (hY : IsCompact {x | G.toFun x = 0})
    {Ψ : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) {s a : ℝ}
    (hreg : ∀ x, G.toFun x = 0 → Ψ (s, x) = a →
      Surjective ((fderiv ℝ G.toFun x).prod (fderiv ℝ (fun y => Ψ (s, y)) x))) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (s, a), ∀ x ∈ {x | G.toFun x = 0}, Ψ (q.1, x) = q.2 →
      Surjective ((fderiv ℝ G.toFun x).prod (fderiv ℝ (fun y => Ψ (q.1, y)) x)) := by
  refine hY.eventually_forall_of_forall_eventually fun x hx => ?_
  have hc : Continuous fun p : (ℝ × ℝ) × (EuclideanSpace ℝ (Fin 3)) => (p.1.1, p.2) := by fun_prop
  by_cases hxa : Ψ (s, x) = a
  · filter_upwards [((continuous_prod_fderiv (G := G) hΨ).comp hc).continuousAt.preimage_mem_nhds
      (isOpen_setOf_surjective.mem_nhds (hreg x hx hxa))] with p hp _
    exact hp
  · filter_upwards [((hΨ.continuous.comp hc).sub (continuous_snd.comp continuous_fst)
      ).continuousAt.eventually_ne (show Ψ (s, x) - a ≠ 0 from sub_ne_zero.2 hxa)] with p hp h
    exact absurd (sub_eq_zero.2 h) hp

/-- Labels move along a segment of regular levels. -/
theorem hasLabelAt_of_segment (hY : IsCompact {x | G.toFun x = 0})
    {Ψ : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) {s s' a a' : ℝ} {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : {x | G.toFun x = 0} ⊆ S)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ {x | G.toFun x = 0},
      Ψ (s + t * (s' - s), x) = a + t * (a' - a) → Surjective
        ((fderiv ℝ G.toFun x).prod (fderiv ℝ (fun y => Ψ (s + t * (s' - s), y)) x)))
    (hlab : HasLabelAt G (fun y => Ψ (s, y)) a S) : HasLabelAt G (fun y => Ψ (s', y)) a' S := by
  obtain ⟨-, u, hu, hi, hu0, hn, hsp⟩ := hlab
  let σ : ℝ × (EuclideanSpace ℝ (Fin 3)) → ℝ := fun p => Ψ (s + p.1 * (s' - s), p.2) - (a + p.1 *
      (a' - a))
  have hσ : ContDiff ℝ ∞ σ := (hΨ.comp ((contDiff_const.add
    (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd)).sub
      (contDiff_const.add (contDiff_fst.mul contDiff_const))
  obtain ⟨H, hH, hH0, hHz, hHi⟩ := exists_moved_loop G hY hσ isClosed_univ
    (fun t ht x _ hx hx0 => by
      simp only [interior_univ, σ, fderiv_sub_const]
      exact ⟨mem_univ _, hseg t ht x hx (sub_eq_zero.1 hx0)⟩)
    hu hi fun z hz => ⟨(hu0 z hz).1, mem_univ _, by simp [σ, (hu0 z hz).2]⟩
  have hHS : MapsTo H (Icc (0 : ℝ) 1 ×ˢ sphere 0 1) {x | G.toFun x = 0} :=
    fun p hp => (hHz p.1 hp.1 p.2 hp.2).1
  have hH' : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ sphere 0 1) :=
    hH.mono (prod_mono (subset_univ _) Subset.rfl)
  refine ⟨fun x hx hxa => ?_, fun z => H (1, z), ?_, hHi 1, fun z hz => ?_, fun h => hn ?_, ?_⟩
  · have h := hseg 1 ⟨zero_le_one, le_rfl⟩ x hx (by simpa using hxa)
    simpa using h
  · exact hH.comp (continuousOn_const.prodMk continuousOn_id) fun z hz => ⟨mem_univ _, hz⟩
  · exact ⟨(hHz 1 ⟨zero_le_one, le_rfl⟩ z hz).1,
      by simpa [σ, sub_eq_zero] using (hHz 1 ⟨zero_le_one, le_rfl⟩ z hz).2⟩
  · refine h.of_homotopy (H := fun p => H (1 - p.1, p.2)) (hH'.comp (by fun_prop) ?_)
      (hHS.comp ?_) (fun z _ => by simp) fun z hz => by simp [hH0 z hz]
    all_goals exact fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
  · exact hsp.of_homotopy hH' (hHS.mono_right hS) hH0 fun _ _ => rfl

/-- A label persists for nearby heights and nearby levels. -/
theorem eventually_hasLabelAt (hY : IsCompact {x | G.toFun x = 0})
    {Ψ : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) {s a : ℝ} {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : {x | G.toFun x = 0} ⊆ S)
    (hlab : HasLabelAt G (fun y => Ψ (s, y)) a S) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (s, a), HasLabelAt G (fun y => Ψ (q.1, y)) q.2 S := by
  obtain ⟨ε, hε, hball⟩ := eventually_nhds_iff_ball.1 (eventually_regular hY hΨ hlab.1)
  filter_upwards [ball_mem_nhds _ hε] with q hq
  refine hasLabelAt_of_segment hY hΨ hS (fun t ht x hx h =>
    hball (s + t * (q.1 - s), a + t * (q.2 - a)) ?_ x hx h) hlab
  rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hq ⊢
  simp only [add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1]
  exact ⟨(mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt hq.1,
    (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt hq.2⟩

/-- A label persists for nearby heights. -/
theorem eventually_hasLabel (hY : IsCompact {x | G.toFun x = 0})
    {Ψ : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) {s : ℝ} {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : {x | G.toFun x = 0} ⊆ S)
    (hlab : HasLabel G (fun y => Ψ (s, y)) S) :
    ∀ᶠ s' in 𝓝 s, HasLabel G (fun y => Ψ (s', y)) S :=
  let ⟨a, ha⟩ := hlab
  (((Continuous.prodMk_left a).tendsto s).eventually
    (eventually_hasLabelAt hY hΨ hS ha)).mono fun _ h => ⟨a, h⟩

/-- A generic height with plane levels has a label, when four circle maps of the surface have no
combination with a lift. -/
theorem exists_hasLabel [CompactSpace G.ZeroSet] [PreconnectedSpace G.ZeroSet]
    [Nonempty G.ZeroSet] {g : (EuclideanSpace ℝ (Fin 3)) → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgen : IsGenericOn G g)
    (hplane : ∀ a, ∃ P : ℂ → (EuclideanSpace ℝ (Fin 3)), IsEmbedding P ∧ range P = {x | g x = a})
    {e : Fin 4 → G.ZeroSet → Circle} (he : ∀ j, Continuous (e j))
    (hind : ∀ n : Fin 4 → ℤ, n ≠ 0 → ¬HasLift (combination e n) univ) :
    HasLabel G g {x | G.toFun x ≤ 0} ∨ HasLabel G g {x | 0 ≤ G.toFun x} := by
  classical
  set C := hgen.finite.toFinset
  have hC : ∀ x : G.ZeroSet, x ∈ C ↔
      ¬Surjective ((fderiv ℝ G.toFun x.1).prod (fderiv ℝ g x.1)) := fun x => by simp [C]
  have hregular : ∀ a, (∀ x ∈ C, (g ∘ RegularFunction.incl) x ≠ a) → ∀ x : G.ZeroSet, g x.1 = a →
      Surjective ((fderiv ℝ G.toFun x.1).prod (fderiv ℝ g x.1)) := fun a ha x hxa => by
    by_contra h
    exact ha x ((hC x).2 h) hxa
  obtain ⟨a, ha, γ, hγ, hγa, hno⟩ := exists_level_circle_no_disc
    (f := g ∘ RegularFunction.incl) hasPlaneCharts_zeroSet
    (hg.continuous.comp RegularFunction.isEmbedding_incl.continuous) C
    (fun x hx => hgen.hasTwoPieces x ((hC x).1 hx))
    (fun x hx => regular_point hg x (not_not.1 ((hC x).not.1 hx))) (fun t => by
      by_contra h
      obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.1 (not_le.1 h)
      simp only [Finset.mem_filter, hC] at hx hy hz
      exact hgen.no_triple x y z hxy hxz hyz hx.1 hy.1 hz.1 (hx.2.trans hy.2.symm)
        (hy.2.trans hz.2.symm))
    (fun a ha => hasArcs_level hg (hregular a ha)) he hind
  obtain ⟨P, hP, hPr⟩ := hplane a
  have hPcl : IsClosedEmbedding P :=
    ⟨hP, hPr ▸ isClosed_eq hg.continuous continuous_const⟩
  have hY : IsCompact {x | G.toFun x = 0} := by
    have := isCompact_range (RegularFunction.isEmbedding_incl (f := G)).continuous
    rwa [show range (RegularFunction.incl (f := G)) = {x | G.toFun x = 0} from
      Subtype.range_coe] at this
  have hK : IsCompact {w | G.toFun (P w) = 0} := hPcl.isCompact_preimage hY
  have hmem : ∀ x : {x : G.ZeroSet | g x.1 = a},
      G.toFun (P (hP.toHomeomorph.symm ⟨x.1.1, hPr.ge x.2⟩)) = 0 := fun x => by
    rw [show P (hP.toHomeomorph.symm ⟨x.1.1, hPr.ge x.2⟩) = x.1.1 from
      congrArg Subtype.val (hP.toHomeomorph.apply_symm_apply _)]
    exact x.1.2
  let φ : {x : G.ZeroSet | g x.1 = a} ≃ₜ {w | G.toFun (P w) = 0} :=
    { toFun := fun x => ⟨hP.toHomeomorph.symm ⟨x.1.1, hPr.ge x.2⟩, hmem x⟩
      invFun := fun w => ⟨⟨P w.1, w.2⟩, hPr.le ⟨w.1, rfl⟩⟩
      left_inv := fun x => Subtype.ext (RegularFunction.isEmbedding_incl.injective (by
        have h := congrArg Subtype.val (hP.toHomeomorph.apply_symm_apply ⟨x.1.1, hPr.ge x.2⟩)
        exact h))
      right_inv := fun w => Subtype.ext (hP.toHomeomorph.symm_apply_apply w.1)
      continuous_toFun := Continuous.subtype_mk (hP.toHomeomorph.symm.continuous.comp
        (Continuous.subtype_mk (RegularFunction.isEmbedding_incl.continuous.comp
          continuous_subtype_val) fun x => hPr.ge x.2)) hmem
      continuous_invFun :=
        Continuous.subtype_mk
          (Continuous.subtype_mk (hP.continuous.comp continuous_subtype_val) _) _ }
  have harc : HasArcs {w | G.toFun (P w) = 0} := (hasArcs_level hg (hregular a ha)).of_homeomorph φ
  let γ' : C(Circle, ℂ) := ⟨fun ζ => (φ ⟨γ ζ, hγa ⟨ζ, rfl⟩⟩).1,
    continuous_subtype_val.comp (φ.continuous.comp (γ.continuous.subtype_mk _))⟩
  have hPγ : ∀ ζ, P (γ' ζ) = (γ ζ).1 := fun ζ =>
    congrArg Subtype.val (hP.toHomeomorph.apply_symm_apply _)
  obtain ⟨u, hu, hui, huK, hun, hside⟩ := exists_loop_spansIn_side (G := G.toFun)
    G.contDiff.continuous hP
    hK harc (γ := γ') (fun ζ ξ h => hγ (Subtype.ext (by rw [← hPγ, h, hPγ])))
    (fun w ⟨ζ, hw⟩ => hw ▸ by show G.toFun (P (γ' ζ)) = 0; rw [hPγ]; exact (γ ζ).2)
    fun v hv hvi hvr hspan => by
      obtain ⟨F, hF, hFY, hFv⟩ := hspan
      let F' : ℂ → G.ZeroSet := fun z => RegularFunction.ofPoint (γ 1) (F z)
      have hF' : ∀ z ∈ closedBall (0 : ℂ) 1, RegularFunction.incl (F' z) = F z := fun z hz =>
        RegularFunction.incl_ofPoint _ (hFY hz)
      have hsph : ∀ z ∈ sphere (0 : ℂ) 1, (F' z).1 = P (v z) := fun z hz =>
        (hF' z (sphere_subset_closedBall hz)).trans (hFv hz)
      obtain ⟨D, hD, hDs⟩ := exists_isDiscMap_of_injOn_sphere hasPlaneCharts_zeroSet
        (RegularFunction.isEmbedding_incl.isInducing.continuousOn_iff.2 (hF.congr hF'))
        fun z hz w hw e => hvi hz hw (hP.injective (by rw [← hsph z hz, ← hsph w hw, e]))
      refine hno ⟨D, hD, hDs.trans ?_⟩
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨ζ, hζ⟩ := hvr.le ⟨z, hz, rfl⟩
        exact ⟨ζ, Subtype.ext (by rw [← hPγ, hζ, ← hsph z hz])⟩
      · rintro ⟨ζ, rfl⟩
        obtain ⟨z, hz, hzv⟩ := hvr.ge ⟨ζ, rfl⟩
        exact ⟨z, hz, Subtype.ext (by rw [hsph z hz, hzv, hPγ])⟩
  have hreg : ∀ x, G.toFun x = 0 → g x = a →
      Surjective ((fderiv ℝ G.toFun x).prod (fderiv ℝ g x)) := fun x hx hxa =>
    hregular a ha ⟨x, hx⟩ hxa
  have hloop : ∀ {S}, SpansIn (P ∘ u) S → HasLabel G g S := fun hS =>
    ⟨a, hreg, P ∘ u, hP.continuous.comp_continuousOn hu, hP.injective.comp_injOn hui,
      fun z hz => ⟨huK ⟨z, hz, rfl⟩, hPr.le ⟨u z, rfl⟩⟩, hun, hS⟩
  exact hside.imp hloop hloop

/-- A height with both labels has them on levels of different values. -/
theorem exists_hasLabelAt_ne (hY : IsCompact {x | G.toFun x = 0}) {g : (EuclideanSpace ℝ (Fin 3))
    → ℝ}
    (hg : ContDiff ℝ ∞ g) {S T : Set (EuclideanSpace ℝ (Fin 3))} (hT : {x | G.toFun x = 0} ⊆ T)
        (hS' : HasLabel G g S)
    (hT' : HasLabel G g T) : ∃ a b, a ≠ b ∧ HasLabelAt G g a S ∧ HasLabelAt G g b T := by
  obtain ⟨a, ha⟩ := hS'
  obtain ⟨b, hb⟩ := hT'
  have h := ((Continuous.prodMk_right (0 : ℝ)).tendsto b).eventually (eventually_hasLabelAt hY
    (Ψ := fun p : ℝ × (EuclideanSpace ℝ (Fin 3)) => g p.2) (hg.comp contDiff_snd) (s := 0) hT hb)
  obtain ⟨b', hb', hne⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := ({b}ᶜ : Set ℝ)))).exists
  by_cases hab : a = b
  · exact ⟨a, b', fun e => hne (e.symm.trans hab), ha, hb'⟩
  · exact ⟨a, b, hab, ha, hb⟩

/-- A sweep with generic heights and plane levels from one label to the other has two disjoint
essential loops that span discs in opposite sides. -/
theorem exists_disjoint_loops [CompactSpace G.ZeroSet] [PreconnectedSpace G.ZeroSet]
    [Nonempty G.ZeroSet] (hY : IsCompact {x | G.toFun x = 0})
    {Ψ : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hgen : ∀ s ∈ Icc (0 : ℝ) 1, IsGenericOn G fun y => Ψ (s, y))
    (hplane : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a,
      ∃ P : ℂ → (EuclideanSpace ℝ (Fin 3)), IsEmbedding P ∧ range P = {x | Ψ (s, x) = a})
    {e : Fin 4 → G.ZeroSet → Circle} (he : ∀ j, Continuous (e j))
    (hind : ∀ n : Fin 4 → ℤ, n ≠ 0 → ¬HasLift (combination e n) univ)
    (h₀ : HasLabel G (fun y => Ψ (0, y)) {x | G.toFun x ≤ 0})
    (h₁ : HasLabel G (fun y => Ψ (1, y)) {x | 0 ≤ G.toFun x}) :
    ∃ g : (EuclideanSpace ℝ (Fin 3)) → ℝ, ContDiff ℝ ∞ g ∧ ∃ a b, a ≠ b ∧
      HasLabelAt G g a {x | G.toFun x ≤ 0} ∧
      HasLabelAt G g b {x | 0 ≤ G.toFun x} := by
  have hsl : ∀ s, ContDiff ℝ ∞ fun y => Ψ (s, y) := fun s =>
    hΨ.comp (contDiff_const.prodMk contDiff_id)
  have hle : {x | G.toFun x = 0} ⊆ {x | G.toFun x ≤ 0} := fun x (hx : G.toFun x = 0) => hx.le
  have hge : {x | G.toFun x = 0} ⊆ {x | 0 ≤ G.toFun x} := fun x (hx : G.toFun x = 0) => hx.ge
  set A := {s | HasLabel G (fun y => Ψ (s, y)) {x | G.toFun x ≤ 0}}
  set B := {s | HasLabel G (fun y => Ψ (s, y)) {x | 0 ≤ G.toFun x}}
  have hA : IsOpen A := isOpen_iff_mem_nhds.2 fun s hs => eventually_hasLabel hY hΨ hle hs
  have hB : IsOpen B := isOpen_iff_mem_nhds.2 fun s hs => eventually_hasLabel hY hΨ hge hs
  obtain ⟨s, -, hsA, hsB⟩ := isPreconnected_Icc A B hA hB
    (fun s hs => exists_hasLabel (hsl s) (hgen s hs) (hplane s hs) he hind)
    ⟨0, left_mem_Icc.2 zero_le_one, h₀⟩ ⟨1, right_mem_Icc.2 zero_le_one, h₁⟩
  exact ⟨_, hsl s, exists_hasLabelAt_ne hY (hsl s) hge hsA hsB⟩

end WaldhausenSphere.Sweep
