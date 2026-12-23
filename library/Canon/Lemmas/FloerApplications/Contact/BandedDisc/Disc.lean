/-
The compact disc with bands, cut along the middles of the bands and crossed by strips.
-/
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Side
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Strip
import Canon.Lemmas.FloerApplications.Contact.Diagram.PageCut
import Canon.Lemmas.FloerApplications.Contact.SuperlevelSurface

/-!
# The disc with bands

The part of the glued surface where the profile is not negative is a compact connected oriented
surface with boundary.  The cut body maps onto it, the two middles of each band being the only
points that are identified, and a strip crosses each band from edge to edge.

## Main definitions

* `FarFloer.Contact.BandedDisc.IsBandedModel`: the data of the cut and of the strips.

## Main results

* `FarFloer.Contact.BandedDisc.exists_bandedDisc`: the model.
-/

open Set Function Filter Complex Metric
open scoped Topology ContDiff Manifold Real

noncomputable section

namespace FarFloer.Contact.BandedDisc

/-- The rectangle of a strip. -/
def stripBox : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Ioo (-2) 2

/-- The map `Q` cuts the bordered surface `X` along the middles of the strips `S i` into a closed
disc with sides `side e`, and the strips are embedded with inverse `G i` on the open sets `U i`. -/
structure IsBandedModel {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    {d : ℕ} (e : Fin d × Bool → Fin (2 * d)) (Q : ℂ → X) (S : Fin d → ℝ × ℝ → X)
    (G : Fin d → X → ℝ × ℝ) : Prop where
  /-- The map is continuous. -/
  continuousOn : ContinuousOn Q (closedBall 0 1)
  /-- It is onto. -/
  image_eq : Q '' closedBall 0 1 = univ
  /-- Both sides go to the middle of the strip. -/
  apply_side : ∀ i b, ∀ s ∈ Icc (-1 : ℝ) 1, Q (side e (i, b) s) = S i ((s + 1) / 2, 0)
  /-- Nothing else is identified. -/
  eq_or_of_apply_eq : ∀ {x y}, x ∈ closedBall (0 : ℂ) 1 → y ∈ closedBall (0 : ℂ) 1 → Q x = Q y →
    x = y ∨ ∃ i b, ∃ s ∈ Icc (-1 : ℝ) 1, x = side e (i, b) s ∧ y = side e (i, !b) s
  /-- The boundary is the circle off the open sides. -/
  mem_boundary_iff : ∀ {x}, x ∈ closedBall (0 : ℂ) 1 →
    (Q x ∈ (𝓡∂ 2).boundary X ↔ ‖x‖ = 1 ∧ ∀ p, x ∉ side e p '' Ioo (-1) 1)
  /-- The strips are smooth. -/
  contMDiffOn_strip : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (S i) stripBox
  /-- Their images are open. -/
  isOpen_image : ∀ i, IsOpen (S i '' stripBox)
  /-- They have smooth inverses. -/
  contMDiffOn_inv : ∀ i, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ (G i) (S i '' stripBox)
  /-- The inverses invert them. -/
  inv_apply : ∀ i, ∀ p ∈ stripBox, G i (S i p) = p
  /-- They are disjoint. -/
  disjoint_image : Pairwise fun i j => Disjoint (S i '' stripBox) (S j '' stripBox)
  /-- Exactly their two ends are in the boundary. -/
  strip_mem_boundary_iff : ∀ i, ∀ p ∈ stripBox,
    (S i p ∈ (𝓡∂ 2).boundary X ↔ p.1 = 0 ∨ p.1 = 1)

/-- A map on the image of a compact set is continuous if its composition with the map is. -/
theorem continuousOn_image_of_comp {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [T2Space B] [TopologicalSpace C] {K : Set A} {f : A → B} {g : B → C} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hg : ContinuousOn (g ∘ f) K) : ContinuousOn g (f '' K) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  obtain ⟨u, hu, he⟩ := continuousOn_iff_isClosed.1 hg t ht
  refine ⟨f '' (u ∩ K), ((hK.inter_left hu).image_of_continuousOn
    (hf.mono inter_subset_right)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, a, ha, rfl⟩
    exact ⟨⟨a, (he.le ⟨hy, ha⟩ :), rfl⟩, mem_image_of_mem f ha⟩
  · rintro ⟨⟨a, ha, rfl⟩, -⟩
    exact ⟨(he.ge ha).1, mem_image_of_mem f ha.2⟩

/-- The coordinates of an open injective chart are smooth on its image. -/
theorem contMDiffOn_invFunOn {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y] {b : ℂ → Y} {s : Set ℂ}
    (hs : IsOpen s) (hb : ∀ z ∈ s, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ b z) (hinj : InjOn b s) :
    IsOpen (b '' s) ∧ ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (invFunOn b s) (b '' s) := by
  have key : ∀ z ∈ s, ∀ hz : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ b z,
      ∀ᶠ y in 𝓝 (b z), y ∈ b '' s ∧ invFunOn b s y = hz.localInverse y := by
    intro z hzs hz
    have h1 : hz.localInverse (b z) = z := hz.localInverse_left_inv hz.localInverse_mem_target
    have h2 : ∀ᶠ y in 𝓝 (b z), hz.localInverse y ∈ s :=
      hz.localInverse_contMDiffAt.continuousAt.eventually (by rw [h1]; exact hs.mem_nhds hzs)
    filter_upwards [h2, hz.localInverse.open_source.mem_nhds hz.localInverse_mem_source]
      with y hy hy'
    have h3 : b (hz.localInverse y) = y := hz.localInverse_right_inv hy'
    have h4 : y ∈ b '' s := ⟨_, hy, h3⟩
    exact ⟨h4, hinj (invFunOn_mem h4) hy ((invFunOn_eq h4).trans h3.symm)⟩
  refine ⟨isOpen_iff_mem_nhds.2 ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    filter_upwards [key z hz (hb z hz)] with y hy using hy.1
  · rintro _ ⟨z, hz, rfl⟩
    refine ((hb z hz).localInverse_contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [key z hz (hb z hz)] with y hy using hy.2

/-- **The disc with bands**: for every pairing of the ends there is a compact connected oriented
bordered surface with a cut and strips. -/
theorem exists_bandedDisc {d : ℕ} (e : Fin d × Bool → Fin (2 * d)) (he : Injective e) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 2) X)
      (_ : IsManifold (𝓡∂ 2) ∞ X) (_ : CompactSpace X) (_ : T2Space X) (_ : ConnectedSpace X)
      (_ : Manifold.Orientation (𝓡∂ 2) X) (Q : ℂ → X) (S : Fin d → ℝ × ℝ → X)
      (G : Fin d → X → ℝ × ℝ), IsBandedModel e Q S G := by
  classical
  have heb : Bijective e := (Fintype.bijective_iff_injective_and_card e).2 ⟨he, by simp [mul_comm]⟩
  obtain ⟨Y, _, _, _, _, oY, H, c, b, hH, hc, hb, hcinj, hbinj, hcb, hcov, hHc, hHb⟩ :=
    exists_bandedPlane e he
  have hc5 : IsOpen {ζ : ℂ | normSq ζ < 5} := isOpen_lt continuous_normSq continuous_const
  have hbi : ∀ i, InjOn (b i) (band d) := fun i z hz w hw h => (hbinj i i z hz w hw h).2
  -- the zeros are regular
  have hreg : ∀ y, H y = 0 → Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) H y) := by
    intro y hy
    have key : ∀ (φ : ℂ → Y) (f : ℂ → ℝ) (z : ℂ), φ z = y →
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ φ z → (∀ᶠ w in 𝓝 z, H (φ w) = f w) →
        fderiv ℝ f z ≠ 0 → Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) H y) := by
      intro φ f z hz hφ hev hne
      have h1 := mfderiv_comp z (g := H) (f := φ) ((hH _).mdifferentiableAt (by simp))
        (hφ.contMDiffAt.mdifferentiableAt (by simp))
      rw [Filter.EventuallyEq.mfderiv_eq (f₁ := H ∘ φ) (f := f) hev, mfderiv_eq_fderiv, hz] at h1
      let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
        (show EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ) H y).toLinearMap
      refine LinearMap.surjective_of_ne_zero (f := T) fun h0 => hne ?_
      rw [h1]
      exact ContinuousLinearMap.ext fun v => LinearMap.congr_fun h0 _
    rcases hcov y with ⟨ζ, hζ, rfl⟩ | ⟨i, z, hz, rfl⟩
    · rw [hHc ζ hζ] at hy
      refine key c (profile d) ζ rfl (hc ζ hζ) ?_ fun h => ?_
      · filter_upwards [hc5.mem_nhds hζ] with w hw using hHc w hw
      · have := (exists_deriv_profile_neg hζ hy).2
        simp [h] at this
    · rw [hHb i z hz] at hy
      refine key (b i) (bandProfile d) z rfl (hb i z hz) ?_
        (fderiv_bandProfile_ne_zero (Fin.pos i) hz.2 hy)
      filter_upwards [(isOpen_band d).mem_nhds hz] with w hw using hHb i w hw
  obtain ⟨_, _, hval, -, hbd, ⟨oX⟩, hfac⟩ := exists_superlevelSurface oY hH hreg
  -- the map of the cut body
  let IsMid : ℂ → (Fin d × Bool) → ℂ → Prop := fun ζ p z =>
    z.im = 0 ∧ |z.re| < π / (2 * d) ∧ endMap d (e p) z = ζ
  let Ψ : ℂ → Y := fun ζ => if normSq ζ < 5 then c ζ else
    if h : ∃ p z, IsMid ζ p z then b h.choose.1 (sideSign h.choose.2 * h.choose_spec.choose)
    else c 0
  have hmidz : ∀ (p : Fin d × Bool) (z : ℂ), z.im = 0 → |z.re| < π / (2 * d) →
      (sideSign p.2 : ℂ) * z ∈ band d ∧ bandProfile d ((sideSign p.2 : ℂ) * z) = bandProfile d z :=
    by
    intro p z h1 h2
    have hm : z ∈ band d := ⟨h2, by simp [h1]⟩
    rcases Bool.eq_false_or_eq_true p.2 with hp | hp <;> simp only [hp, sideSign, if_true,
      Bool.false_eq_true, if_false, ofReal_one, one_mul, ofReal_neg, neg_mul]
    exacts [⟨hm, trivial⟩, ⟨neg_mem_band hm, bandProfile_neg d z⟩]
  have hΨend : ∀ (p : Fin d × Bool) (z : ℂ), |z.re| < π / (2 * d) → z.im ∈ Ico (0 : ℝ) 1 →
      Ψ (endMap d (e p) z) = b p.1 ((sideSign p.2 : ℂ) * z) := by
    intro p z hre him
    have hd := Fin.pos p.1
    rcases him.1.lt_or_eq with h0 | h0
    · have hm : z ∈ band d := ⟨hre, abs_lt.2 ⟨by linarith [h0], him.2⟩⟩
      have h5 : normSq (endMap d (e p) z) < 5 := by
        rw [normSq_endMap (by linarith [him.2])]; linarith
      rw [show Ψ (endMap d (e p) z) = c (endMap d (e p) z) from if_pos h5]
      obtain ⟨i, bb⟩ := p
      cases bb
      · refine (hcb _ h5 i _ (by simpa [sideSign] using neg_mem_band hm)).2 ⟨?_, ?_⟩
        · simp [sideSign, h0.ne']
        · simp [sideSign, gluePoint, h0.le.not_gt]
      · refine (hcb _ h5 i _ (by simpa [sideSign] using hm)).2 ⟨?_, ?_⟩
        · simp [sideSign, h0.ne']
        · simp [sideSign, gluePoint, h0]
    · have h5 : ¬ normSq (endMap d (e p) z) < 5 := by
        rw [normSq_endMap (by linarith [him.2]), ← h0, sub_zero]
        exact lt_irrefl _
      have hex : ∃ q w, IsMid (endMap d (e p) z) q w := ⟨p, z, h0.symm, hre, rfl⟩
      rw [show Ψ (endMap d (e p) z) = _ from (if_neg h5).trans (dif_pos hex)]
      obtain ⟨hw1, hw2, hw3⟩ := hex.choose_spec.choose_spec
      obtain ⟨hq, hw⟩ := endMap_eq_endMap hd (e _).2 (e p).2 (by rw [hw1]; norm_num)
        (by rw [← h0]; norm_num) hw2 hre hw3
      have hp : hex.choose = p := he (Fin.ext hq)
      exact congrArg₂ (fun (q : Fin d × Bool) (u : ℂ) => b q.1 ((sideSign q.2 : ℂ) * u)) hp hw
  -- the cut body near the circle is in the ends
  have hend : ∀ ζ ∈ cutBody d, 9 / 2 ≤ normSq ζ → ∃ p : Fin d × Bool, ∃ z : ℂ,
      |z.re| < π / (2 * d) ∧ z.im = 5 - normSq ζ ∧ endMap d (e p) z = ζ := by
    intro ζ hζ h9
    have hden : denom ζ = normSq ζ := denom_of_four_le (by linarith)
    have hlow : -(1 / 8 : ℝ) ≤ lobes d ζ / normSq ζ ^ d := by
      have h0 := hζ.2
      rw [profile, hden] at h0
      nlinarith [hζ.1]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · norm_num [lobes] at hlow
    have hq : (0 : ℝ) < normSq ζ ^ d := pow_pos (by linarith) d
    have hslit : ζ ^ (2 * d) ∈ slitPlane := by
      rw [mem_slitPlane_iff]
      by_contra! hn
      have h2 : (ζ ^ (2 * d)).re = -normSq ζ ^ d := by
        have h3 : normSq (ζ ^ (2 * d)) = (normSq ζ ^ d) ^ 2 := by
          rw [map_pow, ← pow_mul, mul_comm 2 d]
        rw [normSq_apply, hn.2] at h3
        nlinarith [hn.1]
      rw [lobes, if_neg hd.ne', sub_zero, h2, neg_div, div_self hq.ne'] at hlow
      norm_num at hlow
    obtain ⟨j, hj, z, hre, him, hz⟩ := exists_endMap_eq hd hslit
    obtain ⟨p, hp⟩ := heb.2 ⟨j, hj⟩
    exact ⟨p, z, hre, him, by rw [hp]; exact hz⟩
  have hHΨ : ∀ ζ ∈ cutBody d, H (Ψ ζ) = profile d ζ := by
    intro ζ hζ
    rcases hζ.1.lt_or_eq with h5 | h5
    · rw [show Ψ ζ = c ζ from if_pos h5, hHc ζ h5]
    · obtain ⟨p, z, hre, him, hz⟩ := hend ζ hζ (by linarith)
      have him0 : z.im = 0 := by rw [him, h5, sub_self]
      rw [← hz, hΨend p z hre (by rw [him0]; norm_num), hHb _ _ (hmidz p z him0 hre).1,
        (hmidz p z him0 hre).2, profile_endMap (Fin.pos p.1) (by rw [him0]; norm_num)]
  -- continuity
  have hΨc : ContinuousOn Ψ (cutBody d) := by
    let R : Set ℂ := {z | z.re ∈ Icc (-(π / (2 * d))) (π / (2 * d)) ∧ z.im ∈ Icc (0 : ℝ) (1 / 2) ∧
      0 ≤ bandProfile d z}
    have hR : IsCompact R := by
      refine (IsCompact.reProdIm (isCompact_Icc (a := -(π / (2 * (d : ℝ)))) (b := π / (2 * d)))
        (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 2))).of_isClosed_subset
        ((isClosed_Icc.preimage continuous_re).inter ((isClosed_Icc.preimage continuous_im).inter
          (isClosed_le continuous_const (contDiff_bandProfile d).continuous))) ?_
      exact fun z hz => mem_reProdIm.2 ⟨hz.1, hz.2.1⟩
    have hRlt : ∀ p : Fin d × Bool, ∀ z ∈ R, |z.re| < π / (2 * d) ∧ |z.im| < 1 := fun p z hz => by
      have him : |z.im| < 1 := abs_lt.2 ⟨by linarith [hz.2.1.1], by linarith [hz.2.1.2]⟩
      have hd := Fin.pos p.1
      exact ⟨((nonneg_bandProfile_iff hd (abs_le.2 hz.1) him).1 hz.2.2).trans_lt
        (halfWidth_lt hd him), him⟩
    let A : Option (Fin d × Bool) → Set ℂ := fun o => o.elim (cutBody d ∩ {ζ | normSq ζ ≤ 9 / 2})
      fun p => endMap d (e p) '' R
    have hsub : cutBody d ⊆ ⋃ o, A o := fun ζ hζ => mem_iUnion.2 <| by
      rcases le_total (normSq ζ) (9 / 2) with h | h
      · exact ⟨none, hζ, h⟩
      · obtain ⟨p, z, hre, him, hz⟩ := hend ζ hζ h
        refine ⟨some p, z, ⟨abs_le.1 hre.le, ⟨by linarith [hζ.1], by linarith⟩, ?_⟩, hz⟩
        rw [← profile_endMap (Fin.pos p.1) (j := e p) (by linarith), hz]
        exact hζ.2
    have hend_c : ∀ p, ContinuousOn (endMap d (e p)) R := fun p z hz =>
      (contDiffAt_endMap (by linarith [hz.2.1.2])).continuousAt.continuousWithinAt
    refine ContinuousOn.mono ((locallyFinite_of_finite A).continuousOn_iUnion ?_ ?_) hsub
    · rintro (_ | p)
      · exact (isCompact_cutBody d).isClosed.inter (isClosed_le continuous_normSq continuous_const)
      · exact (hR.image_of_continuousOn (hend_c p)).isClosed
    · rintro (_ | p)
      · refine ContinuousOn.congr (f := c) (fun ζ hζ => ?_) fun ζ hζ => if_pos ?_
        · exact
            (hc ζ (lt_of_le_of_lt hζ.2 (by norm_num))).contMDiffAt.continuousAt.continuousWithinAt
        · exact lt_of_le_of_lt hζ.2 (by norm_num)
      · refine continuousOn_image_of_comp hR (hend_c p) ?_
        refine ContinuousOn.congr (f := fun z => b p.1 ((sideSign p.2 : ℂ) * z)) ?_ fun z hz =>
          hΨend p z (hRlt p z hz).1 ⟨hz.2.1.1, by linarith [hz.2.1.2]⟩
        intro z hz
        have hm : (sideSign p.2 : ℂ) * z ∈ band d := by
          rcases Bool.eq_false_or_eq_true p.2 with hp | hp
          · have h1 : z ∈ band d := hRlt p z hz
            simpa [hp, sideSign] using h1
          · have h1 : z ∈ band d := hRlt p z hz
            simpa [hp, sideSign] using neg_mem_band h1
        exact ((hb _ _ hm).contMDiffAt.continuousAt.comp
          (f := fun z => (sideSign p.2 : ℂ) * z) (continuous_const.mul continuous_id).continuousAt
          ).continuousWithinAt
  -- the cut
  obtain ⟨Q₀, hQc, hQinj, hQim, hQn, hQside⟩ := exists_discMap d
  have hQmem : ∀ w ∈ closedBall (0 : ℂ) 1, Q₀ w ∈ cutBody d :=
    fun w hw => hQim.le (mem_image_of_mem Q₀ hw)
  have hmem : ∀ w ∈ closedBall (0 : ℂ) 1, Ψ (Q₀ w) ∈ {y | 0 ≤ H y} := fun w hw => by
    show 0 ≤ H _
    rw [hHΨ _ (hQmem w hw)]
    exact (hQmem w hw).2
  have h0b : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  let Q : ℂ → {y | 0 ≤ H y} := fun w =>
    if h : w ∈ closedBall (0 : ℂ) 1 then ⟨_, hmem w h⟩ else ⟨_, hmem 0 h0b⟩
  have hQ : ∀ w ∈ closedBall (0 : ℂ) 1, (Q w : Y) = Ψ (Q₀ w) :=
    fun w hw => by simp only [Q, dif_pos hw]
  have hQcont : ContinuousOn Q (closedBall 0 1) := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact (hΨc.comp hQc hQmem).congr fun w hw => hQ w hw
  have hQsurj : Q '' closedBall 0 1 = univ := eq_univ_of_forall fun y => by
    suffices ∃ ζ ∈ cutBody d, Ψ ζ = (y : Y) by
      obtain ⟨ζ, hζ, hy⟩ := this
      obtain ⟨w, hw, rfl⟩ := hQim.ge hζ
      exact ⟨w, hw, Subtype.ext ((hQ w hw).trans hy)⟩
    have hdisc : ∀ ζ, normSq ζ < 5 → c ζ = y → ∃ ζ ∈ cutBody d, Ψ ζ = (y : Y) := fun ζ h5 hy =>
      ⟨ζ, ⟨h5.le, by rw [← hHc ζ h5, hy]; exact y.2⟩, (if_pos h5 : Ψ ζ = c ζ).trans hy⟩
    rcases hcov y with ⟨ζ, h5, hy⟩ | ⟨i, z, hz, hy⟩
    · exact hdisc ζ h5 hy
    · by_cases h0 : z.im = 0
      · have hzero : z.im < 5 := by rw [h0]; norm_num
        refine ⟨endMap d (e (i, true)) z, ⟨(normSq_endMap hzero).le.trans (by rw [h0]; norm_num),
          ?_⟩, ?_⟩
        · rw [profile_endMap (Fin.pos i) (by rw [h0]; norm_num), ← hHb i z hz, hy]
          exact y.2
        · rw [hΨend (i, true) z hz.1 (by rw [h0]; norm_num), ← hy]
          simp [sideSign]
      · have h5 := normSq_gluePoint_lt e i hz h0
        exact hdisc _ h5 (((hcb _ h5 i z hz).2 ⟨h0, rfl⟩).trans hy)
  -- the sides
  have hQ₀side : ∀ p, ∀ s ∈ Icc (-1 : ℝ) 1, Q₀ (side e p s) = √5 • side e p s := fun p s hs =>
    hQside _ (norm_side p s) (lobes_side_nonneg p hs)
  have hΨside : ∀ p, ∀ s ∈ Icc (-1 : ℝ) 1,
      Ψ (√5 • side e p s) = b p.1 ((s * (π / (4 * d)) : ℝ) : ℂ) := fun p s hs => by
    rw [sqrt_smul_side, hΨend p _ (by rw [ofReal_re]; exact abs_sideSign_mul_lt p hs)
      (by rw [ofReal_im]; norm_num), ← ofReal_mul, mul_assoc (sideSign p.2), ← mul_assoc
      (sideSign p.2) (sideSign p.2), sideSign_mul_self, one_mul]
  have hsmem : ∀ p s, side e p s ∈ closedBall (0 : ℂ) 1 := fun p s =>
    mem_closedBall_zero_iff.2 (norm_side p s).le
  have hQ5 : ∀ w ∈ closedBall (0 : ℂ) 1, normSq (Q₀ w) = 5 → ∃ p, ∃ s ∈ Icc (-1 : ℝ) 1,
      w = side e p s := by
    intro w hw h5
    have hl : 0 ≤ lobes d (Q₀ w) := by
      by_contra! hl
      have h0 := (hQmem w hw).2
      rw [profile, h5, sub_self, zero_pow two_ne_zero, zero_div, add_zero] at h0
      exact absurd h0 (div_neg_of_neg_of_pos hl (pow_pos (denom_pos _) d)).not_ge
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · norm_num [lobes] at hl
    obtain ⟨p, s, hs, hζ⟩ := exists_side_eq heb hd h5 hl
    exact ⟨p, s, hs, hQinj hw (hsmem p s) (hζ.trans (hQ₀side p s hs).symm)⟩
  have h5side : ∀ p, ∀ s ∈ Icc (-1 : ℝ) 1, normSq (Q₀ (side e p s)) = 5 := fun p s hs => by
    rw [hQ₀side p s hs, normSq_real_smul, normSq_eq_norm_sq, norm_side,
      Real.sq_sqrt (by norm_num)]
    norm_num
  -- the strips
  let S : Fin d → ℝ × ℝ → {y | 0 ≤ H y} := fun i p =>
    if h : 0 ≤ H (b i (stripCoord d p)) then ⟨_, h⟩ else Q 0
  have hS : ∀ i, ∀ p ∈ stripBox, (S i p : Y) = b i (stripCoord d p) := fun i p hp => by
    obtain ⟨hm, -, h0, -⟩ := stripCoord_mem (Fin.pos i) hp.1 (abs_lt.2 hp.2)
    simp only [S, dif_pos (show 0 ≤ H (b i (stripCoord d p)) by rw [hHb i _ hm]; exact h0)]
  let G : Fin d → {y | 0 ≤ H y} → ℝ × ℝ := fun i y => stripInv d (invFunOn (b i) (band d) y)
  have himage : ∀ i, S i '' stripBox =
      Subtype.val ⁻¹' (b i '' (band d ∩ {z | |z.im| < 1 / 2})) := fun i => by
    have hd := Fin.pos i
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨hm, him, -, -⟩ := stripCoord_mem hd hp.1 (abs_lt.2 hp.2)
      exact ⟨_, ⟨hm, him⟩, (hS i p hp).symm⟩
    · rintro ⟨z, ⟨hm, him⟩, hy⟩
      obtain ⟨h1, h2, h3⟩ := stripInv_mem hd hm.1.le him (by
        rw [← hHb i z hm, hy]; exact y.2)
      exact ⟨_, ⟨h1, abs_lt.1 h2⟩, Subtype.ext ((hS i _ ⟨h1, abs_lt.1 h2⟩).trans (h3.symm ▸ hy))⟩
  have hopen : IsOpen (band d ∩ {z | |z.im| < 1 / 2}) :=
    (isOpen_band d).inter (isOpen_lt continuous_im.abs continuous_const)
  have : ConnectedSpace {y | 0 ≤ H y} := connectedSpace_iff_univ.2 <| by
    rw [← hQsurj]
    exact ((convex_closedBall (0 : ℂ) 1).isConnected (nonempty_closedBall.2 zero_le_one)).image Q
      hQcont
  refine ⟨{y | 0 ≤ H y}, inferInstance, inferInstance, inferInstance,
    isCompact_univ_iff.1 (hQsurj ▸ (isCompact_closedBall 0 1).image_of_continuousOn hQcont),
    inferInstance, this, oX, Q, S, G, ⟨hQcont, hQsurj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i bb s hs
    have hp : ((s + 1) / 2, (0 : ℝ)) ∈ stripBox :=
      ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by norm_num⟩
    refine Subtype.ext ?_
    rw [hQ _ (hsmem _ _), hQ₀side _ _ hs, hΨside _ _ hs, hS i _ hp]
    refine congrArg (b i) (Complex.ext ?_ ?_)
    · simp only [ofReal_re, stripCoord]
      rw [zero_div, halfWidth_zero]
      ring
    · rw [ofReal_im]
      simp [stripCoord]
  · intro x y hx hy hxy
    have hΨ : Ψ (Q₀ x) = Ψ (Q₀ y) := by rw [← hQ x hx, ← hQ y hy, hxy]
    have hmixed : ∀ {u v : ℂ}, u ∈ closedBall (0 : ℂ) 1 → v ∈ closedBall (0 : ℂ) 1 →
        normSq (Q₀ u) < 5 → normSq (Q₀ v) = 5 → Ψ (Q₀ u) ≠ Ψ (Q₀ v) := by
      intro u v hu hv hu5 hv5 huv
      obtain ⟨p, s, hs, rfl⟩ := hQ5 v hv hv5
      rw [hQ₀side p s hs, hΨside p s hs, show Ψ (Q₀ u) = c (Q₀ u) from if_pos hu5] at huv
      have hm : ((s * (π / (4 * d)) : ℝ) : ℂ) ∈ band d := by
        refine ⟨?_, by rw [ofReal_im]; norm_num⟩
        rw [ofReal_re]
        simpa [abs_mul, abs_sideSign] using abs_sideSign_mul_lt p hs
      exact ((hcb _ hu5 p.1 _ hm).1 huv).1 (ofReal_im _)
    rcases (hQmem x hx).1.lt_or_eq with hx5 | hx5 <;> rcases (hQmem y hy).1.lt_or_eq with hy5 | hy5
    · rw [show Ψ (Q₀ x) = c (Q₀ x) from if_pos hx5, show Ψ (Q₀ y) = c (Q₀ y) from if_pos hy5] at hΨ
      exact Or.inl (hQinj hx hy (hcinj hx5 hy5 hΨ))
    · exact absurd hΨ (hmixed hx hy hx5 hy5)
    · exact absurd hΨ.symm (hmixed hy hx hy5 hx5)
    · obtain ⟨⟨i, bx⟩, s, hs, rfl⟩ := hQ5 x hx hx5
      obtain ⟨⟨j, by'⟩, t, ht, rfl⟩ := hQ5 y hy hy5
      rw [hQ₀side _ _ hs, hΨside _ _ hs, hQ₀side _ _ ht, hΨside _ _ ht] at hΨ
      have hm : ∀ (k : Fin d) {r : ℝ}, r ∈ Icc (-1 : ℝ) 1 →
          ((r * (π / (4 * d)) : ℝ) : ℂ) ∈ band d := fun k r hr => by
        refine ⟨?_, by rw [ofReal_im]; norm_num⟩
        rw [ofReal_re]
        simpa [abs_mul, abs_sideSign] using abs_sideSign_mul_lt (k, true) hr
      obtain ⟨hij, hst⟩ := hbinj i j _ (hm i hs) _ (hm j ht) hΨ
      obtain rfl := hij
      have hd : (0 : ℝ) < d := by exact_mod_cast Fin.pos i
      rw [ofReal_inj, mul_left_inj' (by positivity)] at hst
      subst hst
      rcases eq_or_ne bx by' with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr ⟨i, bx, s, hs, rfl, by rw [Bool.eq_not_of_ne hne.symm]⟩
  · intro x hx
    rw [hbd, mem_ofPred_eq, hQ x hx, hHΨ _ (hQmem x hx)]
    constructor
    · intro h0
      refine ⟨(hQn x hx).2 (le_antisymm ((rayProfile_le d _).trans h0.le)
        (nonneg_rayProfile_iff.2 h0.ge)), ?_⟩
      rintro p ⟨s, hs, rfl⟩
      rw [hQ₀side p s (Ioo_subset_Icc_self hs), profile_side] at h0
      refine absurd h0 (Real.cos_pos_of_mem_Ioo ?_).ne'
      have h1 : |sideSign p.2 * (s * (π / 2))| < π / 2 := by
        rw [abs_mul, abs_sideSign, one_mul, abs_mul, abs_of_pos Real.pi_div_two_pos]
        exact mul_lt_of_lt_one_left Real.pi_div_two_pos (abs_lt.2 hs)
      exact abs_lt.1 h1
    · rintro ⟨hn, hoff⟩
      rcases (rayProfile_eq_zero_iff (hQmem x hx).1).1 ((hQn x hx).1 hn) with ⟨h5, -⟩ | ⟨-, h0⟩
      · obtain ⟨p, s, hs, rfl⟩ := hQ5 x hx h5
        rw [hQ₀side p s hs, profile_side]
        have hcases : s = -1 ∨ s = 1 := by
          by_contra! hne
          exact hoff p ⟨s, ⟨lt_of_le_of_ne hs.1 hne.1.symm, lt_of_le_of_ne hs.2 hne.2⟩, rfl⟩
        rcases Bool.eq_false_or_eq_true p.2 with hp | hp <;> rcases hcases with rfl | rfl <;>
          simp [hp, sideSign]
      · exact h0
  · intro i
    refine hfac ?_
    refine ContMDiffOn.congr (f := fun p => b i (stripCoord d p)) (fun p hp => ?_) (hS i)
    obtain ⟨hm, -, -, -⟩ := stripCoord_mem (Fin.pos i) hp.1 (abs_lt.2 hp.2)
    exact ((hb i _ hm).contMDiffAt.comp p (contDiffAt_stripCoord d
      (by linarith [abs_lt.2 hp.2])).contMDiffAt).contMDiffWithinAt
  · intro i
    rw [himage i]
    exact ((contMDiffOn_invFunOn hopen (fun z hz => hb i z hz.1)
      ((hbi i).mono inter_subset_left)).1).preimage continuous_subtype_val
  · intro i
    rw [himage i]
    rintro y ⟨z, hz, hy⟩
    have h1 := (contMDiffOn_invFunOn (isOpen_band d) (hb i) (hbi i)).2.contMDiffAt
      ((contMDiffOn_invFunOn (isOpen_band d) (hb i) (hbi i)).1.mem_nhds ⟨z, hz.1, hy⟩)
    have h2 : invFunOn (b i) (band d) (y : Y) = z := by
      rw [← hy]; exact (hbi i).leftInvOn_invFunOn hz.1
    exact ((contDiffAt_stripInv (Fin.pos i)
      (by rw [comp_apply, h2]; exact hz.1.2)).contMDiffAt.comp y
      (h1.comp y (hval y))).contMDiffWithinAt
  · intro i p hp
    show stripInv d (invFunOn (b i) (band d) (S i p : Y)) = p
    rw [hS i p hp, (hbi i).leftInvOn_invFunOn (stripCoord_mem (Fin.pos i) hp.1 (abs_lt.2 hp.2)).1,
      stripInv_stripCoord (Fin.pos i)]
  · intro i j hij
    rw [himage i, himage j]
    refine Disjoint.preimage _ (disjoint_left.2 ?_)
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    exact hij (hbinj j i w hw.1 z hz.1 hwz).1.symm
  · intro i p hp
    obtain ⟨hm, -, -, h0⟩ := stripCoord_mem (Fin.pos i) hp.1 (abs_lt.2 hp.2)
    rw [hbd, mem_ofPred_eq, hS i p hp, hHb i _ hm, h0]

end FarFloer.Contact.BandedDisc
