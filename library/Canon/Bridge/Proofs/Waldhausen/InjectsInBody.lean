/-
A layer without a pair of disjoint compressing discs injects its first boundary.
-/
import Canon.Bridge.Proofs.Waldhausen.InnermostFilling
import Canon.Bridge.Proofs.Waldhausen.Layer
import Canon.Bridge.Proofs.Waldhausen.LayerMoves
import Canon.Bridge.Proofs.Waldhausen.LevelDiscs
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.MeridianChart

/-!
# The first boundary of a layer without a pair

Let a layer have compressing discs on both sides of its surface but no disjoint pair on opposite
sides.  A compressing disc of the first boundary in the layer meets the surface; near the meeting
set some essential loop is null in the lower part or some in the upper part.  For two disjoint
parallel copies of the disc moved together the kind is therefore one and the same at all times.
Squeezing a disc of either part into a ball off the copies gives a motion after which they miss
its rim, so the kind is that of the other part, which is absurd.

## Main results

* `WaldhausenSphere.hasPair_of_discs`: disjoint singular discs give a pair.
* `WaldhausenSphere.not_forall_hasLoopNear`: without a pair, two disjoint compact sets moved off
  compressing bands of the two sides cannot at all times have loops of one of the kinds near them.
* `WaldhausenSphere.injectsIn_body`: the first boundary injects in the layer.
-/

open Set Metric Filter Function Topology Canon
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N]

/-- Every open set about `X` has a loop of `S` bounding a disc in `A` and none in `S`. -/
def HasLoopNear (A S X : Set N) : Prop :=
  ∀ W, IsOpen W → X ⊆ W → ¬ Fillable A S (S ∩ W)

/-- A family of moving pairs of disjoint compact sets, each near which there is a loop of one of
two exclusive kinds, has one kind at all times. -/
private theorem hasLoopNear_zero [T2Space N] {A B S Q : Set N} (hS : IsClosed S)
    (hexcl : ∀ X Y : Set N, IsCompact X → IsCompact Y → Disjoint X Y →
      HasLoopNear A S X → ¬ HasLoopNear B S Y)
    {K K' : Set N} (hK : IsCompact K) (hK' : IsCompact K') (hKK' : Disjoint K K') (Φ : C(I × N, N))
    (hinj : ∀ t, Injective fun x => Φ (t, x))
    (hkind : ∀ t, (HasLoopNear A S ((fun x => Φ (t, x)) '' K ∩ S) ∨
        HasLoopNear B S ((fun x => Φ (t, x)) '' K ∩ S)) ∧
      (HasLoopNear A S ((fun x => Φ (t, x)) '' K' ∩ S) ∨
        HasLoopNear B S ((fun x => Φ (t, x)) '' K' ∩ S)))
    (hQ : ∀ x ∈ K, Φ (1, x) ∉ Q) (hQB : ∀ X, IsCompact X → Disjoint X Q → ¬ HasLoopNear B S X) :
    HasLoopNear A S ((fun x => Φ (0, x)) '' K ∩ S) := by
  set X : I → Set N := fun t => (fun x => Φ (t, x)) '' K ∩ S
  set X' : I → Set N := fun t => (fun x => Φ (t, x)) '' K' ∩ S
  have hX : ∀ t, IsCompact (X t) ∧ IsCompact (X' t) ∧ Disjoint (X t) (X' t) := fun t =>
    ⟨((hK.image (Φ.continuous.comp (Continuous.prodMk_right t))).inter_right hS),
      ((hK'.image (Φ.continuous.comp (Continuous.prodMk_right t))).inter_right hS),
      ((disjoint_image_iff (hinj t)).2 hKK').mono inter_subset_left inter_subset_left⟩
  have hclosed : ∀ C : Set N, IsClosed {t | HasLoopNear C S (X t)} := fun C => by
    refine isOpen_compl_iff.1 (isOpen_iff_eventually.2 fun t ht => ?_)
    simp only [mem_compl_iff, mem_ofPred_eq, HasLoopNear, not_forall, not_not] at ht ⊢
    obtain ⟨W, hW, hXW, hfill⟩ := ht
    have hev := hK.eventually_forall_of_forall_eventually (x₀ := t)
      (P := fun t x => Φ (t, x) ∈ W ∪ Sᶜ) fun x hx => Φ.continuous.continuousAt.eventually_mem
        ((hW.union hS.isOpen_compl).mem_nhds ((em (Φ (t, x) ∈ S)).imp
          (fun h => hXW ⟨mem_image_of_mem _ hx, h⟩) id))
    filter_upwards [hev] with t' ht'
    refine ⟨W, hW, ?_, hfill⟩
    rintro _ ⟨⟨x, hx, rfl⟩, hxS⟩
    exact (ht' x hx).resolve_right fun h => h hxS
  have hnot : ∀ t, ¬ (HasLoopNear A S (X t) ∧ HasLoopNear B S (X t)) := fun t hboth => by
    rcases (hkind t).2 with h | h
    · exact hexcl _ _ (hX t).2.1 (hX t).1 (hX t).2.2.symm h hboth.2
    · exact hexcl _ _ (hX t).1 (hX t).2.1 (hX t).2.2 hboth.1 h
  have hend : ¬ HasLoopNear B S (X 1) :=
    hQB _ (hX 1).1 (disjoint_left.2 (by rintro _ ⟨⟨x, hx, rfl⟩, -⟩; exact hQ x hx))
  by_contra h0
  have hclopen : IsClopen {t | HasLoopNear A S (X t)} := by
    refine ⟨hclosed A, ?_⟩
    have heq : {t | HasLoopNear A S (X t)} = {t | HasLoopNear B S (X t)}ᶜ := by
      ext t
      exact ⟨fun h h' => hnot t ⟨h, h'⟩, fun h => (hkind t).1.resolve_right h⟩
    rw [heq]
    exact (hclosed B).isOpen_compl
  rcases isClopen_iff.1 hclopen with he | he
  · exact hend ((hkind 1).1.resolve_left fun h => (he.subset h).elim)
  · exact h0 (he.symm.subset (mem_univ (0 : I)))

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N] [CompactSpace N]
  [IsManifold (𝓡 3) ∞ N] {f₀ h f₂ : N → ℝ}

omit [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- The data of the lower part as one regular function. -/
private theorem lower_data (hl : IsLayer f₀ h f₂) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => -(f₀ x * h x)) ∧
      (∀ x, -(f₀ x * h x) = 0 →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => -(f₀ x * h x)) x ≠ 0) ∧
      (∀ x, h x = 0 → -(f₀ x * h x) = 0) ∧
      IsClosed {x | -(f₀ x * h x) = 0 ∧ h x ≠ 0} ∧
      ∀ x, 0 ≤ -(f₀ x * h x) ↔ x ∈ lower f₀ h := by
  refine ⟨(hl.contMDiff₀.mul hl.contMDiff).neg, mfderiv_neg_mul_ne_zero hl.contMDiff₀ hl.contMDiff
    hl.regular₀ hl.regular hl.pos_of_nonneg₀, fun x hx => by simp [hx], ?_,
    nonneg_neg_mul_iff hl.pos_of_nonneg₀⟩
  rw [show {x | -(f₀ x * h x) = 0 ∧ h x ≠ 0} = {x | f₀ x = 0} from ?_]
  · exact isClosed_eq hl.contMDiff₀.continuous continuous_const
  ext x
  exact ⟨fun hx => (mul_eq_zero.1 (neg_eq_zero.1 hx.1)).resolve_right hx.2,
    fun hx => ⟨by simp [show f₀ x = 0 from hx], (hl.pos_of_nonneg₀ x hx.ge).ne'⟩⟩

omit [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- The data of the upper part as one regular function. -/
private theorem upper_data (hl : IsLayer f₀ h f₂) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => -(h x * f₂ x)) ∧
      (∀ x, -(h x * f₂ x) = 0 →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => -(h x * f₂ x)) x ≠ 0) ∧
      (∀ x, h x = 0 → -(h x * f₂ x) = 0) ∧
      IsClosed {x | -(h x * f₂ x) = 0 ∧ h x ≠ 0} ∧
      ∀ x, 0 ≤ -(h x * f₂ x) ↔ x ∈ upper h f₂ := by
  refine ⟨(hl.contMDiff.mul hl.contMDiff₂).neg, mfderiv_neg_mul_ne_zero hl.contMDiff hl.contMDiff₂
    hl.regular hl.regular₂ hl.pos_of_nonneg, fun x hx => by simp [hx], ?_,
    nonneg_neg_mul_iff hl.pos_of_nonneg⟩
  rw [show {x | -(h x * f₂ x) = 0 ∧ h x ≠ 0} = {x | f₂ x = 0} from ?_]
  · exact isClosed_eq hl.contMDiff₂.continuous continuous_const
  ext x
  exact ⟨fun hx => (mul_eq_zero.1 (neg_eq_zero.1 hx.1)).resolve_left hx.2,
    fun (hx : f₂ x = 0) => ⟨by simp [hx], fun h' => (hl.pos_of_nonneg x h'.ge).ne' hx⟩⟩

/-- Singular discs of the lower and upper part with disjoint rims in the surface, neither rim
bounding a disc there, give a pair. -/
theorem hasPair_of_discs (hl : IsLayer f₀ h f₂) {F F' : ℂ → N}
    (hF : ContinuousOn F (closedBall 0 1)) (hFA : MapsTo F (closedBall 0 1) (lower f₀ h))
    (hFS : MapsTo F (sphere 0 1) {x | h x = 0})
    (hFess : ¬ ∃ G : ℂ → N, ContinuousOn G (closedBall 0 1) ∧
      MapsTo G (closedBall 0 1) {x | h x = 0} ∧ EqOn G F (sphere 0 1))
    (hF' : ContinuousOn F' (closedBall 0 1)) (hF'B : MapsTo F' (closedBall 0 1) (upper h f₂))
    (hF'S : MapsTo F' (sphere 0 1) {x | h x = 0})
    (hF'ess : ¬ ∃ G : ℂ → N, ContinuousOn G (closedBall 0 1) ∧
      MapsTo G (closedBall 0 1) {x | h x = 0} ∧ EqOn G F' (sphere 0 1))
    (hdisj : Disjoint (F '' sphere 0 1) (F' '' sphere 0 1)) : HasPair f₀ h f₂ := by
  have hc : ∀ {G : ℂ → N}, ContinuousOn G (closedBall 0 1) → IsClosed (G '' sphere 0 1) :=
    fun hG => ((isCompact_sphere 0 1).image_of_continuousOn
      (hG.mono sphere_subset_closedBall)).isClosed
  obtain ⟨hH, hreg, hsub, hclosed, hiff⟩ := lower_data hl
  obtain ⟨hH', hreg', hsub', hclosed', hiff'⟩ := upper_data hl
  obtain ⟨D⟩ := exists_levelDisc hH hreg hl.contMDiff.continuous hsub hclosed
    (hc hF').isOpen_compl hF (fun z hz => (hiff _).2 (hFA hz))
    (fun z hz => ⟨hFS hz, disjoint_left.1 hdisj (mem_image_of_mem F hz)⟩) hFess
  obtain ⟨a, ha, haA, haU⟩ := D.exists_band hH hreg hsub hclosed (hc hF').isOpen_compl
  obtain ⟨D'⟩ := exists_levelDisc hH' hreg' hl.contMDiff.continuous hsub' hclosed'
    a.isCompact_core.isClosed.isOpen_compl hF' (fun z hz => (hiff' _).2 (hF'B hz))
    (fun z hz => ⟨hF'S hz, fun hz' => haU hz' (mem_image_of_mem F' hz)⟩) hF'ess
  obtain ⟨b, hb, hbB, hbU⟩ := D'.exists_band hH' hreg' hsub' hclosed'
    a.isCompact_core.isClosed.isOpen_compl
  exact ⟨a, b, ha, hb, haA.mono fun x hx => (hiff x).1 hx, hbB.mono fun x hx => (hiff' x).1 hx,
    disjoint_left.2 fun x hxa hxb => hbU hxb hxa⟩

/-- A loop of each kind near disjoint compact sets gives a pair. -/
private theorem hasPair_of_hasLoopNear (hl : IsLayer f₀ h f₂) {X Y : Set N} (hX : IsCompact X)
    (hY : IsCompact Y) (hXY : Disjoint X Y) (hA : HasLoopNear (lower f₀ h) {x | h x = 0} X)
    (hB : HasLoopNear (upper h f₂) {x | h x = 0} Y) : HasPair f₀ h f₂ := by
  obtain ⟨U, V, hU, hV, hXU, hYV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact hX hY hXY
  have hA' := hA U hU hXU
  have hB' := hB V hV hYV
  simp only [Fillable, not_forall] at hA' hB'
  obtain ⟨F, hF, hFA, hFW, hFess⟩ := hA'
  obtain ⟨F', hF', hF'B, hF'W, hF'ess⟩ := hB'
  exact hasPair_of_discs hl hF hFA (fun z hz => (hFW hz).1) hFess hF' hF'B
    (fun z hz => (hF'W hz).1) hF'ess
    (hUV.mono (image_subset_iff.2 fun z hz => (hFW hz).2)
      (image_subset_iff.2 fun z hz => (hF'W hz).2))

omit [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- An essential band bounds no disc in the surface. -/
private theorem not_exists_disc_of_isEssential {a : Band h} (ha : a.IsEssential) :
    ¬ ∃ G : ℂ → N, ContinuousOn G (closedBall 0 1) ∧
      MapsTo G (closedBall 0 1) {x | h x = 0} ∧ EqOn G a.toFun (sphere 0 1) :=
  fun ⟨G, hG, hGS, hGa⟩ => ha ((nullhomotopic_iff_exists_disc (Z := {x | h x = 0}) a.loop).2
    ⟨G, hG, hGS, fun u => hGa (mem_sphere_zero_iff_norm.2 (Circle.norm_coe u))⟩)

/-- A disc of the layer with rim above the surface, bounding none in the lower part, has a loop of
one of the kinds near its meeting set with the surface. -/
private theorem hasLoopNear_or (hl : IsLayer f₀ h f₂) {g : ℂ → N}
    (hg : ContinuousOn g (closedBall 0 1)) (hgb : MapsTo g (closedBall 0 1) (body f₀ f₂))
    (hrim : ∀ z ∈ sphere 0 1, 0 < h (g z))
    (hno : ¬ ∃ G : ℂ → N, ContinuousOn G (closedBall 0 1) ∧
      MapsTo G (closedBall 0 1) (lower f₀ h) ∧ EqOn G g (sphere 0 1)) :
    HasLoopNear (lower f₀ h) {x | h x = 0} (g '' closedBall 0 1 ∩ {x | h x = 0}) ∨
      HasLoopNear (upper h f₂) {x | h x = 0} (g '' closedBall 0 1 ∩ {x | h x = 0}) := by
  by_contra hcon
  simp only [not_or, HasLoopNear, not_forall, not_not] at hcon
  obtain ⟨⟨W₁, hW₁, hXW₁, hfill₁⟩, W₂, hW₂, hXW₂, hfill₂⟩ := hcon
  have hh := hl.contMDiff.continuous
  set O : Set N := {x | f₀ x < 0 ∧ 0 < f₂ x}
  have hO : IsOpen O := (isOpen_lt hl.contMDiff₀.continuous continuous_const).inter
    (isOpen_lt continuous_const hl.contMDiff₂.continuous)
  have hS0 : ∀ x, h x = 0 → x ∈ O := fun x hx =>
    ⟨not_le.1 fun h0 => (hl.pos_of_nonneg₀ x h0).ne' hx, hl.pos_of_nonneg x hx.ge⟩
  obtain ⟨m₁, hm₁, hlow⟩ := hO.isClosed_compl.isCompact.exists_forall_le'
    hh.abs.continuousOn (a := 0) fun x (hx : x ∉ O) => abs_pos.2 fun h0 => hx (hS0 x h0)
  obtain ⟨m₂, hm₂, hlow₂⟩ := (isCompact_sphere (0 : ℂ) 1).exists_forall_le'
    (hh.comp_continuousOn (hg.mono sphere_subset_closedBall)) (a := 0) hrim
  obtain ⟨η, r, hη, hηm, hr, hr0, hrfix, hrη, hrpos, hrneg, hrsmall⟩ :=
    exists_collapse hl.contMDiff hl.regular (lt_min (half_pos hm₁) hm₂)
  have hηm₁ : 2 * η < m₁ := hηm.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hm₁))
  have hrO : ∀ x ∈ body f₀ f₂, r x ∈ body f₀ f₂ := fun x hx => by
    rcases le_total |h x| (2 * η) with h1 | h1
    · have h2 : r x ∈ O := by_contra fun hn => (hlow _ hn).not_gt ((hrsmall x h1).trans_lt hηm₁)
      exact ⟨h2.1.le, h2.2.le⟩
    · rwa [hrfix x h1]
  -- a band about the zeros that the collapse sends into both sets
  set f : ℂ → ℝ := fun z => h (g z)
  have hf : ContinuousOn f (closedBall 0 1) := hh.comp_continuousOn hg
  obtain ⟨η', hη', hη'η, hband⟩ : ∃ η' > (0 : ℝ), η' ≤ η ∧
      ∀ z ∈ closedBall 0 1, |f z| ≤ η' → r (g z) ∈ W₁ ∩ W₂ := by
    set C := {y ∈ g '' closedBall 0 1 | r y ∉ W₁ ∩ W₂}
    have hC : IsCompact C := ((isCompact_closedBall _ _).image_of_continuousOn hg).inter_right
      ((hW₁.inter hW₂).isClosed_compl.preimage hr)
    obtain ⟨m₃, hm₃, hle⟩ := hC.exists_forall_le' hh.abs.continuousOn (a := 0)
      fun y hy => abs_pos.2 fun h0 => hy.2 (by
        rw [hr0 y h0]
        exact ⟨hXW₁ ⟨hy.1, h0⟩, hXW₂ ⟨hy.1, h0⟩⟩)
    refine ⟨min η (m₃ / 2), by positivity, min_le_left _ _, fun z hz hzf => by_contra fun hn => ?_⟩
    have := hle _ ⟨mem_image_of_mem g hz, hn⟩
    have := hzf.trans (min_le_right _ _)
    linarith
  have hrge : ∀ z ∈ sphere (0 : ℂ) 1, 2 * η ≤ f z := fun z hz =>
    (hηm.trans (min_le_right _ _)).trans (hlow₂ z hz)
  have hsmall : ∀ y, |h y| ≤ η' → h (r y) = 0 := fun y hy => hrη y (hy.trans hη'η)
  obtain ⟨G, hG, hGA, hGg⟩ := exists_disc_of_fillable
    (A := lower f₀ h) (B := upper h f₂) (S := {x | h x = 0})
    (W := {x | h x = 0} ∩ (W₁ ∩ W₂))
    (fun x (hx : h x = 0) => ⟨(hS0 x hx).1.le, hx.ge⟩)
    (fun x (hx : h x = 0) => ⟨hx.le, (hS0 x hx).2.le⟩) inter_subset_left
    (hfill₁.anti (inter_subset_inter_right _ inter_subset_left))
    (hfill₂.anti (inter_subset_inter_right _ inter_subset_right))
    (g := r ∘ g) (hr.comp_continuousOn hg) hf hη'
    (fun z hz => by linarith [hrge z hz])
    (fun z hz hfz => ⟨(hrO _ (hgb hz)).1, by
      rcases le_total (f z) 0 with h1 | h1
      · exact (hsmall _ (abs_le.2 ⟨hfz, h1.trans hη'.le⟩)).ge
      · exact hrpos _ h1⟩)
    (fun z hz hfz => ⟨by
      rcases le_total 0 (f z) with h1 | h1
      · exact (hsmall _ (abs_le.2 ⟨by linarith, hfz⟩)).le
      · exact hrneg _ h1, (hrO _ (hgb hz)).2⟩)
    fun z hz hfz => ⟨hsmall _ hfz, hband z hz hfz⟩
  exact hno ⟨G, hG, hGA, fun z hz =>
    (hGg hz).trans (hrfix _ ((hrge z hz).trans (le_abs_self _)))⟩

/-- A band bounding a disc in one part of the layer gives a disc chart inside the layer whose
circle is its core. -/
private theorem exists_discChart_of_band (hl : IsLayer f₀ h f₂) {H : N → ℝ}
    (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H)
    (hreg : ∀ x, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0) (hsub : ∀ x, h x = 0 → H x = 0)
    (hin : ∀ x, 0 < H x → f₀ x < 0 ∧ 0 < f₂ x) {A : Set N} (hA : ∀ x ∈ A, 0 ≤ H x) {a : Band h}
    (ha : a.IsNullIn A) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℝ) N, ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target ∧ closedBall 0 1 ×ˢ {0} ⊆ e.source ∧
      (∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℝ), 0 < -(f₀ (e p) * f₂ (e p))) ∧
      (fun z => e (z, 0)) '' sphere 0 1 = a.core := by
  obtain ⟨F, hF, hFA, hFa⟩ := ha
  obtain ⟨e, he, he', hsrc, hsign, hcore⟩ := Chartwise.exists_meridianChart_of_isCompact_zeros
    hH hreg (isClosed_eq hH.continuous continuous_const).isCompact (r := 1 / 2) (R := 2) (by norm_num)
    (by norm_num) (by norm_num) a.contMDiffOn a.injOn a.exists_leftInverse
    (fun z hz => hsub _ (a.map_eq_zero z hz)) hF (fun z hz => hA _ (hFA hz))
    fun z hz => hFa (mem_sphere_zero_iff_norm.2 hz)
  refine ⟨e, he, he', hsrc, fun p hp => ?_, hcore⟩
  rw [pos_neg_mul_iff fun x hx => hl.pos_of_nonneg x (hl.pos_of_nonneg₀ x hx).le]
  obtain ⟨z, t⟩ := p
  obtain ⟨hz, rfl : t = 0⟩ := hp
  rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h1 | h1
  · exact hin _ ((hsign _ (hsrc ⟨hz, rfl⟩)).1.2 h1)
  · have h0 : h (e (z, 0)) = 0 :=
      a.core_subset (hcore.subset ⟨z, mem_sphere_zero_iff_norm.2 h1, rfl⟩)
    exact ⟨not_le.1 fun h' => (hl.pos_of_nonneg₀ _ h').ne' h0, hl.pos_of_nonneg _ h0.ge⟩

/-- A band bounding a disc in the lower part gives a smooth disc chart inside the layer whose
circle is its core. -/
theorem exists_discChart_lower (hl : IsLayer f₀ h f₂) {a : Band h}
    (ha : a.IsNullIn (lower f₀ h)) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℝ) N, ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target ∧ closedBall 0 1 ×ˢ {0} ⊆ e.source ∧
      (∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℝ), 0 < -(f₀ (e p) * f₂ (e p))) ∧
      (fun z => e (z, 0)) '' sphere 0 1 = a.core := by
  obtain ⟨hH, hreg, hsub, -, hiff⟩ := lower_data hl
  refine exists_discChart_of_band hl hH hreg hsub (fun x hx => ?_) (fun x hx => (hiff x).2 hx) ha
  have h1 := (pos_neg_mul_iff hl.pos_of_nonneg₀ x).1 hx
  exact ⟨h1.1, hl.pos_of_nonneg x h1.2.le⟩

/-- A band bounding a disc in the upper part gives one likewise. -/
theorem exists_discChart_upper (hl : IsLayer f₀ h f₂) {b : Band h}
    (hb : b.IsNullIn (upper h f₂)) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℝ) N, ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target ∧ closedBall 0 1 ×ˢ {0} ⊆ e.source ∧
      (∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℝ), 0 < -(f₀ (e p) * f₂ (e p))) ∧
      (fun z => e (z, 0)) '' sphere 0 1 = b.core := by
  obtain ⟨hH, hreg, hsub, -, hiff⟩ := upper_data hl
  refine exists_discChart_of_band hl hH hreg hsub (fun x hx => ?_) (fun x hx => (hiff x).2 hx) hb
  have h1 := (pos_neg_mul_iff hl.pos_of_nonneg x).1 hx
  exact ⟨not_le.1 fun h' => (hl.pos_of_nonneg₀ x h').not_gt h1.1, h1.2⟩

/-- Two disjoint parallel copies of a compressing disc of the first boundary in a layer: each has
its rim at heights below a given one and bounding no disc in the lower part. -/
private theorem exists_copies (hl : IsLayer f₀ h f₂) (h0 : InjectsIn f₀ (lower f₀ h)) {F : ℂ → N}
    (γ : C(Circle, {x // f₀ x = 0})) (hF : ContinuousOn F (closedBall 0 1))
    (hFb : MapsTo F (closedBall 0 1) (body f₀ f₂)) (hγF : ∀ z : Circle, (γ z : N) = F z)
    (hγ : ¬ γ.Nullhomotopic) {m : ℝ} (hm : 0 < m) :
    ∃ g₁ g₂ : ℂ → N, ContinuousOn g₁ (closedBall 0 1) ∧ ContinuousOn g₂ (closedBall 0 1) ∧
      Disjoint (g₁ '' closedBall 0 1) (g₂ '' closedBall 0 1) ∧
      Dense (g₁ '' closedBall 0 1 ∪ g₂ '' closedBall 0 1)ᶜ ∧
      ∀ g, (g = g₁ ∨ g = g₂) → MapsTo g (closedBall 0 1) (body f₀ f₂) ∧
        (∀ z ∈ sphere 0 1, -(f₀ (g z) * f₂ (g z)) < m ∧ 0 < h (g z)) ∧
        ¬ ∃ G : ℂ → N, ContinuousOn G (closedBall 0 1) ∧
          MapsTo G (closedBall 0 1) (lower f₀ h) ∧ EqOn G g (sphere 0 1) := by
  have hab : ∀ x, 0 ≤ f₀ x → 0 < f₂ x := fun x hx =>
    hl.pos_of_nonneg x (hl.pos_of_nonneg₀ x hx).le
  set H : N → ℝ := fun x => -(f₀ x * f₂ x)
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H := (hl.contMDiff₀.mul hl.contMDiff₂).neg
  have hreg := mfderiv_neg_mul_ne_zero hl.contMDiff₀ hl.contMDiff₂ hl.regular₀ hl.regular₂ hab
  obtain ⟨D⟩ := exists_levelDisc (H := H) (h := f₀) hH hreg hl.contMDiff₀.continuous
    (fun x hx => by simp [H, hx])
    (by
      rw [show {x | H x = 0 ∧ f₀ x ≠ 0} = {x | f₂ x = 0} from ?_]
      · exact isClosed_eq hl.contMDiff₂.continuous continuous_const
      ext x
      exact ⟨fun hx => (mul_eq_zero.1 (neg_eq_zero.1 hx.1)).resolve_left hx.2,
        fun (hx : f₂ x = 0) => ⟨by simp [H, hx], fun h' => (hab x h'.ge).ne' hx⟩⟩)
    isOpen_univ hF (fun z hz => (nonneg_neg_mul_iff hab _).2 (hFb hz))
    (fun z hz => ⟨by rw [← hγF ⟨z, hz⟩]; exact (γ ⟨z, hz⟩).2, mem_univ _⟩)
    fun ⟨G, hG, hGZ, hGF⟩ => hγ ((nullhomotopic_iff_exists_disc (Z := {x | f₀ x = 0}) γ).2
      ⟨G, hG, hGZ, fun u => (hGF (mem_sphere_zero_iff_norm.2 (Circle.norm_coe u))).trans
        (hγF u).symm⟩)
  set R := D.toFun '' closedBall 0 1
  have hR : IsCompact R := (isCompact_closedBall _ _).image_of_continuousOn D.continuousOn
  have hR0 : ∀ y ∈ R, 0 ≤ H y := fun y hy => (D.image_eq.subset hy).2.2
  have hh := hl.contMDiff.continuous
  obtain ⟨ε₁, hε₁, hlow⟩ : ∃ ε₁ > (0 : ℝ), ∀ y ∈ R, H y < ε₁ → 0 < h y := by
    obtain ⟨b, hb, hle⟩ := (hR.diff (isOpen_lt continuous_const hh)).exists_forall_le'
      hH.continuous.continuousOn (a := 0) fun y hy => (hR0 y hy.1).lt_of_ne fun h' => by
        obtain ⟨z, hz, rfl⟩ := hy.1
        exact hy.2 (hl.pos_of_nonneg₀ _
          (D.mapsTo_rim (mem_sphere_zero_iff_norm.2 ((D.eq_zero_iff z hz).1 h'.symm))).1.ge)
    exact ⟨b, hb, fun y hy hlt => by_contra fun hn => (hle y ⟨hy, hn⟩).not_gt hlt⟩
  obtain ⟨ε₀, hε₀, hchart⟩ := D.exists_chart hH hreg
  obtain ⟨ε, hε, hεlt⟩ := exists_between (lt_min hε₀ (lt_min hε₁ hm))
  obtain ⟨j, e, hj, hji, himage, hjeq, -, hej, -, -⟩ :=
    hchart ε hε (hεlt.trans_le (min_le_left _ _))
  have hεε₁ : ε < ε₁ := hεlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεm : ε < m := hεlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hint : ∀ z ∈ closedBall (0 : ℂ) 1, f₀ (j z) < 0 ∧ 0 < f₂ (j z) := fun z hz =>
    (pos_neg_mul_iff hab _).1 (hε.trans_le (himage.subset (mem_image_of_mem j hz)).2)
  have hsph : ∀ z ∈ sphere (0 : ℂ) 1, H (j z) < m ∧ 0 < h (j z) := fun z hz => by
    have hz' := (hjeq z).2 (mem_sphere_zero_iff_norm.1 hz)
    exact ⟨hz'.trans_lt hεm, hlow _ (himage.subset (mem_image_of_mem j
      (sphere_subset_closedBall hz))).1 (hz'.trans_lt hεε₁)⟩
  -- room for parallel copies
  obtain ⟨τ, hτ, hroom⟩ : ∃ τ > (0 : ℝ), ∀ z ∈ closedBall (0 : ℂ) 1, ∀ s ∈ Icc 0 τ,
      (z, s) ∈ e.source ∧ f₀ (e (z, s)) < 0 ∧ 0 < f₂ (e (z, s)) ∧
        (z ∈ sphere (0 : ℂ) 1 → H (e (z, s)) < m ∧ 0 < h (e (z, s))) := by
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ z ∈ closedBall (0 : ℂ) 1,
        (z, s) ∈ e.source ∧ f₀ (e (z, s)) < 0 ∧ 0 < f₂ (e (z, s)) ∧
          (z ∈ sphere (0 : ℂ) 1 → H (e (z, s)) < m ∧ 0 < h (e (z, s))) := by
      refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun z hz => ?_
      have hc : ContinuousAt (fun q : ℝ × ℂ => (q.2, q.1)) (0, z) :=
        (continuous_snd.prodMk continuous_fst).continuousAt
      obtain ⟨hsrc, hez⟩ := hej z (mem_closedBall_zero_iff.1 hz)
      have hce : ContinuousAt (fun q : ℝ × ℂ => e (q.2, q.1)) (0, z) :=
        ContinuousAt.comp' (g := e) (e.continuousAt hsrc) hc
      have hopen : ∀ {P : Set N}, IsOpen P → j z ∈ P → ∀ᶠ q in 𝓝 ((0 : ℝ), z), e (q.2, q.1) ∈ P :=
        fun hP hjP => hce.eventually_mem (hP.mem_nhds (hez.symm ▸ hjP))
      have h₁ := hopen (isOpen_lt hl.contMDiff₀.continuous continuous_const) (hint z hz).1
      have h₂ := hopen (isOpen_lt continuous_const hl.contMDiff₂.continuous) (hint z hz).2
      have h₃ : ∀ᶠ q in 𝓝 ((0 : ℝ), z), (q.2 ∈ sphere (0 : ℂ) 1 →
          H (e (q.2, q.1)) < m ∧ 0 < h (e (q.2, q.1))) := by
        by_cases hzs : z ∈ sphere (0 : ℂ) 1
        · filter_upwards [hopen ((isOpen_lt hH.continuous continuous_const).inter
            (isOpen_lt continuous_const hh)) (hsph z hzs)] with q hq _ using hq
        · filter_upwards [continuous_snd.continuousAt.eventually_mem
            (isClosed_sphere.isOpen_compl.mem_nhds hzs)] with q hq hq' using absurd hq' hq
      filter_upwards [hc.eventually_mem (e.open_source.mem_nhds hsrc), h₁, h₂, h₃]
        with q hq₀ hq₁ hq₂ hq₃ using ⟨hq₀, hq₁, hq₂, hq₃⟩
    obtain ⟨τ, hτ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨τ / 2, half_pos hτ, fun z hz s hs => hball ?_ z hz⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    linarith [hs.2]
  have hcont : ∀ s ∈ Icc 0 τ, ContinuousOn (fun z => e (z, s)) (closedBall (0 : ℂ) 1) :=
    fun s hs => e.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun z hz => (hroom z hz s hs).1
  have hτ0 : (0 : ℝ) ∈ Icc 0 τ := left_mem_Icc.2 hτ.le
  have hττ : τ ∈ Icc 0 τ := right_mem_Icc.2 hτ.le
  have hno : ¬ ∃ G : ℂ → N, ContinuousOn G (closedBall 0 1) ∧
      MapsTo G (closedBall 0 1) (lower f₀ h) ∧ EqOn G (fun z => e (z, 0)) (sphere 0 1) := by
    rintro ⟨G, hG, hGA, hGj⟩
    obtain ⟨G', hG', hG'A, hG'D⟩ := D.exists_fill hH.continuous hε hj hji himage hjeq hG hGA
      (r := id) continuousOn_id
      (fun y hy => ⟨((nonneg_neg_mul_iff hab _).1 (hR0 y hy.1)).1,
        (hlow y hy.1 (hy.2.trans_lt hεε₁)).le⟩)
      fun z hz => (hGj hz).trans (hej z (mem_sphere_zero_iff_norm.1 hz).le).2
    let δ : C(Circle, {x // f₀ x = 0}) :=
      ⟨fun u => ⟨D.toFun u, (D.mapsTo_rim (mem_sphere_zero_iff_norm.2 (Circle.norm_coe u))).1⟩,
        (D.continuousOn.comp_continuous continuous_subtype_val fun u =>
          mem_closedBall_zero_iff.2 (Circle.norm_coe u).le).subtype_mk _⟩
    obtain ⟨G'', hG'', hG''Z, hG''δ⟩ := (nullhomotopic_iff_exists_disc (Z := {x | f₀ x = 0}) δ).1
      (h0 G' δ hG' hG'A fun u => (hG'D (mem_sphere_zero_iff_norm.2 (Circle.norm_coe u))).symm)
    exact D.not_exists_disc ⟨G'', hG'', hG''Z, fun z hz => hG''δ ⟨z, hz⟩⟩
  refine ⟨fun z => e (z, 0), fun z => e (z, τ), hcont 0 hτ0, hcont τ hττ, ?_, ?_, ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    exact hτ.ne' (congrArg Prod.snd
      (e.injOn (hroom w hw τ hττ).1 (hroom z hz 0 hτ0).1 hwz))
  · intro x
    by_cases hx : x ∈ (fun z => e (z, (0 : ℝ))) '' closedBall 0 1 ∪
        (fun z => e (z, τ)) '' closedBall 0 1
    swap
    · exact subset_closure hx
    obtain ⟨z, hz, c, hc, rfl⟩ : ∃ z ∈ closedBall (0 : ℂ) 1, ∃ c : ℝ, (c = 0 ∨ c = τ) ∧
        e (z, c) = x := by
      rcases hx with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      exacts [⟨z, hz, 0, .inl rfl, rfl⟩, ⟨z, hz, τ, .inr rfl, rfl⟩]
    have hcI : c ∈ Icc 0 τ := by rcases hc with rfl | rfl <;> assumption
    have hct : Tendsto (fun s => e (z, s)) (𝓝[≠] c) (𝓝 (e (z, c))) :=
      ((e.continuousAt (hroom z hz c hcI).1).comp
        (continuous_const.prodMk continuous_id).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hct ?_
    have hne : ∀ d : ℝ, ∀ᶠ s in 𝓝[≠] c, s ≠ d := fun d => by
      by_cases hd : d = c
      · filter_upwards [self_mem_nhdsWithin] with s hs using hd ▸ hs
      · exact nhdsWithin_le_nhds (eventually_ne_nhds (Ne.symm hd))
    filter_upwards [hne 0, hne τ, nhdsWithin_le_nhds (((continuous_const.prodMk continuous_id)
      |>.continuousAt (x := c)).eventually_mem (e.open_source.mem_nhds (hroom z hz c hcI).1))]
      with s hs0 hsτ hsrc
    rintro (⟨w, hw, hwe⟩ | ⟨w, hw, hwe⟩)
    · exact hs0 (congrArg Prod.snd (e.injOn (hroom w hw 0 hτ0).1 hsrc hwe)).symm
    · exact hsτ (congrArg Prod.snd (e.injOn (hroom w hw τ hττ).1 hsrc hwe)).symm
  · rintro g (rfl | rfl)
    · exact ⟨fun z hz => ⟨(hroom z hz 0 hτ0).2.1.le, (hroom z hz 0 hτ0).2.2.1.le⟩,
        fun z hz => (hroom z (sphere_subset_closedBall hz) 0 hτ0).2.2.2 hz, hno⟩
    refine ⟨fun z hz => ⟨(hroom z hz τ hττ).2.1.le, (hroom z hz τ hττ).2.2.1.le⟩,
      fun z hz => (hroom z (sphere_subset_closedBall hz) τ hττ).2.2.2 hz, ?_⟩
    rintro ⟨G, hG, hGA, hGe⟩
    have hunit : ∀ z : ℂ, z ≠ 0 → ‖z‖⁻¹ • z ∈ sphere (0 : ℂ) 1 := fun z hz => by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
    have hs : ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → z ∈ closedBall (0 : ℂ) 1 →
        τ * (2 - 2 * ‖z‖) ∈ Icc 0 τ := fun z h1 h2 => by
      have := mem_closedBall_zero_iff.1 h2
      exact ⟨mul_nonneg hτ.le (by linarith), mul_le_of_le_one_right hτ.le (by linarith)⟩
    have hne' : ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → z ≠ 0 := fun z hz h' => by
      rw [h', norm_zero] at hz
      linarith
    have hclose : ∀ z ∈ closedBall (0 : ℂ) 1, 1 / 2 ≤ ‖z‖ →
        (‖z‖⁻¹ • z, τ * (2 - 2 * ‖z‖)) ∈ e.source ∧
          e (‖z‖⁻¹ • z, τ * (2 - 2 * ‖z‖)) ∈ lower f₀ h := fun z hz h1 => by
      obtain ⟨h2, h3, -, h4⟩ := hroom _ (sphere_subset_closedBall (hunit z (hne' z h1))) _
        (hs z h1 hz)
      exact ⟨h2, h3.le, (h4 (hunit z (hne' z h1))).2.le⟩
    refine hno ⟨fun z => if ‖z‖ ≤ 1 / 2 then G ((2 : ℝ) • z)
      else e (‖z‖⁻¹ • z, τ * (2 - 2 * ‖z‖)), ?_, fun z hz => ?_, fun z hz => ?_⟩
    · refine ContinuousOn.if (fun z hz => ?_) ?_ ?_
      · have h12 : ‖z‖ = 1 / 2 := frontier_le_subset_eq continuous_norm continuous_const hz.2
        have hz2 : (2 : ℝ) • z ∈ sphere (0 : ℂ) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_two, h12]
          norm_num
        rw [hGe hz2, h12]
        norm_num
      · refine hG.comp (continuous_const_smul _).continuousOn fun z hz => ?_
        have h12 : ‖z‖ ≤ 1 / 2 :=
          (closure_le_eq (continuous_norm (E := ℂ)) continuous_const).subset hz.2
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_two]
        linarith
      · have hhalf : ∀ z ∈ closedBall (0 : ℂ) 1 ∩ closure {z | ¬‖z‖ ≤ 1 / 2}, 1 / 2 ≤ ‖z‖ :=
          fun z hz => (closure_lt_subset_le continuous_const continuous_norm)
            (show z ∈ closure {z : ℂ | 1 / 2 < ‖z‖} by simpa [not_le] using hz.2)
        exact e.continuousOn.comp
          (((continuous_norm.continuousOn.inv₀ fun z hz =>
            norm_ne_zero_iff.2 (hne' z (hhalf z hz))).smul continuousOn_id).prodMk (by fun_prop))
          fun z hz => (hclose z hz.1 (hhalf z hz)).1
    · show (if _ then _ else _) ∈ lower f₀ h
      split_ifs with h12
      · refine hGA ?_
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_two]
        linarith
      · exact (hclose z hz (le_of_not_ge h12)).2
    · have hz1 := mem_sphere_zero_iff_norm.1 hz
      simp only [hz1]
      rw [if_neg (by norm_num)]
      norm_num

/-- Without a pair, two disjoint compact sets cannot keep, while either of two motions takes the
first off a compressing band of the one or the other side, loops of one of the kinds near them. -/
theorem not_forall_hasLoopNear (hl : IsLayer f₀ h f₂) (hsi : ¬ HasPair f₀ h f₂) {a b : Band h}
    (ha : a.IsEssential) (haA : a.IsNullIn (lower f₀ h)) (hb : b.IsEssential)
    (hbB : b.IsNullIn (upper h f₂)) {K₁ K₂ : Set N} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hdisj : Disjoint K₁ K₂) (Φa Φb : C(I × N, N)) (hΦa0 : ∀ x, Φa (0, x) = x)
    (hΦb0 : ∀ x, Φb (0, x) = x) (hΦai : ∀ t, Injective fun x => Φa (t, x))
    (hΦbi : ∀ t, Injective fun x => Φb (t, x)) (hΦa : ∀ x ∈ K₁, Φa (1, x) ∉ a.core)
    (hΦb : ∀ x ∈ K₁, Φb (1, x) ∉ b.core)
    (hkind : ∀ Φ, (Φ = Φa ∨ Φ = Φb) → ∀ K, (K = K₁ ∨ K = K₂) → ∀ t,
      HasLoopNear (lower f₀ h) {x | h x = 0} ((fun x => Φ (t, x)) '' K ∩ {x | h x = 0}) ∨
        HasLoopNear (upper h f₂) {x | h x = 0} ((fun x => Φ (t, x)) '' K ∩ {x | h x = 0})) :
    False := by
  set S : Set N := {x | h x = 0}
  have hS : IsClosed S := isClosed_eq hl.contMDiff.continuous continuous_const
  have hess : ∀ {c : Band h}, c.IsEssential →
      MapsTo c.toFun (sphere 0 1) {x | h x = 0} ∧ ¬ ∃ G : ℂ → N,
        ContinuousOn G (closedBall 0 1) ∧ MapsTo G (closedBall 0 1) {x | h x = 0} ∧
          EqOn G c.toFun (sphere 0 1) := fun {c} hc =>
    ⟨fun z hz => c.map_eq_zero z (Band.norm_mem (mem_sphere_zero_iff_norm.1 hz)),
      not_exists_disc_of_isEssential hc⟩
  -- after each motion the kind is forced
  have hB := hasLoopNear_zero (A := upper h f₂) (B := lower f₀ h) hS
    (fun X Y hX hY hXY hXB hYA => hsi (hasPair_of_hasLoopNear hl hY hX hXY.symm hYA hXB))
    hK₁ hK₂ hdisj Φb hΦbi
    (fun t => ⟨(hkind Φb (.inr rfl) K₁ (.inl rfl) t).symm,
      (hkind Φb (.inr rfl) K₂ (.inr rfl) t).symm⟩)
    (Q := b.core) hΦb fun X hX hXb hXA => by
      have h1 := hXA b.coreᶜ b.isCompact_core.isClosed.isOpen_compl
        (subset_compl_iff_disjoint_right.2 hXb)
      simp only [Fillable, not_forall] at h1
      obtain ⟨G, hG, hGA, hGW, hGess⟩ := h1
      obtain ⟨G', hG', hG'B, hG'b⟩ := hbB
      obtain ⟨hbS, hbess⟩ := hess hb
      refine hsi (hasPair_of_discs hl hG hGA (fun z hz => (hGW hz).1) hGess hG' hG'B
        (fun z hz => hG'b hz ▸ hbS hz)
        (fun ⟨J, hJ, hJS, hJG⟩ => hbess ⟨J, hJ, hJS, hJG.trans hG'b⟩) ?_)
      rw [image_congr hG'b, disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ hmem
      exact (hGW hz).2 hmem
  have hA := hasLoopNear_zero (A := lower f₀ h) (B := upper h f₂) hS
    (fun X Y hX hY hXY hXA hYB => hsi (hasPair_of_hasLoopNear hl hX hY hXY hXA hYB))
    hK₁ hK₂ hdisj Φa hΦai
    (fun t => ⟨hkind Φa (.inl rfl) K₁ (.inl rfl) t, hkind Φa (.inl rfl) K₂ (.inr rfl) t⟩)
    (Q := a.core) hΦa fun X hX hXa hXB => by
      have h1 := hXB a.coreᶜ a.isCompact_core.isClosed.isOpen_compl
        (subset_compl_iff_disjoint_right.2 hXa)
      simp only [Fillable, not_forall] at h1
      obtain ⟨G, hG, hGB, hGW, hGess⟩ := h1
      obtain ⟨G', hG', hG'A, hG'a⟩ := haA
      obtain ⟨haS, haess⟩ := hess ha
      refine hsi (hasPair_of_discs hl hG' hG'A (fun z hz => hG'a hz ▸ haS hz)
        (fun ⟨J, hJ, hJS, hJG⟩ => haess ⟨J, hJ, hJS, hJG.trans hG'a⟩) hG hGB
        (fun z hz => (hGW hz).1) hGess ?_)
      rw [image_congr hG'a, disjoint_right]
      rintro _ ⟨z, hz, rfl⟩ hmem
      exact (hGW hz).2 hmem
  -- at time zero the two motions agree
  simp only [hΦa0, image_id'] at hA
  simp only [hΦb0, image_id'] at hB
  rcases hkind Φa (.inl rfl) K₂ (.inr rfl) 0 with h2 | h2 <;>
    simp only [hΦa0, image_id'] at h2
  · exact hsi (hasPair_of_hasLoopNear hl (hK₂.inter_right hS) (hK₁.inter_right hS)
      (hdisj.symm.mono inter_subset_left inter_subset_left) h2 hB)
  · exact hsi (hasPair_of_hasLoopNear hl (hK₁.inter_right hS) (hK₂.inter_right hS)
      (hdisj.mono inter_subset_left inter_subset_left) hA h2)


/-- **No disjoint pair makes the first boundary inject**: if a layer has compressing discs on both
    sides of its surface but no
disjoint pair of them on opposite sides, and its first boundary injects in the lower part, then it
injects in the whole layer. -/
theorem injectsIn_body (hl : IsLayer f₀ h f₂) (hsi : ¬ HasPair f₀ h f₂)
    (ha : ∃ a : Band h, a.IsEssential ∧ a.IsNullIn (lower f₀ h))
    (hb : ∃ b : Band h, b.IsEssential ∧ b.IsNullIn (upper h f₂))
    (h0 : InjectsIn f₀ (lower f₀ h)) : InjectsIn f₀ (body f₀ f₂) := by
  intro F γ hF hFb hγF
  by_contra hγ
  obtain ⟨a, ha, haA⟩ := ha
  obtain ⟨b, hb, hbB⟩ := hb
  obtain ⟨ea, -, -, hea, heaO, heaδ⟩ := exists_discChart_lower hl haA
  obtain ⟨eb, -, -, heb, hebO, hebδ⟩ := exists_discChart_upper hl hbB
  have hcH : Continuous fun x => -(f₀ x * f₂ x) :=
    (hl.contMDiff₀.continuous.mul hl.contMDiff₂.continuous).neg
  have hpc : IsCompact (closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℝ)) :=
    (isCompact_closedBall _ _).prod isCompact_singleton
  obtain ⟨ma, hma, hmale⟩ := hpc.exists_forall_le'
    (hcH.comp_continuousOn (ea.continuousOn.mono hea)) (a := 0) heaO
  obtain ⟨mb, hmb, hmble⟩ := hpc.exists_forall_le'
    (hcH.comp_continuousOn (eb.continuousOn.mono heb)) (a := 0) hebO
  set m := min ma mb / 2
  have hm : 0 < m := half_pos (lt_min hma hmb)
  obtain ⟨g₁, g₂, hg₁, hg₂, hdisj, hdense, hg⟩ := exists_copies hl h0 γ hF hFb hγF hγ hm
  set S : Set N := {x | h x = 0}
  have hS : IsClosed S := isClosed_eq hl.contMDiff.continuous continuous_const
  have hK₁ : IsCompact (g₁ '' closedBall 0 1) :=
    (isCompact_closedBall _ _).image_of_continuousOn hg₁
  have hK₂ : IsCompact (g₂ '' closedBall 0 1) :=
    (isCompact_closedBall _ _).image_of_continuousOn hg₂
  -- the two motions
  set O : Set N := {x | (f₀ x < 0 ∧ 0 < f₂ x) ∧ m < -(f₀ x * f₂ x)}
  have hO : IsOpen O := ((isOpen_lt hl.contMDiff₀.continuous continuous_const).inter
    (isOpen_lt continuous_const hl.contMDiff₂.continuous)).inter
      (isOpen_lt continuous_const hcH)
  have hmO : ∀ x, m < -(f₀ x * f₂ x) → x ∈ O := fun x hx =>
    ⟨(pos_neg_mul_iff (fun y hy => hl.pos_of_nonneg y (hl.pos_of_nonneg₀ y hy).le) x).1
      (hm.trans hx), hx⟩
  have hma' : m < ma := (half_lt_self (lt_min hma hmb)).trans_le (min_le_left _ _)
  have hmb' : m < mb := (half_lt_self (lt_min hma hmb)).trans_le (min_le_right _ _)
  obtain ⟨Φa, hΦa0, hΦai, hΦaout, hΦaO, hΦa⟩ := exists_squeeze hea hO
    (fun p hp => hmO _ (hma'.trans_le (hmale p hp))) (hK₁.union hK₂).isClosed hdense
  obtain ⟨Φb, hΦb0, hΦbi, hΦbout, hΦbO, hΦb⟩ := exists_squeeze heb hO
    (fun p hp => hmO _ (hmb'.trans_le (hmble p hp))) (hK₁.union hK₂).isClosed hdense
  have hkind : ∀ (Φ : C(I × N, N)), (∀ t, ∀ x ∉ O, Φ (t, x) = x) →
      (∀ t, ∀ x ∈ O, Φ (t, x) ∈ O) → ∀ g, (g = g₁ ∨ g = g₂) → ∀ t,
        HasLoopNear (lower f₀ h) S ((fun x => Φ (t, x)) '' (g '' closedBall 0 1) ∩ S) ∨
          HasLoopNear (upper h f₂) S ((fun x => Φ (t, x)) '' (g '' closedBall 0 1) ∩ S) := by
    intro Φ hout hOO g hgg t
    obtain ⟨hgb, hgrim, hgno⟩ := hg g hgg
    have hfix : ∀ z ∈ sphere (0 : ℂ) 1, Φ (t, g z) = g z := fun z hz =>
      hout t _ fun hO' => (hgrim z hz).1.not_gt hO'.2
    rw [image_image]
    refine hasLoopNear_or hl ((Φ.continuous.comp (Continuous.prodMk_right t)).comp_continuousOn
      (hgg.elim (fun he => he.symm ▸ hg₁) fun he => he.symm ▸ hg₂)) (fun z hz => ?_)
      (fun z hz => by rw [hfix z hz]; exact (hgrim z hz).2) ?_
    · by_cases hzO : g z ∈ O
      · exact ⟨(hOO t _ hzO).1.1.le, (hOO t _ hzO).1.2.le⟩
      · rw [hout t _ hzO]
        exact hgb hz
    · rintro ⟨G, hG, hGA, hGg⟩
      exact hgno ⟨G, hG, hGA, fun z hz => (hGg hz).trans (hfix z hz)⟩
  refine not_forall_hasLoopNear hl hsi ha haA hb hbB hK₁ hK₂ hdisj Φa Φb hΦa0 hΦb0 hΦai hΦbi
    (fun x hx => heaδ ▸ hΦa x (.inl hx)) (fun x hx => hebδ ▸ hΦb x (.inl hx)) ?_
  rintro Φ (rfl | rfl) K (rfl | rfl) t
  exacts [hkind _ hΦaout hΦaO g₁ (.inl rfl) t, hkind _ hΦaout hΦaO g₂ (.inr rfl) t,
    hkind _ hΦbout hΦbO g₁ (.inl rfl) t, hkind _ hΦbout hΦbO g₂ (.inr rfl) t]

end WaldhausenSphere
